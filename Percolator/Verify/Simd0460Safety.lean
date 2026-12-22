import Percolator.Verify.Simd0460DslSafety
import Percolator.Core.Impl.Cash
import Percolator.Core.Impl.VaultPayoutsDsl
import Percolator.Core.Impl.Withdraw
import Percolator.Core.Proofs.SimpleOpsDsl
import Percolator.Governance.Proofs.Helpers
import Percolator.Verify.AbstractVaultSpecsCollateral
import Percolator.Verify.ClaimResolvedDslSpec
import Percolator.Verify.InsuranceContract
import Percolator.Verify.PromiseVaultDelayedExitFwd
import Percolator.Verify.PromiseVaultPayFwd
import Percolator.Verify.PromiseWindDown
import Percolator.RewardModule

/-!
# Percolator.Verify.Simd0460Safety

SIMD-0460 (`virtual_address_space_adjustments` + `account_data_direct_mapping`) strict `data_len`
read safety and growth-reserve poisoning invariance across Percolator (imports
`Percolator.Verify.Simd0460DslSafety` for all `VerifiedHandlerEv` proofs):
1. `GrowthReserveIndependent` over `serializeTx` (`poisonSlotGrowthReserve`) for the enumerated Core
   `VerifiedHandlerNEv`, `VerifiedCpiHandler2`, `Query.CpiUpdate2`, and `CloseWithTombstone`
   handlers (Ops 6, 7, 8, 9, 16, 17, 19, 21, 24, 25), Governance Op 10, Insurance Ops 2, 3, 4
   (`Withdraw`, `CloseReceipt`, `RequestWithdraw`), and PercolatorVault Ops 3, 5, 6
   (`WithdrawVault`, `RequestWithdrawVault`, `CancelWithdrawVault`).
2. Standalone `Simd0460.StrictM` guard-pattern models mirroring each `#235` guarded site's exact
   `dataLen` check and read offset/width (Core Op 19 magic, Vault Op 3 `vaultPfl`, Vault Op 4
   `vaultFeeTok`, Vault Op 9 `dex.quoteMint` 32B & `vaultPfl`, Reward Op 2 `targetEscrow`,
   Insurance `pool` `>= InsPoolOff.size`) — proving `StrictDataReadSafe` and clean error rejection
   on short accounts (guard-pattern models, not direct `SolanaM → StrictM` compiler refinement).
3. Concrete distinguishing witness (`simd0460_unguarded_faults_guarded_safe`) proving unguarded
   reads past `data_len` (including straddling a 7-byte short account) fault with
   `StrictError.accessViolation`, whereas guarded Percolator checks return clean
   `StrictError.programError` (and `.ok` on full-sized accounts).
-/

set_option autoImplicit false

namespace Percolator.Verify.Simd0460Safety

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.Simd0460
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core.Impl Percolator.Governance.Impl Percolator.GovernanceModule

/-! ### 1. Growth-Reserve Poisoning Invariance & Guarded `StrictM` Combinators -/

/-- Concrete `serializeTx` growth-reserve poisoning invariance statement for a `Query`. -/
abbrev TxPoisonInvariant {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {ι α : Type} {l : Nat}
    (q : Query ι l α) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (k : Fin ms.length) (noise : Ptr → UInt8) : Prop :=
  let x := Query.inputs c ms sg ix pid index
  let p := Query.slotCursor b index
  let sP := poisonSlotGrowthReserve b.sPre (b.dataPtr k) (b.acct k).data.size noise
  GrowthReserveIndependent l x p q.run b.sPre ∧
  ∃ r : Except UInt64 α, q.run p b.sPre = Query.result b.sPre r ∧
    q.run p sP = Query.result sP r

/-- Concrete `serializeTx` growth-reserve poisoning invariance for ANY bounded `Query`:
    poisoning arbitrary bytes in `[dataPtr k + dataLen k, dataPtr k + dataLen k + 10240)` of
    ANY non-duplicate slot `k` leaves `q.run` completely unchanged. -/
theorem growthReserve_poison_invariant {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {ι α : Type} {l : Nat}
    (q : Query ι l α) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ j, b.nonDup (index j) = true) (hLen : l ≤ ix.size)
    (hBound : q.bounded (Query.inputs c ms sg ix pid index))
    (k : Fin ms.length) (hkNd : b.nonDup k = true) (noise : Ptr → UInt8) :
    TxPoisonInvariant q b index k noise := by
  have hGRI := Query.growthReserveIndependent_of_bounded q (p := Query.slotCursor b index)
    (s := b.sPre) hBound
  have hDec := Query.decodeSlots b index full (MemStackOr.refl b.sPre _) hLen
  have hDecP := decodeSlots_poisonSlotGrowthReserve b index full hLen k hkNd noise
  exact ⟨hGRI, hGRI _ hDec hDecP⟩

/-- Exact-size guarded `StrictM` word load: checks `dataLen == sz` before reading `UInt64` at `off`. -/
def strictSizeEqWord (slot : AccountView) (sz off errSize : UInt64) : StrictM UInt64 := do
  let dlen ← StrictM.dataLen slot
  StrictM.require (dlen == sz) errSize
  StrictM.loadU64 (AccountView.dataPtr slot) off

/-- Unconditional `StrictDataReadSafe` + exact short-account rejection for `strictSizeEqWord`. -/
theorem strictSizeEqWord_safe {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (k : Fin ms.length) (hkNd : b.nonDup k = true)
    (sz off errSize : UInt64) (hFit : off.toNat + 8 ≤ sz.toNat) (delta : Int := 0) :
    let st := StrictState.ofSerializeTx c ms sg ix pid delta
    StrictDataReadSafe (strictSizeEqWord (b.slotPtr k) sz off errSize) st ∧
    ((b.acct k).data.size ≠ sz.toNat → (b.acct k).data.size < 2 ^ 64 →
      strictSizeEqWord (b.slotPtr k) sz off errSize st = .err (.programError errSize) st) := by
  have hDec := StrictDecodes.ofTxSlotBundle b (fun _ : Unit => k) (fun _ => hkNd) (Nat.zero_le _) delta
  have hSz := hDec.size ()
  change StrictM.dataLen (b.slotPtr k) (StrictState.ofSerializeTx c ms sg ix pid delta) =
    .ok (UInt64.ofNat (b.acct k).data.size) (StrictState.ofSerializeTx c ms sg ix pid delta) at hSz
  constructor
  · by_cases hEq : (UInt64.ofNat (b.acct k).data.size == sz) = true
    · have hEq' : UInt64.ofNat (b.acct k).data.size = sz := beq_iff_eq.mp hEq
      have hFits : Query.Fits (Query.inputs c ms sg ix pid (fun _ : Unit => k)) () off 8 := by
        unfold Query.Fits AccountRegion.fits
        change off.toNat + 8 ≤ (UInt64.ofNat (b.acct k).data.size).toNat
        rw [hEq']
        exact hFit
      refine strictDataReadSafe_of_ok (v := byteArrayReadU64 (b.acct k).data off.toNat)
        (st' := StrictState.ofSerializeTx c ms sg ix pid delta) ?_
      simp only [strictSizeEqWord, Bind.bind, StrictM.bind, hSz, StrictM.require, hEq, ↓reduceIte,
        StrictM.pure]
      exact hDec.word () off hFits
    · have hFalse : (UInt64.ofNat (b.acct k).data.size == sz) = false := Bool.eq_false_iff.mpr hEq
      refine strictDataReadSafe_of_programError (code := errSize)
        (st' := StrictState.ofSerializeTx c ms sg ix pid delta) ?_
      simp only [strictSizeEqWord, Bind.bind, StrictM.bind, hSz, StrictM.require, hFalse,
        Bool.false_eq_true, ↓reduceIte, StrictM.fail]
  · intro hNe hLt64
    have hFalse : (UInt64.ofNat (b.acct k).data.size == sz) = false := by
      rw [beq_eq_false_iff_ne]
      intro hEq
      have hNat := congrArg UInt64.toNat hEq
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt64] at hNat
      exact hNe hNat
    simp only [strictSizeEqWord, Bind.bind, StrictM.bind, hSz, StrictM.require, hFalse,
      Bool.false_eq_true, ↓reduceIte, StrictM.fail]

/-- Min-size guarded `StrictM` word load (e.g. SPL token `dataLen >= 165` before offset 64). -/
def strictSizeGeWord (slot : AccountView) (minSz off errSize : UInt64) : StrictM UInt64 := do
  let dlen ← StrictM.dataLen slot
  StrictM.require (dlen >= minSz) errSize
  StrictM.loadU64 (AccountView.dataPtr slot) off

/-- Unconditional `StrictDataReadSafe` + exact short-account rejection for `strictSizeGeWord`. -/
theorem strictSizeGeWord_safe {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (k : Fin ms.length) (hkNd : b.nonDup k = true)
    (minSz off errSize : UInt64) (hFit : off.toNat + 8 ≤ minSz.toNat) (delta : Int := 0) :
    let st := StrictState.ofSerializeTx c ms sg ix pid delta
    StrictDataReadSafe (strictSizeGeWord (b.slotPtr k) minSz off errSize) st ∧
    ((b.acct k).data.size < minSz.toNat →
      strictSizeGeWord (b.slotPtr k) minSz off errSize st = .err (.programError errSize) st) := by
  have hDec := StrictDecodes.ofTxSlotBundle b (fun _ : Unit => k) (fun _ => hkNd) (Nat.zero_le _) delta
  have hSz := hDec.size ()
  change StrictM.dataLen (b.slotPtr k) (StrictState.ofSerializeTx c ms sg ix pid delta) =
    .ok (UInt64.ofNat (b.acct k).data.size) (StrictState.ofSerializeTx c ms sg ix pid delta) at hSz
  constructor
  · by_cases hGe : decide (UInt64.ofNat (b.acct k).data.size ≥ minSz) = true
    · have hGeNat : minSz.toNat ≤ (UInt64.ofNat (b.acct k).data.size).toNat :=
        UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe)
      have hFits : Query.Fits (Query.inputs c ms sg ix pid (fun _ : Unit => k)) () off 8 := by
        unfold Query.Fits AccountRegion.fits
        change off.toNat + 8 ≤ (UInt64.ofNat (b.acct k).data.size).toNat
        omega
      refine strictDataReadSafe_of_ok (v := byteArrayReadU64 (b.acct k).data off.toNat)
        (st' := StrictState.ofSerializeTx c ms sg ix pid delta) ?_
      simp only [strictSizeGeWord, Bind.bind, StrictM.bind, hSz, StrictM.require, hGe, ↓reduceIte,
        StrictM.pure]
      exact hDec.word () off hFits
    · have hFalse : decide (UInt64.ofNat (b.acct k).data.size ≥ minSz) = false :=
        Bool.eq_false_iff.mpr hGe
      refine strictDataReadSafe_of_programError (code := errSize)
        (st' := StrictState.ofSerializeTx c ms sg ix pid delta) ?_
      simp only [strictSizeGeWord, Bind.bind, StrictM.bind, hSz, StrictM.require, hFalse,
        Bool.false_eq_true, ↓reduceIte, StrictM.fail]
  · intro hLt
    have hLt64 : (b.acct k).data.size < 2 ^ 64 := Nat.lt_trans hLt minSz.toNat_lt
    have hFalse : decide (UInt64.ofNat (b.acct k).data.size ≥ minSz) = false := by
      rw [decide_eq_false_iff_not, ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt hLt64]
      omega
    simp only [strictSizeGeWord, Bind.bind, StrictM.bind, hSz, StrictM.require, hFalse,
      Bool.false_eq_true, ↓reduceIte, StrictM.fail]

/-- Exact-size guarded `StrictM` 32-byte pubkey load: checks `dataLen == sz` before reading
    32 bytes at `off` (used by Vault Op 9 `dex.quoteMint` guard model). -/
def strictSizeEqPubkey (slot : AccountView) (sz off errSize : UInt64) : StrictM Pubkey := do
  let dlen ← StrictM.dataLen slot
  StrictM.require (dlen == sz) errSize
  StrictM.loadPubkey (AccountView.dataPtr slot) off

/-- Unconditional `StrictDataReadSafe` + exact short-account rejection for `strictSizeEqPubkey`. -/
theorem strictSizeEqPubkey_safe {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (k : Fin ms.length) (hkNd : b.nonDup k = true)
    (sz off errSize : UInt64) (hFit : off.toNat + 32 ≤ sz.toNat) (delta : Int := 0) :
    let st := StrictState.ofSerializeTx c ms sg ix pid delta
    StrictDataReadSafe (strictSizeEqPubkey (b.slotPtr k) sz off errSize) st ∧
    ((b.acct k).data.size ≠ sz.toNat → (b.acct k).data.size < 2 ^ 64 →
      strictSizeEqPubkey (b.slotPtr k) sz off errSize st = .err (.programError errSize) st) := by
  have hDec := StrictDecodes.ofTxSlotBundle b (fun _ : Unit => k) (fun _ => hkNd) (Nat.zero_le _) delta
  have hSz := hDec.size ()
  change StrictM.dataLen (b.slotPtr k) (StrictState.ofSerializeTx c ms sg ix pid delta) =
    .ok (UInt64.ofNat (b.acct k).data.size) (StrictState.ofSerializeTx c ms sg ix pid delta) at hSz
  constructor
  · by_cases hEq : (UInt64.ofNat (b.acct k).data.size == sz) = true
    · have hEq' : UInt64.ofNat (b.acct k).data.size = sz := beq_iff_eq.mp hEq
      have hFits : Query.Key.fits (Query.inputs c ms sg ix pid (fun _ : Unit => k)) (.field () off) := by
        unfold Query.Key.fits Query.Fits AccountRegion.fits
        change off.toNat + 32 ≤ (UInt64.ofNat (b.acct k).data.size).toNat
        rw [hEq']
        exact hFit
      have hLd := hDec.key (.field () off) hFits
      change StrictM.loadPubkey (AccountView.dataPtr (b.slotPtr k) + off) 0
          (StrictState.ofSerializeTx c ms sg ix pid delta) =
        .ok (Query.Key.get (Query.inputs c ms sg ix pid (fun _ : Unit => k)) (.field () off))
          (StrictState.ofSerializeTx c ms sg ix pid delta) at hLd
      have hLdOff : StrictM.loadPubkey (AccountView.dataPtr (b.slotPtr k)) off
          (StrictState.ofSerializeTx c ms sg ix pid delta) =
        .ok (Query.Key.get (Query.inputs c ms sg ix pid (fun _ : Unit => k)) (.field () off))
          (StrictState.ofSerializeTx c ms sg ix pid delta) := by
        simpa [StrictM.loadPubkey, StrictM.loadWith, u64_add_0] using hLd
      refine strictDataReadSafe_of_ok
        (v := Query.Key.get (Query.inputs c ms sg ix pid (fun _ : Unit => k)) (.field () off))
        (st' := StrictState.ofSerializeTx c ms sg ix pid delta) ?_
      simp only [strictSizeEqPubkey, Bind.bind, StrictM.bind, hSz, StrictM.require, hEq, ↓reduceIte,
        StrictM.pure]
      exact hLdOff
    · have hFalse : (UInt64.ofNat (b.acct k).data.size == sz) = false := Bool.eq_false_iff.mpr hEq
      refine strictDataReadSafe_of_programError (code := errSize)
        (st' := StrictState.ofSerializeTx c ms sg ix pid delta) ?_
      simp only [strictSizeEqPubkey, Bind.bind, StrictM.bind, hSz, StrictM.require, hFalse,
        Bool.false_eq_true, ↓reduceIte, StrictM.fail]
  · intro hNe hLt64
    have hFalse : (UInt64.ofNat (b.acct k).data.size == sz) = false := by
      rw [beq_eq_false_iff_ne]
      intro hEq
      have hNat := congrArg UInt64.toNat hEq
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt64] at hNat
      exact hNe hNat
    simp only [strictSizeEqPubkey, Bind.bind, StrictM.bind, hSz, StrictM.require, hFalse,
      Bool.false_eq_true, ↓reduceIte, StrictM.fail]

/-! ### 2. Growth-Reserve Poisoning Invariance Across Core, Governance, Insurance & Vault -/

theorem resolveMarket_growthReserve_invariant {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : Fin 2 → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (hLen : 1 ≤ ix.size)
    (k : Fin ms.length) (hkNd : b.nonDup k = true) (noise : Ptr → UInt8) :
    TxPoisonInvariant resolveMarketHandler.toUpdateNEv.read b index k noise :=
  growthReserve_poison_invariant resolveMarketHandler.toUpdateNEv.read b index full hLen
    (Percolator.Core.Proofs.resolveMarket_bounded _ hLen) k hkNd noise

theorem claimPayout_growthReserve_invariant {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : Fin 3 → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (hLen : 1 ≤ ix.size)
    (k : Fin ms.length) (hkNd : b.nonDup k = true) (noise : Ptr → UInt8) :
    TxPoisonInvariant claimPayoutHandler.toUpdateNEv.read b index k noise :=
  growthReserve_poison_invariant claimPayoutHandler.toUpdateNEv.read b index full hLen
    (Percolator.Verify.ClaimResolvedDslSpec.claimPayout_bounded _ hLen) k hkNd noise

theorem closeAccount_growthReserve_invariant {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : Fin 3 → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (hLen : 1 ≤ ix.size)
    (k : Fin ms.length) (hkNd : b.nonDup k = true) (noise : Ptr → UInt8) :
    TxPoisonInvariant closeAccountHandler.toCloseModel.read b index k noise :=
  growthReserve_poison_invariant closeAccountHandler.toCloseModel.read b index full hLen
    (Percolator.Core.Proofs.closeAccount_bounded _ hLen) k hkNd noise

theorem withdrawCollateral_growthReserve_invariant {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : WithdrawSlot → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (hLen : 9 ≤ ix.size)
    (k : Fin ms.length) (hkNd : b.nonDup k = true) (noise : Ptr → UInt8) :
    TxPoisonInvariant withdrawAction.read b index k noise :=
  growthReserve_poison_invariant withdrawAction.read b index full hLen
    (Percolator.Verify.AbstractVaultSpecs.withdrawAction_bounded _ hLen) k hkNd noise

theorem depositCollateral_growthReserve_invariant {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : VaultSlot → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (hLen : 9 ≤ ix.size)
    (k : Fin ms.length) (hkNd : b.nonDup k = true) (noise : Ptr → UInt8) :
    TxPoisonInvariant depositCollateralHandler.read b index k noise :=
  growthReserve_poison_invariant depositCollateralHandler.read b index full hLen
    (Percolator.Verify.AbstractVaultSpecs.depositHandler_bounded PflOff.size MAGIC_PORTFOLIO
      PortfolioHeader.dexOff PortfolioHeader.capitalOff Dex.totalCapitalOff false
      (by decide) (by decide) (by decide) (by decide) (fun h => by cases h) _ hLen)
    k hkNd noise

theorem depositInsurance_growthReserve_invariant {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : VaultSlot → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (hLen : 9 ≤ ix.size)
    (k : Fin ms.length) (hkNd : b.nonDup k = true) (noise : Ptr → UInt8) :
    TxPoisonInvariant depositInsuranceHandler.read b index k noise :=
  growthReserve_poison_invariant depositInsuranceHandler.read b index full hLen
    (Percolator.Verify.AbstractVaultSpecs.depositHandler_bounded Market.size MAGIC_MARKET
      Market.dexOff Market.insuranceOff Dex.totalInsuranceOff true
      (by decide) (by decide) (by decide) (by decide) (fun _ => by decide) _ hLen)
    k hkNd noise

theorem depositBuffer_growthReserve_invariant {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : VaultSlot → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (hLen : 9 ≤ ix.size)
    (k : Fin ms.length) (hkNd : b.nonDup k = true) (noise : Ptr → UInt8) :
    TxPoisonInvariant depositBufferHandler.read b index k noise :=
  growthReserve_poison_invariant depositBufferHandler.read b index full hLen
    (Percolator.Verify.AbstractVaultSpecs.depositHandler_bounded Market.size MAGIC_MARKET
      Market.dexOff Market.bufferOff Dex.totalBufferOff true
      (by decide) (by decide) (by decide) (by decide) (fun _ => by decide) _ hLen)
    k hkNd noise

theorem withdrawInsurance_growthReserve_invariant {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : VaultSlot → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (hLen : 9 ≤ ix.size)
    (k : Fin ms.length) (hkNd : b.nonDup k = true) (noise : Ptr → UInt8) :
    TxPoisonInvariant withdrawInsuranceHandler.read b index k noise :=
  growthReserve_poison_invariant withdrawInsuranceHandler.read b index full hLen
    (Percolator.Verify.AbstractVaultSpecs.payoutHandler_bounded Market.insuranceAuthOff
      Market.insuranceOff Dex.totalInsuranceOff false
      (by decide) (by decide) (by decide) _ hLen)
    k hkNd noise

theorem withdrawBuffer_growthReserve_invariant {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : VaultSlot → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (hLen : 9 ≤ ix.size)
    (k : Fin ms.length) (hkNd : b.nonDup k = true) (noise : Ptr → UInt8) :
    TxPoisonInvariant withdrawBufferHandler.read b index k noise :=
  growthReserve_poison_invariant withdrawBufferHandler.read b index full hLen
    (Percolator.Verify.AbstractVaultSpecs.payoutHandler_bounded Market.bufferAuthOff
      Market.bufferOff Dex.totalBufferOff false
      (by decide) (by decide) (by decide) _ hLen)
    k hkNd noise

theorem claimReward_growthReserve_invariant {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : VaultSlot → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (hLen : 9 ≤ ix.size)
    (k : Fin ms.length) (hkNd : b.nonDup k = true) (noise : Ptr → UInt8) :
    TxPoisonInvariant claimRewardHandler.read b index k noise :=
  growthReserve_poison_invariant claimRewardHandler.read b index full hLen
    (Percolator.Verify.AbstractVaultSpecs.payoutHandler_bounded Market.rewardRecipientOff
      Market.rewardAccruedOff Dex.totalRewardsOff true
      (by decide) (by decide) (by decide) _ hLen)
    k hkNd noise

theorem vetoProposal_growthReserve_invariant {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : Fin 4 → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (hLen : 1 ≤ ix.size)
    (k : Fin ms.length) (hkNd : b.nonDup k = true) (noise : Ptr → UInt8) :
    TxPoisonInvariant vetoProposalHandler.toUpdateNEv.read b index k noise :=
  growthReserve_poison_invariant vetoProposalHandler.toUpdateNEv.read b index full hLen
    (Percolator.Governance.Proofs.vetoProposalHandler_bounded _ hLen) k hkNd noise

theorem insuranceWithdraw_growthReserve_invariant (kind : UInt8) {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : Percolator.InsuranceModule.WithdrawPos → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (hLen : 9 ≤ ix.size)
    (k : Fin ms.length) (hkNd : b.nonDup k = true) (noise : Ptr → UInt8) :
    TxPoisonInvariant (Percolator.InsuranceModule.withdrawAction kind).read b index k noise :=
  growthReserve_poison_invariant (Percolator.InsuranceModule.withdrawAction kind).read b index full
    hLen (Percolator.Verify.PromiseInsBufDelayedExitFwd.withdraw_bounded kind _ hLen) k hkNd noise

theorem insuranceRequest_growthReserve_invariant (kind : UInt8) {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : Percolator.InsuranceModule.Pos → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (hLen : 9 ≤ ix.size)
    (k : Fin ms.length) (hkNd : b.nonDup k = true) (noise : Ptr → UInt8) :
    TxPoisonInvariant (Percolator.InsuranceModule.requestAction kind).read b index k noise :=
  growthReserve_poison_invariant (Percolator.InsuranceModule.requestAction kind).read b index full
    hLen (Percolator.Verify.PromiseInsBufDelayedExitFwd.request_bounded kind _ hLen) k hkNd noise

theorem insuranceClose_growthReserve_invariant {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : Percolator.InsuranceModule.ClosePos → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (hLen : 1 ≤ ix.size)
    (k : Fin ms.length) (hkNd : b.nonDup k = true) (noise : Ptr → UInt8) :
    TxPoisonInvariant Percolator.InsuranceModule.closeAction.read b index k noise :=
  growthReserve_poison_invariant Percolator.InsuranceModule.closeAction.read b index full
    hLen (Percolator.Verify.PromiseInsBufDelayedExitFwd.close_bounded _ hLen) k hkNd noise

theorem vaultWithdraw_growthReserve_invariant (n : UInt64) {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : Percolator.PercolatorVault.WithdrawPos → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (hLen : 9 ≤ ix.size)
    (k : Fin ms.length) (hkNd : b.nonDup k = true) (noise : Ptr → UInt8) :
    TxPoisonInvariant (Percolator.PercolatorVault.withdrawAction n).read b index k noise :=
  growthReserve_poison_invariant (Percolator.PercolatorVault.withdrawAction n).read b index full
    hLen (Percolator.Verify.PromiseVaultPayFwd.withdrawVault_bounded n _ hLen) k hkNd noise

theorem vaultRequest_growthReserve_invariant {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : Percolator.PercolatorVault.RequestPos → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (hLen : 9 ≤ ix.size)
    (k : Fin ms.length) (hkNd : b.nonDup k = true) (noise : Ptr → UInt8) :
    TxPoisonInvariant Percolator.PercolatorVault.requestAction.read b index k noise :=
  growthReserve_poison_invariant Percolator.PercolatorVault.requestAction.read b index full hLen
    (Percolator.Verify.PromiseVaultDelayedExitFwd.requestWithdrawVault_bounded _ hLen) k hkNd noise

theorem vaultCancel_growthReserve_invariant {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : Percolator.PercolatorVault.CancelPos → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (hLen : 1 ≤ ix.size)
    (k : Fin ms.length) (hkNd : b.nonDup k = true) (noise : Ptr → UInt8) :
    TxPoisonInvariant Percolator.PercolatorVault.cancelAction.read b index k noise :=
  growthReserve_poison_invariant Percolator.PercolatorVault.cancelAction.read b index full hLen
    (Percolator.Verify.PromiseVaultDelayedExitFwd.cancelWithdrawVault_bounded _ hLen) k hkNd noise

/-! ### 3. Standalone `#235` Guard-Pattern `StrictDataReadSafe` Models Under `Simd0460.StrictM`

Each theorem below models the exact `dataLen` guard and subsequent read offset/width of a `#235`
site directly in `Simd0460.StrictM` (guard-pattern model, not direct `SolanaM → StrictM` compiler
correspondence). -/

/-- Guarded Core Op 19 (`CloseAccount`) magic check: checks `dlen == PflOff.size || dlen == Market.size`
    before reading `MAGIC_PORTFOLIO` / `MAGIC_MARKET` at offset 0. -/
def strictCoreOp19MagicGuard (target : AccountView) : StrictM UInt32 := do
  let dlen ← StrictM.dataLen target
  StrictM.require (dlen == PflOff.size || dlen == Market.size) Err.invalidAccountData
  StrictM.loadU32 (AccountView.dataPtr target) PortfolioHeader.magicOff

/-- Core Op 19 (`CloseAccount`): unconditionally `StrictDataReadSafe` on every `serializeTx`,
    and cleanly rejects any short/wrong-sized account with `Err.invalidAccountData`. -/
theorem core_op19_closeAccount_strictDataReadSafe {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (k : Fin ms.length) (hkNd : b.nonDup k = true)
    (delta : Int := 0) :
    let st := StrictState.ofSerializeTx c ms sg ix pid delta
    StrictDataReadSafe (strictCoreOp19MagicGuard (b.slotPtr k)) st ∧
    ((b.acct k).data.size ≠ PflOff.size.toNat → (b.acct k).data.size ≠ Market.size.toNat →
      (b.acct k).data.size < 2 ^ 64 →
      strictCoreOp19MagicGuard (b.slotPtr k) st = .err (.programError Err.invalidAccountData) st) := by
  have hDec := StrictDecodes.ofTxSlotBundle b (fun _ : Unit => k) (fun _ => hkNd) (Nat.zero_le _) delta
  have hSz := hDec.size ()
  change StrictM.dataLen (b.slotPtr k) (StrictState.ofSerializeTx c ms sg ix pid delta) =
    .ok (UInt64.ofNat (b.acct k).data.size) (StrictState.ofSerializeTx c ms sg ix pid delta) at hSz
  constructor
  · by_cases hOk : ((UInt64.ofNat (b.acct k).data.size == PflOff.size) ||
        (UInt64.ofNat (b.acct k).data.size == Market.size)) = true
    · have hGe4 : 4 ≤ (UInt64.ofNat (b.acct k).data.size).toNat := by
        rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hOk
        rcases hOk with hEq | hEq
        · rw [hEq]
          decide
        · rw [hEq]
          decide
      have hFits : Query.Fits (Query.inputs c ms sg ix pid (fun _ : Unit => k)) ()
          PortfolioHeader.magicOff 4 := by
        unfold Query.Fits AccountRegion.fits
        change PortfolioHeader.magicOff.toNat + 4 ≤ (UInt64.ofNat (b.acct k).data.size).toNat
        exact hGe4
      refine strictDataReadSafe_of_ok (v := byteArrayReadU32 (b.acct k).data PortfolioHeader.magicOff.toNat)
        (st' := StrictState.ofSerializeTx c ms sg ix pid delta) ?_
      simp only [strictCoreOp19MagicGuard, Bind.bind, StrictM.bind, hSz, StrictM.require, hOk,
        ↓reduceIte, StrictM.pure]
      exact hDec.tag () PortfolioHeader.magicOff hFits
    · have hFalse : ((UInt64.ofNat (b.acct k).data.size == PflOff.size) ||
          (UInt64.ofNat (b.acct k).data.size == Market.size)) = false := Bool.eq_false_iff.mpr hOk
      refine strictDataReadSafe_of_programError (code := Err.invalidAccountData)
        (st' := StrictState.ofSerializeTx c ms sg ix pid delta) ?_
      simp only [strictCoreOp19MagicGuard, Bind.bind, StrictM.bind, hSz, StrictM.require, hFalse,
        Bool.false_eq_true, ↓reduceIte, StrictM.fail]
  · intro hNeP hNeM hLt64
    have hFalse : ((UInt64.ofNat (b.acct k).data.size == PflOff.size) ||
        (UInt64.ofNat (b.acct k).data.size == Market.size)) = false := by
      rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
      constructor
      · intro hEq
        have hNat := congrArg UInt64.toNat hEq
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt64] at hNat
        exact hNeP hNat
      · intro hEq
        have hNat := congrArg UInt64.toNat hEq
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt64] at hNat
        exact hNeM hNat
    simp only [strictCoreOp19MagicGuard, Bind.bind, StrictM.bind, hSz, StrictM.require, hFalse,
      Bool.false_eq_true, ↓reduceIte, StrictM.fail]

/-- Vault Op 3 (`WithdrawVault`): `vaultPfl` (`dataLen == PflOff.size`) before `totalIm` load. -/
theorem vault_op3_withdraw_vaultPfl_strictDataReadSafe {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (k : Fin ms.length) (hkNd : b.nonDup k = true)
    (delta : Int := 0) :
    let st := StrictState.ofSerializeTx c ms sg ix pid delta
    StrictDataReadSafe
      (strictSizeEqWord (b.slotPtr k) PflOff.size PflOff.totalIm Err.invalidAccountData) st ∧
    ((b.acct k).data.size ≠ PflOff.size.toNat → (b.acct k).data.size < 2 ^ 64 →
      strictSizeEqWord (b.slotPtr k) PflOff.size PflOff.totalIm Err.invalidAccountData st =
        .err (.programError Err.invalidAccountData) st) :=
  strictSizeEqWord_safe b k hkNd PflOff.size PflOff.totalIm Err.invalidAccountData (by decide) delta

/-- Vault Op 4 (`TakeoverLiquidate`): `vaultFeeTok` (`dataLen >= 165`) before SPL `amount` load. -/
theorem vault_op4_takeover_feeTok_strictDataReadSafe {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (k : Fin ms.length) (hkNd : b.nonDup k = true)
    (delta : Int := 0) :
    let st := StrictState.ofSerializeTx c ms sg ix pid delta
    StrictDataReadSafe
      (strictSizeGeWord (b.slotPtr k) 165 64 Percolator.PercolatorVault.VErr.feeTokBad) st ∧
    ((b.acct k).data.size < 165 →
      strictSizeGeWord (b.slotPtr k) 165 64 Percolator.PercolatorVault.VErr.feeTokBad st =
        .err (.programError Percolator.PercolatorVault.VErr.feeTokBad) st) :=
  strictSizeGeWord_safe b k hkNd 165 64 Percolator.PercolatorVault.VErr.feeTokBad (by decide) delta

/-- Vault Op 9 (`SettleMaturedWithdrawVault`) guard-pattern model: `dex` (`dataLen == Dex.size`)
    before 32-byte `DexOff.quoteMint` (`Dex.quoteMintOff`, offset 8) load
    (`PercolatorVault.lean:2171-2172`). -/
theorem vault_op9_settleMatured_dex_strictDataReadSafe {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (k : Fin ms.length) (hkNd : b.nonDup k = true)
    (delta : Int := 0) :
    let st := StrictState.ofSerializeTx c ms sg ix pid delta
    StrictDataReadSafe
      (strictSizeEqPubkey (b.slotPtr k) Dex.size Dex.quoteMintOff Err.invalidAccountData) st ∧
    ((b.acct k).data.size ≠ Dex.size.toNat → (b.acct k).data.size < 2 ^ 64 →
      strictSizeEqPubkey (b.slotPtr k) Dex.size Dex.quoteMintOff Err.invalidAccountData st =
        .err (.programError Err.invalidAccountData) st) :=
  strictSizeEqPubkey_safe b k hkNd Dex.size Dex.quoteMintOff Err.invalidAccountData (by decide) delta

/-- Vault Op 9 (`SettleMaturedWithdrawVault`) guard-pattern model: `vaultPfl`
    (`dataLen == PflOff.size`) before `PflOff.totalIm` load (`PercolatorVault.lean:2176-2177`). -/
theorem vault_op9_settleMatured_vaultPfl_strictDataReadSafe {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (k : Fin ms.length) (hkNd : b.nonDup k = true)
    (delta : Int := 0) :
    let st := StrictState.ofSerializeTx c ms sg ix pid delta
    StrictDataReadSafe
      (strictSizeEqWord (b.slotPtr k) PflOff.size PflOff.totalIm Err.invalidAccountData) st ∧
    ((b.acct k).data.size ≠ PflOff.size.toNat → (b.acct k).data.size < 2 ^ 64 →
      strictSizeEqWord (b.slotPtr k) PflOff.size PflOff.totalIm Err.invalidAccountData st =
        .err (.programError Err.invalidAccountData) st) :=
  strictSizeEqWord_safe b k hkNd PflOff.size PflOff.totalIm Err.invalidAccountData (by decide) delta

/-- Reward Op 2 (`SubmitBid`) guard-pattern model: `targetEscrow` (`dataLen >= 165`) before
    SPL `amount` load at offset 64. -/
theorem reward_op2_submitBid_targetEscrow_strictDataReadSafe {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (k : Fin ms.length) (hkNd : b.nonDup k = true)
    (delta : Int := 0) :
    let st := StrictState.ofSerializeTx c ms sg ix pid delta
    StrictDataReadSafe
      (strictSizeGeWord (b.slotPtr k) 165 64 Percolator.RewardModule.RErr.vaultMismatch) st ∧
    ((b.acct k).data.size < 165 →
      strictSizeGeWord (b.slotPtr k) 165 64 Percolator.RewardModule.RErr.vaultMismatch st =
        .err (.programError Percolator.RewardModule.RErr.vaultMismatch) st) :=
  strictSizeGeWord_safe b k hkNd 165 64 Percolator.RewardModule.RErr.vaultMismatch (by decide) delta

/-- Insurance `checkInsPool` guard-pattern model (`InsuranceModule.lean:234, 773`): `pool`
    (`dataLen >= InsPoolOff.size`) before `InsPoolOff.totalShares` load. -/
theorem insurance_pool_strictDataReadSafe {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (kPool : Fin ms.length)
    (hkPool : b.nonDup kPool = true) (delta : Int := 0) :
    let st := StrictState.ofSerializeTx c ms sg ix pid delta
    StrictDataReadSafe
      (strictSizeGeWord (b.slotPtr kPool) Percolator.InsuranceModule.InsPoolOff.size
        Percolator.InsuranceModule.InsPoolOff.totalShares Err.invalidAccountData) st ∧
    ((b.acct kPool).data.size < Percolator.InsuranceModule.InsPoolOff.size.toNat →
      strictSizeGeWord (b.slotPtr kPool) Percolator.InsuranceModule.InsPoolOff.size
        Percolator.InsuranceModule.InsPoolOff.totalShares Err.invalidAccountData st =
        .err (.programError Err.invalidAccountData) st) :=
  strictSizeGeWord_safe b kPool hkPool Percolator.InsuranceModule.InsPoolOff.size
    Percolator.InsuranceModule.InsPoolOff.totalShares Err.invalidAccountData (by decide) delta

/-! ### 4. Distinguishing Unguarded-vs-Guarded Witness Under `Simd0460.StrictM` -/

private def witSlot : Ptr := ACC_MEM_LO + 8
private def witData : Ptr := AccountView.dataPtr witSlot

private def witShortState : StrictState :=
  { svm := SvmState.empty.writeU64 (witSlot + ABI.accDataLenOffset) 7
    regions := [(witData, ⟨7, 7 + ABI.maxPermittedDataIncrease.toNat, false, 0⟩)] }

private def witFullState : StrictState :=
  { svm := (SvmState.empty.writeU64 (witSlot + ABI.accDataLenOffset) 165).writeU64 (witData + 64) 42
    regions := [(witData, ⟨165, 165 + ABI.maxPermittedDataIncrease.toNat, false, 0⟩)] }

/-- Concrete SIMD-0460 distinguishing witness on a short-but-nonzero 7-byte account vs a valid
    165-byte SPL account:
    1. Unguarded SPL balance load (`offset = 64`, 8B) on the 7B account faults with
       `StrictError.accessViolation` (`¬ StrictDataReadSafe`).
    2. Unguarded word-0 load (`offset = 0`, 8B, straddling `dataLen = 7`) ALSO faults with
       `StrictError.accessViolation` (`¬ StrictDataReadSafe`).
    3. Guarded Percolator SPL load (`strictSizeGeWord`, `minSz = 165`) returns a clean
       `StrictError.programError RErr.vaultMismatch` (`StrictDataReadSafe`).
    4. Guarded Percolator `vaultPfl` load (`strictSizeEqWord`, `sz = PflOff.size`) returns a clean
       `StrictError.programError Err.invalidAccountData` (`StrictDataReadSafe`).
    5. On a valid 165-byte SPL account, the guarded SPL load succeeds with `.ok 42`
       (`StrictDataReadSafe`). -/
theorem simd0460_unguarded_faults_guarded_safe :
    (StrictM.loadU64 witData 64 witShortState = .err .accessViolation witShortState ∧
      ¬ StrictDataReadSafe (StrictM.loadU64 witData 64) witShortState) ∧
    (StrictM.loadU64 witData 0 witShortState = .err .accessViolation witShortState ∧
      ¬ StrictDataReadSafe (StrictM.loadU64 witData 0) witShortState) ∧
    (strictSizeGeWord witSlot 165 64 Percolator.RewardModule.RErr.vaultMismatch witShortState =
        .err (.programError Percolator.RewardModule.RErr.vaultMismatch) witShortState ∧
      StrictDataReadSafe
        (strictSizeGeWord witSlot 165 64 Percolator.RewardModule.RErr.vaultMismatch) witShortState) ∧
    (strictSizeEqWord witSlot PflOff.size PflOff.totalIm Err.invalidAccountData witShortState =
        .err (.programError Err.invalidAccountData) witShortState ∧
      StrictDataReadSafe
        (strictSizeEqWord witSlot PflOff.size PflOff.totalIm Err.invalidAccountData) witShortState) ∧
    (strictSizeGeWord witSlot 165 64 Percolator.RewardModule.RErr.vaultMismatch witFullState =
        .ok 42 witFullState ∧
      StrictDataReadSafe
        (strictSizeGeWord witSlot 165 64 Percolator.RewardModule.RErr.vaultMismatch) witFullState) := by
  have hFault64 : StrictM.loadU64 witData 64 witShortState = .err .accessViolation witShortState :=
    loadU64_accessViolation_of_past_end (List.mem_singleton_self _) (by decide) (by decide) (by decide)
  have hFault0 : StrictM.loadU64 witData 0 witShortState = .err .accessViolation witShortState :=
    loadU64_accessViolation_of_past_end (List.mem_singleton_self _) (by decide) (by decide) (by decide)
  have hCanShort : witShortState.canRead (witSlot + ABI.accDataLenOffset) 8 = true := by decide
  have hRdShort : witShortState.svm.readU64 (witSlot + ABI.accDataLenOffset) = 7 :=
    SvmState.readU64_writeU64_same SvmState.empty (witSlot + ABI.accDataLenOffset) 7
  have hGuardSpl : strictSizeGeWord witSlot 165 64 Percolator.RewardModule.RErr.vaultMismatch
      witShortState = .err (.programError Percolator.RewardModule.RErr.vaultMismatch) witShortState := by
    simp only [strictSizeGeWord, StrictM.dataLen, StrictM.loadWith, Bind.bind, StrictM.bind,
      hCanShort, ↓reduceIte, hRdShort, StrictM.require]
    rfl
  have hGuardPfl : strictSizeEqWord witSlot PflOff.size PflOff.totalIm Err.invalidAccountData
      witShortState = .err (.programError Err.invalidAccountData) witShortState := by
    simp only [strictSizeEqWord, StrictM.dataLen, StrictM.loadWith, Bind.bind, StrictM.bind,
      hCanShort, ↓reduceIte, hRdShort, StrictM.require]
    rfl
  have hCanFullHdr : witFullState.canRead (witSlot + ABI.accDataLenOffset) 8 = true := by decide
  have hCanFullDat : witFullState.canRead (witData + 64) 8 = true := by decide
  have hRdFullLen : witFullState.svm.readU64 (witSlot + ABI.accDataLenOffset) = 165 := by decide
  have hRdFullVal : witFullState.svm.readU64 (witData + 64) = 42 :=
    SvmState.readU64_writeU64_same
      (SvmState.empty.writeU64 (witSlot + ABI.accDataLenOffset) 165) (witData + 64) 42
  have hFullOk : strictSizeGeWord witSlot 165 64 Percolator.RewardModule.RErr.vaultMismatch
      witFullState = .ok 42 witFullState := by
    simp only [strictSizeGeWord, StrictM.dataLen, StrictM.loadU64, StrictM.loadWith,
      Bind.bind, StrictM.bind, hCanFullHdr, ↓reduceIte, hRdFullLen, StrictM.require]
    change (if witFullState.canRead (witData + 64) 8 then
      StrictStep.ok (witFullState.svm.readU64 (witData + 64)) witFullState
      else StrictStep.err .accessViolation witFullState) = StrictStep.ok 42 witFullState
    rw [hCanFullDat, hRdFullVal]
    rfl
  exact ⟨⟨hFault64, not_strictDataReadSafe_of_accessViolation hFault64⟩,
    ⟨hFault0, not_strictDataReadSafe_of_accessViolation hFault0⟩,
    ⟨hGuardSpl, strictDataReadSafe_of_programError hGuardSpl⟩,
    ⟨hGuardPfl, strictDataReadSafe_of_programError hGuardPfl⟩,
    ⟨hFullOk, strictDataReadSafe_of_ok hFullOk⟩⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.Simd0460Safety."

end Percolator.Verify.Simd0460Safety
