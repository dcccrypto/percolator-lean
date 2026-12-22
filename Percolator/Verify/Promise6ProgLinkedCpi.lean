/-
  Percolator.Verify.Promise6ProgLinkedCpi — Real 2-level linked Core-CPI companion semantics &
  Core C13 + depositor-claim preservation over compiled `InsuranceModule.dispatch → Core.dispatch → SPL`
  (ZERO `CoreRely` premise, #220 Stage 2 / #176 M10).
-/
import Percolator.Verify.Promise6ProgCompanionCpi
import Percolator.Verify.PromiseLinkedCoreCpi
import Percolator.Verify.PromiseInsBufWithdrawCpi
import Percolator.Core.Audit.Ledger

set_option autoImplicit false
namespace Percolator.Verify.Promise6ProgLinkedCpi

open LeanSVM LeanSVM.Verify LeanSVM.Verify.OpContractAuto LeanSVM.Verify.CalleeLinkDepth
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.HandlerCpiWriteback LeanSVM.Verify.ExitViewAuto
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Verify.TypedChainComposition Percolator.Verify.Promise6ProgRg
open Percolator.Verify.Promise6ProgCompanionCpi Percolator.Verify.PromiseLinkedCoreCpi
open Percolator.Verify.PromiseInsBufWithdrawCpi Percolator.Verify.PromiseCoreDebitFwd
open Percolator.Verify.PromiseInsBufDelayedExitFwd Percolator.Verify.PromiseInsBufWithdrawFwd
open Percolator.Verify.PromiseDelayedExitFwdKit Percolator.InsuranceModule

/-! ## 1. `TypedWorld.Inv` implies Core C13 (`dexBucketVaultSolvent`) -/

/-- Every `TypedWorld` invariant state satisfies Core Audit C13 (`dexBucketVaultSolvent`),
    establishing exact-`Nat` 5-bucket conservation `C + I + R + F + B = vaultBalance ≤ SPL(vault)`. -/
theorem typedWorld_inv_implies_c13 {w : TypedWorld} {c : Chain} (hInv : w.Inv c) :
    dexBucketVaultSolvent c w.progId w.dexKey w.vaultKey := by
  obtain ⟨dA, vA, hD, ⟨hDOwn, hDSz, hDMag⟩, hVPda, hCon, hV, ⟨hVOwn, hVSz, hVSt⟩,
    hVMint, hVSpOwn, hVDel, hVClose, hVLe, -, -⟩ := hInv
  have hSum : dexBucketSum (Dex.readBytes dA.data) = (Dex.readBytes dA.data).vaultBalance.toNat := hCon
  exact ⟨dA, vA, hD, hDOwn, hDSz, hDMag, hVPda, hSum, hV, hVOwn, hVSz, hVSt,
    hVMint, hVSpOwn, hVDel, hVClose, hVLe, hSum ▸ hVLe⟩

/-! ## 2. Purely pre-state linked Core-CPI admission & compiled `InsuranceModule` Op 2 → `Core.dispatch` step -/

/-- **Purely pre-state** linked Core-CPI admission for `InsuranceModule` Op 2 (`Withdraw`) invoking
    real compiled `Percolator.Core.dispatch` (Ops 9/25 `WithdrawInsurance`/`WithdrawBuffer`) →
    SPL Token v1 (**ZERO `CoreRely` premise, ZERO existential post-state decomposition assumption!**).
    Requires only pre-state account/PDA/funding/distinctness facts, `linked = [pubkeyToBytes w.progId]`,
    and `hCpi = linkedCore reg (d + 1) fb (pid :: stack) linked` registered to `Percolator.Core.dispatch`. -/
def LinkedInsWithdrawPre (w : TypedWorld) (pid : Pubkey) : TxPred :=
  fun c ms sg ix hCpi linked =>
    ∃ (pool receipt owner mkt dest mint tok : Pubkey) (sh : WithdrawShape)
      (reg : ProgramRegistry) (d : Nat) (fb : VerifyCpiFullHandler) (stack : List Pubkey)
      (S : StrictInput.Prefix 10 c
        (PromiseInsBufDelayedExitFwd.withdrawMetas pool receipt owner w.dexKey mkt dest mint
          w.vaultKey tok w.progId sh) sg ix pid),
      pid ≠ w.progId ∧ pid ≠ Pubkey.zero ∧ pid ≠ splTokenProgId ∧
      w.progId ≠ splTokenProgId ∧
      ms = PromiseInsBufDelayedExitFwd.withdrawMetas pool receipt owner w.dexKey mkt dest mint
        w.vaultKey tok w.progId sh ∧
      linked = [pubkeyToBytes w.progId] ∧
      hCpi = linkedCore reg (d + 1) fb (pid :: stack) linked ∧
      byteArrayRead ix 0 = 2 ∧
      (withdrawLocalContract c pid pool receipt owner w.dexKey mkt dest mint w.vaultKey tok
        w.progId sg ix sh).Enabled (fun _ _ => False)
        ⟨pid, ms, sg⟩ c.acctOrEmpty ∧
      0 < withdrawPayout c pool receipt mkt ix ∧
      LedgerFunds c ∧
      CoreLedger (bundle10 S) stack linked (withdrawPayout c pool receipt mkt ix) ∧
      Registered w.progId reg fb pid stack

/-! ## 4. Disjoint-patch preservation for `Dex` (C13) and `Market` (`MktGlobalInv`) -/

private theorem byteArrayReadU8_patch_disjoint {ba : ByteArray} {off : Nat} {val : UInt64} {q : Nat}
    (hFit : q < ba.size) (hDisj : q + 1 ≤ off ∨ off + 8 ≤ q) :
    byteArrayRead (patch ba off (u64ToLeBytes val)) q = byteArrayRead ba q := by
  have hLen8 : (u64ToLeBytes val).length = 8 := rfl
  rw [patch_byte hFit]
  rcases hDisj with hL | hR
  · rw [ite_eq_right (by omega)]
    simp [byteArrayRead, hFit]
  · rw [ite_eq_left (by omega), List.getElem?_eq_none (by omega), Option.getD_none]
    simp [byteArrayRead, hFit]

private theorem byteArrayReadU16_patch_disjoint {ba : ByteArray} {off : Nat} {val : UInt64} {q : Nat}
    (hFit : q + 2 ≤ ba.size) (hDisj : q + 2 ≤ off ∨ off + 8 ≤ q) :
    byteArrayReadU16 (patch ba off (u64ToLeBytes val)) q = byteArrayReadU16 ba q := by
  have h0 := byteArrayReadU8_patch_disjoint (ba := ba) (off := off) (val := val) (q := q) (by omega) (by omega)
  have h1 := byteArrayReadU8_patch_disjoint (ba := ba) (off := off) (val := val) (q := q + 1) (by omega) (by omega)
  unfold byteArrayReadU16
  rw [h0, h1]

private theorem byteArrayReadU32_patch_disjoint {ba : ByteArray} {off : Nat} {val : UInt64} {q : Nat}
    (hFit : q + 4 ≤ ba.size) (hDisj : q + 4 ≤ off ∨ off + 8 ≤ q) :
    byteArrayReadU32 (patch ba off (u64ToLeBytes val)) q = byteArrayReadU32 ba q := by
  have h0 := byteArrayReadU8_patch_disjoint (ba := ba) (off := off) (val := val) (q := q) (by omega) (by omega)
  have h1 := byteArrayReadU8_patch_disjoint (ba := ba) (off := off) (val := val) (q := q + 1) (by omega) (by omega)
  have h2 := byteArrayReadU8_patch_disjoint (ba := ba) (off := off) (val := val) (q := q + 2) (by omega) (by omega)
  have h3 := byteArrayReadU8_patch_disjoint (ba := ba) (off := off) (val := val) (q := q + 3) (by omega) (by omega)
  unfold byteArrayReadU32
  rw [h0, h1, h2, h3]

private theorem byteArrayReadPubkey_patch_disjoint {ba : ByteArray} {off : Nat} {val : UInt64} {q : Nat}
    (hFit : q + 32 ≤ ba.size) (hDisj : q + 32 ≤ off ∨ off + 8 ≤ q) :
    byteArrayReadPubkey (patch ba off (u64ToLeBytes val)) q = byteArrayReadPubkey ba q := by
  unfold byteArrayReadPubkey
  have h0 := byteArrayReadU64_patch_disjoint (ba := ba) (off := off) (v := val) (p := q) (by omega) (by omega)
  have h1 := byteArrayReadU64_patch_disjoint (ba := ba) (off := off) (v := val) (p := q + 8) (by omega) (by omega)
  have h2 := byteArrayReadU64_patch_disjoint (ba := ba) (off := off) (v := val) (p := q + 16) (by omega) (by omega)
  have h3 := byteArrayReadU64_patch_disjoint (ba := ba) (off := off) (v := val) (p := q + 24) (by omega) (by omega)
  rw [h0, h1, h2, h3]

private theorem patch_dex_preserves_c13 {dA : ChainAcct} {k : UInt8} {pay : UInt64}
    (hSz : dA.data.size = Dex.size.toNat)
    (hCon : dexBucketSum (Dex.readBytes dA.data) = (Dex.readBytes dA.data).vaultBalance.toNat)
    (hPayBkt : pay.toNat ≤ (byteArrayReadU64 dA.data (PromiseCoreDebitFwd.bucket k).total.toNat).toNat)
    (hPayBal : pay.toNat ≤ (Dex.readBytes dA.data).vaultBalance.toNat) :
    let bkt := PromiseCoreDebitFwd.bucket k
    let ba1 := patch dA.data bkt.total.toNat (u64ToLeBytes (byteArrayReadU64 dA.data bkt.total.toNat - pay))
    let ba2 := patch ba1 Dex.vaultBalanceOff.toNat
      (u64ToLeBytes (byteArrayReadU64 dA.data Dex.vaultBalanceOff.toNat - pay))
    ba2.size = Dex.size.toNat ∧
    (Dex.readBytes ba2).magic = (Dex.readBytes dA.data).magic ∧
    (Dex.readBytes ba2).quoteMint = (Dex.readBytes dA.data).quoteMint ∧
    (Dex.readBytes ba2).vaultPda = (Dex.readBytes dA.data).vaultPda ∧
    (Dex.readBytes ba2).vaultBalance = (Dex.readBytes dA.data).vaultBalance - pay ∧
    dexBucketSum (Dex.readBytes ba2) = (Dex.readBytes ba2).vaultBalance.toNat ∧
    (Dex.readBytes ba2).totalCapital = (Dex.readBytes dA.data).totalCapital ∧
    (Dex.readBytes ba2).totalResidual = (Dex.readBytes dA.data).totalResidual ∧
    (Dex.readBytes ba2).totalRewards = (Dex.readBytes dA.data).totalRewards ∧
    ((pay.toNat ≤ (Dex.readBytes dA.data).totalInsurance.toNat ∧
      (Dex.readBytes ba2).totalInsurance.toNat =
        (Dex.readBytes dA.data).totalInsurance.toNat - pay.toNat ∧
      (Dex.readBytes ba2).totalBuffer = (Dex.readBytes dA.data).totalBuffer) ∨
     (pay.toNat ≤ (Dex.readBytes dA.data).totalBuffer.toNat ∧
      (Dex.readBytes ba2).totalBuffer.toNat =
        (Dex.readBytes dA.data).totalBuffer.toNat - pay.toNat ∧
      (Dex.readBytes ba2).totalInsurance = (Dex.readBytes dA.data).totalInsurance)) := by
  intro bkt ba1 ba2
  have hSz1 : ba1.size = Dex.size.toNat := (patch_size ..).trans hSz
  have hSz2 : ba2.size = Dex.size.toNat := (patch_size ..).trans hSz1
  have hOffCases : bkt.total = Dex.totalInsuranceOff ∨ bkt.total = Dex.totalBufferOff := by
    dsimp only [bkt, PromiseCoreDebitFwd.bucket]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hU64 : ∀ q : UInt64, q.toNat + 8 ≤ Dex.size.toNat →
      (q.toNat + 8 ≤ Dex.vaultBalanceOff.toNat ∨ Dex.vaultBalanceOff.toNat + 8 ≤ q.toNat) →
      (q.toNat + 8 ≤ Dex.totalInsuranceOff.toNat ∨ Dex.totalInsuranceOff.toNat + 8 ≤ q.toNat) →
      (q.toNat + 8 ≤ Dex.totalBufferOff.toNat ∨ Dex.totalBufferOff.toNat + 8 ≤ q.toNat) →
      byteArrayReadU64 ba2 q.toNat = byteArrayReadU64 dA.data q.toNat := fun q hf hv hi hb =>
    (byteArrayReadU64_patch_disjoint (hSz1 ▸ hf) hv).trans
      (byteArrayReadU64_patch_disjoint (hSz ▸ hf) (hOffCases.elim (· ▸ hi) (· ▸ hb)))
  have hMag : (Dex.readBytes ba2).magic = (Dex.readBytes dA.data).magic :=
    (byteArrayReadU32_patch_disjoint (hSz1 ▸ (by decide)) (by decide)).trans
      (byteArrayReadU32_patch_disjoint (hSz ▸ (by decide))
        (hOffCases.elim (fun h => h ▸ (by decide)) (fun h => h ▸ (by decide))))
  have hQM : (Dex.readBytes ba2).quoteMint = (Dex.readBytes dA.data).quoteMint :=
    (byteArrayReadPubkey_patch_disjoint (hSz1 ▸ (by decide)) (by decide)).trans
      (byteArrayReadPubkey_patch_disjoint (hSz ▸ (by decide))
        (hOffCases.elim (fun h => h ▸ (by decide)) (fun h => h ▸ (by decide))))
  have hVP : (Dex.readBytes ba2).vaultPda = (Dex.readBytes dA.data).vaultPda :=
    (byteArrayReadPubkey_patch_disjoint (hSz1 ▸ (by decide)) (by decide)).trans
      (byteArrayReadPubkey_patch_disjoint (hSz ▸ (by decide))
        (hOffCases.elim (fun h => h ▸ (by decide)) (fun h => h ▸ (by decide))))
  have hBal2 : (Dex.readBytes ba2).vaultBalance = (Dex.readBytes dA.data).vaultBalance - pay :=
    Contract.byteArrayReadU64_patch_u64 (hSz1 ▸ (by decide))
  have hCap : (Dex.readBytes ba2).totalCapital = (Dex.readBytes dA.data).totalCapital :=
    hU64 Dex.totalCapitalOff (by decide) (by decide) (by decide) (by decide)
  have hRes : (Dex.readBytes ba2).totalResidual = (Dex.readBytes dA.data).totalResidual :=
    hU64 Dex.totalResidualOff (by decide) (by decide) (by decide) (by decide)
  have hRew : (Dex.readBytes ba2).totalRewards = (Dex.readBytes dA.data).totalRewards :=
    hU64 Dex.totalRewardsOff (by decide) (by decide) (by decide) (by decide)
  have hSumAndBkt :
      dexBucketSum (Dex.readBytes ba2) = (Dex.readBytes ba2).vaultBalance.toNat ∧
      ((pay.toNat ≤ (Dex.readBytes dA.data).totalInsurance.toNat ∧
        (Dex.readBytes ba2).totalInsurance.toNat =
          (Dex.readBytes dA.data).totalInsurance.toNat - pay.toNat ∧
        (Dex.readBytes ba2).totalBuffer = (Dex.readBytes dA.data).totalBuffer) ∨
       (pay.toNat ≤ (Dex.readBytes dA.data).totalBuffer.toNat ∧
        (Dex.readBytes ba2).totalBuffer.toNat =
          (Dex.readBytes dA.data).totalBuffer.toNat - pay.toNat ∧
        (Dex.readBytes ba2).totalInsurance = (Dex.readBytes dA.data).totalInsurance)) := by
    unfold dexBucketSum at hCon ⊢
    rw [hCap, hRes, hRew, hBal2, MathAuto.toNat_sub_eq hPayBal]
    rcases hOffCases with h | h
    · have hIns2 : (Dex.readBytes ba2).totalInsurance = (Dex.readBytes dA.data).totalInsurance - pay := by
        change byteArrayReadU64 ba2 Dex.totalInsuranceOff.toNat =
          byteArrayReadU64 dA.data Dex.totalInsuranceOff.toNat - pay
        rw [byteArrayReadU64_patch_disjoint (hSz1 ▸ (by decide)) (by decide)]
        simpa only [ba1, h] using Contract.byteArrayReadU64_patch_u64 (hSz ▸ (by decide))
      have hBuf2 : (Dex.readBytes ba2).totalBuffer = (Dex.readBytes dA.data).totalBuffer :=
        (byteArrayReadU64_patch_disjoint (hSz1 ▸ (by decide)) (by decide)).trans
          (byteArrayReadU64_patch_disjoint (hSz ▸ (by decide)) (h ▸ (by decide)))
      have hPayIns : pay.toNat ≤ (Dex.readBytes dA.data).totalInsurance.toNat := by
        rw [h] at hPayBkt
        simpa [Dex.readBytes] using hPayBkt
      have hInsN : (Dex.readBytes ba2).totalInsurance.toNat =
          (Dex.readBytes dA.data).totalInsurance.toNat - pay.toNat := by
        rw [hIns2, MathAuto.toNat_sub_eq hPayIns]
      exact ⟨by
        rw [hInsN, hBuf2]
        omega, Or.inl ⟨hPayIns, hInsN, hBuf2⟩⟩
    · have hIns2 : (Dex.readBytes ba2).totalInsurance = (Dex.readBytes dA.data).totalInsurance :=
        (byteArrayReadU64_patch_disjoint (hSz1 ▸ (by decide)) (by decide)).trans
          (byteArrayReadU64_patch_disjoint (hSz ▸ (by decide)) (h ▸ (by decide)))
      have hBuf2 : (Dex.readBytes ba2).totalBuffer = (Dex.readBytes dA.data).totalBuffer - pay := by
        change byteArrayReadU64 ba2 Dex.totalBufferOff.toNat =
          byteArrayReadU64 dA.data Dex.totalBufferOff.toNat - pay
        rw [byteArrayReadU64_patch_disjoint (hSz1 ▸ (by decide)) (by decide)]
        simpa only [ba1, h] using Contract.byteArrayReadU64_patch_u64 (hSz ▸ (by decide))
      have hPayBuf : pay.toNat ≤ (Dex.readBytes dA.data).totalBuffer.toNat := by
        rw [h] at hPayBkt
        simpa [Dex.readBytes] using hPayBkt
      have hBufN : (Dex.readBytes ba2).totalBuffer.toNat =
          (Dex.readBytes dA.data).totalBuffer.toNat - pay.toNat := by
        rw [hBuf2, MathAuto.toNat_sub_eq hPayBuf]
      exact ⟨by
        rw [hIns2, hBufN]
        omega, Or.inr ⟨hPayBuf, hBufN, hIns2⟩⟩
  exact ⟨hSz2, hMag, hQM, hVP, hBal2, hSumAndBkt.1, hCap, hRes, hRew, hSumAndBkt.2⟩

private theorem patch_mkt_preserves_mktGlobalInv {mA : ChainAcct} {k : UInt8} {val : UInt64}
    (hSz : mA.data.size = Market.size.toNat) :
    let ba := patch mA.data (PromiseCoreDebitFwd.bucket k).cash.toNat (u64ToLeBytes val)
    ba.size = Market.size.toNat ∧
    (Market.readBytes ba).magic = (Market.readBytes mA.data).magic ∧
    (Market.readBytes ba).dex = (Market.readBytes mA.data).dex ∧
    (MktGlobalInv (Market.readBytes mA.data) → MktGlobalInv (Market.readBytes ba)) := by
  intro ba
  have hOff : (PromiseCoreDebitFwd.bucket k).cash = Market.insuranceOff ∨
      (PromiseCoreDebitFwd.bucket k).cash = Market.bufferOff := by
    dsimp only [PromiseCoreDebitFwd.bucket]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hU64 : ∀ q : UInt64, q.toNat + 8 ≤ Market.size.toNat →
      (q.toNat + 8 ≤ Market.insuranceOff.toNat ∨ Market.insuranceOff.toNat + 8 ≤ q.toNat) →
      (q.toNat + 8 ≤ Market.bufferOff.toNat ∨ Market.bufferOff.toNat + 8 ≤ q.toNat) →
      byteArrayReadU64 ba q.toNat = byteArrayReadU64 mA.data q.toNat := fun q hf hi hb =>
    byteArrayReadU64_patch_disjoint (hSz ▸ hf) (hOff.elim (· ▸ hi) (· ▸ hb))
  have hMag : (Market.readBytes ba).magic = (Market.readBytes mA.data).magic := by
    change byteArrayReadU32 ba Market.magicOff.toNat = byteArrayReadU32 mA.data Market.magicOff.toNat
    exact byteArrayReadU32_patch_disjoint (by
      rw [hSz]
      decide) (hOff.elim (fun h => h ▸ (by decide)) (fun h => h ▸ (by decide)))
  have hDex : (Market.readBytes ba).dex = (Market.readBytes mA.data).dex := by
    change byteArrayReadPubkey ba Market.dexOff.toNat = byteArrayReadPubkey mA.data Market.dexOff.toNat
    exact byteArrayReadPubkey_patch_disjoint (by
      rw [hSz]
      decide) (hOff.elim (fun h => h ▸ (by decide)) (fun h => h ▸ (by decide)))
  have hSt : (Market.readBytes ba).status = (Market.readBytes mA.data).status := by
    change byteArrayRead ba Market.statusOff.toNat = byteArrayRead mA.data Market.statusOff.toNat
    exact byteArrayReadU8_patch_disjoint (by
      rw [hSz]
      decide) (hOff.elim (fun h => h ▸ (by decide)) (fun h => h ▸ (by decide)))
  have hMfb : (Market.readBytes ba).maxFrontBps = (Market.readBytes mA.data).maxFrontBps := by
    change byteArrayReadU16 ba Market.maxFrontBpsOff.toNat =
      byteArrayReadU16 mA.data Market.maxFrontBpsOff.toNat
    exact byteArrayReadU16_patch_disjoint (by
      rw [hSz]
      decide) (hOff.elim (fun h => h ▸ (by decide)) (fun h => h ▸ (by decide)))
  have hAdlL : (Market.readBytes ba).adlLong = (Market.readBytes mA.data).adlLong :=
    hU64 Market.adlLongOff (by decide) (by decide) (by decide)
  have hAdlS : (Market.readBytes ba).adlShort = (Market.readBytes mA.data).adlShort :=
    hU64 Market.adlShortOff (by decide) (by decide) (by decide)
  have hReal : (Market.readBytes ba).realizedPool = (Market.readBytes mA.data).realizedPool :=
    hU64 Market.realizedPoolOff (by decide) (by decide) (by decide)
  have hFr : (Market.readBytes ba).insFronted = (Market.readBytes mA.data).insFronted :=
    hU64 Market.insFrontedOff (by decide) (by decide) (by decide)
  have hNum : (Market.readBytes ba).resolvedNum = (Market.readBytes mA.data).resolvedNum :=
    hU64 Market.resolvedNumOff (by decide) (by decide) (by decide)
  have hDen : (Market.readBytes ba).resolvedDen = (Market.readBytes mA.data).resolvedDen :=
    hU64 Market.resolvedDenOff (by decide) (by decide) (by decide)
  refine ⟨(patch_size ..).trans hSz, hMag, hDex, fun hInv => ?_⟩
  unfold MktGlobalInv at hInv ⊢
  rw [hAdlL, hAdlS, hMfb, hReal, hFr, hSt, hNum, hDen]
  exact hInv

private theorem localModel_apply_other
    {c : Chain} {pid pool receipt owner dex mkt dest mint vault tok core : Pubkey}
    {w : WithdrawShape} {sg : List Pubkey} {ix : ByteArray}
    (en : (withdrawLocalContract c pid pool receipt owner dex mkt dest mint vault tok core sg ix w).Enabled
      (fun _ _ => False)
      ⟨pid, withdrawMetas pool receipt owner dex mkt dest mint vault tok core w, sg⟩ c.acctOrEmpty)
    {k : Pubkey} (neP : k ≠ pool) (neR : k ≠ receipt) :
    (withdrawLocalContract c pid pool receipt owner dex mkt dest mint vault tok core sg ix w).apply
      c.acctOrEmpty k = c.acctOrEmpty k := by
  let wm := withdrawMetas pool receipt owner dex mkt dest mint vault tok core w
  obtain ⟨r, hEv⟩ := (Query.CpiUpdate2.localModel_enabled (withdrawAction (poolOf c pool).kind)
    (withdraw_layout _) (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid) (withdrawIndex w) c.slot).mp en
  obtain ⟨rd, plan, fs₁, fs₂⟩ := r
  dsimp only [withdrawLocalContract, Query.CpiUpdate2.localModel]
  rw [hEv]
  simp only [Query.CpiUpdate2.localContract, Contract.apply,
    show (withdrawInput c pid pool receipt owner dex mkt dest mint vault tok core sg ix w).key
      (withdrawAction (poolOf c pool).kind).first = pool from rfl,
    show (withdrawInput c pid pool receipt owner dex mkt dest mint vault tok core sg ix w).key
      (withdrawAction (poolOf c pool).kind).second = receipt from rfl]
  rw [words_apply_other _ _ _ _ neR, words_apply_other _ _ _ _ neP]

/-- **Concrete compiled 2-level linked CPI theorem (ZERO `CoreRely` premise!):**
    Any passing positive-payout `InsuranceModule.dispatch` Op 2 (`Withdraw`) invoking real compiled
    `Percolator.Core.dispatch` (Ops 9/25 `WithdrawInsurance`/`WithdrawBuffer`) → SPL Token v1:
    1. Succeeds (`Contract.succeeded = true`),
    2. Preserves **Core Audit C13 (`dexBucketVaultSolvent`)**: exact-`Nat` 5-bucket conservation
       `C + I + R + F + B = vaultBalance ≤ SPL(vault)` with zero delegate and zero close authority,
    3. Settles the **depositor's claim**: burns `ixReq ix` from both `pool.totalShares` and
       `receipt.shares`, and credits the depositor's SPL destination `dest` by `pay`. -/
theorem insurance_op2_linked_preserves_c13_and_claim
    {c : Chain} {pid core : Pubkey} {pool receipt owner dex mkt dest mint vault tok : Pubkey}
    {w : WithdrawShape} {sg : List Pubkey} {ix : ByteArray}
    {reg : ProgramRegistry} {d : Nat} {fb : VerifyCpiFullHandler} {caller : Pubkey}
    {stack : List Pubkey} {linked : List (List UInt8)}
    (S : StrictInput.Prefix 10 c
      (withdrawMetas pool receipt owner dex mkt dest mint vault tok core w) sg ix pid)
    (tag : byteArrayRead ix 0 = 2)
    (en : (withdrawLocalContract c pid pool receipt owner dex mkt dest mint vault tok core sg ix w).Enabled
      (fun _ _ => False)
      ⟨pid, withdrawMetas pool receipt owner dex mkt dest mint vault tok core w, sg⟩ c.acctOrEmpty)
    (posPay : 0 < withdrawPayout c pool receipt mkt ix)
    (funded : LedgerFunds c)
    (ledger : CoreLedger (bundle10 S) stack linked (withdrawPayout c pool receipt mkt ix))
    (cfg : Registered core reg fb caller stack)
    (member : pubkeyToBytes core ∈ linked)
    (hPidTok : pid ≠ splTokenProgId)
    (hC13 : dexBucketVaultSolvent c core dex vault) :
    let wm := withdrawMetas pool receipt owner dex mkt dest mint vault tok core w
    let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
    let prog : Ptr → SolanaM Unit := fun ptr s => InsuranceModule.dispatch ptr (swapCpi runtime linked s)
    let c' := executeChainTxn c pid prog wm sg ix
    let pay := withdrawPayout c pool receipt mkt ix
    Contract.succeeded
      (InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithLinkedCpi c wm sg ix pid runtime linked)) = true ∧
    dexBucketVaultSolvent c' core dex vault ∧
    (poolOf c' pool).totalShares = (poolOf c pool).totalShares - ixReq ix ∧
    (recOf c' receipt).shares = (recOf c receipt).shares - ixReq ix ∧
    (c'.acctOrEmpty dest).splAmount.toNat = (c.acctOrEmpty dest).splAmount.toNat + pay.toNat ∧
    (Dex.readBytes (c'.acctOrEmpty dex).data).vaultBalance =
      (Dex.readBytes (c.acctOrEmpty dex).data).vaultBalance - pay ∧
    (c'.acctOrEmpty vault).splAmount = (c.acctOrEmpty vault).splAmount - pay ∧
    (c'.acctOrEmpty dest).splAmount = (c.acctOrEmpty dest).splAmount + pay := by
  intro wm runtime prog c' pay
  obtain ⟨hSucc, hAccts, hPoolBurn, hRecBurn, -, -, hDexVb, hVaultDeb, hDestU64, hDestCred, -, -⟩ :=
    withdraw_cpi_settled (reg := reg) (d := d) (fb := fb) (caller := caller) (stack := stack)
      (linked := linked) S tag en posPay funded ledger cfg member hPidTok
  refine ⟨hSucc, ?_, hPoolBurn, hRecBurn, hDestCred, hDexVb, hVaultDeb, hDestU64⟩
  obtain ⟨dA, vA, hDPre, hDOwn, hDSz, hDMag, hVPda, hCon, hVPre, hVOwn, hVSz, hVSt,
    hVMint, hVSpOwn, hVDel, hVClose, hVLe, -⟩ := hC13
  have hEn := (withdraw_enabled S).mp en
  obtain ⟨wDex, _, _, wVault, _⟩ := hEn.posPayoutGates posPay
  have hD := distinct10_of_prefix S
  have hDPreE : c.acctOrEmpty dex = dA := AgaveAuto.acctOrEmpty_eq_of_lookup hDPre
  have hVPreE : c.acctOrEmpty vault = vA := AgaveAuto.acctOrEmpty_eq_of_lookup hVPre
  have hDexLive : dA.lamports ≠ 0 := by
    rw [← hDPreE]
    exact live_of_data_pos funded (by
      rw [hDPreE, hDSz]
      decide)
  have hVaultLive : vA.lamports ≠ 0 := by
    rw [← hVPreE]
    exact live_of_data_pos funded (by
      rw [hVPreE, hVSz]
      decide)
  let wFull := withdrawFullContract c pid pool receipt owner dex mkt dest mint vault tok core sg ix w
  have hMidDex : (withdrawLocalContract c pid pool receipt owner dex mkt dest mint vault tok core sg ix w).apply
      c.acctOrEmpty dex = dA :=
    (localModel_apply_other en hD.d0 hD.d1).trans hDPreE
  have hMidV : (withdrawLocalContract c pid pool receipt owner dex mkt dest mint vault tok core sg ix w).apply
      c.acctOrEmpty vault = vA :=
    (localModel_apply_other en hD.v0 hD.v1).trans hVPreE
  have hFullDex : wFull.apply c.acctOrEmpty dex =
      { dA with data :=
        (let bkt := PromiseCoreDebitFwd.bucket (poolOf c pool).kind
         let ba1 := patch dA.data bkt.total.toNat
           (u64ToLeBytes (byteArrayReadU64 dA.data bkt.total.toNat - pay))
         patch ba1 Dex.vaultBalanceOff.toNat
           (u64ToLeBytes (byteArrayReadU64 dA.data Dex.vaultBalanceOff.toNat - pay))) } := by
    simp only [wFull, withdrawFullContract, coreDebitContract, Contract.splTransfer, Contract.words,
      Contract.apply, hD.vd.symm, hD.dstd.symm, hD.dm, ↓reduceIte, hMidDex]
    rfl
  have hFullV : wFull.apply c.acctOrEmpty vault =
      { vA with data := patch vA.data 64 (u64ToLeBytes (vA.splAmount - pay)) } := by
    simp only [wFull, withdrawFullContract, coreDebitContract, Contract.splTransfer, Contract.words,
      Contract.apply, hD.vd, hD.vm, hD.vdst, ↓reduceIte, hMidV]
    rfl
  have hDexLam : (wFull.apply c.acctOrEmpty dex).lamports = dA.lamports := by
    rw [hFullDex]
  have hVLam : (wFull.apply c.acctOrEmpty vault).lamports = vA.lamports := by
    rw [hFullV]
  have hDPost : c'.accts dex = some (wFull.apply c.acctOrEmpty dex) := by
    rw [hAccts]
    change (if metaIsWritable wm dex then
      if (wFull.apply c.acctOrEmpty dex).lamports == 0 then none
      else some (wFull.apply c.acctOrEmpty dex)
      else c.accts dex) = some (wFull.apply c.acctOrEmpty dex)
    rw [wDex, hDexLam, beq_false_of_ne hDexLive]
    rfl
  have hVPost : c'.accts vault = some (wFull.apply c.acctOrEmpty vault) := by
    rw [hAccts]
    change (if metaIsWritable wm vault then
      if (wFull.apply c.acctOrEmpty vault).lamports == 0 then none
      else some (wFull.apply c.acctOrEmpty vault)
      else c.accts vault) = some (wFull.apply c.acctOrEmpty vault)
    rw [wVault, hVLam, beq_false_of_ne hVaultLive]
    rfl
  have hBkt0 : (bundle10 S).acct 0 = c.acctOrEmpty pool := rfl
  have hBkt3 : (bundle10 S).acct 3 = dA := hDPreE
  have hBkt7 : (bundle10 S).acct 7 = vA := hVPreE
  have hPayBkt : pay.toNat ≤ (byteArrayReadU64 dA.data
      (PromiseCoreDebitFwd.bucket (poolOf c pool).kind).total.toNat).toNat := by
    have h := UInt64.le_iff_toNat_le.mp ledger.dexTotal
    rw [hBkt0, hBkt3] at h
    unfold PromiseCoreDebitFwd.bucket poolOf InsPool.readBytes
    by_cases hK : byteArrayRead (c.acctOrEmpty pool).data 5 = 0
    · simpa [hK, InsPool.kindOff, InsuranceModule.InsPoolOff.poolKind, Dex.readBytes,
        PromiseCoreDebitFwd.insurance] using h
    · simpa [hK, InsPool.kindOff, InsuranceModule.InsPoolOff.poolKind, Dex.readBytes,
        PromiseCoreDebitFwd.buffer] using h
  have hPayBal : pay.toNat ≤ (Dex.readBytes dA.data).vaultBalance.toNat := by
    have h := UInt64.le_iff_toNat_le.mp ledger.dexBalance
    rwa [hBkt3] at h
  have hPaySpl : pay.toNat ≤ vA.splAmount.toNat := by
    have h := ledger.transfer.debit
    rwa [hBkt7] at h
  obtain ⟨hSz2, hMag2, hQM2, hVP2, hBal2, hSum2, -, -, -, -⟩ :=
    patch_dex_preserves_c13 (dA := dA) (k := (poolOf c pool).kind) (pay := pay) hDSz hCon hPayBkt hPayBal
  refine ⟨wFull.apply c.acctOrEmpty dex, wFull.apply c.acctOrEmpty vault, hDPost, ?_, ?_, ?_, ?_, ?_,
    hVPost, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hFullDex]
    exact hDOwn
  · rw [hFullDex]
    exact hSz2
  · rw [hFullDex]
    exact hMag2.trans hDMag
  · rw [hFullDex]
    exact hVP2.trans hVPda
  · rw [hFullDex]
    exact hSum2
  · rw [hFullV]
    exact hVOwn
  · rw [hFullV]
    exact (patch_size ..).trans hVSz
  · rw [hFullV]
    exact (byteArrayReadU8_patch_disjoint (hVSz ▸ (by decide)) (by decide)).trans hVSt
  · rw [hFullV, hFullDex]
    exact (byteArrayReadPubkey_patch_disjoint (hVSz ▸ (by decide)) (by decide)).trans (hVMint.trans hQM2.symm)
  · rw [hFullV]
    exact (byteArrayReadPubkey_patch_disjoint (hVSz ▸ (by decide)) (by decide)).trans hVSpOwn
  · rw [hFullV]
    exact (byteArrayReadU32_patch_disjoint (hVSz ▸ (by decide)) (by decide)).trans hVDel
  · rw [hFullV]
    exact (byteArrayReadU32_patch_disjoint (hVSz ▸ (by decide)) (by decide)).trans hVClose
  · rw [hFullDex, hFullV]
    have hVBal2 : (ChainAcct.splAmount { vA with data := patch vA.data 64 (u64ToLeBytes (vA.splAmount - pay)) }) =
        vA.splAmount - pay := Contract.byteArrayReadU64_patch_u64 (hVSz ▸ (by decide))
    rw [hBal2, hVBal2, MathAuto.toNat_sub_eq hPayBal, MathAuto.toNat_sub_eq hPaySpl]
    omega
  · rw [hFullDex, hFullV]
    have hVBal2 : (ChainAcct.splAmount { vA with data := patch vA.data 64 (u64ToLeBytes (vA.splAmount - pay)) }) =
        vA.splAmount - pay := Contract.byteArrayReadU64_patch_u64 (hVSz ▸ (by decide))
    rw [hSum2, hBal2, hVBal2, MathAuto.toNat_sub_eq hPayBal, MathAuto.toNat_sub_eq hPaySpl]
    omega

/-- **Real compiled 2-level linked CPI transition (`InsuranceModule.dispatch` Op 2 → `Core.dispatch` → SPL v1):**
    From purely pre-state `LinkedInsWithdrawPre` (ZERO `CoreRely`, ZERO existential decomposition!)
    and `w.Inv c`, any committed `InsuranceModule.dispatch` execution directly preserves `w.Inv`
    (full Core custody + `DexBucketsConserved` + `MktGlobalInv` + `PflMmExact ∧ PflMarginExact`)
    and commits the exact DEX bucket debit `pay` (`totalInsurance` or `totalBuffer` + `vaultBalance`). -/
theorem linkedInsWithdraw_preserves_inv_and_buckets
    {w : TypedWorld} {pid : Pubkey} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {linked : List (List UInt8)} {t : SvmState}
    (hAdm : LinkedInsWithdrawPre w pid c ms sg ix hCpi linked)
    (hRun : InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithLinkedCpi c ms sg ix pid hCpi linked) = .ok () t)
    (hInv : w.Inv c) :
    let c' := commitTx c ms sg t
    let d0 := dexOf (c.acctOrEmpty w.dexKey)
    let d1 := dexOf (c'.acctOrEmpty w.dexKey)
    w.Inv c' ∧ c'.slot = c.slot ∧
    ∃ (pay : UInt64), 0 < pay.toNat ∧ pay.toNat ≤ d0.vaultBalance.toNat ∧
      d1.vaultBalance.toNat = d0.vaultBalance.toNat - pay.toNat ∧
      d1.totalCapital = d0.totalCapital ∧
      d1.totalResidual = d0.totalResidual ∧
      d1.totalRewards = d0.totalRewards ∧
      ((pay.toNat ≤ d0.totalInsurance.toNat ∧
        d1.totalInsurance.toNat = d0.totalInsurance.toNat - pay.toNat ∧
        d1.totalBuffer = d0.totalBuffer) ∨
       (pay.toNat ≤ d0.totalBuffer.toNat ∧
        d1.totalBuffer.toNat = d0.totalBuffer.toNat - pay.toNat ∧
        d1.totalInsurance = d0.totalInsurance)) := by
  intro c' d0 d1
  obtain ⟨pool, receipt, owner, mkt, dest, mint, tok, sh, reg, d, fb, stack, S,
    hPidCore, _, hPidSpl, hCoreSpl, hMs, hLink, hCpiEq, hTag, hEn0, hPosPay, hFunded, hLedger, hReg⟩ := hAdm
  subst hMs
  subst hLink
  subst hCpiEq
  let wm := PromiseInsBufDelayedExitFwd.withdrawMetas pool receipt owner w.dexKey mkt dest mint
    w.vaultKey tok w.progId sh
  let rt := linkedCore reg (d + 1) fb (pid :: stack) [pubkeyToBytes w.progId]
  let prog : Ptr → SolanaM Unit := fun ptr s =>
    InsuranceModule.dispatch ptr (swapCpi rt [pubkeyToBytes w.progId] s)
  let pay := withdrawPayout c pool receipt mkt ix
  have hExecEq : executeChainTxn c pid prog wm sg ix = c' := by
    unfold executeChainTxn prog
    have hSt : swapCpi rt [pubkeyToBytes w.progId] (serializeTx c wm sg ix pid) =
        serializeTxWithLinkedCpi c wm sg ix pid rt [pubkeyToBytes w.progId] := rfl
    dsimp only
    rw [hSt, hRun]
  have hC13Pre : dexBucketVaultSolvent c w.progId w.dexKey w.vaultKey :=
    typedWorld_inv_implies_c13 hInv
  obtain ⟨-, hC13Post, -, -, -, -, -, -⟩ := insurance_op2_linked_preserves_c13_and_claim
    (reg := reg) (d := d) (fb := fb) (caller := pid) (stack := stack)
    (linked := [pubkeyToBytes w.progId]) S hTag hEn0 hPosPay hFunded hLedger hReg
    (List.mem_singleton_self _) hPidSpl hC13Pre
  rw [hExecEq] at hC13Post
  obtain ⟨-, hAccts0, -, -, -, -, -, -, -, -, -, -⟩ :=
    withdraw_cpi_settled (reg := reg) (d := d) (fb := fb) (caller := pid) (stack := stack)
      (linked := [pubkeyToBytes w.progId]) S hTag hEn0 hPosPay hFunded hLedger hReg
      (List.mem_singleton_self _) hPidSpl
  have hAccts : c'.accts = (withdrawFullContract c pid pool receipt owner w.dexKey mkt dest mint
      w.vaultKey tok w.progId sg ix sh).commit ⟨pid, wm, sg⟩ c := hExecEq ▸ hAccts0
  obtain ⟨dA0, vA0, hDPre, ⟨hDOwn, hDSz, hDMag⟩, hVPda, hCon, hVPre, -, -, -, -, -, -,
    hMktInv0, hPflInv0⟩ := hInv
  have hDPreE : c.acctOrEmpty w.dexKey = dA0 := AgaveAuto.acctOrEmpty_eq_of_lookup hDPre
  have hEn := (withdraw_enabled S).mp hEn0
  obtain ⟨wDex, _, _, _, _⟩ := hEn.posPayoutGates hPosPay
  have hD := distinct10_of_prefix S
  let wFull := withdrawFullContract c pid pool receipt owner w.dexKey mkt dest mint w.vaultKey
    tok w.progId sg ix sh
  let m0 := c.acctOrEmpty mkt
  have hMidDex : (withdrawLocalContract c pid pool receipt owner w.dexKey mkt dest mint w.vaultKey
      tok w.progId sg ix sh).apply c.acctOrEmpty w.dexKey = dA0 :=
    (localModel_apply_other hEn0 hD.d0 hD.d1).trans hDPreE
  have hMidMkt : (withdrawLocalContract c pid pool receipt owner w.dexKey mkt dest mint w.vaultKey
      tok w.progId sg ix sh).apply c.acctOrEmpty mkt = m0 :=
    localModel_apply_other hEn0 hD.m0 hD.m1
  have hFullDex : wFull.apply c.acctOrEmpty w.dexKey =
      { dA0 with data :=
        (let bkt := PromiseCoreDebitFwd.bucket (poolOf c pool).kind
         let ba1 := patch dA0.data bkt.total.toNat
           (u64ToLeBytes (byteArrayReadU64 dA0.data bkt.total.toNat - pay))
         patch ba1 Dex.vaultBalanceOff.toNat
           (u64ToLeBytes (byteArrayReadU64 dA0.data Dex.vaultBalanceOff.toNat - pay))) } := by
    simp only [wFull, withdrawFullContract, coreDebitContract, Contract.splTransfer, Contract.words,
      Contract.apply, hD.vd.symm, hD.dstd.symm, hD.dm, ↓reduceIte, hMidDex]
    rfl
  have hFullMkt : wFull.apply c.acctOrEmpty mkt =
      { m0 with data :=
        (patch m0.data (PromiseCoreDebitFwd.bucket (poolOf c pool).kind).cash.toNat
          (u64ToLeBytes (byteArrayReadU64 m0.data
            (PromiseCoreDebitFwd.bucket (poolOf c pool).kind).cash.toNat - pay))) } := by
    simp only [wFull, withdrawFullContract, coreDebitContract, Contract.splTransfer, Contract.words,
      Contract.apply, hD.vm.symm, hD.dstm.symm, hD.dm.symm, ↓reduceIte, hMidMkt]
    rfl
  have hFullOther (k : Pubkey) (h0 : k ≠ pool) (h1 : k ≠ receipt) (h2 : k ≠ mkt)
      (h3 : k ≠ w.dexKey) (h4 : k ≠ w.vaultKey) (h5 : k ≠ dest) :
      wFull.apply c.acctOrEmpty k = c.acctOrEmpty k := by
    have hMid : (withdrawLocalContract c pid pool receipt owner w.dexKey mkt dest mint w.vaultKey
        tok w.progId sg ix sh).apply c.acctOrEmpty k = c.acctOrEmpty k :=
      localModel_apply_other hEn0 h0 h1
    simp only [wFull, withdrawFullContract, coreDebitContract, Contract.splTransfer, Contract.words,
      Contract.apply, h4, h5, h3, h2, ↓reduceIte, hMid]
  have hWordsOwn : ∀ (key : Pubkey) (fs : List (UInt64 × UInt64)) (db : HandlerContract.AccountDb)
      (k : Pubkey), ((Contract.words key fs).apply db k).owner = (db k).owner := by
    intro key fs db k
    induction fs generalizing db with
    | nil => rfl
    | cons f rest ih =>
      dsimp only [Contract.words, Contract.apply]
      rw [ih]
      by_cases hEq : k = key
      · simp [hEq]
      · simp [hEq]
  have hLocOwn (k : Pubkey) :
      ((withdrawLocalContract c pid pool receipt owner w.dexKey mkt dest mint w.vaultKey
        tok w.progId sg ix sh).apply c.acctOrEmpty k).owner = (c.acctOrEmpty k).owner := by
    obtain ⟨r, hEv⟩ := (Query.CpiUpdate2.localModel_enabled (withdrawAction (poolOf c pool).kind)
      (withdraw_layout _) (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid)
      (withdrawIndex sh) c.slot).mp hEn0
    obtain ⟨rd, plan, fs₁, fs₂⟩ := r
    dsimp only [withdrawLocalContract, Query.CpiUpdate2.localModel]
    rw [hEv]
    dsimp only [Query.CpiUpdate2.localContract, Contract.apply]
    rw [hWordsOwn, hWordsOwn]
  have hFullOwn (k : Pubkey) : (wFull.apply c.acctOrEmpty k).owner = (c.acctOrEmpty k).owner := by
    dsimp only [wFull, withdrawFullContract, coreDebitContract, Contract.splTransfer, Contract.apply]
    by_cases hkDst : k = dest
    · subst hkDst
      simp only [↓reduceIte, hD.vdst.symm]
      rw [hWordsOwn, hWordsOwn]
      exact hLocOwn k
    · by_cases hkV : k = w.vaultKey
      · subst hkV
        simp only [hkDst, ↓reduceIte]
        rw [hWordsOwn, hWordsOwn]
        exact hLocOwn w.vaultKey
      · simp only [hkDst, hkV, ↓reduceIte]
        rw [hWordsOwn, hWordsOwn]
        exact hLocOwn k
  have hCoreAcctPost (k : Pubkey) (a : ChainAcct) (hPost : c'.accts k = some a)
      (hOwn : a.owner = w.progId) :
      (k = w.dexKey ∧ a = wFull.apply c.acctOrEmpty w.dexKey) ∨
      (k = mkt ∧ a = wFull.apply c.acctOrEmpty mkt) ∨
      c.accts k = some a := by
    rw [hAccts] at hPost
    unfold Contract.commit at hPost
    by_cases hWr : metaIsWritable wm k = true
    · simp only [hWr, ↓reduceIte] at hPost
      split at hPost
      · cases hPost
      · rename_i hNz
        have haEq : wFull.apply c.acctOrEmpty k = a := Option.some.inj hPost
        by_cases hkD : k = w.dexKey
        · exact Or.inl ⟨hkD, haEq.symm.trans (hkD ▸ rfl)⟩
        · by_cases hkM : k = mkt
          · exact Or.inr (Or.inl ⟨hkM, haEq.symm.trans (hkM ▸ rfl)⟩)
          · by_cases hkP : k = pool
            · exfalso
              have hO := hFullOwn k
              rw [haEq, hOwn, hkP, hEn.poolOwner] at hO
              exact hPidCore hO.symm
            · by_cases hkR : k = receipt
              · exfalso
                have hO := hFullOwn k
                rw [haEq, hOwn, hkR, hEn.recOwner] at hO
                exact hPidCore hO.symm
              · by_cases hkV : k = w.vaultKey
                · exfalso
                  have hO := hFullOwn k
                  rw [haEq, hOwn, hkV] at hO
                  have hVO : (c.acctOrEmpty w.vaultKey).owner = splTokenProgId := hLedger.transfer.srcOwner
                  exact hCoreSpl (hO.trans hVO)
                · by_cases hkDst : k = dest
                  · exfalso
                    have hO := hFullOwn k
                    rw [haEq, hOwn, hkDst] at hO
                    have hDO2 : (c.acctOrEmpty dest).owner = splTokenProgId := hLedger.transfer.dstOwner
                    exact hCoreSpl (hO.trans hDO2)
                  · right
                    right
                    have hSame : a = c.acctOrEmpty k := haEq.symm.trans
                      (hFullOther k hkP hkR hkM hkD hkV hkDst)
                    cases hPreK : c.accts k with
                    | none =>
                      have hZ : (c.acctOrEmpty k).lamports = 0 := by
                        simp [Chain.acctOrEmpty, hPreK]
                      rw [← hSame] at hZ
                      rw [haEq, hZ] at hNz
                      exact absurd rfl hNz
                    | some a0 =>
                      have : a = a0 := hSame.trans (AgaveAuto.acctOrEmpty_eq_of_lookup hPreK)
                      rw [this]
    · simp only [Bool.not_eq_true] at hWr
      simp only [hWr, Bool.false_eq_true, ↓reduceIte] at hPost
      exact Or.inr (Or.inr hPost)
  have hBkt0 : (bundle10 S).acct 0 = c.acctOrEmpty pool := rfl
  have hBkt3 : (bundle10 S).acct 3 = dA0 := hDPreE
  have hPayBkt : pay.toNat ≤ (byteArrayReadU64 dA0.data
      (PromiseCoreDebitFwd.bucket (poolOf c pool).kind).total.toNat).toNat := by
    have h := UInt64.le_iff_toNat_le.mp hLedger.dexTotal
    rw [hBkt0, hBkt3] at h
    unfold PromiseCoreDebitFwd.bucket poolOf InsPool.readBytes
    by_cases hK : byteArrayRead (c.acctOrEmpty pool).data 5 = 0
    · simpa [hK, InsPool.kindOff, InsuranceModule.InsPoolOff.poolKind, Dex.readBytes,
        PromiseCoreDebitFwd.insurance] using h
    · simpa [hK, InsPool.kindOff, InsuranceModule.InsPoolOff.poolKind, Dex.readBytes,
        PromiseCoreDebitFwd.buffer] using h
  have hPayBal : pay.toNat ≤ (Dex.readBytes dA0.data).vaultBalance.toNat := by
    have h := UInt64.le_iff_toNat_le.mp hLedger.dexBalance
    rwa [hBkt3] at h
  obtain ⟨hSz2, hMag2, hQM2, hVP2, hBal2, hSum2, hCap2, hRes2, hRew2, hBktCases⟩ :=
    patch_dex_preserves_c13 (dA := dA0) (k := (poolOf c pool).kind) (pay := pay)
      hDSz hCon hPayBkt hPayBal
  have hDexLive : dA0.lamports ≠ 0 := by
    rw [← hDPreE]
    exact live_of_data_pos hFunded (by
      rw [hDPreE, hDSz]
      decide)
  have hDexLam : (wFull.apply c.acctOrEmpty w.dexKey).lamports = dA0.lamports := by
    rw [hFullDex]
  have hDPost : c'.accts w.dexKey = some (wFull.apply c.acctOrEmpty w.dexKey) := by
    rw [hAccts]
    change (if metaIsWritable wm w.dexKey then
      if (wFull.apply c.acctOrEmpty w.dexKey).lamports == 0 then none
      else some (wFull.apply c.acctOrEmpty w.dexKey)
      else c.accts w.dexKey) = some (wFull.apply c.acctOrEmpty w.dexKey)
    rw [wDex, hDexLam, beq_false_of_ne hDexLive]
    rfl
  obtain ⟨dA1, vA1, hD1Look, hD1Own, hD1Sz, hD1Mag, hD1VPda, hD1Con,
    hV1Look, hV1Own, hV1Sz, hV1St, hV1Mint, hV1SpOwn, hV1Del, hV1Close, hV1Le, -⟩ := hC13Post
  have hInvPost : w.Inv c' := by
    refine ⟨dA1, vA1, hD1Look, ⟨hD1Own, hD1Sz, hD1Mag⟩, hD1VPda, hD1Con, hV1Look,
      ⟨hV1Own, hV1Sz, hV1St⟩, hV1Mint, hV1SpOwn, hV1Del, hV1Close, hV1Le, ?_, ?_⟩
    · intro k a hPost hIsM hMktDex
      rcases hCoreAcctPost k a hPost hIsM.1 with ⟨_, hEq⟩ | ⟨_, hEq⟩ | hPreK
      · exfalso
        have hSzD : a.data.size = Dex.size.toNat := by
          rw [hEq, hFullDex]
          exact hSz2
        have hSzM : a.data.size = Market.size.toNat := hIsM.2.1
        rw [hSzD] at hSzM
        exact absurd hSzM (by decide)
      · have hMktSzPre : m0.data.size = Market.size.toNat := hLedger.mktSize
        obtain ⟨-, hMMag, hMDex, hMInv⟩ := patch_mkt_preserves_mktGlobalInv (mA := m0)
          (k := (poolOf c pool).kind)
          (val := byteArrayReadU64 m0.data
            (PromiseCoreDebitFwd.bucket (poolOf c pool).kind).cash.toNat - pay) hMktSzPre
        have hMktPreLook : c.accts mkt = some m0 := by
          cases hL : c.accts mkt with
          | none =>
            have : m0.data.size = 0 := by simp [m0, Chain.acctOrEmpty, hL]
            rw [hMktSzPre] at this
            exact absurd this (by decide)
          | some m1 =>
            have : m0 = m1 := AgaveAuto.acctOrEmpty_eq_of_lookup hL
            rw [this]
        have hMktPreIs : IsMktAcct w.progId m0 := by
          have hOwnM : m0.owner = w.progId := by
            have := hFullOwn mkt
            rw [← hEq, hIsM.1] at this
            exact this.symm
          have hMagM : (Market.readBytes m0.data).magic = MAGIC_MARKET := by
            have hA := hIsM.2.2
            rw [hEq, hFullMkt] at hA
            exact hMMag.symm.trans hA
          exact ⟨hOwnM, hMktSzPre, hMagM⟩
        have hMktPreDex : (mktOf m0).dex = w.dexKey := by
          rw [hEq, hFullMkt] at hMktDex
          exact hMDex.symm.trans hMktDex
        rw [hEq, hFullMkt]
        exact hMInv (hMktInv0 mkt m0 hMktPreLook hMktPreIs hMktPreDex)
      · exact hMktInv0 k a hPreK hIsM hMktDex
    · intro k a hPost hIsP hPflDex
      rcases hCoreAcctPost k a hPost hIsP.1 with ⟨_, hEq⟩ | ⟨_, hEq⟩ | hPreK
      · exfalso
        have hSzD : a.data.size = Dex.size.toNat := by
          rw [hEq, hFullDex]
          exact hSz2
        have hSzP : a.data.size = portfolioLayout.totalSize.toNat := hIsP.2.1
        rw [hSzD] at hSzP
        exact absurd hSzP (by decide)
      · exfalso
        have hSzM : a.data.size = Market.size.toNat := by
          rw [hEq, hFullMkt]
          exact (patch_size ..).trans hLedger.mktSize
        have hSzP : a.data.size = portfolioLayout.totalSize.toNat := hIsP.2.1
        rw [hSzM] at hSzP
        exact absurd hSzP (by decide)
      · exact hPflInv0 k a hPreK hIsP hPflDex
  have hD0Eq : d0 = Dex.readBytes dA0.data := congrArg dexOf hDPreE
  have hD1Eq : d1 = Dex.readBytes (wFull.apply c.acctOrEmpty w.dexKey).data :=
    congrArg dexOf (AgaveAuto.acctOrEmpty_eq_of_lookup hDPost)
  have hBal1N : d1.vaultBalance.toNat = d0.vaultBalance.toNat - pay.toNat := by
    rw [hD1Eq, hFullDex, hD0Eq, hBal2, MathAuto.toNat_sub_eq hPayBal]
  refine ⟨hInvPost, rfl, pay, UInt64.lt_iff_toNat_lt.mp hPosPay, hD0Eq ▸ hPayBal, hBal1N,
    by
      rw [hD1Eq, hFullDex, hD0Eq]
      exact hCap2,
    by
      rw [hD1Eq, hFullDex, hD0Eq]
      exact hRes2,
    by
      rw [hD1Eq, hFullDex, hD0Eq]
      exact hRew2, ?_⟩
  rw [hD1Eq, hFullDex, hD0Eq]
  exact hBktCases

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (Hygiene.auditNamespace "Percolator.Verify.Promise6ProgLinkedCpi.")

end Percolator.Verify.Promise6ProgLinkedCpi
