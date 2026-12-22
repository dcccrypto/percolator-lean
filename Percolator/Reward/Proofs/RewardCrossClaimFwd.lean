import LeanSVM.Verify.CalleeEntry
import Percolator.Verify.PromiseCoreDebitFwd

/-!
# Percolator.Reward.Proofs.RewardCrossClaimFwd

Abstract forward execution of compiled `Percolator.Core.dispatch` Op 21 (`IxOp.claimReward`,
`VaultOps.handleClaimReward`) over ANY `ValidSerializedInput s ACC_MEM_LO specs 9`:
1. `claimReward_reaches_transfer`: steps `Core.dispatch` down to `CPI.tokenTransferCheckedSigned`
   at `claimStaged s specs`.
2. `claimReward_dispatch_paid`: completes the signed SPL transfer under any callee CPI handler
   that agrees with `defaultCpiHandler` on `splTokenProgId`, proving `DataByte` framing and exact
   `(dexVault, qVault)` SPL balance updates.
3. `claimReward_dispatch_standalone`: standalone `defaultCpiHandler` variant for `coreOk`.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Verify MathSpecs TxForward ConstructiveAuto
open LeanSVM.Verify.ConstructivePdaTransferAuto LeanSVM.Verify.CpiSlotEffect
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.CpiCallerTransport
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator.Core.VaultOps Percolator.Core.Kernels
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.PromiseCoreDebitFwd (subtract)

section ClaimFwd

variable {s : SvmState} {specs : List SerializedAccSpec}
local notation "slot" => accPtr ACC_MEM_LO specs
local notation "dexData" => dataPtr (slot 0)
local notation "marketData" => dataPtr (slot 1)
local notation "packet" => (afterAccsPtr ACC_MEM_LO specs + 8)
local notation "amount" => s.readU64 (packet + 1)
local notation "decimals" => s.readU8 (dexData + Dex.decimalsOff)
local notation "vaultBump" => s.readU8 (dexData + Dex.vaultBumpOff)

/-- Exact state after Op 21's three Core ledger debits (`mkt.rewardAccrued`, `dex.totalRewards`,
    `dex.vaultBalance`), immediately before the signed SPL Token transfer CPI. -/
def claimStaged (s : SvmState) (specs : List SerializedAccSpec) : SvmState :=
  let sl := accPtr ACC_MEM_LO specs
  let amt := s.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)
  let s1 := subtract s (dataPtr (sl 1) + Market.rewardAccruedOff) amt
  let s2 := subtract s1 (dataPtr (sl 0) + Dex.totalRewardsOff) amt
  subtract s2 (dataPtr (sl 0) + Dex.vaultBalanceOff) amt

variable (s specs) in
/-- Pre-state checks on the 7 `RewardTransferAccs` accounts for Op 21 (`ClaimReward`). -/
structure ClaimChecks : Prop where
  valid : ValidSerializedInput s ACC_MEM_LO specs 9
  len : 7 ≤ specs.length
  nd : ∀ j (hj : j < 7), (specs[j]'(Nat.lt_of_lt_of_le hj len)).isDup = false
  tag : s.readU8 packet = IxOp.claimReward
  signer : s.readU8 (slot 2 + ABI.accIsSignerOffset) ≠ 0
  writable : ∀ j ∈ [0, 1, 4, 5], s.readU8 (slot j + ABI.accIsWritableOffset) ≠ 0
  owned : ∀ j < 2, readPubkey s (ownerPtr (slot j)) = readPubkey s (packet + 9)
  dexSize : s.readU64 (slot 0 + ABI.accDataLenOffset) = Dex.size
  dexMagic : s.readU32 dexData = MAGIC_DEX
  marketSize : s.readU64 (slot 1 + ABI.accDataLenOffset) = Market.size
  marketMagic : s.readU32 marketData = MAGIC_MARKET
  dex : accKey s (slot 0) = readPubkey s (Market.ptr_dex marketData)
  token : accKey s (slot 6) = splTokenProgId
  mint : accKey s (slot 3) = readPubkey s (Dex.ptr_quoteMint dexData)
  vault : accKey s (slot 4) = readPubkey s (Dex.ptr_vaultPda dexData)
  mintOwner : accOwner s (slot 3) = splTokenProgId
  vaultOwner : accOwner s (slot 4) = splTokenProgId
  distinct : accKey s (slot 5) ≠ accKey s (slot 4)
  authorized : readPubkey s (Market.ptr_rewardRecipient marketData) ≠ Pubkey.zero
  authority : accKey s (slot 2) = readPubkey s (Market.ptr_rewardRecipient marketData)
  reqPos : amount ≠ 0
  cash : amount ≤ s.readU64 (marketData + Market.rewardAccruedOff)
  total : amount ≤ s.readU64 (dexData + Dex.totalRewardsOff)
  balance : amount ≤ s.readU64 (dexData + Dex.vaultBalanceOff)

variable (s specs) in
/-- Vault signer and classic SPL transfer conditions at Core entry for Op 21. -/
structure ClaimPayment : Prop where
  accounts : TransferInputsGeneral { s with cpiHandler := defaultCpiHandler }
    (slot 6) (slot 4) (slot 3) (slot 5) (slot 4) amount decimals
  derived : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (readPubkey s (keyPtr (slot 0))) vaultBump)
    s.callerProgramId = pubkeyToBytes (accKey s (slot 4))
  curve : ConcreteIsOffCurvePda (accKey s (slot 4))

private theorem claim_valid_marker (h : ClaimChecks s specs) (j : Nat) (hj : j < 7) :
    s.mem (slot j) = ABI.nonDupMarker := by
  have shape := h.valid.slotsValid j (Nat.lt_of_lt_of_le hj h.len)
  simp only [ValidAccSlot, h.nd j hj, Bool.false_eq_true, ↓reduceIte] at shape
  exact shape.1

private theorem ClaimChecks.marketRegion (h : ClaimChecks s specs) :
    Region ACC_MEM_LO specs 1 marketData Market.size :=
  record h.valid _ (h.nd 1 (by decide)) (UInt64.le_of_eq h.marketSize.symm)

private theorem ClaimChecks.dexRegion (h : ClaimChecks s specs) :
    Region ACC_MEM_LO specs 0 dexData Dex.size :=
  record h.valid _ (h.nd 0 (by decide)) (UInt64.le_of_eq h.dexSize.symm)

private theorem claim_wordFrame {p : UInt64} (t : SvmState) (y : UInt64) (fit : SpanValid p 8) :
    MemStackOr t (subtract t p y) (inSpan p 8) :=
  memStackOr_writeU64 _ (Nat.le_of_lt fit.2)

theorem ClaimChecks.ledger (h : ClaimChecks s specs) :
    MemStackOr s (claimStaged s specs) (fun q =>
      inSpan (marketData + Market.rewardAccruedOff) 8 q ∨
      inSpan (dexData + Dex.totalRewardsOff) 8 q ∨
      inSpan (dexData + Dex.vaultBalanceOff) 8 q) := by
  have cash := h.marketRegion.field (off := Market.rewardAccruedOff) (n := 8) (by decide)
  have total := h.dexRegion.field (off := Dex.totalRewardsOff) (n := 8) (by decide)
  have vault := h.dexRegion.field (off := Dex.vaultBalanceOff) (n := 8) (by decide)
  exact (claim_wordFrame s amount cash.span).trans
    ((claim_wordFrame _ amount total.span).trans (claim_wordFrame _ amount vault.span))

theorem ClaimChecks.ownedLedger (h : ClaimChecks s specs)
    (program : pubkeyToBytes (readPubkey s (packet + 9)) = s.callerProgramId) :
    MemStackOr s (claimStaged s specs) (OwnedData s specs [0, 1]) := by
  have own (j : Nat) (hj : j < 2) : pubkeyToBytes (accOwner s (slot j)) = s.callerProgramId :=
    (congrArg pubkeyToBytes (h.owned j hj)).trans program
  have dex {off : UInt64} (fit : off.toNat + 8 ≤ Dex.size.toNat) :=
    OwnedData.word h.valid _ (h.nd 0 (by decide)) (dirty := [0, 1]) (by decide) (h.writable _ (by decide))
      (own 0 (by decide)) (off := off) (by rwa [h.dexSize])
  have cash := OwnedData.word h.valid _ (h.nd 1 (by decide)) (dirty := [0, 1]) (by decide)
    (h.writable _ (by decide)) (own 1 (by decide)) (off := Market.rewardAccruedOff) (by
      rw [h.marketSize]
      decide)
  exact h.ledger.weaken fun q hit => hit.elim (cash q) fun d =>
    d.elim (dex (off := Dex.totalRewardsOff) (by decide) q)
      (dex (off := Dex.vaultBalanceOff) (by decide) q)

private theorem ClaimChecks.payout_read_ok (h : ClaimChecks s specs) :
    let cur : LeanSVM.Verify.Query.Cursor Percolator.Core.Impl.VaultSlot :=
      ⟨fun i => match i with
        | .dex => slot 0 | .state => slot 1 | .auth => slot 2 | .mint => slot 3
        | .vault => slot 4 | .tok => slot 5 | .tokProg => slot 6,
       ⟨packet, 9⟩, packet + 9⟩
    Percolator.Core.Impl.claimRewardHandler.read.run cur s =
      .ok ⟨amount, s.readU64 (marketData + Market.rewardAccruedOff),
           s.readU64 (dexData + Dex.totalRewardsOff),
           s.readU64 (dexData + Dex.vaultBalanceOff), decimals, vaultBump⟩ s := by
  have hSg : AccountView.isSigner (slot 2) s = .ok true s := by
    unfold AccountView.isSigner
    refine (bind_ok ((rawLoadU8_ok_iff ..).mpr ⟨rfl, rfl⟩)).trans ?_
    simp [Pure.pure, SolanaM.pure, h.signer]
  have hWr (j : Nat) (hj : j ∈ [0, 1, 4, 5]) : AccountView.isWritable (slot j) s = .ok true s := by
    unfold AccountView.isWritable
    refine (bind_ok ((rawLoadU8_ok_iff ..).mpr ⟨rfl, rfl⟩)).trans ?_
    simp [Pure.pure, SolanaM.pure, h.writable j hj]
  have hEq (p q : Ptr) (heq : readPubkey s p = readPubkey s q) : pubkeyEq p q s = .ok true s :=
    (pubkeyEq_ok_iff ..).mpr ⟨by simp [heq], rfl⟩
  have hNe (p q : Ptr) (hne : readPubkey s p ≠ readPubkey s q) : pubkeyEq p q s = .ok false s :=
    (pubkeyEq_ok_iff ..).mpr ⟨by simp [hne], rfl⟩
  have hLenD : AccountView.dataLen (slot 0) s = .ok Dex.size s :=
    (rawLoadU64_ok_iff ..).mpr ⟨h.dexSize.symm, rfl⟩
  have hLenM : AccountView.dataLen (slot 1) s = .ok Market.size s :=
    (rawLoadU64_ok_iff ..).mpr ⟨h.marketSize.symm, rfl⟩
  have hMgD : loadU32 dexData 0 s = .ok MAGIC_DEX s :=
    (loadU32_ok_iff ..).mpr ⟨by simpa [u64_add_0] using h.dexMagic.symm, rfl⟩
  have hMgM : loadU32 marketData 0 s = .ok MAGIC_MARKET s :=
    (loadU32_ok_iff ..).mpr ⟨by simpa [u64_add_0] using h.marketMagic.symm, rfl⟩
  have hAuthKey : loadPubkeyAt (keyPtr (slot 2)) 0 s = .ok (accKey s (slot 2)) s :=
    (loadPubkeyAt_ok_iff ..).mpr ⟨by simp [accKey], rfl⟩
  have hAuthNz : (!DslArith.pubkeyEq4 (accKey s (slot 2)) Pubkey.zero) = true := by
    rw [Bool.not_eq_true']
    cases hZ : DslArith.pubkeyEq4 (accKey s (slot 2)) Pubkey.zero
    · rfl
    · exact absurd ((DslArith.pubkeyEq4_eq_true_iff ..).mp hZ) (h.authority.symm ▸ h.authorized)
  have hTokKey : loadPubkeyAt (keyPtr (slot 6)) 0 s = .ok splTokenProgId s :=
    (loadPubkeyAt_ok_iff ..).mpr ⟨by simp [← h.token, accKey], rfl⟩
  have hTokOk : (DslArith.pubkeyEq4 splTokenProgId splTokenProgId ||
      DslArith.pubkeyEq4 splTokenProgId splToken2022ProgId) = true := by decide
  have hNe0 : (amount == 0) = false := beq_false_of_ne h.reqPos
  have hAmtPos : 0 < amount := UInt64.lt_iff_toNat_lt.mpr (by
    have hNZ : (amount).toNat ≠ 0 := fun hz => h.reqPos (UInt64.toNat_inj.mp hz)
    have h0 : (0 : UInt64).toNat = 0 := rfl
    omega)
  have hQBind : ∀ {α β} (q : LeanSVM.Verify.Query Percolator.Core.Impl.VaultSlot 9 α)
      (f : α → LeanSVM.Verify.Query Percolator.Core.Impl.VaultSlot 9 β) p,
      (q >>= f).run p = (q.run p >>= fun a => (f a).run p) := fun _ _ _ => rfl
  have hQPure : ∀ {α} (a : α) p,
      (Pure.pure a : LeanSVM.Verify.Query Percolator.Core.Impl.VaultSlot 9 α).run p = Pure.pure a :=
    fun _ _ => rfl
  dsimp only [Percolator.Core.Impl.claimRewardHandler, Percolator.Core.Impl.payoutHandler,
    Percolator.Core.Impl.checkOwnedMagicQuery, Percolator.Core.Impl.checkDexVaultAndMintQuery,
    Percolator.Core.Impl.readKey]
  simp only [hQBind, hQPure,
    LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.writable,
    LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.tag,
    LeanSVM.Verify.Query.arg, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte,
    LeanSVM.Verify.Query.Key.ptr, Bool.true_and, ↓reduceIte, bind_assoc]
  refine (bind_ok hSg).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hWr 0 (by decide))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hWr 1 (by decide))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hWr 5 (by decide))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hWr 4 (by decide))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hEq _ _ (h.owned 0 (by decide)))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok hLenD).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok hMgD).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hEq _ _ (h.owned 1 (by decide)))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok hLenM).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok hMgM).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hEq _ _ h.dex.symm)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok hAuthKey).trans ?_
  refine (bind_ok (require_succeeds _ _ _ hAuthNz)).trans ?_
  refine (bind_ok (hEq _ _ h.authority.symm)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok hTokKey).trans ?_
  refine (bind_ok (require_succeeds _ _ _ hTokOk)).trans ?_
  refine (bind_ok (hEq _ _ h.mint.symm)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hEq _ _ h.vault.symm)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hEq _ _ (h.mintOwner.trans h.token.symm))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hEq _ _ (h.vaultOwner.trans h.token.symm))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hNe _ _ h.distinct)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true hAmtPos))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true h.cash))).trans ?_
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  refine (bind_ok (fwd_loadU8 _ _ _).run).trans ?_
  refine (bind_ok (fwd_loadU8 _ _ _).run).trans ?_
  rfl

theorem claimReward_reaches_transfer (h : ClaimChecks s specs) :
    Percolator.Core.dispatch ACC_MEM_LO s =
      CPI.tokenTransferCheckedSigned (slot 6) (slot 4) (slot 3) (slot 5) (slot 4)
        amount decimals TAG_DEX_VAULT (keyPtr (slot 0)) vaultBump (claimStaged s specs) := by
  have hSub1 : checkedSub64 (s.readU64 (marketData + Market.rewardAccruedOff)) amount
      Err.arithmeticOverflow s =
      .ok (s.readU64 (marketData + Market.rewardAccruedOff) - amount) s :=
    (checkedSub64_ok_iff ..).mpr ⟨UInt64.le_iff_toNat_le.mp h.cash, rfl,
      u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp h.cash), rfl⟩
  have hSub2 : checkedSub64 (s.readU64 (dexData + Dex.totalRewardsOff)) amount
      Err.arithmeticOverflow s =
      .ok (s.readU64 (dexData + Dex.totalRewardsOff) - amount) s :=
    (checkedSub64_ok_iff ..).mpr ⟨UInt64.le_iff_toNat_le.mp h.total, rfl,
      u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp h.total), rfl⟩
  have hSub3 : checkedSub64 (s.readU64 (dexData + Dex.vaultBalanceOff)) amount
      Err.arithmeticOverflow s =
      .ok (s.readU64 (dexData + Dex.vaultBalanceOff) - amount) s :=
    (checkedSub64_ok_iff ..).mpr ⟨UInt64.le_iff_toNat_le.mp h.balance, rfl,
      u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp h.balance), rfl⟩
  have hC1 : (subtract s (marketData + Market.rewardAccruedOff) amount).readU64
      (dexData + Dex.totalRewardsOff) = s.readU64 (dexData + Dex.totalRewardsOff) := by
    have cash := h.marketRegion.field (off := Market.rewardAccruedOff) (n := 8) (by decide)
    have total := h.dexRegion.field (off := Dex.totalRewardsOff) (n := 8) (by decide)
    exact readU64_outside_writes (claim_wordFrame s amount cash.span) total.span
      (Avoids.span (total.disjoint cash h.valid (by decide)))
  have hC2 : (subtract (subtract s (marketData + Market.rewardAccruedOff) amount)
      (dexData + Dex.totalRewardsOff) amount).readU64 (dexData + Dex.vaultBalanceOff) =
      s.readU64 (dexData + Dex.vaultBalanceOff) := by
    have cash := h.marketRegion.field (off := Market.rewardAccruedOff) (n := 8) (by decide)
    have total := h.dexRegion.field (off := Dex.totalRewardsOff) (n := 8) (by decide)
    have vault := h.dexRegion.field (off := Dex.vaultBalanceOff) (n := 8) (by decide)
    have two := (claim_wordFrame s amount cash.span).trans
      (claim_wordFrame (subtract s (marketData + Market.rewardAccruedOff) amount) amount total.span)
    exact readU64_outside_writes two vault.span (Avoids.spans₂ (vault.disjoint cash h.valid (by decide))
      (FrameAuto.fields_disjoint h.dexRegion.span (by decide) (by decide) (.inl (by decide))))
  have hStgEq :
      (((s.writeU64 (marketData + Market.rewardAccruedOff)
          (s.readU64 (marketData + Market.rewardAccruedOff) - amount)).writeU64
        (dexData + Dex.totalRewardsOff) (s.readU64 (dexData + Dex.totalRewardsOff) - amount)).writeU64
        (dexData + Dex.vaultBalanceOff) (s.readU64 (dexData + Dex.vaultBalanceOff) - amount)) =
      claimStaged s specs := by
    change (((subtract s (marketData + Market.rewardAccruedOff) amount).writeU64
        (dexData + Dex.totalRewardsOff) (s.readU64 (dexData + Dex.totalRewardsOff) - amount)).writeU64
        (dexData + Dex.vaultBalanceOff) (s.readU64 (dexData + Dex.vaultBalanceOff) - amount)) =
      subtract (subtract (subtract s (marketData + Market.rewardAccruedOff) amount)
        (dexData + Dex.totalRewardsOff) amount) (dexData + Dex.vaultBalanceOff) amount
    rw [← hC1]
    change ((subtract (subtract s (marketData + Market.rewardAccruedOff) amount)
        (dexData + Dex.totalRewardsOff) amount).writeU64
        (dexData + Dex.vaultBalanceOff) (s.readU64 (dexData + Dex.vaultBalanceOff) - amount)) =
      subtract (subtract (subtract s (marketData + Market.rewardAccruedOff) amount)
        (dexData + Dex.totalRewardsOff) amount) (dexData + Dex.vaultBalanceOff) amount
    rw [← hC2]
    rfl
  have hSBind : ∀ {α β} (q : LeanSVM.Verify.Query.Scalar α) (f : α → LeanSVM.Verify.Query.Scalar β),
      (q >>= f).run = (q.run >>= fun a => (f a).run) := fun _ _ => rfl
  have hSPure : ∀ {α} (a : α),
      (Pure.pure a : LeanSVM.Verify.Query.Scalar α).run = Pure.pure a := fun _ => rfl
  rw [dispatch_eq_route h.valid.parseIxOnly_valid (show 1 ≤ (9 : UInt64).toNat by decide)]
  change route (s.readU8 packet) ACC_MEM_LO s = _
  rw [h.tag]
  change handleClaimReward ACC_MEM_LO s = _
  unfold handleClaimReward runReward7
  simp only [RewardTransferAccs.unpack, unpack7, bind_assoc, pure_bind]
  refine (bind_ok (strict7_of_valid h.valid PErr.aliasedAccounts h.len (claim_valid_marker h))).trans ?_
  unfold LeanSVM.Verify.Query.CpiUpdate2.run
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok h.payout_read_ok).trans ?_
  refine (bind_ok (rfl : (Pure.pure (0 : UInt64) : SolanaM UInt64) s = .ok 0 s)).trans ?_
  dsimp only [Percolator.Core.Impl.claimRewardHandler, Percolator.Core.Impl.payoutHandler,
    Percolator.Core.Impl.payoutSplCall,
    LeanSVM.Verify.VerifiedCpiHandler.splAfter, LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.after,
    LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.run,
    LeanSVM.Writes.put, LeanSVM.Writes.nil, LeanSVM.Writes.emit]
  simp only [hSBind, hSPure, LeanSVM.Verify.Query.Scalar.sub, bind_assoc, pure_bind]
  refine (bind_ok hSub1).trans ?_
  refine (bind_ok hSub2).trans ?_
  refine (bind_ok hSub3).trans ?_
  refine (bind_ok (rfl : storeU64 marketData Market.rewardAccruedOff _ s = .ok () _)).trans ?_
  refine (bind_ok (rfl : storeU64 dexData Dex.totalRewardsOff _ _ = .ok () _)).trans ?_
  refine (bind_ok (rfl : storeU64 dexData Dex.vaultBalanceOff _ _ = .ok () _)).trans ?_
  rw [hStgEq]

private theorem claimStaged_plain (s : SvmState) (specs : List SerializedAccSpec) :
    claimStaged s specs = { s with mem := (claimStaged s specs).mem, stackSp := s.stackSp } := by
  cases s
  rfl

private theorem claimReward_dispatch_paid_of_staged {stg : SvmState}
    (h : ClaimChecks s specs) (pay : ClaimPayment s specs)
    (layout : CalleeEntry s specs 9) (room : StackRoom stg 449)
    (caller : s.callerProgramId.length = 32)
    (hTokCpi : ∀ m i, isSplTokenV1Inv m i → s.cpiHandler m i = defaultCpiHandler m i)
    (hLedger : MemStackOr s stg (OwnedData s specs [0, 1]))
    (hPlain : stg = { s with mem := stg.mem, stackSp := stg.stackSp })
    (hReach : Percolator.Core.dispatch ACC_MEM_LO s =
      CPI.tokenTransferCheckedSigned (slot 6) (slot 4) (slot 3) (slot 5) (slot 4)
        amount decimals TAG_DEX_VAULT (keyPtr (slot 0)) vaultBump stg) :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO s = .ok () t ∧
      MemStackOr s t (DataByte ACC_MEM_LO specs) ∧
      MemStackOr stg t (transferBalanceWrites (slot 4) (slot 5)) ∧
      splBalance t (slot 4) = splBalance stg (slot 4) - amount ∧
      splBalance t (slot 5) = splBalance stg (slot 5) + amount ∧
      t.cpiBaselineMem = some t.mem := by
  let stg0 : SvmState := { s with mem := stg.mem }
  have hLedger0 : MemStackOr s stg0 (OwnedData s specs [0, 1]) := hLedger
  have data := hLedger.weaken fun _ hit => hit.data h.valid
  have src := layout.cert (k := 4) (Nat.lt_of_lt_of_le (by decide) h.len) pay.accounts.sourceSlotOk
  have mint := layout.cert (k := 3) (Nat.lt_of_lt_of_le (by decide) h.len) pay.accounts.mintSlotOk
  have dst := layout.cert (k := 5) (Nat.lt_of_lt_of_le (by decide) h.len) pay.accounts.destSlotOk
  have ready0 := owned_transfer h.valid hLedger0 rfl layout.base layout.slots _
    (h.nd 6 (by decide)) src mint dst { src with exec := rfl } (by simp) pay.accounts
  have ready : TransferInputsGeneral { stg with cpiHandler := defaultCpiHandler }
      (slot 6) (slot 4) (slot 3) (slot 5) (slot 4) amount decimals := by
    have hEq : { stg with cpiHandler := defaultCpiHandler } =
        { { stg0 with cpiHandler := defaultCpiHandler } with stackSp := stg.stackSp } := by
      rw [hPlain]
    rw [hEq]
    cases ready0
    constructor
    all_goals assumption
  have key := (data_headers h.valid data _ (h.nd 0 (by decide))).key
  unfold accKey at key
  have vault := (data_headers h.valid data _ (h.nd 4 (by decide))).key
  have seed : inAccMem (keyPtr (slot 0)) 32 :=
    inAccMem_sub ((slot_bounds h.valid _ (h.nd 0 (by decide))).1.mono (Nat.le_add_right ..)) (by decide)
  have hHandlerEq : stg.cpiHandler = s.cpiHandler := by rw [hPlain]
  have hCallerEq : stg.callerProgramId = s.callerProgramId := by rw [hPlain]
  have hBaseEq : stg.cpiBaselineMem = s.cpiBaselineMem := by rw [hPlain]
  obtain ⟨⟨⟩, t, run, debit, credit, reset⟩ := tokenTransferCheckedSigned_succeeds_linked (s := stg)
    ready (fun m i tok => (hHandlerEq ▸ hTokCpi m i tok)) room seed (hCallerEq ▸ caller)
    (by
      rw [key, hCallerEq, vault]
      exact pay.derived)
    (vault.symm ▸ pay.curve)
  have hTokenData (j : Nat) (hj : j < 7) (len : s.readU64 (slot j + ABI.accDataLenOffset) = 165) :=
    record h.valid _ (h.nd j hj) (UInt64.le_of_eq len.symm)
  have hDataAll : MemStackOr s t (DataByte ACC_MEM_LO specs) := by
    refine data.trans_same (run.mem.weaken fun x hw => ?_)
    exact hw.elim ((hTokenData 4 (by decide) pay.accounts.sourceSize).word (off := 64) (by decide) x)
      ((hTokenData 5 (by decide) pay.accounts.destSize).word (off := 64) (by decide) x)
  exact ⟨t, hReach.trans run.run, hDataAll, run.mem, debit, credit,
    reset (by
      rw [hBaseEq, layout.base]
      rfl)⟩

theorem claimReward_dispatch_paid
    (h : ClaimChecks s specs) (pay : ClaimPayment s specs)
    (layout : CalleeEntry s specs 9) (room : StackRoom s 449)
    (caller : s.callerProgramId.length = 32)
    (hTokCpi : ∀ m i, isSplTokenV1Inv m i → s.cpiHandler m i = defaultCpiHandler m i)
    (id : pubkeyToBytes (readPubkey s (packet + 9)) = s.callerProgramId) :
    let stg := claimStaged s specs
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO s = .ok () t ∧
      MemStackOr s t (DataByte ACC_MEM_LO specs) ∧
      MemStackOr stg t (transferBalanceWrites (slot 4) (slot 5)) ∧
      splBalance t (slot 4) = splBalance stg (slot 4) - amount ∧
      splBalance t (slot 5) = splBalance stg (slot 5) + amount ∧
      t.cpiBaselineMem = some t.mem :=
  claimReward_dispatch_paid_of_staged h pay layout
    (by
      have hP := claimStaged_plain s specs
      rw [hP]
      exact room)
    caller hTokCpi (h.ownedLedger id) (claimStaged_plain s specs) (claimReward_reaches_transfer h)

theorem ClaimChecks.staged_deltas (h : ClaimChecks s specs) :
    let stg := claimStaged s specs
    stg.readU64 (dexData + Dex.vaultBalanceOff) = s.readU64 (dexData + Dex.vaultBalanceOff) - amount ∧
    stg.readU64 (dexData + Dex.totalRewardsOff) = s.readU64 (dexData + Dex.totalRewardsOff) - amount ∧
    stg.readU64 (marketData + Market.rewardAccruedOff) =
      s.readU64 (marketData + Market.rewardAccruedOff) - amount := by
  have hS0 := slot_bounds h.valid (Nat.lt_of_lt_of_le (by decide) h.len) (h.nd 0 (by decide))
  have hS1 := slot_bounds h.valid (Nat.lt_of_lt_of_le (by decide) h.len) (h.nd 1 (by decide))
  have hD0P : (dataPtr (slot 0)).toNat = (slot 0).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (a := slot 0) (k := 88) (by
      have := hS0.1.2
      omega)
  have hD1P : (dataPtr (slot 1)).toNat = (slot 1).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (a := slot 1) (k := 88) (by
      have := hS1.1.2
      omega)
  have h0B : (dataPtr (slot 0)).toNat + Dex.size.toNat < 2 ^ 64 := by
    have := hS0.1.2
    rw [h.dexSize] at this
    omega
  have h1B : (dataPtr (slot 1)).toNat + Market.size.toNat < 2 ^ 64 := by
    have := hS1.1.2
    rw [h.marketSize] at this
    omega
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hOff1 : Dex.vaultBalanceOff.toNat + 8 ≤ Dex.size.toNat := by decide
  have hOff2 : Dex.totalRewardsOff.toNat + 8 ≤ Dex.size.toNat := by decide
  have hOff3 : Market.rewardAccruedOff.toNat + 8 ≤ Market.size.toNat := by decide
  have hOff4 : Dex.vaultBalanceOff.toNat + 8 ≤ Dex.totalRewardsOff.toNat := by decide
  have hVbN : (dataPtr (slot 0) + Dex.vaultBalanceOff).toNat = (dataPtr (slot 0)).toNat + Dex.vaultBalanceOff.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hTrN : (dataPtr (slot 0) + Dex.totalRewardsOff).toNat = (dataPtr (slot 0)).toNat + Dex.totalRewardsOff.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hMkN : (dataPtr (slot 1) + Market.rewardAccruedOff).toNat =
      (dataPtr (slot 1)).toNat + Market.rewardAccruedOff.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hD01 := h.valid.slots_disjoint (Nat.lt_of_lt_of_le (by decide) h.len)
    (Nat.lt_of_lt_of_le (by decide) h.len) (by decide : (0 : Nat) ≠ 1)
  have h0s : 88 + Dex.size.toNat ≤ (specs[0]'(Nat.lt_of_lt_of_le (by decide) h.len)).stride.toNat := by
    have := hS0.2
    rwa [h.dexSize] at this
  have h1s : 88 + Market.size.toNat ≤ (specs[1]'(Nat.lt_of_lt_of_le (by decide) h.len)).stride.toNat := by
    have := hS1.2
    rwa [h.marketSize] at this
  have hDisjTrVb : spansDisjoint (dexData + Dex.totalRewardsOff) 8 (dexData + Dex.vaultBalanceOff) 8 := by
    unfold spansDisjoint
    right
    omega
  have hDisjVbTr : spansDisjoint (dexData + Dex.vaultBalanceOff) 8 (dexData + Dex.totalRewardsOff) 8 := by
    unfold spansDisjoint
    left
    omega
  have hDisjMVb : spansDisjoint (marketData + Market.rewardAccruedOff) 8 (dexData + Dex.vaultBalanceOff) 8 := by
    unfold spansDisjoint at hD01 ⊢
    omega
  have hDisjMTr : spansDisjoint (marketData + Market.rewardAccruedOff) 8 (dexData + Dex.totalRewardsOff) 8 := by
    unfold spansDisjoint at hD01 ⊢
    omega
  have hDisjVbM : spansDisjoint (dexData + Dex.vaultBalanceOff) 8 (marketData + Market.rewardAccruedOff) 8 := by
    unfold spansDisjoint at hD01 ⊢
    omega
  have hDisjTrM : spansDisjoint (dexData + Dex.totalRewardsOff) 8 (marketData + Market.rewardAccruedOff) 8 := by
    unfold spansDisjoint at hD01 ⊢
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold claimStaged subtract
    rw [readU64_writeU64_same',
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hDisjTrVb,
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hDisjMVb]
  · unfold claimStaged subtract
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hDisjVbTr,
      readU64_writeU64_same',
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hDisjMTr]
  · unfold claimStaged subtract
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hDisjVbM,
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hDisjTrM,
      readU64_writeU64_same']

theorem claimReward_tx_ok_abs {stg : SvmState} {amt : UInt64} {dec bump : UInt8}
    (h : ClaimChecks s specs)
    (hAmt : amount = amt) (hDec : decimals = dec) (hBump : vaultBump = bump)
    (hStg : stg = claimStaged s specs)
    (hJ : TransferInputsGeneral stg (slot 6) (slot 4) (slot 3) (slot 5) (slot 4) amt dec)
    (hRoom : StackRoom stg 449) (hKeySpan : inAccMem (keyPtr (slot 0)) 32)
    (hCallerLen : stg.callerProgramId.length = 32)
    (hDer : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (readPubkey stg (keyPtr (slot 0))) bump)
      stg.callerProgramId = pubkeyToBytes (accKey stg (slot 4)))
    (hOff : ConcreteIsOffCurvePda (accKey stg (slot 4))) :
    ∃ u, Percolator.Core.dispatch ACC_MEM_LO s = .ok () u := by
  have hReach := claimReward_reaches_transfer h
  rw [hAmt, hDec, hBump, ← hStg] at hReach
  obtain ⟨⟨⟩, u, hCpiRun, _, _⟩ := tokenTransferCheckedSigned_succeeds_general
    (tag := TAG_DEX_VAULT) (bump := bump) hJ hRoom hKeySpan hCallerLen hDer hOff
  exact ⟨u, hReach.trans hCpiRun.run⟩

end ClaimFwd

end Percolator.Reward.Proofs
