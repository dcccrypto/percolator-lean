import Percolator.Verify.AbstractRewardOpenKeySafe
import Percolator.Verify.TypedRewardDbOp2Pres

/-!
Bidirectional handler-stripping equivalence for `RewardModule` Op 2 (`handleSubmitBid`), yielding
`SucceedsLinked ↔ Succeeds` and `CompleteRewardDbInv` preservation under `rewardLinkedCpi`.
-/
namespace Percolator.Verify.AbstractRewardOpenOp2

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardAccountOpStart Percolator.Verify.AbstractRewardAccountOpBid
open Percolator.Verify.AbstractRewardAccountOpSettle Percolator.Verify.AbstractRewardAccountOpClaim
open Percolator.Verify.AbstractRewardAccountVerifiedTrace Percolator.Verify.AbstractRewardAccountLiveness
open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.TypedRewardFullTrace Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbSlotHelpers Percolator.Verify.TypedRewardDbOp2Pres
open Percolator.Verify.AbstractRewardOpenDefs Percolator.Verify.AbstractRewardOpenStrip
open Percolator.Verify.AbstractRewardOpenCpiEq Percolator.Verify.AbstractRewardOpenCpiEq2
open Percolator.Verify.AbstractRewardOpenOpHelpers Percolator.Verify.AbstractRewardOpenKeySafe

private theorem swapCpiFree_op2_tail (eData rData : Ptr) (targetEscrow : AccountView)
    (epId preBal : UInt64) :
    SwapCpiFree (do
      let postBal ← loadU64 (AccountView.dataPtr targetEscrow) 64
      let received ← checkedSub64 postBal preBal Err.arithmeticOverflow
      SolanaM.require (received > 0) PErr.invalidParams
      let newTotBids ← checkedAdd64 (← loadU64 eData EpochOff.totalBids) received
      let virtBids ← loadU64 eData EpochOff.virtBids
      let _ ← checkedAdd64 newTotBids virtBids
      let newRecAmt ← checkedAdd64 (← loadU64 rData BidOff.amount) received
      storeU64 eData EpochOff.totalBids newTotBids
      storeU64 rData BidOff.amount newRecAmt
      log64 EVT_SUBMIT_BID epId received newRecAmt newTotBids) :=
  SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
  SwapCpiFree.bind (SwapCpiFree.checkedSub64 _ _ _) fun _ =>
  SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ =>
  SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
  SwapCpiFree.bind (SwapCpiFree.checkedAdd64 _ _) fun _ =>
  SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
  SwapCpiFree.bind (SwapCpiFree.checkedAdd64 _ _) fun _ =>
  SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
  SwapCpiFree.bind (SwapCpiFree.checkedAdd64 _ _) fun _ =>
  SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
  SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => swapCpiFree_log64 _ _ _ _ _

private theorem handleSubmitBid_link_eq {a : Pubkey} {L : RewardDbLayout} {coreProgId : Pubkey}
    {c : AccountDb} {t : RewardDbTxn} (inv : CompleteRewardDbInv a L c)
    (hDist : CoreProgramIdsDistinct L coreProgId) (hb : t.Bound L c) :
    handleSubmitBid ACC_MEM_LO (addLink coreProgId (t.serialize L c)) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        (handleSubmitBid ACC_MEM_LO (t.serialize L c)) := by
  unfold handleSubmitBid
  refine step_pure' (SwapCpiFree.parseIxOnly _) (pureM_parseIxOnly _) fun tup hP => ?_
  refine step_pure' (SwapCpiFree.require _ _) (PureM.require _ _) fun _ hReqN => ?_
  have hLen8 : 8 ≤ t.metas.length :=
    slot_len_ge hb hP (by decide) (of_decide_eq_true (Bool.and_eq_true_iff.mp (require_ok_elim hReqN).1).1)
  have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId
    defaultCpiHandler hb.bounds
  have hCfg0 : tup.2.1 = V t c 0 :=
    congrArg (fun x => x.2.1) (SvmStep.ok.inj (hP.symm.trans hv.parseIxOnly_valid)).1
  rw [hCfg0]
  iterate 7 (refine step_cursor hb (by omega) ?_)
  simp only [Nat.reduceAdd]
  refine step_pure' (swapCpiFree_requireNonDup _) (pureM_requireNonDup _) fun _ hNd0 => ?_
  peel1_link
  refine step_pure' (swapCpiFree_requireNonDup _) (pureM_requireNonDup _) fun _ hNd2 => ?_
  iterate 4 peel1_link
  refine step_pure' (swapCpiFree_requireNonDup _) (pureM_requireNonDup _) fun _ hNd7 => ?_
  iterate 6 peel1_link
  refine step_pure' (swapCpiFree_checkRewardCfg _ _) (pureM_checkRewardCfg _ _) fun _ hCfgOk => ?_
  refine step_pure' (swapCpiFree_checkEpochAcc _ _ _) (pureM_checkEpochAcc _ _ _) fun _ _ => ?_
  iterate 6 peel1_link
  have hCfgLen := checkRewardCfg_len hCfgOk
  have hKS0 := keySafe_init L c t (V t c 7) (minSp := 489) (by decide)
  refine step_link swapCpiFree_getSlot fun _ s1 hSlot => ?_
  have hSlotProps := getSlot_props ⟨Nat.le_trans (by decide : 41 ≤ 489) hKS0.2.2.1, hKS0.2.2.2.1⟩ hSlot
  have hnd2 := nonDup_of_marker_on_validInput hv (k := 2) (txAccSpecs_length c t.metas t.signers ▸ by omega)
    ((LeanSVM.Verify.requireNonDup_ok_iff _ PErr.aliasedAccounts _ _).mp hNd2).1
  obtain ⟨lo2, hi2, _⟩ := serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds (by omega) hnd2
  iterate 6 peel1_link
  refine step_pure' (SwapCpiFree.pubkeyEq _ _) (PureM.pubkeyEq _ _) fun eqTp hEqTp => ?_
  refine step_pure' (SwapCpiFree.require _ _) (PureM.require _ _) fun _ hReqTp => ?_
  have hEqTp' : pubkeyEq (V t c 7).keyPtr ((V t c 0).dataPtr + RewOff.targetTokProg) s1 = .ok true s1 := by
    have hT := (require_ok_elim hReqTp).1
    subst hT
    exact hEqTp
  obtain ⟨hNe0, hLo7, hNW7⟩ := tp_ne_core_after_getSlot inv hDist hb (by omega) (by omega)
    hNd0 hNd7 hCfgLen hSlotProps.2.2 hEqTp'
  have hKS1 := keySafe_getSlot hLo7 hNW7 hKS0 hSlot
  iterate 2 peel1_link
  refine step_pure' (SwapCpiFree.loadU64 _ _) (PureM.loadU64 _ _) fun amount _ => ?_
  iterate 3 peel1_link
  refine step_pure' (SwapCpiFree.dataLen _) (PureM.dataLen _) fun rLen hRLen => ?_
  refine step_pure' (SwapCpiFree.require _ _) (PureM.require _ _) fun _ hReqRLen => ?_
  have hSz2 : (dbData c (t.metas[2]'(by omega)).key).size = 120 := by
    have hRL0 : (t.serialize L c).readU64 (V t c 2 + ABI.accDataLenOffset) = BidOff.size := by
      have hEqL : rLen = BidOff.size := beq_iff_eq.mp (require_ok_elim hReqRLen).1
      have hRd1 : s1.readU64 (V t c 2 + ABI.accDataLenOffset) = rLen := by
        unfold AccountView.dataLen rawLoadU64 at hRLen
        cases hRLen
        rfl
      have hV2Lo : ACC_MEM_LO.toNat ≤ (V t c 2).toNat := lo2
      have hV2Hi : (V t c 2).toNat + 88 < 2 ^ 64 := by
        unfold V at ⊢
        omega
      have hP2 : (V t c 2 + ABI.accDataLenOffset).toNat = (V t c 2).toNat + 80 := add_nat_of 80 (by omega)
      exact ((u64_eq_abv (V t c 2 + ABI.accDataLenOffset) (by omega) (by omega) hSlotProps.2.2).symm.trans
        hRd1).trans hEqL
    exact slot_size_eq hb (by omega) hnd2 hRL0
  iterate 2 peel1_link
  refine step_pure' (SwapCpiFree.loadU64 _ _) (PureM.loadU64 _ _) fun epId _ => ?_
  refine step_pure' (SwapCpiFree.loadU32 _ _) (PureM.loadU32 _ _) fun rMagic _ => ?_
  let tail : SolanaM Unit := do
    let preBal ← loadU64 (V t c 5).dataPtr 64
    let tDec ← loadU8 (V t c 0).dataPtr RewOff.targetDecimals
    tokenTransferChecked (V t c 7) (V t c 4) (V t c 6) (V t c 5) (V t c 3) amount tDec
    let postBal ← loadU64 (V t c 5).dataPtr 64
    let received ← checkedSub64 postBal preBal Err.arithmeticOverflow
    SolanaM.require (received > 0) PErr.invalidParams
    let newTotBids ← checkedAdd64 (← loadU64 (V t c 1).dataPtr EpochOff.totalBids) received
    let virtBids ← loadU64 (V t c 1).dataPtr EpochOff.virtBids
    let _ ← checkedAdd64 newTotBids virtBids
    let newRecAmt ← checkedAdd64 (← loadU64 (V t c 2).dataPtr BidOff.amount) received
    storeU64 (V t c 1).dataPtr EpochOff.totalBids newTotBids
    storeU64 (V t c 2).dataPtr BidOff.amount newRecAmt
    log64 EVT_SUBMIT_BID epId received newRecAmt newTotBids
  have hFinish : ∀ s2, KeySafe (t.serialize L c) s2 (V t c 7) 448 →
      tail (addLink coreProgId s2) = mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] (tail s2) := by
    intro s2 hKS2
    dsimp only [tail]
    refine step_pure' (SwapCpiFree.loadU64 _ _) (PureM.loadU64 _ _) fun preBal _ => ?_
    refine step_pure' (SwapCpiFree.loadU8 _ _) (PureM.loadU8 _ _) fun tDec _ => ?_
    have hNe2 : accKey s2 (V t c 7) ≠ coreProgId := by
      rw [keySafe_accKey hNW7 hKS2]
      exact hNe0
    exact step_tail
      (tokenTransferChecked_link_eq hKS2.1 hKS2.2.1 (Nat.le_trans (by decide : 376 ≤ 448) hKS2.2.2.1)
        hKS2.2.2.2.1 hLo7 hNW7 hNe2)
      fun _ => swapCpiFree_op2_tail (V t c 1).dataPtr (V t c 2).dataPtr (V t c 5) epId preBal
  by_cases hM0 : (rMagic == 0) = true
  · simp only [hM0, ↓reduceIte]
    have hDisj27 := slot_disj_key hb (by omega) (by omega) (by decide) hNd2 hNd7
    rw [hSz2] at hDisj27
    have hV2Hi : (V t c 2).toNat + 88 + 120 < 2 ^ 64 := by
      unfold V
      unfold dbData at hSz2
      omega
    have hRD2 : (V t c 2).dataPtr.toNat = (V t c 2).toNat + 88 := add_nat_of 88 (by omega)
    have hD2 : ∀ x, inSpan (V t c 7).keyPtr 32 x →
        ¬ ((V t c 2).dataPtr.toNat ≤ x.toNat ∧ x.toNat < (V t c 2).dataPtr.toNat + 120) := by
      intro x hx hin
      unfold inSpan at hx
      simp only [UInt64.reduceToNat] at hx
      omega
    refine step_pure' (SwapCpiFree.isSigner _) (PureM.isSigner _) fun _ _ => ?_
    refine step_pure' (SwapCpiFree.require _ _) (PureM.require _ _) fun _ _ => ?_
    refine step_link (SwapCpiFree.zeroWords _ _ _) fun _ sa hZw => ?_
    have hZLim : (V t c 2).dataPtr.toNat + 0 + 8 * 15 < 2 ^ 64 := by omega
    have hZDisj : ∀ x, inSpan (V t c 7).keyPtr 32 x →
        ¬ ((V t c 2).dataPtr.toNat + 0 ≤ x.toNat ∧ x.toNat < (V t c 2).dataPtr.toNat + 0 + 8 * 15) := by
      intro x hx hin
      exact hD2 x hx (by omega)
    have hKa := keySafe_zeroWords hZLim hZDisj hKS1 hZw
    refine step_link (SwapCpiFree.storeU32 _ _ _) fun _ sb hW0 => ?_
    have hP0 : ((V t c 2).dataPtr + BidOff.magic).toNat = (V t c 2).dataPtr.toNat := by
      rw [show BidOff.magic = 0 from rfl, u64_add_0]
    have hKb := keySafe_storeU32 (by omega) (fun x hx hin => hD2 x hx (by
      unfold inSpan at hin
      simp only [UInt64.reduceToNat] at hin
      omega)) hKa hW0
    refine step_link (SwapCpiFree.pubkeyCopy _ _) fun _ sc hC0 => ?_
    have hP8 : ((V t c 2).dataPtr + BidOff.cfg).toNat = (V t c 2).dataPtr.toNat + 8 := add_nat_of 8 (by omega)
    have hKc := keySafe_pubkeyCopy (by omega) (fun x hx hin => hD2 x hx (by
      unfold inSpanNat at hin
      omega)) hKb hC0
    refine step_link (SwapCpiFree.pubkeyCopy _ _) fun _ sd hC1 => ?_
    have hP40 : ((V t c 2).dataPtr + BidOff.epochAcc).toNat = (V t c 2).dataPtr.toNat + 40 :=
      add_nat_of 40 (by omega)
    have hKd := keySafe_pubkeyCopy (by omega) (fun x hx hin => hD2 x hx (by
      unfold inSpanNat at hin
      omega)) hKc hC1
    refine step_link (SwapCpiFree.pubkeyCopy _ _) fun _ se hC2 => ?_
    have hP72 : ((V t c 2).dataPtr + BidOff.bidder).toNat = (V t c 2).dataPtr.toNat + 72 :=
      add_nat_of 72 (by omega)
    have hKe := keySafe_pubkeyCopy (by omega) (fun x hx hin => hD2 x hx (by
      unfold inSpanNat at hin
      omega)) hKd hC2
    refine step_link (SwapCpiFree.storeU64 _ _ _) fun _ s2 hW1 => ?_
    have hP104 : ((V t c 2).dataPtr + BidOff.epochId).toNat = (V t c 2).dataPtr.toNat + 104 := add_nat_of 104 (by omega)
    exact hFinish s2 (keySafe_storeU64 (by omega) (fun x hx hin => hD2 x hx (by
      unfold inSpan at hin
      simp only [UInt64.reduceToNat] at hin
      omega)) hKe hW1)
  · simp only [hM0, Bool.false_eq_true, ↓reduceIte]
    iterate 9 peel1_link
    exact hFinish s1 hKS1

theorem dispatch_linked_eq_op2 {a : Pubkey} {L : RewardDbLayout} {coreProgId : Pubkey}
    {c : AccountDb} {t : RewardDbTxn} (inv : CompleteRewardDbInv a L c)
    (hDist : CoreProgramIdsDistinct L coreProgId) (hb : t.Bound L c) (hop : byteArrayRead t.ix 0 = 2) :
    RewardModule.dispatch ACC_MEM_LO (serializeLinked t L coreProgId c) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        (RewardModule.dispatch ACC_MEM_LO (t.serialize L c)) :=
  dispatch_op_link_eq hb hop (handleSubmitBid_link_eq inv hDist hb)

theorem succeedsLinked_iff_op2 {a : Pubkey} {L : RewardDbLayout} {coreProgId : Pubkey}
    {c d : AccountDb} {t : RewardDbTxn} (inv : CompleteRewardDbInv a L c)
    (hDist : CoreProgramIdsDistinct L coreProgId) (hb : t.Bound L c) (hop : byteArrayRead t.ix 0 = 2) :
    SucceedsLinked t L coreProgId c d ↔ t.Succeeds L c d :=
  succeedsLinked_iff_of_dispatch_eq (dispatch_linked_eq_op2 inv hDist hb hop)

theorem op2_linked_preserves_inv {a e r : Pubkey} {L : RewardDbLayout} {coreProgId : Pubkey}
    {c d : AccountDb} {t : RewardDbTxn} (inv : CompleteRewardDbInv a L c)
    (hDist : CoreProgramIdsDistinct L coreProgId) (unsigned : a ∉ t.signers)
    (hb : t.Bound L c) (hop : byteArrayRead t.ix 0 = 2) (act : L.activeEpoch? = some e)
    (ep : AtKey t 1 e) (rc : AtKey t 2 r) (run : SucceedsLinked t L coreProgId c d) :
    CompleteRewardDbInv a (L.bid r) d :=
  op2 ⟨inv, unsigned, hop, hb, (succeedsLinked_iff_op2 inv hDist hb hop).mp run⟩ act ep rc

end Percolator.Verify.AbstractRewardOpenOp2

#print axioms Percolator.Verify.AbstractRewardOpenOp2.op2_linked_preserves_inv
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenOp2."
