import Percolator.Incentives.Proofs.IncentivesAdminNV
import Percolator.Incentives.Proofs.IncentivesClaim

/-!
# Percolator.Incentives.Proofs.IncentivesOp2NV

Fast non-vacuity witness `Op2SubmitReceiptNV`: an opaque single-run kernel evaluation
(`op2_dispatch_eval`) combined with a polymorphic symbolic lift (`op2_nv_of_eval`) so the
kernel never unfolds `serializeTx` or `dispatch` during symbolic rewrites.
-/
namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.CheckedDispatch
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Incentives.Audit Percolator.Incentives.Abi
open Percolator.Verify.AbstractIncentivesSpecs Percolator.Verify.TypedCertifiedIncentivesModule

private theorem op2_dispatch_eval :
    (match Percolator.IncentivesModule.dispatch ACC_MEM_LO
        (serializeTx cOp2 msOp2 [incOwnerKey] ⟨#[2, 0]⟩ incPid) with
      | .ok () post =>
          decide (0 < (post.readU64 (AccountView.dataPtr
            (accPtr ACC_MEM_LO (txAccSpecs cOp2 msOp2 [incOwnerKey]) 2) + 56)).toNat) &&
          decide (0 < (post.readU64 (AccountView.dataPtr
            (accPtr ACC_MEM_LO (txAccSpecs cOp2 msOp2 [incOwnerKey]) 3) + 152)).toNat)
      | .err _ _ => false) = true := by
  decide +kernel

private theorem op2_nv_of_eval {c : Chain} {pid cfg target pool chk receipt owner : Pubkey}
    (hS1 : LocalTxSetup c
      [⟨cfg, false⟩, ⟨target, false⟩, ⟨pool, true⟩, ⟨chk, true⟩, ⟨receipt, false⟩, ⟨owner, false⟩]
      [owner] ⟨#[2, 0]⟩ pid)
    (hS2 : LocalTxSetup c
      [⟨cfg, false⟩, ⟨target, false⟩, ⟨pool, true⟩, ⟨chk, true⟩, ⟨receipt, false⟩, ⟨owner, false⟩]
      [] ⟨#[2, 0]⟩ pid)
    (hLive : IncLive c
      [⟨cfg, false⟩, ⟨target, false⟩, ⟨pool, true⟩, ⟨chk, true⟩, ⟨receipt, false⟩, ⟨owner, false⟩])
    (hPSz : (c.acctOrEmpty pool).data.size = 104)
    (hKSz : (c.acctOrEmpty chk).data.size = 160)
    (hEval : (match Percolator.IncentivesModule.dispatch ACC_MEM_LO
        (serializeTx c
          [⟨cfg, false⟩, ⟨target, false⟩, ⟨pool, true⟩, ⟨chk, true⟩, ⟨receipt, false⟩, ⟨owner, false⟩]
          [owner] ⟨#[2, 0]⟩ pid) with
      | .ok () post =>
          decide (0 < (post.readU64 (AccountView.dataPtr
            (accPtr ACC_MEM_LO (txAccSpecs c
              [⟨cfg, false⟩, ⟨target, false⟩, ⟨pool, true⟩, ⟨chk, true⟩, ⟨receipt, false⟩, ⟨owner, false⟩]
              [owner]) 2) + 56)).toNat) &&
          decide (0 < (post.readU64 (AccountView.dataPtr
            (accPtr ACC_MEM_LO (txAccSpecs c
              [⟨cfg, false⟩, ⟨target, false⟩, ⟨pool, true⟩, ⟨chk, true⟩, ⟨receipt, false⟩, ⟨owner, false⟩]
              [owner]) 3) + 152)).toNat)
      | .err _ _ => false) = true) :
    Op2SubmitReceiptNV := by
  let ms : List TxAccMeta :=
    [⟨cfg, false⟩, ⟨target, false⟩, ⟨pool, true⟩, ⟨chk, true⟩, ⟨receipt, false⟩, ⟨owner, false⟩]
  let ix : ByteArray := ⟨#[2, 0]⟩
  have hBad : incRejects c pid ms [] ix :=
    op2_submitReceipt_proved.2 c pid ⟨cfg, false⟩ ⟨target, false⟩
      ⟨pool, true⟩ ⟨chk, true⟩ ⟨receipt, false⟩ ⟨owner, false⟩
      [] [] ix hS2 (by decide) (by decide) (Or.inl (by simp))
  change (match Percolator.IncentivesModule.dispatch ACC_MEM_LO (serializeTx c ms [owner] ix pid) with
    | .ok () post =>
        decide (0 < (post.readU64 (AccountView.dataPtr
          (accPtr ACC_MEM_LO (txAccSpecs c ms [owner]) 2) + 56)).toNat) &&
        decide (0 < (post.readU64 (AccountView.dataPtr
          (accPtr ACC_MEM_LO (txAccSpecs c ms [owner]) 3) + 152)).toNat)
    | .err _ _ => false) = true at hEval
  cases hDisp : Percolator.IncentivesModule.dispatch ACC_MEM_LO (serializeTx c ms [owner] ix pid) with
  | err _ _ => simp [hDisp] at hEval
  | ok u post =>
    cases u
    simp only [hDisp, Bool.and_eq_true, decide_eq_true_eq] at hEval
    have hOk : incOk c pid ms [owner] ix = true := incOk_iff_ok.mpr ⟨post, hDisp⟩
    have hRunEq : runInc c pid ms [owner] ix = commitTx c ms [owner] post := by
      unfold runInc executeChainTxn
      dsimp only
      rw [hDisp]
    have hRun : handleSubmitReceipt ACC_MEM_LO (serializeTx c ms [owner] ix pid) = .ok () post :=
      (dispatch_eq_of_opcode (op := 2)
        (opcodeInput_of_bounds hS1.bounds 2 (by decide) (by decide))).symm.trans hDisp
    obtain ⟨_, _, _, _, _, _, _, _, hpSub, hc1, hc2, hc3, _, hSub⟩ :=
      incentives_submitReceipt_readonly_and_anti_double_count ACC_MEM_LO
        (serializeTx c ms [owner] ix pid) post (sp_ge 265 (by decide)) sp_le hRun
    obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_of_bounds hS1.bounds hpSub
    have hT := nextCursor_eq_of_bounds hS1.bounds (j := 0) (by simp) hc1
    have hP := nextCursor_eq_of_bounds hS1.bounds (j := 1) (by simp) (hT ▸ hc2)
    have hK := nextCursor_eq_of_bounds hS1.bounds (j := 2) (by simp) (hP ▸ hc3)
    subst hT
    subst hP
    subst hK
    have hSpanPool := slot_spanValid hS1 (j := 2) (by simp) (sz := EpochPool.size)
      (le_size_add_pad (by decide))
    have hSpanChk := slot_spanValid hS1 (j := 3) (by simp) (sz := ReceiptCheckpoint.size)
      (le_size_add_pad (by decide))
    have hDisjKP := slot_data_disjoint hS1 (i := 3) (j := 2) (by simp) (by simp)
      (by decide) (sz1 := ReceiptCheckpoint.size) (sz2 := EpochPool.size)
      (le_size_add_pad (by decide)) (le_size_add_pad (by decide))
    have hW := (hSub.2.2.2.2.2.2.2.2 hSpanChk hSpanPool hDisjKP).1
    have hMem := mem_eq_of_data_writesOnly hS1 hW
      (DirtyKeys := fun k => k = pool ∨ k = chk)
      (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · refine ⟨3, by simp, Or.inr rfl, rfl, ?_⟩
          dsimp only
          exact le_size_add_pad (by decide)
        · refine ⟨2, by simp, Or.inl rfl, rfl, ?_⟩
          dsimp only
          exact le_size_add_pad (by decide))
    have hWPool : metaIsWritable ms pool = true := by
      simp [metaIsWritable, ms]
    have hWChk : metaIsWritable ms chk = true := by
      simp [metaIsWritable, ms]
    have hPBM := bytesMatch_post_of_hdr_kept hS1 hLive (j := 2) (by simp) hWPool
      (by
        simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        omega)
      (hMem.2 2 (by simp)).1 (hMem.2 2 (by simp)).2
    have hKBM := bytesMatch_post_of_hdr_kept hS1 hLive (j := 3) (by simp) hWChk
      (by
        simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        omega)
      (hMem.2 3 (by simp)).1 (hMem.2 3 (by simp)).2
    have hPoolEq := hPBM.2.pool (by
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hPBM ⊢
      omega)
    have hChkEq := hKBM.2.chk (by
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hKBM ⊢
      omega)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hPoolEq hChkEq
    have hPoolPos : 0 < (poolOf (runInc c pid ms [owner] ix) pool).totalScore.toNat := by
      rw [hRunEq, poolOf, hPoolEq]
      exact hEval.1
    have hChkPos : 0 < (chkOf (runInc c pid ms [owner] ix) chk).epochScore.toNat := by
      rw [hRunEq, chkOf, hChkEq]
      exact hEval.2
    cases hPool : (runInc c pid ms [owner] ix).accts pool with
    | none =>
      simp only [poolOf, Chain.acctOrEmpty, hPool] at hPoolPos
      have hZ : (EpochPool.readBytes ByteArray.empty).totalScore.toNat = 0 := by decide
      omega
    | some p' =>
      cases hChk : (runInc c pid ms [owner] ix).accts chk with
      | none =>
        simp only [chkOf, Chain.acctOrEmpty, hChk] at hChkPos
        have hZ : (ReceiptCheckpoint.readBytes ByteArray.empty).epochScore.toNat = 0 := by decide
        omega
      | some k' =>
        simp only [poolOf, Chain.acctOrEmpty, hPool] at hPoolPos
        simp only [chkOf, Chain.acctOrEmpty, hChk] at hChkPos
        exact ⟨c, pid, cfg, target, pool, chk, receipt, owner, p', k',
          hS1, hS2, hLive, hOk, hPool, hChk, hPoolPos, hChkPos, hBad⟩

theorem op2_nv_proved : Op2SubmitReceiptNV :=
  op2_nv_of_eval
    (mk_localTxSetup (by decide +kernel) (by decide) (by decide) (by decide))
    (mk_localTxSetup (by decide +kernel) (by decide) (by decide) (by decide))
    (live_of_mkChain _ _ _ (by decide))
    (by decide +kernel) (by decide +kernel) op2_dispatch_eval

end Percolator.Incentives.Proofs
