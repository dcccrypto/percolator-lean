import Percolator.Core.Audit.Withdraw
import Percolator.Verify.AbstractVaultSpecsCollateral
import Percolator.Verify.PromiseCoreKernelFootprints
import Percolator.Verify.PromiseCoreWaveHandlersLiq

/-!
# Percolator.Core.Proofs.Withdraw

Kernel-pure proofs for REAL compiled `Percolator.Core.dispatch` Op 7
(`IxOp.withdrawCollateral`, `VaultOps.handleWithdrawCollateral` compiled directly from
`Percolator.Core.Impl.withdrawCollateralHandler` / `withdrawAction` + `withdrawTransferCall`):
1. Direct `withdrawAction` (`Query.CpiUpdate2`) extraction (`withdraw_eval_of_ok`).
2. Proofs of `WithdrawCollateralBooksAndOwner`, `WithdrawCollateralIMAtCurrentMarks`,
   and `WithdrawCollateralRejectsUnsigned` directly over `VaultOps.handleWithdrawCollateral`.
3. Concrete outer-existential non-vacuity witnesses for all 3 Op 7 promises (including an
   active 1-leg portfolio witness at `mmBps = 2800 ≥ 2800`).
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiReadback
open LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.VaultOps
open Percolator.Verify.AbstractVaultSpecs Percolator.Verify.TypedChainComposition

/-! ### 1. Direct Op 7 Dispatch & `withdrawAction` Extraction -/

private theorem dispatch_op7_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.withdrawCollateral) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleWithdrawCollateral ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  have hLen : 1 ≤ (UInt64.ofNat ix.size).toNat := by
    have hSzLt : ix.size < 2 ^ 64 := by
      have := S.bounds.2.2
      omega
    rw [UInt64.toNat_ofNat_of_lt' hSzLt]
    exact hPos
  have hByte : S.slots.sPre.readU8 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8) = IxOp.withdrawCollateral := by
    have h0 := S.ixByte 0 hPos
    rw [u64_add_0] at h0
    exact h0.trans hOp
  change Percolator.Core.dispatch ACC_MEM_LO S.slots.sPre = handleWithdrawCollateral ACC_MEM_LO S.slots.sPre
  rw [dispatch_eq_route S.slots.validInput.parseIxOnly_valid hLen, hByte]
  rfl

private theorem withFrame_empty_eq (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) :
    withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = serializeTx c ms sg ix pid :=
  rfl

private theorem vaultLive_to_transferFunds {c : Chain} {ms : List TxAccMeta}
    (hL : VaultLive c ms) : ExitViewAuto.TransferFunds c ms :=
  ⟨hL.1, hL.2⟩

private theorem withdraw_eval_of_ok {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {post : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.withdrawCollateral)
    (hRun : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post) :
    ∃ (hLen : 7 ≤ ms.length) (r : WithdrawRead) (res : UInt64 × UInt64 × UInt64),
      let x := Query.inputs c ms sg ix pid (withdrawIdx hLen)
      9 ≤ ix.size ∧ withdrawAction.read.eval x = .ok r ∧ (withdrawCompute r).eval = .ok res := by
  have hH : handleWithdrawCollateral ACC_MEM_LO
      (withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler)) = .ok () post := by
    rw [withFrame_empty_eq, ← dispatch_op7_eq S hPos hOp]
    exact hRun
  unfold handleWithdrawCollateral at hH
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _, hp, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨rfl, b, nd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl⟩ :=
    parseStrict7Trail_bundle (s := withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler))
      (progId := pid) S.bounds rfl hp
  unfold Query.CpiUpdate2.run at hH
  obtain ⟨len, hH⟩ := SvmPeel.bind_require_ok hH
  have hLenNat : 9 ≤ ix.size := by
    have h9 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true len)
    dsimp only at h9
    have hIxFit : ix.size < UInt64.size := by
      have := S.bounds.2.2
      change ix.size < 2 ^ 64
      omega
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxFit] at h9
    exact h9
  let bFull : TxSlotBundle c ms sg ix pid ms.length :=
    ⟨b.hB, Nat.le_refl _, fun i => if hlt : i.val < 7 then b.nonDup ⟨i.val, hlt⟩ else false,
     fun i hi => by
       split at hi
       · rename_i hlt
         exact b.hNonDup ⟨i.val, hlt⟩ hi
       · cases hi⟩
  let idx := withdrawIdx b.hLen
  let x := Query.inputs c ms sg ix pid idx
  have hCurEq : (⟨fun i : WithdrawSlot => match i with
      | .dex => b.slotPtr 0 | .pfl => b.slotPtr 1 | .owner => b.slotPtr 2
      | .dest => b.slotPtr 3 | .mint => b.slotPtr 4 | .vault => b.slotPtr 5
      | .tok => b.slotPtr 6,
      { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size }, b.progIdPtr⟩ :
      Query.Cursor WithdrawSlot) = Query.slotCursor bFull idx := by
    congr 1
    funext i
    cases i
    all_goals rfl
  have hNdFull : ∀ i : WithdrawSlot, bFull.nonDup (idx i) = true := by
    intro i
    cases i
    · exact nd 0
    · exact nd 1
    · exact nd 2
    · exact nd 3
    · exact nd 4
    · exact nd 5
    · exact nd 6
  have hDec := Query.decodeSlots (l := 9) (t := withFrame .empty (b.sPreCpi defaultCpiHandler)) bFull idx hNdFull
    (Query.Update.memStackOr_of_mem_eq rfl) hLenNat
  have hReadRun := withdrawAction.read.valid hDec (withdrawAction_bounded x hLenNat)
  obtain ⟨r, sR, hRdStep, hH⟩ := (bind_ok_iff ..).mp hH
  have hRdStep' : withdrawAction.read.run (Query.slotCursor bFull idx)
      (withFrame .empty (b.sPreCpi defaultCpiHandler)) = .ok r sR := hCurEq ▸ hRdStep
  rw [hReadRun] at hRdStep'
  cases hEvRd : withdrawAction.read.eval x with
  | error e =>
    rw [hEvRd] at hRdStep'
    cases hRdStep'
  | ok r' =>
    rw [hEvRd] at hRdStep'
    cases hRdStep'
    obtain ⟨_, sClk, _, hH⟩ := (bind_ok_iff ..).mp hH
    obtain ⟨res, _, hCompRun, _⟩ := (bind_ok_iff ..).mp hH
    rw [(withdrawAction.compute r _).valid sClk] at hCompRun
    cases hEvComp : (withdrawCompute r).eval with
    | error e =>
      change Query.result sClk (withdrawCompute r).eval = _ at hCompRun
      rw [hEvComp] at hCompRun
      cases hCompRun
    | ok res' =>
      exact ⟨b.hLen, r, res', hLenNat, hEvRd, hEvComp⟩

/-! ### 2. Promise 5 (`WithdrawCollateralBooksAndOwner`) & Promise 7 (`WithdrawCollateralRejectsUnsigned`) -/

private theorem dexSolvent_sub_capital {d : Dex} {amt : UInt64}
    (hTc : amt ≤ d.totalCapital) (hVb : amt ≤ d.vaultBalance) (hSol : dexSolvent d) :
    dexSolvent { d with vaultBalance := d.vaultBalance - amt, totalCapital := d.totalCapital - amt } := by
  unfold dexSolvent at *
  dsimp only
  rw [UInt64.toNat_sub_of_le _ _ hTc, UInt64.toNat_sub_of_le _ _ hVb]
  have hTcN := UInt64.le_iff_toNat_le.mp hTc
  have hVbN := UInt64.le_iff_toNat_le.mp hVb
  omega

theorem withdrawCollateralBooksAndOwner_proved : WithdrawCollateralBooksAndOwner := by
  intro c pid ms sg ix S hLive hNe22 hPos hOp hOk
  have hSuc : ∃ post, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post := by
    unfold coreOk Contract.succeeded at hOk
    cases hR : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
    | err _ _ =>
      rw [hR] at hOk
      cases hOk
    | ok u post =>
      cases u
      exact ⟨post, rfl⟩
  obtain ⟨post, hRun⟩ := hSuc
  have hH : handleWithdrawCollateral ACC_MEM_LO
      (withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler)) = .ok () post := by
    rw [withFrame_empty_eq, ← dispatch_op7_eq S hPos hOp]
    exact hRun
  obtain ⟨hLen, r, res, _, hEvRd, hEvComp⟩ := withdraw_eval_of_ok S hPos hOp hRun
  obtain ⟨hSg2, _, _, _, _, _, _, _, _, _, hOwn, hTokP, hMint, hVault, hMintOwn, hVaultOwn, _, hPosAmt, hrEq⟩ :=
    (withdrawAction_read_eval_ok_iff _ r).mp hEvRd
  obtain ⟨hCapLe, hAddFit, hMarg, hTcLe, hVbLe, _⟩ := (withdrawCompute_eval_ok_iff r res).mp hEvComp
  obtain ⟨b', _, _, _, _, _, _, hRes, hLegs, _, _, _, _⟩ :=
    handleWithdrawCollateral_complete S.bounds (defaultCpiHandler_satisfies_cpiPolicyAgave pid)
      hNe22 (vaultLive_to_transferFunds hLive) .empty hH
  rcases ms with _ | ⟨dex, _ | ⟨pfl, _ | ⟨owner, _ | ⟨destTok, _ | ⟨mint, _ | ⟨vault, _ | ⟨tok, rest⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | (simp at hLen)
    | skip
  have hExec : runCore c pid (dex :: pfl :: owner :: destTok :: mint :: vault :: tok :: rest) sg ix =
      commitTx c (dex :: pfl :: owner :: destTok :: mint :: vault :: tok :: rest) sg post := by
    simp [runCore, executeChainTxn, hRun]
  have hSgMem : owner.key ∈ sg := of_decide_eq_true hSg2
  have hCapLe' : byteArrayReadU64 ix 1 ≤ (PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data).capital := by
    rw [hrEq] at hCapLe
    exact hCapLe
  have hTcLe' : byteArrayReadU64 ix 1 ≤ (Dex.readBytes (c.acctOrEmpty dex.key).data).totalCapital := by
    rw [hrEq] at hTcLe
    exact hTcLe
  have hVbLe' : byteArrayReadU64 ix 1 ≤ (Dex.readBytes (c.acctOrEmpty dex.key).data).vaultBalance := by
    rw [hrEq] at hVbLe
    exact hVbLe
  have hMargNat :
      (PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data).totalIm.toNat ≤
        ((PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data).capital - byteArrayReadU64 ix 1).toNat +
          (PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data).totalLockedMm.toNat := by
    have hM := UInt64.le_iff_toNat_le.mp hMarg
    rw [u64_add_toNat_noWrap hAddFit] at hM
    rw [hrEq] at hM
    exact hM
  obtain ⟨d', hdFound, _, _, hdRead⟩ := hRes.1.dexCommit
  obtain ⟨p', hpFound, _, _, hpRead⟩ := hRes.1.stateCommit
  obtain ⟨p'', hpFound'', hLegsEq⟩ := hLegs
  rw [hpFound] at hpFound''
  cases hpFound''
  refine ⟨dex, pfl, owner, destTok, mint, vault, tok, rest, d', p', rfl,
    hPosAmt, ⟨hOwn, hCapLe', hMargNat⟩, hSgMem,
    ⟨hVault.symm, hMint.symm, hTokP, hMintOwn, hVaultOwn⟩,
    hTcLe', hVbLe',
    hExec ▸ hdFound, hdRead,
    fun hSol => by
      rw [hdRead]
      exact dexSolvent_sub_capital hTcLe' hVbLe' hSol,
    hExec ▸ hpFound, ⟨hpRead, hLegsEq⟩,
    ⟨hExec ▸ hRes.1.others, hExec ▸ hRes.1.othersNone⟩,
    fun hTok => by
      rw [hExec]
      have hVp := hRes.2 hTok
      exact ⟨trivial, ⟨hVp.debit, hVp.credit⟩, hVp.untouched⟩⟩

theorem withdrawCollateralRejectsUnsigned_proved : WithdrawCollateralRejectsUnsigned := by
  intro c pid dex pfl owner destTok mint vault tok rest sg ix ms S hPos hOp hBad
  have hFail : ∀ post, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) ≠ .ok () post := by
    intro post hRun
    obtain ⟨hLen7, r, res, _, hEvRd, hEvComp⟩ := withdraw_eval_of_ok S hPos hOp hRun
    obtain ⟨hSg2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPosAmt, hrEq⟩ :=
      (withdrawAction_read_eval_ok_iff _ r).mp hEvRd
    obtain ⟨hCapLe, hAddFit, hMarg, _, _, _⟩ := (withdrawCompute_eval_ok_iff r res).mp hEvComp
    rw [hrEq] at hCapLe hAddFit hMarg
    have hPflEq : (inputs c ms sg ix pid (withdrawIdx hLen7)).acct .pfl = c.acctOrEmpty pfl.key := rfl
    have hIxEq : (inputs c ms sg ix pid (withdrawIdx hLen7)).ix = ix := rfl
    rw [hIxEq] at hPosAmt
    rw [hPflEq, hIxEq] at hCapLe hAddFit hMarg
    dsimp only [PortfolioHeader.readBytes, PortfolioHeader.capitalOff,
      PortfolioHeader.totalLockedMmOff, PortfolioHeader.totalImOff] at hPosAmt hCapLe hAddFit hMarg hBad
    rcases hBad with hNoSig | ⟨_, hZero | hShort | hMargShort⟩
    · exact hNoSig (of_decide_eq_true hSg2)
    · rw [hZero] at hPosAmt
      exact (by decide : ¬ (0 : UInt64) < 0) hPosAmt
    · exact Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp hCapLe) (UInt64.lt_iff_toNat_lt.mp hShort)
    · have hM := UInt64.le_iff_toNat_le.mp hMarg
      rw [u64_add_toNat_noWrap hAddFit] at hM
      omega
  cases hRes : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok u post =>
    cases u
    exact absurd hRes (hFail post)
  | err e post =>
    refine ⟨by simp [coreOk, Contract.succeeded, hRes], by simp [runCore, executeChainTxn, hRes]⟩

/-! ### 4. Promise 6 (`WithdrawCollateralIMAtCurrentMarks`) -/

private theorem ceilDiv_eq_nat (a d : Nat) (hd : 0 < d) :
    Impl.ceilDiv a d = (a + d - 1) / d := by
  unfold Impl.ceilDiv
  by_cases ha : a = 0
  · subst ha
    simp only [true_or, ↓reduceIte, Nat.zero_add]
    exact (Nat.div_eq_of_lt (by omega)).symm
  · have hNe : ¬ (a = 0 ∨ d = 0) := by omega
    rw [ite_eq_right hNe]

private theorem mulDiv64Ceil_eq_ceilDiv {a b d q : UInt64} {s t : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat)
    (h : LeanSVM.Math.mulDiv64Ceil a b d s = .ok q t) :
    q.toNat = Impl.ceilDiv (a.toNat * b.toNat) d.toNat ∧
    (t.stackSp = s.stackSp ∨ t.stackSp = s.stackSp - 8) ∧
    (∀ x : UInt64, (x < s.stackSp - 8 ∨ s.stackSp ≤ x) → t.mem x = s.mem x) := by
  obtain ⟨hdPos, hEq, hSp', hMem⟩ := LeanSVM.Math.mulDiv64Ceil_ok_spec a b d q s t hSp h
  exact ⟨hEq.trans (ceilDiv_eq_nat (a.toNat * b.toNat) d.toNat hdPos).symm, hSp', hMem⟩

private theorem effQtyCeil_eq_legEffQtyNat {L : Leg} {M : Market} {eff : UInt64} {s t : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat)
    (h : effQtyCeil L.rawBasis (legOi L M) (legRaw L M) s = .ok eff t) :
    eff.toNat = legEffQtyNat L M ∧
    (t.stackSp = s.stackSp ∨ t.stackSp = s.stackSp - 8) ∧
    (∀ x : UInt64, (x < s.stackSp - 8 ∨ s.stackSp ≤ x) → t.mem x = s.mem x) := by
  unfold effQtyCeil at h
  unfold legEffQtyNat
  dsimp only
  split at h
  · rename_i hRaw0
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨by simp [hRaw0], Or.inl rfl, fun _ _ => rfl⟩
  · split at h
    · rename_i hRawNe hGe
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
      exact ⟨by simp [hRawNe, hGe], Or.inl rfl, fun _ _ => rfl⟩
    · rename_i hRawNe hLt
      obtain ⟨hEq, hSp', hMem⟩ := mulDiv64Ceil_eq_ceilDiv hSp h
      exact ⟨by simp [hRawNe, hLt, hEq], hSp', hMem⟩

private theorem sp_sub8_toNat {sp : UInt64} (h : 8 ≤ sp.toNat) : (sp - 8).toNat = sp.toNat - 8 :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)

private theorem computeMarginWithAdlFloor_eq {L : Leg} {M : Market} {eff bps exp0 : UInt64}
    {s t : SvmState} (hSp : 16 ≤ s.stackSp.toNat) (hEff : eff.toNat = legEffQtyNat L M)
    (h : computeMarginWithAdlFloor eff (legOi L M) (legRaw L M) M.markPrice bps M.minMm s = .ok exp0 t) :
    exp0.toNat =
      (let e := legEffQtyNat L M
       let raw0 :=
         if e = 0 then 0
         else Impl.ceilDiv (Impl.ceilDiv (e * M.markPrice.toNat) POS_SCALE.toNat * bps.toNat) BPS_DEN.toNat +
           legAdlDustNat e (legOi L M) (legRaw L M)
       if e = 0 then 0 else if raw0 < M.minMm.toNat then M.minMm.toNat else raw0) ∧
    s.stackSp.toNat - 16 ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ s.stackSp.toNat ∧
    (∀ x : UInt64, s.stackSp ≤ x → t.mem x = s.mem x) := by
  unfold computeMarginWithAdlFloor at h
  by_cases hEz : eff = 0
  · subst hEz
    simp only [beq_self_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
    have hE0 : legEffQtyNat L M = 0 := hEff.symm
    exact ⟨by simp [hE0], Nat.sub_le _ _, Nat.le_refl _, fun _ _ => rfl⟩
  · have hEbe : (eff == 0) = false := beq_false_of_ne hEz
    have hEnz : legEffQtyNat L M ≠ 0 := by
      intro hz
      exact hEz (UInt64.toNat_inj.mp (hEff.trans hz))
    simp only [hEbe, Bool.false_eq_true, ↓reduceIte] at h
    unfold computeMarginReq at h
    simp only [hEbe, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨r0, s2, hReq, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨q1, s1, h1, h2⟩ := (bind_ok_iff ..).mp hReq
    obtain ⟨hQ1, hSp1, hMem1⟩ := mulDiv64Ceil_eq_ceilDiv (by omega) h1
    have hSp1Lo : 8 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s.stackSp.toNat := by
      rcases hSp1 with e | e
      · rw [e]
        omega
      · rw [e, sp_sub8_toNat (by omega)]
        omega
    obtain ⟨hR0, hSp2, hMem2⟩ := mulDiv64Ceil_eq_ceilDiv hSp1Lo.1 h2
    obtain ⟨r, s3, hAdd, hP⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hFit, hR, _, rfl⟩ := (checkedAdd64_ok_iff ..).mp hAdd
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hP
    have hDust : (adlDustMargin eff (legOi L M) (legRaw L M)).toNat =
        legAdlDustNat (legEffQtyNat L M) (legOi L M) (legRaw L M) := by
      simp [legAdlDustNat, ← hEff]
    have hRNat : r.toNat =
        Impl.ceilDiv (Impl.ceilDiv (legEffQtyNat L M * M.markPrice.toNat) POS_SCALE.toNat * bps.toNat) BPS_DEN.toNat +
          legAdlDustNat (legEffQtyNat L M) (legOi L M) (legRaw L M) := by
      rw [hR, u64_add_toNat_noWrap hFit, hR0, hQ1, hEff, hDust]
    have hSp2Lo : s.stackSp.toNat - 16 ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ s.stackSp.toNat := by
      rcases hSp1 with e1 | e1
      · rcases hSp2 with e2 | e2
        · rw [e2, e1]
          omega
        · rw [e2, sp_sub8_toNat hSp1Lo.1, e1]
          omega
      · rcases hSp2 with e2 | e2
        · rw [e2, e1, sp_sub8_toNat (by omega)]
          omega
        · rw [e2, sp_sub8_toNat hSp1Lo.1, e1, sp_sub8_toNat (by omega)]
          omega
    refine ⟨?_, hSp2Lo.1, hSp2Lo.2, fun x hx => ?_⟩
    · simp only [hEnz, ↓reduceIte]
      split
      · rename_i hLt
        have hLtN : r.toNat < M.minMm.toNat := UInt64.lt_iff_toNat_lt.mp hLt
        rw [ite_eq_left (hRNat ▸ hLtN)]
      · rename_i hGe
        have hGeN : ¬ r.toNat < M.minMm.toNat := fun hlt => hGe (UInt64.lt_iff_toNat_lt.mpr hlt)
        rw [ite_eq_right (hRNat ▸ hGeN), hRNat]
    · have hx1 : s1.stackSp ≤ x :=
        UInt64.le_iff_toNat_le.mpr (Nat.le_trans hSp1Lo.2 (UInt64.le_iff_toNat_le.mp hx))
      exact (hMem2 x (Or.inr hx1)).trans (hMem1 x (Or.inr hx))

private theorem verifyLegFresh_cachedIm_eq_legExpIm {pfl lp mkt progId cur : UInt64} {s t : SvmState}
    (hSp : 40 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLp : SpanValid lp Leg.size)
    (h : verifyLegFreshAgainstMkt pfl lp mkt progId cur true s = .ok () t) :
    (Leg.read s lp).cachedIm.toNat =
      legExpIm (Leg.read s lp) (Market.read s (AccountView.dataPtr mkt)) := by
  have hSpec := Percolator.Core.Kernels.Specs.verifyLegFreshAgainstMkt_spec pfl lp mkt progId cur true s t h
  obtain ⟨_, _, _, s1, effRaw, s2, expMm0, hEff, hMm, _, hIm⟩ :=
    hSpec.resolve_right fun bad => Bool.noConfusion bad.2.1
  obtain ⟨hEffNat, hSp1, hMem1⟩ := effQtyCeil_eq_legEffQtyNat (by omega) hEff
  have hSp1B : 32 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s.stackSp.toNat := by
    rcases hSp1 with e | e
    · rw [e]
      omega
    · rw [e, sp_sub8_toNat (by omega)]
      omega
  obtain ⟨_, hSp2Lo, hSp2Hi, hMem2⟩ := computeMarginWithAdlFloor_eq (by omega) hEffNat hMm
  obtain ⟨s3, expIm0, hImRun, hCached⟩ := hIm rfl
  obtain ⟨hExpIm0, _, _, hMem3⟩ := computeMarginWithAdlFloor_eq (by omega) hEffNat hImRun
  have hLpEq : Leg.read s3 lp = Leg.read s lp := by
    refine Leg.read_eq_of_mem_agree hLp fun x hx => ?_
    have hAcc : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans (by decide) (Nat.le_trans hLp.1 hx.1)
    have hxS : s.stackSp ≤ x := UInt64.le_iff_toNat_le.mpr (Nat.le_trans hSpHi hAcc)
    have hx1 : s1.stackSp ≤ x := UInt64.le_iff_toNat_le.mpr (Nat.le_trans hSp1B.2 (Nat.le_trans hSpHi hAcc))
    have hx2 : s2.stackSp ≤ x :=
      UInt64.le_iff_toNat_le.mpr (Nat.le_trans hSp2Hi (Nat.le_trans hSp1B.2 (Nat.le_trans hSpHi hAcc)))
    exact ((hMem3 x hx2).trans ((hMem2 x hx1).trans (hMem1 x (Or.inr hxS)))).symm
  rw [hLpEq] at hCached
  rw [hCached]
  unfold legExpIm legMarginNat
  dsimp only at hExpIm0 ⊢
  by_cases hCond : ((Leg.read s lp).rawBasis > 0 && expIm0 < (Market.read s (AccountView.dataPtr mkt)).minMm) = true
  · have ⟨hRawPos, hLtMin⟩ := (Bool.and_eq_true ..).mp hCond
    have hRawPosN : 0 < (Leg.read s lp).rawBasis.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hRawPos)
    have hLtMinN : expIm0.toNat < (Market.read s (AccountView.dataPtr mkt)).minMm.toNat :=
      UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLtMin)
    rw [ite_eq_left hCond, ite_eq_left ⟨hRawPosN, hExpIm0 ▸ hLtMinN⟩]
  · have hNot : ¬ (0 < (Leg.read s lp).rawBasis.toNat ∧
        expIm0.toNat < (Market.read s (AccountView.dataPtr mkt)).minMm.toNat) := by
      rintro ⟨h1, h2⟩
      apply hCond
      exact (Bool.and_eq_true ..).mpr ⟨decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h1),
        decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h2)⟩
    rw [ite_eq_right hCond, ite_eq_right (hExpIm0 ▸ hNot), hExpIm0]

private theorem u64_ofNat_small (n : Nat) (hn : n ≤ 255) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
    change n < 2 ^ 64
    omega)]

private theorem nonDup_slot_header_nw {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) {k : Nat}
    (hk : k < ms.length) :
    STACK_MEM_HI.toNat ≤ (S.slots.slotPtr k).toNat ∧ (S.slots.slotPtr k).toNat + 88 < 2 ^ 64 := by
  have hInf := S.slots.slot_info (i := ⟨k, hk⟩) (S.nonDup ⟨k, hk⟩)
  have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  change STACK_MEM_HI.toNat ≤ (S.slots.slotPtr (⟨k, hk⟩ : Fin ms.length).val).toNat ∧
    (S.slots.slotPtr (⟨k, hk⟩ : Fin ms.length).val).toNat + 88 < 2 ^ 64
  exact ⟨Nat.le_trans hS hInf.1, by omega⟩

private theorem findMktInTrailLoop_slot_idx {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s : SvmState} (S : LocalTxSetup c ms sg ix pid)
    (b : TxSlotBundle c ms sg ix pid 7)
    {key m : Ptr} (hBound : b.specs.length ≤ 255)
    (hAgree : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s.mem x = b.sPre.mem x)
    (n k : Nat) (hEq : b.specs.length - k = n) (hk : k ≤ b.specs.length)
    (hRun : findMktInTrailLoop (if UInt64.ofNat n > 0 then nthCursorAt ACC_MEM_LO b.specs k else 0)
      key (UInt64.ofNat n) s = .ok m s) (hm : m ≠ 0) :
    ∃ r : Fin b.specs.length, k ≤ r.val ∧ m = nthCursorAt ACC_MEM_LO b.specs r.val ∧
      (b.specs[r.val]).isDup = false := by
  induction n generalizing k with
  | zero =>
    rw [findMktInTrailLoop] at hRun
    have hNotPos : ¬ (UInt64.ofNat 0 > 0) := by decide
    rw [dite_eq_right hNotPos] at hRun
    obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp hRun
    exact absurd rfl hm
  | succ n' ih =>
    have hkLt : k < b.specs.length := by omega
    have hkMs : k < ms.length := by
      simpa only [TxSlotBundle.specs, txAccSpecs_length] using hkLt
    have hPos : UInt64.ofNat (n' + 1) > 0 := by
      apply UInt64.lt_iff_toNat_lt.mpr
      rw [u64_ofNat_small (n' + 1) (by omega)]
      change 0 < n' + 1
      omega
    simp only [hPos, ↓reduceIte] at hRun
    rw [findMktInTrailLoop, dite_eq_left hPos] at hRun
    obtain ⟨b0, s1, hLd, hRun⟩ := (bind_ok_iff ..).mp hRun
    have hb0 : b0 = s.mem (nthCursorAt ACC_MEM_LO b.specs k) ∧ s = s1 := by
      unfold rawLoadU8 at hLd
      cases hLd
      exact ⟨rfl, rfl⟩
    obtain ⟨rfl, hS1Eq⟩ := hb0
    rw [← hS1Eq] at hRun
    have hCurLo : STACK_MEM_HI.toNat ≤ (nthCursorAt ACC_MEM_LO b.specs k).toNat := by
      have hToNat := b.validInput.accPtr_toNat (Nat.le_of_lt hkLt)
      have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      change STACK_MEM_HI.toNat ≤ (accPtr ACC_MEM_LO b.specs k).toNat
      rw [hToNat]
      omega
    have hStepNext :
        (do
          let nxt ← AccountView.nextCursor (nthCursorAt ACC_MEM_LO b.specs k)
          findMktInTrailLoop nxt key (UInt64.ofNat (n' + 1) - 1)) s = .ok m s →
        ∃ r : Fin b.specs.length, k ≤ r.val ∧ m = nthCursorAt ACC_MEM_LO b.specs r.val ∧
          (b.specs[r.val]).isDup = false := by
      intro hCont
      obtain ⟨nxt, s3, hSkip, hCont⟩ := (bind_ok_iff ..).mp hCont
      have hPreSkip : AccountView.nextCursor (nthCursorAt ACC_MEM_LO b.specs k) b.sPre =
          .ok (nthCursorAt ACC_MEM_LO b.specs (k + 1)) b.sPre := b.validInput.nextCursor_at hkLt
      have hSkipEq : AccountView.nextCursor (nthCursorAt ACC_MEM_LO b.specs k) s =
          .ok (nthCursorAt ACC_MEM_LO b.specs (k + 1)) s := by
        have hB0 : s.mem (nthCursorAt ACC_MEM_LO b.specs k) = b.sPre.mem (nthCursorAt ACC_MEM_LO b.specs k) :=
          hAgree _ hCurLo
        unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at hPreSkip ⊢
        simp only [bind_ok_iff, SvmState.readU8] at hPreSkip ⊢
        obtain ⟨a, st1, h1, h2⟩ := hPreSkip
        cases h1
        refine ⟨b.sPre.mem (nthCursorAt ACC_MEM_LO b.specs k), s, by rw [hB0], ?_⟩
        by_cases hNd : (b.sPre.mem (nthCursorAt ACC_MEM_LO b.specs k) == ABI.nonDupMarker) = true
        · have hNW : (nthCursorAt ACC_MEM_LO b.specs k).toNat + 88 < 2 ^ 64 :=
            (nonDup_slot_header_nw S hkMs).2
          have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
          have hAdd80 : (nthCursorAt ACC_MEM_LO b.specs k + ABI.accDataLenOffset).toNat =
              (nthCursorAt ACC_MEM_LO b.specs k).toNat + 80 := u64_add_toNat_noWrap (by omega)
          have hLenEq : s.readU64 (nthCursorAt ACC_MEM_LO b.specs k + ABI.accDataLenOffset) =
              b.sPre.readU64 (nthCursorAt ACC_MEM_LO b.specs k + ABI.accDataLenOffset) := by
            refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
            obtain ⟨hxLo, _⟩ := hx
            exact hAgree x (by omega)
          simp only [hNd, ↓reduceIte, bind_ok_iff] at h2 ⊢
          obtain ⟨dlen, st2, h3, h4⟩ := h2
          cases h3
          exact ⟨b.sPre.readU64 (nthCursorAt ACC_MEM_LO b.specs k + ABI.accDataLenOffset), s,
            by rw [hLenEq], by simpa [pure_ok_iff] using h4⟩
        · simp only [hNd, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
          simpa [pure_ok_iff] using h2
      rw [hSkipEq] at hSkip
      cases hSkip
      have hSub : UInt64.ofNat (n' + 1) - 1 = UInt64.ofNat n' := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
          rw [u64_ofNat_small (n' + 1) (by omega)]
          change 1 ≤ n' + 1
          omega))]
        rw [u64_ofNat_small (n' + 1) (by omega), u64_ofNat_small n' (by omega)]
        change n' + 1 - 1 = n'
        omega
      rw [hSub] at hCont
      by_cases hn0 : n' = 0
      · subst hn0
        rw [findMktInTrailLoop] at hCont
        have hNotPos0 : ¬ (UInt64.ofNat 0 > 0) := by decide
        rw [dite_eq_right hNotPos0] at hCont
        obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp hCont
        exact absurd rfl hm
      · have hPos' : UInt64.ofNat n' > 0 := by
          apply UInt64.lt_iff_toNat_lt.mpr
          rw [u64_ofNat_small n' (by omega)]
          change 0 < n'
          omega
        have hRun' : findMktInTrailLoop
            (if UInt64.ofNat n' > 0 then nthCursorAt ACC_MEM_LO b.specs (k + 1) else 0)
            key (UInt64.ofNat n') s = .ok m s := by
          simpa only [hPos', ↓reduceIte] using hCont
        obtain ⟨r, hrGe, hmEq, hNd⟩ := ih (k + 1) (by omega) (by omega) hRun'
        exact ⟨r, by omega, hmEq, hNd⟩
    by_cases hHit : (s.mem (nthCursorAt ACC_MEM_LO b.specs k) == ABI.nonDupMarker) = true
    · rw [ite_eq_left hHit] at hRun
      obtain ⟨eqK, s2, hEqK, hRun⟩ := (bind_ok_iff ..).mp hRun
      have hs2 : s2 = s := (pubkeyEq_ok_iff ..).mp hEqK |>.2
      subst hs2
      by_cases hEqB : eqK = true
      · rw [ite_eq_left hEqB] at hRun
        obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp hRun
        have hMarkPre : b.sPre.mem (nthCursorAt ACC_MEM_LO b.specs k) = ABI.nonDupMarker :=
          (hAgree _ hCurLo).symm.trans (beq_iff_eq.mp hHit)
        exact ⟨⟨k, hkLt⟩, Nat.le_refl _, rfl, nonDup_of_marker_on_validInput b.validInput hkLt hMarkPre⟩
      · rw [ite_eq_right hEqB] at hRun
        exact hStepNext hRun
    · rw [ite_eq_right hHit] at hRun
      exact hStepNext hRun

private theorem checkAllLegsFreshLoop_expIm {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (b : TxSlotBundle c ms sg ix pid 7)
    {fc cur i : Ptr} {s t : SvmState}
    (hf : SpanValid (b.dataPtr 1) portfolioLayout.totalSize)
    (hFcNe : fc ≠ 0)
    (hAgree : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s.mem x = b.sPre.mem x)
    (hNoArr : s.readU64 (fc + 16) = 0)
    (hStart : s.readU64 (fc + 24) =
      if UInt64.ofNat (b.specs.length - 7) > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0)
    (hCnt : s.readU64 (fc + 32) = UInt64.ofNat (b.specs.length - 7))
    (hCtxLo : s.stackSp.toNat ≤ fc.toNat) (hCtxHi : fc.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hSpLo : (MAX_LEGS.toNat - i.toNat) * 48 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : checkAllLegsFreshLoop (b.dataPtr 1) fc cur i true s = .ok () t) :
    ∀ j : UInt64, i ≤ j → j < MAX_LEGS →
      let L := Leg.read b.sPre (legPtrAt (b.dataPtr 1) j)
      isOpenLeg L = true →
      L.cachedIm.toNat = legExpIm L (Market.readBytes (c.acctOrEmpty L.market).data) := by
  by_cases stop : i ≥ MAX_LEGS
  · intro j hji hj
    have := UInt64.le_iff_toNat_le.mp stop
    have := UInt64.le_iff_toNat_le.mp hji
    have := UInt64.lt_iff_toNat_lt.mp hj
    omega
  have hLt : i < MAX_LEGS := UInt64.not_le.mp stop
  have hIn : i.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp hLt
  have hSucc : (i + 1).toNat = i.toNat + 1 := LoopAuto.idx_succ_toNat hLt
  have hLpSpan : SpanValid (legPtrAt (b.dataPtr 1) i) Leg.size :=
    portfolioLayout.slot_spanValid (portfolioLayout.frame_of_spanValid hf) hIn
  have hLegEq : Leg.read s (legPtrAt (b.dataPtr 1) i) = Leg.read b.sPre (legPtrAt (b.dataPtr 1) i) :=
    Leg.read_eq_of_mem_agree hLpSpan fun x hx =>
      (hAgree x (Nat.le_trans hLpSpan.1 hx.1)).symm
  rw [checkAllLegsFreshLoop, dite_eq_right stop] at hRun
  have hStep : ∃ mid, (∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → mid.mem x = s.mem x) ∧
      s.stackSp.toNat - 48 ≤ mid.stackSp.toNat ∧ mid.stackSp.toNat ≤ s.stackSp.toNat ∧
      (isOpenLeg (Leg.read b.sPre (legPtrAt (b.dataPtr 1) i)) = true →
        (Leg.read b.sPre (legPtrAt (b.dataPtr 1) i)).cachedIm.toNat =
          legExpIm (Leg.read b.sPre (legPtrAt (b.dataPtr 1) i))
            (Market.readBytes (c.acctOrEmpty (Leg.read b.sPre (legPtrAt (b.dataPtr 1) i)).market).data)) ∧
      checkAllLegsFreshLoop (b.dataPtr 1) fc cur (i + 1) true mid = .ok () t := by
    obtain ⟨act, s1, hAct, hRun⟩ := (bind_ok_iff ..).mp hRun
    have hActEq : act = (Leg.read s (legPtrAt (b.dataPtr 1) i)).active ∧ s = s1 := by
      cases hAct
      exact ⟨rfl, rfl⟩
    obtain ⟨rfl, hS1Eq⟩ := hActEq
    rw [← hS1Eq] at hRun
    by_cases hActNz : ((Leg.read s (legPtrAt (b.dataPtr 1) i)).active != 0) = true
    · rw [ite_eq_left hActNz] at hRun
      obtain ⟨side, s2, hSide, hRun⟩ := (bind_ok_iff ..).mp hRun
      have hSideEq : side = (Leg.read s (legPtrAt (b.dataPtr 1) i)).side ∧ s = s2 := by
        cases hSide
        exact ⟨rfl, rfl⟩
      obtain ⟨rfl, hS2Eq⟩ := hSideEq
      rw [← hS2Eq] at hRun
      by_cases hSideNf : ((Leg.read s (legPtrAt (b.dataPtr 1) i)).side != SIDE_FLAT) = true
      · rw [ite_eq_left hSideNf] at hRun
        obtain ⟨_, s3, hSlot, hRun⟩ := (bind_ok_iff ..).mp hRun
        cases hSlot
        obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
        simp only [↓reduceIte] at hRun
        obtain ⟨_, s4, hBk, hRun⟩ := (bind_ok_iff ..).mp hRun
        cases hBk
        obtain ⟨_, s5, hLm, hRun⟩ := (bind_ok_iff ..).mp hRun
        cases hLm
        obtain ⟨_, s6, hCm, hRun⟩ := (bind_ok_iff ..).mp hRun
        cases hCm
        obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
        have hFcNz : (fc != 0) = true := bne_iff_ne.mpr hFcNe
        rw [ite_eq_left hFcNz] at hRun
        obtain ⟨⟨⟩, mid, hVmf, hNext⟩ := (bind_ok_iff ..).mp hRun
        have hFoot := Percolator.Verify.PromiseCoreKernelFootprints.verifyLegMktFresh_foot (by omega) hVmf
        have hMidMem : ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → mid.mem x = s.mem x := fun x hx =>
          hFoot.1.mem x (not_or.mpr ⟨Nat.not_lt.mpr hx, id⟩)
        refine ⟨mid, hMidMem, hFoot.2.1, hFoot.2.2, fun _ => ?_, hNext⟩
        unfold verifyLegMktFresh at hVmf
        obtain ⟨pidPtr, sA, hPid, hVmf⟩ := (bind_ok_iff ..).mp hVmf
        cases hPid
        obtain ⟨mktArr, sB, hArr, hVmf⟩ := (bind_ok_iff ..).mp hVmf
        cases hArr
        obtain ⟨nArr, sC, hNArr, hVmf⟩ := (bind_ok_iff ..).mp hVmf
        cases hNArr
        obtain ⟨trSt, sD, hTrSt, hVmf⟩ := (bind_ok_iff ..).mp hVmf
        cases hTrSt
        obtain ⟨trCnt, sE, hTrCnt, hVmf⟩ := (bind_ok_iff ..).mp hVmf
        cases hTrCnt
        have hNArr0 : s.readU64 (fc + FreshCtx.nArrOff) = 0 := hNoArr
        have hTrStEq : s.readU64 (fc + FreshCtx.trailStartOff) =
            if UInt64.ofNat (b.specs.length - 7) > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0 := hStart
        have hTrCntEq : s.readU64 (fc + FreshCtx.trailCntOff) = UInt64.ofNat (b.specs.length - 7) := hCnt
        simp only [hNArr0, hTrStEq, hTrCntEq] at hVmf
        have hNotZ : ¬ ((0 : UInt64) > 0) := by decide
        rw [ite_eq_right hNotZ] at hVmf
        obtain ⟨m0, s0, hM0, hVmf⟩ := (bind_ok_iff ..).mp hVmf
        obtain ⟨rfl, hS0Eq⟩ := (pure_ok_iff ..).mp hM0
        rw [hS0Eq] at hVmf
        have hNotNz0 : ¬ (((0 : UInt64) != 0) = true) := by decide
        rw [ite_eq_right hNotNz0] at hVmf
        have hTrPos : UInt64.ofNat (b.specs.length - 7) > 0 :=
          Classical.byContradiction fun hNotPos => by
            rw [ite_eq_right hNotPos] at hVmf
            obtain ⟨m0', s0', hM0', hVmf⟩ := (bind_ok_iff ..).mp hVmf
            obtain ⟨rfl, hS0'⟩ := (pure_ok_iff ..).mp hM0'
            obtain ⟨hBad, _⟩ := SvmPeel.bind_require_ok hVmf
            exact (by decide : ((0 : UInt64) != 0) ≠ true) hBad
        rw [ite_eq_left hTrPos] at hVmf
        obtain ⟨mFound, sF, hFind, hVmf⟩ := (bind_ok_iff ..).mp hVmf
        obtain ⟨hNe0, hVmf⟩ := SvmPeel.bind_require_ok hVmf
        have hmNe0 : mFound ≠ 0 := by simpa [bne_iff_ne] using hNe0
        obtain ⟨hSfEq, hFindRd⟩ := Percolator.Verify.AbstractTradeAndLiqSpecs.findMktInTrailLoop_readback hFind
        rw [hSfEq] at hFind hVmf
        obtain ⟨hKeyEq, _⟩ := hFindRd hmNe0
        have hBnd : b.specs.length ≤ 255 := by
          simpa only [TxSlotBundle.specs, txAccSpecs_length] using S.bounds.1
        obtain ⟨r, _, rfl, hNdR⟩ :=
          findMktInTrailLoop_slot_idx S b hBnd hAgree (b.specs.length - 7) 7 rfl
            (by simpa only [TxSlotBundle.specs, txAccSpecs_length] using b.hLen) hFind hmNe0
        have hImEq := verifyLegFresh_cachedIm_eq_legExpIm (by omega) hSpHi hLpSpan hVmf
        have hLenM : s.readU64 (nthCursorAt ACC_MEM_LO b.specs r.val + ABI.accDataLenOffset) = Market.size := by
          unfold verifyLegFreshAgainstMkt at hVmf
          obtain ⟨_, hVmf⟩ := PeelFrameAuto.bind_requireKeyEq_ok hVmf
          obtain ⟨dLen, _, hDL, hVmf⟩ := (bind_ok_iff ..).mp hVmf
          cases hDL
          obtain ⟨hEqSz, _⟩ := SvmPeel.bind_require_ok hVmf
          exact beq_iff_eq.mp hEqSz
        have hrMs : r.val < ms.length := by
          simpa only [TxSlotBundle.specs, txAccSpecs_length] using r.isLt
        have hFacts := ConstructiveChainAuto.slotFacts S.slots hrMs (S.nonDup ⟨r.val, hrMs⟩)
        have hPtrEq : nthCursorAt ACC_MEM_LO b.specs r.val = S.slots.slotPtr r.val := rfl
        have ⟨hLoR, hNWR⟩ := nonDup_slot_header_nw S hrMs
        rw [← hPtrEq] at hLoR hNWR
        have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
        have hAdd80 : (nthCursorAt ACC_MEM_LO b.specs r.val + ABI.accDataLenOffset).toNat =
            (nthCursorAt ACC_MEM_LO b.specs r.val).toNat + 80 := u64_add_toNat_noWrap (by omega)
        have hDataLenPre : b.sPre.readU64 (nthCursorAt ACC_MEM_LO b.specs r.val + ABI.accDataLenOffset) =
            Market.size := by
          rw [← hLenM]
          refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
          obtain ⟨hxLo, _⟩ := hx
          exact (hAgree x (by omega)).symm
        have hSzEq : (S.slots.acct ⟨r.val, hrMs⟩).data.size = Market.size.toNat := by
          have hDL : b.sPre.readU64 (nthCursorAt ACC_MEM_LO b.specs r.val + ABI.accDataLenOffset) =
              UInt64.ofNat (S.slots.acct ⟨r.val, hrMs⟩).data.size := hFacts.dataLen
          rw [hDataLenPre] at hDL
          have hFit : (S.slots.acct ⟨r.val, hrMs⟩).data.size < UInt64.size := by
            have := S.bounds.2.1 (ms[r.val]'hrMs) (List.getElem_mem ..)
            change (c.acctOrEmpty (ms[r.val]'hrMs).key).data.size < 2 ^ 64
            omega
          have hN := congrArg UInt64.toNat hDL
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFit] at hN
          exact hN.symm
        have hSpanM : SpanValid (AccountView.dataPtr (nthCursorAt ACC_MEM_LO b.specs r.val)) Market.size :=
          hFacts.spanValid (Nat.le_of_eq hSzEq.symm)
        have hMktAgree : Market.read s (AccountView.dataPtr (nthCursorAt ACC_MEM_LO b.specs r.val)) =
            Market.read b.sPre (AccountView.dataPtr (nthCursorAt ACC_MEM_LO b.specs r.val)) :=
          Market.read_eq_of_mem_agree hSpanM fun x hx =>
            (hAgree x (Nat.le_trans hSpanM.1 hx.1)).symm
        have hMktBytes : Market.read b.sPre (AccountView.dataPtr (nthCursorAt ACC_MEM_LO b.specs r.val)) =
            Market.readBytes (c.acctOrEmpty (S.slots.key ⟨r.val, hrMs⟩)).data :=
          hFacts.readStruct (svm_codec Market) (Nat.le_of_eq hSzEq.symm)
        have hKeySpec : accKey s (nthCursorAt ACC_MEM_LO b.specs r.val) = S.slots.key ⟨r.val, hrMs⟩ := by
          have hKeyOff : ABI.accKeyOffset.toNat = 8 := rfl
          have hAdd8 : (AccountView.keyPtr (nthCursorAt ACC_MEM_LO b.specs r.val)).toNat =
              (nthCursorAt ACC_MEM_LO b.specs r.val).toNat + 8 := u64_add_toNat_noWrap (by omega)
          have hAccK : accKey s (nthCursorAt ACC_MEM_LO b.specs r.val) =
              accKey b.sPre (nthCursorAt ACC_MEM_LO b.specs r.val) := by
            unfold accKey
            refine readPubkey_eq_of_memEqRange (by omega) fun x hx => ?_
            obtain ⟨hxLo, _⟩ := hx
            exact hAgree x (by omega)
          exact hAccK.trans hFacts.key
        have hLegMkt : (Leg.read s (legPtrAt (b.dataPtr 1) i)).market = S.slots.key ⟨r.val, hrMs⟩ := by
          have hRdMkt : readPubkey s (legPtrAt (b.dataPtr 1) i + LegOff.market) =
              (Leg.read s (legPtrAt (b.dataPtr 1) i)).market := rfl
          exact hRdMkt.symm.trans (hKeyEq.symm.trans hKeySpec)
        rw [hMktAgree, hMktBytes, ← hLegMkt, hLegEq] at hImEq
        exact hImEq
      · rw [ite_eq_right hSideNf] at hRun
        refine ⟨s, fun _ _ => rfl, Nat.sub_le _ _, Nat.le_refl _, fun hOpen => ?_, hRun⟩
        rw [← hLegEq] at hOpen
        have hS := (Bool.and_eq_true ..).mp hOpen
        exact absurd hS.2 hSideNf
    · rw [ite_eq_right hActNz] at hRun
      refine ⟨s, fun _ _ => rfl, Nat.sub_le _ _, Nat.le_refl _, fun hOpen => ?_, hRun⟩
      rw [← hLegEq] at hOpen
      have hA := (Bool.and_eq_true ..).mp hOpen
      exact absurd hA.1 hActNz
  obtain ⟨mid, hMidMem, hMidLo, hMidHi, hHere, hNext⟩ := hStep
  have hMidAgree : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → mid.mem x = b.sPre.mem x := fun x hx =>
    (hMidMem x (Nat.le_trans hSpHi hx)).trans (hAgree x hx)
  have hRdCtx (o : Ptr) (ho : o.toNat + 8 ≤ 40) : mid.readU64 (fc + o) = s.readU64 (fc + o) := by
    have hNW : fc.toNat + o.toNat < 2 ^ 64 := by
      have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      omega
    have hAddO : (fc + o).toNat = fc.toNat + o.toNat := u64_add_toNat_noWrap hNW
    refine readU64_eq_of_memEqRange (by
      have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      omega) fun x hx => ?_
    obtain ⟨hxLo, _⟩ := hx
    exact hMidMem x (by omega)
  have hTail := checkAllLegsFreshLoop_expIm S b (fc := fc) (cur := cur) (i := i + 1)
    hf hFcNe hMidAgree ((hRdCtx 16 (by decide)).trans hNoArr) ((hRdCtx 24 (by decide)).trans hStart)
    ((hRdCtx 32 (by decide)).trans hCnt) (Nat.le_trans hMidHi hCtxLo) hCtxHi (by omega)
    (Nat.le_trans hMidHi hSpHi) hNext
  intro j hji hj
  by_cases hEq : j = i
  · subst hEq
    exact hHere
  · exact hTail j (by
      apply UInt64.le_iff_toNat_le.mpr
      have := UInt64.le_iff_toNat_le.mp hji
      have hNe : j.toNat ≠ i.toNat := fun he => hEq (UInt64.toNat_inj.mp he)
      omega) hj
termination_by MAX_LEGS.toNat - i.toNat
decreasing_by omega

private theorem foldl_ite_congr (l : List Nat) (p : Nat → Bool) (f g : Nat → Nat) (init : Nat)
    (h : ∀ j ∈ l, p j = true → f j = g j) :
    l.foldl (fun acc j => if p j then acc + f j else acc) init =
    l.foldl (fun acc j => if p j then acc + g j else acc) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.foldl_cons]
    by_cases hp : p a = true
    · rw [ite_eq_left hp, ite_eq_left hp, h a (List.mem_cons_self ..) hp]
      exact ih _ fun b hb => h b (List.mem_cons_of_mem _ hb)
    · rw [ite_eq_right hp, ite_eq_right hp]
      exact ih _ fun b hb => h b (List.mem_cons_of_mem _ hb)

private theorem sumOpenExpIm_eq_sumOpenCachedIm (c : Chain) (d : ByteArray)
    (h : ∀ j : Nat, j < MAX_LEGS.toNat → isOpenLeg (legAt d j) = true →
      (legAt d j).cachedIm.toNat =
        legExpIm (legAt d j) (Market.readBytes (c.acctOrEmpty (legAt d j).market).data)) :
    sumOpenExpIm c d = sumOpenCachedIm d :=
  foldl_ite_congr (List.range MAX_LEGS.toNat) (fun j => isOpenLeg (legAt d j))
    (fun j => legExpIm (legAt d j) (Market.readBytes (c.acctOrEmpty (legAt d j).market).data))
    (fun j => (legAt d j).cachedIm.toNat) 0
    fun j hj hO => (h j (List.mem_range.mp hj) hO).symm

private theorem foldl_ite_add_eq_map_sum (l : List Nat) (p : Nat → Bool) (f : Nat → Nat) (acc : Nat) :
    l.foldl (fun a j => if p j then a + f j else a) acc =
      acc + (l.map fun j => if p j then f j else 0).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    cases p x
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte, ih]
      omega

/-- Direct bridge from C14 `pflTotalsExact d` to `sumOpenCachedIm d = totalIm.toNat` (exact
    equality, because `pflTotalsExact` guarantees inactive/flat legs have `cachedIm = 0`). -/
theorem sumOpenCachedIm_eq_totalIm_of_pflTotalsExact {d : ByteArray} (hEx : pflTotalsExact d) :
    sumOpenCachedIm d = (PortfolioHeader.readBytes d).totalIm.toNat := by
  obtain ⟨_, _, hIm, hFlat⟩ := hEx
  rw [hIm]
  unfold sumOpenCachedIm sumActiveLegField
  rw [foldl_ite_add_eq_map_sum, Nat.zero_add]
  have hAux : ∀ (ls : List Nat) (acc : Nat),
      ls.foldl (fun s j =>
        let l := legAt d j
        if l.active = 0 then s else s + l.cachedIm.toNat) acc =
      acc + (ls.map fun j =>
        if (legAt d j).active = 0 then 0 else (legAt d j).cachedIm.toNat).sum := by
    intro ls
    induction ls with
    | nil =>
      intro acc
      simp
    | cons j rest ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      by_cases ha : (legAt d j).active = 0
      · simp [ha]
      · simp [ha]
        omega
  rw [hAux, Nat.zero_add]
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  have hj' : j < MAX_LEGS.toNat := List.mem_range.mp hj
  by_cases ha : (legAt d j).active = 0
  · simp [isOpenLeg, ha]
  · by_cases hs : (legAt d j).side = SIDE_FLAT
    · have h0 := (hFlat j hj' (.inr hs)).2.2
      simp [isOpenLeg, ha, hs, h0]
    · simp [isOpenLeg, ha, hs]

private theorem legAt_eq_read_pre {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid 7)
    (hNd1 : b.nonDup 1 = true) (hFit : PflOff.size.toNat ≤ (b.acct 1).data.size)
    (j : Nat) (hj : j < MAX_LEGS.toNat) :
    legAt (b.acct 1).data j = Leg.read b.sPre (legPtrAt (b.dataPtr 1) (UInt64.ofNat j)) :=
  (portfolioLayout.readBytes_pre b (i := 1) hNd1 hFit).2.1 j hj

theorem withdrawCollateralIMAtCurrentMarks_proved : WithdrawCollateralIMAtCurrentMarks := by
  intro c pid ms sg ix S hLive hNe22 hPos hOp hOk
  obtain ⟨dex, pfl, owner, destTok, mint, vault, tok, rest, d', p', hMs,
    _, ⟨_, _, hMargNat⟩, _⟩ :=
    withdrawCollateralBooksAndOwner_proved c pid ms sg ix S hLive hNe22 hPos hOp hOk
  subst hMs
  have hSuc : ∃ post, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx c (dex :: pfl :: owner :: destTok :: mint :: vault :: tok :: rest) sg ix pid) = .ok () post := by
    unfold coreOk Contract.succeeded at hOk
    cases hR : Percolator.Core.dispatch ACC_MEM_LO
        (serializeTx c (dex :: pfl :: owner :: destTok :: mint :: vault :: tok :: rest) sg ix pid) with
    | err _ _ =>
      rw [hR] at hOk
      cases hOk
    | ok u post =>
      cases u
      exact ⟨post, rfl⟩
  obtain ⟨post, hRun⟩ := hSuc
  have hH : handleWithdrawCollateral ACC_MEM_LO
      (withFrame .empty (serializeTxWithCpi c (dex :: pfl :: owner :: destTok :: mint :: vault :: tok :: rest)
        sg ix pid defaultCpiHandler)) = .ok () post := by
    rw [withFrame_empty_eq, ← dispatch_op7_eq S hPos hOp]
    exact hRun
  unfold handleWithdrawCollateral at hH
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _, hp, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨rfl, b, nd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl⟩ :=
    parseStrict7Trail_bundle (s := withFrame .empty
      (serializeTxWithCpi c (dex :: pfl :: owner :: destTok :: mint :: vault :: tok :: rest)
        sg ix pid defaultCpiHandler)) (progId := pid) S.bounds rfl hp
  unfold Query.CpiUpdate2.run at hH
  obtain ⟨len, hH⟩ := SvmPeel.bind_require_ok hH
  have hLenNat : 9 ≤ ix.size := by
    have h9 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true len)
    dsimp only at h9
    have hIxFit : ix.size < UInt64.size := by
      have := S.bounds.2.2
      change ix.size < 2 ^ 64
      omega
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxFit] at h9
    exact h9
  let bFull : TxSlotBundle c (dex :: pfl :: owner :: destTok :: mint :: vault :: tok :: rest) sg ix pid
      (dex :: pfl :: owner :: destTok :: mint :: vault :: tok :: rest).length :=
    ⟨b.hB, Nat.le_refl _, fun i => if hlt : i.val < 7 then b.nonDup ⟨i.val, hlt⟩ else false,
     fun i hi => by
       split at hi
       · rename_i hlt
         exact b.hNonDup ⟨i.val, hlt⟩ hi
       · cases hi⟩
  let idx := withdrawIdx b.hLen
  let x := Query.inputs c (dex :: pfl :: owner :: destTok :: mint :: vault :: tok :: rest) sg ix pid idx
  have hCurEq : (⟨fun i : WithdrawSlot => match i with
      | .dex => b.slotPtr 0 | .pfl => b.slotPtr 1 | .owner => b.slotPtr 2
      | .dest => b.slotPtr 3 | .mint => b.slotPtr 4 | .vault => b.slotPtr 5
      | .tok => b.slotPtr 6,
      { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size }, b.progIdPtr⟩ :
      Query.Cursor WithdrawSlot) = Query.slotCursor bFull idx := by
    congr 1
    funext i
    cases i
    all_goals rfl
  have hNdFull : ∀ i : WithdrawSlot, bFull.nonDup (idx i) = true := by
    intro i
    cases i
    · exact nd 0
    · exact nd 1
    · exact nd 2
    · exact nd 3
    · exact nd 4
    · exact nd 5
    · exact nd 6
  have hDec := Query.decodeSlots (l := 9) (t := withFrame .empty (b.sPreCpi defaultCpiHandler)) bFull idx hNdFull
    (Query.Update.memStackOr_of_mem_eq rfl) hLenNat
  have hReadRun := withdrawAction.read.valid hDec (withdrawAction_bounded x hLenNat)
  obtain ⟨r, sR, hRdStep, hH⟩ := (bind_ok_iff ..).mp hH
  have hRdStep' : withdrawAction.read.run (Query.slotCursor bFull idx)
      (withFrame .empty (b.sPreCpi defaultCpiHandler)) = .ok r sR := hCurEq ▸ hRdStep
  rw [hReadRun] at hRdStep'
  have hEvRd : withdrawAction.read.eval x = .ok r ∧ sR = withFrame .empty (b.sPreCpi defaultCpiHandler) := by
    cases hEv : withdrawAction.read.eval x with
    | error e =>
      rw [hEv] at hRdStep'
      cases hRdStep'
    | ok r' =>
      rw [hEv] at hRdStep'
      cases hRdStep'
      exact ⟨rfl, rfl⟩
  obtain ⟨hEvRd, rfl⟩ := hEvRd
  obtain ⟨_, _, hW1, _, _, _, hO1, hSz1U, hM1, hLink, _, _, _, _, _, _, _, _, _⟩ :=
    (withdrawAction_read_eval_ok_iff x r).mp hEvRd
  have hSz1 : (b.acct 1).data.size = portfolioLayout.totalSize.toNat := by
    have hFit : (b.acct 1).data.size < 2 ^ 64 := by
      have := (b.slot_info (nd 1)).2.1
      omega
    have hX1 : x.acct .pfl = b.acct 1 := rfl
    rw [hX1] at hSz1U
    have hNat := congrArg UInt64.toNat hSz1U
    have hPflEq : PflOff.size.toNat = portfolioLayout.totalSize.toNat := by decide
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFit, hPflEq] at hNat
    exact hNat
  have hSpan1 : SpanValid (b.dataPtr 1) portfolioLayout.totalSize := by
    have hInfo := b.slot_info (nd ⟨1, by decide⟩)
    dsimp only at hInfo
    have hSz1' : (b.acct ⟨1, by decide⟩).data.size = portfolioLayout.totalSize.toNat := hSz1
    have hData : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
    have hLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    exact ⟨by omega, by omega⟩
  simp only [withdrawClock, bind_assoc, pure_bind] at hH
  obtain ⟨curSlot, clk, hClk, hH⟩ := (bind_ok_iff ..).mp hH
  have hReset := serializeTx_resets_runtime c (dex :: pfl :: owner :: destTok :: mint :: vault :: tok :: rest)
    sg ix pid
  have hSp0 : (withFrame .empty (b.sPreCpi defaultCpiHandler)).stackSp = STACK_MEM_HI := hReset.1
  have top0 : (withFrame .empty (b.sPreCpi defaultCpiHandler)).stackSp.toNat ≤ STACK_MEM_HI.toNat :=
    Nat.le_of_eq (congrArg _ hSp0)
  obtain ⟨tClk, hGet, hClkFr, hClkSp, _⟩ := SlotFrameAuto.getClockSlot_succeeds
    (withFrame .empty (b.sPreCpi defaultCpiHandler)) ⟨hSp0 ▸ by decide, top0⟩ (hSp0 ▸ by decide)
  cases ((kernel_getClock_iff ..).mp hClk).symm.trans hGet
  have hClkSp' : clk.stackSp = STACK_MEM_HI - 40 :=
    UInt64.toNat_inj.mp (hClkSp.trans (congrArg (·.toNat - 40) hSp0))
  obtain ⟨fc, _, hAlloc, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨hfc, rfl⟩ := (stackAlloc_ok_iff ..).mp hAlloc
  have hFcEq : fc = STACK_MEM_HI - 80 := by
    have : fc = clk.stackSp - (FreshCtx.size + 7 &&& 18446744073709551608) := hfc
    rw [this, hClkSp']
    decide
  subst hFcEq
  iterate 5 svm_peel hH
  obtain ⟨⟨⟩, _, hLoop, _⟩ := (bind_ok_iff ..).mp hH
  let stStart := ((((({ clk with stackSp := STACK_MEM_HI - 80 }).writeU64
    (STACK_MEM_HI - 80 + FreshCtx.progIdOff) b.progIdPtr).writeU64
    (STACK_MEM_HI - 80 + FreshCtx.mktArrOff) 0).writeU64
    (STACK_MEM_HI - 80 + FreshCtx.nArrOff) 0).writeU64
    (STACK_MEM_HI - 80 + FreshCtx.trailStartOff)
    (if UInt64.ofNat (b.specs.length - 7) > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0)).writeU64
    (STACK_MEM_HI - 80 + FreshCtx.trailCntOff) (UInt64.ofNat (b.specs.length - 7))
  have hS5Agree : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → stStart.mem x = b.sPre.mem x := by
    intro x hx
    have kp (st : SvmState) (o v : Ptr) (ho : o.toNat + 8 ≤ 40) :
        (st.writeU64 (STACK_MEM_HI - 80 + o) v).mem x = st.mem x := by
      refine SplTokenSpecs.writeU64_mem_outside_buf st (STACK_MEM_HI - 80) o v x 40 (by decide) ho ?_
      rintro ⟨_, hHi⟩
      have hTop : (STACK_MEM_HI - 80).toNat + 40 ≤ STACK_MEM_HI.toNat := by decide
      omega
    refine Eq.trans ?_ (hClkFr.memEq x (hSp0 ▸ hx) id)
    simp (disch := decide) only [stStart, kp]
  have hWrOther (st : SvmState) (p q v : Ptr)
      (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64) (hd : spansDisjoint q 8 p 8) :
      (st.writeU64 q v).readU64 p = st.readU64 p := by
    change memReadU64 (st.writeU64 q v).mem p = memReadU64 st.mem p
    rw [← memWriteU64_eq_writeU64_fun]
    exact memReadU64_writeU64_disjoint st.mem q p v hq hp hd
  have hRd16 : stStart.readU64 (STACK_MEM_HI - 80 + 16) = 0 := by
    simp only [stStart]
    rw [hWrOther _ _ _ _ (by decide) (by decide) (by
      unfold spansDisjoint
      decide)]
    rw [hWrOther _ _ _ _ (by decide) (by decide) (by
      unfold spansDisjoint
      decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  have hRd24 : stStart.readU64 (STACK_MEM_HI - 80 + 24) =
      if UInt64.ofNat (b.specs.length - 7) > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0 := by
    simp only [stStart]
    rw [hWrOther _ _ _ _ (by decide) (by decide) (by
      unfold spansDisjoint
      decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  have hRd32 : stStart.readU64 (STACK_MEM_HI - 80 + 32) = UInt64.ofNat (b.specs.length - 7) := by
    simp only [stStart]
    exact SvmState.readU64_writeU64_same _ _ _
  have hSpSt : stStart.stackSp = STACK_MEM_HI - 80 := rfl
  have hLegsIm := checkAllLegsFreshLoop_expIm S b (fc := STACK_MEM_HI - 80) (cur := c.slot) (i := 0)
    hSpan1 (by decide) hS5Agree hRd16 hRd24 hRd32
    (by
      rw [hSpSt]
      exact Nat.le_refl _)
    (by decide)
    (by
      rw [hSpSt]
      decide)
    (by
      rw [hSpSt]
      decide)
    hLoop
  have hLegEqBytes : ∀ j : Nat, j < MAX_LEGS.toNat →
      legAt (c.acctOrEmpty pfl.key).data j = Leg.read b.sPre (legPtrAt (b.dataPtr 1) (UInt64.ofNat j)) :=
    fun j hj => legAt_eq_read_pre b (nd 1) (Nat.le_of_eq hSz1.symm) j hj
  have hOpenIm : ∀ j : Nat, j < MAX_LEGS.toNat →
      isOpenLeg (legAt (c.acctOrEmpty pfl.key).data j) = true →
      (legAt (c.acctOrEmpty pfl.key).data j).cachedIm.toNat =
        legExpIm (legAt (c.acctOrEmpty pfl.key).data j)
          (Market.readBytes (c.acctOrEmpty (legAt (c.acctOrEmpty pfl.key).data j).market).data) := by
    intro j hj hOpen
    have hEqJ := hLegEqBytes j hj
    rw [hEqJ] at hOpen ⊢
    exact hLegsIm (UInt64.ofNat j) (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))
      (UInt64.lt_iff_toNat_lt.mpr (by
        have h8 : MAX_LEGS.toNat = 8 := rfl
        rw [u64_ofNat_small j (by omega)]
        exact hj)) hOpen
  have hSz1Pfl : (c.acctOrEmpty pfl.key).data.size = PflOff.size.toNat :=
    hSz1.trans (congrArg UInt64.toNat portfolioLayout_totalSize.symm)
  have hLookup : ∃ pAcct, c.accts pfl.key = some pAcct := by
    cases hL : c.accts pfl.key with
    | none =>
      have hEmp : (c.acctOrEmpty pfl.key).data.size = 0 := by simp [Chain.acctOrEmpty, hL]
      exact absurd (hEmp.symm.trans hSz1Pfl) (by decide)
    | some pAcct => exact ⟨pAcct, rfl⟩
  obtain ⟨pAcct, hpLookup⟩ := hLookup
  have hEqAcct : c.acctOrEmpty pfl.key = pAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hpLookup
  have hOpenImP : ∀ j : Nat, j < MAX_LEGS.toNat → isOpenLeg (legAt pAcct.data j) = true →
      (legAt pAcct.data j).cachedIm.toNat =
        legExpIm (legAt pAcct.data j) (Market.readBytes (c.acctOrEmpty (legAt pAcct.data j).market).data) := by
    simpa only [hEqAcct] using hOpenIm
  refine ⟨dex, pfl, owner, destTok, mint, vault, tok, rest, pAcct, rfl, hpLookup,
    hEqAcct ▸ hO1, hEqAcct ▸ hSz1Pfl, hEqAcct ▸ hM1, hEqAcct ▸ hLink, hOpenImP, fun hEx => ?_⟩
  rw [sumOpenExpIm_eq_sumOpenCachedIm c pAcct.data hOpenImP,
    sumOpenCachedIm_eq_totalIm_of_pflTotalsExact hEx]
  simpa only [hEqAcct] using hMargNat

/-! ### 5. `#245` Reachable-State Margin Exactness & Unconditional Withdraw IM at Current Marks -/

/-- From `PflMarginExact a`, `sumOpenCachedIm a.data` equals `(pflOf a).totalIm.toNat` (exact equality,
    because `PflFlatZero a` guarantees every active flat leg has `cachedIm = 0`). -/
theorem sumOpenCachedIm_eq_totalIm_of_pflMarginExact {a : ChainAcct} (hM : PflMarginExact a) :
    sumOpenCachedIm a.data = (pflOf a).totalIm.toNat := by
  obtain ⟨_, hIm, hFz⟩ := hM
  rw [hIm]
  unfold sumOpenCachedIm legSum
  rw [foldl_ite_add_eq_map_sum, Nat.zero_add]
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  have hj' : j < MAX_LEGS.toNat := List.mem_range.mp hj
  change (if isOpenLeg (legOf a j) then (legOf a j).cachedIm.toNat else 0) =
    if (legOf a j).active = 0 then 0 else (legOf a j).cachedIm.toNat
  by_cases ha : (legOf a j).active = 0
  · simp [isOpenLeg, ha]
  · by_cases hs : (legOf a j).side = SIDE_FLAT
    · have h0 := (hFz j hj' (.inr hs)).2.1
      simp [isOpenLeg, ha, hs, h0]
    · simp [isOpenLeg, ha, hs]

/-- **#245 Unconditional `WithdrawCollateral` IM Safety at Current Marks on Every Reachable Chain State.**
    Composes the 21-opcode + foreign-program chain-level invariant (`core_compiled_trace_pfl_margin_exact`)
    with `WithdrawCollateralIMAtCurrentMarks` (Promise 6): on ANY chain state `cN` reachable via
    `TypedChainTrace w log c0 cN` from an invariant state `w.Inv c0`, ANY passing real compiled
    `Percolator.Core.dispatch` Op 7 (`WithdrawCollateral`) on `w.dexKey` satisfies:
    1. `totalIm = Σ cachedIm`, `totalMm = Σ cachedMm`, `totalLockedMm = Σ lockedMm`, and `PflFlatZero pAcct`,
    2. every open leg has `cachedIm = legExpIm` at current marks, and
    3. unconditionally (with NO `sumOpenCachedIm ≤ totalIm` premise):
       `sumOpenExpIm cN pAcct.data ≤ (p0.capital - amt).toNat + p0.totalLockedMm.toNat`. -/
theorem core_compiled_trace_withdraw_im_at_current_marks
    {w : TypedWorld} {log : List StepRec} {c0 cN : Chain}
    (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0)
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hSetup : LocalTxSetup cN ms sg ix w.progId) (hLive : VaultLive cN ms)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.withdrawCollateral)
    (hOk : coreOk cN w.progId ms sg ix = true)
    (hDex : ∀ dex rest, ms = dex :: rest → dex.key = w.dexKey) :
    ∃ dex pfl owner destTok mint vault tok rest pAcct,
      ms = dex :: pfl :: owner :: destTok :: mint :: vault :: tok :: rest ∧
      cN.accts pfl.key = some pAcct ∧
      let amt := byteArrayReadU64 ix 1
      let p0 := PortfolioHeader.readBytes pAcct.data
      p0.totalIm.toNat = legSum Leg.cachedIm pAcct ∧
      p0.totalMm.toNat = legSum Leg.cachedMm pAcct ∧
      p0.totalLockedMm.toNat = legSum Leg.lockedMm pAcct ∧
      PflFlatZero pAcct ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → isOpenLeg (legAt pAcct.data j) = true →
        (legAt pAcct.data j).cachedIm.toNat =
          legExpIm (legAt pAcct.data j) (Market.readBytes (cN.acctOrEmpty (legAt pAcct.data j).market).data)) ∧
      sumOpenExpIm cN pAcct.data ≤ (p0.capital - amt).toNat + p0.totalLockedMm.toNat := by
  obtain ⟨dex, pfl, owner, destTok, mint, vault, tok, rest, pAcct, hMs, hpLookup,
    hPOwn, hPSz, hPMag, hPDex, hEach, hImBound⟩ :=
    withdrawCollateralIMAtCurrentMarks_proved cN w.progId ms sg ix hSetup hLive w.hProgNe2022 hPos hOp hOk
  subst hMs
  have hIsPfl : IsPflAcct w.progId pAcct :=
    ⟨hPOwn, hPSz.trans (congrArg UInt64.toNat portfolioLayout_totalSize), hPMag⟩
  have hPflDex : (pflOf pAcct).dex = w.dexKey := hPDex.trans (hDex dex _ rfl)
  obtain ⟨hTotIm, hTotMm, hTotLk, hFlatZ⟩ :=
    Percolator.Verify.PromiseCoreWaveHandlersLiq.core_compiled_trace_pfl_margin_exact
      tr h0 pfl.key pAcct hpLookup hIsPfl hPflDex
  have hExact : pflTotalsExact pAcct.data := by
    have hLegEq : ∀ f : Leg → UInt64, sumActiveLegField f pAcct.data = legSum f pAcct := fun f => by
      have hAux : ∀ (ls : List Nat) (acc : Nat),
          ls.foldl (fun s j =>
            let l := legAt pAcct.data j
            if l.active = 0 then s else s + (f l).toNat) acc =
          acc + (ls.map fun j =>
            if (legOf pAcct j).active = 0 then 0 else (f (legOf pAcct j)).toNat).sum := by
        intro ls
        induction ls with
        | nil =>
          intro acc
          simp
        | cons j rest ih =>
          intro acc
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          rw [ih]
          change (if (legOf pAcct j).active = 0 then acc else acc + (f (legOf pAcct j)).toNat) + _ =
            acc + ((if (legOf pAcct j).active = 0 then 0 else (f (legOf pAcct j)).toNat) + _)
          by_cases ha : (legOf pAcct j).active = 0
          · simp [ha]
          · simp [ha]
            omega
      unfold sumActiveLegField legSum
      rw [hAux, Nat.zero_add]
    refine ⟨hTotLk.trans (hLegEq Leg.lockedMm).symm, hTotMm.trans (hLegEq Leg.cachedMm).symm,
      hTotIm.trans (hLegEq Leg.cachedIm).symm, fun j hj hf => ?_⟩
    obtain ⟨hm, hi, hl⟩ := hFlatZ j hj hf
    exact ⟨hl, hm, hi⟩
  exact ⟨dex, pfl, owner, destTok, mint, vault, tok, rest, pAcct, rfl, hpLookup,
    hTotIm, hTotMm, hTotLk, hFlatZ, hEach, hImBound hExact⟩

end Percolator.Core.Proofs
