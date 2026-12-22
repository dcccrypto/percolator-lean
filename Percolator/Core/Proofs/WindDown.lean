import Percolator.Core.Audit.WindDown
import Percolator.Core.Abi.WindDown
import Percolator.Core.Proofs.SimpleOpsDsl
import Percolator.Verify.AbstractSimpleSpecs
import Percolator.Verify.AbstractTradeAndLiqSpecs
import Percolator.Verify.PromiseCoreWindDownFwd
import Percolator.Verify.PromiseCoreCranksFwd
import Percolator.Verify.PromiseCoreWaveHandlersSimple
import Percolator.Verify.PromiseCoreWaveHandlersTrade
import Percolator.Verify.ClaimResolvedDslSpec
import Percolator.Verify.ClearDeadLegFwdSpec

/-!
# Percolator.Core.Proofs.WindDown

Kernel-pure proofs directly over REAL compiled `Percolator.Core.dispatch` for the
3 wind-down & settlement opcodes (`Op 16 ResolveMarket`, `Op 13 ClearDeadLeg`,
`Op 17 ClaimResolved`), reusing existing `Percolator/Verify/` theorems.
-/
open Lean in
local elab "ta_priv% " id:ident : term => pure (mkConst (mkPrivateNameCore `Percolator.Core.TradeAndLiqOps
    (`Percolator.Core.TradeAndLiqOps ++ id.getId)))

namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ExitViewAuto LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.ExecAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit Percolator.Core.Abi
open Percolator.TypedAccounts
open Percolator.Core.SimpleOps Percolator.Core.TradeAndLiqOps Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractSimpleSpecs
open Percolator.Verify.AbstractTradeAndLiqSpecs
open Percolator.Verify.PromiseCoreWindDownCranksFwd
open Percolator.Verify.PromiseCoreWindDownOpsFwd
open Percolator.Verify.PromiseCoreKernelFootprints
open Percolator.Verify.PromiseCoreKernelFwd
open Percolator.Verify.PromiseCoreCranksFwd
open Percolator.Verify.PromiseCoreWaveHandlersSimple
open Percolator.Verify.PromiseCoreWaveHandlersTrade

/-! ### Shared Dispatch, Frozen-Rule & Solvency Helpers -/

private theorem coreOk_iff_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} :
    coreOk c pid ms sg ix = true ↔
      ∃ post, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post := by
  unfold coreOk Contract.succeeded
  cases h : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | err _ _ =>
    simp
  | ok u post =>
    cases u
    simp

private theorem coreFail_of_no_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hNo : ∀ post, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) ≠ .ok () post) :
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts := by
  cases h : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok u post =>
    cases u
    exact absurd h (hNo post)
  | err _ _ =>
    exact ⟨by simp [coreOk, Contract.succeeded, h], by simp [runCore, executeChainTxn, h]⟩

private theorem dexSolvent_of_sum_eq {d0 d1 : Dex}
    (hSum : bucketSum d1 = bucketSum d0) (hV : d1.vaultBalance = d0.vaultBalance)
    (hSol : dexSolvent d0) : dexSolvent d1 := by
  unfold dexSolvent at *
  unfold bucketSum at hSum
  rw [hV]
  omega

private theorem marketFrozenRules_eq_of_frozen {m0 m1 : Market}
    (hDex : m1.dex = m0.dex) (hFr : mktFrozenFields m1 = mktFrozenFields m0) :
    marketFrozenRules m1 = marketFrozenRules m0 := by
  unfold mktFrozenFields at hFr
  have hA : m1.oracleAuth = m0.oracleAuth ∧ m1.insuranceAuth = m0.insuranceAuth ∧
      m1.bufferAuth = m0.bufferAuth ∧ m1.rewardRecipient = m0.rewardRecipient := by
    simpa [mktAuthKeys] using congrArg Prod.fst hFr
  have hR : m1.marketId = m0.marketId ∧ m1.imBps = m0.imBps ∧ m1.mmBps = m0.mmBps ∧
      m1.liqFeeBps = m0.liqFeeBps ∧ m1.tradeFeeBps = m0.tradeFeeBps ∧
      m1.maxMoveBps = m0.maxMoveBps ∧ m1.maxOi = m0.maxOi ∧ m1.minMm = m0.minMm ∧
      m1.fundingCfg = m0.fundingCfg ∧ m1.maxStaleness = m0.maxStaleness ∧
      m1.maxFrontBps = m0.maxFrontBps := by
    simpa [marketRules] using congrArg Prod.snd hFr
  simp [marketFrozenRules, hDex, hA, hR]

private theorem commitTx_accts_eq_of_dirtyData {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {post : SvmState}
    (b : TxSlotBundle c ms sg ix pid n) {slots : List Nat} {dirty : Pubkey → Prop}
    (hKeys : ∀ i : Fin n, i.val ∈ slots → dirty (b.key i))
    (hDirty : MemStackOr b.sPre post (b.inDirtyDataSlots slots))
    (hLive : Live c ms) {k : Pubkey} (hClean : ¬ dirty k) :
    (commitTx c ms sg post).accts k = c.accts k := by
  have hAgree : ∀ (j : Nat) (hj : j < ms.length), (ms[j]'hj).key = k →
      ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isDup = false →
      let p := accPtr ACC_MEM_LO (txAccSpecs c ms sg) j
      ∀ x : UInt64, inSpanNat (p + 40) (48 + (c.acctOrEmpty k).data.size) x →
        post.mem x = b.sPre.mem x := by
    intro j hj hkj hnd p x hx
    have hI := serializeTx_slot_info c ms sg ix pid b.hB hj hnd
    have hPHi : p.toNat + 88 + (c.acctOrEmpty k).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
      rw [← hkj]
      exact hI.2.1
    have hP40 : (p + 40).toNat = p.toNat + 40 :=
      u64_add_toNat_noWrap (by
        have : (40 : UInt64).toNat = 40 := rfl
        omega)
    have hInFull : inSlotFull p (c.acctOrEmpty (ms[j]'hj).key).data.size x := by
      rw [hkj]
      unfold inSlotFull inSpanNat at hx ⊢
      rw [hP40] at hx
      omega
    apply hDirty x
    intro hBad
    rcases hBad with hStk | hW
    · have hLo : ACC_MEM_LO.toNat ≤ p.toNat := hI.1
      have hStkLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      unfold inSpanNat at hx
      rw [hP40] at hx
      omega
    · obtain ⟨i, hi, ndi, hxi⟩ := b.inDirtyDataSlots_sub_inDirtySlots hW
      have hNe : i.val ≠ j := by
        intro hEq
        apply hClean
        have hK := hKeys i hi
        change dirty (ms[i.val]'(Nat.lt_of_lt_of_le i.isLt b.hLen)).key at hK
        rw [← hkj]
        simpa only [hEq] using hK
      exact inSlotFull_disjoint_of_ne c ms sg ix pid b.hB
        (Nat.lt_of_lt_of_le i.isLt b.hLen) hj hNe (b.hNonDup i ndi) hnd hInFull hxi
  cases hc : c.accts k with
  | some a =>
    have hOrK : c.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, hc]
    exact commitTx_acct_unchanged_of_mem_agree c ms sg ix pid post k a b.hB hc
      (fun hw => hLive k hw a hc) (fun j hj hkj hnd x hx => hAgree j hj hkj hnd x (hOrK ▸ hx))
  | none =>
    by_cases hw : metaIsWritable ms k = true
    · obtain ⟨j, hj, hkj, hnd, hCommit⟩ := commitTx_writable_slot c ms sg post hw
      have hI := serializeTx_slot_info c ms sg ix pid b.hB hj hnd
      have hOrK : (c.acctOrEmpty k).lamports = 0 := by simp [Chain.acctOrEmpty, hc]
      have hPHi : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88 +
          (c.acctOrEmpty k).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
        rw [← hkj]
        exact hI.2.1
      have hP40 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 40).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 40 :=
        u64_add_toNat_noWrap (by
          have : (40 : UInt64).toNat = 40 := rfl
          omega)
      have hP72 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 72 :=
        u64_add_toNat_noWrap (by
          have : ABI.accLamportsOffset.toNat = 72 := rfl
          omega)
      have hLamEq : post.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset) = 0 := by
        have h1 : post.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset) =
            b.sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset) :=
          readU64_eq_of_mem_agree (by
            rw [hP72]
            omega) fun m hm => hAgree j hj hkj hnd m (by
            unfold inSpanNat at hm ⊢
            rw [hP72] at hm
            rw [hP40]
            omega)
        rw [h1]
        change (serializeTx c ms sg ix pid).readU64
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset) = 0
        rw [hI.2.2.2.2.2.1, hkj, hOrK]
      rw [hCommit]
      have hRLam : (readChainAcctFromSlot post k (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
          (c.acctOrEmpty k).executable).lamports = 0 := by
        simpa [readChainAcctFromSlot] using hLamEq
      simp [hRLam]
    · exact (commitTx_readOnly_eq c ms sg post (Bool.eq_false_iff.mpr hw)).trans hc

private theorem resolvedDustSweep_realizedPool_insFronted (D : Dex) (M : Market) :
    (resolvedDustSweep D M).2.realizedPool = 0 ∧ (resolvedDustSweep D M).2.insFronted = 0 := by
  have hEq : resolvedDustSweep D M =
      dustSweepSpec (decide (M.insuranceAuth ≠ Pubkey.zero))
        (decide (M.bufferAuth ≠ Pubkey.zero))
        (decide (M.rewardRecipient ≠ Pubkey.zero)) D M := rfl
  rw [hEq]
  unfold dustSweepSpec
  have hBuf : ∀ (hi hb hr : Bool) (A : Dex) (X : Market),
      (stageOrphanBuf hi hb hr A X).2.realizedPool = X.realizedPool ∧
      (stageOrphanBuf hi hb hr A X).2.insFronted = X.insFronted := by
    intro hi hb hr A X
    unfold stageOrphanBuf
    repeat' split
    all_goals exact ⟨rfl, rfl⟩
  have hIns : ∀ (hi hr : Bool) (A : Dex) (X : Market),
      (stageOrphanIns hi hr A X).2.realizedPool = X.realizedPool ∧
      (stageOrphanIns hi hr A X).2.insFronted = 0 := by
    intro hi hr A X
    unfold stageOrphanIns
    repeat' split
    all_goals exact ⟨rfl, rfl⟩
  have hRes : ∀ (hi hr : Bool) (A : Dex) (X : Market),
      (stageResidual hi hr A X).2.realizedPool = 0 := by
    intro hi hr A X
    unfold stageResidual
    by_cases hPos : X.realizedPool > 0
    · rw [ite_eq_left hPos]
      repeat' split
      all_goals rfl
    · rw [ite_eq_right hPos]
      exact u64_eq_zero_of_not_pos hPos
  let hi := decide (M.insuranceAuth ≠ Pubkey.zero)
  let hb := decide (M.bufferAuth ≠ Pubkey.zero)
  let hr := decide (M.rewardRecipient ≠ Pubkey.zero)
  let r1 := stageResidual hi hr D M
  let r2 := stageOrphanIns hi hr r1.1 r1.2
  have h1 := hRes hi hr D M
  have h2 := hIns hi hr r1.1 r1.2
  have h3 := hBuf hi hb hr r2.1 r2.2
  exact ⟨h3.1.trans (h2.1.trans h1), h3.2.trans h2.2⟩

private theorem sweep_dust_pair_spec {d m p lp : Ptr} (f : Frame d m p lp) {s0 s s' : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (hRes : M.status = STATUS_RESOLVED)
    (h : sweepResolvedDust d m s = .ok () s') :
    (Dex.read s' d, Market.read s' m) =
      if M.totalPosPnl = 0 then resolvedDustSweep D M else (D, M) := by
  have auth : readPubkey s (Market.ptr_insuranceAuth m) = M.insuranceAuth :=
    congrArg Market.insuranceAuth c.rm
  have rewR : readPubkey s (Market.ptr_rewardRecipient m) = M.rewardRecipient :=
    congrArg Market.rewardRecipient c.rm
  unfold sweepResolvedDust at h
  ctx_peel_step h
  split at h
  case isFalse hNp =>
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    have hnz : M.totalPosPnl ≠ 0 := fun h0 => hNp (by simp [h0])
    rw [c.rd, c.rm, ite_eq_right hnz]
  case isTrue hPz =>
    have hp0 : M.totalPosPnl = 0 := by simpa [c.rm] using hPz
    rw [ite_eq_left hp0]
    iterate 3 ctx_peel_step h
    rw [auth, rewR] at h
    extract_lets jpS at h
    have hjpS {s1 : SvmState} {D1 : Dex} {M1 : Market} (c : Ctx s0 s1 d m p lp D1 M1 H L)
        (hb : M1.bufferAuth = M.bufferAuth) (h : jpS () s1 = .ok () s') :
        (Dex.read s' d, Market.read s' m) = stageOrphanBuf
          (decide (M.insuranceAuth ≠ Pubkey.zero))
          (decide (M.bufferAuth ≠ Pubkey.zero))
          (decide (M.rewardRecipient ≠ Pubkey.zero)) D1 M1 := by
      dsimp only [jpS] at h
      ctx_peel_step h
      have bAuth : readPubkey s1 (Market.ptr_bufferAuth m) = M1.bufferAuth :=
        congrArg Market.bufferAuth c.rm
      rw [bAuth, hb] at h
      repeat' (first | ctx_peel_step h | split at h)
      all_goals
        obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
        rw [c.rd, c.rm]
        dsimp only [stageOrphanBuf]
        simp only [Bool.not_not, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at *
        all_goals try simp only [*, ne_eq, decide_true, decide_false, not_true_eq_false,
          not_false_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.and_true,
          Bool.and_false, Bool.not_true, Bool.not_false]
    clear_value jpS
    have hEqDust : resolvedDustSweep D M =
        dustSweepSpec (decide (M.insuranceAuth ≠ Pubkey.zero))
          (decide (M.bufferAuth ≠ Pubkey.zero))
          (decide (M.rewardRecipient ≠ Pubkey.zero)) D M := rfl
    rw [hEqDust]
    repeat' (first | ctx_peel_step h | split at h)
    all_goals
      first
      | exact absurd (beq_iff_eq.mpr hRes) (by assumption)
      | (have hj := hjpS c rfl h
         rw [hj]
         dsimp only [dustSweepSpec, stageResidual, stageOrphanIns]
         simp only [Bool.not_not, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq,
           decide_eq_false_iff_not, ne_eq, Classical.not_not] at *
         all_goals first
           | exact absurd (And.left (by assumption : _ = Pubkey.zero ∧ ¬_ = Pubkey.zero)) (by assumption)
           | exact absurd (by assumption : _ = Pubkey.zero)
               (And.right (by assumption : _ = Pubkey.zero ∧ ¬_ = Pubkey.zero))
           | exact absurd ⟨by assumption, by assumption⟩
               (by assumption : ¬(_ = Pubkey.zero ∧ ¬_ = Pubkey.zero))
           | simp only [*, ↓reduceIte, decide_true, decide_false, not_true_eq_false,
               not_false_eq_true, true_and, false_and])

/-! ### 1. Op 16 (`ResolveMarket`): Promises & Non-Vacuity Witnesses -/

theorem resolveMarketTransitions_proved : ResolveMarketTransitions := by
  refine ⟨resolveMarket_refines_dispatch, ?_⟩
  intro c pid ms sg ix S hLive hPos hOp hOk
  obtain ⟨post, hRun⟩ := coreOk_iff_ok.mp hOk
  have hH : handleResolveMarket ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post := by
    erw [dispatch_route S hPos, hOp] at hRun
    exact hRun
  have hEff := resolveMarket_effect S.bounds hLive hH
  obtain ⟨b1, d1, m1, hd1, hm1, hDex1, hWd1, hOiL, hOiS, hRawL, hRawS, hAct, hNz⟩ := hEff.1
  obtain ⟨b, d, m, hd, hm, hIsD, hIsM, _, hMem, hEqPost, hBuckets, _, _, _⟩ := hEff.2
  have hLen : 2 ≤ ms.length := b.tx.hLen
  rcases ms with _ | ⟨dex, _ | ⟨mkt, rest⟩⟩
  · simp at hLen
  · simp at hLen
  have hdEq : d1 = d := Option.some.inj (hd1.symm.trans hd)
  have hmEq : m1 = m := Option.some.inj (hm1.symm.trans hm)
  subst d1 m1
  have hDirty : MemStackOr b.tx.sPre post (b.tx.inDirtyDataSlots [0, 1]) :=
    hMem.weaken fun x hx => by
      rcases hx with hxD | hxM
      · exact slotDirty b.tx (b.allNonDup 0) (by simp) (acctFit b.tx hd hIsD.2.1) hxD
      · exact slotDirty b.tx (b.allNonDup 1) (by simp) (acctFit b.tx hm hIsM.2.1) hxM
  obtain ⟨d', hd', _, _, _, dRead⟩ := Dex.readBytes_commitTx b.tx rfl hDirty (b.allNonDup 0)
    hd (hIsD.2.1 ▸ Nat.le_refl _) b.dex_writable (hLive _ b.dex_writable _ hd)
  obtain ⟨m', hm', _, _, _, mRead⟩ := Market.readBytes_commitTx b.tx rfl hDirty (b.allNonDup 1)
    hm (hIsM.2.1 ▸ Nat.le_refl _) b.mkt_writable (hLive _ b.mkt_writable _ hm)
  have hExec : runCore c pid (dex :: mkt :: rest) sg ix =
      commitTx c (dex :: mkt :: rest) sg post := by
    simp [runCore, executeChainTxn, hRun]
  have hdC : c.accts dex.key = some d := hd
  have hmC : c.accts mkt.key = some m := hm
  have hD0 : c.acctOrEmpty dex.key = d := by simp [Chain.acctOrEmpty, hdC]
  have hM0 : c.acctOrEmpty mkt.key = m := by simp [Chain.acctOrEmpty, hmC]
  let mMid : Market := { mktOf m with
    status := STATUS_RESOLVED, insFronted := 0,
    resolvedNum := min (mktOf m).realizedPool (mktOf m).totalPosPnl, resolvedDen := (mktOf m).totalPosPnl }
  have hPair : (Dex.readBytes d'.data, Market.readBytes m'.data) =
      if (mktOf m).totalPosPnl == 0 then resolvedDustSweep (dexOf d) mMid else (dexOf d, mMid) := by
    rw [dRead, mRead]
    exact hEqPost
  have hSweepKeep : ∀ (d0 : Dex) (m0 : Market),
      let r := resolvedDustSweep d0 m0
      r.1.vaultBalance = d0.vaultBalance ∧ r.2.status = m0.status ∧
      r.2.resolvedNum = m0.resolvedNum ∧ r.2.resolvedDen = m0.resolvedDen ∧
      r.2.insFronted = 0 ∧ marketFrozenRules r.2 = marketFrozenRules m0 := by
    intro d0 m0
    have hs1 : ∀ (hi hr : Bool) (d1 : Dex) (m1 : Market),
        let r := stageResidual hi hr d1 m1
        r.1.vaultBalance = d1.vaultBalance ∧ r.2.status = m1.status ∧
        r.2.resolvedNum = m1.resolvedNum ∧ r.2.resolvedDen = m1.resolvedDen ∧
        marketFrozenRules r.2 = marketFrozenRules m1 := by
      intro hi hr d1 m1
      dsimp only [stageResidual, marketFrozenRules]
      by_cases h : m1.realizedPool > 0
      · cases hi
        all_goals cases hr
        all_goals simp only [h, Bool.false_eq_true, ↓reduceIte, and_self]
      · simp only [h, ↓reduceIte, and_self]
    have hs2 : ∀ (hi hr : Bool) (d1 : Dex) (m1 : Market),
        let r := stageOrphanIns hi hr d1 m1
        r.1.vaultBalance = d1.vaultBalance ∧ r.2.status = m1.status ∧
        r.2.resolvedNum = m1.resolvedNum ∧ r.2.resolvedDen = m1.resolvedDen ∧
        r.2.insFronted = 0 ∧ marketFrozenRules r.2 = marketFrozenRules m1 := by
      intro hi hr d1 m1
      dsimp only [stageOrphanIns, marketFrozenRules]
      cases hi
      · cases hr
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · by_cases h : m1.insurance > 0
          all_goals simp only [h, Bool.not_false, Bool.true_and, ↓reduceIte, and_self]
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hs3 : ∀ (hi hb hr : Bool) (d1 : Dex) (m1 : Market),
        let r := stageOrphanBuf hi hb hr d1 m1
        r.1.vaultBalance = d1.vaultBalance ∧ r.2.status = m1.status ∧
        r.2.resolvedNum = m1.resolvedNum ∧ r.2.resolvedDen = m1.resolvedDen ∧
        r.2.insFronted = m1.insFronted ∧ marketFrozenRules r.2 = marketFrozenRules m1 := by
      intro hi hb hr d1 m1
      dsimp only [stageOrphanBuf, marketFrozenRules]
      by_cases h : m1.buffer > 0
      · cases hi
        all_goals cases hb
        all_goals cases hr
        all_goals simp only [h, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
          Bool.false_eq_true, decide_true, ↓reduceIte, and_self]
      · simp only [h, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, and_self]
    have hEq : resolvedDustSweep d0 m0 = dustSweepSpec (decide (m0.insuranceAuth ≠ Pubkey.zero))
        (decide (m0.bufferAuth ≠ Pubkey.zero)) (decide (m0.rewardRecipient ≠ Pubkey.zero)) d0 m0 := rfl
    rw [hEq]
    dsimp only [dustSweepSpec]
    let r1 := stageResidual (decide (m0.insuranceAuth ≠ Pubkey.zero))
      (decide (m0.rewardRecipient ≠ Pubkey.zero)) d0 m0
    let r2 := stageOrphanIns (decide (m0.insuranceAuth ≠ Pubkey.zero))
      (decide (m0.rewardRecipient ≠ Pubkey.zero)) r1.1 r1.2
    have a1 := hs1 (decide (m0.insuranceAuth ≠ Pubkey.zero)) (decide (m0.rewardRecipient ≠ Pubkey.zero)) d0 m0
    have a2 := hs2 (decide (m0.insuranceAuth ≠ Pubkey.zero)) (decide (m0.rewardRecipient ≠ Pubkey.zero)) r1.1 r1.2
    have a3 := hs3 (decide (m0.insuranceAuth ≠ Pubkey.zero)) (decide (m0.bufferAuth ≠ Pubkey.zero))
      (decide (m0.rewardRecipient ≠ Pubkey.zero)) r2.1 r2.2
    exact ⟨a3.1.trans (a2.1.trans a1.1), a3.2.1.trans (a2.2.1.trans a1.2.1),
      a3.2.2.1.trans (a2.2.2.1.trans a1.2.2.1), a3.2.2.2.1.trans (a2.2.2.2.1.trans a1.2.2.2.1),
      a3.2.2.2.2.1.trans a2.2.2.2.2.1, a3.2.2.2.2.2.trans (a2.2.2.2.2.2.trans a1.2.2.2.2)⟩
  have hKeep : (Dex.readBytes d'.data).vaultBalance = (dexOf d).vaultBalance ∧
      (Market.readBytes m'.data).status = STATUS_RESOLVED ∧
      (Market.readBytes m'.data).resolvedNum = min (mktOf m).realizedPool (mktOf m).totalPosPnl ∧
      (Market.readBytes m'.data).resolvedDen = (mktOf m).totalPosPnl ∧
      (Market.readBytes m'.data).insFronted = 0 ∧
      marketFrozenRules (Market.readBytes m'.data) = marketFrozenRules (mktOf m) := by
    have hF : Dex.readBytes d'.data = (if (mktOf m).totalPosPnl == 0
        then resolvedDustSweep (dexOf d) mMid else (dexOf d, mMid)).1 := congrArg Prod.fst hPair
    have hS : Market.readBytes m'.data = (if (mktOf m).totalPosPnl == 0
        then resolvedDustSweep (dexOf d) mMid else (dexOf d, mMid)).2 := congrArg Prod.snd hPair
    rw [hF, hS]
    by_cases hP : ((mktOf m).totalPosPnl == 0) = true
    · simp only [hP, ↓reduceIte]
      exact hSweepKeep (dexOf d) mMid
    · simp only [hP, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hVaultEq, hSt, hResN, hResD, hFront0, hFrz⟩ := hKeep
  have hMinLe : (Market.readBytes m'.data).resolvedNum ≤ (Market.readBytes m'.data).resolvedDen := by
    rw [hResN, hResD]
    exact UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64ArithAuto.toNat_min]
      exact Nat.min_le_right _ _)
  refine ⟨dex, mkt, rest, d', m', rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hM0]
    exact hDex1
  · simpa only [hM0] using hWd1
  · simpa only [hM0] using hOiL
  · simpa only [hM0] using hOiS
  · simpa only [hM0] using hRawL
  · simpa only [hM0] using hRawS
  · simpa only [hM0] using hAct
  · exact hExec ▸ hd'
  · exact hExec ▸ hm'
  · exact hSt
  · rw [hM0]
    exact hResN
  · rw [hM0]
    exact hResD
  · exact hMinLe
  · exact hFront0
  · rw [hM0]
    exact hFrz
  · rw [hD0]
    exact hVaultEq
  · intro hSol
    rw [hD0] at hSol
    exact dexSolvent_of_sum_eq (dRead ▸ hBuckets) hVaultEq hSol
  · intro hPnl
    rw [hM0] at hPnl
    obtain ⟨d2, m2, hd2, hm2, hd2Eq, hm2Eq⟩ := hNz hPnl
    have hd2' : d2 = d' := Option.some.inj (hd2.symm.trans hd')
    have hm2' : m2 = m' := Option.some.inj (hm2.symm.trans hm')
    subst hd2' hm2'
    exact ⟨hD0 ▸ hd2Eq, hM0 ▸ hm2Eq⟩
  · intro hPnl0
    rw [hM0] at hPnl0
    have hOut : (Dex.readBytes d'.data, Market.readBytes m'.data) = resolvedDustSweep (dexOf d) mMid := by
      have hB : ((mktOf m).totalPosPnl == 0) = true := beq_iff_eq.mpr hPnl0
      simpa only [hB, ↓reduceIte] using hPair
    have hPool0 : (Market.readBytes m'.data).realizedPool = 0 := by
      have hM : Market.readBytes m'.data = (resolvedDustSweep (dexOf d) mMid).2 := congrArg Prod.snd hOut
      rw [hM]
      exact (resolvedDustSweep_realizedPool_insFronted _ _).1
    exact ⟨hPool0, by
      rw [hD0, hM0]
      exact hOut⟩
  · intro k hkD hkM
    rw [hExec]
    exact commitTx_accts_eq_of_dirtyData b.tx (slots := [0, 1]) (dirty := fun k => k = dex.key ∨ k = mkt.key)
      (fun i hi => by
        rcases i with ⟨_ | _ | j, hj⟩
        · exact .inl rfl
        · exact .inr rfl
        · simp at hi)
      hDirty hLive (by
        intro hOr
        rcases hOr with rfl | rfl
        · exact hkD rfl
        · exact hkM rfl)

theorem resolveMarketRejectsInvalid_proved : ResolveMarketRejectsInvalid := by
  intro c pid dex mkt rest sg ix ms m0 S hPos hOp hBad
  refine coreFail_of_no_ok fun post hRun => ?_
  have hRef := resolveMarket_refines_dispatch c pid ms sg ix (by simp [ms]) (by simp [ms]) S hPos hOp
  let idx : Fin 2 → Fin ms.length := VerifiedHandler.prefixIndex 2 (by simp [ms])
  let x := Query.inputs c ms sg ix pid idx
  have hEn : (resolveMarketHandler.toUpdateNEv.model x 0).Enabled
      (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := hRef.1.mp (coreOk_iff_ok.mpr ⟨post, hRun⟩)
  cases hEv : resolveMarketHandler.toUpdateNEv.eval x 0 with
  | error e =>
    simp [DslMultiWrite.UpdateNEv.model, DslMultiWrite.UpdateNEv.evalWords,
      hEv, DslMultiWrite.UpdateN.contract, Contract.Enabled] at hEn
  | ok p =>
    obtain ⟨_, rv, hRd, _⟩ := (resolveMarketHandler.toUpdateNEv.eval_ok_iff ..).mp hEv
    obtain ⟨_, _, hReadOk⟩ := (VerifiedHandler.guardedRead_eval_ok_iff _ _ _ _ _ _).mp hRd
    have hEx : ∀ {β : Type} {c : Bool} {e : UInt64} {k : Unit → Except UInt64 β} {r : β},
        Except.bind (if c = true then Except.ok () else Except.error e) k = .ok r → c = true ∧ k () = .ok r := by
      intro β c e k r h
      cases c
      · cases h
      · exact ⟨rfl, h⟩
    unfold resolveMarketHandler DslMultiWrite.VerifiedHandlerNEv.mk2 at hReadOk
    dsimp only [Bind.bind, Query.bind, Query.size, Query.check, Query.same, Query.Key.get, Query.byte,
      Query.word, readFieldKey, Pure.pure, Query.pure] at hReadOk
    obtain ⟨_, hReadOk⟩ := hEx hReadOk
    obtain ⟨_, hReadOk⟩ := hEx hReadOk
    dsimp only [Except.bind] at hReadOk
    obtain ⟨_, hReadOk⟩ := hEx hReadOk
    obtain ⟨hSt, hReadOk⟩ := hEx hReadOk
    obtain ⟨hZ, _⟩ := hEx hReadOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hZ
    rcases hBad with hBadSt | hL | hS | hRL | hRS | hA
    · exact hBadSt (beq_iff_eq.mp hSt)
    · exact hL hZ.1.1.1.1
    · exact hS hZ.1.1.1.2
    · exact hRL hZ.1.1.2
    · exact hRS hZ.1.2
    · exact hA hZ.2

private theorem wdResolveGood_setup :
    LocalTxSetup (wdResolveChain STATUS_WINDDOWN 0) (Audit.resolveMetas wdDexKey wdMktKey) []
      (opIx IxOp.resolveMarket) wdPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem wdResolveBad_setup :
    LocalTxSetup (wdResolveChain STATUS_WINDDOWN 1) (Audit.resolveMetas wdDexKey wdMktKey) []
      (opIx IxOp.resolveMarket) wdPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem wdResolveGood_live :
    Live (wdResolveChain STATUS_WINDDOWN 0) (Audit.resolveMetas wdDexKey wdMktKey) := by
  intro k _ a ha
  unfold wdResolveChain WitnessAuto.mkChain at ha
  simp only [List.find?_cons, List.find?_nil] at ha
  split at ha
  · cases ha
    decide
  · split at ha
    · cases ha
      decide
    · cases ha

private theorem wdResolve_good_ok :
    ∃ t m',
      Percolator.Core.dispatch ACC_MEM_LO
        (serializeTx (wdResolveChain STATUS_WINDDOWN 0) (Audit.resolveMetas wdDexKey wdMktKey) []
          (opIx IxOp.resolveMarket) wdPid) = .ok () t ∧
      (commitTx (wdResolveChain STATUS_WINDDOWN 0) (Audit.resolveMetas wdDexKey wdMktKey) [] t).accts wdMktKey =
        some m' ∧
      Market.readBytes m'.data = resolved (Market.readBytes (wdResolveMkt STATUS_WINDDOWN 0).data) := by
  have S := wdResolveGood_setup
  have hF : Funded (wdResolveChain STATUS_WINDDOWN 0) (Audit.resolveMetas wdDexKey wdMktKey) := by
    unfold Funded
    decide +kernel
  have hM : (wdResolveMkt STATUS_WINDDOWN 0).data.size = Market.size.toNat ∧
      byteArrayReadU32 (wdResolveMkt STATUS_WINDDOWN 0).data 0 = MAGIC_MARKET ∧
      (Market.readBytes (wdResolveMkt STATUS_WINDDOWN 0).data).dex = wdDexKey ∧
      (Market.readBytes (wdResolveMkt STATUS_WINDDOWN 0).data).status = STATUS_WINDDOWN ∧
      (Market.readBytes (wdResolveMkt STATUS_WINDDOWN 0).data).oiLong = 0 ∧
      (Market.readBytes (wdResolveMkt STATUS_WINDDOWN 0).data).oiShort = 0 ∧
      (Market.readBytes (wdResolveMkt STATUS_WINDDOWN 0).data).rawBasisLong = 0 ∧
      (Market.readBytes (wdResolveMkt STATUS_WINDDOWN 0).data).rawBasisShort = 0 ∧
      (Market.readBytes (wdResolveMkt STATUS_WINDDOWN 0).data).activeLegs = 0 ∧
      (Market.readBytes (wdResolveMkt STATUS_WINDDOWN 0).data).totalPosPnl ≠ 0 := by
    decide +kernel
  obtain ⟨sM, gM, lk, wd, z1, z2, z3, z4, z5, pnl⟩ := hM
  obtain ⟨t, m', p, hm', hRead⟩ := op16_resolveMarket_constructive (P := witPolicy) S hF
    ⟨by decide, rfl⟩ rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl sM gM lk wd z1 z2 z3 z4 z5 pnl
  exact ⟨t, m', p.run, hm', hRead⟩

theorem resolveMarketTransitionsNV_proved : ResolveMarketTransitionsNV := by
  obtain ⟨t, m', hRun, hm', hRead⟩ := wdResolve_good_ok
  have hOk : coreOk (wdResolveChain STATUS_WINDDOWN 0) wdPid (Audit.resolveMetas wdDexKey wdMktKey) []
      (opIx IxOp.resolveMarket) = true := coreOk_iff_ok.mpr ⟨t, hRun⟩
  obtain ⟨_, _, _, d', m'', hMs, _, _, _, _, _, _, _, hd', hm'', _, _, _, _, _, _, _, hSol, _, _, _⟩ :=
    resolveMarketTransitions_proved.2 _ _ _ _ _ wdResolveGood_setup wdResolveGood_live (by decide) rfl hOk
  simp only [Audit.resolveMetas, List.cons.injEq, List.nil_eq] at hMs
  obtain ⟨rfl, rfl, rfl⟩ := hMs
  have hExec : runCore (wdResolveChain STATUS_WINDDOWN 0) wdPid (Audit.resolveMetas wdDexKey wdMktKey) []
      (opIx IxOp.resolveMarket) =
      commitTx (wdResolveChain STATUS_WINDDOWN 0) (Audit.resolveMetas wdDexKey wdMktKey) [] t := by
    simp [runCore, executeChainTxn, hRun]
  rw [hExec] at hm''
  rw [hm'] at hm''
  cases hm''
  have hD0Sol : dexSolvent (Dex.readBytes wdDexAcct.data) := by
    unfold dexSolvent
    decide +kernel
  have hD0Lookup : (wdResolveChain STATUS_WINDDOWN 0).accts wdDexKey = some wdDexAcct := rfl
  have hD0Sol' : dexSolvent (Dex.readBytes ((wdResolveChain STATUS_WINDDOWN 0).acctOrEmpty wdDexKey).data) := by
    simpa [Chain.acctOrEmpty, hD0Lookup] using hD0Sol
  refine ⟨wdResolveChain STATUS_WINDDOWN 0, wdPid, wdDexKey, wdMktKey, wdDexAcct,
    wdResolveMkt STATUS_WINDDOWN 0, d', m',
    wdResolveGood_setup, wdResolveGood_live,
    by decide, rfl, rfl, rfl, hD0Sol, by decide +kernel, by decide +kernel,
    hOk, hd', hExec ▸ hm', ?_, ?_, ?_, ?_, hSol hD0Sol'⟩
  · rw [hRead]
    rfl
  · rw [hRead]
    decide +kernel
  · rw [hRead]
    decide +kernel
  · rw [hRead]
    rfl

theorem resolveMarketRejectsInvalidNV_proved : ResolveMarketRejectsInvalidNV := by
  obtain ⟨t, _, hRun, _, _⟩ := wdResolve_good_ok
  have hGoodOk : coreOk (wdResolveChain STATUS_WINDDOWN 0) wdPid (Audit.resolveMetas wdDexKey wdMktKey) []
      (opIx IxOp.resolveMarket) = true := coreOk_iff_ok.mpr ⟨t, hRun⟩
  have hBadFail := resolveMarketRejectsInvalid_proved (wdResolveChain STATUS_WINDDOWN 1) wdPid
    ⟨wdDexKey, true⟩ ⟨wdMktKey, true⟩ [] [] (opIx IxOp.resolveMarket)
    wdResolveBad_setup (by decide) rfl
    (.inr (.inl (by decide +kernel)))
  exact ⟨wdResolveChain STATUS_WINDDOWN 1, wdResolveChain STATUS_WINDDOWN 0, wdPid, wdDexKey, wdMktKey,
    wdResolveMkt STATUS_WINDDOWN 1, wdResolveMkt STATUS_WINDDOWN 0,
    wdResolveBad_setup, wdResolveGood_setup,
    by decide, rfl, rfl, rfl, by decide +kernel, by decide +kernel,
    hBadFail.1, hBadFail.2, hGoodOk⟩

/-! ### Shared 3-Account (`dex`, `mkt`, `pfl`) Entry, Margin & Solvency Helpers -/

private theorem dexStep_preserves_dexSolvent {k : DexOp} {D D' : Dex}
    (h : DexStep k D D') (hSol : dexSolvent D) : dexSolvent D' := by
  unfold dexSolvent at *
  cases h with
  | chargeFee f _ hLe hFit =>
    dsimp only
    rw [UInt64.toNat_sub_of_le _ _ hLe, u64_add_toNat_noWrap hFit]
    have := UInt64.le_iff_toNat_le.mp hLe
    omega
  | realizePnl fromR fromIns _ hR hI hFit =>
    dsimp only
    have hRN := UInt64.le_iff_toNat_le.mp hR
    have hIN := UInt64.le_iff_toNat_le.mp hI
    have hSumFit : fromR.toNat + fromIns.toNat < 2 ^ 64 := by omega
    rw [UInt64.toNat_sub_of_le _ _ hR, UInt64.toNat_sub_of_le _ _ hI,
      u64_add_toNat_noWrap (by
        rw [u64_add_toNat_noWrap hSumFit]
        omega),
      u64_add_toNat_noWrap hSumFit]
    omega
  | settleLoser rep toR _ hCap hI hR =>
    dsimp only
    have hSumFit : rep.toNat + toR.toNat < 2 ^ 64 := by
      have := D.totalCapital.toNat_lt
      omega
    have hSubLe : rep + toR ≤ D.totalCapital :=
      UInt64.le_iff_toNat_le.mpr (by
        rw [u64_add_toNat_noWrap hSumFit]
        exact hCap)
    rw [UInt64.toNat_sub_of_le _ _ hSubLe, u64_add_toNat_noWrap hSumFit,
      u64_add_toNat_noWrap hI, u64_add_toNat_noWrap hR]
    omega
  | badDebtCover rep toR _ hBuf hI hR =>
    dsimp only
    have hSumFit : rep.toNat + toR.toNat < 2 ^ 64 := by
      have := D.totalBuffer.toNat_lt
      omega
    have hSubLe : rep + toR ≤ D.totalBuffer :=
      UInt64.le_iff_toNat_le.mpr (by
        rw [u64_add_toNat_noWrap hSumFit]
        exact hBuf)
    rw [UInt64.toNat_sub_of_le _ _ hSubLe, u64_add_toNat_noWrap hSumFit,
      u64_add_toNat_noWrap hI, u64_add_toNat_noWrap hR]
    omega
  | liqFee f _ hCap hVb =>
    dsimp only
    rw [UInt64.toNat_sub_of_le _ _ hCap, UInt64.toNat_sub_of_le _ _ hVb]
    have := UInt64.le_iff_toNat_le.mp hCap
    have := UInt64.le_iff_toNat_le.mp hVb
    omega
  | sweepDustToIns a _ hLe hFit =>
    dsimp only
    rw [UInt64.toNat_sub_of_le _ _ hLe, u64_add_toNat_noWrap hFit]
    have := UInt64.le_iff_toNat_le.mp hLe
    omega
  | sweepDustToFee a _ hLe hFit =>
    dsimp only
    rw [UInt64.toNat_sub_of_le _ _ hLe, u64_add_toNat_noWrap hFit]
    have := UInt64.le_iff_toNat_le.mp hLe
    omega
  | sweepOrphanIns a _ hLe hFit =>
    dsimp only
    rw [UInt64.toNat_sub_of_le _ _ hLe, u64_add_toNat_noWrap hFit]
    have := UInt64.le_iff_toNat_le.mp hLe
    omega
  | sweepOrphanBufToFee a _ hLe hFit =>
    dsimp only
    rw [UInt64.toNat_sub_of_le _ _ hLe, u64_add_toNat_noWrap hFit]
    have := UInt64.le_iff_toNat_le.mp hLe
    omega
  | sweepOrphanBufToIns a _ hLe hFit =>
    dsimp only
    rw [UInt64.toNat_sub_of_le _ _ hLe, u64_add_toNat_noWrap hFit]
    have := UInt64.le_iff_toNat_le.mp hLe
    omega

private theorem dexTrace_preserves_dexSolvent {ok : DexOp → Prop} {D D' : Dex}
    (h : DexTrace ok D D') (hSol : dexSolvent D) : dexSolvent D' := by
  induction h with
  | refl => exact hSol
  | snoc _ hStep ih =>
    obtain ⟨_, _, hSt⟩ := hStep
    exact dexStep_preserves_dexSolvent hSt ih

private structure DmpRaw (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (b : TxSlotBundle c ms sg ix pid 3)
    (d m p : ChainAcct) : Prop where
  hd : c.accts (b.key 0) = some d
  hm : c.accts (b.key 1) = some m
  hp : c.accts (b.key 2) = some p
  isD : IsDexAcct pid d
  isM : IsMktAcct pid m
  isP : IsPflAcct pid p
  nd : ∀ i : Fin 3, b.nonDup i = true
  wr : ∀ i : Fin 3, metaIsWritable ms (b.key i) = true
  pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
  dirty : ∀ {i x : UInt64}, i.toNat < 8 →
    Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) i) x ∨
    inSpan (legPtrAt (b.dataPtr 2) i) Leg.size x → b.inDirtyDataSlots [0, 1, 2] x

private theorem dmp_entry_extract {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {post : SvmState}
    {k : AccountView × AccountView × AccountView × LeanSVM.ByteSlice × Ptr → SolanaM Unit}
    (hB : AgaveTxBounds c ms sg ix)
    (run : (Input.parseStrict3 ACC_MEM_LO PErr.aliasedAccounts >>= fun x => do
      (ta_priv% checkDexMarketPortfolio) x.1 x.2.1 x.2.2.1 x.2.2.2.2
      k x) (serializeTx c ms sg ix pid) = .ok () post) :
    ∃ (b : TxSlotBundle c ms sg ix pid 3) (d m p : ChainAcct),
      DmpRaw c ms sg ix pid b d m p ∧
      k (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2,
        ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8, .ofNat ix.size⟩,
        afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + .ofNat ix.size) b.sPre = .ok () post := by
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
  obtain ⟨⟨dex, mkt, pfl, slice, pidPtr⟩, s1, hParse, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, h3, rfl, rfl, rfl, rfl, rfl, nd0, nd1, nd2⟩ := hv.parseStrict3_ok hParse
  let b : TxSlotBundle c ms sg ix pid 3 := mkStrictBundle hB (txAccSpecs_length .. ▸ h3) fun i => by
    rcases i with ⟨_ | _ | _ | n, hn⟩
    all_goals first | assumption | omega
  have nd : ∀ i, b.nonDup i = true := fun _ => rfl
  svm_symexec run using [ta_priv% checkDexMarketPortfolio]
  have hOwnP : readPubkey b.sPre b.progIdPtr = pid := b.lift_progId
  have acct (i : Fin 3) {sz : UInt64} {magic : UInt32}
      (hO : accOwner b.sPre (b.slotPtr i.val) = readPubkey b.sPre b.progIdPtr)
      (hLn : b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = sz)
      (hMg : b.sPre.readU32 (b.dataPtr i.val) = magic) (h4 : 4 ≤ sz.toNat := by decide) :=
    b.unpack_owned_magic_slot_of_agree (s := b.sPre) (nd i) h4 (fun _ _ => rfl) (hO.trans hOwnP) hLn hMg
  obtain ⟨d, hd, od, sd, md, vd⟩ := acct 0 howned howned_1 howned_2
  obtain ⟨m, hm, om, sm, mm, vm⟩ := acct 1 howned_3 howned_1_1 howned_2_1
  obtain ⟨p, hp, op, sp, mp, vp⟩ := acct 2 howned_4 howned_1_2 howned_2_2
  have wr (i : Fin 3) (h : b.sPre.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) :
      metaIsWritable ms (b.key i) = true := (b.slot_info (nd i)).2.2.2.2.2.2.2.2.1.mp h
  have wrAll : ∀ i : Fin 3, metaIsWritable ms (b.key i) = true := fun i => wr i (by
    rcases i with ⟨_ | _ | _ | n, hn⟩
    all_goals first | assumption | omega)
  have pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) := ⟨vd, vm, vp,
    b.lift_disj_data (by decide) (nd 0) (nd 1) (acctFit b hd sd) (acctFit b hm sm),
    b.lift_disj_data (by decide) (nd 0) (nd 2) (acctFit b hd sd) (acctFit b hp sp),
    b.lift_disj_data (by decide) (nd 1) (nd 2) (acctFit b hm sm) (acctFit b hp sp)⟩
  refine ⟨b, d, m, p, ⟨hd, hm, hp, ⟨od, sd, md⟩, ⟨om, sm, mm⟩, ⟨op, sp, mp⟩, nd, wrAll, pf, ?_⟩, run⟩
  intro i x hi hx
  have leg (h : inSpan (legPtrAt (b.dataPtr 2) i) Leg.size x) : b.inDirtyDataSlots [0, 1, 2] x :=
    slotDirty b (nd 2) (by decide) (acctFit b hp sp)
      (legLayout.elemSpan_sub_totalSpan vp hi ((legLayout_ptr _ i).symm ▸ h))
  rcases hx with (h | h | h | h) | h
  · exact slotDirty b (nd 0) (by decide) (acctFit b hd sd) (inFieldSpans_inSpan vd (by decide) h)
  · exact slotDirty b (nd 1) (by decide) (acctFit b hm sm) (inFieldSpans_inSpan vm (by decide) h)
  · exact slotDirty b (nd 2) (by decide) (acctFit b hp sp) (inFieldSpans_inSpan vp (by decide) h)
  · exact leg (inFieldSpans_inSpan (pf.leg hi).vl (by decide) h)
  · exact leg h

private theorem list_sum_point_change (n i : Nat) (hi : i < n) (g g' : Nat → Nat)
    (hOther : ∀ j, j < n → j ≠ i → g' j = g j) :
    ((List.range n).map g').sum + g i = ((List.range n).map g).sum + g' i := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append,
      List.map_singleton, List.map_singleton, List.sum_singleton, List.sum_singleton]
    by_cases hk : i = k
    · subst hk
      have hEq : (List.range i).map g' = (List.range i).map g :=
        List.map_congr_left fun j hj => hOther j (by
          have := List.mem_range.mp hj
          omega) (by
          have := List.mem_range.mp hj
          omega)
      rw [hEq]
      omega
    · have hLt : i < k := by omega
      have hK : g' k = g k := hOther k (by omega) (Ne.symm hk)
      have hSub := ih hLt (fun j hj hne => hOther j (by omega) hne)
      rw [hK]
      omega

private theorem list_elem_le_sum (n i : Nat) (hi : i < n) (g : Nat → Nat) :
    g i ≤ ((List.range n).map g).sum := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases hk : i = k
    · subst hk
      omega
    · have := ih (by omega)
      omega

private theorem legPtrAt_ofNat_eq (p : Ptr) {j : Nat} (hj : j < 8) :
    legPtrAt p (UInt64.ofNat j) = legLayout.elemPtr p j := by
  have h1 := (legLayout_ptr p (UInt64.ofNat j)).symm
  have hJ : (UInt64.ofNat j).toNat = j := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
      change j < 2 ^ 64
      omega)]
  rw [hJ] at h1
  exact h1

private theorem ctx_other_leg_eq {d m p : Ptr} {i j : UInt64} {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (pf : PFrame d m p) (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : j ≠ i)
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) :
    Leg.read s (legPtrAt p j) = Leg.read s0 (legPtrAt p j) := by
  have hArr := portfolioLayout.frame_of_spanValid pf.vp
  exact Leg.read_eq_of_memStackOr (pf.leg hj).vl c.w fun x hx hw => by
    have hxPfl : inSpan p portfolioLayout.totalSize x :=
      legLayout.elemSpan_sub_totalSpan pf.vp hj ((legLayout_ptr p j).symm ▸ hx)
    rcases hw with hW | hW | hW | hW
    · exact not_inSpan_of_spansDisjoint pf.dp hxPfl (inFieldSpans_inSpan pf.vd (by decide) hW)
    · exact not_inSpan_of_spansDisjoint pf.mp hxPfl (inFieldSpans_inSpan pf.vm (by decide) hW)
    · exact not_inSpan_of_spansDisjoint (pf.leg hj).pl hx
        (inFieldSpans_inSpan (pf.leg hj).vp (by decide) hW)
    · exact not_inSpan_of_spansDisjoint (portfolioLayout.slot_disj_other hArr hi hj hne.symm)
        hx (inFieldSpans_inSpan (pf.leg hi).vl (by decide) hW)

private theorem pflLegSum_point_zero {p0 p1 : ByteArray} {i : Nat} (hi : i < MAX_LEGS.toNat)
    (f : Leg → UInt64) (hAct0 : (Impl.legAt p0 i).active ≠ 0) (hZero1 : f (Impl.legAt p1 i) = 0)
    (hOther : ∀ j, j < MAX_LEGS.toNat → j ≠ i → Impl.legAt p1 j = Impl.legAt p0 j) :
    pflLegSum f p1 + (f (Impl.legAt p0 i)).toNat = pflLegSum f p0 ∧
    (f (Impl.legAt p0 i)).toNat ≤ pflLegSum f p0 := by
  let g : Nat → Nat := fun j => if (Impl.legAt p0 j).active = 0 then 0 else (f (Impl.legAt p0 j)).toNat
  let g' : Nat → Nat := fun j => if (Impl.legAt p1 j).active = 0 then 0 else (f (Impl.legAt p1 j)).toNat
  have hg : g i = (f (Impl.legAt p0 i)).toNat := by simp [g, hAct0]
  have hg' : g' i = 0 := by simp [g', hZero1]
  have hCh := list_sum_point_change MAX_LEGS.toNat i hi g g' fun j hj hne => by
    simp [g, g', hOther j hj hne]
  have hLe := list_elem_le_sum MAX_LEGS.toNat i hi g
  rw [hg, hg'] at hCh
  rw [hg] at hLe
  exact ⟨by simpa [pflLegSum, g, g'] using hCh, by simpa [pflLegSum, g] using hLe⟩

/-! ### 2. Op 13 (`ClearDeadLeg`): Promises & Non-Vacuity Witnesses -/

private def mktSideFields (M : Market) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  (M.oiLong, M.oiShort, M.rawBasisLong, M.rawBasisShort, M.adlLong, M.adlShort, M.activeLegs)

private theorem creditMarketFromLoser_keeps_side_fields {d m p lp : Ptr} (f : Frame d m p lp)
    {s0 s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} {capDeb : UInt64}
    (c : Ctx s0 s d m p lp D M H L) (h : creditMarketFromLoser d m capDeb s = .ok () s') :
    mktSideFields (Market.read s' m) = mktSideFields M := by
  unfold creditMarketFromLoser at h
  repeat' (first | dsimp only at h | ctx_peel_step h | split at h)
  all_goals
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    rw [c.rm]
    try rfl

private theorem settleFirewallLoss_keeps_side_fields {d m p lp : Ptr} (f : Frame d m p lp)
    {s0 s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {posPnl loss : UInt64} {ab : Bool} {ret : UInt64 × UInt64}
    (c : Ctx s0 s d m p lp D M H L)
    (h : settleFirewallLoss d m p lp posPnl loss ab s = .ok ret s') :
    mktSideFields (Market.read s' m) = mktSideFields M := by
  unfold settleFirewallLoss at h
  let pb := if loss < posPnl then loss else posPnl
  have hAfterBurn : ∀ {s1 : SvmState} {M1 : Market},
      Ctx s0 s1 d m p lp D M1 H L → mktSideFields M1 = mktSideFields M →
      (do
        let rem1 := loss - pb
        let freeCap ← PortfolioHeader.get_capital p
        let freeDeb := if rem1 < freeCap then rem1 else freeCap
        if freeDeb > 0 then PortfolioHeader.set_capital p (freeCap - freeDeb)
        let rem2 := rem1 - freeDeb
        let legLock ← Leg.get_lockedMm lp
        let lockDeb := if rem2 < legLock then rem2 else legLock
        if lockDeb > 0 then
          Leg.set_lockedMm lp (legLock - lockDeb)
          let _ ← PortfolioHeader.sub_totalLockedMm p lockDeb
        let sf ← writeOffShortfall d m (rem2 - lockDeb) ab
        let capDeb := freeDeb + lockDeb
        if capDeb > 0 then
          let _ ← Dex.sub_totalCapital d capDeb
          creditMarketFromLoser d m capDeb
        return (posPnl - pb, sf)) s1 = .ok ret s' →
      mktSideFields (Market.read s' m) = mktSideFields M := by
    intro s1 M1 c1 hSide1 h
    obtain ⟨fc, s2, hCapG, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hFcEq, hS2Eq⟩ := (PortfolioHeader.get_capital_ok_iff ..).mp hCapG
    rw [hS2Eq] at h
    have hAfterFree : ∀ {s3 : SvmState} {H3 : PortfolioHeader} {freeDeb : UInt64},
        Ctx s0 s3 d m p lp D M1 H3 L →
        (do
          let rem2 := loss - pb - freeDeb
          let legLock ← Leg.get_lockedMm lp
          let lockDeb := if rem2 < legLock then rem2 else legLock
          if lockDeb > 0 then
            Leg.set_lockedMm lp (legLock - lockDeb)
            let _ ← PortfolioHeader.sub_totalLockedMm p lockDeb
          let sf ← writeOffShortfall d m (rem2 - lockDeb) ab
          let capDeb := freeDeb + lockDeb
          if capDeb > 0 then
            let _ ← Dex.sub_totalCapital d capDeb
            creditMarketFromLoser d m capDeb
          return (posPnl - pb, sf)) s3 = .ok ret s' →
        mktSideFields (Market.read s' m) = mktSideFields M := by
      intro s3 H3 freeDeb c3 h
      obtain ⟨lk, s4, hLkG, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hLkEq, hS4Eq⟩ := (Leg.get_lockedMm_ok_iff ..).mp hLkG
      rw [hS4Eq] at h
      have hAfterLock : ∀ {s5 : SvmState} {H5 : PortfolioHeader} {L5 : Leg} {lockDeb : UInt64},
          Ctx s0 s5 d m p lp D M1 H5 L5 →
          (do
            let sf ← writeOffShortfall d m (loss - pb - freeDeb - lockDeb) ab
            let capDeb := freeDeb + lockDeb
            if capDeb > 0 then
              let _ ← Dex.sub_totalCapital d capDeb
              creditMarketFromLoser d m capDeb
            return (posPnl - pb, sf)) s5 = .ok ret s' →
          mktSideFields (Market.read s' m) = mktSideFields M := by
        intro s5 H5 L5 lockDeb c5 h
        obtain ⟨sf, s6, hWo, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, hWoCases⟩ := writeOffShortfall_spec f _ sf ab s5 s6 c5.rd c5.rm c5.rh c5.rl hWo
        obtain ⟨D6, M6, c6, hSide6⟩ :
            ∃ D6 M6, Ctx s0 s6 d m p lp D6 M6 H5 L5 ∧ mktSideFields M6 = mktSideFields M := by
          rcases hWoCases with ⟨_, cW⟩ | ⟨_, _, D6, M6, cW, _, hM6Eq, _⟩
          · exact ⟨D, M1, c5.trans cW, hSide1⟩
          · exact ⟨D6, M6, c5.trans cW, (by
              rw [hM6Eq]
              rfl : mktSideFields M6 = mktSideFields M1).trans hSide1⟩
        by_cases hCapPos : freeDeb + lockDeb > 0
        · rw [ite_eq_left hCapPos] at h
          have c := c6
          ctx_peel_step h
          obtain ⟨_, s8, hCr, h⟩ := (bind_ok_iff ..).mp h
          obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
          exact (creditMarketFromLoser_keeps_side_fields f c hCr).trans hSide6
        · rw [ite_eq_right hCapPos] at h
          obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
          rw [c6.rm]
          exact hSide6
      by_cases hLkPos : (if loss - pb - freeDeb < lk then loss - pb - freeDeb else lk) > 0
      · rw [ite_eq_left hLkPos] at h
        have c := c3
        iterate 2 ctx_peel_step h
        exact hAfterLock c h
      · rw [ite_eq_right hLkPos] at h
        exact hAfterLock c3 h
    by_cases hFrPos : (if loss - pb < fc then loss - pb else fc) > 0
    · rw [ite_eq_left hFrPos] at h
      have c := c1
      ctx_peel_step h
      exact hAfterFree c h
    · rw [ite_eq_right hFrPos] at h
      exact hAfterFree c1 h
  by_cases hPbPos : (if loss < posPnl then loss else posPnl) > 0
  · rw [ite_eq_left hPbPos] at h
    ctx_peel_step h
    exact hAfterBurn c rfl h
  · rw [ite_eq_right hPbPos] at h
    exact hAfterBurn c rfl h

private theorem settleAndRefreshLeg_keeps_side_fields {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx curSlot sf : UInt64} {ab : Bool} (hi : slotIdx.toNat < 8) {s0 s s' : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p slotIdx) D M H L)
    (hSp : MathSpecs.StackRoom s (40 + 8 + 8))
    (h : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok sf s') :
    mktSideFields (Market.read s' m) = mktSideFields M := by
  have f := pf.leg hi
  have hSFsp : ∀ pp ls sa sb x,
      settleFirewallLoss d m p (legPtrAt p slotIdx) pp ls ab sa = .ok x sb → sb.stackSp = sa.stackSp :=
    fun _ _ _ _ _ hk => UInt64.toNat_inj.mp (Nat.le_antisymm (settleFirewallLoss_foot hk).2.2
      (settleFirewallLoss_foot hk).2.1)
  have hFin : ∀ {sA : SvmState} {DA : Dex} {MA : Market} {HA : PortfolioHeader} {LA : Leg}
      {posPnlA sfA : UInt64},
      Ctx s0 sA d m p (legPtrAt p slotIdx) DA MA HA LA →
      MathSpecs.StackRoom sA 48 →
      mktSideFields MA = mktSideFields M →
      (do
        let posPnl ← realizeWinnerPnl d m p posPnlA
        Leg.set_posPnl (legPtrAt p slotIdx) posPnl
        syncLegMargins m p slotIdx curSlot
        return sfA) sA = .ok sf s' →
      mktSideFields (Market.read s' m) = mktSideFields M := by
    intro sA DA MA HA LA posPnlA sfA cA hSpA hSideA hF
    obtain ⟨pn, sB, hRw, hF⟩ := (bind_ok_iff ..).mp hF
    have hRwSp := (realizeWinnerPnl_foot (hSpA.mono (by decide)).1 hRw).2
    have hWin := realizeWinnerPnl_spec f posPnlA pn sA sB cA.rd cA.rm cA.rh cA.rl (hSpA.mono (by decide)) hRw
    obtain ⟨DB, MB, HB, cB, hSideB⟩ :
        ∃ DB MB HB, Ctx s0 sB d m p (legPtrAt p slotIdx) DB MB HB LA ∧
          mktSideFields MB = mktSideFields MA := by
      rcases hWin with ⟨_, cW⟩ | ⟨_, _, DB, MB, HB, cW, _, _, _, _, hCases⟩
      · exact ⟨DA, MA, HA, cA.trans cW, rfl⟩
      · rcases hCases with ⟨_, _, hMBEq, _⟩ | ⟨_, hMBEq, _, _⟩
        · exact ⟨DB, MB, HB, cA.trans cW, by
            rw [hMBEq]
            rfl⟩
        · exact ⟨DB, MB, HB, cA.trans cW, by
            rw [hMBEq]
            rfl⟩
    obtain ⟨_, sC, hSetPnl, hF⟩ := (bind_ok_iff ..).mp hF
    obtain ⟨rPnl, wPnl⟩ := Leg.read_after_set_posPnl (legPtrAt p slotIdx) pn sB sC f.vl hSetPnl
    rw [cB.rl] at rPnl
    have cC := cB.wL f (by decide) (by decide) rPnl wPnl
    have hSpL := storeU64_sp hSetPnl
    obtain ⟨_, sD, hSync, hF⟩ := (bind_ok_iff ..).mp hF
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hF
    have hSpC : MathSpecs.StackRoom sC 40 :=
      MathSpecs.StackRoom.of_sp_eq (MathSpecs.StackStep.room_after hSpA hRwSp) hSpL
    obtain ⟨_, _, _, _, cSync, _, _, _, _⟩ :=
      syncLegMargins_spec pf hi curSlot sC s' cC.rd cC.rm cC.rh cC.rl hSpC hSync
    rw [cSync.rm]
    exact hSideB.trans hSideA
  have hFinK : ∀ {sA : SvmState} {DA : Dex} {MA : Market} {HA : PortfolioHeader} {LA : Leg}
      {kS posPnlA sfA : UInt64},
      Ctx s0 sA d m p (legPtrAt p slotIdx) DA MA HA LA →
      MathSpecs.StackRoom sA 48 →
      mktSideFields MA = mktSideFields M →
      (do
        Leg.set_entryK (legPtrAt p slotIdx) kS
        let posPnl ← realizeWinnerPnl d m p posPnlA
        Leg.set_posPnl (legPtrAt p slotIdx) posPnl
        syncLegMargins m p slotIdx curSlot
        return sfA) sA = .ok sf s' →
      mktSideFields (Market.read s' m) = mktSideFields M := by
    intro sA DA MA HA LA kS posPnlA sfA cA hSpA hSideA hF
    obtain ⟨_, sB, hSetK, hF⟩ := (bind_ok_iff ..).mp hF
    obtain ⟨rK, wK⟩ := Leg.read_after_set_entryK (legPtrAt p slotIdx) kS sA sB f.vl hSetK
    rw [cA.rl] at rK
    exact hFin (cA.wL f (by decide) (by decide) rK wK)
      (MathSpecs.StackRoom.of_sp_eq hSpA (storeU64_sp hSetK)) hSideA hF
  unfold settleAndRefreshLeg at h
  ctx_peel h
  split at h
  · ctx_peel h
    generalize s.readU64 (m + if (L.side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) = kS at h
    split at h
    · obtain ⟨rg, s1, hk1, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨-, hst1⟩ := mulDiv64Sat_spec (by decide) (hSp.mono (by decide)) hk1
      have c := c.stackOnly f hst1.2.1
      obtain ⟨pn, s2, hk2, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨-, hsp2, -, c2⟩ := creditSatGain_spec f _ _ _ _ _ c.rd c.rm c.rh c.rl hk2
      have hSp2 : MathSpecs.StackRoom s2 48 := ⟨by
        have := hSp.1
        have := hst1.1.1
        rw [hsp2]
        omega, by
        have := hSp.2
        have := hst1.1.2
        rw [hsp2]
        omega⟩
      dsimp only at h
      have hSide2 : ∀ x : UInt64, mktSideFields { M with totalPosPnl := x } = mktSideFields M :=
        fun _ => rfl
      exact hFinK (c.trans c2) hSp2 (hSide2 _) h
    · split at h
      · obtain ⟨ls, s1, hk1, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨-, hst1⟩ := mulDiv64CeilSat_spec (by decide) (hSp.mono (by decide)) hk1
        have c := c.stackOnly f hst1.2.1
        obtain ⟨x, s2, hk2, h⟩ := (bind_ok_iff ..).mp h
        have hS2Side := settleFirewallLoss_keeps_side_fields f c hk2
        obtain ⟨_, _, _, _, D2, M2, H2, L2, c2, _, _, _, _, _, _, _, _, _, _⟩ :=
          settleFirewallLoss_spec f _ _ ab _ s2 x c.rd c.rm c.rh c.rl hk2
        have c := c.trans c2
        have hM2Side : mktSideFields M2 = mktSideFields M := by
          rw [← c.rm]
          exact hS2Side
        have hSt2 : MathSpecs.StackStep s s2 8 := Specs.StackStep.of_sp hst1.1 (hSFsp _ _ _ _ _ hk2)
        have hSp2 : MathSpecs.StackRoom s2 48 := MathSpecs.StackStep.room_after hSp hSt2
        dsimp only at h
        split at h
        · ctx_peel h
          split at h
          · obtain ⟨_, s3, hSetSt, h⟩ := (bind_ok_iff ..).mp h
            obtain ⟨rSt, wSt⟩ := Market.read_after_set_status m STATUS_WINDDOWN s2 s3 f.vm hSetSt
            rw [c.rm] at rSt
            exact hFinK (c.wM f (by decide) (by decide) rSt wSt)
              (MathSpecs.StackRoom.of_sp_eq hSp2 (storeU8_sp hSetSt)) hM2Side h
          · exact hFinK c hSp2 hM2Side h
        · exact hFinK c hSp2 hM2Side h
      · exact hFinK c (hSp.mono (by decide)) rfl h
  · exact hFin c (hSp.mono (by decide)) rfl h

private theorem clearDeadLeg_tail_step {ch : Chain} {dex mkt pfl : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {post sPre5 : SvmState}
    {b : TxSlotBundle ch (dex :: mkt :: pfl :: rest) sg ix pid 3} {d m p : ChainAcct}
    (I : DmpRaw ch (dex :: mkt :: pfl :: rest) sg ix pid b d m p)
    (hLive : Live ch (dex :: mkt :: pfl :: rest))
    (hRun : Percolator.Core.dispatch ACC_MEM_LO (serializeTx ch (dex :: mkt :: pfl :: rest) sg ix pid) = .ok () post)
    {slotIdx slot : UInt64} (hi : slotIdx.toNat < 8)
    {D0 D1 : Dex} {M0 M2 : Market} {H0 H1 : PortfolioHeader} {L0 L1 : Leg}
    (hRdD0 : Dex.readBytes d.data = D0) (hRdM0 : Market.readBytes m.data = M0)
    (hRdP0 : PortfolioHeader.readBytes p.data = H0)
    (hRdL0 : ∀ j : Nat, j < 8 → Impl.legAt p.data j = Leg.read b.sPre (legPtrAt (b.dataPtr 2) (.ofNat j)))
    (hL0 : Leg.read b.sPre (legPtrAt (b.dataPtr 2) slotIdx) = L0)
    (hMktDex0 : M0.dex = dex.key) (hPflDex0 : H0.dex = dex.key)
    (st0 : M0.status = STATUS_ACTIVE ∨ M0.status = STATUS_WINDDOWN)
    (live0 : M0.status ≠ STATUS_RESOLVED)
    (act : L0.active ≠ 0) (hLegMkt0 : L0.market = mkt.key)
    (hSideNe : L0.side ≠ SIDE_FLAT) (hRawPos : 0 < L0.rawBasis)
    (hDM : DM (fun _ => True) false false D0 D1 M0 M2)
    (hAct1Le : 1 ≤ M0.activeLegs)
    (hActEq : M2.activeLegs = M0.activeLegs - 1)
    (hSideStep :
      let isWd := M0.status == STATUS_WINDDOWN
      if L0.side = SIDE_LONG then
        L0.rawBasis ≤ M0.rawBasisLong ∧
        (M0.status = STATUS_ACTIVE →
          M0.oiLong = 0 ∨ legCloseCapNat L0.rawBasis M0.oiLong M0.rawBasisLong = 0) ∧
        (M2.oiLong, M2.rawBasisLong, M2.adlLong) =
          closeSidePost M0.oiLong M0.rawBasisLong L0.rawBasis isWd ∧
        M2.oiShort = M0.oiShort ∧ M2.rawBasisShort = M0.rawBasisShort ∧ M2.adlShort = M0.adlShort
      else
        L0.rawBasis ≤ M0.rawBasisShort ∧
        (M0.status = STATUS_ACTIVE →
          M0.oiShort = 0 ∨ legCloseCapNat L0.rawBasis M0.oiShort M0.rawBasisShort = 0) ∧
        (M2.oiShort, M2.rawBasisShort, M2.adlShort) =
          closeSidePost M0.oiShort M0.rawBasisShort L0.rawBasis isWd ∧
        M2.oiLong = M0.oiLong ∧ M2.rawBasisLong = M0.rawBasisLong ∧ M2.adlLong = M0.adlLong)
    (i3 : L1.active = L0.active)
    (bal : LegMove H0 H1 L0 L1)
    (c : Ctx b.sPre sPre5 (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx)
      D1 M2 H1 { L1 with side := SIDE_FLAT, rawBasis := 0 })
    (hRoom : MathSpecs.StackRoom sPre5 40)
    (h : (do
      syncLegMargins (b.dataPtr 1) (b.dataPtr 2) slotIdx slot
      freeLegIfEmpty (b.dataPtr 2) slotIdx) sPre5 = .ok () post) :
    ∃ dex' mkt' pfl' rest' d' m' p' i,
      dex :: mkt :: pfl :: rest = dex' :: mkt' :: pfl' :: rest' ∧ i < MAX_LEGS.toNat ∧
      let d0 := Dex.readBytes (ch.acctOrEmpty dex'.key).data
      let m0 := Market.readBytes (ch.acctOrEmpty mkt'.key).data
      let p0Data := (ch.acctOrEmpty pfl'.key).data
      let p0 := PortfolioHeader.readBytes p0Data
      let l0 := Impl.legAt p0Data i
      m0.dex = dex'.key ∧ p0.dex = dex'.key ∧
      (m0.status = STATUS_ACTIVE ∨ m0.status = STATUS_WINDDOWN) ∧
      l0.active ≠ 0 ∧ l0.market = mkt'.key ∧ l0.side ≠ SIDE_FLAT ∧ 0 < l0.rawBasis ∧
      (runCore ch pid (dex :: mkt :: pfl :: rest) sg ix).accts dex'.key = some d' ∧
      (runCore ch pid (dex :: mkt :: pfl :: rest) sg ix).accts mkt'.key = some m' ∧
      (runCore ch pid (dex :: mkt :: pfl :: rest) sg ix).accts pfl'.key = some p' ∧
      let d1 := Dex.readBytes d'.data
      let m1 := Market.readBytes m'.data
      let l1 := Impl.legAt p'.data i
      m1.status ≠ STATUS_RESOLVED ∧
      marketFrozenRules m1 = marketFrozenRules m0 ∧
      clearDeadLegMktStep m0 m1 l0 ∧
      l1.side = SIDE_FLAT ∧ l1.rawBasis = 0 ∧
      l1.cachedMm = 0 ∧ l1.cachedIm = 0 ∧ l1.lockedMm = 0 ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ i → Impl.legAt p'.data j = Impl.legAt p0Data j) ∧
      (pflMarginExact p0Data → pflMarginExact p'.data) ∧
      d1.vaultBalance = d0.vaultBalance ∧
      (dexSolvent d0 → dexSolvent d1) ∧
      (∀ k, k ≠ dex'.key → k ≠ mkt'.key → k ≠ pfl'.key →
        (runCore ch pid (dex :: mkt :: pfl :: rest) sg ix).accts k = ch.accts k) := by
  have pf := I.pf
  have f := pf.leg hi
  have hSlotOfNat : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat
  obtain ⟨_, s9, hSync, hFree⟩ := (bind_ok_iff ..).mp h
  obtain ⟨newMm, newIm, hNm, hNi, cSync, lkf, hMt, hIt, -⟩ := syncLegMargins_spec pf hi slot _ _ c.rd c.rm c.rh c.rl
    hRoom hSync
  have cK := c.trans cSync
  have hFlatZ := syncFlatZero (oldLock := L1.lockedMm) (cap := H1.capital) (tlm := H1.totalLockedMm) rfl hNm hNi
  obtain ⟨hFreeW, hClr, hKeep, hOtherLegs, hFreeH, hFreeD, hFreeM⟩ := freeLegIfEmpty_spec pf slotIdx hi s9 post hFree
  have hDirty : MemStackOr b.sPre post (b.inDirtyDataSlots [0, 1, 2]) :=
    (cK.w.weaken fun _ hx => I.dirty hi (.inl hx)).trans_same
      (hFreeW.to_memStackOr.weaken fun _ hx => I.dirty hi (.inr (inFieldSpans_inSpan f.vl (by decide) hx)))
  obtain ⟨d', hd', _, _, _, dRead⟩ := Dex.readBytes_commitTx b rfl hDirty (I.nd 0)
    I.hd (I.isD.2.1 ▸ Nat.le_refl _) (I.wr 0) (hLive _ (I.wr 0) _ I.hd)
  obtain ⟨m', hm', _, _, _, mRead⟩ := Market.readBytes_commitTx b rfl hDirty (I.nd 1)
    I.hm (I.isM.2.1 ▸ Nat.le_refl _) (I.wr 1) (hLive _ (I.wr 1) _ I.hm)
  obtain ⟨p', hp', _, _, _, pRead⟩ := PortfolioHeader.readBytes_commitTx b rfl hDirty (I.nd 2)
    I.hp (by
      rw [I.isP.2.1]
      decide)
    (I.wr 2) (hLive _ (I.wr 2) _ I.hp)
  have hLegsCommit : ∀ j : Nat, j < 8 →
      Impl.legAt p'.data j = Leg.read post (legPtrAt (b.dataPtr 2) (.ofNat j)) := fun j hj => by
    have hR := TypedArrayAuto.StructArrayLens.readElem_commitTx_codec
      (L := legLayout) (svm_codec Leg) b rfl hDirty (I.nd 2)
      I.hp (I.isP.2.1 ▸ Nat.le_refl _) (by decide) (I.wr 2) (hLive _ (I.wr 2) _ I.hp)
    obtain ⟨p'', hp'', _, _, _, hReadAll⟩ := hR
    have hpEq : p'' = p' := Option.some.inj (hp''.symm.trans hp')
    subst hpEq
    rw [legPtrAt_ofNat_eq (b.dataPtr 2) hj]
    change legLayout.readBytes (svm_codec Leg) p''.data j = _
    simpa only [TypedArrayAuto.ArrayLayout.readBytes, Fin.val_two] using hReadAll j hj
  have hOtherPfl : ∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat →
      Impl.legAt p'.data j = Impl.legAt p.data j := fun j hj hne => by
    have hMax8 : MAX_LEGS.toNat = 8 := rfl
    rw [hLegsCommit j (hMax8 ▸ hj), hRdL0 j (hMax8 ▸ hj)]
    have hNeU : UInt64.ofNat j ≠ slotIdx := fun heq => hne (by
      have := congrArg UInt64.toNat heq
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
        change j < 2 ^ 64
        omega)] at this
      exact this)
    have hjU : (UInt64.ofNat j).toNat < 8 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
        change j < 2 ^ 64
        omega)]
      omega
    have hOL : Leg.read post (legPtrAt (b.dataPtr 2) (.ofNat j)) =
        Leg.read s9 (legPtrAt (b.dataPtr 2) (.ofNat j)) :=
      hOtherLegs (UInt64.ofNat j) hjU hNeU
    rw [hOL]
    exact ctx_other_leg_eq pf hi hjU hNeU cK
  have hLegISync : (Leg.read s9 (legPtrAt (b.dataPtr 2) slotIdx)).side = SIDE_FLAT ∧
      (Leg.read s9 (legPtrAt (b.dataPtr 2) slotIdx)).rawBasis = 0 ∧
      (Leg.read s9 (legPtrAt (b.dataPtr 2) slotIdx)).cachedMm = 0 ∧
      (Leg.read s9 (legPtrAt (b.dataPtr 2) slotIdx)).cachedIm = 0 ∧
      (Leg.read s9 (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm = 0 := by
    rw [cK.rl]
    exact ⟨rfl, rfl, hFlatZ.1, hFlatZ.2.1, hFlatZ.2.2⟩
  have hLegIPost : (Impl.legAt p'.data slotIdx.toNat).side = SIDE_FLAT ∧
      (Impl.legAt p'.data slotIdx.toNat).rawBasis = 0 ∧
      (Impl.legAt p'.data slotIdx.toNat).cachedMm = 0 ∧
      (Impl.legAt p'.data slotIdx.toNat).cachedIm = 0 ∧
      (Impl.legAt p'.data slotIdx.toNat).lockedMm = 0 := by
    rw [hLegsCommit slotIdx.toNat hi, hSlotOfNat]
    by_cases hElig : (Leg.read s9 (legPtrAt (b.dataPtr 2) slotIdx)).active ≠ 0 ∧
        (Leg.read s9 (legPtrAt (b.dataPtr 2) slotIdx)).side = SIDE_FLAT ∧
        (Leg.read s9 (legPtrAt (b.dataPtr 2) slotIdx)).rawBasis = 0 ∧
        (Leg.read s9 (legPtrAt (b.dataPtr 2) slotIdx)).posPnl = 0 ∧
        (Leg.read s9 (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm = 0
    · rw [hClr hElig]
      decide
    · rw [hKeep hElig]
      exact hLegISync
  obtain ⟨_, hMd, hMf, _⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using hDM.mkt
  have hStNeRes : M2.status ≠ STATUS_RESOLVED := mt hDM.ins.st.mp live0
  have hExec : runCore ch pid (dex :: mkt :: pfl :: rest) sg ix =
      commitTx ch (dex :: mkt :: pfl :: rest) sg post := by
    simp [runCore, executeChainTxn, hRun]
  have hdC : ch.accts dex.key = some d := I.hd
  have hmC : ch.accts mkt.key = some m := I.hm
  have hpC : ch.accts pfl.key = some p := I.hp
  have hD0 : ch.acctOrEmpty dex.key = d := by simp [Chain.acctOrEmpty, hdC]
  have hM0 : ch.acctOrEmpty mkt.key = m := by simp [Chain.acctOrEmpty, hmC]
  have hP0 : ch.acctOrEmpty pfl.key = p := by simp [Chain.acctOrEmpty, hpC]
  have hD1Eq : Dex.readBytes d'.data = D1 := dRead.trans (hFreeD.trans cK.rd)
  have hM1Eq : Market.readBytes m'.data = M2 :=
    mRead.trans (hFreeM.trans cK.rm)
  have hP1Eq : PortfolioHeader.readBytes p'.data =
      { H1 with
        totalMm := (if H1.totalMm ≥ L1.cachedMm then H1.totalMm - L1.cachedMm else 0) + newMm
        totalIm := (if H1.totalIm ≥ L1.cachedIm then H1.totalIm - L1.cachedIm else 0) + newIm
        capital := (lockRebal L1.lockedMm newMm H1.capital H1.totalLockedMm).2.1
        totalLockedMm := (lockRebal L1.lockedMm newMm H1.capital H1.totalLockedMm).2.2 } :=
    pRead.trans (hFreeH.trans cK.rh)
  have hVaultEq : D1.vaultBalance = D0.vaultBalance := congrArg (fun x => x.2.2.2) hDM.dex
  have hL0Eq : Impl.legAt p.data slotIdx.toNat = L0 := by
    rw [hRdL0 slotIdx.toNat hi, hSlotOfNat, hL0]
  refine ⟨dex, mkt, pfl, rest, d', m', p', slotIdx.toNat, rfl, hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hExec ▸ hd', hExec ▸ hm', hExec ▸ hp', ?_, ?_, ?_, hLegIPost.1, hLegIPost.2.1, hLegIPost.2.2.1,
    hLegIPost.2.2.2.1, hLegIPost.2.2.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hM0, hRdM0]
    exact hMktDex0
  · rw [hP0, hRdP0]
    exact hPflDex0
  · rw [hM0, hRdM0]
    exact st0
  · rw [hP0, hL0Eq]
    exact act
  · rw [hP0, hL0Eq]
    exact hLegMkt0
  · rw [hP0, hL0Eq]
    exact hSideNe
  · rw [hP0, hL0Eq]
    exact hRawPos
  · rw [hM1Eq]
    exact hStNeRes
  · rw [hM1Eq, hM0, hRdM0]
    exact marketFrozenRules_eq_of_frozen hMd hMf
  · rw [hM1Eq, hM0, hRdM0, hP0, hL0Eq]
    exact ⟨hAct1Le, hActEq, (hDM.bufRel live0).mono.resolve_right (fun ⟨_, hRes⟩ => hStNeRes hRes), hSideStep⟩
  · intro j hj hne
    rw [hP0]
    exact hOtherPfl j hj hne
  · intro hEx0
    rw [hP0] at hEx0
    dsimp only [pflMarginExact] at hEx0
    obtain ⟨hLk0, hMm0, hIm0, hFz0⟩ := hEx0
    rw [hRdP0] at hLk0 hMm0 hIm0
    obtain ⟨hSLkEq, hSLkLe⟩ := pflLegSum_point_zero hi Leg.lockedMm (hL0Eq ▸ act) hLegIPost.2.2.2.2 hOtherPfl
    obtain ⟨hSMmEq, hSMmLe⟩ := pflLegSum_point_zero hi Leg.cachedMm (hL0Eq ▸ act) hLegIPost.2.2.1 hOtherPfl
    obtain ⟨hSImEq, hSImLe⟩ := pflLegSum_point_zero hi Leg.cachedIm (hL0Eq ▸ act) hLegIPost.2.2.2.1 hOtherPfl
    rw [hL0Eq] at hSLkEq hSLkLe hSMmEq hSMmLe hSImEq hSImLe
    have hNewMm0 : newMm = 0 := hFlatZ.1
    have hNewIm0 : newIm = 0 := hFlatZ.2.1
    have hLkFin : (lockRebal L1.lockedMm newMm H1.capital H1.totalLockedMm).1 = 0 := hFlatZ.2.2
    have hAct1 : L1.active ≠ 0 := i3 ▸ act
    have hBalLk : L0.lockedMm.toNat ≤ H0.totalLockedMm.toNat →
        H1.totalLockedMm.toNat + L0.lockedMm.toNat = H0.totalLockedMm.toNat + L1.lockedMm.toNat := by
      simpa only [legVal, act, hAct1, ↓reduceIte] using bal.1
    have hBalMm : L0.cachedMm.toNat ≤ H0.totalMm.toNat →
        H1.totalMm.toNat + L0.cachedMm.toNat = H0.totalMm.toNat + L1.cachedMm.toNat := by
      simpa only [legVal, act, hAct1, ↓reduceIte] using bal.2.1
    have hBalIm : L0.cachedIm.toNat ≤ H0.totalIm.toNat →
        H1.totalIm.toNat + L0.cachedIm.toNat = H0.totalIm.toNat + L1.cachedIm.toNat := by
      simpa only [legVal, act, hAct1, ↓reduceIte] using bal.2.2.1
    have hB1 := hBalLk (by omega)
    have hB2 := hBalMm (by omega)
    have hB3 := hBalIm (by omega)
    have hL2 := lkf.2
    dsimp only at hMt hIt hL2
    have hM2 := hMt (by omega)
    have hI2 := hIt (by omega)
    have hZ0 : (0 : UInt64).toNat = 0 := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hP1Eq]
      dsimp only
      rw [hLkFin, hZ0] at hL2
      omega
    · rw [hP1Eq]
      dsimp only
      rw [hNewMm0, hZ0] at hM2
      rw [hNewMm0]
      omega
    · rw [hP1Eq]
      dsimp only
      rw [hNewIm0, hZ0] at hI2
      rw [hNewIm0]
      omega
    · intro j hj hFl
      by_cases hji : j = slotIdx.toNat
      · subst hji
        exact ⟨hLegIPost.2.2.1, hLegIPost.2.2.2.1, hLegIPost.2.2.2.2⟩
      · rw [hOtherPfl j hj hji] at hFl ⊢
        exact hFz0 j hj hFl
  · rw [hD1Eq, hD0, hRdD0]
    exact hVaultEq
  · intro hSol
    rw [hD1Eq]
    rw [hD0, hRdD0] at hSol
    exact dexTrace_preserves_dexSolvent hDM.dexStep hSol
  · intro k hkD hkM hkP
    rw [hExec]
    exact commitTx_accts_eq_of_dirtyData b (slots := [0, 1, 2])
      (dirty := fun k => k = dex.key ∨ k = mkt.key ∨ k = pfl.key)
      (fun i hi => by
        rcases i with ⟨_ | _ | _ | j, hj⟩
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
        · simp at hi)
      hDirty hLive (by
        intro hOr
        rcases hOr with rfl | rfl | rfl
        · exact hkD rfl
        · exact hkM rfl
        · exact hkP rfl)

private theorem handleClearDeadLeg_eq (input : Ptr) : handleClearDeadLeg input =
    (do
      let (dex, mkt, pfl, ix, progId) ← DexMarketPortfolioAccs.unpack input
      (ta_priv% checkDexMarketPortfolio) dex mkt pfl progId
      let dData := AccountView.dataPtr dex
      let mData := AccountView.dataPtr mkt
      let fData := AccountView.dataPtr pfl
      Market.require_dex mData (AccountView.keyPtr dex) PErr.dexMismatch
      PortfolioHeader.require_dex fData (AccountView.keyPtr dex) PErr.dexMismatch
      let st ← Market.get_status mData
      SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
      let curSlot ← Percolator.Core.Kernels.getClockSlot
      let mid ← Market.get_marketId mData
      let slotIdx ← findLegLoop fData mid 0
      SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound
      let lp := legPtrAt fData slotIdx
      Leg.require_market lp (AccountView.keyPtr mkt) PErr.marketMismatch
      let side ← Leg.get_side lp
      let rawB ← Leg.get_rawBasis lp
      SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.invalidSide
      let sf ← settleAndRefreshLeg dData mData fData slotIdx curSlot
      if sf > 0 then
        let n ← LeanSVM.Input.numAccounts input
        let mktArr ← stackAlloc 8
        storeU64 mktArr 0 mkt
        let tc := if n > 3 then n - 3 else 0
        let ts ← if tc > 0 then AccountView.nextCursor pfl else pure 0
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 progId
        storeU64 freshCtx 8 mktArr
        storeU64 freshCtx 16 1
        storeU64 freshCtx 24 ts
        storeU64 freshCtx 32 tc
        checkAllLegsFreshLoop fData freshCtx curSlot 0 false
      Impl.clearDeadLegCloseHandler.run (SolanaM.pure st.toUInt64)
        ⟨LeanSVM.Verify.DslEvent.slot2 mkt pfl, ix, progId⟩
      syncLegMargins mData fData slotIdx curSlot
      freeLegIfEmpty fData slotIdx) := rfl

theorem clearDeadLegSettlesAndClears_proved : ClearDeadLegSettlesAndClears := by
  intro ch pid ms sg ix S hLive hPos hOp hOk
  obtain ⟨post, hRun⟩ := coreOk_iff_ok.mp hOk
  have h : handleClearDeadLeg ACC_MEM_LO (serializeTx ch ms sg ix pid) = .ok () post := by
    erw [dispatch_route S hPos, hOp] at hRun
    exact hRun
  rw [handleClearDeadLeg_eq] at h
  simp only [DexMarketPortfolioAccs.unpack, unpack3, bind_assoc, pure_bind] at h
  obtain ⟨b, d, m, p, I, h⟩ := dmp_entry_extract S.bounds h
  have hLen : 3 ≤ ms.length := b.hLen
  rcases ms with _ | ⟨dex, _ | ⟨mkt, _ | ⟨pfl, rest⟩⟩⟩
  · simp at hLen
  · simp at hLen
  · simp at hLen
  have pf := I.pf
  svm_symexec h
  peel h with slot clockPost hClock
  have ⟨cf, cs⟩ := clock_foot (show 40 ≤ STACK_MEM_HI.toNat by decide) hClock
  have clock := cf.to_memStackOr (Nat.le_refl _)
  svm_symexec h 4 using [findLegLoop_spec]
  subst clockPost₁
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq_1
  have f : Frame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx) :=
    pf.leg hi
  have c := (Ctx.init (s := b.sPre) (d := b.dataPtr 0) (m := b.dataPtr 1) (p := b.dataPtr 2)
    (lp := legPtrAt (b.dataPtr 2) slotIdx)).stackOnly f clock
  have hRdD0 : Dex.readBytes d.data = Dex.read b.sPre (b.dataPtr 0) :=
    accountEq b (i := 0) I.hd ▸ Dex.readBytes_eq_read_pre b (I.nd 0) (acctFit b I.hd I.isD.2.1)
  have hRdM0 : Market.readBytes m.data = Market.read b.sPre (b.dataPtr 1) :=
    accountEq b (i := 1) I.hm ▸ Market.readBytes_eq_read_pre b (I.nd 1) (acctFit b I.hm I.isM.2.1)
  have hPflFit : PortfolioHeader.size.toNat ≤ (b.acct 2).data.size := by
    rw [accountEq b (i := 2) I.hp, I.isP.2.1]
    decide
  have hRdP0 : PortfolioHeader.readBytes p.data = PortfolioHeader.read b.sPre (b.dataPtr 2) :=
    accountEq b (i := 2) I.hp ▸ PortfolioHeader.readBytes_eq_read_pre b (I.nd 2) hPflFit
  have hRdL0 : ∀ j : Nat, j < 8 →
      Impl.legAt p.data j = Leg.read b.sPre (legPtrAt (b.dataPtr 2) (.ofNat j)) := fun j hj => by
    have hEq := TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec
      (L := legLayout) (svm_codec Leg) b (slot := 2) (I.nd 2) (acctFit b I.hp I.isP.2.1) (by decide) hj
    rw [accountEq b (i := 2) I.hp] at hEq
    rw [legPtrAt_ofNat_eq (b.dataPtr 2) hj]
    change legLayout.readBytes (svm_codec Leg) p.data j = _
    simpa only [TypedArrayAuto.ArrayLayout.readBytes, Fin.val_two] using hEq.symm
  have hMktDex0 : (Market.read b.sPre (b.dataPtr 1)).dex = dex.key :=
    hkey.trans (b.lift_read_keyPtr (i := 0) (I.nd 0))
  have hPflDex0 : (PortfolioHeader.read b.sPre (b.dataPtr 2)).dex = dex.key :=
    hkey_1.trans (b.lift_read_keyPtr (i := 0) (I.nd 0))
  have hLegMkt0 : (Leg.read b.sPre (legPtrAt (b.dataPtr 2) slotIdx)).market = mkt.key := by
    have h1 : (Leg.read b.sPre (legPtrAt (b.dataPtr 2) slotIdx)).market =
        readPubkey clockPost (AccountView.keyPtr (b.slotPtr 1)) :=
      (congrArg Leg.market c.rl).symm.trans hkey_2
    have h2 : readPubkey clockPost (AccountView.keyPtr (b.slotPtr 1)) = mkt.key := by
      have hK := b.lift_read_keyPtr (i := 1) (I.nd 1)
      have hLo : ACC_MEM_LO.toNat ≤ (b.slotPtr 1).toNat := (b.slot_info (I.nd 1)).1
      have hStkLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have hHi : (b.slotPtr 1).toNat + 88 + (b.acct 1).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (b.slot_info (I.nd 1)).2.1
      have hK8 : (AccountView.keyPtr (b.slotPtr 1)).toNat = (b.slotPtr 1).toNat + 8 := by
        unfold AccountView.keyPtr
        exact u64_add_toNat_noWrap (by
          have : ABI.accKeyOffset.toNat = 8 := rfl
          omega)
      have hAgr : ∀ x : UInt64, inSpanNat (AccountView.keyPtr (b.slotPtr 1)) 32 x →
          clockPost.mem x = b.sPre.mem x := fun x hx => by
        apply clock
        unfold inSpanNat at hx
        rw [hK8] at hx
        intro hBad
        rcases hBad with hLt | hF
        · omega
        · exact hF
      have hEq : readPubkey clockPost (AccountView.keyPtr (b.slotPtr 1)) =
          readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 1)) :=
        readPubkey_eq_of_mem_agree (by
          rw [hK8]
          omega) hAgr
      exact hEq.trans hK
    exact h1.trans h2
  generalize hD : Dex.read b.sPre (b.dataPtr 0) = D0 at c hRdD0
  generalize hM : Market.read b.sPre (b.dataPtr 1) = M0 at c hRdM0 hMktDex0
  generalize hH0 : PortfolioHeader.read b.sPre (b.dataPtr 2) = H0 at c hRdP0 hPflDex0
  generalize hL : Leg.read b.sPre (legPtrAt (b.dataPtr 2) slotIdx) = L0 at c hLegMkt0
  have act : L0.active ≠ 0 := c.rl ▸ FirstRes.active hfindLegLoop_1 hreq_1
  have st0 : M0.status = STATUS_ACTIVE ∨ M0.status = STATUS_WINDDOWN := by
    have hr0 : Market.read b.sPre (b.dataPtr 1) = M0 := hM
    exact hr0 ▸ hreq
  have live0 : M0.status ≠ STATUS_RESOLVED := fun e => by
    rcases st0 with h1 | h1
    · exact absurd (e ▸ h1) (by decide)
    · exact absurd (e ▸ h1) (by decide)
  obtain ⟨side, sSide, hSideG, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hSideEq, hSSide⟩ := (Leg.get_side_ok_iff ..).mp hSideG
  rw [hSideEq, hSSide] at h
  obtain ⟨rawB, sRaw, hRawG, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hRawEq, hSRaw⟩ := (Leg.get_rawBasis_ok_iff ..).mp hRawG
  rw [hRawEq, hSRaw] at h
  obtain ⟨hSideRaw, h⟩ := SvmPeel.bind_require_ok h
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hSideRaw
  have hSideNe : L0.side ≠ SIDE_FLAT := (congrArg Leg.side c.rl).symm ▸ hSideRaw.1
  have hRawPos : 0 < L0.rawBasis := (congrArg Leg.rawBasis c.rl).symm ▸ hSideRaw.2
  obtain ⟨sf, settled, hSettle, h⟩ := (bind_ok_iff ..).mp h
  have hi8 : STACK_MEM_HI.toNat - 40 ≤ clockPost.stackSp.toNat := cs.1
  obtain ⟨s1, s2⟩ := (settleAndRefreshLeg_foot hreq_1
    (Nat.le_trans (show 96 ≤ STACK_MEM_HI.toNat - 40 by decide) cs.1) hSettle).2
  have hSt0C : b.sPre.readU8 (AccountView.dataPtr (b.slotPtr 1) + Market.statusOff) = M0.status :=
    congrArg Market.status hM
  dsimp only at h
  rw [hSt0C] at h
  have hSettleSide : mktSideFields (Market.read settled (b.dataPtr 1)) = mktSideFields M0 :=
    settleAndRefreshLeg_keeps_side_fields pf hi c
      ⟨Nat.le_trans (show 56 ≤ STACK_MEM_HI.toNat - 40 by decide) cs.1, cs.2⟩ hSettle
  have hMeta1 := Percolator.Verify.ClearDeadLegFwdSpec.settle_keeps_leg_meta pf hi c
    ⟨Nat.le_trans (show 56 ≤ STACK_MEM_HI.toNat - 40 by decide) cs.1, cs.2⟩
    (fun _ _ _ _ _ hk => UInt64.toNat_inj.mp (Nat.le_antisymm (settleFirewallLoss_foot hk).2.2
      (settleFirewallLoss_foot hk).2.1))
    (fun _ _ _ _ hr hk => (realizeWinnerPnl_foot hr.1 hk).2)
    hSettle
  obtain ⟨D1, M1, H1, L1, c, dm, _, i3, bal⟩ := settle_dm (ok := fun _ => True) pf hi c act
    ⟨Nat.le_trans (show 56 ≤ STACK_MEM_HI.toNat - 40 by decide) cs.1, cs.2⟩ hSettle
    (bad := false) (buf := false) nofun (.inl live0) trivial trivial (fun _ => trivial)
  have hM1Side : mktSideFields M1 = mktSideFields M0 := c.rm ▸ hSettleSide
  have hL1Side : L1.side = L0.side := c.rl ▸ hMeta1.1
  have hL1Raw : L1.rawBasis = L0.rawBasis := c.rl ▸ hMeta1.2.2
  have hM1Mid : M1.marketId = M0.marketId := congrArg (fun x => x.2.2.1.2.marketId) dm.mkt
  have hMid0 : clockPost.readU64 (AccountView.dataPtr (b.slotPtr 1) + Market.marketIdOff) = M0.marketId :=
    congrArg Market.marketId ((Ctx.init.stackOnly f clock).rm.trans (by rw [hM]))
  have hFirst0 : ∀ j : UInt64, j.toNat < slotIdx.toNat →
      ¬ LegMatch b.sPre (b.dataPtr 2) M0.marketId j := by
    intro j hj hm
    rcases hfindLegLoop_1 with ⟨_, _, _, hBef⟩ | ⟨hEq, _⟩
    · have hClkEq : Leg.read clockPost (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) j) =
          Leg.read b.sPre (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) j) :=
        Leg.read_eq_of_memStackOr (pf.leg (by omega)).vl clock (fun _ _ hf => hf)
      exact hBef j (Nat.zero_le _) hj (by
        dsimp only [LegMatch]
        rw [hClkEq, hMid0]
        exact hm)
    · rw [hEq] at hi
      exact absurd hi (by decide)
  have hL0Mid : L0.marketId = M0.marketId := by
    rcases hfindLegLoop_1 with ⟨_, _, hHit, _⟩ | ⟨hEq, _⟩
    · have hLClk : Leg.read clockPost (legPtrAt (b.dataPtr 2) slotIdx) = L0 := by
        rw [(Ctx.init.stackOnly f clock).rl, hL]
      exact (congrArg Leg.marketId hLClk).symm.trans (hHit.2.trans hMid0)
    · rw [hEq] at hi
      exact absurd hi (by decide)
  have hL1Mid : L1.marketId = M1.marketId := by
    rw [← c.rl, hMeta1.2.1, hL0Mid, hM1Mid]
  have big : 1000 ≤ STACK_MEM_HI.toNat := by decide
  have s3 : clockPost.stackSp.toNat ≤ STACK_MEM_HI.toNat := cs.2
  have up : settled.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  have hAfterClose : ∀ {sPreC : SvmState},
      Ctx b.sPre sPreC (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx)
        D1 M1 H1 L1 →
      MathSpecs.StackRoom sPreC 64 →
      (do
        Impl.clearDeadLegCloseHandler.run (SolanaM.pure M0.status.toUInt64)
          ⟨LeanSVM.Verify.DslEvent.slot2 (b.slotPtr 1) (b.slotPtr 2), TxBuilderAuto.ixSlice b, b.progIdPtr⟩
        syncLegMargins (b.dataPtr 1) (b.dataPtr 2) slotIdx slot
        freeLegIfEmpty (b.dataPtr 2) slotIdx) sPreC = .ok () post →
      ∃ dex' mkt' pfl' rest' d' m' p' i,
        dex :: mkt :: pfl :: rest = dex' :: mkt' :: pfl' :: rest' ∧ i < MAX_LEGS.toNat ∧
        let d0 := Dex.readBytes (ch.acctOrEmpty dex'.key).data
        let m0 := Market.readBytes (ch.acctOrEmpty mkt'.key).data
        let p0Data := (ch.acctOrEmpty pfl'.key).data
        let p0 := PortfolioHeader.readBytes p0Data
        let l0 := Impl.legAt p0Data i
        m0.dex = dex'.key ∧ p0.dex = dex'.key ∧
        (m0.status = STATUS_ACTIVE ∨ m0.status = STATUS_WINDDOWN) ∧
        l0.active ≠ 0 ∧ l0.market = mkt'.key ∧ l0.side ≠ SIDE_FLAT ∧ 0 < l0.rawBasis ∧
        (runCore ch pid (dex :: mkt :: pfl :: rest) sg ix).accts dex'.key = some d' ∧
        (runCore ch pid (dex :: mkt :: pfl :: rest) sg ix).accts mkt'.key = some m' ∧
        (runCore ch pid (dex :: mkt :: pfl :: rest) sg ix).accts pfl'.key = some p' ∧
        let d1 := Dex.readBytes d'.data
        let m1 := Market.readBytes m'.data
        let l1 := Impl.legAt p'.data i
        m1.status ≠ STATUS_RESOLVED ∧
        marketFrozenRules m1 = marketFrozenRules m0 ∧
        clearDeadLegMktStep m0 m1 l0 ∧
        l1.side = SIDE_FLAT ∧ l1.rawBasis = 0 ∧
        l1.cachedMm = 0 ∧ l1.cachedIm = 0 ∧ l1.lockedMm = 0 ∧
        (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ i → Impl.legAt p'.data j = Impl.legAt p0Data j) ∧
        (pflMarginExact p0Data → pflMarginExact p'.data) ∧
        d1.vaultBalance = d0.vaultBalance ∧
        (dexSolvent d0 → dexSolvent d1) ∧
        (∀ k, k ≠ dex'.key → k ≠ mkt'.key → k ≠ pfl'.key →
          (runCore ch pid (dex :: mkt :: pfl :: rest) sg ix).accts k = ch.accts k) := by
    intro sPreC cC hRoomC hC
    obtain ⟨_, sMid, hClose, hC⟩ := (bind_ok_iff ..).mp hC
    have hFindC := Percolator.Verify.ClearDeadLegDslSpec.findLegLoop_of_ctx pf hi cC (i3 ▸ act) hL1Mid
      (fun j hj => hM1Mid ▸ hFirst0 j hj)
    obtain ⟨oi', r', adl', hRawLe, hAlLe, hActDead, hR', hOi', hAdlNat, hStep16, cClose⟩ :=
      Percolator.Verify.ClearDeadLegDslSpec.clearDeadLegClose_ctx hClose hi hFindC f cC (hRoomC.mono (by decide))
    obtain ⟨hOiL0, hOiS0, hRawL0, hRawS0, hAdlL0, hAdlS0, hAct0⟩ :
        M1.oiLong = M0.oiLong ∧ M1.oiShort = M0.oiShort ∧
        M1.rawBasisLong = M0.rawBasisLong ∧ M1.rawBasisShort = M0.rawBasisShort ∧
        M1.adlLong = M0.adlLong ∧ M1.adlShort = M0.adlShort ∧
        M1.activeLegs = M0.activeLegs := by
      simpa only [mktSideFields, Prod.mk.injEq] using hM1Side
    have hAdlLe : adl' ≤ ADL_ONE := by
      apply UInt64.le_iff_toNat_le.mpr
      rw [hAdlNat]
      split
      · exact Nat.le_refl _
      · rename_i hN
        have hLt : oi'.toNat < r'.toNat := Nat.lt_of_not_le fun hLe =>
          hN (.inr (UInt64.le_iff_toNat_le.mpr hLe))
        exact Nat.div_le_of_le_mul (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt hLt))
          (Nat.le_of_eq (Nat.mul_comm _ _)))
    have hAdlU64 : adl' = UInt64.ofNat (deriveAdlNat oi' r') := by
      apply UInt64.toNat_inj.mp
      have hLt264 : deriveAdlNat oi' r' < 2 ^ 64 := by
        rw [show deriveAdlNat oi' r' = adl'.toNat from hAdlNat.symm]
        exact adl'.toNat_lt
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt264]
      exact hAdlNat
    have relC : MktRel D1 D1 M1 (if decide (L1.side = SIDE_LONG) = true then
        { M1 with oiLong := oi', rawBasisLong := r', adlLong := adl', activeLegs := M1.activeLegs - 1 }
      else
        { M1 with oiShort := oi', rawBasisShort := r', adlShort := adl', activeLegs := M1.activeLegs - 1 }) := by
      split
      all_goals
        refine ⟨fun ⟨a1, a2, a3, a4, a5, a6⟩ => ⟨?_, ?_, a3, a4, a5, a6⟩, rfl, fun _ => rfl, .inl rfl, .ofEq rfl,
          ⟨0, fun _ => rfl, by simp [minU_zero_left], by simp [minU_zero_left]⟩, .refl _⟩
        all_goals first | exact hAdlLe | exact a1 | exact a2
    have hDM : DM (fun _ => True) false false D0 D1 M0 (if decide (L1.side = SIDE_LONG) = true then
        { M1 with oiLong := oi', rawBasisLong := r', adlLong := adl', activeLegs := M1.activeLegs - 1 }
      else
        { M1 with oiShort := oi', rawBasisShort := r', adlShort := adl', activeLegs := M1.activeLegs - 1 }) :=
      dm.trans (DM.ofRel relC rfl rfl nofun (fun _ _ => trivial))
    have hActEqM : (if decide (L1.side = SIDE_LONG) = true then
        { M1 with oiLong := oi', rawBasisLong := r', adlLong := adl', activeLegs := M1.activeLegs - 1 }
      else
        { M1 with oiShort := oi', rawBasisShort := r', adlShort := adl', activeLegs := M1.activeLegs - 1 }).activeLegs =
        M0.activeLegs - 1 := by
      split
      all_goals exact congrArg (· - 1) hAct0
    have hNotWdOfAct : M0.status = STATUS_ACTIVE → M0.status ≠ STATUS_WINDDOWN := fun hA => by
      rw [hA]
      decide
    have hSideStep :
        let isWd := M0.status == STATUS_WINDDOWN
        let M2 := if decide (L1.side = SIDE_LONG) = true then
          { M1 with oiLong := oi', rawBasisLong := r', adlLong := adl', activeLegs := M1.activeLegs - 1 }
        else
          { M1 with oiShort := oi', rawBasisShort := r', adlShort := adl', activeLegs := M1.activeLegs - 1 }
        if L0.side = SIDE_LONG then
          L0.rawBasis ≤ M0.rawBasisLong ∧
          (M0.status = STATUS_ACTIVE →
            M0.oiLong = 0 ∨ legCloseCapNat L0.rawBasis M0.oiLong M0.rawBasisLong = 0) ∧
          (M2.oiLong, M2.rawBasisLong, M2.adlLong) =
            closeSidePost M0.oiLong M0.rawBasisLong L0.rawBasis isWd ∧
          M2.oiShort = M0.oiShort ∧ M2.rawBasisShort = M0.rawBasisShort ∧ M2.adlShort = M0.adlShort
        else
          L0.rawBasis ≤ M0.rawBasisShort ∧
          (M0.status = STATUS_ACTIVE →
            M0.oiShort = 0 ∨ legCloseCapNat L0.rawBasis M0.oiShort M0.rawBasisShort = 0) ∧
          (M2.oiShort, M2.rawBasisShort, M2.adlShort) =
            closeSidePost M0.oiShort M0.rawBasisShort L0.rawBasis isWd ∧
          M2.oiLong = M0.oiLong ∧ M2.rawBasisLong = M0.rawBasisLong ∧ M2.adlLong = M0.adlLong := by
      by_cases hSL : L0.side = SIDE_LONG
      · have hSL1 : L1.side = SIDE_LONG := hL1Side.trans hSL
        simp only [hSL, hSL1, decide_true, ↓reduceIte, hL1Raw, hOiL0, hRawL0, hOiS0, hRawS0, hAdlS0]
          at hRawLe hActDead hR' hOi' ⊢
        refine ⟨hRawLe, fun hA => hActDead (hNotWdOfAct hA), ?_, trivial, trivial, trivial⟩
        simp only [closeSidePost, Prod.mk.injEq, hOi', hR', hAdlU64]
        by_cases hW : M0.status = STATUS_WINDDOWN
        · simp [hW]
        · simp [hW]
      · have hSL1 : L1.side ≠ SIDE_LONG := fun e => hSL (hL1Side.symm.trans e)
        simp only [hSL, hSL1, decide_false, Bool.false_eq_true, ↓reduceIte, hL1Raw, hOiS0, hRawS0,
          hOiL0, hRawL0, hAdlL0] at hRawLe hActDead hR' hOi' ⊢
        refine ⟨hRawLe, fun hA => hActDead (hNotWdOfAct hA), ?_, trivial, trivial, trivial⟩
        simp only [closeSidePost, Prod.mk.injEq, hOi', hR', hAdlU64]
        by_cases hW : M0.status = STATUS_WINDDOWN
        · simp [hW]
        · simp [hW]
    exact clearDeadLeg_tail_step I hLive hRun hi hRdD0 hRdM0 hRdP0 hRdL0 hL hMktDex0 hPflDex0
      st0 live0 act hLegMkt0 hSideNe hRawPos hDM (hAct0 ▸ hAlLe) hActEqM hSideStep i3 bal cClose
      ⟨by
        have := hRoomC.1
        have := hStep16.1
        omega, by
        have := hRoomC.2
        have := hStep16.2
        omega⟩ hC
  split at h
  · svm_symexec +split h
    all_goals
      have b2 : freshCtx.toNat + 40 ≤ settled.stackSp.toNat := by svm_frame_arith
      obtain ⟨_, sL, hLoop, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨t1, t2⟩ := hstack
      obtain ⟨lf, t3, t4⟩ := checkAllLegsFreshLoop_foot _ _ _ _ _ _ _ (by omega) hLoop
      have c := c.stackOnly f (((hframe.weaken_below (V := fun _ => False) (by
        foot_sub [UInt64.toNat_sub _ mktArr, UInt64.toNat_sub _ freshCtx])).to_memStackOr (by omega)).trans_same
        (lf.to_memStackOr (by omega)))
      exact hAfterClose c ⟨by omega, by omega⟩ h
  · exact hAfterClose c ⟨by omega, up⟩ h

theorem clearDeadLegRejectsResolved_proved : ClearDeadLegRejectsResolved := by
  intro c pid dex mkt pfl rest sg ix ms m0 S hPos hOp hBad
  refine coreFail_of_no_ok fun post hRun => ?_
  have hH : handleClearDeadLeg ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post := by
    erw [dispatch_route S hPos, hOp] at hRun
    exact hRun
  unfold handleClearDeadLeg at hH
  simp only [DexMarketPortfolioAccs.unpack, unpack3, bind_assoc, pure_bind] at hH
  obtain ⟨b, _, m, _, I, hH⟩ := dmp_entry_extract S.bounds hH
  svm_symexec hH
  have hmC : c.accts mkt.key = some m := I.hm
  have hm0 : m0 = Market.readBytes m.data := by
    simp only [m0, Chain.acctOrEmpty, hmC]
  have hRdM0 : Market.readBytes m.data = Market.read b.sPre (b.dataPtr 1) :=
    accountEq b (i := 1) I.hm ▸ Market.readBytes_eq_read_pre b (I.nd 1) (acctFit b I.hm I.isM.2.1)
  rw [hm0, hRdM0] at hBad
  rcases hreq with hAct | hWd
  · exact hBad.1 hAct
  · exact hBad.2 hWd

private theorem wdClearGood_setup :
    LocalTxSetup wdClearGoodChain (Audit.crankMetas wdDexKey wdMktKey wdPflKey) []
      (opIx IxOp.clearDeadLeg) wdPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem wdClearBad_setup :
    LocalTxSetup wdClearBadChain (Audit.crankMetas wdDexKey wdMktKey wdPflKey) []
      (opIx IxOp.clearDeadLeg) wdPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem wdCrankChain_live (m p : ChainAcct) (hm : m.lamports ≠ 0) (hp : p.lamports ≠ 0)
    (ms : List TxAccMeta) : Live (wdCrankChain m p) ms := by
  intro k _ a ha
  unfold wdCrankChain WitnessAuto.mkChain at ha
  simp only [List.find?_cons, List.find?_nil] at ha
  split at ha
  · cases ha
    decide
  · split at ha
    · cases ha
      exact hm
    · split at ha
      · cases ha
        exact hp
      · cases ha

private theorem wdClearGood_ok :
    ∃ t nM nI,
      Percolator.Core.dispatch ACC_MEM_LO
        (serializeTx wdClearGoodChain (Audit.crankMetas wdDexKey wdMktKey wdPflKey) []
          (opIx IxOp.clearDeadLeg) wdPid) = .ok () t ∧
      Landed (commitTx wdClearGoodChain (Audit.crankMetas wdDexKey wdMktKey wdPflKey) [] t)
        wdDexKey wdMktKey wdPflKey 0
        (Percolator.Verify.PromiseCoreCranksFwd.dexOf wdClearGoodChain wdDexKey)
        (clearedMkt (Percolator.Verify.PromiseCoreCranksFwd.mktOf wdClearGoodChain wdMktKey)
          (Percolator.Verify.PromiseCoreCranksFwd.legOf wdClearGoodChain wdPflKey 0))
        (closedHdr (syncHdr (Percolator.Verify.PromiseCoreCranksFwd.hdrOf wdClearGoodChain wdPflKey)
            (Percolator.Verify.PromiseCoreCranksFwd.legOf wdClearGoodChain wdPflKey 0) nM nI)
          (syncLeg (Percolator.Verify.PromiseCoreCranksFwd.hdrOf wdClearGoodChain wdPflKey)
            (Percolator.Verify.PromiseCoreCranksFwd.legOf wdClearGoodChain wdPflKey 0)
            (Percolator.Verify.PromiseCoreCranksFwd.mktOf wdClearGoodChain wdMktKey) wdClearGoodChain.slot nM nI))
        Specs.zeroLeg := by
  have hWire : CrankWire wdClearGoodChain wdPid wdDexKey wdMktKey wdPflKey 0 :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide, by decide +kernel, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  have hFit : SyncFits (Percolator.Verify.PromiseCoreCranksFwd.legOf wdClearGoodChain wdPflKey 0)
      (Percolator.Verify.PromiseCoreCranksFwd.mktOf wdClearGoodChain wdMktKey)
      (Percolator.Verify.PromiseCoreCranksFwd.hdrOf wdClearGoodChain wdPflKey) := by
    refine ⟨by decide +kernel, fun b hb => ?_, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
    rcases hb with rfl | rfl
    all_goals decide +kernel
  have hF : Funded wdClearGoodChain (Audit.crankMetas wdDexKey wdMktKey wdPflKey) := by
    unfold Funded
    decide +kernel
  have hSg : witPolicy.Signed [] := fun _ _ => ⟨trivial, id⟩
  obtain ⟨t, nM, nI, p, _, _, hLand⟩ := op13_clearDeadLeg_constructive (P := witPolicy)
    wdClearGood_setup hF hSg ⟨by decide, rfl⟩ hWire (.inl (by decide +kernel)) hFit
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨t, nM, nI, p.run, hLand⟩

theorem clearDeadLegSettlesAndClearsNV_proved : ClearDeadLegSettlesAndClearsNV := by
  obtain ⟨t, _, _, hRun, hLand⟩ := wdClearGood_ok
  have hOk : coreOk wdClearGoodChain wdPid (Audit.crankMetas wdDexKey wdMktKey wdPflKey) []
      (opIx IxOp.clearDeadLeg) = true := coreOk_iff_ok.mpr ⟨t, hRun⟩
  have hLive : Live wdClearGoodChain (Audit.crankMetas wdDexKey wdMktKey wdPflKey) :=
    wdCrankChain_live _ _ (by decide) (by decide) _
  obtain ⟨_, _, _, _, d', m', p', _, hMs, _, _, _, _, _, _, _, _,
      hd', hm', hp', _, _, _, _, _, _, _, _, _, _, _, hSol, _⟩ :=
    clearDeadLegSettlesAndClears_proved _ _ _ _ _ wdClearGood_setup hLive (by decide) rfl hOk
  simp only [Audit.crankMetas, List.cons.injEq, List.nil_eq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hMs
  have hExec : runCore wdClearGoodChain wdPid (Audit.crankMetas wdDexKey wdMktKey wdPflKey) []
      (opIx IxOp.clearDeadLeg) =
      commitTx wdClearGoodChain (Audit.crankMetas wdDexKey wdMktKey wdPflKey) [] t := by
    simp [runCore, executeChainTxn, hRun]
  have hD0Sol : dexSolvent (Dex.readBytes wdDexAcct.data) := by
    unfold dexSolvent
    decide +kernel
  have hD0Lookup : wdClearGoodChain.accts wdDexKey = some wdDexAcct := rfl
  have hD0Sol' : dexSolvent (Dex.readBytes (wdClearGoodChain.acctOrEmpty wdDexKey).data) := by
    simpa [Chain.acctOrEmpty, hD0Lookup] using hD0Sol
  have hd'' : (commitTx wdClearGoodChain (Audit.crankMetas wdDexKey wdMktKey wdPflKey) [] t).accts wdDexKey =
      some d' := hExec ▸ hd'
  have hm'' : (commitTx wdClearGoodChain (Audit.crankMetas wdDexKey wdMktKey wdPflKey) [] t).accts wdMktKey =
      some m' := hExec ▸ hm'
  have hp'' : (commitTx wdClearGoodChain (Audit.crankMetas wdDexKey wdMktKey wdPflKey) [] t).accts wdPflKey =
      some p' := hExec ▸ hp'
  have hD1Eq : Dex.readBytes d'.data = Dex.readBytes wdDexAcct.data := by
    have h1 := hLand.1
    simpa [Percolator.Verify.PromiseCoreCranksFwd.dexOf, Chain.acctOrEmpty, hd'', hD0Lookup] using h1
  have hM1Act : (Market.readBytes m'.data).activeLegs = 0 := by
    have h1 := hLand.2.1
    have h3 : Market.readBytes m'.data =
        clearedMkt (Percolator.Verify.PromiseCoreCranksFwd.mktOf wdClearGoodChain wdMktKey)
          (Percolator.Verify.PromiseCoreCranksFwd.legOf wdClearGoodChain wdPflKey 0) := by
      simpa [Percolator.Verify.PromiseCoreCranksFwd.mktOf, Chain.acctOrEmpty, hm''] using h1
    rw [h3]
    decide +kernel
  have hL1Zero : Impl.legAt p'.data 0 = Specs.zeroLeg := by
    have h1 := hLand.2.2.2
    change legLayout.readBytes (svm_codec Leg) p'.data 0 = Specs.zeroLeg
    simpa [Percolator.Verify.PromiseCoreCranksFwd.legOf, Chain.acctOrEmpty, hp''] using h1
  refine ⟨wdClearGoodChain, wdPid, wdDexKey, wdMktKey, wdPflKey,
    wdDexAcct, wdCrankMkt STATUS_ACTIVE, wdCrankPfl 1 1 0, d', m', p',
    wdClearGood_setup, hLive, by decide, rfl, rfl, rfl, rfl,
    hD0Sol, by decide +kernel, by decide +kernel, by decide +kernel,
    hOk, hd', hm', hp', hD1Eq, hM1Act, ?_, ?_, hSol hD0Sol'⟩
  · rw [hL1Zero]
    rfl
  · rw [hL1Zero]
    rfl

theorem clearDeadLegRejectsResolvedNV_proved : ClearDeadLegRejectsResolvedNV := by
  obtain ⟨t, _, _, hRun, _⟩ := wdClearGood_ok
  have hGoodOk : coreOk wdClearGoodChain wdPid (Audit.crankMetas wdDexKey wdMktKey wdPflKey) []
      (opIx IxOp.clearDeadLeg) = true := coreOk_iff_ok.mpr ⟨t, hRun⟩
  have hBadFail := clearDeadLegRejectsResolved_proved wdClearBadChain wdPid
    ⟨wdDexKey, true⟩ ⟨wdMktKey, true⟩ ⟨wdPflKey, true⟩ [] [] (opIx IxOp.clearDeadLeg)
    wdClearBad_setup (by decide) rfl ⟨by decide +kernel, by decide +kernel⟩
  exact ⟨wdClearBadChain, wdClearGoodChain, wdPid, wdDexKey, wdMktKey, wdPflKey,
    wdCrankMkt STATUS_RESOLVED, wdCrankMkt STATUS_ACTIVE,
    wdClearBad_setup, wdClearGood_setup,
    by decide, rfl, rfl, rfl, by decide +kernel, by decide +kernel,
    hBadFail.1, hBadFail.2, hGoodOk⟩

private theorem stageOrphanIns_realizedPool (hi hr : Bool) (D : Dex) (M : Market) :
    (stageOrphanIns hi hr D M).2.realizedPool = M.realizedPool := by
  unfold stageOrphanIns
  split
  · split
    · rfl
    · rfl
  · rfl

private theorem stageOrphanBuf_realizedPool (hi hb hr : Bool) (D : Dex) (M : Market) :
    (stageOrphanBuf hi hb hr D M).2.realizedPool = M.realizedPool := by
  unfold stageOrphanBuf
  split
  · split
    · rfl
    · split
      · rfl
      · rfl
  · rfl

private theorem sweepResolvedDust_realizedPool_le {d m p lp : Ptr} (f : Frame d m p lp)
    {s0 s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (hRes : M.status = STATUS_RESOLVED)
    (h : sweepResolvedDust d m s = .ok () s') :
    (Market.read s' m).totalPosPnl = M.totalPosPnl ∧
    (Market.read s' m).realizedPool.toNat ≤ M.realizedPool.toNat ∧
    (M.totalPosPnl ≠ 0 → s' = s) := by
  have hSw := sweep_dust_spec f c hRes h
  by_cases hPz : M.totalPosPnl = 0
  · refine ⟨?_, ?_, fun hNe => absurd hPz hNe⟩
    · rw [hSw, ite_eq_left hPz]
      exact (dustSweepSpec_props _ _ _ _ _).1
    · rw [hSw, ite_eq_left hPz]
      have hStage : (stageResidual (decide (M.insuranceAuth ≠ Pubkey.zero))
          (decide (M.rewardRecipient ≠ Pubkey.zero)) D M).2.realizedPool = 0 := by
        unfold stageResidual
        by_cases hPos : M.realizedPool > 0
        · rw [ite_eq_left hPos]
          split
          · rfl
          · split
            · rfl
            · rfl
        · rw [ite_eq_right hPos]
          exact u64_eq_zero_of_not_pos hPos
      have h0 : (dustSweepSpec (decide (M.insuranceAuth ≠ Pubkey.zero))
          (decide (M.bufferAuth ≠ Pubkey.zero))
          (decide (M.rewardRecipient ≠ Pubkey.zero)) D M).2.realizedPool = 0 := by
        unfold dustSweepSpec
        rw [stageOrphanBuf_realizedPool, stageOrphanIns_realizedPool]
        exact hStage
      rw [h0]
      exact Nat.zero_le _
  · have hEq : s' = s := by
      unfold sweepResolvedDust at h
      obtain ⟨v, s1, hGet, hRest⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hV, hS1⟩ := (Market.get_totalPosPnl_ok_iff ..).mp hGet
      rw [hV, hS1] at hRest
      have hNe : ¬ ((Market.read s m).totalPosPnl == 0) = true := by
        rw [c.rm]
        intro hEq0
        exact hPz (beq_iff_eq.mp hEq0)
      rw [ite_eq_right hNe] at hRest
      exact ((pure_ok_iff ..).mp hRest).2
    subst hEq
    exact ⟨congrArg Market.totalPosPnl c.rm, by
      rw [c.rm]
      exact Nat.le_refl _, fun _ => rfl⟩

private theorem claimResolved_tail_step {ch : Chain} {dex mkt pfl : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {post s2 : SvmState}
    {b : TxSlotBundle ch (dex :: mkt :: pfl :: rest) sg ix pid 3} {d m p : ChainAcct}
    (I : DmpRaw ch (dex :: mkt :: pfl :: rest) sg ix pid b d m p)
    (hLive : Live ch (dex :: mkt :: pfl :: rest))
    (hRun : Percolator.Core.dispatch ACC_MEM_LO (serializeTx ch (dex :: mkt :: pfl :: rest) sg ix pid) = .ok () post)
    {slotIdx pay : UInt64} (hi : slotIdx.toNat < 8)
    {D0 D1 : Dex} {M0 M2 : Market} {H0 H1 : PortfolioHeader} {L0 : Leg}
    (hRdL0 : ∀ j : Nat, j < 8 → Impl.legAt p.data j = Leg.read b.sPre (legPtrAt (b.dataPtr 2) (.ofNat j)))
    (act : L0.active ≠ 0) (hRes0 : M0.status = STATUS_RESOLVED)
    (hFlatSide : L0.side = SIDE_FLAT) (hFlatRaw : L0.rawBasis = 0)
    (c : Ctx b.sPre s2 (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx)
      D1 M2 H1 { L0 with posPnl := 0 })
    (hD1Def : D1 = { D0 with totalResidual := D0.totalResidual - pay, totalCapital := D0.totalCapital + pay })
    (hM2Def : M2 = { M0 with realizedPool := M0.realizedPool - pay, totalPosPnl := M0.totalPosPnl - L0.posPnl })
    (hH1Def : H1 = { H0 with capital := H0.capital + pay })
    (hPoolLe : pay.toNat ≤ M0.realizedPool.toNat) (hResLe : pay.toNat ≤ D0.totalResidual.toNat)
    (hCapFit : H0.capital.toNat + pay.toNat < 2 ^ 64) (hTotCapFit : D0.totalCapital.toNat + pay.toNat < 2 ^ 64)
    (hPnlLe : L0.posPnl ≤ M0.totalPosPnl)
    (h : (do
      freeLegIfEmpty (b.dataPtr 2) slotIdx
      sweepResolvedDust (b.dataPtr 0) (b.dataPtr 1)) s2 = .ok () post) :
    ∃ d' m' p',
      (runCore ch pid (dex :: mkt :: pfl :: rest) sg ix).accts dex.key = some d' ∧
      (runCore ch pid (dex :: mkt :: pfl :: rest) sg ix).accts mkt.key = some m' ∧
      (runCore ch pid (dex :: mkt :: pfl :: rest) sg ix).accts pfl.key = some p' ∧
      pay.toNat ≤ M0.realizedPool.toNat ∧
      pay.toNat ≤ D0.totalResidual.toNat ∧
      L0.posPnl ≤ M0.totalPosPnl ∧
      PortfolioHeader.readBytes p'.data = { H0 with capital := H0.capital + pay } ∧
      (PortfolioHeader.readBytes p'.data).capital.toNat = H0.capital.toNat + pay.toNat ∧
      (Impl.legAt p'.data slotIdx.toNat).posPnl = 0 ∧
      (L0.lockedMm = 0 → (Impl.legAt p'.data slotIdx.toNat).active = 0) ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat → Impl.legAt p'.data j = Impl.legAt p.data j) ∧
      (Market.readBytes m'.data).status = STATUS_RESOLVED ∧
      (Market.readBytes m'.data).resolvedNum = M0.resolvedNum ∧
      (Market.readBytes m'.data).resolvedDen = M0.resolvedDen ∧
      marketFrozenRules (Market.readBytes m'.data) = marketFrozenRules M0 ∧
      (Market.readBytes m'.data).totalPosPnl = M0.totalPosPnl - L0.posPnl ∧
      (Market.readBytes m'.data).realizedPool.toNat ≤ M0.realizedPool.toNat - pay.toNat ∧
      (M0.totalPosPnl ≠ L0.posPnl →
        (Market.readBytes m'.data).realizedPool.toNat = M0.realizedPool.toNat - pay.toNat ∧
        Dex.readBytes d'.data = D1 ∧ Market.readBytes m'.data = M2) ∧
      (M0.totalPosPnl = L0.posPnl →
        (Market.readBytes m'.data).realizedPool = 0 ∧
        (Market.readBytes m'.data).insFronted = 0 ∧
        (Dex.readBytes d'.data, Market.readBytes m'.data) = resolvedDustSweep D1 M2) ∧
      (Dex.readBytes d'.data).vaultBalance = D0.vaultBalance ∧
      (dexSolvent D0 → dexSolvent (Dex.readBytes d'.data)) ∧
      (∀ k, k ≠ dex.key → k ≠ mkt.key → k ≠ pfl.key →
        (runCore ch pid (dex :: mkt :: pfl :: rest) sg ix).accts k = ch.accts k) := by
  have pf := I.pf
  have f := pf.leg hi
  have hSlotOfNat : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat
  have above {i : Fin 3} (nd : b.nonDup i = true) :
      STACK_MEM_HI.toNat + 4096 ≤ (b.dataPtr i.val).toNat :=
    Nat.le_trans (by decide) (Nat.le_trans (b.slot_info nd).1
      (FrameAuto.slot_data_span (w := 0) nd (Nat.zero_le _)).1)
  have hD1Sol : dexSolvent D0 → dexSolvent D1 := fun hSol => by
    rw [hD1Def]
    unfold dexSolvent at *
    dsimp only
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hResLe),
      u64_add_toNat_noWrap hTotCapFit]
    omega
  obtain ⟨_, sFree, hFree, hSweep⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hFreeW, hClr, hKeep, hOtherLegs, hFreeH, hFreeD, hFreeM⟩ :=
    freeLegIfEmpty_spec pf slotIdx hi _ sFree hFree
  rw [c.rl] at hClr hKeep
  have cPreSw : Ctx sFree sFree (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (legPtrAt (b.dataPtr 2) slotIdx) D1 M2 H1 (Leg.read sFree (legPtrAt (b.dataPtr 2) slotIdx)) :=
    ⟨hFreeD.trans c.rd, hFreeM.trans c.rm, hFreeH.trans c.rh, rfl, .refl _ _⟩
  obtain ⟨D', M', cSw, kS⟩ := sweep_keeps f cPreSw hSweep
  have hM2Res : M2.status = STATUS_RESOLVED := by
    rw [hM2Def]
    exact hRes0
  obtain ⟨hSwPnl, hSwPoolLe, hSwNoop⟩ := sweepResolvedDust_realizedPool_le f cPreSw hM2Res hSweep
  obtain ⟨hSwH, hSwL⟩ := sweepResolvedDust_preserves_pfl pf hSweep
  have hSwFrame : MemStackOr sFree post
      (fun x => inSpan (b.dataPtr 0) Dex.size x ∨ inSpan (b.dataPtr 1) Market.size x) :=
    sweep_frame pf.vd pf.vm pf.dm (above (i := 0) (I.nd 0)) (above (i := 1) (I.nd 1)) hSweep
  have hDirty : MemStackOr b.sPre post (b.inDirtyDataSlots [0, 1, 2]) :=
    ((c.w.weaken fun _ hx => I.dirty hi (.inl hx)).trans_same
      (hFreeW.to_memStackOr.weaken fun _ hx => I.dirty hi (.inr (inFieldSpans_inSpan f.vl (by decide) hx)))).trans_same
      (hSwFrame.weaken fun _ hx => by
        rcases hx with hxD | hxM
        · exact slotDirty b (I.nd 0) (by decide) (acctFit b I.hd I.isD.2.1) hxD
        · exact slotDirty b (I.nd 1) (by decide) (acctFit b I.hm I.isM.2.1) hxM)
  obtain ⟨d', hd', _, _, _, dRead⟩ := Dex.readBytes_commitTx b rfl hDirty (I.nd 0)
    I.hd (I.isD.2.1 ▸ Nat.le_refl _) (I.wr 0) (hLive _ (I.wr 0) _ I.hd)
  obtain ⟨m', hm', _, _, _, mRead⟩ := Market.readBytes_commitTx b rfl hDirty (I.nd 1)
    I.hm (I.isM.2.1 ▸ Nat.le_refl _) (I.wr 1) (hLive _ (I.wr 1) _ I.hm)
  obtain ⟨p', hp', _, _, _, pRead⟩ := PortfolioHeader.readBytes_commitTx b rfl hDirty (I.nd 2)
    I.hp (by
      rw [I.isP.2.1]
      decide)
    (I.wr 2) (hLive _ (I.wr 2) _ I.hp)
  have hLegsCommit : ∀ j : Nat, j < 8 →
      Impl.legAt p'.data j = Leg.read post (legPtrAt (b.dataPtr 2) (.ofNat j)) := fun j hj => by
    have hR := TypedArrayAuto.StructArrayLens.readElem_commitTx_codec
      (L := legLayout) (svm_codec Leg) b rfl hDirty (I.nd 2)
      I.hp (I.isP.2.1 ▸ Nat.le_refl _) (by decide) (I.wr 2) (hLive _ (I.wr 2) _ I.hp)
    obtain ⟨p'', hp'', _, _, _, hReadAll⟩ := hR
    have hpEq : p'' = p' := Option.some.inj (hp''.symm.trans hp')
    subst hpEq
    rw [legPtrAt_ofNat_eq (b.dataPtr 2) hj]
    change legLayout.readBytes (svm_codec Leg) p''.data j = _
    simpa only [TypedArrayAuto.ArrayLayout.readBytes, Fin.val_two] using hReadAll j hj
  have hExec : runCore ch pid (dex :: mkt :: pfl :: rest) sg ix =
      commitTx ch (dex :: mkt :: pfl :: rest) sg post := by
    simp [runCore, executeChainTxn, hRun]
  have hD1Out : Dex.readBytes d'.data = D' := dRead.trans cSw.rd
  have hM1Out : Market.readBytes m'.data = M' := mRead.trans cSw.rm
  have hP1Out : PortfolioHeader.readBytes p'.data = H1 := pRead.trans (hSwH.trans (hFreeH.trans c.rh))
  obtain ⟨_, hMktDex, hMktFr, hSt, _, _, hResN, hResD, _⟩ :
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := by
    simpa only [Prod.mk.injEq] using kS.mkt
  have hVaultSw : D'.vaultBalance = D1.vaultBalance := congrArg (fun x => x.2.2.2) kS.dex
  have hVault0 : D'.vaultBalance = D0.vaultBalance := hVaultSw.trans (by rw [hD1Def])
  have hPoolSub : M2.realizedPool.toNat = M0.realizedPool.toNat - pay.toNat := by
    rw [hM2Def]
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hPoolLe)
  refine ⟨d', m', p', hExec ▸ hd', hExec ▸ hm', hExec ▸ hp', hPoolLe, hResLe, hPnlLe,
    hP1Out.trans hH1Def, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hD1Out ▸ hVault0, ?_, ?_⟩
  · rw [hP1Out, hH1Def]
    exact u64_add_toNat_noWrap hCapFit
  · rw [hLegsCommit slotIdx.toNat hi, hSlotOfNat, hSwL slotIdx hi]
    by_cases hElig : ({ L0 with posPnl := 0 }).active ≠ 0 ∧
        ({ L0 with posPnl := 0 }).side = SIDE_FLAT ∧
        ({ L0 with posPnl := 0 }).rawBasis = 0 ∧
        ({ L0 with posPnl := 0 }).posPnl = 0 ∧
        ({ L0 with posPnl := 0 }).lockedMm = 0
    · rw [hClr hElig]
      rfl
    · rw [hKeep hElig, c.rl]
  · intro hLk0
    rw [hLegsCommit slotIdx.toNat hi, hSlotOfNat, hSwL slotIdx hi]
    have hElig : ({ L0 with posPnl := 0 }).active ≠ 0 ∧
        ({ L0 with posPnl := 0 }).side = SIDE_FLAT ∧
        ({ L0 with posPnl := 0 }).rawBasis = 0 ∧
        ({ L0 with posPnl := 0 }).posPnl = 0 ∧
        ({ L0 with posPnl := 0 }).lockedMm = 0 :=
      ⟨act, hFlatSide, hFlatRaw, rfl, hLk0⟩
    rw [hClr hElig]
    rfl
  · intro j hj hne
    have hMax8 : MAX_LEGS.toNat = 8 := rfl
    rw [hLegsCommit j (hMax8 ▸ hj), hRdL0 j (hMax8 ▸ hj)]
    have hNeU : UInt64.ofNat j ≠ slotIdx := fun heq => hne (by
      have := congrArg UInt64.toNat heq
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
        change j < 2 ^ 64
        omega)] at this
      exact this)
    have hjU : (UInt64.ofNat j).toNat < 8 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
        change j < 2 ^ 64
        omega)]
      omega
    rw [hSwL (UInt64.ofNat j) hjU, hOtherLegs (UInt64.ofNat j) hjU hNeU]
    exact ctx_other_leg_eq pf hi hjU hNeU c
  · rw [hM1Out, hSt, hM2Def]
    exact hRes0
  · rw [hM1Out, hResN, hM2Def]
  · rw [hM1Out, hResD, hM2Def]
  · rw [hM1Out]
    have hFr2 : marketFrozenRules M2 = marketFrozenRules M0 := by
      rw [hM2Def]
      rfl
    exact (marketFrozenRules_eq_of_frozen hMktDex hMktFr).trans hFr2
  · rw [hM1Out, ← cSw.rm, hSwPnl, hM2Def]
  · rw [hM1Out, ← cSw.rm, ← hPoolSub]
    exact hSwPoolLe
  · intro hNePnl
    have hM2Nz : M2.totalPosPnl ≠ 0 := by
      rw [hM2Def]
      intro hZ
      apply hNePnl
      have hSub := congrArg UInt64.toNat hZ
      rw [UInt64.toNat_sub_of_le _ _ hPnlLe] at hSub
      have hLeN := UInt64.le_iff_toNat_le.mp hPnlLe
      have hZ0 : (0 : UInt64).toNat = 0 := rfl
      exact UInt64.toNat_inj.mp (by omega)
    have hPostEq : post = sFree := hSwNoop hM2Nz
    have hM1Eq : Market.readBytes m'.data = M2 :=
      mRead.trans (hPostEq ▸ hFreeM.trans c.rm)
    have hD1Eq : Dex.readBytes d'.data = D1 :=
      dRead.trans (hPostEq ▸ hFreeD.trans c.rd)
    exact ⟨hM1Eq ▸ hPoolSub, hD1Eq, hM1Eq⟩
  · intro hEqPnl
    have hM2Z : M2.totalPosPnl = 0 := by
      rw [hM2Def, hEqPnl]
      exact UInt64.sub_self _
    have hPair := sweep_dust_pair_spec f cPreSw hM2Res hSweep
    rw [ite_eq_left hM2Z] at hPair
    have hOut : (Dex.readBytes d'.data, Market.readBytes m'.data) = resolvedDustSweep D1 M2 := by
      rw [hD1Out, hM1Out, ← cSw.rd, ← cSw.rm]
      exact hPair
    have hDust := resolvedDustSweep_realizedPool_insFronted D1 M2
    have hmEq : Market.readBytes m'.data = (resolvedDustSweep D1 M2).2 := congrArg Prod.snd hOut
    exact ⟨hmEq ▸ hDust.1, hmEq ▸ hDust.2, hOut⟩
  · intro hSol
    rw [hD1Out]
    exact dexSolvent_of_sum_eq kS.sum hVaultSw (hD1Sol hSol)
  · intro k hkD hkM hkP
    rw [hExec]
    exact commitTx_accts_eq_of_dirtyData b (slots := [0, 1, 2])
      (dirty := fun k => k = dex.key ∨ k = mkt.key ∨ k = pfl.key)
      (fun i hi => by
        rcases i with ⟨_ | _ | _ | j, hj⟩
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
        · simp at hi)
      hDirty hLive (by
        intro hOr
        rcases hOr with rfl | rfl | rfl
        · exact hkD rfl
        · exact hkM rfl
        · exact hkP rfl)

theorem claimResolvedPayoutAndSolvency_proved : ClaimResolvedPayoutAndSolvency := by
  intro ch pid ms sg ix S hLive hPos hOp hOk
  obtain ⟨post, hRun⟩ := coreOk_iff_ok.mp hOk
  have h : handleClaimResolved ACC_MEM_LO (serializeTx ch ms sg ix pid) = .ok () post := by
    erw [dispatch_route S hPos, hOp] at hRun
    exact hRun
  have hDef : handleClaimResolved ACC_MEM_LO (serializeTx ch ms sg ix pid) =
      (do
        let (dex, mkt, pfl, ixS, pId) ← LeanSVM.Verify.unpack3 ACC_MEM_LO PErr.aliasedAccounts
        Core.Impl.claimPayoutHandler.run (SolanaM.pure 0) ⟨LeanSVM.Verify.DslEvent.slot3 dex mkt pfl, ixS, pId⟩
        let mid ← Market.get_marketId (AccountView.dataPtr mkt)
        let slotIdx ← findLegLoop (AccountView.dataPtr pfl) mid 0
        freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx
        sweepResolvedDust (AccountView.dataPtr dex) (AccountView.dataPtr mkt))
      (serializeTx ch ms sg ix pid) := rfl
  rw [hDef] at h
  have hv := serializeTx_valid_input_of_bounds ch ms sg ix pid S.bounds
  obtain ⟨⟨dexA, mktA, pflA, slice, pidPtr⟩, s1, hParse, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, h3, rfl, rfl, rfl, rfl, rfl, nd0, nd1, nd2⟩ := hv.parseStrict3_ok hParse
  let b : TxSlotBundle ch ms sg ix pid 3 := mkStrictBundle S.bounds (txAccSpecs_length .. ▸ h3) fun i => by
    rcases i with ⟨_ | _ | _ | n, hn⟩
    all_goals first | assumption | omega
  have nd : ∀ i, b.nonDup i = true := fun _ => rfl
  obtain ⟨_, sMid, hPayout, h⟩ := (bind_ok_iff ..).mp h
  have hPayout' : Core.Impl.claimPayoutHandler.run (SolanaM.pure 0)
      ⟨LeanSVM.Verify.DslEvent.slot3 (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2),
       TxBuilderAuto.ixSlice b, b.progIdPtr⟩ b.sPre = .ok () sMid := hPayout
  obtain ⟨_, hWrD, hWrM, hWrP, hOwnD, hOwnM, hOwnP, hSzD, hSzM, hSzP, hMagD, hMagM, hMagP,
    _, _, _, hMD, hPD, hRes, slotIdx0, _, _, hi0, hFind0, hLM, hLS, hLR, _⟩ :=
    Percolator.Verify.ClaimResolvedDslSpec.claimPayout_run_backward hPayout'
  have hOwnP0 : readPubkey b.sPre b.progIdPtr = pid := b.lift_progId
  have acct (i : Fin 3) {sz : UInt64} {magic : UInt32}
      (hO : accOwner b.sPre (b.slotPtr i.val) = readPubkey b.sPre b.progIdPtr)
      (hLn : b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = sz)
      (hMg : b.sPre.readU32 (b.dataPtr i.val) = magic) (h4 : 4 ≤ sz.toNat := by decide) :=
    b.unpack_owned_magic_slot_of_agree (s := b.sPre) (nd i) h4 (fun _ _ => rfl) (hO.trans hOwnP0) hLn hMg
  obtain ⟨d, hd, od, sd, md, vd⟩ := acct 0 hOwnD hSzD (by simpa [Dex.read, TxSlotBundle.dataPtr, u64_add_0] using hMagD)
  obtain ⟨m, hm, om, sm, mm, vm⟩ := acct 1 hOwnM hSzM
    (by simpa [Market.read, TxSlotBundle.dataPtr, u64_add_0] using hMagM)
  obtain ⟨p, hp, op, sp, mp, vp⟩ := acct 2 hOwnP hSzP
    (by simpa [PortfolioHeader.read, TxSlotBundle.dataPtr, u64_add_0] using hMagP)
  have wr (i : Fin 3) (hW : b.sPre.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) :
      metaIsWritable ms (b.key i) = true := (b.slot_info (nd i)).2.2.2.2.2.2.2.2.1.mp hW
  have wrAll : ∀ i : Fin 3, metaIsWritable ms (b.key i) = true := fun i => wr i (by
    rcases i with ⟨_ | _ | _ | n, hn⟩
    all_goals first | assumption | omega)
  have pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) := ⟨vd, vm, vp,
    b.lift_disj_data (by decide) (nd 0) (nd 1) (acctFit b hd sd) (acctFit b hm sm),
    b.lift_disj_data (by decide) (nd 0) (nd 2) (acctFit b hd sd) (acctFit b hp sp),
    b.lift_disj_data (by decide) (nd 1) (nd 2) (acctFit b hm sm) (acctFit b hp sp)⟩
  have I : DmpRaw ch ms sg ix pid b d m p :=
    ⟨hd, hm, hp, ⟨od, sd, md⟩, ⟨om, sm, mm⟩, ⟨op, sp, mp⟩, nd, wrAll, pf, fun {i x} hi hx => by
      have leg (hL : inSpan (legPtrAt (b.dataPtr 2) i) Leg.size x) : b.inDirtyDataSlots [0, 1, 2] x :=
        slotDirty b (nd 2) (by decide) (acctFit b hp sp)
          (legLayout.elemSpan_sub_totalSpan vp hi ((legLayout_ptr _ i).symm ▸ hL))
      rcases hx with (h | h | h | h) | h
      · exact slotDirty b (nd 0) (by decide) (acctFit b hd sd) (inFieldSpans_inSpan vd (by decide) h)
      · exact slotDirty b (nd 1) (by decide) (acctFit b hm sm) (inFieldSpans_inSpan vm (by decide) h)
      · exact slotDirty b (nd 2) (by decide) (acctFit b hp sp) (inFieldSpans_inSpan vp (by decide) h)
      · exact leg (inFieldSpans_inSpan (pf.leg hi).vl (by decide) h)
      · exact leg h⟩
  have hLen : 3 ≤ ms.length := b.hLen
  rcases ms with _ | ⟨dex, _ | ⟨mkt, _ | ⟨pfl, rest⟩⟩⟩
  · simp at hLen
  · simp at hLen
  · simp at hLen
  have room0 : MathSpecs.StackRoom b.sPre 8 := S.room (k := 8) (by decide)
  obtain ⟨slotIdx, pay, hi, hFind, hPayNat0, hPayR, hPayD, hCapP, hCapD, hPnlT, cMid, hFind2⟩ :=
    Percolator.Verify.ClaimResolvedDslSpec.claimPayout_ctx hPayout' pf room0
  have hSlotEq : slotIdx = slotIdx0 := (SvmStep.ok.inj (hFind.symm.trans hFind0)).1
  subst slotIdx0
  have hRdD0 : Dex.readBytes d.data = Dex.read b.sPre (b.dataPtr 0) :=
    accountEq b (i := 0) I.hd ▸ Dex.readBytes_eq_read_pre b (I.nd 0) (acctFit b I.hd I.isD.2.1)
  have hRdM0 : Market.readBytes m.data = Market.read b.sPre (b.dataPtr 1) :=
    accountEq b (i := 1) I.hm ▸ Market.readBytes_eq_read_pre b (I.nd 1) (acctFit b I.hm I.isM.2.1)
  have hPflFit : PortfolioHeader.size.toNat ≤ (b.acct 2).data.size := by
    rw [accountEq b (i := 2) I.hp, I.isP.2.1]
    decide
  have hRdP0 : PortfolioHeader.readBytes p.data = PortfolioHeader.read b.sPre (b.dataPtr 2) :=
    accountEq b (i := 2) I.hp ▸ PortfolioHeader.readBytes_eq_read_pre b (I.nd 2) hPflFit
  have hRdL0 : ∀ j : Nat, j < 8 →
      Impl.legAt p.data j = Leg.read b.sPre (legPtrAt (b.dataPtr 2) (.ofNat j)) := fun j hj => by
    have hEq := TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec
      (L := legLayout) (svm_codec Leg) b (slot := 2) (I.nd 2) (acctFit b I.hp I.isP.2.1) (by decide) hj
    rw [accountEq b (i := 2) I.hp] at hEq
    rw [legPtrAt_ofNat_eq (b.dataPtr 2) hj]
    change legLayout.readBytes (svm_codec Leg) p.data j = _
    simpa only [TypedArrayAuto.ArrayLayout.readBytes, Fin.val_two] using hEq.symm
  have hSlotOfNat : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat
  have hMktDex0 : (Market.read b.sPre (b.dataPtr 1)).dex = dex.key :=
    hMD.trans (b.lift_read_keyPtr (i := 0) (I.nd 0))
  have hPflDex0 : (PortfolioHeader.read b.sPre (b.dataPtr 2)).dex = dex.key :=
    hPD.trans (b.lift_read_keyPtr (i := 0) (I.nd 0))
  have hLegMkt0 : (Leg.read b.sPre (legPtrAt (b.dataPtr 2) slotIdx)).market = mkt.key :=
    hLM.trans (b.lift_read_keyPtr (i := 1) (I.nd 1))
  have hFindFR := (findLegLoop_spec _ _ 0 slotIdx b.sPre b.sPre hFind).2
  have act0 : (Leg.read b.sPre (legPtrAt (b.dataPtr 2) slotIdx)).active ≠ 0 :=
    FirstRes.active hFindFR (UInt64.lt_iff_toNat_lt.mpr hi)
  have cMid' : Ctx b.sPre sMid (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx)
      { Dex.read b.sPre (b.dataPtr 0) with
        totalCapital := (Dex.read b.sPre (b.dataPtr 0)).totalCapital + pay,
        totalResidual := (Dex.read b.sPre (b.dataPtr 0)).totalResidual - pay }
      { Market.read b.sPre (b.dataPtr 1) with
        totalPosPnl := (Market.read b.sPre (b.dataPtr 1)).totalPosPnl -
          (Leg.read b.sPre (legPtrAt (b.dataPtr 2) slotIdx)).posPnl,
        realizedPool := (Market.read b.sPre (b.dataPtr 1)).realizedPool - pay }
      { PortfolioHeader.read b.sPre (b.dataPtr 2) with
        capital := (PortfolioHeader.read b.sPre (b.dataPtr 2)).capital + pay }
      { Leg.read b.sPre (legPtrAt (b.dataPtr 2) slotIdx) with posPnl := 0 } := cMid
  have hPayNat0' : pay.toNat =
      (if (Market.read b.sPre (b.dataPtr 1)).resolvedDen = 0 then 0
       else (Leg.read b.sPre (legPtrAt (b.dataPtr 2) slotIdx)).posPnl.toNat *
         (Market.read b.sPre (b.dataPtr 1)).resolvedNum.toNat /
         (Market.read b.sPre (b.dataPtr 1)).resolvedDen.toNat) := hPayNat0
  have hPayR' : pay ≤ (Market.read b.sPre (b.dataPtr 1)).realizedPool := hPayR
  have hPayD' : pay ≤ (Dex.read b.sPre (b.dataPtr 0)).totalResidual := hPayD
  have hCapP' : (PortfolioHeader.read b.sPre (b.dataPtr 2)).capital.toNat + pay.toNat < 2 ^ 64 := hCapP
  have hCapD' : (Dex.read b.sPre (b.dataPtr 0)).totalCapital.toNat + pay.toNat < 2 ^ 64 := hCapD
  have hPnlT' : (Leg.read b.sPre (legPtrAt (b.dataPtr 2) slotIdx)).posPnl ≤
      (Market.read b.sPre (b.dataPtr 1)).totalPosPnl := hPnlT
  have hFind2' : findLegLoop (b.dataPtr 2) (Market.read b.sPre (b.dataPtr 1)).marketId 0 sMid =
      .ok slotIdx sMid := hFind2
  have hRes' : (Market.read b.sPre (b.dataPtr 1)).status = STATUS_RESOLVED := hRes
  have hLS' : (Leg.read b.sPre (legPtrAt (b.dataPtr 2) slotIdx)).side = SIDE_FLAT := hLS
  have hLR' : (Leg.read b.sPre (legPtrAt (b.dataPtr 2) slotIdx)).rawBasis = 0 := hLR
  generalize hD : Dex.read b.sPre (b.dataPtr 0) = D0 at cMid' hRdD0 hPayD' hCapD'
  generalize hM : Market.read b.sPre (b.dataPtr 1) = M0 at cMid' hRdM0 hMktDex0 hPayNat0' hPayR' hPnlT' hFind2' hRes'
  generalize hH0 : PortfolioHeader.read b.sPre (b.dataPtr 2) = H0 at cMid' hRdP0 hPflDex0 hCapP'
  generalize hL : Leg.read b.sPre (legPtrAt (b.dataPtr 2) slotIdx) = L0
    at cMid' hLegMkt0 hPayNat0' hPnlT' act0 hLS' hLR'
  have act : L0.active ≠ 0 := act0
  have hRes0 : M0.status = STATUS_RESOLVED := hRes'
  have hFlatSide : L0.side = SIDE_FLAT := hLS'
  have hFlatRaw : L0.rawBasis = 0 := hLR'
  have hPayNat : pay.toNat = resolvedPayoutNat M0 L0 := by
    unfold resolvedPayoutNat
    exact hPayNat0'
  have hPayOfNat : UInt64.ofNat (resolvedPayoutNat M0 L0) = pay := by
    rw [← hPayNat, UInt64.ofNat_toNat]
  obtain ⟨mid2, sMid2, hMid2, h⟩ := (bind_ok_iff ..).mp h
  simp only [Market.get_marketId, loadU64, rawLoadU64, SvmStep.ok.injEq] at hMid2
  rcases hMid2 with ⟨hMidEq, hSM2⟩
  rw [← hSM2] at h
  have hMidSame : mid2 = M0.marketId := by
    rw [← hMidEq]
    exact congrArg Market.marketId cMid'.rm
  rw [hMidSame] at h
  obtain ⟨slotIdx2, sFind2, hF2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hIdx2, hSF2⟩ := SvmStep.ok.inj (hF2.symm.trans hFind2')
  rw [hIdx2, hSF2] at h
  have hD1Def : { D0 with totalCapital := D0.totalCapital + pay, totalResidual := D0.totalResidual - pay } =
      { D0 with totalResidual := D0.totalResidual - pay, totalCapital := D0.totalCapital + pay } := rfl
  have hM2Def : { M0 with totalPosPnl := M0.totalPosPnl - L0.posPnl, realizedPool := M0.realizedPool - pay } =
      { M0 with realizedPool := M0.realizedPool - pay, totalPosPnl := M0.totalPosPnl - L0.posPnl } := rfl
  have hRunBody := claimResolved_tail_step I hLive hRun hi hRdL0 act hRes0 hFlatSide hFlatRaw cMid'
    hD1Def hM2Def rfl (UInt64.le_iff_toNat_le.mp hPayR') (UInt64.le_iff_toNat_le.mp hPayD') hCapP' hCapD' hPnlT' h
  obtain ⟨d', m', p', hd', hm', hp', hPoolLe, hResLe, hPnlLe, hP1Eq, hP1Cap, hLegPnl0, hLegFree, hOther,
    hM1Res, hM1ResN, hM1ResD, hM1Fr, hM1Pnl, hM1PoolLe, hM1Nz, hM1EqZ, hD1Vb, hD1Sol, hUntouch⟩ := hRunBody
  have hdC : ch.accts dex.key = some d := I.hd
  have hmC : ch.accts mkt.key = some m := I.hm
  have hpC : ch.accts pfl.key = some p := I.hp
  have hD0 : ch.acctOrEmpty dex.key = d := by simp [Chain.acctOrEmpty, hdC]
  have hM0 : ch.acctOrEmpty mkt.key = m := by simp [Chain.acctOrEmpty, hmC]
  have hP0 : ch.acctOrEmpty pfl.key = p := by simp [Chain.acctOrEmpty, hpC]
  have hL0Eq : Impl.legAt p.data slotIdx.toNat = L0 := by
    rw [hRdL0 slotIdx.toNat hi, hSlotOfNat, hL]
  refine ⟨dex, mkt, pfl, rest, d', m', p', slotIdx.toNat, rfl, hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, hd', hm', hp', ?_, ?_, hLegPnl0, ?_, ?_, hM1Res, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hUntouch⟩
  · rw [hM0, hRdM0]
    exact hMktDex0
  · rw [hP0, hRdP0]
    exact hPflDex0
  · rw [hM0, hRdM0]
    exact hRes0
  · rw [hP0, hL0Eq]
    exact act
  · rw [hP0, hL0Eq]
    exact hLegMkt0
  · rw [hP0, hL0Eq]
    exact hFlatSide
  · rw [hP0, hL0Eq]
    exact hFlatRaw
  · rw [hM0, hRdM0, hP0, hL0Eq, ← hPayNat]
    exact hPoolLe
  · rw [hD0, hRdD0, hM0, hRdM0, hP0, hL0Eq, ← hPayNat]
    exact hResLe
  · rw [hM0, hRdM0, hP0, hL0Eq]
    exact hPnlLe
  · rw [hP0, hRdP0, hM0, hRdM0, hL0Eq, hPayOfNat]
    exact hP1Eq
  · rw [hP0, hRdP0, hM0, hRdM0, hL0Eq, ← hPayNat]
    exact hP1Cap
  · intro hLk0
    rw [hP0, hL0Eq] at hLk0
    exact hLegFree hLk0
  · intro j hj hne
    rw [hP0]
    exact hOther j hj hne
  · rw [hM0, hRdM0]
    exact hM1ResN
  · rw [hM0, hRdM0]
    exact hM1ResD
  · rw [hM0, hRdM0]
    exact hM1Fr
  · rw [hM0, hRdM0, hP0, hL0Eq]
    exact hM1Pnl
  · rw [hM0, hRdM0, hP0, hL0Eq, ← hPayNat]
    exact hM1PoolLe
  · intro hNe
    rw [hM0, hRdM0, hP0, hL0Eq] at hNe
    rw [hM0, hRdM0, hP0, hL0Eq, hD0, hRdD0, ← hPayNat, UInt64.ofNat_toNat]
    rw [hD1Def, hM2Def] at hM1Nz
    exact hM1Nz hNe
  · intro hEq
    rw [hM0, hRdM0, hP0, hL0Eq] at hEq
    rw [hM0, hRdM0, hP0, hL0Eq, hD0, hRdD0, ← hPayNat, UInt64.ofNat_toNat]
    rw [hD1Def, hM2Def] at hM1EqZ
    exact hM1EqZ hEq
  · rw [hD0, hRdD0]
    exact hD1Vb
  · intro hSol
    rw [hD0, hRdD0] at hSol
    exact hD1Sol hSol

theorem claimResolvedRejectsNonResolved_proved : ClaimResolvedRejectsNonResolved := by
  intro c pid dex mkt pfl rest sg ix ms m0 S hPos hOp hBad
  refine coreFail_of_no_ok fun post hRun => ?_
  have hH : handleClaimResolved ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post := by
    erw [dispatch_route S hPos, hOp] at hRun
    exact hRun
  have hDef : handleClaimResolved ACC_MEM_LO (serializeTx c ms sg ix pid) =
      (do
        let (dexA, mktA, pflA, ixS, pId) ← LeanSVM.Verify.unpack3 ACC_MEM_LO PErr.aliasedAccounts
        Core.Impl.claimPayoutHandler.run (SolanaM.pure 0) ⟨LeanSVM.Verify.DslEvent.slot3 dexA mktA pflA, ixS, pId⟩
        let mid ← Market.get_marketId (AccountView.dataPtr mktA)
        let slotIdx ← findLegLoop (AccountView.dataPtr pflA) mid 0
        freeLegIfEmpty (AccountView.dataPtr pflA) slotIdx
        sweepResolvedDust (AccountView.dataPtr dexA) (AccountView.dataPtr mktA))
      (serializeTx c ms sg ix pid) := rfl
  rw [hDef] at hH
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid S.bounds
  obtain ⟨⟨dexA, mktA, pflA, slice, pidPtr⟩, s1, hParse, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨rfl, h3, rfl, rfl, rfl, rfl, rfl, nd0, nd1, nd2⟩ := hv.parseStrict3_ok hParse
  let b : TxSlotBundle c ms sg ix pid 3 := mkStrictBundle S.bounds (txAccSpecs_length .. ▸ h3) fun i => by
    rcases i with ⟨_ | _ | _ | n, hn⟩
    all_goals first | assumption | omega
  obtain ⟨_, sMid, hPayout, _⟩ := (bind_ok_iff ..).mp hH
  have hPayout' : Core.Impl.claimPayoutHandler.run (SolanaM.pure 0)
      ⟨LeanSVM.Verify.DslEvent.slot3 (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2),
       TxBuilderAuto.ixSlice b, b.progIdPtr⟩ b.sPre = .ok () sMid := hPayout
  obtain ⟨_, _, _, _, _, hOwnM, _, _, hSzM, _, _, hMagM, _, _, _, _, _, _, hRes, _⟩ :=
    Percolator.Verify.ClaimResolvedDslSpec.claimPayout_run_backward hPayout'
  obtain ⟨m, hm, _, sm, _, _⟩ := b.unpack_owned_magic_slot_of_agree (s := b.sPre) (i := ⟨1, by decide⟩)
    rfl (by decide) (fun _ _ => rfl) (hOwnM.trans b.lift_progId) hSzM
    (by simpa [Market.read, TxSlotBundle.dataPtr, u64_add_0] using hMagM)
  have hmC : c.accts mkt.key = some m := hm
  have hm0 : m0 = Market.readBytes m.data := by
    simp only [m0, Chain.acctOrEmpty, hmC]
  have hRdM0 : Market.readBytes m.data = Market.read b.sPre (b.dataPtr 1) :=
    accountEq b (i := 1) hmC ▸ Market.readBytes_eq_read_pre b rfl (acctFit b hmC sm)
  rw [hm0, hRdM0] at hBad
  exact hBad hRes

private theorem wdClaimGood_setup :
    LocalTxSetup wdClaimGoodChain (Audit.crankMetas wdDexKey wdMktKey wdPflKey) []
      (opIx IxOp.claimResolved) wdPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem wdClaimBad_setup :
    LocalTxSetup wdClaimBadChain (Audit.crankMetas wdDexKey wdMktKey wdPflKey) []
      (opIx IxOp.claimResolved) wdPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem wdClaimGood_ok :
    ∃ t pay,
      Percolator.Core.dispatch ACC_MEM_LO
        (serializeTx wdClaimGoodChain (Audit.crankMetas wdDexKey wdMktKey wdPflKey) []
          (opIx IxOp.claimResolved) wdPid) = .ok () t ∧
      pay = 4 ∧
      Landed (commitTx wdClaimGoodChain (Audit.crankMetas wdDexKey wdMktKey wdPflKey) [] t)
        wdDexKey wdMktKey wdPflKey 0
        (claimDex (Percolator.Verify.PromiseCoreCranksFwd.dexOf wdClaimGoodChain wdDexKey) pay)
        (claimMkt (Percolator.Verify.PromiseCoreCranksFwd.mktOf wdClaimGoodChain wdMktKey)
          (Percolator.Verify.PromiseCoreCranksFwd.legOf wdClaimGoodChain wdPflKey 0) pay)
        { Percolator.Verify.PromiseCoreCranksFwd.hdrOf wdClaimGoodChain wdPflKey with
          capital := (Percolator.Verify.PromiseCoreCranksFwd.hdrOf wdClaimGoodChain wdPflKey).capital + pay }
        (released { Percolator.Verify.PromiseCoreCranksFwd.legOf wdClaimGoodChain wdPflKey 0 with posPnl := 0 }) := by
  have hWire : CrankWire wdClaimGoodChain wdPid wdDexKey wdMktKey wdPflKey 0 :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide, by decide +kernel, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  have hF : Funded wdClaimGoodChain (Audit.crankMetas wdDexKey wdMktKey wdPflKey) := by
    unfold Funded
    decide +kernel
  have hSg : witPolicy.Signed [] := fun _ _ => ⟨trivial, id⟩
  obtain ⟨t, pay, p, hp, hLand⟩ := op17_claimResolved_constructive (P := witPolicy)
    wdClaimGood_setup hF hSg ⟨by decide, rfl⟩ hWire (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  have hPay4 : pay = 4 := UInt64.toNat_inj.mp (hp.trans (by decide +kernel))
  exact ⟨t, pay, p.run, hPay4, hLand⟩

theorem claimResolvedPayoutAndSolvencyNV_proved : ClaimResolvedPayoutAndSolvencyNV := by
  obtain ⟨t, pay, hRun, rfl, hLand⟩ := wdClaimGood_ok
  have hOk : coreOk wdClaimGoodChain wdPid (Audit.crankMetas wdDexKey wdMktKey wdPflKey) []
      (opIx IxOp.claimResolved) = true := coreOk_iff_ok.mpr ⟨t, hRun⟩
  have hLive : Live wdClaimGoodChain (Audit.crankMetas wdDexKey wdMktKey wdPflKey) :=
    wdCrankChain_live _ _ (by decide) (by decide) _
  obtain ⟨_, _, _, _, d', m', p', _, hMs, _, _, _, _, _, _, _, _, _, _, _,
      hd', hm', hp', _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSol, _⟩ :=
    claimResolvedPayoutAndSolvency_proved _ _ _ _ _ wdClaimGood_setup hLive (by decide) rfl hOk
  simp only [Audit.crankMetas, List.cons.injEq, List.nil_eq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hMs
  have hExec : runCore wdClaimGoodChain wdPid (Audit.crankMetas wdDexKey wdMktKey wdPflKey) []
      (opIx IxOp.claimResolved) =
      commitTx wdClaimGoodChain (Audit.crankMetas wdDexKey wdMktKey wdPflKey) [] t := by
    simp [runCore, executeChainTxn, hRun]
  have hm'' : (commitTx wdClaimGoodChain (Audit.crankMetas wdDexKey wdMktKey wdPflKey) [] t).accts wdMktKey =
      some m' := hExec ▸ hm'
  have hp'' : (commitTx wdClaimGoodChain (Audit.crankMetas wdDexKey wdMktKey wdPflKey) [] t).accts wdPflKey =
      some p' := hExec ▸ hp'
  have hD0Sol : dexSolvent (Dex.readBytes wdDexAcct.data) := by
    unfold dexSolvent
    decide +kernel
  have hD0Lookup : wdClaimGoodChain.accts wdDexKey = some wdDexAcct := rfl
  have hM0Lookup : wdClaimGoodChain.accts wdMktKey = some (wdCrankMkt STATUS_RESOLVED) := rfl
  have hP0Lookup : wdClaimGoodChain.accts wdPflKey = some (wdCrankPfl 0 0 4) := rfl
  have hD0Sol' : dexSolvent (Dex.readBytes (wdClaimGoodChain.acctOrEmpty wdDexKey).data) := by
    simpa [Chain.acctOrEmpty, hD0Lookup] using hD0Sol
  have hP1Cap : (PortfolioHeader.readBytes p'.data).capital =
      (PortfolioHeader.readBytes (wdCrankPfl 0 0 4).data).capital + 4 := by
    have h1 := hLand.2.2.1
    have hEq : PortfolioHeader.readBytes p'.data =
        { PortfolioHeader.readBytes (wdCrankPfl 0 0 4).data with
          capital := (PortfolioHeader.readBytes (wdCrankPfl 0 0 4).data).capital + 4 } := by
      simpa [Percolator.Verify.PromiseCoreCranksFwd.hdrOf, Chain.acctOrEmpty, hp'', hP0Lookup] using h1
    rw [hEq]
  have hL1Act : (Impl.legAt p'.data 0).active = 0 := by
    have h1 := hLand.2.2.2
    have hEq : Impl.legAt p'.data 0 =
        released { Impl.legAt (wdCrankPfl 0 0 4).data 0 with posPnl := 0 } := by
      change legLayout.readBytes (svm_codec Leg) p'.data 0 =
        released { legLayout.readBytes (svm_codec Leg) (wdCrankPfl 0 0 4).data 0 with posPnl := 0 }
      simpa [Percolator.Verify.PromiseCoreCranksFwd.legOf,
        Chain.acctOrEmpty, hp'', hP0Lookup] using h1
    rw [hEq]
    unfold Percolator.Verify.PromiseCoreCranksFwd.released
    rw [ite_eq_left ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩]
    rfl
  have hM1Eq : Market.readBytes m'.data =
      claimMkt (Market.readBytes (wdCrankMkt STATUS_RESOLVED).data)
        (Impl.legAt (wdCrankPfl 0 0 4).data 0) 4 := by
    have h1 := hLand.2.1
    change Market.readBytes m'.data =
      claimMkt (Market.readBytes (wdCrankMkt STATUS_RESOLVED).data)
        (legLayout.readBytes (svm_codec Leg) (wdCrankPfl 0 0 4).data 0) 4
    simpa [Percolator.Verify.PromiseCoreCranksFwd.mktOf, Percolator.Verify.PromiseCoreCranksFwd.legOf,
      Chain.acctOrEmpty, hm'', hM0Lookup, hP0Lookup] using h1
  refine ⟨wdClaimGoodChain, wdPid, wdDexKey, wdMktKey, wdPflKey,
    wdDexAcct, wdCrankMkt STATUS_RESOLVED, wdCrankPfl 0 0 4, d', m', p',
    wdClaimGood_setup, hLive, by decide, rfl, rfl, rfl, rfl,
    hD0Sol, by decide +kernel, by decide +kernel,
    hOk, hd', hm', hp', hP1Cap, hL1Act, ?_, ?_, hSol hD0Sol'⟩
  · rw [hM1Eq]
    decide +kernel
  · rw [hM1Eq]
    decide +kernel

theorem claimResolvedRejectsNonResolvedNV_proved : ClaimResolvedRejectsNonResolvedNV := by
  obtain ⟨t, _, hRun, _, _⟩ := wdClaimGood_ok
  have hGoodOk : coreOk wdClaimGoodChain wdPid (Audit.crankMetas wdDexKey wdMktKey wdPflKey) []
      (opIx IxOp.claimResolved) = true := coreOk_iff_ok.mpr ⟨t, hRun⟩
  have hBadFail := claimResolvedRejectsNonResolved_proved wdClaimBadChain wdPid
    ⟨wdDexKey, true⟩ ⟨wdMktKey, true⟩ ⟨wdPflKey, true⟩ [] [] (opIx IxOp.claimResolved)
    wdClaimBad_setup (by decide) rfl (by decide +kernel)
  exact ⟨wdClaimBadChain, wdClaimGoodChain, wdPid, wdDexKey, wdMktKey, wdPflKey,
    wdCrankMkt STATUS_ACTIVE, wdCrankMkt STATUS_RESOLVED,
    wdClaimBad_setup, wdClaimGood_setup,
    by decide, rfl, rfl, rfl, by decide +kernel, by decide +kernel,
    hBadFail.1, hBadFail.2, hGoodOk⟩

/-! ### Wind-Down & Settlement Master Theorem -/

theorem windDown_complete : WindDownPromises :=
  ⟨resolveMarketTransitions_proved, resolveMarketRejectsInvalid_proved,
   clearDeadLegSettlesAndClears_proved, clearDeadLegRejectsResolved_proved,
   claimResolvedPayoutAndSolvency_proved, claimResolvedRejectsNonResolved_proved,
   resolveMarketTransitionsNV_proved, resolveMarketRejectsInvalidNV_proved,
   clearDeadLegSettlesAndClearsNV_proved, clearDeadLegRejectsResolvedNV_proved,
   claimResolvedPayoutAndSolvencyNV_proved, claimResolvedRejectsNonResolvedNV_proved⟩

end Percolator.Core.Proofs
