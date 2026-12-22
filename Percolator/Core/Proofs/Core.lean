import Percolator.Core.Audit.Core
import Percolator.Core.Abi.Fixtures
import Percolator.Core.Proofs.Withdraw
import Percolator.Core.Proofs.WithdrawNV
import Percolator.Core.Proofs.Cash
import Percolator.Core.Proofs.BufferAndIns
import Percolator.Core.Proofs.AdminAndOracle
import Percolator.Core.Proofs.WindDown
import Percolator.Core.Proofs.TradeAndLiq
import Percolator.Core.Proofs.LiquidateDslNV
import Percolator.Core.Proofs.Ledger
import Percolator.Verify.RefineWindDown
import Percolator.Verify.AbstractSimpleSpecs
import LeanSVM.Verify.WitnessAuto

/-!
# Percolator.Core.Proofs.Core

Kernel-pure proofs for REAL compiled `Percolator.Core.dispatch`:
1. `VerifiedHandler` safety extractors (`startWindDown_safe`, `clearMatcher_safe`,
   `bindMatcher_safe`) for Op 14 and Op 22.
2. Direct refinement of `startWindDownHandler` to REAL `Percolator.Core.dispatch`.
3. Proofs of all `Percolator.Core.Audit` user promises and concrete existential (`∃`)
   non-vacuity witnesses (`audit_complete : Percolator.Core.Audit.AllPromises`).
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ExitViewAuto LeanSVM.Verify.CheckedDispatch
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.TypedAccounts Percolator.Verify.TypedChainComposition
open Percolator.Verify.PromiseCoreWindDownCranksFwd

/-! ### 1. `VerifiedHandler` Safety Extractors -/

theorem startWindDown_safe : startWindDownHandler.toUpdateEv.Safe :=
  startWindDownHandler.safe (specT := marketSpec) (by simp [startWindDownHandler]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ f hf => by
      simp only [startWindDownHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_singleton] at hf
      rw [hf]
      dsimp only [marketSpec]
      decide)

theorem clearMatcher_safe : clearMatcherHandler.toUpdateEv.Safe :=
  clearMatcherHandler.safe (specT := portfolioSpec) (by simp [clearMatcherHandler]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ f hf => by
      simp only [clearMatcherHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil,
        List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      all_goals
        dsimp only [portfolioSpec]
        decide)

theorem bindMatcher_safe : bindMatcherHandler.toUpdateEv.Safe :=
  bindMatcherHandler.safe (specT := portfolioSpec) (by simp [bindMatcherHandler]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ f hf => by
      simp only [bindMatcherHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil,
        List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      all_goals
        dsimp only [portfolioSpec]
        decide)

private theorem clearMatcher_bounded : clearMatcherHandler.toUpdateEv.Bounded :=
  clearMatcherHandler.bounded
    (fun p hp => by
      simp only [clearMatcherHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      all_goals decide)
    (fun x _ hSat _ => by
      have hP := hSat (0, portfolioSpec) (by simp [clearMatcherHandler])
      simp only [clearMatcherHandler]
      refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
        ⟨⟨hP.fits (by decide) (by decide), trivial⟩, fun _ _ => trivial⟩⟩⟩)

private theorem bindMatcher_bounded : bindMatcherHandler.toUpdateEv.Bounded :=
  bindMatcherHandler.bounded
    (fun p hp => by
      simp only [bindMatcherHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      all_goals decide)
    (fun x _ hSat _ => by
      have hP := hSat (0, portfolioSpec) (by simp [bindMatcherHandler])
      simp only [bindMatcherHandler]
      refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
        ⟨⟨hP.fits (by decide) (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩)

/-! ### 2. `startWindDownHandler` Refinement to REAL `Percolator.Core.dispatch` (Op 14) -/

/-- **Direct Refinement:** `startWindDownHandler.model` refines REAL compiled `Percolator.Core.dispatch`
    on any valid serialized Op 14 transaction (`LocalTxSetup`). -/
theorem startWindDown_handler_refines_dispatch {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (hLen : 1 ≤ ms.length)
    (hTag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.startWindDown) :
    let x := Query.inputs c ms sg ix pid (prefixIndex 1 hLen)
    (startWindDownHandler.model x c.slot).Outcome (fun _ _ => False) ⟨pid, ms, sg⟩ c
      (Contract.succeeded (Core.dispatch ACC_MEM_LO S.slots.sPre))
      (executeChainTxn c pid Core.dispatch ms sg ix).accts :=
  windDown_refines S (Nat.lt_of_lt_of_le Nat.zero_lt_one hLen) hTag

/-! ### 3. Op 14 Promises (`StartWindDownPermissionless` & `StartWindDownRejectsFresh`) -/

private def trivPolicy : AgavePolicy :=
  ⟨fun _ => False, fun _ => False, fun _ => True, fun _ => False, fun _ => True⟩

theorem startWindDownPermissionless_proved : StartWindDownPermissionless := by
  refine ⟨fun c pid ms sg ix hLen _ S hIx hOp =>
      startWindDown_handler_refines_dispatch S hLen ⟨hIx, hOp⟩, ?_⟩
  intro c pid mktKey ix a ms S hIx hOp ha hOwn hLam hSz hMag hAct hStale
  have hFund : Funded c ms := by
    intro i _
    rcases i with ⟨iv, hi⟩
    have hi0 : iv = 0 := by
      simp [ms, Impl.windDownMetas] at hi
      omega
    subst hi0
    have hk : ms[0].key = mktKey := rfl
    change (c.acctOrEmpty ms[0].key).lamports ≠ 0
    rw [hk, acctOrEmpty_of_lookup ha]
    exact hLam
  obtain ⟨t, a', hRun, _, hFound, hRead⟩ :=
    op14_startWindDown_constructive (P := trivPolicy) S hFund ⟨hIx, hOp⟩ ha hOwn hSz hMag hAct
      (Nat.lt_of_not_le hStale)
  have hRun' : Core.dispatch ACC_MEM_LO (serializeTx c ms [] ix pid) = .ok () t := hRun
  have hFound' : (commitTx c ms [] t).accts mktKey = some a' := hFound
  have hOk : coreOk c pid ms [] ix = true := by
    simp [coreOk, Contract.succeeded, hRun']
  have hExec : runCore c pid ms [] ix = commitTx c ms [] t := by
    simp [runCore, executeChainTxn, hRun']
  have hRef := startWindDown_handler_refines_dispatch S Nat.one_pos ⟨hIx, hOp⟩
  refine ⟨hOk, ⟨a', hExec ▸ hFound', hRead⟩, fun k hNe => ?_⟩
  have hRo : metaIsWritable ms k = false := by
    simp [ms, Impl.windDownMetas, metaIsWritable, hNe.symm]
  exact outcome_readOnly_unchanged hRef hRo

theorem startWindDownRejectsFresh_proved : StartWindDownRejectsFresh := by
  intro c pid mkt rest sg ix ms m S hIx hOp hBad
  have hRef := startWindDown_handler_refines_dispatch S (by simp [ms]) ⟨hIx, hOp⟩
  have hEnH : (startWindDownHandler.model
      (Query.inputs c ms sg ix pid (prefixIndex 1 (by simp [ms]))) c.slot).Enabled
      (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ↔
      ∃ fs ev, startWindDownHandler.toUpdateEv.eval
        (Query.inputs c ms sg ix pid (prefixIndex 1 (by simp [ms]))) c.slot = .ok (fs, ev) :=
    Percolator.Verify.WindDown.updateEv_enabled startWindDown_safe (prefixIndex 1 (by simp [ms])) c.slot
  have hDis : ¬ (startWindDownHandler.model
      (Query.inputs c ms sg ix pid (prefixIndex 1 (by simp [ms]))) c.slot).Enabled
      (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by
    rw [hEnH]
    rintro ⟨fs, ev, hEval⟩
    obtain ⟨_, _, _, _, _, hAct, hStale, _, _⟩ := (Percolator.Verify.WindDown.allowed ..).mp hEval
    have hEq : (Query.inputs c ms sg ix pid (prefixIndex 1 (by simp [ms]))).acct 0 =
        c.acctOrEmpty mkt.key := rfl
    rw [hEq] at hAct hStale
    rcases hBad with hNe | hLe
    · exact hNe hAct
    · exact Nat.not_lt_of_ge hLe hStale
  exact Query.Update.outcome_rollback_of_disabled hDis hRef

/-! ### 4. Op 22 Refinement (`clearMatcherHandler` & `bindMatcherHandler`) & Promises -/

private theorem dispatch_op22 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.setPortfolioMatcher) :
    Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      Core.SimpleOps.handleSetPortfolioMatcher ACC_MEM_LO S.slots.sPre := by
  have h := dispatch_route S hIx
  rw [hOp] at h
  exact h

private theorem mkPortfolioSpecSat {ι : Type} {x : Query.Inputs ι} {i : ι}
    (hWr : x.writable i = true) (hOwn : (x.acct i).owner = x.pid)
    (hSz : UInt64.ofNat (x.acct i).data.size = PflOff.size)
    (hMag : byteArrayReadU32 (x.acct i).data 0 = MAGIC_PORTFOLIO) :
    portfolioSpec.Sat x i :=
  { writable := fun _ => hWr
    signer   := fun h => by cases h
    owner    := hOwn
    minSize  := fun _ => by
      rw [hSz]
      exact UInt64.le_refl _
    magic    := fun _ _ h => by cases h
    tag      := fun off exp h => by
      simp only [portfolioSpec, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact hMag }

private theorem mkSignerSpecSat {ι : Type} {x : Query.Inputs ι} {i : ι}
    (hSig : x.signer i = true) : signerSpec.Sat x i :=
  { writable := fun h => by cases h
    signer   := fun _ => hSig
    owner    := trivial
    minSize  := fun h => by cases h
    magic    := fun _ _ h => by cases h
    tag      := fun _ _ h => by cases h }

private theorem clearMatcher_eval_ok_iff (x : Query.Inputs (Fin 2)) (fs : Contract.Words) (ev : DeclEvent) :
    clearMatcherHandler.toUpdateEv.eval x 0 = .ok (fs, ev) ↔
      1 ≤ x.ix.size ∧ x.writable 0 = true ∧ (x.acct 0).owner = x.pid ∧
      UInt64.ofNat (x.acct 0).data.size = PflOff.size ∧
      byteArrayReadU32 (x.acct 0).data 0 = MAGIC_PORTFOLIO ∧
      x.signer 1 = true ∧
      byteArrayReadPubkey (x.acct 0).data PortfolioHeader.ownerOff.toNat = x.key 1 ∧
      fs = [(PortfolioHeader.matcherCtxOff, 0),
            (PortfolioHeader.matcherCtxOff + 8, 0),
            (PortfolioHeader.matcherCtxOff + 16, 0),
            (PortfolioHeader.matcherCtxOff + 24, 0)] ∧
      ev = DeclEvent.silent := by
  rw [UpdateEv.eval_ok_iff]
  simp only [VerifiedHandlerEv.toUpdateEv, guardedRead_eval_ok_iff, clearMatcherHandler,
    List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const]
  constructor
  · rintro ⟨hIx, _, ⟨⟨hP, hS, _⟩, hRead⟩, _, _, rfl, rfl⟩
    svm_query_ok [PortfolioHeader.ownerOff] at hRead
    obtain ⟨_, hSz, hOwnEq⟩ := hRead
    exact ⟨hIx, hP.writable rfl, hP.owner, hSz, hP.tag 0 MAGIC_PORTFOLIO rfl,
      hS.signer rfl, decide_eq_true_eq.mp hOwnEq, rfl, rfl⟩
  · rintro ⟨hIx, hWr, hOwn, hSz, hMag, hSig, hOwnEq, rfl, rfl⟩
    refine ⟨hIx, (), ⟨⟨mkPortfolioSpecSat hWr hOwn hSz hMag, mkSignerSpecSat hSig, fun _ => trivial⟩, ?_⟩,
      (), rfl, rfl, rfl⟩
    svm_query_ok [PortfolioHeader.ownerOff]
    exact ⟨trivial, hSz, decide_eq_true hOwnEq⟩

private theorem bindMatcher_eval_ok_iff (x : Query.Inputs (Fin 3)) (fs : Contract.Words) (ev : DeclEvent) :
    bindMatcherHandler.toUpdateEv.eval x 0 = .ok (fs, ev) ↔
      1 ≤ x.ix.size ∧ x.writable 0 = true ∧ (x.acct 0).owner = x.pid ∧
      UInt64.ofNat (x.acct 0).data.size = PflOff.size ∧
      byteArrayReadU32 (x.acct 0).data 0 = MAGIC_PORTFOLIO ∧
      x.signer 1 = true ∧
      byteArrayReadPubkey (x.acct 0).data PortfolioHeader.ownerOff.toNat = x.key 1 ∧
      fs = [(PortfolioHeader.matcherCtxOff, (x.key 2).w0),
            (PortfolioHeader.matcherCtxOff + 8, (x.key 2).w1),
            (PortfolioHeader.matcherCtxOff + 16, (x.key 2).w2),
            (PortfolioHeader.matcherCtxOff + 24, (x.key 2).w3)] ∧
      ev = DeclEvent.silent := by
  rw [UpdateEv.eval_ok_iff]
  simp only [VerifiedHandlerEv.toUpdateEv, guardedRead_eval_ok_iff, bindMatcherHandler,
    List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const]
  constructor
  · rintro ⟨hIx, k, ⟨⟨hP, hS, _⟩, hRead⟩, k', hComp, rfl, rfl⟩
    svm_query_ok [readKey, PortfolioHeader.ownerOff] at hRead
    obtain ⟨_, hSz, hOwnEq, hK⟩ := hRead
    have hKeq : k = k' := Except.ok.inj hComp
    subst hKeq
    subst hK
    exact ⟨hIx, hP.writable rfl, hP.owner, hSz, hP.tag 0 MAGIC_PORTFOLIO rfl,
      hS.signer rfl, decide_eq_true_eq.mp hOwnEq, rfl, rfl⟩
  · rintro ⟨hIx, hWr, hOwn, hSz, hMag, hSig, hOwnEq, rfl, rfl⟩
    refine ⟨hIx, x.key 2, ⟨⟨mkPortfolioSpecSat hWr hOwn hSz hMag, mkSignerSpecSat hSig, fun _ => trivial⟩, ?_⟩,
      x.key 2, rfl, rfl, rfl⟩
    svm_query_ok [readKey, PortfolioHeader.ownerOff]
    exact ⟨trivial, hSz, decide_eq_true hOwnEq⟩

/-- **Direct Refinement (Op 22 clear branch):** `clearMatcherHandler.model` refines REAL compiled
    `Percolator.Core.dispatch` on any valid serialized 2-account Op 22 transaction (`LocalTxSetup`). -/
theorem setMatcher_clear_handler_refines_dispatch {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hLen : ms.length = 2) (hTag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.setPortfolioMatcher) :
    let x := Query.inputs c ms sg ix pid (prefixIndex 2 (by omega))
    (clearMatcherHandler.model x 0).Outcome (fun _ _ => False) ⟨pid, ms, sg⟩ c
      (Contract.succeeded (Core.dispatch ACC_MEM_LO S.slots.sPre))
      (executeChainTxn c pid Core.dispatch ms sg ix).accts := by
  refine Contract.refines (prog := Core.dispatch) (ix := ix)
    (clearMatcherHandler.toUpdateEv.verifySlots clearMatcher_safe clearMatcher_bounded S.slots
      (prefixIndex 2 (by omega)) (fun j => S.nonDup (prefixIndex 2 (by omega) j)) STACK_MEM_HI 0
      (TxForward.fwd_pure S.slots.sPre 0) ?_).valid
  change Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = _
  rw [dispatch_op22 S hTag.1 hTag.2]
  have hNum : Input.numAccounts ACC_MEM_LO S.slots.sPre = .ok 2 S.slots.sPre := by
    change SvmStep.ok (S.slots.sPre.readU64 ACC_MEM_LO) _ = _
    rw [S.slots.validInput.numAccsEq, TxSlotBundle.specs, txAccSpecs_length]
    exact congrArg (fun n => SvmStep.ok (UInt64.ofNat n) S.slots.sPre) hLen
  have hNotGe3 : ¬ ((2 : UInt64) ≥ 3) := by decide
  have hUnp := TxForward.fwd_unpack2 S.slots PErr.aliasedAccounts (by omega)
    (fun i hi => S.nonDup ⟨i, by omega⟩)
  have hDef : Core.SimpleOps.handleSetPortfolioMatcher ACC_MEM_LO S.slots.sPre =
      (do
        if (← Input.numAccounts ACC_MEM_LO) >= 3 then
          let (pfl, owner, matcherCtx, ixSlice, pid) ← LeanSVM.Verify.unpack3 ACC_MEM_LO PErr.aliasedAccounts
          bindMatcherHandler.run (pure 0)
            ⟨fun i => match i.val with | 0 => pfl | 1 => owner | _ => matcherCtx, ixSlice, pid⟩
        else
          let (pfl, owner, ixSlice, pid) ← LeanSVM.Verify.unpack2 ACC_MEM_LO PErr.aliasedAccounts
          clearMatcherHandler.run (pure 0)
            ⟨fun i => match i.val with | 0 => pfl | _ => owner, ixSlice, pid⟩) S.slots.sPre := rfl
  rw [hDef, bind_ok hNum]
  simp only [hNotGe3, ↓reduceIte]
  rw [bind_ok hUnp.run]
  dsimp only
  congr 1
  congr 1
  funext i
  rcases i with ⟨iv, hiv⟩
  have hc : iv = 0 ∨ iv = 1 := by omega
  rcases hc with rfl | rfl
  all_goals rfl

/-- **Direct Refinement (Op 22 bind branch):** `bindMatcherHandler.model` refines REAL compiled
    `Percolator.Core.dispatch` on any valid serialized `≥ 3`-account Op 22 transaction (`LocalTxSetup`). -/
theorem setMatcher_bind_handler_refines_dispatch {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hLen : 3 ≤ ms.length) (hTag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.setPortfolioMatcher) :
    let x := Query.inputs c ms sg ix pid (prefixIndex 3 hLen)
    (bindMatcherHandler.model x 0).Outcome (fun _ _ => False) ⟨pid, ms, sg⟩ c
      (Contract.succeeded (Core.dispatch ACC_MEM_LO S.slots.sPre))
      (executeChainTxn c pid Core.dispatch ms sg ix).accts := by
  refine Contract.refines (prog := Core.dispatch) (ix := ix)
    (bindMatcherHandler.toUpdateEv.verifySlots bindMatcher_safe bindMatcher_bounded S.slots
      (prefixIndex 3 hLen) (fun j => S.nonDup (prefixIndex 3 hLen j)) STACK_MEM_HI 0
      (TxForward.fwd_pure S.slots.sPre 0) ?_).valid
  change Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = _
  rw [dispatch_op22 S hTag.1 hTag.2]
  have hNum : Input.numAccounts ACC_MEM_LO S.slots.sPre =
      .ok (UInt64.ofNat ms.length) S.slots.sPre := by
    change SvmStep.ok (S.slots.sPre.readU64 ACC_MEM_LO) _ = _
    rw [S.slots.validInput.numAccsEq, TxSlotBundle.specs, txAccSpecs_length]
  have hGe3 : UInt64.ofNat ms.length ≥ 3 := by
    have hLt : ms.length < 2 ^ 64 := Nat.lt_of_le_of_lt S.bounds.1 (by decide)
    rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
    exact hLen
  have hUnp := TxForward.fwd_unpack3 S.slots PErr.aliasedAccounts hLen
    (fun i hi => S.nonDup ⟨i, by omega⟩)
  have hDef : Core.SimpleOps.handleSetPortfolioMatcher ACC_MEM_LO S.slots.sPre =
      (do
        if (← Input.numAccounts ACC_MEM_LO) >= 3 then
          let (pfl, owner, matcherCtx, ixSlice, pid) ← LeanSVM.Verify.unpack3 ACC_MEM_LO PErr.aliasedAccounts
          bindMatcherHandler.run (pure 0)
            ⟨fun i => match i.val with | 0 => pfl | 1 => owner | _ => matcherCtx, ixSlice, pid⟩
        else
          let (pfl, owner, ixSlice, pid) ← LeanSVM.Verify.unpack2 ACC_MEM_LO PErr.aliasedAccounts
          clearMatcherHandler.run (pure 0)
            ⟨fun i => match i.val with | 0 => pfl | _ => owner, ixSlice, pid⟩) S.slots.sPre := rfl
  rw [hDef, bind_ok hNum]
  simp only [hGe3, ↓reduceIte]
  rw [bind_ok hUnp.run]
  dsimp only
  congr 1
  congr 1
  funext i
  rcases i with ⟨iv, hiv⟩
  have hc : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
  rcases hc with rfl | rfl | rfl
  all_goals rfl

theorem setMatcherRejectsUnsigned_proved : SetMatcherRejectsUnsigned := by
  intro c pid pfl owner rest sg ix ms S hIx hOp hNotSig
  by_cases hLen3 : 3 ≤ ms.length
  · have hRef := setMatcher_bind_handler_refines_dispatch S hLen3 ⟨hIx, hOp⟩
    let x := Query.inputs c ms sg ix pid (prefixIndex 3 hLen3)
    have hEn : (bindMatcherHandler.model x 0).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ↔
        ∃ fs ev, bindMatcherHandler.toUpdateEv.eval x 0 = .ok (fs, ev) :=
      Percolator.Verify.WindDown.updateEv_enabled bindMatcher_safe (prefixIndex 3 hLen3) 0
    have hDis : ¬ (bindMatcherHandler.model x 0).Enabled
        (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by
      rw [hEn]
      rintro ⟨fs, ev, hEv⟩
      obtain ⟨_, _, _, _, _, hSig, _, _, _⟩ := (bindMatcher_eval_ok_iff ..).mp hEv
      exact hNotSig (decide_eq_true_eq.mp hSig)
    exact Query.Update.outcome_rollback_of_disabled hDis hRef
  · have hLen2 : ms.length = 2 := by
      have : 2 ≤ ms.length := by simp [ms]
      omega
    have hRef := setMatcher_clear_handler_refines_dispatch S hLen2 ⟨hIx, hOp⟩
    let x := Query.inputs c ms sg ix pid (prefixIndex 2 (by omega))
    have hEn : (clearMatcherHandler.model x 0).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ↔
        ∃ fs ev, clearMatcherHandler.toUpdateEv.eval x 0 = .ok (fs, ev) :=
      Percolator.Verify.WindDown.updateEv_enabled clearMatcher_safe (prefixIndex 2 (by omega)) 0
    have hDis : ¬ (clearMatcherHandler.model x 0).Enabled
        (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by
      rw [hEn]
      rintro ⟨fs, ev, hEv⟩
      obtain ⟨_, _, _, _, _, hSig, _, _, _⟩ := (clearMatcher_eval_ok_iff ..).mp hEv
      exact hNotSig (decide_eq_true_eq.mp hSig)
    exact Query.Update.outcome_rollback_of_disabled hDis hRef

theorem setMatcher_backward_proved :
    ∀ c pid ms sg ix,
      LocalTxSetup c ms sg ix pid → Live c ms →
      0 < ix.size → byteArrayRead ix 0 = IxOp.setPortfolioMatcher →
      coreOk c pid ms sg ix = true →
      ∃ pfl owner a', ms[0]? = some pfl ∧ ms[1]? = some owner ∧
        (PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data).owner = owner.key ∧
        owner.key ∈ sg ∧
        (runCore c pid ms sg ix).accts pfl.key = some a' ∧
        PortfolioHeader.readBytes a'.data =
          { PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data with
            matcherCtx := (ms[2]?.map TxAccMeta.key).getD Pubkey.zero } ∧
        portfolioLayout.slotListBytes a'.data = portfolioLayout.slotListBytes (c.acctOrEmpty pfl.key).data ∧
        (∀ k, k ≠ pfl.key → (c.accts k = none → metaIsWritable ms k = false) →
          (runCore c pid ms sg ix).accts k = c.accts k) := by
  intro c pid ms sg ix S hLive hIx hOp hOk
  cases hRun : Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | err e t =>
    simp [coreOk, Contract.succeeded, hRun] at hOk
  | ok u t =>
    cases u
    have hRunH : Core.SimpleOps.handleSetPortfolioMatcher ACC_MEM_LO S.slots.sPre = .ok () t :=
      (dispatch_op22 S hIx hOp).symm.trans hRun
    have hFund : ExistingFunded c ms := fun k hw a ha => hLive k hw a ha
    obtain ⟨b, old, hOld, hOwn, hSig, a', hFound, _, _, hHdr, hSlots, hFr⟩ :=
      (Percolator.Verify.AbstractSimpleSpecs.setPortfolioMatcher_effect S.bounds hFund hRunH).1
    have hLen : 2 ≤ ms.length := b.tx.hLen
    have hk0 : (ms[0]'(by omega)).key = b.pflKey := rfl
    have hk1 : (ms[1]'(by omega)).key = b.ownerKey := rfl
    have hExec : runCore c pid ms sg ix = commitTx c ms sg t := by
      simp [runCore, executeChainTxn, hRun]
    refine ⟨ms[0]'(by omega), ms[1]'(by omega), a',
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      ?_, hSig, hExec ▸ hk0 ▸ hFound, ?_, ?_, ?_⟩
    · rw [hk0, hk1, acctOrEmpty_of_lookup hOld]
      exact hOwn
    · rw [hk0, acctOrEmpty_of_lookup hOld]
      exact hHdr
    · rw [hk0, acctOrEmpty_of_lookup hOld]
      exact hSlots
    · intro k hne hNone
      rw [hExec]
      exact hFr k (hk0 ▸ hne) hNone

/-- Forward execution of Op 22 (`handleSetPortfolioMatcher`) on 3 accounts `[pfl, owner, matcher]`. -/
theorem setMatcher_forward_proved :
    ∀ c pid pflKey ownerKey matcherKey ix a,
      let ms := bindMatcherMetas pflKey ownerKey matcherKey
      LocalTxSetup c ms [ownerKey] ix pid →
      0 < ix.size → byteArrayRead ix 0 = IxOp.setPortfolioMatcher →
      c.accts pflKey = some a → a.owner = pid → a.lamports ≠ 0 →
      a.data.size = PflOff.size.toNat →
      (PortfolioHeader.readBytes a.data).magic = MAGIC_PORTFOLIO →
      (PortfolioHeader.readBytes a.data).owner = ownerKey →
      coreOk c pid ms [ownerKey] ix = true ∧
      (∃ a', (runCore c pid ms [ownerKey] ix).accts pflKey = some a' ∧
        PortfolioHeader.readBytes a'.data =
          { PortfolioHeader.readBytes a.data with matcherCtx := matcherKey } ∧
        portfolioLayout.slotListBytes a'.data = portfolioLayout.slotListBytes a.data) ∧
      (∀ k, k ≠ pflKey → (runCore c pid ms [ownerKey] ix).accts k = c.accts k) := by
  intro c pid pflKey ownerKey matcherKey ix a ms S hIx hOp ha hOwn hLam hSz hMag hPflOwn
  have hLen3 : 3 ≤ ms.length := by simp [ms, bindMatcherMetas]
  have hRef := setMatcher_bind_handler_refines_dispatch S hLen3 ⟨hIx, hOp⟩
  let x := Query.inputs c ms [ownerKey] ix pid (prefixIndex 3 hLen3)
  have hLook : c.acctOrEmpty pflKey = a := acctOrEmpty_of_lookup ha
  have hX0 : x.acct 0 = a := hLook
  have hX1 : x.key 1 = ownerKey := rfl
  have hEv : bindMatcherHandler.toUpdateEv.eval x 0 = .ok
      ([(PortfolioHeader.matcherCtxOff, (x.key 2).w0),
        (PortfolioHeader.matcherCtxOff + 8, (x.key 2).w1),
        (PortfolioHeader.matcherCtxOff + 16, (x.key 2).w2),
        (PortfolioHeader.matcherCtxOff + 24, (x.key 2).w3)], DeclEvent.silent) := by
    apply (bindMatcher_eval_ok_iff x _ _).mpr
    refine ⟨hIx, by simp [x, Query.inputs, prefixIndex, ms, bindMatcherMetas, metaIsWritable],
      hX0 ▸ hOwn, ?_, hX0 ▸ hMag,
      by simp [x, Query.inputs, prefixIndex, ms, bindMatcherMetas],
      hX0 ▸ hX1 ▸ hPflOwn, rfl, rfl⟩
    rw [hX0, hSz]
    rfl
  have hEn : (bindMatcherHandler.model x 0).Enabled (fun _ _ => False) ⟨pid, ms, [ownerKey]⟩ c.acctOrEmpty :=
    (Percolator.Verify.WindDown.updateEv_enabled bindMatcher_safe (prefixIndex 3 hLen3) 0).mpr ⟨_, _, hEv⟩
  have hOk : coreOk c pid ms [ownerKey] ix = true := hRef.1.mpr hEn
  have hLive : Live c ms := by
    intro k hWr ak hak
    have hEqK : k = pflKey := by
      simp only [ms, bindMatcherMetas, metaIsWritable, List.any_cons, List.any_nil,
        Bool.or_false, Bool.and_false, Bool.and_true, beq_iff_eq] at hWr
      exact hWr.symm
    subst hEqK
    cases ha.symm.trans hak
    exact hLam
  obtain ⟨pfl, owner, a', hp0, _, _, _, hFound, hHdr, hSlots, hFr⟩ :=
    setMatcher_backward_proved c pid ms [ownerKey] ix S hLive hIx hOp hOk
  have hpKey : pfl.key = pflKey := by
    simp [ms, bindMatcherMetas] at hp0
    rw [← hp0]
  rw [hpKey] at hFound hHdr hSlots hFr
  rw [hLook] at hHdr hSlots
  refine ⟨hOk, ⟨a', hFound, by simpa [ms, bindMatcherMetas] using hHdr, hSlots⟩, ?_⟩
  intro k hne
  exact hFr k hne fun _ => by
    simp [ms, bindMatcherMetas, metaIsWritable, Ne.symm hne]

theorem setMatcherOwnerOnly_proved : SetMatcherOwnerOnly :=
  ⟨fun _ _ _ _ _ hLen _ S hIx hOp => setMatcher_bind_handler_refines_dispatch S hLen ⟨hIx, hOp⟩,
   fun _ _ _ _ _ _ hLen2 S hIx hOp => setMatcher_clear_handler_refines_dispatch S hLen2 ⟨hIx, hOp⟩,
   setMatcher_forward_proved, setMatcher_backward_proved⟩

/-! ### 5. Concrete Existential Non-Vacuity Witnesses (Kernel-Pure) -/

private abbrev witPid : Pubkey := Core.Abi.abiPid
private abbrev witMktKey : Pubkey := Core.Abi.abiMktKey
private abbrev witPflKey : Pubkey := Core.Abi.abiPflKey
private abbrev witOwnerKey : Pubkey := Core.Abi.abiOwnerKey
private abbrev witMatcherKey : Pubkey := Core.Abi.abiMatcherKey
private abbrev witMktAcct : ChainAcct := Core.Abi.mkMarketAcct 0 0 0
private abbrev witPflAcct : ChainAcct := Core.Abi.mkPortfolioAcct witOwnerKey Pubkey.zero
private def witStaleChain : Chain := WitnessAuto.mkChain 1 [witMktAcct]
private def witFreshChain : Chain := WitnessAuto.mkChain 0 [witMktAcct]
private def witPflChain : Chain := WitnessAuto.mkChain 1 [witPflAcct]

private theorem witMkt_props :
    witMktAcct.data.size = Market.size.toNat ∧
    (Market.readBytes witMktAcct.data).magic = MAGIC_MARKET ∧
    (Market.readBytes witMktAcct.data).status = STATUS_ACTIVE ∧
    (Market.readBytes witMktAcct.data).lastOracleSlot = 0 ∧
    (Market.readBytes witMktAcct.data).maxStaleness = 0 := by
  decide +kernel

private theorem witPfl_props :
    witPflAcct.data.size = PflOff.size.toNat ∧
    (PortfolioHeader.readBytes witPflAcct.data).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes witPflAcct.data).owner = witOwnerKey ∧
    (PortfolioHeader.readBytes witPflAcct.data).matcherCtx ≠ witMatcherKey := by
  decide +kernel

theorem startWindDownPermissionlessNV_proved : StartWindDownPermissionlessNV := by
  obtain ⟨hSz, hMag, hAct, hLast, hMax⟩ := witMkt_props
  have hS : LocalTxSetup witStaleChain (Impl.windDownMetas witMktKey) [] ⟨#[IxOp.startWindDown]⟩ witPid :=
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  have ha : witStaleChain.accts witMktKey = some witMktAcct := rfl
  obtain ⟨hOk, ⟨a', hFound, hRead⟩, _⟩ := startWindDownPermissionless_proved.2
    witStaleChain witPid witMktKey ⟨#[IxOp.startWindDown]⟩ witMktAcct
    hS (by decide) rfl ha rfl (by decide) hSz hMag hAct
    (by
      unfold mktOracleFresh
      rw [hLast, hMax]
      decide)
  exact ⟨witStaleChain, witPid, witMktKey, ⟨#[IxOp.startWindDown]⟩, witMktAcct, a',
    hS, by decide, rfl, ha, hAct, hOk, hFound, by rw [hRead]⟩

theorem startWindDownRejectsFreshNV_proved : StartWindDownRejectsFreshNV := by
  obtain ⟨_, _, hAct, hLast, hMax⟩ := witMkt_props
  have hS : LocalTxSetup witFreshChain (Impl.windDownMetas witMktKey) [] ⟨#[IxOp.startWindDown]⟩ witPid :=
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  have ha : witFreshChain.accts witMktKey = some witMktAcct := rfl
  have hFresh : witFreshChain.slot.toNat ≤
      (Market.readBytes witMktAcct.data).lastOracleSlot.toNat +
      (Market.readBytes witMktAcct.data).maxStaleness.toNat := by
    rw [hLast, hMax]
    decide
  obtain ⟨hFail, hKeep⟩ := startWindDownRejectsFresh_proved
    witFreshChain witPid ⟨witMktKey, true⟩ [] [] ⟨#[IxOp.startWindDown]⟩
    hS (by decide) rfl (Or.inr (by simpa only [acctOrEmpty_of_lookup ha] using hFresh))
  exact ⟨witFreshChain, witPid, witMktKey, ⟨#[IxOp.startWindDown]⟩, witMktAcct,
    hS, by decide, rfl, ha, hAct, hFresh, hFail, hKeep⟩

private theorem witPfl_localSetup (sg : List Pubkey) :
    LocalTxSetup witPflChain (bindMatcherMetas witPflKey witOwnerKey witMatcherKey)
      sg ⟨#[IxOp.setPortfolioMatcher]⟩ witPid := by
  refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
  intro m hm a ha
  have hEq : a = witPflAcct := by
    simp only [witPflChain, WitnessAuto.mkChain, List.find?_cons, List.find?_nil] at ha
    split at ha
    · exact (Option.some.inj ha).symm
    · cases ha
  subst hEq
  rw [witPfl_props.1]
  decide

private theorem witPfl_lookup : witPflChain.accts witPflKey = some witPflAcct := by
  have hk : (witPflAcct.key == witPflKey) = true := rfl
  change List.find? (fun a => a.key == witPflKey) [witPflAcct] = some witPflAcct
  simp [hk]

theorem setMatcherOwnerOnlyNV_proved : SetMatcherOwnerOnlyNV := by
  obtain ⟨hSz, hMag, hOwn, hNe⟩ := witPfl_props
  have hS := witPfl_localSetup [witOwnerKey]
  have ha := witPfl_lookup
  obtain ⟨hOk, ⟨a', hFound, hRead, _⟩, _⟩ := setMatcher_forward_proved
    witPflChain witPid witPflKey witOwnerKey witMatcherKey ⟨#[IxOp.setPortfolioMatcher]⟩ witPflAcct
    hS (by decide) rfl ha rfl (by decide) hSz hMag hOwn
  exact ⟨witPflChain, witPid, witPflKey, witOwnerKey, witMatcherKey,
    ⟨#[IxOp.setPortfolioMatcher]⟩, witPflAcct, a', hS, by decide, rfl, ha, hNe, hOk, hFound, by rw [hRead]⟩

theorem setMatcherRejectsUnsignedNV_proved : SetMatcherRejectsUnsignedNV := by
  obtain ⟨_, _, hOwn, _⟩ := witPfl_props
  have hS := witPfl_localSetup []
  have ha := witPfl_lookup
  obtain ⟨hFail, hKeep⟩ := setMatcherRejectsUnsigned_proved
    witPflChain witPid ⟨witPflKey, true⟩ ⟨witOwnerKey, false⟩ [⟨witMatcherKey, false⟩]
    [] ⟨#[IxOp.setPortfolioMatcher]⟩ hS (by decide) rfl (by simp)
  exact ⟨witPflChain, witPid, witPflKey, witOwnerKey, witMatcherKey,
    ⟨#[IxOp.setPortfolioMatcher]⟩, witPflAcct, hS, by decide, rfl, ha, hOwn, hFail, hKeep⟩

/-! ### 6. Master Audit Proof -/

theorem audit_complete : Percolator.Core.Audit.AllPromises := by
  unfold Percolator.Core.Audit.AllPromises
  let ⟨p9, p9r, p24, p24r, p25, p25r, p21, p21r,
       nv9, nv9r, nv24, nv24r, nv25, nv25r, nv21, nv21r⟩ := bufferAndIns_complete
  let ⟨p0, p0r, p5, p5r, p4, p4r, p2, p2r, p19, p19r,
       nv0, nv0r, nv5, nv5r, nv4, nv4r, nv2, nv2r, nv19, nv19r⟩ := adminAndOracle_complete
  let ⟨p16, p16r, p13, p13r, p17, p17r,
       nv16, nv16r, nv13, nv13r, nv17, nv17r⟩ := windDown_complete
  let ⟨p10, p10r, p11, p11r, p23, p23r,
       nv10, nv10r, nv11, nv11r, nv23, nv23r⟩ := tradeAndLiq_complete
  let ⟨p12_0, p12_1, p12r, p12rh, nv12_0, nv12_1, nv12r, nv12rh⟩ := liquidateDsl_complete
  exact ⟨startWindDownPermissionless_proved,
   startWindDownRejectsFresh_proved,
   setMatcherOwnerOnly_proved,
   setMatcherRejectsUnsigned_proved,
   withdrawCollateralBooksAndOwner_proved,
   withdrawCollateralIMAtCurrentMarks_proved,
   withdrawCollateralRejectsUnsigned_proved,
   depositCollateralBooksAndOwner_proved,
   depositCollateralRejectsUnsigned_proved,
   depositInsuranceBooksAndSolvency_proved,
   depositInsuranceRejectsUnsigned_proved,
   p9, p9r, p24, p24r, p25, p25r, p21, p21r,
   p0, p0r, p5, p5r, p4, p4r, p2, p2r, p19, p19r,
   p16, p16r, p13, p13r, p17, p17r,
   p10, p10r, p11, p11r, p23, p23r,
   p12_0, p12_1, p12r, p12rh,
   coreBucketVaultLedger_proved, pflMarginHeaderLedger_proved,
   startWindDownPermissionlessNV_proved,
   startWindDownRejectsFreshNV_proved,
   setMatcherOwnerOnlyNV_proved,
   setMatcherRejectsUnsignedNV_proved,
   withdrawCollateralBooksAndOwnerNV_proved,
   withdrawCollateralIMAtCurrentMarksNV_proved,
   withdrawCollateralRejectsUnsignedNV_proved,
   depositCollateralBooksAndOwnerNV_proved,
   depositCollateralRejectsUnsignedNV_proved,
   depositInsuranceBooksAndSolvencyNV_proved,
   depositInsuranceRejectsUnsignedNV_proved,
   nv9, nv9r, nv24, nv24r, nv25, nv25r, nv21, nv21r,
   nv0, nv0r, nv5, nv5r, nv4, nv4r, nv2, nv2r, nv19, nv19r,
   nv16, nv16r, nv13, nv13r, nv17, nv17r,
   nv10, nv10r, nv11, nv11r, nv23, nv23r,
   nv12_0, nv12_1, nv12r, nv12rh,
   coreBucketVaultLedgerNV_proved, pflMarginHeaderLedgerNV_proved⟩

end Percolator.Core.Proofs
