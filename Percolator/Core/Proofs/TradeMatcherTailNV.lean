import Percolator.Core.Proofs.TradeMatcherCpiNV

/-!
# Percolator.Core.Proofs.TradeMatcherTailNV

Concrete settlement tail step proofs for Op 23 (`IxOp.tradeWithMatcher`)
non-vacuity.
-/
namespace Percolator.Core.Proofs.TradeMatcherWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.MathSpecs (StackStep)
open LeanSVM.Verify.SymExec (SymFrame WSpan)
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs
  (PFrame Ctx DexOp DexTrace DexStep bucketSum legLayout legLayout_ptr
   findLegLoop_spec Wall FirstRes inFieldSpans_inSpan)
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractSimpleSpecs (slotDirty)
open Percolator.Verify.AbstractTradeAndLiqSpecs
open Percolator.Verify.PromiseCoreWaveHandlersTrade
open LeanSVM.Verify.ChainLiveness (inSlotOwnerDataLen_disj_data_write)
open Percolator.Core.Proofs.TradeHelpers
open Percolator.Verify.PromiseCoreKernelFootprints
  (getClockSlot_foot tradeCore_foot tradeNettedCore_foot mulDiv64CeilSat_foot TradeW SolventW
   prep_mkt ctx_cells cell_toNat wspan_range)
open Percolator.Verify.PromiseCoreMatcherFootprints
  (prep_slots matcherCpi_three_stack matcherCpi_single_stack)
open Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher
  (quad CallW LoopW callW_spans tail_rel fullB offered)
open Percolator.Verify.PromiseCoreWindDownCranksFwd (wk witPolicy)

theorem twm_acct_size5 : (twmSetup.slots.acct ⟨5, by decide⟩).data.size = 32 := by
  decide +kernel

theorem twm_acct_size6 : (twmSetup.slots.acct ⟨6, by decide⟩).data.size = 464 := by
  decide +kernel

theorem twmTail_eq_bind (d tk lp mc seq pidPtr ixPtr after trail ctxBuf mktArr k : UInt64) :
    Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher.twmTail
      d tk lp mc seq pidPtr ixPtr after trail ctxBuf mktArr k =
    ((validateMatcherHeader mc seq).bind fun _ =>
      (stackAlloc 40).bind fun freshCtx =>
        (storeU64 freshCtx 0 pidPtr).bind fun _ =>
          (storeU64 freshCtx 8 mktArr).bind fun _ =>
            (storeU64 freshCtx 16 k).bind fun _ =>
              (storeU64 freshCtx 24 after).bind fun _ =>
                (storeU64 freshCtx 32 trail).bind fun _ =>
                  (stackAlloc 40).bind fun argsBuf =>
                    (storeU64 argsBuf 32 freshCtx).bind fun _ =>
                      (storeU64 ctxBuf 0 ixPtr).bind fun _ =>
                        (storeU64 ctxBuf 8 mktArr).bind fun _ =>
                          (storeU64 ctxBuf 16 mc).bind fun _ =>
                            (storeU64 ctxBuf 24 k).bind fun _ =>
                              (storeU64 ctxBuf 32 argsBuf).bind fun _ =>
                                settleMatcherOffersLoop d tk lp ctxBuf 0) := by
  unfold Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher.twmTail
  funext s
  simp only [Bind.bind]

private theorem twm_tail_staged {sC sF sL : SvmState} {pidPtr mktArr trailCur p6 ixPtr d5 : Ptr}
    (hsF : (((((({ sC with stackSp := STACK_MEM_HI - 728 }.writeU64 (STACK_MEM_HI - 728) pidPtr).writeU64
      (STACK_MEM_HI - 728 + 8) mktArr).writeU64 (STACK_MEM_HI - 728 + 16) 1).writeU64
      (STACK_MEM_HI - 728 + 24) trailCur).writeU64 (STACK_MEM_HI - 728 + 32) 0)) = sF)
    (hsL : (((((({ sF with stackSp := STACK_MEM_HI - 768 }.writeU64 (STACK_MEM_HI - 768 + 32)
      (STACK_MEM_HI - 728)).writeU64 (STACK_MEM_HI - 536) ixPtr).writeU64
      (STACK_MEM_HI - 536 + 8) mktArr).writeU64 (STACK_MEM_HI - 536 + 16) d5).writeU64
      (STACK_MEM_HI - 536 + 24) 1).writeU64 (STACK_MEM_HI - 536 + 32) (STACK_MEM_HI - 768)) = sL)
    (hMsoL : MemStackOr sC sL (fun _ => False))
    (hLC24 : sL.readU64 (STACK_MEM_HI - 536 + 24) = 1) :
    let argsBuf : UInt64 := STACK_MEM_HI - 768
    let sTrade := (((((sL.writeU64 argsBuf (AccountView.keyPtr p6)).writeU64
      (argsBuf + 8) 1).writeU8 (argsBuf + 9) 1).writeU64 (argsBuf + 16) 1).writeU64 (argsBuf + 24) 200)
    Percolator.Verify.PromiseCoreKernelFwd.Staged sC sTrade argsBuf (AccountView.keyPtr p6) 1 200 ∧
    sTrade.stackSp = argsBuf ∧ sTrade.readU64 (STACK_MEM_HI - 536 + 24) = 1 := by
  let argsBuf : UInt64 := STACK_MEM_HI - 768
  let sTrade := (((((sL.writeU64 argsBuf (AccountView.keyPtr p6)).writeU64
    (argsBuf + 8) 1).writeU8 (argsBuf + 9) 1).writeU64 (argsBuf + 16) 1).writeU64 (argsBuf + 24) 200)
  have hU64 {u : SvmState} {p q v : UInt64} (h : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat)
      (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64) :
      (u.writeU64 q v).readU64 p = u.readU64 p :=
    readU64_writeU64_disjoint_span u q p v hq hp (Or.elim h Or.inr Or.inl)
  have hSpT : sTrade.stackSp = argsBuf := by
    simp only [sTrade, ← hsL]
    rfl
  have hStaged : Percolator.Verify.PromiseCoreKernelFwd.Staged sC sTrade argsBuf
      (AccountView.keyPtr p6) 1 200 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine Percolator.Verify.PromiseCoreKernelFwd.so64
        (Percolator.Verify.PromiseCoreKernelFwd.so64
          (Percolator.Verify.PromiseCoreKernelFwd.so8
            (Percolator.Verify.PromiseCoreKernelFwd.so64
              (Percolator.Verify.PromiseCoreKernelFwd.so64 hMsoL _ _ (by decide))
              _ _ (by decide))
            _ _ (by decide))
          _ _ (by decide))
        _ _ (by decide)
    · change 256 ≤ sTrade.stackSp.toNat ∧ sTrade.stackSp.toNat ≤ STACK_MEM_HI.toNat
      rw [hSpT]
      decide
    · rw [hSpT]
      decide
    · simp only [sTrade, ← hsL, ← hsF]
      rfl
    · simp only [sTrade, TradeArgs.mktKeyOff, u64_add_0]
      rw [hU64 (by decide) (by decide) (by decide), hU64 (by decide) (by decide) (by decide),
        twm_readU64_writeU8 (by decide) (by decide),
        hU64 (by decide) (by decide) (by decide)]
      exact SvmState.readU64_writeU64_same _ _ _
    · simp only [sTrade, TradeArgs.modeOff]
      change (((((sL.writeU64 argsBuf (AccountView.keyPtr p6)).writeU64
        (argsBuf + 8) 1).writeU8 (argsBuf + 9) 1).writeU64 (argsBuf + 16) 1).writeU64
        (argsBuf + 24) 200).mem (argsBuf + 8) = 1
      rw [LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by decide) (by decide),
        LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by decide) (by decide)]
      change (((sL.writeU64 argsBuf (AccountView.keyPtr p6)).writeU64
        (argsBuf + 8) 1).writeU8 (argsBuf + 9) 1).readU8 (argsBuf + 8) = 1
      rw [readU8_writeU8_ne _ _ _ _ (by decide)]
      simp only [SvmState.readU8, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
        show (argsBuf + 8 == argsBuf + 8 + 4 + 2 + 1) = false from by decide,
        show (argsBuf + 8 == argsBuf + 8 + 4 + 2) = false from by decide,
        show (argsBuf + 8 == argsBuf + 8 + 4 + 1) = false from by decide,
        show (argsBuf + 8 == argsBuf + 8 + 4) = false from by decide,
        show (argsBuf + 8 == argsBuf + 8 + 2 + 1) = false from by decide,
        show (argsBuf + 8 == argsBuf + 8 + 2) = false from by decide,
        show (argsBuf + 8 == argsBuf + 8 + 1) = false from by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [sTrade, TradeArgs.allowWideCloseOff]
      change (((((sL.writeU64 argsBuf (AccountView.keyPtr p6)).writeU64
        (argsBuf + 8) 1).writeU8 (argsBuf + 9) 1).writeU64 (argsBuf + 16) 1).writeU64
        (argsBuf + 24) 200).mem (argsBuf + 9) = 1
      rw [LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by decide) (by decide),
        LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by decide) (by decide)]
      exact readU8_writeU8_same _ _ _
    · simp only [sTrade, TradeArgs.qtyOff]
      rw [hU64 (by decide) (by decide) (by decide)]
      exact SvmState.readU64_writeU64_same _ _ _
    · simp only [sTrade, TradeArgs.execPriceOff]
      exact SvmState.readU64_writeU64_same _ _ _
  have hPreK : sTrade.readU64 (STACK_MEM_HI - 536 + 24) = 1 := by
    simp only [sTrade]
    rw [hU64 (by decide) (by decide) (by decide), hU64 (by decide) (by decide) (by decide),
      twm_readU64_writeU8 (by decide) (by decide),
      hU64 (by decide) (by decide) (by decide), hU64 (by decide) (by decide) (by decide)]
    exact hLC24
  exact ⟨hStaged, hSpT, hPreK⟩

def TwmMetaEq (s1 s2 : SvmState) : Prop :=
  s1.stackSp = s2.stackSp ∧ s1.cpiHandler = s2.cpiHandler ∧
  s1.cpiBaselineMem = s2.cpiBaselineMem ∧ s1.linkedCalleeProgs = s2.linkedCalleeProgs ∧
  s1.txDataAllocated = s2.txDataAllocated ∧
  s1.callerSlotPrivileges = s2.callerSlotPrivileges ∧
  s1.callerSlotOrigDataLens = s2.callerSlotOrigDataLens ∧
  s1.callerProgramId = s2.callerProgramId ∧ s1.slot = s2.slot

theorem TwmMetaEq.trans {a b c : SvmState} (h1 : TwmMetaEq a b) (h2 : TwmMetaEq b c) :
    TwmMetaEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
   h1.2.2.2.2.1.trans h2.2.2.2.2.1, h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2.2⟩

theorem TwmMetaEq.writeU64 (s : SvmState) (p v : UInt64) : TwmMetaEq (s.writeU64 p v) s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem TwmMetaEq.writeU8 (s : SvmState) (p : UInt64) (v : UInt8) : TwmMetaEq (s.writeU8 p v) s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem readU64_with_stackSp (s : SvmState) (sp p : UInt64) :
    ({ s with stackSp := sp }).readU64 p = s.readU64 p := rfl

theorem stackSp_writeU64 (s : SvmState) (p v : UInt64) : (s.writeU64 p v).stackSp = s.stackSp := rfl

theorem storeU64_ok (p o v : UInt64) (s : SvmState) :
    storeU64 p o v s = .ok () (s.writeU64 (p + o) v) := rfl

theorem storeU64_zero_ok (p v : UInt64) (s : SvmState) :
    storeU64 p 0 v s = .ok () (s.writeU64 p v) := by
  unfold storeU64 rawStoreU64
  rw [u64_add_0]

theorem storeU8_ok (p o : UInt64) (v : UInt8) (s : SvmState) :
    storeU8 p o v s = .ok () (s.writeU8 (p + o) v) := rfl

theorem storeU8_zero_ok (p : UInt64) (v : UInt8) (s : SvmState) :
    storeU8 p 0 v s = .ok () (s.writeU8 p v) := by
  unfold storeU8 rawStoreU8
  rw [u64_add_0]

theorem loadU64_ok (p o : UInt64) (s : SvmState) :
    loadU64 p o s = .ok (s.readU64 (p + o)) s := rfl

theorem loadU64_zero_ok (p : UInt64) (s : SvmState) :
    loadU64 p 0 s = .ok (s.readU64 p) s := by
  unfold loadU64 rawLoadU64
  rw [u64_add_0]

theorem loadU8_ok (p o : UInt64) (s : SvmState) :
    loadU8 p o s = .ok (s.readU8 (p + o)) s := rfl

theorem solanaM_bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s s' : SvmState} {a : α} (h : m s = .ok a s') :
    (m.bind f) s = f a s' := by
  unfold SolanaM.bind
  rw [h]

private theorem twm_tail_core_step {sC : SvmState} {d0 d1 d3 d5 d6 pidPtr ixPtr trailCur p6 : Ptr}
    (hD6 : AccountView.dataPtr p6 = d6)
    (hSpC : sC.stackSp = STACK_MEM_HI - 688)
    (hValHdr : validateMatcherHeader d5 1 sC = .ok () sC)
    (hArr0C : sC.readU64 (STACK_MEM_HI - 64) = p6)
    (hIxRead : ∀ sL : SvmState, MemStackOr sC sL (fun _ => False) →
      sL.readU8 (ixPtr + 2) = 1 ∧ sL.readU8 (ixPtr + (2 + 1)) = 1 ∧
      sL.readU64 (ixPtr + (2 + 2)) = 1 ∧ sL.readU64 (ixPtr + (2 + 10)) = 200)
    (hLegRead : ∀ sL : SvmState, MemStackOr sC sL (fun _ => False) →
      validateMatcherLeg (d5 + 16) 1 200
        (if ((1 : UInt8) != 1 && (1 : UInt8) != 0) || ((1 : UInt8) == 1 && (1 : UInt8) == 0) then 1 else 0)
        sL = .ok (200, 1) sL) :
    ∃ sTrade,
      Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher.twmTail
        d0 d1 d3 d5 1 pidPtr ixPtr trailCur 0 (STACK_MEM_HI - 536) (STACK_MEM_HI - 64) 1 sC =
        ((tradeCore d0 d6 d1 d3 (STACK_MEM_HI - 768)).bind
          fun _ => settleMatcherOffersLoop d0 d1 d3 (STACK_MEM_HI - 536) (0 + 1)) sTrade ∧
      Percolator.Verify.PromiseCoreKernelFwd.Staged sC sTrade (STACK_MEM_HI - 768)
        (AccountView.keyPtr p6) 1 200 ∧
      sTrade.stackSp = STACK_MEM_HI - 768 ∧
      sTrade.readU64 (STACK_MEM_HI - 536 + 24) = 1 := by
  let mktArr : UInt64 := STACK_MEM_HI - 64
  let ctxBuf : UInt64 := STACK_MEM_HI - 536
  let freshCtx : UInt64 := STACK_MEM_HI - 728
  let argsBuf : UInt64 := STACK_MEM_HI - 768
  let sF := (((((({ sC with stackSp := freshCtx }.writeU64 freshCtx pidPtr).writeU64
    (freshCtx + 8) mktArr).writeU64 (freshCtx + 16) 1).writeU64
    (freshCtx + 24) trailCur).writeU64 (freshCtx + 32) 0))
  let sL := (((((({ sF with stackSp := argsBuf }.writeU64 (argsBuf + 32) freshCtx).writeU64
    ctxBuf ixPtr).writeU64 (ctxBuf + 8) mktArr).writeU64
    (ctxBuf + 16) d5).writeU64 (ctxBuf + 24) 1).writeU64 (ctxBuf + 32) argsBuf)
  let sTrade := (((((sL.writeU64 argsBuf (AccountView.keyPtr p6)).writeU64
    (argsBuf + 8) 1).writeU8 (argsBuf + 9) 1).writeU64 (argsBuf + 16) 1).writeU64 (argsBuf + 24) 200)
  have hU64 {u : SvmState} {p q v : UInt64} (h : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat)
      (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64) :
      (u.writeU64 q v).readU64 p = u.readU64 p :=
    readU64_writeU64_disjoint_span u q p v hq hp (Or.elim h Or.inr Or.inl)
  have hMsoL : MemStackOr sC sL (fun _ => False) := by
    dsimp only [sL, sF]
    iterate 6 refine Percolator.Verify.PromiseCoreKernelFwd.so64 ?_ _ _ (by decide)
    refine Percolator.Verify.PromiseCoreKernelFwd.soSp ?_ _
    iterate 5 refine Percolator.Verify.PromiseCoreKernelFwd.so64 ?_ _ _ (by decide)
    exact Percolator.Verify.PromiseCoreKernelFwd.soSp (MemStackOr.refl _ _) _
  have hLC0 : sL.readU64 ctxBuf = ixPtr := by
    dsimp only [sL]
    iterate 4 rw [hU64 (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  have hLC8 : sL.readU64 (ctxBuf + 8) = mktArr := by
    dsimp only [sL]
    iterate 3 rw [hU64 (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  have hLC16 : sL.readU64 (ctxBuf + 16) = d5 := by
    dsimp only [sL]
    iterate 2 rw [hU64 (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  have hLC24 : sL.readU64 (ctxBuf + 24) = 1 := by
    dsimp only [sL]
    rw [hU64 (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  have hLC32 : sL.readU64 (ctxBuf + 32) = argsBuf := by
    dsimp only [sL]
    exact SvmState.readU64_writeU64_same _ _ _
  have hLArr0 : sL.readU64 mktArr = p6 := by
    have hEqC : sL.readU64 mktArr = sC.readU64 mktArr := by
      dsimp only [sL]
      iterate 6 rw [hU64 (by decide) (by decide) (by decide)]
      rw [readU64_with_stackSp sF argsBuf mktArr]
      dsimp only [sF]
      iterate 5 rw [hU64 (by decide) (by decide) (by decide)]
      exact readU64_with_stackSp sC freshCtx mktArr
    exact hEqC.trans hArr0C
  obtain ⟨hMode1, hLong1, hMaxQ, hLimP⟩ := hIxRead sL hMsoL
  have hValLeg := hLegRead sL hMsoL
  have hA1 : stackAlloc 40 sC = .ok freshCtx { sC with stackSp := freshCtx } :=
    Percolator.Verify.PromiseCoreKernelFwd.allocAt freshCtx 40 40 sC (by decide) (by
      rw [hSpC]
      decide)
  have hSpF : sF.stackSp = freshCtx := by
    dsimp only [sF]
    iterate 5 rw [stackSp_writeU64]
  have hA2 : stackAlloc 40 sF = .ok argsBuf { sF with stackSp := argsBuf } :=
    Percolator.Verify.PromiseCoreKernelFwd.allocAt argsBuf 40 40 sF (by decide) (by
      rw [hSpF]
      decide)
  have hTailEq : Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher.twmTail
      d0 d1 d3 d5 1 pidPtr ixPtr trailCur 0 ctxBuf mktArr 1 sC =
      settleMatcherOffersLoop d0 d1 d3 ctxBuf 0 sL := by
    rw [twmTail_eq_bind, solanaM_bind_ok hValHdr, solanaM_bind_ok hA1,
      solanaM_bind_ok (storeU64_zero_ok ..), solanaM_bind_ok (storeU64_ok ..),
      solanaM_bind_ok (storeU64_ok ..), solanaM_bind_ok (storeU64_ok ..),
      solanaM_bind_ok (storeU64_ok ..), solanaM_bind_ok hA2,
      solanaM_bind_ok (storeU64_ok ..), solanaM_bind_ok (storeU64_zero_ok ..),
      solanaM_bind_ok (storeU64_ok ..), solanaM_bind_ok (storeU64_ok ..),
      solanaM_bind_ok (storeU64_ok ..), solanaM_bind_ok (storeU64_ok ..)]
  have hSettleEq : settleMatcherOffersLoop d0 d1 d3 ctxBuf 0 sL =
      ((tradeCore d0 d6 d1 d3 argsBuf).bind
        fun _ => settleMatcherOffersLoop d0 d1 d3 ctxBuf (0 + 1)) sTrade := by
    rw [settleMatcherOffersLoop]
    simp only [show (0 : UInt64) < MAX_LEGS from by decide, ↓reduceDIte, Bind.bind]
    rw [solanaM_bind_ok (loadU64_ok ctxBuf 24 sL), hLC24]
    rw [ite_eq_left (by decide : (0 : UInt64) < 1)]
    rw [solanaM_bind_ok (loadU64_zero_ok ctxBuf sL), hLC0,
      solanaM_bind_ok (loadU64_ok ctxBuf 8 sL), hLC8,
      solanaM_bind_ok (loadU64_ok ctxBuf 16 sL), hLC16,
      solanaM_bind_ok (loadU64_ok ctxBuf 32 sL), hLC32]
    rw [show (0 : UInt64) * 8 = 0 from rfl, solanaM_bind_ok (loadU64_zero_ok mktArr sL), hLArr0]
    rw [show (2 : UInt64) + 0 * 18 = 2 from rfl,
      solanaM_bind_ok (loadU8_ok ixPtr 2 sL), hMode1,
      solanaM_bind_ok (loadU8_ok ixPtr (2 + 1) sL), hLong1,
      solanaM_bind_ok (loadU64_ok ixPtr (2 + 2) sL), hMaxQ,
      solanaM_bind_ok (loadU64_ok ixPtr (2 + 10) sL), hLimP]
    rw [show (0 : UInt64) * 16 = 0 from rfl, u64_add_0,
      solanaM_bind_ok hValLeg]
    dsimp only
    rw [ite_eq_left (by decide : ((1 : UInt8) != 0) = true),
      ite_eq_left (by decide : ((1 : UInt8) != 0) = true),
      ite_eq_left (by decide : ((200 : UInt64) != 0) = true),
      show (1 : UInt8).toUInt64 = 1 from rfl,
      solanaM_bind_ok (storeU64_zero_ok ..),
      solanaM_bind_ok (storeU64_ok ..),
      solanaM_bind_ok (storeU8_ok ..),
      solanaM_bind_ok (storeU64_ok ..),
      solanaM_bind_ok (storeU64_ok ..),
      ite_eq_right (by decide : ¬ (((1 : UInt8) == 4) = true)),
      hD6]
  obtain ⟨hStaged, hSpT, hPreK⟩ := twm_tail_staged (sC := sC) (sF := sF) (sL := sL) rfl rfl hMsoL hLC24
  exact ⟨sTrade, hTailEq.trans hSettleEq, hStaged, hSpT, hPreK⟩

private theorem twm_tail_stage {sP sC : SvmState}
    (hSpC : sC.stackSp = STACK_MEM_HI - 688)
    (hRet : ∀ a : Ptr, (twmSetup.slots.dataPtr 5).toNat ≤ a.toNat →
      a.toNat < (twmSetup.slots.dataPtr 5).toNat + 32 →
      sC.mem a = byteArrayRead twmRetBytes (a.toNat - (twmSetup.slots.dataPtr 5).toNat))
    (hOut : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat →
      ¬ ((twmSetup.slots.dataPtr 5).toNat ≤ a.toNat ∧ a.toNat < (twmSetup.slots.dataPtr 5).toNat + 32) →
      sC.mem a = twmSetup.slots.sPre.mem a)
    (hStk : ∀ a : Ptr, (STACK_MEM_HI - 576).toNat ≤ a.toNat → a.toNat < STACK_MEM_HI.toNat →
      sC.mem a = sP.mem a)
    (hArr0 : sP.readU64 (STACK_MEM_HI - 64) = twmSetup.slots.slotPtr 6) :
    ∃ sTrade,
      Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher.twmTail
        (twmSetup.slots.dataPtr 0) (twmSetup.slots.dataPtr 1) (twmSetup.slots.dataPtr 3)
        (twmSetup.slots.dataPtr 5) 1 twmSetup.slots.progIdPtr (TxBuilderAuto.ixSlice twmSetup.slots).ptr
        (accPtr ACC_MEM_LO twmSetup.slots.specs 7) 0 (STACK_MEM_HI - 536) (STACK_MEM_HI - 64) 1 sC =
        ((tradeCore (twmSetup.slots.dataPtr 0) (twmSetup.slots.dataPtr 6)
            (twmSetup.slots.dataPtr 1) (twmSetup.slots.dataPtr 3) (STACK_MEM_HI - 768)).bind
          fun _ => settleMatcherOffersLoop (twmSetup.slots.dataPtr 0) (twmSetup.slots.dataPtr 1)
            (twmSetup.slots.dataPtr 3) (STACK_MEM_HI - 536) (0 + 1)) sTrade ∧
      Percolator.Verify.PromiseCoreKernelFwd.Staged sC sTrade (STACK_MEM_HI - 768)
        (AccountView.keyPtr (twmSetup.slots.slotPtr 6)) 1 200 ∧
      sTrade.stackSp = STACK_MEM_HI - 768 ∧
      sTrade.readU64 (STACK_MEM_HI - 536 + 24) = 1 := by
  let S := twmSetup
  let d5 := S.slots.dataPtr 5
  have hTop : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hInfo5 := S.slots.slot_info (i := ⟨5, by decide⟩) (twm_all_nonDup ⟨5, by decide⟩)
  have hp5Lo : ACC_MEM_LO.toNat ≤ (S.slots.slotPtr 5).toNat := hInfo5.1
  have hp5Bound : (S.slots.slotPtr 5).toNat + 88 + (S.slots.acct ⟨5, by decide⟩).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo5.2.1
  have hSz5 := twm_acct_size5
  have h88 : (S.slots.slotPtr 5 + 88).toNat = (S.slots.slotPtr 5).toNat + 88 :=
    u64_add_toNat_noWrap (by
      have : (88 : UInt64).toNat = 88 := rfl
      omega)
  have hd5Lo : ACC_MEM_LO.toNat ≤ d5.toNat := by
    change ACC_MEM_LO.toNat ≤ (S.slots.slotPtr 5 + 88).toNat
    omega
  have hd5Hi : d5.toNat + 32 < 2 ^ 64 := by
    change (S.slots.slotPtr 5 + 88).toNat + 32 < 2 ^ 64
    omega
  have hRetByte (k : Nat) (hk : k < 32) : sC.mem (d5 + UInt64.ofNat k) = byteArrayRead twmRetBytes k := by
    have hAdd : (d5 + UInt64.ofNat k).toNat = d5.toNat + k :=
      u64_add_ofNat_toNat_noWrap (by omega)
    have hEq := hRet (d5 + UInt64.ofNat k) (by
      change d5.toNat ≤ (d5 + UInt64.ofNat k).toNat
      omega) (by
      change (d5 + UInt64.ofNat k).toNat < d5.toNat + 32
      omega)
    change sC.mem (d5 + UInt64.ofNat k) = byteArrayRead twmRetBytes ((d5 + UInt64.ofNat k).toNat - d5.toNat) at hEq
    rw [hAdd, Nat.add_sub_cancel_left] at hEq
    exact hEq
  have hRetU32 (off : Nat) (hoff : off + 4 ≤ 32) :
      sC.readU32 (d5 + UInt64.ofNat off) = byteArrayReadU32 twmRetBytes off := by
    unfold SvmState.readU32 byteArrayReadU32
    have hB (j : Nat) (hj : j < 4) : sC.mem (d5 + UInt64.ofNat off + UInt64.ofNat j) =
        byteArrayRead twmRetBytes (off + j) := by
      have hP : d5 + UInt64.ofNat off + UInt64.ofNat j = d5 + UInt64.ofNat (off + j) := by
        rw [UInt64.add_assoc, ← UInt64.ofNat_add]
      rw [hP]
      exact hRetByte (off + j) (by omega)
    have h0 : sC.mem (d5 + UInt64.ofNat off) = byteArrayRead twmRetBytes off := by
      have := hB 0 (by decide)
      rwa [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, Nat.add_zero] at this
    have h1 : sC.mem (d5 + UInt64.ofNat off + 1) = byteArrayRead twmRetBytes (off + 1) := hB 1 (by decide)
    have h2 : sC.mem (d5 + UInt64.ofNat off + 2) = byteArrayRead twmRetBytes (off + 2) := hB 2 (by decide)
    have h3 : sC.mem (d5 + UInt64.ofNat off + 3) = byteArrayRead twmRetBytes (off + 3) := hB 3 (by decide)
    simp only [h0, h1, h2, h3]
  have hRetU64 (off : Nat) (hoff : off + 8 ≤ 32) :
      sC.readU64 (d5 + UInt64.ofNat off) = byteArrayReadU64 twmRetBytes off := by
    unfold SvmState.readU64 byteArrayReadU64
    have hLo := hRetU32 off (by omega)
    have hHi : sC.readU32 (d5 + UInt64.ofNat off + 4) = byteArrayReadU32 twmRetBytes (off + 4) := by
      have hP : d5 + UInt64.ofNat off + 4 = d5 + UInt64.ofNat (off + 4) := by
        rw [UInt64.add_assoc, show (4 : UInt64) = UInt64.ofNat 4 from rfl, ← UInt64.ofNat_add]
      rw [hP]
      exact hRetU32 (off + 4) (by omega)
    rw [hLo, hHi]
  have hValHdr : validateMatcherHeader d5 1 sC = .ok () sC := by
    unfold validateMatcherHeader MatcherRetHeader.get_magic MatcherRetHeader.get_status
      MatcherRetHeader.get_seq
    simp only [Bind.bind, SolanaM.bind, loadU32, loadU64, rawLoadU32, rawLoadU64, u64_add_0]
    have hM := hRetU32 0 (by decide)
    have hS : sC.readU32 (d5 + MatcherRetHeader.statusOff) = byteArrayReadU32 twmRetBytes 4 :=
      hRetU32 4 (by decide)
    have hQ : sC.readU64 (d5 + MatcherRetHeader.seqOff) = byteArrayReadU64 twmRetBytes 8 :=
      hRetU64 8 (by decide)
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at hM
    rw [hM, hS, hQ]
    exact require_succeeds _ _ sC (by decide +kernel)
  have hArr0C : sC.readU64 (STACK_MEM_HI - 64) = S.slots.slotPtr 6 := by
    have hEqP : sC.readU64 (STACK_MEM_HI - 64) = sP.readU64 (STACK_MEM_HI - 64) :=
      readU64_eq_of_memEqRange (by decide) fun x hx => hStk x (by
        have := hx.1
        have : (STACK_MEM_HI - 576).toNat ≤ (STACK_MEM_HI - 64).toNat := by decide
        omega) (by
        have := hx.2
        have : (8 : UInt64).toNat = 8 := rfl
        have : (STACK_MEM_HI - 64).toNat + 8 ≤ STACK_MEM_HI.toNat := by decide
        omega)
    exact hEqP.trans hArr0
  have hIxAgree (a : Ptr) (ha : (TxBuilderAuto.ixSlice S.slots).ptr.toNat ≤ a.toNat)
      (haHi : a.toNat < (TxBuilderAuto.ixSlice S.slots).ptr.toNat + 20) :
      sC.mem a = S.slots.sPre.mem a := by
    have hIxLo : d5.toNat + 32 ≤ (TxBuilderAuto.ixSlice S.slots).ptr.toNat := by
      have hv := S.slots.validInput
      have hNw := hv.noWrap
      have hOff5 : accOffsetNat twmSetup.slots.specs 5 + 88 + 32 ≤ totalAccsBytes twmSetup.slots.specs := by
        decide +kernel
      have hP5At := hv.accPtr_toNat (k := 5) (twm_specs_len ▸ (by decide : 5 ≤ 7))
      have hAfterAt := CpiCallerFrame.afterAccsPtr_toNat hv
      have hP5 : (S.slots.slotPtr 5).toNat + 88 + 32 ≤
          (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat := by
        change (accPtr ACC_MEM_LO S.slots.specs 5).toNat + 88 + 32 ≤ _
        omega
      have h8 : (afterAccsPtr ACC_MEM_LO S.slots.specs + 8).toNat =
          (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + 8 :=
        u64_add_toNat_noWrap (by
          have : (8 : UInt64).toNat = 8 := rfl
          omega)
      change (S.slots.slotPtr 5 + 88).toNat + 32 ≤
        (afterAccsPtr ACC_MEM_LO S.slots.specs + 8).toNat
      omega
    exact hOut a (by omega) (by
      change ¬ (d5.toNat ≤ a.toNat ∧ a.toNat < d5.toNat + 32)
      omega)
  have hIxRead (sL : SvmState) (hMsoL : MemStackOr sC sL (fun _ => False)) :
      sL.readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + 2) = 1 ∧
      sL.readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + (2 + 1)) = 1 ∧
      sL.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + (2 + 2)) = 1 ∧
      sL.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + (2 + 10)) = 200 := by
    have hNw := S.slots.validInput.noWrap
    have hAt := CpiCallerFrame.afterAccsPtr_toNat S.slots.validInput
    have h8N : (8 : UInt64).toNat = 8 := rfl
    have h20N : (UInt64.ofNat twmIx.size).toNat = 20 := by
      rw [twmIx_size]
      rfl
    have h8 : (afterAccsPtr ACC_MEM_LO S.slots.specs + 8).toNat =
        (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + 8 :=
      u64_add_toNat_noWrap (by omega)
    have hPtrEq : (TxBuilderAuto.ixSlice S.slots).ptr.toNat =
        (afterAccsPtr ACC_MEM_LO S.slots.specs + 8).toNat := rfl
    have hIxL (off : UInt64) (hoff : off.toNat < 20) :
        sL.readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + off) = byteArrayRead twmIx off.toNat := by
      have hP := u64_add_toNat_noWrap (a := (TxBuilderAuto.ixSlice S.slots).ptr) (b := off) (by omega)
      have hLo : STACK_MEM_HI.toNat ≤ ((TxBuilderAuto.ixSlice S.slots).ptr + off).toNat := by omega
      have h1 := hMsoL _ fun h => h.elim (fun lt => absurd lt (Nat.not_lt.mpr hLo)) id
      have h2 := hIxAgree ((TxBuilderAuto.ixSlice S.slots).ptr + off) (by omega) (by omega)
      exact (h1.trans h2).trans (S.ixByte off (twmIx_size ▸ hoff))
    have hIxU64 (off : UInt64) (hoff : off.toNat + 8 ≤ 20) :
        sL.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + off) = byteArrayReadU64 twmIx off.toNat := by
      have hP := u64_add_toNat_noWrap (a := (TxBuilderAuto.ixSlice S.slots).ptr) (b := off) (by omega)
      have hEqC : sL.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + off) =
          S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + off) :=
        readU64_eq_of_memEqRange (by omega) fun x hx => by
          have hX1 := hx.1
          have hX2 := hx.2
          have h1 := hMsoL x fun h => h.elim (fun lt => absurd lt (by omega)) id
          exact h1.trans (hIxAgree x (by omega) (by omega))
      exact hEqC.trans (S.ixWord off (twmIx_size ▸ hoff))
    exact ⟨(hIxL 2 (by decide)).trans (by decide +kernel),
      (hIxL (2 + 1) (by decide)).trans (by decide +kernel),
      (hIxU64 (2 + 2) (by decide)).trans (by decide +kernel),
      (hIxU64 (2 + 10) (by decide)).trans (by decide +kernel)⟩
  have hLegRead (sL : SvmState) (hMsoL : MemStackOr sC sL (fun _ => False)) :
      validateMatcherLeg (d5 + 16) 1 200
        (if ((1 : UInt8) != 1 && (1 : UInt8) != 0) || ((1 : UInt8) == 1 && (1 : UInt8) == 0) then 1 else 0)
        sL = .ok (200, 1) sL := by
    unfold validateMatcherLeg
    simp only [Bind.bind, SolanaM.bind, loadU64, rawLoadU64, u64_add_0]
    have hE1 : sL.readU64 (d5 + 16) = 200 := by
      have h16N : (16 : UInt64).toNat = 16 := rfl
      have h8N : (8 : UInt64).toNat = 8 := rfl
      have hP : (d5 + 16).toNat = d5.toNat + 16 := u64_add_toNat_noWrap (by omega)
      have h1 : sL.readU64 (d5 + 16) = sC.readU64 (d5 + 16) :=
        readU64_eq_of_memEqRange (by omega) fun x hx =>
          hMsoL x fun h => h.elim (fun lt => absurd lt (by
            have := hx.1
            omega)) id
      have hC := hRetU64 16 (by decide)
      change sC.readU64 (d5 + 16) = byteArrayReadU64 twmRetBytes 16 at hC
      exact (h1.trans hC).trans (by decide +kernel)
    have hE2 : sL.readU64 (d5 + 16 + 8) = 1 := by
      have hA : d5 + 16 + 8 = d5 + 24 := by
        rw [UInt64.add_assoc]
        rfl
      rw [hA]
      have h24N : (24 : UInt64).toNat = 24 := rfl
      have h8N : (8 : UInt64).toNat = 8 := rfl
      have hP : (d5 + 24).toNat = d5.toNat + 24 := u64_add_toNat_noWrap (by omega)
      have h1 : sL.readU64 (d5 + 24) = sC.readU64 (d5 + 24) :=
        readU64_eq_of_memEqRange (by omega) fun x hx =>
          hMsoL x fun h => h.elim (fun lt => absurd lt (by
            have := hx.1
            omega)) id
      have hC := hRetU64 24 (by decide)
      change sC.readU64 (d5 + 24) = byteArrayReadU64 twmRetBytes 24 at hC
      exact (h1.trans hC).trans (by decide +kernel)
    rw [hE1, hE2]
    simp only [SolanaM.bind,
      require_succeeds _ _ sL (by decide : (decide ((200 : UInt64) > 0) &&
        decide ((200 : UInt64) ≤ MAX_PRICE) && decide ((1 : UInt64) > 0) && decide ((1 : UInt64) ≤ 1)) = true),
      ite_eq_left (by decide : ((200 : UInt64) != 0) = true),
      ite_eq_right (by decide : ¬ (((if ((1 : UInt8) != 1 && (1 : UInt8) != 0) ||
        ((1 : UInt8) == 1 && (1 : UInt8) == 0) then (1 : UInt8) else 0) != 0) = true)),
      require_succeeds _ _ sL (by decide : decide ((200 : UInt64) ≥ 200) = true),
      pure, SolanaM.pure]
  exact twm_tail_core_step rfl hSpC hValHdr hArr0C hIxRead hLegRead

theorem twm_tail_step {sP sC : SvmState}
    (hSpC : sC.stackSp = STACK_MEM_HI - 688)
    (hSlotC : sC.slot = 1)
    (hRet : ∀ a : Ptr, (twmSetup.slots.dataPtr 5).toNat ≤ a.toNat →
      a.toNat < (twmSetup.slots.dataPtr 5).toNat + 32 →
      sC.mem a = byteArrayRead twmRetBytes (a.toNat - (twmSetup.slots.dataPtr 5).toNat))
    (hOut : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat →
      ¬ ((twmSetup.slots.dataPtr 5).toNat ≤ a.toNat ∧ a.toNat < (twmSetup.slots.dataPtr 5).toNat + 32) →
      sC.mem a = twmSetup.slots.sPre.mem a)
    (hStk : ∀ a : Ptr, (STACK_MEM_HI - 576).toNat ≤ a.toNat → a.toNat < STACK_MEM_HI.toNat →
      sC.mem a = sP.mem a)
    (hArr0 : sP.readU64 (STACK_MEM_HI - 64) = twmSetup.slots.slotPtr 6) :
    ∃ t,
      Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher.twmTail
        (twmSetup.slots.dataPtr 0) (twmSetup.slots.dataPtr 1) (twmSetup.slots.dataPtr 3)
        (twmSetup.slots.dataPtr 5) 1 twmSetup.slots.progIdPtr (TxBuilderAuto.ixSlice twmSetup.slots).ptr
        (accPtr ACC_MEM_LO twmSetup.slots.specs 7) 0 (STACK_MEM_HI - 536) (STACK_MEM_HI - 64) 1 sC = .ok () t ∧
      (Market.read t (twmSetup.slots.dataPtr 6)).oiLong = 1 ∧
      (Market.read t (twmSetup.slots.dataPtr 6)).activeLegs = 2 := by
  let S := twmSetup
  let d0 := S.slots.dataPtr 0
  let d1 := S.slots.dataPtr 1
  let d3 := S.slots.dataPtr 3
  let d5 := S.slots.dataPtr 5
  let d6 := S.slots.dataPtr 6
  let ctxBuf : UInt64 := STACK_MEM_HI - 536
  let argsBuf : UInt64 := STACK_MEM_HI - 768
  have hTop : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hInfo5 := S.slots.slot_info (i := ⟨5, by decide⟩) (twm_all_nonDup ⟨5, by decide⟩)
  have hp5Bound : (S.slots.slotPtr 5).toNat + 88 + (S.slots.acct ⟨5, by decide⟩).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo5.2.1
  have h88 : (S.slots.slotPtr 5 + 88).toNat = (S.slots.slotPtr 5).toNat + 88 :=
    u64_add_toNat_noWrap (by
      have : (88 : UInt64).toNat = 88 := rfl
      omega)
  have hSlotDisj (i : Fin 7) (hi : i.val ≠ 5) {w : UInt64} (hw : w.toNat ≤ (S.slots.acct i).data.size) :
      ∀ a : Ptr, inSpan (S.slots.dataPtr i.val) w a → sC.mem a = S.slots.sPre.mem a := by
    intro a ha
    have hD := S.slots.lift_disj_data (i := i) (j := ⟨5, by decide⟩) (szI := w) (szJ := 32)
      (Fin.ne_of_val_ne hi) (twm_all_nonDup i) (twm_all_nonDup ⟨5, by decide⟩) hw (by decide +kernel)
    have hV := (S.facts i.val i.isLt).spanValid (w := w) hw
    exact hOut a (Nat.le_trans hV.1 ha.1) fun h5 => not_inSpan_of_spansDisjoint hD h5 ha
  obtain ⟨sTrade, hStageEq, hStaged, hSpT, hPreK⟩ := twm_tail_stage hSpC hRet hOut hStk hArr0
  rw [hStageEq]
  have dj (i j : Fin 7) (ne : i ≠ j) (wi wj : UInt64)
      (hi : wi.toNat ≤ (S.slots.acct i).data.size) (hj : wj.toNat ≤ (S.slots.acct j).data.size) :
      spansDisjoint (S.slots.dataPtr i.val) wi (S.slots.dataPtr j.val) wj :=
    S.slots.lift_disj_data ne (twm_all_nonDup i) (twm_all_nonDup j) hi hj
  have pf (k : Fin 7) (n0 : ⟨0, by decide⟩ ≠ k) (n6 : ⟨6, by decide⟩ ≠ k)
      (hk : PflOff.size.toNat ≤ (S.slots.acct k).data.size) :
      PFrame d0 d6 (S.slots.dataPtr k.val) :=
    ⟨(S.facts 0 (by decide)).spanValid (w := Dex.size) (by decide +kernel),
     (S.facts 6 (by decide)).spanValid (w := Market.size) (by decide +kernel),
     (S.facts k.val k.isLt).spanValid (w := PflOff.size) hk,
     dj ⟨0, by decide⟩ ⟨6, by decide⟩ (by decide) _ _ (by decide +kernel) (by decide +kernel),
     dj ⟨0, by decide⟩ k n0 _ _ (by decide +kernel) hk,
     dj ⟨6, by decide⟩ k n6 _ _ (by decide +kernel) hk⟩
  have q : Percolator.Verify.PromiseCoreKernelFwd.QFrame d0 d6 d1 d3 :=
    ⟨pf ⟨1, by decide⟩ (by decide) (by decide) (by decide +kernel),
     pf ⟨3, by decide⟩ (by decide) (by decide) (by decide +kernel),
     dj ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) _ _ (by decide +kernel) (by decide +kernel)⟩
  let wD := Dex.readBytes Percolator.Verify.PromiseCoreKernelFwd.wDex.data
  let wM := Percolator.Verify.PromiseCoreKernelFwd.wM
  let wHL := Percolator.Verify.PromiseCoreKernelFwd.wH (Percolator.Verify.PromiseCoreKernelFwd.wPfl 12 13 1 2)
  let wHS := Percolator.Verify.PromiseCoreKernelFwd.wH twmLpPfl
  let wLL := Percolator.Verify.PromiseCoreKernelFwd.wL (Percolator.Verify.PromiseCoreKernelFwd.wPfl 12 13 1 2) 0
  let wLS := Percolator.Verify.PromiseCoreKernelFwd.wL twmLpPfl 0
  have hAcct0 : (S.slots.acct ⟨0, by decide⟩).data = Percolator.Verify.PromiseCoreKernelFwd.wDex.data := rfl
  have hAcct6 : (S.slots.acct ⟨6, by decide⟩).data = Percolator.Verify.PromiseCoreKernelFwd.wMkt.data := rfl
  have hAcct1 : (S.slots.acct ⟨1, by decide⟩).data =
      (Percolator.Verify.PromiseCoreKernelFwd.wPfl 12 13 1 2).data := rfl
  have hAcct3 : (S.slots.acct ⟨3, by decide⟩).data = twmLpPfl.data := rfl
  have hRdD : Dex.read sC d0 = wD := by
    have hEq : Dex.read sC d0 = Dex.read S.slots.sPre d0 :=
      Dex.read_eq_of_mem_agree q.l.vd fun a ha =>
        (hSlotDisj ⟨0, by decide⟩ (by decide) (w := Dex.size) (by decide +kernel) a ha).symm
    have hPre : Dex.read S.slots.sPre d0 = Dex.readBytes (S.slots.acct ⟨0, by decide⟩).data :=
      (S.facts 0 (by decide)).readStruct (svm_codec Dex) (by decide +kernel)
    exact hEq.trans (hPre.trans (congrArg Dex.readBytes hAcct0))
  have hRdM : Market.read sC d6 = wM := by
    have hEq : Market.read sC d6 = Market.read S.slots.sPre d6 :=
      Market.read_eq_of_mem_agree q.l.vm fun a ha =>
        (hSlotDisj ⟨6, by decide⟩ (by decide) (w := Market.size) (by decide +kernel) a ha).symm
    have hPre : Market.read S.slots.sPre d6 = Market.readBytes (S.slots.acct ⟨6, by decide⟩).data :=
      (S.facts 6 (by decide)).readStruct (svm_codec Market) (by decide +kernel)
    exact hEq.trans (hPre.trans (congrArg Market.readBytes hAcct6))
  have hSpanH1 : SpanValid d1 PortfolioHeader.size :=
    ⟨q.l.vp.1, by
      have := q.l.vp.2
      have : PortfolioHeader.size.toNat ≤ PflOff.size.toNat := by decide
      omega⟩
  have hSpanH3 : SpanValid d3 PortfolioHeader.size :=
    ⟨q.s.vp.1, by
      have := q.s.vp.2
      have : PortfolioHeader.size.toNat ≤ PflOff.size.toNat := by decide
      omega⟩
  have hRdHL : PortfolioHeader.read sC d1 = wHL := by
    have hEq : PortfolioHeader.read sC d1 = PortfolioHeader.read S.slots.sPre d1 :=
      PortfolioHeader.read_eq_of_mem_agree hSpanH1 fun a ha =>
        (hSlotDisj ⟨1, by decide⟩ (by decide) (w := PflOff.size) (by decide +kernel) a
          ⟨ha.1, Nat.lt_of_lt_of_le ha.2 (by
            have : PortfolioHeader.size.toNat ≤ PflOff.size.toNat := by decide
            rw [show d1 = S.slots.dataPtr (⟨1, by decide⟩ : Fin 7).val from rfl]
            omega)⟩).symm
    have hPre : PortfolioHeader.read S.slots.sPre d1 =
        PortfolioHeader.readBytes (S.slots.acct ⟨1, by decide⟩).data :=
      (S.facts 1 (by decide)).readStruct (svm_codec PortfolioHeader) (by decide +kernel)
    exact hEq.trans (hPre.trans (congrArg PortfolioHeader.readBytes hAcct1))
  have hRdHS : PortfolioHeader.read sC d3 = wHS := by
    have hEq : PortfolioHeader.read sC d3 = PortfolioHeader.read S.slots.sPre d3 :=
      PortfolioHeader.read_eq_of_mem_agree hSpanH3 fun a ha =>
        (hSlotDisj ⟨3, by decide⟩ (by decide) (w := PflOff.size) (by decide +kernel) a
          ⟨ha.1, Nat.lt_of_lt_of_le ha.2 (by
            have : PortfolioHeader.size.toNat ≤ PflOff.size.toNat := by decide
            rw [show d3 = S.slots.dataPtr (⟨3, by decide⟩ : Fin 7).val from rfl]
            omega)⟩).symm
    have hPre : PortfolioHeader.read S.slots.sPre d3 =
        PortfolioHeader.readBytes (S.slots.acct ⟨3, by decide⟩).data :=
      (S.facts 3 (by decide)).readStruct (svm_codec PortfolioHeader) (by decide +kernel)
    exact hEq.trans (hPre.trans (congrArg PortfolioHeader.readBytes hAcct3))
  have hLgL (j : UInt64) (hj : j.toNat < 8) :
      Leg.read sC (legPtrAt d1 j) = Percolator.Verify.PromiseCoreKernelFwd.wL
        (Percolator.Verify.PromiseCoreKernelFwd.wPfl 12 13 1 2) j.toNat := by
    have hIn : ∀ a, inSpan (legPtrAt d1 j) Leg.size a → inSpan d1 PflOff.size a :=
      fun a ha => Percolator.Verify.PromiseCoreKernelFwd.leg_in_pfl q.l hj ha
    have hEq : Leg.read sC (legPtrAt d1 j) = Leg.read S.slots.sPre (legPtrAt d1 j) :=
      Leg.read_eq_of_mem_agree (q.l.leg hj).vl fun a ha =>
        (hSlotDisj ⟨1, by decide⟩ (by decide) (w := PflOff.size) (by decide +kernel) a (hIn a ha)).symm
    have hPre := legLayout_ptr d1 j ▸ S.readArray ⟨1, by decide⟩ legLayout (svm_codec Leg)
      (by decide +kernel) (by decide) hj
    exact hEq.trans hPre
  have hLgS (j : UInt64) (hj : j.toNat < 8) :
      Leg.read sC (legPtrAt d3 j) = Percolator.Verify.PromiseCoreKernelFwd.wL twmLpPfl j.toNat := by
    have hIn : ∀ a, inSpan (legPtrAt d3 j) Leg.size a → inSpan d3 PflOff.size a :=
      fun a ha => Percolator.Verify.PromiseCoreKernelFwd.leg_in_pfl q.s hj ha
    have hEq : Leg.read sC (legPtrAt d3 j) = Leg.read S.slots.sPre (legPtrAt d3 j) :=
      Leg.read_eq_of_mem_agree (q.s.leg hj).vl fun a ha =>
        (hSlotDisj ⟨3, by decide⟩ (by decide) (w := PflOff.size) (by decide +kernel) a (hIn a ha)).symm
    have hPre := legLayout_ptr d3 j ▸ S.readArray ⟨3, by decide⟩ legLayout (svm_codec Leg)
      (by decide +kernel) (by decide) hj
    exact hEq.trans hPre
  have hKey6 : readPubkey sC (AccountView.keyPtr (S.slots.slotPtr 6)) = wk 11 := by
    have hv := S.slots.validInput
    have hInfo6 := S.slots.slot_info (i := ⟨6, by decide⟩) (twm_all_nonDup ⟨6, by decide⟩)
    have hp6Lo : ACC_MEM_LO.toNat ≤ (S.slots.slotPtr 6).toNat := hInfo6.1
    have hp6B : (S.slots.slotPtr 6).toNat + 88 + (S.slots.acct ⟨6, by decide⟩).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo6.2.1
    have h8N : (8 : UInt64).toNat = 8 := rfl
    have h8 := u64_add_toNat_noWrap (a := S.slots.slotPtr 6) (b := 8) (by omega)
    have hNw : (AccountView.keyPtr (S.slots.slotPtr 6)).toNat + 32 ≤ 2 ^ 64 := by
      change (S.slots.slotPtr 6 + 8).toNat + 32 ≤ 2 ^ 64
      omega
    have hOff56 : accOffsetNat twmSetup.slots.specs 5 + 88 + 32 ≤ accOffsetNat twmSetup.slots.specs 6 := by
      decide +kernel
    have hP5At := hv.accPtr_toNat (k := 5) (twm_specs_len ▸ (by decide : 5 ≤ 7))
    have hP6At := hv.accPtr_toNat (k := 6) (twm_specs_len ▸ (by decide : 6 ≤ 7))
    have hd5Lt6 : d5.toNat + 32 ≤ (S.slots.slotPtr 6).toNat := by
      change (S.slots.slotPtr 5 + 88).toNat + 32 ≤ (accPtr ACC_MEM_LO S.slots.specs 6).toNat
      have hP5Eq : (S.slots.slotPtr 5).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat S.slots.specs 5 := hP5At
      omega
    have hEqPre : readPubkey sC (AccountView.keyPtr (S.slots.slotPtr 6)) =
        readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 6)) :=
      readPubkey_eq_of_memEqRange hNw fun x hx => by
        have h1 : (S.slots.slotPtr 6 + 8).toNat ≤ x.toNat := hx.1
        exact hOut x (by omega) (by
          change ¬ (d5.toNat ≤ x.toNat ∧ x.toNat < d5.toNat + 32)
          omega)
    exact hEqPre.trans (S.facts 6 (by decide)).key
  have hFitL : Percolator.Verify.PromiseCoreKernelFwd.SyncFits wLL wM wHL :=
    Percolator.Verify.PromiseCoreKernelFwd.wFit _ (.inl rfl)
  have hFitS : Percolator.Verify.PromiseCoreKernelFwd.SyncFits wLS wM wHS := by
    refine ⟨by decide +kernel, fun b hb => ?_, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel⟩
    rcases hb with rfl | rfl
    all_goals decide +kernel
  have hOthers : ∀ n : Fin 8, n.val ≠ 0 →
      (Percolator.Verify.PromiseCoreKernelFwd.wL twmLpPfl n.val).active = 0 := by
    rintro ⟨n, hn⟩ hne
    match n with
    | 0 => exact absurd rfl hne
    | 1 => exact (by decide +kernel : (Percolator.Verify.PromiseCoreKernelFwd.wL twmLpPfl 1).active = 0)
    | 2 => exact (by decide +kernel : (Percolator.Verify.PromiseCoreKernelFwd.wL twmLpPfl 2).active = 0)
    | 3 => exact (by decide +kernel : (Percolator.Verify.PromiseCoreKernelFwd.wL twmLpPfl 3).active = 0)
    | 4 => exact (by decide +kernel : (Percolator.Verify.PromiseCoreKernelFwd.wL twmLpPfl 4).active = 0)
    | 5 => exact (by decide +kernel : (Percolator.Verify.PromiseCoreKernelFwd.wL twmLpPfl 5).active = 0)
    | 6 => exact (by decide +kernel : (Percolator.Verify.PromiseCoreKernelFwd.wL twmLpPfl 6).active = 0)
    | 7 => exact (by decide +kernel : (Percolator.Verify.PromiseCoreKernelFwd.wL twmLpPfl 7).active = 0)
  have hRedHyps : Percolator.Verify.PromiseCoreKernelFwd.ReduceHyps d1 d3 0 0
      (AccountView.keyPtr (S.slots.slotPtr 6)) sC 1 wM wHL wLL wHS wLS 1 200 :=
    ⟨(S.facts 6 (by decide)).keySpan,
     ⟨hKey6.trans (by decide +kernel : wk 11 = wLL.market),
      (by decide +kernel : wLS.market = wk 11).trans (by decide +kernel : wk 11 = wLL.market)⟩,
     .inl (by decide +kernel),
     ⟨show (Leg.read sC (legPtrAt d1 0)).active ≠ 0 ∧ _ from (hLgL 0 (by decide)).symm ▸ by decide +kernel,
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩,
     ⟨show (Leg.read sC (legPtrAt d3 0)).active ≠ 0 ∧ _ from (hLgS 0 (by decide)).symm ▸ by decide +kernel,
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩,
     by decide +kernel,
     by decide +kernel, hFitL, hFitS, by decide +kernel,
     by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun _ _ => by
       rw [ite_eq_left (by decide +kernel : (200 : UInt64) > wM.markPrice)]
       exact ⟨by decide +kernel, by decide +kernel, fun j hj ne => .inl ((congrArg Leg.active (hLgS j hj)).trans
         (hOthers ⟨j.toNat, hj⟩ fun e => ne (UInt64.toNat_inj.mp e)))⟩⟩
  obtain ⟨t, hTradeOk, hRed⟩ := Percolator.Verify.PromiseCoreKernelFwd.tradeCore_close_fwd q
    (by decide) (by decide) ⟨hRdD, hRdM, hRdHL, hLgL 0 (by decide), hRdHS, hLgS 0 (by decide),
      MemStackOr.refl _ _, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ hStaged hSlotC hRedHyps
  have hTradeFoot := (tradeCore_foot (by
    rw [hSpT]
    decide) hTradeOk).1
  have hT_k : t.readU64 (ctxBuf + 24) = 1 := by
    have hEq := hTradeFoot.readU64_preserved (p := ctxBuf + 24) (by
      rw [hSpT]
      decide) (by decide) fun x hx hw => by
        have hXHi : x.toNat < STACK_MEM_HI.toNat := by
          have := hx.2
          have : (8 : UInt64).toNat = 8 := rfl
          have : (ctxBuf + 24).toNat + 8 ≤ STACK_MEM_HI.toNat := by decide
          omega
        have hNoSub {p : Ptr} {w : UInt64} (hv : SpanValid p w) (hSub : (x - p).toNat < w.toNat) : False := by
          have h1 := hv.1
          have h2 := hv.2
          have hEq : (x - p).toNat = 2 ^ 64 - p.toNat + x.toNat := by
            rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)]
          omega
        unfold TradeW SolventW at hw
        simp only [TxCpiFrameAuto.Rec.iff_sub] at hw
        rcases hw with hw | hw | hw | hw
        · exact hNoSub q.l.vd (by
            have : Dex.size.toNat = 136 := rfl
            omega)
        · exact hNoSub q.l.vm (by
            have : Market.size.toNat = 464 := rfl
            have := hw.2.1
            omega)
        · exact hNoSub q.l.vp (by
            have : PflOff.size.toNat = 976 := rfl
            omega)
        · exact hNoSub q.s.vp (by
            have : PflOff.size.toNat = 976 := rfl
            omega)
    exact hEq.trans hPreK
  have hExitLoop : settleMatcherOffersLoop d0 d1 d3 ctxBuf (0 + 1) t = .ok () t := by
    rw [settleMatcherOffersLoop]
    simp only [show (0 + 1 : UInt64) < MAX_LEGS from by decide, ↓reduceDIte,
      Bind.bind, SolanaM.bind, loadU64, rawLoadU64, hT_k,
      show ¬ ((0 + 1 : UInt64) < 1) from by decide, ↓reduceIte]
    rfl
  refine ⟨t, (bind_ok_iff ..).mpr ⟨(), t, hTradeOk, hExitLoop⟩, ?_, ?_⟩
  · rw [hRed.2.1]
    decide +kernel
  · rw [hRed.2.1]
    decide +kernel


end Percolator.Core.Proofs.TradeMatcherWitness
