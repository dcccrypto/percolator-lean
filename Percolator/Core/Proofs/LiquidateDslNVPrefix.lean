import Percolator.Core.Proofs.LiquidateDslNVFixRej

namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Math
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.MathSpecs (StackStep StackRoom)
open LeanSVM.Verify.SymExec
open LeanSVM.Verify.ExecAuto
open LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs
  (PFrame Ctx Wall legLayout legLayout_ptr inFieldSpans_inSpan)
open Percolator.Verify.PromiseCoreKernelFwd
  (Synced SyncFits refHdr refLeg syncLegMargins_fwd settleAndRefreshLeg_fwd
   findLegLoop_fwd clock_eq so64 soSp leg_in_pfl)
open Percolator.Verify.PromiseCoreWindDownCranksFwd (dispatch_route)
open Percolator.Core.Proofs.LiqHelpers

/-! ## Shared H2 Forward Prefix, Fresh-Stack, Trailing-Market & Reject Helpers -/

theorem nStepOk {α β : Type} {m : SolanaM α} {k : α → SolanaM β} {a : α} {b : β}
    {s s1 s2 : SvmState} (h1 : m s = .ok a s1) (h2 : k a s1 = .ok b s2) :
    (m >>= k) s = .ok b s2 := by
  change (match m s with | .ok x st => k x st | .err e st => .err e st) = .ok b s2
  rw [h1]
  exact h2

theorem nStepErr {α β : Type} {m : SolanaM α} {k : α → SolanaM β}
    {a : α} {e : UInt64} {s s1 s2 : SvmState}
    (h1 : m s = .ok a s1) (h2 : k a s1 = .err e s2) : (m >>= k) s = .err e s2 := by
  change (match m s with | .ok x st => k x st | .err err st => .err err st) = .err e s2
  rw [h1]
  exact h2

theorem nBindErrLeft {α β : Type} {m : SolanaM α} {k : α → SolanaM β}
    {e : UInt64} {s s1 : SvmState}
    (h1 : m s = .err e s1) : (m >>= k) s = .err e s1 := by
  change (match m s with | .ok x st => k x st | .err err st => .err err st) = .err e s1
  rw [h1]

theorem err_dispatch_props {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {e : UInt64} {s' : SvmState} (hNe0 : e ≠ 0)
    (h : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .err e s') :
    (Percolator.Core.entrypoint ACC_MEM_LO (serializeTx c ms sg ix pid)).1 = e ∧
    coreOk c pid ms sg ix = false ∧
    (runCore c pid ms sg ix).accts = c.accts := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Percolator.Core.entrypoint, SolanaM.runEntry, h, beq_iff_eq, hNe0, ↓reduceIte]
  · unfold coreOk Contract.succeeded
    rw [h]
  · unfold runCore executeChainTxn
    dsimp only
    rw [h]

theorem dispatch_route_op12 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (S : LocalTxSetup c ms sg ix pid) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.liquidate) :
    Percolator.Core.dispatch ACC_MEM_LO S.slots.sPre = handleLiquidateDsl ACC_MEM_LO S.slots.sPre := by
  have hR := dispatch_route S hPos
  rw [hOp] at hR
  exact hR

theorem legAt_eq_read_pre_gen {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {k : Nat}
    (b : TxSlotBundle c ms sg ix pid k) {i : Fin k}
    (hND : b.nonDup i = true) (hVp : SpanValid (b.dataPtr i.val) PflOff.size)
    (hSz : (b.acct i).data.size = PflOff.size.toNat) {j : Nat} (hj : j < 8) :
    legAt (b.acct i).data j = Leg.read b.sPre (legPtrAt (b.dataPtr i.val) (UInt64.ofNat j)) := by
  let codec : TypedStructCodec Leg := svm_codec Leg
  have hPfl : PflOff.size.toNat = 976 := by decide
  have hLeg : codec.size.toNat = 104 := by decide
  have hEnd : (b.dataPtr i.val).toNat + PflOff.size.toNat < 2 ^ 64 := hVp.2
  have hPtrEq : legPtrAt (b.dataPtr i.val) (UInt64.ofNat j) =
      b.dataPtr i.val + UInt64.ofNat (144 + j * 104) := by
    have hjN : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (by
      change j < 2 ^ 64
      omega)
    change b.dataPtr i.val + (144 : UInt64) + UInt64.ofNat j * (104 : UInt64) =
      b.dataPtr i.val + UInt64.ofNat (144 + j * 104)
    rw [UInt64.add_assoc]
    congr 1
    apply UInt64.toNat_inj.mp
    have h104 : (104 : UInt64).toNat = 104 := rfl
    have h144 : (144 : UInt64).toNat = 144 := rfl
    have hMul : (UInt64.ofNat j * (104 : UInt64)).toNat = j * 104 := by
      rw [UInt64.toNat_mul, hjN, h104, Nat.mod_eq_of_lt (by
        change j * 104 < 2 ^ 64
        omega)]
    rw [UInt64.toNat_add, h144, hMul, Nat.mod_eq_of_lt (by
      change 144 + j * 104 < 2 ^ 64
      omega), UInt64.toNat_ofNat_of_lt' (by
      change 144 + j * 104 < 2 ^ 64
      omega)]
  have hPtr := u64_add_ofNat_toNat_noWrap (a := b.dataPtr i.val) (k := 144 + j * 104) (by omega)
  change Leg.readBytes (sliceBytes (b.acct i).data (144 + j * 104) Leg.size.toNat) =
    Leg.read b.sPre (legPtrAt (b.dataPtr i.val) (UInt64.ofNat j))
  rw [hPtrEq]
  have hLegSpan : SpanValid (b.dataPtr i.val + UInt64.ofNat (144 + j * 104)) codec.size := by
    refine ⟨?_, ?_⟩
    · rw [hPtr]
      have := hVp.1
      omega
    · rw [hPtr]
      omega
  apply codec.readBytes_eq hLegSpan
  intro m hm
  have hIdx : 144 + j * 104 + m < (b.acct i).data.size := by omega
  have hB := (serializeTx_slot_readU8 c ms sg ix pid b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hND) (144 + j * 104 + m) hIdx).symm
  rw [byteArrayRead_sliceBytes _ _ _ _ hm]
  change byteArrayRead (c.acctOrEmpty (ms[i.val]'(Nat.lt_of_lt_of_le i.isLt b.hLen)).key).data
    (144 + j * 104 + m) = _
  rw [hB]
  change b.sPre.mem (b.dataPtr i.val + UInt64.ofNat (144 + j * 104 + m)) = _
  congr 1
  apply UInt64.toNat_inj.mp
  have hK := u64_add_ofNat_toNat_noWrap
    (a := b.dataPtr i.val + UInt64.ofNat (144 + j * 104)) (k := m) (by omega)
  have hAll := u64_add_ofNat_toNat_noWrap (a := b.dataPtr i.val) (k := 144 + j * 104 + m) (by omega)
  omega

theorem setup_fresh_stack_gen {s : SvmState} {mkt pidPtr trailStart trailCnt : Ptr}
    (hSp : s.stackSp.toNat ≥ 600 ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    let mktArr := s.stackSp - 8
    let fc := mktArr - 40
    let s1 := ({ s with stackSp := mktArr } : SvmState).writeU64 mktArr mkt
    let s2 := ({ s1 with stackSp := fc } : SvmState)
    let s3 := ((((s2.writeU64 (fc + 0) pidPtr).writeU64 (fc + 8) mktArr).writeU64
      (fc + 16) 1).writeU64 (fc + 24) trailStart).writeU64 (fc + 32) trailCnt
    stackAlloc 8 s = .ok mktArr { s with stackSp := mktArr } ∧
    stackAlloc 40 s1 = .ok fc s2 ∧
    s3.stackSp = fc ∧ fc ≠ 0 ∧ fc + 40 = mktArr ∧
    MemStackOr s s3 (fun _ => False) ∧
    s3.readU64 (fc + FreshCtx.progIdOff) = pidPtr ∧
    s3.readU64 (fc + FreshCtx.mktArrOff) = fc + 40 ∧
    s3.readU64 (fc + FreshCtx.nArrOff) = 1 ∧
    s3.readU64 (fc + FreshCtx.trailStartOff) = trailStart ∧
    s3.readU64 (fc + FreshCtx.trailCntOff) = trailCnt ∧
    s3.readU64 (fc + 40) = mkt := by
  intro mktArr fc s1 s2 s3
  have hSpLo := hSp.1
  have hSpHi := hSp.2
  have hMA : mktArr.toNat = s.stackSp.toNat - 8 := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8]
  have hFc : fc.toNat = s.stackSp.toNat - 48 := by
    have h40 : (40 : UInt64).toNat = 40 := rfl
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hMA, h40]
    omega
  have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hFc40 : fc + 40 = mktArr := UInt64.toNat_inj.mp (by
    have h40 : (40 : UInt64).toNat = 40 := rfl
    rw [u64_add_toNat_noWrap (by omega), hFc, hMA, h40]
    omega)
  have hFcNe0 : fc ≠ 0 := by
    intro e
    have : fc.toNat = 0 := by
      rw [e]
      rfl
    omega
  have hOff (k : UInt64) (hk : k.toNat ≤ 40) : (fc + k).toNat = fc.toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hMso : MemStackOr s s3 (fun _ => False) := by
    have m0 : MemStackOr s s1 (fun _ => False) :=
      so64 (soSp (MemStackOr.refl _ _) mktArr) mktArr mkt (by omega)
    have m1 := soSp m0 fc
    have m2 := so64 m1 (fc + 0) pidPtr (by
      rw [UInt64.add_zero]
      omega)
    have m3 := so64 m2 (fc + 8) mktArr (by
      have := hOff 8 (by decide)
      have : (8 : UInt64).toNat = 8 := rfl
      omega)
    have m4 := so64 m3 (fc + 16) 1 (by
      have := hOff 16 (by decide)
      have : (16 : UInt64).toNat = 16 := rfl
      omega)
    have m5 := so64 m4 (fc + 24) trailStart (by
      have := hOff 24 (by decide)
      have : (24 : UInt64).toNat = 24 := rfl
      omega)
    exact so64 m5 (fc + 32) trailCnt (by
      have := hOff 32 (by decide)
      have : (32 : UInt64).toNat = 32 := rfl
      omega)
  have hDisj (a b : UInt64) (ha : a.toNat ≤ 40) (hb : b.toNat ≤ 40)
      (hNe : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
      (fc + a).toNat + 8 ≤ (fc + b).toNat ∨ (fc + b).toNat + 8 ≤ (fc + a).toNat := by
    rw [hOff a ha, hOff b hb]
    omega
  have hNw (a : UInt64) (ha : a.toNat ≤ 40) : (fc + a).toNat + 8 ≤ 2 ^ 64 := by
    rw [hOff a ha]
    omega
  have hR0 : s3.readU64 (fc + FreshCtx.progIdOff) = pidPtr := by
    change s3.readU64 (fc + 0) = pidPtr
    rw [readU64_writeU64_disjoint_span _ _ _ _ (hNw 32 (by decide)) (hNw 0 (by decide))
          (hDisj 32 0 (by decide) (by decide) (by decide)),
        readU64_writeU64_disjoint_span _ _ _ _ (hNw 24 (by decide)) (hNw 0 (by decide))
          (hDisj 24 0 (by decide) (by decide) (by decide)),
        readU64_writeU64_disjoint_span _ _ _ _ (hNw 16 (by decide)) (hNw 0 (by decide))
          (hDisj 16 0 (by decide) (by decide) (by decide)),
        readU64_writeU64_disjoint_span _ _ _ _ (hNw 8 (by decide)) (hNw 0 (by decide))
          (hDisj 8 0 (by decide) (by decide) (by decide)),
        readU64_writeU64_same']
  have hR1 : s3.readU64 (fc + FreshCtx.mktArrOff) = fc + 40 := by
    change s3.readU64 (fc + 8) = fc + 40
    rw [readU64_writeU64_disjoint_span _ _ _ _ (hNw 32 (by decide)) (hNw 8 (by decide))
          (hDisj 32 8 (by decide) (by decide) (by decide)),
        readU64_writeU64_disjoint_span _ _ _ _ (hNw 24 (by decide)) (hNw 8 (by decide))
          (hDisj 24 8 (by decide) (by decide) (by decide)),
        readU64_writeU64_disjoint_span _ _ _ _ (hNw 16 (by decide)) (hNw 8 (by decide))
          (hDisj 16 8 (by decide) (by decide) (by decide)),
        readU64_writeU64_same', hFc40]
  have hR2 : s3.readU64 (fc + FreshCtx.nArrOff) = 1 := by
    change s3.readU64 (fc + 16) = 1
    rw [readU64_writeU64_disjoint_span _ _ _ _ (hNw 32 (by decide)) (hNw 16 (by decide))
          (hDisj 32 16 (by decide) (by decide) (by decide)),
        readU64_writeU64_disjoint_span _ _ _ _ (hNw 24 (by decide)) (hNw 16 (by decide))
          (hDisj 24 16 (by decide) (by decide) (by decide)),
        readU64_writeU64_same']
  have hR3 : s3.readU64 (fc + FreshCtx.trailStartOff) = trailStart := by
    change s3.readU64 (fc + 24) = trailStart
    rw [readU64_writeU64_disjoint_span _ _ _ _ (hNw 32 (by decide)) (hNw 24 (by decide))
          (hDisj 32 24 (by decide) (by decide) (by decide)),
        readU64_writeU64_same']
  have hR4 : s3.readU64 (fc + FreshCtx.trailCntOff) = trailCnt := by
    change s3.readU64 (fc + 32) = trailCnt
    rw [readU64_writeU64_same']
  have hR5 : s3.readU64 (fc + 40) = mkt := by
    rw [readU64_writeU64_disjoint_span _ _ _ _ (hNw 32 (by decide)) (hNw 40 (by decide))
          (hDisj 32 40 (by decide) (by decide) (by decide)),
        readU64_writeU64_disjoint_span _ _ _ _ (hNw 24 (by decide)) (hNw 40 (by decide))
          (hDisj 24 40 (by decide) (by decide) (by decide)),
        readU64_writeU64_disjoint_span _ _ _ _ (hNw 16 (by decide)) (hNw 40 (by decide))
          (hDisj 16 40 (by decide) (by decide) (by decide)),
        readU64_writeU64_disjoint_span _ _ _ _ (hNw 8 (by decide)) (hNw 40 (by decide))
          (hDisj 8 40 (by decide) (by decide) (by decide)),
        readU64_writeU64_disjoint_span _ _ _ _ (hNw 0 (by decide)) (hNw 40 (by decide))
          (hDisj 0 40 (by decide) (by decide) (by decide)), hFc40]
    exact readU64_writeU64_same' _ _ _
  exact ⟨rfl, rfl, rfl, hFcNe0, hFc40, hMso, hR0, hR1, hR2, hR3, hR4, hR5⟩

theorem freshLoop_two_fresh_fwd {p fc : Ptr} {s : SvmState}
    (hFcNe0 : fc ≠ 0)
    (hAct0 : (Leg.read s (legPtrAt p 0)).active = 1)
    (hSide0 : (Leg.read s (legPtrAt p 0)).side = SIDE_LONG)
    (hSlot0 : (Leg.read s (legPtrAt p 0)).lastRefreshSlot = 2)
    (hVer0 : verifyLegMktFresh p (legPtrAt p 0) fc 2 false s = .ok () s)
    (hAct1 : (Leg.read s (legPtrAt p 1)).active = 1)
    (hSide1 : (Leg.read s (legPtrAt p 1)).side = SIDE_LONG)
    (hSlot1 : (Leg.read s (legPtrAt p 1)).lastRefreshSlot = 2)
    (hVer1 : verifyLegMktFresh p (legPtrAt p 1) fc 2 false s = .ok () s)
    (hTail : ∀ j : UInt64, 2 ≤ j → j.toNat < 8 → (Leg.read s (legPtrAt p j)).active = 0) :
    checkAllLegsFreshLoop p fc 2 0 false s = .ok () s := by
  have hTailRun : ∀ k : Nat, k ≤ 6 →
      checkAllLegsFreshLoop p fc 2 (UInt64.ofNat (8 - k)) false s = .ok () s := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [checkAllLegsFreshLoop, dite_eq_left (by decide)]
      rfl
    | succ k' ih =>
      intro hk
      have hNotGe : ¬ (UInt64.ofNat (8 - (k' + 1)) ≥ MAX_LEGS) := by
        intro h
        have := UInt64.le_iff_toNat_le.mp h
        rw [u64_ofNat_small _ (by omega)] at this
        have : MAX_LEGS.toNat = 8 := rfl
        omega
      rw [checkAllLegsFreshLoop, dite_eq_right hNotGe]
      have hAct0' : (Leg.read s (legPtrAt p (UInt64.ofNat (8 - (k' + 1))))).active = 0 :=
        hTail _ (UInt64.le_iff_toNat_le.mpr (by
          rw [u64_ofNat_small _ (by omega)]
          have : (2 : UInt64).toNat = 2 := rfl
          omega)) (by
          rw [u64_ofNat_small _ (by omega)]
          omega)
      have hGet : Leg.get_active (legPtrAt p (UInt64.ofNat (8 - (k' + 1)))) s = .ok 0 s := by
        change SvmStep.ok (Leg.read s (legPtrAt p (UInt64.ofNat (8 - (k' + 1))))).active s = _
        rw [hAct0']
      rw [bind_ok hGet, ite_eq_right (by decide)]
      have hNext : UInt64.ofNat (8 - (k' + 1)) + 1 = UInt64.ofNat (8 - k') := by
        apply UInt64.toNat_inj.mp
        rw [u64_add_toNat_noWrap (by
          rw [u64_ofNat_small _ (by omega)]
          change _ + 1 < 2 ^ 64
          omega), u64_ofNat_small _ (by omega), u64_ofNat_small _ (by omega)]
        change 8 - (k' + 1) + 1 = 8 - k'
        omega
      rw [hNext]
      exact ih (by omega)
  have hStep1 : checkAllLegsFreshLoop p fc 2 1 false s = .ok () s := by
    rw [checkAllLegsFreshLoop, dite_eq_right (by decide)]
    have gA : Leg.get_active (legPtrAt p 1) s = .ok 1 s := by
      change SvmStep.ok (Leg.read s (legPtrAt p 1)).active s = _
      rw [hAct1]
    have gS : Leg.get_side (legPtrAt p 1) s = .ok SIDE_LONG s := by
      change SvmStep.ok (Leg.read s (legPtrAt p 1)).side s = _
      rw [hSide1]
    have gSl : Leg.get_lastRefreshSlot (legPtrAt p 1) s = .ok 2 s := by
      change SvmStep.ok (Leg.read s (legPtrAt p 1)).lastRefreshSlot s = _
      rw [hSlot1]
    rw [bind_ok gA, ite_eq_left (by decide), bind_ok gS, ite_eq_left (by decide),
      bind_ok gSl, bind_ok (require_succeeds _ _ s (by decide)), ite_eq_right (by decide)]
    dsimp only
    rw [ite_eq_left (bne_iff_ne.mpr hFcNe0), bind_ok hVer1]
    exact hTailRun 6 (Nat.le_refl 6)
  rw [checkAllLegsFreshLoop, dite_eq_right (by decide)]
  have gA0 : Leg.get_active (legPtrAt p 0) s = .ok 1 s := by
    change SvmStep.ok (Leg.read s (legPtrAt p 0)).active s = _
    rw [hAct0]
  have gS0 : Leg.get_side (legPtrAt p 0) s = .ok SIDE_LONG s := by
    change SvmStep.ok (Leg.read s (legPtrAt p 0)).side s = _
    rw [hSide0]
  have gSl0 : Leg.get_lastRefreshSlot (legPtrAt p 0) s = .ok 2 s := by
    change SvmStep.ok (Leg.read s (legPtrAt p 0)).lastRefreshSlot s = _
    rw [hSlot0]
  rw [bind_ok gA0, ite_eq_left (by decide), bind_ok gS0, ite_eq_left (by decide),
    bind_ok gSl0, bind_ok (require_succeeds _ _ s (by decide)), ite_eq_right (by decide)]
  dsimp only
  rw [ite_eq_left (bne_iff_ne.mpr hFcNe0), bind_ok hVer0]
  exact hStep1

theorem verifyLegMktFresh_trail0_fwd {p lp mkt0 mktTrail pidPtr fc : Ptr} {s : SvmState}
    (hPid : s.readU64 (fc + FreshCtx.progIdOff) = pidPtr)
    (hArr : s.readU64 (fc + FreshCtx.mktArrOff) = fc + 40)
    (hNArr : s.readU64 (fc + FreshCtx.nArrOff) = 1)
    (hTrS : s.readU64 (fc + FreshCtx.trailStartOff) = mktTrail)
    (hTrC : s.readU64 (fc + FreshCtx.trailCntOff) = 1)
    (hArr0 : s.readU64 (fc + 40) = mkt0)
    (hM0Ne : readPubkey s (AccountView.keyPtr mkt0) ≠ readPubkey s (lp + Leg.marketOff))
    (hTrND : s.readU8 mktTrail = ABI.nonDupMarker)
    (hTrKey : readPubkey s (AccountView.keyPtr mktTrail) = readPubkey s (lp + Leg.marketOff))
    (hTrNe0 : mktTrail ≠ 0)
    (hVer : verifyLegFreshAgainstMkt p lp mktTrail pidPtr 2 false s = .ok () s) :
    verifyLegMktFresh p lp fc 2 false s = .ok () s := by
  have hFindArr : findMktInArrLoop (fc + 40) (lp + Leg.marketOff) 0 1 s = .ok 0 s := by
    rw [findMktInArrLoop, dite_eq_left (by decide)]
    have gM : loadU64 (fc + 40) (0 * 8) s = .ok mkt0 s := by
      change SvmStep.ok (s.readU64 (fc + 40 + 0)) s = _
      rw [UInt64.add_zero, hArr0]
    have hEqF : pubkeyEq (AccountView.keyPtr mkt0) (lp + Leg.marketOff) s = .ok false s :=
      (pubkeyEq_ok_iff ..).mpr ⟨by simp [hM0Ne], rfl⟩
    rw [bind_ok gM, bind_ok hEqF, ite_eq_right (by decide)]
    rw [findMktInArrLoop, dite_eq_right (by decide)]
    rfl
  have hFindTr : findMktInTrailLoop mktTrail (lp + Leg.marketOff) 1 s = .ok mktTrail s := by
    rw [findMktInTrailLoop, dite_eq_left (by decide)]
    have gND : rawLoadU8 mktTrail s = .ok ABI.nonDupMarker s := by
      change SvmStep.ok (s.readU8 mktTrail) s = _
      rw [hTrND]
    have hEqT : pubkeyEq (AccountView.keyPtr mktTrail) (lp + Leg.marketOff) s = .ok true s :=
      (pubkeyEq_ok_iff ..).mpr ⟨by simp [hTrKey], rfl⟩
    rw [bind_ok gND, ite_eq_left (by decide), bind_ok hEqT, ite_eq_left (by decide)]
    rfl
  unfold verifyLegMktFresh
  have g0 : FreshCtx.get_progId fc s = .ok pidPtr s := by
    change SvmStep.ok (s.readU64 (fc + FreshCtx.progIdOff)) s = _
    rw [hPid]
  have g1 : FreshCtx.get_mktArr fc s = .ok (fc + 40) s := by
    change SvmStep.ok (s.readU64 (fc + FreshCtx.mktArrOff)) s = _
    rw [hArr]
  have g2 : FreshCtx.get_nArr fc s = .ok 1 s := by
    change SvmStep.ok (s.readU64 (fc + FreshCtx.nArrOff)) s = _
    rw [hNArr]
  have g3 : FreshCtx.get_trailStart fc s = .ok mktTrail s := by
    change SvmStep.ok (s.readU64 (fc + FreshCtx.trailStartOff)) s = _
    rw [hTrS]
  have g4 : FreshCtx.get_trailCnt fc s = .ok 1 s := by
    change SvmStep.ok (s.readU64 (fc + FreshCtx.trailCntOff)) s = _
    rw [hTrC]
  rw [bind_ok g0, bind_ok g1, bind_ok g2, bind_ok g3, bind_ok g4,
    ite_eq_left (by decide), bind_ok hFindArr]
  dsimp only
  rw [ite_eq_right (by decide), ite_eq_left (by decide), bind_ok hFindTr,
    bind_ok (require_succeeds _ _ s (bne_iff_ne.mpr hTrNe0))]
  exact hVer

theorem liq_common_prefix_gen {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {mode : UInt8} {reqQty : UInt64} {dAcct mAcct pAcct : ChainAcct}
    (S : LocalTxSetup c ms sg (liquidateIx mode reqQty) liqPid)
    (hLen : 7 ≤ ms.length)
    (hK0 : (ms.get ⟨0, by omega⟩).key = liqDexK)
    (hK1 : (ms.get ⟨1, by omega⟩).key = liqMktK)
    (hK2 : (ms.get ⟨2, by omega⟩).key = liqPflK)
    (hK3 : (ms.get ⟨3, by omega⟩).key = liqDestK)
    (hK4 : (ms.get ⟨4, by omega⟩).key = liqMintK)
    (hK5 : (ms.get ⟨5, by omega⟩).key = liqVaultK)
    (hK6 : (ms.get ⟨6, by omega⟩).key = splTokenProgId)
    (hW0 : (ms.get ⟨0, by omega⟩).isWritable = true)
    (hW1 : (ms.get ⟨1, by omega⟩).isWritable = true)
    (hW2 : (ms.get ⟨2, by omega⟩).isWritable = true)
    (hND0 : S.slots.nonDup ⟨0, by omega⟩ = true)
    (hND1 : S.slots.nonDup ⟨1, by omega⟩ = true)
    (hND2 : S.slots.nonDup ⟨2, by omega⟩ = true)
    (hD0 : c.acctOrEmpty liqDexK = dAcct)
    (hM0 : c.acctOrEmpty liqMktK = mAcct)
    (hP0 : c.acctOrEmpty liqPflK = pAcct)
    (hDOwn : dAcct.owner = liqPid) (hMOwn : mAcct.owner = liqPid) (hPOwn : pAcct.owner = liqPid)
    (hMintOwn : (c.acctOrEmpty liqMintK).owner = splTokenProgId)
    (hVaultOwn : (c.acctOrEmpty liqVaultK).owner = splTokenProgId)
    (hSzD : dAcct.data.size = Dex.size.toNat)
    (hSzM : mAcct.data.size = Market.size.toNat)
    (hSzP : pAcct.data.size = PflOff.size.toNat)
    (hDMag : (Dex.readBytes dAcct.data).magic = MAGIC_DEX)
    (hDMint : (Dex.readBytes dAcct.data).quoteMint = liqMintK)
    (hDVault : (Dex.readBytes dAcct.data).vaultPda = liqVaultK)
    (hMMag : (Market.readBytes mAcct.data).magic = MAGIC_MARKET)
    (hMDex : (Market.readBytes mAcct.data).dex = liqDexK)
    (hMStat : (Market.readBytes mAcct.data).status = STATUS_ACTIVE)
    (hMId : (Market.readBytes mAcct.data).marketId = 0)
    (hPMag : (PortfolioHeader.readBytes pAcct.data).magic = MAGIC_PORTFOLIO)
    (hPDex : (PortfolioHeader.readBytes pAcct.data).dex = liqDexK)
    (hIxSz : 10 ≤ (liquidateIx mode reqQty).size)
    (hIxMode : byteArrayRead (liquidateIx mode reqQty) 1 = mode)
    (hIxReq : byteArrayReadU64 (liquidateIx mode reqQty) 2 = reqQty)
    (hSpecsLen : S.slots.specs.length = ms.length) :
    let b := S.slots
    unpackLiq7Flat ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
        b.slotPtr 6, TxBuilderAuto.ixSlice b, b.progIdPtr) b.sPre ∧
    Input.numAccounts ACC_MEM_LO b.sPre = .ok (UInt64.ofNat ms.length) b.sPre ∧
    loadOptU8 (TxBuilderAuto.ixSlice b).ptr (TxBuilderAuto.ixSlice b).len 1 b.sPre =
      .ok mode b.sPre ∧
    loadOptU64 (TxBuilderAuto.ixSlice b).ptr (TxBuilderAuto.ixSlice b).len 2 b.sPre =
      .ok reqQty b.sPre ∧
    checkLiqStateDsl (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) b.progIdPtr b.sPre =
      .ok 0 b.sPre ∧
    checkLiqCustodyDsl (b.slotPtr 0) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      b.sPre = .ok () b.sPre := by
  let b := S.slots
  have hAc0 : b.acct ⟨0, by omega⟩ = dAcct := by
    change c.acctOrEmpty (ms.get ⟨0, by omega⟩).key = dAcct
    rw [hK0]
    exact hD0
  have hAc1 : b.acct ⟨1, by omega⟩ = mAcct := by
    change c.acctOrEmpty (ms.get ⟨1, by omega⟩).key = mAcct
    rw [hK1]
    exact hM0
  have hAc2 : b.acct ⟨2, by omega⟩ = pAcct := by
    change c.acctOrEmpty (ms.get ⟨2, by omega⟩).key = pAcct
    rw [hK2]
    exact hP0
  have f0 := S.facts 0 (by omega)
  have f1 := S.facts 1 (by omega)
  have f2 := S.facts 2 (by omega)
  have f3 := S.facts 3 (by omega)
  have f4 := S.facts 4 (by omega)
  have f5 := S.facts 5 (by omega)
  have f6 := S.facts 6 (by omega)
  have fk0 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = liqDexK := f0.key.trans hK0
  have fk1 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 1)) = liqMktK := f1.key.trans hK1
  have fk2 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)) = liqPflK := f2.key.trans hK2
  have fk3 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 3)) = liqDestK := f3.key.trans hK3
  have fk4 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 4)) = liqMintK := f4.key.trans hK4
  have fk5 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 5)) = liqVaultK := f5.key.trans hK5
  have fk6 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 6)) = splTokenProgId := f6.key.trans hK6
  have fo4 : readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr 4)) = splTokenProgId :=
    f4.owner.trans (by
      change (c.acctOrEmpty (ms.get ⟨4, by omega⟩).key).owner = splTokenProgId
      rw [hK4]
      exact hMintOwn)
  have fo5 : readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr 5)) = splTokenProgId :=
    f5.owner.trans (by
      change (c.acctOrEmpty (ms.get ⟨5, by omega⟩).key).owner = splTokenProgId
      rw [hK5]
      exact hVaultOwn)
  have hRdD : Dex.read b.sPre (AccountView.dataPtr (b.slotPtr 0)) = Dex.readBytes dAcct.data := by
    have h := (Dex.readBytes_eq_read_pre b hND0 (by
      rw [hAc0, hSzD]
      decide)).symm
    rw [hAc0] at h
    exact h
  have hRdM : Market.read b.sPre (AccountView.dataPtr (b.slotPtr 1)) = Market.readBytes mAcct.data := by
    have h := (Market.readBytes_eq_read_pre b hND1 (by
      rw [hAc1, hSzM]
      decide)).symm
    rw [hAc1] at h
    exact h
  have hRdH : PortfolioHeader.read b.sPre (AccountView.dataPtr (b.slotPtr 2)) =
      PortfolioHeader.readBytes pAcct.data := by
    have h := (PortfolioHeader.readBytes_eq_read_pre b hND2 (by
      rw [hAc2, hSzP]
      decide)).symm
    rw [hAc2] at h
    exact h
  have hStDsl : checkLiqStateDsl (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) b.progIdPtr b.sPre =
      .ok 0 b.sPre := by
    have h := checkLiqStateDsl_fwd (s := b.sPre)
      (f0.writable_ne (S.metaWritable ⟨0, by omega⟩ hW0))
      (f1.writable_ne (S.metaWritable ⟨1, by omega⟩ hW1))
      (f2.writable_ne (S.metaWritable ⟨2, by omega⟩ hW2))
      (f0.owned (by
        rw [hAc0]
        exact hDOwn))
      (by
        rw [f0.dataLen, hAc0, hSzD]
        rfl)
      (by have h1 := (congrArg Dex.magic hRdD).trans hDMag
          simpa [Dex.read] using h1)
      (f1.owned (by
        rw [hAc1]
        exact hMOwn))
      (by
        rw [f1.dataLen, hAc1, hSzM]
        rfl)
      (by have h1 := (congrArg Market.magic hRdM).trans hMMag
          simpa [Market.read] using h1)
      (f2.owned (by
        rw [hAc2]
        exact hPOwn))
      (by
        rw [f2.dataLen, hAc2, hSzP]
        rfl)
      (by have h1 := (congrArg PortfolioHeader.magic hRdH).trans hPMag
          simpa [PortfolioHeader.read] using h1)
      (by
        rw [fk0, fk1]
        decide)
      (by
        rw [fk0, fk2]
        decide)
      (by
        rw [fk1, fk2]
        decide)
      (by rw [fk0]
          have h1 := (congrArg Market.dex hRdM).trans hMDex
          simpa [Market.read] using h1)
      (by rw [fk0]
          have h1 := (congrArg PortfolioHeader.dex hRdH).trans hPDex
          simpa [PortfolioHeader.read] using h1)
      (by have h1 := (congrArg Market.status hRdM).trans hMStat
          simpa [Market.read] using h1)
    have hMid : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + Market.marketIdOff) = 0 := by
      have h1 := (congrArg Market.marketId hRdM).trans hMId
      simpa [Market.read] using h1
    rwa [hMid] at h
  have hCust : checkLiqCustodyDsl (b.slotPtr 0) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5)
      (b.slotPtr 6) b.sPre = .ok () b.sPre :=
    checkLiqCustodyDsl_fwd fk6
      (by rw [fk4]
          have h1 := (congrArg Dex.quoteMint hRdD).trans hDMint
          simpa [Dex.read] using h1)
      (by rw [fk5]
          have h1 := (congrArg Dex.vaultPda hRdD).trans hDVault
          simpa [Dex.read] using h1)
      (by rw [fo4, fk6])
      (by rw [fo5, fk6])
      (by
        rw [fk3, fk5]
        decide)
  have hNum : Input.numAccounts ACC_MEM_LO b.sPre = .ok (UInt64.ofNat ms.length) b.sPre := by
    have hEq := b.validInput.numAccsEq.symm
    rw [hSpecsLen] at hEq
    exact (rawLoadU64_ok_iff ..).mpr ⟨hEq, rfl⟩
  have hMode : loadOptU8 (TxBuilderAuto.ixSlice b).ptr (TxBuilderAuto.ixSlice b).len 1 b.sPre =
      .ok mode b.sPre := by
    have h := loadOptU8_1_fwd S (by omega)
    rwa [hIxMode] at h
  have hReq : loadOptU64 (TxBuilderAuto.ixSlice b).ptr (TxBuilderAuto.ixSlice b).len 2 b.sPre =
      .ok reqQty b.sPre := by
    have h := loadOptU64_2_fwd S hIxSz
    rwa [hIxReq] at h
  exact ⟨unpackLiq7Flat_fwd S hLen, hNum, hMode, hReq, hStDsl, hCust⟩

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
