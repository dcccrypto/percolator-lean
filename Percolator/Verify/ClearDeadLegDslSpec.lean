import LeanSVM.Verify.SymExec
import LeanSVM.Verify.Hygiene
import Percolator.Core.TradeAndLiqOps
import Percolator.Verify.AbstractKernelSpecs

/-!
# Percolator.Verify.ClearDeadLegDslSpec

Compact (`< 500L`), kernel-pure verification leaf for the `#128` declarative
`VerifiedHandlerNEv 2` specification of Op 13 (`IxOp.clearDeadLeg`,
`Core.Impl.clearDeadLegCloseHandler`):
- `findLegIdx2_run_iff`: exact equivalence between `Impl.findLegIdx2` and `Kernels.findLegLoop`
- `writeU64_clear_side_eq_writeU8`: word-0 mask equals literal `s.writeU8 (lp + Leg.sideOff) SIDE_FLAT`
- `clearDeadLegClose_ctx`: backward `Ctx` + `StackStep` + exact side/ADL/activeLegs spec
-/
namespace Percolator.Verify.ClearDeadLegDslSpec

open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslBranch LeanSVM.Verify.DslLoop
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.SymExec LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps

theorem leg_ptr_eq2' (base i off : UInt64) :
    base + (PflOff.headerSize + i * Leg.size + off) = legPtrAt base i + off := by
  unfold legPtrAt slotAddr PflOff.headerSize
  rw [← UInt64.add_assoc, ← UInt64.add_assoc]

theorem leg_ptr_eq2 (base i off : UInt64) :
    base + (i * Leg.size + (PflOff.headerSize + off)) = legPtrAt base i + off := by
  unfold legPtrAt slotAddr PflOff.headerSize
  have h1 : i * Leg.size + (PortfolioHeader.size + off) =
      (PortfolioHeader.size + i * Leg.size) + off := by
    rw [← UInt64.add_assoc, UInt64.add_comm (i * Leg.size) PortfolioHeader.size]
  rw [h1, ← UInt64.add_assoc, ← UInt64.add_assoc]

private theorem matchLegAt2_run_iff (mid i : UInt64) (cur : Query.Cursor (Fin 2)) (s : SvmState)
    (b : Bool) (t : SvmState) :
    (matchLegAt2 mid i).run cur s = .ok b t ↔
      t = s ∧
      b = ((s.readU8 (legPtrAt (cur.slot 1).dataPtr i + Leg.activeOff) != 0) &&
        (s.readU64 (legPtrAt (cur.slot 1).dataPtr i + Leg.marketIdOff) == mid)) := by
  have hAct : (cur.slot 1).dataPtr + (PflOff.headerSize + i * Leg.size + Leg.activeOff) =
      legPtrAt (cur.slot 1).dataPtr i + Leg.activeOff := leg_ptr_eq2' _ _ _
  have hMid : (cur.slot 1).dataPtr + (PflOff.headerSize + i * Leg.size + Leg.marketIdOff) =
      legPtrAt (cur.slot 1).dataPtr i + Leg.marketIdOff := leg_ptr_eq2' _ _ _
  simp only [matchLegAt2, Bind.bind, Query.bind, Query.byte, Query.word, Query.branch, Query.pure,
    Pure.pure, loadU8, rawLoadU8, loadU64, SolanaM.bind, hAct, hMid]
  cases hA : (s.readU8 (legPtrAt (cur.slot 1).dataPtr i + Leg.activeOff) != 0) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, SolanaM.pure, SvmStep.ok.injEq, eq_comm]
    exact and_comm
  | true =>
    simp only [↓reduceIte, Bool.true_and, rawLoadU64, SolanaM.bind, SolanaM.pure, SvmStep.ok.injEq, eq_comm]
    exact and_comm

/-- Exact equivalence between `Impl.findLegIdx2` (8-slot unrolled query on slot 1)
    and `Kernels.findLegLoop`. -/
theorem findLegIdx2_run_iff (mid : UInt64) (cur : Query.Cursor (Fin 2)) (s : SvmState)
    (slotIdx : UInt64) (t : SvmState) :
    (findLegIdx2 mid).run cur s = .ok slotIdx t ↔
      t = s ∧ slotIdx.toNat < 8 ∧ findLegLoop (cur.slot 1).dataPtr mid 0 s = .ok slotIdx s := by
  have hStep : ∀ (k : Nat) (hk : k ≤ 8),
      ((findMapList (matchLegAt2 mid) id (queryFail PErr.legNotFound)
        ((List.range (8 - k)).map (fun j => UInt64.ofNat (k + j)))).run cur s = .ok slotIdx t ↔
      t = s ∧ slotIdx.toNat < 8 ∧
        findLegLoop (cur.slot 1).dataPtr mid (UInt64.ofNat k) s = .ok slotIdx s) := by
    intro k hk
    induction hRem : 8 - k generalizing k with
    | zero =>
      have hk8 : k = 8 := by omega
      subst hk8
      simp only [List.range_zero, List.map_nil, findMapList, queryFail]
      rw [findLegLoop.eq_def]
      simp only [show UInt64.ofNat 8 ≥ MAX_LEGS by decide, ↓reduceDIte, Pure.pure, SolanaM.pure, SolanaM.fail]
      constructor
      · intro h
        cases h
      · rintro ⟨_, hLt, hEq⟩
        cases hEq
        exact absurd hLt (by decide)
    | succ r ih =>
      have hkr : k < 8 := by omega
      have hRange : List.range (r + 1) = 0 :: (List.range r).map (· + 1) := by
        rw [List.range_succ_eq_map]
      rw [hRange, List.map_cons, List.map_map]
      have hTail : ((List.range r).map ((fun j => UInt64.ofNat (k + j)) ∘ (· + 1))) =
          (List.range (8 - (k + 1))).map (fun j => UInt64.ofNat ((k + 1) + j)) := by
        rw [show 8 - (k + 1) = r by omega]
        apply List.map_congr_left
        intro j _
        dsimp only [Function.comp_apply]
        congr 1
        omega
      rw [hTail, Nat.add_zero]
      change ((matchLegAt2 mid (UInt64.ofNat k)).run cur >>= fun a =>
        if a = true then SolanaM.pure (id (UInt64.ofNat k))
        else (findMapList (matchLegAt2 mid) id (queryFail PErr.legNotFound)
          ((List.range (8 - (k + 1))).map (fun j => UInt64.ofNat ((k + 1) + j)))).run cur) s =
        .ok slotIdx t ↔ _
      rw [bind_ok_iff]
      have hLoop : findLegLoop (cur.slot 1).dataPtr mid (UInt64.ofNat k) s =
          if ((s.readU8 (legPtrAt (cur.slot 1).dataPtr (UInt64.ofNat k) + Leg.activeOff) != 0) &&
              (s.readU64 (legPtrAt (cur.slot 1).dataPtr (UInt64.ofNat k) + Leg.marketIdOff) == mid)) = true
          then .ok (UInt64.ofNat k) s
          else findLegLoop (cur.slot 1).dataPtr mid (UInt64.ofNat (k + 1)) s := by
        rw [findLegLoop.eq_def]
        have hNotGe : ¬ (UInt64.ofNat k ≥ MAX_LEGS) := by
          intro hGe
          have h1 := UInt64.le_iff_toNat_le.mp hGe
          have hLt64 : k < 2 ^ 64 := by omega
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt64] at h1
          have : MAX_LEGS.toNat = 8 := rfl
          omega
        have hAdd1 : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := by
          apply UInt64.eq_of_toBitVec_eq
          simp [UInt64.ofNat_add]
        simp only [hNotGe, ↓reduceDIte, Leg.get_active, Leg.get_marketId, loadU8, rawLoadU8,
          loadU64, Bind.bind, SolanaM.bind, Pure.pure, hAdd1]
        cases hA : (s.readU8 (legPtrAt (cur.slot 1).dataPtr (UInt64.ofNat k) + Leg.activeOff) != 0) with
        | false => simp
        | true =>
          simp only [Bool.true_and, ↓reduceIte, rawLoadU64, SolanaM.bind]
          cases hM : (s.readU64 (legPtrAt (cur.slot 1).dataPtr (UInt64.ofNat k) + Leg.marketIdOff) == mid) with
          | false => simp
          | true => simp [SolanaM.pure]
      rw [hLoop]
      constructor
      · rintro ⟨a, s1, hM, hNext⟩
        obtain ⟨hS1, hA⟩ := (matchLegAt2_run_iff mid (UInt64.ofNat k) cur s a s1).mp hM
        rw [hS1, hA] at hNext
        cases hCond : ((s.readU8 (legPtrAt (cur.slot 1).dataPtr (UInt64.ofNat k) + Leg.activeOff) != 0) &&
            (s.readU64 (legPtrAt (cur.slot 1).dataPtr (UInt64.ofNat k) + Leg.marketIdOff) == mid)) with
        | true =>
          simp only [hCond, ↓reduceIte, SolanaM.pure, id_eq, SvmStep.ok.injEq] at hNext ⊢
          rcases hNext with ⟨hV, hT⟩
          refine ⟨hT.symm, ?_, hV, trivial⟩
          rw [← hV]
          have hLt64 : k < 2 ^ 64 := by omega
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt64]
          exact hkr
        | false =>
          simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hNext ⊢
          rw [show 8 - (k + 1) = r by omega] at hNext
          exact (ih (k + 1) (by omega) (by omega)).mp hNext
      · rintro ⟨hT, hLt, hFl⟩
        rw [hT]
        refine ⟨((s.readU8 (legPtrAt (cur.slot 1).dataPtr (UInt64.ofNat k) + Leg.activeOff) != 0) &&
            (s.readU64 (legPtrAt (cur.slot 1).dataPtr (UInt64.ofNat k) + Leg.marketIdOff) == mid)),
          s, (matchLegAt2_run_iff mid (UInt64.ofNat k) cur s _ s).mpr ⟨rfl, rfl⟩, ?_⟩
        cases hCond : ((s.readU8 (legPtrAt (cur.slot 1).dataPtr (UInt64.ofNat k) + Leg.activeOff) != 0) &&
            (s.readU64 (legPtrAt (cur.slot 1).dataPtr (UInt64.ofNat k) + Leg.marketIdOff) == mid)) with
        | true =>
          simp only [hCond, ↓reduceIte, SolanaM.pure, id_eq] at hFl ⊢
          exact hFl
        | false =>
          simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hFl ⊢
          rw [show 8 - (k + 1) = r by omega]
          have hS := (ih (k + 1) (by omega) (by omega)).mpr ⟨hT, hLt, hFl⟩
          rwa [hT] at hS
  exact hStep 0 (by decide)

/-! ### 2. Word-0 Mask Equals Literal `SvmState.writeU8 (lp + Leg.sideOff) SIDE_FLAT` -/

private theorem writeU64_mem_byte (s : SvmState) (p v : UInt64) (j : Nat) (hj : j < 8)
    (hp : p.toNat + 8 ≤ 2 ^ 64) :
    (s.writeU64 p v).mem (p + UInt64.ofNat j) = (v >>> UInt64.ofNat (j * 8)).toUInt8 := by
  have hNe : ∀ a b : UInt64, a.toNat < 8 → b.toNat < 8 → a ≠ b → p + a ≠ p + b :=
    fun a b ha hb hne heq => hne (UInt64.toNat_inj.mp (by
      have hT := congrArg UInt64.toNat heq
      rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hT
      omega))
  have hNe0 : ∀ a : UInt64, a.toNat < 8 → a ≠ 0 → p ≠ p + a := fun a ha hne => by
    have := hNe 0 a (by decide) ha (Ne.symm hne)
    simpa [UInt64.add_zero] using this
  have hNe0' : ∀ a : UInt64, a.toNat < 8 → a ≠ 0 → p + a ≠ p := fun a ha hne => by
    have := hNe a 0 ha (by decide) hne
    simpa [UInt64.add_zero] using this
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  dsimp only
  simp only [UInt64.add_assoc]
  have hCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl,
      show UInt64.ofNat 2 = 2 from rfl, show UInt64.ofNat 3 = 3 from rfl,
      show UInt64.ofNat 4 = 4 from rfl, show UInt64.ofNat 5 = 5 from rfl,
      show UInt64.ofNat 6 = 6 from rfl, show UInt64.ofNat 7 = 7 from rfl,
      show (4 : UInt64) + 2 = 6 by decide,
      show (4 : UInt64) + 1 = 5 by decide, show (2 : UInt64) + 1 = 3 by decide,
      UInt64.add_zero, UInt64.shiftRight_zero]
    repeat'
      first
      | rw [ite_eq_left rfl]
      | rw [ite_eq_right (hNe _ _ (by decide) (by decide) (by decide))]
      | rw [ite_eq_right (hNe0 _ (by decide) (by decide))]
      | rw [ite_eq_right (hNe0' _ (by decide) (by decide))]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp [UInt64.toBitVec_toUInt32, UInt32.toBitVec_toUInt16, UInt16.toBitVec_toUInt8,
        UInt64.toBitVec_toUInt8, UInt32.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
        UInt32.toBitVec_shiftRight, UInt16.toBitVec_shiftRight]

private theorem clear_side_byte_eq (w0 : UInt64) (j : Nat) (hj : j < 8) :
    let w0' := (w0 &&& ~~~((0xFF : UInt64) <<< (Leg.sideOff * 8))) ||| (SIDE_FLAT.toUInt64 <<< (Leg.sideOff * 8))
    (w0' >>> UInt64.ofNat (j * 8)).toUInt8 =
      if j = 1 then SIDE_FLAT else (w0 >>> UInt64.ofNat (j * 8)).toUInt8 := by
  dsimp only [Leg.sideOff, SIDE_FLAT]
  have hCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [show (0 = 1) = False by decide, show (2 = 1) = False by decide,
      show (3 = 1) = False by decide, show (4 = 1) = False by decide,
      show (5 = 1) = False by decide, show (6 = 1) = False by decide,
      show (7 = 1) = False by decide, ↓reduceIte]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_and]

private theorem readU64_mem_byte (s : SvmState) (p : UInt64) (j : Nat) (hj : j < 8) :
    (s.readU64 p >>> UInt64.ofNat (j * 8)).toUInt8 = s.mem (p + UInt64.ofNat j) := by
  unfold SvmState.readU64 SvmState.readU32
  dsimp only
  simp only [UInt64.add_assoc, show (4 : UInt64) + 1 = 5 by decide,
    show (4 : UInt64) + 2 = 6 by decide, show (4 : UInt64) + 3 = 7 by decide]
  have hCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl,
      show UInt64.ofNat 2 = 2 from rfl, show UInt64.ofNat 3 = 3 from rfl,
      show UInt64.ofNat 4 = 4 from rfl, show UInt64.ofNat 5 = 5 from rfl,
      show UInt64.ofNat 6 = 6 from rfl, show UInt64.ofNat 7 = 7 from rfl,
      UInt64.add_zero, UInt64.shiftRight_zero]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
        UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt32.toBitVec_or,
        UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
      simp

private theorem readU64_congr {s1 s2 : SvmState} {p : UInt64}
    (h : ∀ k : Nat, k < 8 → s1.mem (p + UInt64.ofNat k) = s2.mem (p + UInt64.ofNat k)) :
    s1.readU64 p = s2.readU64 p := by
  unfold SvmState.readU64 SvmState.readU32
  simp only [UInt64.add_assoc, show (4 : UInt64) + 1 = 5 by decide,
    show (4 : UInt64) + 2 = 6 by decide, show (4 : UInt64) + 3 = 7 by decide]
  have h0 : s1.mem p = s2.mem p := by simpa [UInt64.add_zero] using h 0 (by decide)
  have h1 : s1.mem (p + 1) = s2.mem (p + 1) := h 1 (by decide)
  have h2 : s1.mem (p + 2) = s2.mem (p + 2) := h 2 (by decide)
  have h3 : s1.mem (p + 3) = s2.mem (p + 3) := h 3 (by decide)
  have h4 : s1.mem (p + 4) = s2.mem (p + 4) := h 4 (by decide)
  have h5 : s1.mem (p + 5) = s2.mem (p + 5) := h 5 (by decide)
  have h6 : s1.mem (p + 6) = s2.mem (p + 6) := h 6 (by decide)
  have h7 : s1.mem (p + 7) = s2.mem (p + 7) := h 7 (by decide)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-- Masking byte 1 (`Leg.sideOff`) inside word 0 of a `Leg` via `writeU64` produces the
    exact same `SvmState` as `s.writeU8 (lp + Leg.sideOff) SIDE_FLAT`. -/
theorem writeU64_clear_side_eq_writeU8 {s : SvmState} {lp : Ptr} (hVl : SpanValid lp Leg.size) :
    let w0 := s.readU64 lp
    let w0' := (w0 &&& ~~~((0xFF : UInt64) <<< (Leg.sideOff * 8))) ||| (SIDE_FLAT.toUInt64 <<< (Leg.sideOff * 8))
    s.writeU64 lp w0' = s.writeU8 (lp + Leg.sideOff) SIDE_FLAT := by
  have hLsz : Leg.size.toNat = 104 := rfl
  have hp8 : lp.toNat + 8 ≤ 2 ^ 64 := by
    unfold SpanValid at hVl
    omega
  let w0 := s.readU64 lp
  let w0' := (w0 &&& ~~~((0xFF : UInt64) <<< (Leg.sideOff * 8))) ||| (SIDE_FLAT.toUInt64 <<< (Leg.sideOff * 8))
  have hMem : ∀ x : Ptr, (s.writeU64 lp w0').mem x = (s.writeU8 (lp + Leg.sideOff) SIDE_FLAT).mem x := by
    intro x
    by_cases hIn : inSpan lp 8 x
    · have hj : x.toNat - lp.toNat < 8 := by
        unfold inSpan at hIn
        have : (8 : UInt64).toNat = 8 := rfl
        omega
      have hxEq : x = lp + UInt64.ofNat (x.toNat - lp.toNat) := by
        apply UInt64.toNat_inj.mp
        unfold inSpan at hIn
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hxEq, writeU64_mem_byte s lp w0' _ hj hp8, clear_side_byte_eq w0 _ hj, readU64_mem_byte s lp _ hj]
      unfold SvmState.writeU8
      dsimp only
      by_cases h1 : x.toNat - lp.toNat = 1
      · simp [h1, Leg.sideOff]
      · have hNe1 : lp + UInt64.ofNat (x.toNat - lp.toNat) ≠ lp + Leg.sideOff := fun heq => h1 (by
          have hT := congrArg UInt64.toNat heq
          have hS : Leg.sideOff.toNat = 1 := rfl
          rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat', hS,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hT
          omega)
        simp [h1, hNe1]
    · rw [mem_writeU64_outside_span s lp x w0' hp8 hIn]
      unfold SvmState.writeU8
      dsimp only
      have hNe : x ≠ lp + Leg.sideOff := fun heq => hIn (by
        rw [heq]
        unfold inSpan
        have hS : Leg.sideOff.toNat = 1 := rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl
        rw [UInt64.toNat_add, hS, Nat.mod_eq_of_lt (by omega)]
        omega)
      simp [hNe]
  cases s
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8] at hMem ⊢
  congr 1
  funext x
  exact hMem x

/-! ### 3. Backward `Ctx` Theorem for `clearDeadLegCloseHandler` -/

private theorem sub64_ok {a b v : UInt64} {s t : SvmState}
    (h : (checkedSub64 a b) s = SvmStep.ok v t) : b ≤ a ∧ v = a - b ∧ t = s := by
  unfold checkedSub64 at h
  obtain ⟨hReq, h⟩ := Verify.bind_require_ok h
  cases h
  exact ⟨of_decide_eq_true hReq, rfl, rfl⟩

private theorem cond_mulDiv_ok {cond : Bool} {a b d v : UInt64} {s t : SvmState}
    (room : MathSpecs.StackRoom s 8)
    (h : (if cond = true then mulDiv64 a b d else SolanaM.pure 0) s = .ok v t) :
    (cond = true → d ≠ 0 ∧ v.toNat = a.toNat * b.toNat / d.toNat) ∧
    (cond = false → v = 0 ∧ t = s) ∧
    StepOK s t 8 := by
  cases cond with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, SolanaM.pure, SvmStep.ok.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨nofun, fun _ => ⟨rfl, rfl⟩, StepOK.refl _ _⟩
  | true =>
    simp only [↓reduceIte] at h
    have hSt := mulDiv64_step room h
    have hD : d ≠ 0 := fun hz => Nat.ne_of_gt hSt.1 (by simp [hz])
    exact ⟨fun _ => ⟨hD, hSt.2.1⟩, nofun, hSt.2.2⟩

private theorem cond_adl_ok {r' oi' v : UInt64} {s t : SvmState}
    (room : MathSpecs.StackRoom s 8)
    (h : (if (r' == 0 || r' <= oi') = true then SolanaM.pure ADL_ONE
          else mulDiv64 ADL_ONE oi' r') s = .ok v t) :
    v.toNat = (if r' = 0 ∨ r' ≤ oi' then ADL_ONE.toNat else ADL_ONE.toNat * oi'.toNat / r'.toNat) ∧
    StepOK s t 8 := by
  by_cases hC : (r' == 0 || r' <= oi') = true
  · rw [ite_eq_left hC] at h
    simp only [SolanaM.pure, SvmStep.ok.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hOr : r' = 0 ∨ r' ≤ oi' := by
      rcases (Bool.or_eq_true ..).mp hC with h0 | h0
      · exact .inl (beq_iff_eq.mp h0)
      · exact .inr (of_decide_eq_true h0)
    exact ⟨by simp [hOr], StepOK.refl _ _⟩
  · rw [ite_eq_right hC] at h
    have hNot : ¬ (r' = 0 ∨ r' ≤ oi') := by
      rintro (h0 | h0)
      · exact hC (by simp [h0])
      · exact hC (by simp [h0])
    have hSt := mulDiv64_step room h
    exact ⟨by simp [hNot, hSt.2.1], hSt.2.2⟩

private theorem clearClose_leg_writes {s0 sComp st : SvmState} {d m p lp : Ptr}
    {D : Dex} {Mk : Market} {H : PortfolioHeader} {L : Leg}
    (f : Frame d m p lp) (cSt : Ctx s0 st d m p lp D Mk H L)
    (hW0Eq : sComp.readU64 lp = st.readU64 lp) :
    let w0 := sComp.readU64 lp
    let w0' := (w0 &&& ~~~((0xFF : UInt64) <<< (Leg.sideOff * 8))) ||| (SIDE_FLAT.toUInt64 <<< (Leg.sideOff * 8))
    let st5 := st.writeU64 (lp + Leg.rawBasisOff) 0
    let st6 := st5.writeU64 (lp + Leg.activeOff) w0'
    Ctx s0 st6 d m p lp D Mk H { L with side := SIDE_FLAT, rawBasis := 0 } := by
  have hRaw := Leg.read_after_set_rawBasis lp 0 st (st.writeU64 (lp + Leg.rawBasisOff) 0) f.vl rfl
  have cRaw := cSt.wL f (by decide) (by decide) (hRaw.1.trans (by rw [cSt.rl])) hRaw.2
  have hW0Same : (st.writeU64 (lp + Leg.rawBasisOff) 0).readU64 lp = sComp.readU64 lp := by
    rw [hW0Eq]
    exact readU64_congr (fun k hk =>
      mem_writeU64_outside_span st (lp + Leg.rawBasisOff) (lp + UInt64.ofNat k) 0 (by
        have hOff : Leg.rawBasisOff.toNat = 48 := rfl
        have hLsz : Leg.size.toNat = 104 := rfl
        have hVl := f.vl.2
        rw [UInt64.toNat_add, hOff, Nat.mod_eq_of_lt (by omega)]
        omega) (by
        intro ⟨hGe, _⟩
        have hOff : Leg.rawBasisOff.toNat = 48 := rfl
        have hLsz : Leg.size.toNat = 104 := rfl
        have hVl := f.vl.2
        have hA1 : (lp + Leg.rawBasisOff).toNat = lp.toNat + 48 := by
          rw [UInt64.toNat_add, hOff, Nat.mod_eq_of_lt (by omega)]
        have hA2 : (lp + UInt64.ofNat k).toNat = lp.toNat + k := by
          rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega))
  have hOff0 : lp + Leg.activeOff = lp := UInt64.add_zero lp
  dsimp only
  rw [hOff0, ← hW0Same, writeU64_clear_side_eq_writeU8 f.vl]
  have hSide := Leg.read_after_set_side lp SIDE_FLAT (st.writeU64 (lp + Leg.rawBasisOff) 0) _ f.vl rfl
  exact cRaw.wL f (by decide) (by decide) (hSide.1.trans (by rw [cRaw.rl])) hSide.2

private theorem clearClose_writes_ctx {s0 sComp : SvmState} {d m p lp : Ptr}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (f : Frame d m p lp) (c : Ctx s0 sComp d m p lp D M H L)
    (isLong : Bool) (oi' r' adl' actLegs' : UInt64) :
    let w0 := sComp.readU64 lp
    let w0' := (w0 &&& ~~~((0xFF : UInt64) <<< (Leg.sideOff * 8))) ||| (SIDE_FLAT.toUInt64 <<< (Leg.sideOff * 8))
    let oiOff  := if isLong then Market.oiLongOff else Market.oiShortOff
    let rawOff := if isLong then Market.rawBasisLongOff else Market.rawBasisShortOff
    let adlOff := if isLong then Market.adlLongOff else Market.adlShortOff
    let s1 := sComp.writeU64 (m + Market.activeLegsOff) actLegs'
    let s2 := s1.writeU64 (m + adlOff) adl'
    let s3 := s2.writeU64 (m + rawOff) r'
    let s4 := s3.writeU64 (m + oiOff) oi'
    let s5 := s4.writeU64 (lp + Leg.rawBasisOff) 0
    let s6 := s5.writeU64 (lp + Leg.activeOff) w0'
    let M' := if isLong then
      { M with oiLong := oi', rawBasisLong := r', adlLong := adl', activeLegs := actLegs' }
      else { M with oiShort := oi', rawBasisShort := r', adlShort := adl', activeLegs := actLegs' }
    s6.stackSp = sComp.stackSp ∧
    Ctx s0 s6 d m p lp D M' H { L with side := SIDE_FLAT, rawBasis := 0 } := by
  let s1 := sComp.writeU64 (m + Market.activeLegsOff) actLegs'
  have h1 := Market.read_after_set_activeLegs m actLegs' sComp s1 f.vm rfl
  have c1 := c.wM f (by decide) (by decide) (h1.1.trans (by rw [c.rm])) h1.2
  have hDisj : ∀ k : Nat, k < 8 →
      ∀ {st : SvmState} {off v : UInt64}, off.toNat + 8 ≤ Market.size.toNat →
      (st.writeU64 (m + off) v).mem (lp + UInt64.ofNat k) = st.mem (lp + UInt64.ofNat k) := by
    intro k hk st off v hOff
    have hMsz : Market.size.toNat = 464 := rfl
    have hLsz : Leg.size.toNat = 104 := rfl
    have hVm := f.vm.2
    have hVl := f.vl.2
    apply mem_writeU64_outside_span st (m + off) (lp + UInt64.ofNat k) v (by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega)
    intro hIn
    have hDisjML : m.toNat + Market.size.toNat ≤ lp.toNat ∨ lp.toNat + Leg.size.toNat ≤ m.toNat := f.ml
    unfold inSpan at hIn
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)] at hIn
    have hLk : (lp + UInt64.ofNat k).toNat = lp.toNat + k := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hLk] at hIn
    omega
  cases isLong with
  | true =>
    dsimp only [↓reduceIte]
    let s2 := s1.writeU64 (m + Market.adlLongOff) adl'
    have h2 := Market.read_after_set_adlLong m adl' s1 s2 f.vm rfl
    have c2 := c1.wM f (by decide) (by decide) (h2.1.trans (by rw [c1.rm])) h2.2
    let s3 := s2.writeU64 (m + Market.rawBasisLongOff) r'
    have h3 := Market.read_after_set_rawBasisLong m r' s2 s3 f.vm rfl
    have c3 := c2.wM f (by decide) (by decide) (h3.1.trans (by rw [c2.rm])) h3.2
    let s4 := s3.writeU64 (m + Market.oiLongOff) oi'
    have h4 := Market.read_after_set_oiLong m oi' s3 s4 f.vm rfl
    have c4 := c3.wM f (by decide) (by decide) (h4.1.trans (by rw [c3.rm])) h4.2
    have hW0 : sComp.readU64 lp = s4.readU64 lp := by
      symm
      exact readU64_congr (fun k hk => by
        rw [hDisj k hk (by decide), hDisj k hk (by decide), hDisj k hk (by decide), hDisj k hk (by decide)])
    exact ⟨rfl, clearClose_leg_writes f c4 hW0⟩
  | false =>
    dsimp only [Bool.false_eq_true, ↓reduceIte]
    let s2 := s1.writeU64 (m + Market.adlShortOff) adl'
    have h2 := Market.read_after_set_adlShort m adl' s1 s2 f.vm rfl
    have c2 := c1.wM f (by decide) (by decide) (h2.1.trans (by rw [c1.rm])) h2.2
    let s3 := s2.writeU64 (m + Market.rawBasisShortOff) r'
    have h3 := Market.read_after_set_rawBasisShort m r' s2 s3 f.vm rfl
    have c3 := c2.wM f (by decide) (by decide) (h3.1.trans (by rw [c2.rm])) h3.2
    let s4 := s3.writeU64 (m + Market.oiShortOff) oi'
    have h4 := Market.read_after_set_oiShort m oi' s3 s4 f.vm rfl
    have c4 := c3.wM f (by decide) (by decide) (h4.1.trans (by rw [c3.rm])) h4.2
    have hW0 : sComp.readU64 lp = s4.readU64 lp := by
      symm
      exact readU64_congr (fun k hk => by
        rw [hDisj k hk (by decide), hDisj k hk (by decide), hDisj k hk (by decide), hDisj k hk (by decide)])
    exact ⟨rfl, clearClose_leg_writes f c4 hW0⟩

/-- Backward `Ctx` + arithmetic specification for `Core.Impl.clearDeadLegCloseHandler`. -/
theorem clearDeadLegClose_ctx {mkt pfl : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    {st : UInt8} {s0 s sMid : SvmState} {d slotIdx : UInt64}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (h : clearDeadLegCloseHandler.run (SolanaM.pure st.toUInt64) ⟨slot2 mkt pfl, ix, pid⟩ s = .ok () sMid)
    (_hi : slotIdx.toNat < 8)
    (hFind : findLegLoop pfl.dataPtr M.marketId 0 s = .ok slotIdx s)
    (f : Frame d mkt.dataPtr pfl.dataPtr (legPtrAt pfl.dataPtr slotIdx))
    (c : Ctx s0 s d mkt.dataPtr pfl.dataPtr (legPtrAt pfl.dataPtr slotIdx) D M H L)
    (room : MathSpecs.StackRoom s 16) :
    let isLong := decide (L.side = SIDE_LONG)
    let oi0 := if isLong then M.oiLong else M.oiShort
    let raw0 := if isLong then M.rawBasisLong else M.rawBasisShort
    ∃ (oi' r' adl' : UInt64),
      L.rawBasis ≤ raw0 ∧
      1 ≤ M.activeLegs ∧
      (st ≠ STATUS_WINDDOWN → oi0 = 0 ∨
        (if raw0 = 0 then 0 else if oi0 ≥ raw0 then L.rawBasis.toNat
          else L.rawBasis.toNat * oi0.toNat / raw0.toNat) = 0) ∧
      r' = raw0 - L.rawBasis ∧
      oi' = (if st ≠ STATUS_WINDDOWN then oi0 else
        oi0 - (if oi0 = 0 ∨ raw0 = 0 then 0 else if L.rawBasis = raw0 then oi0
          else UInt64.ofNat (L.rawBasis.toNat * oi0.toNat / raw0.toNat))) ∧
      adl'.toNat = (if r' = 0 ∨ r' ≤ oi' then ADL_ONE.toNat else ADL_ONE.toNat * oi'.toNat / r'.toNat) ∧
      MathSpecs.StackStep s sMid 16 ∧
      Ctx s0 sMid d mkt.dataPtr pfl.dataPtr (legPtrAt pfl.dataPtr slotIdx) D
        (if isLong then { M with oiLong := oi', rawBasisLong := r', adlLong := adl', activeLegs := M.activeLegs - 1 }
         else { M with oiShort := oi', rawBasisShort := r', adlShort := adl', activeLegs := M.activeLegs - 1 })
        H { L with side := SIDE_FLAT, rawBasis := 0 } := by
  have hUnf : clearDeadLegCloseHandler.run (SolanaM.pure st.toUInt64) ⟨slot2 mkt pfl, ix, pid⟩ s =
      (do
        SolanaM.require (ix.len >= 0) Err.invalidInstructionData
        let a ← (guardedRead [] PErr.aliasedAccounts [] clearDeadLegCloseHandler.read).run ⟨slot2 mkt pfl, ix, pid⟩
        let clk ← SolanaM.pure st.toUInt64
        let b ← (clearCloseCompute a clk).run
        wordStoresN 2 (fun i => (slot2 mkt pfl (id i)).dataPtr)
          (fun i => (clearDeadLegCloseHandler.fields i a clk b).words) DeclEvent.silent.emit) s := rfl
  rw [hUnf] at h
  obtain ⟨_, h⟩ := Verify.bind_require_ok h
  obtain ⟨a, s1, hGRd, hRest⟩ := (bind_ok_iff ..).mp h
  have hRdUnf : (guardedRead (l := 0) [] PErr.aliasedAccounts [] clearDeadLegCloseHandler.read).run
      ⟨slot2 mkt pfl, ix, pid⟩ s = clearDeadLegCloseHandler.read.run ⟨slot2 mkt pfl, ix, pid⟩ s := rfl
  rw [hRdUnf] at hGRd
  have hRdStep : s1 = s ∧ a =
      ((L.side == SIDE_LONG, slotIdx * Leg.size, s.readU64 (legPtrAt pfl.dataPtr slotIdx), L.rawBasis),
       ((if (L.side == SIDE_LONG) = true then M.oiLong else M.oiShort),
        (if (L.side == SIDE_LONG) = true then M.rawBasisLong else M.rawBasisShort),
        M.activeLegs)) := by
    dsimp only [clearDeadLegCloseHandler] at hGRd
    obtain ⟨mid, sM, hM, hGRd⟩ := (bind_ok_iff ..).mp hGRd
    simp only [Query.word, loadU64, rawLoadU64, slot2, SvmStep.ok.injEq] at hM
    have hMidEq : mid = M.marketId := hM.1.symm.trans (congrArg Market.marketId c.rm)
    rw [← hM.2, hMidEq] at hGRd
    obtain ⟨idx, sF, hF, hGRd⟩ := (bind_ok_iff ..).mp hGRd
    obtain ⟨hSF, _, hFL⟩ := (findLegIdx2_run_iff M.marketId ⟨slot2 mkt pfl, ix, pid⟩ s idx sF).mp hF
    have hIdxEq : idx = slotIdx := (SvmStep.ok.inj (hFL.symm.trans hFind)).1
    rw [hSF, hIdxEq] at hGRd
    obtain ⟨side, sA, hSide, hGRd⟩ := (bind_ok_iff ..).mp hGRd
    simp only [Query.byte, loadU8, rawLoadU8, slot2, leg_ptr_eq2, SvmStep.ok.injEq] at hSide
    have hSideEq : side = L.side := hSide.1.symm.trans (congrArg Leg.side c.rl)
    rw [← hSide.2, hSideEq] at hGRd
    obtain ⟨w0, sB, hW0, hGRd⟩ := (bind_ok_iff ..).mp hGRd
    simp only [Query.word, loadU64, rawLoadU64, slot2, SvmStep.ok.injEq] at hW0
    have hW0Ptr : pfl.dataPtr + (slotIdx * Leg.size + (PflOff.headerSize + Leg.activeOff)) =
        legPtrAt pfl.dataPtr slotIdx := by
      rw [leg_ptr_eq2, Leg.activeOff, UInt64.add_zero]
    rw [hW0Ptr] at hW0
    rw [← hW0.2, ← hW0.1] at hGRd
    obtain ⟨rawB, sC, hRawB, hGRd⟩ := (bind_ok_iff ..).mp hGRd
    simp only [Query.word, loadU64, rawLoadU64, slot2, leg_ptr_eq2, SvmStep.ok.injEq] at hRawB
    have hRawBEq : rawB = L.rawBasis := hRawB.1.symm.trans (congrArg Leg.rawBasis c.rl)
    rw [← hRawB.2, hRawBEq] at hGRd
    obtain ⟨oi, sD, hOi, hGRd⟩ := (bind_ok_iff ..).mp hGRd
    simp only [Query.word, loadU64, rawLoadU64, slot2, SvmStep.ok.injEq] at hOi
    have hOiEq : oi = if (L.side == SIDE_LONG) = true then M.oiLong else M.oiShort := by
      rw [← hOi.1]
      cases hSL : (L.side == SIDE_LONG)
      · exact congrArg Market.oiShort c.rm
      · exact congrArg Market.oiLong c.rm
    rw [← hOi.2, hOiEq] at hGRd
    obtain ⟨raw, sE, hRaw, hGRd⟩ := (bind_ok_iff ..).mp hGRd
    simp only [Query.word, loadU64, rawLoadU64, slot2, SvmStep.ok.injEq] at hRaw
    have hRawEq : raw = if (L.side == SIDE_LONG) = true then M.rawBasisLong else M.rawBasisShort := by
      rw [← hRaw.1]
      cases hSL : (L.side == SIDE_LONG)
      · exact congrArg Market.rawBasisShort c.rm
      · exact congrArg Market.rawBasisLong c.rm
    rw [← hRaw.2, hRawEq] at hGRd
    obtain ⟨al, sG, hAl, hGRd⟩ := (bind_ok_iff ..).mp hGRd
    simp only [Query.word, loadU64, rawLoadU64, slot2, SvmStep.ok.injEq] at hAl
    have hAlEq : al = M.activeLegs := hAl.1.symm.trans (congrArg Market.activeLegs c.rm)
    rw [← hAl.2, hAlEq] at hGRd
    simp only [Query.pure, Pure.pure, SolanaM.pure, SvmStep.ok.injEq] at hGRd
    exact ⟨hGRd.2.symm, hGRd.1.symm⟩
  rw [hRdStep.1, hRdStep.2] at hRest
  obtain ⟨clk, sClk, hClk, hRest⟩ := (bind_ok_iff ..).mp hRest
  simp only [SolanaM.pure, SvmStep.ok.injEq] at hClk
  rcases hClk with ⟨hClkEq, hSClk⟩
  rw [← hClkEq, ← hSClk] at hRest
  obtain ⟨⟨oi', r', adl', actLegs', w0'⟩, sComp, hComp, hWr⟩ := (bind_ok_iff ..).mp hRest
  let isWd := st.toUInt64 == STATUS_WINDDOWN.toUInt64
  let raw0 := if (L.side == SIDE_LONG) = true then M.rawBasisLong else M.rawBasisShort
  let oi0 := if (L.side == SIDE_LONG) = true then M.oiLong else M.oiShort
  have hCompUnf : (clearCloseCompute
      ((L.side == SIDE_LONG, slotIdx * Leg.size, s.readU64 (legPtrAt pfl.dataPtr slotIdx), L.rawBasis),
       (oi0, raw0, M.activeLegs)) st.toUInt64).run s =
      ((if (if !isWd then (raw0 != 0 && oi0 < raw0) else (oi0 != 0 && raw0 != 0 && L.rawBasis != raw0)) = true
         then mulDiv64 L.rawBasis oi0 raw0 else SolanaM.pure 0) >>= fun divVal =>
        let cap := if raw0 == 0 then 0 else if oi0 >= raw0 then L.rawBasis else divVal
        SolanaM.require (isWd || oi0 == 0 || cap == 0) PErr.nonzeroOi >>= fun _ =>
        checkedSub64 raw0 L.rawBasis >>= fun r' =>
        let oiRed := if oi0 == 0 || raw0 == 0 then 0 else if L.rawBasis == raw0 then oi0 else divVal
        checkedSub64 oi0 (if isWd then oiRed else 0) >>= fun oi' =>
        (if (r' == 0 || r' <= oi') = true then SolanaM.pure ADL_ONE else mulDiv64 ADL_ONE oi' r') >>= fun adl' =>
        checkedSub64 M.activeLegs 1 >>= fun actLegs' =>
        let shift : UInt64 := Leg.sideOff * 8
        let mask : UInt64 := ~~~((0xFF : UInt64) <<< shift)
        let w0' := (s.readU64 (legPtrAt pfl.dataPtr slotIdx) &&& mask) ||| (SIDE_FLAT.toUInt64 <<< shift)
        SolanaM.pure (oi', r', adl', actLegs', w0')) s := rfl
  rw [hCompUnf] at hComp
  obtain ⟨divV, sDiv, hDiv, hComp⟩ := (bind_ok_iff ..).mp hComp
  obtain ⟨hDivT, _, hOkDiv⟩ := cond_mulDiv_ok (room.mono (by omega)) hDiv
  obtain ⟨hReqNz, hComp⟩ := Verify.bind_require_ok hComp
  obtain ⟨r1, sR1, hSubR, hComp⟩ := (bind_ok_iff ..).mp hComp
  obtain ⟨hRawLe, rfl, hSR1⟩ := sub64_ok hSubR
  rw [hSR1] at hComp
  obtain ⟨oi1, sOi, hSubOi, hComp⟩ := (bind_ok_iff ..).mp hComp
  obtain ⟨_, rfl, hSOi⟩ := sub64_ok hSubOi
  rw [hSOi] at hComp
  have roomDiv : MathSpecs.StackRoom sDiv 8 := MathSpecs.StackStep.room_after room hOkDiv.1
  obtain ⟨adl1, sAdl, hAdl, hComp⟩ := (bind_ok_iff ..).mp hComp
  obtain ⟨hAdlNat, hOkAdl⟩ := cond_adl_ok roomDiv hAdl
  obtain ⟨al1, sAl, hSubAl, hComp⟩ := (bind_ok_iff ..).mp hComp
  obtain ⟨hAlLe, rfl, hSAl⟩ := sub64_ok hSubAl
  rw [hSAl] at hComp
  simp only [SolanaM.pure, SvmStep.ok.injEq, Prod.mk.injEq] at hComp
  rcases hComp with ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, hSComp⟩
  rw [← hSComp] at hWr
  have hWrTail := wordStoresN_ok_tail hWr
  simp only [DeclEvent.silent, DeclEvent.emit, Pure.pure, SolanaM.pure, SvmStep.ok.injEq] at hWrTail
  have hS6 : sMid = writeWordsN 2 (fun i => (slot2 mkt pfl (id i)).dataPtr)
      (fun i => (clearDeadLegCloseHandler.fields i _ st.toUInt64 _).words) sAdl := hWrTail.2.symm
  have cAdl := (c.stackOnly f hOkDiv.2.1).stackOnly f hOkAdl.2.1
  have hW0Same : sAdl.readU64 (legPtrAt pfl.dataPtr slotIdx) = s.readU64 (legPtrAt pfl.dataPtr slotIdx) := by
    have hMemS : MemStackOr s sAdl (fun _ => False) := hOkDiv.2.1.trans_same hOkAdl.2.1
    have hLsz : Leg.size.toNat = 104 := rfl
    have hVl1 := f.vl.1
    have hVl2 := f.vl.2
    exact readU64_congr (fun k hk =>
      hMemS _ (by
        intro hOr
        rcases hOr with hSt | hF
        · have hLk : (legPtrAt pfl.dataPtr slotIdx + UInt64.ofNat k).toNat =
              (legPtrAt pfl.dataPtr slotIdx).toNat + k := by
            rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        · exact hF))
  simp only [writeWordsN, Contract.writeWords, clearDeadLegCloseHandler, LeanSVM.Writes.put,
    LeanSVM.Writes.nil, Fin.succ, Fin.val_zero, id_eq, slot2, leg_ptr_eq2] at hS6
  rw [← hW0Same] at hS6
  have hWrCtx := clearClose_writes_ctx f cAdl (L.side == SIDE_LONG)
    (oi0 - if isWd = true then
        if (oi0 == 0 || raw0 == 0) = true then 0 else if (L.rawBasis == raw0) = true then oi0 else divV
      else 0)
    (raw0 - L.rawBasis) adl1 (M.activeLegs - 1)
  have hWdIff : isWd = true ↔ st = STATUS_WINDDOWN := by
    dsimp only [isWd]
    simp only [beq_iff_eq]
    constructor
    · intro hEq
      have hN := congrArg UInt64.toNat hEq
      have hSt : st.toUInt64.toNat = st.toNat := by
        rw [UInt8.toNat_toUInt64]
      have hSw : STATUS_WINDDOWN.toUInt64.toNat = STATUS_WINDDOWN.toNat := by decide
      rw [hSt, hSw] at hN
      exact UInt8.toNat_inj.mp hN
    · intro hEq
      rw [hEq]
  have hRaw0Eq : (if decide (L.side = SIDE_LONG) = true then M.rawBasisLong else M.rawBasisShort) = raw0 := rfl
  have hOi0Eq : (if decide (L.side = SIDE_LONG) = true then M.oiLong else M.oiShort) = oi0 := rfl
  have hStep16 : MathSpecs.StackStep s sMid 16 := by
    have hSpEq : sMid.stackSp = sAdl.stackSp := by
      rw [hS6]
      exact hWrCtx.1
    have hTr := hOkDiv.1.trans hOkAdl.1
    exact ⟨hSpEq ▸ hTr.1, hSpEq ▸ hTr.2⟩
  refine ⟨_, _, adl1, hRawLe, hAlLe, ?_, rfl, ?_, hAdlNat, hStep16, ?_⟩
  · intro hNotWd
    have hWdF : isWd = false := by
      cases hB : isWd
      · rfl
      · exact absurd (hWdIff.mp hB) hNotWd
    simp only [hWdF, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hReqNz
    rw [hRaw0Eq, hOi0Eq]
    rcases hReqNz with hOi0 | hCap0
    · exact .inl hOi0
    · right
      by_cases hR0 : raw0 = 0
      · simp [hR0]
      · by_cases hGe : oi0 ≥ raw0
        · simp only [hR0, ↓reduceIte, hGe] at hCap0 ⊢
          exact congrArg UInt64.toNat hCap0
        · have hLt : oi0 < raw0 :=
            UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_le (fun hLe => hGe (UInt64.le_iff_toNat_le.mpr hLe)))
          have hNeed : (if !isWd then (raw0 != 0 && oi0 < raw0)
              else (oi0 != 0 && raw0 != 0 && L.rawBasis != raw0)) = true := by
            simp [hWdF, hR0, hLt]
          have hDivV := (hDivT hNeed).2
          simp only [hR0, ↓reduceIte, hGe] at hCap0 ⊢
          rw [← hDivV, hCap0]
          rfl
  · rw [hRaw0Eq, hOi0Eq]
    by_cases hWd : st = STATUS_WINDDOWN
    · have hWdT : isWd = true := hWdIff.mpr hWd
      simp only [hWd, ↓reduceIte, hWdT]
      congr 1
      by_cases hZ : oi0 = 0 ∨ raw0 = 0
      · have hZB : (oi0 == 0 || raw0 == 0) = true := by
          rcases hZ with h0 | h0
          · simp [h0]
          · simp [h0]
        simp [hZ, hZB]
      · have hZNot : ¬ ((oi0 == 0 || raw0 == 0) = true) := by
          intro hT
          apply hZ
          rcases (Bool.or_eq_true ..).mp hT with h0 | h0
          · exact .inl (beq_iff_eq.mp h0)
          · exact .inr (beq_iff_eq.mp h0)
        by_cases hEq : L.rawBasis = raw0
        · simp [hZ, hZNot, hEq]
        · obtain ⟨hNe1, hNe2⟩ := not_or.mp hZ
          have hNeed : (if !isWd then (raw0 != 0 && oi0 < raw0)
              else (oi0 != 0 && raw0 != 0 && L.rawBasis != raw0)) = true := by
            simp [hWdT, hNe1, hNe2, hEq]
          have hDivV := (hDivT hNeed).2
          simp only [hZ, ↓reduceIte, hZNot, hEq, beq_iff_eq, Bool.false_eq_true]
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hDivV ▸ divV.toNat_lt), hDivV]
    · have hWdF : isWd = false := by
        cases hB : isWd
        · rfl
        · exact absurd (hWdIff.mp hB) hWd
      simp [hWd, hWdF, UInt64.sub_zero]
  · rw [hS6]
    exact hWrCtx.2

private theorem findLegLoop_go (p mid i k : UInt64) (s : SvmState)
    (hi : i.toNat < 8) (hle : k.toNat ≤ i.toNat)
    (hit : LegMatch s p mid i)
    (first : ∀ j : UInt64, j.toNat < i.toNat → ¬ LegMatch s p mid j) :
    findLegLoop p mid k s = .ok i s := by
  rw [findLegLoop]
  have hNotGe : ¬ (k ≥ MAX_LEGS) := fun hGe => by
    have := UInt64.le_iff_toNat_le.mp hGe
    have h8 : MAX_LEGS.toNat = 8 := rfl
    omega
  simp only [hNotGe, ↓reduceDIte, Leg.get_active, Leg.get_marketId, loadU8, rawLoadU8, loadU64,
    Bind.bind, SolanaM.bind, Pure.pure]
  by_cases hEq : k = i
  · subst hEq
    have h1 : s.readU8 (legPtrAt p k) ≠ 0 := by
      simpa [Leg.read, Leg.activeOff, UInt64.add_zero] using hit.1
    have h2 : s.readU64 (legPtrAt p k + Leg.marketIdOff) = mid := hit.2
    simp [h1, h2, rawLoadU64, SolanaM.bind, SolanaM.pure]
  · have hLt : k.toNat < i.toNat := Nat.lt_of_le_of_ne hle (fun h => hEq (UInt64.toNat_inj.mp h))
    have hNo := first k hLt
    have hNext : (k + 1).toNat = k.toNat + 1 := Percolator.Core.Kernels.Specs.succ_toNat (by omega)
    have hRec := findLegLoop_go p mid i (k + 1) s hi (by omega) hit first
    cases hA : (s.readU8 (legPtrAt p k + Leg.activeOff) != 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hRec
    · simp only [↓reduceIte, rawLoadU64, SolanaM.bind]
      cases hM : (s.readU64 (legPtrAt p k + Leg.marketIdOff) == mid)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hRec
      · exact absurd ⟨bne_iff_ne.mp hA, beq_iff_eq.mp hM⟩ hNo
termination_by 8 - k.toNat

/-- Transport `findLegLoop` across any `Ctx` that keeps slot `slotIdx` active with matching `marketId`. -/
theorem findLegLoop_of_ctx {s0 s : SvmState} {d m p slotIdx : UInt64}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (pf : PFrame d m p) (hi : slotIdx.toNat < 8)
    (c : Ctx s0 s d m p (legPtrAt p slotIdx) D M H L)
    (hAct : L.active ≠ 0) (hMid : L.marketId = M.marketId)
    (hFirst0 : ∀ j : UInt64, j.toNat < slotIdx.toNat → ¬ LegMatch s0 p M.marketId j) :
    findLegLoop p M.marketId 0 s = .ok slotIdx s :=
  findLegLoop_go p M.marketId slotIdx 0 s hi (Nat.zero_le _) ⟨c.rl ▸ hAct, c.rl ▸ hMid⟩ fun j hj hm =>
    hFirst0 j hj (by
      have hEq := Ctx.other_leg (i := slotIdx) (j := j) pf hi (by omega)
        (fun h => Nat.lt_irrefl _ (h ▸ hj)) c
      exact ⟨hEq ▸ hm.1, hEq ▸ hm.2⟩)

end Percolator.Verify.ClearDeadLegDslSpec

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.ClearDeadLegDslSpec."
