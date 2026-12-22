import LeanSVM.Verify.SymExec
import LeanSVM.Verify.Hygiene
import Percolator.Core.TradeAndLiqOps
import Percolator.Verify.AbstractKernelSpecs

/-!
# Percolator.Verify.ClaimResolvedDslSpec

Compact, kernel-pure verification leaf for the `#128` declarative `VerifiedHandlerNEv 3`
specification of Op 17 (`IxOp.claimResolved`, `Core.Impl.claimPayoutHandler`):
- `claimPayout_bounded` & `claimPayout_safe`
- `findLegIdx3_run_iff`: exact equivalence between `Impl.findLegIdx3` and `Kernels.findLegLoop`
- `claimPayout_run_backward`: general `SvmState` backward extractor (reused by
  `AbstractTradeAndLiqSpecs`, `PromiseCoreWaveHandlersTrade`, and `Core/Proofs/WindDown`)
-/
namespace Percolator.Verify.ClaimResolvedDslSpec

open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslBranch LeanSVM.Verify.DslLoop
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.SymExec LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Kernels
open Percolator.Core.TradeAndLiqOps

/-! ### 1. `VerifiedHandlerNEv` Boundedness & Safety -/

private theorem leg_off_toNat (i off : UInt64) (hi : i.toNat < 8) (hOff : off.toNat ≤ 104) :
    (PflOff.headerSize + i * Leg.size + off).toNat = 144 + i.toNat * 104 + off.toNat := by
  have h1 : PflOff.headerSize.toNat = 144 := rfl
  have h2 : Leg.size.toNat = 104 := rfl
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, h1, h2]
  have hM : i.toNat * 104 < 2 ^ 64 := by omega
  have hA1 : 144 + i.toNat * 104 < 2 ^ 64 := by omega
  have hA2 : 144 + i.toNat * 104 + off.toNat < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hM, Nat.mod_eq_of_lt hA1, Nat.mod_eq_of_lt hA2]

private theorem leg_field_fit (slotIdx off : UInt64) (w : Nat) (hSlot : slotIdx.toNat < 8)
    (hOff : off.toNat + w ≤ Leg.size.toNat) :
    (slotIdx * Leg.size + (PflOff.headerSize + off)).toNat + w ≤ PflOff.size.toNat := by
  have hPfl : PflOff.size.toNat = 976 := rfl
  have hHdr : PflOff.headerSize.toNat = 144 := rfl
  have hStr : Leg.size.toNat = 104 := rfl
  rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_add, hHdr, hStr]
  have hMul : slotIdx.toNat * 104 < 2 ^ 64 := by omega
  have hAddC : 144 + off.toNat < 2 ^ 64 := by omega
  have hTot : slotIdx.toNat * 104 + (144 + off.toNat) < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hMul, Nat.mod_eq_of_lt hAddC, Nat.mod_eq_of_lt hTot]
  omega

private theorem matchLegAt_bounded (mid i : UInt64) (hi : i.toNat < 8) (x : Query.Inputs (Fin 3))
    (hP : portfolioSpec.Sat x 2) :
    (matchLegAt mid i).bounded x := by
  have hAct : (PflOff.headerSize + i * Leg.size + Leg.activeOff).toNat + 1 ≤
      (portfolioSpec (ι := Fin 3)).minSize.toNat := by
    rw [leg_off_toNat i Leg.activeOff hi (by decide)]
    have : Leg.activeOff.toNat = 0 := rfl
    have : (portfolioSpec (ι := Fin 3)).minSize.toNat = 976 := rfl
    omega
  refine ⟨hP.fits (by decide) hAct, fun act _ => ?_⟩
  simp only [Query.branch]
  cases (act != 0) with
  | false => trivial
  | true =>
    have hMid : (PflOff.headerSize + i * Leg.size + Leg.marketIdOff).toNat + 8 ≤
        (portfolioSpec (ι := Fin 3)).minSize.toNat := by
      rw [leg_off_toNat i Leg.marketIdOff hi (by decide)]
      have : Leg.marketIdOff.toNat = 8 := rfl
      have : (portfolioSpec (ι := Fin 3)).minSize.toNat = 976 := rfl
      omega
    exact ⟨hP.fits (by decide) hMid, fun _ _ => trivial⟩

private theorem findLegIdx3_eval_lt (mid : UInt64) (x : Query.Inputs (Fin 3)) (slotIdx : UInt64)
    (h : (findLegIdx3 mid).eval x = .ok slotIdx) : slotIdx.toNat < 8 := by
  have hGo : ∀ (l : List UInt64), (∀ j ∈ l, j.toNat < 8) →
      (findMapList (matchLegAt mid) id (queryFail PErr.legNotFound) l).eval x = .ok slotIdx →
      slotIdx.toNat < 8 := by
    intro l hl hEv
    induction l with
    | nil => simp [findMapList, queryFail] at hEv
    | cons a t ih =>
      simp only [findMapList, Bind.bind, Query.bind, Except.bind] at hEv
      cases hM : (matchLegAt mid a).eval x with
      | error e => simp [hM] at hEv
      | ok b =>
        rw [hM] at hEv
        cases b with
        | true =>
          simp only [Query.branch, ↓reduceIte, Query.pure, Except.ok.injEq] at hEv
          rw [← hEv]
          exact hl a (List.mem_cons_self)
        | false =>
          simp only [Query.branch, Bool.false_eq_true, ↓reduceIte] at hEv
          exact ih (fun j hj => hl j (List.mem_cons_of_mem a hj)) hEv
  refine hGo [0, 1, 2, 3, 4, 5, 6, 7] ?_ h
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem claimPayout_bounded : claimPayoutHandler.toUpdateNEv.Bounded := by
  refine claimPayoutHandler.bounded ?_ ?_
  · intro q hq
    simp only [claimPayoutHandler, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals decide
  · intro x _ hSat _
    have hD := hSat (0, adminDexSpec) (by simp [claimPayoutHandler])
    have hM := hSat (1, marketSpec) (by simp [claimPayoutHandler])
    have hP := hSat (2, portfolioSpec) (by simp [claimPayoutHandler])
    refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
      ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
      ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
      ⟨⟨hM.fits (by decide) (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ =>
      ⟨⟨hP.fits (by decide) (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ =>
      ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ =>
      ⟨hM.fits (by decide) (by decide), fun mid _ =>
      ⟨findMapList_bounded (matchLegAt mid) id (queryFail PErr.legNotFound)
          [0, 1, 2, 3, 4, 5, 6, 7] x (fun j hj => by
            have hj8 : j.toNat < 8 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
              rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals decide
            exact matchLegAt_bounded mid j hj8 x hP) trivial, fun slotIdx hSlotEv => by
        have hLt := findLegIdx3_eval_lt mid x slotIdx hSlotEv
        refine ⟨⟨hP.fits (by decide) (leg_field_fit slotIdx Leg.marketOff 32 hLt (by decide)), trivial⟩,
          fun _ _ => ⟨trivial, fun _ _ =>
          ⟨hP.fits (by decide) (leg_field_fit slotIdx Leg.sideOff 1 hLt (by decide)),
          fun _ _ => ⟨trivial, fun _ _ =>
          ⟨hP.fits (by decide) (leg_field_fit slotIdx Leg.rawBasisOff 8 hLt (by decide)),
          fun _ _ => ⟨trivial, fun _ _ =>
          ⟨hP.fits (by decide) (leg_field_fit slotIdx Leg.posPnlOff 8 hLt (by decide)),
          fun _ _ => ⟨hM.fits (by decide) (by decide),
          fun _ _ => ⟨hM.fits (by decide) (by decide),
          fun _ _ => ⟨trivial, fun _ _ =>
          ⟨hM.fits (by decide) (by decide),
          fun _ _ => ⟨hM.fits (by decide) (by decide),
          fun _ _ => ⟨hD.fits (by decide) (by decide),
          fun _ _ => ⟨hD.fits (by decide) (by decide),
          fun _ _ => ⟨hP.fits (by decide) (by decide),
          fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem claimPayout_safe : claimPayoutHandler.toUpdateNEv.Safe := by
  let tSpecs : Fin 3 → AccountSpec (Fin 3) := fun
    | ⟨0, _⟩ => adminDexSpec
    | ⟨1, _⟩ => marketSpec
    | ⟨2, _⟩ => portfolioSpec
  refine claimPayoutHandler.safe (tSpecs := tSpecs) ?_ ?_ ?_ ?_ ?_
  · intro i j hij
    rcases i with ⟨iv, hiv⟩
    rcases j with ⟨jv, hjv⟩
    have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    have hj : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
    rcases hi with rfl | rfl | rfl
    all_goals rcases hj with rfl | rfl | rfl
    all_goals simp [claimPayoutHandler] at hij ⊢
  · intro i
    rcases i with ⟨iv, hiv⟩
    have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    rcases hi with rfl | rfl | rfl
    all_goals simp [claimPayoutHandler, tSpecs]
  · intro i
    rcases i with ⟨iv, hiv⟩
    have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    rcases hi with rfl | rfl | rfl
    all_goals rfl
  · intro i
    rcases i with ⟨iv, hiv⟩
    have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    rcases hi with rfl | rfl | rfl
    all_goals rfl
  · intro x a slot b _ _ _ hRd _ i
    rcases a with ⟨⟨lb, posPnl, resNum, resDen⟩, ⟨rPool, totPnl, dRes, dCap, pCap⟩⟩
    rcases b with ⟨rPool', dRes', pCap', dCap', totPnl'⟩
    rcases i with ⟨iv, hiv⟩
    have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · intro f hf
      simp only [claimPayoutHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_cons,
        List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      all_goals
        dsimp only [tSpecs]
        decide
    · intro f hf
      simp only [claimPayoutHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_cons,
        List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      all_goals
        dsimp only [tSpecs]
        decide
    · have hSlot : ∃ sIdx : UInt64, sIdx.toNat < 8 ∧ lb = sIdx * Leg.size := by
        svm_query_ok [claimPayoutHandler, Query.pure] at hRd
        obtain ⟨_, _, _, _, _, _, sIdx, hFind, _, _, _, hEq⟩ := hRd
        exact ⟨sIdx, findLegIdx3_eval_lt _ x sIdx hFind,
          (Prod.mk.inj (Prod.mk.inj hEq).1).1.symm⟩
      obtain ⟨sIdx, hLt, rfl⟩ := hSlot
      intro f hf
      simp only [claimPayoutHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_cons,
        List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact leg_field_fit sIdx Leg.posPnlOff 8 hLt (by decide)
      · dsimp only [tSpecs]
        decide

/-! ### 2. `findLegIdx3` ↔ `Kernels.findLegLoop` Equivalence -/

private theorem leg_ptr_eq (base i off : UInt64) :
    base + (PflOff.headerSize + i * Leg.size + off) = legPtrAt base i + off := by
  unfold legPtrAt slotAddr PflOff.headerSize
  rw [← UInt64.add_assoc, ← UInt64.add_assoc]

theorem leg_ptr_eq' (base i off : UInt64) :
    base + (i * Leg.size + (PflOff.headerSize + off)) = legPtrAt base i + off := by
  unfold legPtrAt slotAddr PflOff.headerSize
  have h1 : i * Leg.size + (PortfolioHeader.size + off) =
      (PortfolioHeader.size + i * Leg.size) + off := by
    rw [← UInt64.add_assoc, UInt64.add_comm (i * Leg.size) PortfolioHeader.size]
  rw [h1, ← UInt64.add_assoc, ← UInt64.add_assoc]

private theorem matchLegAt_run_iff (mid i : UInt64) (cur : Query.Cursor (Fin 3)) (s : SvmState)
    (b : Bool) (t : SvmState) :
    (matchLegAt mid i).run cur s = .ok b t ↔
      t = s ∧
      b = ((s.readU8 (legPtrAt (cur.slot 2).dataPtr i + Leg.activeOff) != 0) &&
        (s.readU64 (legPtrAt (cur.slot 2).dataPtr i + Leg.marketIdOff) == mid)) := by
  have hAct : (cur.slot 2).dataPtr + (PflOff.headerSize + i * Leg.size + Leg.activeOff) =
      legPtrAt (cur.slot 2).dataPtr i + Leg.activeOff := leg_ptr_eq _ _ _
  have hMid : (cur.slot 2).dataPtr + (PflOff.headerSize + i * Leg.size + Leg.marketIdOff) =
      legPtrAt (cur.slot 2).dataPtr i + Leg.marketIdOff := leg_ptr_eq _ _ _
  simp only [matchLegAt, Bind.bind, Query.bind, Query.byte, Query.word, Query.branch, Query.pure,
    Pure.pure, loadU8, rawLoadU8, loadU64, SolanaM.bind, hAct, hMid]
  cases hA : (s.readU8 (legPtrAt (cur.slot 2).dataPtr i + Leg.activeOff) != 0) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, SolanaM.pure, SvmStep.ok.injEq, eq_comm]
    exact and_comm
  | true =>
    simp only [↓reduceIte, Bool.true_and, rawLoadU64, SolanaM.bind, SolanaM.pure, SvmStep.ok.injEq, eq_comm]
    exact and_comm

theorem findLegIdx3_run_iff (mid : UInt64) (cur : Query.Cursor (Fin 3)) (s : SvmState)
    (slotIdx : UInt64) (t : SvmState) :
    (findLegIdx3 mid).run cur s = .ok slotIdx t ↔
      t = s ∧ slotIdx.toNat < 8 ∧ findLegLoop (cur.slot 2).dataPtr mid 0 s = .ok slotIdx s := by
  have hStep : ∀ (k : Nat) (hk : k ≤ 8),
      (findMapList (matchLegAt mid) id (queryFail PErr.legNotFound)
        ((List.range (8 - k)).map (fun j => UInt64.ofNat (k + j)))).run cur s = .ok slotIdx t ↔
      t = s ∧ slotIdx.toNat < 8 ∧
        findLegLoop (cur.slot 2).dataPtr mid (UInt64.ofNat k) s = .ok slotIdx s := by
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
      have hTail : (List.range r).map ((fun j => UInt64.ofNat (k + j)) ∘ (· + 1)) =
          (List.range (8 - (k + 1))).map (fun j => UInt64.ofNat ((k + 1) + j)) := by
        have hEqR : 8 - (k + 1) = r := by omega
        rw [hEqR]
        apply List.map_congr_left
        intro j _
        simp only [Function.comp_apply]
        congr 1
        omega
      rw [hTail, Nat.add_zero]
      change ((matchLegAt mid (UInt64.ofNat k)).run cur >>= fun a =>
        if a = true then SolanaM.pure (id (UInt64.ofNat k))
        else (findMapList (matchLegAt mid) id (queryFail PErr.legNotFound)
          ((List.range (8 - (k + 1))).map (fun j => UInt64.ofNat ((k + 1) + j)))).run cur) s =
        .ok slotIdx t ↔ _
      rw [bind_ok_iff]
      have hLoop : findLegLoop (cur.slot 2).dataPtr mid (UInt64.ofNat k) s =
          if ((s.readU8 (legPtrAt (cur.slot 2).dataPtr (UInt64.ofNat k) + Leg.activeOff) != 0) &&
              (s.readU64 (legPtrAt (cur.slot 2).dataPtr (UInt64.ofNat k) + Leg.marketIdOff) == mid)) = true
          then .ok (UInt64.ofNat k) s
          else findLegLoop (cur.slot 2).dataPtr mid (UInt64.ofNat (k + 1)) s := by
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
        cases hA : (s.readU8 (legPtrAt (cur.slot 2).dataPtr (UInt64.ofNat k) + Leg.activeOff) != 0) with
        | false => simp
        | true =>
          cases hM : (s.readU64 (legPtrAt (cur.slot 2).dataPtr (UInt64.ofNat k) + Leg.marketIdOff) == mid) with
          | false => simp [rawLoadU64, SolanaM.bind, hM]
          | true => simp [rawLoadU64, SolanaM.bind, SolanaM.pure, hM]
      rw [hLoop]
      constructor
      · rintro ⟨b, s1, hMatch, hNext⟩
        obtain ⟨hS1, hB⟩ := (matchLegAt_run_iff mid (UInt64.ofNat k) cur s b s1).mp hMatch
        rw [hS1, hB] at hNext
        cases hCond : ((s.readU8 (legPtrAt (cur.slot 2).dataPtr (UInt64.ofNat k) + Leg.activeOff) != 0) &&
            (s.readU64 (legPtrAt (cur.slot 2).dataPtr (UInt64.ofNat k) + Leg.marketIdOff) == mid)) with
        | true =>
          simp only [hCond, ↓reduceIte, SolanaM.pure, id_eq, SvmStep.ok.injEq] at hNext
          simp only [↓reduceIte]
          rcases hNext with ⟨rfl, rfl⟩
          refine ⟨rfl, ?_, rfl⟩
          have hLt64 : k < 2 ^ 64 := by omega
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt64]
          exact hkr
        | false =>
          simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hNext ⊢
          rw [show 8 - (k + 1) = r by omega] at hNext
          exact (ih (k + 1) (by omega) (by omega)).mp hNext
      · rintro ⟨hT, hLt, hFl⟩
        rw [hT]
        refine ⟨((s.readU8 (legPtrAt (cur.slot 2).dataPtr (UInt64.ofNat k) + Leg.activeOff) != 0) &&
            (s.readU64 (legPtrAt (cur.slot 2).dataPtr (UInt64.ofNat k) + Leg.marketIdOff) == mid)),
          s, (matchLegAt_run_iff mid (UInt64.ofNat k) cur s _ s).mpr ⟨rfl, rfl⟩, ?_⟩
        cases hCond : ((s.readU8 (legPtrAt (cur.slot 2).dataPtr (UInt64.ofNat k) + Leg.activeOff) != 0) &&
            (s.readU64 (legPtrAt (cur.slot 2).dataPtr (UInt64.ofNat k) + Leg.marketIdOff) == mid)) with
        | true =>
          simp only [hCond, ↓reduceIte, SolanaM.pure, id_eq] at hFl ⊢
          exact hFl
        | false =>
          simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hFl ⊢
          rw [show 8 - (k + 1) = r by omega]
          have hStep := (ih (k + 1) (by omega) (by omega)).mpr ⟨hT, hLt, hFl⟩
          rwa [hT] at hStep
  exact hStep 0 (by decide)

/-! ### 3. General `SvmState` Backward Extractor for `claimPayoutHandler` -/

private theorem check_run_iff {p : Bool} {e : UInt64} {s t : SvmState} {u : Unit} :
    SolanaM.require p e s = SvmStep.ok u t ↔ p = true ∧ t = s := by
  unfold SolanaM.require
  cases p with
  | false => simp [SolanaM.fail]
  | true => simp [SolanaM.pure, eq_comm]

private theorem sub64_run_ok {a b v : UInt64} {s t : SvmState}
    (h : (checkedSub64 a b) s = SvmStep.ok v t) : b ≤ a ∧ v = a - b ∧ t = s := by
  unfold checkedSub64 at h
  obtain ⟨hReq, h⟩ := Verify.bind_require_ok h
  cases h
  exact ⟨of_decide_eq_true hReq, rfl, rfl⟩

private theorem add64_run_ok {a b v : UInt64} {s t : SvmState}
    (h : (checkedAdd64 a b) s = SvmStep.ok v t) : a.toNat + b.toNat < 2 ^ 64 ∧ v = a + b ∧ t = s := by
  unfold checkedAdd64 at h
  obtain ⟨hReq, h⟩ := Verify.bind_require_ok h
  cases h
  have hGe : a ≤ a + b := of_decide_eq_true hReq
  have hSum : a.toNat + b.toNat < 2 ^ 64 := by
    by_cases hOv : a.toNat + b.toNat < 2 ^ 64
    · exact hOv
    · exfalso
      have hGe2 : 2 ^ 64 ≤ a.toNat + b.toNat := Nat.not_lt.mp hOv
      have hbLt : b.toNat < 2 ^ 64 := b.toBitVec.isLt
      have haLt : a.toNat < 2 ^ 64 := a.toBitVec.isLt
      have hAdd : (a + b).toNat = a.toNat + b.toNat - 2 ^ 64 := by
        rw [UInt64.toNat_add, Nat.mod_eq_sub_mod hGe2, Nat.mod_eq_of_lt (by omega)]
      have hLe : a.toNat ≤ (a + b).toNat := UInt64.le_iff_toNat_le.mp hGe
      omega
  exact ⟨hSum, rfl, rfl⟩

private abbrev mkProgSpec {ι : Type} (sz : UInt64) (mg : UInt32) (errT : UInt64) : AccountSpec ι :=
  { writable := true
    owner    := .program
    minSize  := sz
    tag      := some (0, mg)
    errTag   := errT }

private theorem progSpec_check_ok {ι : Type} {l : Nat} (i : ι) (sz : UInt64) (mg : UInt32) (errT : UInt64)
    (hSzPos : sz > 0) (cur : Query.Cursor ι) (s t : SvmState)
    (h : ((mkProgSpec sz mg errT).check (l := l) i).run cur s = SvmStep.ok () t) :
    t = s ∧
    s.readU8 (cur.slot i + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (cur.slot i).ownerPtr = readPubkey s cur.pid ∧
    sz ≤ s.readU64 (cur.slot i + ABI.accDataLenOffset) ∧
    s.readU32 ((cur.slot i).dataPtr + 0) = mg := by
  simp only [AccountSpec.check, hSzPos, ↓reduceIte, Bool.false_eq_true] at h
  have hUnf :
      ((Query.writable (l := l) i >>= fun b => Query.check b Err.invalidAccountData) >>= fun _ =>
       (Pure.pure () : Query ι l Unit) >>= fun _ =>
       (Query.same (l := l) (.owner i) .program >>= fun b => Query.check b Err.illegalOwner) >>= fun _ =>
       (Query.size (l := l) i >>= fun v => Query.check (v >= sz) Err.invalidAccountData) >>= fun _ =>
       (Pure.pure () : Query ι l Unit) >>= fun _ =>
       (Query.tag (l := l) i 0 >>= fun tg => Query.check (tg == mg) errT)).run cur s =
      (do
        let _ ← (do let b ← AccountView.isWritable (cur.slot i)
                    SolanaM.require b Err.invalidAccountData)
        let _ ← SolanaM.pure ()
        let _ ← (do let b ← pubkeyEq (cur.slot i).ownerPtr cur.pid
                    SolanaM.require b Err.illegalOwner)
        let _ ← (do let v ← AccountView.dataLen (cur.slot i)
                    SolanaM.require (v >= sz) Err.invalidAccountData)
        let _ ← SolanaM.pure ()
        let tg ← loadU32 (cur.slot i).dataPtr 0
        SolanaM.require (tg == mg) errT) s := rfl
  rw [hUnf] at h
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨bW, s1a, hW, h1⟩ := (bind_ok_iff ..).mp h1
  have hW' : bW = (s.readU8 (cur.slot i + ABI.accIsWritableOffset) != 0) ∧ s1a = s := by
    simp only [AccountView.isWritable, rawLoadU8, Bind.bind, SolanaM.bind, Pure.pure,
      SolanaM.pure, SvmStep.ok.injEq] at hW
    exact ⟨hW.1.symm, hW.2.symm⟩
  rw [hW'.1, hW'.2] at h1
  obtain ⟨hWOk, hS1⟩ := check_run_iff.mp h1
  rw [hS1] at h
  obtain ⟨_, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  have hS2 : s2 = s := (SvmStep.ok.inj h2).2.symm
  rw [hS2] at h
  obtain ⟨_, s3, h3, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨bO, s3a, hO, h3⟩ := (bind_ok_iff ..).mp h3
  obtain ⟨hBO, hS3a⟩ := (pubkeyEq_ok_iff ..).mp hO
  rw [hBO, hS3a] at h3
  obtain ⟨hOOk, hS3⟩ := check_run_iff.mp h3
  rw [hS3] at h
  obtain ⟨_, s4, h4, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨szR, s4a, hSz, h4⟩ := (bind_ok_iff ..).mp h4
  simp only [AccountView.dataLen, rawLoadU64, SvmStep.ok.injEq] at hSz
  rw [← hSz.1, ← hSz.2] at h4
  obtain ⟨hSzOk, hS4⟩ := check_run_iff.mp h4
  rw [hS4] at h
  obtain ⟨_, s5, h5, h⟩ := (bind_ok_iff ..).mp h
  have hS5 : s5 = s := (SvmStep.ok.inj h5).2.symm
  rw [hS5] at h
  obtain ⟨tg, s6, hTg, h⟩ := (bind_ok_iff ..).mp h
  simp only [loadU32, rawLoadU32, SvmStep.ok.injEq] at hTg
  rw [← hTg.1, ← hTg.2] at h
  obtain ⟨hTgOk, hT⟩ := check_run_iff.mp h
  exact ⟨hT, by simpa [bne_iff_ne] using hWOk, of_decide_eq_true hOOk,
    of_decide_eq_true hSzOk, beq_iff_eq.mp hTgOk⟩

private theorem checkDistinct_cons_ok {ι : Type} {l : Nat} (err : UInt64) (i j : ι) (rest : List (ι × ι))
    (cur : Query.Cursor ι) (s t : SvmState)
    (h : (checkDistinct (l := l) err ((i, j) :: rest)).run cur s = SvmStep.ok () t) :
    readPubkey s (cur.slot i).keyPtr ≠ readPubkey s (cur.slot j).keyPtr ∧
    (checkDistinct (l := l) err rest).run cur s = SvmStep.ok () t := by
  have hUnf : (checkDistinct (l := l) err ((i, j) :: rest)).run cur s =
      (do
        let eq ← pubkeyEq (cur.slot i).keyPtr (cur.slot j).keyPtr
        SolanaM.require (!eq) err
        (checkDistinct (l := l) err rest).run cur) s := rfl
  rw [hUnf] at h
  obtain ⟨bEq, s1, hEq, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hBEq, hS1⟩ := (pubkeyEq_ok_iff ..).mp hEq
  rw [hBEq, hS1] at h
  obtain ⟨hNe, h⟩ := Verify.bind_require_ok h
  refine ⟨?_, h⟩
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hNe
  exact hNe

private theorem qCheck_run_ok {ι : Type} {l : Nat} {α : Type} {cur : Query.Cursor ι}
    {p : Bool} {e : UInt64} {q : Unit → Query ι l α} {r : α} {st1 st2 : SvmState}
    (h : (Query.check p e >>= q).run cur st1 = SvmStep.ok r st2) :
    p = true ∧ (q ()).run cur st1 = SvmStep.ok r st2 := Verify.bind_require_ok h

private theorem qSize_run_ok {ι : Type} {l : Nat} {α : Type} {cur : Query.Cursor ι}
    {i : ι} {q : UInt64 → Query ι l α} {r : α} {st1 st2 : SvmState}
    (h : (Query.size i >>= q).run cur st1 = SvmStep.ok r st2) :
    (q (st1.readU64 (cur.slot i + ABI.accDataLenOffset))).run cur st1 = SvmStep.ok r st2 := by
  obtain ⟨v, st', h1, h2⟩ := (bind_ok_iff ..).mp h
  simp only [Query.size, AccountView.dataLen, rawLoadU64, SvmStep.ok.injEq] at h1
  rw [← h1.1, ← h1.2] at h2
  exact h2

private theorem qSame_run_ok {ι : Type} {l : Nat} {α : Type} {cur : Query.Cursor ι}
    {k1 k2 : Query.Key ι} {q : Bool → Query ι l α} {r : α} {st1 st2 : SvmState}
    (h : (Query.same k1 k2 >>= q).run cur st1 = SvmStep.ok r st2) :
    (q (decide (readPubkey st1 (k1.ptr cur) = readPubkey st1 (k2.ptr cur)))).run cur st1 = SvmStep.ok r st2 := by
  obtain ⟨v, st', h1, h2⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hv, hst⟩ := (pubkeyEq_ok_iff ..).mp h1
  rw [hv, hst] at h2
  exact h2

private theorem qByte_run_ok {ι : Type} {l : Nat} {α : Type} {cur : Query.Cursor ι}
    {i : ι} {off : UInt64} {q : UInt8 → Query ι l α} {r : α} {st1 st2 : SvmState}
    (h : (Query.byte i off >>= q).run cur st1 = SvmStep.ok r st2) :
    (q (st1.readU8 ((cur.slot i).dataPtr + off))).run cur st1 = SvmStep.ok r st2 := by
  obtain ⟨v, st', h1, h2⟩ := (bind_ok_iff ..).mp h
  simp only [Query.byte, loadU8, rawLoadU8, SvmStep.ok.injEq] at h1
  rw [← h1.1, ← h1.2] at h2
  exact h2

private theorem qWord_run_ok {ι : Type} {l : Nat} {α : Type} {cur : Query.Cursor ι}
    {i : ι} {off : UInt64} {q : UInt64 → Query ι l α} {r : α} {st1 st2 : SvmState}
    (h : (Query.word i off >>= q).run cur st1 = SvmStep.ok r st2) :
    (q (st1.readU64 ((cur.slot i).dataPtr + off))).run cur st1 = SvmStep.ok r st2 := by
  obtain ⟨v, st', h1, h2⟩ := (bind_ok_iff ..).mp h
  simp only [Query.word, loadU64, rawLoadU64, SvmStep.ok.injEq] at h1
  rw [← h1.1, ← h1.2] at h2
  exact h2

private theorem qPure_run_ok {ι : Type} {l : Nat} {α β : Type} {cur : Query.Cursor ι}
    {v : α} {q : α → Query ι l β} {r : β} {st1 st2 : SvmState}
    (h : (Query.pure v >>= q).run cur st1 = SvmStep.ok r st2) :
    (q v).run cur st1 = SvmStep.ok r st2 := by
  obtain ⟨u, st', h1, h2⟩ := (bind_ok_iff ..).mp h
  simp only [Query.pure, Pure.pure, SolanaM.pure, SvmStep.ok.injEq] at h1
  rw [← h1.1, ← h1.2] at h2
  exact h2

private theorem claimPayout_specs_ok {dex mkt pfl : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    {s s2 s3 : SvmState}
    (hSp : (checkSpecs (l := 1) claimPayoutHandler.specs).run ⟨slot3 dex mkt pfl, ix, pid⟩ s = SvmStep.ok () s2)
    (hDist : (checkDistinct (l := 1) claimPayoutHandler.errAlias claimPayoutHandler.distinct).run
      ⟨slot3 dex mkt pfl, ix, pid⟩ s2 = SvmStep.ok () s3) :
    s3 = s ∧
    s.readU8 (dex + ABI.accIsWritableOffset) ≠ 0 ∧
    s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0 ∧
    s.readU8 (pfl + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s dex.ownerPtr = readPubkey s pid ∧
    readPubkey s mkt.ownerPtr = readPubkey s pid ∧
    readPubkey s pfl.ownerPtr = readPubkey s pid ∧
    (Dex.read s dex.dataPtr).magic = MAGIC_DEX ∧
    (Market.read s mkt.dataPtr).magic = MAGIC_MARKET ∧
    (PortfolioHeader.read s pfl.dataPtr).magic = MAGIC_PORTFOLIO ∧
    readPubkey s dex.keyPtr ≠ readPubkey s mkt.keyPtr ∧
    readPubkey s dex.keyPtr ≠ readPubkey s pfl.keyPtr ∧
    readPubkey s mkt.keyPtr ≠ readPubkey s pfl.keyPtr := by
  let cur : Query.Cursor (Fin 3) := ⟨slot3 dex mkt pfl, ix, pid⟩
  have hSpUnf : (checkSpecs (l := 1) claimPayoutHandler.specs).run cur s =
      (do
        let _ ← (mkProgSpec Dex.size MAGIC_DEX PErr.invalidMagic).check (l := 1) 0 |>.run cur
        let _ ← (mkProgSpec Market.size MAGIC_MARKET PErr.invalidMagic).check (l := 1) 1 |>.run cur
        let _ ← (mkProgSpec PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic).check (l := 1) 2 |>.run cur
        SolanaM.pure ()) s := rfl
  rw [hSpUnf] at hSp
  obtain ⟨_, s2a, hSp0, hSp⟩ := (bind_ok_iff ..).mp hSp
  obtain ⟨hS2a, hWrD, hOwnD, _, hMagD⟩ :=
    progSpec_check_ok 0 Dex.size MAGIC_DEX PErr.invalidMagic (by decide) cur s s2a hSp0
  rw [hS2a] at hSp
  obtain ⟨_, s2b, hSp1, hSp⟩ := (bind_ok_iff ..).mp hSp
  obtain ⟨hS2b, hWrM, hOwnM, _, hMagM⟩ :=
    progSpec_check_ok 1 Market.size MAGIC_MARKET PErr.invalidMagic (by decide) cur s s2b hSp1
  rw [hS2b] at hSp
  obtain ⟨_, s2c, hSp2, hSp⟩ := (bind_ok_iff ..).mp hSp
  obtain ⟨hS2c, hWrP, hOwnP, _, hMagP⟩ :=
    progSpec_check_ok 2 PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic (by decide) cur s s2c hSp2
  rw [hS2c] at hSp
  have hS2 : s2 = s := (SvmStep.ok.inj hSp).2.symm
  rw [hS2] at hDist
  obtain ⟨hNe01, hDist⟩ := checkDistinct_cons_ok PErr.aliasedAccounts 0 1 [(0, 2), (1, 2)] cur s s3 hDist
  obtain ⟨hNe02, hDist⟩ := checkDistinct_cons_ok PErr.aliasedAccounts 0 2 [(1, 2)] cur s s3 hDist
  obtain ⟨hNe12, hDist⟩ := checkDistinct_cons_ok PErr.aliasedAccounts 1 2 [] cur s s3 hDist
  exact ⟨(SvmStep.ok.inj hDist).2.symm, hWrD, hWrM, hWrP, hOwnD, hOwnM, hOwnP,
    hMagD, hMagM, hMagP, hNe01, hNe02, hNe12⟩

private theorem claimPayout_tail_ok {dex mkt pfl : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    {s s1 : SvmState} {slotIdx : UInt64} {a : ClaimRead}
    (hRd : (do
      let lb := slotIdx * Leg.size
      Query.check (← Query.same (.field 2 (lb + (PflOff.headerSize + Leg.marketOff))) (.account 1)) PErr.marketMismatch
      Query.check ((← Query.byte 2 (lb + (PflOff.headerSize + Leg.sideOff))) == SIDE_FLAT) PErr.nonzeroOi
      Query.check ((← Query.word 2 (lb + (PflOff.headerSize + Leg.rawBasisOff))) == 0) PErr.nonzeroOi
      let x ← Query.pure (lb, ← Query.word 2 (lb + (PflOff.headerSize + Leg.posPnlOff)),
        ← Query.word 1 Market.resolvedNumOff, ← Query.word 1 Market.resolvedDenOff)
      let y ← Query.pure (← Query.word 1 Market.realizedPoolOff, ← Query.word 1 Market.totalPosPnlOff,
        ← Query.word 0 Dex.totalResidualOff, ← Query.word 0 Dex.totalCapitalOff,
        ← Query.word 2 PortfolioHeader.capitalOff)
      Query.pure (x, y) : Query (Fin 3) 1 ClaimRead).run ⟨slot3 dex mkt pfl, ix, pid⟩ s = SvmStep.ok a s1) :
    s1 = s ∧
    let lp := legPtrAt pfl.dataPtr slotIdx
    (Leg.read s lp).market = readPubkey s mkt.keyPtr ∧
    (Leg.read s lp).side = SIDE_FLAT ∧
    (Leg.read s lp).rawBasis = 0 ∧
    a = ((slotIdx * Leg.size, (Leg.read s lp).posPnl,
          (Market.read s mkt.dataPtr).resolvedNum, (Market.read s mkt.dataPtr).resolvedDen),
        ((Market.read s mkt.dataPtr).realizedPool, (Market.read s mkt.dataPtr).totalPosPnl,
          (Dex.read s dex.dataPtr).totalResidual, (Dex.read s dex.dataPtr).totalCapital,
          (PortfolioHeader.read s pfl.dataPtr).capital)) := by
  have hRd := qSame_run_ok hRd
  obtain ⟨hLMEq, hRd⟩ := qCheck_run_ok hRd
  have hRd := qByte_run_ok hRd
  obtain ⟨hLSEq, hRd⟩ := qCheck_run_ok hRd
  have hRd := qWord_run_ok hRd
  obtain ⟨hLREq, hRd⟩ := qCheck_run_ok hRd
  have hRd := qWord_run_ok hRd
  have hRd := qWord_run_ok hRd
  have hRd := qWord_run_ok hRd
  have hRd := qPure_run_ok hRd
  have hRd := qWord_run_ok hRd
  have hRd := qWord_run_ok hRd
  have hRd := qWord_run_ok hRd
  have hRd := qWord_run_ok hRd
  have hRd := qWord_run_ok hRd
  have hRd := qPure_run_ok hRd
  simp only [Query.pure, Pure.pure, SolanaM.pure, SvmStep.ok.injEq] at hRd
  have hPnlPtr : pfl.dataPtr + (slotIdx * Leg.size + (PflOff.headerSize + Leg.posPnlOff)) =
      legPtrAt pfl.dataPtr slotIdx + Leg.posPnlOff := leg_ptr_eq' _ _ _
  have hMktPtr : pfl.dataPtr + (slotIdx * Leg.size + (PflOff.headerSize + Leg.marketOff)) =
      legPtrAt pfl.dataPtr slotIdx + Leg.marketOff := leg_ptr_eq' _ _ _
  have hSidePtr : pfl.dataPtr + (slotIdx * Leg.size + (PflOff.headerSize + Leg.sideOff)) =
      legPtrAt pfl.dataPtr slotIdx + Leg.sideOff := leg_ptr_eq' _ _ _
  have hRawPtr : pfl.dataPtr + (slotIdx * Leg.size + (PflOff.headerSize + Leg.rawBasisOff)) =
      legPtrAt pfl.dataPtr slotIdx + Leg.rawBasisOff := leg_ptr_eq' _ _ _
  simp only [slot3, Query.Key.ptr] at hLMEq hLSEq hLREq hRd
  rw [hMktPtr] at hLMEq
  rw [hSidePtr] at hLSEq
  rw [hRawPtr] at hLREq
  rw [hPnlPtr] at hRd
  exact ⟨hRd.2.symm, of_decide_eq_true hLMEq, beq_iff_eq.mp hLSEq, beq_iff_eq.mp hLREq, hRd.1.symm⟩

private theorem claimPayout_body_ok {dex mkt pfl : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    {s s1 : SvmState} {a : ClaimRead}
    (hRd : claimPayoutHandler.read.run ⟨slot3 dex mkt pfl, ix, pid⟩ s = SvmStep.ok a s1) :
    s1 = s ∧
    s.readU64 (dex + ABI.accDataLenOffset) = Dex.size ∧
    s.readU64 (mkt + ABI.accDataLenOffset) = Market.size ∧
    s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
    (Market.read s mkt.dataPtr).dex = readPubkey s dex.keyPtr ∧
    (PortfolioHeader.read s pfl.dataPtr).dex = readPubkey s dex.keyPtr ∧
    (Market.read s mkt.dataPtr).status = STATUS_RESOLVED ∧
    ∃ slotIdx : UInt64,
      slotIdx.toNat < 8 ∧
      findLegLoop pfl.dataPtr (Market.read s mkt.dataPtr).marketId 0 s = .ok slotIdx s ∧
      let lp := legPtrAt pfl.dataPtr slotIdx
      (Leg.read s lp).market = readPubkey s mkt.keyPtr ∧
      (Leg.read s lp).side = SIDE_FLAT ∧
      (Leg.read s lp).rawBasis = 0 ∧
      a = ((slotIdx * Leg.size, (Leg.read s lp).posPnl,
            (Market.read s mkt.dataPtr).resolvedNum, (Market.read s mkt.dataPtr).resolvedDen),
          ((Market.read s mkt.dataPtr).realizedPool, (Market.read s mkt.dataPtr).totalPosPnl,
            (Dex.read s dex.dataPtr).totalResidual, (Dex.read s dex.dataPtr).totalCapital,
            (PortfolioHeader.read s pfl.dataPtr).capital)) := by
  let cur : Query.Cursor (Fin 3) := ⟨slot3 dex mkt pfl, ix, pid⟩
  unfold claimPayoutHandler at hRd
  dsimp only at hRd
  have hRd := qSize_run_ok hRd
  obtain ⟨hSzDEq, hRd⟩ := qCheck_run_ok hRd
  have hRd := qSize_run_ok hRd
  obtain ⟨hSzMEq, hRd⟩ := qCheck_run_ok hRd
  have hRd := qSize_run_ok hRd
  obtain ⟨hSzPEq, hRd⟩ := qCheck_run_ok hRd
  have hRd := qSame_run_ok hRd
  obtain ⟨hMDEq, hRd⟩ := qCheck_run_ok hRd
  have hRd := qSame_run_ok hRd
  obtain ⟨hPDEq, hRd⟩ := qCheck_run_ok hRd
  have hRd := qByte_run_ok hRd
  obtain ⟨hStEq, hRd⟩ := qCheck_run_ok hRd
  have hRd := qWord_run_ok hRd
  obtain ⟨slotIdx, s3n, hFind, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hS3n, hSlotLt, hFindLoop⟩ := (findLegIdx3_run_iff _ cur s slotIdx s3n).mp hFind
  rw [hS3n] at hRd
  obtain ⟨hS1, hLM, hLS, hLR, hAEq⟩ := claimPayout_tail_ok hRd
  exact ⟨hS1, beq_iff_eq.mp hSzDEq, beq_iff_eq.mp hSzMEq, beq_iff_eq.mp hSzPEq,
    of_decide_eq_true hMDEq, of_decide_eq_true hPDEq, beq_iff_eq.mp hStEq,
    slotIdx, hSlotLt, hFindLoop, hLM, hLS, hLR, hAEq⟩

private theorem claimPayout_compute_ok {dex mkt pfl : AccountView} {slotIdx : UInt64}
    {s post : SvmState}
    (hRest : (do
        let slot ← SolanaM.pure (0 : UInt64)
        let a : ClaimRead := ((slotIdx * Leg.size, (Leg.read s (legPtrAt pfl.dataPtr slotIdx)).posPnl,
              (Market.read s mkt.dataPtr).resolvedNum, (Market.read s mkt.dataPtr).resolvedDen),
            ((Market.read s mkt.dataPtr).realizedPool, (Market.read s mkt.dataPtr).totalPosPnl,
              (Dex.read s dex.dataPtr).totalResidual, (Dex.read s dex.dataPtr).totalCapital,
              (PortfolioHeader.read s pfl.dataPtr).capital))
        let b ← (claimCompute a slot).run
        wordStoresN 3 (fun i => (slot3 dex mkt pfl (id i)).dataPtr)
          (fun i => (claimPayoutHandler.fields i a slot b).words)
          (DeclEvent.silent.emit)) s = SvmStep.ok () post) :
    let lp := legPtrAt pfl.dataPtr slotIdx
    ∃ (sPay : SvmState) (pay : UInt64),
      (if (Market.read s mkt.dataPtr).resolvedDen == 0 || (Leg.read s lp).posPnl == 0
       then SolanaM.pure 0
       else mulDiv64 (Leg.read s lp).posPnl (Market.read s mkt.dataPtr).resolvedNum
              (Market.read s mkt.dataPtr).resolvedDen) s = SvmStep.ok pay sPay ∧
      pay ≤ (Market.read s mkt.dataPtr).realizedPool ∧
      pay ≤ (Dex.read s dex.dataPtr).totalResidual ∧
      (PortfolioHeader.read s pfl.dataPtr).capital.toNat + pay.toNat < 2 ^ 64 ∧
      (Dex.read s dex.dataPtr).totalCapital.toNat + pay.toNat < 2 ^ 64 ∧
      (Leg.read s lp).posPnl ≤ (Market.read s mkt.dataPtr).totalPosPnl ∧
      post =
        (((((sPay.writeU64 (dex.dataPtr + Dex.totalCapitalOff)
              ((Dex.read s dex.dataPtr).totalCapital + pay)).writeU64
            (dex.dataPtr + Dex.totalResidualOff)
              ((Dex.read s dex.dataPtr).totalResidual - pay)).writeU64
          (mkt.dataPtr + Market.totalPosPnlOff)
            ((Market.read s mkt.dataPtr).totalPosPnl - (Leg.read s lp).posPnl)).writeU64
        (mkt.dataPtr + Market.realizedPoolOff)
          ((Market.read s mkt.dataPtr).realizedPool - pay)).writeU64
        (lp + Leg.posPnlOff) 0).writeU64
        (pfl.dataPtr + PortfolioHeader.capitalOff)
          ((PortfolioHeader.read s pfl.dataPtr).capital + pay) := by
  obtain ⟨slot0, s4, hClk, hRest⟩ := (bind_ok_iff ..).mp hRest
  have hS4 : s4 = s := (SvmStep.ok.inj hClk).2.symm
  rw [hS4] at hRest
  obtain ⟨bOut, s5, hCmp, hWr⟩ := (bind_ok_iff ..).mp hRest
  unfold claimCompute at hCmp
  obtain ⟨pay, sPay, hPay, hCmp⟩ := (bind_ok_iff ..).mp hCmp
  obtain ⟨rPool', s5a, hSubR, hCmp⟩ := (bind_ok_iff ..).mp hCmp
  obtain ⟨hPayR, hRP', hS5a⟩ := sub64_run_ok hSubR
  rw [hRP', hS5a] at hCmp
  obtain ⟨dRes', s5b, hSubD, hCmp⟩ := (bind_ok_iff ..).mp hCmp
  obtain ⟨hPayD, hDR', hS5b⟩ := sub64_run_ok hSubD
  rw [hDR', hS5b] at hCmp
  obtain ⟨pCap', s5c, hAddP, hCmp⟩ := (bind_ok_iff ..).mp hCmp
  obtain ⟨hCapP, hPC', hS5c⟩ := add64_run_ok hAddP
  rw [hPC', hS5c] at hCmp
  obtain ⟨dCap', s5d, hAddD, hCmp⟩ := (bind_ok_iff ..).mp hCmp
  obtain ⟨hCapD, hDC', hS5d⟩ := add64_run_ok hAddD
  rw [hDC', hS5d] at hCmp
  obtain ⟨totPnl', s5e, hSubT, hCmp⟩ := (bind_ok_iff ..).mp hCmp
  obtain ⟨hPnlT, hTP', hS5e⟩ := sub64_run_ok hSubT
  rw [hTP', hS5e] at hCmp
  simp only [Pure.pure, Query.Scalar.pure, SolanaM.pure, SvmStep.ok.injEq] at hCmp
  rw [← hCmp.1, ← hCmp.2] at hWr
  have hPay' : (if (Market.read s mkt.dataPtr).resolvedDen == 0 ||
          (Leg.read s (legPtrAt pfl.dataPtr slotIdx)).posPnl == 0
      then SolanaM.pure 0
      else mulDiv64 (Leg.read s (legPtrAt pfl.dataPtr slotIdx)).posPnl
            (Market.read s mkt.dataPtr).resolvedNum (Market.read s mkt.dataPtr).resolvedDen) s =
      SvmStep.ok pay sPay := hPay
  have hPnlPtr : pfl.dataPtr + (slotIdx * Leg.size + (PflOff.headerSize + Leg.posPnlOff)) =
      legPtrAt pfl.dataPtr slotIdx + Leg.posPnlOff := leg_ptr_eq' _ _ _
  have hWrEq : post =
      (((((sPay.writeU64 (dex.dataPtr + Dex.totalCapitalOff)
            ((Dex.read s dex.dataPtr).totalCapital + pay)).writeU64
          (dex.dataPtr + Dex.totalResidualOff)
            ((Dex.read s dex.dataPtr).totalResidual - pay)).writeU64
        (mkt.dataPtr + Market.totalPosPnlOff)
          ((Market.read s mkt.dataPtr).totalPosPnl - (Leg.read s (legPtrAt pfl.dataPtr slotIdx)).posPnl)).writeU64
      (mkt.dataPtr + Market.realizedPoolOff)
        ((Market.read s mkt.dataPtr).realizedPool - pay)).writeU64
      (pfl.dataPtr + (slotIdx * Leg.size + (PflOff.headerSize + Leg.posPnlOff))) 0).writeU64
      (pfl.dataPtr + PortfolioHeader.capitalOff)
        ((PortfolioHeader.read s pfl.dataPtr).capital + pay) := by
    simp only [claimPayoutHandler, wordStoresN, wordStores, DeclEvent.emit, DeclEvent.silent,
      LeanSVM.Writes.put, LeanSVM.Writes.nil, storeU64, rawStoreU64,
      Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SvmStep.ok.injEq,
      slot3, id_eq, Fin.succ, Fin.val_zero] at hWr
    exact hWr.2.symm
  rw [hPnlPtr] at hWrEq
  exact ⟨sPay, pay, hPay', hPayR, hPayD, hCapP, hCapD, hPnlT, hWrEq⟩

/-- Backward extraction of `claimPayoutHandler.run (SolanaM.pure 0)` on an arbitrary `SvmState`. -/
theorem claimPayout_run_backward {dex mkt pfl : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    {s post : SvmState}
    (h : claimPayoutHandler.run (SolanaM.pure 0) ⟨slot3 dex mkt pfl, ix, pid⟩ s = .ok () post) :
    1 ≤ ix.len.toNat ∧
    s.readU8 (dex + ABI.accIsWritableOffset) ≠ 0 ∧
    s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0 ∧
    s.readU8 (pfl + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s dex.ownerPtr = readPubkey s pid ∧
    readPubkey s mkt.ownerPtr = readPubkey s pid ∧
    readPubkey s pfl.ownerPtr = readPubkey s pid ∧
    s.readU64 (dex + ABI.accDataLenOffset) = Dex.size ∧
    s.readU64 (mkt + ABI.accDataLenOffset) = Market.size ∧
    s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
    (Dex.read s dex.dataPtr).magic = MAGIC_DEX ∧
    (Market.read s mkt.dataPtr).magic = MAGIC_MARKET ∧
    (PortfolioHeader.read s pfl.dataPtr).magic = MAGIC_PORTFOLIO ∧
    readPubkey s dex.keyPtr ≠ readPubkey s mkt.keyPtr ∧
    readPubkey s dex.keyPtr ≠ readPubkey s pfl.keyPtr ∧
    readPubkey s mkt.keyPtr ≠ readPubkey s pfl.keyPtr ∧
    (Market.read s mkt.dataPtr).dex = readPubkey s dex.keyPtr ∧
    (PortfolioHeader.read s pfl.dataPtr).dex = readPubkey s dex.keyPtr ∧
    (Market.read s mkt.dataPtr).status = STATUS_RESOLVED ∧
    ∃ (slotIdx : UInt64) (sPay : SvmState) (pay : UInt64),
      slotIdx.toNat < 8 ∧
      findLegLoop pfl.dataPtr (Market.read s mkt.dataPtr).marketId 0 s = .ok slotIdx s ∧
      let lp := legPtrAt pfl.dataPtr slotIdx
      (Leg.read s lp).market = readPubkey s mkt.keyPtr ∧
      (Leg.read s lp).side = SIDE_FLAT ∧
      (Leg.read s lp).rawBasis = 0 ∧
      (if (Market.read s mkt.dataPtr).resolvedDen == 0 || (Leg.read s lp).posPnl == 0
       then SolanaM.pure 0
       else mulDiv64 (Leg.read s lp).posPnl (Market.read s mkt.dataPtr).resolvedNum
              (Market.read s mkt.dataPtr).resolvedDen) s = SvmStep.ok pay sPay ∧
      pay ≤ (Market.read s mkt.dataPtr).realizedPool ∧
      pay ≤ (Dex.read s dex.dataPtr).totalResidual ∧
      (PortfolioHeader.read s pfl.dataPtr).capital.toNat + pay.toNat < 2 ^ 64 ∧
      (Dex.read s dex.dataPtr).totalCapital.toNat + pay.toNat < 2 ^ 64 ∧
      (Leg.read s lp).posPnl ≤ (Market.read s mkt.dataPtr).totalPosPnl ∧
      post =
        (((((sPay.writeU64 (dex.dataPtr + Dex.totalCapitalOff)
              ((Dex.read s dex.dataPtr).totalCapital + pay)).writeU64
            (dex.dataPtr + Dex.totalResidualOff)
              ((Dex.read s dex.dataPtr).totalResidual - pay)).writeU64
          (mkt.dataPtr + Market.totalPosPnlOff)
            ((Market.read s mkt.dataPtr).totalPosPnl - (Leg.read s lp).posPnl)).writeU64
        (mkt.dataPtr + Market.realizedPoolOff)
          ((Market.read s mkt.dataPtr).realizedPool - pay)).writeU64
        (lp + Leg.posPnlOff) 0).writeU64
        (pfl.dataPtr + PortfolioHeader.capitalOff)
          ((PortfolioHeader.read s pfl.dataPtr).capital + pay) := by
  have hUnf : claimPayoutHandler.run (SolanaM.pure 0) ⟨slot3 dex mkt pfl, ix, pid⟩ s =
      (do
        SolanaM.require (ix.len ≥ 1) Err.invalidInstructionData
        let a ← (guardedRead claimPayoutHandler.specs claimPayoutHandler.errAlias
          claimPayoutHandler.distinct claimPayoutHandler.read).run ⟨slot3 dex mkt pfl, ix, pid⟩
        let slot ← SolanaM.pure (0 : UInt64)
        let b ← (claimCompute a slot).run
        wordStoresN 3 (fun i => (slot3 dex mkt pfl (id i)).dataPtr)
          (fun i => (claimPayoutHandler.fields i a slot b).words)
          (DeclEvent.silent.emit)) s := rfl
  rw [hUnf] at h
  obtain ⟨hIx, h⟩ := Verify.bind_require_ok h
  have hIx1 : 1 ≤ ix.len.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIx)
  obtain ⟨a, s1, hGRd, hRest⟩ := (bind_ok_iff ..).mp h
  unfold guardedRead at hGRd
  obtain ⟨_, s2, hSp, hGRd⟩ := (bind_ok_iff ..).mp hGRd
  obtain ⟨_, s3, hDist, hRd⟩ := (bind_ok_iff ..).mp hGRd
  obtain ⟨hS3, hWrD, hWrM, hWrP, hOwnD, hOwnM, hOwnP, hMagD, hMagM, hMagP, hNe01, hNe02, hNe12⟩ :=
    claimPayout_specs_ok hSp hDist
  rw [hS3] at hRd
  obtain ⟨hS1, hSzD, hSzM, hSzP, hMD, hPD, hSt, slotIdx, hSlotLt, hFindLoop, hLM, hLS, hLR, hAEq⟩ :=
    claimPayout_body_ok hRd
  rw [hS1, hAEq] at hRest
  obtain ⟨sPay, pay, hPay, hPayR, hPayD, hCapP, hCapD, hPnlT, hWrEq⟩ :=
    claimPayout_compute_ok hRest
  exact ⟨hIx1, hWrD, hWrM, hWrP, hOwnD, hOwnM, hOwnP, hSzD, hSzM, hSzP, hMagD, hMagM, hMagP,
    hNe01, hNe02, hNe12, hMD, hPD, hSt, slotIdx, sPay, pay, hSlotLt, hFindLoop,
    hLM, hLS, hLR, hPay, hPayR, hPayD, hCapP, hCapD, hPnlT, hWrEq⟩

open Percolator.Core.Kernels.Specs in
private theorem findLegLoop_congr {pfl mid : UInt64} {s1 s2 : SvmState}
    (hSame : ∀ k : UInt64, k.toNat < 8 →
      (Leg.read s2 (legPtrAt pfl k)).active = (Leg.read s1 (legPtrAt pfl k)).active ∧
      (Leg.read s2 (legPtrAt pfl k)).marketId = (Leg.read s1 (legPtrAt pfl k)).marketId) :
    ∀ k : Nat, k ≤ 8 → findLegLoop pfl mid (UInt64.ofNat k) s2 =
      match findLegLoop pfl mid (UInt64.ofNat k) s1 with
      | .ok v _ => .ok v s2
      | .err e _ => .err e s2 := by
  intro k hk
  induction hRem : 8 - k generalizing k with
  | zero =>
    have hk8 : k = 8 := by omega
    subst hk8
    rw [findLegLoop.eq_def]
    simp only [show UInt64.ofNat 8 ≥ MAX_LEGS by decide, ↓reduceDIte, Pure.pure, SolanaM.pure]
  | succ r ih =>
    have hkr : k < 8 := by omega
    have hLt64 : k < 2 ^ 64 := by omega
    have hK8 : (UInt64.ofNat k).toNat < 8 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt64]
      exact hkr
    have hNotGe : ¬ (UInt64.ofNat k ≥ MAX_LEGS) := by
      intro hGe
      have h1 := UInt64.le_iff_toNat_le.mp hGe
      have : MAX_LEGS.toNat = 8 := rfl
      omega
    have hAdd1 : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := by
      apply UInt64.eq_of_toBitVec_eq
      simp [UInt64.ofNat_add]
    rw [findLegLoop.eq_def]
    simp only [hNotGe, ↓reduceDIte, Leg.get_active, Leg.get_marketId, loadU8, rawLoadU8,
      loadU64, Bind.bind, SolanaM.bind, Pure.pure, hAdd1]
    obtain ⟨hA, hM⟩ := hSame (UInt64.ofNat k) hK8
    simp only [Leg.read] at hA hM
    rw [hA]
    split
    · simp only [rawLoadU64, SolanaM.bind]
      rw [hM]
      split
      · rfl
      · exact ih (k + 1) (by omega) (by omega)
    · exact ih (k + 1) (by omega) (by omega)

open Percolator.Core.Kernels.Specs in
/-- Upgrade `claimPayout_run_backward` under `PFrame` + `StackRoom 8` to an exact `Ctx` transition
    plus preservation of `findLegLoop` (so the trailing `findLegLoop` selects the exact same `slotIdx`). -/
theorem claimPayout_ctx {dex mkt pfl : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    {s sMid : SvmState}
    (h : claimPayoutHandler.run (SolanaM.pure 0) ⟨slot3 dex mkt pfl, ix, pid⟩ s = .ok () sMid)
    (pf : PFrame dex.dataPtr mkt.dataPtr pfl.dataPtr) (room : MathSpecs.StackRoom s 8) :
    let d0 := Dex.read s dex.dataPtr
    let m0 := Market.read s mkt.dataPtr
    let p0 := PortfolioHeader.read s pfl.dataPtr
    ∃ (slotIdx pay : UInt64),
      slotIdx.toNat < 8 ∧
      findLegLoop pfl.dataPtr m0.marketId 0 s = .ok slotIdx s ∧
      let lp := legPtrAt pfl.dataPtr slotIdx
      let l0 := Leg.read s lp
      pay.toNat = (if m0.resolvedDen = 0 then 0 else l0.posPnl.toNat * m0.resolvedNum.toNat / m0.resolvedDen.toNat) ∧
      pay ≤ m0.realizedPool ∧ pay ≤ d0.totalResidual ∧
      p0.capital.toNat + pay.toNat < 2 ^ 64 ∧ d0.totalCapital.toNat + pay.toNat < 2 ^ 64 ∧
      l0.posPnl ≤ m0.totalPosPnl ∧
      Ctx s sMid dex.dataPtr mkt.dataPtr pfl.dataPtr lp
        { d0 with totalCapital := d0.totalCapital + pay, totalResidual := d0.totalResidual - pay }
        { m0 with totalPosPnl := m0.totalPosPnl - l0.posPnl, realizedPool := m0.realizedPool - pay }
        { p0 with capital := p0.capital + pay }
        { l0 with posPnl := 0 } ∧
      findLegLoop pfl.dataPtr m0.marketId 0 sMid = .ok slotIdx sMid := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    slotIdx, sPay, pay, hSlotLt, hFind, _, _, _, hPay, hPayR, hPayD, hCapP, hCapD, hPnlT, hPost⟩ :=
    claimPayout_run_backward h
  have f := pf.leg hSlotLt
  have hPayCtx : pay.toNat = (if (Market.read s mkt.dataPtr).resolvedDen = 0 then 0
        else (Leg.read s (legPtrAt pfl.dataPtr slotIdx)).posPnl.toNat *
          (Market.read s mkt.dataPtr).resolvedNum.toNat / (Market.read s mkt.dataPtr).resolvedDen.toNat) ∧
      Ctx s sPay dex.dataPtr mkt.dataPtr pfl.dataPtr (legPtrAt pfl.dataPtr slotIdx)
        (Dex.read s dex.dataPtr) (Market.read s mkt.dataPtr)
        (PortfolioHeader.read s pfl.dataPtr) (Leg.read s (legPtrAt pfl.dataPtr slotIdx)) := by
    split at hPay
    · rename_i hZ
      simp only [SolanaM.pure, SvmStep.ok.injEq] at hPay
      rcases hPay with ⟨rfl, rfl⟩
      refine ⟨?_, Ctx.init⟩
      rcases (Bool.or_eq_true ..).mp hZ with h0 | h0
      · simp [beq_iff_eq.mp h0]
      · simp [beq_iff_eq.mp h0]
    · rename_i hNZ
      have hDenNe : (Market.read s mkt.dataPtr).resolvedDen ≠ 0 := by
        intro h0
        exact hNZ (by simp [h0])
      refine ⟨?_, Ctx.init.stackOnly f (Specs.mulDiv64_step room hPay).2.2.2.1⟩
      simpa [hDenNe] using (MathAuto.mulDiv64_lift room.1 hPay).2.1
  let d0 := Dex.read s dex.dataPtr
  let m0 := Market.read s mkt.dataPtr
  let p0 := PortfolioHeader.read s pfl.dataPtr
  let lp := legPtrAt pfl.dataPtr slotIdx
  let l0 := Leg.read s lp
  let s1 := sPay.writeU64 (dex.dataPtr + Dex.totalCapitalOff) (d0.totalCapital + pay)
  let s2 := s1.writeU64 (dex.dataPtr + Dex.totalResidualOff) (d0.totalResidual - pay)
  let s3 := s2.writeU64 (mkt.dataPtr + Market.totalPosPnlOff) (m0.totalPosPnl - l0.posPnl)
  let s4 := s3.writeU64 (mkt.dataPtr + Market.realizedPoolOff) (m0.realizedPool - pay)
  let s5 := s4.writeU64 (lp + Leg.posPnlOff) 0
  let s6 := s5.writeU64 (pfl.dataPtr + PortfolioHeader.capitalOff) (p0.capital + pay)
  have h1 := Dex.read_after_set_totalCapital dex.dataPtr (d0.totalCapital + pay) sPay s1 f.vd rfl
  have c1 := hPayCtx.2.wD f (by decide) (by decide) (h1.1.trans (by rw [hPayCtx.2.rd])) h1.2
  have h2 := Dex.read_after_set_totalResidual dex.dataPtr (d0.totalResidual - pay) s1 s2 f.vd rfl
  have c2 := c1.wD f (by decide) (by decide) (h2.1.trans (by rw [c1.rd])) h2.2
  have h3 := Market.read_after_set_totalPosPnl mkt.dataPtr (m0.totalPosPnl - l0.posPnl) s2 s3 f.vm rfl
  have c3 := c2.wM f (by decide) (by decide) (h3.1.trans (by rw [c2.rm])) h3.2
  have h4 := Market.read_after_set_realizedPool mkt.dataPtr (m0.realizedPool - pay) s3 s4 f.vm rfl
  have c4 := c3.wM f (by decide) (by decide) (h4.1.trans (by rw [c3.rm])) h4.2
  have h5 := Leg.read_after_set_posPnl lp 0 s4 s5 f.vl rfl
  have c5 := c4.wL f (by decide) (by decide) (h5.1.trans (by rw [c4.rl])) h5.2
  have h6 := PortfolioHeader.read_after_set_capital pfl.dataPtr (p0.capital + pay) s5 s6 f.vp rfl
  have c6 := c5.wH f (by decide) (by decide) (h6.1.trans (by rw [c5.rh])) h6.2
  have hEqMid : sMid = s6 := hPost
  rw [← hEqMid] at c6
  have hFind2 : findLegLoop pfl.dataPtr m0.marketId 0 sMid = .ok slotIdx sMid := by
    have hCong := findLegLoop_congr (pfl := pfl.dataPtr) (mid := m0.marketId) (s1 := s) (s2 := sMid)
      (fun k hk => by
        by_cases hke : k = slotIdx
        · subst hke
          rw [c6.rl]
          exact ⟨rfl, rfl⟩
        · have hO := c6.other_leg pf hSlotLt hk (Ne.symm hke)
          rw [hO]
          exact ⟨rfl, rfl⟩) 0 (by decide)
    change findLegLoop pfl.dataPtr m0.marketId (UInt64.ofNat 0) sMid = _
    rw [hCong, show findLegLoop pfl.dataPtr m0.marketId (UInt64.ofNat 0) s = .ok slotIdx s from hFind]
  exact ⟨slotIdx, pay, hSlotLt, hFind, hPayCtx.1, hPayR, hPayD, hCapP, hCapD, hPnlT, c6, hFind2⟩

end Percolator.Verify.ClaimResolvedDslSpec

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.ClaimResolvedDslSpec."
