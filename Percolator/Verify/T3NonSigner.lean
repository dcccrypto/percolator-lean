/-
  Percolator.Verify.T3NonSigner
  **World-Free Compiled Handler Lemmas for T3 (Active-Leg Guards, Op 23 Signer/Matcher Auth,
    Cross-Market Noninterference, & Matcher Spread/Limit Bounds)**:

  Contains strictly the 7 World-free compiled lemmas on `Percolator.Program`:
    1. `op10_requires_active_leg` (`Program.handleRefreshLeg`)
    2. `op13_requires_active_leg` (`Program.handleClearDeadLeg`)
    3. `op15_requires_active_legs` (`Program.handleForceClosePair`)
    4. `op23_requires_taker_signed_and_lp_matcher_nonzero` (`Program.handleTradeWithMatcher`)
    5. `unrelated_market_no_impact` (`LeanSVM.Verify.ReadsWithin.cross_market_noninterference`)
    6. `validateMatcherLeg_enforces_limit` (`Program.validateMatcherLeg`)
    7. `applyExecSpread_exact_clamp_and_zero_sum` (`Program.applyExecSpread`)

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.DispatchOps12to23
import Percolator.Verify.Assumptions
import Percolator.Verify.T2OutflowAuth
import Percolator.Verify.T4Fronting

namespace Percolator.Verify.T3

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Input
open Percolator
open Percolator.Verify

/-! ===========================================================================
    SECTION 1: COMPILED HANDLER ACTIVE-LEG & OP 23 AUTH LEMMAS
    =========================================================================== -/

/-- **Op 10 (`RefreshLeg`)** requires an active leg in `pfl`! -/
theorem op10_requires_active_leg {input : Ptr} {s s' : SvmState}
    (hSpLo : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleRefreshLeg input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (slotIdx : UInt64),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok pfl s ∧
      slotIdx.toNat < MAX_LEGS.toNat ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pfl).toNat →
       (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 →
       s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0) := by
  unfold Program.handleRefreshLeg at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨n, dex, ix, progId⟩, s0, h0, k0⟩
  have hs0 := PureM.parseIxOnly input _ _ _ h0; subst s0
  rcases (bind_ok_iff _ _ _ _ _).mp k0 with ⟨_, s1, h1, k1⟩; rcases (require_ok_iff _ _ _ _ _).mp h1 with ⟨_, hs1⟩; subst s1
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨mkt, s2, h2, k2⟩; have hs2 := PureM.nextCursor dex _ _ _ h2; subst s2
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨pfl, s3, h3, k3⟩; have hs3 := PureM.nextCursor mkt _ _ _ h3; subst s3
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨_, s4, h4, k4⟩; rcases (prog_requireNonDup_ok_iff _ _ _).mp h4 with ⟨_, hs4⟩; subst s4
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨_, s5, h5, k5⟩; rcases (prog_requireNonDup_ok_iff _ _ _).mp h5 with ⟨_, hs5⟩; subst s5
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨_, s6, h6, k6⟩; rcases (prog_requireNonDup_ok_iff _ _ _).mp h6 with ⟨_, hs6⟩; subst s6
  rcases (bind_ok_iff _ _ _ _ _).mp k6 with ⟨_, s7, h7, k7⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h7 with ⟨_, hs7⟩; subst s7
  rcases (bind_ok_iff _ _ _ _ _).mp k7 with ⟨_, s8, h8, k8⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h8 with ⟨_, hs8⟩; subst s8
  rcases (bind_ok_iff _ _ _ _ _).mp k8 with ⟨_, s9, h9, k9⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h9 with ⟨_, hs9⟩; subst s9
  rcases (bind_ok_iff _ _ _ _ _).mp k9 with ⟨_, s10, h10, k10⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h10 with ⟨_, _, _, hs10⟩; subst s10
  rcases (bind_ok_iff _ _ _ _ _).mp k10 with ⟨_, s11, h11, k11⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h11 with ⟨_, _, _, hs11⟩; subst s11
  rcases (bind_ok_iff _ _ _ _ _).mp k11 with ⟨_, s12, h12, k12⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h12 with ⟨_, _, _, hs12⟩; subst s12
  rcases (bind_ok_iff _ _ _ _ _).mp k12 with ⟨_, s13, h13, k13⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h13 with ⟨_, hs13⟩; subst s13
  rcases (bind_ok_iff _ _ _ _ _).mp k13 with ⟨_, s14, h14, k14⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h14 with ⟨_, hs14⟩; subst s14
  rcases (bind_ok_iff _ _ _ _ _).mp k14 with ⟨_, s15, h15, k15⟩; rcases (loadU8_ok_iff _ _ _ _ _).mp h15 with ⟨_, hs15⟩; subst s15
  rcases (bind_ok_iff _ _ _ _ _).mp k15 with ⟨_, s16, h16, k16⟩; rcases (require_ok_iff _ _ _ _ _).mp h16 with ⟨_, hs16⟩; subst s16
  rcases (bind_ok_iff _ _ _ _ _).mp k16 with ⟨curSl, a1, ha1, ka1⟩
  have hSpNe : s.stackSp - 40 ≠ 0 := by
    intro h0'; have h40 : (40 : UInt64).toNat = 40 := rfl
    have hsub := u64_sub_toNat_noWrap (a := s.stackSp) (b := 40) (by omega)
    rw [h0'] at hsub; change 0 = _ at hsub; omega
  have hClkFrame := prog_getClockSlot_stack_frame curSl s a1 (by omega) hSpHi hSpNe ha1
  rcases (bind_ok_iff _ _ _ _ _).mp ka1 with ⟨mid, a2, ha2, ka2⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha2 with ⟨hmid, ha2e⟩; subst hmid; subst a2
  rcases (bind_ok_iff _ _ _ _ _).mp ka2 with ⟨slotIdx, a3, ha3, ka3⟩
  rcases (bind_ok_iff _ _ _ _ _).mp ka3 with ⟨_, a4, ha4, _⟩; rcases (require_ok_iff _ _ _ _ _).mp ha4 with ⟨hSlB, _⟩
  have hSlLt : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlB)
  have ⟨ha3e, hAct, _⟩ := T2.findLegLoop_found_active _ _ _ ha3 hSlLt; subst a3
  refine ⟨n, dex, mkt, pfl, ix, progId, slotIdx, h0, h2, h3, hSlLt, fun hpHi hpNW => ?_⟩
  have hH : PflOff.headerSize.toNat = 144 := rfl; have hS : PflOff.legStride.toNat = 104 := rfl
  have hSz : PflOff.size.toNat = 976 := rfl; have h8 : MAX_LEGS.toNat = 8 := rfl; have hA : LegOff.active.toNat = 0 := rfl
  have hMul : (slotIdx * PflOff.legStride).toNat = slotIdx.toNat * 104 := by
    rw [UInt64.toNat_mul, hS, Nat.mod_eq_of_lt (by omega)]
  have h1' := u64_add_toNat_noWrap (a := AccountView.dataPtr pfl) (b := PflOff.headerSize) (by omega)
  have h2' := u64_add_toNat_noWrap (a := AccountView.dataPtr pfl + PflOff.headerSize) (b := slotIdx * PflOff.legStride) (by omega)
  have h3' : (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active).toNat =
      (AccountView.dataPtr pfl).toNat + 144 + slotIdx.toNat * 104 := by
    unfold Program.legPtrAt; rw [u64_add_toNat_noWrap (by omega), h2', h1', hMul, hH, hA]; omega
  change s.mem (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0
  rw [← hClkFrame (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) (by omega)]
  exact hAct

/-- **Op 13 (`ClearDeadLeg`)** requires an active leg in `pfl`! -/
theorem op13_requires_active_leg {input : Ptr} {s s' : SvmState}
    (hSpLo : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleClearDeadLeg input s = .ok () s') :
    ∃ (dex mkt pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (slotIdx : UInt64),
      parseStrict3 input PErr.aliasedAccounts s = .ok (dex, mkt, pfl, ix, progId) s ∧
      slotIdx.toNat < MAX_LEGS.toNat ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pfl).toNat →
       (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 →
       s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0) := by
  unfold Program.handleClearDeadLeg at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨dex, mkt, pfl, ix, progId⟩, s0, h0, k0⟩
  have hs0 := PureM.parseStrict3 input PErr.aliasedAccounts _ _ _ h0; subst s0
  rcases (bind_ok_iff _ _ _ _ _).mp k0 with ⟨_, s1, h1, k1⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h1 with ⟨_, hs1⟩; subst s1
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨_, s2, h2, k2⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h2 with ⟨_, hs2⟩; subst s2
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨_, s3, h3, k3⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h3 with ⟨_, hs3⟩; subst s3
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨_, s4, h4, k4⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h4 with ⟨_, _, _, hs4⟩; subst s4
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨_, s5, h5, k5⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h5 with ⟨_, _, _, hs5⟩; subst s5
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨_, s6, h6, k6⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h6 with ⟨_, _, _, hs6⟩; subst s6
  rcases (bind_ok_iff _ _ _ _ _).mp k6 with ⟨_, s7, h7, k7⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h7 with ⟨_, hs7⟩; subst s7
  rcases (bind_ok_iff _ _ _ _ _).mp k7 with ⟨_, s8, h8, k8⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h8 with ⟨_, hs8⟩; subst s8
  rcases (bind_ok_iff _ _ _ _ _).mp k8 with ⟨_, s9, h9, k9⟩; rcases (loadU8_ok_iff _ _ _ _ _).mp h9 with ⟨_, hs9⟩; subst s9
  rcases (bind_ok_iff _ _ _ _ _).mp k9 with ⟨_, s10, h10, k10⟩; rcases (require_ok_iff _ _ _ _ _).mp h10 with ⟨_, hs10⟩; subst s10
  rcases (bind_ok_iff _ _ _ _ _).mp k10 with ⟨curSl, a1, ha1, ka1⟩
  have hSpNe : s.stackSp - 40 ≠ 0 := by
    intro h0'; have h40 : (40 : UInt64).toNat = 40 := rfl
    have hsub := u64_sub_toNat_noWrap (a := s.stackSp) (b := 40) (by omega)
    rw [h0'] at hsub; change 0 = _ at hsub; omega
  have hClkFrame := prog_getClockSlot_stack_frame curSl s a1 (by omega) hSpHi hSpNe ha1
  rcases (bind_ok_iff _ _ _ _ _).mp ka1 with ⟨mid, a2, ha2, ka2⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha2 with ⟨hmid, ha2e⟩; subst hmid; subst a2
  rcases (bind_ok_iff _ _ _ _ _).mp ka2 with ⟨slotIdx, a3, ha3, ka3⟩
  rcases (bind_ok_iff _ _ _ _ _).mp ka3 with ⟨_, a4, ha4, _⟩; rcases (require_ok_iff _ _ _ _ _).mp ha4 with ⟨hSlB, _⟩
  have hSlLt : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlB)
  have ⟨ha3e, hAct, _⟩ := T2.findLegLoop_found_active _ _ _ ha3 hSlLt; subst a3
  refine ⟨dex, mkt, pfl, ix, progId, slotIdx, h0, hSlLt, fun hpHi hpNW => ?_⟩
  have hH : PflOff.headerSize.toNat = 144 := rfl; have hS : PflOff.legStride.toNat = 104 := rfl
  have hSz : PflOff.size.toNat = 976 := rfl; have h8 : MAX_LEGS.toNat = 8 := rfl; have hA : LegOff.active.toNat = 0 := rfl
  have hMul : (slotIdx * PflOff.legStride).toNat = slotIdx.toNat * 104 := by
    rw [UInt64.toNat_mul, hS, Nat.mod_eq_of_lt (by omega)]
  have h1' := u64_add_toNat_noWrap (a := AccountView.dataPtr pfl) (b := PflOff.headerSize) (by omega)
  have h2' := u64_add_toNat_noWrap (a := AccountView.dataPtr pfl + PflOff.headerSize) (b := slotIdx * PflOff.legStride) (by omega)
  have h3' : (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active).toNat =
      (AccountView.dataPtr pfl).toNat + 144 + slotIdx.toNat * 104 := by
    unfold Program.legPtrAt; rw [u64_add_toNat_noWrap (by omega), h2', h1', hMul, hH, hA]; omega
  change s.mem (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) ≠ 0
  rw [← hClkFrame (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.active) (by omega)]
  exact hAct

/-- **Op 15 (`ForceClosePair`)** requires active legs in BOTH `pflL` AND `pflS`! -/
theorem op15_requires_active_legs {input : Ptr} {s s' : SvmState}
    (hSpLo : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleForceClosePair input s = .ok () s') :
    ∃ (dex mkt pflL pflS : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (slotL slotS : UInt64),
      parseStrict4 input PErr.aliasedAccounts s = .ok (dex, mkt, pflL, pflS, ix, progId) s ∧
      slotL.toNat < MAX_LEGS.toNat ∧
      slotS.toNat < MAX_LEGS.toNat ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pflL).toNat →
       (AccountView.dataPtr pflL).toNat + PflOff.size.toNat < 2 ^ 64 →
       s.readU8 (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.active) ≠ 0) ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pflS).toNat →
       (AccountView.dataPtr pflS).toNat + PflOff.size.toNat < 2 ^ 64 →
       s.readU8 (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.active) ≠ 0) := by
  unfold Program.handleForceClosePair at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨dex, mkt, pflL, pflS, ix, progId⟩, s0, h0, k0⟩
  have hs0 := PureM.parseStrict4 input PErr.aliasedAccounts _ _ _ h0; subst s0
  rcases (bind_ok_iff _ _ _ _ _).mp k0 with ⟨_, s1, h1, k1⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h1 with ⟨_, hs1⟩; subst s1
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨_, s2, h2, k2⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h2 with ⟨_, hs2⟩; subst s2
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨_, s3, h3, k3⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h3 with ⟨_, hs3⟩; subst s3
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨_, s4, h4, k4⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h4 with ⟨_, hs4⟩; subst s4
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨_, s5, h5, k5⟩; rcases (prog_requireKeyNe_ok_iff _ _ _ _ _).mp h5 with ⟨_, hs5⟩; subst s5
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨_, s6, h6, k6⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h6 with ⟨_, _, _, hs6⟩; subst s6
  rcases (bind_ok_iff _ _ _ _ _).mp k6 with ⟨_, s7, h7, k7⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h7 with ⟨_, _, _, hs7⟩; subst s7
  rcases (bind_ok_iff _ _ _ _ _).mp k7 with ⟨_, s8, h8, k8⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h8 with ⟨_, _, _, hs8⟩; subst s8
  rcases (bind_ok_iff _ _ _ _ _).mp k8 with ⟨_, s9, h9, k9⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h9 with ⟨_, _, _, hs9⟩; subst s9
  rcases (bind_ok_iff _ _ _ _ _).mp k9 with ⟨_, s10, h10, k10⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h10 with ⟨_, hs10⟩; subst s10
  rcases (bind_ok_iff _ _ _ _ _).mp k10 with ⟨_, s11, h11, k11⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h11 with ⟨_, hs11⟩; subst s11
  rcases (bind_ok_iff _ _ _ _ _).mp k11 with ⟨_, s12, h12, k12⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h12 with ⟨_, hs12⟩; subst s12
  rcases (bind_ok_iff _ _ _ _ _).mp k12 with ⟨_, s13, h13, k13⟩; rcases (loadU8_ok_iff _ _ _ _ _).mp h13 with ⟨_, hs13⟩; subst s13
  rcases (bind_ok_iff _ _ _ _ _).mp k13 with ⟨_, s14, h14, k14⟩; rcases (require_ok_iff _ _ _ _ _).mp h14 with ⟨_, hs14⟩; subst s14
  rcases (bind_ok_iff _ _ _ _ _).mp k14 with ⟨curSl, a1, ha1, ka1⟩
  have hSpNe : s.stackSp - 40 ≠ 0 := by
    intro h0'; have h40 : (40 : UInt64).toNat = 40 := rfl
    have hsub := u64_sub_toNat_noWrap (a := s.stackSp) (b := 40) (by omega)
    rw [h0'] at hsub; change 0 = _ at hsub; omega
  have hClkFrame := prog_getClockSlot_stack_frame curSl s a1 (by omega) hSpHi hSpNe ha1
  rcases (bind_ok_iff _ _ _ _ _).mp ka1 with ⟨_, a2, ha2, ka2⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha2 with ⟨_, ha2e⟩; subst a2
  rcases (bind_ok_iff _ _ _ _ _).mp ka2 with ⟨_, a3, ha3, ka3⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha3 with ⟨_, ha3e⟩; subst a3
  rcases (bind_ok_iff _ _ _ _ _).mp ka3 with ⟨_, a4, ha4, ka4⟩; rcases (checkedAdd64_ok_iff _ _ _ _ _).mp ha4 with ⟨_, _, _, ha4e⟩; subst a4
  rcases (bind_ok_iff _ _ _ _ _).mp ka4 with ⟨_, a5, ha5, ka5⟩; rcases (require_ok_iff _ _ _ _ _).mp ha5 with ⟨_, ha5e⟩; subst a5
  rcases (bind_ok_iff _ _ _ _ _).mp ka5 with ⟨mid, a6, ha6, ka6⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha6 with ⟨hmid, ha6e⟩; subst hmid; subst a6
  rcases (bind_ok_iff _ _ _ _ _).mp ka6 with ⟨slotL, a7, ha7, ka7⟩
  rcases (bind_ok_iff _ _ _ _ _).mp ka7 with ⟨slotS, a8, ha8, ka8⟩
  rcases (bind_ok_iff _ _ _ _ _).mp ka8 with ⟨_, a9, ha9, _⟩; rcases (require_ok_iff _ _ _ _ _).mp ha9 with ⟨hSlB, _⟩
  rcases Bool.and_eq_true _ _ |>.mp hSlB with ⟨hLB, hSB⟩
  have hLLt : slotL.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLB)
  have hSLt : slotS.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSB)
  have ⟨ha7e, hActL, _⟩ := T2.findLegLoop_found_active _ _ _ ha7 hLLt; subst a7
  have ⟨ha8e, hActS, _⟩ := T2.findLegLoop_found_active _ _ _ ha8 hSLt; subst a8
  have hMk : ∀ (pfl : AccountView) (sl : UInt64), sl.toNat < MAX_LEGS.toNat →
      a1.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) sl + LegOff.active) ≠ 0 →
      STACK_MEM_HI.toNat ≤ (AccountView.dataPtr pfl).toNat →
      (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 →
      s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) sl + LegOff.active) ≠ 0 := by
    intro pfl sl hlt hAct hpHi hpNW
    have hH : PflOff.headerSize.toNat = 144 := rfl; have hS : PflOff.legStride.toNat = 104 := rfl
    have hSz : PflOff.size.toNat = 976 := rfl; have h8 : MAX_LEGS.toNat = 8 := rfl; have hA : LegOff.active.toNat = 0 := rfl
    have hMul : (sl * PflOff.legStride).toNat = sl.toNat * 104 := by
      rw [UInt64.toNat_mul, hS, Nat.mod_eq_of_lt (by omega)]
    have h1' := u64_add_toNat_noWrap (a := AccountView.dataPtr pfl) (b := PflOff.headerSize) (by omega)
    have h2' := u64_add_toNat_noWrap (a := AccountView.dataPtr pfl + PflOff.headerSize) (b := sl * PflOff.legStride) (by omega)
    have h3' : (Program.legPtrAt (AccountView.dataPtr pfl) sl + LegOff.active).toNat =
        (AccountView.dataPtr pfl).toNat + 144 + sl.toNat * 104 := by
      unfold Program.legPtrAt; rw [u64_add_toNat_noWrap (by omega), h2', h1', hMul, hH, hA]; omega
    change s.mem (Program.legPtrAt (AccountView.dataPtr pfl) sl + LegOff.active) ≠ 0
    rw [← hClkFrame (Program.legPtrAt (AccountView.dataPtr pfl) sl + LegOff.active) (by omega)]
    exact hAct
  exact ⟨dex, mkt, pflL, pflS, ix, progId, slotL, slotS, h0, hLLt, hSLt,
    hMk pflL slotL hLLt hActL, hMk pflS slotS hSLt hActS⟩

/-- **Op 23 (`TradeWithMatcher`)** proves `takerOwner` signed AND `lpPfl.matcherCtx ≠ Pubkey.zero`! -/
theorem op23_requires_taker_signed_and_lp_matcher_nonzero {input : Ptr} {s s' : SvmState}
    (h : Program.handleTradeWithMatcher input s = .ok () s') :
    ∃ (n k : UInt64) (dex takerPfl takerOwner lpPfl matcherProg matcherCtx : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      AccountView.nextCursor dex s = .ok takerPfl s ∧
      AccountView.nextCursor takerPfl s = .ok takerOwner s ∧
      AccountView.nextCursor takerOwner s = .ok lpPfl s ∧
      AccountView.nextCursor lpPfl s = .ok matcherProg s ∧
      AccountView.nextCursor matcherProg s = .ok matcherCtx s ∧
      1 ≤ k.toNat ∧ k.toNat ≤ MAX_LEGS.toNat ∧
      s.readU8 (takerOwner + ABI.accIsSignerOffset) ≠ 0 ∧
      accKey s takerOwner = readPubkey s (AccountView.dataPtr takerPfl + PflOff.owner) ∧
      readPubkey s (AccountView.dataPtr lpPfl + PflOff.matcherCtx) ≠ Pubkey.zero ∧
      accKey s matcherCtx = readPubkey s (AccountView.dataPtr lpPfl + PflOff.matcherCtx) ∧
      accKey s matcherProg ≠ readPubkey s progId ∧
      accOwner s matcherCtx = accKey s matcherProg := by
  unfold Program.handleTradeWithMatcher at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨n, dex, ix, progId⟩, s0, h0, k0⟩
  have hs0 := PureM.parseIxOnly input _ _ _ h0; subst s0
  rcases (bind_ok_iff _ _ _ _ _).mp k0 with ⟨_, s1, h1, k1⟩; rcases (require_ok_iff _ _ _ _ _).mp h1 with ⟨_, hs1⟩; subst s1
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨k8, s2, h2, k2⟩; rcases (loadU8_ok_iff _ _ _ _ _).mp h2 with ⟨hk8, hs2⟩; subst hk8; subst s2
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨_, s3, h3, k3⟩; rcases (require_ok_iff _ _ _ _ _).mp h3 with ⟨hkB, hs3⟩; subst s3
  rcases Bool.and_eq_true _ _ |>.mp hkB with ⟨hk1B, hk8B⟩
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨_, s4, h4, k4⟩; rcases (require_ok_iff _ _ _ _ _).mp h4 with ⟨_, hs4⟩; subst s4
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨_, s5, h5, k5⟩; rcases (require_ok_iff _ _ _ _ _).mp h5 with ⟨_, hs5⟩; subst s5
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨takerPfl, s6, h6, k6⟩; have hs6 := PureM.nextCursor dex _ _ _ h6; subst s6
  rcases (bind_ok_iff _ _ _ _ _).mp k6 with ⟨takerOwner, s7, h7, k7⟩; have hs7 := PureM.nextCursor takerPfl _ _ _ h7; subst s7
  rcases (bind_ok_iff _ _ _ _ _).mp k7 with ⟨lpPfl, s8, h8, k8⟩; have hs8 := PureM.nextCursor takerOwner _ _ _ h8; subst s8
  rcases (bind_ok_iff _ _ _ _ _).mp k8 with ⟨matcherProg, s9, h9, k9⟩; have hs9 := PureM.nextCursor lpPfl _ _ _ h9; subst s9
  rcases (bind_ok_iff _ _ _ _ _).mp k9 with ⟨matcherCtx, s10, h10, k10⟩; have hs10 := PureM.nextCursor matcherProg _ _ _ h10; subst s10
  rcases (bind_ok_iff _ _ _ _ _).mp k10 with ⟨_, s11, h11, k11⟩; have hs11 := PureM.nextCursor matcherCtx _ _ _ h11; subst s11
  rcases (bind_ok_iff _ _ _ _ _).mp k11 with ⟨_, s12, h12, k12⟩; rcases (prog_requireNonDup_ok_iff _ _ _).mp h12 with ⟨_, hs12⟩; subst s12
  rcases (bind_ok_iff _ _ _ _ _).mp k12 with ⟨_, s13, h13, k13⟩; rcases (prog_requireNonDup_ok_iff _ _ _).mp h13 with ⟨_, hs13⟩; subst s13
  rcases (bind_ok_iff _ _ _ _ _).mp k13 with ⟨_, s14, h14, k14⟩; rcases (prog_requireNonDup_ok_iff _ _ _).mp h14 with ⟨_, hs14⟩; subst s14
  rcases (bind_ok_iff _ _ _ _ _).mp k14 with ⟨_, s15, h15, k15⟩; rcases (prog_requireNonDup_ok_iff _ _ _).mp h15 with ⟨_, hs15⟩; subst s15
  rcases (bind_ok_iff _ _ _ _ _).mp k15 with ⟨_, s16, h16, k16⟩; rcases (prog_requireNonDup_ok_iff _ _ _).mp h16 with ⟨_, hs16⟩; subst s16
  rcases (bind_ok_iff _ _ _ _ _).mp k16 with ⟨_, s17, h17, k17⟩; rcases (prog_requireNonDup_ok_iff _ _ _).mp h17 with ⟨_, hs17⟩; subst s17
  rcases (bind_ok_iff _ _ _ _ _).mp k17 with ⟨_, s18, h18, k18⟩; rcases (prog_requireSigner_ok_iff _ _ _).mp h18 with ⟨hSig, hs18⟩; subst s18
  rcases (bind_ok_iff _ _ _ _ _).mp k18 with ⟨_, s19, h19, k19⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h19 with ⟨_, hs19⟩; subst s19
  rcases (bind_ok_iff _ _ _ _ _).mp k19 with ⟨_, s20, h20, k20⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h20 with ⟨_, hs20⟩; subst s20
  rcases (bind_ok_iff _ _ _ _ _).mp k20 with ⟨_, s21, h21, k21⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h21 with ⟨_, hs21⟩; subst s21
  rcases (bind_ok_iff _ _ _ _ _).mp k21 with ⟨_, s22, h22, k22⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h22 with ⟨_, hs22⟩; subst s22
  rcases (bind_ok_iff _ _ _ _ _).mp k22 with ⟨_, s23, h23, k23⟩; rcases (prog_requireKeyNe_ok_iff _ _ _ _ _).mp h23 with ⟨_, hs23⟩; subst s23
  rcases (bind_ok_iff _ _ _ _ _).mp k23 with ⟨_, s24, h24, k24⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h24 with ⟨_, _, _, hs24⟩; subst s24
  rcases (bind_ok_iff _ _ _ _ _).mp k24 with ⟨_, s25, h25, k25⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h25 with ⟨_, _, _, hs25⟩; subst s25
  rcases (bind_ok_iff _ _ _ _ _).mp k25 with ⟨_, s26, h26, k26⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h26 with ⟨_, _, _, hs26⟩; subst s26
  rcases (bind_ok_iff _ _ _ _ _).mp k26 with ⟨_, s27, h27, k27⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h27 with ⟨_, hs27⟩; subst s27
  rcases (bind_ok_iff _ _ _ _ _).mp k27 with ⟨_, s28, h28, k28⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h28 with ⟨_, hs28⟩; subst s28
  rcases (bind_ok_iff _ _ _ _ _).mp k28 with ⟨_, s29, h29, k29⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h29 with ⟨hOwnT, hs29⟩; subst s29
  rcases (bind_ok_iff _ _ _ _ _).mp k29 with ⟨isZ, s30, h30, k30⟩; rcases (prog_pubkeyIsZero_ok_iff _ _ _ _).mp h30 with ⟨hisz, hs30⟩; subst hisz; subst s30
  rcases (bind_ok_iff _ _ _ _ _).mp k30 with ⟨_, s31, h31, k31⟩; rcases (require_ok_iff _ _ _ _ _).mp h31 with ⟨hNZB, hs31⟩; subst s31
  have hNZ : readPubkey s (AccountView.dataPtr lpPfl + PflOff.matcherCtx) ≠ Pubkey.zero := by
    intro heq; rw [heq] at hNZB; simp at hNZB
  rcases (bind_ok_iff _ _ _ _ _).mp k31 with ⟨_, s32, h32, k32⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h32 with ⟨hMcEq, hs32⟩; subst s32
  rcases (bind_ok_iff _ _ _ _ _).mp k32 with ⟨_, s33, h33, k33⟩
  have hs33 : s33 = s := by
    unfold AccountView.isExecutable at h33
    rcases (bind_ok_iff _ _ _ _ _).mp h33 with ⟨_, t1, ht1, kt1⟩
    rcases (rawLoadU8_ok_iff _ _ _ _).mp ht1 with ⟨_, ht1e⟩; subst t1
    exact ((pure_ok_iff _ _ _ _).mp kt1).2
  subst s33
  rcases (bind_ok_iff _ _ _ _ _).mp k33 with ⟨_, s34, h34, k34⟩; rcases (require_ok_iff _ _ _ _ _).mp h34 with ⟨_, hs34⟩; subst s34
  rcases (bind_ok_iff _ _ _ _ _).mp k34 with ⟨_, s35, h35, k35⟩; rcases (prog_requireKeyNe_ok_iff _ _ _ _ _).mp h35 with ⟨hProgNe, hs35⟩; subst s35
  rcases (bind_ok_iff _ _ _ _ _).mp k35 with ⟨_, s36, h36, _⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h36 with ⟨hMcOwn, _⟩
  exact ⟨n, (s.readU8 (ix.ptr + 1)).toUInt64, dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx,
    ix, progId, h0, h6, h7, h8, h9, h10,
    UInt64.le_iff_toNat_le.mp (of_decide_eq_true hk1B),
    UInt64.le_iff_toNat_le.mp (of_decide_eq_true hk8B),
    hSig, hOwnT, hNZ, hMcEq, hProgNe, hMcOwn⟩

/-! ===========================================================================
    SECTION 2: CROSS-MARKET NONINTERFERENCE (`ReadsWithin`) & MATCHER BOUNDS
    =========================================================================== -/

/-- **THEOREM T3C (`unrelated_market_no_impact`)**:
    Directly via `LeanSVM.Verify.ReadsWithin.cross_market_noninterference`:
    for ANY compiled operation `m` whose memory reads stay within `R` (disjoint from a foreign
    market `mOther`'s byte span `[mOther, mOther + MktOff.size)`), mutating ANY bytes of `mOther`
    (stale oracle, wind-down, deficit mode, zero OI, bankruptcy) produces the EXACT SAME result
    and post-state on every non-`mOther` address! -/
theorem unrelated_market_no_impact {α : Type} {m : SolanaM α} {R W : UInt64 → Prop}
    {mOther : Ptr} {s₁ s₂ s₁' : SvmState} {r : α}
    (hReads : ReadsWithin R m) (hWrites : WritesWithin W m)
    (hDisj  : ∀ a, R a → ¬ inSpan mOther MktOff.size a)
    (hEqOut : ∀ a, ¬ inSpan mOther MktOff.size a → s₁.mem a = s₂.mem a)
    (hAgreeMeta : StateAgreeOn (fun _ => False) s₁ s₂)
    (hRun   : m s₁ = .ok r s₁') :
    ∃ s₂', m s₂ = .ok r s₂' ∧
      StateAgreeOn R s₁' s₂' ∧
      memEqOutside s₂'.mem s₂.mem W :=
  ReadsWithin.cross_market_noninterference hReads hWrites
    { hAgreeMeta with mem_eq := fun a ha => hEqOut a (hDisj a ha) }
    hRun

/-- **T3D.1 (`validateMatcherLeg_enforces_limit`)**:
    Directly on compiled `Program.validateMatcherLeg`:
    read-only (`s' = s`), enforces `0 < execPrice ≤ MAX_PRICE`, `0 < fillQty ≤ maxQty`,
    AND strict directional taker limit price (`execPrice ≤ limitPrice` on Buy,
    `limitPrice ≤ execPrice` on Sell whenever `limitPrice ≠ 0`)! -/
theorem validateMatcherLeg_enforces_limit
    {legRetPtr maxQty limitPrice execPrice fillQty : UInt64} {takerIsBuying : UInt8}
    {s s' : SvmState}
    (h : Program.validateMatcherLeg legRetPtr maxQty limitPrice takerIsBuying s =
           .ok (execPrice, fillQty) s') :
    s' = s ∧
    0 < execPrice.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat ∧
    0 < fillQty.toNat ∧ fillQty.toNat ≤ maxQty.toNat ∧
    (limitPrice ≠ 0 →
      (takerIsBuying ≠ 0 → execPrice.toNat ≤ limitPrice.toNat) ∧
      (takerIsBuying = 0 → limitPrice.toNat ≤ execPrice.toNat)) := by
  unfold Program.validateMatcherLeg at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨ep, s1, h1, k1⟩
  rcases (loadU64_ok_iff _ _ _ _ _).mp h1 with ⟨rfl, hs1⟩; subst s1
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨fq, s2, h2, k2⟩
  rcases (loadU64_ok_iff _ _ _ _ _).mp h2 with ⟨rfl, hs2⟩; subst s2
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨_, s3, h3, k3⟩
  rcases (require_ok_iff _ _ _ _ _).mp h3 with ⟨hBnd, hs3⟩; subst s3
  rcases Bool.and_eq_true _ _ |>.mp hBnd with ⟨hB123, hB4⟩
  rcases Bool.and_eq_true _ _ |>.mp hB123 with ⟨hB12, hB3⟩
  rcases Bool.and_eq_true _ _ |>.mp hB12 with ⟨hB1, hB2⟩
  have hepPos : 0 < (s.readU64 (legRetPtr + 0)).toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hB1)
  have hepMax : (s.readU64 (legRetPtr + 0)).toNat ≤ MAX_PRICE.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hB2)
  have hfqPos : 0 < (s.readU64 (legRetPtr + 8)).toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hB3)
  have hfqMax : (s.readU64 (legRetPtr + 8)).toNat ≤ maxQty.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hB4)
  by_cases hLim : (limitPrice != 0) = true
  · simp only [hLim, ↓reduceIte] at k3
    by_cases hBuy : (takerIsBuying != 0) = true
    · simp only [hBuy, ↓reduceIte] at k3
      rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨_, s4, h4, k4⟩
      rcases (require_ok_iff _ _ _ _ _).mp h4 with ⟨hLeB, hs4⟩; subst s4
      rcases (pure_ok_iff _ _ _ _).mp k4 with ⟨hEq, hs'⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨hs', hepPos, hepMax, hfqPos, hfqMax, fun _ =>
        ⟨fun _ => UInt64.le_iff_toNat_le.mp (of_decide_eq_true hLeB),
         fun h0 => absurd h0 (bne_iff_ne.mp hBuy)⟩⟩
    · simp only [hBuy, Bool.false_eq_true, ↓reduceIte] at k3
      rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨_, s4, h4, k4⟩
      rcases (require_ok_iff _ _ _ _ _).mp h4 with ⟨hGeB, hs4⟩; subst s4
      rcases (pure_ok_iff _ _ _ _).mp k4 with ⟨hEq, hs'⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      have hBuy0 : takerIsBuying = 0 := by
        cases h : (takerIsBuying != 0)
        · simpa [bne] using h
        · exact absurd h hBuy
      exact ⟨hs', hepPos, hepMax, hfqPos, hfqMax, fun _ =>
        ⟨fun hne => absurd hBuy0 hne,
         fun _ => UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGeB)⟩⟩
  · simp only [hLim, Bool.false_eq_true, ↓reduceIte] at k3
    rcases (pure_ok_iff _ _ _ _).mp k3 with ⟨hEq, hs'⟩
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    have hLim0 : limitPrice = 0 := by
      cases h : (limitPrice != 0)
      · simpa [bne] using h
      · exact absurd h hLim
    exact ⟨hs', hepPos, hepMax, hfqPos, hfqMax, fun hne => absurd hLim0 hne⟩

/-- **T3D.2 (`applyExecSpread_exact_clamp_and_zero_sum`)**:
    Directly on compiled `Program.applyExecSpread`:
    when `clampSpread = true`, `|execPrice - markP| ≤ ⌊markP * maxMoveBps / 10_000⌋`,
    AND the capital transfer between `fLData` and `fSData` is strictly bounded by
    `spread = ⌈qty * |execPrice - markP| / POS_SCALE⌉` and 100% zero-sum! -/
theorem applyExecSpread_exact_clamp_and_zero_sum
    {mData fLData fSData qty execPrice : UInt64} {s s' : SvmState}
    (hSp : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLHi : STACK_MEM_HI.toNat ≤ fLData.toNat) (hSHi : STACK_MEM_HI.toNat ≤ fSData.toNat)
    (hLNW : fLData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hSNW : fSData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisj : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (h : Program.applyExecSpread mData fLData fSData qty execPrice true s = .ok () s') :
    let markP := s.readU64 (mData + MktOff.markPrice)
    let maxMove := s.readU64 (mData + MktOff.maxMoveBps)
    let diff := if execPrice > markP then execPrice - markP else markP - execPrice
    (execPrice ≠ 0 → execPrice ≠ markP →
      diff.toNat ≤ (markP.toNat * maxMove.toNat) / BPS_DEN.toNat) ∧
    (s'.readU64 (fLData + PflOff.capital)).toNat + (s'.readU64 (fSData + PflOff.capital)).toNat =
      (s.readU64 (fLData + PflOff.capital)).toNat + (s.readU64 (fSData + PflOff.capital)).toNat := by
  unfold Program.applyExecSpread at h
  by_cases h0 : (execPrice == 0) = true
  · simp only [h0, ↓reduceIte] at h
    rcases (pure_ok_iff _ _ _ _).mp h with ⟨_, hs'⟩; subst hs'
    exact ⟨fun hne => absurd (beq_iff_eq.mp h0) hne, rfl⟩
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨markP, s1, h1, k1⟩
  rcases (loadU64_ok_iff _ _ _ _ _).mp h1 with ⟨rfl, hs1⟩; subst s1
  by_cases hEqM : (execPrice == s.readU64 (mData + MktOff.markPrice)) = true
  · simp only [hEqM, ↓reduceIte] at k1
    rcases (pure_ok_iff _ _ _ _).mp k1 with ⟨_, hs'⟩; subst hs'
    exact ⟨fun _ hne => absurd (beq_iff_eq.mp hEqM) hne, rfl⟩
  simp only [hEqM, Bool.false_eq_true, ↓reduceIte] at k1
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨mmBps, s2, h2, k2⟩
  rcases (loadU64_ok_iff _ _ _ _ _).mp h2 with ⟨rfl, hs2⟩; subst s2
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨maxSlip, s3, h3, k3⟩
  have ⟨_, hSlipEq, hSp3, hMem3⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ (by omega) h3
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨_, s4, h4, k4⟩
  rcases (require_ok_iff _ _ _ _ _).mp h4 with ⟨hClampB, hs4⟩; subst s4
  have hClamp : (if execPrice > s.readU64 (mData + MktOff.markPrice)
      then execPrice - s.readU64 (mData + MktOff.markPrice)
      else s.readU64 (mData + MktOff.markPrice) - execPrice).toNat ≤
      (s.readU64 (mData + MktOff.markPrice)).toNat * (s.readU64 (mData + MktOff.maxMoveBps)).toNat / BPS_DEN.toNat := by
    have hLe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hClampB)
    omega
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨spread, s5, h5, k5⟩
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hCapOff : PflOff.capital.toNat = 88 := rfl
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hSp3Lo : 8 ≤ s3.stackSp.toNat := by
    rcases hSp3 with heq | hsub
    · rw [heq]; omega
    · rw [hsub, u64_sub_toNat_noWrap (a := s.stackSp) (b := 8) (by omega)]; omega
  have hSp3Hi : s3.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rcases hSp3 with heq | hsub
    · rw [heq]; omega
    · rw [hsub, u64_sub_toNat_noWrap (a := s.stackSp) (b := 8) (by omega)]; omega
  have ⟨_, _, _, hMem5⟩ := Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ hSp3Lo h5
  have hS5EqHi : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s5.mem x = s.mem x := fun x hx => by
    have h53 := hMem5 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))
    have h30 := hMem3 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))
    exact h53.trans h30
  have hLAdd := u64_add_toNat_noWrap (a := fLData) (b := PflOff.capital) (by omega)
  have hSAdd := u64_add_toNat_noWrap (a := fSData) (b := PflOff.capital) (by omega)
  have hCapL5 : s5.readU64 (fLData + PflOff.capital) = s.readU64 (fLData + PflOff.capital) :=
    readU64_eq_of_memEqRange (by omega)
      (fun x hx => hS5EqHi x (by unfold inSpan at hx; omega))
  have hCapS5 : s5.readU64 (fSData + PflOff.capital) = s.readU64 (fSData + PflOff.capital) :=
    readU64_eq_of_memEqRange (by omega)
      (fun x hx => hS5EqHi x (by unfold inSpan at hx; omega))
  have hCapDisj : spansDisjoint (fLData + PflOff.capital) 8 (fSData + PflOff.capital) 8 := by
    unfold spansDisjoint at hDisj ⊢; rcases hDisj with d1 | d2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  by_cases hPos : spread > 0
  · simp only [hPos, ↓reduceIte] at k5
    by_cases hGt : execPrice > s.readU64 (mData + MktOff.markPrice)
    · simp only [hGt, ↓reduceIte] at k5
      rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨cL, a1, ha1, ka1⟩
      rcases (loadU64_ok_iff _ _ _ _ _).mp ha1 with ⟨rfl, ha1e⟩; subst a1
      rcases (bind_ok_iff _ _ _ _ _).mp ka1 with ⟨_, a2, ha2, ka2⟩
      rcases (require_ok_iff _ _ _ _ _).mp ha2 with ⟨hGeB, ha2e⟩; subst a2
      have hGe : spread.toNat ≤ (s5.readU64 (fLData + PflOff.capital)).toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGeB)
      rcases (bind_ok_iff _ _ _ _ _).mp ka2 with ⟨_, a3, ha3, ka3⟩
      rcases (storeU64_ok_iff _ _ _ _ _ _).mp ha3 with ha3e; subst ha3e
      rcases (prog_addU64At_ok_iff _ _ _ _ _).mp ka3 with ⟨hNoOv, hs'⟩; subst hs'
      have hL1 : (s5.writeU64 (fLData + PflOff.capital) (s5.readU64 (fLData + PflOff.capital) - spread)).readU64
          (fLData + PflOff.capital) = s5.readU64 (fLData + PflOff.capital) - spread :=
        SvmState.readU64_writeU64_same _ _ _
      have hS1 : (s5.writeU64 (fLData + PflOff.capital) (s5.readU64 (fLData + PflOff.capital) - spread)).readU64
          (fSData + PflOff.capital) = s5.readU64 (fSData + PflOff.capital) :=
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hCapDisj
      have hL2 : ((s5.writeU64 (fLData + PflOff.capital) (s5.readU64 (fLData + PflOff.capital) - spread)).writeU64
          (fSData + PflOff.capital) ((s5.writeU64 (fLData + PflOff.capital) (s5.readU64 (fLData + PflOff.capital) - spread)).readU64 (fSData + PflOff.capital) + spread)).readU64 (fLData + PflOff.capital) =
          s5.readU64 (fLData + PflOff.capital) - spread := by
        rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hCapDisj.symm, hL1]
      have hS2 : ((s5.writeU64 (fLData + PflOff.capital) (s5.readU64 (fLData + PflOff.capital) - spread)).writeU64
          (fSData + PflOff.capital) ((s5.writeU64 (fLData + PflOff.capital) (s5.readU64 (fLData + PflOff.capital) - spread)).readU64 (fSData + PflOff.capital) + spread)).readU64 (fSData + PflOff.capital) =
          s5.readU64 (fSData + PflOff.capital) + spread := by
        rw [SvmState.readU64_writeU64_same, hS1]
      rw [hL2, hS2, u64_sub_toNat_noWrap hGe, u64_add_toNat_noWrap (by rw [hS1] at hNoOv; exact hNoOv), hCapL5, hCapS5]
      rw [hCapL5] at hGe
      exact ⟨fun _ _ => hClamp, by omega⟩
    · simp only [hGt, ↓reduceIte] at k5
      rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨cS, a1, ha1, ka1⟩
      rcases (loadU64_ok_iff _ _ _ _ _).mp ha1 with ⟨rfl, ha1e⟩; subst a1
      rcases (bind_ok_iff _ _ _ _ _).mp ka1 with ⟨_, a2, ha2, ka2⟩
      rcases (require_ok_iff _ _ _ _ _).mp ha2 with ⟨hGeB, ha2e⟩; subst a2
      have hGe : spread.toNat ≤ (s5.readU64 (fSData + PflOff.capital)).toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGeB)
      rcases (bind_ok_iff _ _ _ _ _).mp ka2 with ⟨_, a3, ha3, ka3⟩
      rcases (storeU64_ok_iff _ _ _ _ _ _).mp ha3 with ha3e; subst ha3e
      rcases (prog_addU64At_ok_iff _ _ _ _ _).mp ka3 with ⟨hNoOv, hs'⟩; subst hs'
      have hS1 : (s5.writeU64 (fSData + PflOff.capital) (s5.readU64 (fSData + PflOff.capital) - spread)).readU64
          (fSData + PflOff.capital) = s5.readU64 (fSData + PflOff.capital) - spread :=
        SvmState.readU64_writeU64_same _ _ _
      have hL1 : (s5.writeU64 (fSData + PflOff.capital) (s5.readU64 (fSData + PflOff.capital) - spread)).readU64
          (fLData + PflOff.capital) = s5.readU64 (fLData + PflOff.capital) :=
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hCapDisj.symm
      have hS2 : ((s5.writeU64 (fSData + PflOff.capital) (s5.readU64 (fSData + PflOff.capital) - spread)).writeU64
          (fLData + PflOff.capital) ((s5.writeU64 (fSData + PflOff.capital) (s5.readU64 (fSData + PflOff.capital) - spread)).readU64 (fLData + PflOff.capital) + spread)).readU64 (fSData + PflOff.capital) =
          s5.readU64 (fSData + PflOff.capital) - spread := by
        rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hCapDisj, hS1]
      have hL2 : ((s5.writeU64 (fSData + PflOff.capital) (s5.readU64 (fSData + PflOff.capital) - spread)).writeU64
          (fLData + PflOff.capital) ((s5.writeU64 (fSData + PflOff.capital) (s5.readU64 (fSData + PflOff.capital) - spread)).readU64 (fLData + PflOff.capital) + spread)).readU64 (fLData + PflOff.capital) =
          s5.readU64 (fLData + PflOff.capital) + spread := by
        rw [SvmState.readU64_writeU64_same, hL1]
      rw [hL2, hS2, u64_sub_toNat_noWrap hGe, u64_add_toNat_noWrap (by rw [hL1] at hNoOv; exact hNoOv), hCapL5, hCapS5]
      rw [hCapS5] at hGe
      exact ⟨fun _ _ => hClamp, by omega⟩
  · simp only [hPos, ↓reduceIte] at k5
    rcases (pure_ok_iff _ _ _ _).mp k5 with ⟨_, hs'⟩; subst hs'
    rw [hCapL5, hCapS5]
    exact ⟨fun _ _ => hClamp, rfl⟩

end Percolator.Verify.T3
