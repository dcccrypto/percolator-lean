import Percolator.Reward.Audit.Reward
import Percolator.Reward.Abi.Reward
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.TypedCpi
import LeanSVM.Verify.UInt64ArithAuto
import Percolator.Reward.Proofs.RewardHelpers
import Percolator.Reward.Proofs.RewardCpiHelpers

namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit Percolator.Reward.Abi

theorem nextReserveRateU64_spec (prevRate Q B Bvirt r : UInt64) {s s' : SvmState}
    (hSp : StackRoom s 8)
    (h : nextReserveRateU64 prevRate Q B Bvirt s = .ok r s') :
    MemStackOr s s' (fun _ => False) ∧
    (MIN_RATE_E6 ≤ prevRate → prevRate ≤ MAX_RATE_E6 → MIN_RATE_E6 ≤ r ∧ r ≤ MAX_RATE_E6) := by
  have hCap (hLo : MIN_RATE_E6 ≤ prevRate) (hHi : prevRate ≤ MAX_RATE_E6) :
      let upCap := if prevRate >= (MAX_RATE_E6 >>> 1) then MAX_RATE_E6 else (prevRate <<< 1)
      MIN_RATE_E6 ≤ upCap ∧ upCap ≤ MAX_RATE_E6 := by
    dsimp only
    split
    · exact ⟨by decide, by decide⟩
    · rename_i hLt
      have hL := UInt64.le_iff_toNat_le.mp hLo
      have hH := UInt64.le_iff_toNat_le.mp hHi
      have hNotGe : ¬ ((MAX_RATE_E6 >>> 1).toNat ≤ prevRate.toNat) := fun hg =>
        hLt (UInt64.le_iff_toNat_le.mpr hg)
      have hHalf : (MAX_RATE_E6 >>> 1).toNat = 500_000_000_000 := rfl
      have hMin : MIN_RATE_E6.toNat = 1_000 := rfl
      have hMax : MAX_RATE_E6.toNat = 1_000_000_000_000 := rfl
      have hSh : (prevRate <<< 1).toNat = prevRate.toNat * 2 := by
        rw [UInt64.toNat_shiftLeft]
        have h1 : (1 : UInt64).toNat % 64 = 1 := by decide
        rw [h1, Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt (by omega)
      exact ⟨UInt64.le_iff_toNat_le.mpr (by omega), UInt64.le_iff_toNat_le.mpr (by omega)⟩
  unfold nextReserveRateU64 at h
  dsimp only at h
  split at h
  · split at h
    · cases h
      exact ⟨fun _ _ => rfl, hCap⟩
    · rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨cr, sm, hMd, hRet⟩
      cases hRet
      have hM := mulDiv64_memStackOr (k := 0) (by simpa using hSp) hMd
      refine ⟨hM.1, fun hLo hHi => ?_⟩
      obtain ⟨hCLo, hCHi⟩ := hCap hLo hHi
      let upCap := if prevRate >= (MAX_RATE_E6 >>> 1) then MAX_RATE_E6 else (prevRate <<< 1)
      let r1 := if cr < MIN_RATE_E6 then MIN_RATE_E6 else cr
      have hR1Lo : MIN_RATE_E6 ≤ r1 := by
        dsimp only [r1]
        split
        · exact UInt64.le_refl _
        · rename_i hNotLt
          exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt fun hlt =>
            hNotLt (UInt64.lt_iff_toNat_lt.mpr hlt))
      change MIN_RATE_E6 ≤ (if r1 > upCap then upCap else r1) ∧
        (if r1 > upCap then upCap else r1) ≤ MAX_RATE_E6
      by_cases hGt : r1 > upCap
      · rw [ite_eq_left hGt]
        exact ⟨hCLo, hCHi⟩
      · rw [ite_eq_right hGt]
        have hLeCap : r1 ≤ upCap := UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt fun hlt =>
          hGt (UInt64.lt_iff_toNat_lt.mpr hlt))
        exact ⟨hR1Lo, UInt64.le_trans hLeCap hCHi⟩
  · split at h
    · split at h
      · cases h
        exact ⟨fun _ _ => rfl, fun _ _ => ⟨by decide, by decide⟩⟩
      · split at h
        · cases h
          exact ⟨fun _ _ => rfl, fun _ _ => ⟨by decide, by decide⟩⟩
        · cases h
          exact ⟨fun _ _ => rfl, fun hLo hHi => ⟨hLo, hHi⟩⟩
    · cases h
      refine ⟨fun _ _ => rfl, fun _ hHi => ?_⟩
      split
      · exact ⟨by decide, by decide⟩
      · rename_i hNotLt
        have hH := UInt64.le_iff_toNat_le.mp hHi
        have hSh : (prevRate >>> 1).toNat = prevRate.toNat / 2 := by
          rw [UInt64.toNat_shiftRight]
          rfl
        exact ⟨UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt fun hlt =>
            hNotLt (UInt64.lt_iff_toNat_lt.mpr hlt)),
          UInt64.le_iff_toNat_le.mpr (by omega)⟩


theorem list_ge6 {α : Type} {l : List α} (h : 6 ≤ l.length) :
    ∃ a0 a1 a2 a3 a4 a5 rest, l = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest := by
  rcases l with _ | ⟨a0, l1⟩
  · simp at h
  rcases l1 with _ | ⟨a1, l2⟩
  · simp at h
  rcases l2 with _ | ⟨a2, l3⟩
  · simp at h
  rcases l3 with _ | ⟨a3, l4⟩
  · simp at h
  rcases l4 with _ | ⟨a4, l5⟩
  · simp at h
  rcases l5 with _ | ⟨a5, rest⟩
  · simp at h
  exact ⟨a0, a1, a2, a3, a4, a5, rest, rfl⟩


theorem settleEpoch_tail_spec (cfg ep : AccountView)
    (qPot totBids virtBids epId quotePaid : UInt64) {sMid sPost : SvmState}
    (hSp : StackRoom sMid 8)
    (hAccC : ACC_MEM_LO.toNat ≤ (dataPtr cfg).toNat)
    (hAccE : ACC_MEM_LO.toNat ≤ (dataPtr ep).toNat)
    (hC : (dataPtr cfg).toNat + 408 < 2 ^ 64)
    (hE : (dataPtr ep).toNat + 112 < 2 ^ 64)
    (hDisj : spansDisjoint (dataPtr cfg) 408 (dataPtr ep) 112)
    (hRun : (do
      let rollover ← LeanSVM.checkedSub64 qPot quotePaid Err.arithmeticOverflow
      let prevRate ← loadU64 (dataPtr cfg) RewOff.reserveRateE6
      let nextRate ← nextReserveRateU64 prevRate qPot totBids virtBids
      storeU8 (dataPtr ep) EpochOff.settled 1
      storeU64 (dataPtr ep) EpochOff.quotePaid quotePaid
      storeU64 (dataPtr cfg) RewOff.activeQuote 0
      let newRoll ← LeanSVM.checkedAdd64 (← loadU64 (dataPtr cfg) RewOff.rolloverQuote) rollover
      let newPend ← LeanSVM.checkedAdd64 (← loadU64 (dataPtr cfg) RewOff.pendingClaims) quotePaid
      let newTotQ := RewardModule.satAdd64 (← loadU64 (dataPtr cfg) RewOff.totalQuoteSpent) quotePaid
      let newTotB := RewardModule.satAdd64 (← loadU64 (dataPtr cfg) RewOff.totalTargetBurned) totBids
      storeU64 (dataPtr cfg) RewOff.rolloverQuote newRoll
      storeU64 (dataPtr cfg) RewOff.pendingClaims newPend
      storeU64 (dataPtr cfg) RewOff.totalQuoteSpent newTotQ
      storeU64 (dataPtr cfg) RewOff.totalTargetBurned newTotB
      storeU64 (dataPtr cfg) RewOff.reserveRateE6 nextRate
      log64 EVT_SETTLE_EPOCH epId quotePaid totBids nextRate) sMid = .ok () sPost) :
    quotePaid ≤ qPot ∧
    MemStackOr sMid sPost (fun x => inSpan (dataPtr cfg) 408 x ∨ inSpan (dataPtr ep) 112 x) ∧
    sPost.readU8 (dataPtr ep + EpochOff.settled) = 1 ∧
    sPost.readU64 (dataPtr ep + EpochOff.quotePaid) = quotePaid ∧
    sPost.readU64 (dataPtr cfg + RewOff.activeQuote) = 0 ∧
    sPost.readU64 (dataPtr cfg + RewOff.rolloverQuote) =
      sMid.readU64 (dataPtr cfg + RewOff.rolloverQuote) + (qPot - quotePaid) ∧
    (sMid.readU64 (dataPtr cfg + RewOff.rolloverQuote)).toNat + (qPot - quotePaid).toNat < 2 ^ 64 ∧
    sPost.readU64 (dataPtr cfg + RewOff.pendingClaims) =
      sMid.readU64 (dataPtr cfg + RewOff.pendingClaims) + quotePaid ∧
    (sMid.readU64 (dataPtr cfg + RewOff.pendingClaims)).toNat + quotePaid.toNat < 2 ^ 64 ∧
    (MIN_RATE_E6 ≤ sMid.readU64 (dataPtr cfg + RewOff.reserveRateE6) →
      sMid.readU64 (dataPtr cfg + RewOff.reserveRateE6) ≤ MAX_RATE_E6 →
      MIN_RATE_E6 ≤ sPost.readU64 (dataPtr cfg + RewOff.reserveRateE6) ∧
      sPost.readU64 (dataPtr cfg + RewOff.reserveRateE6) ≤ MAX_RATE_E6) := by
  have hStLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨rollover, s0, hSub, hRun1⟩
  have ⟨hRollEq, hQLe, hS0Eq⟩ : rollover = qPot - quotePaid ∧ quotePaid ≤ qPot ∧ s0 = sMid := by
    unfold LeanSVM.checkedSub64 at hSub
    rcases (bind_ok_iff _ _ _ _ _).mp hSub with ⟨_, s0', hR, hP⟩
    have hRE := require_ok_elim hR
    rw [hRE.2] at hP
    cases hP
    exact ⟨rfl, of_decide_eq_true hRE.1, rfl⟩
  subst hRollEq
  rw [hS0Eq] at hRun1
  rcases (bind_ok_iff _ _ _ _ _).mp hRun1 with ⟨prevRate, s1, hLdPrev, hRun2⟩
  cases hLdPrev
  rcases (bind_ok_iff _ _ _ _ _).mp hRun2 with ⟨nextRate, s2, hRate, hRun3⟩
  obtain ⟨hFr2, hRateRange⟩ := nextReserveRateU64_spec (sMid.readU64 (dataPtr cfg + RewOff.reserveRateE6))
    qPot totBids virtBids nextRate hSp hRate
  rcases (bind_ok_iff _ _ _ _ _).mp hRun3 with ⟨_, s3, hStSet, hRun4⟩
  have hs3 := storeU8_ok_elim hStSet
  rcases (bind_ok_iff _ _ _ _ _).mp hRun4 with ⟨_, s4, hStQp, hRun5⟩
  have hs4 := storeU64_ok_elim hStQp
  rcases (bind_ok_iff _ _ _ _ _).mp hRun5 with ⟨_, s5, hStAq, hRun6⟩
  have hs5 := storeU64_ok_elim hStAq
  rcases (bind_ok_iff _ _ _ _ _).mp hRun6 with ⟨curRoll, _, hLdRoll, hRun7⟩
  cases hLdRoll
  rcases (bind_ok_iff _ _ _ _ _).mp hRun7 with ⟨newRoll, s6, hAddRoll, hRun8⟩
  have ⟨hNRoll, hRollNW, hS6⟩ : newRoll = s5.readU64 (dataPtr cfg + RewOff.rolloverQuote) + (qPot - quotePaid) ∧
      (s5.readU64 (dataPtr cfg + RewOff.rolloverQuote)).toNat + (qPot - quotePaid).toNat < 2 ^ 64 ∧
      s6 = s5 := by
    obtain ⟨hNW, hEq, -, hSt⟩ := (checkedAdd64_ok_iff ..).mp hAddRoll
    exact ⟨hEq, hNW, hSt⟩
  subst hNRoll
  rw [hS6] at hRun8
  rcases (bind_ok_iff _ _ _ _ _).mp hRun8 with ⟨curPend, _, hLdPend, hRun9⟩
  cases hLdPend
  rcases (bind_ok_iff _ _ _ _ _).mp hRun9 with ⟨newPend, s7, hAddPend, hRun10⟩
  have ⟨hNPend, hPendNW, hS7⟩ : newPend = s5.readU64 (dataPtr cfg + RewOff.pendingClaims) + quotePaid ∧
      (s5.readU64 (dataPtr cfg + RewOff.pendingClaims)).toNat + quotePaid.toNat < 2 ^ 64 ∧
      s7 = s5 := by
    obtain ⟨hNW, hEq, -, hSt⟩ := (checkedAdd64_ok_iff ..).mp hAddPend
    exact ⟨hEq, hNW, hSt⟩
  subst hNPend
  rw [hS7] at hRun10
  rcases (bind_ok_iff _ _ _ _ _).mp hRun10 with ⟨curTQ, _, hLdTQ, hRun11⟩
  cases hLdTQ
  rcases (bind_ok_iff _ _ _ _ _).mp hRun11 with ⟨curTB, _, hLdTB, hRun12⟩
  cases hLdTB
  rcases (bind_ok_iff _ _ _ _ _).mp hRun12 with ⟨_, s8, hStRoll, hRun13⟩
  have hs8 := storeU64_ok_elim hStRoll
  rcases (bind_ok_iff _ _ _ _ _).mp hRun13 with ⟨_, s9, hStPend, hRun14⟩
  have hs9 := storeU64_ok_elim hStPend
  rcases (bind_ok_iff _ _ _ _ _).mp hRun14 with ⟨_, s10, hStTQ, hRun15⟩
  have hs10 := storeU64_ok_elim hStTQ
  rcases (bind_ok_iff _ _ _ _ _).mp hRun15 with ⟨_, s11, hStTB, hRun16⟩
  have hs11 := storeU64_ok_elim hStTB
  rcases (bind_ok_iff _ _ _ _ _).mp hRun16 with ⟨_, s12, hStRate, hLog⟩
  have hs12 := storeU64_ok_elim hStRate
  have hLogMem : sPost.mem = s12.mem := by
    unfold log64 at hLog
    cases hLog
    rfl
  have hCAdd (off : UInt64) (ho : off.toNat + 8 ≤ 408) :
      (dataPtr cfg + off).toNat = (dataPtr cfg).toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have hEAdd (off : UInt64) (ho : off.toNat + 8 ≤ 112) :
      (dataPtr ep + off).toNat = (dataPtr ep).toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have hDisjN : (dataPtr cfg).toNat + 408 ≤ (dataPtr ep).toNat ∨
      (dataPtr ep).toNat + 112 ≤ (dataPtr cfg).toNat := by
    unfold spansDisjoint at hDisj
    exact hDisj
  have hWU64Out (st : SvmState) (p q val : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64)
      (hq : q.toNat + 8 ≤ 2 ^ 64) (hd : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) :
      (st.writeU64 p val).readU64 q = st.readU64 q :=
    readU64_eq_of_memEqRange hq (fun x hx =>
      mem_writeU64_outside_span st p x val hp (by
        unfold inSpan at hx ⊢
        change ¬ (p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 8)
        change q.toNat ≤ x.toNat ∧ x.toNat < q.toNat + 8 at hx
        omega))
  have hWU64Out8 (st : SvmState) (p q val : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64)
      (hd : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 1 ≤ p.toNat) :
      (st.writeU64 p val).readU8 q = st.readU8 q :=
    mem_writeU64_outside_span st p q val hp (by
      unfold inSpan
      change ¬ (p.toNat ≤ q.toNat ∧ q.toNat < p.toNat + 8)
      omega)
  have hWU8Out (st : SvmState) (p : UInt64) (q : UInt64) (val : UInt8)
      (hq : q.toNat + 8 ≤ 2 ^ 64) (hd : p.toNat + 1 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) :
      (st.writeU8 p val).readU64 q = st.readU64 q :=
    readU64_eq_of_memEqRange hq (fun x hx =>
      mem_writeU8_ne st p x val (fun he => by
        subst he
        unfold inSpan at hx
        change q.toNat ≤ x.toNat ∧ x.toNat < q.toNat + 8 at hx
        omega))
  have hFrAll : MemStackOr sMid sPost (fun x => inSpan (dataPtr cfg) 408 x ∨ inSpan (dataPtr ep) 112 x) := by
    intro x hx
    have hNotC : ¬ inSpan (dataPtr cfg) 408 x := fun h => hx (Or.inr (Or.inl h))
    have hNotE : ¬ inSpan (dataPtr ep) 112 x := fun h => hx (Or.inr (Or.inr h))
    have hWOutC (st : SvmState) (off : UInt64) (val : UInt64) (ho : off.toNat + 8 ≤ 408) :
        (st.writeU64 (dataPtr cfg + off) val).mem x = st.mem x := by
      have hA := hCAdd off ho
      exact mem_writeU64_outside_span st _ x val (by omega) (fun hin => hNotC (by
        unfold inSpan at hin ⊢
        change (dataPtr cfg).toNat ≤ x.toNat ∧ x.toNat < (dataPtr cfg).toNat + 408
        change (dataPtr cfg + off).toNat ≤ x.toNat ∧ x.toNat < (dataPtr cfg + off).toNat + 8 at hin
        omega))
    have hWOutE (st : SvmState) (off : UInt64) (val : UInt64) (ho : off.toNat + 8 ≤ 112) :
        (st.writeU64 (dataPtr ep + off) val).mem x = st.mem x := by
      have hA := hEAdd off ho
      exact mem_writeU64_outside_span st _ x val (by omega) (fun hin => hNotE (by
        unfold inSpan at hin ⊢
        change (dataPtr ep).toNat ≤ x.toNat ∧ x.toNat < (dataPtr ep).toNat + 112
        change (dataPtr ep + off).toNat ≤ x.toNat ∧ x.toNat < (dataPtr ep + off).toNat + 8 at hin
        omega))
    have hNeE4 : x ≠ dataPtr ep + EpochOff.settled := fun he => hNotE (by
      subst he
      unfold inSpan
      have hA := hEAdd EpochOff.settled (by decide)
      change (dataPtr ep).toNat ≤ (dataPtr ep + EpochOff.settled).toNat ∧
        (dataPtr ep + EpochOff.settled).toNat < (dataPtr ep).toNat + 112
      change (dataPtr ep + EpochOff.settled).toNat = (dataPtr ep).toNat + 4 at hA
      omega)
    rw [congrFun hLogMem x, hs12, hWOutC _ RewOff.reserveRateE6 _ (by decide),
      hs11, hWOutC _ RewOff.totalTargetBurned _ (by decide),
      hs10, hWOutC _ RewOff.totalQuoteSpent _ (by decide),
      hs9, hWOutC _ RewOff.pendingClaims _ (by decide),
      hs8, hWOutC _ RewOff.rolloverQuote _ (by decide),
      hs5, hWOutC _ RewOff.activeQuote _ (by decide),
      hs4, hWOutE _ EpochOff.quotePaid _ (by decide),
      hs3, mem_writeU8_ne _ _ _ _ hNeE4]
    exact hFr2 x (fun h => by
      rcases h with hLt | hF
      · exact hx (Or.inl hLt)
      · exact hF.elim)
  have hS2Eq {p : Ptr} (hp : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + 8 ≤ 2 ^ 64) :
      s2.readU64 p = sMid.readU64 p :=
    readU64_eq_of_memEqRange hNW (fun x hx => hFr2 x (fun h => by
      unfold inSpan at hx
      rcases h with hLt | hF
      · omega
      · exact hF.elim))
  have hC360 : (dataPtr cfg + RewOff.activeQuote).toNat = (dataPtr cfg).toNat + 360 :=
    hCAdd RewOff.activeQuote (by decide)
  have hC368 : (dataPtr cfg + RewOff.rolloverQuote).toNat = (dataPtr cfg).toNat + 368 :=
    hCAdd RewOff.rolloverQuote (by decide)
  have hC376 : (dataPtr cfg + RewOff.pendingClaims).toNat = (dataPtr cfg).toNat + 376 :=
    hCAdd RewOff.pendingClaims (by decide)
  have hC384 : (dataPtr cfg + RewOff.totalQuoteSpent).toNat = (dataPtr cfg).toNat + 384 :=
    hCAdd RewOff.totalQuoteSpent (by decide)
  have hC392 : (dataPtr cfg + RewOff.totalTargetBurned).toNat = (dataPtr cfg).toNat + 392 :=
    hCAdd RewOff.totalTargetBurned (by decide)
  have hC344 : (dataPtr cfg + RewOff.reserveRateE6).toNat = (dataPtr cfg).toNat + 344 :=
    hCAdd RewOff.reserveRateE6 (by decide)
  have hE4 : (dataPtr ep + EpochOff.settled).toNat = (dataPtr ep).toNat + 4 :=
    hEAdd EpochOff.settled (by decide)
  have hE72 : (dataPtr ep + EpochOff.quotePaid).toNat = (dataPtr ep).toNat + 72 :=
    hEAdd EpochOff.quotePaid (by decide)
  have hRoll5 : s5.readU64 (dataPtr cfg + RewOff.rolloverQuote) =
      sMid.readU64 (dataPtr cfg + RewOff.rolloverQuote) := by
    rw [hs5, hWU64Out _ _ _ _ (by omega) (by omega) (by
      change (dataPtr cfg + RewOff.activeQuote).toNat + 8 ≤ (dataPtr cfg + RewOff.rolloverQuote).toNat ∨ _
      change (dataPtr cfg + RewOff.activeQuote).toNat = (dataPtr cfg).toNat + 360 at hC360
      change (dataPtr cfg + RewOff.rolloverQuote).toNat = (dataPtr cfg).toNat + 368 at hC368
      omega),
      hs4, hWU64Out _ _ _ _ (by omega) (by omega) (by
        change (dataPtr ep + EpochOff.quotePaid).toNat = (dataPtr ep).toNat + 72 at hE72
        change (dataPtr cfg + RewOff.rolloverQuote).toNat = (dataPtr cfg).toNat + 368 at hC368
        omega),
      hs3, hWU8Out _ _ _ _ (by omega) (by
        change (dataPtr ep + EpochOff.settled).toNat = (dataPtr ep).toNat + 4 at hE4
        change (dataPtr cfg + RewOff.rolloverQuote).toNat = (dataPtr cfg).toNat + 368 at hC368
        omega)]
    exact hS2Eq (by omega) (by omega)
  have hPend5 : s5.readU64 (dataPtr cfg + RewOff.pendingClaims) =
      sMid.readU64 (dataPtr cfg + RewOff.pendingClaims) := by
    rw [hs5, hWU64Out _ _ _ _ (by omega) (by omega) (by
      change (dataPtr cfg + RewOff.activeQuote).toNat = (dataPtr cfg).toNat + 360 at hC360
      change (dataPtr cfg + RewOff.pendingClaims).toNat = (dataPtr cfg).toNat + 376 at hC376
      omega),
      hs4, hWU64Out _ _ _ _ (by omega) (by omega) (by
        change (dataPtr ep + EpochOff.quotePaid).toNat = (dataPtr ep).toNat + 72 at hE72
        change (dataPtr cfg + RewOff.pendingClaims).toNat = (dataPtr cfg).toNat + 376 at hC376
        omega),
      hs3, hWU8Out _ _ _ _ (by omega) (by
        change (dataPtr ep + EpochOff.settled).toNat = (dataPtr ep).toNat + 4 at hE4
        change (dataPtr cfg + RewOff.pendingClaims).toNat = (dataPtr cfg).toNat + 376 at hC376
        omega)]
    exact hS2Eq (by omega) (by omega)
  have hPostRd64 (p : Ptr) : sPost.readU64 p = s12.readU64 p := by
    rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64, hLogMem]
  have hPostRd8 (p : Ptr) : sPost.readU8 p = s12.readU8 p := congrFun hLogMem p
  refine ⟨hQLe, hFrAll, ?_, ?_, ?_, ?_, hRoll5 ▸ hRollNW, ?_, hPend5 ▸ hPendNW, ?_⟩
  · rw [hPostRd8, hs12, hWU64Out8 _ _ _ _ (by omega) (by
      change (dataPtr cfg + RewOff.reserveRateE6).toNat = (dataPtr cfg).toNat + 344 at hC344
      change (dataPtr ep + EpochOff.settled).toNat = (dataPtr ep).toNat + 4 at hE4
      omega),
      hs11, hWU64Out8 _ _ _ _ (by omega) (by
        change (dataPtr cfg + RewOff.totalTargetBurned).toNat = (dataPtr cfg).toNat + 392 at hC392
        change (dataPtr ep + EpochOff.settled).toNat = (dataPtr ep).toNat + 4 at hE4
        omega),
      hs10, hWU64Out8 _ _ _ _ (by omega) (by
        change (dataPtr cfg + RewOff.totalQuoteSpent).toNat = (dataPtr cfg).toNat + 384 at hC384
        change (dataPtr ep + EpochOff.settled).toNat = (dataPtr ep).toNat + 4 at hE4
        omega),
      hs9, hWU64Out8 _ _ _ _ (by omega) (by
        change (dataPtr cfg + RewOff.pendingClaims).toNat = (dataPtr cfg).toNat + 376 at hC376
        change (dataPtr ep + EpochOff.settled).toNat = (dataPtr ep).toNat + 4 at hE4
        omega),
      hs8, hWU64Out8 _ _ _ _ (by omega) (by
        change (dataPtr cfg + RewOff.rolloverQuote).toNat = (dataPtr cfg).toNat + 368 at hC368
        change (dataPtr ep + EpochOff.settled).toNat = (dataPtr ep).toNat + 4 at hE4
        omega),
      hs5, hWU64Out8 _ _ _ _ (by omega) (by
        change (dataPtr cfg + RewOff.activeQuote).toNat = (dataPtr cfg).toNat + 360 at hC360
        change (dataPtr ep + EpochOff.settled).toNat = (dataPtr ep).toNat + 4 at hE4
        omega),
      hs4, hWU64Out8 _ _ _ _ (by omega) (by
        change (dataPtr ep + EpochOff.quotePaid).toNat = (dataPtr ep).toNat + 72 at hE72
        change (dataPtr ep + EpochOff.settled).toNat = (dataPtr ep).toNat + 4 at hE4
        omega),
      hs3]
    simp [SvmState.readU8, SvmState.writeU8]
  · rw [hPostRd64, hs12, hWU64Out _ _ _ _ (by omega) (by omega) (by
      change (dataPtr cfg + RewOff.reserveRateE6).toNat = (dataPtr cfg).toNat + 344 at hC344
      change (dataPtr ep + EpochOff.quotePaid).toNat = (dataPtr ep).toNat + 72 at hE72
      omega),
      hs11, hWU64Out _ _ _ _ (by omega) (by omega) (by
        change (dataPtr cfg + RewOff.totalTargetBurned).toNat = (dataPtr cfg).toNat + 392 at hC392
        change (dataPtr ep + EpochOff.quotePaid).toNat = (dataPtr ep).toNat + 72 at hE72
        omega),
      hs10, hWU64Out _ _ _ _ (by omega) (by omega) (by
        change (dataPtr cfg + RewOff.totalQuoteSpent).toNat = (dataPtr cfg).toNat + 384 at hC384
        change (dataPtr ep + EpochOff.quotePaid).toNat = (dataPtr ep).toNat + 72 at hE72
        omega),
      hs9, hWU64Out _ _ _ _ (by omega) (by omega) (by
        change (dataPtr cfg + RewOff.pendingClaims).toNat = (dataPtr cfg).toNat + 376 at hC376
        change (dataPtr ep + EpochOff.quotePaid).toNat = (dataPtr ep).toNat + 72 at hE72
        omega),
      hs8, hWU64Out _ _ _ _ (by omega) (by omega) (by
        change (dataPtr cfg + RewOff.rolloverQuote).toNat = (dataPtr cfg).toNat + 368 at hC368
        change (dataPtr ep + EpochOff.quotePaid).toNat = (dataPtr ep).toNat + 72 at hE72
        omega),
      hs5, hWU64Out _ _ _ _ (by omega) (by omega) (by
        change (dataPtr cfg + RewOff.activeQuote).toNat = (dataPtr cfg).toNat + 360 at hC360
        change (dataPtr ep + EpochOff.quotePaid).toNat = (dataPtr ep).toNat + 72 at hE72
        omega),
      hs4, readU64_writeU64_same' _ _ _]
  · rw [hPostRd64, hs12, hWU64Out _ _ _ _ (by omega) (by omega) (by
      change (dataPtr cfg + RewOff.reserveRateE6).toNat = (dataPtr cfg).toNat + 344 at hC344
      change (dataPtr cfg + RewOff.activeQuote).toNat = (dataPtr cfg).toNat + 360 at hC360
      omega),
      hs11, hWU64Out _ _ _ _ (by omega) (by omega) (by
        change (dataPtr cfg + RewOff.totalTargetBurned).toNat = (dataPtr cfg).toNat + 392 at hC392
        change (dataPtr cfg + RewOff.activeQuote).toNat = (dataPtr cfg).toNat + 360 at hC360
        omega),
      hs10, hWU64Out _ _ _ _ (by omega) (by omega) (by
        change (dataPtr cfg + RewOff.totalQuoteSpent).toNat = (dataPtr cfg).toNat + 384 at hC384
        change (dataPtr cfg + RewOff.activeQuote).toNat = (dataPtr cfg).toNat + 360 at hC360
        omega),
      hs9, hWU64Out _ _ _ _ (by omega) (by omega) (by
        change (dataPtr cfg + RewOff.pendingClaims).toNat = (dataPtr cfg).toNat + 376 at hC376
        change (dataPtr cfg + RewOff.activeQuote).toNat = (dataPtr cfg).toNat + 360 at hC360
        omega),
      hs8, hWU64Out _ _ _ _ (by omega) (by omega) (by
        change (dataPtr cfg + RewOff.rolloverQuote).toNat = (dataPtr cfg).toNat + 368 at hC368
        change (dataPtr cfg + RewOff.activeQuote).toNat = (dataPtr cfg).toNat + 360 at hC360
        omega),
      hs5, readU64_writeU64_same' _ _ _]
  · rw [hPostRd64, hs12, hWU64Out _ _ _ _ (by omega) (by omega) (by
      change (dataPtr cfg + RewOff.reserveRateE6).toNat = (dataPtr cfg).toNat + 344 at hC344
      change (dataPtr cfg + RewOff.rolloverQuote).toNat = (dataPtr cfg).toNat + 368 at hC368
      omega),
      hs11, hWU64Out _ _ _ _ (by omega) (by omega) (by
        change (dataPtr cfg + RewOff.totalTargetBurned).toNat = (dataPtr cfg).toNat + 392 at hC392
        change (dataPtr cfg + RewOff.rolloverQuote).toNat = (dataPtr cfg).toNat + 368 at hC368
        omega),
      hs10, hWU64Out _ _ _ _ (by omega) (by omega) (by
        change (dataPtr cfg + RewOff.totalQuoteSpent).toNat = (dataPtr cfg).toNat + 384 at hC384
        change (dataPtr cfg + RewOff.rolloverQuote).toNat = (dataPtr cfg).toNat + 368 at hC368
        omega),
      hs9, hWU64Out _ _ _ _ (by omega) (by omega) (by
        change (dataPtr cfg + RewOff.pendingClaims).toNat = (dataPtr cfg).toNat + 376 at hC376
        change (dataPtr cfg + RewOff.rolloverQuote).toNat = (dataPtr cfg).toNat + 368 at hC368
        omega),
      hs8, readU64_writeU64_same' _ _ _, hRoll5]
  · rw [hPostRd64, hs12, hWU64Out _ _ _ _ (by omega) (by omega) (by
      change (dataPtr cfg + RewOff.reserveRateE6).toNat = (dataPtr cfg).toNat + 344 at hC344
      change (dataPtr cfg + RewOff.pendingClaims).toNat = (dataPtr cfg).toNat + 376 at hC376
      omega),
      hs11, hWU64Out _ _ _ _ (by omega) (by omega) (by
        change (dataPtr cfg + RewOff.totalTargetBurned).toNat = (dataPtr cfg).toNat + 392 at hC392
        change (dataPtr cfg + RewOff.pendingClaims).toNat = (dataPtr cfg).toNat + 376 at hC376
        omega),
      hs10, hWU64Out _ _ _ _ (by omega) (by omega) (by
        change (dataPtr cfg + RewOff.totalQuoteSpent).toNat = (dataPtr cfg).toNat + 384 at hC384
        change (dataPtr cfg + RewOff.pendingClaims).toNat = (dataPtr cfg).toNat + 376 at hC376
        omega),
      hs9, readU64_writeU64_same' _ _ _, hPend5]
  · intro hLo hHi
    rw [hPostRd64, hs12, readU64_writeU64_same' _ _ _]
    exact hRateRange hLo hHi

theorem settleEpoch_prefix_extract {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid) {sPost : SvmState}
    (hRun : handleSettleEpoch ACC_MEM_LO S.slots.sPre = .ok () sPost) :
    6 ≤ ms.length ∧
    S.slots.sPre.readU8 (S.slots.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0 ∧
    S.slots.sPre.readU8 (S.slots.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0 ∧
    S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) = RewOff.size ∧
    S.slots.sPre.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) = EpochOff.size ∧
    0 < S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.activeQuote) ∧
    readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 1)) =
      readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.activeEpochAcc) ∧
    S.slots.sPre.readU8 (dataPtr (S.slots.slotPtr 1) + EpochOff.settled) = 0 ∧
    S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.endSlot) ≤ c.slot ∧
    readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 3)) =
      readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.targetEscrow) ∧
    readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 4)) =
      readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.targetMint) ∧
    readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 5)) =
      readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.targetTokProg) ∧
    ∃ (sMid : SvmState) (quotePaid : UInt64),
      let qPot := S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePot)
      let virtBids := S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids)
      let totBids := S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids)
      let epId := S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.epochId)
      StackRoom sMid 8 ∧
      quotePaid.toNat = epochQuotePaidNat qPot.toNat totBids.toNat virtBids.toNat ∧
      (totBids = 0 → quotePaid = 0 ∧ MemStackOr S.slots.sPre sMid (fun _ => False)) ∧
      MemStackOr S.slots.sPre sMid (S.slots.inDirtySlots [2, 3, 4, 6]) ∧
      (do
        let rollover ← LeanSVM.checkedSub64 qPot quotePaid Err.arithmeticOverflow
        let prevRate ← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.reserveRateE6
        let nextRate ← nextReserveRateU64 prevRate qPot totBids virtBids
        storeU8 (dataPtr (S.slots.slotPtr 1)) EpochOff.settled 1
        storeU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.quotePaid quotePaid
        storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.activeQuote 0
        let newRoll ← LeanSVM.checkedAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.rolloverQuote) rollover
        let newPend ← LeanSVM.checkedAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.pendingClaims) quotePaid
        let newTotQ := RewardModule.satAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.totalQuoteSpent) quotePaid
        let newTotB := RewardModule.satAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.totalTargetBurned) totBids
        storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.rolloverQuote newRoll
        storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.pendingClaims newPend
        storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.totalQuoteSpent newTotQ
        storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.totalTargetBurned newTotB
        storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.reserveRateE6 nextRate
        log64 EVT_SETTLE_EPOCH epId quotePaid totBids nextRate) sMid = .ok () sPost := by
  have hStLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hPubkeyEq {a b : Ptr} {u v : SvmState} {r : Bool} (h : pubkeyEq a b u = .ok r v) :
      v = u ∧ (r = true ↔ readPubkey u a = readPubkey u b) := by
    unfold pubkeyEq rawLoadU64 at h
    unfold readPubkey
    simp only [Bind.bind, SolanaM.bind, Pure.pure] at h
    by_cases h0 : (u.readU64 a != u.readU64 b) = true
    · rw [ite_eq_left h0] at h
      cases h
      exact ⟨rfl, Iff.intro (fun hc => nomatch hc) (fun he => by
        have hW := (Pubkey.mk.inj he).1
        rw [hW] at h0
        simp at h0)⟩
    · rw [ite_eq_right h0] at h
      simp only [SolanaM.bind] at h
      have hEq0 : u.readU64 a = u.readU64 b := Classical.byContradiction fun hne =>
        h0 (bne_iff_ne.mpr hne)
      by_cases h1 : (u.readU64 (a + 8) != u.readU64 (b + 8)) = true
      · rw [ite_eq_left h1] at h
        cases h
        exact ⟨rfl, Iff.intro (fun hc => nomatch hc) (fun he => by
          have hW := (Pubkey.mk.inj he).2.1
          rw [hW] at h1
          simp at h1)⟩
      · rw [ite_eq_right h1] at h
        simp only [SolanaM.bind] at h
        have hEq1 : u.readU64 (a + 8) = u.readU64 (b + 8) := Classical.byContradiction fun hne =>
          h1 (bne_iff_ne.mpr hne)
        by_cases h2 : (u.readU64 (a + 16) != u.readU64 (b + 16)) = true
        · rw [ite_eq_left h2] at h
          cases h
          exact ⟨rfl, Iff.intro (fun hc => nomatch hc) (fun he => by
            have hW := (Pubkey.mk.inj he).2.2.1
            rw [hW] at h2
            simp at h2)⟩
        · rw [ite_eq_right h2] at h
          simp only [SolanaM.bind] at h
          have hEq2 : u.readU64 (a + 16) = u.readU64 (b + 16) := Classical.byContradiction fun hne =>
            h2 (bne_iff_ne.mpr hne)
          cases h
          exact ⟨rfl, Iff.intro (fun h3 => by rw [hEq0, hEq1, hEq2, beq_iff_eq.mp h3]) (fun he => by
            rw [(Pubkey.mk.inj he).2.2.2]
            simp)⟩
  unfold handleSettleEpoch checkRewardCfg checkEpochAcc at hRun
  simp only [bind_assoc] at hRun
  rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨⟨n, cfg, ixS, progId⟩, s0, hParse, hRun⟩
  have hParseS := (TxForward.fwd_parseIxOnly S.slots).run
  cases hParse.symm.trans hParseS
  dsimp only at hRun
  rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨_, s1, hN6, hRun⟩
  have hN6E := require_ok_elim hN6
  have hLenMs : 6 ≤ ms.length := by
    have hGe : (6 : UInt64).toNat ≤ (UInt64.ofNat ms.length).toNat :=
      UInt64.le_iff_toNat_le.mp (of_decide_eq_true hN6E.1)
    rw [UInt64.toNat_ofNat'] at hGe
    exact Nat.le_trans hGe (Nat.mod_le _ _)
  have hS1 : s1 = S.slots.sPre := hN6E.2
  subst hS1
  rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨ep, s2, hNc1, hRun⟩
  have hS2 := nextCursor_state_eq hNc1
  subst hS2
  have hE1 : ep = S.slots.slotPtr 1 := slotPtr_of_nextCursor S (by omega) hNc1
  subst hE1
  rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨auth, s3, hNc2, hRun⟩
  have hS3 := nextCursor_state_eq hNc2
  subst hS3
  have hE2 : auth = S.slots.slotPtr 2 := slotPtr_of_nextCursor S (by omega) hNc2
  subst hE2
  rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨tEsc, s4, hNc3, hRun⟩
  have hS4 := nextCursor_state_eq hNc3
  subst hS4
  have hE3 : tEsc = S.slots.slotPtr 3 := slotPtr_of_nextCursor S (by omega) hNc3
  subst hE3
  rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨tMint, s5, hNc4, hRun⟩
  have hS5 := nextCursor_state_eq hNc4
  subst hS5
  have hE4 : tMint = S.slots.slotPtr 4 := slotPtr_of_nextCursor S (by omega) hNc4
  subst hE4
  rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨tTok, s6, hNc5, hRun⟩
  have hS6 := nextCursor_state_eq hNc5
  subst hS6
  have hE5 : tTok = S.slots.slotPtr 5 := slotPtr_of_nextCursor S (by omega) hNc5
  subst hE5
  have peelReq {c : Bool} {e : UInt64} {u : SvmState} {k : Unit → SolanaM Unit}
      (h : (SolanaM.require c e >>= k) u = .ok () sPost) : c = true ∧ k () u = .ok () sPost := by
    rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, u', hr, hk⟩
    have hR := require_ok_elim hr
    rw [hR.2] at hk
    exact ⟨hR.1, hk⟩
  have peelNd {a : AccountView} {u : SvmState} {k : Unit → SolanaM Unit}
      (h : (RewardModule.requireNonDup a >>= k) u = .ok () sPost) : k () u = .ok () sPost := by
    unfold RewardModule.requireNonDup AccountView.requireNonDup rawLoadU8 at h
    simp only [Bind.bind, SolanaM.bind] at h
    exact (peelReq h).2
  have peelPk {a b : Ptr} {e : UInt64} {u : SvmState} {k : Unit → SolanaM Unit}
      (h : (pubkeyEq a b >>= fun eq => SolanaM.require eq e >>= k) u = .ok () sPost) :
      readPubkey u a = readPubkey u b ∧ k () u = .ok () sPost := by
    rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨r, u1, hp, hk⟩
    have ⟨hU, hIff⟩ := hPubkeyEq hp
    rw [hU] at hk
    have ⟨hc, hrest⟩ := peelReq hk
    exact ⟨hIff.mp hc, hrest⟩
  have hRun := peelNd hRun
  have hRun := peelNd hRun
  have hRun := peelNd hRun
  have hRun := peelNd hRun
  have hRun := peelNd hRun
  have hRun := peelNd hRun
  rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨w0, _, hLdW0, hRun⟩
  cases hLdW0
  obtain ⟨hWr0B, hRun⟩ := peelReq hRun
  have hWr0 : S.slots.sPre.readU8 (S.slots.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0 := bne_iff_ne.mp hWr0B
  rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨w1, _, hLdW1, hRun⟩
  cases hLdW1
  obtain ⟨hWr1B, hRun⟩ := peelReq hRun
  have hWr1 : S.slots.sPre.readU8 (S.slots.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0 := bne_iff_ne.mp hWr1B
  obtain ⟨_, hRun⟩ := peelPk hRun
  rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨_, _, hDl0L, hRun⟩
  cases hDl0L
  obtain ⟨hDl0B, hRun⟩ := peelReq hRun
  have hDl0 : S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) = RewOff.size :=
    beq_iff_eq.mp hDl0B
  rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨_, _, hMg0L, hRun⟩
  cases hMg0L
  obtain ⟨_, hRun⟩ := peelReq hRun
  obtain ⟨_, hRun⟩ := peelPk hRun
  rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨_, _, hDl1L, hRun⟩
  cases hDl1L
  obtain ⟨hDl1B, hRun⟩ := peelReq hRun
  have hDl1 : S.slots.sPre.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) = EpochOff.size :=
    beq_iff_eq.mp hDl1B
  rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨_, _, hMg1L, hRun⟩
  cases hMg1L
  obtain ⟨_, hRun⟩ := peelReq hRun
  obtain ⟨_, hRun⟩ := peelPk hRun
  rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨_, _, hAqL, hRun⟩
  cases hAqL
  obtain ⟨hAqB, hRun⟩ := peelReq hRun
  have hActPos : 0 < S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.activeQuote) :=
    of_decide_eq_true hAqB
  obtain ⟨hEpBind, hRun⟩ := peelPk hRun
  rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨_, _, hSetL, hRun⟩
  cases hSetL
  obtain ⟨hSetB, hRun⟩ := peelReq hRun
  have hSet0 : S.slots.sPre.readU8 (dataPtr (S.slots.slotPtr 1) + EpochOff.settled) = 0 :=
    beq_iff_eq.mp hSetB
  rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨curSlot, sSlot, hGetSl, hRun⟩
  have hGSl := getSlot_full_spec (S.room (by decide)) hGetSl
  have hCurSl : curSlot = c.slot := hGSl.2.1
  have hFrSlot : MemStackOr S.slots.sPre sSlot (fun _ => False) := hGSl.1
  have hSpSlot : sSlot.stackSp = S.slots.sPre.stackSp - 40 := hGSl.2.2.1
  have hHSlot : sSlot.cpiHandler = defaultCpiHandler := hGSl.2.2.2
  rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨endSlot, _, hEndL, hRun⟩
  cases hEndL
  obtain ⟨hSlotGeB, hRun⟩ := peelReq hRun
  have hSlotGe : sSlot.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.endSlot) ≤ c.slot := by
    rw [← hCurSl]
    exact of_decide_eq_true hSlotGeB
  obtain ⟨hEscBindS, hRun⟩ := peelPk hRun
  obtain ⟨hMintBindS, hRun⟩ := peelPk hRun
  obtain ⟨hTokBindS, hRun⟩ := peelPk hRun
  rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨qPot, _, hQL, hRun⟩
  cases hQL
  rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨virtBids, _, hVL, hRun⟩
  cases hVL
  rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨totBids, _, hTL, hRun⟩
  cases hTL
  rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨epId, _, hEL, hRun⟩
  cases hEL
  rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨bump, _, hBL, hRun⟩
  cases hBL
  rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨burnMode, _, hML, hRun⟩
  cases hML
  have f0 := S.facts 0 (by omega)
  have f1 := S.facts 1 (by omega)
  have f5 := S.facts 5 (by omega)
  have hAccC : ACC_MEM_LO.toNat ≤ (dataPtr (S.slots.slotPtr 0)).toNat := by
    have hi := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
    dsimp only at hi
    have hP : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    omega
  have hAccE : ACC_MEM_LO.toNat ≤ (dataPtr (S.slots.slotPtr 1)).toNat := by
    have hi := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
    dsimp only at hi
    have hP : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    omega
  have hLt64 : ∀ j : Fin ms.length, (S.slots.acct j).data.size < 2 ^ 64 := fun j =>
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 _ (List.getElem_mem j.isLt))
  have hSz0 : (S.slots.acct ⟨0, by omega⟩).data.size = 408 := by
    have h := f0.dataLen.symm.trans hDl0
    have hN := congrArg UInt64.toNat h
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hLt64 ⟨0, by omega⟩)] at hN
    exact hN
  have hSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = 112 := by
    have h := f1.dataLen.symm.trans hDl1
    have hN := congrArg UInt64.toNat h
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hLt64 ⟨1, by omega⟩)] at hN
    exact hN
  have hSpC := f0.spanValid (w := 408) (by
    change 408 ≤ _
    omega)
  have hSpE := f1.spanValid (w := 112) (by
    change 112 ≤ _
    omega)
  have hEqPreU64 (p : Ptr) (hp : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + 8 ≤ 2 ^ 64) :
      sSlot.readU64 p = S.slots.sPre.readU64 p :=
    readU64_eq_of_memEqRange hNW (fun x hx => hFrSlot x (fun h => by
      unfold inSpan at hx
      rcases h with hLt | hF
      · omega
      · exact hF.elim))
  have hEqPrePk (p : Ptr) (hp : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + 32 ≤ 2 ^ 64) :
      readPubkey sSlot p = readPubkey S.slots.sPre p := by
    unfold readPubkey
    have h0 := hEqPreU64 p hp (by omega)
    have h1 := hEqPreU64 (p + 8) (by
      have h := u64_add_toNat_noWrap (a := p) (b := 8) (by
        change p.toNat + 8 < _
        omega)
      change (p + 8).toNat = p.toNat + 8 at h
      omega) (by
      have h := u64_add_toNat_noWrap (a := p) (b := 8) (by
        change p.toNat + 8 < _
        omega)
      change (p + 8).toNat = p.toNat + 8 at h
      omega)
    have h2 := hEqPreU64 (p + 16) (by
      have h := u64_add_toNat_noWrap (a := p) (b := 16) (by
        change p.toNat + 16 < _
        omega)
      change (p + 16).toNat = p.toNat + 16 at h
      omega) (by
      have h := u64_add_toNat_noWrap (a := p) (b := 16) (by
        change p.toNat + 16 < _
        omega)
      change (p + 16).toNat = p.toNat + 16 at h
      omega)
    have h3 := hEqPreU64 (p + 24) (by
      have h := u64_add_toNat_noWrap (a := p) (b := 24) (by
        change p.toNat + 24 < _
        omega)
      change (p + 24).toNat = p.toNat + 24 at h
      omega) (by
      have h := u64_add_toNat_noWrap (a := p) (b := 24) (by
        change p.toNat + 24 < _
        omega)
      change (p + 24).toNat = p.toNat + 24 at h
      omega)
    rw [h0, h1, h2, h3]
  have hKeyAcc (j : Fin ms.length) :
      ACC_MEM_LO.toNat ≤ (keyPtr (S.slots.slotPtr j.val)).toNat ∧
      (keyPtr (S.slots.slotPtr j.val)).toNat + 32 ≤ 2 ^ 64 := by
    have hi := S.slots.slot_info (S.nonDup j)
    have hP : (keyPtr (S.slots.slotPtr j.val)).toNat = (S.slots.slotPtr j.val).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    omega
  have hDataC (off : UInt64) (ho : off.toNat + 32 ≤ 408) :
      ACC_MEM_LO.toNat ≤ (dataPtr (S.slots.slotPtr 0) + off).toNat ∧
      (dataPtr (S.slots.slotPtr 0) + off).toNat + 32 ≤ 2 ^ 64 := by
    have h := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := off) (by
      have := hSpC.2
      change (dataPtr (S.slots.slotPtr 0)).toNat + 408 < 2 ^ 64 at this
      omega)
    have := hSpC.2
    change (dataPtr (S.slots.slotPtr 0)).toNat + 408 < 2 ^ 64 at this
    omega
  have hDataE (off : UInt64) (ho : off.toNat + 8 ≤ 112) :
      ACC_MEM_LO.toNat ≤ (dataPtr (S.slots.slotPtr 1) + off).toNat ∧
      (dataPtr (S.slots.slotPtr 1) + off).toNat + 8 ≤ 2 ^ 64 := by
    have h := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 1)) (b := off) (by
      have := hSpE.2
      change (dataPtr (S.slots.slotPtr 1)).toNat + 112 < 2 ^ 64 at this
      omega)
    have := hSpE.2
    change (dataPtr (S.slots.slotPtr 1)).toNat + 112 < 2 ^ 64 at this
    omega
  have hEndSlotEq := hEqPreU64 _ (hDataE EpochOff.endSlot (by decide)).1 (hDataE EpochOff.endSlot (by decide)).2
  have hQPotEq := hEqPreU64 _ (hDataE EpochOff.quotePot (by decide)).1 (hDataE EpochOff.quotePot (by decide)).2
  have hVirtEq := hEqPreU64 _ (hDataE EpochOff.virtBids (by decide)).1 (hDataE EpochOff.virtBids (by decide)).2
  have hTotEq := hEqPreU64 _ (hDataE EpochOff.totalBids (by decide)).1 (hDataE EpochOff.totalBids (by decide)).2
  have hEpIdEq := hEqPreU64 _ (hDataE EpochOff.epochId (by decide)).1 (hDataE EpochOff.epochId (by decide)).2
  have hEscBind : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 3)) =
      readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.targetEscrow) := by
    rw [← hEqPrePk _ (hKeyAcc ⟨3, by omega⟩).1 (hKeyAcc ⟨3, by omega⟩).2,
      ← hEqPrePk _ (hDataC RewOff.targetEscrow (by decide)).1 (hDataC RewOff.targetEscrow (by decide)).2]
    exact hEscBindS
  have hMintBind : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 4)) =
      readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.targetMint) := by
    rw [← hEqPrePk _ (hKeyAcc ⟨4, by omega⟩).1 (hKeyAcc ⟨4, by omega⟩).2,
      ← hEqPrePk _ (hDataC RewOff.targetMint (by decide)).1 (hDataC RewOff.targetMint (by decide)).2]
    exact hMintBindS
  have hTokBind : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 5)) =
      readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.targetTokProg) := by
    rw [← hEqPrePk _ (hKeyAcc ⟨5, by omega⟩).1 (hKeyAcc ⟨5, by omega⟩).2,
      ← hEqPrePk _ (hDataC RewOff.targetTokProg (by decide)).1 (hDataC RewOff.targetTokProg (by decide)).2]
    exact hTokBindS
  refine ⟨hLenMs, hWr0, hWr1, hDl0, hDl1, hActPos, hEpBind, hSet0,
    by
      rw [← hEndSlotEq]
      exact hSlotGe,
    hEscBind, hMintBind, hTokBind, ?_⟩
  rw [hQPotEq, hVirtEq, hTotEq, hEpIdEq] at hRun
  by_cases hPosB : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids) > 0
  · rw [ite_eq_left hPosB] at hRun
    rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨denom, sD, hAdd, hRun1⟩
    have ⟨hDenVal, hDenNW, hSDEq⟩ : denom =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids) +
          S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids) ∧
        (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids)).toNat +
          (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids)).toNat < 2 ^ 64 ∧
        sD = sSlot := by
      unfold LeanSVM.checkedAdd64 at hAdd
      rcases (bind_ok_iff _ _ _ _ _).mp hAdd with ⟨_, sD', hR, hP⟩
      have hRE := require_ok_elim hR
      rw [hRE.2] at hP
      cases hP
      have hGe : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids) ≤
          S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids) +
            S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids) :=
        of_decide_eq_true hRE.1
      have hLeN := UInt64.le_iff_toNat_le.mp hGe
      rw [UInt64.toNat_add] at hLeN
      have hLtA := (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids)).toNat_lt
      have hLtB := (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids)).toNat_lt
      have hNW : (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids)).toNat +
          (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids)).toNat < 2 ^ 64 :=
        Classical.byContradiction fun hGe64 => by
          have hMod : ((S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids)).toNat +
              (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids)).toNat) % 2 ^ 64 =
              (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids)).toNat +
              (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids)).toNat - 2 ^ 64 := by
            have := Nat.mod_eq_sub_mod (Nat.le_of_not_lt hGe64)
            rw [this, Nat.mod_eq_of_lt (by omega)]
          omega
      exact ⟨rfl, hNW, rfl⟩
    subst hDenVal
    rw [hSDEq] at hRun1
    rcases (bind_ok_iff _ _ _ _ _).mp hRun1 with ⟨qp, sMd, hMd, hRun⟩
    have hMdSpec := LeanSVM.Verify.UInt64ArithAuto.mulDiv64_nat (by
      rw [hSpSlot]
      have hSt : S.slots.sPre.stackSp.toNat = STACK_MEM_HI.toNat := rfl
      have hGe : (40 : UInt64).toNat ≤ S.slots.sPre.stackSp.toNat := by
        rw [hSt]
        decide
      rw [u64_sub_toNat_noWrap hGe, hSt]
      decide) hMd
    have hSpMd := mulDiv64_memStackOr (k := 456) (by
      unfold StackRoom
      rw [hSpSlot]
      have hSt : S.slots.sPre.stackSp.toNat = STACK_MEM_HI.toNat := rfl
      have hGe : (40 : UInt64).toNat ≤ S.slots.sPre.stackSp.toNat := by
        rw [hSt]
        decide
      refine ⟨?_, ?_⟩
      · rw [u64_sub_toNat_noWrap hGe, hSt]
        decide
      · rw [u64_sub_toNat_noWrap hGe, hSt]
        omega) hMd
    have hFrMd : MemStackOr S.slots.sPre sMd (fun _ => False) :=
      fun x hx => (hSpMd.1 x hx).trans (hFrSlot x hx)
    have hSpMdRoom : 456 ≤ sMd.stackSp.toNat ∧ sMd.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
      hSpMd.2
    have hHMd : sMd.cpiHandler = defaultCpiHandler :=
      (LeanSVM.Verify.SvmCpiPres.md _ _ _ _ _ _ hMd).trans hHSlot
    have hQpNat : qp.toNat = epochQuotePaidNat
        (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePot)).toNat
        (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids)).toNat
        (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids)).toNat := by
      unfold epochQuotePaidNat batchPayoutNat
      have hBPos : 0 < (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids)).toNat :=
        UInt64.lt_iff_toNat_lt.mp hPosB
      have hDenEq : (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids) +
          S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids)).toNat =
          (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids)).toNat +
          (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids)).toNat :=
        u64_add_toNat_noWrap hDenNW
      have hNe0 : (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids)).toNat +
          (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids)).toNat ≠ 0 := by omega
      rw [ite_eq_right hNe0, hMdSpec.1, hDenEq]
    by_cases hMode0 : (sSlot.readU8 (dataPtr (S.slots.slotPtr 0) + RewOff.burnMode) == 0) = true
    · rw [ite_eq_left hMode0] at hRun
      rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨_, sAfterCpi, hCpiBranch, hTail⟩
      have hBurn := tokenBurnSigned_preserves_slots S (iTok := ⟨5, by omega⟩) (iAcc := ⟨3, by omega⟩)
        (iMint := ⟨4, by omega⟩) (iAuth := ⟨2, by omega⟩) hFrMd
        (by omega) hSpMdRoom.2 hCpiBranch
      refine ⟨sAfterCpi, qp, ?_, hQpNat, fun h0 => absurd (h0 ▸ hPosB) (by decide),
        fun x hx => ?_, hTail⟩
      · refine ⟨?_, ?_⟩
        · rw [hBurn.1, u64_sub_toNat_noWrap (by
            change 344 ≤ _
            omega)]
          change 8 ≤ sMd.stackSp.toNat - 344
          omega
        · rw [hBurn.1, u64_sub_toNat_noWrap (by
            change 344 ≤ _
            omega)]
          omega
      · have hxBurn : ¬ stackOrRegion (S.slots.inDirtySlots [3, 4, 2]) x := by
          intro h
          rcases h with hLt | ⟨slot, hMem, hNd, hIn⟩
          · exact hx (Or.inl hLt)
          · apply hx (Or.inr ⟨slot, ?_, hNd, hIn⟩)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem ⊢
            rcases hMem with h3 | h4 | h2
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (Or.inl h4))
            · exact Or.inl h2
        exact (hBurn.2.2 x hxBurn).trans (hFrMd x (fun h => by
          rcases h with hLt | hF
          · exact hx (Or.inl hLt)
          · exact hF.elim))
    · rw [ite_eq_right hMode0] at hRun
      rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨_, sB1, hN7, hRun2⟩
      have hN7E := require_ok_elim hN7
      have hLenMs7 : 7 ≤ ms.length := by
        have hGe : (7 : UInt64).toNat ≤ (UInt64.ofNat ms.length).toNat :=
          UInt64.le_iff_toNat_le.mp (of_decide_eq_true hN7E.1)
        rw [UInt64.toNat_ofNat'] at hGe
        exact Nat.le_trans hGe (Nat.mod_le _ _)
      have hSB1 : sB1 = sMd := hN7E.2
      rw [hSB1] at hRun2
      rcases (bind_ok_iff _ _ _ _ _).mp hRun2 with ⟨sink, sB2, hNc6, hRun3⟩
      have hSB2 := nextCursor_state_eq hNc6
      rw [hSB2] at hRun3
      have hRun := hRun3
      have hNc6Pre : nextCursor (S.slots.slotPtr 5) S.slots.sPre = .ok sink S.slots.sPre := by
        have hEq5 : sMd.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) =
            S.slots.sPre.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) := by
          have hi := S.slots.slot_info (S.nonDup ⟨5, by omega⟩)
          dsimp only at hi
          have hP80 : (S.slots.slotPtr 5 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 5).toNat + 80 :=
            u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
          exact readU64_eq_of_memEqRange (by omega) (fun x hx => hFrMd x (fun h => by
            unfold inSpan at hx
            rcases h with hLt | hF
            · omega
            · exact hF.elim))
        have hDup5 : sMd.readU8 (S.slots.slotPtr 5) = S.slots.sPre.readU8 (S.slots.slotPtr 5) :=
          hFrMd _ (fun h => by
            have hi := S.slots.slot_info (S.nonDup ⟨5, by omega⟩)
            dsimp only at hi
            rcases h with hLt | hF
            · omega
            · exact hF.elim)
        unfold AccountView.nextCursor rawLoadU64 rawLoadU8 at hNc6 ⊢
        simp only [Bind.bind, SolanaM.bind, Pure.pure] at hNc6 ⊢
        rw [hDup5] at hNc6
        split at hNc6
        · rw [ite_eq_left (by assumption)]
          unfold SolanaM.bind SolanaM.pure at hNc6 ⊢
          dsimp only at hNc6 ⊢
          rw [hEq5] at hNc6
          cases hNc6
          rfl
        · rw [ite_eq_right (by assumption)]
          cases hNc6
          rfl
      have hE6 : sink = S.slots.slotPtr 6 := slotPtr_of_nextCursor S (by omega) hNc6Pre
      subst hE6
      have hRun := peelNd hRun
      obtain ⟨_, hRun⟩ := peelPk hRun
      rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨rAl, uAl, hNeA, hRunAl⟩
      have ⟨hUAl, _⟩ := hPubkeyEq hNeA
      rw [hUAl] at hRunAl
      obtain ⟨_, hRunDec⟩ := peelReq hRunAl
      rcases (bind_ok_iff _ _ _ _ _).mp hRunDec with ⟨tDec, _, hLdDec, hRunTcs⟩
      cases hLdDec
      rcases (bind_ok_iff _ _ _ _ _).mp hRunTcs with ⟨_, sAfterCpi, hTcs, hTail⟩
      have hTokLo : ACC_MEM_LO.toNat ≤ (S.slots.slotPtr 5).toNat := by
        have hi := S.slots.slot_info (S.nonDup ⟨5, by omega⟩)
        dsimp only at hi
        exact hi.1
      have hTokNW : (S.slots.slotPtr 5).toNat + 88 ≤ 2 ^ 64 := by
        have hi := S.slots.slot_info (S.nonDup ⟨5, by omega⟩)
        dsimp only at hi
        omega
      have hTokSplMd := tokenTransferCheckedSigned_default_spl hHMd
        (by omega) hSpMdRoom.2 hTokLo hTokNW hTcs
      have hTokId : S.slots.key ⟨5, by omega⟩ = splTokenProgId := by
        have hK5 : (keyPtr (S.slots.slotPtr 5)).toNat = (S.slots.slotPtr 5).toNat + 8 :=
          u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
        have hEqPk : readPubkey sMd (keyPtr (S.slots.slotPtr 5)) =
            readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 5)) := by
          unfold readPubkey
          have hW (off : UInt64) (ho : off.toNat + 8 ≤ 32) :
              sMd.readU64 (keyPtr (S.slots.slotPtr 5) + off) =
                S.slots.sPre.readU64 (keyPtr (S.slots.slotPtr 5) + off) := by
            have hOff : (keyPtr (S.slots.slotPtr 5) + off).toNat = (keyPtr (S.slots.slotPtr 5)).toNat + off.toNat :=
              u64_add_toNat_noWrap (by omega)
            exact readU64_eq_of_memEqRange (by omega) (fun x hx => hFrMd x (fun h => by
              unfold inSpan at hx
              rcases h with hLt | hF
              · omega
              · exact hF.elim))
          have h0 := hW 0 (by decide)
          rw [UInt64.add_zero] at h0
          rw [h0, hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]
        exact (f5.key.symm.trans hEqPk.symm).trans hTokSplMd
      have hFrTcs := splTransferCheckedSigned_bundle_frame S.slots
        (defaultCpiHandler_satisfies_cpiPolicyAgave pid)
        (iTok := ⟨5, by omega⟩) (iSrc := ⟨3, by omega⟩) (iMint := ⟨4, by omega⟩)
        (iDst := ⟨6, by omega⟩) (iAuth := ⟨2, by omega⟩)
        (S.nonDup ⟨5, by omega⟩) (S.nonDup ⟨3, by omega⟩) (S.nonDup ⟨6, by omega⟩) hTokId
        (dirty := []) (hFrMd.weaken (fun _ hf => hf.elim)) hHMd
        (by omega) hSpMdRoom.2 hTcs
      refine ⟨sAfterCpi, qp, ?_, hQpNat, fun h0 => absurd (h0 ▸ hPosB) (by decide),
        hFrTcs.2.2.2.2.2.2.2.2.2.weaken (fun x ⟨slot, hMem, hNd, hIn⟩ => by
          refine ⟨slot, ?_, hNd, hIn⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem ⊢
          rcases hMem with h3 | h6
          · exact Or.inr (Or.inl h3)
          · exact Or.inr (Or.inr (Or.inr h6))), hTail⟩
      refine ⟨?_, ?_⟩
      · rw [hFrTcs.1, u64_sub_toNat_noWrap (by
          change 448 ≤ _
          omega)]
        change 8 ≤ sMd.stackSp.toNat - 448
        omega
      · rw [hFrTcs.1, u64_sub_toNat_noWrap (by
          change 448 ≤ _
          omega)]
        omega
  · rw [ite_eq_right hPosB] at hRun
    have hB0 : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids) = 0 := by
      have hN := Nat.eq_zero_of_not_pos (fun hp => hPosB (UInt64.lt_iff_toNat_lt.mpr hp))
      exact UInt64.toNat_inj.mp hN
    refine ⟨sSlot, 0, ?_, ?_, fun _ => ⟨rfl, hFrSlot⟩,
      hFrSlot.weaken (fun _ hf => hf.elim), hRun⟩
    · unfold StackRoom
      rw [hSpSlot]
      have hSt : S.slots.sPre.stackSp.toNat = STACK_MEM_HI.toNat := rfl
      have h40 : (40 : UInt64).toNat = 40 := rfl
      have hGe : (40 : UInt64).toNat ≤ S.slots.sPre.stackSp.toNat := by
        rw [hSt]
        decide
      rw [u64_sub_toNat_noWrap hGe, hSt]
      exact ⟨by decide, by omega⟩
    · unfold epochQuotePaidNat batchPayoutNat
      rw [hB0]
      simp


end Percolator.Reward.Proofs
