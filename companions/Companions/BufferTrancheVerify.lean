/-
  Companions.BufferTrancheVerify: handler-level theorems for BufferTranche v4 (council lean-buffertranche-r1 #6 / r2 #3 / r3 #3:
  theorems about the code that is lowered to the certified ELF, not only about the Nat model).
  Style of `Companions/PositionCustodyVerify.lean` (Toly's `Percolator/Verify/TypedCompanionSuite.lean:56-67`).
  Not part of the ELF (the entrypoint is `Companions.BufferTranche.entrypoint`).
-/
import Companions.BufferTranche
import LeanSVM.Verify
import LeanSVM.Verify.PeelFrameAuto

namespace Companions.BufferTranche.Verify

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SvmPeel
open Companions.BufferTranche
open LeanSVM.Verify.DoStep LeanSVM.Verify.PeelFrameAuto
open Percolator

local macro "pure_auto" : tactic => `(tactic| repeat (first
  | exact PureM.pure _ | exact PureM.require _ _ | exact PureM.rawLoadU8 _ | exact PureM.rawLoadU64 _
  | exact PureM.loadU8 _ _ | exact PureM.loadU32 _ _ | exact PureM.loadU64 _ _ | exact PureM.pubkeyEq _ _
  | exact PureM.dataLen _ | exact PureM.isWritable _ | exact PureM.numAccounts _ | exact PureM.skipAccounts _ _
  | exact PureM.nextCursor _ | exact PureM.isExecutable _
  | exact PureM.requireNonDup _ _ | exact PureM.requireKeyEq _ _ _ | refine PureM.bind ?_ fun _ => ?_))

instance (a : AccountView) : PureOp (Companions.BufferTranche.requireNonDup a) :=
  ⟨by unfold Companions.BufferTranche.requireNonDup; pure_auto⟩

/-- The gate facts, read in state `s`: the market account is not the pool's live Core market (then IM pays 0 for the pool and Core
    can never charge it), or it is RESOLVED, or it holds no open position (zero OI, raw basis and active legs). -/
def NoChargePossible (s : SvmState) (pool mkt : AccountView) : Prop :=
  let m := AccountView.dataPtr mkt
  ¬ (readPubkey s (AccountView.ownerPtr mkt) = readPubkey s (AccountView.dataPtr pool + InsuranceModule.InsPoolOff.percolatorProg) ∧
     MktOff.size ≤ s.readU64 (mkt + ABI.accDataLenOffset) ∧
     s.readU32 (m + MktOff.magic) = MAGIC_MARKET ∧
     s.readU64 (m + MktOff.marketId) = s.readU64 (AccountView.dataPtr pool + InsuranceModule.InsPoolOff.marketId)) ∨
  s.readU8 (m + MktOff.status) = STATUS_RESOLVED ∨
  (s.readU64 (m + MktOff.oiLong) = 0 ∧ s.readU64 (m + MktOff.oiShort) = 0 ∧ s.readU64 (m + MktOff.rawBasisLong) = 0 ∧
   s.readU64 (m + MktOff.rawBasisShort) = 0 ∧ s.readU64 (m + MktOff.activeLegs) = 0)

theorem marketGate_spec {pool mkt : AccountView} {s t : SvmState} {g : UInt8}
    (h : marketGate pool mkt s = .ok g t) (hg : g ≠ GATE_OPEN) : NoChargePossible s pool mkt := by
  unfold marketGate at h
  svm_peel_ext_all h
  split at h
  · rename_i hc
    svm_peel_ext_all h
    have hgv : gateCode true (s.readU8 (mkt.dataPtr + MktOff.status)) (s.readU64 (mkt.dataPtr + MktOff.oiLong))
        (s.readU64 (mkt.dataPtr + MktOff.oiShort)) (s.readU64 (mkt.dataPtr + MktOff.rawBasisLong))
        (s.readU64 (mkt.dataPtr + MktOff.rawBasisShort)) (s.readU64 (mkt.dataPtr + MktOff.activeLegs)) = g := by
      cases h; rfl
    rw [← hgv] at hg
    rcases gate_nonzero_no_open_position _ _ _ _ _ _ _ hg with hl | hr | hz
    · exact absurd hl (by decide)
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr hz)
  · rename_i hc
    refine Or.inl ?_
    intro ⟨h1, h2, h3, h4⟩
    apply hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩


theorem marketGate_pure {pool mkt : AccountView} {s t : SvmState} {g : UInt8}
    (h : marketGate pool mkt s = .ok g t) : t = s := by
  unfold marketGate at h
  svm_peel_ext_all h
  split at h
  · svm_peel_ext_all h
    cases h; rfl
  · cases h; rfl

instance (c : AccountView) (p : Ptr) : SvmPeel.PureOp (checkCfg c p) := ⟨by unfold checkCfg; pure_auto⟩

theorem pin_ok {acc : AccountView} {cData off err : UInt64} {s t : SvmState} {u : Unit}
    (h : pin acc cData off err s = .ok u t) :
    readPubkey s (AccountView.keyPtr acc) = readPubkey s (cData + off) ∧ t = s := by
  unfold pin at h
  svm_peel_ext_all h
  obtain ⟨hc, e⟩ := (require_ok_iff _ _ _ _ _).mp h
  exact ⟨by simpa using hc, e⟩

/-- **Gate lemma (junior)**: if `juniorGateChk` succeeds from `s`, then the state is unchanged, `cfg` passed `checkCfg`, `pool` and
    `mkt` are the cfg's pinned pool and market, the gate is not OPEN, and IN `s` the market cannot be charged for any leg that
    exists (`NoChargePossible`). -/
theorem juniorGateChk_spec {cfg pool mkt : AccountView} {progId : Ptr} {s t : SvmState} {g : UInt8}
    (h : juniorGateChk cfg pool mkt progId s = .ok g t) :
    t = s ∧ checkCfg cfg progId s = .ok () s ∧
    readPubkey s (AccountView.keyPtr pool) = readPubkey s (AccountView.dataPtr cfg + CfgOff.pool) ∧
    readPubkey s (AccountView.keyPtr mkt) = readPubkey s (AccountView.dataPtr cfg + CfgOff.mkt) ∧
    g ≠ GATE_OPEN ∧ NoChargePossible s pool mkt := by
  unfold juniorGateChk at h
  obtain ⟨u0, s1, hcc, h1⟩ := (bind_ok_iff ..).mp h
  have e1 : s1 = s := PureM.eq_state (SvmPeel.PureOp.pureM) hcc
  rw [e1] at h1 hcc
  obtain ⟨u1, s2, hp1, h2⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨k1, e2⟩ := pin_ok hp1
  rw [e2] at h2
  obtain ⟨u2, s3, hp2, h3⟩ := (bind_ok_iff ..).mp h2
  obtain ⟨k2, e3⟩ := pin_ok hp2
  rw [e3] at h3
  obtain ⟨g0, s4, hmg, h4⟩ := (bind_ok_iff ..).mp h3
  have e4 := marketGate_pure hmg
  rw [e4] at h4
  obtain ⟨u3, s5, hrq, h5⟩ := (bind_ok_iff ..).mp h4
  obtain ⟨hc, e5⟩ := (require_ok_iff _ _ _ _ _).mp hrq
  rw [e5] at h5
  have hne : g0 ≠ GATE_OPEN := by simpa using hc
  cases h5
  cases u0
  exact ⟨rfl, hcc, k1, k2, hne, marketGate_spec hmg hne⟩

/-- **THEOREM (`junior_withdraw_gated`, handler level)**: every successful `JuniorWithdraw` (op 7) ran, in the state `s` it started
    from (before any write), on the accounts the instruction lists: `cfg` passed `checkCfg`, the pool (account 6) and the market
    (account 8) are the cfg's pinned pool and market, and in `s` that market could not be charged for any leg that existed
    (`NoChargePossible`: not the pool's live Core market, or RESOLVED, or zero OI, raw basis and active legs). So the creator never
    takes junior value out while a loss Core has not charged may exist on chain. What this does NOT prove: Core's own behaviour
    (that charges need ACTIVE/WINDDOWN and an open leg counted by these counters; DESIGN.md §1 cites the code and Toly's
    `MktBufStepLaw`), and IM's payout (measured from the token transfer by `exitIm`). -/
theorem junior_withdraw_gated : ∀ (input : Ptr) (s t : SvmState), handleJuniorWithdraw input s = .ok () t →
    ∃ r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr, parseIxOnly input s = .ok r s ∧
    ∃ owner destTok staging tranchePda imRec pool dex mkt : AccountView,
      AccountView.nextCursor r.2.1 s = .ok owner s ∧ AccountView.nextCursor owner s = .ok destTok s ∧
      AccountView.nextCursor destTok s = .ok staging s ∧ AccountView.nextCursor staging s = .ok tranchePda s ∧
      AccountView.nextCursor tranchePda s = .ok imRec s ∧ AccountView.nextCursor imRec s = .ok pool s ∧
      AccountView.nextCursor pool s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      checkCfg r.2.1 r.2.2.2 s = .ok () s ∧
      readPubkey s (AccountView.keyPtr pool) = readPubkey s (AccountView.dataPtr r.2.1 + CfgOff.pool) ∧
      readPubkey s (AccountView.keyPtr mkt) = readPubkey s (AccountView.dataPtr r.2.1 + CfgOff.mkt) ∧
      NoChargePossible s pool mkt := by
  intro input s t h
  unfold handleJuniorWithdraw at h
  svm_peel_ext_all h
  obtain ⟨g, s1, hg, _⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hcc, k1, k2, _, hn⟩ := juniorGateChk_spec hg
  rename_i r _ owner c1 destTok c2 staging c3 tranchePda c4 imRec c5 pool c6 dex c7 mkt c8 _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨r, hp, owner, destTok, staging, tranchePda, imRec, pool, dex, mkt, c1, c2, c3, c4, c5, c6, c7, c8, hcc, k1, k2, hn⟩

/-- **Gate lemma (strict stakers)**: if `strictGateChk` succeeds from `s`, the state is unchanged, `cfg` passed `checkCfg`, `pool`
    and `mkt` are the cfg's pinned pool and market, and if the cfg is strict (`exitMode != 0`) the market cannot be charged in `s`. -/
theorem strictGateChk_spec {cfg pool mkt : AccountView} {progId : Ptr} {s t : SvmState} {u : Unit}
    (h : strictGateChk cfg pool mkt progId s = .ok u t) :
    t = s ∧ checkCfg cfg progId s = .ok () s ∧
    readPubkey s (AccountView.keyPtr pool) = readPubkey s (AccountView.dataPtr cfg + CfgOff.pool) ∧
    readPubkey s (AccountView.keyPtr mkt) = readPubkey s (AccountView.dataPtr cfg + CfgOff.mkt) ∧
    (s.readU64 (AccountView.dataPtr cfg + CfgOff.exitMode) ≠ 0 → NoChargePossible s pool mkt) := by
  unfold strictGateChk at h
  obtain ⟨u0, s1, hcc, h1⟩ := (bind_ok_iff ..).mp h
  have e1 : s1 = s := PureM.eq_state (SvmPeel.PureOp.pureM) hcc
  rw [e1] at h1 hcc
  obtain ⟨u1, s2, hp1, h2⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨k1, e2⟩ := pin_ok hp1
  rw [e2] at h2
  obtain ⟨u2, s3, hp2, h3⟩ := (bind_ok_iff ..).mp h2
  obtain ⟨k2, e3⟩ := pin_ok hp2
  rw [e3] at h3
  obtain ⟨m, s4, hld, h4⟩ := (bind_ok_iff ..).mp h3
  have e4 : s4 = s := PureM.eq_state (PureM.loadU64 _ _) hld
  have hm : m = s.readU64 (AccountView.dataPtr cfg + CfgOff.exitMode) := by
    unfold loadU64 at hld; svm_peel_ext_all hld; cases hld; rfl
  rw [e4] at h4
  cases u0
  split at h4
  · rename_i hne
    obtain ⟨g0, s5, hmg, h5⟩ := (bind_ok_iff ..).mp h4
    have e5 := marketGate_pure hmg
    rw [e5] at h5
    obtain ⟨hc, e6⟩ := (require_ok_iff _ _ _ _ _).mp h5
    have hg : g0 ≠ GATE_OPEN := by simpa using hc
    exact ⟨e6, hcc, k1, k2, fun _ => marketGate_spec hmg hg⟩
  · rename_i heq
    cases h4
    refine ⟨rfl, hcc, k1, k2, fun hx => absurd ?_ hx⟩
    rw [← hm]; simpa using heq

set_option maxHeartbeats 2000000 in
/-- **THEOREM (`complete_exit_strict_gated`, handler level)**: every successful `CompleteExit` (op 5) ran, from the state `s` it
    started in, on the accounts it lists: `cfg` passed `checkCfg`, the pool (account 7) and market (account 9) are the cfg's pinned
    pool and market, and if the cfg is strict (`exitMode != 0`), in `s` that market could not be charged for any leg that existed
    (`NoChargePossible`). So in strict mode no staker is paid ahead of a loss Core has not charged. Live cfgs (`exitMode = 0`) make
    no such claim (Toly's IM rule; bounded by `exit_before_charge_bound`). Same limits as `junior_withdraw_gated`. -/
theorem complete_exit_strict_gated : ∀ (input : Ptr) (s t : SvmState), handleCompleteExit input s = .ok () t →
    ∃ r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr, parseIxOnly input s = .ok r s ∧
    ∃ rec_ owner destTok staging tranchePda imRec pool dex mkt : AccountView,
      AccountView.nextCursor r.2.1 s = .ok rec_ s ∧ AccountView.nextCursor rec_ s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok destTok s ∧ AccountView.nextCursor destTok s = .ok staging s ∧
      AccountView.nextCursor staging s = .ok tranchePda s ∧ AccountView.nextCursor tranchePda s = .ok imRec s ∧
      AccountView.nextCursor imRec s = .ok pool s ∧ AccountView.nextCursor pool s = .ok dex s ∧
      AccountView.nextCursor dex s = .ok mkt s ∧
      checkCfg r.2.1 r.2.2.2 s = .ok () s ∧
      readPubkey s (AccountView.keyPtr pool) = readPubkey s (AccountView.dataPtr r.2.1 + CfgOff.pool) ∧
      readPubkey s (AccountView.keyPtr mkt) = readPubkey s (AccountView.dataPtr r.2.1 + CfgOff.mkt) ∧
      (s.readU64 (AccountView.dataPtr r.2.1 + CfgOff.exitMode) ≠ 0 → NoChargePossible s pool mkt) := by
  intro input s t h
  unfold handleCompleteExit at h
  svm_peel_ext_all h
  obtain ⟨u, s1, hg, _⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hcc, k1, k2, hn⟩ := strictGateChk_spec hg
  rename_i r _ rec_ c0 owner c1 destTok c2 staging c3 tranchePda c4 imRec c5 pool c6 dex c7 mkt c8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨r, hp, rec_, owner, destTok, staging, tranchePda, imRec, pool, dex, mkt, c0, c1, c2, c3, c4, c5, c6, c7, c8, hcc, k1, k2, hn⟩

end Companions.BufferTranche.Verify
