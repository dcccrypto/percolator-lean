/-
  Companions.BufferTrancheVerify: handler-level theorems for BufferTranche v4/v5 (council lean-buffertranche-r1 #6 / r2 #3 / r3 #3:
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
  case isFalse hc =>
    refine Or.inl ?_
    intro ⟨h1, h2, _, _⟩
    apply hc
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h1, h2⟩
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
    intro ⟨_, _, h3, h4⟩
    apply hc
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨h3, h4⟩


theorem marketGate_pure {pool mkt : AccountView} {s t : SvmState} {g : UInt8}
    (h : marketGate pool mkt s = .ok g t) : t = s := by
  unfold marketGate at h
  svm_peel_ext_all h
  split at h
  · svm_peel_ext_all h
    split at h
    · svm_peel_ext_all h
      cases h; rfl
    · cases h; rfl
  · cases h; rfl

instance (c : AccountView) (p : Ptr) : SvmPeel.PureOp (checkCfg c p) := ⟨by unfold checkCfg; pure_auto⟩

theorem pin_ok {acc : AccountView} {cData off err : UInt64} {s t : SvmState} {u : Unit}
    (h : pin acc cData off err s = .ok u t) :
    readPubkey s (AccountView.keyPtr acc) = readPubkey s (cData + off) ∧ t = s := by
  unfold pin at h
  svm_peel_ext_all h
  obtain ⟨hc, e⟩ := (require_ok_iff _ _ _ _ _).mp h
  exact ⟨by simpa using hc, e⟩

/-- No real staker holds tranche shares: only the dead shares (no holder) are left, so the junior protects nobody (v5). -/
def NoRealStaker (s : SvmState) (cfg : AccountView) : Prop :=
  s.readU64 (AccountView.dataPtr cfg + CfgOff.seniorShares) ≤ DEAD_SHARES

/-- **Gate lemma (junior)**: if `juniorGateChk` succeeds from `s`, then the state is unchanged, `cfg` passed `checkCfg`, `pool` and
    `mkt` are the cfg's pinned pool and market, a non-OPEN answer means that IN `s` the market cannot be charged for any leg that
    exists (`NoChargePossible`), and an OPEN answer means no real staker holds shares (`NoRealStaker`). -/
theorem juniorGateChk_spec {cfg pool mkt : AccountView} {progId : Ptr} {s t : SvmState} {g : UInt8}
    (h : juniorGateChk cfg pool mkt progId s = .ok g t) :
    t = s ∧ checkCfg cfg progId s = .ok () s ∧
    readPubkey s (AccountView.keyPtr pool) = readPubkey s (AccountView.dataPtr cfg + CfgOff.pool) ∧
    readPubkey s (AccountView.keyPtr mkt) = readPubkey s (AccountView.dataPtr cfg + CfgOff.mkt) ∧
    (g ≠ GATE_OPEN → NoChargePossible s pool mkt) ∧ (g = GATE_OPEN → NoRealStaker s cfg) := by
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
  cases u0
  split at h4
  · rename_i hop
    have hop0 : g0 = GATE_OPEN := by simpa using hop
    obtain ⟨m, s6, hld, h6⟩ := (bind_ok_iff ..).mp h4
    have e6 : s6 = s := PureM.eq_state (PureM.loadU64 _ _) hld
    have hm : m = s.readU64 (AccountView.dataPtr cfg + CfgOff.seniorShares) := by
      unfold loadU64 at hld; svm_peel_ext_all hld; cases hld; rfl
    rw [e6] at h6
    obtain ⟨u4, s7, hrq, h7⟩ := (bind_ok_iff ..).mp h6
    obtain ⟨hc, e7⟩ := (require_ok_iff _ _ _ _ _).mp hrq
    rw [e7] at h7
    cases h7
    refine ⟨rfl, hcc, k1, k2, fun hne => absurd hop0 hne, fun _ => ?_⟩
    unfold NoRealStaker; rw [← hm]; simpa using hc
  · rename_i hop
    have hne : g0 ≠ GATE_OPEN := by simpa using hop
    cases h4
    exact ⟨rfl, hcc, k1, k2, fun _ => marketGate_spec hmg hne, fun he => absurd he hne⟩

/-- **THEOREM (`junior_withdraw_gated`, handler level; v5)**: every successful `JuniorWithdraw` (op 7) ran, in the state `s` it
    started from (before any write), on the accounts the instruction lists: `cfg` passed `checkCfg`, the pool (account 6) and the
    market (account 8) are the cfg's pinned pool and market, and in `s` EITHER that market could not be charged for any leg that
    existed (`NoChargePossible`: not the pool's live Core market, or RESOLVED, or zero OI, raw basis and active legs) OR no real
    staker held tranche shares (`NoRealStaker`, v5: the junior protected nobody). So while real stakers are in, the creator never
    takes junior value out while a loss Core has not charged may exist on chain. What this does NOT prove: Core's own behaviour
    (that charges need ACTIVE/WINDDOWN and an open leg counted by these counters; DESIGN.md §1 cites the code, and Toly proves
    RESOLVED absorbing per compiled op, `MktBufStepLaw`), and IM's payout (measured from the token transfer by `exitIm`). -/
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
      (NoChargePossible s pool mkt ∨ NoRealStaker s r.2.1) := by
  intro input s t h
  unfold handleJuniorWithdraw at h
  svm_peel_ext_all h
  obtain ⟨g, s1, hg, _⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hcc, k1, k2, hn, hr⟩ := juniorGateChk_spec hg
  rename_i r _ owner c1 destTok c2 staging c3 tranchePda c4 imRec c5 pool c6 dex c7 mkt c8 _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hor : NoChargePossible s pool mkt ∨ NoRealStaker s r.2.1 := by
    by_cases ho : g = GATE_OPEN
    · exact Or.inr (hr ho)
    · exact Or.inl (hn ho)
  exact ⟨r, hp, owner, destTok, staging, tranchePda, imRec, pool, dex, mkt, c1, c2, c3, c4, c5, c6, c7, c8, hcc, k1, k2, hor⟩

/-- v6: the notice facts `requireNotice cData amount` checks, read in state `s`: the amount is covered by the announced release, a
    notice exists, and the clock (the `sysGetClock` read that `getSlot` makes from `s`) is inside the notice's use window
    `[jUnlock, jUnlock + exitDelay + exitWindow]` (model `noticeUsable`). -/
def NoticeOk (s : SvmState) (cData : Ptr) (amount : UInt64) : Prop :=
  amount ≤ s.readU64 (cData + CfgOff.jPending) ∧ 0 < s.readU64 (cData + CfgOff.jUnlock) ∧
  ∃ now t, getSlot s = .ok now t ∧ s.readU64 (cData + CfgOff.jUnlock) ≤ now ∧
    now - s.readU64 (cData + CfgOff.jUnlock) ≤ s.readU64 (cData + CfgOff.exitDelay) + s.readU64 (cData + CfgOff.exitWindow)

theorem requireNotice_spec {cData : Ptr} {amount : UInt64} {s t : SvmState} {u : Unit}
    (h : requireNotice cData amount s = .ok u t) : NoticeOk s cData amount := by
  unfold requireNotice at h
  obtain ⟨jp, s1, h1, h1'⟩ := (bind_ok_iff ..).mp h
  have e1 : s1 = s := PureM.eq_state (PureM.loadU64 _ _) h1
  have v1 : jp = s.readU64 (cData + CfgOff.jPending) := by unfold loadU64 at h1; svm_peel_ext_all h1; cases h1; rfl
  rw [e1] at h1'
  obtain ⟨ju, s2, h2, h2'⟩ := (bind_ok_iff ..).mp h1'
  have e2 : s2 = s := PureM.eq_state (PureM.loadU64 _ _) h2
  have v2 : ju = s.readU64 (cData + CfgOff.jUnlock) := by unfold loadU64 at h2; svm_peel_ext_all h2; cases h2; rfl
  rw [e2] at h2'
  obtain ⟨d, s3, h3, h3'⟩ := (bind_ok_iff ..).mp h2'
  have e3 : s3 = s := PureM.eq_state (PureM.loadU64 _ _) h3
  have v3 : d = s.readU64 (cData + CfgOff.exitDelay) := by unfold loadU64 at h3; svm_peel_ext_all h3; cases h3; rfl
  rw [e3] at h3'
  obtain ⟨w, s4, h4, h4'⟩ := (bind_ok_iff ..).mp h3'
  have e4 : s4 = s := PureM.eq_state (PureM.loadU64 _ _) h4
  have v4 : w = s.readU64 (cData + CfgOff.exitWindow) := by unfold loadU64 at h4; svm_peel_ext_all h4; cases h4; rfl
  rw [e4] at h4'
  obtain ⟨u5, s5, h5, h5'⟩ := (bind_ok_iff ..).mp h4'
  obtain ⟨c5, e5⟩ := (require_ok_iff _ _ _ _ _).mp h5
  rw [e5] at h5'
  obtain ⟨now, s6, h6, h6'⟩ := (bind_ok_iff ..).mp h5'
  obtain ⟨c6, _⟩ := (require_ok_iff _ _ _ _ _).mp h6'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c5 c6
  subst v1 v2 v3 v4
  exact ⟨c5.1, by have := c5.2; exact this, now, s6, h6, c6.1, c6.2⟩

/-- **THEOREM (`junior_withdraw_noticed`, handler level; v6, council lean-buffertranche-r5 VETO + #2)**: every successful
    `JuniorWithdraw` (op 7) either ran on a market whose gate was FINAL in the state `s` it started from (then `NoChargePossible`), or,
    in that same `s` before any write, the amount it was asked for (ix word 1) was covered by a notice that had matured and had not
    expired (`NoticeOk`: `amount <= jPending`, `jUnlock <= clock <= jUnlock + exitDelay + exitWindow`). This holds with or without real
    stakers (rule and consequences: docs/btranche-design.md section 7.1, JUNIOR-RELEASE; model `release_keeps_kept`).
    With real stakers `junior_withdraw_gated` still adds `NoChargePossible`. -/
theorem junior_withdraw_noticed : ∀ (input : Ptr) (s t : SvmState), handleJuniorWithdraw input s = .ok () t →
    ∃ r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr, parseIxOnly input s = .ok r s ∧
    ∃ owner destTok staging tranchePda imRec pool dex mkt : AccountView,
      AccountView.nextCursor r.2.1 s = .ok owner s ∧ AccountView.nextCursor owner s = .ok destTok s ∧
      AccountView.nextCursor destTok s = .ok staging s ∧ AccountView.nextCursor staging s = .ok tranchePda s ∧
      AccountView.nextCursor tranchePda s = .ok imRec s ∧ AccountView.nextCursor imRec s = .ok pool s ∧
      AccountView.nextCursor pool s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      checkCfg r.2.1 r.2.2.2 s = .ok () s ∧
      readPubkey s (AccountView.keyPtr pool) = readPubkey s (AccountView.dataPtr r.2.1 + CfgOff.pool) ∧
      readPubkey s (AccountView.keyPtr mkt) = readPubkey s (AccountView.dataPtr r.2.1 + CfgOff.mkt) ∧
      (NoChargePossible s pool mkt ∨ NoRealStaker s r.2.1) ∧
      ((∃ g : UInt8, juniorGateChk r.2.1 pool mkt r.2.2.2 s = .ok GATE_FINAL s ∧ g = GATE_FINAL ∧ NoChargePossible s pool mkt) ∨
       NoticeOk s (AccountView.dataPtr r.2.1) (s.readU64 (r.2.2.1.ptr + 1))) := by
  intro input s t h
  unfold handleJuniorWithdraw at h
  svm_peel_ext_all h
  obtain ⟨g, s1, hg, hrest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨e1, hcc, k1, k2, hn, hr⟩ := juniorGateChk_spec hg
  rename_i r _ owner c1 destTok c2 staging c3 tranchePda c4 imRec c5 pool c6 dex c7 mkt c8 _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hor : NoChargePossible s pool mkt ∨ NoRealStaker s r.2.1 := by
    by_cases ho : g = GATE_OPEN
    · exact Or.inr (hr ho)
    · exact Or.inl (hn ho)
  rw [e1] at hrest hg
  obtain ⟨amt, s2, ha, hrest2⟩ := (bind_ok_iff ..).mp hrest
  have e2 : s2 = s := PureM.eq_state (PureM.loadU64 _ _) ha
  have va : amt = s.readU64 (r.2.2.1.ptr + 1) := by unfold loadU64 at ha; svm_peel_ext_all ha; cases ha; rfl
  rw [e2] at hrest2
  refine ⟨r, hp, owner, destTok, staging, tranchePda, imRec, pool, dex, mkt, c1, c2, c3, c4, c5, c6, c7, c8, hcc, k1, k2, hor, ?_⟩
  by_cases hf : g = GATE_FINAL
  · subst hf
    refine Or.inl ⟨GATE_FINAL, hg, rfl, hn (by decide)⟩
  · refine Or.inr ?_
    have hne : (g != GATE_FINAL) = true := by simpa using hf
    simp only [hne, ↓reduceIte] at hrest2
    obtain ⟨u3, s3, hn3, _⟩ := (bind_ok_iff ..).mp hrest2
    rw [← va]
    exact requireNotice_spec hn3

/-- **THEOREM (`deposit_min_junior_mandatory`, handler level; v6, council lean-buffertranche-r5 VETO)**: every successful
    `DepositSenior` (op 1) carried at least 25 bytes of instruction data, i.e. the `minJunior` word: the 17 B v4/v5 form without it is
    refused. (The runtime then requires `juniorKept >= minJunior`, else 1085; that check runs after the IM deposit CPI and is tested,
    `e2e/btranche-findings5-e2e.ts` r5-1, with mutant `nominjunior`.) -/
theorem deposit_min_junior_mandatory : ∀ (input : Ptr) (s t : SvmState), handleDepositSenior input s = .ok () t →
    ∃ r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr, parseIxOnly input s = .ok r s ∧ 25 ≤ r.2.2.1.len := by
  intro input s t h
  unfold handleDepositSenior at h
  iterate 2 svm_peel_step_ext h
  rename_i r
  exact ⟨r, hp, hg.2⟩

/-- `checkInitParams` succeeds only if the `exitMode` word of the instruction data is 0. -/
theorem checkInitParams_live {p : Ptr} {s t : SvmState} {u : Unit} (h : checkInitParams p s = .ok u t) :
    s.readU64 (p + 32) = 0 := by
  unfold checkInitParams at h
  svm_peel_ext_all h
  assumption

/-- **THEOREM (`init_exit_mode_live`, handler level; v5, council r4 veto)**: every successful `InitTranche` (op 0) was given
    `exitMode = 0` (the u64 at instruction-data offset 32). So no tranche cfg of this program is in the v4 strict mode that let one
    open position, anyone's, block every staker exit indefinitely; and `CompleteExit` reads no market gate at all. -/
theorem init_exit_mode_live : ∀ (input : Ptr) (s t : SvmState), handleInit input s = .ok () t →
    ∃ r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr, parseIxOnly input s = .ok r s ∧
      s.readU64 (r.2.2.1.ptr + 32) = 0 := by
  intro input s t h
  unfold handleInit at h
  svm_peel_ext_all h
  obtain ⟨u, s1, hc, _⟩ := (bind_ok_iff ..).mp h
  rename_i r _
  exact ⟨r, hp, checkInitParams_live hc⟩

end Companions.BufferTranche.Verify
