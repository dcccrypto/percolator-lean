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

/-- The gate facts, read in state `s`: the market account is not the pool's live Core market (then IM pays 0 for the pool and Core has no charge path to it), or it is RESOLVED, or it holds no open position (zero OI, raw basis and active legs). That Core then cannot charge the buffer is Core's code, not a theorem here. -/
def NoChargePossible (s : SvmState) (pool mkt : AccountView) : Prop :=
  let m := AccountView.dataPtr mkt
  ¬ (readPubkey s (AccountView.ownerPtr mkt) = readPubkey s (AccountView.dataPtr pool + ImPool.percProg) ∧
     MktOff.size ≤ s.readU64 (mkt + ABI.accDataLenOffset) ∧
     s.readU32 (m + MktOff.magic) = MAGIC_MARKET ∧
     s.readU64 (m + MktOff.marketId) = s.readU64 (AccountView.dataPtr pool + ImPool.marketId)) ∨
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

/-- No real staker holds tranche shares: the dead shares (no holder) are left, so the junior covers no real staker (v5). -/
def NoRealStaker (s : SvmState) (cfg : AccountView) : Prop :=
  s.readU64 (AccountView.dataPtr cfg + CfgOff.seniorShares) ≤ DEAD_SHARES

/-- `juniorGateChk_spec`: the statement is the signature below. -/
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

/-- `junior_withdraw_gated`: the statement is the signature below. -/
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

/-- v6: the notice facts `requireNotice cData amount` checks, read in state `s`: the amount is within the announced release, a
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

/-- `junior_withdraw_noticed`: the statement is the signature below. -/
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

/-- `deposit_min_junior_mandatory`: the statement is the signature below. -/
theorem deposit_min_junior_mandatory : ∀ (input : Ptr) (s t : SvmState), handleDepositSenior input s = .ok () t →
    ∃ r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr, parseIxOnly input s = .ok r s ∧ 25 ≤ r.2.2.1.len := by
  intro input s t h
  unfold handleDepositSenior at h
  iterate 2 svm_peel_step_ext h
  rename_i r
  exact ⟨r, hp, hg.2⟩

/-- The facts, read in state `s`, that make the account at the receipt key the tranche's own IM receipt: IM owns it, it is a full-size receipt,
    and it names this pool and this tranche's PDA (`pda3Eq`: the hash of the cfg key and bump equals the key stored as the receipt's owner). -/
def OwnReceipt (s : SvmState) (cfg pool imRec : AccountView) : Prop :=
  readPubkey s (AccountView.ownerPtr imRec) = readPubkey s (AccountView.dataPtr cfg + CfgOff.imProg) ∧
  ImRec.size ≤ s.readU64 (imRec + ABI.accDataLenOffset) ∧
  s.readU32 (AccountView.dataPtr imRec + 0) = ImRec.marker ∧
  readPubkey s (AccountView.dataPtr imRec + ImRec.pool) = readPubkey s (AccountView.keyPtr pool) ∧
  ∃ t, pda3Eq TAG_BTRN (AccountView.keyPtr cfg) (s.readU8 (AccountView.dataPtr cfg + CfgOff.bump)) (AccountView.ownerPtr cfg)
    (AccountView.dataPtr imRec + ImRec.owner) s = .ok true t

set_option maxHeartbeats 1000000 in
/-- `ownReceipt_spec`: the statement is the signature below. -/
theorem ownReceipt_spec {cfg pool imRec : AccountView} {s t : SvmState}
    (h : ownReceipt cfg pool imRec s = .ok 1 t) : OwnReceipt s cfg pool imRec := by
  have h01 : ∀ {a b : SvmState}, (SvmStep.ok (0 : UInt64) a) = SvmStep.ok 1 b → False := by
    intro a b e; injection e with e1 _; exact absurd e1 (by decide)
  unfold ownReceipt at h
  svm_peel_ext_all h
  split at h
  · exact (h01 h).elim
  rename_i h1
  svm_peel_ext_all h
  split at h
  · exact (h01 h).elim
  rename_i h2
  svm_peel_ext_all h
  split at h
  · exact (h01 h).elim
  rename_i h3
  svm_peel_ext_all h
  split at h
  · exact (h01 h).elim
  rename_i h4
  svm_peel_ext_all h
  obtain ⟨b, s5, hb, h5⟩ := (bind_ok_iff ..).mp h
  cases b with
  | false => exact (h01 h5).elim
  | true => exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4, s5, hb⟩

/-- `liveNav_foreign_receipt`: the statement is the signature below. -/
theorem liveNav_foreign_receipt {cfg pool imRec mkt : AccountView} {s t : SvmState} {v : UInt64}
    (h : liveNav cfg pool imRec mkt s = .ok v t) (hn : ¬ OwnReceipt s cfg pool imRec) : v = 0 := by
  unfold liveNav at h
  obtain ⟨b, s1, hb, h1⟩ := (bind_ok_iff ..).mp h
  by_cases hb1 : b = 1
  · subst hb1; exact absurd (ownReceipt_spec hb) hn
  · have hc : (b != 1) = true := by simpa using hb1
    simp only [hc, ↓reduceIte] at h1; cases h1; rfl

/-- `syncNow_foreign_receipt`: the statement is the signature below. -/
theorem syncNow_foreign_receipt {cfg pool imRec mkt : AccountView} {s t : SvmState} {v : UInt64}
    (h : syncNow cfg pool imRec mkt s = .ok v t) (hn : ¬ OwnReceipt s cfg pool imRec) :
    v = 0 ∧ ∃ s1 s2, liveNav cfg pool imRec mkt s = .ok 0 s1 ∧ applySettle (AccountView.dataPtr cfg) 0 s1 = .ok () s2 := by
  unfold syncNow at h
  obtain ⟨v0, s1, hv, h1⟩ := (bind_ok_iff ..).mp h
  have hz := liveNav_foreign_receipt hv hn
  subst hz
  obtain ⟨u, s2, ha, h2⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨now, s3, _, h3⟩ := (bind_ok_iff ..).mp h2
  obtain ⟨u4, s4, _, h4⟩ := (bind_ok_iff ..).mp h3
  cases h4
  exact ⟨rfl, s1, s2, hv, ha⟩

/-- `checkInitParams_live`: the statement is the signature below. -/
theorem checkInitParams_live {p : Ptr} {s t : SvmState} {u : Unit} (h : checkInitParams p s = .ok u t) :
    s.readU64 (p + 32) = 0 := by
  unfold checkInitParams at h
  svm_peel_ext_all h
  assumption

/-- `init_exit_mode_live`: the statement is the signature below. -/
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
