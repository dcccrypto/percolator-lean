/-
  Companions.LockVerify: what `Lock` (RiskController op 23) promises, about the compiled functions of Companions.RiskController. Not part of an ELF.

  1. `setDials_needs_key`, `report_needs_key`: with no key in the cfg neither instruction can succeed, whoever signs.
  2. `writeLock_ok`: Lock leaves no key in either field and stores the time. `lock_ok`: it asks for the key that it takes away, signed; and once the pool is
     locked, for the LP authority and a time that is no earlier.
  3. `lpWithdraw_waits`: from a locked pool on an ACTIVE market no money leaves before that time.
  Not here: that no other instruction writes these bytes (ci/check-lock-fields.py and e2e/rw/lock.ts "every").
-/
import Companions.RiskController
import LeanSVM.Verify
import LeanSVM.Verify.PeelFrameAuto

namespace Companions.RiskController.LockVerify

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.DoStep LeanSVM.Verify.PeelFrameAuto
open Percolator Companions.RiskController

local macro "pure_auto" : tactic => `(tactic| repeat (first
  | exact PureM.pure _ | exact PureM.require _ _ | exact PureM.rawLoadU8 _ | exact PureM.rawLoadU64 _
  | exact PureM.loadU8 _ _ | exact PureM.loadU32 _ _ | exact PureM.loadU64 _ _ | exact PureM.pubkeyEq _ _
  | exact PureM.dataLen _ | exact PureM.isWritable _ | exact PureM.isSigner _ | exact PureM.nextCursor _
  | exact PureM.requireNonDup _ _ | exact PureM.requireKeyEq _ _ _ | refine PureM.bind ?_ fun _ => ?_))

instance (a : AccountView) : PureOp (Companions.RiskController.requireNonDup a) := ⟨by unfold Companions.RiskController.requireNonDup; pure_auto⟩
instance (c : AccountView) (p : Ptr) : PureOp (checkCfg c p) := ⟨by unfold checkCfg; pure_auto⟩
instance (m : AccountView) (p : Ptr) : PureOp (checkBoundMkt m p) := ⟨by unfold checkBoundMkt; pure_auto⟩

/-- Nobody: the 32 bytes at `p` are zero. -/
def NoKey (s : SvmState) (p : Ptr) : Prop := s.readU64 p = 0 ∧ s.readU64 (p + 8) = 0 ∧ s.readU64 (p + 16) = 0 ∧ s.readU64 (p + 24) = 0

/-- The flag that anybody can read: no dial setter and no report key. -/
def Locked (s : SvmState) (c : Ptr) : Prop := NoKey s (c + CfgOff.riskAuth) ∧ NoKey s (c + CfgOff.riskKey)

private theorem bpure {α : Type} {x y : α} {s t : SvmState} (h : (pure x : SolanaM α) s = .ok y t) : y = x ∧ t = s := by
  simp only [Pure.pure, SolanaM.pure] at h; injection h with a b; exact ⟨a.symm, b.symm⟩

private theorem or4 (a b c d : UInt64) : ((a ||| b ||| c ||| d) == 0) = true ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  rw [beq_iff_eq]; constructor
  · intro h; bv_decide
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

theorem isZero_ok {p : Ptr} {b : Bool} {s t : SvmState} (h : OldKernels.pubkeyIsZero p s = .ok b t) : t = s ∧ (b = true ↔ NoKey s p) := by
  unfold OldKernels.pubkeyIsZero at h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨e, e'⟩ := bpure h
  subst e
  exact ⟨e', by rw [or4]; simp only [NoKey, u64_add_0]⟩

theorem isLocked_ok {c : Ptr} {b : Bool} {s t : SvmState} (h : isLocked c s = .ok b t) : t = s ∧ (b = true ↔ Locked s c) := by
  unfold isLocked at h
  obtain ⟨z, s1, h0, h1⟩ := (bind_ok_iff ..).mp h
  obtain ⟨e, i⟩ := isZero_ok h0
  subst e
  cases z
  · obtain ⟨e, e'⟩ := bpure (by simpa using h1)
    subst e
    exact ⟨e', by simp only [Bool.false_eq_true, false_iff]; exact fun l => absurd (i.mpr l.1) (by decide)⟩
  · obtain ⟨e, j⟩ := isZero_ok (by simpa using h1)
    exact ⟨e, j.trans ⟨fun k => ⟨i.mp rfl, k⟩, fun l => l.2⟩⟩

/-! ### 1. Without a key -/

private theorem keyed {s : SvmState} {p : Ptr} (h : (s.readU64 (p + 0) ||| s.readU64 (p + 8) ||| s.readU64 (p + 16) ||| s.readU64 (p + 24) == 0) = false) : ¬ NoKey s p := by
  rintro ⟨a, b, c, d⟩
  rw [u64_add_0, a, b, c, d] at h
  exact absurd h (by decide)

/-- **The dials change only while there is a dial setter**, and only with that key's signature. -/
theorem setDials_needs_key (input : Ptr) (s t : SvmState) (h : handleSetDials input s = .ok () t) :
    ∃ r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr, parseIxOnly input s = .ok r s ∧ ¬ NoKey s (AccountView.dataPtr r.2.1 + CfgOff.riskAuth) ∧
      ∃ who : AccountView, AccountView.nextCursor r.2.1 s = .ok who s ∧ s.readU8 (who + ABI.accIsSignerOffset) ≠ 0 ∧
        readPubkey s (AccountView.keyPtr who) = readPubkey s (AccountView.dataPtr r.2.1 + CfgOff.riskAuth) := by
  unfold handleSetDials at h
  iterate 13 (svm_peel_step_ext h)
  clear h
  rename_i r _ who cw _ _ _ _ _ _ _ _ _ _ z k
  exact ⟨r, hp, keyed z, who, cw, hg, k⟩

/-- **A report is taken only while there is a report key**, and only with that key's signature. -/
theorem report_needs_key (input : Ptr) (s t : SvmState) (h : handleReport input s = .ok () t) :
    ∃ r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr, parseIxOnly input s = .ok r s ∧ ¬ NoKey s (AccountView.dataPtr r.2.1 + CfgOff.riskKey) ∧
      ∃ who : AccountView, AccountView.nextCursor r.2.1 s = .ok who s ∧ s.readU8 (who + ABI.accIsSignerOffset) ≠ 0 ∧
        readPubkey s (AccountView.keyPtr who) = readPubkey s (AccountView.dataPtr r.2.1 + CfgOff.riskKey) := by
  unfold handleReport at h
  iterate 10 (svm_peel_step_ext h)
  clear h
  rename_i r _ who cw _ _ _ _ _ z k
  exact ⟨r, hp, keyed z, who, cw, hg, k⟩

/-! ### 2. Lock -/

private theorem other {s : SvmState} {c j k v : UInt64} (hc : c.toNat + 472 ≤ 2 ^ 64) (hj : j.toNat + 8 ≤ 472) (hk : k.toNat + 8 ≤ 472)
    (hd : j.toNat + 8 ≤ k.toNat ∨ k.toNat + 8 ≤ j.toNat) : (s.writeU64 (c + j) v).readU64 (c + k) = s.readU64 (c + k) := by
  have a : (c + j).toNat = c.toNat + j.toNat := by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have b : (c + k).toNat = c.toNat + k.toNat := by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  exact MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega)

set_option maxRecDepth 4000 in
/-- What Lock writes: no key in either field, no report, and the time. `hc`: the account does not wrap around the address space. -/
theorem writeLock_ok {c : Ptr} {stay : UInt64} {s t : SvmState} (h : writeLock c stay s = .ok () t) (hc : c.toNat + 472 ≤ 2 ^ 64) :
    Locked t c ∧ t.readU64 (c + CfgOff.repSlot) = 0 ∧ t.readU64 (c + CfgOff.reportTtl) = stay := by
  unfold writeLock at h
  iterate 9 (replace h := SvmPeel.bind_storeU64_ok h)
  have e := (storeU64_ok_iff ..).mp h
  clear h
  simp only [Locked, NoKey, UInt64.add_assoc, show CfgOff.riskAuth = 136 from rfl, show CfgOff.riskKey = 200 from rfl, show CfgOff.repSlot = 416 from rfl,
    show CfgOff.reportTtl = 424 from rfl, show (136 : UInt64) + 8 = 144 from rfl, show (136 : UInt64) + 16 = 152 from rfl, show (136 : UInt64) + 24 = 160 from rfl,
    show (200 : UInt64) + 8 = 208 from rfl, show (200 : UInt64) + 16 = 216 from rfl, show (200 : UInt64) + 24 = 224 from rfl] at e ⊢
  rw [e]
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    ((repeat rw [other hc (by decide) (by decide) (by decide)]); rw [MemBytes.readU64_writeU64_self])

private theorem u64le {a b : UInt64} (h : decide (a ≤ b) = true) : a ≤ b := of_decide_eq_true h

/-- Who may lock, and for how long: the LP authority alone promises a time, and in a locked pool never an earlier one. -/
theorem checkLock_ok {c key : Ptr} {stay : UInt64} {s t : SvmState} (h : checkLock c key stay s = .ok () t) :
    t = s ∧
    (Locked s c → readPubkey s key = readPubkey s (c + CfgOff.lpAuth) ∧ s.readU64 (c + CfgOff.reportTtl) ≤ stay) ∧
    (¬ Locked s c → (readPubkey s key = readPubkey s (c + CfgOff.riskAuth) ∨ (NoKey s (c + CfgOff.riskAuth) ∧ readPubkey s key = readPubkey s (c + CfgOff.riskKey))) ∧
      (stay ≠ 0 → readPubkey s key = readPubkey s (c + CfgOff.lpAuth))) := by
  unfold checkLock at h
  obtain ⟨b, s1, h0, h1⟩ := (bind_ok_iff ..).mp h
  obtain ⟨e, i⟩ := isLocked_ok h0
  subst e
  cases b
  · have nl : ¬ Locked s1 c := fun l => absurd (i.mpr l) (by decide)
    simp only [Bool.false_eq_true, if_false] at h1
    obtain ⟨u, s2, h2, h3⟩ := (bind_ok_iff ..).mp h1
    have w : s2 = s1 ∧ (readPubkey s1 key = readPubkey s1 (c + CfgOff.riskAuth) ∨ (NoKey s1 (c + CfgOff.riskAuth) ∧ readPubkey s1 key = readPubkey s1 (c + CfgOff.riskKey))) := by
      unfold checkLocker at h2
      obtain ⟨z, s3, k0, k1⟩ := (bind_ok_iff ..).mp h2
      obtain ⟨e, j⟩ := isZero_ok k0
      subst e
      cases z
      · obtain ⟨a, e⟩ := (requireKeyEq_ok_iff ..).mp (by simpa using k1)
        exact ⟨e, Or.inl a⟩
      · obtain ⟨a, e⟩ := (requireKeyEq_ok_iff ..).mp (by simpa using k1)
        exact ⟨e, Or.inr ⟨j.mp rfl, a⟩⟩
    obtain ⟨e, w⟩ := w
    subst e
    by_cases z : stay = 0
    · subst z
      exact ⟨by simpa using h3, fun l => absurd l nl, fun _ => ⟨w, fun x => absurd rfl x⟩⟩
    · obtain ⟨a, e⟩ := (requireKeyEq_ok_iff ..).mp (by simpa [z] using h3)
      exact ⟨e, fun l => absurd l nl, fun _ => ⟨w, fun _ => a⟩⟩
  · have l := i.mp rfl
    simp only [if_true] at h1
    obtain ⟨u, s2, h2, h3⟩ := (bind_ok_iff ..).mp h1
    obtain ⟨a, e⟩ := (requireKeyEq_ok_iff ..).mp h2
    subst e
    replace h3 := SvmPeel.bind_loadU64_ok h3
    obtain ⟨g, e⟩ := (require_ok_iff ..).mp h3
    exact ⟨e, fun _ => ⟨a, u64le g⟩, fun x => absurd l x⟩

/-- **Lock, the whole instruction**: signed by the key that goes (or, in a locked pool, by the LP authority for a later time); then both keys are gone. The
    last step only writes the log. -/
theorem lock_ok (input : Ptr) (s t : SvmState) (h : handleLock input s = .ok () t) :
    ∃ r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr, parseIxOnly input s = .ok r s ∧
      ∃ who : AccountView, AccountView.nextCursor r.2.1 s = .ok who s ∧ s.readU8 (who + ABI.accIsSignerOffset) ≠ 0 ∧
        checkLock (AccountView.dataPtr r.2.1) (AccountView.keyPtr who) (s.readU64 (r.2.2.1.ptr + 8)) s = .ok () s ∧
        ((AccountView.dataPtr r.2.1).toNat + 472 ≤ 2 ^ 64 →
          Locked t (AccountView.dataPtr r.2.1) ∧ t.readU64 (AccountView.dataPtr r.2.1 + CfgOff.reportTtl) = s.readU64 (r.2.2.1.ptr + 8)) := by
  unfold handleLock at h
  svm_peel_ext_all h
  rename_i r _ _ who cw _ _ _ _ _
  obtain ⟨u, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
  have e := (checkLock_ok h1).1
  subst e
  obtain ⟨u', s2, h3, h4⟩ := (bind_ok_iff ..).mp h2
  refine ⟨r, hp, who, cw, by assumption, h1, fun hc => ?_⟩
  obtain ⟨l, -, q⟩ := writeLock_ok h3 hc
  have e : t = { s2 with logs := t.logs } := by
    simp only [log64, sysLog64] at h4; injection h4 with _ h4; subst h4; rfl
  rw [e]
  exact ⟨l, q⟩

/-- So a locked pool stays locked under Lock, and its time never falls. -/
theorem lock_only_longer (input : Ptr) (s t : SvmState) (h : handleLock input s = .ok () t) :
    ∃ r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr, parseIxOnly input s = .ok r s ∧ ((AccountView.dataPtr r.2.1).toNat + 472 ≤ 2 ^ 64 →
      Locked s (AccountView.dataPtr r.2.1) → Locked t (AccountView.dataPtr r.2.1) ∧
        s.readU64 (AccountView.dataPtr r.2.1 + CfgOff.reportTtl) ≤ t.readU64 (AccountView.dataPtr r.2.1 + CfgOff.reportTtl)) := by
  obtain ⟨r, hp, who, -, -, c, w⟩ := lock_ok input s t h
  exact ⟨r, hp, fun hc l => ⟨(w hc).1, by rw [(w hc).2]; exact ((checkLock_ok c).2.1 l).2⟩⟩

/-! ### 3. The pool's money -/

/-- From a locked pool on an ACTIVE market nothing leaves before the time. -/
theorem checkStay_ok {c m : Ptr} {s t : SvmState} (h : checkStay c m s = .ok () t) (hl : Locked s c) (ha : s.readU8 (m + MktOff.status) = STATUS_ACTIVE) :
    ∃ slot ts s1, FeedRelay.getClock s = .ok (slot, ts) s1 ∧ s.readU64 (c + CfgOff.reportTtl) ≤ ts := by
  unfold checkStay at h
  obtain ⟨b, s1, h0, h1⟩ := (bind_ok_iff ..).mp h
  obtain ⟨e, i⟩ := isLocked_ok h0
  subst e
  rw [if_pos (i.mpr hl)] at h1
  replace h1 := SvmPeel.bind_loadU64_ok h1
  replace h1 := SvmPeel.bind_loadU8_ok h1
  obtain ⟨⟨slot, ts⟩, s2, h2, h3⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨g, -⟩ := (require_ok_iff ..).mp h3
  rw [ha] at g
  exact ⟨slot, ts, s2, h2, u64le (by simpa [leaveOk] using g)⟩

theorem closed_same {m : AccountView} {c : Ptr} {b : Bool} {s t : SvmState} (h : boundMktClosed m c s = .ok b t) : t = s := by
  refine PureM.eq_state (m := boundMktClosed m c) ?_ h
  unfold boundMktClosed
  repeat (with_reducible first
    | refine PureM.bind ?_ fun _ => ?_ | refine PureM.ite _ (fun _ => ?_) (fun _ => ?_) | exact PureM.pure _ | exact PureM.loadU32 _ _ | exact PureM.loadU64 _ _
    | exact PureM.pubkeyEq _ _ | exact PureM.dataLen _)

/-- **LpWithdraw, the whole instruction**: if it succeeds from a locked pool, the bound market is gone, or it is not ACTIVE, or the clock has reached the time.
    All read in the state in which the instruction starts. -/
theorem lpWithdraw_waits (input : Ptr) (s t : SvmState) (h : handleLpWithdraw input s = .ok () t) :
    ∃ r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr, parseIxOnly input s = .ok r s ∧ ∃ mkt : AccountView,
      (Locked s (AccountView.dataPtr r.2.1) → boundMktClosed mkt (AccountView.dataPtr r.2.1) s = .ok true s ∨
        s.readU8 (AccountView.dataPtr mkt + MktOff.status) ≠ STATUS_ACTIVE ∨
        ∃ slot ts s1, FeedRelay.getClock s = .ok (slot, ts) s1 ∧ s.readU64 (AccountView.dataPtr r.2.1 + CfgOff.reportTtl) ≤ ts) := by
  unfold handleLpWithdraw at h
  iterate 26 (svm_peel_step_ext h)
  rename_i r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mkt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨r, hp, mkt, fun l => ?_⟩
  obtain ⟨b, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
  have e := closed_same h1
  subst e
  cases b
  · simp only [Bool.not_false, if_true] at h2
    obtain ⟨u, s2, h3, h4⟩ := (bind_ok_iff ..).mp h2
    have e : s2 = s1 := PureM.eq_state (SvmPeel.PureOp.pureM) h3
    subst e
    obtain ⟨u', s3, h5, -⟩ := (bind_ok_iff ..).mp h4
    by_cases a : s2.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE
    · exact Or.inr (Or.inr (checkStay_ok h5 l a))
    · exact Or.inr (Or.inl a)
  · exact Or.inl h1

end Companions.RiskController.LockVerify
