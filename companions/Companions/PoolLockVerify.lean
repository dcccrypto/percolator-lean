/-
  Companions.PoolLockVerify: the rules of the creator's lock (docs/creator-lock.md), about the compiled functions of Companions.RiskController and Companions.PoolOrders.
  Not part of an ELF. `Locked s c`: the pool whose account data is at `c` carries the mark in state `s`; `Ended s c ts`: and its end is at or before the chain time `ts`.

  1. `lockGate_ok`, `nothing_leaves_before_the_end`: op 5 succeeds only if the pool is not locked or its end has come, whatever accounts it was given.
  2. `notice_ok`: op 24 needs the signature of the creator, a lock, and no end yet; it writes the end, 7 days of chain time from now, and nothing else.
     `old_pool_free`: a pool whose byte of the attested cap is under 128, which is every pool that an older program made, is not locked, whatever stands in its other bytes.
  3. `initReportKey_ok`, `initLock_ok`, `born_locked`: InitRisk, step by step from its first state to its last, ends with the lock on a market of a user, and takes no report key that looks like one.
     `userPool_ok` (in `born_locked` too): who makes such a pool is who takes the money out, and the market has `GoodTerms`: no funding that goes on without trades. `userMarket_ok`: the relay asks for the same.
  4. `only_closes_after_the_end`: after the end the gate that every fill against the pool passes (`postFillGate`) succeeds only if the seat is flat, or on its side and not larger.
  5. `endStage_ok`, `dueNow_before`, `dueNow_ok`, `dueNow_last`: whether op 22 asks no margin of a seat: never before the end, from it on only while mark and source are at most 1 % apart, from a day after it on whatever they are.
     `duePx_ok`, `duePx_near`, `duePx_pays_at_most`: its price is at most 1 % from the mark, has no fee and never costs more than the seat has.
  6. `half_is_carried`: a pool can carry a side that is worth half of its money, if margin and largest fee together are no more than the position (the sums only, not the compiled check). `lastShare_ok`: from that day on this is op 23's limit for a side, wherever the source is (the cut itself is not proved).
  7. `lockGate_free`, `openEnded_free`, `pastEnd_free`, `endStage_free`, `closeOne_before`: a pool without a lock is served as before, and so is op 22 on every pool before its end.
-/
import Companions.PoolOrdersVerify
import Companions.PushFeedVerify
import LeanSVM.Verify

namespace Companions.PoolLock.Verify

open LeanSVM LeanSVM.Verify LeanSVM.Math
open Percolator Companions.PdaAccounts Companions.RiskController Companions.PoolOrders
open Companions.PoolOrders.Verify (perOne_ok nearer_ok markBehind_ok lowerOf_ok baseU_worst under_pays_at_most)
open Companions.PushFeed.Verify (readU64_congr)
open LeanSVM.Verify.MemBytes (writeU64_mem_outside writeU32_mem_outside)

private theorem bpure {α : Type} {x y : α} {s t : SvmState} (h : (pure x : SolanaM α) s = .ok y t) : y = x ∧ t = s := by
  simp only [Pure.pure, SolanaM.pure] at h; injection h with a b; exact ⟨a.symm, b.symm⟩

private theorem u64_not_01 : ¬ ((0 : UInt64) = 1) := by decide

/-! ### The mark and the end -/

/-- The 32 bytes at `k` carry the mark. -/
def Marked (s : SvmState) (k : Ptr) : Prop := s.readU64 (k + 16) = LOCK_A ∧ s.readU64 (k + 24) = LOCK_B

/-- The pool whose data is at `c` was born locked. -/
def Locked (s : SvmState) (c : Ptr) : Prop := LOCK_BIT ≤ s.readU8 (c + CfgOff.attMaxTier) ∧ Marked s (c + LockOff.end_)

/-- **The bit does not touch the cap that it shares a byte with**: what `liveTarget` takes out of the byte (`capOfByte`, its only use of it) is the cap that InitRisk stored, with the bit or without. -/
theorem cap_kept (cap : UInt8) (h : cap ≤ 3) : capOfByte (cap ||| LOCK_BIT) = cap.toUInt64 ∧ capOfByte cap = cap.toUInt64 := by
  unfold capOfByte
  revert h; revert cap; decide

/-- **A pool of an older program is not locked, whatever key its maker chose.** The launch's InitRisk takes at most 3 for this byte, and no op of it writes there again. -/
theorem old_pool_free {s : SvmState} {c : Ptr} (h : (s.readU8 (c + CfgOff.attMaxTier)).toNat ≤ 3) : ¬ Locked s c := fun l => by
  have := UInt8.le_iff_toNat_le.mp l.1
  have e : LOCK_BIT.toNat = 128 := rfl
  omega

/-- What stands as its end. -/
def endOf (s : SvmState) (c : Ptr) : UInt64 := s.readU64 (c + LockOff.end_)

/-- It is locked, notice was given, and the end is at or before `ts`. -/
def Ended (s : SvmState) (c : Ptr) (ts : UInt64) : Prop := Locked s c ∧ endOf s c ≠ NEVER ∧ (endOf s c).toNat ≤ ts.toNat

theorem lockMark_ok {k : Ptr} {r : UInt64} {s t : SvmState} (h : lockMark k s = .ok r t) :
    t = s ∧ (r = 1 ∧ Marked s k ∨ r = 0 ∧ ¬ Marked s k) := by
  unfold lockMark at h
  replace h := SvmPeel.bind_loadU64_ok h
  split at h <;> rename_i a
  · obtain ⟨e, e2⟩ := bpure h
    exact ⟨e2, .inr ⟨e, fun m => by rw [m.1] at a; exact absurd a (by decide)⟩⟩
  · replace h := SvmPeel.bind_loadU64_ok h
    split at h <;> rename_i b
    · obtain ⟨e, e2⟩ := bpure h
      exact ⟨e2, .inr ⟨e, fun m => by rw [m.2] at b; exact absurd b (by decide)⟩⟩
    · obtain ⟨e, e2⟩ := bpure h
      exact ⟨e2, .inl ⟨e, by simpa using a, by simpa using b⟩⟩

theorem bornLocked_ok {c : Ptr} {r : UInt64} {s t : SvmState} (h : bornLocked c s = .ok r t) :
    t = s ∧ (r = 1 ∧ Locked s c ∨ r = 0 ∧ ¬ Locked s c) := by
  unfold bornLocked at h
  replace h := SvmPeel.bind_loadU8_ok h
  split at h <;> rename_i b
  · obtain ⟨e1, e2⟩ := bpure h
    exact ⟨e2, .inr ⟨e1, fun l => absurd (UInt8.lt_iff_toNat_lt.mp b) (Nat.not_lt.mpr (UInt8.le_iff_toNat_le.mp l.1))⟩⟩
  · obtain ⟨e, m⟩ := lockMark_ok h
    have b' : LOCK_BIT ≤ s.readU8 (c + CfgOff.attMaxTier) := UInt8.le_iff_toNat_le.mpr (Nat.le_of_not_lt fun x => b (UInt8.lt_iff_toNat_lt.mpr x))
    exact ⟨e, m.imp (fun x => ⟨x.1, b', x.2⟩) (fun x => ⟨x.1, fun l => x.2 l.2⟩)⟩

theorem pastEnd_ok {c ts r : UInt64} {s t : SvmState} (h : pastEnd c ts s = .ok r t) :
    t = s ∧ (r = 1 ∧ Ended s c ts ∨ r = 0 ∧ ¬ Ended s c ts) := by
  unfold pastEnd at h
  obtain ⟨m, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨e, hm⟩ := bornLocked_ok h1
  rw [e] at h
  rcases hm with ⟨em, hl⟩ | ⟨em, hl⟩
  · rw [em] at h
    rw [ite_eq_right (by decide)] at h
    replace h := SvmPeel.bind_loadU64_ok h
    split at h <;> rename_i a
    · obtain ⟨e1, e2⟩ := bpure h
      exact ⟨e2, .inr ⟨e1, fun x => x.2.1 (show s.readU64 (c + LockOff.end_) = NEVER by simpa using a)⟩⟩
    · split at h <;> rename_i b
      · obtain ⟨e1, e2⟩ := bpure h
        exact ⟨e2, .inr ⟨e1, fun x => absurd (UInt64.lt_iff_toNat_lt.mp b) (Nat.not_lt.mpr x.2.2)⟩⟩
      · obtain ⟨e1, e2⟩ := bpure h
        exact ⟨e2, .inl ⟨e1, hl, show ¬ s.readU64 (c + LockOff.end_) = NEVER by simpa using a, Nat.le_of_not_lt fun x => b (UInt64.lt_iff_toNat_lt.mpr x)⟩⟩
  · rw [em, ite_eq_left (by decide)] at h
    obtain ⟨e1, e2⟩ := bpure h
    exact ⟨e2, .inr ⟨e1, fun x => hl x.1⟩⟩

private theorem run_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  show SolanaM.bind m f s = _
  unfold SolanaM.bind; rw [h]

private theorem pure_bind_ {α β : Type} (a : α) (f : α → SolanaM β) : ((pure a : SolanaM α) >>= f) = f a := rfl

theorem bornLocked_free {c : Ptr} {s : SvmState} (h : ¬ Locked s c) : bornLocked c s = .ok 0 s := by
  have run : ∃ r, bornLocked c s = .ok r s := by
    have mark : ∃ r, lockMark (c + LockOff.end_) s = .ok r s := by
      unfold lockMark
      simp only [Bind.bind, SolanaM.bind, loadU64, rawLoadU64]
      split
      · exact ⟨_, rfl⟩
      · simp only [SolanaM.bind, rawLoadU64]
        split <;> exact ⟨_, rfl⟩
    obtain ⟨r, hr⟩ := mark
    unfold bornLocked
    simp only [Bind.bind, SolanaM.bind, loadU8, rawLoadU8]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨r, hr⟩
  obtain ⟨r, hr⟩ := run
  obtain ⟨-, ⟨-, l⟩ | ⟨z, -⟩⟩ := bornLocked_ok hr
  · exact absurd l h
  · rw [hr, z]

/-! ### What leaves the pool's bytes alone -/

/-- Nothing at or above `lo` changed. The stack lies below the accounts, so this is what every step does that only uses its own stack. -/
def Above (lo : Nat) (s t : SvmState) : Prop := ∀ x : UInt64, lo ≤ x.toNat → t.mem x = s.mem x

theorem Above.trans {lo : Nat} {s t u : SvmState} (a : Above lo s t) (b : Above lo t u) : Above lo s u := fun x hx => (b x hx).trans (a x hx)
theorem Above.mono {lo lo' : Nat} {s t : SvmState} (a : Above lo s t) (h : lo ≤ lo') : Above lo' s t := fun x hx => a x (Nat.le_trans h hx)

private theorem off_nat {c : Ptr} {o : UInt64} (hw : c.toNat + 472 ≤ 2 ^ 64) (ho : o.toNat < 472) : (c + o).toNat = c.toNat + o.toNat := by
  rw [UInt64.toNat_add]; omega

theorem Above.read {lo : Nat} {s t : SvmState} (a : Above lo s t) {p : Ptr} (h : lo ≤ p.toNat) (hw : p.toNat + 8 ≤ 2 ^ 64) : t.readU64 p = s.readU64 p :=
  readU64_congr fun k hk => a _ (by rw [UInt64.toNat_add]; omega)

theorem Above.read8 {lo : Nat} {s t : SvmState} (a : Above lo s t) {p : Ptr} (h : lo ≤ p.toNat) : t.readU8 p = s.readU8 p := a p h

private theorem at6 {c : Ptr} (hw : c.toNat + 472 ≤ 2 ^ 64) : (c + CfgOff.attMaxTier).toNat = c.toNat + 6 := off_nat hw (by decide)
private theorem e200 : LockOff.end_.toNat = 200 := rfl

private theorem at216 {c : Ptr} (hw : c.toNat + 472 ≤ 2 ^ 64) : (c + LockOff.end_ + 16).toNat = c.toNat + 216 := by
  rw [UInt64.toNat_add, UInt64.toNat_add, e200, show (16 : UInt64).toNat = 16 from rfl]; omega
private theorem at224 {c : Ptr} (hw : c.toNat + 472 ≤ 2 ^ 64) : (c + LockOff.end_ + 24).toNat = c.toNat + 224 := by
  rw [UInt64.toNat_add, UInt64.toNat_add, e200, show (24 : UInt64).toNat = 24 from rfl]; omega
private theorem at200 {c : Ptr} (hw : c.toNat + 472 ≤ 2 ^ 64) : (c + LockOff.end_).toNat = c.toNat + 200 := by
  rw [UInt64.toNat_add, e200]; omega

theorem Above.locked {lo : Nat} {s t : SvmState} (a : Above lo s t) {c : Ptr} (h : lo ≤ c.toNat) (hw : c.toNat + 472 ≤ 2 ^ 64) : Locked t c ↔ Locked s c := by
  unfold Locked Marked
  rw [a.read8 (by rw [at6 hw]; omega), a.read (by rw [at216 hw]; omega) (by rw [at216 hw]; omega), a.read (by rw [at224 hw]; omega) (by rw [at224 hw]; omega)]

theorem Above.endOf {lo : Nat} {s t : SvmState} (a : Above lo s t) {c : Ptr} (h : lo ≤ c.toNat) (hw : c.toNat + 472 ≤ 2 ^ 64) : endOf t c = endOf s c := by
  unfold Verify.endOf
  exact a.read (by rw [at200 hw]; omega) (by rw [at200 hw]; omega)

theorem Above.ended {lo : Nat} {s t : SvmState} (a : Above lo s t) {c ts : Ptr} (h : lo ≤ c.toNat) (hw : c.toNat + 472 ≤ 2 ^ 64) : Ended t c ts ↔ Ended s c ts := by
  unfold Ended
  rw [a.locked h hw, a.endOf h hw]

/-- The clock is the chain's, and reading it changes nothing above the stack. -/
theorem clock_ok {r : UInt64 × UInt64} {s t : SvmState} (h : FeedRelay.getClock s = .ok r t) :
    r.2 = s.unixTimestamp ∧ t.unixTimestamp = s.unixTimestamp ∧ Above s.stackSp.toNat s t := by
  obtain ⟨a, -, b, -, m⟩ := Companions.PushFeed.Verify.getClock_ok (show Companions.PushFeed.getClock s = .ok r t from h)
  exact ⟨by rw [a], b, m⟩

/-! ### 1. The one door -/

/-- **Before the end nothing passes.** `c` lies above the stack, as every account does. -/
theorem lockGate_ok {c : Ptr} {s t : SvmState} (h : lockGate c s = .ok () t) (hc : s.stackSp.toNat ≤ c.toNat) (hw : c.toNat + 472 ≤ 2 ^ 64) :
    Locked s c → Ended s c s.unixTimestamp := by
  intro hl
  unfold lockGate at h
  obtain ⟨m, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨e, hm⟩ := bornLocked_ok h1
  rw [e] at h
  rcases hm with ⟨em, -⟩ | ⟨-, no⟩
  · rw [em, ite_eq_right (by decide)] at h
    obtain ⟨⟨sl, ts⟩, s2, h2, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨ets, -, ab⟩ := clock_ok h2
    dsimp only at h ets
    obtain ⟨p, s3, h3, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨-, hp⟩ := pastEnd_ok h3
    obtain ⟨one, -⟩ := (require_ok_iff ..).mp h
    rcases hp with ⟨-, ended⟩ | ⟨z, -⟩
    · rw [ets] at ended; exact (ab.ended hc hw).mp ended
    · rw [z] at one; exact absurd one (by decide)
  · exact absurd hl no

open LeanSVM.Verify.DoStep LeanSVM.Verify.PeelFrameAuto

local macro "pure_auto" : tactic => `(tactic| repeat (first
  | exact PureM.pure _ | exact PureM.require _ _ | exact PureM.rawLoadU8 _ | exact PureM.rawLoadU64 _
  | exact PureM.loadU32 _ _ | exact PureM.loadU64 _ _ | exact PureM.loadU8 _ _ | exact PureM.pubkeyEq _ _
  | exact PureM.dataLen _ | exact PureM.isWritable _ | exact PureM.isSigner _ | exact PureM.numAccounts _
  | exact PureM.skipAccounts _ _ | exact PureM.nextCursor _ | exact PureM.isExecutable _
  | exact PureM.requireNonDup _ _ | exact PureM.requireKeyEq _ _ _ | refine PureM.bind ?_ fun _ => ?_))

instance (a : AccountView) : SvmPeel.PureOp (Companions.RiskController.requireNonDup a) := ⟨by unfold Companions.RiskController.requireNonDup; pure_auto⟩
instance (a : AccountView) (p : Ptr) : SvmPeel.PureOp (Companions.RiskController.checkCfg a p) := ⟨by unfold Companions.RiskController.checkCfg; pure_auto⟩

/-- The pool's account is the first one of the input. -/
theorem parse_ok {input : Ptr} {r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr} {s t : SvmState} (h : Input.parseIxOnly input s = .ok r t) :
    t = s ∧ r.2.1 = Input.firstAccount input := by
  unfold Input.parseIxOnly at h
  obtain ⟨n, -, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨a, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  have e := (PureM.skipAccounts _ _) _ _ _ h1
  rw [e] at h
  replace h := SvmPeel.bind_rawLoadU64_ok h
  obtain ⟨e1, e2⟩ := bpure h
  exact ⟨e2, by rw [e1]⟩

/-- Where the pool's data starts. -/
def cfgOf (input : Ptr) : Ptr := AccountView.dataPtr (Input.firstAccount input)

private theorem cfgOf_nat {input : Ptr} (hw : input.toNat + 1000 ≤ 2 ^ 64) : (cfgOf input).toNat = input.toNat + 96 := by
  unfold cfgOf AccountView.dataPtr Input.firstAccount
  rw [UInt64.toNat_add, UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl, show ABI.accDataOffset.toNat = 88 from rfl]; omega

/-- **Op 5 succeeds only on a pool without a lock, or from its end on**: for every input, so for every account that is passed as the market, and in both of its branches. -/
theorem nothing_leaves_before_the_end {input : Ptr} {s t : SvmState} (h : handleLpWithdraw input s = .ok () t)
    (hlo : s.stackSp.toNat ≤ input.toNat) (hhi : input.toNat + 1000 ≤ 2 ^ 64) :
    Locked s (cfgOf input) → Ended s (cfgOf input) s.unixTimestamp := by
  have e := cfgOf_nat hhi
  have a : s.stackSp.toNat ≤ (cfgOf input).toNat := by rw [e]; exact Nat.le_trans hlo (Nat.le_add_right _ _)
  have b : (cfgOf input).toNat + 472 ≤ 2 ^ 64 := by rw [e]; exact Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _) hhi
  unfold handleLpWithdraw at h
  obtain ⟨⟨n, rcfg, ix, pid⟩, s0, h0, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨e0, er⟩ := parse_ok h0
  dsimp only at h er
  rw [e0, er] at h
  svm_peel_all h
  obtain ⟨⟨⟩, s1, hg, -⟩ := (bind_ok_iff ..).mp h
  exact lockGate_ok (c := cfgOf input) hg a b

/-! ### 2. The notice -/

private theorem rd_self (s : SvmState) (p v : UInt64) : (s.writeU64 p v).readU64 p = v := SvmState.readU64_writeU64_same s p v

/-- The end is written once: from `NEVER` to `NOTICE_SECS` after `ts`. -/
theorem setEnd_ok {c ts : UInt64} {s t : SvmState} (h : setEnd c ts s = .ok () t) :
    Locked s c ∧ endOf s c = NEVER ∧ ts.toNat + 604800 < 2 ^ 64 ∧ t = s.writeU64 (c + LockOff.end_) (ts + NOTICE_SECS) := by
  unfold setEnd at h
  obtain ⟨m, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨e, hm⟩ := bornLocked_ok h1
  rw [e] at h
  obtain ⟨one, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨nev, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨fits, h⟩ := SvmPeel.bind_checkedAdd64_ok h
  refine ⟨?_, show s.readU64 (c + LockOff.end_) = NEVER by simpa using nev, fits, ?_⟩
  · rcases hm with ⟨-, l⟩ | ⟨z, -⟩
    · exact l
    · rw [z] at one; exact absurd one (by decide)
  · unfold storeU64 rawStoreU64 at h
    cases h; rfl

/-- What `canonBump` writes lies in the 104 bytes below the stack pointer. -/
theorem canonBump_above {tag : UInt32} {k1 k2 pid ex : Ptr} {err b : UInt64} {s t : SvmState} (h : canonBump tag k1 k2 pid ex err s = .ok b t)
    (hsp : 104 ≤ s.stackSp.toNat) : t.unixTimestamp = s.unixTimestamp ∧ t.stackSp.toNat ≤ s.stackSp.toNat ∧ Above s.stackSp.toNat s t := by
  unfold canonBump at h
  obtain ⟨buf, s1, al, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hbuf, e1⟩ := (stackAlloc_ok_iff ..).mp al
  have h104 : ((104 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 104 := by decide
  rw [h104] at hbuf
  have hb : buf.toNat = s.stackSp.toNat - 104 := by
    rw [hbuf, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (show (104 : UInt64).toNat ≤ _ from hsp))]; rfl
  have hlt := s.stackSp.toNat_lt
  subst e1
  replace h := SvmPeel.bind_storeU32_ok h
  dsimp only at h
  iterate 6 replace h := SvmPeel.bind_storeU64_ok h
  obtain ⟨rc, s2, run, h⟩ := (bind_ok_iff ..).mp h
  have same : t = s2 := by
    obtain ⟨-, h⟩ := SvmPeel.bind_require_ok h
    replace h := SvmPeel.bind_pubkeyEq_ok h
    obtain ⟨-, h⟩ := SvmPeel.bind_require_ok h
    replace h := SvmPeel.bind_loadU8_ok h
    exact (bpure h).2
  subst same
  have q := (tryFindProgramAddress_preservesMeta _ _ _ _ _) _ _ _ run
  have sp := (tryFindProgramAddress_preservesStackSp _ _ _ _ _) _ _ _ run
  have o (d : UInt64) (hd : d.toNat ≤ 104) : (buf + d).toNat = buf.toNat + d.toNat := by rw [UInt64.toNat_add]; omega
  have o2 (d : UInt64) (hd : d.toNat ≤ 40) : (buf + 8 + d).toNat = buf.toNat + 8 + d.toNat := by
    rw [UInt64.toNat_add, o 8 (by decide)]; have : (8 : UInt64).toNat = 8 := rfl; omega
  have fr := (WritesWithin.tryFindProgramAddress _ _ _ _ _ (by rw [o 56 (by decide)]; have : (56 : UInt64).toNat = 56 := rfl; omega)) _ _ _ run
  refine ⟨q.2.2.2.2.1, by rw [sp]; show buf.toNat ≤ _; omega, fun x hx => ?_⟩
  have n56 : (56 : UInt64).toNat = 56 := rfl
  have n88 : (88 : UInt64).toNat = 88 := rfl
  have n32 : (32 : UInt64).toNat = 32 := rfl
  have n1 : (1 : UInt64).toNat = 1 := rfl
  have n0 : (0 : UInt64).toNat = 0 := rfl
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n16 : (16 : UInt64).toNat = 16 := rfl
  have n24 : (24 : UInt64).toNat = 24 := rfl
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have p0 := o2 0 (by decide); have p1 := o2 8 (by decide); have p2 := o2 16 (by decide)
  have p3 := o2 24 (by decide); have p4 := o2 32 (by decide); have p5 := o2 40 (by decide); have p6 := o 0 (by decide)
  have w := fr x (by
    unfold inSpan
    rw [o 56 (by decide), o 88 (by decide)]
    omega)
  rw [w]
  rw [writeU64_mem_outside _ _ _ _ (by omega) (by omega), writeU64_mem_outside _ _ _ _ (by omega) (by omega), writeU64_mem_outside _ _ _ _ (by omega) (by omega),
    writeU64_mem_outside _ _ _ _ (by omega) (by omega), writeU64_mem_outside _ _ _ _ (by omega) (by omega), writeU64_mem_outside _ _ _ _ (by omega) (by omega),
    writeU32_mem_outside _ _ _ _ (by omega) (by omega)]

/-- **Op 24, for every input.** It succeeds only with the signature of the account from whose key the pool's address comes (with the market in the pool, under this program: `pid` of the instruction), only on a pool that is locked and
    has no end, and then the end is 7 days of chain time from now, the lock stands, and no other byte of any account has changed. -/
theorem notice_ok {input : Ptr} {s t : SvmState} (h : handleNotice input s = .ok () t)
    (hsp : 104 ≤ s.stackSp.toNat) (hlo : s.stackSp.toNat ≤ input.toNat) (hhi : input.toNat + 1000 ≤ 2 ^ 64) :
    (∃ creator n ix pid b u, Input.parseIxOnly input s = .ok (n, Input.firstAccount input, ix, pid) s ∧ AccountView.nextCursor (Input.firstAccount input) s = .ok creator s ∧ s.readU8 (creator + ABI.accIsSignerOffset) ≠ 0 ∧
      canonBump TAG_CFG (cfgOf input + CfgOff.market) (AccountView.keyPtr creator) pid (AccountView.keyPtr (Input.firstAccount input)) RErr.unauthorized s = .ok b u) ∧
    Locked s (cfgOf input) ∧ endOf s (cfgOf input) = NEVER ∧
    Locked t (cfgOf input) ∧ (endOf t (cfgOf input)).toNat = s.unixTimestamp.toNat + 604800 ∧
    ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → (x.toNat < (cfgOf input).toNat + 200 ∨ (cfgOf input).toNat + 208 ≤ x.toNat) → t.mem x = s.mem x := by
  have e := cfgOf_nat hhi
  have a : s.stackSp.toNat ≤ (cfgOf input).toNat := by omega
  have b : (cfgOf input).toNat + 472 ≤ 2 ^ 64 := by omega
  unfold handleNotice at h
  obtain ⟨⟨n, rcfg, ix, pid⟩, s0, h0, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨e0, er⟩ := parse_ok h0
  dsimp only at h er
  rw [e0, er] at h
  obtain ⟨-, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨creator, hcr, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, -, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, -, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, -, h⟩ := SvmPeel.bind_pureM_ok h
  replace h := SvmPeel.bind_isWritable_ok h
  obtain ⟨-, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_isSigner_ok h
  obtain ⟨sig, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨bump, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u1, sp1, ab1⟩ := canonBump_above h1 hsp
  obtain ⟨⟨sl, ts⟩, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨ets, -, ab2⟩ := clock_ok h2
  dsimp only at ets h
  obtain ⟨⟨⟩, s3, h3, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨l, nev, fits, e3⟩ := setEnd_ok (c := cfgOf input) h3
  have ab : Above s.stackSp.toNat s s2 := ab1.trans (ab2.mono sp1)
  replace h := SvmPeel.bind_loadU64_ok h
  have e4 : t.mem = s3.mem := by unfold log64 sysLog64 at h; cases h; rfl
  have ets' : ts = s.unixTimestamp := by rw [ets, u1]
  have m (p : Ptr) : t.readU64 p = s3.readU64 p := Companions.PushFeed.Verify.readU64_congr fun k _ => by rw [e4]
  have o200 : (cfgOf input + LockOff.end_).toNat = (cfgOf input).toNat + 200 := at200 b
  have o216 := at216 b
  have o224 := at224 b
  have en : endOf t (cfgOf input) = ts + NOTICE_SECS := by unfold endOf; rw [m, e3, rd_self]
  have ent : (endOf t (cfgOf input)).toNat = s.unixTimestamp.toNat + 604800 := by
    rw [en, UInt64.toNat_add, show NOTICE_SECS.toNat = 604800 from rfl, ← ets']; omega
  refine ⟨⟨creator, n, ix, pid, bump, s1, by rw [← er]; rw [e0] at h0; exact h0, hcr, by simpa using sig, h1⟩, (ab.locked a b).mp l, by rw [← ab.endOf a b]; exact nev, ?_, ent, fun x hx hout => ?_⟩
  · have o6 := at6 b
    have m8 : t.readU8 (cfgOf input + CfgOff.attMaxTier) = s3.readU8 (cfgOf input + CfgOff.attMaxTier) := by show t.mem _ = s3.mem _; rw [e4]
    unfold Locked Marked
    rw [m8, m, m, e3, MemBytes.readU8_writeU64_disj _ _ _ _ (by omega) (by omega), MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega), MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega)]
    exact l
  · rw [e4, e3, writeU64_mem_outside _ _ _ _ (by omega) (by omega)]
    exact ab x hx

/-! ### 3. Birth -/

/-- InitRisk takes no report key that looks like the lock. -/
theorem initReportKey_ok {m c key : Ptr} {s t : SvmState} (h : initReportKey m c key s = .ok () t) : ¬ Marked s key := by
  unfold initReportKey at h
  obtain ⟨r, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨-, hm⟩ := lockMark_ok h1
  obtain ⟨z, -⟩ := SvmPeel.bind_require_ok h
  rcases hm with ⟨o, -⟩ | ⟨-, no⟩
  · rw [o] at z; exact absurd z (by decide)
  · exact no

private theorem bit_set (x : UInt8) : LOCK_BIT ≤ x ||| LOCK_BIT := by
  rw [UInt8.le_iff_toNat_le, UInt8.toNat_or]
  exact Nat.right_le_or

/-- **On a user's market the last thing that InitRisk writes is the lock, and it has no end.** On any other market it writes nothing. -/
theorem initLock_ok {m c : Ptr} {s t : SvmState} (h : initLock m c s = .ok () t) (hw : c.toNat + 472 ≤ 2 ^ 64) :
    (s.readU64 (m + MktOff.maxMoveBps) = USER_MOVE_BPS → Locked t c ∧ endOf t c = NEVER) ∧ (s.readU64 (m + MktOff.maxMoveBps) ≠ USER_MOVE_BPS → t = s) := by
  unfold initLock at h
  replace h := SvmPeel.bind_loadU64_ok h
  have o200 : (c + LockOff.end_).toNat = c.toNat + 200 := at200 hw
  have o208 : (c + LockOff.zero).toNat = c.toNat + 208 := off_nat hw (by decide)
  have o216 : (c + LockOff.markA).toNat = c.toNat + 216 := off_nat hw (by decide)
  have o224 : (c + LockOff.markB).toNat = c.toNat + 224 := off_nat hw (by decide)
  have eA : c + LockOff.end_ + 16 = c + LockOff.markA := UInt64.toNat_inj.mp (by rw [at216 hw, o216])
  have eB : c + LockOff.end_ + 24 = c + LockOff.markB := UInt64.toNat_inj.mp (by rw [at224 hw, o224])
  split at h <;> rename_i u
  · obtain ⟨-, e⟩ := bpure h
    exact ⟨fun x => absurd u (by rw [x]; decide), fun _ => e⟩
  · refine ⟨fun _ => ?_, fun x => absurd x (by simpa using u)⟩
    replace h := SvmPeel.bind_loadU8_ok h
    replace h := SvmPeel.bind_storeU8_ok h
    replace h := SvmPeel.bind_storeU64_ok h
    replace h := SvmPeel.bind_storeU64_ok h
    replace h := SvmPeel.bind_storeU64_ok h
    unfold storeU64 rawStoreU64 at h
    cases h
    have o6 := at6 hw
    unfold Locked Marked endOf
    rw [eA, eB]
    refine ⟨⟨?_, ?_, rd_self ..⟩, ?_⟩
    · rw [MemBytes.readU8_writeU64_disj _ _ _ _ (by omega) (by omega), MemBytes.readU8_writeU64_disj _ _ _ _ (by omega) (by omega),
        MemBytes.readU8_writeU64_disj _ _ _ _ (by omega) (by omega), MemBytes.readU8_writeU64_disj _ _ _ _ (by omega) (by omega), MemBytes.readU8_writeU8_self]
      exact bit_set _
    · rw [MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega), rd_self]
    · rw [MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega), MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega),
        MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega), rd_self]

/-- The terms of a user's market that keep its pool while the price stands still: the least margin is at most $0.001, and funding has no base rate, is at most 5 per 10,000 in 8 hours and has a decay
    of 1 to 3,600 slots, or there is none. And what a trader who is closed can lose: the liquidation fee is at most 1 % of the position, the least margin at most 10 %. -/
abbrev GoodTerms (s : SvmState) (m : Ptr) : Prop :=
  (s.readU64 (m + MktOff.liqFeeBps)).toNat ≤ 100 ∧ (s.readU64 (m + MktOff.mmBps)).toNat ≤ 1000 ∧ (s.readU64 (m + MktOff.minMm)).toNat ≤ 1000 ∧ ((s.readU64 (m + MktOff.fundingCfg) >>> 32) &&& 0xFFFF).toNat ≤ 5 ∧
    (s.readU64 (m + MktOff.fundingCfg) = 0 ∨
      (s.readU64 (m + MktOff.fundingCfg) &&& 0xFFFF = 0 ∧ 1 ≤ (s.readU64 (m + MktOff.fundingCfg) >>> 48).toNat ∧ (s.readU64 (m + MktOff.fundingCfg) >>> 48).toNat ≤ 3600))

theorem userTerms_ok {m : Ptr} {s t : SvmState} (h : FeedRelay.checkUserTerms m s = .ok () t) : t = s ∧ GoodTerms s m := by
  unfold FeedRelay.checkUserTerms at h
  iterate 5 replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨terms, h⟩ := SvmPeel.bind_require_ok h
  have most := ((FeedRelay.userTermsU_iff ..).mp terms).2.2.2.2.2
  obtain ⟨⟨⟩, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  unfold FeedRelay.checkUserLiqFee at h1
  replace h1 := SvmPeel.bind_loadU64_ok h1
  obtain ⟨fee, e1⟩ := (require_ok_iff ..).mp h1
  rw [e1] at h
  have cheap : (s.readU64 (m + MktOff.liqFeeBps)).toNat ≤ 100 := UInt64.le_iff_toNat_le.mp (by simpa using fee)
  obtain ⟨⟨⟩, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  unfold FeedRelay.checkUserMm at h2
  replace h2 := SvmPeel.bind_loadU64_ok h2
  obtain ⟨line, e2⟩ := (require_ok_iff ..).mp h2
  rw [e2] at h
  have low : (s.readU64 (m + MktOff.mmBps)).toNat ≤ 1000 := UInt64.le_iff_toNat_le.mp (by simpa using line)
  unfold FeedRelay.checkUserFunding at h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨mm, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  have least : (s.readU64 (m + MktOff.minMm)).toNat ≤ 1000 := UInt64.le_iff_toNat_le.mp (by simpa using mm)
  split at h <;> rename_i z
  · obtain ⟨-, e⟩ := bpure h
    exact ⟨e, cheap, low, least, most, .inl (by simpa using z)⟩
  · obtain ⟨r, e⟩ := (require_ok_iff ..).mp h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le] at r
    exact ⟨e, cheap, low, least, most, .inr ⟨r.1.1, r.1.2, r.2⟩⟩

/-- **The relay of a user's market is made only with these terms.** `userTermsU_iff` has the other terms. Core never changes them. -/
theorem userMarket_ok {m fd : Ptr} {lim : UInt64} {s t : SvmState} (h : FeedRelay.checkUserMarket m fd lim s = .ok () t) : GoodTerms s m := by
  unfold FeedRelay.checkUserMarket at h
  obtain ⟨⟨⟩, s1, h1, -⟩ := (bind_ok_iff ..).mp h
  exact (userTerms_ok h1).2

/-- **One owner, and terms that keep the pool.** On a user's market InitRisk goes on only if the wallet that makes the pool, and so the one that can give notice, is the one that will take the money out;
    and only with the terms that the relay asks for, so also where the relay is of an older version that took others. -/
theorem userPool_ok {m : Ptr} {dex payer : AccountView} {lpAuth : Ptr} {s t : SvmState} (h : userPool m dex payer lpAuth s = .ok () t) :
    t = s ∧ (s.readU64 (m + MktOff.maxMoveBps) = USER_MOVE_BPS → readPubkey s lpAuth = readPubkey s (AccountView.keyPtr payer) ∧ GoodTerms s m) := by
  unfold userPool at h
  replace h := SvmPeel.bind_loadU64_ok h
  split at h <;> rename_i u
  · obtain ⟨-, e⟩ := bpure h
    exact ⟨e, fun x => absurd u (by rw [x]; decide)⟩
  · obtain ⟨⟨⟩, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
    clear h
    obtain ⟨e1, good⟩ := userTerms_ok h1
    clear h1
    subst e1
    unfold dexClosed at h2
    svm_peel_all h2
    unfold requireKeyEq at h2
    replace h2 := SvmPeel.bind_pubkeyEq_ok h2
    obtain ⟨e, r⟩ := (require_ok_iff ..).mp h2
    exact ⟨r, fun _ => ⟨by simpa using e, good⟩⟩

instance (a : AccountView) : SvmPeel.PureOp (requireFunded a) := by unfold requireFunded; infer_instance
instance (p : Ptr) : SvmPeel.PureOp (OldKernels.pubkeyIsZero p) := by unfold OldKernels.pubkeyIsZero; infer_instance
instance (a b : UInt64) : SvmPeel.PureOp (userSpread a b) := by unfold userSpread; infer_instance

/-- Account `b` is the one after `a` in the accounts of the instruction, as they stand in `s`. -/
def Next (s : SvmState) (a b : AccountView) : Prop := AccountView.nextCursor a s = .ok b s

/-- What InitRisk writes into the pool's account before it takes the report key. The text of `handleInit`. -/
def initHead (percProg dex mkt lpPfl : AccountView) (ix : LeanSVM.ByteSlice) (cData : Ptr) (bump vm am : UInt8) : SolanaM Unit := do
  CPI.zeroWords cData 0 (CfgOff.size >>> 3)
  storeU32 cData CfgOff.magic MAGIC_RCFG
  storeU8  cData CfgOff.bump bump
  storeU8  cData CfgOff.venueMode vm
  storeU8  cData CfgOff.attMaxTier am
  storeU8  cData CfgOff.version CFG_ORDERS
  pubkeyCopy (cData + CfgOff.percProg) (AccountView.keyPtr percProg)
  pubkeyCopy (cData + CfgOff.dex)      (AccountView.keyPtr dex)
  pubkeyCopy (cData + CfgOff.market)   (AccountView.keyPtr mkt)
  pubkeyCopy (cData + CfgOff.lpPfl)    (AccountView.keyPtr lpPfl)
  pubkeyCopy (cData + CfgOff.riskAuth) (ix.ptr + 128)
  pubkeyCopy (cData + CfgOff.lpAuth)   (ix.ptr + 160)

/-- What InitRisk does after it took the report key: the numbers of the pool, the event, and last the lock. The text of `handleInit`. -/
def initRest (ix : LeanSVM.ByteSlice) (mData cData : Ptr) (lam kink util spread launch lTier t0 t1 t2 l1 l2 l3 ep now pad : UInt64) : SolanaM Unit := do
  storeU64 cData CfgOff.marketId (← loadU64 mData MktOff.marketId)
  storeU64 cData CfgOff.lambdaBps lam
  storeU64 cData CfgOff.kinkBps kink
  storeU64 cData CfgOff.utilMaxBps util
  storeU64 cData CfgOff.spreadBps spread
  storeU64 cData CfgOff.lLaunch launch
  storeU64 cData CfgOff.lTier lTier
  storeU64 cData CfgOff.thr0 t0
  storeU64 cData CfgOff.thr1 t1
  storeU64 cData CfgOff.thr2 t2
  storeU64 cData CfgOff.lev1 l1
  storeU64 cData CfgOff.lev2 l2
  storeU64 cData CfgOff.lev3 l3
  storeU64 cData CfgOff.epochSlots ep
  storeU64 cData CfgOff.minAgeSlots (← loadU64 ix.ptr 104)
  storeU64 cData CfgOff.t0Slot now
  storeU64 cData CfgOff.ceilX100 launch
  storeU64 cData CfgOff.ceilSlot now
  storeU64 cData CfgOff.bufferSeen (← loadU64 mData MktOff.buffer)
  storeU64 cData CfgOff.reportTtl (← loadU64 ix.ptr 112)
  storeU64 cData CfgOff.nFloorAtoms (← loadU64 ix.ptr 120)
  storeU64 cData CfgOff.lastTarget launch
  storeU64 cData CfgOff.padBps pad
  log64 EVT_INIT now lTier launch lam
  initLock mData cData

/-- The last step of `initRest` is the lock. -/
theorem initRest_ok {ix : LeanSVM.ByteSlice} {m c : Ptr} {lam kink util spread launch lTier t0 t1 t2 l1 l2 l3 ep now pad : UInt64} {s t : SvmState}
    (h : initRest ix m c lam kink util spread launch lTier t0 t1 t2 l1 l2 l3 ep now pad s = .ok () t) : ∃ s1, initLock m c s1 = .ok () t := by
  unfold initRest at h
  generalize initLock = lockF at h ⊢
  repeat with_reducible (have h2 := (bind_ok_iff ..).mp h; clear h; obtain ⟨_, _, _, h⟩ := h2)
  exact ⟨_, h⟩

set_option maxHeartbeats 2000000 in
/-- **Op 0, for every input: every run of InitRisk that succeeds, from its first state `s` to its last state `t`.** The accounts are those of the instruction, in order: the pool, the payer, Core, the
    dex, the market, the pool's Core account, its signer. **If the market is one of a user in the last state, the pool is locked in it, without an end.** The payer has signed. Between `s` and `t` the run goes through the three checks of
    addresses (`u1`, `u2`, `u3`) to `userPool`, which runs in `u3`: on a user's market the `lpAuth` of the instruction (byte 160) is the payer, and the market has `GoodTerms` (`userPool_ok`). Then Core
    makes the pool's account (`u4`), the clock is read (`u5`), and after `initHead` (`u6`) the report key of the instruction (byte 192) is taken, only if it does not look like a lock (`u7`). -/
theorem born_locked {input : Ptr} {s t : SvmState} (h : handleInit input s = .ok () t) (hhi : input.toNat + 1000 ≤ 2 ^ 64) :
    ∃ n ix progId payer percProg dex mkt lpPfl rcPda,
      Input.parseIxOnly input s = .ok (n, Input.firstAccount input, ix, progId) s ∧
      (Next s (Input.firstAccount input) payer ∧ Next s payer percProg ∧ Next s percProg dex ∧ Next s dex mkt ∧ Next s mkt lpPfl ∧ Next s lpPfl rcPda) ∧
      (t.readU64 (AccountView.dataPtr mkt + MktOff.maxMoveBps) = USER_MOVE_BPS → Locked t (cfgOf input) ∧ endOf t (cfgOf input) = NEVER) ∧
      AccountView.isSigner payer s = .ok true s ∧
      ∃ isRecip b0 bump u1 u2 u3, pubkeyEq (AccountView.dataPtr mkt + MktOff.rewardRecipient) (AccountView.keyPtr payer) s = .ok isRecip s ∧ recAuthority n isRecip rcPda mkt payer s = .ok () u1 ∧
        canonBump TAG_CFG (AccountView.keyPtr mkt) (AccountView.keyPtr payer) progId (AccountView.keyPtr (Input.firstAccount input)) RErr.badPda u1 = .ok b0 u2 ∧ loadU8 ix.ptr 1 u2 = .ok bump u2 ∧
        verifyPda3 TAG_RC (AccountView.keyPtr (Input.firstAccount input)) bump progId (AccountView.keyPtr rcPda) RErr.badPda u2 = .ok () u3 ∧
        userPool (AccountView.dataPtr mkt) dex payer (ix.ptr + 160) u3 = .ok () u3 ∧
        (u3.readU64 (AccountView.dataPtr mkt + MktOff.maxMoveBps) = USER_MOVE_BPS →
          readPubkey u3 (ix.ptr + 160) = readPubkey u3 (AccountView.keyPtr payer) ∧ GoodTerms u3 (AccountView.dataPtr mkt)) ∧
      ∃ vm am now u4 u5 u6 u7, cpiInitPortfolio percProg dex lpPfl rcPda (AccountView.keyPtr (Input.firstAccount input)) progId bump u3 = .ok () u4 ∧
        OldKernels.getClockSlot u4 = .ok now u5 ∧ initHead percProg dex mkt lpPfl ix (cfgOf input) bump vm am u5 = .ok () u6 ∧
        ¬ Marked u6 (ix.ptr + 192) ∧ initReportKey (AccountView.dataPtr mkt) (cfgOf input) (ix.ptr + 192) u6 = .ok () u7 ∧
        ∃ lam kink util spread launch lTier t0 t1 t2 l1 l2 l3 ep pad,
          initRest ix (AccountView.dataPtr mkt) (cfgOf input) lam kink util spread launch lTier t0 t1 t2 l1 l2 l3 ep now pad u7 = .ok () t := by
  have e := cfgOf_nat hhi
  have b : (cfgOf input).toNat + 472 ≤ 2 ^ 64 := by omega
  unfold handleInit at h
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨⟨n, rcfg, ix, progId⟩, h0, h⟩ := h2
  have er : rcfg = Input.firstAccount input := (parse_ok h0).2
  try dsimp only at h
  subst er
  replace h := (SvmPeel.bind_require_ok h).2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨payer, c1, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨percProg, c2, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨dex, c3, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨mkt, c4, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨lpPfl, c5, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨rcPda, c6, h⟩ := h2
  refine ⟨n, ix, progId, payer, percProg, dex, mkt, lpPfl, rcPda, h0, ⟨c1, c2, c3, c4, c5, c6⟩, ?_⟩
  clear h0 c1 c2 c3 c4 c5 c6
  repeat first
    | with_reducible (have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨_, _, h⟩ := h2)
    | dsimp only at h
  have sig : AccountView.isSigner payer s = .ok true s := by
    obtain ⟨b, e, hb, hr⟩ : ∃ b e, AccountView.isSigner payer s = .ok b s ∧ SolanaM.require b e s = .ok () s := ⟨_, _, by assumption, by assumption⟩
    cases ((require_ok_iff ..).mp hr).1
    exact hb
  have h2 := (bind_ok_iff ..).mp h; clear h; obtain ⟨⟨⟩, u1, r1, h⟩ := h2
  have h2 := (bind_ok_iff ..).mp h; clear h; obtain ⟨b0, u2, r2, h⟩ := h2
  try dsimp only at h
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨bump, hbump, h⟩ := h2
  repeat first
    | with_reducible (have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨_, -, h⟩ := h2)
    | dsimp only at h
  have h2 := (bind_ok_iff ..).mp h; clear h; obtain ⟨⟨⟩, u3, r3, h⟩ := h2
  repeat first
    | with_reducible (have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨_, -, h⟩ := h2)
    | dsimp only at h
  have h2 := (bind_ok_iff ..).mp h; clear h; obtain ⟨⟨⟩, v3, r4, h⟩ := h2
  obtain ⟨e4, one⟩ := userPool_ok r4
  subst e4
  have h2 := (bind_ok_iff ..).mp h; clear h; obtain ⟨⟨⟩, u4, r5, h⟩ := h2
  repeat first
    | with_reducible (have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨_, -, h⟩ := h2)
    | dsimp only at h
  have h2 := (bind_ok_iff ..).mp h; clear h; obtain ⟨now, u5, r6, h⟩ := h2
  suffices x : ∃ vm am u6 u7, initHead percProg dex mkt lpPfl ix (cfgOf input) bump vm am u5 = .ok () u6 ∧ initReportKey (AccountView.dataPtr mkt) (cfgOf input) (ix.ptr + 192) u6 = .ok () u7 ∧
      ∃ lam kink util spread launch lTier t0 t1 t2 l1 l2 l3 ep pad,
        initRest ix (AccountView.dataPtr mkt) (cfgOf input) lam kink util spread launch lTier t0 t1 t2 l1 l2 l3 ep now pad u7 = .ok () t by
    obtain ⟨vm, am, u6, u7, a1, a2, a3⟩ := x
    refine ⟨?_, sig, _, _, _, u1, u2, v3, by assumption, r1, r2, hbump, r3, r4, one, vm, am, now, u4, u5, u6, u7, r5, r6, a1, initReportKey_ok a2, a2, a3⟩
    intro user
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, a3⟩ := a3
    obtain ⟨s1, l⟩ := initRest_ok a3
    obtain ⟨yes, no⟩ := initLock_ok l b
    by_cases q : s1.readU64 (AccountView.dataPtr mkt + MktOff.maxMoveBps) = USER_MOVE_BPS
    · exact yes q
    · rw [no q] at user; exact absurd user q
  clear r1 r2 r3 r4 r5 r6 one
  try dsimp only at h
  unfold cfgOf
  generalize initReportKey = keyF at h ⊢
  iterate 12 with_reducible (have h2 := (bind_ok_iff ..).mp h; clear h; obtain ⟨⟨⟩, _, _, h⟩ := h2)
  have h2 := (bind_ok_iff ..).mp h; clear h; obtain ⟨⟨⟩, u7, a2, h⟩ := h2
  have rest : ∃ lam kink util spread launch lTier t0 t1 t2 l1 l2 l3 ep pad, initRest ix (AccountView.dataPtr mkt) (AccountView.dataPtr (Input.firstAccount input)) lam kink util spread launch lTier t0 t1 t2 l1 l2 l3 ep now pad u7 = .ok () t :=
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, by unfold initRest; exact h⟩
  clear h
  exact ⟨_, _, _, u7, by
    unfold initHead
    repeat with_reducible first
      | assumption
      | exact (bind_ok_iff ..).mpr ⟨(), _, by assumption, by assumption⟩
      | refine (bind_ok_iff ..).mpr ⟨(), _, by assumption, ?_⟩, a2, rest⟩

/-! ### 4. Nobody opens after the end -/

theorem openEnded_ok {c opening : UInt64} {s t : SvmState} (h : openEnded c opening s = .ok () t) (hc : s.stackSp.toNat ≤ c.toNat) (hw : c.toNat + 472 ≤ 2 ^ 64) :
    Ended s c s.unixTimestamp → opening = 0 := by
  intro en
  unfold openEnded at h
  split at h <;> rename_i z
  · simpa using z
  obtain ⟨m, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨e, hm⟩ := bornLocked_ok h1
  rw [e] at h
  rcases hm with ⟨em, -⟩ | ⟨-, no⟩
  · rw [em, ite_eq_right (by decide)] at h
    obtain ⟨⟨sl, ts⟩, s2, h2, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨ets, -, ab⟩ := clock_ok h2
    dsimp only at h ets
    obtain ⟨p, s3, h3, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨-, hp⟩ := pastEnd_ok h3
    obtain ⟨zero, -⟩ := (require_ok_iff ..).mp h
    rcases hp with ⟨o, -⟩ | ⟨-, not⟩
    · rw [o] at zero; exact absurd zero (by decide)
    · rw [ets] at not; exact absurd ((ab.ended hc hw).mpr en) not
  · exact absurd en.1 no

/-- The part of a fill that opens, in units: from `tbR` units on the side `tbL` to `taR` on `taL`. -/
def openPart (tbL : Bool) (tbR : UInt64) (taL : Bool) (taR : UInt64) : UInt64 :=
  if taR == 0 then 0 else if (taR != 0 && tbR != 0 && taL == tbL) then (if taR > tbR then taR - tbR else 0) else taR

/-- **A fill that opens nothing leaves the position flat, or on its side and not larger.** -/
theorem openPart_zero {tbL taL : Bool} {tbR taR : UInt64} (h : openPart tbL tbR taL taR = 0) : taR = 0 ∨ (tbR ≠ 0 ∧ taL = tbL ∧ taR.toNat ≤ tbR.toNat) := by
  unfold openPart at h
  by_cases a : taR = 0
  · exact .inl a
  refine .inr ?_
  rw [ite_eq_right (by simpa using a)] at h
  split at h <;> rename_i b
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at b
    refine ⟨b.1.2, b.2, ?_⟩
    split at h <;> rename_i g
    · have g := UInt64.lt_iff_toNat_lt.mp g
      have := congrArg UInt64.toNat h
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), show (0 : UInt64).toNat = 0 from rfl] at this
      omega
    · exact Nat.le_of_not_lt fun x => g (UInt64.lt_iff_toNat_lt.mpr x)
  · exact absurd h a

private theorem or_zero_left {a b : UInt64} (h : a ||| b = 0) : a = 0 := by
  have h := congrArg UInt64.toNat h
  rw [UInt64.toNat_or, show (0 : UInt64).toNat = 0 from rfl] at h
  exact UInt64.toNat_inj.mp (Nat.le_zero.mp (h ▸ Nat.left_le_or))

/-- **No successful fill opens anything from the end on.** Every fill against the pool passes `postFillGate` (op 23 trades two seats with each other and tells Core that both only close). It starts in `s`, right after the fill; `s1` is the state after its first step, `pfgLp`,
    and `s2` after its second, `pfgRec`, which has split what the fill did. -/
theorem no_opening_after_the_end {c m lp td sim : Ptr} {s t : SvmState} (h : postFillGate c m lp td sim s = .ok () t) :
    ∃ s1 s2, pfgLp m lp sim s = .ok () s1 ∧ pfgRec c td sim s1 = .ok () s2 ∧
      (s2.stackSp.toNat ≤ c.toNat → c.toNat + 472 ≤ 2 ^ 64 → Ended s2 c s2.unixTimestamp → s2.readU64 (sim + Sim.opening) = 0) := by
  unfold postFillGate at h
  obtain ⟨⟨⟩, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  refine ⟨s1, s2, h1, h2, fun hc hw en => ?_⟩
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  split at h <;> rename_i z
  · exact or_zero_left (by simpa using z)
  · replace h := SvmPeel.bind_loadU64_ok h
    obtain ⟨⟨⟩, s3, h3, -⟩ := (bind_ok_iff ..).mp h
    exact openEnded_ok h3 hc hw en

private theorem findLeg_pure (p mid idx : UInt64) : PureM (OldKernels.findLegLoop p mid idx) := by
  unfold OldKernels.findLegLoop
  split
  · exact PureM.pure _
  · rename_i hi
    have next := findLeg_pure p mid (idx + 1)
    refine PureM.bind (PureM.loadU8 _ _) fun _ => ?_
    dsimp only
    split
    · refine PureM.bind (PureM.loadU64 _ _) fun _ => ?_
      split
      · exact PureM.pure _
      · exact next
    · exact next
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  have hi : ¬ idx ≥ MAX_LEGS := by assumption
  have hi := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hi)
  have m : MAX_LEGS.toNat < 2 ^ 32 := by decide
  have o : (idx + 1).toNat = idx.toNat + 1 := by rw [UInt64.toNat_add]; show (_ + 1) % _ = _; omega
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), o]
  omega

instance (p mid : UInt64) : SvmPeel.PureOp (legLong p mid) := ⟨by
  unfold legLong
  refine PureM.bind (findLeg_pure _ _ _) fun _ => ?_
  split
  · exact PureM.pure _
  · refine PureM.bind (PureM.loadU8 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ => ?_
    split <;> exact PureM.pure _⟩

instance (p mid : UInt64) : SvmPeel.PureOp (legRawMag p mid) := ⟨by
  unfold legRawMag
  refine PureM.bind (findLeg_pure _ _ _) fun _ => ?_
  split
  · exact PureM.pure _
  · refine PureM.bind (PureM.loadU8 _ _) fun _ => ?_
    split
    · exact PureM.pure _
    · exact PureM.loadU64 _ _⟩

/-- `pfgRec` stores the part that opens: from the position before the fill, which stands in `sim`, to the one that the seat's own account shows now. -/
theorem pfgRec_ok {c td sim : Ptr} {s t : SvmState} (h : pfgRec c td sim s = .ok () t) (hw : sim.toNat + 256 ≤ 2 ^ 64) :
    ∃ taL taR, legLong td (s.readU64 (sim + Sim.mid)) s = .ok taL s ∧ legRawMag td (s.readU64 (sim + Sim.mid)) s = .ok taR s ∧
      t.readU64 (sim + Sim.opening) = openPart (s.readU8 (sim + Sim.tbL) == 1) (s.readU64 (sim + Sim.tbR)) taL taR := by
  unfold pfgRec at h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU8_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU8_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨taL, l1, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨taR, l2, h⟩ := SvmPeel.bind_pureM_ok h
  refine ⟨taL, taR, l1, l2, ?_⟩
  obtain ⟨⟨⟩, u, -, h⟩ := (bind_ok_iff ..).mp h
  replace h := SvmPeel.bind_storeU64_ok h
  replace h := SvmPeel.bind_storeU64_ok h
  replace h := SvmPeel.bind_storeU64_ok h
  replace h := SvmPeel.bind_storeU64_ok h
  unfold storeU64 rawStoreU64 at h
  cases h
  have o (d : UInt64) (hd : d.toNat < 256) : (sim + d).toNat = sim.toNat + d.toNat := by rw [UInt64.toNat_add]; omega
  have o1 : (sim + Sim.opening).toNat = sim.toNat + 144 := o _ (by decide)
  have o2 : (sim + Sim.unc).toNat = sim.toNat + 152 := o _ (by decide)
  have o3 : (sim + Sim.cov).toNat = sim.toNat + 160 := o _ (by decide)
  have o4 : (sim + Sim.taL).toNat = sim.toNat + 168 := o _ (by decide)
  have o5 : (sim + Sim.taR).toNat = sim.toNat + 176 := o _ (by decide)
  rw [MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega), MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega),
    MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega), MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega), rd_self]
  rfl

/-- **After every fill that succeeds from the end on, the seat is flat, or on its side and not larger than before**: `s` is the state right after the fill, `s1` the one after the gate's first step (`pfgLp`), in which `taL`, `taR` are read from the
    seat's own account, and side and size before the fill from `sim`. -/
theorem only_closes_after_the_end {c m lp td sim : Ptr} {s t : SvmState} (h : postFillGate c m lp td sim s = .ok () t) (hs : sim.toNat + 256 ≤ 2 ^ 64) :
    ∃ s1 s2 taL taR, pfgLp m lp sim s = .ok () s1 ∧ legLong td (s1.readU64 (sim + Sim.mid)) s1 = .ok taL s1 ∧ legRawMag td (s1.readU64 (sim + Sim.mid)) s1 = .ok taR s1 ∧ pfgRec c td sim s1 = .ok () s2 ∧
      (s2.stackSp.toNat ≤ c.toNat → c.toNat + 472 ≤ 2 ^ 64 → Ended s2 c s2.unixTimestamp →
        taR = 0 ∨ (s1.readU64 (sim + Sim.tbR) ≠ 0 ∧ taL = (s1.readU8 (sim + Sim.tbL) == 1) ∧ taR.toNat ≤ (s1.readU64 (sim + Sim.tbR)).toNat)) := by
  obtain ⟨s1, s2, r0, r, no⟩ := no_opening_after_the_end h
  obtain ⟨taL, taR, l1, l2, e⟩ := pfgRec_ok r hs
  exact ⟨s1, s2, taL, taR, r0, l1, l2, r, fun hc hw en => openPart_zero (e ▸ no hc hw en)⟩

/-! ### 5. Op 22 -/

/-- **Before the end op 22 asks nothing new**: `endStage` is 0 then, it stands at 72 of the table, and `dueNow` says 0 without looking at a price. -/
theorem dueNow_before {m c : UInt64} {s : SvmState} (h : s.readU64 (c + 72) = 0) : dueNow m c s = .ok 0 s := by
  unfold dueNow
  show SolanaM.bind (loadU64 c 72) _ s = _
  unfold SolanaM.bind loadU64 rawLoadU64
  dsimp only
  rw [h]
  rfl

/-- **From `LAST_CALL` after the end on op 22 asks no margin of any seat, whatever the mark and the source's price are**: `endStage` is 2 then (`endStage_ok`), and `dueNow` says 1 without looking at a price. -/
theorem dueNow_last {m c : UInt64} {s : SvmState} (h : s.readU64 (c + 72) = 2) : dueNow m c s = .ok 1 s := by
  unfold dueNow
  show SolanaM.bind (loadU64 c 72) _ s = _
  unfold SolanaM.bind loadU64 rawLoadU64
  dsimp only
  rw [h]
  rfl

/-- **What stands at 72 of the table**: 0 before the end and without a lock, 1 from the end on, 2 from `LAST_CALL` after it on, and nothing is written. -/
theorem endStage_ok {c ts r : UInt64} {s t : SvmState} (h : endStage c ts s = .ok r t) :
    t = s ∧ (r = 0 ∧ ¬ Ended s c ts ∨ r = 1 ∧ Ended s c ts ∧ ts.toNat < (endOf s c).toNat + 86400 ∨ r = 2 ∧ Ended s c ts ∧ (endOf s c).toNat + 86400 ≤ ts.toNat) := by
  have eL : LAST_CALL.toNat = 86400 := by decide
  unfold endStage at h
  obtain ⟨a, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨e, ha⟩ := pastEnd_ok h1
  subst e
  rcases ha with ⟨ea, en⟩ | ⟨ea, en⟩
  · subst ea
    rw [ite_eq_right (by decide)] at h
    split at h <;> rename_i b
    · obtain ⟨e1, e2⟩ := bpure h
      have b := UInt64.lt_iff_toNat_lt.mp b
      exact ⟨e2, .inr (.inl ⟨e1, en, by omega⟩)⟩
    · have b : LAST_CALL.toNat ≤ ts.toNat := Nat.le_of_not_lt fun x => b (UInt64.lt_iff_toNat_lt.mpr x)
      have d := UInt64.toNat_sub_of_le ts LAST_CALL (UInt64.le_iff_toNat_le.mpr b)
      obtain ⟨a2, s2, h2, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨e, hb⟩ := pastEnd_ok h2
      subst e
      rcases hb with ⟨eb, en2⟩ | ⟨eb, en2⟩
      · subst eb
        rw [ite_eq_right (by decide)] at h
        obtain ⟨e1, e2⟩ := bpure h
        have := en2.2.2
        exact ⟨e2, .inr (.inr ⟨e1, en, by omega⟩)⟩
      · subst eb
        rw [ite_eq_left (by decide)] at h
        obtain ⟨e1, e2⟩ := bpure h
        refine ⟨e2, .inr (.inl ⟨e1, en, Nat.lt_of_not_le fun x => en2 ⟨en.1, en.2.1, by omega⟩⟩)⟩
  · subst ea
    rw [ite_eq_left (by decide)] at h
    obtain ⟨e1, e2⟩ := bpure h
    exact ⟨e2, .inl ⟨e1, en⟩⟩

/-- Before that it closes every seat only while both ends of the source's price are at most a hundredth from the mark. -/
theorem dueNow_ok {m c r : UInt64} {s t : SvmState} (h : dueNow m c s = .ok r t) (h1 : r = 1) :
    s.readU64 (c + 72) = 2 ∨ s.readU64 (c + 72) ≠ 0 ∧ (s.readU64 (c + 64)).toNat ≤ (s.readU64 (m + MktOff.markPrice)).toNat + (s.readU64 (m + MktOff.markPrice)).toNat * 100 / 10000 ∧
      (s.readU64 (m + MktOff.markPrice)).toNat ≤ (s.readU64 (c + 56)).toNat + (s.readU64 (m + MktOff.markPrice)).toNat * 100 / 10000 := by
  unfold dueNow at h
  replace h := SvmPeel.bind_loadU64_ok h
  split at h <;> rename_i z
  · rw [(bpure h).1] at h1; exact absurd h1 u64_not_01
  split at h <;> rename_i z2
  · exact .inl (by simpa using z2)
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨b, s1, hb, h⟩ := (bind_ok_iff ..).mp h
  split at h <;> rename_i y
  · rw [(bpure h).1] at h1; exact absurd h1 u64_not_01
  rcases markBehind_ok hb with o | ⟨-, a, b'⟩
  · exact absurd (by rw [o]; rfl) y
  · exact .inr ⟨by simpa using z, a, b'⟩

/-- **From `LAST_CALL` after the end on op 23's limit for a side is half of the pool's money, whatever the mark and the source's price are**; before that `lastShare` is `pairShare`. -/
theorem lastShare_ok {mark c : UInt64} {s : SvmState} :
    lastShare mark c s = if s.readU64 (c + 72) = 2 then .ok POOL_SHARE s else pairShare mark (s.readU64 (c + 56)) (s.readU64 (c + 64)) s := by
  unfold lastShare
  show SolanaM.bind (loadU64 c 72) _ s = _
  unfold SolanaM.bind loadU64 rawLoadU64
  dsimp only
  by_cases h : s.readU64 (c + 72) = 2
  · rw [if_pos h, h]; rfl
  · rw [if_neg h, ite_eq_right (by simpa using h)]; rfl

/-- **The price of such a close.** On the worse side of the mark, never past the source's price, and never further from the mark than a hundredth of it nor than the seat's money `can` goes. No fee is in it. -/
theorem duePx_ok {m q can qty px : UInt64} {buys : Bool} {s t : SvmState} (h : duePx m q can qty buys s = .ok px t)
    (h1 : 1 ≤ (s.readU64 (m + MktOff.markPrice)).toNat) (hM : (s.readU64 (m + MktOff.markPrice)).toNat ≤ MAX_PRICE.toNat) :
    ∃ most s1, perOne can qty s = .ok most s1 ∧
      if buys then (s.readU64 (m + MktOff.markPrice)).toNat ≤ px.toNat ∧ px.toNat ≤ max (s.readU64 (m + MktOff.markPrice)).toNat (s.readU64 (q + 8)).toNat ∧
          px.toNat - (s.readU64 (m + MktOff.markPrice)).toNat ≤ min most.toNat ((s.readU64 (m + MktOff.markPrice)).toNat / 100)
      else px.toNat ≤ (s.readU64 (m + MktOff.markPrice)).toNat ∧ min (s.readU64 (m + MktOff.markPrice)).toNat (s.readU64 (q + 0)).toNat ≤ px.toNat ∧
          (s.readU64 (m + MktOff.markPrice)).toNat - px.toNat ≤ min most.toNat ((s.readU64 (m + MktOff.markPrice)).toNat / 100) := by
  have g1 : ORDER_GAP.toNat = 100 := by decide
  have g2 : BPS_DEN.toNat = 10000 := by decide
  unfold duePx at h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨gap, s0, hg, h0⟩ := (bind_ok_iff ..).mp h
  clear h
  obtain ⟨-, eg, es⟩ := (Math.mulDiv64_ok_iff ..).mp hg
  rw [g1, g2] at eg
  rw [es] at h0
  obtain ⟨most, s1, hp, h1'⟩ := (bind_ok_iff ..).mp h0
  clear h0
  refine ⟨most, s1, hp, ?_⟩
  obtain ⟨mo, s1', hm, h2⟩ := (bind_ok_iff ..).mp h1'
  clear h1'
  obtain ⟨em, es⟩ := lowerOf_ok hm
  subst es
  rw [(perOne_ok hp).1] at h2
  have mn : mo.toNat = min most.toNat gap.toNat := by
    rw [em]; unfold lower; split <;> rename_i x
    · have := UInt64.lt_iff_toNat_lt.mp x; omega
    · have : ¬ _ := fun y => x (UInt64.lt_iff_toNat_lt.mpr y); omega
  replace h2 := SvmPeel.bind_loadU64_ok h2
  replace h2 := SvmPeel.bind_loadU64_ok h2
  obtain ⟨n, s2, hn, h3⟩ := (bind_ok_iff ..).mp h2
  clear h2
  obtain ⟨top, s3, ht, h⟩ := (bind_ok_iff ..).mp h3
  clear h3
  obtain ⟨et, -⟩ := lowerOf_ok ht
  generalize s.readU64 (m + MktOff.markPrice) = mark at *
  generalize s.readU64 (q + 0) = lo at *
  generalize s.readU64 (q + 8) = hi at *
  have w := baseU_worst mark lo hi buys
  have one := Companions.PoolOrders.Verify.baseU_is_one mark lo hi buys
  have tn : top.toNat = min MAX_PRICE.toNat n.toNat := by
    rw [et]; unfold lower; split <;> rename_i x
    · have := UInt64.lt_iff_toNat_lt.mp x; omega
    · have : ¬ _ := fun y => x (UInt64.lt_iff_toNat_lt.mpr y); omega
  have pn : px.toNat = if top.toNat = 0 then 1 else top.toNat := by
    split at h <;> rename_i x
    · rw [(bpure h).1, ite_eq_left (by rw [show top = 0 by simpa using x]; rfl)]; rfl
    · rw [(bpure h).1, ite_eq_right fun y => x (by rw [show top = 0 from UInt64.toNat_inj.mp y]; rfl)]
  cases buys
  · simp only [Bool.false_eq_true, if_false] at w one ⊢
    obtain ⟨-, a, b, d⟩ := nearer_ok hn (by simp only [Bool.false_eq_true, if_false]; exact w.1)
    have : min mark.toNat lo.toNat ≤ (baseU mark lo hi false).toNat := by rcases one with o | o <;> rw [o] <;> omega
    split at pn <;> omega
  · simp only [if_true] at w one ⊢
    obtain ⟨-, a, b, d⟩ := nearer_ok hn (by simp only [if_true]; exact w.1)
    have : (baseU mark lo hi true).toNat ≤ max mark.toNat hi.toNat := by rcases one with o | o <;> rw [o] <;> omega
    split at pn <;> omega

/-- **Never more than 1 % from the mark**, whatever the source's price is. -/
theorem duePx_near {m q can qty px : UInt64} {buys : Bool} {s t : SvmState} (h : duePx m q can qty buys s = .ok px t)
    (h1 : 1 ≤ (s.readU64 (m + MktOff.markPrice)).toNat) (hM : (s.readU64 (m + MktOff.markPrice)).toNat ≤ MAX_PRICE.toNat) :
    px.toNat ≤ (s.readU64 (m + MktOff.markPrice)).toNat + (s.readU64 (m + MktOff.markPrice)).toNat / 100 ∧
      (s.readU64 (m + MktOff.markPrice)).toNat ≤ px.toNat + (s.readU64 (m + MktOff.markPrice)).toNat / 100 := by
  obtain ⟨most, s1, -, w⟩ := duePx_ok h h1 hM
  cases buys
  · simp only [Bool.false_eq_true, if_false] at w; omega
  · simp only [if_true] at w; omega

/-- **It never costs a seat more than it has**: what Core takes for the distance from the mark, rounded up, is at most `can`. -/
theorem duePx_pays_at_most {m q can qty px : UInt64} {buys : Bool} {s t : SvmState} (h : duePx m q can qty buys s = .ok px t)
    (h1 : 1 ≤ (s.readU64 (m + MktOff.markPrice)).toNat) (hM : (s.readU64 (m + MktOff.markPrice)).toNat ≤ MAX_PRICE.toNat) (d : UInt64)
    (hd : d.toNat = if buys then px.toNat - (s.readU64 (m + MktOff.markPrice)).toNat else (s.readU64 (m + MktOff.markPrice)).toNat - px.toNat) :
    (qty.toNat * d.toNat + (POS_SCALE.toNat - 1)) / POS_SCALE.toNat ≤ can.toNat := by
  obtain ⟨most, s1, hp, w⟩ := duePx_ok h h1 hM
  refine under_pays_at_most hp ?_
  cases buys
  · simp only [Bool.false_eq_true, if_false] at w hd; omega
  · simp only [if_true] at w hd; omega

/-! ### 6. The pool can carry the rest -/

/-- **A pool carries a side that is worth half of its money** (op 23 brings both sides there). `v`: what the position is worth, in atoms, rounded up; `im`, `fee`: the opening margin and
    Core's fee in bps; `far`: how far Core's band reaches above the mark, in bps. The left side is what `carries` asks for: the margin and the largest fee, each rounded up. The condition on the
    terms says that margin and fee together are not more than the position itself. -/
theorem half_is_carried {e v im fee far : Nat} (hv : 2 * v ≤ e) (he : 4 ≤ e) (hb : im * 10000 + fee * (10000 + far) ≤ 100000000) :
    (v * im + 9999) / 10000 + ((v * (10000 + far) + 9999) / 10000 * fee + 9999) / 10000 ≤ e := by
  have a : (v * im + 9999) / 10000 * 10000 ≤ v * im + 9999 := Nat.div_mul_le_self _ _
  have b : (v * (10000 + far) + 9999) / 10000 * 10000 ≤ v * (10000 + far) + 9999 := Nat.div_mul_le_self _ _
  generalize (v * im + 9999) / 10000 = A at *
  generalize (v * (10000 + far) + 9999) / 10000 = B at *
  have c : (B * fee + 9999) / 10000 * 10000 ≤ B * fee + 9999 := Nat.div_mul_le_self _ _
  generalize (B * fee + 9999) / 10000 = C at *
  have hf : fee ≤ 10000 := by have : fee * 10000 ≤ fee * (10000 + far) := Nat.mul_le_mul_left _ (by omega); omega
  have b' : B * fee * 10000 ≤ v * (fee * (10000 + far)) + 9999 * fee := by
    calc B * fee * 10000 = B * 10000 * fee := by rw [Nat.mul_right_comm]
      _ ≤ (v * (10000 + far) + 9999) * fee := Nat.mul_le_mul_right _ b
      _ = v * (fee * (10000 + far)) + 9999 * fee := by rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (10000 + far)]
  have h3 : v * (im * 10000) + v * (fee * (10000 + far)) ≤ v * 100000000 := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hb
  have h4 : v * im * 10000 = v * (im * 10000) := Nat.mul_assoc _ _ _
  generalize v * (fee * (10000 + far)) = X at *
  generalize v * (im * 10000) = Y at *
  generalize B * fee = Z at *
  omega

/-! ### 7. No lock, and before the end: as before -/

theorem lockGate_free {c : Ptr} {s : SvmState} (h : ¬ Locked s c) : lockGate c s = .ok () s := by
  have b : bornLocked c s = .ok 0 s := bornLocked_free h
  unfold lockGate
  rw [run_bind b, ite_eq_left (by decide)]
  rfl

theorem openEnded_free {c opening : UInt64} {s : SvmState} (h : ¬ Locked s c) : openEnded c opening s = .ok () s := by
  have b : bornLocked c s = .ok 0 s := bornLocked_free h
  unfold openEnded
  split
  · rfl
  · rw [run_bind b, ite_eq_left (by decide)]
    rfl

theorem pastEnd_free {c ts : UInt64} {s : SvmState} (h : ¬ Locked s c) : pastEnd c ts s = .ok 0 s := by
  have b : bornLocked c s = .ok 0 s := bornLocked_free h
  unfold pastEnd
  rw [run_bind b, ite_eq_left (by decide)]
  rfl

theorem endStage_free {c ts : UInt64} {s : SvmState} (h : ¬ Locked s c) : endStage c ts s = .ok 0 s := by
  unfold endStage
  rw [run_bind (pastEnd_free h), ite_eq_left (by decide)]
  rfl

/-- A close asks nothing of the lock. -/
theorem openEnded_close {c : UInt64} {s : SvmState} : openEnded c 0 s = .ok () s := rfl

/-! The two functions of op 22 as they were before the lock (8eac9acf0), word for word. -/

def closeThinOld (c t : Ptr) (can qty : UInt64) : SolanaM Unit := do
  let percProg : AccountView := ← loadU64 c 0
  let dex : AccountView := ← loadU64 c 8
  let mkt : AccountView := ← loadU64 c 16
  let lp : AccountView := ← loadU64 c 24
  let rcPda : AccountView := ← loadU64 c 32
  let rcfg : AccountView := ← loadU64 c 40
  let pfl : AccountView := ← loadU64 t 0
  let seat : AccountView := ← loadU64 t 8
  let rec_ : AccountView := ← loadU64 t 16
  let now ← loadU64 c 48
  let cData := AccountView.dataPtr rcfg
  let mData := AccountView.dataPtr mkt
  let lpData := AccountView.dataPtr lp
  let tData := AccountView.dataPtr pfl
  let rData := AccountView.dataPtr rec_
  let long ← legLong tData (← loadU64 cData CfgOff.marketId)
  let flags : UInt64 := if long then 2 else 3
  let sim ← stackAlloc 256
  let exitQ ← fillPre cData mData lpData tData rData sim qty flags now
  if exitQ == 1 then
    let px ← underPx mData (c + 56) can qty (!long)
    cpiSeatTrade percProg dex mkt pfl seat lp rcPda (!long) 1 qty px (AccountView.keyPtr rcfg) (← loadU8 cData CfgOff.bump)
    fillPost cData mData lpData tData rData sim now
    endUnder (AccountView.dataPtr seat) 1 px qty

def closeOneOld (c t : Ptr) : SolanaM Unit := do
  let mkt : AccountView := ← loadU64 c 16
  let lp : AccountView := ← loadU64 c 24
  let rcfg : AccountView := ← loadU64 c 40
  let pfl : AccountView := ← loadU64 t 0
  let mData := AccountView.dataPtr mkt
  let tData := AccountView.dataPtr pfl
  let lpData := AccountView.dataPtr lp
  if (← loadU8 mData MktOff.status) != STATUS_ACTIVE then return () -- the one before has ended the market
  let mid ← loadU64 (AccountView.dataPtr rcfg) CfgOff.marketId
  let qty ← sideWorth mData (← legLong tData mid) (← legRawMag tData mid)
  if qty == 0 then return ()
  let st ← stackAlloc 24
  settledNow mData tData mid st
  if (← loadU64 st 16) != 0 then return ← closeBroke c t qty -- whatever the source says: Core lets anybody do this, but would leave the record
  if (← isUnder mData tData st (c + 56) (← lineBps (AccountView.dataPtr rcfg) mData)) == 0 then return ()
  let ours ← poolSide mData tData lpData mid
  if qty <= ours then closeThinOld c t (← loadU64 st 0) qty
  else
    -- the pool has to take contracts over: only on a user's market, inside Core's band, and if it can carry them
    if (← hasBook (AccountView.dataPtr rcfg) mData) == 0 then return ()
    if (← carries mData lpData (← poolAfter mData lpData ours qty) qty (← legLong tData mid)) == 0 then return ()
    let most ← mulDiv64 (← bandOf mData (← loadU64 mData MktOff.markPrice)) qty POS_SCALE
    closeThinOld c t (← lowerOf most (← loadU64 st 0)) qty

/-- `closeOne` with its question about the end as a parameter. -/
def closeOneBy (due_ : UInt64 → UInt64 → SolanaM UInt64) (c t : Ptr) : SolanaM Unit := do
  let mkt : AccountView := ← loadU64 c 16
  let lp : AccountView := ← loadU64 c 24
  let rcfg : AccountView := ← loadU64 c 40
  let pfl : AccountView := ← loadU64 t 0
  let mData := AccountView.dataPtr mkt
  let tData := AccountView.dataPtr pfl
  let lpData := AccountView.dataPtr lp
  if (← loadU8 mData MktOff.status) != STATUS_ACTIVE then return () -- the one before has ended the market
  let mid ← loadU64 (AccountView.dataPtr rcfg) CfgOff.marketId
  let qty ← sideWorth mData (← legLong tData mid) (← legRawMag tData mid)
  if qty == 0 then return ()
  let st ← stackAlloc 24
  settledNow mData tData mid st
  if (← loadU64 st 16) != 0 then return ← closeBroke c t qty -- whatever the source says: Core lets anybody do this, but would leave the record
  let due ← due_ mData c
  if due == 0 then
    if (← isUnder mData tData st (c + 56) (← lineBps (AccountView.dataPtr rcfg) mData)) == 0 then return ()
  let ours ← poolSide mData tData lpData mid
  if qty <= ours then closeThin c t (← loadU64 st 0) qty due
  else
    -- the pool has to take contracts over: only on a user's market, inside Core's band, and if it can carry them
    if (← hasBook (AccountView.dataPtr rcfg) mData) == 0 then return ()
    if (← carries mData lpData (← poolAfter mData lpData ours qty) qty (← legLong tData mid)) == 0 then return ()
    let most ← mulDiv64 (← bandOf mData (← loadU64 mData MktOff.markPrice)) qty POS_SCALE
    closeThin c t (← lowerOf most (← loadU64 st 0)) qty due

theorem closeOne_asks : closeOne = closeOneBy dueNow := rfl

theorem closeThin_before (c t : Ptr) (can qty : UInt64) : closeThin c t can qty 0 = closeThinOld c t can qty := by
  unfold closeThin closeThinOld
  simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, if_false]

/-- **Before the end, and on a pool without a lock, op 22 is what it was.** `dueNow_before`: there `dueNow` answers 0 and changes nothing, and with that answer each seat goes through the old function. -/
theorem closeOne_before : closeOneBy (fun _ _ => pure 0) = closeOneOld := by
  funext c t
  unfold closeOneBy closeOneOld
  simp only [pure_bind_, closeThin_before, show ((0 : UInt64) == 0) = true from rfl, if_true]

end Companions.PoolLock.Verify
