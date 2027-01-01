/-
  Companions.PushFeedVerify: kernel-checked links from the compiled PushFeed program (Companions.PushFeed, the code lowered
  to the certified ELF) to the Nat model (Companions.PushFeedModel), and handler-level gate facts.
  Not part of the ELF. Obligations L1-L5, H1-H6 of the pushfeed-build verify brief (22 Dec 2026); see proofs/pushfeed/REPORT.md.
-/
import Companions.PushFeed
import Companions.PushFeedModel
import LeanSVM.Verify
import LeanSVM.Verify.PeelFrameAuto

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Companions.PushFeed.Verify

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SvmPeel
open Companions.PushFeed

/-! ## Constants as Nat -/

theorem maxPrice_toNat : Percolator.MAX_PRICE.toNat = 1000000000000 := by decide
theorem bpsDen_toNat : Percolator.BPS_DEN.toNat = 10000 := by decide

/-! ## L1 `countsU_eq` -/

theorem ts_ok_eq (nowTs pubTime ageS : UInt64) :
    (nowTs <= pubTime || nowTs - pubTime <= ageS) = decide (nowTs.toNat ≤ pubTime.toNat + ageS.toNat) := by
  by_cases h : nowTs ≤ pubTime
  · have h' := UInt64.le_iff_toNat_le.mp h
    simp only [h, decide_true, Bool.true_or]
    exact (decide_eq_true (by omega)).symm
  · have h' : pubTime.toNat < nowTs.toNat := Nat.lt_of_not_le (fun x => h (UInt64.le_iff_toNat_le.mpr x))
    have hs : (nowTs - pubTime).toNat = nowTs.toNat - pubTime.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt h'))
    simp only [h, decide_false, Bool.false_or, UInt64.le_iff_toNat_le, hs]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

theorem slot_ok_eq (postSlot nowSlot maxAgeSlots : UInt64) :
    (postSlot <= nowSlot && nowSlot - postSlot <= maxAgeSlots) =
      (decide (postSlot.toNat ≤ nowSlot.toNat) && decide (nowSlot.toNat - postSlot.toNat ≤ maxAgeSlots.toNat)) := by
  by_cases h : postSlot ≤ nowSlot
  · have h' := UInt64.le_iff_toNat_le.mp h
    have hs : (nowSlot - postSlot).toNat = nowSlot.toNat - postSlot.toNat := UInt64.toNat_sub_of_le _ _ h
    simp only [h, h', decide_true, Bool.true_and, UInt64.le_iff_toNat_le, hs]
  · have h' : ¬ postSlot.toNat ≤ nowSlot.toNat := fun x => h (UInt64.le_iff_toNat_le.mpr x)
    simp only [h, h', decide_false, Bool.false_and]

/-- The conf cap check, `conf ≤ ⌊price · cap / 1e4⌋` in UInt64, is `conf · 1e4 ≤ cap · price` in Nat when nothing overflows. -/
theorem conf_ok_iff (price conf cap : UInt64) (hp : price.toNat ≤ 1000000000000) (hc : cap.toNat ≤ 10000) :
    conf ≤ price * cap / Percolator.BPS_DEN ↔ conf.toNat * 10000 ≤ cap.toNat * price.toNat := by
  have hm : price.toNat * cap.toNat < 2 ^ 64 := by
    calc price.toNat * cap.toNat ≤ 1000000000000 * 10000 := Nat.mul_le_mul hp hc
      _ < 2 ^ 64 := by decide
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt hm, bpsDen_toNat,
    Nat.le_div_iff_mul_le (by decide), Nat.mul_comm cap.toNat]

/-- **L1 (`countsU_eq`)**: the program's `countsU` on UInt64 fields is the model's `counts` on their `toNat`
    (live byte `= 1` ↔ `live`; key / post generations as Nat), for any `k`, `bandBps` and ghost `honest`, when `confCap ≤ 1e4`. -/
theorem countsU_eq (live : UInt8) (activeFrom keyGen price conf pubTime postSlot postGen nowSlot nowTs maxAgeSlots maxAgeSecs
    confCap : UInt64) (k bandBps : Nat) (honest : Bool) (hcap : confCap.toNat ≤ 10000) :
    countsU live activeFrom keyGen price conf pubTime postSlot postGen nowSlot nowTs maxAgeSlots maxAgeSecs confCap =
    PushFeedModel.counts
      { k := k, bandBps := bandBps, confCapBps := confCap.toNat, maxAgeSlots := maxAgeSlots.toNat, maxAgeSecs := maxAgeSecs.toNat }
      { slot := nowSlot.toNat, ts := nowTs.toNat }
      { live := live == 1, activeFrom := activeFrom.toNat, gen := keyGen.toNat }
      { price := price.toNat, conf := conf.toNat, pubTime := pubTime.toNat, postSlot := postSlot.toNat, gen := postGen.toNat,
        honest := honest } := by
  unfold countsU PushFeedModel.counts
  simp only [Bool.and_assoc]
  rw [← Bool.and_assoc (postSlot <= nowSlot), slot_ok_eq, ts_ok_eq]
  have e1 : decide (activeFrom ≤ nowSlot) = decide (activeFrom.toNat ≤ nowSlot.toNat) :=
    decide_eq_decide.mpr UInt64.le_iff_toNat_le
  have e2 : (postGen == keyGen) = decide (postGen.toNat = keyGen.toNat) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => h ▸ rfl, fun h => UInt64.toNat_inj.mp h⟩
  have e3 : decide (price > 0) = decide (0 < price.toNat) :=
    decide_eq_decide.mpr (by rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; rfl)
  have e4 : decide (price ≤ Percolator.MAX_PRICE) = decide (price.toNat ≤ PushFeedModel.MAX_PRICE) :=
    decide_eq_decide.mpr (by rw [UInt64.le_iff_toNat_le, maxPrice_toNat]; rfl)
  rw [e1, e2, e3, e4]
  by_cases hp : price.toNat ≤ 1000000000000
  · have e5 : decide (conf ≤ price * confCap / Percolator.BPS_DEN) =
        decide (conf.toNat * PushFeedModel.BPS ≤ confCap.toNat * price.toNat) :=
      decide_eq_decide.mpr (conf_ok_iff price conf confCap hp hcap)
    rw [e5]
    simp only [Bool.and_assoc]
  · have hf : decide (price.toNat ≤ PushFeedModel.MAX_PRICE) = false := decide_eq_false hp
    simp only [hf, Bool.false_and, Bool.and_false]

/-! ## L2 `withinU_eq` -/

/-- **L2 (`withinU_eq`)**: `withinU band m x` is the model's `within` on `toNat` when `m, x ≤ MAX_PRICE` and `band ≤ 1e4`. -/
theorem withinU_eq (band m x : UInt64) (hm : m.toNat ≤ 1000000000000) (hx : x.toNat ≤ 1000000000000)
    (hb : band.toNat ≤ 10000) :
    withinU band m x = PushFeedModel.within band.toNat m.toNat x.toNat := by
  unfold withinU PushFeedModel.within PushFeedModel.distN
  have hbm : band.toNat * m.toNat < 2 ^ 64 := by
    calc band.toNat * m.toNat ≤ 10000 * 1000000000000 := Nat.mul_le_mul hb hm
      _ < 2 ^ 64 := by decide
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_mul, bpsDen_toNat, Nat.mod_eq_of_lt hbm]
  by_cases h : x ≤ m
  · have h' := UInt64.le_iff_toNat_le.mp h
    have hs : (m - x).toNat = m.toNat - x.toNat := UInt64.toNat_sub_of_le _ _ h
    have hd : (m.toNat - x.toNat) * 10000 < 2 ^ 64 := by
      calc (m.toNat - x.toNat) * 10000 ≤ 1000000000000 * 10000 := Nat.mul_le_mul_right _ (by omega)
        _ < 2 ^ 64 := by decide
    simp only [h, h', ite_true, hs, Nat.mod_eq_of_lt hd]; rfl
  · have h' : m.toNat < x.toNat := Nat.lt_of_not_le (fun y => h (UInt64.le_iff_toNat_le.mpr y))
    have hs : (x - m).toNat = x.toNat - m.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt h'))
    have hd : (x.toNat - m.toNat) * 10000 < 2 ^ 64 := by
      calc (x.toNat - m.toNat) * 10000 ≤ 1000000000000 * 10000 := Nat.mul_le_mul_right _ (by omega)
        _ < 2 ^ 64 := by decide
    have hn : ¬ x.toNat ≤ m.toNat := by omega
    simp only [h, hn, ite_false, Bool.false_eq_true, hs, Nat.mod_eq_of_lt hd]; rfl

/-! ## L3 `skipCode` facts -/

/-- **L3 (`skipCode_zero`)**: an accepted entry (`skipCode … = 0`) has `0 < price ≤ MAX_PRICE`, `conf · 1e4 ≤ cap · price`,
    `pubTime ≤ ts + fut` and `ts ≤ pubTime + ageS` in Nat; same-generation entries are not older than the stored post and
    land in a later slot, and the policy tag matches. No bound on `cap`, `ts` or `fut` is needed (wrapped UInt64 values only
    make the program's checks stricter). -/
theorem skipCode_zero (price conf pubTime nowSlot nowTs cap fut ageS : UInt64) (sameGen : Bool) (oldPub oldSlot : UInt64)
    (tag ptag : UInt32) (h : skipCode price conf pubTime nowSlot nowTs cap fut ageS sameGen oldPub oldSlot tag ptag = 0) :
    0 < price.toNat ∧ price.toNat ≤ PushFeedModel.MAX_PRICE ∧ conf.toNat * 10000 ≤ cap.toNat * price.toNat ∧
    pubTime.toNat ≤ nowTs.toNat + fut.toNat ∧ nowTs.toNat ≤ pubTime.toNat + ageS.toNat ∧
    (sameGen = true → oldPub.toNat ≤ pubTime.toNat ∧ oldSlot.toNat < nowSlot.toNat) ∧ tag = ptag := by
  unfold skipCode at h
  have hne : ∀ c : UInt64, c ≠ 0 → (c = 0) → False := fun c hc h0 => hc h0
  split at h
  · exact absurd h (by decide)
  rename_i h1
  split at h
  · exact absurd h (by decide)
  rename_i h2
  split at h
  · exact absurd h (by decide)
  rename_i h3
  split at h
  · exact absurd h (by decide)
  rename_i h4
  split at h
  · exact absurd h (by decide)
  rename_i h5
  split at h
  · exact absurd h (by decide)
  rename_i h6
  split at h
  · exact absurd h (by decide)
  rename_i h7
  clear hne
  have h4' : (nowTs <= pubTime || nowTs - pubTime <= ageS) = true := by
    cases hh : (nowTs <= pubTime || nowTs - pubTime <= ageS)
    · rw [hh] at h4; exact absurd rfl h4
    · rfl
  rw [ts_ok_eq] at h4'
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, gt_iff_lt, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, decide_eq_true_eq] at h1 h2 h3 h4' h5 h6 h7
  obtain ⟨hp0, hpm⟩ := h1
  rw [maxPrice_toNat] at hpm
  have hp0' : 0 < price.toNat := by simpa using hp0
  refine ⟨hp0', hpm, ?_, ?_, ?_, ?_, ?_⟩
  · -- conf ≤ ⌊(price · cap mod 2^64) / 1e4⌋ ≤ price · cap / 1e4
    rw [UInt64.toNat_div, UInt64.toNat_mul, bpsDen_toNat] at h2
    have hle : price.toNat * cap.toNat % 2 ^ 64 ≤ price.toNat * cap.toNat := Nat.mod_le _ _
    have := (Nat.le_div_iff_mul_le (by decide : 0 < 10000)).mp h2
    rw [Nat.mul_comm cap.toNat]; omega
  · rw [UInt64.toNat_add] at h3
    have := Nat.mod_le (nowTs.toNat + fut.toNat) (2 ^ 64)
    omega
  · exact h4'
  · intro hs
    subst hs
    simp only [Bool.true_and, decide_eq_true_eq, Nat.not_lt, UInt64.le_iff_toNat_le] at h5 h6
    exact ⟨by simpa using h5, by simpa using h6⟩
  · simpa using h7

/-! ## Handler-level infrastructure -/

open LeanSVM.Verify.DoStep LeanSVM.Verify.PeelFrameAuto

local macro "pure_auto" : tactic => `(tactic| repeat (first
  | exact PureM.pure _ | exact PureM.require _ _ | exact PureM.rawLoadU8 _ | exact PureM.rawLoadU64 _
  | exact PureM.loadU32 _ _ | exact PureM.loadU64 _ _ | exact PureM.loadU8 _ _ | exact PureM.pubkeyEq _ _
  | exact PureM.dataLen _ | exact PureM.isWritable _ | exact PureM.isSigner _ | exact PureM.numAccounts _
  | exact PureM.skipAccounts _ _ | exact PureM.nextCursor _ | exact PureM.isExecutable _
  | exact PureM.requireNonDup _ _ | exact PureM.requireKeyEq _ _ _ | refine PureM.bind ?_ fun _ => ?_))

instance (a : AccountView) : PureOp (Companions.PushFeed.requireNonDup a) :=
  ⟨by unfold Companions.PushFeed.requireNonDup; pure_auto⟩
instance (c : AccountView) (p : Ptr) : PureOp (checkSet c p) := ⟨by unfold checkSet; pure_auto⟩
instance (c : AccountView) (p : Ptr) : PureOp (checkRoot c p) := ⟨by unfold checkRoot; pure_auto⟩
instance (f c : AccountView) (p : Ptr) : PureOp (checkFeed f c p) := ⟨by unfold checkFeed; pure_auto⟩
instance (g : Ptr) (a : AccountView) : PureOp (requireAdmin g a) := by unfold requireAdmin; infer_instance
instance (g : Ptr) (a : AccountView) : PureOp (requireGuardian g a) := by unfold requireGuardian; infer_instance
instance (g : Ptr) (a : AccountView) : PureOp (requireAdminOrGuardian g a) := by
  unfold requireAdminOrGuardian; infer_instance
instance (p : Ptr) : PureOp (requireCanon p) := by unfold requireCanon; infer_instance
instance (g : Ptr) (e n : UInt64) : PureOp (requireApplicable g e n) := by unfold requireApplicable; infer_instance

/-- `checkSet` succeeds only on a set of this program (owner, 640 B, magic "PSET") and returns its data pointer, state unchanged. -/
theorem checkSet_ok {set : AccountView} {progId r : Ptr} {s t : SvmState} (h : checkSet set progId s = .ok r t) :
    r = AccountView.dataPtr set ∧ t = s ∧ readPubkey s (AccountView.ownerPtr set) = readPubkey s progId ∧
    s.readU64 (set + ABI.accDataLenOffset) = SetOff.size ∧ s.readU32 (AccountView.dataPtr set + SetOff.magic) = MAGIC_PSET := by
  unfold checkSet at h
  svm_peel_all h
  obtain ⟨h1, h2⟩ := (pure_ok_iff ..).mp h
  refine ⟨h1, h2, ?_, ?_, ?_⟩ <;> assumption

/-- `checkRoot` succeeds only on THE root (owner, 192 B, magic "PFRT") and returns its data pointer, state unchanged. -/
theorem checkRoot_ok {root : AccountView} {progId r : Ptr} {s t : SvmState} (h : checkRoot root progId s = .ok r t) :
    r = AccountView.dataPtr root ∧ t = s ∧ readPubkey s (AccountView.ownerPtr root) = readPubkey s progId ∧
    s.readU64 (root + ABI.accDataLenOffset) = RootOff.size ∧ s.readU32 (AccountView.dataPtr root + RootOff.magic) = MAGIC_PFRT := by
  unfold checkRoot at h
  svm_peel_all h
  obtain ⟨h1, h2⟩ := (pure_ok_iff ..).mp h
  refine ⟨h1, h2, ?_, ?_, ?_⟩ <;> assumption

/-- The clock syscall wrapper: returns `(s.slot, s.unixTimestamp)`; it writes only the 40 bytes below `s.stackSp`
    (so memory at or above `s.stackSp`, where the input region lies, is unchanged) and leaves the slot as is. -/
theorem getClock_ok {r : UInt64 × UInt64} {s sc : SvmState} (h : Companions.PushFeed.getClock s = .ok r sc) :
    r = (s.slot, s.unixTimestamp) ∧ sc.slot = s.slot ∧ sc.unixTimestamp = s.unixTimestamp ∧ 40 ≤ s.stackSp.toNat ∧
    ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sc.mem x = s.mem x := by
  unfold Companions.PushFeed.getClock Companions.OldOracle.getClockSlotAndTs at h
  obtain ⟨buf, s1, alloc, h⟩ := SymExec.step_bind h
  obtain ⟨hbuf, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  obtain ⟨rc, s2, run, fields, frame, _, h⟩ := SymExec.step_sysGetClock h
  obtain ⟨ok, h⟩ := SvmPeel.bind_require_ok h
  rcases fields with ⟨_, hrc, _⟩ | ⟨_, hlt, _, _, sl, _, _, _, time⟩
  · subst hrc; exact absurd ok (by decide)
  svm_peel_all h
  obtain ⟨hr, hs⟩ := (pure_ok_iff ..).mp h
  have h40 : ((40 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  rw [h40] at hbuf
  have hacc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h40n : (40 : UInt64).toNat = 40 := rfl
  have hsp : 40 ≤ s.stackSp.toNat := by
    apply Classical.byContradiction; intro hn
    have hlt2 : s.stackSp < 40 := UInt64.lt_iff_toNat_lt.mpr (by rw [h40n]; omega)
    have : buf.toNat = 2 ^ 64 - (40 - s.stackSp.toNat) := by
      rw [hbuf, UInt64.toNat_sub, h40n]; have := s.stackSp.toNat_lt; omega
    omega
  have hbn : buf.toNat = s.stackSp.toNat - 40 := by
    rw [hbuf, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h40n]; exact hsp)), h40n]
  have hsl := frame.slotEq
  have hts : s2.unixTimestamp = s.unixTimestamp := by
    unfold sysGetClock at run
    split at run
    · cases run; rfl
    · split at run
      · cases run
      · cases run; rfl
  subst hs
  refine ⟨?_, hsl, hts, hsp, ?_⟩
  · rw [hr]; simp only [UInt64.add_zero] at sl ⊢; exact Prod.ext sl time
  · intro x hx
    apply frame.mem x
    intro hc
    rcases hc with hc | hc
    · simp only at hc; omega
    · unfold SymExec.WSpan at hc; have := x.toNat_lt; omega


/-! ## Memory toolkit (wrap-aware write footprints `SymExec.WSpan`) -/

open LeanSVM.Verify.SymExec (WSpan)

/-- `s'` agrees with `s` on every byte outside `W`. -/
def Frame (s s' : SvmState) (W : Ptr → Prop) : Prop := ∀ x, ¬ W x → s'.mem x = s.mem x

theorem Frame.refl (s : SvmState) (W : Ptr → Prop) : Frame s s W := fun _ _ => rfl

theorem Frame.trans {s1 s2 s3 : SvmState} {W V : Ptr → Prop} (h1 : Frame s1 s2 W) (h2 : Frame s2 s3 V) :
    Frame s1 s3 (fun x => W x ∨ V x) := fun x hx =>
  (h2 x (fun hv => hx (Or.inr hv))).trans (h1 x (fun hw => hx (Or.inl hw)))

theorem Frame.mono {s s' : SvmState} {W V : Ptr → Prop} (h : Frame s s' W) (hWV : ∀ x, W x → V x) : Frame s s' V :=
  fun x hx => h x (fun hw => hx (hWV x hw))

theorem Frame.of_eq {s s' : SvmState} (h : s'.mem = s.mem) (W : Ptr → Prop) : Frame s s' W := fun x _ => by rw [h]

theorem frame_writeU8 (s : SvmState) (a : Ptr) (v : UInt8) : Frame s (s.writeU8 a v) (WSpan a 1) :=
  fun _ hx => SymExec.mem_writeU8_of_not_wspan s v hx
theorem frame_writeU32 (s : SvmState) (a : Ptr) (v : UInt32) : Frame s (s.writeU32 a v) (WSpan a 4) :=
  fun _ hx => SymExec.mem_writeU32_of_not_wspan s v hx
theorem frame_writeU64 (s : SvmState) (a : Ptr) (v : UInt64) : Frame s (s.writeU64 a v) (WSpan a 8) :=
  fun _ hx => SymExec.mem_writeU64_of_not_wspan s v hx

theorem frame_pubkeyCopy {dst src : Ptr} {u : Unit} {s s' : SvmState} (h : pubkeyCopy dst src s = .ok u s') :
    Frame s s' (WSpan dst 32) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  cases u
  unfold pubkeyCopy rawLoadU64 rawStoreU64 at h
  simp only [Bind.bind, SolanaM.bind] at h
  cases h
  exact ⟨fun _ hx => SymExec.mem_write4x64_of_not_wspan s _ _ _ _ hx, rfl, rfl⟩

theorem frame_zeroWords {base off nWords : UInt64} {s s' : SvmState} (h : CPI.zeroWords base off nWords s = .ok () s') :
    Frame s s' (WSpan (base + off) (nWords.toNat * 8)) ∧ s'.stackSp = s.stackSp :=
  ⟨(SymExec.SymFrame.memEq_of_zeroWords h).1, PeelFrameAuto.zeroWords_stackSp h⟩

theorem log64_ok {a b c d e : UInt64} {u : Unit} {s s' : SvmState} (h : log64 a b c d e s = .ok u s') :
    s'.mem = s.mem ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  unfold log64 sysLog64 at h
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- An address `base + B + c` is outside the `n` bytes written at `base + A` when the offsets are disjoint (no wrap of
    the offsets themselves; `base` arbitrary). -/
theorem not_wspan_off {base A B c : UInt64} {n : Nat} (hA : A.toNat + n ≤ 2 ^ 64) (hBc : B.toNat + c.toNat < 2 ^ 64)
    (hd : A.toNat + n ≤ B.toNat + c.toNat ∨ B.toNat + c.toNat < A.toNat) : ¬ WSpan (base + A) n (base + B + c) := by
  unfold WSpan
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add]
  have := base.toNat_lt; have := A.toNat_lt; have := B.toNat_lt; have := c.toNat_lt
  omega

theorem readU8_congr {s1 s2 : SvmState} {p : UInt64} (h : ∀ c : UInt64, c.toNat < 1 → s1.mem (p + c) = s2.mem (p + c)) :
    s1.readU8 p = s2.readU8 p := by
  have h0 := h 0 (by decide); rw [UInt64.add_zero] at h0
  exact h0

theorem readU32_congr {s1 s2 : SvmState} {p : UInt64} (h : ∀ c : UInt64, c.toNat < 4 → s1.mem (p + c) = s2.mem (p + c)) :
    s1.readU32 p = s2.readU32 p := by
  have h0 := h 0 (by decide); rw [UInt64.add_zero] at h0
  unfold SvmState.readU32
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem readU64_congr {s1 s2 : SvmState} {p : UInt64} (h : ∀ c : UInt64, c.toNat < 8 → s1.mem (p + c) = s2.mem (p + c)) :
    s1.readU64 p = s2.readU64 p := by
  have h0 := h 0 (by decide); rw [UInt64.add_zero] at h0
  have e : ∀ k : UInt64, p + 4 + k = p + (4 + k) := fun k => u64_add_assoc _ _ _
  unfold SvmState.readU64 SvmState.readU32
  rw [e 1, e 2, e 3, h0, h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h (4 + 1) (by decide),
    h (4 + 2) (by decide), h (4 + 3) (by decide)]

/-- A read at `base + B` (width `w`) after a write footprint `WSpan (base + A) n`, with disjoint offsets, is unchanged. -/
theorem readU64_frame_off {s s' : SvmState} {base A B : UInt64} {n : Nat} (hf : Frame s s' (WSpan (base + A) n))
    (hA : A.toNat + n ≤ 2 ^ 64) (hB : B.toNat + 8 ≤ 2 ^ 64) (hd : A.toNat + n ≤ B.toNat ∨ B.toNat + 8 ≤ A.toNat) :
    s'.readU64 (base + B) = s.readU64 (base + B) :=
  readU64_congr fun c hc => hf _ (not_wspan_off hA (by omega) (by omega))

theorem readU8_frame_off {s s' : SvmState} {base A B : UInt64} {n : Nat} (hf : Frame s s' (WSpan (base + A) n))
    (hA : A.toNat + n ≤ 2 ^ 64) (hB : B.toNat + 1 ≤ 2 ^ 64) (hd : A.toNat + n ≤ B.toNat ∨ B.toNat + 1 ≤ A.toNat) :
    s'.readU8 (base + B) = s.readU8 (base + B) :=
  readU8_congr fun c hc => hf _ (not_wspan_off hA (by omega) (by omega))

theorem readU32_frame_off {s s' : SvmState} {base A B : UInt64} {n : Nat} (hf : Frame s s' (WSpan (base + A) n))
    (hA : A.toNat + n ≤ 2 ^ 64) (hB : B.toNat + 4 ≤ 2 ^ 64) (hd : A.toNat + n ≤ B.toNat ∨ B.toNat + 4 ≤ A.toNat) :
    s'.readU32 (base + B) = s.readU32 (base + B) :=
  readU32_congr fun c hc => hf _ (not_wspan_off hA (by omega) (by omega))

/-- A footprint at `base + A'` of `n'` bytes lies inside the footprint at `base + A` of `n` bytes when `[A', A'+n') ⊆ [A, A+n)`. -/
theorem wspan_sub {base A A' x : UInt64} {n n' : Nat} (hA : A.toNat + n ≤ 2 ^ 64) (hsub : A.toNat ≤ A'.toNat)
    (hsub2 : A'.toNat + n' ≤ A.toNat + n) (h : WSpan (base + A') n' x) : WSpan (base + A) n x := by
  unfold WSpan at *
  rw [UInt64.toNat_add] at *
  have := base.toNat_lt; have := A.toNat_lt; have := A'.toNat_lt; have := x.toNat_lt
  omega

theorem wspan_sub0 {base A' x : UInt64} {n n' : Nat} (hn : n ≤ 2 ^ 64)
    (hsub2 : A'.toNat + n' ≤ n) (h : WSpan (base + A') n' x) : WSpan base n x := by
  have := wspan_sub (A := 0) (base := base) (by simpa using hn) (Nat.zero_le _) (by simpa using hsub2) h
  simpa using this

/-- A `readU64` at or above `s.stackSp` (no wrap) is the same in any state that agrees with `s` there. -/
theorem readU64_above {s sc : SvmState} {a : UInt64} (hmem : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sc.mem x = s.mem x)
    (ha : s.stackSp.toNat ≤ a.toNat) (hnw : a.toNat + 8 ≤ 2 ^ 64) : sc.readU64 a = s.readU64 a :=
  readU64_eq_of_memEqRange hnw (fun x hx => hmem x (by unfold inSpan at hx; omega))

/-! ## H1 (PF9) `post_requires_key` -/

/-- **H1 (PF9, `post_requires_key`)**: a successful `Post` run from `s` parsed the input as `r = (n, pusher, ix, progId)`;
    account 1 is `set` and passes `checkSet` (owned by this program, 640 B, magic "PSET"); and IN `s`: the key index
    `ki = ix[1]` is `< 8`, the pusher signed, the pusher's key equals set key `ki`, that key is live (byte = 1); the clock
    returned `(s.slot, s.unixTimestamp)` in a state `sc` that agrees with `s` at and above `s.stackSp`, and in `sc`
    `activeFrom(ki) ≤ s.slot`. (`post_requires_key_active` restates the last fact in `s` for set data above the stack.) -/
theorem post_requires_key {input : Ptr} {s t : SvmState} (h : handlePost input s = .ok () t) :
    ∃ (r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (set : AccountView) (sc : SvmState),
      parseIxOnly input s = .ok r s ∧ AccountView.nextCursor r.2.1 s = .ok set s ∧
      checkSet set r.2.2.2 s = .ok (AccountView.dataPtr set) s ∧
      (s.readU8 (r.2.2.1.ptr + PostIx.keyIdx)).toUInt64 < KEYS_MAX ∧
      s.readU8 (r.2.1 + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.keyPtr r.2.1) =
        readPubkey s (keyEnt (AccountView.dataPtr set) (s.readU8 (r.2.2.1.ptr + PostIx.keyIdx)).toUInt64 + KeyOff.key) ∧
      s.readU8 (keyEnt (AccountView.dataPtr set) (s.readU8 (r.2.2.1.ptr + PostIx.keyIdx)).toUInt64 + KeyOff.live) = 1 ∧
      Companions.PushFeed.getClock s = .ok (s.slot, s.unixTimestamp) sc ∧
      sc.readU64 (keyEnt (AccountView.dataPtr set) (s.readU8 (r.2.2.1.ptr + PostIx.keyIdx)).toUInt64 + KeyOff.activeFrom)
        ≤ s.slot ∧
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sc.mem x = s.mem x) := by
  unfold handlePost at h
  svm_peel_ext_all h
  rename_i r g1 g2 g3 g4 set hset d1 d2 sd hcs hki hsig hlive
  obtain ⟨clk, sc, hclk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, hsl, _, hsp, hmem⟩ := getClock_ok hclk
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨hact, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨rfl, -, -, -, -⟩ := checkSet_ok hcs
  simp only [decide_eq_true_eq] at hact
  exact ⟨r, set, sc, hp, hset, hcs, hki, hsig, hg, hlive, hclk, hact, hmem⟩

/-- H1, the `activeFrom` fact read in `s`: when the key entry's `activeFrom` word lies at or above `s.stackSp` (account data is
    in the input region, above the stack) and does not wrap. -/
theorem post_requires_key_active {s sc : SvmState} {a : UInt64}
    (hmem : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sc.mem x = s.mem x) (hle : sc.readU64 a ≤ s.slot)
    (ha : s.stackSp.toNat ≤ a.toNat) (hnw : a.toNat + 8 ≤ 2 ^ 64) : s.readU64 a ≤ s.slot := by
  rw [← readU64_above hmem ha hnw]; exact hle

/-- `checkFeed` succeeds only on a live feed of this program (owner, 576 B, magic "PFR2", magic2 "PFDA") bound to `set`, and
    returns its data pointer, state unchanged. -/
theorem checkFeed_ok {feed set : AccountView} {progId r : Ptr} {s t : SvmState} (h : checkFeed feed set progId s = .ok r t) :
    r = AccountView.dataPtr feed ∧ t = s ∧ readPubkey s (AccountView.ownerPtr feed) = readPubkey s progId ∧
    s.readU64 (feed + ABI.accDataLenOffset) = FeedOff.size ∧
    s.readU32 (AccountView.dataPtr feed + Percolator.OracleAdapter.FeedOff.magic) = MAGIC_PFR2 ∧
    s.readU32 (AccountView.dataPtr feed + FeedOff.magic2) = MAGIC_PFDA ∧
    readPubkey s (AccountView.dataPtr feed + FeedOff.set) = readPubkey s (AccountView.keyPtr set) := by
  unfold checkFeed at h
  svm_peel_ext_all h
  obtain ⟨h1, h2⟩ := (pure_ok_iff ..).mp h
  refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem requireApplicable_ok {g : Ptr} {eff now : UInt64} {u : Unit} {s t : SvmState}
    (h : requireApplicable g eff now s = .ok u t) :
    eff ≤ now ∧ now - eff < s.readU64 (g + RootOff.addDelaySlots) * TTL_MULT ∧ t = s := by
  unfold requireApplicable at h
  svm_peel_all h
  obtain ⟨h1, h2⟩ := (require_ok_iff ..).mp h
  simp only [decide_eq_true_eq] at h1
  exact ⟨by assumption, h1, h2⟩

/-! ## H4 (PF10) delayed changes -/

/-- **H4b (PF10, `apply_needs_delay`)**: a successful `Apply` run from `s` read the clock (`s.slot`, in a state `sc` that agrees
    with `s` at and above `s.stackSp`), found THE root (`checkRoot`) and, for a set change (`ix[1] = 0`: account 0 is a set, the
    root is account 1) or a feed change (account 0 is a feed bound to set account 1, the root is account 2), a pending change
    (`pKind ≠ 0`) whose stored `effectiveSlot` word `pEff` satisfies `pEff ≤ s.slot` and
    `s.slot - pEff < addDelaySlots · 7` (UInt64; `addDelaySlots` = the root word, read in `sc`). -/
theorem apply_needs_delay {input : Ptr} {s t : SvmState} (h : handleApply input s = .ok () t) :
    ∃ (r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (sc : SvmState) (root : AccountView) (pend : Ptr),
      parseIxOnly input s = .ok r s ∧ Companions.PushFeed.getClock s = .ok (s.slot, s.unixTimestamp) sc ∧
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sc.mem x = s.mem x) ∧
      checkRoot root r.2.2.2 sc = .ok (AccountView.dataPtr root) sc ∧
      ((s.readU8 (r.2.2.1.ptr + 1) = 0 ∧ AccountView.nextCursor r.2.1 sc = .ok root sc ∧
          checkSet r.2.1 r.2.2.2 sc = .ok (AccountView.dataPtr r.2.1) sc ∧
          pend = AccountView.dataPtr r.2.1 + SetOff.pEffective ∧ sc.readU8 (AccountView.dataPtr r.2.1 + SetOff.pKind) ≠ 0) ∨
       (s.readU8 (r.2.2.1.ptr + 1) ≠ 0 ∧ ∃ set : AccountView, AccountView.nextCursor r.2.1 sc = .ok set sc ∧
          AccountView.nextCursor set sc = .ok root sc ∧
          checkFeed r.2.1 set r.2.2.2 sc = .ok (AccountView.dataPtr r.2.1) sc ∧
          pend = AccountView.dataPtr r.2.1 + FeedOff.pEffective ∧ sc.readU8 (AccountView.dataPtr r.2.1 + FeedOff.pKind) ≠ 0)) ∧
      sc.readU64 pend ≤ s.slot ∧
      s.slot - sc.readU64 pend < sc.readU64 (AccountView.dataPtr root + RootOff.addDelaySlots) * TTL_MULT := by
  unfold handleApply at h
  svm_peel_ext_all h
  obtain ⟨clk, sc, hclk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, hsl, _, hsp, hmem⟩ := getClock_ok hclk
  split at h
  · rename_i hsc
    svm_peel_ext_all h
    obtain ⟨rfl, -, -⟩ := checkRoot_ok ‹checkRoot _ _ _ = _›
    obtain ⟨rfl, -, -⟩ := checkSet_ok ‹checkSet _ _ _ = _›
    obtain ⟨h1, h2, -⟩ := requireApplicable_ok ‹requireApplicable _ _ _ _ = _›
    exact ⟨_, sc, _, _, hp, hclk, hmem, ‹checkRoot _ _ _ = _›,
      Or.inl ⟨by simpa using hsc, ‹AccountView.nextCursor _ _ = _›, ‹checkSet _ _ _ = _›, rfl, hg⟩, h1, h2⟩
  · rename_i hsc
    obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
    obtain ⟨set, hset, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨root, hroot, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨recip, hrecip, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨g, hcr, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨b, hb, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨hw, h⟩ := SvmPeel.bind_require_ok h
    obtain ⟨fd, hcf, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨kind, hk, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨hkn, h⟩ := SvmPeel.bind_require_ok h
    obtain ⟨eff, he, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨u, happ, h⟩ := SvmPeel.bind_pureM_ok h
    clear h
    obtain ⟨rfl, -⟩ := (loadU8_ok_iff ..).mp hk
    obtain ⟨rfl, -⟩ := (loadU64_ok_iff ..).mp he
    obtain ⟨rfl, -, -⟩ := checkRoot_ok hcr
    obtain ⟨rfl, -, -⟩ := checkFeed_ok hcf
    obtain ⟨h1, h2, -⟩ := requireApplicable_ok happ
    exact ⟨_, sc, root, _, hp, hclk, hmem, hcr,
      Or.inr ⟨by simpa using hsc, set, hset, hroot, hcf, rfl, by simpa using hkn⟩, h1, h2⟩

/-! ## Frames of the program's helpers -/

theorem frame_storeU64_sub {s : SvmState} {dst off v : UInt64} {n : Nat} (hn : n ≤ 2 ^ 64) (ho : off.toNat + 8 ≤ n) :
    Frame s (s.writeU64 (dst + off) v) (WSpan dst n) :=
  (frame_writeU64 s _ v).mono fun _ hx => wspan_sub0 hn ho hx

/-- `copyParams dst src` writes only the 48 bytes at `dst`. -/
theorem frame_copyParams {dst src : Ptr} {u : Unit} {s s' : SvmState} (h : copyParams dst src s = .ok u s') :
    Frame s s' (WSpan dst 48) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  cases u
  unfold copyParams at h
  replace h := SvmPeel.bind_loadU64_ok h; replace h := SvmPeel.bind_storeU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h; replace h := SvmPeel.bind_storeU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h; replace h := SvmPeel.bind_storeU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h; replace h := SvmPeel.bind_storeU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h; replace h := SvmPeel.bind_storeU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨-, rfl⟩ := (storeU64_ok_iff ..).mp h
  refine ⟨?_, rfl, rfl⟩
  have F := fun (st : SvmState) (o v : UInt64) (ho : o.toNat + 8 ≤ 48) =>
    frame_storeU64_sub (s := st) (dst := dst) (off := o) (v := v) (n := 48) (by decide) ho
  exact ((((((F _ _ _ (by decide)).trans (F _ _ _ (by decide))).trans (F _ _ _ (by decide))).trans
    (F _ _ _ (by decide))).trans (F _ _ _ (by decide))).trans (F _ _ _ (by decide))).mono
    (fun x hx => by rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx <;> exact hx)

theorem readU64_of_mem_eq {s t : SvmState} (hm : t.mem = s.mem) (p : UInt64) : t.readU64 p = s.readU64 p :=
  readU64_congr fun _ _ => by rw [hm]
theorem readU8_of_mem_eq {s t : SvmState} (hm : t.mem = s.mem) (p : UInt64) : t.readU8 p = s.readU8 p :=
  readU8_congr fun _ _ => by rw [hm]
theorem readU32_of_mem_eq {s t : SvmState} (hm : t.mem = s.mem) (p : UInt64) : t.readU32 p = s.readU32 p :=
  readU32_congr fun _ _ => by rw [hm]

/-- `liveKeyDupLoop` only reads. -/
theorem liveKeyDupLoop_pure (sd kp : Ptr) (skip i : UInt64) : PureM (liveKeyDupLoop sd kp skip i) := by
  rw [liveKeyDupLoop]
  split
  · exact PureM.pure _
  · rename_i hi
    have : PureOp (liveKeyDupLoop sd kp skip (i + 1)) := ⟨liveKeyDupLoop_pure sd kp skip (i + 1)⟩
    dsimp only
    exact (inferInstance : PureOp _).pureM
termination_by (KEYS_MAX - i).toNat
decreasing_by all_goals (apply loop_dec; assumption)

instance (sd kp : Ptr) (skip i : UInt64) : PureOp (liveKeyDupLoop sd kp skip i) := ⟨liveKeyDupLoop_pure sd kp skip i⟩
instance (p : Ptr) : PureOp (keyIsZero p) := by unfold keyIsZero; infer_instance

/-- Offset arithmetic on the program's layout constants. -/
macro "offs" : tactic => `(tactic| simp [SetOff.pPropose, SetOff.pEffective, SetOff.pKind, SetOff.pIdx, SetOff.pPayload,
  SetOff.nLive, SetOff.keys, SetOff.params, SetOff.prev, FeedOff.pPropose, FeedOff.pEffective, FeedOff.pKind, FeedOff.pPolicy, FeedOff.pCap,
  FeedOff.paused, FeedOff.lastAggSlot, FeedOff.aggCount, FeedOff.posts, RootOff.armed0, RootOff.armed1,
  RootOff.addDelaySlots, Percolator.OracleAdapter.FeedOff.price, Percolator.OracleAdapter.FeedOff.conf,
  Percolator.OracleAdapter.FeedOff.publishSlot, ParOff.k, ParOff.size, KeyOff.live, KeyOff.gen, KeyOff.key,
  KeyOff.activeFrom])

/-- The common tail of a set / feed `Propose`: `d` is the root's `addDelaySlots` word in the state `s4` before the tail; the run
    stores `pPropose = now`, `pEffective = now + d`, `pKind = kind` (offsets disjoint) and only logs after that. -/
theorem propose_tail {sd g : Ptr} {kind : UInt8} {now tag offP offE offK : UInt64} {s4 t : SvmState}
    (h : (do
      let d ← loadU64 g RootOff.addDelaySlots
      storeU64 sd offP now
      storeU64 sd offE (now + d)
      storeU8 sd offK kind
      log64 EVT_PROPOSE kind.toUInt64 now (now + d) tag : SolanaM Unit) s4 = .ok () t)
    (hP : offP.toNat + 8 ≤ 2 ^ 64) (hE : offE.toNat + 8 ≤ 2 ^ 64) (hK : offK.toNat + 1 ≤ 2 ^ 64)
    (hPE : offP.toNat + 8 ≤ offE.toNat ∨ offE.toNat + 8 ≤ offP.toNat)
    (hKE : offK.toNat + 1 ≤ offE.toNat ∨ offE.toNat + 8 ≤ offK.toNat)
    (hKP : offK.toNat + 1 ≤ offP.toNat ∨ offP.toNat + 8 ≤ offK.toNat) :
    t.readU64 (sd + offE) = now + s4.readU64 (g + RootOff.addDelaySlots) ∧ t.readU64 (sd + offP) = now ∧
    t.readU8 (sd + offK) = kind := by
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_storeU64_ok h
  replace h := SvmPeel.bind_storeU64_ok h
  replace h := SvmPeel.bind_storeU8_ok h
  obtain ⟨hm, -, -⟩ := log64_ok h
  refine ⟨?_, ?_, ?_⟩
  · rw [readU64_of_mem_eq hm, readU64_frame_off (frame_writeU8 _ _ _) (by omega) hE (by omega), SvmState.readU64_writeU64_same]
  · rw [readU64_of_mem_eq hm, readU64_frame_off (frame_writeU8 _ _ _) (by omega) hP (by omega),
      readU64_frame_off (frame_writeU64 _ _ _) hE hP (by omega), SvmState.readU64_writeU64_same]
  · rw [readU8_of_mem_eq hm]; exact readU8_writeU8_same _ _ _

/-- **H4a (PF10, `propose_sets_effective`)**: a successful `Propose` run from `s` (kind `κ = ix[1]`) read the clock (`s.slot`,
    in `sc`, which agrees with `s` at and above `s.stackSp`), found THE root (`checkRoot`), and leaves in the final state `t`:
    `pPropose = s.slot`, `pEffective = s.slot + d` (UInt64) and `pKind = κ` of the target's pending block, where `d` is the root's
    `addDelaySlots` word in the state `s4` just before these stores; `s4` differs from `sc` only inside the target's pending
    block (set: bytes `[104, 176)`; feed: `[440, 496)`), so `d` is the root word as read at the start whenever the root word
    lies outside that block. Set changes (κ = 1 AddKey, 2 SetParams): the target is a set (`checkSet`), the root is account 1.
    Feed changes (κ = 3 SetPolicy, 4 CloseFeed): the target is a feed bound to set account 1 (`checkFeed`), the root is account 2. -/
theorem propose_sets_effective {input : Ptr} {s t : SvmState} (h : handlePropose input s = .ok () t) :
    ∃ (r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (sc : SvmState) (root : AccountView) (s4 : SvmState),
      parseIxOnly input s = .ok r s ∧ Companions.PushFeed.getClock s = .ok (s.slot, s.unixTimestamp) sc ∧
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sc.mem x = s.mem x) ∧
      checkRoot root r.2.2.2 sc = .ok (AccountView.dataPtr root) sc ∧
      (((s.readU8 (r.2.2.1.ptr + 1) = Kind.addKey ∨ s.readU8 (r.2.2.1.ptr + 1) = Kind.setParams) ∧
          AccountView.nextCursor r.2.1 sc = .ok root sc ∧
          checkSet r.2.1 r.2.2.2 sc = .ok (AccountView.dataPtr r.2.1) sc ∧
          Frame sc s4 (WSpan (AccountView.dataPtr r.2.1 + SetOff.pKind) 72) ∧
          t.readU64 (AccountView.dataPtr r.2.1 + SetOff.pPropose) = s.slot ∧
          t.readU64 (AccountView.dataPtr r.2.1 + SetOff.pEffective) =
            s.slot + s4.readU64 (AccountView.dataPtr root + RootOff.addDelaySlots) ∧
          t.readU8 (AccountView.dataPtr r.2.1 + SetOff.pKind) = s.readU8 (r.2.2.1.ptr + 1)) ∨
       ((s.readU8 (r.2.2.1.ptr + 1) = Kind.setPolicy ∨ s.readU8 (r.2.2.1.ptr + 1) = Kind.closeFeed) ∧
          ∃ set : AccountView, AccountView.nextCursor r.2.1 sc = .ok set sc ∧ AccountView.nextCursor set sc = .ok root sc ∧
          checkFeed r.2.1 set r.2.2.2 sc = .ok (AccountView.dataPtr r.2.1) sc ∧
          Frame sc s4 (WSpan (AccountView.dataPtr r.2.1 + FeedOff.pKind) 64) ∧
          t.readU64 (AccountView.dataPtr r.2.1 + FeedOff.pPropose) = s.slot ∧
          t.readU64 (AccountView.dataPtr r.2.1 + FeedOff.pEffective) =
            s.slot + s4.readU64 (AccountView.dataPtr root + RootOff.addDelaySlots) ∧
          t.readU8 (AccountView.dataPtr r.2.1 + FeedOff.pKind) = s.readU8 (r.2.2.1.ptr + 1))) := by
  unfold handlePropose at h
  obtain ⟨r, hp, h⟩ := SvmPeel.bind_pureM_ok h
  rcases r with ⟨n, tgt, ix, progId⟩
  dsimp only at h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_loadU8_ok h
  obtain ⟨clk, sc, hclk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, hsl, _, hsp, hmem⟩ := getClock_ok hclk
  dsimp only at h
  have SUB : ∀ (sd : Ptr) (A' : UInt64) (n' : Nat) (A : UInt64) (n : Nat), A.toNat + n ≤ 2 ^ 64 → A.toNat ≤ A'.toNat →
      A'.toNat + n' ≤ A.toNat + n → ∀ x, WSpan (sd + A') n' x → WSpan (sd + A) n x :=
    fun sd A' n' A n h1 h2 h3 x hx => wspan_sub h1 h2 h3 hx
  split at h
  · -- AddKey
    rename_i hk
    obtain ⟨root, hroot, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨admin, hadm, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨g, hcr, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
    obtain ⟨sd, hcs, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
    obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
    obtain ⟨_, s1, hz, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, -, -⟩ := checkRoot_ok hcr
    obtain ⟨rfl, -, -⟩ := checkSet_ok hcs
    obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
    obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
    obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
    obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
    replace h := SvmPeel.bind_storeU8_ok h
    obtain ⟨_, s4, hpc, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨t1, t2, t3⟩ := propose_tail h (by offs) (by offs) (by offs) (by offs) (by offs) (by offs)
    have F1 := (frame_zeroWords hz).1
    have F3 := (frame_pubkeyCopy hpc).1
    refine ⟨_, sc, root, s4, hp, hclk, hmem, hcr, Or.inl ⟨Or.inl (by simpa using hk), hroot, hcs, ?_, t2, t1, t3⟩⟩
    exact ((F1.trans (frame_writeU8 _ _ _)).trans F3).mono fun x hx => by
      rcases hx with (hx | hx) | hx
      · exact wspan_sub (A := SetOff.pKind) (n := 72) (by offs) (by offs) (by offs) hx
      · exact wspan_sub (A := SetOff.pKind) (n := 72) (by offs) (by offs) (by offs) hx
      · exact wspan_sub (A := SetOff.pKind) (n := 72) (by offs) (by offs) (by offs) hx
  · rename_i hk1
    split at h
    · -- SetParams
      rename_i hk2
      rw [if_pos (by decide)] at h
      obtain ⟨root, hroot, h⟩ := SvmPeel.bind_pureM_ok h
      obtain ⟨admin, hadm, h⟩ := SvmPeel.bind_pureM_ok h
      obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
      obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
      obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
      obtain ⟨g, hcr, h⟩ := SvmPeel.bind_pureM_ok h
      obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
      obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
      obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
      obtain ⟨sd, hcs, h⟩ := SvmPeel.bind_pureM_ok h
      obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
      obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
      obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
      obtain ⟨_, s1, hz, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨rfl, -, -⟩ := checkRoot_ok hcr
      obtain ⟨rfl, -, -⟩ := checkSet_ok hcs
      obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
      obtain ⟨_, s4, hcp, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨t1, t2, t3⟩ := propose_tail h (by offs) (by offs) (by offs) (by offs) (by offs) (by offs)
      have F1 := (frame_zeroWords hz).1
      have F3 := (frame_copyParams hcp).1
      refine ⟨_, sc, root, s4, hp, hclk, hmem, hcr, Or.inl ⟨Or.inr (by simpa using hk2), hroot, hcs, ?_, t2, t1, t3⟩⟩
      exact (F1.trans F3).mono fun x hx => by
        rcases hx with hx | hx
        · exact wspan_sub (A := SetOff.pKind) (n := 72) (by offs) (by offs) (by offs) hx
        · exact wspan_sub (A := SetOff.pKind) (n := 72) (by offs) (by offs) (by offs) hx
    · rename_i hk2
      split at h
      · -- SetPolicy
        rename_i hk3
        rw [if_neg (by decide), if_pos (by decide)] at h
        obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
        obtain ⟨set, hset, h⟩ := SvmPeel.bind_pureM_ok h
        obtain ⟨root, hroot, h⟩ := SvmPeel.bind_pureM_ok h
        obtain ⟨admin, hadm, h⟩ := SvmPeel.bind_pureM_ok h
        obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
        obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
        obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
        obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
        obtain ⟨g, hcr, h⟩ := SvmPeel.bind_pureM_ok h
        obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
        obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
        obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
        obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
        obtain ⟨fd, hcf, h⟩ := SvmPeel.bind_pureM_ok h
        obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
        obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
        obtain ⟨_, s1, hz, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨rfl, -, -⟩ := checkRoot_ok hcr
        obtain ⟨rfl, -, -⟩ := checkFeed_ok hcf
        obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
        replace h := SvmPeel.bind_loadU64_ok h
        obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
        obtain ⟨_, s4, hpc, h⟩ := (bind_ok_iff ..).mp h
        replace h := SvmPeel.bind_storeU64_ok h
        obtain ⟨t1, t2, t3⟩ := propose_tail h (by offs) (by offs) (by offs) (by offs) (by offs) (by offs)
        have F1 := (frame_zeroWords hz).1
        have F3 := fun a v => (frame_pubkeyCopy hpc).1.trans (frame_writeU64 s4 a v)
        refine ⟨_, sc, root, _, hp, hclk, hmem, hcr, Or.inr ⟨Or.inl (by simpa using hk3), set, hset, hroot, hcf, ?_, t2, t1, t3⟩⟩
        exact (F1.trans (F3 _ _)).mono fun x hx => by
          rcases hx with hx | hx | hx
          · exact wspan_sub (A := FeedOff.pKind) (n := 64) (by offs) (by offs) (by offs) hx
          · exact wspan_sub (A := FeedOff.pKind) (n := 64) (by offs) (by offs) (by offs) hx
          · exact wspan_sub (A := FeedOff.pKind) (n := 64) (by offs) (by offs) (by offs) hx
      · rename_i hk3
        split at h
        · -- CloseFeed
          rename_i hk4
          rw [if_neg (by decide), if_pos (by decide)] at h
          obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
          obtain ⟨set, hset, h⟩ := SvmPeel.bind_pureM_ok h
          obtain ⟨root, hroot, h⟩ := SvmPeel.bind_pureM_ok h
          obtain ⟨admin, hadm, h⟩ := SvmPeel.bind_pureM_ok h
          obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
          obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
          obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
          obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
          obtain ⟨g, hcr, h⟩ := SvmPeel.bind_pureM_ok h
          obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
          obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
          obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
          obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
          obtain ⟨fd, hcf, h⟩ := SvmPeel.bind_pureM_ok h
          obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
          obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
          obtain ⟨_, s1, hz, h⟩ := (bind_ok_iff ..).mp h
          obtain ⟨rfl, -, -⟩ := checkRoot_ok hcr
          obtain ⟨rfl, -, -⟩ := checkFeed_ok hcf
          obtain ⟨t1, t2, t3⟩ := propose_tail h (by offs) (by offs) (by offs) (by offs) (by offs) (by offs)
          have F1 := (frame_zeroWords hz).1
          refine ⟨_, sc, root, s1, hp, hclk, hmem, hcr, Or.inr ⟨Or.inr (by simpa using hk4), set, hset, hroot, hcf, ?_, t2, t1, t3⟩⟩
          exact F1.mono fun x hx => wspan_sub (A := FeedOff.pKind) (n := 64) (by offs) (by offs) (by offs) hx
        · rw [if_neg (by decide), if_neg (by decide)] at h
          exact absurd h (by simp [SolanaM.fail])


/-! ## L4 loop links: scratch-array views and the pure aggregation loops -/

section Agg
open Companions.PushFeedModel (cntLe lowerMedian minOf midIdx kthNewest)

/-- Word `j` of the 8-slot scratch array at `arr`, read the way the loops read it (`arr + slotOff j`), as a Nat. -/
def wAt (s : SvmState) (arr : Ptr) (j : Nat) : Nat := (s.readU64 (arr + slotOff (UInt64.ofNat j))).toNat

/-- The first `n` words of the scratch array at `arr` (memory view used by L4/L5). -/
def listAt (s : SvmState) (arr : Ptr) (n : Nat) : List Nat := (List.range n).map (wAt s arr)

theorem listAt_length (s : SvmState) (arr : Ptr) (n : Nat) : (listAt s arr n).length = n := by simp [listAt]

theorem listAt_drop_cons {s : SvmState} {arr : Ptr} {n i : Nat} (h : i < n) :
    (listAt s arr n).drop i = wAt s arr i :: (listAt s arr n).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simp [listAt]; omega)]
  simp [listAt]

theorem listAt_drop_self (s : SvmState) (arr : Ptr) (n : Nat) : (listAt s arr n).drop n = [] := by
  simp [listAt]

theorem wAt_toNat (s : SvmState) (arr : Ptr) (i : UInt64) : wAt s arr i.toNat = (s.readU64 (arr + slotOff i)).toNat := by
  unfold wAt; rw [UInt64.ofNat_toNat]

/-- `slotOff j = (j &&& 7) * 8` is `j * 8` for `j < 8`. -/
theorem slotOff_toNat (j : UInt64) (h : j.toNat < 8) : (slotOff j).toNat = j.toNat * 8 := by
  have hj : j &&& 7 = j := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and]
    have : (7 : UInt64).toNat = 2 ^ 3 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]
  unfold slotOff; rw [hj, UInt64.toNat_mul]
  have : (8 : UInt64).toNat = 8 := rfl
  rw [this, Nat.mod_eq_of_lt (by omega)]

theorem toNat_succ_of_lt {i n : UInt64} (h : i.toNat < n.toNat) : (i + 1).toNat = i.toNat + 1 := by
  have := n.toNat_lt
  rw [UInt64.toNat_add]
  have : (1 : UInt64).toNat = 1 := rfl
  rw [this, Nat.mod_eq_of_lt (by omega)]

theorem lt_of_not_ge' {i n : UInt64} (h : ¬ (i >= n)) : i.toNat < n.toNat :=
  Nat.lt_of_not_ge (fun hge => h (UInt64.le_iff_toNat_le.mpr hge))

theorem eq_of_ge' {i n : UInt64} (h : i >= n) (hi : i.toNat ≤ n.toNat) : i.toNat = n.toNat := by
  have := UInt64.le_iff_toNat_le.mp h; omega

theorem cntLe_cons (x : Nat) (r : List Nat) (v : Nat) : cntLe (x :: r) v = (if x ≤ v then 1 else 0) + cntLe r v := by
  unfold cntLe; rw [List.filter_cons]
  by_cases hx : x ≤ v
  · simp [hx]; omega
  · simp [hx]

theorem cntLe_nil (v : Nat) : cntLe [] v = 0 := rfl

/-- `cntLeLoop arr n v i acc` (n ≤ 8, acc ≤ i) returns `acc + cntLe (arr[i..n)) v` and leaves the state unchanged. -/
theorem cntLeLoop_ok (arr : Ptr) (n v i acc : UInt64) {r : UInt64} {s s' : SvmState} (hn : n.toNat ≤ 8)
    (hi : i.toNat ≤ n.toNat) (ha : acc.toNat ≤ i.toNat) (h : cntLeLoop arr n v i acc s = .ok r s') :
    s' = s ∧ r.toNat = acc.toNat + cntLe ((listAt s arr n.toNat).drop i.toNat) v.toNat := by
  rw [cntLeLoop] at h
  split at h
  · rename_i hge
    cases h
    rw [eq_of_ge' hge hi, listAt_drop_self, cntLe_nil]
    exact ⟨rfl, rfl⟩
  · rename_i hlt
    have hlt' := lt_of_not_ge' hlt
    have h1 := SvmPeel.bind_loadU64_ok h
    have hi1 := toNat_succ_of_lt hlt'
    have hacc : (if s.readU64 (arr + slotOff i) ≤ v then acc + 1 else acc).toNat =
        acc.toNat + (if wAt s arr i.toNat ≤ v.toNat then 1 else 0) := by
      rw [wAt_toNat]
      by_cases hx : s.readU64 (arr + slotOff i) ≤ v
      · have hx' := UInt64.le_iff_toNat_le.mp hx
        rw [if_pos hx, if_pos hx', toNat_succ_of_lt (n := n) (by omega)]
      · have hx' : ¬ (s.readU64 (arr + slotOff i)).toNat ≤ v.toNat := fun y => hx (UInt64.le_iff_toNat_le.mpr y)
        rw [if_neg hx, if_neg hx']; rfl
    obtain ⟨hs, hr⟩ := cntLeLoop_ok arr n v (i + 1) _ hn (by omega) (by rw [hacc, hi1]; split <;> omega) h1
    refine ⟨hs, ?_⟩
    rw [hr, hacc, hi1, listAt_drop_cons (i := i.toNat) (n := n.toNat) hlt', cntLe_cons]
    omega
termination_by (n - i).toNat
decreasing_by all_goals (apply loop_dec; assumption)

/-- One `medLoop` step in Nat: keep `x` if at least `need` elements of `L` are at or below it and it beats `b`. -/
def medStep (L : List Nat) (need : Nat) (b x : Nat) : Nat := if need ≤ cntLe L x ∧ x < b then x else b

/-- `medLoop arr n need i best` (n ≤ 8) returns the `medStep` fold of `arr[i..n)` from `best`; state unchanged. -/
theorem medLoop_ok (arr : Ptr) (n need i best : UInt64) {r : UInt64} {s s' : SvmState} (hn : n.toNat ≤ 8)
    (hi : i.toNat ≤ n.toNat) (h : medLoop arr n need i best s = .ok r s') :
    s' = s ∧ r.toNat = ((listAt s arr n.toNat).drop i.toNat).foldl (medStep (listAt s arr n.toNat) need.toNat) best.toNat := by
  rw [medLoop] at h
  split at h
  · rename_i hge
    cases h
    rw [eq_of_ge' hge hi, listAt_drop_self]
    exact ⟨rfl, rfl⟩
  · rename_i hlt
    have hlt' := lt_of_not_ge' hlt
    have h1 := SvmPeel.bind_loadU64_ok h
    obtain ⟨c, s1, hc, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h1
    obtain ⟨hs1, hcv⟩ := cntLeLoop_ok arr n _ 0 0 hn (by simp) (by simp) hc
    rw [hs1] at h2
    have hi1 := toNat_succ_of_lt hlt'
    obtain ⟨hs, hr⟩ := medLoop_ok arr n need (i + 1) _ hn (by omega) h2
    refine ⟨hs, ?_⟩
    rw [hr, hi1, listAt_drop_cons (i := i.toNat) (n := n.toNat) hlt', List.foldl_cons]
    congr 1
    have h00 : (0 : UInt64).toNat = 0 := rfl
    rw [h00, List.drop_zero, Nat.zero_add] at hcv
    rw [wAt_toNat]
    unfold medStep
    generalize s.readU64 (arr + slotOff i) = x at hcv ⊢
    have e : (decide (c ≥ need) && decide (x < best)) =
        decide (need.toNat ≤ cntLe (listAt s arr n.toNat) x.toNat ∧ x.toNat < best.toNat) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, hcv]
    by_cases hP : need.toNat ≤ cntLe (listAt s arr n.toNat) x.toNat ∧ x.toNat < best.toNat
    · rw [if_pos hP, if_pos (by rw [e]; exact decide_eq_true hP)]
    · rw [if_neg hP, if_neg (by rw [e]; exact fun hh => hP (of_decide_eq_true hh))]
termination_by (n - i).toNat
decreasing_by all_goals (apply loop_dec; assumption)

/-! ### Folds vs the model's `lowerMedian` / `minOf` -/

theorem foldl_medStep (L : List Nat) (need : Nat) (xs : List Nat) (B : Nat) :
    xs.foldl (medStep L need) B = (xs.filter (fun v => decide (need ≤ cntLe L v))).foldl min B := by
  induction xs generalizing B with
  | nil => rfl
  | cons x r ih =>
    rw [List.foldl_cons, List.filter_cons, ih]
    by_cases hp : need ≤ cntLe L x
    · rw [if_pos (by simpa using hp), List.foldl_cons]
      congr 1
      unfold medStep
      by_cases hx : x < B
      · rw [if_pos ⟨hp, hx⟩]; omega
      · rw [if_neg (fun hh => hx hh.2)]; omega
    · rw [if_neg (by simpa using hp)]
      congr 1
      unfold medStep
      rw [if_neg (fun hh => hp hh.1)]

theorem foldl_min_top (xs : List Nat) (B : Nat) (hB : ∀ x ∈ xs, x ≤ B) (hne : xs ≠ []) : xs.foldl min B = minOf xs := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons x r =>
    rw [List.foldl_cons, Nat.min_eq_right (hB x List.mem_cons_self)]
    rfl

theorem lowerMedian_filter_ne (xs : List Nat) (h : xs ≠ []) :
    xs.filter (fun v => decide (midIdx xs.length + 1 ≤ cntLe xs v)) ≠ [] := by
  obtain ⟨v, hv, hmax⟩ := PushFeedModel.exists_max xs h
  have hc : cntLe xs v = xs.length := by
    unfold cntLe
    rw [List.filter_eq_self.mpr (fun x hx => by simpa using hmax x hx)]
  have hlen : midIdx xs.length + 1 ≤ xs.length := by
    unfold midIdx; have := List.length_pos_iff.mpr h; omega
  intro he
  have hmem : v ∈ xs.filter (fun v => decide (midIdx xs.length + 1 ≤ cntLe xs v)) :=
    List.mem_filter.mpr ⟨hv, by rw [hc]; simpa using hlen⟩
  rw [he] at hmem
  simp at hmem

/-- The `medStep` fold over a nonempty list `L` from any `B ≥ max L` is the model's `lowerMedian L`. -/
theorem medFold_eq (L : List Nat) (B : Nat) (hL : L ≠ []) (hb : ∀ x ∈ L, x ≤ B) :
    L.foldl (medStep L (midIdx L.length + 1)) B = lowerMedian L := by
  rw [foldl_medStep, foldl_min_top _ _ (fun x hx => hb x (List.mem_filter.mp hx).1) (lowerMedian_filter_ne L hL)]
  rfl

/-- **L4 (`lowerMedianU_ok`)**: `lowerMedianU arr n` with `1 ≤ n ≤ 8` returns the model's `lowerMedian` of the view
    `listAt s arr n`, state unchanged. -/
theorem lowerMedianU_ok (arr : Ptr) (n : UInt64) {r : UInt64} {s s' : SvmState} (hn : n.toNat ≤ 8) (hn1 : 1 ≤ n.toNat)
    (h : lowerMedianU arr n s = .ok r s') : s' = s ∧ r.toNat = lowerMedian (listAt s arr n.toNat) := by
  unfold lowerMedianU at h
  obtain ⟨hs, hr⟩ := medLoop_ok arr n _ 0 _ hn (by simp) h
  refine ⟨hs, ?_⟩
  rw [hr]
  have hneed : ((n - 1) / 2 + 1).toNat = midIdx (listAt s arr n.toNat).length + 1 := by
    rw [listAt_length]; unfold midIdx
    have h1 : (n - 1).toNat = n.toNat - 1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hn1))
    rw [UInt64.toNat_add, UInt64.toNat_div, h1]
    have : (2 : UInt64).toNat = 2 := rfl
    have : (1 : UInt64).toNat = 1 := rfl
    simp only [*]
    omega
  simp only [UInt64.toNat_zero, List.drop_zero]
  rw [hneed]
  apply medFold_eq
  · intro he; have := congrArg List.length he; rw [listAt_length] at this; simp at this; omega
  · intro x hx
    simp only [listAt, List.mem_map] at hx
    obtain ⟨j, _, rfl⟩ := hx
    unfold wAt
    have := (s.readU64 (arr + slotOff (UInt64.ofNat j))).toNat_lt
    have : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
    omega

/-- **L4 (`kthNewestU_ok`)**: `kthNewestU arr n k` with `1 ≤ k ≤ n ≤ 8` returns the model's `kthNewest k` of the view, state unchanged. -/
theorem kthNewestU_ok (arr : Ptr) (n k : UInt64) {r : UInt64} {s s' : SvmState} (hn : n.toNat ≤ 8) (hk1 : 1 ≤ k.toNat)
    (hkn : k.toNat ≤ n.toNat) (h : kthNewestU arr n k s = .ok r s') :
    s' = s ∧ r.toNat = kthNewest k.toNat (listAt s arr n.toNat) := by
  unfold kthNewestU at h
  obtain ⟨hs, hr⟩ := medLoop_ok arr n _ 0 _ hn (by simp) h
  refine ⟨hs, ?_⟩
  rw [hr]
  have hlen := listAt_length s arr n.toNat
  have hneed : (n - k + 1).toNat = (listAt s arr n.toNat).length - k.toNat + 1 := by
    rw [hlen]
    have h1 : (n - k).toNat = n.toNat - k.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hkn)
    have h2 : (1 : UInt64).toNat = 1 := rfl
    rw [UInt64.toNat_add, h1, h2]; omega
  simp only [UInt64.toNat_zero, List.drop_zero]
  rw [hneed, foldl_medStep]
  have hL : listAt s arr n.toNat ≠ [] := by
    intro he; have := congrArg List.length he; rw [hlen] at this; simp at this; omega
  have hne : (listAt s arr n.toNat).filter
      (fun v => decide ((listAt s arr n.toNat).length - k.toNat + 1 ≤ cntLe (listAt s arr n.toNat) v)) ≠ [] := by
    obtain ⟨v, hv, hmax⟩ := PushFeedModel.exists_max _ hL
    have hc : cntLe (listAt s arr n.toNat) v = (listAt s arr n.toNat).length := by
      unfold cntLe; rw [List.filter_eq_self.mpr (fun x hx => by simpa using hmax x hx)]
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hv, by rw [hc]; simp only [decide_eq_true_eq]; omega⟩)
  refine foldl_min_top _ _ (fun x hx => ?_) hne
  have hx' := (List.mem_filter.mp hx).1
  simp only [listAt, List.mem_map] at hx'
  obtain ⟨j, _, rfl⟩ := hx'
  unfold wAt
  have := (s.readU64 (arr + slotOff (UInt64.ofNat j))).toNat_lt
  have : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  omega

end Agg

/-! ### Memory views of the set, the feed and the scratch (used by L4 / L5) -/

section Views
open Companions.PushFeedModel (Post KeyEnt Params Now freshPosts counts)

/-- Key entry `i` of the set whose data starts at `sd`, as the model's `KeyEnt` (live byte `= 1`, activeFrom, gen). -/
def keyView (s : SvmState) (sd : Ptr) (i : Nat) : KeyEnt :=
  { live := s.readU8 (keyEnt sd (UInt64.ofNat i) + KeyOff.live) == 1,
    activeFrom := (s.readU64 (keyEnt sd (UInt64.ofNat i) + KeyOff.activeFrom)).toNat,
    gen := (s.readU32 (keyEnt sd (UInt64.ofNat i) + KeyOff.gen)).toNat }

/-- Post slot `i` of the feed whose data starts at `fd`, as the model's `Post` (`honest` is the ghost labelling `hon`). -/
def postView (s : SvmState) (fd : Ptr) (hon : Nat → Bool) (i : Nat) : Post :=
  { price := (s.readU64 (postEnt fd (UInt64.ofNat i) + PostOff.price)).toNat,
    conf := (s.readU64 (postEnt fd (UInt64.ofNat i) + PostOff.conf)).toNat,
    pubTime := (s.readU64 (postEnt fd (UInt64.ofNat i) + PostOff.pubTime)).toNat,
    postSlot := (s.readU64 (postEnt fd (UInt64.ofNat i) + PostOff.postSlot)).toNat,
    gen := (s.readU32 (postEnt fd (UInt64.ofNat i) + PostOff.gen)).toNat,
    honest := hon i }

/-- The 8 key entries / the 8 post slots. -/
def keysView (s : SvmState) (sd : Ptr) : List KeyEnt := (List.range 8).map (keyView s sd)
def postsView (s : SvmState) (fd : Ptr) (hon : Nat → Bool) : List Post := (List.range 8).map (postView s fd hon)

/-- The live parameter block of the set at `sd`. -/
def paramsView (s : SvmState) (sd : Ptr) : Params :=
  { k := (s.readU64 (sd + (SetOff.params + ParOff.k))).toNat,
    bandBps := (s.readU64 (sd + (SetOff.params + ParOff.bandBps))).toNat,
    confCapBps := (s.readU64 (sd + (SetOff.params + ParOff.confCapBps))).toNat,
    maxAgeSlots := (s.readU64 (sd + (SetOff.params + ParOff.maxAgeSlots))).toNat,
    maxAgeSecs := (s.readU64 (sd + (SetOff.params + ParOff.maxAgeSecs))).toNat }

/-- The (price, conf, postSlot) triple of a post, and of scratch slot `j` at `buf`. -/
def triOf (p : Post) : Nat × Nat × Nat := (p.price, p.conf, p.postSlot)
def triAt (s : SvmState) (buf : Ptr) (j : Nat) : Nat × Nat × Nat :=
  (wAt s (buf + Scr.prices) j, wAt s (buf + Scr.confs) j, wAt s (buf + Scr.slots) j)

/-- The counted posts over indices `[i, 8)` (model `freshPosts` on the dropped views), `now` read from the scratch. -/
def collected (s0 : SvmState) (sd fd buf : Ptr) (hon : Nat → Bool) (i : Nat) : List Post :=
  freshPosts (paramsView s0 sd) { slot := (s0.readU64 (buf + Scr.nowSlot)).toNat, ts := (s0.readU64 (buf + Scr.nowTs)).toNat }
    ((keysView s0 sd).drop i) ((postsView s0 fd hon).drop i)

theorem range_map_drop_cons {α : Type} (f : Nat → α) {n i : Nat} (h : i < n) :
    ((List.range n).map f).drop i = f i :: ((List.range n).map f).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp

theorem freshPosts_cons (p : Params) (now : Now) (k : KeyEnt) (ks : List KeyEnt) (q : Post) (qs : List Post) :
    freshPosts p now (k :: ks) (q :: qs) =
      if counts p now k q then q :: freshPosts p now ks qs else freshPosts p now ks qs := by
  unfold freshPosts
  rw [List.zip_cons_cons, List.filter_cons]
  split <;> simp

theorem collected_end (s0 : SvmState) (sd fd buf : Ptr) (hon : Nat → Bool) : collected s0 sd fd buf hon 8 = [] := by
  unfold collected keysView postsView
  rw [List.drop_eq_nil_of_le (by simp), List.drop_eq_nil_of_le (by simp)]
  rfl

theorem collected_step (s0 : SvmState) (sd fd buf : Ptr) (hon : Nat → Bool) {i : Nat} (hi : i < 8) :
    collected s0 sd fd buf hon i =
      if counts (paramsView s0 sd) { slot := (s0.readU64 (buf + Scr.nowSlot)).toNat, ts := (s0.readU64 (buf + Scr.nowTs)).toNat }
          (keyView s0 sd i) (postView s0 fd hon i)
      then postView s0 fd hon i :: collected s0 sd fd buf hon (i + 1) else collected s0 sd fd buf hon (i + 1) := by
  unfold collected keysView postsView
  rw [range_map_drop_cons _ hi, range_map_drop_cons _ hi, freshPosts_cons]

end Views

/-! ### Read transport lemmas -/

theorem wspan_base_add {base B c : UInt64} {n : Nat} (hB : B.toNat + c.toNat < n) : WSpan base n (base + B + c) := by
  unfold WSpan; rw [UInt64.toNat_add, UInt64.toNat_add]
  have := base.toNat_lt; have := B.toNat_lt; have := c.toNat_lt
  omega

theorem not_wspan_base_add {base B c : UInt64} {n : Nat} (hB : n ≤ B.toNat) (hBc : B.toNat + c.toNat < 2 ^ 64) :
    ¬ WSpan base n (base + B + c) := by
  unfold WSpan; rw [UInt64.toNat_add, UInt64.toNat_add]
  have := base.toNat_lt; have := B.toNat_lt; have := c.toNat_lt
  omega

/-- A read inside the region `WSpan base n` is unchanged by a frame whose footprint avoids that region. -/
theorem readU64_cross {s s' : SvmState} {W : Ptr → Prop} {base B : UInt64} {n : Nat} (hf : Frame s s' W)
    (hW : ∀ x, W x → ¬ WSpan base n x) (hB : B.toNat + 8 ≤ n) : s'.readU64 (base + B) = s.readU64 (base + B) :=
  readU64_congr fun c hc => hf _ (fun hw => hW _ hw (wspan_base_add (by omega)))
theorem readU32_cross {s s' : SvmState} {W : Ptr → Prop} {base B : UInt64} {n : Nat} (hf : Frame s s' W)
    (hW : ∀ x, W x → ¬ WSpan base n x) (hB : B.toNat + 4 ≤ n) : s'.readU32 (base + B) = s.readU32 (base + B) :=
  readU32_congr fun c hc => hf _ (fun hw => hW _ hw (wspan_base_add (by omega)))
theorem readU8_cross {s s' : SvmState} {W : Ptr → Prop} {base B : UInt64} {n : Nat} (hf : Frame s s' W)
    (hW : ∀ x, W x → ¬ WSpan base n x) (hB : B.toNat + 1 ≤ n) : s'.readU8 (base + B) = s.readU8 (base + B) :=
  readU8_congr fun c hc => hf _ (fun hw => hW _ hw (wspan_base_add (by omega)))

/-- A read at `base + B` with `B ≥ n` (no wrap) is unchanged by a frame `WSpan base n`. -/
theorem readU64_outside {s s' : SvmState} {base B : UInt64} {n : Nat} (hf : Frame s s' (WSpan base n))
    (hB : n ≤ B.toNat) (hB8 : B.toNat + 8 ≤ 2 ^ 64) : s'.readU64 (base + B) = s.readU64 (base + B) :=
  readU64_congr fun c hc => hf _ (not_wspan_base_add hB (by omega))

theorem and7_lt (i : UInt64) : (i &&& 7).toNat < 8 := by
  rw [UInt64.toNat_and]
  have : (7 : UInt64).toNat = 7 := rfl
  rw [this]; have := Nat.and_le_right (n := i.toNat) (m := 7); omega

theorem keyEnt_add (sd i off : UInt64) : keyEnt sd i + off = sd + (SetOff.keys + (i &&& 7) * KeyOff.size + off) := by
  unfold keyEnt; simp only [u64_add_assoc]
theorem postEnt_add (fd i off : UInt64) : postEnt fd i + off = fd + (FeedOff.posts + (i &&& 7) * PostOff.size + off) := by
  unfold postEnt; simp only [u64_add_assoc]

theorem keyEnt_off_toNat (i off : UInt64) (ho : off.toNat ≤ 48) :
    (SetOff.keys + (i &&& 7) * KeyOff.size + off).toNat = 200 + (i &&& 7).toNat * 48 + off.toNat := by
  have := and7_lt i
  have h1 : ((i &&& 7) * KeyOff.size).toNat = (i &&& 7).toNat * 48 := by
    rw [UInt64.toNat_mul]; have : KeyOff.size.toNat = 48 := rfl
    rw [this, Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_add, UInt64.toNat_add, h1]
  have : SetOff.keys.toNat = 200 := rfl
  rw [this, Nat.mod_eq_of_lt (show 200 + (i &&& 7).toNat * 48 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 200 + (i &&& 7).toNat * 48 + off.toNat < 2 ^ 64 by omega)]

theorem postEnt_off_toNat (i off : UInt64) (ho : off.toNat ≤ 40) :
    (FeedOff.posts + (i &&& 7) * PostOff.size + off).toNat = 120 + (i &&& 7).toNat * 40 + off.toNat := by
  have := and7_lt i
  have h1 : ((i &&& 7) * PostOff.size).toNat = (i &&& 7).toNat * 40 := by
    rw [UInt64.toNat_mul]; have : PostOff.size.toNat = 40 := rfl
    rw [this, Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_add, UInt64.toNat_add, h1]
  have : FeedOff.posts.toNat = 120 := rfl
  rw [this, Nat.mod_eq_of_lt (show 120 + (i &&& 7).toNat * 40 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 120 + (i &&& 7).toNat * 40 + off.toNat < 2 ^ 64 by omega)]

/-- `A + slotOff j` for a scratch base offset `A` and `j < 8`. -/
theorem off_slot_toNat (A j : UInt64) (hA : A.toNat ≤ 344) (hj : j.toNat < 8) : (A + slotOff j).toNat = A.toNat + j.toNat * 8 := by
  rw [UInt64.toNat_add, slotOff_toNat j hj, Nat.mod_eq_of_lt (by omega)]

/-- Reading scratch slot `j` of the array at offset `A` as `buf + (A + slotOff j)`. -/
theorem wAt_assoc (s : SvmState) (buf A : Ptr) (j : Nat) :
    wAt s (buf + A) j = (s.readU64 (buf + (A + slotOff (UInt64.ofNat j)))).toNat := by
  unfold wAt; rw [u64_add_assoc]

/-! ### Reads of the set / feed / scratch through a scratch-only frame -/

theorem keyEnt_read8 {sd : Ptr} {s0 s : SvmState} {W : Ptr → Prop} (hf : Frame s0 s W) (hW : ∀ x, W x → ¬ WSpan sd 640 x)
    (i off : UInt64) (ho : off.toNat + 1 ≤ 48) : s.readU8 (keyEnt sd i + off) = s0.readU8 (keyEnt sd i + off) := by
  rw [keyEnt_add]; exact readU8_cross hf hW (by rw [keyEnt_off_toNat i off (by omega)]; have := and7_lt i; omega)
theorem keyEnt_read32 {sd : Ptr} {s0 s : SvmState} {W : Ptr → Prop} (hf : Frame s0 s W) (hW : ∀ x, W x → ¬ WSpan sd 640 x)
    (i off : UInt64) (ho : off.toNat + 4 ≤ 48) : s.readU32 (keyEnt sd i + off) = s0.readU32 (keyEnt sd i + off) := by
  rw [keyEnt_add]; exact readU32_cross hf hW (by rw [keyEnt_off_toNat i off (by omega)]; have := and7_lt i; omega)
theorem keyEnt_read64 {sd : Ptr} {s0 s : SvmState} {W : Ptr → Prop} (hf : Frame s0 s W) (hW : ∀ x, W x → ¬ WSpan sd 640 x)
    (i off : UInt64) (ho : off.toNat + 8 ≤ 48) : s.readU64 (keyEnt sd i + off) = s0.readU64 (keyEnt sd i + off) := by
  rw [keyEnt_add]; exact readU64_cross hf hW (by rw [keyEnt_off_toNat i off (by omega)]; have := and7_lt i; omega)
theorem postEnt_read32 {fd : Ptr} {s0 s : SvmState} {W : Ptr → Prop} (hf : Frame s0 s W) (hW : ∀ x, W x → ¬ WSpan fd 512 x)
    (i off : UInt64) (ho : off.toNat + 4 ≤ 40) : s.readU32 (postEnt fd i + off) = s0.readU32 (postEnt fd i + off) := by
  rw [postEnt_add]; exact readU32_cross hf hW (by rw [postEnt_off_toNat i off (by omega)]; have := and7_lt i; omega)
theorem postEnt_read64 {fd : Ptr} {s0 s : SvmState} {W : Ptr → Prop} (hf : Frame s0 s W) (hW : ∀ x, W x → ¬ WSpan fd 512 x)
    (i off : UInt64) (ho : off.toNat + 8 ≤ 40) : s.readU64 (postEnt fd i + off) = s0.readU64 (postEnt fd i + off) := by
  rw [postEnt_add]; exact readU64_cross hf hW (by rw [postEnt_off_toNat i off (by omega)]; have := and7_lt i; omega)
theorem par_read64 {sd : Ptr} {s0 s : SvmState} {W : Ptr → Prop} (hf : Frame s0 s W) (hW : ∀ x, W x → ¬ WSpan sd 640 x)
    (off : UInt64) (ho : (SetOff.params + off).toNat + 8 ≤ 640) :
    s.readU64 (sd + (SetOff.params + off)) = s0.readU64 (sd + (SetOff.params + off)) :=
  readU64_cross hf hW ho

/-- The program's `countsU` on the values `collectLoop` reads at index `i` (in a state that differs from `s0` only in the
    192 bytes of scratch arrays) is the model's `counts` on the views of `s0`. -/
theorem countsU_view (sd fd buf : Ptr) (hon : Nat → Bool) {s0 s : SvmState} (hf0 : Frame s0 s (WSpan buf 192))
    (hdis : ∀ x, WSpan buf 192 x → ¬ WSpan sd 640 x ∧ ¬ WSpan fd 512 x)
    (hcap : (s0.readU64 (sd + (SetOff.params + ParOff.confCapBps))).toNat ≤ 10000) (i : UInt64) :
    countsU (s.readU8 (keyEnt sd i + KeyOff.live)) (s.readU64 (keyEnt sd i + KeyOff.activeFrom))
        (s.readU32 (keyEnt sd i + KeyOff.gen)).toUInt64 (s.readU64 (postEnt fd i + PostOff.price))
        (s.readU64 (postEnt fd i + PostOff.conf)) (s.readU64 (postEnt fd i + PostOff.pubTime))
        (s.readU64 (postEnt fd i + PostOff.postSlot)) (s.readU32 (postEnt fd i + PostOff.gen)).toUInt64
        (s.readU64 (buf + Scr.nowSlot)) (s.readU64 (buf + Scr.nowTs))
        (s.readU64 (sd + (SetOff.params + ParOff.maxAgeSlots)))
        (s.readU64 (sd + (SetOff.params + ParOff.maxAgeSecs)))
        (s.readU64 (sd + (SetOff.params + ParOff.confCapBps))) =
      PushFeedModel.counts (paramsView s0 sd)
        { slot := (s0.readU64 (buf + Scr.nowSlot)).toNat, ts := (s0.readU64 (buf + Scr.nowTs)).toNat }
        (keyView s0 sd i.toNat) (postView s0 fd hon i.toNat) := by
  have hS : ∀ x, WSpan buf 192 x → ¬ WSpan sd 640 x := fun x hx => (hdis x hx).1
  have hF : ∀ x, WSpan buf 192 x → ¬ WSpan fd 512 x := fun x hx => (hdis x hx).2
  rw [keyEnt_read8 hf0 hS i _ (by decide), keyEnt_read64 hf0 hS i _ (by decide), keyEnt_read32 hf0 hS i _ (by decide),
    postEnt_read64 hf0 hF i PostOff.price (by decide), postEnt_read64 hf0 hF i PostOff.conf (by decide),
    postEnt_read64 hf0 hF i PostOff.pubTime (by decide), postEnt_read64 hf0 hF i PostOff.postSlot (by decide),
    postEnt_read32 hf0 hF i _ (by decide),
    readU64_outside hf0 (B := Scr.nowSlot) (by decide) (by decide),
    readU64_outside hf0 (B := Scr.nowTs) (by decide) (by decide),
    par_read64 hf0 hS ParOff.maxAgeSlots (by decide), par_read64 hf0 hS ParOff.maxAgeSecs (by decide),
    par_read64 hf0 hS ParOff.confCapBps (by decide)]
  rw [countsU_eq _ _ _ _ _ _ _ _ _ _ _ _ _ (s0.readU64 (sd + (SetOff.params + ParOff.k))).toNat
    (s0.readU64 (sd + (SetOff.params + ParOff.bandBps))).toNat (hon i.toNat) hcap]
  simp only [paramsView, keyView, postView, UInt64.ofNat_toNat, UInt32.toNat_toUInt64]

/-- Scratch slot `j` of the array at offset `A` is unchanged by a store to slot `m` of the array at `A'` (other slot). -/
theorem wAt_writeU64_other (s : SvmState) (buf A A' : Ptr) (j : Nat) (m v : UInt64)
    (hA : A.toNat ≤ 344) (hA' : A'.toNat ≤ 344) (hj : j < 8) (hm : m.toNat < 8)
    (hd : A.toNat + j * 8 + 8 ≤ A'.toNat + m.toNat * 8 ∨ A'.toNat + m.toNat * 8 + 8 ≤ A.toNat + j * 8) :
    wAt (s.writeU64 (buf + (A' + slotOff m)) v) (buf + A) j = wAt s (buf + A) j := by
  rw [wAt_assoc, wAt_assoc]
  have hj' : (UInt64.ofNat j).toNat = j := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have e1 := off_slot_toNat A' m hA' hm
  have e2 := off_slot_toNat A (UInt64.ofNat j) hA (by omega)
  rw [readU64_frame_off (frame_writeU64 _ _ _) (by omega) (by omega) (by omega)]

theorem wAt_writeU64_same (s : SvmState) (buf A : Ptr) (m v : UInt64) :
    wAt (s.writeU64 (buf + (A + slotOff m)) v) (buf + A) m.toNat = v.toNat := by
  rw [wAt_assoc, UInt64.ofNat_toNat, SvmState.readU64_writeU64_same]

theorem frame_scratch_write (s : SvmState) (buf A m v : UInt64) (hA : A.toNat + 64 ≤ 192) (hm : m.toNat < 8) :
    Frame s (s.writeU64 (buf + (A + slotOff m)) v) (WSpan buf 192) :=
  (frame_writeU64 _ _ _).mono fun x hx =>
    wspan_sub0 (by decide) (by rw [off_slot_toNat A m (by omega) hm]; omega) hx

/-! ### collectLoop -/

theorem collectLoop_ok (sd fd buf : Ptr) (hon : Nat → Bool) (s0 : SvmState) (i nF : UInt64) {r : UInt64} {s s' : SvmState}
    (hi : i.toNat ≤ 8) (hnF : nF.toNat ≤ i.toNat)
    (hcap : (s0.readU64 (sd + (SetOff.params + ParOff.confCapBps))).toNat ≤ 10000)
    (hdis : ∀ x, WSpan buf 192 x → ¬ WSpan sd 640 x ∧ ¬ WSpan fd 512 x)
    (hf0 : Frame s0 s (WSpan buf 192))
    (h : collectLoop sd fd buf i nF s = .ok r s') :
    Frame s0 s' (WSpan buf 192) ∧ r.toNat = nF.toNat + (collected s0 sd fd buf hon i.toNat).length ∧
    (List.range r.toNat).map (triAt s' buf) =
      (List.range nF.toNat).map (triAt s buf) ++ (collected s0 sd fd buf hon i.toNat).map triOf := by
  rw [collectLoop] at h
  split at h
  · rename_i hge
    cases h
    have hi8 : i.toNat = 8 := eq_of_ge' hge hi
    rw [hi8, collected_end]
    exact ⟨hf0, by simp, by simp⟩
  · rename_i hlt
    have hlt' : i.toNat < 8 := lt_of_not_ge' hlt
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU8_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU32_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU32_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    dsimp only at h
    have hcv := countsU_view sd fd buf hon hf0 hdis hcap i
    rw [hcv] at h
    have hi1 := toNat_succ_of_lt (n := KEYS_MAX) (show i.toNat < KEYS_MAX.toNat from hlt')
    have hstep := collected_step s0 sd fd buf hon (i := i.toNat) hlt'
    have hS : ∀ x, WSpan buf 192 x → ¬ WSpan sd 640 x := fun x hx => (hdis x hx).1
    have hF : ∀ x, WSpan buf 192 x → ¬ WSpan fd 512 x := fun x hx => (hdis x hx).2
    split at h
    · rename_i hok
      rw [if_pos hok] at hstep
      replace h := SvmPeel.bind_storeU64_ok h
      replace h := SvmPeel.bind_storeU64_ok h
      replace h := SvmPeel.bind_storeU64_ok h
      have hnF8 : nF.toNat < 8 := by omega
      have hnF1 : (nF + 1).toNat = nF.toNat + 1 := toNat_succ_of_lt (n := KEYS_MAX) (by show nF.toNat < 8; omega)
      have hf1 := Frame.trans (Frame.trans (Frame.trans hf0
        (frame_scratch_write s buf Scr.prices nF (s.readU64 (postEnt fd i + PostOff.price)) (by decide) hnF8))
        (frame_scratch_write _ buf Scr.confs nF (s.readU64 (postEnt fd i + PostOff.conf)) (by decide) hnF8))
        (frame_scratch_write _ buf Scr.slots nF (s.readU64 (postEnt fd i + PostOff.postSlot)) (by decide) hnF8)
      replace hf1 := hf1.mono (fun x hx => by rcases hx with ((hx | hx) | hx) | hx <;> exact hx)
      obtain ⟨hfr, hr, hl⟩ := collectLoop_ok sd fd buf hon s0 (i + 1) (nF + 1) (by omega) (by omega) hcap hdis hf1 h
      refine ⟨hfr, ?_, ?_⟩
      · rw [hr, hnF1, hi1, hstep, List.length_cons]; omega
      · rw [hl, hnF1, hi1, hstep, List.range_succ, List.map_append, List.map_cons, List.append_assoc]
        congr 1
        · apply List.map_congr_left
          intro j hj
          have hj' := List.mem_range.mp hj
          unfold triAt
          simp only [Scr.prices, Scr.confs, Scr.slots] at *
          rw [wAt_writeU64_other _ _ _ _ _ _ _ (by decide) (by decide) (by omega) hnF8 (by simp; omega),
            wAt_writeU64_other _ _ _ _ _ _ _ (by decide) (by decide) (by omega) hnF8 (by simp; omega),
            wAt_writeU64_other _ _ _ _ _ _ _ (by decide) (by decide) (by omega) hnF8 (by simp; omega),
            wAt_writeU64_other _ _ _ _ _ _ _ (by decide) (by decide) (by omega) hnF8 (by simp; omega),
            wAt_writeU64_other _ _ _ _ _ _ _ (by decide) (by decide) (by omega) hnF8 (by simp; omega),
            wAt_writeU64_other _ _ _ _ _ _ _ (by decide) (by decide) (by omega) hnF8 (by simp; omega),
            wAt_writeU64_other _ _ _ _ _ _ _ (by decide) (by decide) (by omega) hnF8 (by simp; omega),
            wAt_writeU64_other _ _ _ _ _ _ _ (by decide) (by decide) (by omega) hnF8 (by simp; omega),
            wAt_writeU64_other _ _ _ _ _ _ _ (by decide) (by decide) (by omega) hnF8 (by simp; omega)]
        · rw [List.map_cons]
          congr 1
          unfold triAt triOf postView
          simp only [UInt64.ofNat_toNat]
          rw [← postEnt_read64 hf0 hF i PostOff.price (by decide), ← postEnt_read64 hf0 hF i PostOff.conf (by decide),
            ← postEnt_read64 hf0 hF i PostOff.postSlot (by decide)]
          rw [wAt_writeU64_other _ _ _ _ _ _ _ (by decide) (by decide) (by omega) hnF8 (by simp [Scr.prices, Scr.slots]; omega),
            wAt_writeU64_other _ _ _ _ _ _ _ (by decide) (by decide) (by omega) hnF8 (by simp [Scr.prices, Scr.confs]; omega),
            wAt_writeU64_same, wAt_writeU64_other _ _ _ _ _ _ _ (by decide) (by decide) (by omega) hnF8 (by simp [Scr.confs, Scr.slots]; omega),
            wAt_writeU64_same, wAt_writeU64_same]
          simp
    · rename_i hok
      rw [if_neg hok] at hstep
      obtain ⟨hfr, hr, hl⟩ := collectLoop_ok sd fd buf hon s0 (i + 1) nF (by omega) (by omega) hcap hdis hf0 h
      refine ⟨hfr, ?_, ?_⟩
      · rw [hr, hi1, hstep]
      · rw [hl, hi1, hstep]
termination_by (KEYS_MAX - i).toNat
decreasing_by all_goals (apply loop_dec; assumption)


/-! ### bandLoop (agreement set A) -/

/-- The agreement set over scratch indices `[i, n)`: the collected triples whose price is within `band` of `med`
    (both read from the scratch context words). -/
def bandSet (s0 : SvmState) (buf : Ptr) (n i : Nat) : List (Nat × Nat × Nat) :=
  (((List.range n).map (triAt s0 buf)).drop i).filter
    (fun t => PushFeedModel.within (s0.readU64 (buf + Scr.band)).toNat (s0.readU64 (buf + Scr.med)).toNat t.1)

/-- Slot `j` of the agreement arrays (aConfs, aSlots). -/
def pairAt (s : SvmState) (buf : Ptr) (j : Nat) : Nat × Nat := (wAt s (buf + Scr.aConfs) j, wAt s (buf + Scr.aSlots) j)

theorem bandLoop_ok (buf : Ptr) (s0 : SvmState) (n i nA : UInt64) {r : UInt64} {s s' : SvmState}
    (hn : n.toNat ≤ 8) (hi : i.toNat ≤ n.toNat) (hnA : nA.toNat ≤ i.toNat)
    (hm : (s0.readU64 (buf + Scr.med)).toNat ≤ 1000000000000) (hb : (s0.readU64 (buf + Scr.band)).toNat ≤ 10000)
    (hx : ∀ j, j < n.toNat → wAt s0 (buf + Scr.prices) j ≤ 1000000000000)
    (hf0 : Frame s0 s (WSpan (buf + Scr.aConfs) 128))
    (h : bandLoop buf n i nA s = .ok r s') :
    Frame s0 s' (WSpan (buf + Scr.aConfs) 128) ∧ r.toNat = nA.toNat + (bandSet s0 buf n.toNat i.toNat).length ∧
    (List.range r.toNat).map (pairAt s' buf) =
      (List.range nA.toNat).map (pairAt s buf) ++ (bandSet s0 buf n.toNat i.toNat).map (fun t => (t.2.1, t.2.2)) := by
  rw [bandLoop] at h
  split at h
  · rename_i hge
    cases h
    rw [eq_of_ge' hge hi]
    unfold bandSet
    rw [List.drop_eq_nil_of_le (by simp)]
    exact ⟨hf0, by simp, by simp⟩
  · rename_i hlt
    have c1 : Scr.prices.toNat = 0 := rfl
    have c2 : Scr.confs.toNat = 64 := rfl
    have c3 : Scr.slots.toNat = 128 := rfl
    have c4 : Scr.aConfs.toNat = 192 := rfl
    have c5 : Scr.aSlots.toNat = 256 := rfl
    have hlt' := lt_of_not_ge' hlt
    have hi8 : i.toNat < 8 := by omega
    have hnA8 : nA.toNat < 8 := by omega
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    dsimp only at h
    have hlo : ∀ B : UInt64, B.toNat + 8 ≤ 192 → s.readU64 (buf + B) = s0.readU64 (buf + B) := fun B hB =>
      readU64_frame_off hf0 (by decide) (by omega) (Or.inr (by omega))
    have hhi : ∀ B : UInt64, 320 ≤ B.toNat → B.toNat + 8 ≤ 2 ^ 64 → s.readU64 (buf + B) = s0.readU64 (buf + B) :=
      fun B hB hB8 => readU64_frame_off hf0 (by decide) hB8 (Or.inl (by omega))
    have hxe := hlo (Scr.prices + slotOff i) (by rw [off_slot_toNat _ _ (by decide) hi8]; omega)
    have hxb : (s0.readU64 (buf + (Scr.prices + slotOff i))).toNat ≤ 1000000000000 := by
      have := hx i.toNat hlt'; rw [wAt_assoc, UInt64.ofNat_toNat] at this; exact this
    have hwv : withinU (s.readU64 (buf + Scr.band)) (s.readU64 (buf + Scr.med)) (s.readU64 (buf + (Scr.prices + slotOff i))) =
        PushFeedModel.within (s0.readU64 (buf + Scr.band)).toNat (s0.readU64 (buf + Scr.med)).toNat
          (wAt s0 (buf + Scr.prices) i.toNat) := by
      rw [hhi Scr.band (by decide) (by decide), hhi Scr.med (by decide) (by decide), hxe, withinU_eq _ _ _ hm hxb hb,
        wAt_assoc, UInt64.ofNat_toNat]
    rw [hwv] at h
    have hstep : bandSet s0 buf n.toNat i.toNat =
        if PushFeedModel.within (s0.readU64 (buf + Scr.band)).toNat (s0.readU64 (buf + Scr.med)).toNat
          (wAt s0 (buf + Scr.prices) i.toNat) = true
        then triAt s0 buf i.toNat :: bandSet s0 buf n.toNat (i.toNat + 1) else bandSet s0 buf n.toNat (i.toNat + 1) := by
      unfold bandSet; rw [range_map_drop_cons _ hlt', List.filter_cons]; rfl
    have hi1 := toNat_succ_of_lt hlt'
    split at h
    · rename_i hin
      rw [if_pos hin] at hstep
      replace h := SvmPeel.bind_loadU64_ok h
      replace h := SvmPeel.bind_storeU64_ok h
      replace h := SvmPeel.bind_loadU64_ok h
      replace h := SvmPeel.bind_storeU64_ok h
      have hnA1 : (nA + 1).toNat = nA.toNat + 1 := toNat_succ_of_lt (n := n) (by omega)
      have hw1 := frame_writeU64 s (buf + (Scr.aConfs + slotOff nA)) (s.readU64 (buf + (Scr.confs + slotOff i)))
      have hsl : (s.writeU64 (buf + (Scr.aConfs + slotOff nA)) (s.readU64 (buf + (Scr.confs + slotOff i)))).readU64
          (buf + (Scr.slots + slotOff i)) = s.readU64 (buf + (Scr.slots + slotOff i)) := by
        have e1 := off_slot_toNat Scr.aConfs nA (by decide) hnA8
        have e2 := off_slot_toNat Scr.slots i (by decide) hi8
        exact readU64_frame_off hw1 (by omega) (by omega) (Or.inr (by omega))
      rw [hsl] at h
      have hsub : ∀ (A' : UInt64) (x : Ptr), A'.toNat + 8 ≤ 320 → 192 ≤ A'.toNat →
          WSpan (buf + A') 8 x → WSpan (buf + Scr.aConfs) 128 x := fun A' x h1 h2 hx =>
        wspan_sub (by decide) (by omega) (by omega) hx
      have hf1 := Frame.trans (Frame.trans hf0 hw1)
        (frame_writeU64 _ (buf + (Scr.aSlots + slotOff nA)) (s.readU64 (buf + (Scr.slots + slotOff i))))
      have e1 := off_slot_toNat Scr.aConfs nA (by decide) hnA8
      have e2 := off_slot_toNat Scr.aSlots nA (by decide) hnA8
      replace hf1 := hf1.mono (fun x hx => by
        rcases hx with (hx | hx) | hx
        · exact hx
        · exact hsub _ x (by omega) (by omega) hx
        · exact hsub _ x (by omega) (by omega) hx)
      obtain ⟨hfr, hr, hl⟩ := bandLoop_ok buf s0 n (i + 1) (nA + 1) hn (by omega) (by omega) hm hb hx hf1 h
      refine ⟨hfr, ?_, ?_⟩
      · rw [hr, hnA1, hi1, hstep, List.length_cons]; omega
      · rw [hl, hnA1, hi1, hstep, List.range_succ, List.map_append, List.map_cons, List.append_assoc]
        congr 1
        · apply List.map_congr_left
          intro j hj
          have hj' := List.mem_range.mp hj
          unfold pairAt
          rw [wAt_writeU64_other _ _ _ _ _ _ _ (by decide) (by decide) (by omega) hnA8 (by omega),
            wAt_writeU64_other _ _ _ _ _ _ _ (by decide) (by decide) (by omega) hnA8 (by omega),
            wAt_writeU64_other _ _ _ _ _ _ _ (by decide) (by decide) (by omega) hnA8 (by omega),
            wAt_writeU64_other _ _ _ _ _ _ _ (by decide) (by decide) (by omega) hnA8 (by omega)]
        · rw [List.map_cons]
          unfold pairAt triAt
          rw [wAt_writeU64_other _ _ _ _ _ _ _ (by decide) (by decide) (by omega) hnA8 (by omega),
            wAt_writeU64_same, wAt_writeU64_same,
            hlo _ (by rw [off_slot_toNat _ _ (by decide) hi8]; omega),
            hlo _ (by rw [off_slot_toNat _ _ (by decide) hi8]; omega),
            wAt_assoc, wAt_assoc, UInt64.ofNat_toNat]
          simp only [wAt_assoc, UInt64.ofNat_toNat, List.map_nil, List.nil_append]
          rfl
    · rename_i hin
      rw [if_neg hin] at hstep
      obtain ⟨hfr, hr, hl⟩ := bandLoop_ok buf s0 n (i + 1) nA hn (by omega) (by omega) hm hb hx hf0 h
      refine ⟨hfr, ?_, ?_⟩
      · rw [hr, hi1, hstep]
      · rw [hl, hi1, hstep]
termination_by (n - i).toNat
decreasing_by all_goals (apply loop_dec; assumption)

/-! ## L5 `aggregateFeed_refines` -/

section L5
open Companions.PushFeedModel (freshPosts counts aggregate lowerMedian kthNewest)

theorem wspan_disj {a b : UInt64} {n m : Nat} (hab : a.toNat + n ≤ b.toNat) (hb : b.toNat + m ≤ 2 ^ 64) :
    ∀ x, WSpan a n x → ¬ WSpan b m x := by
  intro x h1 h2
  unfold WSpan at h1 h2
  have := x.toNat_lt; have := a.toNat_lt; have := b.toNat_lt
  omega

theorem keysView_frame {sd : Ptr} {s s' : SvmState} {W : Ptr → Prop} (hf : Frame s s' W) (hW : ∀ x, W x → ¬ WSpan sd 640 x) :
    keysView s' sd = keysView s sd := by
  unfold keysView; congr 1; funext i; unfold keyView
  rw [keyEnt_read8 hf hW _ _ (by decide), keyEnt_read64 hf hW _ _ (by decide), keyEnt_read32 hf hW _ _ (by decide)]

theorem postsView_frame {fd : Ptr} {s s' : SvmState} {W : Ptr → Prop} (hf : Frame s s' W) (hW : ∀ x, W x → ¬ WSpan fd 512 x)
    (hon : Nat → Bool) : postsView s' fd hon = postsView s fd hon := by
  unfold postsView; congr 1; funext i; unfold postView
  rw [postEnt_read64 hf hW _ PostOff.price (by decide), postEnt_read64 hf hW _ PostOff.conf (by decide),
    postEnt_read64 hf hW _ PostOff.pubTime (by decide), postEnt_read64 hf hW _ PostOff.postSlot (by decide),
    postEnt_read32 hf hW _ _ (by decide)]

theorem paramsView_frame {sd : Ptr} {s s' : SvmState} {W : Ptr → Prop} (hf : Frame s s' W) (hW : ∀ x, W x → ¬ WSpan sd 640 x) :
    paramsView s' sd = paramsView s sd := by
  unfold paramsView
  rw [par_read64 hf hW ParOff.k (by decide), par_read64 hf hW ParOff.bandBps (by decide),
    par_read64 hf hW ParOff.confCapBps (by decide), par_read64 hf hW ParOff.maxAgeSlots (by decide),
    par_read64 hf hW ParOff.maxAgeSecs (by decide)]

theorem freshPosts_length_le (p : PushFeedModel.Params) (now : PushFeedModel.Now) (ks : List PushFeedModel.KeyEnt)
    (ps : List PushFeedModel.Post) : (freshPosts p now ks ps).length ≤ ks.length := by
  unfold freshPosts
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_zip]; exact Nat.min_le_left _ _)

theorem freshPosts_price_le (p : PushFeedModel.Params) (now : PushFeedModel.Now) (ks : List PushFeedModel.KeyEnt)
    (ps : List PushFeedModel.Post) : ∀ q ∈ freshPosts p now ks ps, q.price ≤ PushFeedModel.MAX_PRICE := by
  intro q hq
  unfold freshPosts at hq
  obtain ⟨kp, hkp, rfl⟩ := List.mem_map.mp hq
  have hc := (List.mem_filter.mp hkp).2
  unfold counts at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hc.1.2

theorem lowerMedian_mem (xs : List Nat) (h : xs ≠ []) : lowerMedian xs ∈ xs := (PushFeedModel.lowerMedian_spec xs h).1

theorem listAt_of_tri {s : SvmState} {buf : Ptr} {n : Nat} {L : List PushFeedModel.Post}
    (h : (List.range n).map (triAt s buf) = L.map triOf) : listAt s (buf + Scr.prices) n = L.map (·.price) := by
  have : listAt s (buf + Scr.prices) n = ((List.range n).map (triAt s buf)).map Prod.fst := by
    unfold listAt; rw [List.map_map]; rfl
  rw [this, h, List.map_map]; rfl

theorem listAt_of_pair {s : SvmState} {buf : Ptr} {n : Nat} {L : List PushFeedModel.Post}
    (h : (List.range n).map (pairAt s buf) = (L.map triOf).map (fun t => (t.2.1, t.2.2))) :
    listAt s (buf + Scr.aConfs) n = L.map (·.conf) ∧ listAt s (buf + Scr.aSlots) n = L.map (·.postSlot) := by
  constructor
  · have : listAt s (buf + Scr.aConfs) n = ((List.range n).map (pairAt s buf)).map Prod.fst := by
      unfold listAt; rw [List.map_map]; rfl
    rw [this, h, List.map_map, List.map_map]; rfl
  · have : listAt s (buf + Scr.aSlots) n = ((List.range n).map (pairAt s buf)).map Prod.snd := by
      unfold listAt; rw [List.map_map]; rfl
    rw [this, h, List.map_map, List.map_map]; rfl

theorem Frame.trans' {s1 s2 s3 : SvmState} {W : Ptr → Prop} (h1 : Frame s1 s2 W) (h2 : Frame s2 s3 W) : Frame s1 s3 W :=
  (h1.trans h2).mono (fun _ hx => hx.elim id id)

theorem wspan_mono {a x : UInt64} {n n' : Nat} (hn : n ≤ n') (h : WSpan a n x) : WSpan a n' x := by
  unfold WSpan at *; omega

theorem frame_buf_write (s : SvmState) (buf A v : UInt64) (hA : A.toNat + 8 ≤ 352) :
    Frame s (s.writeU64 (buf + A) v) (WSpan buf 352) :=
  (frame_writeU64 _ _ _).mono fun x hx => wspan_sub0 (by decide) hA hx

theorem slotOff_le (x : UInt64) : (slotOff x).toNat ≤ 56 := by
  have := and7_lt x
  unfold slotOff; rw [UInt64.toNat_mul]
  have : (8 : UInt64).toNat = 8 := rfl
  rw [this, Nat.mod_eq_of_lt (by omega)]; omega

/-- A scratch-array word is unchanged by a frame on a disjoint part of the scratch. -/
theorem wAt_frame {s s' : SvmState} {buf A B : UInt64} {n : Nat} (hf : Frame s s' (WSpan (buf + A) n))
    (hA : A.toNat + n ≤ 2 ^ 64) (hB : B.toNat ≤ 344) (hd : A.toNat + n ≤ B.toNat ∨ B.toNat + 64 ≤ A.toNat) (j : Nat) :
    wAt s' (buf + B) j = wAt s (buf + B) j := by
  rw [wAt_assoc, wAt_assoc]
  have h1 := slotOff_le (UInt64.ofNat j)
  have h2 : (B + slotOff (UInt64.ofNat j)).toNat = B.toNat + (slotOff (UInt64.ofNat j)).toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [readU64_frame_off hf hA (by omega) (by omega)]

theorem listAt_mem {s : SvmState} {arr : Ptr} {n j : Nat} (hj : j < n) : wAt s arr j ∈ listAt s arr n :=
  List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩

/-- The six FEED-account stores at the end of `aggregateFeed` (price, conf, publishSlot, lastAggSlot, aggTime, aggCount + 1). -/
def fdStores (σ : SvmState) (fd m c p ns nt : UInt64) : SvmState :=
  let t4 := ((((σ.writeU64 (fd + Percolator.OracleAdapter.FeedOff.price) m).writeU64 (fd + Percolator.OracleAdapter.FeedOff.conf) c).writeU64
    (fd + Percolator.OracleAdapter.FeedOff.publishSlot) p).writeU64 (fd + FeedOff.lastAggSlot) ns).writeU64 (fd + FeedOff.aggTime) nt
  t4.writeU64 (fd + FeedOff.aggCount) (t4.readU64 (fd + FeedOff.aggCount) + 1)

theorem fdStores_price (σ : SvmState) (fd m c p ns nt : UInt64) :
    (fdStores σ fd m c p ns nt).readU64 (fd + Percolator.OracleAdapter.FeedOff.price) = m := by
  unfold fdStores; dsimp only
  rw [readU64_frame_off (frame_writeU64 _ _ _) (by decide) (by decide) (Or.inr (by decide)),
    readU64_frame_off (frame_writeU64 _ _ _) (by decide) (by decide) (Or.inr (by decide)),
    readU64_frame_off (frame_writeU64 _ _ _) (by decide) (by decide) (Or.inr (by decide)),
    readU64_frame_off (frame_writeU64 _ _ _) (by decide) (by decide) (Or.inr (by decide)),
    readU64_frame_off (frame_writeU64 _ _ _) (by decide) (by decide) (Or.inr (by decide))]
  exact SvmState.readU64_writeU64_same _ _ _

theorem fdStores_conf (σ : SvmState) (fd m c p ns nt : UInt64) :
    (fdStores σ fd m c p ns nt).readU64 (fd + Percolator.OracleAdapter.FeedOff.conf) = c := by
  unfold fdStores; dsimp only
  rw [readU64_frame_off (frame_writeU64 _ _ _) (by decide) (by decide) (Or.inr (by decide)),
    readU64_frame_off (frame_writeU64 _ _ _) (by decide) (by decide) (Or.inr (by decide)),
    readU64_frame_off (frame_writeU64 _ _ _) (by decide) (by decide) (Or.inr (by decide)),
    readU64_frame_off (frame_writeU64 _ _ _) (by decide) (by decide) (Or.inr (by decide))]
  exact SvmState.readU64_writeU64_same _ _ _

theorem fdStores_pub (σ : SvmState) (fd m c p ns nt : UInt64) :
    (fdStores σ fd m c p ns nt).readU64 (fd + Percolator.OracleAdapter.FeedOff.publishSlot) = p := by
  unfold fdStores; dsimp only
  rw [readU64_frame_off (frame_writeU64 _ _ _) (by decide) (by decide) (Or.inr (by decide)),
    readU64_frame_off (frame_writeU64 _ _ _) (by decide) (by decide) (Or.inr (by decide)),
    readU64_frame_off (frame_writeU64 _ _ _) (by decide) (by decide) (Or.inr (by decide))]
  exact SvmState.readU64_writeU64_same _ _ _

theorem fdStores_agg (σ : SvmState) (fd m c p ns nt : UInt64) :
    (fdStores σ fd m c p ns nt).readU64 (fd + FeedOff.lastAggSlot) = ns := by
  unfold fdStores; dsimp only
  rw [readU64_frame_off (frame_writeU64 _ _ _) (by decide) (by decide) (Or.inr (by decide)),
    readU64_frame_off (frame_writeU64 _ _ _) (by decide) (by decide) (Or.inr (by decide))]
  exact SvmState.readU64_writeU64_same _ _ _

theorem fdStores_time (σ : SvmState) (fd m c p ns nt : UInt64) :
    (fdStores σ fd m c p ns nt).readU64 (fd + FeedOff.aggTime) = nt := by
  unfold fdStores; dsimp only
  rw [readU64_frame_off (frame_writeU64 _ _ _) (by decide) (by decide) (Or.inl (by decide))]
  exact SvmState.readU64_writeU64_same _ _ _

theorem fdStores_frame (σ : SvmState) (fd m c p ns nt : UInt64) :
    Frame σ (fdStores σ fd m c p ns nt)
      (fun x => WSpan (fd + Percolator.OracleAdapter.FeedOff.price) 24 x ∨ WSpan (fd + FeedOff.lastAggSlot) 16 x ∨ WSpan (fd + FeedOff.aggTime) 8 x) := by
  unfold fdStores; dsimp only
  have e8 : Percolator.OracleAdapter.FeedOff.price.toNat = 8 := rfl
  have e104 : FeedOff.lastAggSlot.toNat = 104 := rfl
  have hA : ∀ (A : UInt64) (x : Ptr), 8 ≤ A.toNat → A.toNat + 8 ≤ 32 → WSpan (fd + A) 8 x →
      WSpan (fd + Percolator.OracleAdapter.FeedOff.price) 24 x ∨ WSpan (fd + FeedOff.lastAggSlot) 16 x ∨ WSpan (fd + FeedOff.aggTime) 8 x :=
    fun A x h1 h2 hx => Or.inl (wspan_sub (by decide) (by omega) (by omega) hx)
  have hB : ∀ (A : UInt64) (x : Ptr), 104 ≤ A.toNat → A.toNat + 8 ≤ 120 → WSpan (fd + A) 8 x →
      WSpan (fd + Percolator.OracleAdapter.FeedOff.price) 24 x ∨ WSpan (fd + FeedOff.lastAggSlot) 16 x ∨ WSpan (fd + FeedOff.aggTime) 8 x :=
    fun A x h1 h2 hx => Or.inr (Or.inl (wspan_sub (by decide) (by omega) (by omega) hx))
  refine Frame.trans' ?_ ((frame_writeU64 _ _ _).mono fun x hx => hB _ x (by decide) (by decide) hx)
  refine Frame.trans' ?_ ((frame_writeU64 _ _ _).mono fun x hx => Or.inr (Or.inr hx))
  refine Frame.trans' ?_ ((frame_writeU64 _ _ _).mono fun x hx => hB _ x (by decide) (by decide) hx)
  refine Frame.trans' ?_ ((frame_writeU64 _ _ _).mono fun x hx => hA _ x (by decide) (by decide) hx)
  refine Frame.trans' ?_ ((frame_writeU64 _ _ _).mono fun x hx => hA _ x (by decide) (by decide) hx)
  exact (frame_writeU64 _ _ _).mono fun x hx => hA _ x (by decide) (by decide) hx

/-- **L5 (`aggregateFeed_refines`)**: a run of `aggregateFeed sd fd nowSlot nowTs price` from `s` that succeeds with result `r`
    either returns 1 and leaves the FEED words (price, conf, publishSlot) at `fd` equal to the model's `agree` of the
    memory views in `s` (live params, the 8 key entries, the 8 post slots, `now = (nowSlot, nowTs)`, prevSlot = the old
    publishSlot word, the price just posted), which is `some`, with lastAggSlot the same slot and aggTime the clock; or returns 0, the
    model's `agree` is `none`, and only the 352-byte scratch below `s.stackSp` changed (so every word of the feed is unchanged). In both
    cases only the scratch, `fd + [8, 32)`, `fd + [104, 120)` (lastAggSlot, aggCount) and `fd + [536, 544)` (aggTime) can change.
    Hypotheses: the scratch fits below `s.stackSp` and lies below the set data `sd` (640 B) and the feed data `fd` (512 B), neither of
    which wraps (sBPF memory map: stack frames are below the input region); `bandBps, confCapBps ≤ 1e4` in `s` (canon, checked by
    `requireCanon` whenever params are written); the posted price is in range (`skipCode`). -/
theorem aggregateFeed_refines (sd fd : Ptr) (nowSlot nowTs price : UInt64) (hon : Nat → Bool) {r : UInt64} {s t : SvmState}
    (hsp : 352 ≤ s.stackSp.toNat) (hS : s.stackSp.toNat ≤ sd.toNat) (hS' : sd.toNat + 640 ≤ 2 ^ 64)
    (hF : s.stackSp.toNat ≤ fd.toNat) (hF' : fd.toNat + 512 ≤ 2 ^ 64)
    (hcap : (s.readU64 (sd + (SetOff.params + ParOff.confCapBps))).toNat ≤ 10000)
    (hband : (s.readU64 (sd + (SetOff.params + ParOff.bandBps))).toNat ≤ 10000)
    (hpr : price.toNat ≤ 1000000000000)
    (h : aggregateFeed sd fd nowSlot nowTs price s = .ok r t) :
    Frame s t (fun x => WSpan (s.stackSp - 352) 352 x ∨ WSpan (fd + Percolator.OracleAdapter.FeedOff.price) 24 x ∨
      WSpan (fd + FeedOff.lastAggSlot) 16 x ∨ WSpan (fd + FeedOff.aggTime) 8 x) ∧
    ((r = 1 ∧ PushFeedModel.agree (paramsView s sd) { slot := nowSlot.toNat, ts := nowTs.toNat } (keysView s sd) (postsView s fd hon)
          (s.readU64 (fd + Percolator.OracleAdapter.FeedOff.publishSlot)).toNat price.toNat =
        some ((t.readU64 (fd + Percolator.OracleAdapter.FeedOff.price)).toNat,
          (t.readU64 (fd + Percolator.OracleAdapter.FeedOff.conf)).toNat,
          (t.readU64 (fd + Percolator.OracleAdapter.FeedOff.publishSlot)).toNat) ∧
        t.readU64 (fd + FeedOff.lastAggSlot) = t.readU64 (fd + Percolator.OracleAdapter.FeedOff.publishSlot) ∧
        t.readU64 (fd + FeedOff.aggTime) = nowTs) ∨
     (r = 0 ∧ PushFeedModel.agree (paramsView s sd) { slot := nowSlot.toNat, ts := nowTs.toNat } (keysView s sd) (postsView s fd hon)
          (s.readU64 (fd + Percolator.OracleAdapter.FeedOff.publishSlot)).toNat price.toNat = none ∧
        Frame s t (WSpan (s.stackSp - 352) 352) ∧
        t.readU64 (fd + Percolator.OracleAdapter.FeedOff.price) = s.readU64 (fd + Percolator.OracleAdapter.FeedOff.price) ∧
        t.readU64 (fd + Percolator.OracleAdapter.FeedOff.conf) = s.readU64 (fd + Percolator.OracleAdapter.FeedOff.conf) ∧
        t.readU64 (fd + Percolator.OracleAdapter.FeedOff.publishSlot) =
          s.readU64 (fd + Percolator.OracleAdapter.FeedOff.publishSlot))) := by
  unfold aggregateFeed at h
  obtain ⟨buf, s1, hsa, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hbuf, hs1⟩ := (stackAlloc_ok_iff _ _ _ _).mp hsa
  have hal : ((Scr.size + 7) &&& 0xFFFFFFFFFFFFFFF8) = 352 := by decide
  rw [hal] at hbuf
  have hm1 : s1.mem = s.mem := by rw [hs1]
  clear hs1 hsa
  rw [← hbuf]
  have hbufN : buf.toNat + 352 = s.stackSp.toNat := by
    rw [hbuf, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]
    have : (352 : UInt64).toNat = 352 := rfl
    omega
  have hdS : ∀ x, WSpan buf 352 x → ¬ WSpan sd 640 x := wspan_disj (by omega) hS'
  have hdF : ∀ x, WSpan buf 352 x → ¬ WSpan fd 512 x := wspan_disj (by omega) hF'
  have hdis : ∀ x, WSpan buf 192 x → ¬ WSpan sd 640 x ∧ ¬ WSpan fd 512 x := fun x hx =>
    ⟨hdS x (wspan_mono (by decide) hx), hdF x (wspan_mono (by decide) hx)⟩
  have c1 : Scr.prices.toNat = 0 := rfl
  have c2 : Scr.confs.toNat = 64 := rfl
  have c3 : Scr.slots.toNat = 128 := rfl
  have c4 : Scr.aConfs.toNat = 192 := rfl
  have c5 : Scr.aSlots.toNat = 256 := rfl
  have c6 : Scr.med.toNat = 336 := rfl
  have c7 : Scr.band.toNat = 344 := rfl
  have h00 : (0 : UInt64).toNat = 0 := rfl
  -- k, the two context stores, collectLoop
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨hk8, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_storeU64_ok h
  replace h := SvmPeel.bind_storeU64_ok h
  obtain ⟨nF, s3, hcl, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  rw [readU64_of_mem_eq hm1] at h hk8
  generalize hk : s.readU64 (sd + (SetOff.params + ParOff.k)) = k at h hk8
  have hpk : (paramsView s sd).k = k.toNat := by rw [← hk]; rfl
  have f01 : Frame s s1 (WSpan buf 352) := Frame.of_eq hm1 _
  have f02 := Frame.trans' (Frame.trans' f01 (frame_buf_write s1 buf Scr.nowSlot nowSlot (by decide)))
    (frame_buf_write _ buf Scr.nowTs nowTs (by decide))
  have hNs : ((s1.writeU64 (buf + Scr.nowSlot) nowSlot).writeU64 (buf + Scr.nowTs) nowTs).readU64 (buf + Scr.nowSlot) =
      nowSlot := by
    rw [readU64_frame_off (frame_writeU64 _ _ _) (by decide) (by decide) (Or.inr (by decide))]
    exact SvmState.readU64_writeU64_same _ _ _
  have hNt : ((s1.writeU64 (buf + Scr.nowSlot) nowSlot).writeU64 (buf + Scr.nowTs) nowTs).readU64 (buf + Scr.nowTs) =
      nowTs := SvmState.readU64_writeU64_same _ _ _
  have hcap2 := hcap
  rw [← par_read64 f02 hdS ParOff.confCapBps (by decide)] at hcap2
  obtain ⟨hf23, hnF, htri⟩ := collectLoop_ok sd fd buf hon _ 0 0 (by decide) (by decide) hcap2 hdis (Frame.refl _ _) hcl
  have hcoll : collected ((s1.writeU64 (buf + Scr.nowSlot) nowSlot).writeU64 (buf + Scr.nowTs) nowTs) sd fd buf hon 0 =
      freshPosts (paramsView s sd) { slot := nowSlot.toNat, ts := nowTs.toNat } (keysView s sd) (postsView s fd hon) := by
    unfold collected
    rw [hNs, hNt, paramsView_frame f02 hdS, keysView_frame f02 hdS, postsView_frame f02 hdF, List.drop_zero, List.drop_zero]
  rw [h00, hcoll] at hnF htri
  rw [List.range_zero, List.map_nil, List.nil_append] at htri
  rw [Nat.zero_add] at hnF
  generalize hFd : freshPosts (paramsView s sd) { slot := nowSlot.toNat, ts := nowTs.toNat } (keysView s sd)
    (postsView s fd hon) = F at hnF htri
  have hF8 : F.length ≤ 8 := by
    rw [← hFd]; exact Nat.le_trans (freshPosts_length_le _ _ _ _) (by simp [keysView])
  have hFp : ∀ q ∈ F, q.price ≤ PushFeedModel.MAX_PRICE := by rw [← hFd]; exact freshPosts_price_le _ _ _ _
  have f03 : Frame s s3 (WSpan buf 352) := Frame.trans' f02 (hf23.mono fun x hx => wspan_mono (by decide) hx)
  have hkeep : ∀ {s' : SvmState}, Frame s s' (WSpan buf 352) → ∀ B : UInt64, B.toNat + 8 ≤ 512 →
      s'.readU64 (fd + B) = s.readU64 (fd + B) := fun hf B hB => readU64_cross hf hdF hB
  have hzero : ∀ {s' : SvmState}, Frame s s' (WSpan buf 352) →
      Frame s s' (fun x => WSpan buf 352 x ∨ WSpan (fd + Percolator.OracleAdapter.FeedOff.price) 24 x ∨
        WSpan (fd + FeedOff.lastAggSlot) 16 x ∨ WSpan (fd + FeedOff.aggTime) 8 x) := fun hf => hf.mono fun x hx => Or.inl hx
  have hnone : ∀ {s' : SvmState}, Frame s s' (WSpan buf 352) →
      Frame s s' (WSpan buf 352) ∧
        s'.readU64 (fd + Percolator.OracleAdapter.FeedOff.price) = s.readU64 (fd + Percolator.OracleAdapter.FeedOff.price) ∧
        s'.readU64 (fd + Percolator.OracleAdapter.FeedOff.conf) = s.readU64 (fd + Percolator.OracleAdapter.FeedOff.conf) ∧
        s'.readU64 (fd + Percolator.OracleAdapter.FeedOff.publishSlot) =
          s.readU64 (fd + Percolator.OracleAdapter.FeedOff.publishSlot) := fun hf =>
    ⟨hf, hkeep hf _ (by decide), hkeep hf _ (by decide), hkeep hf _ (by decide)⟩
  unfold PushFeedModel.agree aggregate
  rw [hFd]
  dsimp only
  split at h
  · -- k = 0
    rename_i hk0
    cases h
    have hk0' : k.toNat = 0 := by rw [beq_iff_eq.mp hk0]; rfl
    refine ⟨hzero f03, Or.inr ⟨rfl, ?_, hnone f03⟩⟩
    rw [if_pos (Or.inr (by rw [hpk, hk0']))]
  · rename_i hk0
    have hk0' : k.toNat ≠ 0 := fun e => hk0 (beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [e]; rfl)))
    split at h
    · -- nF < k
      rename_i hlt
      cases h
      refine ⟨hzero f03, Or.inr ⟨rfl, ?_, hnone f03⟩⟩
      rw [if_pos (Or.inl (by rw [hpk, ← hnF]; exact UInt64.lt_iff_toNat_lt.mp hlt))]
    · rename_i hge
      have hge' : k.toNat ≤ nF.toNat := Nat.le_of_not_lt (fun x => hge (UInt64.lt_iff_toNat_lt.mpr x))
      rw [if_neg (by rw [hpk, ← hnF]; omega)]
      -- median of the counted prices
      obtain ⟨m, s4, hmed, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      obtain ⟨hs4, hm⟩ := lowerMedianU_ok _ nF (by omega) (by omega) hmed
      rw [hs4] at h
      rw [listAt_of_tri htri] at hm
      have hFne : F.map (·.price) ≠ [] := by
        intro e; have := congrArg List.length e; rw [List.length_map, List.length_nil] at this; omega
      have hmb : m.toNat ≤ 1000000000000 := by
        rw [hm]
        obtain ⟨q, hq, hqe⟩ := List.mem_map.mp (lowerMedian_mem _ hFne)
        rw [← hqe]; exact hFp q hq
      replace h := SvmPeel.bind_storeU64_ok h
      replace h := SvmPeel.bind_loadU64_ok h
      replace h := SvmPeel.bind_storeU64_ok h
      have f35 := frame_buf_write s3 buf Scr.med m (by decide)
      have hbandv : (s3.writeU64 (buf + Scr.med) m).readU64 (sd + (SetOff.params + ParOff.bandBps)) =
          s.readU64 (sd + (SetOff.params + ParOff.bandBps)) := par_read64 (Frame.trans' f03 f35) hdS _ (by decide)
      rw [hbandv] at h
      have hwin := withinU_eq (s.readU64 (sd + (SetOff.params + ParOff.bandBps))) m price hmb hpr hband
      have hpb : (paramsView s sd).bandBps = (s.readU64 (sd + (SetOff.params + ParOff.bandBps))).toNat := rfl
      split at h
      · -- the post is not one of those that agree
        rename_i hno
        cases h
        have f05 := Frame.trans' (Frame.trans' f03 f35) (frame_buf_write _ buf Scr.band
          (s.readU64 (sd + (SetOff.params + ParOff.bandBps))) (by decide))
        refine ⟨hzero f05, Or.inr ⟨rfl, ?_, hnone f05⟩⟩
        have hf : PushFeedModel.within (paramsView s sd).bandBps (lowerMedian (F.map (·.price))) price.toNat = false := by
          rw [hpb, ← hm, ← hwin]; simpa using hno
        split
        · rename_i r hr
          split at hr
          · cases hr
          · cases hr
            rw [if_neg (by rw [hf]; simp)]
        · rfl
      rename_i hin
      have hin' : PushFeedModel.within (paramsView s sd).bandBps (lowerMedian (F.map (·.price))) price.toNat = true := by
        rw [hpb, ← hm, ← hwin]; simpa using hin
      obtain ⟨nA, s7, hbl, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      have hw36 : Frame s3 ((s3.writeU64 (buf + Scr.med) m).writeU64 (buf + Scr.band)
          (s.readU64 (sd + (SetOff.params + ParOff.bandBps)))) (WSpan (buf + Scr.med) 16) :=
        Frame.trans' ((frame_writeU64 _ _ _).mono fun x hx => wspan_sub (by decide) (Nat.le_refl _) (by omega) hx)
          ((frame_writeU64 _ _ _).mono fun x hx => wspan_sub (by decide) (by omega) (by omega) hx)
      generalize hs6 : (s3.writeU64 (buf + Scr.med) m).writeU64 (buf + Scr.band)
          (s.readU64 (sd + (SetOff.params + ParOff.bandBps))) = s6 at hbl hw36
      have hmed6 : s6.readU64 (buf + Scr.med) = m := by
        rw [← hs6, readU64_frame_off (frame_writeU64 _ _ _) (by decide) (by decide) (Or.inr (by decide))]
        exact SvmState.readU64_writeU64_same _ _ _
      have hband6 : s6.readU64 (buf + Scr.band) = s.readU64 (sd + (SetOff.params + ParOff.bandBps)) := by
        rw [← hs6]; exact SvmState.readU64_writeU64_same _ _ _
      have htri6 : ∀ j, triAt s6 buf j = triAt s3 buf j := fun j => by
        unfold triAt
        rw [wAt_frame hw36 (by decide) (by decide) (Or.inr (by omega)), wAt_frame hw36 (by decide) (by decide) (Or.inr (by omega)),
          wAt_frame hw36 (by decide) (by decide) (Or.inr (by omega))]
      have hx6 : ∀ j, j < nF.toNat → wAt s6 (buf + Scr.prices) j ≤ 1000000000000 := fun j hj => by
        have e := (htri6 j)
        unfold triAt at e
        rw [(Prod.mk.inj e).1]
        have hmem := listAt_mem (s := s3) (arr := buf + Scr.prices) hj
        rw [listAt_of_tri htri] at hmem
        obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hmem
        rw [← hqe]; exact hFp q hq
      obtain ⟨hf67, hnA, hpair⟩ := bandLoop_ok buf s6 nF 0 0 (by omega) (by rw [h00]; exact Nat.zero_le _) (by decide)
        (by rw [hmed6]; exact hmb) (by rw [hband6]; exact hband) hx6 (Frame.refl _ _) hbl
      have hbs : bandSet s6 buf nF.toNat 0 =
          (F.filter (fun q => PushFeedModel.within (paramsView s sd).bandBps (lowerMedian (F.map (·.price))) q.price)).map triOf := by
        unfold bandSet
        rw [List.drop_zero, hband6, hmed6, hm]
        have : (List.range nF.toNat).map (triAt s6 buf) = F.map triOf := by
          rw [← htri]; exact List.map_congr_left (fun j _ => htri6 j)
        rw [this, List.filter_map]
        rfl
      rw [h00, hbs] at hnA hpair
      rw [Nat.zero_add] at hnA
      rw [List.range_zero, List.map_nil, List.nil_append] at hpair
      generalize hAd : F.filter (fun q => PushFeedModel.within (paramsView s sd).bandBps
        (lowerMedian (F.map (·.price))) q.price) = A at hnA hpair
      rw [List.length_map] at hnA
      have f06 : Frame s s6 (WSpan buf 352) := Frame.trans' f03 (hw36.mono fun x hx => wspan_sub0 (by decide) (by omega) hx)
      have f07 : Frame s s7 (WSpan buf 352) := Frame.trans' f06 (hf67.mono fun x hx => wspan_sub0 (by decide) (by omega) hx)
      have hA8 : A.length ≤ 8 := by rw [← hAd]; exact Nat.le_trans (List.length_filter_le _ _) hF8
      split at h
      · -- nA < k
        rename_i hlt
        cases h
        refine ⟨hzero f07, Or.inr ⟨rfl, ?_, hnone f07⟩⟩
        rw [if_pos (by rw [hpk, ← hnA]; exact UInt64.lt_iff_toNat_lt.mp hlt)]
      · rename_i hge2
        have hge2' : k.toNat ≤ nA.toNat := Nat.le_of_not_lt (fun x => hge2 (UInt64.lt_iff_toNat_lt.mpr x))
        rw [if_neg (by rw [hpk, ← hnA]; omega)]
        obtain ⟨hc1, hc2⟩ := listAt_of_pair hpair
        obtain ⟨c, s8, hcm, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
        obtain ⟨hs8, hc⟩ := lowerMedianU_ok _ nA (by omega) (by omega) hcm
        rw [hs8] at h
        rw [hc1] at hc
        obtain ⟨minS, s9, hmn, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
        obtain ⟨hs9, hmin⟩ := kthNewestU_ok _ nA k (by omega) (by omega) hge2' hmn
        rw [hs9] at h
        rw [hc2] at hmin
        replace h := SvmPeel.bind_loadU64_ok h
        have hprev := hkeep f07 Percolator.OracleAdapter.FeedOff.publishSlot (by decide)
        rw [hprev] at h
        dsimp only
        split at h
        · -- not newer than the last agreement
          rename_i hold
          cases h
          refine ⟨hzero f07, Or.inr ⟨rfl, ?_, hnone f07⟩⟩
          have := UInt64.le_iff_toNat_le.mp hold
          rw [if_neg (by rw [hpk, ← hmin]; omega)]
        rename_i hnew
        have hnew' : (s.readU64 (fd + Percolator.OracleAdapter.FeedOff.publishSlot)).toNat < minS.toNat :=
          Nat.lt_of_not_le (fun x => hnew (UInt64.le_iff_toNat_le.mpr x))
        replace h := SvmPeel.bind_storeU64_ok h
        replace h := SvmPeel.bind_storeU64_ok h
        replace h := SvmPeel.bind_storeU64_ok h
        replace h := SvmPeel.bind_storeU64_ok h
        replace h := SvmPeel.bind_storeU64_ok h
        replace h := SvmPeel.bind_loadU64_ok h
        replace h := SvmPeel.bind_storeU64_ok h
        have ht : t = fdStores s7 fd m c minS minS nowTs := by cases h; rfl
        have hr : r = 1 := by cases h; rfl
        subst ht hr
        rw [fdStores_price, fdStores_conf, fdStores_pub, fdStores_agg, fdStores_time]
        refine ⟨(Frame.trans f07 (fdStores_frame _ _ _ _ _ _ _)).mono fun x hx => hx, Or.inl ⟨rfl, ?_, rfl, rfl⟩⟩
        have e : max (s.readU64 (fd + Percolator.OracleAdapter.FeedOff.publishSlot)).toNat
            (kthNewest (paramsView s sd).k (A.map (·.postSlot))) = minS.toNat := by rw [hpk, ← hmin]; omega
        rw [e, if_pos ⟨hin', hnew'⟩, ← hm, ← hc]

/-- **A post outside the agreeing set changes nothing of the agreement**: if the posted price is not in the band of the price on which the
    others agree (or no `k` agree at all), `aggregateFeed` returns 0 and every word of the feed is what it was: price, confidence, slot,
    time, count, limited price and its slot. The same for a post that is no newer agreement. -/
theorem outsider_renews_nothing (sd fd : Ptr) (nowSlot nowTs price : UInt64) (hon : Nat → Bool) {r : UInt64} {s t : SvmState}
    (hsp : 352 ≤ s.stackSp.toNat) (hS : s.stackSp.toNat ≤ sd.toNat) (hS' : sd.toNat + 640 ≤ 2 ^ 64)
    (hF : s.stackSp.toNat ≤ fd.toNat) (hF' : fd.toNat + FeedOff.size.toNat ≤ 2 ^ 64)
    (hcap : (s.readU64 (sd + (SetOff.params + ParOff.confCapBps))).toNat ≤ 10000)
    (hband : (s.readU64 (sd + (SetOff.params + ParOff.bandBps))).toNat ≤ 10000)
    (hpr : price.toNat ≤ 1000000000000)
    (h : aggregateFeed sd fd nowSlot nowTs price s = .ok r t)
    (hout : ∀ m c x, aggregate (paramsView s sd) { slot := nowSlot.toNat, ts := nowTs.toNat } (keysView s sd) (postsView s fd hon)
        (s.readU64 (fd + Percolator.OracleAdapter.FeedOff.publishSlot)).toNat = some (m, c, x) →
      PushFeedModel.within (paramsView s sd).bandBps m price.toNat = false ∨
      x ≤ (s.readU64 (fd + Percolator.OracleAdapter.FeedOff.publishSlot)).toNat) :
    r = 0 ∧ ∀ B : UInt64, B.toNat + 8 ≤ FeedOff.size.toNat → t.readU64 (fd + B) = s.readU64 (fd + B) := by
  have hsz : FeedOff.size.toNat = 576 := rfl
  obtain ⟨-, h1 | h0⟩ := aggregateFeed_refines sd fd nowSlot nowTs price hon hsp hS hS' hF (by omega) hcap hband hpr h
  · obtain ⟨-, ha, -, -⟩ := h1
    obtain ⟨h2, h3, h4⟩ := PushFeedModel.agree_some _ _ _ _ _ _ _ ha
    rcases hout _ _ _ h2 with h5 | h5
    · simp only at h3; rw [h5] at h3; cases h3
    · simp only at h4; omega
  · obtain ⟨hr, -, hf, -⟩ := h0
    have e : (s.stackSp - 352).toNat = s.stackSp.toNat - 352 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]; rfl
    exact ⟨hr, fun B hB => readU64_cross hf (wspan_disj (by omega) hF') hB⟩

end L5

/-! ## H6 (PF5) `post_frame`: what a `Post` entry can write -/

section H6

theorem cntLeLoop_pure (arr : Ptr) (n v i acc : UInt64) : PureM (cntLeLoop arr n v i acc) := by
  rw [cntLeLoop]
  split
  · exact PureM.pure _
  · exact PureM.bind (inferInstance : PureOp (loadU64 arr (slotOff i))).pureM
      (fun x => cntLeLoop_pure arr n v (i + 1) _)
termination_by (n - i).toNat
decreasing_by all_goals (apply loop_dec; assumption)

theorem medLoop_pure (arr : Ptr) (n need i best : UInt64) : PureM (medLoop arr n need i best) := by
  rw [medLoop]
  split
  · exact PureM.pure _
  · exact PureM.bind (inferInstance : PureOp (loadU64 arr (slotOff i))).pureM
      (fun x => PureM.bind (cntLeLoop_pure arr n x 0 0) (fun c => medLoop_pure arr n need (i + 1) _))
termination_by (n - i).toNat
decreasing_by all_goals (apply loop_dec; assumption)

theorem lowerMedianU_pure (arr : Ptr) (n : UInt64) : PureM (lowerMedianU arr n) := medLoop_pure _ _ _ _ _

theorem kthNewestU_pure (arr : Ptr) (n k : UInt64) : PureM (kthNewestU arr n k) := medLoop_pure _ _ _ _ _

/-- A store into slot `m` (masked) of a scratch array at offset `A` (`A + 64 ≤ 192`, or `≤ 352`) stays in the scratch. -/
theorem frame_slot_write (s : SvmState) (buf A m v : UInt64) (K : Nat) (hK : K ≤ 352) (hA : A.toNat + 64 ≤ K) :
    Frame s (s.writeU64 (buf + (A + slotOff m)) v) (WSpan buf K) :=
  (frame_writeU64 _ _ _).mono fun x hx => wspan_sub0 (by omega) (by
    have := slotOff_le m
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) hx

/-- `collectLoop` writes only the first 192 scratch bytes (no hypotheses). -/
theorem collectLoop_frame (sd fd buf : Ptr) (i nF : UInt64) {r : UInt64} {s s' : SvmState}
    (h : collectLoop sd fd buf i nF s = .ok r s') : Frame s s' (WSpan buf 192) ∧ s'.stackSp = s.stackSp := by
  rw [collectLoop] at h
  split at h
  · cases h; exact ⟨Frame.refl _ _, rfl⟩
  · rename_i hlt
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU8_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU32_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU32_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    dsimp only at h
    split at h
    · replace h := SvmPeel.bind_storeU64_ok h
      replace h := SvmPeel.bind_storeU64_ok h
      replace h := SvmPeel.bind_storeU64_ok h
      obtain ⟨hf, hsp⟩ := collectLoop_frame sd fd buf (i + 1) _ h
      refine ⟨Frame.trans' (Frame.trans' (Frame.trans' (frame_slot_write _ _ _ _ _ 192 (by decide) (by decide))
        (frame_slot_write _ _ _ _ _ 192 (by decide) (by decide))) (frame_slot_write _ _ _ _ _ 192 (by decide) (by decide))) hf,
        by rw [hsp]; rfl⟩
    · exact collectLoop_frame sd fd buf (i + 1) _ h
termination_by (KEYS_MAX - i).toNat
decreasing_by all_goals (apply loop_dec; assumption)

/-- `bandLoop` writes only scratch bytes `[192, 320)` (no hypotheses). -/
theorem bandLoop_frame (buf : Ptr) (n i nA : UInt64) {r : UInt64} {s s' : SvmState}
    (h : bandLoop buf n i nA s = .ok r s') : Frame s s' (WSpan buf 352) ∧ s'.stackSp = s.stackSp := by
  rw [bandLoop] at h
  split at h
  · cases h; exact ⟨Frame.refl _ _, rfl⟩
  · rename_i hlt
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    dsimp only at h
    split at h
    · replace h := SvmPeel.bind_loadU64_ok h
      replace h := SvmPeel.bind_storeU64_ok h
      replace h := SvmPeel.bind_loadU64_ok h
      replace h := SvmPeel.bind_storeU64_ok h
      obtain ⟨hf, hsp⟩ := bandLoop_frame buf n (i + 1) _ h
      refine ⟨Frame.trans' (Frame.trans' (frame_slot_write _ _ _ _ _ 352 (by decide) (by decide))
        (frame_slot_write _ _ _ _ _ 352 (by decide) (by decide))) hf, by rw [hsp]; rfl⟩
    · exact bandLoop_frame buf n (i + 1) _ h
termination_by (n - i).toNat
decreasing_by all_goals (apply loop_dec; assumption)

/-- **`aggregateFeed_frame`** (no hypotheses): `aggregateFeed sd fd …` returns 0 or 1, moves the stack pointer down by
    its 352-byte scratch, and writes only that scratch, the FEED words `fd + [8, 32)`, `fd + [104, 120)` and `fd + [536, 544)`; when it returns 0,
    only the scratch. -/
theorem aggregateFeed_frame (sd fd nowSlot nowTs price : UInt64) {r : UInt64} {s t : SvmState}
    (h : aggregateFeed sd fd nowSlot nowTs price s = .ok r t) :
    Frame s t (fun x => WSpan (s.stackSp - 352) 352 x ∨ WSpan (fd + Percolator.OracleAdapter.FeedOff.price) 24 x ∨
      WSpan (fd + FeedOff.lastAggSlot) 16 x ∨ WSpan (fd + FeedOff.aggTime) 8 x) ∧ t.stackSp = s.stackSp - 352 ∧ ((r = 0 ∧ Frame s t (WSpan (s.stackSp - 352) 352)) ∨ r = 1) := by
  unfold aggregateFeed at h
  obtain ⟨buf, s1, hsa, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hbuf, hs1⟩ := (stackAlloc_ok_iff _ _ _ _).mp hsa
  have hal : ((Scr.size + 7) &&& 0xFFFFFFFFFFFFFFF8) = 352 := by decide
  rw [hal] at hbuf
  have hm1 : s1.mem = s.mem := by rw [hs1]
  have hsp1 : s1.stackSp = buf := by rw [hs1]
  clear hs1 hsa
  rw [← hbuf]
  have f01 : Frame s s1 (WSpan buf 352) := Frame.of_eq hm1 _
  have hW : ∀ {σ σ' : SvmState}, Frame σ σ' (WSpan buf 352) → Frame σ σ' (fun x => WSpan buf 352 x ∨
      WSpan (fd + Percolator.OracleAdapter.FeedOff.price) 24 x ∨ WSpan (fd + FeedOff.lastAggSlot) 16 x ∨ WSpan (fd + FeedOff.aggTime) 8 x) :=
    fun hf => hf.mono fun x hx => Or.inl hx
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨hk8, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_storeU64_ok h
  replace h := SvmPeel.bind_storeU64_ok h
  obtain ⟨nF, s3, hcl, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hf23, hsp3⟩ := collectLoop_frame sd fd buf 0 0 hcl
  have f03 : Frame s s3 (WSpan buf 352) := Frame.trans' (Frame.trans' (Frame.trans' f01
    (frame_buf_write _ buf Scr.nowSlot nowSlot (by decide))) (frame_buf_write _ buf Scr.nowTs nowTs (by decide)))
    (hf23.mono fun x hx => wspan_mono (by decide) hx)
  have hsp3' : s3.stackSp = buf := by rw [hsp3]; exact hsp1
  split at h
  · cases h; exact ⟨hW f03, hsp3', Or.inl ⟨rfl, f03⟩⟩
  · split at h
    · cases h; exact ⟨hW f03, hsp3', Or.inl ⟨rfl, f03⟩⟩
    · obtain ⟨m, s4, hmed, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      rw [lowerMedianU_pure _ _ _ _ _ hmed] at h
      replace h := SvmPeel.bind_storeU64_ok h
      replace h := SvmPeel.bind_loadU64_ok h
      generalize (s3.writeU64 (buf + Scr.med) m).readU64 (sd + (SetOff.params + ParOff.bandBps)) = bv at h
      replace h := SvmPeel.bind_storeU64_ok h
      split at h
      · cases h
        have f05 := Frame.trans' (Frame.trans' f03 (frame_buf_write _ buf Scr.med m (by decide))) (frame_buf_write _ buf Scr.band bv (by decide))
        exact ⟨hW f05, hsp3', Or.inl ⟨rfl, f05⟩⟩
      obtain ⟨nA, s7, hbl, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      obtain ⟨hf67, hsp7⟩ := bandLoop_frame buf _ 0 0 hbl
      have f07 : Frame s s7 (WSpan buf 352) := Frame.trans' (Frame.trans' (Frame.trans' f03
        (frame_buf_write _ buf Scr.med m (by decide))) (frame_buf_write _ buf Scr.band _ (by decide))) hf67
      have hsp7' : s7.stackSp = buf := by rw [hsp7]; exact hsp3'
      split at h
      · cases h; exact ⟨hW f07, hsp7', Or.inl ⟨rfl, f07⟩⟩
      · obtain ⟨c, s8, hcm, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
        rw [lowerMedianU_pure _ _ _ _ _ hcm] at h
        obtain ⟨minS, s9, hmn, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
        rw [kthNewestU_pure _ _ _ _ _ _ hmn] at h
        replace h := SvmPeel.bind_loadU64_ok h
        split at h
        · cases h; exact ⟨hW f07, hsp7', Or.inl ⟨rfl, f07⟩⟩
        replace h := SvmPeel.bind_storeU64_ok h
        replace h := SvmPeel.bind_storeU64_ok h
        replace h := SvmPeel.bind_storeU64_ok h
        replace h := SvmPeel.bind_storeU64_ok h
        replace h := SvmPeel.bind_storeU64_ok h
        replace h := SvmPeel.bind_loadU64_ok h
        replace h := SvmPeel.bind_storeU64_ok h
        have ht : t = fdStores s7 fd m c minS minS nowTs := by cases h; rfl
        have hr : r = 1 := by cases h; rfl
        subst ht hr
        refine ⟨(Frame.trans f07 (fdStores_frame _ _ _ _ _ _ _)).mono fun x hx => ?_, ?_, Or.inr rfl⟩
        · exact hx
        · unfold fdStores; exact hsp7'

theorem nonDup_ok' {a : AccountView} {u : Unit} {s t : SvmState}
    (h : Companions.PushFeed.requireNonDup a s = .ok u t) : s.readU8 a = 0xFF ∧ t = s := by
  unfold Companions.PushFeed.requireNonDup AccountView.requireNonDup at h
  replace h := SvmPeel.bind_rawLoadU8_ok h
  obtain ⟨h1, h2⟩ := (require_ok_iff ..).mp h
  simp only [beq_iff_eq] at h1
  exact ⟨h1, h2⟩

theorem writable_ok' {a : AccountView} {b : Bool} {s t : SvmState} (h : AccountView.isWritable a s = .ok b t) :
    b = (s.readU8 (a + ABI.accIsWritableOffset) != 0) ∧ t = s := by
  unfold AccountView.isWritable at h
  obtain ⟨b', s1, h1, h2⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := (rawLoadU8_ok_iff ..).mp h1
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h2
  exact ⟨rfl, rfl⟩

/-- The five stores of an accepted entry into post slot `p` (price, conf, pubTime, postSlot u64; gen u32) stay in `[p, p+36)`. -/
theorem frame_post_stores (σ : SvmState) (p a b c d : UInt64) (e : UInt32) :
    Frame σ (((((σ.writeU64 (p + PostOff.price) a).writeU64 (p + PostOff.conf) b).writeU64 (p + PostOff.pubTime) c).writeU64
      (p + PostOff.postSlot) d).writeU32 (p + PostOff.gen) e) (WSpan p 36) := by
  have hsub : ∀ (A : UInt64) (x : Ptr) (n : Nat), A.toNat + n ≤ 36 → WSpan (p + A) n x → WSpan p 36 x :=
    fun A x n hA hx => wspan_sub0 (by decide) hA hx
  exact Frame.trans' (Frame.trans' (Frame.trans' (Frame.trans'
    ((frame_writeU64 _ _ _).mono fun x hx => hsub _ x 8 (by decide) hx)
    ((frame_writeU64 _ _ _).mono fun x hx => hsub _ x 8 (by decide) hx))
    ((frame_writeU64 _ _ _).mono fun x hx => hsub _ x 8 (by decide) hx))
    ((frame_writeU64 _ _ _).mono fun x hx => hsub _ x 8 (by decide) hx))
    ((frame_writeU32 _ _ _).mono fun x hx => hsub _ x 4 (by decide) hx)

/-- The footprint of one Post entry on feed data `fd` by key `ki`: the stack scratch of `aggregateFeed`, post slot `ki`
    (price, conf, pubTime, postSlot, gen: 36 bytes), the raw words `fd + [8, 32)`, `lastAggSlot, aggCount`, `limPrice, limSlot` and `aggTime`. -/
def postFoot (sp fd ki : UInt64) (x : Ptr) : Prop :=
  WSpan (sp - 352) 352 x ∨ WSpan (postEnt fd ki) 36 x ∨ WSpan (fd + Percolator.OracleAdapter.FeedOff.price) 24 x ∨
    WSpan (fd + FeedOff.lastAggSlot) 16 x ∨ WSpan (fd + FeedOff.limPrice) 16 x ∨ WSpan (fd + FeedOff.aggTime) 8 x

/-- `limitFeed` writes the limited price and its slot, for the quorum price as `limRaw` takes it, exactly as `limitU` and `limitSlotU` say, and nothing else. -/
theorem limitFeed_ok {fd : Ptr} {now : UInt64} {s t : SvmState} (h : limitFeed fd now s = .ok () t) :
    t = (s.writeU64 (fd + FeedOff.limPrice) (limitU (s.readU64 (fd + FeedOff.limPrice))
          (limRaw (s.readU64 (fd + Percolator.OracleAdapter.FeedOff.price)))
          (if now > s.readU64 (fd + FeedOff.limSlot) then now - s.readU64 (fd + FeedOff.limSlot) else 0))).writeU64
        (fd + FeedOff.limSlot) (limitSlotU (s.readU64 (fd + FeedOff.limPrice)) (limRaw (s.readU64 (fd + Percolator.OracleAdapter.FeedOff.price)))
          (limitU (s.readU64 (fd + FeedOff.limPrice)) (limRaw (s.readU64 (fd + Percolator.OracleAdapter.FeedOff.price)))
            (if now > s.readU64 (fd + FeedOff.limSlot) then now - s.readU64 (fd + FeedOff.limSlot) else 0))
          (s.readU64 (fd + FeedOff.limSlot)) now) := by
  unfold limitFeed at h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_storeU64_ok h
  cases h; rfl

theorem limitFeed_frame {fd : Ptr} {now : UInt64} {s t : SvmState} (h : limitFeed fd now s = .ok () t) :
    Frame s t (WSpan (fd + FeedOff.limPrice) 16) ∧ t.stackSp = s.stackSp := by
  rw [limitFeed_ok h]
  refine ⟨Frame.trans' ((frame_writeU64 _ _ _).mono fun x hx => ?_) ((frame_writeU64 _ _ _).mono fun x hx => ?_), rfl⟩
  · exact wspan_mono (by decide) hx
  · exact wspan_sub (by decide) (by decide) (by decide) hx

/-- **H6 (PF5) fallback, `postOne_frame`**: a successful `postOne` for account `feed` (no hypotheses) found the feed
    non-duplicate, writable and passing `checkFeed` in `s`; it returns 0 or 1, leaves the stack pointer or moves it down
    by `aggregateFeed`'s 352-byte scratch, and changes no byte outside `postFoot s.stackSp (dataPtr feed) ki`:
    post slot `ki` of that feed, its FEED words (written only through `aggregateFeed`), its lastAggSlot / aggCount, limPrice / limSlot and aggTime, and
    the scratch below `s.stackSp`. When it returns 0 (the post was skipped, the feed is paused, or the post makes no new agreement), only
    that post slot and the scratch: price, slot, time, count and limit of the last agreement stay. -/
theorem postOne_frame {sd : Ptr} {set feed : AccountView} {progId ent : Ptr} {ki nowSlot nowTs keyGen w : UInt64}
    {s t : SvmState} (h : postOne sd set feed progId ent ki nowSlot nowTs keyGen s = .ok w t) :
    s.readU8 feed = 0xFF ∧ s.readU8 (feed + ABI.accIsWritableOffset) ≠ 0 ∧
    checkFeed feed set progId s = .ok (AccountView.dataPtr feed) s ∧
    Frame s t (postFoot s.stackSp (AccountView.dataPtr feed) ki) ∧
    (t.stackSp = s.stackSp ∨ t.stackSp = s.stackSp - 352) ∧
    ((w = 0 ∧ Frame s t (fun x => WSpan (s.stackSp - 352) 352 x ∨ WSpan (postEnt (AccountView.dataPtr feed) ki) 36 x)) ∨ w = 1) := by
  unfold postOne at h
  replace h := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨u, s1, hnd, h⟩ := h
  obtain ⟨hff, hs1⟩ := nonDup_ok' hnd
  subst s1
  replace h := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨b, s2, hwr, h⟩ := h
  obtain ⟨hb, hs2⟩ := writable_ok' hwr
  subst s2 hb
  replace h := SvmPeel.bind_require_ok h
  obtain ⟨hwb, h⟩ := h
  replace h := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨fd, s3, hcf, h⟩ := h
  obtain ⟨hfd, hs3, -⟩ := checkFeed_ok hcf
  subst s3 hfd
  have hw' : s.readU8 (feed + ABI.accIsWritableOffset) ≠ 0 := by simpa using hwb
  refine ⟨hff, hw', hcf, ?_⟩
  have hW1 : ∀ {σ : SvmState}, Frame s σ (WSpan (postEnt (AccountView.dataPtr feed) ki) 36) →
      Frame s σ (postFoot s.stackSp (AccountView.dataPtr feed) ki) :=
    fun hf => hf.mono fun x hx => Or.inr (Or.inl hx)
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU32_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU32_ok h
  replace h := SvmPeel.bind_loadU32_ok h
  dsimp only at h
  split at h
  · -- skipped entry: only a log
    obtain ⟨u, s4, hl, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨hm4, hsp4, -⟩ := log64_ok hl
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨Frame.of_eq hm4 _, Or.inl hsp4, Or.inl ⟨rfl, Frame.of_eq hm4 _⟩⟩
  · replace h := SvmPeel.bind_storeU64_ok h
    replace h := SvmPeel.bind_storeU64_ok h
    replace h := SvmPeel.bind_storeU64_ok h
    replace h := SvmPeel.bind_storeU64_ok h
    replace h := SvmPeel.bind_storeU32_ok h
    replace h := SvmPeel.bind_loadU8_ok h
    split at h
    · obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
      exact ⟨hW1 (frame_post_stores _ _ _ _ _ _ _), Or.inl rfl, Or.inl ⟨rfl, (frame_post_stores _ _ _ _ _ _ _).mono fun x hx => Or.inr hx⟩⟩
    · obtain ⟨w', s6, hag, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      obtain ⟨hf6, hsp6, hw6⟩ := aggregateFeed_frame _ _ _ _ _ hag
      have f6 : Frame s s6 (postFoot s.stackSp (AccountView.dataPtr feed) ki) :=
        (Frame.trans (frame_post_stores _ _ _ _ _ _ _) hf6).mono fun x hx => by
          rcases hx with hx | hx | hx | hx | hx
          · exact Or.inr (Or.inl hx)
          · exact Or.inl hx
          · exact Or.inr (Or.inr (Or.inl hx))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hx)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx))))
      split at h
      · rename_i hw1
        have hw1 : w' = 1 := beq_iff_eq.mp hw1
        replace h := SvmPeel.bind_loadU64_ok h
        obtain ⟨u0, s6b, hlf, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
        obtain ⟨hf6b, hsp6b⟩ := limitFeed_frame hlf
        have f6 := Frame.trans' f6 (hf6b.mono fun x hx => (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))) :
          postFoot s.stackSp (AccountView.dataPtr feed) ki x))
        have hsp6 := hsp6b.trans hsp6
        replace h := SvmPeel.bind_loadU64_ok h
        replace h := SvmPeel.bind_loadU64_ok h
        replace h := SvmPeel.bind_loadU64_ok h
        replace h := SvmPeel.bind_loadU64_ok h
        obtain ⟨u, s7, hl, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
        obtain ⟨hm7, hsp7, -⟩ := log64_ok hl
        obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
        exact ⟨Frame.trans' f6 (Frame.of_eq hm7 _), Or.inr (by rw [hsp7, hsp6]; rfl), Or.inr hw1⟩
      · obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
        refine ⟨f6, Or.inr (by rw [hsp6]; rfl), ?_⟩
        rcases hw6 with ⟨h0, hf0⟩ | h1
        · refine Or.inl ⟨h0, (Frame.trans (frame_post_stores _ _ _ _ _ _ _) hf0).mono fun x hx => ?_⟩
          rcases hx with hx | hx
          · exact Or.inr hx
          · exact Or.inl hx
        · exact Or.inr h1

end H6

/-! ## H6 full chain: feed cursor arithmetic (shared with the SetPause chain) -/

def FA (c0 : Ptr) (j : Nat) : Ptr := c0 + UInt64.ofNat (10912 * j)

/-- Bytes `[96, 128)` of the feeds `j < k` (data bytes `[8, 40)`: price, conf, publishSlot, magic2, version, paused). -/
def PW (c0 : Ptr) (k : Nat) (x : Ptr) : Prop := ∃ j, j < k ∧ WSpan (FA c0 j + 96) 32 x

theorem addr_norm (c0 : UInt64) (a : Nat) (o : UInt64) : c0 + UInt64.ofNat a + o = c0 + UInt64.ofNat (a + o.toNat) := by
  rw [u64_add_assoc, UInt64.ofNat_add, UInt64.ofNat_toNat]

theorem fa_off (c0 : UInt64) (j : Nat) (o : UInt64) : FA c0 j + o = c0 + UInt64.ofNat (10912 * j + o.toNat) :=
  addr_norm c0 _ o

theorem fa_data_off (c0 : UInt64) (j : Nat) (o : UInt64) :
    AccountView.dataPtr (FA c0 j) + o = c0 + UInt64.ofNat (10912 * j + 88 + o.toNat) := by
  unfold AccountView.dataPtr; rw [fa_off, addr_norm]; rfl

/-- Same-base disjointness: `c0 + B + c` (c < w) is outside the `n` bytes at `c0 + A` when `[A, A+n)` and `[B, B+w)` are
    disjoint (no wrap of the offsets; `c0` arbitrary). -/
theorem off_not_wspan {c0 c : UInt64} {A B n w : Nat} (hA : A + n < 2 ^ 64) (hB : B + w ≤ 2 ^ 64)
    (hd : A + n ≤ B ∨ B + w ≤ A) (hc : c.toNat < w) : ¬ WSpan (c0 + UInt64.ofNat A) n (c0 + UInt64.ofNat B + c) := by
  have eA : (UInt64.ofNat A).toNat = A := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  have eB : (UInt64.ofNat B).toNat = B := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  exact not_wspan_off (by rw [eA]; omega) (by rw [eB]; omega) (by rw [eA, eB]; omega)

theorem readU64_off {σ σ' : SvmState} {c0 : UInt64} {W : Ptr → Prop} {B : Nat} (hf : Frame σ σ' W)
    (hB : B + 8 ≤ 2 ^ 64) (hn : ∀ c : UInt64, c.toNat < 8 → ¬ W (c0 + UInt64.ofNat B + c)) :
    σ'.readU64 (c0 + UInt64.ofNat B) = σ.readU64 (c0 + UInt64.ofNat B) :=
  readU64_congr fun c hc => hf _ (hn c hc)
theorem readU32_off {σ σ' : SvmState} {c0 : UInt64} {W : Ptr → Prop} {B : Nat} (hf : Frame σ σ' W)
    (hB : B + 4 ≤ 2 ^ 64) (hn : ∀ c : UInt64, c.toNat < 4 → ¬ W (c0 + UInt64.ofNat B + c)) :
    σ'.readU32 (c0 + UInt64.ofNat B) = σ.readU32 (c0 + UInt64.ofNat B) :=
  readU32_congr fun c hc => hf _ (hn c hc)
theorem readU8_off {σ σ' : SvmState} {c0 : UInt64} {W : Ptr → Prop} {B : Nat} (hf : Frame σ σ' W)
    (hB : B + 1 ≤ 2 ^ 64) (hn : ∀ c : UInt64, c.toNat < 1 → ¬ W (c0 + UInt64.ofNat B + c)) :
    σ'.readU8 (c0 + UInt64.ofNat B) = σ.readU8 (c0 + UInt64.ofNat B) :=
  readU8_congr fun c hc => hf _ (hn c hc)

theorem fa_zero (c0 : Ptr) : FA c0 0 = c0 := by simp [FA]

theorem u64_ge_of_not_lt {n : UInt64} {K : Nat} (hK : K < 2 ^ 64) (h : ¬ n < UInt64.ofNat K) : K ≤ n.toNat := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at h; omega
theorem u64_lt_of_lt {n : UInt64} {K : Nat} (hK : K < 2 ^ 64) (h : n < UInt64.ofNat K) : n.toNat < K := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at h; omega


/-! ## H6 (PF5) `post_frame`: the whole `Post` handler (28-entry chain) -/

section H6b

/-- `getClock` writes only the 40 bytes below `s.stackSp` and moves the stack pointer down by 40. -/
theorem getClock_frame {r : UInt64 × UInt64} {s sc : SvmState} (h : Companions.PushFeed.getClock s = .ok r sc) :
    Frame s sc (WSpan (s.stackSp - 40) 40) ∧ sc.stackSp = s.stackSp - 40 := by
  unfold Companions.PushFeed.getClock Companions.OldOracle.getClockSlotAndTs at h
  obtain ⟨buf, s1, alloc, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hbuf, hs1⟩ := (stackAlloc_ok_iff ..).mp alloc
  have h40 : ((40 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  rw [h40] at hbuf
  obtain ⟨rc, s2, run, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hrc, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h
  subst hs1
  rw [← hbuf]
  unfold sysGetClock at run
  split at run
  · cases run; exact absurd hrc (by decide)
  · split at run
    · cases run
    · cases run
      have S : ∀ (A : UInt64) (x : Ptr), A.toNat + 8 ≤ 40 → WSpan (buf + A) 8 x → WSpan buf 40 x :=
        fun A x hA hx => wspan_sub0 (by decide) hA hx
      refine ⟨?_, rfl⟩
      refine Frame.trans' ?_ ((frame_writeU64 _ _ _).mono fun x hx => S _ x (by decide) hx)
      refine Frame.trans' ?_ ((frame_writeU64 _ _ _).mono fun x hx => S _ x (by decide) hx)
      refine Frame.trans' ?_ ((frame_writeU64 _ _ _).mono fun x hx => S _ x (by decide) hx)
      refine Frame.trans' ?_ ((frame_writeU64 _ _ _).mono fun x hx => S _ x (by decide) hx)
      refine Frame.trans' (Frame.of_eq rfl _) ((frame_writeU64 _ _ _).mono fun x hx => wspan_mono (by decide) hx)

/-- A span just below a stack pointer `σsp ≤ sp` (no wrap) lies below `sp`. -/
theorem stack_lt {σsp sp m x : UInt64} {n : Nat} (hmn : m.toNat = n) (h1 : n ≤ σsp.toNat) (h2 : σsp.toNat ≤ sp.toNat)
    (hx : WSpan (σsp - m) n x) : x.toNat < sp.toNat := by
  unfold WSpan at hx
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hmn] at hx
  have := x.toNat_lt
  omega

/-- What Post entry `j` (feed account `FA c0 j`, key `ki`) may write: post slot `ki` (36 B), the FEED words `[8, 32)` and
    lastAggSlot / aggCount, limPrice / limSlot and aggTime of that feed's data. -/
def feedFoot (c0 ki : UInt64) (j : Nat) (x : Ptr) : Prop :=
  WSpan (postEnt (AccountView.dataPtr (FA c0 j)) ki) 36 x ∨
  WSpan (AccountView.dataPtr (FA c0 j) + Percolator.OracleAdapter.FeedOff.price) 24 x ∨
  WSpan (AccountView.dataPtr (FA c0 j) + FeedOff.lastAggSlot) 16 x ∨
  WSpan (AccountView.dataPtr (FA c0 j) + FeedOff.limPrice) 16 x ∨
  WSpan (AccountView.dataPtr (FA c0 j) + FeedOff.aggTime) 8 x

/-- The Post footprint after `k` entries: stack memory below `sp`, and `feedFoot` of feeds `j < k`. -/
def PostW (sp c0 ki : UInt64) (k : Nat) (x : Ptr) : Prop := x.toNat < sp.toNat ∨ ∃ j, j < k ∧ feedFoot c0 ki j x

def PostInv (sp : UInt64) (s1 σ : SvmState) (c0 ki : UInt64) (k : Nat) : Prop :=
  Frame s1 σ (PostW sp c0 ki k) ∧ 352 * (28 - k) ≤ σ.stackSp.toNat ∧ σ.stackSp.toNat ≤ sp.toNat

theorem PostInv.zero (sp : UInt64) (s1 : SvmState) (c0 ki : UInt64) (h1 : 352 * 28 ≤ s1.stackSp.toNat)
    (h2 : s1.stackSp.toNat ≤ sp.toNat) : PostInv sp s1 s1 c0 ki 0 := ⟨Frame.refl _ _, h1, h2⟩

theorem postEnt_dp (c ki : UInt64) :
    postEnt (AccountView.dataPtr c) ki = c + (ABI.accDataOffset + (FeedOff.posts + (ki &&& 7) * PostOff.size)) := by
  unfold postEnt AccountView.dataPtr; simp only [u64_add_assoc]

theorem dp_add (c o : UInt64) : AccountView.dataPtr c + o = c + (ABI.accDataOffset + o) := by
  unfold AccountView.dataPtr; rw [u64_add_assoc]

/-- Every `feedFoot` byte of feed `j` is in that account's bytes `[96, 632)` (data bytes `[8, 544)`). -/
theorem feedFoot_sub {c0 ki : UInt64} {j : Nat} {x : Ptr} (hf : feedFoot c0 ki j x) : WSpan (FA c0 j + 96) 536 x := by
  have e88 : ABI.accDataOffset.toNat = 88 := rfl
  rcases hf with hx | hx | hx | hx | hx
  · rw [postEnt_dp] at hx
    have := and7_lt ki
    have hm : ((ki &&& 7) * PostOff.size).toNat = (ki &&& 7).toNat * 40 := by
      rw [UInt64.toNat_mul]; have : PostOff.size.toNat = 40 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]
    have h1 : (FeedOff.posts + (ki &&& 7) * PostOff.size).toNat = 120 + (ki &&& 7).toNat * 40 := by
      rw [UInt64.toNat_add, hm]; have : FeedOff.posts.toNat = 120 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]
    have e : (ABI.accDataOffset + (FeedOff.posts + (ki &&& 7) * PostOff.size)).toNat = 88 + (120 + (ki &&& 7).toNat * 40) := by
      rw [UInt64.toNat_add, e88, h1, Nat.mod_eq_of_lt (by omega)]
    have e96 : (96 : UInt64).toNat = 96 := rfl
    exact wspan_sub (by decide) (by rw [e, e96]; omega) (by rw [e, e96]; omega) hx
  · rw [dp_add] at hx
    exact wspan_sub (by decide) (by decide) (by decide) hx
  · rw [dp_add] at hx
    exact wspan_sub (by decide) (by decide) (by decide) hx
  · rw [dp_add] at hx
    exact wspan_sub (by decide) (by decide) (by decide) hx
  · rw [dp_add] at hx
    exact wspan_sub (by decide) (by decide) (by decide) hx

/-- Header bytes `[B, B + w)` of feed `k` (`B ≥ 10912 k`, `B + w ≤ 10912 k + 88`) are outside the footprint after entry `k`,
    when the feeds lie at or above `sp` and do not wrap. -/
theorem not_postW_header {sp c0 ki : UInt64} {k B w : Nat} (hk : k < 28) (hlo : sp.toNat ≤ c0.toNat)
    (hhi : c0.toNat + 10912 * 30 ≤ 2 ^ 64) (hB1 : 10912 * k ≤ B) (hB2 : B + w ≤ 10912 * k + 88) :
    ∀ c : UInt64, c.toNat < w → ¬ PostW sp c0 ki (k + 1) (c0 + UInt64.ofNat B + c) := by
  intro c hc hP
  have eB : (UInt64.ofNat B).toNat = B := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  rcases hP with hlt | ⟨j, hj, hf⟩
  · rw [UInt64.toNat_add, UInt64.toNat_add, eB] at hlt
    have := c0.toNat_lt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hlt
    omega
  · have hw := feedFoot_sub hf
    rw [fa_off] at hw
    have e96 : (96 : UInt64).toNat = 96 := rfl
    rw [e96] at hw
    exact off_not_wspan (A := 10912 * j + 96) (n := 536) (by omega) (by omega)
      (by rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)) hc hw

theorem accDataLen_toNat' : ABI.accDataLenOffset.toNat = 80 := rfl

theorem post_step {sp : UInt64} {s1 σ σ' : SvmState} {c0 ki : UInt64} {k : Nat} {sd : Ptr} {set : AccountView}
    {progId ent : Ptr} {nowSlot nowTs keyGen w : UInt64} (hk : k < 28) (I : PostInv sp s1 σ c0 ki k)
    (h : postOne sd set (FA c0 k) progId ent ki nowSlot nowTs keyGen σ = .ok w σ') :
    PostInv sp s1 σ' c0 ki (k + 1) ∧ σ.readU8 (FA c0 k) = 0xFF ∧
      σ.readU64 (FA c0 k + ABI.accDataLenOffset) = FeedOff.size ∧ Frame σ σ' (PostW sp c0 ki (k + 1)) := by
  obtain ⟨hff, -, hcf, hfr, hsp, -⟩ := postOne_frame h
  obtain ⟨-, -, -, hlen, -⟩ := checkFeed_ok hcf
  obtain ⟨F, S1, S2⟩ := I
  have h352 : 352 ≤ σ.stackSp.toNat := by omega
  have f : Frame σ σ' (PostW sp c0 ki (k + 1)) := hfr.mono fun x hx => by
    rcases hx with hx | hx | hx | hx | hx | hx
    · exact Or.inl (stack_lt (m := 352) (n := 352) rfl h352 S2 hx)
    · exact Or.inr ⟨k, by omega, Or.inl hx⟩
    · exact Or.inr ⟨k, by omega, Or.inr (Or.inl hx)⟩
    · exact Or.inr ⟨k, by omega, Or.inr (Or.inr (Or.inl hx))⟩
    · exact Or.inr ⟨k, by omega, Or.inr (Or.inr (Or.inr (Or.inl hx)))⟩
    · exact Or.inr ⟨k, by omega, Or.inr (Or.inr (Or.inr (Or.inr hx)))⟩
  refine ⟨⟨Frame.trans' (F.mono fun x hx => ?_) f, ?_, ?_⟩, hff, hlen, f⟩
  · rcases hx with hx | ⟨j, hj, hx⟩
    · exact Or.inl hx
    · exact Or.inr ⟨j, by omega, hx⟩
  · rcases hsp with e | e
    · rw [e]; omega
    · rw [e, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using h352))]
      have : (352 : UInt64).toNat = 352 := rfl
      omega
  · rcases hsp with e | e
    · rw [e]; exact S2
    · rw [e, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using h352))]
      omega

/-- After entry `k`, the next account cursor is feed `k + 1` (stride 10912: feed `k` was non-duplicate and 576 B, and its
    header is outside the footprint). -/
theorem post_next {sp : UInt64} {σ σ' σ'' : SvmState} {c0 ki c : UInt64} {k : Nat} (hk : k < 28)
    (hlo : sp.toNat ≤ c0.toNat) (hhi : c0.toNat + 10912 * 30 ≤ 2 ^ 64)
    (hd : σ.readU8 (FA c0 k) = 0xFF) (hl : σ.readU64 (FA c0 k + ABI.accDataLenOffset) = FeedOff.size)
    (hf : Frame σ σ' (PostW sp c0 ki (k + 1))) (h : AccountView.nextCursor (FA c0 k) σ' = .ok c σ'') :
    c = FA c0 (k + 1) ∧ σ'' = σ' := by
  rw [AccountView.nextCursor_exact] at h
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj h
  have N : ∀ (B w : Nat), 10912 * k ≤ B → B + w ≤ 10912 * k + 88 →
      ∀ c : UInt64, c.toNat < w → ¬ PostW sp c0 ki (k + 1) (c0 + UInt64.ofNat B + c) := fun B w h1 h2 =>
    not_postW_header hk hlo hhi h1 h2
  have d1 := readU8_off (B := 10912 * k) hf (by omega) (N (10912 * k) 1 (by omega) (by omega))
  have d2 := readU64_off (B := 10912 * k + 80) hf (by omega) (N (10912 * k + 80) 8 (by omega) (by omega))
  have e1 : σ'.mem (FA c0 k) = ABI.nonDupMarker := by
    show σ'.readU8 (c0 + UInt64.ofNat (10912 * k)) = _
    rw [d1]; exact hd
  rw [if_pos e1]
  refine ⟨?_, rfl⟩
  have e2 : σ'.readU64 (FA c0 k + ABI.accDataLenOffset) = FeedOff.size := by
    rw [fa_off, accDataLen_toNat', d2, ← accDataLen_toNat', ← fa_off]; exact hl
  rw [e2]
  unfold FA
  have e3 : (FeedOff.size + ABI.accStrideRoundAdd) &&& ABI.align8Mask = UInt64.ofNat 10912 := by decide
  rw [u64_add_assoc, e3, ← UInt64.ofNat_add, Nat.mul_succ]

end H6b

/-- `postChain` from `s1` (stack pointer `≥ 352·28`, at most `sp`) with `1 ≤ b ≤ 28`: the first feed cursor is
    `c0 = nextCursor set` (in `s1`); when the feeds lie at or above `sp` without wrapping, the run wrote only stack memory
    below `sp` and `feedFoot c0 ki j` of the `b` feeds `FA c0 j` (stride 10912: each feed passed `checkFeed`, 576 B). -/
theorem postChain_ok {n : UInt64} {sd : Ptr} {set : AccountView} {progId ixp : Ptr} {ki nowSlot nowTs keyGen b r : UInt64}
    {sp : UInt64} {s1 t : SvmState} (hbLo : 1 ≤ b.toNat) (hbHi : b.toNat ≤ 28)
    (hsp : 352 * 28 ≤ s1.stackSp.toNat) (hsp' : s1.stackSp.toNat ≤ sp.toNat)
    (h : postChain n sd set progId ixp ki nowSlot nowTs keyGen b s1 = .ok r t) :
    ∃ c0, AccountView.nextCursor set s1 = .ok c0 s1 ∧
      (sp.toNat ≤ c0.toNat → c0.toNat + 10912 * 30 ≤ 2 ^ 64 → Frame s1 t (PostW sp c0 ki b.toNat)) := by
  unfold postChain at h
  obtain ⟨-, hA⟩ := SvmPeel.bind_require_ok h
  clear h
  obtain ⟨c0, hc0, hB⟩ := SvmPeel.bind_pureM_ok hA
  clear hA
  refine ⟨c0, hc0, fun hlo hhi => ?_⟩
  obtain ⟨_, σ, hp, g⟩ := (bind_ok_iff ..).mp hB
  clear hB
  obtain ⟨I, d, l, f⟩ := post_step (k := 0) (by decide) (PostInv.zero sp s1 c0 ki hsp hsp') (by rw [fa_zero]; exact hp)
  clear hp
  -- after entry 0
  try dsimp only at g
  by_cases hlt : b < 2
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 1 := by have := u64_lt_of_lt (K := 2) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge2 := u64_ge_of_not_lt (K := 2) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  rw [← fa_zero c0] at hc
  obtain ⟨rfl, rfl⟩ := post_next (k := 0) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 1) (by decide) I hp
  clear hp
  -- after entry 1
  try dsimp only at g
  by_cases hlt : b < 3
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 2 := by have := u64_lt_of_lt (K := 3) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge3 := u64_ge_of_not_lt (K := 3) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  obtain ⟨rfl, rfl⟩ := post_next (k := 1) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 2) (by decide) I hp
  clear hp
  -- after entry 2
  try dsimp only at g
  by_cases hlt : b < 4
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 3 := by have := u64_lt_of_lt (K := 4) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge4 := u64_ge_of_not_lt (K := 4) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  obtain ⟨rfl, rfl⟩ := post_next (k := 2) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 3) (by decide) I hp
  clear hp
  -- after entry 3
  try dsimp only at g
  by_cases hlt : b < 5
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 4 := by have := u64_lt_of_lt (K := 5) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge5 := u64_ge_of_not_lt (K := 5) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  obtain ⟨rfl, rfl⟩ := post_next (k := 3) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 4) (by decide) I hp
  clear hp
  -- after entry 4
  try dsimp only at g
  by_cases hlt : b < 6
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 5 := by have := u64_lt_of_lt (K := 6) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge6 := u64_ge_of_not_lt (K := 6) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  obtain ⟨rfl, rfl⟩ := post_next (k := 4) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 5) (by decide) I hp
  clear hp
  -- after entry 5
  try dsimp only at g
  by_cases hlt : b < 7
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 6 := by have := u64_lt_of_lt (K := 7) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge7 := u64_ge_of_not_lt (K := 7) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  obtain ⟨rfl, rfl⟩ := post_next (k := 5) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 6) (by decide) I hp
  clear hp
  -- after entry 6
  try dsimp only at g
  by_cases hlt : b < 8
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 7 := by have := u64_lt_of_lt (K := 8) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge8 := u64_ge_of_not_lt (K := 8) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  obtain ⟨rfl, rfl⟩ := post_next (k := 6) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 7) (by decide) I hp
  clear hp
  -- after entry 7
  try dsimp only at g
  by_cases hlt : b < 9
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 8 := by have := u64_lt_of_lt (K := 9) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge9 := u64_ge_of_not_lt (K := 9) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  obtain ⟨rfl, rfl⟩ := post_next (k := 7) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 8) (by decide) I hp
  clear hp
  -- after entry 8
  try dsimp only at g
  by_cases hlt : b < 10
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 9 := by have := u64_lt_of_lt (K := 10) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge10 := u64_ge_of_not_lt (K := 10) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  obtain ⟨rfl, rfl⟩ := post_next (k := 8) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 9) (by decide) I hp
  clear hp
  -- after entry 9
  try dsimp only at g
  by_cases hlt : b < 11
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 10 := by have := u64_lt_of_lt (K := 11) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge11 := u64_ge_of_not_lt (K := 11) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  obtain ⟨rfl, rfl⟩ := post_next (k := 9) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 10) (by decide) I hp
  clear hp
  -- after entry 10
  try dsimp only at g
  by_cases hlt : b < 12
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 11 := by have := u64_lt_of_lt (K := 12) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge12 := u64_ge_of_not_lt (K := 12) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  obtain ⟨rfl, rfl⟩ := post_next (k := 10) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 11) (by decide) I hp
  clear hp
  -- after entry 11
  try dsimp only at g
  by_cases hlt : b < 13
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 12 := by have := u64_lt_of_lt (K := 13) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge13 := u64_ge_of_not_lt (K := 13) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  obtain ⟨rfl, rfl⟩ := post_next (k := 11) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 12) (by decide) I hp
  clear hp
  -- after entry 12
  try dsimp only at g
  by_cases hlt : b < 14
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 13 := by have := u64_lt_of_lt (K := 14) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge14 := u64_ge_of_not_lt (K := 14) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  obtain ⟨rfl, rfl⟩ := post_next (k := 12) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 13) (by decide) I hp
  clear hp
  -- after entry 13
  try dsimp only at g
  by_cases hlt : b < 15
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 14 := by have := u64_lt_of_lt (K := 15) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge15 := u64_ge_of_not_lt (K := 15) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  obtain ⟨rfl, rfl⟩ := post_next (k := 13) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 14) (by decide) I hp
  clear hp
  -- after entry 14
  try dsimp only at g
  by_cases hlt : b < 16
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 15 := by have := u64_lt_of_lt (K := 16) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge16 := u64_ge_of_not_lt (K := 16) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  obtain ⟨rfl, rfl⟩ := post_next (k := 14) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 15) (by decide) I hp
  clear hp
  -- after entry 15
  try dsimp only at g
  by_cases hlt : b < 17
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 16 := by have := u64_lt_of_lt (K := 17) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge17 := u64_ge_of_not_lt (K := 17) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  obtain ⟨rfl, rfl⟩ := post_next (k := 15) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 16) (by decide) I hp
  clear hp
  -- after entry 16
  try dsimp only at g
  by_cases hlt : b < 18
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 17 := by have := u64_lt_of_lt (K := 18) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge18 := u64_ge_of_not_lt (K := 18) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  obtain ⟨rfl, rfl⟩ := post_next (k := 16) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 17) (by decide) I hp
  clear hp
  -- after entry 17
  try dsimp only at g
  by_cases hlt : b < 19
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 18 := by have := u64_lt_of_lt (K := 19) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge19 := u64_ge_of_not_lt (K := 19) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  obtain ⟨rfl, rfl⟩ := post_next (k := 17) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 18) (by decide) I hp
  clear hp
  -- after entry 18
  try dsimp only at g
  by_cases hlt : b < 20
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 19 := by have := u64_lt_of_lt (K := 20) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge20 := u64_ge_of_not_lt (K := 20) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  obtain ⟨rfl, rfl⟩ := post_next (k := 18) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 19) (by decide) I hp
  clear hp
  -- after entry 19
  try dsimp only at g
  by_cases hlt : b < 21
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 20 := by have := u64_lt_of_lt (K := 21) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge21 := u64_ge_of_not_lt (K := 21) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  obtain ⟨rfl, rfl⟩ := post_next (k := 19) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 20) (by decide) I hp
  clear hp
  -- after entry 20
  try dsimp only at g
  by_cases hlt : b < 22
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 21 := by have := u64_lt_of_lt (K := 22) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge22 := u64_ge_of_not_lt (K := 22) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  obtain ⟨rfl, rfl⟩ := post_next (k := 20) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 21) (by decide) I hp
  clear hp
  -- after entry 21
  try dsimp only at g
  by_cases hlt : b < 23
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 22 := by have := u64_lt_of_lt (K := 23) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge23 := u64_ge_of_not_lt (K := 23) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  obtain ⟨rfl, rfl⟩ := post_next (k := 21) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 22) (by decide) I hp
  clear hp
  -- after entry 22
  try dsimp only at g
  by_cases hlt : b < 24
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 23 := by have := u64_lt_of_lt (K := 24) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge24 := u64_ge_of_not_lt (K := 24) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  obtain ⟨rfl, rfl⟩ := post_next (k := 22) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 23) (by decide) I hp
  clear hp
  -- after entry 23
  try dsimp only at g
  by_cases hlt : b < 25
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 24 := by have := u64_lt_of_lt (K := 25) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge25 := u64_ge_of_not_lt (K := 25) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  obtain ⟨rfl, rfl⟩ := post_next (k := 23) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 24) (by decide) I hp
  clear hp
  -- after entry 24
  try dsimp only at g
  by_cases hlt : b < 26
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 25 := by have := u64_lt_of_lt (K := 26) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge26 := u64_ge_of_not_lt (K := 26) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  obtain ⟨rfl, rfl⟩ := post_next (k := 24) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 25) (by decide) I hp
  clear hp
  -- after entry 25
  try dsimp only at g
  by_cases hlt : b < 27
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 26 := by have := u64_lt_of_lt (K := 27) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge27 := u64_ge_of_not_lt (K := 27) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  obtain ⟨rfl, rfl⟩ := post_next (k := 25) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 26) (by decide) I hp
  clear hp
  -- after entry 26
  try dsimp only at g
  by_cases hlt : b < 28
  · rw [if_pos hlt] at g
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
    have e : b.toNat = 27 := by have := u64_lt_of_lt (K := 28) (by decide) hlt; omega
    rw [e]; exact I.1
  rw [if_neg hlt] at g
  have hge28 := u64_ge_of_not_lt (K := 28) (by decide) hlt
  clear hlt
  replace g := SvmPeel.bind_require_ok g
  obtain ⟨-, g⟩ := g
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨c, σ', hc, g⟩ := g
  obtain ⟨rfl, rfl⟩ := post_next (k := 26) (by decide) hlo hhi d l f hc
  clear hc
  replace g := (bind_ok_iff ..).mp g
  obtain ⟨_, σ'', hp, g⟩ := g
  obtain ⟨I, d, l, f⟩ := post_step (k := 27) (by decide) I hp
  clear hp
  try dsimp only at g
  obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp g
  have e : b.toNat = 28 := by omega
  rw [e]; exact I.1


/-- **H6 (`post_frame`)**: a successful `Post` run from `s` (stack pointer `≥ 40 + 352·28`, ASSUMED: the sBPF stack frame
    sits that far above address 0) parsed the input as `r`, account 1 is `set`, the batch size `b = ix[2]` is in `1..28`, the
    clock ran from `s` into `sc`, and the first feed account is `c0 = nextCursor set` (in `sc`). If the feed accounts lie at or
    above `s.stackSp` and the `30` strides of 10912 B from `c0` do not wrap, the whole run wrote only stack memory below
    `s.stackSp` and, for each of the `b` feeds `FA c0 j` (`j < b`), its post slot `ki` (36 B), its `price/conf/publishSlot`
    words (24 B), its `lastAggSlot/aggCount` words (16 B), its `limPrice/limSlot` words (16 B) and its `aggTime` word (8 B): no other feed, the set, the pusher or any other byte changed. -/
theorem post_frame {input : Ptr} {s t : SvmState} (hsp : 40 + 352 * 28 ≤ s.stackSp.toNat)
    (h : handlePost input s = .ok () t) :
    ∃ (r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (set : AccountView) (sc : SvmState) (c0 : AccountView),
      parseIxOnly input s = .ok r s ∧ AccountView.nextCursor r.2.1 s = .ok set s ∧
      1 ≤ (s.readU8 (r.2.2.1.ptr + PostIx.count)).toNat ∧ (s.readU8 (r.2.2.1.ptr + PostIx.count)).toNat ≤ 28 ∧
      Companions.PushFeed.getClock s = .ok (s.slot, s.unixTimestamp) sc ∧
      AccountView.nextCursor set sc = .ok c0 sc ∧
      (s.stackSp.toNat ≤ c0.toNat → c0.toNat + 10912 * 30 ≤ 2 ^ 64 →
        Frame s t (PostW s.stackSp c0 (s.readU8 (r.2.2.1.ptr + PostIx.keyIdx)).toUInt64
          (s.readU8 (r.2.2.1.ptr + PostIx.count)).toNat)) := by
  unfold handlePost at h
  svm_peel_ext_all h
  rename_i r g1 g2 g3 g4 set hset d1 d2 sd hcs hki hsig hlive
  obtain ⟨clk, sc, hclk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, -, -, -, -⟩ := getClock_ok hclk
  obtain ⟨hfc, hspc⟩ := getClock_frame hclk
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨-, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_loadU32_ok h
  obtain ⟨w, σ, hch, hl⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hm, -, -⟩ := log64_ok hl
  have hb := g2
  simp only [BATCH_MAX, ge_iff_le, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨hb1, hb2⟩ := hb
  have hb1' : 1 ≤ (s.readU8 (r.2.2.fst.ptr + PostIx.count)).toNat := by
    have := (UInt64.le_iff_toNat_le ..).mp hb1; simpa using this
  have hb2' : (s.readU8 (r.2.2.fst.ptr + PostIx.count)).toNat ≤ 28 := by
    have := (UInt64.le_iff_toNat_le ..).mp hb2; simpa using this
  have hspc' : sc.stackSp.toNat = s.stackSp.toNat - 40 := by
    rw [hspc, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; rfl
  obtain ⟨c0, hc0, hfr⟩ := postChain_ok (sp := s.stackSp) (by simpa using hb1') (by simpa using hb2')
    (by omega) (by omega) hch
  refine ⟨r, set, sc, c0, hp, hset, hb1', hb2', hclk, hc0, fun hlo hhi => ?_⟩
  have f2 := hfr hlo hhi
  have hb' : (s.readU8 (r.2.2.fst.ptr + PostIx.count)).toUInt64.toNat = (s.readU8 (r.2.2.fst.ptr + PostIx.count)).toNat := by
    simp
  rw [hb'] at f2
  intro x hx
  have e3 : t.mem x = σ.mem x := by rw [hm]
  rw [e3, f2 x hx]
  exact hfc x (fun hw => hx (Or.inl (stack_lt (m := 40) (n := 40) rfl (by omega) (Nat.le_refl _) hw)))

/-! ## H2, H3, H5 gates (SetPause, key handlers) -/

theorem requireNonDup_ok {a : AccountView} {u : Unit} {s t : SvmState}
    (h : Companions.PushFeed.requireNonDup a s = .ok u t) : s.readU8 a = 0xFF ∧ t = s := by
  unfold Companions.PushFeed.requireNonDup AccountView.requireNonDup at h
  replace h := SvmPeel.bind_rawLoadU8_ok h
  obtain ⟨h1, h2⟩ := (require_ok_iff ..).mp h
  simp only [beq_iff_eq] at h1
  exact ⟨h1, h2⟩

/-- The pure effect of `pauseOne` on the feed data at `fd`. -/
def pauseWrite (s : SvmState) (fd : Ptr) (on : UInt8) : SvmState :=
  if on == 1 then (((s.writeU8 (fd + FeedOff.paused) on).writeU64 (fd + Percolator.OracleAdapter.FeedOff.price) 0).writeU64
      (fd + Percolator.OracleAdapter.FeedOff.publishSlot) 0)
  else s.writeU8 (fd + FeedOff.paused) on

/-- `pauseOne` succeeds only on a non-duplicate, writable account owned by this program, of 576 B, with magic2 "PFDA";
    its only effect is `pauseWrite` at the data pointer. -/
theorem pauseOne_ok {cur progId : Ptr} {on : UInt8} {u : Unit} {s t : SvmState} (h : pauseOne cur progId on s = .ok u t) :
    s.readU8 cur = 0xFF ∧ s.readU8 (cur + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (AccountView.ownerPtr cur) = readPubkey s progId ∧
    s.readU64 (cur + ABI.accDataLenOffset) = FeedOff.size ∧
    s.readU32 (AccountView.dataPtr cur + FeedOff.magic2) = MAGIC_PFDA ∧
    t = pauseWrite s (AccountView.dataPtr cur) on := by
  unfold pauseOne at h
  obtain ⟨_, hnd, h1⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨w, hw, h2⟩ := SvmPeel.bind_pureM_ok h1
  obtain ⟨hw1, h3⟩ := SvmPeel.bind_require_ok h2
  obtain ⟨o, ho, h4⟩ := SvmPeel.bind_pureM_ok h3
  obtain ⟨ho1, h5⟩ := SvmPeel.bind_require_ok h4
  obtain ⟨dl, hdl, h6⟩ := SvmPeel.bind_pureM_ok h5
  obtain ⟨hdl1, h7⟩ := SvmPeel.bind_require_ok h6
  have h8 := SvmPeel.bind_loadU32_ok h7
  obtain ⟨hm1, h9⟩ := SvmPeel.bind_require_ok h8
  have h10 := SvmPeel.bind_storeU8_ok h9
  clear h h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨hnd1, -⟩ := requireNonDup_ok hnd
  unfold AccountView.isWritable at hw
  obtain ⟨b, s1, hw1', hw2'⟩ := (bind_ok_iff ..).mp hw
  obtain ⟨rfl, rfl⟩ := (rawLoadU8_ok_iff ..).mp hw1'
  obtain ⟨rfl, -⟩ := (pure_ok_iff ..).mp hw2'
  obtain ⟨rfl, -⟩ := (pubkeyEq_ok_iff ..).mp ho
  unfold AccountView.dataLen at hdl
  obtain ⟨rfl, -⟩ := (rawLoadU64_ok_iff ..).mp hdl
  simp only [beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hw1 ho1 hdl1 hm1
  refine ⟨hnd1, hw1, ho1, hdl1, hm1, ?_⟩
  unfold pauseWrite
  split at h10
  · rename_i hon
    have h11 := SvmPeel.bind_storeU64_ok h10
    obtain ⟨-, rfl⟩ := (storeU64_ok_iff ..).mp h11
    rw [if_pos hon]
  · rename_i hon
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h10
    rw [if_neg hon]

/-! ### H3 / H2 support: the feed cursors of `pauseChain` -/

/-- Outside every feed footprint `j < k` (offsets `[B, B+w)` disjoint from each `[10912 j + 96, 10912 j + 128)`). -/
theorem not_pw {c0 : UInt64} {k B w : Nat} (hk : k ≤ 30) (hB : B + w ≤ 2 ^ 64)
    (hd : ∀ j, j < k → 10912 * j + 128 ≤ B ∨ B + w ≤ 10912 * j + 96) :
    ∀ c : UInt64, c.toNat < w → ¬ PW c0 k (c0 + UInt64.ofNat B + c) := by
  intro c hc ⟨j, hj, hw⟩
  rw [fa_off] at hw
  exact off_not_wspan (A := 10912 * j + (96 : UInt64).toNat) (n := 32) (by simp; omega) hB
    (by have := hd j hj; simp; omega) hc hw

theorem pauseWrite_frame (σ : SvmState) (cur : Ptr) (on : UInt8) :
    Frame σ (pauseWrite σ (AccountView.dataPtr cur) on) (WSpan (cur + 96) 32) := by
  have e1 : AccountView.dataPtr cur + FeedOff.paused = cur + 96 + 29 := by
    unfold AccountView.dataPtr; rw [u64_add_assoc, u64_add_assoc]; rfl
  have e2 : AccountView.dataPtr cur + Percolator.OracleAdapter.FeedOff.price = cur + 96 + 0 := by
    unfold AccountView.dataPtr; rw [u64_add_assoc, u64_add_assoc]; rfl
  have e3 : AccountView.dataPtr cur + Percolator.OracleAdapter.FeedOff.publishSlot = cur + 96 + 16 := by
    unfold AccountView.dataPtr; rw [u64_add_assoc, u64_add_assoc]; rfl
  have S : ∀ (A' : UInt64) (n' : Nat), A'.toNat + n' ≤ 32 → ∀ x, WSpan (cur + 96 + A') n' x → WSpan (cur + 96) 32 x :=
    fun A' n' h x hx => wspan_sub0 (by decide) h hx
  unfold pauseWrite
  split
  · refine (((frame_writeU8 _ _ _).trans (frame_writeU64 _ _ _)).trans (frame_writeU64 _ _ _)).mono fun x hx => ?_
    rcases hx with (hx | hx) | hx
    · rw [e1] at hx; exact S _ 1 (by decide) x hx
    · rw [e2] at hx; exact S _ 8 (by decide) x hx
    · rw [e3] at hx; exact S _ 8 (by decide) x hx
  · refine (frame_writeU8 _ _ _).mono fun x hx => ?_
    rw [e1] at hx; exact S _ 1 (by decide) x hx

theorem pauseWrite_reads (σ : SvmState) (fd : Ptr) (on : UInt8) :
    (pauseWrite σ fd on).readU8 (fd + FeedOff.paused) = on ∧
    (on = 1 → (pauseWrite σ fd on).readU64 (fd + Percolator.OracleAdapter.FeedOff.price) = 0 ∧
      (pauseWrite σ fd on).readU64 (fd + Percolator.OracleAdapter.FeedOff.publishSlot) = 0) := by
  unfold pauseWrite
  split
  · rename_i hon
    refine ⟨?_, fun _ => ⟨?_, SvmState.readU64_writeU64_same _ _ _⟩⟩
    · rw [readU8_frame_off (A := Percolator.OracleAdapter.FeedOff.publishSlot) (n := 8) (frame_writeU64 _ _ _) (by offs)
        (by offs) (by offs), readU8_frame_off (A := Percolator.OracleAdapter.FeedOff.price) (n := 8) (frame_writeU64 _ _ _)
        (by offs) (by offs) (by offs)]
      exact readU8_writeU8_same _ _ _
    · rw [readU64_frame_off (A := Percolator.OracleAdapter.FeedOff.publishSlot) (n := 8) (frame_writeU64 _ _ _) (by offs)
        (by offs) (by offs)]
      exact SvmState.readU64_writeU64_same _ _ _
  · rename_i hon
    exact ⟨readU8_writeU8_same _ _ _, fun h => absurd (by simp [h]) hon⟩

theorem accDataLen_toNat : ABI.accDataLenOffset.toNat = 80 := rfl
theorem magic2_toNat : FeedOff.magic2.toNat = 32 := rfl
theorem paused_toNat : FeedOff.paused.toNat = 37 := rfl
theorem price_toNat : Percolator.OracleAdapter.FeedOff.price.toNat = 8 := rfl
theorem pubSlot_toNat : Percolator.OracleAdapter.FeedOff.publishSlot.toNat = 24 := rfl

/-- After `k` successful `pauseOne` calls on the feeds at `FA c0 j` (`j < k`), starting from `s1`: the state `σ` differs from
    `s1` only inside the feeds' bytes `[96, 128)`; each feed `j < k` was, in `s1`, non-duplicate, 576 B, magic2 "PFDA"; and in
    `σ` its `paused` byte is `on` and (on = 1) its price and publishSlot words are 0. -/
def PInv (s1 σ : SvmState) (c0 : Ptr) (on : UInt8) (k : Nat) : Prop :=
  Frame s1 σ (PW c0 k) ∧
  ∀ j, j < k → s1.readU8 (FA c0 j) = 0xFF ∧ s1.readU64 (FA c0 j + ABI.accDataLenOffset) = FeedOff.size ∧
    s1.readU32 (AccountView.dataPtr (FA c0 j) + FeedOff.magic2) = MAGIC_PFDA ∧
    σ.readU8 (AccountView.dataPtr (FA c0 j) + FeedOff.paused) = on ∧
    (on = 1 → σ.readU64 (AccountView.dataPtr (FA c0 j) + Percolator.OracleAdapter.FeedOff.price) = 0 ∧
      σ.readU64 (AccountView.dataPtr (FA c0 j) + Percolator.OracleAdapter.FeedOff.publishSlot) = 0)

theorem PInv.zero (s1 : SvmState) (c0 : Ptr) (on : UInt8) : PInv s1 s1 c0 on 0 :=
  ⟨Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem not_new {c0 : UInt64} {k B w : Nat} (hk : k < 30) (hB : B + w ≤ 2 ^ 64)
    (hd : 10912 * k + 128 ≤ B ∨ B + w ≤ 10912 * k + 96) :
    ∀ c : UInt64, c.toNat < w → ¬ WSpan (FA c0 k + 96) 32 (c0 + UInt64.ofNat B + c) := by
  intro c hc hw
  rw [fa_off] at hw
  exact off_not_wspan (A := 10912 * k + (96 : UInt64).toNat) (n := 32) (by simp; omega) hB (by simp; omega) hc hw

theorem pause_step {s1 σ σ' : SvmState} {c0 progId : Ptr} {on : UInt8} {k : Nat} {u : Unit} (hk : k < 28)
    (I : PInv s1 σ c0 on k) (h : pauseOne (FA c0 k) progId on σ = .ok u σ') : PInv s1 σ' c0 on (k + 1) := by
  obtain ⟨hd, hw, ho, hl, hm, rfl⟩ := pauseOne_ok h
  obtain ⟨F, P⟩ := I
  have F2 := pauseWrite_frame σ (FA c0 k) on
  refine ⟨(F.trans F2).mono fun x hx => ?_, fun j hj => ?_⟩
  · rcases hx with ⟨j, hj, hx⟩ | hx
    · exact ⟨j, by omega, hx⟩
    · exact ⟨k, by omega, hx⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · obtain ⟨p1, p2, p3, p4, p5⟩ := P j hj
    refine ⟨p1, p2, p3, ?_, fun h1 => ?_⟩
    · rw [fa_data_off] at p4 ⊢
      rw [readU8_off F2 (by rw [paused_toNat]; omega) (not_new (by omega) (by rw [paused_toNat]; omega)
        (by rw [paused_toNat]; omega))]
      exact p4
    · obtain ⟨q1, q2⟩ := p5 h1
      rw [fa_data_off] at q1 q2 ⊢
      rw [fa_data_off]
      rw [readU64_off F2 (by rw [price_toNat]; omega) (not_new (by omega) (by rw [price_toNat]; omega)
        (by rw [price_toNat]; omega)),
        readU64_off F2 (by rw [pubSlot_toNat]; omega) (not_new (by omega) (by rw [pubSlot_toNat]; omega)
        (by rw [pubSlot_toNat]; omega))]
      exact ⟨q1, q2⟩
  · have N : ∀ (B w : Nat), 10912 * j ≤ B → B + w ≤ 2 ^ 64 →
        ∀ c : UInt64, c.toNat < w → ¬ PW c0 j (c0 + UInt64.ofNat B + c) := fun B w h0 h1 =>
      not_pw (by omega) h1 fun i hi => Or.inl (by omega)
    refine ⟨?_, ?_, ?_, (pauseWrite_reads σ _ on).1, (pauseWrite_reads σ _ on).2⟩
    · have := readU8_off (B := 10912 * j) F (by omega) (N (10912 * j) 1 (by omega) (by omega))
      unfold FA; rw [← this]; exact hd
    · rw [fa_off] at hl ⊢
      rw [accDataLen_toNat] at hl ⊢
      rw [← readU64_off F (by omega) (N (10912 * j + 80) 8 (by omega) (by omega))]
      exact hl
    · rw [fa_data_off] at hm ⊢
      rw [magic2_toNat] at hm ⊢
      rw [← readU32_off F (by omega) (N (10912 * j + 88 + 32) 4 (by omega) (by omega))]
      exact hm

/-- The next cursor after feed `k` (done) is feed `k + 1`: it was non-duplicate and 576 B (in `s1`), and its header is not
    in the written bytes. -/
theorem pause_next {s1 σ σ' : SvmState} {c0 c : Ptr} {on : UInt8} {k : Nat} (hk : k < 28)
    (I : PInv s1 σ c0 on (k + 1)) (h : AccountView.nextCursor (FA c0 k) σ = .ok c σ') : c = FA c0 (k + 1) ∧ σ' = σ := by
  rw [AccountView.nextCursor_exact] at h
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj h
  obtain ⟨F, P⟩ := I
  obtain ⟨p1, p2, -, -, -⟩ := P k (by omega)
  have N : ∀ (B w : Nat), 10912 * k ≤ B → B + w ≤ 2 ^ 64 → B + w ≤ 10912 * k + 96 →
      ∀ c : UInt64, c.toNat < w → ¬ PW c0 (k + 1) (c0 + UInt64.ofNat B + c) := fun B w h0 h1 h2 =>
    not_pw (by omega) h1 fun i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  have d1 := readU8_off (B := 10912 * k) F (by omega) (N (10912 * k) 1 (by omega) (by omega) (by omega))
  have d2 := readU64_off (B := 10912 * k + 80) F (by omega) (N (10912 * k + 80) 8 (by omega) (by omega) (by omega))
  have e1 : σ.mem (FA c0 k) = ABI.nonDupMarker := by
    show σ.readU8 (c0 + UInt64.ofNat (10912 * k)) = _
    rw [d1]; exact p1
  rw [if_pos e1]
  refine ⟨?_, rfl⟩
  have e2 : σ.readU64 (FA c0 k + ABI.accDataLenOffset) = FeedOff.size := by
    rw [fa_off, accDataLen_toNat, d2, ← accDataLen_toNat, ← fa_off]; exact p2
  rw [e2]
  unfold FA
  have e3 : (FeedOff.size + ABI.accStrideRoundAdd) &&& ABI.align8Mask = UInt64.ofNat 10912 := by decide
  rw [u64_add_assoc, e3, ← UInt64.ofNat_add, Nat.mul_succ]


/-- `pauseChain` from `s1`: `3 ≤ n`; the first feed cursor is `c0 = nextCursor signer` (in `s1`), and the run did `pauseOne` on
    the `min (n - 2) 28` feeds `FA c0 j` (each non-duplicate and 576 B in `s1`, so the cursor stride is 10912), with `PInv`. -/
theorem pauseChain_ok {n : UInt64} {signer progId : Ptr} {on : UInt8} {u : Unit} {s1 t : SvmState}
    (h : pauseChain n signer progId on s1 = .ok u t) :
    3 ≤ n.toNat ∧ ∃ c0, AccountView.nextCursor signer s1 = .ok c0 s1 ∧ PInv s1 t c0 on (min (n.toNat - 2) 28) := by
  unfold pauseChain at h
  obtain ⟨hn3, hA⟩ := SvmPeel.bind_require_ok h
  clear h
  have b3 : 3 ≤ n.toNat := by simpa [UInt64.le_iff_toNat_le] using hn3
  obtain ⟨c0, hc0, hB⟩ := SvmPeel.bind_pureM_ok hA
  clear hA
  obtain ⟨_, σ, hp, h0⟩ := (bind_ok_iff ..).mp hB
  clear hB
  have I := pause_step (k := 0) (by decide) (PInv.zero s1 c0 on) (by rw [fa_zero]; exact hp)
  clear hp
  by_cases hlt : n < 4
  · rw [if_pos hlt] at h0
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h0
    have e : min (n.toNat - 2) 28 = 1 := by have := u64_lt_of_lt (K := 4) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h0
  have b4 := u64_ge_of_not_lt (K := 4) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g1⟩ := (bind_ok_iff ..).mp h0
  clear h0
  rw [← fa_zero c0] at hc
  obtain ⟨rfl, rfl⟩ := pause_next (k := 0) (by decide) I hc
  clear hc
  obtain ⟨_, σ'', hp, h1⟩ := (bind_ok_iff ..).mp g1
  clear g1
  replace I := pause_step (k := 1) (by decide) I hp
  clear hp
  by_cases hlt : n < 5
  · rw [if_pos hlt] at h1
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h1
    have e : min (n.toNat - 2) 28 = 2 := by have := u64_lt_of_lt (K := 5) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h1
  have b5 := u64_ge_of_not_lt (K := 5) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g2⟩ := (bind_ok_iff ..).mp h1
  clear h1
  obtain ⟨rfl, rfl⟩ := pause_next (k := 1) (by decide) I hc
  clear hc
  obtain ⟨_, σ'', hp, h2⟩ := (bind_ok_iff ..).mp g2
  clear g2
  replace I := pause_step (k := 2) (by decide) I hp
  clear hp
  by_cases hlt : n < 6
  · rw [if_pos hlt] at h2
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h2
    have e : min (n.toNat - 2) 28 = 3 := by have := u64_lt_of_lt (K := 6) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h2
  have b6 := u64_ge_of_not_lt (K := 6) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g3⟩ := (bind_ok_iff ..).mp h2
  clear h2
  obtain ⟨rfl, rfl⟩ := pause_next (k := 2) (by decide) I hc
  clear hc
  obtain ⟨_, σ'', hp, h3⟩ := (bind_ok_iff ..).mp g3
  clear g3
  replace I := pause_step (k := 3) (by decide) I hp
  clear hp
  by_cases hlt : n < 7
  · rw [if_pos hlt] at h3
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h3
    have e : min (n.toNat - 2) 28 = 4 := by have := u64_lt_of_lt (K := 7) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h3
  have b7 := u64_ge_of_not_lt (K := 7) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g4⟩ := (bind_ok_iff ..).mp h3
  clear h3
  obtain ⟨rfl, rfl⟩ := pause_next (k := 3) (by decide) I hc
  clear hc
  obtain ⟨_, σ'', hp, h4⟩ := (bind_ok_iff ..).mp g4
  clear g4
  replace I := pause_step (k := 4) (by decide) I hp
  clear hp
  by_cases hlt : n < 8
  · rw [if_pos hlt] at h4
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h4
    have e : min (n.toNat - 2) 28 = 5 := by have := u64_lt_of_lt (K := 8) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h4
  have b8 := u64_ge_of_not_lt (K := 8) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g5⟩ := (bind_ok_iff ..).mp h4
  clear h4
  obtain ⟨rfl, rfl⟩ := pause_next (k := 4) (by decide) I hc
  clear hc
  obtain ⟨_, σ'', hp, h5⟩ := (bind_ok_iff ..).mp g5
  clear g5
  replace I := pause_step (k := 5) (by decide) I hp
  clear hp
  by_cases hlt : n < 9
  · rw [if_pos hlt] at h5
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h5
    have e : min (n.toNat - 2) 28 = 6 := by have := u64_lt_of_lt (K := 9) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h5
  have b9 := u64_ge_of_not_lt (K := 9) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g6⟩ := (bind_ok_iff ..).mp h5
  clear h5
  obtain ⟨rfl, rfl⟩ := pause_next (k := 5) (by decide) I hc
  clear hc
  obtain ⟨_, σ'', hp, h6⟩ := (bind_ok_iff ..).mp g6
  clear g6
  replace I := pause_step (k := 6) (by decide) I hp
  clear hp
  by_cases hlt : n < 10
  · rw [if_pos hlt] at h6
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h6
    have e : min (n.toNat - 2) 28 = 7 := by have := u64_lt_of_lt (K := 10) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h6
  have b10 := u64_ge_of_not_lt (K := 10) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g7⟩ := (bind_ok_iff ..).mp h6
  clear h6
  obtain ⟨rfl, rfl⟩ := pause_next (k := 6) (by decide) I hc
  clear hc
  obtain ⟨_, σ'', hp, h7⟩ := (bind_ok_iff ..).mp g7
  clear g7
  replace I := pause_step (k := 7) (by decide) I hp
  clear hp
  by_cases hlt : n < 11
  · rw [if_pos hlt] at h7
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h7
    have e : min (n.toNat - 2) 28 = 8 := by have := u64_lt_of_lt (K := 11) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h7
  have b11 := u64_ge_of_not_lt (K := 11) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g8⟩ := (bind_ok_iff ..).mp h7
  clear h7
  obtain ⟨rfl, rfl⟩ := pause_next (k := 7) (by decide) I hc
  clear hc
  obtain ⟨_, σ'', hp, h8⟩ := (bind_ok_iff ..).mp g8
  clear g8
  replace I := pause_step (k := 8) (by decide) I hp
  clear hp
  by_cases hlt : n < 12
  · rw [if_pos hlt] at h8
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h8
    have e : min (n.toNat - 2) 28 = 9 := by have := u64_lt_of_lt (K := 12) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h8
  have b12 := u64_ge_of_not_lt (K := 12) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g9⟩ := (bind_ok_iff ..).mp h8
  clear h8
  obtain ⟨rfl, rfl⟩ := pause_next (k := 8) (by decide) I hc
  clear hc
  obtain ⟨_, σ'', hp, h9⟩ := (bind_ok_iff ..).mp g9
  clear g9
  replace I := pause_step (k := 9) (by decide) I hp
  clear hp
  by_cases hlt : n < 13
  · rw [if_pos hlt] at h9
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h9
    have e : min (n.toNat - 2) 28 = 10 := by have := u64_lt_of_lt (K := 13) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h9
  have b13 := u64_ge_of_not_lt (K := 13) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g10⟩ := (bind_ok_iff ..).mp h9
  clear h9
  obtain ⟨rfl, rfl⟩ := pause_next (k := 9) (by decide) I hc
  clear hc
  obtain ⟨_, σ'', hp, h10⟩ := (bind_ok_iff ..).mp g10
  clear g10
  replace I := pause_step (k := 10) (by decide) I hp
  clear hp
  by_cases hlt : n < 14
  · rw [if_pos hlt] at h10
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h10
    have e : min (n.toNat - 2) 28 = 11 := by have := u64_lt_of_lt (K := 14) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h10
  have b14 := u64_ge_of_not_lt (K := 14) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g11⟩ := (bind_ok_iff ..).mp h10
  clear h10
  obtain ⟨rfl, rfl⟩ := pause_next (k := 10) (by decide) I hc
  clear hc
  obtain ⟨_, σ'', hp, h11⟩ := (bind_ok_iff ..).mp g11
  clear g11
  replace I := pause_step (k := 11) (by decide) I hp
  clear hp
  by_cases hlt : n < 15
  · rw [if_pos hlt] at h11
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h11
    have e : min (n.toNat - 2) 28 = 12 := by have := u64_lt_of_lt (K := 15) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h11
  have b15 := u64_ge_of_not_lt (K := 15) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g12⟩ := (bind_ok_iff ..).mp h11
  clear h11
  obtain ⟨rfl, rfl⟩ := pause_next (k := 11) (by decide) I hc
  clear hc
  obtain ⟨_, σ'', hp, h12⟩ := (bind_ok_iff ..).mp g12
  clear g12
  replace I := pause_step (k := 12) (by decide) I hp
  clear hp
  by_cases hlt : n < 16
  · rw [if_pos hlt] at h12
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h12
    have e : min (n.toNat - 2) 28 = 13 := by have := u64_lt_of_lt (K := 16) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h12
  have b16 := u64_ge_of_not_lt (K := 16) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g13⟩ := (bind_ok_iff ..).mp h12
  clear h12
  obtain ⟨rfl, rfl⟩ := pause_next (k := 12) (by decide) I hc
  clear hc
  obtain ⟨_, σ'', hp, h13⟩ := (bind_ok_iff ..).mp g13
  clear g13
  replace I := pause_step (k := 13) (by decide) I hp
  clear hp
  by_cases hlt : n < 17
  · rw [if_pos hlt] at h13
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h13
    have e : min (n.toNat - 2) 28 = 14 := by have := u64_lt_of_lt (K := 17) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h13
  have b17 := u64_ge_of_not_lt (K := 17) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g14⟩ := (bind_ok_iff ..).mp h13
  clear h13
  obtain ⟨rfl, rfl⟩ := pause_next (k := 13) (by decide) I hc
  clear hc
  obtain ⟨_, σ'', hp, h14⟩ := (bind_ok_iff ..).mp g14
  clear g14
  replace I := pause_step (k := 14) (by decide) I hp
  clear hp
  by_cases hlt : n < 18
  · rw [if_pos hlt] at h14
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h14
    have e : min (n.toNat - 2) 28 = 15 := by have := u64_lt_of_lt (K := 18) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h14
  have b18 := u64_ge_of_not_lt (K := 18) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g15⟩ := (bind_ok_iff ..).mp h14
  clear h14
  obtain ⟨rfl, rfl⟩ := pause_next (k := 14) (by decide) I hc
  clear hc
  obtain ⟨_, σ'', hp, h15⟩ := (bind_ok_iff ..).mp g15
  clear g15
  replace I := pause_step (k := 15) (by decide) I hp
  clear hp
  by_cases hlt : n < 19
  · rw [if_pos hlt] at h15
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h15
    have e : min (n.toNat - 2) 28 = 16 := by have := u64_lt_of_lt (K := 19) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h15
  have b19 := u64_ge_of_not_lt (K := 19) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g16⟩ := (bind_ok_iff ..).mp h15
  clear h15
  obtain ⟨rfl, rfl⟩ := pause_next (k := 15) (by decide) I hc
  clear hc
  obtain ⟨_, σ'', hp, h16⟩ := (bind_ok_iff ..).mp g16
  clear g16
  replace I := pause_step (k := 16) (by decide) I hp
  clear hp
  by_cases hlt : n < 20
  · rw [if_pos hlt] at h16
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h16
    have e : min (n.toNat - 2) 28 = 17 := by have := u64_lt_of_lt (K := 20) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h16
  have b20 := u64_ge_of_not_lt (K := 20) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g17⟩ := (bind_ok_iff ..).mp h16
  clear h16
  obtain ⟨rfl, rfl⟩ := pause_next (k := 16) (by decide) I hc
  clear hc
  obtain ⟨_, σ'', hp, h17⟩ := (bind_ok_iff ..).mp g17
  clear g17
  replace I := pause_step (k := 17) (by decide) I hp
  clear hp
  by_cases hlt : n < 21
  · rw [if_pos hlt] at h17
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h17
    have e : min (n.toNat - 2) 28 = 18 := by have := u64_lt_of_lt (K := 21) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h17
  have b21 := u64_ge_of_not_lt (K := 21) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g18⟩ := (bind_ok_iff ..).mp h17
  clear h17
  obtain ⟨rfl, rfl⟩ := pause_next (k := 17) (by decide) I hc
  clear hc
  obtain ⟨_, σ'', hp, h18⟩ := (bind_ok_iff ..).mp g18
  clear g18
  replace I := pause_step (k := 18) (by decide) I hp
  clear hp
  by_cases hlt : n < 22
  · rw [if_pos hlt] at h18
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h18
    have e : min (n.toNat - 2) 28 = 19 := by have := u64_lt_of_lt (K := 22) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h18
  have b22 := u64_ge_of_not_lt (K := 22) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g19⟩ := (bind_ok_iff ..).mp h18
  clear h18
  obtain ⟨rfl, rfl⟩ := pause_next (k := 18) (by decide) I hc
  clear hc
  obtain ⟨_, σ'', hp, h19⟩ := (bind_ok_iff ..).mp g19
  clear g19
  replace I := pause_step (k := 19) (by decide) I hp
  clear hp
  by_cases hlt : n < 23
  · rw [if_pos hlt] at h19
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h19
    have e : min (n.toNat - 2) 28 = 20 := by have := u64_lt_of_lt (K := 23) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h19
  have b23 := u64_ge_of_not_lt (K := 23) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g20⟩ := (bind_ok_iff ..).mp h19
  clear h19
  obtain ⟨rfl, rfl⟩ := pause_next (k := 19) (by decide) I hc
  clear hc
  obtain ⟨_, σ'', hp, h20⟩ := (bind_ok_iff ..).mp g20
  clear g20
  replace I := pause_step (k := 20) (by decide) I hp
  clear hp
  by_cases hlt : n < 24
  · rw [if_pos hlt] at h20
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h20
    have e : min (n.toNat - 2) 28 = 21 := by have := u64_lt_of_lt (K := 24) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h20
  have b24 := u64_ge_of_not_lt (K := 24) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g21⟩ := (bind_ok_iff ..).mp h20
  clear h20
  obtain ⟨rfl, rfl⟩ := pause_next (k := 20) (by decide) I hc
  clear hc
  obtain ⟨_, σ'', hp, h21⟩ := (bind_ok_iff ..).mp g21
  clear g21
  replace I := pause_step (k := 21) (by decide) I hp
  clear hp
  by_cases hlt : n < 25
  · rw [if_pos hlt] at h21
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h21
    have e : min (n.toNat - 2) 28 = 22 := by have := u64_lt_of_lt (K := 25) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h21
  have b25 := u64_ge_of_not_lt (K := 25) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g22⟩ := (bind_ok_iff ..).mp h21
  clear h21
  obtain ⟨rfl, rfl⟩ := pause_next (k := 21) (by decide) I hc
  clear hc
  obtain ⟨_, σ'', hp, h22⟩ := (bind_ok_iff ..).mp g22
  clear g22
  replace I := pause_step (k := 22) (by decide) I hp
  clear hp
  by_cases hlt : n < 26
  · rw [if_pos hlt] at h22
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h22
    have e : min (n.toNat - 2) 28 = 23 := by have := u64_lt_of_lt (K := 26) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h22
  have b26 := u64_ge_of_not_lt (K := 26) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g23⟩ := (bind_ok_iff ..).mp h22
  clear h22
  obtain ⟨rfl, rfl⟩ := pause_next (k := 22) (by decide) I hc
  clear hc
  obtain ⟨_, σ'', hp, h23⟩ := (bind_ok_iff ..).mp g23
  clear g23
  replace I := pause_step (k := 23) (by decide) I hp
  clear hp
  by_cases hlt : n < 27
  · rw [if_pos hlt] at h23
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h23
    have e : min (n.toNat - 2) 28 = 24 := by have := u64_lt_of_lt (K := 27) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h23
  have b27 := u64_ge_of_not_lt (K := 27) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g24⟩ := (bind_ok_iff ..).mp h23
  clear h23
  obtain ⟨rfl, rfl⟩ := pause_next (k := 23) (by decide) I hc
  clear hc
  obtain ⟨_, σ'', hp, h24⟩ := (bind_ok_iff ..).mp g24
  clear g24
  replace I := pause_step (k := 24) (by decide) I hp
  clear hp
  by_cases hlt : n < 28
  · rw [if_pos hlt] at h24
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h24
    have e : min (n.toNat - 2) 28 = 25 := by have := u64_lt_of_lt (K := 28) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h24
  have b28 := u64_ge_of_not_lt (K := 28) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g25⟩ := (bind_ok_iff ..).mp h24
  clear h24
  obtain ⟨rfl, rfl⟩ := pause_next (k := 24) (by decide) I hc
  clear hc
  obtain ⟨_, σ'', hp, h25⟩ := (bind_ok_iff ..).mp g25
  clear g25
  replace I := pause_step (k := 25) (by decide) I hp
  clear hp
  by_cases hlt : n < 29
  · rw [if_pos hlt] at h25
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h25
    have e : min (n.toNat - 2) 28 = 26 := by have := u64_lt_of_lt (K := 29) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h25
  have b29 := u64_ge_of_not_lt (K := 29) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g26⟩ := (bind_ok_iff ..).mp h25
  clear h25
  obtain ⟨rfl, rfl⟩ := pause_next (k := 25) (by decide) I hc
  clear hc
  obtain ⟨_, σ'', hp, h26⟩ := (bind_ok_iff ..).mp g26
  clear g26
  replace I := pause_step (k := 26) (by decide) I hp
  clear hp
  by_cases hlt : n < 30
  · rw [if_pos hlt] at h26
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h26
    have e : min (n.toNat - 2) 28 = 27 := by have := u64_lt_of_lt (K := 30) (by decide) hlt; omega
    exact ⟨b3, c0, hc0, by rw [e]; exact I⟩
  rw [if_neg hlt] at h26
  have b30 := u64_ge_of_not_lt (K := 30) (by decide) hlt
  clear hlt
  obtain ⟨c, σ', hc, g27⟩ := (bind_ok_iff ..).mp h26
  clear h26
  obtain ⟨rfl, rfl⟩ := pause_next (k := 26) (by decide) I hc
  clear hc
  have I' := pause_step (k := 27) (by decide) I g27
  have e : min (n.toNat - 2) 28 = 28 := by omega
  exact ⟨b3, c0, hc0, by rw [e]; exact I'⟩

theorem fa_next {σ : SvmState} {c0 : Ptr} {j : Nat} (hd : σ.readU8 (FA c0 j) = 0xFF)
    (hl : σ.readU64 (FA c0 j + ABI.accDataLenOffset) = FeedOff.size) :
    AccountView.nextCursor (FA c0 j) σ = .ok (FA c0 (j + 1)) σ := by
  rw [AccountView.nextCursor_exact]
  have e1 : σ.mem (FA c0 j) = ABI.nonDupMarker := hd
  rw [if_pos e1, hl]
  have e3 : (FeedOff.size + ABI.accStrideRoundAdd) &&& ABI.align8Mask = UInt64.ofNat 10912 := by decide
  unfold FA
  rw [u64_add_assoc, e3, ← UInt64.ofNat_add, Nat.mul_succ]

theorem PInv.of_mem_eq {s1 σ σ' : SvmState} {c0 : Ptr} {on : UInt8} {k : Nat} (I : PInv s1 σ c0 on k)
    (hm : σ'.mem = σ.mem) : PInv s1 σ' c0 on k := by
  obtain ⟨F, P⟩ := I
  refine ⟨fun x hx => by rw [hm]; exact F x hx, fun j hj => ?_⟩
  obtain ⟨p1, p2, p3, p4, p5⟩ := P j hj
  refine ⟨p1, p2, p3, by rw [readU8_of_mem_eq hm]; exact p4, fun h1 => ?_⟩
  rw [readU64_of_mem_eq hm, readU64_of_mem_eq hm]; exact p5 h1

theorem setPause_tail {n : UInt64} {signer progId : Ptr} {on : UInt8} {σ t : SvmState}
    (h : (do pauseChain n signer progId on; log64 EVT_PAUSE on.toUInt64 (n - 2) 0 0 : SolanaM Unit) σ = .ok () t) :
    ∃ t', pauseChain n signer progId on σ = .ok () t' ∧ t.mem = t'.mem := by
  obtain ⟨u, t', h1, h2⟩ := (bind_ok_iff ..).mp h
  cases u
  exact ⟨t', h1, (log64_ok h2).1⟩

theorem isWritable_ok {a : AccountView} {b : Bool} {s t : SvmState} (h : AccountView.isWritable a s = .ok b t) :
    b = (s.readU8 (a + ABI.accIsWritableOffset) != 0) ∧ t = s := by
  unfold AccountView.isWritable at h
  obtain ⟨b', s1, h1, h2⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := (rawLoadU8_ok_iff ..).mp h1
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h2
  exact ⟨rfl, rfl⟩

/-- `handleSetPause` core: the parse, the checks it made in `s`, and the three role paths. `s1` is the state entering
    `pauseChain`; `t` has the memory of the `pauseChain` result `t'` (the final log does not write). -/
theorem setPause_core {input : Ptr} {s t : SvmState} (h : handleSetPause input s = .ok () t) :
    ∃ (r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (signer : AccountView) (s1 t' : SvmState),
      parseIxOnly input s = .ok r s ∧ AccountView.nextCursor r.2.1 s = .ok signer s ∧
      checkRoot r.2.1 r.2.2.2 s = .ok (AccountView.dataPtr r.2.1) s ∧
      s.readU8 r.2.1 = 0xFF ∧ s.readU8 signer = 0xFF ∧ 3 ≤ r.1.toNat ∧ r.1.toNat ≤ 30 ∧
      s.readU8 (signer + ABI.accIsSignerOffset) ≠ 0 ∧ s.readU8 (r.2.2.1.ptr + 1) ≤ 1 ∧
      pauseChain r.1 signer r.2.2.2 (s.readU8 (r.2.2.1.ptr + 1)) s1 = .ok () t' ∧ t.mem = t'.mem ∧
      (((readPubkey s (AccountView.keyPtr signer) = readPubkey s (AccountView.dataPtr r.2.1 + RootOff.admin) ∨
          readPubkey s (AccountView.keyPtr signer) = readPubkey s (AccountView.dataPtr r.2.1 + RootOff.guardian)) ∧ s1 = s) ∨
       (readPubkey s (AccountView.keyPtr signer) ≠ readPubkey s (AccountView.dataPtr r.2.1 + RootOff.admin) ∧
          readPubkey s (AccountView.keyPtr signer) ≠ readPubkey s (AccountView.dataPtr r.2.1 + RootOff.guardian) ∧
          s.readU8 (r.2.2.1.ptr + 1) = 1 ∧ s.readU8 (r.2.1 + ABI.accIsWritableOffset) ≠ 0 ∧
          ((readPubkey s (AccountView.keyPtr signer) = readPubkey s (AccountView.dataPtr r.2.1 + RootOff.pauser0) ∧
              s.readU8 (AccountView.dataPtr r.2.1 + RootOff.armed0) = 1 ∧
              s1 = s.writeU8 (AccountView.dataPtr r.2.1 + RootOff.armed0) 0) ∨
           (¬ (readPubkey s (AccountView.keyPtr signer) = readPubkey s (AccountView.dataPtr r.2.1 + RootOff.pauser0) ∧
                s.readU8 (AccountView.dataPtr r.2.1 + RootOff.armed0) = 1) ∧
              readPubkey s (AccountView.keyPtr signer) = readPubkey s (AccountView.dataPtr r.2.1 + RootOff.pauser1) ∧
              s.readU8 (AccountView.dataPtr r.2.1 + RootOff.armed1) = 1 ∧
              s1 = s.writeU8 (AccountView.dataPtr r.2.1 + RootOff.armed1) 0)))) := by
  unfold handleSetPause at h
  obtain ⟨r, hp, h1⟩ := SvmPeel.bind_pureM_ok h
  clear h
  rcases r with ⟨n, root, ix, progId⟩
  dsimp only at h1
  obtain ⟨hn, h2⟩ := SvmPeel.bind_require_ok h1
  clear h1
  obtain ⟨signer, hsg, h3⟩ := SvmPeel.bind_pureM_ok h2
  clear h2
  obtain ⟨_, hnd1, h4⟩ := SvmPeel.bind_pureM_ok h3
  clear h3
  obtain ⟨_, hnd2, h5⟩ := SvmPeel.bind_pureM_ok h4
  clear h4
  obtain ⟨g, hcr, h6⟩ := SvmPeel.bind_pureM_ok h5
  clear h5
  obtain ⟨sig, hsig, h7⟩ := SvmPeel.bind_pureM_ok h6
  clear h6
  obtain ⟨hsig1, h8⟩ := SvmPeel.bind_require_ok h7
  clear h7
  have h9 := SvmPeel.bind_loadU8_ok h8
  clear h8
  obtain ⟨hon, h10⟩ := SvmPeel.bind_require_ok h9
  clear h9
  obtain ⟨isA, hA, h11⟩ := SvmPeel.bind_pureM_ok h10
  clear h10
  obtain ⟨isG, hG, h12⟩ := SvmPeel.bind_pureM_ok h11
  clear h11
  obtain ⟨isP0, hP0, h13⟩ := SvmPeel.bind_pureM_ok h12
  clear h12
  obtain ⟨isP1, hP1, h14⟩ := SvmPeel.bind_pureM_ok h13
  clear h13
  have h15 := SvmPeel.bind_loadU8_ok h14
  clear h14
  have h16 := SvmPeel.bind_loadU8_ok h15
  clear h15
  have hcr' := hcr
  obtain ⟨rfl, -, -⟩ := checkRoot_ok hcr'
  obtain ⟨hd1, -⟩ := requireNonDup_ok hnd1
  obtain ⟨hd2, -⟩ := requireNonDup_ok hnd2
  have hsig2 : s.readU8 (signer + ABI.accIsSignerOffset) ≠ 0 := by
    unfold AccountView.isSigner at hsig
    obtain ⟨b', s1, e1, e2⟩ := (bind_ok_iff ..).mp hsig
    obtain ⟨rfl, rfl⟩ := (rawLoadU8_ok_iff ..).mp e1
    obtain ⟨rfl, -⟩ := (pure_ok_iff ..).mp e2
    simpa using hsig1
  have hb : (2 + BATCH_MAX : UInt64).toNat = 30 := rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, hb] at hn
  have hon' : s.readU8 (ix.ptr + 1) ≤ 1 := of_decide_eq_true hon
  obtain ⟨eA, -⟩ := (pubkeyEq_ok_iff ..).mp hA
  obtain ⟨eG, -⟩ := (pubkeyEq_ok_iff ..).mp hG
  obtain ⟨rfl, -⟩ := (pubkeyEq_ok_iff ..).mp hP0
  obtain ⟨rfl, -⟩ := (pubkeyEq_ok_iff ..).mp hP1
  refine ⟨(n, root, ix, progId), signer, ?_⟩
  dsimp only
  cases isA
  · cases isG
    · have nA := of_decide_eq_false eA.symm
      have nG := of_decide_eq_false eG.symm
      cases hp0 : (decide (readPubkey s (AccountView.keyPtr signer) =
          readPubkey s (AccountView.dataPtr root + RootOff.pauser0)) && s.readU8 (AccountView.dataPtr root + RootOff.armed0) == 1)
      · have nP0 : ¬ (readPubkey s (AccountView.keyPtr signer) = readPubkey s (AccountView.dataPtr root + RootOff.pauser0) ∧
            s.readU8 (AccountView.dataPtr root + RootOff.armed0) = 1) := fun ⟨e1, e2⟩ =>
          Bool.false_ne_true (hp0.symm.trans ((Bool.and_eq_true _ _).mpr ⟨decide_eq_true e1, beq_iff_eq.mpr e2⟩))
        cases hp1 : (decide (readPubkey s (AccountView.keyPtr signer) =
            readPubkey s (AccountView.dataPtr root + RootOff.pauser1)) && s.readU8 (AccountView.dataPtr root + RootOff.armed1) == 1)
        · simp only [hp0, hp1, Bool.false_eq_true, ↓reduceIte] at h16
          rw [if_pos (by decide)] at h16
          obtain ⟨hc, -⟩ := SvmPeel.bind_require_ok h16
          exact absurd hc (by decide)
        · simp only [hp0, hp1, Bool.false_eq_true, ↓reduceIte] at h16
          rw [if_pos (by decide)] at h16
          obtain ⟨-, h17⟩ := SvmPeel.bind_require_ok h16
          obtain ⟨ho1, h18⟩ := SvmPeel.bind_require_ok h17
          obtain ⟨w, hw, h19⟩ := SvmPeel.bind_pureM_ok h18
          obtain ⟨hw1, h20⟩ := SvmPeel.bind_require_ok h19
          rw [if_neg (by decide)] at h20
          have h21 := SvmPeel.bind_storeU8_ok h20
          obtain ⟨t', ht1, ht2⟩ := setPause_tail h21
          obtain ⟨rfl, -⟩ := isWritable_ok hw
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp1
          refine ⟨_, t', hp, hsg, hcr, hd1, hd2, hn.1.1, hn.1.2, hsig2, hon', ht1, ht2, Or.inr ⟨nA, nG, by simpa using ho1,
            by simpa using hw1, Or.inr ⟨nP0, hp1.1, hp1.2, rfl⟩⟩⟩
      · simp only [hp0, Bool.false_eq_true, ↓reduceIte] at h16
        rw [if_pos (by decide)] at h16
        obtain ⟨-, h17⟩ := SvmPeel.bind_require_ok h16
        obtain ⟨ho1, h18⟩ := SvmPeel.bind_require_ok h17
        obtain ⟨w, hw, h19⟩ := SvmPeel.bind_pureM_ok h18
        obtain ⟨hw1, h20⟩ := SvmPeel.bind_require_ok h19
        rw [if_pos (by decide)] at h20
        have h21 := SvmPeel.bind_storeU8_ok h20
        obtain ⟨t', ht1, ht2⟩ := setPause_tail h21
        obtain ⟨rfl, -⟩ := isWritable_ok hw
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp0
        refine ⟨_, t', hp, hsg, hcr, hd1, hd2, hn.1.1, hn.1.2, hsig2, hon', ht1, ht2, Or.inr ⟨nA, nG, by simpa using ho1,
          by simpa using hw1, Or.inl ⟨hp0.1, hp0.2, rfl⟩⟩⟩
    · simp only [Bool.false_eq_true, ↓reduceIte] at h16
      rw [if_neg (by decide)] at h16
      obtain ⟨t', ht1, ht2⟩ := setPause_tail h16
      exact ⟨s, t', hp, hsg, hcr, hd1, hd2, hn.1.1, hn.1.2, hsig2, hon', ht1, ht2,
        Or.inl ⟨Or.inr (of_decide_eq_true eG.symm), rfl⟩⟩
  · simp only [↓reduceIte] at h16
    rw [if_neg (by decide)] at h16
    obtain ⟨t', ht1, ht2⟩ := setPause_tail h16
    exact ⟨s, t', hp, hsg, hcr, hd1, hd2, hn.1.1, hn.1.2, hsig2, hon', ht1, ht2,
      Or.inl ⟨Or.inl (of_decide_eq_true eA.symm), rfl⟩⟩

theorem armed_frame (s : SvmState) (g : Ptr) :
    Frame s (s.writeU8 (g + RootOff.armed0) 0) (WSpan (g + RootOff.armed0) 2) ∧
    Frame s (s.writeU8 (g + RootOff.armed1) 0) (WSpan (g + RootOff.armed0) 2) :=
  ⟨(frame_writeU8 _ _ _).mono fun x hx => wspan_sub (A := RootOff.armed0) (n := 2) (by offs) (by offs) (by offs) hx,
   (frame_writeU8 _ _ _).mono fun x hx => wspan_sub (A := RootOff.armed0) (n := 2) (by offs) (by offs) (by offs) hx⟩

/-- **H3 (PF11, `pause_zeroes_record`)**: a successful `SetPause` run from `s` (accounts `0. root`, `1. signer`, `2.. feeds`,
    `n` accounts, `3 ≤ n ≤ 30`, `on = ix[1]`). `s1` is the state entering the feed loop (it differs from `s` at most in the root's
    two `armed` bytes). The listed feeds are the `n - 2` accounts at `FA c0 j = c0 + 10912·j` (`c0 = nextCursor signer`; each
    feed is non-duplicate and 576 B in `s1`, so `nextCursor (FA c0 j) = FA c0 (j+1)`), each with magic2 "PFDA" in `s1`. In the
    final state `t`: every listed feed has `paused = on`, and when `on = 1` its price word (data + 8) and publishSlot word
    (data + 24) are 0; `t` differs from `s1` only inside the feeds' data bytes `[8, 40)`. -/
theorem pause_zeroes_record {input : Ptr} {s t : SvmState} (h : handleSetPause input s = .ok () t) :
    ∃ (r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (signer : AccountView) (s1 : SvmState) (c0 : Ptr),
      parseIxOnly input s = .ok r s ∧ AccountView.nextCursor r.2.1 s = .ok signer s ∧
      checkRoot r.2.1 r.2.2.2 s = .ok (AccountView.dataPtr r.2.1) s ∧ 3 ≤ r.1.toNat ∧ r.1.toNat ≤ 30 ∧
      Frame s s1 (WSpan (AccountView.dataPtr r.2.1 + RootOff.armed0) 2) ∧
      AccountView.nextCursor signer s1 = .ok c0 s1 ∧
      Frame s1 t (PW c0 (r.1.toNat - 2)) ∧
      ∀ j, j < r.1.toNat - 2 →
        AccountView.nextCursor (FA c0 j) s1 = .ok (FA c0 (j + 1)) s1 ∧
        s1.readU64 (FA c0 j + ABI.accDataLenOffset) = FeedOff.size ∧
        s1.readU32 (AccountView.dataPtr (FA c0 j) + FeedOff.magic2) = MAGIC_PFDA ∧
        t.readU8 (AccountView.dataPtr (FA c0 j) + FeedOff.paused) = s.readU8 (r.2.2.1.ptr + 1) ∧
        (s.readU8 (r.2.2.1.ptr + 1) = 1 →
          t.readU64 (AccountView.dataPtr (FA c0 j) + Percolator.OracleAdapter.FeedOff.price) = 0 ∧
          t.readU64 (AccountView.dataPtr (FA c0 j) + Percolator.OracleAdapter.FeedOff.publishSlot) = 0) := by
  obtain ⟨r, signer, s1, t', hp, hsg, hcr, hd1, hd2, hn3, hn30, hsig, hon, hpc, hmem, hrole⟩ := setPause_core h
  obtain ⟨-, c0, hc0, I⟩ := pauseChain_ok hpc
  have e : min (r.1.toNat - 2) 28 = r.1.toNat - 2 := by omega
  rw [e] at I
  obtain ⟨F, P⟩ := I.of_mem_eq hmem
  have FS : Frame s s1 (WSpan (AccountView.dataPtr r.2.1 + RootOff.armed0) 2) := by
    rcases hrole with ⟨-, rfl⟩ | ⟨-, -, -, -, ⟨-, -, rfl⟩ | ⟨-, -, -, rfl⟩⟩
    · exact Frame.refl _ _
    · exact (armed_frame _ _).1
    · exact (armed_frame _ _).2
  refine ⟨r, signer, s1, c0, hp, hsg, hcr, hn3, hn30, FS, hc0, F, fun j hj => ?_⟩
  obtain ⟨p1, p2, p3, p4, p5⟩ := P j hj
  exact ⟨fa_next p1 p2, p2, p3, p4, p5⟩

theorem not_pw_below {root : UInt64} {K m B w : Nat} (hm : m ≤ 30) (hK : K + 10912 * 30 + 128 < 2 ^ 64)
    (hB : B + w ≤ K + 96) : ∀ c : UInt64, c.toNat < w → ¬ PW (root + UInt64.ofNat K) m (root + UInt64.ofNat B + c) := by
  intro c hc ⟨j, hj, hw⟩
  unfold FA at hw
  rw [addr_norm, show (96 : UInt64).toNat = 96 from rfl, addr_norm,
    UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at hw
  exact off_not_wspan (A := K + (10912 * j + 96)) (n := 32) (by omega) (by omega) (by omega) hc hw

theorem and_mask_le (x : UInt64) : (x &&& ABI.align8Mask).toNat ≤ x.toNat := by
  rw [UInt64.toNat_and]; exact Nat.and_le_left

/-- With the signer's data length `≤ 10 MiB` (Solana's MAX_PERMITTED_DATA_LENGTH; the runtime enforces it, this program does
    not), the feed cursors lie above the root's `armed` bytes: the feed writes cannot touch `armed0` / `armed1`. -/
theorem armed_survives {root signer c0 : Ptr} {s s1 t : SvmState} {m : Nat} (hm : m ≤ 30)
    (hsg : AccountView.nextCursor root s = .ok signer s) (hd1 : s.readU8 root = 0xFF)
    (hrl : s.readU64 (root + ABI.accDataLenOffset) = RootOff.size)
    (hs1 : Frame s s1 (WSpan (AccountView.dataPtr root + RootOff.armed0) 2))
    (hc0 : AccountView.nextCursor signer s1 = .ok c0 s1) (hd2 : s.readU8 signer = 0xFF)
    (hdl : (s.readU64 (signer + ABI.accDataLenOffset)).toNat ≤ 10485760) (F : Frame s1 t (PW c0 m)) :
    t.readU8 (AccountView.dataPtr root + RootOff.armed0) = s1.readU8 (AccountView.dataPtr root + RootOff.armed0) ∧
    t.readU8 (AccountView.dataPtr root + RootOff.armed1) = s1.readU8 (AccountView.dataPtr root + RootOff.armed1) := by
  have ea0 : AccountView.dataPtr root + RootOff.armed0 = root + UInt64.ofNat 224 := by
    unfold AccountView.dataPtr; rw [u64_add_assoc]; rfl
  have ea1 : AccountView.dataPtr root + RootOff.armed1 = root + UInt64.ofNat 225 := by
    unfold AccountView.dataPtr; rw [u64_add_assoc]; rfl
  rw [AccountView.nextCursor_exact] at hsg
  have es : signer = root + UInt64.ofNat 10528 := by
    have e1 : s.mem root = ABI.nonDupMarker := hd1
    rw [if_pos e1, hrl] at hsg
    obtain ⟨rfl, -⟩ := SvmStep.ok.inj hsg
    congr 1
  subst es
  rw [ea0] at hs1
  have N : ∀ (B w : Nat), B + w ≤ 2 ^ 64 → 226 ≤ B → ∀ c : UInt64, c.toNat < w →
      ¬ WSpan (root + UInt64.ofNat 224) 2 (root + UInt64.ofNat B + c) := fun B w h1 h2 c hc hw => by
    exact off_not_wspan (A := 224) (n := 2) (by omega) h1 (by omega) hc hw
  have hdup : s1.readU8 (root + UInt64.ofNat (10528 + 0)) = s.readU8 (root + UInt64.ofNat (10528 + 0)) :=
    readU8_off hs1 (by omega) (N _ 1 (by omega) (by omega))
  have hlen : s1.readU64 (root + UInt64.ofNat (10528 + 80)) = s.readU64 (root + UInt64.ofNat (10528 + 80)) :=
    readU64_off hs1 (by omega) (N _ 8 (by omega) (by omega))
  rw [AccountView.nextCursor_exact] at hc0
  have e1 : s1.mem (root + UInt64.ofNat 10528) = ABI.nonDupMarker := by
    show s1.readU8 _ = _; rw [← Nat.add_zero 10528, hdup]; exact hd2
  rw [if_pos e1] at hc0
  obtain ⟨rfl, -⟩ := SvmStep.ok.inj hc0
  have edl : root + UInt64.ofNat 10528 + ABI.accDataLenOffset = root + UInt64.ofNat (10528 + 80) := by
    rw [addr_norm]; rfl
  rw [edl, hlen] at F
  rw [edl] at hdl
  generalize hD : (s.readU64 (root + UInt64.ofNat (10528 + 80)) + ABI.accStrideRoundAdd) &&& ABI.align8Mask = D at F
  have hDle : D.toNat ≤ 10485760 + 10343 := by
    rw [← hD]
    refine Nat.le_trans (and_mask_le _) ?_
    rw [UInt64.toNat_add]
    have : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    rw [this]; omega
  rw [addr_norm] at F
  refine ⟨?_, ?_⟩
  · rw [ea0]
    exact readU8_off F (by omega) (not_pw_below hm (by omega) (by omega))
  · rw [ea1]
    exact readU8_off F (by omega) (not_pw_below hm (by omega) (by omega))

/-- **H2 (PF16, `pause_pauser_disarms`)**: a successful `SetPause` run from `s` whose signer (account 1) is neither the root's
    admin nor its guardian (key compare in `s`) had `on = ix[1] = 1` and a writable root, and matched an armed pauser: pauser 0
    (key = pauser0, `armed0 = 1`) or else pauser 1 (key = pauser1, `armed1 = 1`). That pauser's armed byte was 1 in `s`, is 0 in
    the state `s1` right after the disarm store (the rest of the run, the feed loop and a log, goes from `s1` to `t`), and is
    still 0 in the final state `t` whenever the signer's data length is at most 10 MiB (Solana's MAX_PERMITTED_DATA_LENGTH,
    enforced by the runtime, not by this program; ASSUMED). -/
theorem pause_pauser_disarms {input : Ptr} {s t : SvmState} (h : handleSetPause input s = .ok () t) :
    ∃ (r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (signer : AccountView),
      parseIxOnly input s = .ok r s ∧ AccountView.nextCursor r.2.1 s = .ok signer s ∧
      checkRoot r.2.1 r.2.2.2 s = .ok (AccountView.dataPtr r.2.1) s ∧
      (readPubkey s (AccountView.keyPtr signer) ≠ readPubkey s (AccountView.dataPtr r.2.1 + RootOff.admin) →
       readPubkey s (AccountView.keyPtr signer) ≠ readPubkey s (AccountView.dataPtr r.2.1 + RootOff.guardian) →
       s.readU8 (r.2.2.1.ptr + 1) = 1 ∧ s.readU8 (r.2.1 + ABI.accIsWritableOffset) ≠ 0 ∧
       ∃ armed : Ptr,
         ((readPubkey s (AccountView.keyPtr signer) = readPubkey s (AccountView.dataPtr r.2.1 + RootOff.pauser0) ∧
             armed = AccountView.dataPtr r.2.1 + RootOff.armed0) ∨
          (¬ (readPubkey s (AccountView.keyPtr signer) = readPubkey s (AccountView.dataPtr r.2.1 + RootOff.pauser0) ∧
               s.readU8 (AccountView.dataPtr r.2.1 + RootOff.armed0) = 1) ∧
             readPubkey s (AccountView.keyPtr signer) = readPubkey s (AccountView.dataPtr r.2.1 + RootOff.pauser1) ∧
             armed = AccountView.dataPtr r.2.1 + RootOff.armed1)) ∧
         s.readU8 armed = 1 ∧
         ∃ s1 t' : SvmState, s1 = s.writeU8 armed 0 ∧ s1.readU8 armed = 0 ∧
           pauseChain r.1 signer r.2.2.2 1 s1 = .ok () t' ∧ t.mem = t'.mem ∧
           ((s.readU64 (signer + ABI.accDataLenOffset)).toNat ≤ 10485760 → t.readU8 armed = 0)) := by
  obtain ⟨r, signer, s1, t', hp, hsg, hcr, hd1, hd2, hn3, hn30, hsig, hon, hpc, hmem, hrole⟩ := setPause_core h
  obtain ⟨-, -, -, hrl, -⟩ := checkRoot_ok hcr
  refine ⟨r, signer, hp, hsg, hcr, fun nA nG => ?_⟩
  rcases hrole with ⟨hAG, -⟩ | ⟨-, -, hon1, hw, hcase⟩
  · exfalso; rcases hAG with e | e
    · exact nA e
    · exact nG e
  rw [hon1] at hpc
  obtain ⟨-, c0, hc0, I⟩ := pauseChain_ok hpc
  obtain ⟨F, -⟩ := I.of_mem_eq hmem
  have hm : min (r.1.toNat - 2) 28 ≤ 30 := by omega
  rcases hcase with ⟨hk0, ha0, rfl⟩ | ⟨nP0, hk1, ha1, rfl⟩
  · refine ⟨hon1, hw, _, Or.inl ⟨hk0, rfl⟩, ha0, _, t', rfl, readU8_writeU8_same _ _ _, hpc, hmem, fun hdl => ?_⟩
    rw [(armed_survives hm hsg hd1 hrl (armed_frame _ _).1 hc0 hd2 hdl F).1]
    exact readU8_writeU8_same _ _ _
  · refine ⟨hon1, hw, _, Or.inr ⟨nP0, hk1, rfl⟩, ha1, _, t', rfl, readU8_writeU8_same _ _ _, hpc, hmem, fun hdl => ?_⟩
    rw [(armed_survives hm hsg hd1 hrl (armed_frame _ _).2 hc0 hd2 hdl F).2]
    exact readU8_writeU8_same _ _ _

/-- **H3, consequence for Toly's parser (`paused_record_refused`)**: `parseOracleFeed` (Percolator/OracleAdapter.lean:407) on a
    Custom feed whose price word is 0 succeeds only on the stale path: `allowStale = true`, the result is `(0, 0)`, and the record
    is not fresh (`¬ (pubSlot ≤ curSlot ∧ curSlot - pubSlot ≤ maxAge)`). So with `allowStale = false` it always fails. -/
theorem paused_record_refused {feed : AccountView} {kp op fp : Ptr} {pinFid allowStale : Bool}
    {maxAge curSlot curTs : UInt64} {r : UInt64 × UInt64} {s t : SvmState}
    (hprice : s.readU64 (AccountView.dataPtr feed + Percolator.OracleAdapter.FeedOff.price) = 0)
    (h : Companions.OldOracle.parseOracleFeed feed kp op fp Percolator.OracleAdapter.FEED_CUSTOM pinFid allowStale
      maxAge curSlot curTs s = .ok r t) :
    allowStale = true ∧ r = (0, 0) ∧
    ¬ (s.readU64 (AccountView.dataPtr feed + Percolator.OracleAdapter.FeedOff.publishSlot) ≤ curSlot ∧
        curSlot - s.readU64 (AccountView.dataPtr feed + Percolator.OracleAdapter.FeedOff.publishSlot) ≤ maxAge) := by
  unfold Companions.OldOracle.parseOracleFeed at h
  obtain ⟨_, _, h1⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, h2⟩ := SvmPeel.bind_require_ok h1
  obtain ⟨_, _, h3⟩ := SvmPeel.bind_pureM_ok h2
  obtain ⟨_, h4⟩ := SvmPeel.bind_require_ok h3
  obtain ⟨_, _, h5⟩ := SvmPeel.bind_pureM_ok h4
  dsimp only at h5
  rw [if_pos (by decide)] at h5
  obtain ⟨_, h6⟩ := SvmPeel.bind_require_ok h5
  have h7 := SvmPeel.bind_loadU32_ok h6
  obtain ⟨_, h8⟩ := SvmPeel.bind_require_ok h7
  have h9 := SvmPeel.bind_loadU64_ok h8
  have h10 := SvmPeel.bind_loadU64_ok h9
  have h11 := SvmPeel.bind_loadU64_ok h10
  clear h h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rw [hprice] at h11
  split at h11
  · rename_i hst
    split at h11
    · rename_i hal
      obtain ⟨rfl, -⟩ := (pure_ok_iff ..).mp (by simpa using h11)
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hst
      refine ⟨by simpa using hal, rfl, fun ⟨e1, e2⟩ => ?_⟩
      rcases hst with hs | hs
      · exact hs e1
      · exact hs e2
    · obtain ⟨_, _, hf, _⟩ := (bind_ok_iff ..).mp h11
      exact absurd hf (by simp [SolanaM.fail])
  · obtain ⟨hc, -⟩ := SvmPeel.bind_require_ok h11
    exact absurd hc (by decide)

/-- H3 + parser: with the paused record (price 0, publishSlot 0), a Custom parse succeeds only with `allowStale = true`, returns
    `(0, 0)`, and needs `curSlot > maxAge`; for `curSlot ≤ maxAge` it fails even with `allowStale`. -/
theorem paused_record_refused_zero {feed : AccountView} {kp op fp : Ptr} {pinFid allowStale : Bool}
    {maxAge curSlot curTs : UInt64} {r : UInt64 × UInt64} {s t : SvmState}
    (hprice : s.readU64 (AccountView.dataPtr feed + Percolator.OracleAdapter.FeedOff.price) = 0)
    (hpub : s.readU64 (AccountView.dataPtr feed + Percolator.OracleAdapter.FeedOff.publishSlot) = 0)
    (h : Companions.OldOracle.parseOracleFeed feed kp op fp Percolator.OracleAdapter.FEED_CUSTOM pinFid allowStale
      maxAge curSlot curTs s = .ok r t) :
    allowStale = true ∧ r = (0, 0) ∧ maxAge < curSlot := by
  obtain ⟨h1, h2, h3⟩ := paused_record_refused hprice h
  rw [hpub] at h3
  refine ⟨h1, h2, ?_⟩
  apply Classical.byContradiction; intro hn
  exact h3 ⟨UInt64.le_iff_toNat_le.mpr (by simp), by simpa using Classical.not_not.mp (fun hh => hn (by
    rw [UInt64.lt_iff_toNat_lt]; rw [UInt64.le_iff_toNat_le] at hh; simp at hh; omega))⟩

/-! ### H5 (PF14 / PF15) key invariants -/

theorem keysMax_toNat : KEYS_MAX.toNat = 8 := rfl

theorem u64_succ_le {i j : UInt64} (hi : ¬ i ≥ KEYS_MAX) (h : i ≤ j) (hne : j ≠ i) : i + 1 ≤ j := by
  have hi' : i.toNat < 8 := by
    have := mt UInt64.le_iff_toNat_le.mpr hi; rw [keysMax_toNat] at this; omega
  have hne' : j.toNat ≠ i.toNat := fun e => hne (UInt64.toNat_inj.mp e)
  rw [UInt64.le_iff_toNat_le] at h ⊢
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

theorem u64_le_succ {i j : UInt64} (hi : ¬ i ≥ KEYS_MAX) (h : i + 1 ≤ j) : i ≤ j := by
  have hi' : i.toNat < 8 := by
    have := mt UInt64.le_iff_toNat_le.mpr hi; rw [keysMax_toNat] at this; omega
  rw [UInt64.le_iff_toNat_le] at h ⊢
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)] at h
  omega

/-- `liveKeyDupLoop` success ⇒ no live key entry `j ∈ [i, 8)`, `j ≠ skip`, holds the 32 bytes at `kp` (all read in `s`). -/
theorem liveKeyDupLoop_ok {sd kp : Ptr} {skip i : UInt64} {u : Unit} {s t : SvmState}
    (h : liveKeyDupLoop sd kp skip i s = .ok u t) :
    ∀ j : UInt64, i ≤ j → j < KEYS_MAX → j ≠ skip → s.readU8 (keyEnt sd j + KeyOff.live) = 1 →
      readPubkey s (keyEnt sd j + KeyOff.key) ≠ readPubkey s kp := by
  rw [liveKeyDupLoop] at h
  split at h
  · rename_i hi
    intro j hij hj
    exfalso
    have hi' := UInt64.le_iff_toNat_le.mp hi
    rw [UInt64.le_iff_toNat_le] at hij; rw [UInt64.lt_iff_toNat_lt] at hj; omega
  · rename_i hi
    dsimp only at h
    split at h
    · rename_i hne
      have h1 := SvmPeel.bind_loadU8_ok h
      split at h1
      · rename_i hl
        obtain ⟨b, hb, h2⟩ := SvmPeel.bind_pureM_ok h1
        obtain ⟨hc, h3⟩ := SvmPeel.bind_require_ok h2
        have IH := liveKeyDupLoop_ok h3
        intro j hij hj hjs hlive
        by_cases hji : j = i
        · subst hji
          obtain ⟨rfl, -⟩ := (pubkeyEq_ok_iff ..).mp hb
          simpa using hc
        · exact IH j (u64_succ_le hi hij hji) hj hjs hlive
      · rename_i hl
        have IH := liveKeyDupLoop_ok h1
        intro j hij hj hjs hlive
        by_cases hji : j = i
        · subst hji; exact absurd (by simpa using hlive) hl
        · exact IH j (u64_succ_le hi hij hji) hj hjs hlive
    · rename_i hne
      have IH := liveKeyDupLoop_ok h
      intro j hij hj hjs hlive
      by_cases hji : j = i
      · subst hji; exact absurd (by simpa using hjs) hne
      · exact IH j (u64_succ_le hi hij hji) hj hjs hlive
termination_by (KEYS_MAX - i).toNat
decreasing_by all_goals (apply loop_dec; assumption)

/-- Converse: if no live entry `j ∈ [i, 8)`, `j ≠ skip`, holds the key at `kp`, the loop succeeds (state unchanged). -/
theorem liveKeyDupLoop_of {sd kp : Ptr} {skip i : UInt64} {s : SvmState}
    (hall : ∀ j : UInt64, i ≤ j → j < KEYS_MAX → j ≠ skip → s.readU8 (keyEnt sd j + KeyOff.live) = 1 →
      readPubkey s (keyEnt sd j + KeyOff.key) ≠ readPubkey s kp) :
    liveKeyDupLoop sd kp skip i s = .ok () s := by
  rw [liveKeyDupLoop]
  split
  · rfl
  · rename_i hi
    have IH : liveKeyDupLoop sd kp skip (i + 1) s = .ok () s :=
      liveKeyDupLoop_of fun j h1 h2 h3 h4 => hall j (u64_le_succ hi h1) h2 h3 h4
    dsimp only
    split
    · rename_i hne
      rw [bind_ok_iff]
      refine ⟨_, s, (loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩, ?_⟩
      split
      · rename_i hl
        rw [bind_ok_iff]
        refine ⟨_, s, (pubkeyEq_ok_iff ..).mpr ⟨rfl, rfl⟩, ?_⟩
        rw [bind_ok_iff]
        refine ⟨(), s, (require_ok_iff ..).mpr ⟨?_, rfl⟩, IH⟩
        have := hall i (UInt64.le_refl _) (UInt64.lt_iff_toNat_lt.mpr (by
          have := mt UInt64.le_iff_toNat_le.mpr hi; omega)) (by simpa using hne) (by simpa using hl)
        simpa using this
      · exact IH
    · exact IH
termination_by (KEYS_MAX - i).toNat
decreasing_by all_goals (apply loop_dec; assumption)

/-- PF14 on the set at `sd` in `s`: live key entries hold pairwise distinct keys. -/
def KeysDistinct (s : SvmState) (sd : Ptr) : Prop :=
  ∀ i j : UInt64, i < KEYS_MAX → j < KEYS_MAX → i ≠ j → s.readU8 (keyEnt sd i + KeyOff.live) = 1 →
    s.readU8 (keyEnt sd j + KeyOff.live) = 1 → readPubkey s (keyEnt sd i + KeyOff.key) ≠ readPubkey s (keyEnt sd j + KeyOff.key)

/-- PF15 on the set at `sd` in `s` (Nat): `nLive < 2k` and `k ≤ nLive` (`k` = the params' first word, `nLive` = byte 5). -/
def QuorumOk (s : SvmState) (sd : Ptr) : Prop :=
  (s.readU8 (sd + SetOff.nLive)).toNat < 2 * (s.readU64 (sd + SetOff.params)).toNat ∧
  (s.readU64 (sd + SetOff.params)).toNat ≤ (s.readU8 (sd + SetOff.nLive)).toNat

/-- The key region of the set: data bytes `[200, 584)`. -/
def KR (sd : Ptr) (x : Ptr) : Prop := WSpan (sd + SetOff.keys) 384 x

theorem and7_le (j : UInt64) : (j &&& 7).toNat ≤ 7 := by
  rw [UInt64.toNat_and]; exact Nat.and_le_right

theorem wspan_self (a d : UInt64) {n : Nat} (h : d.toNat < n) : WSpan a n (a + d) := by
  unfold WSpan
  rw [UInt64.toNat_add]
  have := a.toNat_lt; have := d.toNat_lt
  omega

theorem in_kr (sd : Ptr) (j o o2 c : UInt64) (h : o.toNat + o2.toNat + c.toNat < 48) : KR sd (keyEnt sd j + o + o2 + c) := by
  unfold KR keyEnt
  have hJ := and7_le j
  have hm : ((j &&& 7) * KeyOff.size).toNat = (j &&& 7).toNat * 48 := by
    rw [UInt64.toNat_mul, show KeyOff.size.toNat = 48 from rfl]; omega
  rw [u64_add_assoc (sd + SetOff.keys), u64_add_assoc (sd + SetOff.keys), u64_add_assoc (sd + SetOff.keys)]
  apply wspan_self
  have h1 : ((j &&& 7) * KeyOff.size + o).toNat = (j &&& 7).toNat * 48 + o.toNat := by
    rw [UInt64.toNat_add, hm]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : ((j &&& 7) * KeyOff.size + o + o2).toNat = (j &&& 7).toNat * 48 + o.toNat + o2.toNat := by
    rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  have h3 : ((j &&& 7) * KeyOff.size + o + o2 + c).toNat = (j &&& 7).toNat * 48 + o.toNat + o2.toNat + c.toNat := by
    rw [UInt64.toNat_add, h2]; exact Nat.mod_eq_of_lt (by omega)
  rw [h3]; omega

theorem readPubkey_congr {s1 s2 : SvmState} {p : UInt64}
    (h : ∀ o c : UInt64, o.toNat + c.toNat < 32 → s1.mem (p + o + c) = s2.mem (p + o + c)) :
    readPubkey s1 p = readPubkey s2 p := by
  unfold readPubkey
  have h0 : ∀ c : UInt64, c.toNat < 8 → s1.mem (p + c) = s2.mem (p + c) := fun c hc => by
    have := h 0 c (by simp; omega); rwa [UInt64.add_zero] at this
  rw [readU64_congr h0, readU64_congr (fun c hc => h 8 c (by simp; omega)),
    readU64_congr (fun c hc => h 16 c (by simp; omega)), readU64_congr (fun c hc => h 24 c (by simp; omega))]

/-- Agreement on the key region preserves every key entry's live byte and key. -/
theorem keys_of_agree {s t : SvmState} {sd : Ptr} (hA : ∀ x, KR sd x → t.mem x = s.mem x) (j : UInt64) :
    t.readU8 (keyEnt sd j + KeyOff.live) = s.readU8 (keyEnt sd j + KeyOff.live) ∧
    readPubkey t (keyEnt sd j + KeyOff.key) = readPubkey s (keyEnt sd j + KeyOff.key) := by
  refine ⟨readU8_congr fun c hc => ?_, readPubkey_congr fun o c hoc => ?_⟩
  · have := hA _ (in_kr sd j KeyOff.live 0 c (by simp [KeyOff.live]; omega))
    rwa [UInt64.add_zero] at this
  · exact hA _ (in_kr sd j KeyOff.key o c (by simp [KeyOff.key]; omega))

theorem keysDistinct_of_agree {s t : SvmState} {sd : Ptr} (hA : ∀ x, KR sd x → t.mem x = s.mem x)
    (hD : KeysDistinct s sd) : KeysDistinct t sd := by
  intro i j hi hj hij hli hlj
  rw [(keys_of_agree hA i).1] at hli; rw [(keys_of_agree hA j).1] at hlj
  rw [(keys_of_agree hA i).2, (keys_of_agree hA j).2]
  exact hD i j hi hj hij hli hlj

/-- A footprint at `sd + A` (`A + n ≤ 200`, no wrap) is disjoint from the key region. -/
theorem kr_disj {sd A x : UInt64} {n : Nat} (hA : A.toNat + n ≤ 200) (hk : KR sd x) : ¬ WSpan (sd + A) n x := by
  unfold KR WSpan at *
  simp only [UInt64.toNat_add, show SetOff.keys.toNat = 200 from rfl] at *
  have := sd.toNat_lt; have := A.toNat_lt; have := x.toNat_lt
  omega

theorem keysOk_nat {k n : UInt64} (hk : k.toNat ≤ 8) (h : keysOk k n = true) :
    n.toNat < 2 * k.toNat ∧ k.toNat ≤ n.toNat := by
  unfold keysOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at h
  rw [UInt64.toNat_mul, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem requireCanon_ok {p : Ptr} {u : Unit} {s t : SvmState} (h : requireCanon p s = .ok u t) :
    t = s ∧ paramsCanon (s.readU64 (p + ParOff.k)) (s.readU64 (p + ParOff.maxAgeSlots)) (s.readU64 (p + ParOff.maxAgeSecs))
      (s.readU64 (p + ParOff.maxFutureSecs)) (s.readU64 (p + ParOff.bandBps)) (s.readU64 (p + ParOff.confCapBps)) = true := by
  unfold requireCanon at h
  replace h := SvmPeel.bind_loadU64_ok h; replace h := SvmPeel.bind_loadU64_ok h; replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h; replace h := SvmPeel.bind_loadU64_ok h; replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨h1, h2⟩ := (require_ok_iff ..).mp h
  exact ⟨h2, h1⟩

theorem canon_k_le {k a b c d e : UInt64} (h : paramsCanon k a b c d e = true) : k.toNat ≤ 8 := by
  unfold paramsCanon at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have := UInt64.le_iff_toNat_le.mp h.1.1.1.1.1.1.1.1.1.2
  simpa [keysMax_toNat] using this

/-- `copyParams dst src` copies the `k` word (read before any store) and writes only the 48 bytes at `dst`. -/
theorem copyParams_k {dst src : Ptr} {u : Unit} {s t : SvmState} (h : copyParams dst src s = .ok u t) :
    t.readU64 (dst + ParOff.k) = s.readU64 (src + ParOff.k) ∧ Frame s t (WSpan dst 48) := by
  refine ⟨?_, (frame_copyParams h).1⟩
  cases u
  unfold copyParams at h
  replace h := SvmPeel.bind_loadU64_ok h; replace h := SvmPeel.bind_storeU64_ok h
  have F : ∀ (st : SvmState) (o v : UInt64), 8 ≤ o.toNat → o.toNat + 8 ≤ 48 →
      Frame st (st.writeU64 (dst + o) v) (WSpan (dst + 8) 40) := fun st o v h1 h2 =>
    (frame_writeU64 st _ v).mono fun x hx => wspan_sub (A := 8) (n := 40) (by decide) (by simpa using h1)
      (by simpa using h2) hx
  replace h := SvmPeel.bind_loadU64_ok h; replace h := SvmPeel.bind_storeU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h; replace h := SvmPeel.bind_storeU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h; replace h := SvmPeel.bind_storeU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h; replace h := SvmPeel.bind_storeU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨-, rfl⟩ := (storeU64_ok_iff ..).mp h
  rw [show dst + ParOff.k = dst + 0 from rfl]
  refine (readU64_frame_off (base := dst) (A := 8) (n := 40) ?_ (by decide) (by decide) (by decide)).trans
    (SvmState.readU64_writeU64_same s _ _)
  exact (((((F _ ParOff.maxAgeSlots _ (by decide) (by decide)).trans (F _ ParOff.maxAgeSecs _ (by decide) (by decide))).trans
    (F _ ParOff.maxFutureSecs _ (by decide) (by decide))).trans (F _ ParOff.bandBps _ (by decide) (by decide))).trans
    (F _ ParOff.confCapBps _ (by decide) (by decide))).mono fun x hx => by
      rcases hx with ((((hx | hx) | hx) | hx) | hx) <;> exact hx

theorem nLive_frame {s t : SvmState} {sd A : Ptr} {n : Nat} (F : Frame s t (WSpan (sd + A) n)) (h1 : A.toNat + n ≤ 2 ^ 64)
    (h2 : 6 ≤ A.toNat) : t.readU8 (sd + SetOff.nLive) = s.readU8 (sd + SetOff.nLive) :=
  readU8_frame_off F h1 (by decide) (Or.inr (by simp [SetOff.nLive]; omega))

theorem kr_agree {s t : SvmState} {sd A : Ptr} {n : Nat} (F : Frame s t (WSpan (sd + A) n)) (hA : A.toNat + n ≤ 200) :
    ∀ x, KR sd x → t.mem x = s.mem x := fun x hx => F x (kr_disj hA hx)

theorem params_k (sd : Ptr) : sd + SetOff.params + ParOff.k = sd + SetOff.params := by
  rw [show ParOff.k = 0 from rfl, UInt64.add_zero]

/-- **H5 (PF15, RevertTighten)**: a successful `RevertTighten` from `s` had the guardian's signature (`requireGuardian`), a set
    (`checkSet`), the `prev` block in the canon and `keysOk prev.k nLive` (both read in `s`); it copies `prev` into `params`
    (`t`'s params.k word = `s`'s prev.k word), writes only the 48 params bytes, so in `t`: `QuorumOk` (`nLive < 2k`, `k ≤ nLive`)
    holds outright, and PF14 (`KeysDistinct`) holds in `t` iff it held in `s` (keys untouched). -/
theorem revertTighten_keys {input : Ptr} {s t : SvmState} (h : handleRevertTighten input s = .ok () t) :
    ∃ (r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (root gu : AccountView),
      parseIxOnly input s = .ok r s ∧ AccountView.nextCursor r.2.1 s = .ok root s ∧ AccountView.nextCursor root s = .ok gu s ∧
      checkRoot root r.2.2.2 s = .ok (AccountView.dataPtr root) s ∧ requireGuardian (AccountView.dataPtr root) gu s = .ok () s ∧
      checkSet r.2.1 r.2.2.2 s = .ok (AccountView.dataPtr r.2.1) s ∧
      requireCanon (AccountView.dataPtr r.2.1 + SetOff.prev) s = .ok () s ∧
      keysOk (s.readU64 (AccountView.dataPtr r.2.1 + SetOff.prev + ParOff.k))
        (s.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toUInt64 = true ∧
      t.readU64 (AccountView.dataPtr r.2.1 + SetOff.params) = s.readU64 (AccountView.dataPtr r.2.1 + SetOff.prev + ParOff.k) ∧
      Frame s t (WSpan (AccountView.dataPtr r.2.1 + SetOff.params) 48) ∧
      QuorumOk t (AccountView.dataPtr r.2.1) ∧
      (KeysDistinct s (AccountView.dataPtr r.2.1) ↔ KeysDistinct t (AccountView.dataPtr r.2.1)) := by
  unfold handleRevertTighten at h
  obtain ⟨r, hp, h1⟩ := SvmPeel.bind_pureM_ok h
  clear h
  rcases r with ⟨n, set, ix, progId⟩
  dsimp only at h1
  obtain ⟨_, h2⟩ := SvmPeel.bind_require_ok h1
  obtain ⟨root, hroot, h3⟩ := SvmPeel.bind_pureM_ok h2
  obtain ⟨gu, hgu, h4⟩ := SvmPeel.bind_pureM_ok h3
  obtain ⟨_, _, h5⟩ := SvmPeel.bind_pureM_ok h4
  obtain ⟨_, _, h6⟩ := SvmPeel.bind_pureM_ok h5
  obtain ⟨_, _, h7⟩ := SvmPeel.bind_pureM_ok h6
  obtain ⟨g, hcr, h8⟩ := SvmPeel.bind_pureM_ok h7
  obtain ⟨u1, hgd, h9⟩ := SvmPeel.bind_pureM_ok h8
  obtain ⟨_, _, h10⟩ := SvmPeel.bind_pureM_ok h9
  obtain ⟨_, h11⟩ := SvmPeel.bind_require_ok h10
  obtain ⟨sd, hcs, h12⟩ := SvmPeel.bind_pureM_ok h11
  obtain ⟨u2, hcn, h13⟩ := SvmPeel.bind_pureM_ok h12
  have h14 := SvmPeel.bind_loadU64_ok h13
  have h15 := SvmPeel.bind_loadU8_ok h14
  obtain ⟨hk, h16⟩ := SvmPeel.bind_require_ok h15
  obtain ⟨_, t', hcp, h17⟩ := (bind_ok_iff ..).mp h16
  clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have h18 := SvmPeel.bind_loadU64_ok h17
  obtain ⟨hm, -, -⟩ := log64_ok h18
  obtain ⟨rfl, -, -⟩ := checkRoot_ok hcr
  obtain ⟨rfl, -, -⟩ := checkSet_ok hcs
  cases u1; cases u2
  obtain ⟨hk1, hF⟩ := copyParams_k hcp
  have hF' : Frame s t (WSpan (AccountView.dataPtr set + SetOff.params) 48) := fun x hx => by rw [hm]; exact hF x hx
  have hkk : t.readU64 (AccountView.dataPtr set + SetOff.params) =
      s.readU64 (AccountView.dataPtr set + SetOff.prev + ParOff.k) := by
    rw [readU64_of_mem_eq hm, ← params_k, hk1]
  have hnl := nLive_frame hF' (by decide) (by decide)
  have hk8 := canon_k_le (requireCanon_ok hcn).2
  have hq := keysOk_nat hk8 hk
  have hA := kr_agree hF' (by decide)
  refine ⟨_, root, gu, hp, hroot, hgu, hcr, hgd, hcs, hcn, hk, hkk, hF', ?_, ⟨keysDistinct_of_agree hA,
    keysDistinct_of_agree fun x hx => (hA x hx).symm⟩⟩
  unfold QuorumOk
  rw [hkk, hnl]
  simpa using hq

theorem and7_eq {j : UInt64} (hj : j < KEYS_MAX) : (j &&& 7).toNat = j.toNat := by
  rw [UInt64.toNat_and, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (by have := UInt64.lt_iff_toNat_lt.mp hj; rw [keysMax_toNat] at this; omega)

theorem keyEnt_mul (j : UInt64) : ((j &&& 7) * KeyOff.size).toNat = (j &&& 7).toNat * 48 := by
  have := and7_le j
  rw [UInt64.toNat_mul, show KeyOff.size.toNat = 48 from rfl]; omega

/-- Distinct key entries do not overlap. -/
theorem entry_entry {sd : Ptr} {i j o o2 c : UInt64} (hij : (i &&& 7).toNat ≠ (j &&& 7).toNat)
    (h : o.toNat + o2.toNat + c.toNat < 48) : ¬ WSpan (keyEnt sd i) 48 (keyEnt sd j + o + o2 + c) := by
  unfold keyEnt
  rw [u64_add_assoc (sd + SetOff.keys) _ o, u64_add_assoc (sd + SetOff.keys) _ o2]
  have hi := and7_le i; have hj := and7_le j
  have h1 : ((j &&& 7) * KeyOff.size + o).toNat = (j &&& 7).toNat * 48 + o.toNat := by
    rw [UInt64.toNat_add, keyEnt_mul]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : ((j &&& 7) * KeyOff.size + o + o2).toNat = (j &&& 7).toNat * 48 + o.toNat + o2.toNat := by
    rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  exact not_wspan_off (by rw [keyEnt_mul]; omega) (by rw [h2]; omega) (by rw [keyEnt_mul, h2]; omega)

theorem in32 (a k c : UInt64) (h : k.toNat + c.toNat < 32) : WSpan a 32 (a + k + c) := by
  rw [u64_add_assoc]; apply wspan_self
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; exact h

/-- `pubkeyCopy dst src` with disjoint 32-byte spans: the 32 bytes at `dst` then hold the key read at `src`. -/
theorem pubkeyCopy_read {dst src : Ptr} {u : Unit} {s s' : SvmState} (h : pubkeyCopy dst src s = .ok u s')
    (hd : ∀ x, WSpan src 32 x → ¬ WSpan dst 32 x) : readPubkey s' dst = readPubkey s src := by
  cases u
  unfold pubkeyCopy rawLoadU64 rawStoreU64 at h
  simp only [Bind.bind, SolanaM.bind] at h
  cases h
  have S : ∀ (k : UInt64), k.toNat + 8 ≤ 32 → ∀ x, WSpan (dst + k) 8 x → WSpan dst 32 x :=
    fun k hk x hx => wspan_sub0 (by decide) hk hx
  -- a write inside `dst`'s 32 bytes does not change a word of `src`
  have RS : ∀ (st : SvmState) (k k' : UInt64) (v : UInt64), k.toNat + 8 ≤ 32 → k'.toNat + 8 ≤ 32 →
      (st.writeU64 (dst + k) v).readU64 (src + k') = st.readU64 (src + k') := fun st k k' v hk hk' =>
    readU64_congr fun c hc => frame_writeU64 st _ v _ fun hw => hd _ (in32 src k' c (by omega)) (S k hk _ hw)
  have e0 : dst = dst + 0 := (UInt64.add_zero dst).symm
  have es : src = src + 0 := (UInt64.add_zero src).symm
  -- a later write at `dst + k` (k > k') does not change the word at `dst + k'`
  have RD : ∀ (st : SvmState) (k k' : UInt64) (v : UInt64), k.toNat + 8 ≤ 32 → k'.toNat + 8 ≤ k.toNat →
      (st.writeU64 (dst + k) v).readU64 (dst + k') = st.readU64 (dst + k') := fun st k k' v hk hk' =>
    readU64_frame_off (frame_writeU64 _ _ _) (by omega) (by omega) (Or.inr hk')
  have RD0 : ∀ (st : SvmState) (k : UInt64) (v : UInt64), k.toNat + 8 ≤ 32 → 8 ≤ k.toNat →
      (st.writeU64 (dst + k) v).readU64 dst = st.readU64 dst := fun st k v hk hk' => by
    have := RD st k 0 v hk (by simpa using hk'); rwa [UInt64.add_zero] at this
  have RS0 : ∀ (st : SvmState) (k' : UInt64) (v : UInt64), k'.toNat + 8 ≤ 32 →
      (st.writeU64 dst v).readU64 (src + k') = st.readU64 (src + k') := fun st k' v hk' => by
    have := RS st 0 k' v (by decide) hk'; rwa [UInt64.add_zero] at this
  unfold readPubkey
  congr 1
  · rw [RD0 _ 24 _ (by decide) (by decide), RD0 _ 16 _ (by decide) (by decide), RD0 _ 8 _ (by decide) (by decide),
      SvmState.readU64_writeU64_same]
  · rw [RD _ 24 8 _ (by decide) (by decide), RD _ 16 8 _ (by decide) (by decide), SvmState.readU64_writeU64_same,
      RS0 _ 8 _ (by decide)]
  · rw [RD _ 24 16 _ (by decide) (by decide), SvmState.readU64_writeU64_same, RS _ 8 16 _ (by decide) (by decide),
      RS0 _ 16 _ (by decide)]
  · rw [SvmState.readU64_writeU64_same, RS _ 16 24 _ (by decide) (by decide), RS _ 8 24 _ (by decide) (by decide),
      RS0 _ 24 _ (by decide)]

theorem wspan_disj_off {base A B x : UInt64} {n m : Nat} (hA : A.toNat + n ≤ 2 ^ 64) (hB : B.toNat + m ≤ 2 ^ 64)
    (hd : A.toNat + n ≤ B.toNat ∨ B.toNat + m ≤ A.toNat) (h1 : WSpan (base + A) n x) : ¬ WSpan (base + B) m x := by
  unfold WSpan at *
  rw [UInt64.toNat_add] at *
  have := base.toNat_lt; have := A.toNat_lt; have := B.toNat_lt; have := x.toNat_lt
  omega

/-- Agreement on one key entry's 48 bytes preserves its live byte and key. -/
theorem entry_agree {s t : SvmState} {sd : Ptr} {j : UInt64}
    (hA : ∀ o o2 c : UInt64, o.toNat + o2.toNat + c.toNat < 48 → t.mem (keyEnt sd j + o + o2 + c) = s.mem (keyEnt sd j + o + o2 + c)) :
    t.readU8 (keyEnt sd j + KeyOff.live) = s.readU8 (keyEnt sd j + KeyOff.live) ∧
    readPubkey t (keyEnt sd j + KeyOff.key) = readPubkey s (keyEnt sd j + KeyOff.key) := by
  refine ⟨readU8_congr fun c hc => ?_, readPubkey_congr fun o c hoc => ?_⟩
  · have := hA KeyOff.live 0 c (by simp [KeyOff.live]; omega)
    rwa [UInt64.add_zero] at this
  · exact hA KeyOff.key o c (by simp [KeyOff.key]; omega)

theorem keyEnt_eq (sd j : UInt64) : keyEnt sd j = sd + (SetOff.keys + (j &&& 7) * KeyOff.size) := by
  unfold keyEnt; rw [u64_add_assoc]

theorem keyOff_toNat (j : UInt64) : (SetOff.keys + (j &&& 7) * KeyOff.size).toNat = 200 + (j &&& 7).toNat * 48 := by
  have := and7_le j
  rw [UInt64.toNat_add, keyEnt_mul, show SetOff.keys.toNat = 200 from rfl]; exact Nat.mod_eq_of_lt (by omega)

theorem toUInt8_succ {b : UInt8} (h : b.toNat + 1 < 256) : ((b.toUInt64 + 1).toUInt8).toNat = b.toNat + 1 := by
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_add, UInt8.toNat_toUInt64]
  have := b.toNat_lt
  rw [show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

/-- **H5 (PF14/PF15, Apply on a set, `ix[1] = 0`)**: a successful `Apply` read the clock (state `sc`, equal to `s` at and above
    `s.stackSp`), found the set (`checkSet`) with a pending change, and:
    * AddKey (`pKind = 1`): index `idx = pIdx < 8` was not live, NO live entry held the payload key (`liveKeyDupLoop` over all 8),
      `keysOk k (nLive + 1)` (all in `sc`); in `t` entry `idx` is live with the payload key, every other entry's live byte and
      key are unchanged, `k` is unchanged, `nLive` is `nLive + 1` (as a byte); hence PF14 is preserved (`KeysDistinct sc → t`)
      and, with the canon bound `k ≤ 8` (enforced where `k` is written: InitSet / SetParams / Tighten / RevertTighten), PF15.
    * SetParams (`pKind ≠ 1`): the payload block was in the canon, `keysOk payload.k nLive` and `payload.k + 1 ≤ nLive` (v1.1); `t`'s params.k is the payload k,
      keys and nLive untouched: PF15 holds in `t` and PF14 is preserved. -/
theorem apply_set_keys {input : Ptr} {s t : SvmState} (h : handleApply input s = .ok () t) :
    ∃ (r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (sc : SvmState),
      parseIxOnly input s = .ok r s ∧ Companions.PushFeed.getClock s = .ok (s.slot, s.unixTimestamp) sc ∧
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sc.mem x = s.mem x) ∧
      (s.readU8 (r.2.2.1.ptr + 1) = 0 →
        checkSet r.2.1 r.2.2.2 sc = .ok (AccountView.dataPtr r.2.1) sc ∧
        ((sc.readU8 (AccountView.dataPtr r.2.1 + SetOff.pKind) = Kind.addKey ∧
          (sc.readU8 (AccountView.dataPtr r.2.1 + SetOff.pIdx)).toUInt64 < KEYS_MAX ∧
          sc.readU8 (keyEnt (AccountView.dataPtr r.2.1) (sc.readU8 (AccountView.dataPtr r.2.1 + SetOff.pIdx)).toUInt64 +
            KeyOff.live) = 0 ∧
          (∀ j : UInt64, j < KEYS_MAX → sc.readU8 (keyEnt (AccountView.dataPtr r.2.1) j + KeyOff.live) = 1 →
            readPubkey sc (keyEnt (AccountView.dataPtr r.2.1) j + KeyOff.key) ≠
              readPubkey sc (AccountView.dataPtr r.2.1 + SetOff.pPayload)) ∧
          keysOk (sc.readU64 (AccountView.dataPtr r.2.1 + SetOff.params))
            ((sc.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toUInt64 + 1) = true ∧
          t.readU8 (keyEnt (AccountView.dataPtr r.2.1) (sc.readU8 (AccountView.dataPtr r.2.1 + SetOff.pIdx)).toUInt64 +
            KeyOff.live) = 1 ∧
          readPubkey t (keyEnt (AccountView.dataPtr r.2.1) (sc.readU8 (AccountView.dataPtr r.2.1 + SetOff.pIdx)).toUInt64 +
            KeyOff.key) = readPubkey sc (AccountView.dataPtr r.2.1 + SetOff.pPayload) ∧
          (∀ j : UInt64, j < KEYS_MAX → j ≠ (sc.readU8 (AccountView.dataPtr r.2.1 + SetOff.pIdx)).toUInt64 →
            t.readU8 (keyEnt (AccountView.dataPtr r.2.1) j + KeyOff.live) =
              sc.readU8 (keyEnt (AccountView.dataPtr r.2.1) j + KeyOff.live) ∧
            readPubkey t (keyEnt (AccountView.dataPtr r.2.1) j + KeyOff.key) =
              readPubkey sc (keyEnt (AccountView.dataPtr r.2.1) j + KeyOff.key)) ∧
          t.readU64 (AccountView.dataPtr r.2.1 + SetOff.params) = sc.readU64 (AccountView.dataPtr r.2.1 + SetOff.params) ∧
          t.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive) =
            ((sc.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toUInt64 + 1).toUInt8 ∧
          ((sc.readU64 (AccountView.dataPtr r.2.1 + SetOff.params)).toNat ≤ 8 → QuorumOk t (AccountView.dataPtr r.2.1)) ∧
          (KeysDistinct sc (AccountView.dataPtr r.2.1) → KeysDistinct t (AccountView.dataPtr r.2.1))) ∨
         (sc.readU8 (AccountView.dataPtr r.2.1 + SetOff.pKind) ≠ Kind.addKey ∧
          requireCanon (AccountView.dataPtr r.2.1 + SetOff.pPayload) sc = .ok () sc ∧
          keysOk (sc.readU64 (AccountView.dataPtr r.2.1 + SetOff.pPayload + ParOff.k))
            (sc.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toUInt64 = true ∧
          (sc.readU64 (AccountView.dataPtr r.2.1 + SetOff.pPayload + ParOff.k)).toNat + 1 ≤
            (sc.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toNat ∧
          t.readU64 (AccountView.dataPtr r.2.1 + SetOff.params) =
            sc.readU64 (AccountView.dataPtr r.2.1 + SetOff.pPayload + ParOff.k) ∧
          QuorumOk t (AccountView.dataPtr r.2.1) ∧
          (t.readU64 (AccountView.dataPtr r.2.1 + SetOff.params)).toNat + 1 ≤
            (t.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toNat ∧
          (KeysDistinct sc (AccountView.dataPtr r.2.1) → KeysDistinct t (AccountView.dataPtr r.2.1))))) := by
  unfold handleApply at h
  obtain ⟨r, hp, h1⟩ := SvmPeel.bind_pureM_ok h
  clear h
  rcases r with ⟨n, tgt, ix, progId⟩
  dsimp only at h1
  obtain ⟨_, h2⟩ := SvmPeel.bind_require_ok h1
  have h3 := SvmPeel.bind_loadU8_ok h2
  obtain ⟨clk, sc, hclk, h4⟩ := (bind_ok_iff ..).mp h3
  clear h1 h2 h3
  obtain ⟨rfl, hsl, _, hsp, hmem⟩ := getClock_ok hclk
  refine ⟨_, sc, hp, hclk, hmem, fun hs0 => ?_⟩
  dsimp only at h4 ⊢
  have hsc : (s.readU8 (ix.ptr + 1) == 0) = true := by simpa using hs0
  rw [if_pos hsc] at h4
  obtain ⟨root, hroot, h5⟩ := SvmPeel.bind_pureM_ok h4
  obtain ⟨_, _, h6⟩ := SvmPeel.bind_pureM_ok h5
  obtain ⟨_, _, h7⟩ := SvmPeel.bind_pureM_ok h6
  obtain ⟨g, hcr, h8⟩ := SvmPeel.bind_pureM_ok h7
  obtain ⟨w, hw, h9⟩ := SvmPeel.bind_pureM_ok h8
  obtain ⟨_, h10⟩ := SvmPeel.bind_require_ok h9
  obtain ⟨sd, hcs, h11⟩ := SvmPeel.bind_pureM_ok h10
  have h12 := SvmPeel.bind_loadU8_ok h11
  obtain ⟨hkn, h13⟩ := SvmPeel.bind_require_ok h12
  have h14 := SvmPeel.bind_loadU64_ok h13
  obtain ⟨_, _, h15⟩ := SvmPeel.bind_pureM_ok h14
  have h16 := SvmPeel.bind_loadU8_ok h15
  have h17 := SvmPeel.bind_loadU64_ok h16
  clear h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have hcs' := hcs
  obtain ⟨rfl, -, -⟩ := checkSet_ok hcs'
  refine ⟨hcs, ?_⟩
  have ePK : AccountView.dataPtr tgt + (SetOff.params + ParOff.k) = AccountView.dataPtr tgt + SetOff.params := rfl
  rw [ePK] at h17
  split at h17
  · -- AddKey
    rename_i hkind
    left
    have b1 := SvmPeel.bind_loadU8_ok h17
    generalize hI : (sc.readU8 (AccountView.dataPtr tgt + SetOff.pIdx)).toUInt64 = idx at b1 ⊢
    obtain ⟨hidx, b2⟩ := SvmPeel.bind_require_ok b1
    have b3 := SvmPeel.bind_loadU8_ok b2
    obtain ⟨hl0, b4⟩ := SvmPeel.bind_require_ok b3
    obtain ⟨_, hdup, b5⟩ := SvmPeel.bind_pureM_ok b4
    obtain ⟨hk, b6⟩ := SvmPeel.bind_require_ok b5
    obtain ⟨_, s1, hpc, b7⟩ := (bind_ok_iff ..).mp b6
    have b8 := SvmPeel.bind_storeU64_ok b7
    have b9 := SvmPeel.bind_loadU32_ok b8
    obtain ⟨_, s3, hs3, b10⟩ := (bind_ok_iff ..).mp b9
    have b11 := SvmPeel.bind_storeU8_ok b10
    have b12 := SvmPeel.bind_storeU8_ok b11
    obtain ⟨_, s6, hzw, b13⟩ := (bind_ok_iff ..).mp b12
    obtain ⟨hm, -, -⟩ := log64_ok b13
    clear h17 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13
    obtain rfl := (storeU32_ok_iff ..).mp hs3
    generalize hsd : AccountView.dataPtr tgt = sd at hm hpc hdup hk hl0 hI hkind hzw ⊢
    generalize hs2 : s1.writeU64 (keyEnt sd idx + KeyOff.activeFrom) s.slot = s2 at hzw
    generalize hs3 : s2.writeU32 (keyEnt sd idx + KeyOff.gen) (s2.readU32 (keyEnt sd idx + KeyOff.gen) + 1) = s3 at hzw
    generalize hs4 : s3.writeU8 (keyEnt sd idx + KeyOff.live) 1 = s4 at hzw
    generalize hs5 : s4.writeU8 (sd + SetOff.nLive) ((sc.readU8 (sd + SetOff.nLive)).toUInt64 + 1).toUInt8 = s5 at hzw
    have Fp := (frame_pubkeyCopy hpc).1
    have F2 : Frame s1 s2 (WSpan (keyEnt sd idx + KeyOff.activeFrom) 8) := hs2 ▸ frame_writeU64 _ _ _
    have F3 : Frame s2 s3 (WSpan (keyEnt sd idx + KeyOff.gen) 4) := hs3 ▸ frame_writeU32 _ _ _
    have F4 : Frame s3 s4 (WSpan (keyEnt sd idx + KeyOff.live) 1) := hs4 ▸ frame_writeU8 _ _ _
    have F5 : Frame s4 s5 (WSpan (sd + SetOff.nLive) 1) := hs5 ▸ frame_writeU8 _ _ _
    have F6 : Frame s5 s6 (WSpan (sd + SetOff.pKind) 72) := by
      have e : PENDING_SET_WORDS.toNat * 8 = 72 := rfl
      rw [← e]; exact (frame_zeroWords hzw).1
    have FE' : Frame s1 s4 (WSpan (keyEnt sd idx + 32) 16) := ((F2.trans F3).trans F4).mono fun x hx => by
      rcases hx with (hx | hx) | hx
      · exact wspan_sub (A := 32) (n := 16) (by decide) (by offs) (by offs) hx
      · exact wspan_sub (A := 32) (n := 16) (by decide) (by simp [KeyOff.gen]) (by simp [KeyOff.gen]) hx
      · exact wspan_sub (A := 32) (n := 16) (by decide) (by offs) (by offs) hx
    have FE : Frame sc s4 (WSpan (keyEnt sd idx) 48) := (Fp.trans FE').mono fun x hx => by
      rcases hx with hx | hx
      · exact wspan_sub0 (by decide) (by offs) hx
      · exact wspan_sub0 (by decide) (by decide) hx
    have hidx' : idx < KEYS_MAX := by simpa using hidx
    have hJ := and7_eq hidx'
    have hEA := keyOff_toNat idx
    -- key-region bytes: unchanged by the nLive / pKind stores
    have T4 : ∀ x, KR sd x → t.mem x = s4.mem x := fun x hx => by
      rw [hm, F6 x (kr_disj (by offs) hx), F5 x (kr_disj (by offs) hx)]
    -- entries other than idx: unchanged
    have OTH : ∀ j : UInt64, j < KEYS_MAX → j ≠ idx →
        t.readU8 (keyEnt sd j + KeyOff.live) = sc.readU8 (keyEnt sd j + KeyOff.live) ∧
        readPubkey t (keyEnt sd j + KeyOff.key) = readPubkey sc (keyEnt sd j + KeyOff.key) := fun j hj hne =>
      entry_agree fun o o2 c hoc => by
        have hk := in_kr sd j o o2 c hoc
        rw [T4 _ hk]
        refine FE _ (entry_entry ?_ hoc)
        rw [hJ, and7_eq hj]
        exact fun e => hne (UInt64.toNat_inj.mp e).symm
    -- entry idx: live = 1, key = payload
    have eL : keyEnt sd idx + KeyOff.live = sd + (SetOff.keys + (idx &&& 7) * KeyOff.size + KeyOff.live) := by
      rw [keyEnt_eq, u64_add_assoc]
    have hEL : (SetOff.keys + (idx &&& 7) * KeyOff.size + KeyOff.live).toNat = 200 + (idx &&& 7).toNat * 48 + 44 := by
      have := and7_le idx
      rw [UInt64.toNat_add, hEA, show KeyOff.live.toNat = 44 from rfl]; exact Nat.mod_eq_of_lt (by omega)
    have hlive : t.readU8 (keyEnt sd idx + KeyOff.live) = 1 := by
      have := and7_le idx
      rw [readU8_of_mem_eq hm, eL, readU8_frame_off F6 (by offs) (by rw [hEL]; omega)
          (by rw [hEL, show SetOff.pKind.toNat = 104 from rfl]; omega),
        readU8_frame_off F5 (by offs) (by rw [hEL]; omega) (by rw [hEL, show SetOff.nLive.toNat = 5 from rfl]; omega),
        ← eL, ← hs4]
      exact readU8_writeU8_same _ _ _
    have hkey : readPubkey t (keyEnt sd idx + KeyOff.key) = readPubkey sc (sd + SetOff.pPayload) := by
      have h1 : readPubkey t (keyEnt sd idx + KeyOff.key) = readPubkey s1 (keyEnt sd idx + KeyOff.key) :=
        readPubkey_congr fun o c hoc => by
          have hk := in_kr sd idx KeyOff.key o c (by simp [KeyOff.key]; omega)
          rw [T4 _ hk]
          apply FE'
          rw [u64_add_assoc (keyEnt sd idx) KeyOff.key o]
          exact not_wspan_off (by decide) (by simp [KeyOff.key]; omega) (by simp [KeyOff.key]; omega)
      rw [h1]
      refine pubkeyCopy_read hpc fun x hx hy => ?_
      have eK : keyEnt sd idx + KeyOff.key = sd + (SetOff.keys + (idx &&& 7) * KeyOff.size + KeyOff.key) := by
        rw [keyEnt_eq, u64_add_assoc]
      rw [eK] at hy
      have := and7_le idx
      have hEK : (SetOff.keys + (idx &&& 7) * KeyOff.size + KeyOff.key).toNat = 200 + (idx &&& 7).toNat * 48 := by
        rw [UInt64.toNat_add, hEA, show KeyOff.key.toNat = 0 from rfl, Nat.add_zero]; exact Nat.mod_eq_of_lt (by omega)
      exact wspan_disj_off (A := SetOff.pPayload) (B := SetOff.keys + (idx &&& 7) * KeyOff.size + KeyOff.key) (by offs)
        (by rw [hEK]; omega) (Or.inl (by rw [hEK, show SetOff.pPayload.toNat = 128 from rfl]; omega)) hx hy
    -- k and nLive
    have hkt : t.readU64 (sd + SetOff.params) = sc.readU64 (sd + SetOff.params) := by
      have := and7_le idx
      rw [keyEnt_eq] at FE
      rw [readU64_of_mem_eq hm, readU64_frame_off F6 (by offs) (by offs) (by offs),
        readU64_frame_off F5 (by offs) (by offs) (by offs),
        readU64_frame_off FE (by rw [hEA]; omega) (by offs) (Or.inr (by rw [hEA]; simp [SetOff.params]; omega))]
    have hnt : t.readU8 (sd + SetOff.nLive) = ((sc.readU8 (sd + SetOff.nLive)).toUInt64 + 1).toUInt8 := by
      rw [readU8_of_mem_eq hm, nLive_frame F6 (by offs) (by offs), ← hs5]
      exact readU8_writeU8_same _ _ _
    have hdup' := liveKeyDupLoop_ok hdup
    refine ⟨by simpa using hkind, hidx', by simpa using hl0, fun j hj hl => hdup' j UInt64.zero_le hj
      (UInt64.ne_of_lt hj) hl, hk, hlive, hkey, OTH, hkt, hnt, fun hk8 => ?_, fun hD => ?_⟩
    · obtain ⟨q1, q2⟩ := keysOk_nat hk8 hk
      have hn1 : ((sc.readU8 (sd + SetOff.nLive)).toUInt64 + 1).toNat = (sc.readU8 (sd + SetOff.nLive)).toNat + 1 := by
        rw [UInt64.toNat_add, UInt8.toNat_toUInt64, show (1 : UInt64).toNat = 1 from rfl]
        have := (sc.readU8 (sd + SetOff.nLive)).toNat_lt; omega
      rw [hn1] at q1 q2
      unfold QuorumOk
      rw [hkt, hnt, toUInt8_succ (by omega)]
      omega
    · intro i j hi hj hij hli hlj
      by_cases hi' : i = idx
      · subst hi'
        have hj' : j ≠ i := fun e => hij e.symm
        obtain ⟨o1, o2⟩ := OTH j hj hj'
        rw [o1] at hlj
        rw [hkey, o2]
        exact fun e => hdup' j UInt64.zero_le hj (UInt64.ne_of_lt hj) hlj e.symm
      · by_cases hj' : j = idx
        · subst hj'
          obtain ⟨o1, o2⟩ := OTH i hi hi'
          rw [o1] at hli
          rw [hkey, o2]
          exact hdup' i UInt64.zero_le hi (UInt64.ne_of_lt hi) hli
        · obtain ⟨o1, o2⟩ := OTH i hi hi'
          obtain ⟨o3, o4⟩ := OTH j hj hj'
          rw [o1] at hli; rw [o3] at hlj; rw [o2, o4]
          exact hD i j hi hj hij hli hlj
  · -- SetParams
    rename_i hkind
    right
    obtain ⟨_, hcn, a1⟩ := SvmPeel.bind_pureM_ok h17
    have a2 := SvmPeel.bind_loadU64_ok a1
    obtain ⟨hk, a3⟩ := SvmPeel.bind_require_ok a2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨_, s5, hcp1, a4⟩ := (bind_ok_iff ..).mp a3
    obtain ⟨_, s6, hcp2, a5⟩ := (bind_ok_iff ..).mp a4
    obtain ⟨_, s7, hzw, a6⟩ := (bind_ok_iff ..).mp a5
    obtain ⟨hm, -, -⟩ := log64_ok a6
    clear h17 a1 a2 a3 a4 a5 a6
    obtain ⟨hk1, F1⟩ := copyParams_k hcp1
    obtain ⟨-, F2⟩ := copyParams_k hcp2
    have F3 : Frame s6 s7 (WSpan (AccountView.dataPtr tgt + SetOff.pKind) 72) := by
      have e : PENDING_SET_WORDS.toNat * 8 = 72 := rfl
      rw [← e]; exact (frame_zeroWords hzw).1
    have hkt : t.readU64 (AccountView.dataPtr tgt + SetOff.params) =
        sc.readU64 (AccountView.dataPtr tgt + SetOff.pPayload + ParOff.k) := by
      rw [readU64_of_mem_eq hm, readU64_frame_off F3 (by offs) (by offs) (by offs),
        readU64_frame_off F2 (by offs) (by offs) (by offs), ← params_k, hk1]
    have hnt : t.readU8 (AccountView.dataPtr tgt + SetOff.nLive) = sc.readU8 (AccountView.dataPtr tgt + SetOff.nLive) := by
      rw [readU8_of_mem_eq hm, nLive_frame F3 (by offs) (by offs), nLive_frame F2 (by offs) (by offs),
        nLive_frame F1 (by offs) (by offs)]
    have hk8 := canon_k_le (requireCanon_ok hcn).2
    have hq := keysOk_nat hk8 hk.1
    have hk2' := UInt64.le_iff_toNat_le.mp hk.2
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega), UInt8.toNat_toUInt64] at hk2'
    refine ⟨by simpa using hkind, hcn, hk.1, hk2', hkt, ?_, by rw [hkt, hnt]; exact hk2', fun hD => ?_⟩
    · unfold QuorumOk; rw [hkt, hnt]; simpa using hq
    · refine keysDistinct_of_agree (fun x hx => ?_) hD
      rw [hm, F3 x (kr_disj (by offs) hx), F2 x (kr_disj (by offs) hx), F1 x (kr_disj (by offs) hx)]

/-- **H5 (PF15, Tighten)**: a successful `Tighten` from `s` had the admin's signature, a set, the new block `par = ix + 8` in the
    canon, new `k ≥` current `k`, `nLive ≥ 3` and `k + 1 ≤ nLive` (all read in `s`). It writes only the set's params/prev bytes
    `[8, 104)` and the pending block `[104, 176)`, so PF14 holds in `t` iff in `s`, and `nLive` is unchanged. If the instruction's `k` word does not
    overlap the set's `prev` block (instruction data follows all accounts in the input buffer; ASSUMED), `t`'s params.k is the new
    `k`, and PF15 holds in `t` whenever the prior invariant `2·k_old > nLive` held in `s`. -/
theorem tighten_keys {input : Ptr} {s t : SvmState} (h : handleTighten input s = .ok () t) :
    ∃ (r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (root admin : AccountView),
      parseIxOnly input s = .ok r s ∧ AccountView.nextCursor r.2.1 s = .ok root s ∧
      AccountView.nextCursor root s = .ok admin s ∧
      checkRoot root r.2.2.2 s = .ok (AccountView.dataPtr root) s ∧ requireAdmin (AccountView.dataPtr root) admin s = .ok () s ∧
      checkSet r.2.1 r.2.2.2 s = .ok (AccountView.dataPtr r.2.1) s ∧
      requireCanon (r.2.2.1.ptr + 8) s = .ok () s ∧
      s.readU64 (AccountView.dataPtr r.2.1 + SetOff.params + ParOff.k) ≤ s.readU64 (r.2.2.1.ptr + 8 + ParOff.k) ∧
      3 ≤ (s.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toNat ∧
      (s.readU64 (r.2.2.1.ptr + 8 + ParOff.k)).toNat + 1 ≤ (s.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toNat ∧
      t.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive) = s.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive) ∧
      (KeysDistinct s (AccountView.dataPtr r.2.1) ↔ KeysDistinct t (AccountView.dataPtr r.2.1)) ∧
      ((∀ c : UInt64, c.toNat < 8 →
          ¬ WSpan (AccountView.dataPtr r.2.1 + SetOff.prev) 48 (r.2.2.1.ptr + 8 + ParOff.k + c)) →
        t.readU64 (AccountView.dataPtr r.2.1 + SetOff.params) = s.readU64 (r.2.2.1.ptr + 8 + ParOff.k) ∧
        ((s.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toNat <
            2 * (s.readU64 (AccountView.dataPtr r.2.1 + SetOff.params + ParOff.k)).toNat →
          QuorumOk t (AccountView.dataPtr r.2.1))) := by
  unfold handleTighten at h
  obtain ⟨r, hp, h1⟩ := SvmPeel.bind_pureM_ok h
  clear h
  rcases r with ⟨n, set, ix, progId⟩
  dsimp only at h1
  obtain ⟨_, h2⟩ := SvmPeel.bind_require_ok h1
  obtain ⟨root, hroot, h3⟩ := SvmPeel.bind_pureM_ok h2
  obtain ⟨admin, hadm, h4⟩ := SvmPeel.bind_pureM_ok h3
  obtain ⟨_, _, h5⟩ := SvmPeel.bind_pureM_ok h4
  obtain ⟨_, _, h6⟩ := SvmPeel.bind_pureM_ok h5
  obtain ⟨_, _, h7⟩ := SvmPeel.bind_pureM_ok h6
  obtain ⟨g, hcr, h8⟩ := SvmPeel.bind_pureM_ok h7
  obtain ⟨u1, hra, h9⟩ := SvmPeel.bind_pureM_ok h8
  obtain ⟨_, _, h10⟩ := SvmPeel.bind_pureM_ok h9
  obtain ⟨_, h11⟩ := SvmPeel.bind_require_ok h10
  obtain ⟨sd, hcs, h12⟩ := SvmPeel.bind_pureM_ok h11
  obtain ⟨u2, hcn, h13⟩ := SvmPeel.bind_pureM_ok h12
  clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have a1 := SvmPeel.bind_loadU64_ok h13
  have a2 := SvmPeel.bind_loadU64_ok a1
  have a3 := SvmPeel.bind_loadU64_ok a2
  have a4 := SvmPeel.bind_loadU64_ok a3
  have a5 := SvmPeel.bind_loadU64_ok a4
  have a6 := SvmPeel.bind_loadU64_ok a5
  have a7 := SvmPeel.bind_loadU64_ok a6
  have a8 := SvmPeel.bind_loadU64_ok a7
  have a9 := SvmPeel.bind_loadU64_ok a8
  have a10 := SvmPeel.bind_loadU64_ok a9
  have a11 := SvmPeel.bind_loadU64_ok a10
  have a12 := SvmPeel.bind_loadU64_ok a11
  obtain ⟨hT, a13⟩ := SvmPeel.bind_require_ok a12
  have a14 := SvmPeel.bind_loadU8_ok a13
  obtain ⟨hN, a15⟩ := SvmPeel.bind_require_ok a14
  obtain ⟨_, s5, hcp1, a16⟩ := (bind_ok_iff ..).mp a15
  obtain ⟨_, s6, hcp2, a17⟩ := (bind_ok_iff ..).mp a16
  obtain ⟨_, s7, hzw, a18⟩ := (bind_ok_iff ..).mp a17
  obtain ⟨hm, -, -⟩ := log64_ok a18
  clear h13 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18
  obtain ⟨rfl, -, -⟩ := checkRoot_ok hcr
  obtain ⟨rfl, -, -⟩ := checkSet_ok hcs
  cases u1; cases u2
  obtain ⟨-, F1⟩ := copyParams_k hcp1
  obtain ⟨hk2, F2⟩ := copyParams_k hcp2
  have F3 : Frame s6 s7 (WSpan (AccountView.dataPtr set + SetOff.pKind) 72) := by
    have e : PENDING_SET_WORDS.toNat * 8 = 72 := rfl
    rw [← e]; exact (frame_zeroWords hzw).1
  have hk8 := canon_k_le (requireCanon_ok hcn).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hT hN
  have hTk := UInt64.le_iff_toNat_le.mp hT.1.1.1.1.1
  obtain ⟨hN1, hN2⟩ := hN
  have hN1' := UInt64.le_iff_toNat_le.mp hN1
  have hN2' := UInt64.le_iff_toNat_le.mp hN2
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)] at hN2'
  rw [UInt8.toNat_toUInt64] at hN1' hN2'
  have hnt : t.readU8 (AccountView.dataPtr set + SetOff.nLive) = s.readU8 (AccountView.dataPtr set + SetOff.nLive) := by
    rw [readU8_of_mem_eq hm, nLive_frame F3 (by offs) (by offs), nLive_frame F2 (by offs) (by offs),
      nLive_frame F1 (by offs) (by offs)]
  have hA : ∀ x, KR (AccountView.dataPtr set) x → t.mem x = s.mem x := fun x hx => by
    rw [hm, F3 x (kr_disj (by offs) hx), F2 x (kr_disj (by offs) hx), F1 x (kr_disj (by offs) hx)]
  refine ⟨_, root, admin, hp, hroot, hadm, hcr, hra, hcs, hcn, hT.1.1.1.1.1, hN1', hN2', hnt,
    ⟨keysDistinct_of_agree hA, keysDistinct_of_agree fun x hx => (hA x hx).symm⟩, fun hdis => ?_⟩
  have hkt : t.readU64 (AccountView.dataPtr set + SetOff.params) = s.readU64 (ix.ptr + 8 + ParOff.k) := by
    rw [readU64_of_mem_eq hm, readU64_frame_off F3 (by offs) (by offs) (by offs), ← params_k, hk2]
    exact readU64_congr fun c hc => F1 _ (hdis c hc)
  refine ⟨hkt, fun hold => ?_⟩
  dsimp only at hold
  unfold QuorumOk
  rw [hkt, hnt]
  omega

/-- **H5 (PF14/PF15, RemoveKey)**: a successful `RemoveKey` from `s` had the admin's or guardian's signature, a set, an index
    `idx = ix[1] < 8` that was live (in `s`). In `t`: entry `idx` is not live, every other entry's live byte and key are
    unchanged, `k` is unchanged and `nLive` is `nLive - 1` (as a byte). Hence PF14 is preserved and `2k > nLive` is preserved
    (given `nLive ≥ 1` in `s`, which holds when `nLive` counts the live entries: ASSUMED). `k ≤ nLive` is NOT re-checked
    (by design: "stale beats wrong"); e.g. `k = 2, nLive = 2` gives `nLive = 1 < k` in `t`. -/
theorem removeKey_keys {input : Ptr} {s t : SvmState} (h : handleRemoveKey input s = .ok () t) :
    ∃ (r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (root signer : AccountView),
      parseIxOnly input s = .ok r s ∧ AccountView.nextCursor r.2.1 s = .ok root s ∧
      AccountView.nextCursor root s = .ok signer s ∧
      checkRoot root r.2.2.2 s = .ok (AccountView.dataPtr root) s ∧
      requireAdminOrGuardian (AccountView.dataPtr root) signer s = .ok () s ∧
      checkSet r.2.1 r.2.2.2 s = .ok (AccountView.dataPtr r.2.1) s ∧
      (s.readU8 (r.2.2.1.ptr + 1)).toUInt64 < KEYS_MAX ∧
      s.readU8 (keyEnt (AccountView.dataPtr r.2.1) (s.readU8 (r.2.2.1.ptr + 1)).toUInt64 + KeyOff.live) = 1 ∧
      t.readU8 (keyEnt (AccountView.dataPtr r.2.1) (s.readU8 (r.2.2.1.ptr + 1)).toUInt64 + KeyOff.live) = 0 ∧
      (∀ j : UInt64, j < KEYS_MAX → j ≠ (s.readU8 (r.2.2.1.ptr + 1)).toUInt64 →
        t.readU8 (keyEnt (AccountView.dataPtr r.2.1) j + KeyOff.live) =
          s.readU8 (keyEnt (AccountView.dataPtr r.2.1) j + KeyOff.live) ∧
        readPubkey t (keyEnt (AccountView.dataPtr r.2.1) j + KeyOff.key) =
          readPubkey s (keyEnt (AccountView.dataPtr r.2.1) j + KeyOff.key)) ∧
      t.readU64 (AccountView.dataPtr r.2.1 + SetOff.params) = s.readU64 (AccountView.dataPtr r.2.1 + SetOff.params) ∧
      t.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive) =
        ((s.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toUInt64 - 1).toUInt8 ∧
      (KeysDistinct s (AccountView.dataPtr r.2.1) → KeysDistinct t (AccountView.dataPtr r.2.1)) ∧
      (1 ≤ (s.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toNat →
        (s.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toNat <
          2 * (s.readU64 (AccountView.dataPtr r.2.1 + SetOff.params)).toNat →
        (t.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toNat <
          2 * (t.readU64 (AccountView.dataPtr r.2.1 + SetOff.params)).toNat) := by
  unfold handleRemoveKey at h
  obtain ⟨r, hp, h1⟩ := SvmPeel.bind_pureM_ok h
  clear h
  rcases r with ⟨n, set, ix, progId⟩
  dsimp only at h1
  obtain ⟨_, h2⟩ := SvmPeel.bind_require_ok h1
  obtain ⟨root, hroot, h3⟩ := SvmPeel.bind_pureM_ok h2
  obtain ⟨signer, hsg, h4⟩ := SvmPeel.bind_pureM_ok h3
  obtain ⟨_, _, h5⟩ := SvmPeel.bind_pureM_ok h4
  obtain ⟨_, _, h6⟩ := SvmPeel.bind_pureM_ok h5
  obtain ⟨_, _, h7⟩ := SvmPeel.bind_pureM_ok h6
  obtain ⟨g, hcr, h8⟩ := SvmPeel.bind_pureM_ok h7
  obtain ⟨u1, hra, h9⟩ := SvmPeel.bind_pureM_ok h8
  obtain ⟨_, _, h10⟩ := SvmPeel.bind_pureM_ok h9
  obtain ⟨_, h11⟩ := SvmPeel.bind_require_ok h10
  obtain ⟨sd, hcs, h12⟩ := SvmPeel.bind_pureM_ok h11
  have h13 := SvmPeel.bind_loadU8_ok h12
  obtain ⟨hidx, h14⟩ := SvmPeel.bind_require_ok h13
  have h15 := SvmPeel.bind_loadU8_ok h14
  obtain ⟨hl1, h16⟩ := SvmPeel.bind_require_ok h15
  have h17 := SvmPeel.bind_storeU8_ok h16
  have h18 := SvmPeel.bind_loadU32_ok h17
  obtain ⟨_, s3, hs3, h19⟩ := (bind_ok_iff ..).mp h18
  have h20 := SvmPeel.bind_loadU8_ok h19
  have h21 := SvmPeel.bind_storeU8_ok h20
  obtain ⟨hm, -, -⟩ := log64_ok h21
  clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
  obtain rfl := (storeU32_ok_iff ..).mp hs3
  obtain ⟨rfl, -, -⟩ := checkRoot_ok hcr
  obtain ⟨rfl, -, -⟩ := checkSet_ok hcs
  cases u1
  refine ⟨(n, set, ix, progId), root, signer, hp, hroot, hsg, hcr, hra, hcs, ?_⟩
  dsimp only
  generalize hI : (s.readU8 (ix.ptr + 1)).toUInt64 = idx at hidx hl1 hm ⊢
  generalize hsd : AccountView.dataPtr set = sd at hl1 hm ⊢
  generalize hs1 : s.writeU8 (keyEnt sd idx + KeyOff.live) 0 = s1 at hm
  generalize hs2 : s1.writeU32 (keyEnt sd idx + KeyOff.gen) (s1.readU32 (keyEnt sd idx + KeyOff.gen) + 1) = s2 at hm
  generalize hs3 : s2.writeU8 (sd + SetOff.nLive) ((s2.readU8 (sd + SetOff.nLive)).toUInt64 - 1).toUInt8 = s3' at hm
  have F1 : Frame s s1 (WSpan (keyEnt sd idx + KeyOff.live) 1) := hs1 ▸ frame_writeU8 _ _ _
  have F2 : Frame s1 s2 (WSpan (keyEnt sd idx + KeyOff.gen) 4) := hs2 ▸ frame_writeU32 _ _ _
  have F3 : Frame s2 s3' (WSpan (sd + SetOff.nLive) 1) := hs3 ▸ frame_writeU8 _ _ _
  have FE : Frame s s2 (WSpan (keyEnt sd idx) 48) := (F1.trans F2).mono fun x hx => by
    rcases hx with hx | hx
    · exact wspan_sub0 (by decide) (by offs) hx
    · exact wspan_sub0 (by decide) (by simp [KeyOff.gen]) hx
  have hidx' : idx < KEYS_MAX := by simpa using hidx
  have hJ := and7_eq hidx'
  have hEA := keyOff_toNat idx
  have hJ7 := and7_le idx
  have eE : keyEnt sd idx = sd + (SetOff.keys + (idx &&& 7) * KeyOff.size) := keyEnt_eq _ _
  have T2 : ∀ x, KR sd x → t.mem x = s2.mem x := fun x hx => by
    rw [hm, F3 x (kr_disj (by offs) hx)]
  have OTH : ∀ j : UInt64, j < KEYS_MAX → j ≠ idx →
      t.readU8 (keyEnt sd j + KeyOff.live) = s.readU8 (keyEnt sd j + KeyOff.live) ∧
      readPubkey t (keyEnt sd j + KeyOff.key) = readPubkey s (keyEnt sd j + KeyOff.key) := fun j hj hne =>
    entry_agree fun o o2 c hoc => by
      rw [T2 _ (in_kr sd j o o2 c hoc)]
      refine FE _ (entry_entry ?_ hoc)
      rw [hJ, and7_eq hj]
      exact fun e => hne (UInt64.toNat_inj.mp e).symm
  have hEL : (SetOff.keys + (idx &&& 7) * KeyOff.size + KeyOff.live).toNat = 200 + (idx &&& 7).toNat * 48 + 44 := by
    rw [UInt64.toNat_add, hEA, show KeyOff.live.toNat = 44 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have eL : keyEnt sd idx + KeyOff.live = sd + (SetOff.keys + (idx &&& 7) * KeyOff.size + KeyOff.live) := by
    rw [eE, u64_add_assoc]
  have hdead : t.readU8 (keyEnt sd idx + KeyOff.live) = 0 := by
    rw [readU8_of_mem_eq hm, eL, readU8_frame_off F3 (by offs) (by rw [hEL]; omega)
      (by rw [hEL, show SetOff.nLive.toNat = 5 from rfl]; omega), ← eL]
    have hg : s2.readU8 (keyEnt sd idx + KeyOff.live) = s1.readU8 (keyEnt sd idx + KeyOff.live) :=
      readU8_frame_off (base := keyEnt sd idx) F2 (by decide) (by decide) (by decide)
    rw [hg, ← hs1]
    exact readU8_writeU8_same _ _ _
  have hnl2 : s2.readU8 (sd + SetOff.nLive) = s.readU8 (sd + SetOff.nLive) := by
    rw [eE] at FE
    exact readU8_frame_off FE (by rw [hEA]; omega) (by offs) (Or.inr (by rw [hEA, show SetOff.nLive.toNat = 5 from rfl]; omega))
  have hkt : t.readU64 (sd + SetOff.params) = s.readU64 (sd + SetOff.params) := by
    rw [eE] at FE
    rw [readU64_of_mem_eq hm, readU64_frame_off F3 (by offs) (by offs) (by offs),
      readU64_frame_off FE (by rw [hEA]; omega) (by offs) (Or.inr (by rw [hEA, show SetOff.params.toNat = 8 from rfl]; omega))]
  have hnt : t.readU8 (sd + SetOff.nLive) = ((s.readU8 (sd + SetOff.nLive)).toUInt64 - 1).toUInt8 := by
    rw [readU8_of_mem_eq hm, ← hs3, readU8_writeU8_same, hnl2]
  refine ⟨hidx', by simpa using hl1, hdead, OTH, hkt, hnt,
    fun hD => ?_, fun h1 h2 => ?_⟩
  · intro i j hi hj hij hli hlj
    have hi' : i ≠ idx := fun e => by subst e; rw [hdead] at hli; exact absurd hli (by decide)
    have hj' : j ≠ idx := fun e => by subst e; rw [hdead] at hlj; exact absurd hlj (by decide)
    obtain ⟨o1, o2⟩ := OTH i hi hi'
    obtain ⟨o3, o4⟩ := OTH j hj hj'
    rw [o1] at hli; rw [o3] at hlj; rw [o2, o4]
    exact hD i j hi hj hij hli hlj
  · rw [hnt, hkt]
    have hlt := (s.readU8 (sd + SetOff.nLive)).toNat_lt
    have hle : (1 : UInt64) ≤ (s.readU8 (sd + SetOff.nLive)).toUInt64 :=
      UInt64.le_iff_toNat_le.mpr (by rw [UInt8.toNat_toUInt64]; exact h1)
    have e1 : (((s.readU8 (sd + SetOff.nLive)).toUInt64 - 1).toUInt8).toNat = (s.readU8 (sd + SetOff.nLive)).toNat - 1 := by
      rw [UInt64.toNat_toUInt8, UInt64.toNat_sub_of_le _ _ hle, UInt8.toNat_toUInt64,
        show (1 : UInt64).toNat = 1 from rfl]
      omega
    rw [e1]; omega

theorem kr_sub {sd x : Ptr} (h : KR sd x) : WSpan sd 640 x := by
  unfold KR at h
  exact wspan_sub0 (by decide) (by decide) h

/-- `initKeysLoop` writes only inside the set's key region. -/
theorem initKeysLoop_frame {sd src : Ptr} {nKeys nowSlot i : UInt64} {u : Unit} {s t : SvmState}
    (h : initKeysLoop sd src nKeys nowSlot i s = .ok u t) : Frame s t (KR sd) := by
  rw [initKeysLoop] at h
  split at h
  · obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h; exact Frame.refl _ _
  · rename_i hi
    dsimp only at h
    obtain ⟨_, _, h1⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨_, h2⟩ := SvmPeel.bind_require_ok h1
    obtain ⟨_, _, h3⟩ := SvmPeel.bind_pureM_ok h2
    obtain ⟨_, s1, hpc, h4⟩ := (bind_ok_iff ..).mp h3
    have h5 := SvmPeel.bind_storeU64_ok h4
    obtain ⟨_, s3, hs3, h6⟩ := (bind_ok_iff ..).mp h5
    have h7 := SvmPeel.bind_storeU8_ok h6
    have IH := initKeysLoop_frame h7
    obtain rfl := (storeU32_ok_iff ..).mp hs3
    have Fp := (frame_pubkeyCopy hpc).1
    have K : ∀ (o : UInt64) (n : Nat), o.toNat + n ≤ 48 → ∀ x, WSpan (keyEnt sd i + o) n x → KR sd x := by
      intro o n hon x hx
      have e : keyEnt sd i + o = sd + SetOff.keys + ((i &&& 7) * KeyOff.size + o) := by unfold keyEnt; rw [u64_add_assoc]
      rw [e] at hx
      have := and7_le i
      have hm : ((i &&& 7) * KeyOff.size + o).toNat = (i &&& 7).toNat * 48 + o.toNat := by
        rw [UInt64.toNat_add, keyEnt_mul]; exact Nat.mod_eq_of_lt (by have := o.toNat_lt; omega)
      exact wspan_sub0 (by decide) (by rw [hm]; omega) hx
    refine (((Fp.trans (frame_writeU64 _ _ _)).trans (frame_writeU32 _ _ _)).trans (frame_writeU8 _ _ _) |>.trans IH).mono
      fun x hx => ?_
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · exact K KeyOff.key 32 (by decide) x hx
    · exact K KeyOff.activeFrom 8 (by decide) x hx
    · exact K KeyOff.gen 4 (by decide) x hx
    · exact K KeyOff.live 1 (by decide) x hx
    · exact hx
termination_by (nKeys - i).toNat
decreasing_by all_goals (apply loop_dec; assumption)

/-- `offs` plus the set header offsets. -/
macro "offs2" : tactic => `(tactic| simp [SetOff.magic, SetOff.version, SetOff.nLive, SetOff.params, SetOff.prev,
  SetOff.pKind, SetOff.pPayload, ParOff.k, ParOff.size])

theorem root_of_set {set root : AccountView} {s : SvmState} (h : AccountView.nextCursor set s = .ok root s)
    (hd : s.readU8 set = 0xFF) (hl : s.readU64 (set + ABI.accDataLenOffset) = SetOff.size) :
    root = set + UInt64.ofNat 10976 := by
  rw [AccountView.nextCursor_exact] at h
  have e1 : s.mem set = ABI.nonDupMarker := hd
  rw [if_pos e1, hl] at h
  obtain ⟨rfl, -⟩ := SvmStep.ok.inj h
  rfl

/-- **H5 (PF15, InitSet)**: a successful `InitSet` from `s` had the admin's signature, a fresh set account of this program
    (owner, 640 B, magic 0), `3 ≤ nKeys = ix[1] ≤ 8`, the params `par = ix + 8` in the canon, `keysOk k nKeys` and
    `k + 1 ≤ nKeys` (all read in `s`). In `t` the nLive byte is `nKeys`; and if the instruction's `k` word lies outside the set's
    640 data bytes and at or above `s.stackSp` (instruction data follows all accounts in the input region; ASSUMED), `t`'s params.k
    is that `k`, so PF15 (`QuorumOk`) holds in `t`. (PF14 for InitSet: `initSet_distinct`.) -/
theorem initSet_keys {input : Ptr} {s t : SvmState} (h : handleInitSet input s = .ok () t) :
    ∃ (r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr) (root admin : AccountView),
      parseIxOnly input s = .ok r s ∧ AccountView.nextCursor r.2.1 s = .ok root s ∧
      AccountView.nextCursor root s = .ok admin s ∧
      checkRoot root r.2.2.2 s = .ok (AccountView.dataPtr root) s ∧ requireAdmin (AccountView.dataPtr root) admin s = .ok () s ∧
      readPubkey s (AccountView.ownerPtr r.2.1) = readPubkey s r.2.2.2 ∧
      s.readU64 (r.2.1 + ABI.accDataLenOffset) = SetOff.size ∧ s.readU32 (AccountView.dataPtr r.2.1 + SetOff.magic) = 0 ∧
      3 ≤ (s.readU8 (r.2.2.1.ptr + 1)).toNat ∧ (s.readU8 (r.2.2.1.ptr + 1)).toNat ≤ 8 ∧
      requireCanon (r.2.2.1.ptr + 8) s = .ok () s ∧
      keysOk (s.readU64 (r.2.2.1.ptr + 8 + ParOff.k)) (s.readU8 (r.2.2.1.ptr + 1)).toUInt64 = true ∧
      (s.readU64 (r.2.2.1.ptr + 8 + ParOff.k)).toNat + 1 ≤ (s.readU8 (r.2.2.1.ptr + 1)).toNat ∧
      (t.readU8 (AccountView.dataPtr r.2.1 + SetOff.nLive)).toNat = (s.readU8 (r.2.2.1.ptr + 1)).toNat ∧
      ((∀ c : UInt64, c.toNat < 8 → ¬ WSpan (AccountView.dataPtr r.2.1) 640 (r.2.2.1.ptr + 8 + ParOff.k + c) ∧
          s.stackSp.toNat ≤ (r.2.2.1.ptr + 8 + ParOff.k + c).toNat) →
        t.readU64 (AccountView.dataPtr r.2.1 + SetOff.params) = s.readU64 (r.2.2.1.ptr + 8 + ParOff.k) ∧
        QuorumOk t (AccountView.dataPtr r.2.1)) := by
  unfold handleInitSet at h
  obtain ⟨r, hp, h1⟩ := SvmPeel.bind_pureM_ok h
  clear h
  rcases r with ⟨n, set, ix, progId⟩
  dsimp only at h1
  obtain ⟨_, h2⟩ := SvmPeel.bind_require_ok h1
  obtain ⟨root, hroot, h3⟩ := SvmPeel.bind_pureM_ok h2
  obtain ⟨admin, hadm, h4⟩ := SvmPeel.bind_pureM_ok h3
  obtain ⟨_, hnd1, h5⟩ := SvmPeel.bind_pureM_ok h4
  obtain ⟨_, _, h6⟩ := SvmPeel.bind_pureM_ok h5
  obtain ⟨_, _, h7⟩ := SvmPeel.bind_pureM_ok h6
  obtain ⟨g, hcr, h8⟩ := SvmPeel.bind_pureM_ok h7
  obtain ⟨u1, hra, h9⟩ := SvmPeel.bind_pureM_ok h8
  obtain ⟨_, _, h10⟩ := SvmPeel.bind_pureM_ok h9
  obtain ⟨_, h11⟩ := SvmPeel.bind_require_ok h10
  obtain ⟨_, _, h12⟩ := SvmPeel.bind_pureM_ok h11
  obtain ⟨_, h13⟩ := SvmPeel.bind_require_ok h12
  obtain ⟨own, hown, h14⟩ := SvmPeel.bind_pureM_ok h13
  obtain ⟨hown1, h15⟩ := SvmPeel.bind_require_ok h14
  obtain ⟨dl, hdl, h16⟩ := SvmPeel.bind_pureM_ok h15
  obtain ⟨hdl1, h17⟩ := SvmPeel.bind_require_ok h16
  clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have b1 := SvmPeel.bind_loadU32_ok h17
  obtain ⟨hmag, b2⟩ := SvmPeel.bind_require_ok b1
  have b3 := SvmPeel.bind_loadU8_ok b2
  obtain ⟨hnk, b4⟩ := SvmPeel.bind_require_ok b3
  obtain ⟨_, b5⟩ := SvmPeel.bind_require_ok b4
  obtain ⟨u2, hcn, b6⟩ := SvmPeel.bind_pureM_ok b5
  have b7 := SvmPeel.bind_loadU64_ok b6
  obtain ⟨hk, b8⟩ := SvmPeel.bind_require_ok b7
  obtain ⟨_, s1, hz, b9⟩ := (bind_ok_iff ..).mp b8
  obtain ⟨clk, s2, hclk, b10⟩ := (bind_ok_iff ..).mp b9
  obtain ⟨_, s3, hik, b11⟩ := (bind_ok_iff ..).mp b10
  obtain ⟨_, s4, hcp1, b12⟩ := (bind_ok_iff ..).mp b11
  obtain ⟨_, s5, hcp2, b13⟩ := (bind_ok_iff ..).mp b12
  have b14 := SvmPeel.bind_storeU8_ok b13
  have b15 := SvmPeel.bind_storeU8_ok b14
  obtain ⟨_, s8, hs8, b16⟩ := (bind_ok_iff ..).mp b15
  have b17 := SvmPeel.bind_loadU64_ok b16
  have b18 := SvmPeel.bind_storeU64_ok b17
  obtain ⟨hm, -, -⟩ := log64_ok b18
  clear h17 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18
  obtain rfl := (storeU32_ok_iff ..).mp hs8
  have hcr' := hcr
  obtain ⟨rfl, -, -⟩ := checkRoot_ok hcr'
  obtain ⟨hd1, -⟩ := requireNonDup_ok hnd1
  cases u1; cases u2
  unfold AccountView.dataLen at hdl
  obtain ⟨rfl, -⟩ := (rawLoadU64_ok_iff ..).mp hdl
  obtain ⟨rfl, -⟩ := (pubkeyEq_ok_iff ..).mp hown
  simp only [beq_iff_eq, decide_eq_true_eq] at hdl1 hown1 hmag
  have er := root_of_set hroot hd1 hdl1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnk hk
  have hk8 := canon_k_le (requireCanon_ok hcn).2
  have hb := (s.readU8 (ix.ptr + 1)).toNat_lt
  have hnk1 := UInt64.le_iff_toNat_le.mp hnk.1
  have hnk2 := UInt64.le_iff_toNat_le.mp hnk.2
  rw [UInt8.toNat_toUInt64] at hnk1 hnk2
  have hk2 := UInt64.le_iff_toNat_le.mp hk.2
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega), UInt8.toNat_toUInt64] at hk2
  -- the last four stores, relative to `set`
  generalize hs6 : s5.writeU8 (AccountView.dataPtr set + SetOff.nLive) (s.readU8 (ix.ptr + 1)).toUInt64.toUInt8 = s6 at hm
  generalize hs7 : s6.writeU8 (AccountView.dataPtr set + SetOff.version) PF_VERSION = s7 at hm
  generalize hs8 : s7.writeU32 (AccountView.dataPtr set + SetOff.magic) MAGIC_PSET = s8' at hm
  have F6 : Frame s6 s7 (WSpan (AccountView.dataPtr set + SetOff.version) 1) := hs7 ▸ frame_writeU8 _ _ _
  have F7 : Frame s7 s8' (WSpan (AccountView.dataPtr set + SetOff.magic) 4) := hs8 ▸ frame_writeU32 _ _ _
  have F8 := frame_writeU64 s8' (AccountView.dataPtr (set + UInt64.ofNat 10976) + RootOff.setCount)
    (s8'.readU64 (AccountView.dataPtr (set + UInt64.ofNat 10976) + RootOff.setCount) + 1)
  rw [er] at hm
  have eG : AccountView.dataPtr (set + UInt64.ofNat 10976) + RootOff.setCount = set + UInt64.ofNat 11216 := by
    unfold AccountView.dataPtr; rw [u64_add_assoc, u64_add_assoc]; rfl
  rw [eG] at F8 hm
  have eN : AccountView.dataPtr set + SetOff.nLive = set + UInt64.ofNat 93 := by
    unfold AccountView.dataPtr; rw [u64_add_assoc]; rfl
  have eP : AccountView.dataPtr set + SetOff.params = set + UInt64.ofNat 96 := by
    unfold AccountView.dataPtr; rw [u64_add_assoc]; rfl
  have hnt : (t.readU8 (AccountView.dataPtr set + SetOff.nLive)).toNat = (s.readU8 (ix.ptr + 1)).toNat := by
    rw [readU8_of_mem_eq hm, eN, readU8_off F8 (by omega) fun c hc => off_not_wspan (by omega) (by omega) (by omega) hc,
      ← eN, readU8_frame_off F7 (by offs2) (by offs2) (by offs2), readU8_frame_off F6 (by offs2) (by offs2) (by offs2), ← hs6,
      readU8_writeU8_same]
    simp only [UInt64.toNat_toUInt8, UInt8.toNat_toUInt64]
    omega
  refine ⟨_, root, admin, hp, hroot, hadm, hcr, hra, hown1, hdl1, hmag, hnk1, hnk2, hcn, hk.1, hk2, hnt, fun hpar => ?_⟩
  -- the k word
  obtain ⟨hk1, -⟩ := copyParams_k hcp1
  obtain ⟨-, F5⟩ := copyParams_k hcp2
  have F5' : Frame s5 s6 (WSpan (AccountView.dataPtr set + SetOff.nLive) 1) := hs6 ▸ frame_writeU8 _ _ _
  have hkt : t.readU64 (AccountView.dataPtr set + SetOff.params) = s3.readU64 (ix.ptr + 8 + ParOff.k) := by
    rw [readU64_of_mem_eq hm, eP, readU64_off F8 (by omega) fun c hc => off_not_wspan (by omega) (by omega) (by omega) hc,
      ← eP, readU64_frame_off F7 (by offs2) (by offs2) (by offs2), readU64_frame_off F6 (by offs2) (by offs2) (by offs2),
      readU64_frame_off F5' (by offs2) (by offs2) (by offs2), readU64_frame_off F5 (by offs2) (by offs2) (by offs2),
      ← params_k, hk1]
  have hz' := frame_zeroWords hz
  have hz1 : Frame s s1 (WSpan (AccountView.dataPtr set) 640) := hz'.1.mono fun x hx => by
    rw [UInt64.add_zero] at hx; exact hx
  obtain ⟨-, -, -, -, hmem⟩ := getClock_ok hclk
  have hik1 := initKeysLoop_frame hik
  have hs3 : s3.readU64 (ix.ptr + 8 + ParOff.k) = s.readU64 (ix.ptr + 8 + ParOff.k) := readU64_congr fun c hc => by
    obtain ⟨p1, p2⟩ := hpar c hc
    rw [hik1 _ (fun hk => p1 (kr_sub hk)), hmem _ (by rw [hz'.2]; exact p2), hz1 _ p1]
  rw [hs3] at hkt
  refine ⟨hkt, ?_⟩
  have hq := keysOk_nat hk8 hk.1
  rw [UInt8.toNat_toUInt64] at hq
  unfold QuorumOk
  rw [hkt, hnt]
  exact hq

/-! ### Non-vacuity witnesses for the gate section -/

/-- A concrete Custom FEED record at account 0 with price 0: `parseOracleFeed` succeeds only via `allowStale` (stale record),
    returning `(0, 0)` — the hypotheses of `paused_record_refused` are satisfiable. -/
def pausedFeedState : SvmState :=
  { mem := fun a => if a = 80 then 64 else if a = 88 then 0x46 else if a = 89 then 0x45 else if a = 90 then 0x45
      else if a = 91 then 0x44 else 0 }

theorem paused_record_refused_nonvacuous :
    pausedFeedState.readU64 (AccountView.dataPtr 0 + Percolator.OracleAdapter.FeedOff.price) = 0 ∧
    Companions.OldOracle.parseOracleFeed 0 (AccountView.keyPtr 0) (AccountView.ownerPtr 0) 0
      Percolator.OracleAdapter.FEED_CUSTOM false true 10 100 0 pausedFeedState = .ok (0, 0) pausedFeedState := by
  constructor
  · rfl
  · rfl

/-- The same record is refused without `allowStale`. -/
theorem paused_record_refused_strict :
    ∀ r t, Companions.OldOracle.parseOracleFeed 0 (AccountView.keyPtr 0) (AccountView.ownerPtr 0) 0
      Percolator.OracleAdapter.FEED_CUSTOM false false 10 100 0 pausedFeedState ≠ .ok r t := by
  intro r t h
  exact absurd (paused_record_refused paused_record_refused_nonvacuous.1 h).1 (by decide)

example : keysOk 2 3 = true ∧ keysOk 3 5 = true := by decide
example : ¬ (2 ≤ 2 - 1) := by decide  -- RemoveKey from k = 2, nLive = 2 leaves nLive = 1 < k (PF15 k ≤ nLive not kept)

theorem kr_of_entry {sd : Ptr} {i o : UInt64} {n : Nat} (hon : o.toNat + n ≤ 48) {x : Ptr}
    (hx : WSpan (keyEnt sd i + o) n x) : KR sd x := by
  have e : keyEnt sd i + o = sd + SetOff.keys + ((i &&& 7) * KeyOff.size + o) := by unfold keyEnt; rw [u64_add_assoc]
  rw [e] at hx
  have := and7_le i
  have hm : ((i &&& 7) * KeyOff.size + o).toNat = (i &&& 7).toNat * 48 + o.toNat := by
    rw [UInt64.toNat_add, keyEnt_mul]; exact Nat.mod_eq_of_lt (by have := o.toNat_lt; omega)
  exact wspan_sub0 (by decide) (by rw [hm]; omega) hx

/-- PF14 through `initKeysLoop`: each step writes entry `i` with the key at `src + 32 i`, which `liveKeyDupLoop` found different
    from every live key, so pairwise distinctness of live keys is preserved (the source keys must not overlap the key region). -/
theorem initKeysLoop_distinct {sd src : Ptr} {nKeys nowSlot i : UInt64} {u : Unit} {σ t : SvmState}
    (h : initKeysLoop sd src nKeys nowSlot i σ = .ok u t) (hn : nKeys ≤ KEYS_MAX)
    (hsrc : ∀ k : UInt64, k < nKeys → ∀ x, WSpan (src + k * 32) 32 x → ¬ KR sd x)
    (hD : KeysDistinct σ sd) : KeysDistinct t sd := by
  rw [initKeysLoop] at h
  split at h
  · obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h; exact hD
  · rename_i hi
    dsimp only at h
    obtain ⟨_, _, h1⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨_, h2⟩ := SvmPeel.bind_require_ok h1
    obtain ⟨_, hdup, h3⟩ := SvmPeel.bind_pureM_ok h2
    obtain ⟨_, s1, hpc, h4⟩ := (bind_ok_iff ..).mp h3
    have h5 := SvmPeel.bind_storeU64_ok h4
    obtain ⟨_, s3, hs3, h6⟩ := (bind_ok_iff ..).mp h5
    have h7 := SvmPeel.bind_storeU8_ok h6
    clear h h1 h2 h3 h4 h5 h6
    obtain rfl := (storeU32_ok_iff ..).mp hs3
    have hik : i < nKeys := by
      have := mt UInt64.le_iff_toNat_le.mpr hi; exact UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hi8 : i < KEYS_MAX := UInt64.lt_of_lt_of_le hik hn
    have hJ := and7_eq hi8
    refine initKeysLoop_distinct h7 hn hsrc ?_
    -- the state after step i
    have Fp := (frame_pubkeyCopy hpc).1
    have FE' : Frame s1 (((s1.writeU64 (keyEnt sd i + KeyOff.activeFrom) nowSlot).writeU32 (keyEnt sd i + KeyOff.gen) 1).writeU8
        (keyEnt sd i + KeyOff.live) 1) (WSpan (keyEnt sd i + 32) 16) :=
      (((frame_writeU64 _ _ _).trans (frame_writeU32 _ _ _)).trans (frame_writeU8 _ _ _)).mono fun x hx => by
        rcases hx with (hx | hx) | hx
        · exact wspan_sub (A := 32) (n := 16) (by decide) (by offs) (by offs) hx
        · exact wspan_sub (A := 32) (n := 16) (by decide) (by simp [KeyOff.gen]) (by simp [KeyOff.gen]) hx
        · exact wspan_sub (A := 32) (n := 16) (by decide) (by offs) (by offs) hx
    have FE := (Fp.trans FE').mono (V := WSpan (keyEnt sd i) 48) fun x hx => by
      rcases hx with hx | hx
      · exact wspan_sub0 (by decide) (by offs) hx
      · exact wspan_sub0 (by decide) (by decide) hx
    generalize ((s1.writeU64 (keyEnt sd i + KeyOff.activeFrom) nowSlot).writeU32 (keyEnt sd i + KeyOff.gen) 1).writeU8
        (keyEnt sd i + KeyOff.live) 1 = σ' at FE FE'
    have OTH : ∀ j : UInt64, j < KEYS_MAX → j ≠ i →
        σ'.readU8 (keyEnt sd j + KeyOff.live) = σ.readU8 (keyEnt sd j + KeyOff.live) ∧
        readPubkey σ' (keyEnt sd j + KeyOff.key) = readPubkey σ (keyEnt sd j + KeyOff.key) := fun j hj hne =>
      entry_agree fun o o2 c hoc => by
        refine FE _ (entry_entry ?_ hoc)
        rw [hJ, and7_eq hj]
        exact fun e => hne (UInt64.toNat_inj.mp e).symm
    have hkey : readPubkey σ' (keyEnt sd i + KeyOff.key) = readPubkey σ (src + i * 32) := by
      have h1 : readPubkey σ' (keyEnt sd i + KeyOff.key) = readPubkey s1 (keyEnt sd i + KeyOff.key) :=
        readPubkey_congr fun o c hoc => by
          apply FE'
          rw [u64_add_assoc (keyEnt sd i) KeyOff.key o]
          exact not_wspan_off (by decide) (by simp [KeyOff.key]; omega) (by simp [KeyOff.key]; omega)
      rw [h1]
      exact pubkeyCopy_read hpc fun x hx hy => hsrc i hik x hx (kr_of_entry (by decide) hy)
    have hdup' := liveKeyDupLoop_ok hdup
    intro a b ha hb hab hla hlb
    by_cases ha' : a = i
    · subst ha'
      have hb' : b ≠ a := fun e => hab e.symm
      obtain ⟨o1, o2⟩ := OTH b hb hb'
      rw [o1] at hlb
      rw [hkey, o2]
      exact fun e => hdup' b UInt64.zero_le hb (UInt64.ne_of_lt hb) hlb e.symm
    · by_cases hb' : b = i
      · subst hb'
        obtain ⟨o1, o2⟩ := OTH a ha ha'
        rw [o1] at hla
        rw [hkey, o2]
        exact hdup' a UInt64.zero_le ha (UInt64.ne_of_lt ha) hla
      · obtain ⟨o1, o2⟩ := OTH a ha ha'
        obtain ⟨o3, o4⟩ := OTH b hb hb'
        rw [o1] at hla; rw [o3] at hlb; rw [o2, o4]
        exact hD a b ha hb hab hla hlb
termination_by (nKeys - i).toNat
decreasing_by all_goals (apply loop_dec; assumption)

theorem kr_toNat {sd x : Ptr} (hv : sd.toNat + 640 < 2 ^ 64) (hx : KR sd x) :
    sd.toNat + 200 ≤ x.toNat ∧ x.toNat < sd.toNat + 584 := by
  unfold KR WSpan at hx
  simp only [UInt64.toNat_add, show SetOff.keys.toNat = 200 from rfl] at hx
  have := x.toNat_lt
  rw [Nat.mod_eq_of_lt (a := sd.toNat + 200) (by omega)] at hx
  omega

/-- **H5 (PF14, InitSet)**: after a successful `InitSet` the live keys of the new set are pairwise distinct (`KeysDistinct t`):
    `zeroWords` clears all 8 entries (no live key), and each of the `nKeys` inserts is checked against every live entry
    (`initKeysLoop_distinct`); the later stores miss the key region. ASSUMED (input layout, not checked by the program): the
    set's 640 data bytes do not wrap the address space, its key region is at or above `s.stackSp` (the clock buffer is on the
    stack, below the input region), and the instruction's key list does not overlap the key region (ix data follows all
    accounts). -/
theorem initSet_distinct {input : Ptr} {s t : SvmState} (h : handleInitSet input s = .ok () t) :
    ∃ r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr, parseIxOnly input s = .ok r s ∧
      ((AccountView.dataPtr r.2.1).toNat + 640 < 2 ^ 64 →
       (∀ x, KR (AccountView.dataPtr r.2.1) x → s.stackSp.toNat ≤ x.toNat) →
       (∀ k : UInt64, k.toNat < (s.readU8 (r.2.2.1.ptr + 1)).toNat → ∀ x,
          WSpan (r.2.2.1.ptr + 8 + ParOff.size + k * 32) 32 x → ¬ KR (AccountView.dataPtr r.2.1) x) →
       KeysDistinct t (AccountView.dataPtr r.2.1)) := by
  unfold handleInitSet at h
  obtain ⟨r, hp, h1⟩ := SvmPeel.bind_pureM_ok h
  clear h
  rcases r with ⟨n, set, ix, progId⟩
  dsimp only at h1
  obtain ⟨_, h2⟩ := SvmPeel.bind_require_ok h1
  obtain ⟨root, hroot, h3⟩ := SvmPeel.bind_pureM_ok h2
  obtain ⟨admin, hadm, h4⟩ := SvmPeel.bind_pureM_ok h3
  obtain ⟨_, hnd1, h5⟩ := SvmPeel.bind_pureM_ok h4
  obtain ⟨_, _, h6⟩ := SvmPeel.bind_pureM_ok h5
  obtain ⟨_, _, h7⟩ := SvmPeel.bind_pureM_ok h6
  obtain ⟨g, hcr, h8⟩ := SvmPeel.bind_pureM_ok h7
  obtain ⟨u1, hra, h9⟩ := SvmPeel.bind_pureM_ok h8
  obtain ⟨_, _, h10⟩ := SvmPeel.bind_pureM_ok h9
  obtain ⟨_, h11⟩ := SvmPeel.bind_require_ok h10
  obtain ⟨_, _, h12⟩ := SvmPeel.bind_pureM_ok h11
  obtain ⟨_, h13⟩ := SvmPeel.bind_require_ok h12
  obtain ⟨own, hown, h14⟩ := SvmPeel.bind_pureM_ok h13
  obtain ⟨hown1, h15⟩ := SvmPeel.bind_require_ok h14
  obtain ⟨dl, hdl, h16⟩ := SvmPeel.bind_pureM_ok h15
  obtain ⟨hdl1, h17⟩ := SvmPeel.bind_require_ok h16
  clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have b1 := SvmPeel.bind_loadU32_ok h17
  obtain ⟨hmag, b2⟩ := SvmPeel.bind_require_ok b1
  have b3 := SvmPeel.bind_loadU8_ok b2
  obtain ⟨hnk, b4⟩ := SvmPeel.bind_require_ok b3
  obtain ⟨_, b5⟩ := SvmPeel.bind_require_ok b4
  obtain ⟨u2, hcn, b6⟩ := SvmPeel.bind_pureM_ok b5
  have b7 := SvmPeel.bind_loadU64_ok b6
  obtain ⟨hk, b8⟩ := SvmPeel.bind_require_ok b7
  obtain ⟨u0, s1, hz, b9⟩ := (bind_ok_iff ..).mp b8
  obtain ⟨clk, s2, hclk, b10⟩ := (bind_ok_iff ..).mp b9
  obtain ⟨_, s3, hik, b11⟩ := (bind_ok_iff ..).mp b10
  obtain ⟨_, s4, hcp1, b12⟩ := (bind_ok_iff ..).mp b11
  obtain ⟨_, s5, hcp2, b13⟩ := (bind_ok_iff ..).mp b12
  have b14 := SvmPeel.bind_storeU8_ok b13
  have b15 := SvmPeel.bind_storeU8_ok b14
  obtain ⟨_, s8, hs8, b16⟩ := (bind_ok_iff ..).mp b15
  have b17 := SvmPeel.bind_loadU64_ok b16
  have b18 := SvmPeel.bind_storeU64_ok b17
  obtain ⟨hm, -, -⟩ := log64_ok b18
  clear h17 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18
  obtain rfl := (storeU32_ok_iff ..).mp hs8
  have hcr' := hcr
  obtain ⟨rfl, -, -⟩ := checkRoot_ok hcr'
  obtain ⟨hd1, -⟩ := requireNonDup_ok hnd1
  cases u1; cases u2
  unfold AccountView.dataLen at hdl
  obtain ⟨rfl, -⟩ := (rawLoadU64_ok_iff ..).mp hdl
  obtain ⟨rfl, -⟩ := (pubkeyEq_ok_iff ..).mp hown
  simp only [beq_iff_eq, decide_eq_true_eq] at hdl1 hown1 hmag
  have er := root_of_set hroot hd1 hdl1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnk hk
  have hk8 := canon_k_le (requireCanon_ok hcn).2
  have hb := (s.readU8 (ix.ptr + 1)).toNat_lt
  have hnk1 := UInt64.le_iff_toNat_le.mp hnk.1
  have hnk2 := UInt64.le_iff_toNat_le.mp hnk.2
  rw [UInt8.toNat_toUInt64] at hnk1 hnk2
  have hk2 := UInt64.le_iff_toNat_le.mp hk.2
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega), UInt8.toNat_toUInt64] at hk2
  -- the last four stores, relative to `set`
  generalize hs6 : s5.writeU8 (AccountView.dataPtr set + SetOff.nLive) (s.readU8 (ix.ptr + 1)).toUInt64.toUInt8 = s6 at hm
  generalize hs7 : s6.writeU8 (AccountView.dataPtr set + SetOff.version) PF_VERSION = s7 at hm
  generalize hs8 : s7.writeU32 (AccountView.dataPtr set + SetOff.magic) MAGIC_PSET = s8' at hm
  have F6 : Frame s6 s7 (WSpan (AccountView.dataPtr set + SetOff.version) 1) := hs7 ▸ frame_writeU8 _ _ _
  have F7 : Frame s7 s8' (WSpan (AccountView.dataPtr set + SetOff.magic) 4) := hs8 ▸ frame_writeU32 _ _ _
  have F8 := frame_writeU64 s8' (AccountView.dataPtr (set + UInt64.ofNat 10976) + RootOff.setCount)
    (s8'.readU64 (AccountView.dataPtr (set + UInt64.ofNat 10976) + RootOff.setCount) + 1)
  rw [er] at hm
  have eG : AccountView.dataPtr (set + UInt64.ofNat 10976) + RootOff.setCount = set + UInt64.ofNat 11216 := by
    unfold AccountView.dataPtr; rw [u64_add_assoc, u64_add_assoc]; rfl
  rw [eG] at F8 hm
  have eN : AccountView.dataPtr set + SetOff.nLive = set + UInt64.ofNat 93 := by
    unfold AccountView.dataPtr; rw [u64_add_assoc]; rfl
  have eP : AccountView.dataPtr set + SetOff.params = set + UInt64.ofNat 96 := by
    unfold AccountView.dataPtr; rw [u64_add_assoc]; rfl
  refine ⟨_, hp, fun hv hst hsrc => ?_⟩
  dsimp only at hv hst hsrc ⊢
  cases u0
  have hZ := CPI.zeroWords_exact _ _ _ _ _ (by
    rw [show (SetOff.size >>> 3).toNat * 8 = 640 from rfl, show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero]; exact hv) hz
  obtain ⟨-, -, -, -, hmem⟩ := getClock_ok hclk
  have L2 : ∀ j : UInt64, j < KEYS_MAX → s2.readU8 (keyEnt (AccountView.dataPtr set) j + KeyOff.live) = 0 := fun j _ => by
    have hx : KR (AccountView.dataPtr set) (keyEnt (AccountView.dataPtr set) j + KeyOff.live) := by
      have := wspan_self (keyEnt (AccountView.dataPtr set) j + KeyOff.live) 0 (n := 1) (by decide)
      rw [UInt64.add_zero] at this
      exact kr_of_entry (by decide) this
    obtain ⟨c1, c2⟩ := kr_toNat hv hx
    show s2.mem _ = 0
    rw [hmem _ (by rw [hZ.1]; exact hst _ hx)]
    exact hZ.2.1 _ (by rw [show (0 : UInt64).toNat = 0 from rfl]; omega)
      (by rw [show (0 : UInt64).toNat = 0 from rfl, show (SetOff.size >>> 3).toNat * 8 = 640 from rfl]; omega)
  have D2 : KeysDistinct s2 (AccountView.dataPtr set) := fun i _ hi _ _ hli _ => by
    rw [L2 i hi] at hli; exact absurd hli (by decide)
  have D3 := initKeysLoop_distinct hik hnk.2 (fun k hk x hx => hsrc k (by
      have := UInt64.lt_iff_toNat_lt.mp hk; rwa [UInt8.toNat_toUInt64] at this) x hx) D2
  obtain ⟨-, F4⟩ := copyParams_k hcp1
  obtain ⟨-, F5⟩ := copyParams_k hcp2
  have F5' : Frame s5 s6 (WSpan (AccountView.dataPtr set + SetOff.nLive) 1) := hs6 ▸ frame_writeU8 _ _ _
  refine keysDistinct_of_agree (fun x hx => ?_) D3
  have hx8 : ¬ WSpan (set + UInt64.ofNat 11216) 8 x := by
    have e : AccountView.dataPtr set + SetOff.keys = set + UInt64.ofNat 288 := by
      unfold AccountView.dataPtr; rw [u64_add_assoc]; rfl
    have hx' := hx
    unfold KR at hx'; rw [e] at hx'
    exact wspan_disj_off (by decide) (by decide) (Or.inl (by decide)) hx'
  rw [hm, F8 x hx8, F7 x (kr_disj (by offs2) hx), F6 x (kr_disj (by offs2) hx), F5' x (kr_disj (by offs2) hx),
    F5 x (kr_disj (by offs2) hx), F4 x (kr_disj (by offs2) hx)]


/-! ## Non-vacuity witnesses

Pure links: concrete instances (`decide`). Loops and `aggregateFeed`: totality lemmas (the loops never fail; `aggregateFeed`
succeeds when `k ≤ 8`) and a concrete all-zero state that meets every hypothesis of L4 / L5 jointly. -/

/-- The all-zero memory state (default stack pointer `0x200001000`). -/
def zst : SvmState := { mem := fun _ => 0 }

theorem zst_read64 (a : UInt64) : zst.readU64 a = 0 := by
  simp only [zst, SvmState.readU64, SvmState.readU32]; decide

theorem cntLeLoop_total (arr : Ptr) (n v i acc : UInt64) (s : SvmState) : ∃ r, cntLeLoop arr n v i acc s = .ok r s := by
  rw [cntLeLoop]
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨r, hr⟩ := cntLeLoop_total arr n v (i + 1) (if s.readU64 (arr + slotOff i) ≤ v then acc + 1 else acc) s
    exact ⟨r, (bind_ok_iff ..).mpr ⟨_, _, (loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩, hr⟩⟩
termination_by (n - i).toNat
decreasing_by all_goals (apply loop_dec; assumption)

theorem medLoop_total (arr : Ptr) (n need i best : UInt64) (s : SvmState) : ∃ r, medLoop arr n need i best s = .ok r s := by
  rw [medLoop]
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨c, hc⟩ := cntLeLoop_total arr n (s.readU64 (arr + slotOff i)) 0 0 s
    obtain ⟨r, hr⟩ := medLoop_total arr n need (i + 1)
      (if c >= need && s.readU64 (arr + slotOff i) < best then s.readU64 (arr + slotOff i) else best) s
    exact ⟨r, (bind_ok_iff ..).mpr ⟨_, _, (loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩, (bind_ok_iff ..).mpr ⟨c, s, hc, hr⟩⟩⟩
termination_by (n - i).toNat
decreasing_by all_goals (apply loop_dec; assumption)

theorem lowerMedianU_total (arr : Ptr) (n : UInt64) (s : SvmState) : ∃ r, lowerMedianU arr n s = .ok r s := by
  unfold lowerMedianU; exact medLoop_total _ _ _ _ _ s

theorem kthNewestU_total (arr : Ptr) (n k : UInt64) (s : SvmState) : ∃ r, kthNewestU arr n k s = .ok r s := by
  unfold kthNewestU; exact medLoop_total _ _ _ _ _ s

theorem collectLoop_total (sd fd buf : Ptr) (i nF : UInt64) (s : SvmState) : ∃ r t, collectLoop sd fd buf i nF s = .ok r t := by
  rw [collectLoop]
  split
  · exact ⟨_, _, rfl⟩
  · simp only [bind_ok_iff, loadU64_ok_iff, loadU8_ok_iff, loadU32_ok_iff, and_assoc, exists_and_left, exists_eq_left]
    split
    all_goals (try simp only [bind_ok_iff, storeU64_ok_iff, and_assoc, exists_and_left, exists_eq_left, exists_const])
    all_goals exact collectLoop_total _ _ _ _ _ _
termination_by (KEYS_MAX - i).toNat
decreasing_by all_goals (apply loop_dec; assumption)

theorem bandLoop_total (buf : Ptr) (n i nA : UInt64) (s : SvmState) : ∃ r t, bandLoop buf n i nA s = .ok r t := by
  rw [bandLoop]
  split
  · exact ⟨_, _, rfl⟩
  · simp only [bind_ok_iff, loadU64_ok_iff, and_assoc, exists_and_left, exists_eq_left]
    split
    all_goals (try simp only [bind_ok_iff, loadU64_ok_iff, storeU64_ok_iff, and_assoc, exists_and_left, exists_eq_left,
      exists_const])
    all_goals exact bandLoop_total _ _ _ _ _
termination_by (n - i).toNat
decreasing_by all_goals (apply loop_dec; assumption)

theorem tot_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s1 : SvmState} {a : α} (hm : m s = .ok a s1)
    (hf : ∃ r t, f a s1 = .ok r t) : ∃ r t, (m >>= f) s = .ok r t :=
  let ⟨r, t, h⟩ := hf; ⟨r, t, (bind_ok_iff ..).mpr ⟨a, s1, hm, h⟩⟩

theorem tot_bind' {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s : SvmState} (hm : ∃ a s1, m s = .ok a s1)
    (hf : ∀ a s1, m s = .ok a s1 → ∃ r t, f a s1 = .ok r t) : ∃ r t, (m >>= f) s = .ok r t :=
  let ⟨a, s1, h1⟩ := hm; tot_bind h1 (hf a s1 h1)

theorem tot_of_pure {α : Type} {m : SolanaM α} {s : SvmState} (h : ∃ r, m s = .ok r s) : ∃ r t, m s = .ok r t :=
  let ⟨r, h⟩ := h; ⟨r, s, h⟩

/-- `aggregateFeed` succeeds whenever the set's `k ≤ 8` (its only `require`; canon, `requireCanon`). -/
theorem aggregateFeed_total (sd fd nowSlot nowTs price : UInt64) (s : SvmState)
    (hk : s.readU64 (sd + (SetOff.params + ParOff.k)) ≤ KEYS_MAX) : ∃ r t, aggregateFeed sd fd nowSlot nowTs price s = .ok r t := by
  unfold aggregateFeed
  refine tot_bind ((stackAlloc_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  refine tot_bind ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  refine tot_bind (a := ()) ((require_ok_iff ..).mpr ⟨decide_eq_true hk, rfl⟩) ?_
  repeat (first
    | exact ⟨_, _, rfl⟩
    | (refine tot_bind ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_; try dsimp only)
    | (refine tot_bind (a := ()) ((storeU64_ok_iff ..).mpr rfl) ?_; try dsimp only)
    | (refine tot_bind' (collectLoop_total _ _ _ _ _ _) (fun _ _ _ => ?_); try dsimp only)
    | (refine tot_bind' (bandLoop_total _ _ _ _ _) (fun _ _ _ => ?_); try dsimp only)
    | (refine tot_bind' (tot_of_pure (lowerMedianU_total _ _ _)) (fun _ _ _ => ?_); try dsimp only)
    | (refine tot_bind' (tot_of_pure (kthNewestU_total _ _ _ _)) (fun _ _ _ => ?_); try dsimp only)
    | split)

/-! ### Witnesses -/

/-- L1: an accepted post (`countsU = true`) under `confCap = 100 ≤ 1e4`. -/
example : countsU 1 0 3 100 1 5 10 3 12 7 10 10 100 = true := by decide
example := countsU_eq 1 0 3 100 1 5 10 3 12 7 10 10 100 2 100 true (by decide)

/-- L2: a price inside a 1% band, under `m, x ≤ MAX_PRICE`, `band ≤ 1e4`. -/
example : withinU 100 100 101 = true := by decide
example := withinU_eq 100 100 101 (by decide) (by decide) (by decide)

/-- L3: an accepted entry (`skipCode = 0`). -/
example : skipCode 100 1 5 12 7 100 10 10 false 0 0 0 0 = 0 := by decide
example := skipCode_zero 100 1 5 12 7 100 10 10 false 0 0 0 0 (by decide)

/-- L4: every hypothesis of each loop link holds jointly (all-zero state, `n = 3`). -/
example : ∃ (r : UInt64) (s' : SvmState), (3 : UInt64).toNat ≤ 8 ∧ (0 : UInt64).toNat ≤ (3 : UInt64).toNat ∧
    (0 : UInt64).toNat ≤ (0 : UInt64).toNat ∧ cntLeLoop 0 3 5 0 0 zst = .ok r s' := by
  obtain ⟨r, h⟩ := cntLeLoop_total 0 3 5 0 0 zst; exact ⟨r, zst, by decide, by decide, by decide, h⟩
example : ∃ (r : UInt64) (s' : SvmState), (3 : UInt64).toNat ≤ 8 ∧ (0 : UInt64).toNat ≤ (3 : UInt64).toNat ∧
    medLoop 0 3 2 0 0xFFFFFFFFFFFFFFFF zst = .ok r s' := by
  obtain ⟨r, h⟩ := medLoop_total 0 3 2 0 0xFFFFFFFFFFFFFFFF zst; exact ⟨r, zst, by decide, by decide, h⟩
example : ∃ (r : UInt64) (s' : SvmState), (3 : UInt64).toNat ≤ 8 ∧ 1 ≤ (3 : UInt64).toNat ∧
    lowerMedianU 0 3 zst = .ok r s' := by
  obtain ⟨r, h⟩ := lowerMedianU_total 0 3 zst; exact ⟨r, zst, by decide, by decide, h⟩
example : ∃ (r : UInt64) (s' : SvmState), (3 : UInt64).toNat ≤ 8 ∧ 1 ≤ (2 : UInt64).toNat ∧ (2 : UInt64).toNat ≤ (3 : UInt64).toNat ∧
    kthNewestU 0 3 2 zst = .ok r s' := by
  obtain ⟨r, h⟩ := kthNewestU_total 0 3 2 zst; exact ⟨r, zst, by decide, by decide, by decide, h⟩

theorem wit_disjoint : ∀ x, WSpan 0x200000000 192 x → ¬ WSpan 0x400000000 640 x ∧ ¬ WSpan 0x400001000 512 x := by
  intro x hx
  unfold WSpan at *
  have e1 : (0x200000000 : UInt64).toNat = 8589934592 := rfl
  have e2 : (0x400000000 : UInt64).toNat = 17179869184 := rfl
  have e3 : (0x400001000 : UInt64).toNat = 17179873280 := rfl
  rw [e1] at hx; rw [e2, e3]
  have := x.toNat_lt
  omega

example : ∃ (r : UInt64) (s' : SvmState), (0 : UInt64).toNat ≤ 8 ∧ (0 : UInt64).toNat ≤ (0 : UInt64).toNat ∧
    (zst.readU64 (0x400000000 + (SetOff.params + ParOff.confCapBps))).toNat ≤ 10000 ∧
    (∀ x, WSpan 0x200000000 192 x → ¬ WSpan 0x400000000 640 x ∧ ¬ WSpan 0x400001000 512 x) ∧
    Frame zst zst (WSpan 0x200000000 192) ∧ collectLoop 0x400000000 0x400001000 0x200000000 0 0 zst = .ok r s' := by
  obtain ⟨r, t, h⟩ := collectLoop_total 0x400000000 0x400001000 0x200000000 0 0 zst
  exact ⟨r, t, by decide, by decide, by rw [zst_read64]; decide, wit_disjoint, Frame.refl _ _, h⟩

example : ∃ (r : UInt64) (s' : SvmState), (3 : UInt64).toNat ≤ 8 ∧ (0 : UInt64).toNat ≤ (3 : UInt64).toNat ∧
    (0 : UInt64).toNat ≤ (0 : UInt64).toNat ∧ (zst.readU64 (0x200000000 + Scr.med)).toNat ≤ 1000000000000 ∧
    (zst.readU64 (0x200000000 + Scr.band)).toNat ≤ 10000 ∧
    (∀ j, j < (3 : UInt64).toNat → wAt zst (0x200000000 + Scr.prices) j ≤ 1000000000000) ∧
    Frame zst zst (WSpan (0x200000000 + Scr.aConfs) 128) ∧ bandLoop 0x200000000 3 0 0 zst = .ok r s' := by
  obtain ⟨r, t, h⟩ := bandLoop_total 0x200000000 3 0 0 zst
  exact ⟨r, t, by decide, by decide, by decide, by rw [zst_read64]; decide, by rw [zst_read64]; decide,
    fun j _ => by unfold wAt; rw [zst_read64]; decide, Frame.refl _ _, h⟩

/-- L5: every hypothesis of `aggregateFeed_refines` holds jointly (all-zero state, set at `0x400000000`, feed at
    `0x400001000`, default stack pointer). -/
example : ∃ (r : UInt64) (t : SvmState), 352 ≤ zst.stackSp.toNat ∧ zst.stackSp.toNat ≤ (0x400000000 : UInt64).toNat ∧
    (0x400000000 : UInt64).toNat + 640 ≤ 2 ^ 64 ∧ zst.stackSp.toNat ≤ (0x400001000 : UInt64).toNat ∧
    (0x400001000 : UInt64).toNat + 512 ≤ 2 ^ 64 ∧
    (zst.readU64 (0x400000000 + (SetOff.params + ParOff.confCapBps))).toNat ≤ 10000 ∧
    (zst.readU64 (0x400000000 + (SetOff.params + ParOff.bandBps))).toNat ≤ 10000 ∧
    aggregateFeed 0x400000000 0x400001000 12 7 100 zst = .ok r t := by
  obtain ⟨r, t, h⟩ := aggregateFeed_total 0x400000000 0x400001000 12 7 100 zst (by rw [zst_read64]; decide)
  exact ⟨r, t, by decide, by decide, by decide, by decide, by decide, by rw [zst_read64]; decide,
    by rw [zst_read64]; decide, h⟩

/-! ## Concrete-run witnesses for the handler theorems (`#eval`; evidence class TESTED)

Each transaction is serialized by lean-svm's `serializeTx` (Agave sBPF v1 input layout) and run through the handler; `ok`
shows the hypothesis `handleX input s = .ok () t` of the corresponding theorem is satisfiable (with the default stack
pointer `STACK_MEM_HI` and accounts in the input region above it). The printed fields are read from the final state. -/

namespace Wit
open LeanSVM.Verify

def le64 (v : UInt64) : List UInt8 := (List.range 8).map fun i => (v >>> (8 * i).toUInt64).toUInt8
def le32 (v : UInt32) : List UInt8 := (List.range 4).map fun i => (v >>> (8 * i).toUInt32).toUInt8
def pk (p : Pubkey) : List UInt8 := le64 p.w0 ++ le64 p.w1 ++ le64 p.w2 ++ le64 p.w3

/-- `n` zero bytes overwritten by `(offset, bytes)` patches. -/
def bytesOf (n : Nat) (ps : List (Nat × List UInt8)) : ByteArray :=
  ⟨(ps.foldl (fun (a : Array UInt8) (p : Nat × List UInt8) =>
      (p.2.zipIdx).foldl (fun a (b, i) => a.set! (p.1 + i) b) a) (Array.replicate n 0))⟩

def kProg : Pubkey := ⟨9, 9, 9, 9⟩
def kAdmin : Pubkey := ⟨5, 0, 0, 0⟩
def kGuard : Pubkey := ⟨6, 0, 0, 0⟩
def kP0 : Pubkey := ⟨7, 0, 0, 0⟩
def kP1 : Pubkey := ⟨8, 0, 0, 0⟩
def kRoot : Pubkey := ⟨10, 0, 0, 0⟩
def kSet : Pubkey := ⟨3, 0, 0, 0⟩
def kFeed : Pubkey := ⟨4, 0, 0, 0⟩
def kKey (i : Nat) : Pubkey := ⟨UInt64.ofNat (20 + i), 0, 0, 0⟩

def acc (k o : Pubkey) (d : ByteArray) : ChainAcct := { key := k, owner := o, lamports := 1, data := d }

def mkChain (L : List ChainAcct) (slot : UInt64) : Chain where
  accts k := L.find? (fun a => decide (a.key = k))
  slot := slot
  unixTimestamp := 7
  keysConsistent := by intro k a h; simpa using List.find?_some h

/-- Account `j`'s cursor in the serialized input. -/
def nth (a : Ptr) : Nat → SolanaM Ptr
  | 0 => pure a
  | j + 1 => do let b ← AccountView.nextCursor a; nth b j

def accPtr (s : SvmState) (j : Nat) : Ptr :=
  match (do let (_, a0, _, _) ← parseIxOnly ACC_MEM_LO; nth a0 j : SolanaM Ptr) s with
  | .ok p _ => p
  | .err _ _ => 0

def run (h : Ptr → SolanaM Unit) (s : SvmState) (show_ : SvmState → String) : String :=
  match h ACC_MEM_LO s with
  | .ok _ t => "ok " ++ show_ t
  | .err c _ => s!"err {c}"

/-- Canon parameter block. -/
def params (k : UInt64) : List UInt8 := le64 k ++ le64 50 ++ le64 20 ++ le64 10 ++ le64 50 ++ le64 50

/-- Root: magic "PFRT", admin, guardian, pausers 0/1 (both armed), addDelaySlots 216000. -/
def rootData : ByteArray := bytesOf 192
  [(0, le32 MAGIC_PFRT), (8, pk kAdmin), (40, pk kGuard), (72, pk kP0), (104, pk kP1), (136, [1, 1]), (144, le64 216000)]

/-- A set with `nLive` live keys `kKey 0..nLive-1` (gen 1), params = prev = canon with `k`, pending block `pend`. -/
def setData (nLive : Nat) (k : UInt64) (pend : List (Nat × List UInt8)) : ByteArray := bytesOf 640
  ([(0, le32 MAGIC_PSET), (5, [UInt8.ofNat nLive]), (8, params k), (56, params k)] ++
   ((List.range nLive).map fun i => (200 + 48 * i, pk (kKey i) ++ le64 0 ++ le32 1 ++ [1])) ++ pend)

/-! ### H1, H6: Post -/

def postSet : ByteArray := bytesOf 640
  [(0, le32 MAGIC_PSET), (5, [3]), (8, le64 1), (16, le64 10), (24, le64 10), (32, le64 10), (40, le64 100), (48, le64 100),
   (200, pk (kKey 0)), (232, le64 0), (240, le32 0), (244, [1])]
def postFeed : ByteArray := bytesOf 576
  [(0, le32 MAGIC_PFR2), (32, le32 MAGIC_PFDA), (40, pk kSet)]
def postState : SvmState :=
  serializeTx (mkChain [acc (kKey 0) Pubkey.zero ByteArray.empty, acc kSet kProg postSet, acc kFeed kProg postFeed] 12)
    [⟨kKey 0, false⟩, ⟨kSet, false⟩, ⟨kFeed, true⟩] [kKey 0]
    (bytesOf 72 [(0, [3, 0, 1]), (40, le64 100), (48, le64 1), (56, le64 5)]) kProg
def postRun : String := run handlePost postState fun t =>
  let fd := accPtr postState 2 + 88
  s!"stackSp={postState.stackSp} feedCursor={accPtr postState 2} price={t.readU64 (fd + 8)} conf={t.readU64 (fd + 16)} " ++
  s!"publishSlot={t.readU64 (fd + 24)} lastAggSlot={t.readU64 (fd + 104)} aggCount={t.readU64 (fd + 112)}"

/-! ### H2, H3: SetPause by armed pauser 0, `on = 1` -/

def pauseFeed : ByteArray := bytesOf 576
  [(0, le32 MAGIC_PFR2), (8, le64 100), (16, le64 1), (24, le64 12), (32, le32 MAGIC_PFDA), (40, pk kSet)]
def pauseState : SvmState :=
  serializeTx (mkChain [acc kRoot kProg rootData, acc kP0 Pubkey.zero ByteArray.empty, acc kFeed kProg pauseFeed] 12)
    [⟨kRoot, true⟩, ⟨kP0, false⟩, ⟨kFeed, true⟩] [kP0] (bytesOf 2 [(0, [10, 1])]) kProg
def pauseRun : String := run handleSetPause pauseState fun t =>
  let g := accPtr pauseState 0 + 88
  let fd := accPtr pauseState 2 + 88
  s!"armed0 {pauseState.readU8 (g + 136)}->{t.readU8 (g + 136)} paused={t.readU8 (fd + 37)} " ++
  s!"price {pauseState.readU64 (fd + 8)}->{t.readU64 (fd + 8)} publishSlot {pauseState.readU64 (fd + 24)}->{t.readU64 (fd + 24)}"

/-! ### H4a: Propose AddKey (index 4) at slot 1000 -/

def proposeState : SvmState :=
  serializeTx (mkChain [acc kSet kProg (setData 4 3 []), acc kRoot kProg rootData, acc kAdmin Pubkey.zero ByteArray.empty] 1000)
    [⟨kSet, true⟩, ⟨kRoot, false⟩, ⟨kAdmin, false⟩] [kAdmin] (bytesOf 56 [(0, [4, 1, 4]), (8, pk (kKey 4))]) kProg
def proposeRun : String := run handlePropose proposeState fun t =>
  let sd := accPtr proposeState 0 + 88
  s!"pKind={t.readU8 (sd + 104)} pIdx={t.readU8 (sd + 105)} pPropose={t.readU64 (sd + 112)} pEffective={t.readU64 (sd + 120)}"

/-! ### H4b, H5: Apply AddKey (index 4, effective 1000) at slot 217000; Apply SetParams (k = 3) -/

def applyState (pend : List (Nat × List UInt8)) : SvmState :=
  serializeTx (mkChain [acc kSet kProg (setData 4 3 pend), acc kRoot kProg rootData] 217000)
    [⟨kSet, true⟩, ⟨kRoot, false⟩] [] (bytesOf 2 [(0, [5, 0])]) kProg
def applyAddState : SvmState := applyState [(104, [1, 4]), (112, le64 784), (120, le64 1000), (128, pk (kKey 4))]
def applyAddRun : String := run handleApply applyAddState fun t =>
  let sd := accPtr applyAddState 0 + 88
  s!"nLive={t.readU8 (sd + 5)} k={t.readU64 (sd + 8)} key4.live={t.readU8 (sd + 200 + 192 + 44)} " ++
  s!"key4.w0={t.readU64 (sd + 200 + 192)} pKind={t.readU8 (sd + 104)} pEffective={t.readU64 (sd + 120)}"
def applyParState : SvmState := applyState [(104, [2]), (112, le64 784), (120, le64 1000), (128, params 3)]
def applyParRun : String := run handleApply applyParState fun t =>
  let sd := accPtr applyParState 0 + 88
  s!"nLive={t.readU8 (sd + 5)} k={t.readU64 (sd + 8)} prev.k={t.readU64 (sd + 56)} pKind={t.readU8 (sd + 104)}"

/-! ### H5: InitSet (3 keys, k = 2), Tighten (k 3 -> 3), RevertTighten, RemoveKey (index 0) -/

def initSetState : SvmState :=
  serializeTx (mkChain [acc kSet kProg (bytesOf 640 []), acc kRoot kProg rootData, acc kAdmin Pubkey.zero ByteArray.empty] 1000)
    [⟨kSet, true⟩, ⟨kRoot, true⟩, ⟨kAdmin, false⟩] [kAdmin]
    (bytesOf 152 [(0, [1, 3]), (8, params 2), (56, pk (kKey 0)), (88, pk (kKey 1)), (120, pk (kKey 2))]) kProg
def initSetRun : String := run handleInitSet initSetState fun t =>
  let sd := accPtr initSetState 0 + 88
  s!"magic={t.readU32 sd} nLive={t.readU8 (sd + 5)} k={t.readU64 (sd + 8)} " ++
  s!"live={(List.range 8).map fun i => t.readU8 (sd + 200 + 48 * UInt64.ofNat i + 44)} " ++
  s!"keys.w0={(List.range 3).map fun i => t.readU64 (sd + 200 + 48 * UInt64.ofNat i)}"

def setTx (signer : Pubkey) (ix : ByteArray) : SvmState :=
  serializeTx (mkChain [acc kSet kProg (setData 4 3 []), acc kRoot kProg rootData, acc signer Pubkey.zero ByteArray.empty] 1000)
    [⟨kSet, true⟩, ⟨kRoot, false⟩, ⟨signer, false⟩] [signer] ix kProg
def tightenState : SvmState := setTx kAdmin (bytesOf 56 [(0, [8]), (8, params 3)])
def tightenRun : String := run handleTighten tightenState fun t =>
  let sd := accPtr tightenState 0 + 88
  s!"nLive={t.readU8 (sd + 5)} k={t.readU64 (sd + 8)} prev.k={t.readU64 (sd + 56)}"
def revertState : SvmState := setTx kGuard (bytesOf 1 [(0, [9])])
def revertRun : String := run handleRevertTighten revertState fun t =>
  let sd := accPtr revertState 0 + 88
  s!"nLive={t.readU8 (sd + 5)} k={t.readU64 (sd + 8)} prev.k={t.readU64 (sd + 56)}"
def removeState : SvmState := setTx kAdmin (bytesOf 2 [(0, [7, 0])])
def removeRun : String := run handleRemoveKey removeState fun t =>
  let sd := accPtr removeState 0 + 88
  s!"nLive {removeState.readU8 (sd + 5)}->{t.readU8 (sd + 5)} k={t.readU64 (sd + 8)} key0.live {removeState.readU8 (sd + 244)}->{t.readU8 (sd + 244)}"

end Wit

#eval Wit.postRun
#eval Wit.pauseRun
#eval Wit.proposeRun
#eval Wit.applyAddRun
#eval Wit.applyParRun
#eval Wit.initSetRun
#eval Wit.tightenRun
#eval Wit.revertRun
#eval Wit.removeRun
end Companions.PushFeed.Verify
