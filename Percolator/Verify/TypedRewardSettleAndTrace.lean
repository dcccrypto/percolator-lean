import Percolator.Verify.TypedRewardClaimTail
import Percolator.Verify.TypedRewardModuleSpecs
import LeanSVM.Verify.SplTransferAuto
import LeanSVM.Verify.DispatchFrameTactic

/-!
Permissionless compiled `SettleEpoch` existence, exact accounting, and memory framing.
The trace invariant is developed separately. The runtime routes SettleEpoch at opcode 3.
-/
namespace Percolator.Verify.TypedRewardSettleAndTrace

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.Verify.TxForward
  LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto LeanSVM.Verify.DispatchFrameTactic
open Percolator Percolator.RewardModule Percolator.Verify.TypedReduceOnlyForward
open Percolator.Verify.TypedReduceOnlyForwardStep Percolator.Verify.TypedRewardClaimExists
open Percolator.Verify.TypedRewardClaimTail
open LeanSVM.Verify.ConstructiveAuto

/-- `getSlot` succeeds at the current slot under stack room, and is stack confined. -/
theorem getSlot_succeeds (s : SvmState) (hSp : StackRoom s 41)
    (hAlign : s.stackSp.toNat % 8 = 0) :
    ∃ t, getSlot s = .ok s.slot t ∧ Fr s t 40 ∧ TailMeta s t ∧ t.slot = s.slot := by
  obtain ⟨t, hClk, hFr, hSp', -⟩ := SlotFrameAuto.getClockSlot_succeeds s hSp hAlign
  obtain ⟨hs1, hs2⟩ := hSp
  have hFull : getSlot s = .ok s.slot t := by
    unfold getClockSlot getClock at hClk
    rcases (bind_ok_iff ..).mp hClk with ⟨buf, s1, hAlloc, h2⟩
    rcases (bind_ok_iff ..).mp h2 with ⟨rc, s2, hSys, h3⟩
    rcases (bind_ok_iff ..).mp h3 with ⟨_, s3, hReq, hLd⟩
    unfold SolanaM.require at hReq
    by_cases hrc : (rc == 0) = true
    · rw [ite_eq_left hrc] at hReq
      cases hReq
      exact (bind_ok_iff ..).mpr ⟨buf, s1, hAlloc, (bind_ok_iff ..).mpr ⟨rc, s2, hSys,
        (bind_ok_iff ..).mpr ⟨(), s2, by simp [SolanaM.require, hrc, SolanaM.pure],
          by simpa [loadU64, UInt64.add_zero] using hLd⟩⟩⟩
    · simp [hrc] at hReq
  exact ⟨t, hFull, ⟨⟨by omega, by omega⟩, fun x hx => hFr.memEq x (Nat.le_of_not_gt fun h => hx (Or.inl h)) id⟩,
    ⟨hFr.cpiEq, hFr.progEq, hFr.txAllocEq, hFr.privEq, hFr.baseEq, hFr.linkEq⟩, hFr.slotEq⟩

private theorem ite_lt_toNat (a b : UInt64) :
    (if a < b then b else a).toNat = max b.toNat a.toNat := by
  split
  all_goals u64_arith

private theorem ite_gt_toNat (a b : UInt64) :
    (if a > b then b else a).toNat = min b.toNat a.toNat := by
  split
  all_goals u64_arith

private theorem rate_up_toNat (prevRate : UInt64) :
    (if prevRate ≥ (MAX_RATE_E6 >>> 1) then MAX_RATE_E6 else prevRate <<< 1).toNat =
      min 1_000_000_000_000 (prevRate.toNat * 2) := by
  have hSh : (MAX_RATE_E6 >>> 1).toNat = 500_000_000_000 := by decide
  have hMax : MAX_RATE_E6.toNat = 1_000_000_000_000 := rfl
  have h1 : (1 : UInt64).toNat % 64 = 1 := by decide
  split
  · u64_arith
  · have hLt : prevRate.toNat * 2 ^ ((1 : UInt64).toNat % 64) < 2 ^ 64 := by
      rw [h1, Nat.pow_one]
      u64_arith
    rw [UInt64ArithAuto.toNat_shiftLeft_exact hLt, h1, Nat.pow_one]
    u64_arith

private theorem rate_mulDiv_bound {Q B : UInt64} (hQ : 0 < Q.toNat) (hq : ¬ B / Q ≥ 1_000_000) :
    floorMulDiv B.toNat POS_SCALE.toNat Q.toNat < 2 ^ 64 := by
  have hh := mt UInt64.le_iff_toNat_le.mpr hq
  rw [UInt64.toNat_div, show (1_000_000 : UInt64).toNat = 1_000_000 by rfl] at hh
  have hd := Nat.div_add_mod B.toNat Q.toNat
  have hm := Nat.mod_lt B.toNat hQ
  have hle := Nat.mul_le_mul_left Q.toNat (by omega : B.toNat / Q.toNat ≤ 999_999)
  have hlt : B.toNat < 1_000_000 * Q.toNat := by
    have := Nat.mul_comm Q.toNat 999_999
    omega
  have hdiv2 : B.toNat * 1_000_000 / Q.toNat < 1_000_000_000_000 :=
    (Nat.div_lt_iff_lt_mul hQ).mpr (Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right hlt (by decide : 0 < 1_000_000)) (by omega))
  unfold floorMulDiv
  rw [show POS_SCALE.toNat = 1_000_000 by rfl]
  omega

private theorem rate_qmin_iff (B Bvirt : UInt64) (hBv3 : Bvirt.toNat + 3 < 2 ^ 64) :
    (decide (B > 0) && decide (B ≥ (Bvirt + 3) >>> 2)) = true ↔
      B.toNat > 0 ∧ B.toNat * 4 ≥ Bvirt.toNat := by
  have hQmin : ((Bvirt + 3) >>> (2 : UInt64)).toNat = (Bvirt.toNat + 3) / 4 := by
    rw [UInt64ArithAuto.toNat_shiftRight, u64_add_toNat_noWrap hBv3,
      show (3 : UInt64).toNat = 3 from rfl, show (2 : UInt64).toNat % 64 = 2 from rfl]
  have hdiv4 := Nat.div_add_mod (Bvirt.toNat + 3) 4
  have hmod4 := Nat.mod_lt (Bvirt.toNat + 3) (by decide : 0 < 4)
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_zero,
    ge_iff_le, UInt64.le_iff_toNat_le, hQmin]
  omega

/-- The compiled reserve-rate update succeeds under 8 bytes of stack room and its value is
exactly `nextReserveRateNat`, with a stack-confined frame. -/
theorem nextReserveRate_succeeds (prevRate Q B Bvirt : UInt64) (s : SvmState)
    (hSp : StackRoom s 8) (hBv3 : Bvirt.toNat + 3 < 2 ^ 64) :
    ∃ r t, nextReserveRateU64 prevRate Q B Bvirt s = .ok r t ∧
      r.toNat = nextReserveRateNat prevRate.toNat Q.toNat B.toNat Bvirt.toNat ∧
      Fr s t 8 ∧ TailMeta s t := by
  have hMin : MIN_RATE_E6.toNat = 1 := rfl
  have hMax : MAX_RATE_E6.toNat = 1_000_000_000_000 := rfl
  have hPure : Fr s s 8 ∧ TailMeta s s := ⟨Fr.refl s 8, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have hCond1 : (B ≥ Bvirt && B > 0 && Q > 0) = true ↔ B.toNat ≥ Bvirt.toNat ∧ B.toNat > 0 ∧ Q.toNat > 0 := by
    simp [Bool.and_eq_true, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, and_assoc]
  unfold nextReserveRateU64
  by_cases hc : (B ≥ Bvirt && B > 0 && Q > 0) = true
  · rw [ite_eq_left hc]
    obtain ⟨hBv, hB, hQ⟩ := hCond1.mp hc
    have hQne : Q ≠ 0 := fun hz => by simp [hz] at hQ
    by_cases hq : B / Q ≥ 1_000_000
    · rw [ite_eq_left hq]
      refine ⟨_, s, rfl, ?_, hPure⟩
      have h1 := (Nat.le_div_iff_mul_le hQ).mp
        (by simpa [UInt64.le_iff_toNat_le, UInt64.toNat_div] using hq : 1_000_000 ≤ B.toNat / Q.toNat)
      have hCleared := (Nat.le_div_iff_mul_le hQ).mpr (by omega : 1_000_000_000_000 * Q.toNat ≤ B.toNat * 1_000_000)
      unfold nextReserveRateNat
      rw [ite_eq_left (show B.toNat ≥ Bvirt.toNat ∧ B.toNat > 0 ∧ Q.toNat > 0 from ⟨hBv, hB, hQ⟩), rate_up_toNat]
      dsimp only
      omega
    · rw [ite_eq_right hq]
      obtain ⟨cr, t, hcr, hval, -, step, frame, -⟩ :=
        mulDiv64_succeeds_full B POS_SCALE Q s hQne (rate_mulDiv_bound hQ hq) hSp
      refine ⟨_, t, (bind_ok_iff ..).mpr ⟨cr, t, hcr, rfl⟩, ?_,
        ⟨step, fun x hx => frame x (fun h => hx (Or.inl h))⟩, ?_⟩
      · unfold nextReserveRateNat
        rw [ite_eq_left (show B.toNat ≥ Bvirt.toNat ∧ B.toNat > 0 ∧ Q.toNat > 0 from ⟨hBv, hB, hQ⟩)]
        dsimp only
        rw [ite_gt_toNat, ite_lt_toNat, hMin, rate_up_toNat, hval, show POS_SCALE.toNat = 1_000_000 by rfl]
        rfl
      · rcases mulDiv64_state_eq B POS_SCALE Q cr s t hcr with e1 | e1
        all_goals rw [e1]
        all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hNot1 : ¬ (B.toNat ≥ Bvirt.toNat ∧ B.toNat > 0 ∧ Q.toNat > 0) := mt hCond1.mpr hc
    have hHalf : (prevRate >>> (1 : UInt64)).toNat = prevRate.toNat / 2 := by
      rw [UInt64ArithAuto.toNat_shiftRight, show (1 : UInt64).toNat % 64 = 1 by decide, Nat.pow_one]
    have hQ := rate_qmin_iff B Bvirt hBv3
    by_cases hc2 : B.toNat > 0 ∧ B.toNat * 4 ≥ Bvirt.toNat
    · refine ⟨if prevRate < MIN_RATE_E6 then MIN_RATE_E6
        else if prevRate > MAX_RATE_E6 then MAX_RATE_E6 else prevRate, s, ?_, ?_, hPure⟩
      · rw [ite_eq_right hc, ite_eq_left (hQ.mpr hc2)]
        repeat' split
        all_goals simp [Pure.pure, SolanaM.pure]
      · unfold nextReserveRateNat
        rw [ite_eq_right hNot1, ite_eq_left hc2]
        repeat' split
        all_goals u64_arith
    · refine ⟨if prevRate >>> 1 < MIN_RATE_E6 then MIN_RATE_E6 else prevRate >>> 1, s, ?_, ?_, hPure⟩
      · rw [ite_eq_right hc, ite_eq_right (mt hQ.mp hc2)]
        split
        all_goals simp [Pure.pure, SolanaM.pure]
      · unfold nextReserveRateNat
        rw [ite_eq_right hNot1, ite_eq_right hc2, ite_lt_toNat, hMin, hHalf]

/-- `storeU8` sequential composition, mirroring `seq_w64`. -/
theorem seq_w8 {p o : UInt64} {v : UInt8} {f : Unit → SolanaM Unit} {s : SvmState} {P : SvmState → Prop}
    (k : ∃ u, f () (s.writeU8 (p + o) v) = .ok () u ∧ P u) :
    ∃ u, (storeU8 p o v >>= f) s = .ok () u ∧ P u :=
  seq (Q := fun _ t => t = s.writeU8 (p + o) v) ⟨(), _, rfl, rfl⟩ fun _ _ h => h ▸ k

private theorem seq_ld64 {p o v : UInt64} {f : UInt64 → SolanaM Unit}
    {s : SvmState} {P : SvmState → Prop} (h : s.readU64 (p + o) = v)
    (k : ∃ u, f v s = .ok () u ∧ P u) : ∃ u, (loadU64 p o >>= f) s = .ok () u ∧ P u :=
  seq_ld (h ▸ (rfl : loadU64 p o s = .ok (s.readU64 (p + o)) s)) k

private theorem seq_ld8 {p o : UInt64} {v : UInt8} {f : UInt8 → SolanaM Unit}
    {s : SvmState} {P : SvmState → Prop} (h : s.readU8 (p + o) = v)
    (k : ∃ u, f v s = .ok () u ∧ P u) : ∃ u, (loadU8 p o >>= f) s = .ok () u ∧ P u :=
  seq_ld (h ▸ (rfl : loadU8 p o s = .ok (s.readU8 (p + o)) s)) k

private theorem sp_sub_dp {a : AccountView} {off : UInt64} {sz maxSz : Nat}
    (hFit : off.toNat + sz ≤ maxSz) (hnw : a.toNat + 88 + maxSz < 2 ^ 64)
    {x : Ptr} (hx : Sp (a.dataPtr + off) sz x) : Sp a.dataPtr maxSz x := by
  have hd := dp_nat a (by omega)
  have ho := dp_add a off (by omega)
  unfold Sp at hx ⊢
  omega

/-- Sequential composition for `getSlot`: the slot is the entry slot and the frame plus
CPI metadata are kept, with only stack writes. -/
theorem seq_getSlot {f : UInt64 → SolanaM Unit} {s : SvmState} {P : SvmState → Prop}
    (hSp : StackRoom s 41) (hAlign : s.stackSp.toNat % 8 = 0)
    (k : ∀ t, Fr s t 40 → TailMeta s t → t.slot = s.slot →
      ∃ u, f s.slot t = .ok () u ∧ P u) :
    ∃ u, (getSlot >>= f) s = .ok () u ∧ P u := by
  obtain ⟨t, run, fr, mt, hs⟩ := getSlot_succeeds s hSp hAlign
  exact seq (Q := fun r t' => r = s.slot ∧ Fr s t' 40 ∧ TailMeta s t' ∧ t'.slot = s.slot)
    ⟨s.slot, t, run, rfl, fr, mt, hs⟩ fun _ t' q => q.1.symm ▸ k t' q.2.1 q.2.2.1 q.2.2.2

/-- Sequential composition for the pure reserve-rate update, keeping frame and metadata. -/
theorem seq_nextRate {prev Q B Bv : UInt64} {s : SvmState} {K : UInt64 → SolanaM Unit}
    {P : SvmState → Prop} (room : StackRoom s 8) (hBv3 : Bv.toNat + 3 < 2 ^ 64)
    (h : ∀ r t, Fr s t 8 → TailMeta s t →
      r.toNat = nextReserveRateNat prev.toNat Q.toNat B.toNat Bv.toNat →
      ∃ u, K r t = .ok () u ∧ P u) :
    ∃ u, (nextReserveRateU64 prev Q B Bv >>= K) s = .ok () u ∧ P u := by
  obtain ⟨r, t, run, val, fr, mt⟩ := nextReserveRate_succeeds prev Q B Bv s room hBv3
  exact seq (Q := fun r t' => r.toNat = nextReserveRateNat prev.toNat Q.toNat B.toNat Bv.toNat ∧
      Fr s t' 8 ∧ TailMeta s t')
    ⟨r, t, run, val, fr, mt⟩ fun r t' q => h r t' q.2.1 q.2.2 q.1

/-- Memory frame relative to an entry state, outside an explicit write predicate. -/
def FrW (t z : SvmState) (W : Ptr → Prop) : Prop :=
  ∀ x, ¬ W x → z.mem x = t.mem x

theorem FrW.mono {t z : SvmState} {W V : Ptr → Prop} (h : FrW t z W) (sub : ∀ x, W x → V x) :
    FrW t z V :=
  fun x hx => h x fun hw => hx (sub x hw)

theorem FrW.trans {t z u : SvmState} {W : Ptr → Prop} (a : FrW t z W) (b : FrW z u W) :
    FrW t u W :=
  fun x hx => (b x hx).trans (a x hx)

/-- A stack-confined step is a `FrW` outside stack memory. -/
theorem FrW.ofFr {s t : SvmState} {n : Nat} (h : Fr s t n) :
    FrW s t (fun x => x.toNat < STACK_MEM_HI.toNat) :=
  fun x hx => h.2 x fun hh => hh.elim hx id

theorem FrW.w64 {t z : SvmState} {W : Ptr → Prop} (h : FrW t z W) (a v : UInt64)
    (nw : a.toNat + 8 < 2 ^ 64) (_hw : ∀ x, Sp a 8 x → W x ∨ Sp a 8 x) :
    FrW t (z.writeU64 a v) (fun x => W x ∨ Sp a 8 x) := by
  exact fun x hx => (CPI.mem_writeU64_outside_nat z a x v nw (by
    by_cases hs : Sp a 8 x
    · exact absurd (Or.inr hs) hx
    · unfold Sp at hs
      omega)).trans (h x fun hw2 => hx (Or.inl hw2))

theorem FrW.w8 {t z : SvmState} {W : Ptr → Prop} (h : FrW t z W) (a : UInt64) (v : UInt8)
    (_hw : ∀ x, Sp a 1 x → W x ∨ Sp a 1 x) :
    FrW t (z.writeU8 a v) (fun x => W x ∨ Sp a 1 x) := by
  exact fun x hx => (mem_writeU8_outside z a x v fun hs => hx (Or.inr hs)).trans
    (h x fun hw2 => hx (Or.inl hw2))

theorem FrW.rd64 {t z : SvmState} {W : Ptr → Prop} (h : FrW t z W) (a : UInt64)
    (nw : a.toNat + 8 ≤ 2 ^ 64) (hd : ∀ x, Sp a 8 x → ¬ W x) : z.readU64 a = t.readU64 a :=
  readU64_eq_of_mem_agree nw fun x hx => h x (hd x hx)

theorem FrW.rd8 {t z : SvmState} {W : Ptr → Prop} (h : FrW t z W) (a : UInt64)
    (hd : ∀ x, Sp a 1 x → ¬ W x) : z.readU8 a = t.readU8 a :=
  h a (hd a ⟨Nat.le_refl _, by omega⟩)

theorem FrW.rdPk {t z : SvmState} {W : Ptr → Prop} (h : FrW t z W) (a : UInt64)
    (nw : a.toNat + 32 ≤ 2 ^ 64) (hd : ∀ x, Sp a 32 x → ¬ W x) :
    readPubkey z a = readPubkey t a :=
  readPubkey_eq_of_mem_agree nw fun x hx => h x (hd x hx)

/-- Saturated addition on naturals: the high-water mark caps at `2 ^ 64 - 1`. -/
theorem satAdd64_toNat (a b : UInt64) :
    (RewardModule.satAdd64 a b).toNat = min (2 ^ 64 - 1) (a.toNat + b.toNat) := by
  unfold RewardModule.satAdd64
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  by_cases hsum : a.toNat + b.toNat < 2 ^ 64
  · rw [ite_eq_right (by simp [UInt64.lt_iff_toNat_lt, u64_add_toNat_noWrap hsum]), u64_add_toNat_noWrap hsum]
    omega
  · have hlt : a + b < a := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
      omega
    rw [ite_eq_left hlt, show (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 by decide]
    omega

/-- `nextCursor` transport across states agreeing on the account header bytes. -/
theorem nextCursor_congr {z1 z2 : SvmState} {tp : AccountView} {v : Ptr}
    (h : AccountView.nextCursor tp z1 = .ok v z1)
    (h8 : z2.readU8 tp = z1.readU8 tp)
    (h64 : z2.readU64 (tp + ABI.accDataLenOffset) = z1.readU64 (tp + ABI.accDataLenOffset)) :
    AccountView.nextCursor tp z2 = .ok v z2 := by
  obtain ⟨-, hv⟩ := (nextCursor_ok_iff tp v z1 z1).mp h
  exact (nextCursor_ok_iff tp v z2 z2).mpr ⟨rfl, by rw [hv, h8, h64]⟩

/-- Serialized geometry of the seven settle accounts, in order. -/
structure GeoS (cfg ep au esc tm tp sink : AccountView) : Prop where
  o0 : cfg.toNat + 488 ≤ ep.toNat
  o1 : ep.toNat + 200 ≤ au.toNat
  o2 : au.toNat + 88 ≤ esc.toNat
  o3 : esc.toNat + 253 ≤ tm.toNat
  o4 : tm.toNat + 170 ≤ tp.toNat
  o5 : tp.toNat + 88 ≤ sink.toNat
  hi : STACK_MEM_HI.toNat ≤ cfg.toNat
  nw : sink.toNat + 152 < 2 ^ 64

/-- Every byte the settle tail may write: stack, the cfg and epoch spans, and the
target escrow, mint, and burn sink token spans touched by the burn CPI. -/
def Wsettle (cfg ep esc tm sink : AccountView) (x : Ptr) : Prop :=
  x.toNat < STACK_MEM_HI.toNat ∨ Sp cfg.dataPtr 400 x ∨ Sp ep.dataPtr 112 x ∨
    Sp esc.dataPtr 165 x ∨ Sp tm.dataPtr 82 x ∨ Sp sink.dataPtr 165 x

/-- The handler remainder of `handleSettleEpoch` from the active-quote guard onward,
exactly as compiled, including the in-branch sink guards of the `burnMode != 0` arm. -/
def settleTail (n : UInt64) (cfg ep esc tm tp au : AccountView) : SolanaM Unit := do
  let cData := AccountView.dataPtr cfg
  let eData := AccountView.dataPtr ep
  SolanaM.require ((← loadU64 cData RewOff.activeQuote) > 0) RErr.epochClosed
  SolanaM.require (← pubkeyEq (AccountView.keyPtr ep) (cData + RewOff.activeEpochAcc))
    RErr.epochMismatch
  SolanaM.require ((← loadU8 eData EpochOff.settled) == 0) RErr.epochClosed
  let curSlot ← getSlot
  let endSlot ← loadU64 eData EpochOff.endSlot
  SolanaM.require (curSlot >= endSlot) RErr.epochNotEnded
  SolanaM.require (← pubkeyEq (AccountView.keyPtr esc) (cData + RewOff.targetEscrow))
    RErr.vaultMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr tm) (cData + RewOff.targetMint))
    RErr.mintMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr tp) (cData + RewOff.targetTokProg))
    Err.incorrectProgramId
  let qPot ← loadU64 eData EpochOff.quotePot
  let virtBids ← loadU64 eData EpochOff.virtBids
  let totBids ← loadU64 eData EpochOff.totalBids
  let epId ← loadU64 eData EpochOff.epochId
  let bump ← loadU8 cData RewOff.pdaBump
  let burnMode ← loadU8 cData RewOff.burnMode
  let mut quotePaid : UInt64 := 0
  if totBids > 0 then
    let denom ← checkedAdd64 totBids virtBids
    quotePaid ← LeanSVM.Math.mulDiv64 qPot totBids denom
    if burnMode == 0 then
      tokenBurnSigned tp esc tm au totBids (AccountView.keyPtr cfg) bump
    else
      SolanaM.require (n >= 7) Err.notEnoughAccountKeys
      let burnSinkTok ← AccountView.nextCursor tp
      RewardModule.requireNonDup burnSinkTok
      SolanaM.require (← pubkeyEq (AccountView.keyPtr burnSinkTok) (cData + RewOff.burnSinkTok))
        RErr.sinkMismatch
      SolanaM.require (!(← pubkeyEq (AccountView.keyPtr esc) (AccountView.keyPtr burnSinkTok)))
        PErr.aliasedAccounts
      let tDec ← loadU8 cData RewOff.targetDecimals
      CPI.tokenTransferCheckedSigned tp esc tm burnSinkTok au totBids tDec TAG_REW_AUTH
        (AccountView.keyPtr cfg) bump
  let rollover ← checkedSub64 qPot quotePaid Err.arithmeticOverflow
  let prevRate ← loadU64 cData RewOff.reserveRateE6
  let nextRate ← nextReserveRateU64 prevRate qPot totBids virtBids
  storeU8 eData EpochOff.settled 1
  storeU64 eData EpochOff.quotePaid quotePaid
  storeU64 cData RewOff.activeQuote 0
  let newRoll ← checkedAdd64 (← loadU64 cData RewOff.rolloverQuote) rollover
  let newPend ← checkedAdd64 (← loadU64 cData RewOff.pendingClaims) quotePaid
  let newTotQ := RewardModule.satAdd64 (← loadU64 cData RewOff.totalQuoteSpent) quotePaid
  let newTotB := RewardModule.satAdd64 (← loadU64 cData RewOff.totalTargetBurned) totBids
  storeU64 cData RewOff.rolloverQuote newRoll
  storeU64 cData RewOff.pendingClaims newPend
  storeU64 cData RewOff.totalQuoteSpent newTotQ
  storeU64 cData RewOff.totalTargetBurned newTotB
  storeU64 cData RewOff.reserveRateE6 nextRate
  log64 EVT_SETTLE_EPOCH epId quotePaid totBids nextRate


/-- The remainder of `settleTail` from the escrow-key guard onward. -/
def settleMid (n : UInt64) (cfg ep esc tm tp au : AccountView) : SolanaM Unit := do
  let cData := AccountView.dataPtr cfg
  let eData := AccountView.dataPtr ep
  SolanaM.require (← pubkeyEq (AccountView.keyPtr esc) (cData + RewOff.targetEscrow))
    RErr.vaultMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr tm) (cData + RewOff.targetMint))
    RErr.mintMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr tp) (cData + RewOff.targetTokProg))
    Err.incorrectProgramId
  let qPot ← loadU64 eData EpochOff.quotePot
  let virtBids ← loadU64 eData EpochOff.virtBids
  let totBids ← loadU64 eData EpochOff.totalBids
  let epId ← loadU64 eData EpochOff.epochId
  let bump ← loadU8 cData RewOff.pdaBump
  let burnMode ← loadU8 cData RewOff.burnMode
  let mut quotePaid : UInt64 := 0
  if totBids > 0 then
    let denom ← checkedAdd64 totBids virtBids
    quotePaid ← LeanSVM.Math.mulDiv64 qPot totBids denom
    if burnMode == 0 then
      tokenBurnSigned tp esc tm au totBids (AccountView.keyPtr cfg) bump
    else
      SolanaM.require (n >= 7) Err.notEnoughAccountKeys
      let burnSinkTok ← AccountView.nextCursor tp
      RewardModule.requireNonDup burnSinkTok
      SolanaM.require (← pubkeyEq (AccountView.keyPtr burnSinkTok) (cData + RewOff.burnSinkTok))
        RErr.sinkMismatch
      SolanaM.require (!(← pubkeyEq (AccountView.keyPtr esc) (AccountView.keyPtr burnSinkTok)))
        PErr.aliasedAccounts
      let tDec ← loadU8 cData RewOff.targetDecimals
      CPI.tokenTransferCheckedSigned tp esc tm burnSinkTok au totBids tDec TAG_REW_AUTH
        (AccountView.keyPtr cfg) bump
  let rollover ← checkedSub64 qPot quotePaid Err.arithmeticOverflow
  let prevRate ← loadU64 cData RewOff.reserveRateE6
  let nextRate ← nextReserveRateU64 prevRate qPot totBids virtBids
  storeU8 eData EpochOff.settled 1
  storeU64 eData EpochOff.quotePaid quotePaid
  storeU64 cData RewOff.activeQuote 0
  let newRoll ← checkedAdd64 (← loadU64 cData RewOff.rolloverQuote) rollover
  let newPend ← checkedAdd64 (← loadU64 cData RewOff.pendingClaims) quotePaid
  let newTotQ := RewardModule.satAdd64 (← loadU64 cData RewOff.totalQuoteSpent) quotePaid
  let newTotB := RewardModule.satAdd64 (← loadU64 cData RewOff.totalTargetBurned) totBids
  storeU64 cData RewOff.rolloverQuote newRoll
  storeU64 cData RewOff.pendingClaims newPend
  storeU64 cData RewOff.totalQuoteSpent newTotQ
  storeU64 cData RewOff.totalTargetBurned newTotB
  storeU64 cData RewOff.reserveRateE6 nextRate
  log64 EVT_SETTLE_EPOCH epId quotePaid totBids nextRate


/-- Exact post-state of a successful settle tail: the epoch is settled at the exact
`epochQuotePaidNat`, the active bucket empties into rollover (`Q - quotePaid`) and
pending claims (`quotePaid`), the reserve rate updates exactly, epoch claim counters
are untouched, and memory changes only inside `Wsettle`. -/
def SettlePost (cfg ep esc tm sink : AccountView) (t u : SvmState) : Prop :=
  u.readU8 (ep.dataPtr + EpochOff.settled) = 1 ∧
  (u.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat =
    epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat ∧
  (u.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat = 0 ∧
  (u.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
    (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      ((t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat -
        epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
          (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
          (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) ∧
  (u.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat =
    (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat +
      epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat ∧
  (u.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent)).toNat =
    min (2 ^ 64 - 1) ((t.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent)).toNat +
      epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) ∧
  (u.readU64 (cfg.dataPtr + RewOff.totalTargetBurned)).toNat =
    min (2 ^ 64 - 1) ((t.readU64 (cfg.dataPtr + RewOff.totalTargetBurned)).toNat +
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) ∧
  (u.readU64 (cfg.dataPtr + RewOff.reserveRateE6)).toNat =
    nextReserveRateNat (t.readU64 (cfg.dataPtr + RewOff.reserveRateE6)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat ∧
  u.readU64 (ep.dataPtr + EpochOff.claimedQuote) = t.readU64 (ep.dataPtr + EpochOff.claimedQuote) ∧
  u.readU64 (ep.dataPtr + EpochOff.claimedBids) = t.readU64 (ep.dataPtr + EpochOff.claimedBids) ∧
  (∀ x, ¬ Wsettle cfg ep esc tm sink x → u.mem x = t.mem x)

/-- Appending log lines does not disturb any settle post-condition. -/
theorem SettlePost.logs {cfg ep esc tm sink : AccountView} {t u : SvmState} {l : List String}
    (h : SettlePost cfg ep esc tm sink t u) :
    SettlePost cfg ep esc tm sink t { u with logs := l } :=
  h

/-- Inputs of the sink-transfer arm, at the tail entry state. The final field is the
post-CPI stack-room fact the generic CPI certificate does not export. -/
structure SinkIn (t : SvmState) (cfg esc tm tp au sink : AccountView) (tot : UInt64) : Prop where
  base : t.cpiBaselineMem = none
  linked : t.linkedCalleeProgs = []
  callerLen : t.callerProgramId.length = 32
  spl : TransferInputsGeneral t tp esc tm sink au tot
    (t.readU8 (cfg.dataPtr + RewOff.targetDecimals))
  pda : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey t cfg.keyPtr)
      (t.readU8 (cfg.dataPtr + RewOff.pdaBump))) t.callerProgramId = pubkeyToBytes (accKey t au)
  off : ConcreteIsOffCurvePda (accKey t au)
  sinkCursor : AccountView.nextCursor tp t = .ok sink t
  sinkNonDup : (t.readU8 sink == ABI.nonDupMarker) = true
  sinkKey : decide (readPubkey t sink.keyPtr = readPubkey t (cfg.dataPtr + RewOff.burnSinkTok)) =
    true
  escNeSink : (!decide (readPubkey t esc.keyPtr = readPubkey t sink.keyPtr)) = true
  roomAfter : ∀ z w : SvmState, StackRoom z 457 →
    (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = t.mem x) → TailMeta t z →
    CPI.tokenTransferCheckedSigned tp esc tm sink au tot
        (t.readU8 (cfg.dataPtr + RewOff.targetDecimals)) TAG_REW_AUTH (cfg.keyPtr)
        (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z = .ok () w →
    StackRoom w 8

/-- Inputs of the settle tail at its entry state. The burn arm is quantified over
framed states because no generic burn-CPI certificate exists, the sink arm is the
`SinkIn` contract above. -/
structure SettleIn (t : SvmState) (n : UInt64) (cfg ep esc tm tp au sink : AccountView) : Prop where
  activePos : 0 < (t.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat
  epKey : decide (readPubkey t ep.keyPtr =
      readPubkey t (cfg.dataPtr + RewOff.activeEpochAcc)) = true
  settled0 : t.readU8 (ep.dataPtr + EpochOff.settled) = 0
  slotGe : (t.readU64 (ep.dataPtr + EpochOff.endSlot)).toNat ≤ t.slot.toNat
  escKey : decide (readPubkey t esc.keyPtr = readPubkey t (cfg.dataPtr + RewOff.targetEscrow)) =
    true
  tmKey : decide (readPubkey t tm.keyPtr = readPubkey t (cfg.dataPtr + RewOff.targetMint)) = true
  tpKey : decide (readPubkey t tp.keyPtr = readPubkey t (cfg.dataPtr + RewOff.targetTokProg)) =
    true
  room : StackRoom t 520
  align : t.stackSp.toNat % 8 = 0
  virt3 : (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat + 3 < 2 ^ 64
  denomFit : (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
    (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64
  rollFit : (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
    ((t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat -
      epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) < 2 ^ 64
  pendFit : (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat +
    epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64
  burn : (0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) →
    t.readU8 (cfg.dataPtr + RewOff.burnMode) = 0 →
    ∀ z : SvmState, StackRoom z 457 →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = t.mem x) → TailMeta t z →
      ∃ w, tokenBurnSigned tp esc tm au (t.readU64 (ep.dataPtr + EpochOff.totalBids)) cfg.keyPtr
            (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z = .ok () w ∧
          StackRoom w 8 ∧ TailMeta z w ∧
          (∀ x, ¬ (x.toNat < STACK_MEM_HI.toNat ∨
            Sp (esc.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8 x ∨ Sp (tm.dataPtr + 36) 8 x) → w.mem x = z.mem x)
  sink : (0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) →
    t.readU8 (cfg.dataPtr + RewOff.burnMode) ≠ 0 →
    SinkIn t cfg esc tm tp au sink (t.readU64 (ep.dataPtr + EpochOff.totalBids)) ∧ n ≥ 7

/-- The second half of the settle tail: rollover subtraction, reserve-rate update, the
settled-flag and counter stores, and the settle log, exactly as compiled. -/
def settleTail2 (cfg ep : AccountView) (epId qPot tot virt qp : UInt64) : SolanaM Unit := do
  let rollover ← checkedSub64 qPot qp Err.arithmeticOverflow
  let prevRate ← loadU64 cfg.dataPtr RewOff.reserveRateE6
  let nextRate ← nextReserveRateU64 prevRate qPot tot virt
  storeU8 ep.dataPtr EpochOff.settled 1
  storeU64 ep.dataPtr EpochOff.quotePaid qp
  storeU64 cfg.dataPtr RewOff.activeQuote 0
  let newRoll ← checkedAdd64 (← loadU64 cfg.dataPtr RewOff.rolloverQuote) rollover
  let newPend ← checkedAdd64 (← loadU64 cfg.dataPtr RewOff.pendingClaims) qp
  let newTotQ := RewardModule.satAdd64 (← loadU64 cfg.dataPtr RewOff.totalQuoteSpent) qp
  let newTotB := RewardModule.satAdd64 (← loadU64 cfg.dataPtr RewOff.totalTargetBurned) tot
  storeU64 cfg.dataPtr RewOff.rolloverQuote newRoll
  storeU64 cfg.dataPtr RewOff.pendingClaims newPend
  storeU64 cfg.dataPtr RewOff.totalQuoteSpent newTotQ
  storeU64 cfg.dataPtr RewOff.totalTargetBurned newTotB
  storeU64 cfg.dataPtr RewOff.reserveRateE6 nextRate
  log64 EVT_SETTLE_EPOCH epId qp tot nextRate

/-- The sink-burn remainder of the settle midsection plus the second half:
the permissionless sink guards, the checked transfer, then the exact stores. -/
def settleSinkProg (n : UInt64) (cfg ep esc tm tp au _sink : AccountView)
    (epId qPot tot virt qp : UInt64) (bump : UInt8) : SolanaM Unit := do
  SolanaM.require (n >= 7) Err.notEnoughAccountKeys
  let burnSinkTok ← AccountView.nextCursor tp
  RewardModule.requireNonDup burnSinkTok
  SolanaM.require (← pubkeyEq (AccountView.keyPtr burnSinkTok) (cfg.dataPtr + RewOff.burnSinkTok))
    RErr.sinkMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr esc) (AccountView.keyPtr burnSinkTok)))
    PErr.aliasedAccounts
  let tDec ← loadU8 cfg.dataPtr RewOff.targetDecimals
  CPI.tokenTransferCheckedSigned tp esc tm burnSinkTok au tot tDec TAG_REW_AUTH
    (AccountView.keyPtr cfg) bump
  settleTail2 cfg ep epId qPot tot virt qp

/-- The exact nested store sequence of the settle tail's second half. -/
def settleWrites (cfg ep : AccountView) (t z1 : SvmState) (qPot qp tot r : UInt64) : SvmState :=
  (((((((z1.writeU8 (ep.dataPtr + EpochOff.settled) 1).writeU64
    (ep.dataPtr + EpochOff.quotePaid) qp).writeU64
    (cfg.dataPtr + RewOff.activeQuote) 0).writeU64
    (cfg.dataPtr + RewOff.rolloverQuote)
    (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote) + (qPot - qp))).writeU64
    (cfg.dataPtr + RewOff.pendingClaims)
    (t.readU64 (cfg.dataPtr + RewOff.pendingClaims) + qp)).writeU64
    (cfg.dataPtr + RewOff.totalQuoteSpent)
    (RewardModule.satAdd64 (t.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent)) qp)).writeU64
    (cfg.dataPtr + RewOff.totalTargetBurned)
    (RewardModule.satAdd64 (t.readU64 (cfg.dataPtr + RewOff.totalTargetBurned)) tot)).writeU64
    (cfg.dataPtr + RewOff.reserveRateE6) r

/-- Serialized address facts for the seven settle accounts, proved once in a
minimal context so each consumer proof keeps its own heartbeat budget. -/
structure SettleDp (cfg ep au esc tm tp sink : AccountView) : Prop where
  dEp : ep.dataPtr.toNat = ep.toNat + 88
  dCfg : cfg.dataPtr.toNat = cfg.toNat + 88
  dEsc : esc.dataPtr.toNat = esc.toNat + 88
  dTm : tm.dataPtr.toNat = tm.toNat + 88
  dTp : tp.dataPtr.toNat = tp.toNat + 88
  dSink : sink.dataPtr.toNat = sink.toNat + 88
  dAu : au.dataPtr.toNat = au.toNat + 88
  dAct : (cfg.dataPtr + RewOff.activeQuote).toNat = cfg.toNat + 88 + RewOff.activeQuote.toNat
  dEpAcc : (cfg.dataPtr + RewOff.activeEpochAcc).toNat = cfg.toNat + 88 + RewOff.activeEpochAcc.toNat
  dSet : (ep.dataPtr + EpochOff.settled).toNat = ep.toNat + 88 + EpochOff.settled.toNat
  dEnd : (ep.dataPtr + EpochOff.endSlot).toNat = ep.toNat + 88 + EpochOff.endSlot.toNat
  dPot : (ep.dataPtr + EpochOff.quotePot).toNat = ep.toNat + 88 + EpochOff.quotePot.toNat
  dVirt : (ep.dataPtr + EpochOff.virtBids).toNat = ep.toNat + 88 + EpochOff.virtBids.toNat
  dTot : (ep.dataPtr + EpochOff.totalBids).toNat = ep.toNat + 88 + EpochOff.totalBids.toNat
  dEpId : (ep.dataPtr + EpochOff.epochId).toNat = ep.toNat + 88 + EpochOff.epochId.toNat
  dBump : (cfg.dataPtr + RewOff.pdaBump).toNat = cfg.toNat + 88 + RewOff.pdaBump.toNat
  dBurn : (cfg.dataPtr + RewOff.burnMode).toNat = cfg.toNat + 88 + RewOff.burnMode.toNat
  dEscPk : (cfg.dataPtr + RewOff.targetEscrow).toNat = cfg.toNat + 88 + RewOff.targetEscrow.toNat
  dMintPk : (cfg.dataPtr + RewOff.targetMint).toNat = cfg.toNat + 88 + RewOff.targetMint.toNat
  dTokPk : (cfg.dataPtr + RewOff.targetTokProg).toNat = cfg.toNat + 88 + RewOff.targetTokProg.toNat
  dSinkPk : (cfg.dataPtr + RewOff.burnSinkTok).toNat = cfg.toNat + 88 + RewOff.burnSinkTok.toNat
  dDec : (cfg.dataPtr + RewOff.targetDecimals).toNat = cfg.toNat + 88 + RewOff.targetDecimals.toNat
  dEsc64 : (esc.dataPtr + SPL_TOKEN_AMOUNT_OFF).toNat = esc.toNat + 88 + SPL_TOKEN_AMOUNT_OFF.toNat
  dEscB : (esc.dataPtr + 64).toNat = esc.toNat + 88 + (64 : UInt64).toNat
  dSinkB : (sink.dataPtr + 64).toNat = sink.toNat + 88 + (64 : UInt64).toNat
  dQp : (ep.dataPtr + EpochOff.quotePaid).toNat = ep.toNat + 88 + EpochOff.quotePaid.toNat
  dCQ : (ep.dataPtr + EpochOff.claimedQuote).toNat = ep.toNat + 88 + EpochOff.claimedQuote.toNat
  dCB : (ep.dataPtr + EpochOff.claimedBids).toNat = ep.toNat + 88 + EpochOff.claimedBids.toNat
  dRate : (cfg.dataPtr + RewOff.reserveRateE6).toNat = cfg.toNat + 88 + RewOff.reserveRateE6.toNat
  dRoll : (cfg.dataPtr + RewOff.rolloverQuote).toNat = cfg.toNat + 88 + RewOff.rolloverQuote.toNat
  dPend : (cfg.dataPtr + RewOff.pendingClaims).toNat = cfg.toNat + 88 + RewOff.pendingClaims.toNat
  dTotQ : (cfg.dataPtr + RewOff.totalQuoteSpent).toNat = cfg.toNat + 88 + RewOff.totalQuoteSpent.toNat
  dTotB : (cfg.dataPtr + RewOff.totalTargetBurned).toNat = cfg.toNat + 88 + RewOff.totalTargetBurned.toNat
  kCfg : cfg.keyPtr.toNat = cfg.toNat + 8
  kEp : ep.keyPtr.toNat = ep.toNat + 8
  kEsc : esc.keyPtr.toNat = esc.toNat + 8
  kTm : tm.keyPtr.toNat = tm.toNat + 8
  kTp : tp.keyPtr.toNat = tp.toNat + 8
  kSink : sink.keyPtr.toNat = sink.toNat + 8
  kAu : au.keyPtr.toNat = au.toNat + 8

/-- Chunk of the settle address facts: dEp onward. -/
theorem settleDpNat (cfg ep au esc tm tp sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) :
    ep.dataPtr.toNat = ep.toNat + 88 ∧
      cfg.dataPtr.toNat = cfg.toNat + 88 ∧
      esc.dataPtr.toNat = esc.toNat + 88 ∧
      tm.dataPtr.toNat = tm.toNat + 88 ∧
      tp.dataPtr.toNat = tp.toNat + 88 ∧
      sink.dataPtr.toNat = sink.toNat + 88 ∧
      au.dataPtr.toNat = au.toNat + 88 := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  exact ⟨dp_nat ep (by omega), dp_nat cfg (by omega), dp_nat esc (by omega),
    dp_nat tm (by omega), dp_nat tp (by omega), dp_nat sink (by omega), dp_nat au (by omega)⟩

/-- Chunk of the settle address facts: dAct onward. -/
theorem settleDpCfgA (cfg ep au esc tm tp sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) :
    (cfg.dataPtr + RewOff.activeQuote).toNat = cfg.toNat + 88 + RewOff.activeQuote.toNat ∧
      (cfg.dataPtr + RewOff.activeEpochAcc).toNat = cfg.toNat + 88 + RewOff.activeEpochAcc.toNat ∧
      (cfg.dataPtr + RewOff.pdaBump).toNat = cfg.toNat + 88 + RewOff.pdaBump.toNat ∧
      (cfg.dataPtr + RewOff.burnMode).toNat = cfg.toNat + 88 + RewOff.burnMode.toNat ∧
      (cfg.dataPtr + RewOff.targetEscrow).toNat = cfg.toNat + 88 + RewOff.targetEscrow.toNat ∧
      (cfg.dataPtr + RewOff.targetMint).toNat = cfg.toNat + 88 + RewOff.targetMint.toNat ∧
      (cfg.dataPtr + RewOff.targetTokProg).toNat = cfg.toNat + 88 + RewOff.targetTokProg.toNat := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have mk (off : UInt64) (h : off.toNat ≤ 400) := dp_add cfg off (by omega)
  exact ⟨mk _ (by decide), mk _ (by decide), mk _ (by decide), mk _ (by decide),
    mk _ (by decide), mk _ (by decide), mk _ (by decide)⟩

/-- Chunk of the settle address facts: dSinkPk onward. -/
theorem settleDpCfgB (cfg ep au esc tm tp sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) :
    (cfg.dataPtr + RewOff.burnSinkTok).toNat = cfg.toNat + 88 + RewOff.burnSinkTok.toNat ∧
      (cfg.dataPtr + RewOff.targetDecimals).toNat = cfg.toNat + 88 + RewOff.targetDecimals.toNat ∧
      (cfg.dataPtr + RewOff.reserveRateE6).toNat = cfg.toNat + 88 + RewOff.reserveRateE6.toNat ∧
      (cfg.dataPtr + RewOff.rolloverQuote).toNat = cfg.toNat + 88 + RewOff.rolloverQuote.toNat ∧
      (cfg.dataPtr + RewOff.pendingClaims).toNat = cfg.toNat + 88 + RewOff.pendingClaims.toNat ∧
      (cfg.dataPtr + RewOff.totalQuoteSpent).toNat = cfg.toNat + 88 + RewOff.totalQuoteSpent.toNat ∧
      (cfg.dataPtr + RewOff.totalTargetBurned).toNat = cfg.toNat + 88 + RewOff.totalTargetBurned.toNat := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have mk (off : UInt64) (h : off.toNat ≤ 400) := dp_add cfg off (by omega)
  exact ⟨mk _ (by decide), mk _ (by decide), mk _ (by decide), mk _ (by decide),
    mk _ (by decide), mk _ (by decide), mk _ (by decide)⟩

/-- Chunk of the settle address facts: dSet onward. -/
theorem settleDpEp (cfg ep au esc tm tp sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) :
    (ep.dataPtr + EpochOff.settled).toNat = ep.toNat + 88 + EpochOff.settled.toNat ∧
      (ep.dataPtr + EpochOff.endSlot).toNat = ep.toNat + 88 + EpochOff.endSlot.toNat ∧
      (ep.dataPtr + EpochOff.quotePot).toNat = ep.toNat + 88 + EpochOff.quotePot.toNat ∧
      (ep.dataPtr + EpochOff.virtBids).toNat = ep.toNat + 88 + EpochOff.virtBids.toNat ∧
      (ep.dataPtr + EpochOff.totalBids).toNat = ep.toNat + 88 + EpochOff.totalBids.toNat ∧
      (ep.dataPtr + EpochOff.epochId).toNat = ep.toNat + 88 + EpochOff.epochId.toNat ∧
      (ep.dataPtr + EpochOff.quotePaid).toNat = ep.toNat + 88 + EpochOff.quotePaid.toNat ∧
      (ep.dataPtr + EpochOff.claimedQuote).toNat = ep.toNat + 88 + EpochOff.claimedQuote.toNat ∧
      (ep.dataPtr + EpochOff.claimedBids).toNat = ep.toNat + 88 + EpochOff.claimedBids.toNat := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have mk (off : UInt64) (h : off.toNat ≤ 112) := dp_add ep off (by omega)
  exact ⟨mk _ (by decide), mk _ (by decide), mk _ (by decide), mk _ (by decide),
    mk _ (by decide), mk _ (by decide), mk _ (by decide), mk _ (by decide), mk _ (by decide)⟩

/-- Chunk of the settle address facts: dEsc64 onward. -/
theorem settleDpTok (cfg ep au esc tm tp sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) :
    (esc.dataPtr + SPL_TOKEN_AMOUNT_OFF).toNat = esc.toNat + 88 + SPL_TOKEN_AMOUNT_OFF.toNat ∧
      (esc.dataPtr + 64).toNat = esc.toNat + 88 + (64 : UInt64).toNat ∧
      (sink.dataPtr + 64).toNat = sink.toNat + 88 + (64 : UInt64).toNat := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have cSPL : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
  have h64n : (64 : UInt64).toNat = 64 := rfl
  exact ⟨dp_add esc SPL_TOKEN_AMOUNT_OFF (by omega), dp_add esc 64 (by omega),
    dp_add sink 64 (by omega)⟩

/-- Chunk of the settle address facts: kCfg onward. -/
theorem settleKeyFacts (cfg ep au esc tm tp sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) :
    cfg.keyPtr.toNat = cfg.toNat + 8 ∧
      ep.keyPtr.toNat = ep.toNat + 8 ∧
      esc.keyPtr.toNat = esc.toNat + 8 ∧
      tm.keyPtr.toNat = tm.toNat + 8 ∧
      tp.keyPtr.toNat = tp.toNat + 8 ∧
      sink.keyPtr.toNat = sink.toNat + 8 ∧
      au.keyPtr.toNat = au.toNat + 8 := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have kp (a : AccountView) (h : a.toNat + 88 < 2 ^ 64) : a.keyPtr.toNat = a.toNat + 8 :=
    FrameAuto.keyPtr_noWrap h
  exact ⟨kp cfg (by omega), kp ep (by omega), kp esc (by omega), kp tm (by omega),
    kp tp (by omega), kp sink (by omega), kp au (by omega)⟩

/-- All serialized address facts of the settle geometry, assembled from chunks. -/
theorem settleDpFacts (cfg ep au esc tm tp sink : AccountView) (G : GeoS cfg ep au esc tm tp sink) :
    SettleDp cfg ep au esc tm tp sink := by
  rcases settleDpNat cfg ep au esc tm tp sink G with ⟨dEp, dCfg, dEsc, dTm, dTp, dSink, dAu⟩
  rcases settleDpCfgA cfg ep au esc tm tp sink G with
    ⟨dAct, dEpAcc, dBump, dBurn, dEscPk, dMintPk, dTokPk⟩
  rcases settleDpCfgB cfg ep au esc tm tp sink G with
    ⟨dSinkPk, dDec, dRate, dRoll, dPend, dTotQ, dTotB⟩
  rcases settleDpEp cfg ep au esc tm tp sink G with
    ⟨dSet, dEnd, dPot, dVirt, dTot, dEpId, dQp, dCQ, dCB⟩
  rcases settleDpTok cfg ep au esc tm tp sink G with ⟨dEsc64, dEscB, dSinkB⟩
  rcases settleKeyFacts cfg ep au esc tm tp sink G with ⟨kCfg, kEp, kEsc, kTm, kTp, kSink, kAu⟩
  exact ⟨dEp, dCfg, dEsc, dTm, dTp, dSink, dAu, dAct, dEpAcc, dSet, dEnd, dPot, dVirt, dTot, dEpId,
    dBump, dBurn, dEscPk, dMintPk, dTokPk, dSinkPk, dDec, dEsc64, dEscB, dSinkB, dQp, dCQ, dCB,
    dRate, dRoll, dPend, dTotQ, dTotB, kCfg, kEp, kEsc, kTm, kTp, kSink, kAu⟩

private theorem w64_skip64 {s : SvmState} {p q v : UInt64} (hp : p.toNat + 8 < 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64)
    (hd : q.toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ q.toNat) :
    (s.writeU64 p v).readU64 q = s.readU64 q :=
  readU64_eq_of_mem_agree hq fun x hx => CPI.mem_writeU64_outside_nat _ _ _ _ hp (by
    unfold inSpanNat at hx
    omega)

private theorem w64_skip8 {s : SvmState} {p q v : UInt64} (hp : p.toNat + 8 < 2 ^ 64)
    (hd : q.toNat < p.toNat ∨ p.toNat + 8 ≤ q.toNat) :
    (s.writeU64 p v).readU8 q = s.readU8 q :=
  readU8_eq_of_mem_agree fun x hx => CPI.mem_writeU64_outside_nat _ _ _ _ hp (by
    unfold inSpanNat at hx
    omega)

/-- Unified readback bundle for all 8 fields written by `settleWrites` plus any disjoint epoch word. -/
private theorem settleWrites_readbacks (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState) (qPot qp tot r : UInt64) :
    let w := settleWrites cfg ep t z1 qPot qp tot r
    w.readU8 (ep.dataPtr + EpochOff.settled) = 1 ∧
    w.readU64 (ep.dataPtr + EpochOff.quotePaid) = qp ∧
    w.readU64 (cfg.dataPtr + RewOff.activeQuote) = 0 ∧
    w.readU64 (cfg.dataPtr + RewOff.rolloverQuote) =
      t.readU64 (cfg.dataPtr + RewOff.rolloverQuote) + (qPot - qp) ∧
    w.readU64 (cfg.dataPtr + RewOff.pendingClaims) =
      t.readU64 (cfg.dataPtr + RewOff.pendingClaims) + qp ∧
    w.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent) =
      RewardModule.satAdd64 (t.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent)) qp ∧
    w.readU64 (cfg.dataPtr + RewOff.totalTargetBurned) =
      RewardModule.satAdd64 (t.readU64 (cfg.dataPtr + RewOff.totalTargetBurned)) tot ∧
    w.readU64 (cfg.dataPtr + RewOff.reserveRateE6) = r ∧
    (∀ off : UInt64, off.toNat + 8 ≤ 112 → (off.toNat + 8 ≤ 4 ∨ 5 ≤ off.toNat) →
      (off.toNat + 8 ≤ 72 ∨ 80 ≤ off.toNat) → w.readU64 (ep.dataPtr + off) = z1.readU64 (ep.dataPtr + off)) := by
  have hdp := settleDpFacts cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have dEp := hdp.dEp
  have dCfg := hdp.dCfg
  have dSet : (ep.dataPtr + EpochOff.settled).toNat = ep.toNat + 88 + 4 := hdp.dSet
  have dQp : (ep.dataPtr + EpochOff.quotePaid).toNat = ep.toNat + 88 + 72 := hdp.dQp
  have dRate : (cfg.dataPtr + RewOff.reserveRateE6).toNat = cfg.toNat + 88 + 344 := hdp.dRate
  have dAct : (cfg.dataPtr + RewOff.activeQuote).toNat = cfg.toNat + 88 + 360 := hdp.dAct
  have dRoll : (cfg.dataPtr + RewOff.rolloverQuote).toNat = cfg.toNat + 88 + 368 := hdp.dRoll
  have dPend : (cfg.dataPtr + RewOff.pendingClaims).toNat = cfg.toNat + 88 + 376 := hdp.dPend
  have dTotQ : (cfg.dataPtr + RewOff.totalQuoteSpent).toNat = cfg.toNat + 88 + 384 := hdp.dTotQ
  have hTotB : (cfg.dataPtr + RewOff.totalTargetBurned).toNat = cfg.toNat + 88 + 392 := hdp.dTotB
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h1n : (1 : UInt64).toNat = 1 := rfl
  dsimp only
  unfold settleWrites
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, readU64_writeU64_same' _ _ _, by
    intro off hFit hNe4 hNe72
    have hOff : (ep.dataPtr + off).toNat = ep.dataPtr.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    iterate 7 rw [w64_skip64 (by omega) (by omega) (by omega)]
    exact readU64_eq_of_mem_agree (by omega) fun x hx => mem_writeU8_outside _ _ _ _ (by
      unfold inSpanNat inSpan at *
      omega)⟩
  · iterate 7 rw [w64_skip8 (by omega) (by omega)]
    exact readU8_writeU8_same _ _ _
  · iterate 6 rw [w64_skip64 (by omega) (by omega) (by omega)]
    exact readU64_writeU64_same' _ _ _
  · iterate 5 rw [w64_skip64 (by omega) (by omega) (by omega)]
    exact readU64_writeU64_same' _ _ _
  · iterate 4 rw [w64_skip64 (by omega) (by omega) (by omega)]
    exact readU64_writeU64_same' _ _ _
  · iterate 3 rw [w64_skip64 (by omega) (by omega) (by omega)]
    exact readU64_writeU64_same' _ _ _
  · iterate 2 rw [w64_skip64 (by omega) (by omega) (by omega)]
    exact readU64_writeU64_same' _ _ _
  · rw [w64_skip64 (by omega) (by omega) (by omega)]
    exact readU64_writeU64_same' _ _ _

/-- Component 1 of `settlePost_of_writes`. -/
theorem settlePostSettled (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState)
    (qPot qp tot _virt r : UInt64) :
    (settleWrites cfg ep t z1 qPot qp tot r).readU8 (ep.dataPtr + EpochOff.settled) = 1 :=
  (settleWrites_readbacks cfg ep esc tm tp au sink G t z1 qPot qp tot r).1

/-- Component 2 of `settlePost_of_writes`. -/
theorem settlePostQuotePaid (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState)
    (qPot qp tot _virt r : UInt64)
    (hqp : qp.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) :
    ((settleWrites cfg ep t z1 qPot qp tot r).readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat =
    epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat := by
  rw [(settleWrites_readbacks cfg ep esc tm tp au sink G t z1 qPot qp tot r).2.1, hqp]

/-- Component 3 of `settlePost_of_writes`. -/
theorem settlePostActive (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState)
    (qPot qp tot _virt r : UInt64) :
    ((settleWrites cfg ep t z1 qPot qp tot r).readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat = 0 := by
  rw [(settleWrites_readbacks cfg ep esc tm tp au sink G t z1 qPot qp tot r).2.2.1]
  rfl

/-- Component 4 of `settlePost_of_writes`. -/
theorem settlePostRollover (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState)
    (qPot qp tot _virt r : UInt64)
    (hLe : qp.toNat ≤ qPot.toNat)
    (hqp : qp.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hQN : qPot.toNat = (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat)
    (hRollFit : (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      (qPot - qp).toNat < 2 ^ 64) :
    ((settleWrites cfg ep t z1 qPot qp tot r).readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
    (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      ((t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat -
        epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) := by
  rw [(settleWrites_readbacks cfg ep esc tm tp au sink G t z1 qPot qp tot r).2.2.2.1,
    u64_add_toNat_noWrap hRollFit, u64_sub_toNat_noWrap hLe, hQN, hqp]

/-- Component 5 of `settlePost_of_writes`. -/
theorem settlePostPending (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState)
    (qPot qp tot _virt r : UInt64)
    (hqp : qp.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (pendFit : (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat + qp.toNat < 2 ^ 64) :
    ((settleWrites cfg ep t z1 qPot qp tot r).readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat =
    (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat +
      epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat := by
  rw [(settleWrites_readbacks cfg ep esc tm tp au sink G t z1 qPot qp tot r).2.2.2.2.1,
    u64_add_toNat_noWrap pendFit, hqp]

/-- Component 6 of `settlePost_of_writes`. -/
theorem settlePostTotQ (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState)
    (qPot qp tot _virt r : UInt64)
    (hqp : qp.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) :
    ((settleWrites cfg ep t z1 qPot qp tot r).readU64 (cfg.dataPtr + RewOff.totalQuoteSpent)).toNat =
    min (2 ^ 64 - 1) ((t.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent)).toNat +
      epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) := by
  rw [(settleWrites_readbacks cfg ep esc tm tp au sink G t z1 qPot qp tot r).2.2.2.2.2.1,
    satAdd64_toNat, hqp]

/-- Component 7 of `settlePost_of_writes`. -/
theorem settlePostTotB (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState)
    (qPot qp tot _virt r : UInt64)
    (hTN : tot.toNat = (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) :
    ((settleWrites cfg ep t z1 qPot qp tot r).readU64 (cfg.dataPtr + RewOff.totalTargetBurned)).toNat =
    min (2 ^ 64 - 1) ((t.readU64 (cfg.dataPtr + RewOff.totalTargetBurned)).toNat +
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) := by
  rw [(settleWrites_readbacks cfg ep esc tm tp au sink G t z1 qPot qp tot r).2.2.2.2.2.2.1,
    satAdd64_toNat, hTN]

/-- Component 8 of `settlePost_of_writes`. -/
theorem settlePostRate (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState)
    (qPot qp tot virt r : UInt64)
    (hQN : qPot.toNat = (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat)
    (hTN : tot.toNat = (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (hVN : virt.toNat = (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hrNat : r.toNat = nextReserveRateNat (t.readU64 (cfg.dataPtr + RewOff.reserveRateE6)).toNat
      qPot.toNat tot.toNat virt.toNat) :
    ((settleWrites cfg ep t z1 qPot qp tot r).readU64 (cfg.dataPtr + RewOff.reserveRateE6)).toNat =
    nextReserveRateNat (t.readU64 (cfg.dataPtr + RewOff.reserveRateE6)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat := by
  rw [(settleWrites_readbacks cfg ep esc tm tp au sink G t z1 qPot qp tot r).2.2.2.2.2.2.2.1,
    hrNat, hQN, hTN, hVN]

theorem settlePostEpWord (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState) (W : Ptr → Prop)
    (qPot qp tot r off : UInt64) (hFit : off.toNat + 8 ≤ 112)
    (hNe4 : off.toNat + 8 ≤ 4 ∨ 5 ≤ off.toNat) (hNe72 : off.toNat + 8 ≤ 72 ∨ 80 ≤ off.toNat)
    (hFrW1 : FrW t z1 (fun x => W x ∨ x.toNat < STACK_MEM_HI.toNat))
    (hWep : ∀ x, Sp ep.dataPtr 112 x → ¬ W x) :
    (settleWrites cfg ep t z1 qPot qp tot r).readU64 (ep.dataPtr + off) = t.readU64 (ep.dataPtr + off) := by
  have hG := G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have hOff := dp_add ep off (by omega)
  rw [(settleWrites_readbacks cfg ep esc tm tp au sink hG t z1 qPot qp tot r).2.2.2.2.2.2.2.2 off hFit hNe4 hNe72]
  exact hFrW1.rd64 _ (by omega) fun x hx h => h.elim
    (hWep x (sp_sub_dp hFit (by omega) hx)) fun h2 => by
      unfold Sp at hx
      omega

/-- Component 9 of `settlePost_of_writes`. -/
theorem settlePostClaimedQ (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState) (W : Ptr → Prop)
    (qPot qp tot _virt r : UInt64)
    (hFrW1 : FrW t z1 (fun x => W x ∨ x.toNat < STACK_MEM_HI.toNat))
    (hWep : ∀ x, Sp ep.dataPtr 112 x → ¬ W x) :
    (settleWrites cfg ep t z1 qPot qp tot r).readU64 (ep.dataPtr + EpochOff.claimedQuote) =
    t.readU64 (ep.dataPtr + EpochOff.claimedQuote) :=
  settlePostEpWord cfg ep esc tm tp au sink G t z1 W qPot qp tot r EpochOff.claimedQuote
    (by decide) (by decide) (by decide) hFrW1 hWep

/-- Component 10 of `settlePost_of_writes`. -/
theorem settlePostClaimedB (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState) (W : Ptr → Prop)
    (qPot qp tot _virt r : UInt64)
    (hFrW1 : FrW t z1 (fun x => W x ∨ x.toNat < STACK_MEM_HI.toNat))
    (hWep : ∀ x, Sp ep.dataPtr 112 x → ¬ W x) :
    (settleWrites cfg ep t z1 qPot qp tot r).readU64 (ep.dataPtr + EpochOff.claimedBids) =
    t.readU64 (ep.dataPtr + EpochOff.claimedBids) :=
  settlePostEpWord cfg ep esc tm tp au sink G t z1 W qPot qp tot r EpochOff.claimedBids
    (by decide) (by decide) (by decide) hFrW1 hWep

/-- Component 11 of `settlePost_of_writes`. -/
theorem settlePostFrame (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState)
    (qPot qp tot _virt r : UInt64)
    (hFrFin : ∀ x, ¬ Wsettle cfg ep esc tm sink x →
      (settleWrites cfg ep t z1 qPot qp tot r).mem x = t.mem x) :
    ∀ x, ¬ Wsettle cfg ep esc tm sink x → (settleWrites cfg ep t z1 qPot qp tot r).mem x = t.mem x := by
  let _ := G
  exact hFrFin

/-- The exact `SettlePost` holds at the explicit settle store sequence. -/
theorem settlePost_of_writes (cfg ep esc tm tp au sink : AccountView)
    (G : GeoS cfg ep au esc tm tp sink) (t z1 : SvmState) (W : Ptr → Prop)
    (qPot qp tot virt r : UInt64)
    (hFrW1 : FrW t z1 (fun x => W x ∨ x.toNat < STACK_MEM_HI.toNat))
    (hWep : ∀ x, Sp ep.dataPtr 112 x → ¬ W x)
    (hLe : qp.toNat ≤ qPot.toNat)
    (hqp : qp.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hQN : qPot.toNat = (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat)
    (hTN : tot.toNat = (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (hVN : virt.toNat = (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hrNat : r.toNat = nextReserveRateNat (t.readU64 (cfg.dataPtr + RewOff.reserveRateE6)).toNat
      qPot.toNat tot.toNat virt.toNat)
    (hRollFit : (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      (qPot - qp).toNat < 2 ^ 64)
    (pendFit : (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat + qp.toNat < 2 ^ 64)
    (hFrFin : ∀ x, ¬ Wsettle cfg ep esc tm sink x →
      (settleWrites cfg ep t z1 qPot qp tot r).mem x = t.mem x) :
    SettlePost cfg ep esc tm sink t (settleWrites cfg ep t z1 qPot qp tot r) := by
  exact ⟨settlePostSettled cfg ep esc tm tp au sink G t z1 qPot qp tot virt r,
    settlePostQuotePaid cfg ep esc tm tp au sink G t z1 qPot qp tot virt r hqp,
    settlePostActive cfg ep esc tm tp au sink G t z1 qPot qp tot virt r,
    settlePostRollover cfg ep esc tm tp au sink G t z1 qPot qp tot virt r hLe hqp hQN hRollFit,
    settlePostPending cfg ep esc tm tp au sink G t z1 qPot qp tot virt r hqp pendFit,
    settlePostTotQ cfg ep esc tm tp au sink G t z1 qPot qp tot virt r hqp,
    settlePostTotB cfg ep esc tm tp au sink G t z1 qPot qp tot virt r hTN,
    settlePostRate cfg ep esc tm tp au sink G t z1 qPot qp tot virt r hQN hTN hVN hrNat,
    settlePostClaimedQ cfg ep esc tm tp au sink G t z1 W qPot qp tot virt r hFrW1 hWep,
    settlePostClaimedB cfg ep esc tm tp au sink G t z1 W qPot qp tot virt r hFrW1 hWep,
    settlePostFrame cfg ep esc tm tp au sink G t z1 qPot qp tot virt r hFrFin⟩

/-- The explicit nested store sequence equals the generalized final state. -/
theorem settleWrites_eq {cfg ep : AccountView} {t z1 z2 z3 z4 z5 z6 z7 z8 z9 : SvmState}
    {qPot qp tot r : UInt64}
    (hz2 : z1.writeU8 (ep.dataPtr + EpochOff.settled) 1 = z2)
    (hz3 : z2.writeU64 (ep.dataPtr + EpochOff.quotePaid) qp = z3)
    (hz4 : z3.writeU64 (cfg.dataPtr + RewOff.activeQuote) 0 = z4)
    (hz5 : z4.writeU64 (cfg.dataPtr + RewOff.rolloverQuote)
      (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote) + (qPot - qp)) = z5)
    (hz6 : z5.writeU64 (cfg.dataPtr + RewOff.pendingClaims)
      (t.readU64 (cfg.dataPtr + RewOff.pendingClaims) + qp) = z6)
    (hz7 : z6.writeU64 (cfg.dataPtr + RewOff.totalQuoteSpent)
      (RewardModule.satAdd64 (t.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent)) qp) = z7)
    (hz8 : z7.writeU64 (cfg.dataPtr + RewOff.totalTargetBurned)
      (RewardModule.satAdd64 (t.readU64 (cfg.dataPtr + RewOff.totalTargetBurned)) tot) = z8)
    (hz9 : z8.writeU64 (cfg.dataPtr + RewOff.reserveRateE6) r = z9) :
    settleWrites cfg ep t z1 qPot qp tot r = z9 := by
  simp only [settleWrites, ← hz9, ← hz8, ← hz7, ← hz6, ← hz5, ← hz4, ← hz3, ← hz2]

private theorem sp_ep_cfg_disj {cfg ep : AccountView} (h : cfg.toNat + 488 ≤ ep.toNat)
    (hnw : ep.toNat + 200 < 2 ^ 64) {x : Ptr} (hC : Sp cfg.dataPtr 400 x)
    (hE : Sp ep.dataPtr 112 x) : False := by
  have := dp_nat cfg (by omega)
  have := dp_nat ep (by omega)
  unfold Sp at hC hE
  omega

/-- After the first three settle stores, the four cfg counters the remaining
stores read still hold their entry values. -/
theorem settleRdFacts {cfg ep au esc tm tp sink : AccountView} {t z4 : SvmState} {W : Ptr → Prop}
    (G : GeoS cfg ep au esc tm tp sink)
    (hWcfg : ∀ x, Sp cfg.dataPtr 400 x → ¬ W x)
    (I3 : FrW t z4 (fun x => ((((W x ∨ x.toNat < STACK_MEM_HI.toNat) ∨
      Sp (ep.dataPtr + EpochOff.settled) 1 x) ∨
      Sp (ep.dataPtr + EpochOff.quotePaid) 8 x) ∨
      Sp (cfg.dataPtr + RewOff.activeQuote) 8 x))) :
    z4.readU64 (cfg.dataPtr + RewOff.rolloverQuote) =
        t.readU64 (cfg.dataPtr + RewOff.rolloverQuote) ∧
      z4.readU64 (cfg.dataPtr + RewOff.pendingClaims) =
        t.readU64 (cfg.dataPtr + RewOff.pendingClaims) ∧
      z4.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent) =
        t.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent) ∧
      z4.readU64 (cfg.dataPtr + RewOff.totalTargetBurned) =
        t.readU64 (cfg.dataPtr + RewOff.totalTargetBurned) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have rd (off : UInt64) (h1 : 368 ≤ off.toNat) (h2 : off.toNat + 8 ≤ 400) :
      z4.readU64 (cfg.dataPtr + off) = t.readU64 (cfg.dataPtr + off) := by
    have hO := dp_add cfg off (by omega)
    have hC {x : Ptr} (hx : Sp (cfg.dataPtr + off) 8 x) : Sp cfg.dataPtr 400 x :=
      sp_sub_dp (by omega) (by omega) hx
    have hActN : RewOff.activeQuote.toNat = 360 := rfl
    have hAct := dp_add cfg RewOff.activeQuote (by omega)
    exact I3.rd64 _ (by omega) fun x hx hWx => by
      rcases hWx with ((((h | h) | h) | h) | h)
      · exact hWcfg x (hC hx) h
      · exact absurd h (by
          unfold Sp at hx
          omega)
      · exact sp_ep_cfg_disj o0 (by omega) (hC hx) (sp_sub_dp (by decide) (by omega) h)
      · exact sp_ep_cfg_disj o0 (by omega) (hC hx) (sp_sub_dp (by decide) (by omega) h)
      · exact absurd h (by
          unfold Sp at hx h
          omega)
  exact ⟨rd _ (by decide) (by decide), rd _ (by decide) (by decide),
    rd _ (by decide) (by decide), rd _ (by decide) (by decide)⟩

/-- The eight settle stores touch only the settle write footprint: outside
`Wsettle` the final state agrees with the entry state. -/
theorem settleFinalFrame {cfg ep au esc tm tp sink : AccountView} {t z9 : SvmState} {W : Ptr → Prop}
    (G : GeoS cfg ep au esc tm tp sink)
    (hWsub : ∀ x, W x → Wsettle cfg ep esc tm sink x)
    (I8 : FrW t z9 (fun x => (((((((((W x ∨ x.toNat < STACK_MEM_HI.toNat)
      ∨ Sp (ep.dataPtr + EpochOff.settled) 1 x)
      ∨ Sp (ep.dataPtr + EpochOff.quotePaid) 8 x)
      ∨ Sp (cfg.dataPtr + RewOff.activeQuote) 8 x)
      ∨ Sp (cfg.dataPtr + RewOff.rolloverQuote) 8 x)
      ∨ Sp (cfg.dataPtr + RewOff.pendingClaims) 8 x)
      ∨ Sp (cfg.dataPtr + RewOff.totalQuoteSpent) 8 x)
      ∨ Sp (cfg.dataPtr + RewOff.totalTargetBurned) 8 x)
      ∨ Sp (cfg.dataPtr + RewOff.reserveRateE6) 8 x))) :
    ∀ x, ¬ Wsettle cfg ep esc tm sink x → z9.mem x = t.mem x := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  refine I8.mono fun x hx => ?_
  rcases hx with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact hWsub x h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl (sp_sub_dp (by decide) (by omega) h)))
  · exact Or.inr (Or.inr (Or.inl (sp_sub_dp (by decide) (by omega) h)))
  all_goals exact Or.inr (Or.inl (sp_sub_dp (by decide) (by omega) h))

/-- The second half of the settle tail runs to the explicit `settleWrites` state
with the exact reserve-rate value and frame. -/
theorem settleTail2_run (cfg ep esc tm tp au sink : AccountView)
    (epId qPot tot virt qp : UInt64) (t z : SvmState) (W : Ptr → Prop)
    (G : GeoS cfg ep au esc tm tp sink) (hFr : FrW t z W)
    (hWsub : ∀ x, W x → Wsettle cfg ep esc tm sink x)
    (hWcfg : ∀ x, Sp cfg.dataPtr 400 x → ¬ W x)
    (room8 : StackRoom z 8)
    (hQp : qPot = t.readU64 (ep.dataPtr + EpochOff.quotePot))
    (hTot : tot = t.readU64 (ep.dataPtr + EpochOff.totalBids))
    (hVirt : virt = t.readU64 (ep.dataPtr + EpochOff.virtBids))
    (_hqp : qp.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hLe : qp.toNat ≤ qPot.toNat)
    (hVirt3 : virt.toNat + 3 < 2 ^ 64)
    (rollFit : (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      (qPot.toNat - qp.toNat) < 2 ^ 64)
    (pendFit : (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat + qp.toNat < 2 ^ 64) :
    ∃ u, settleTail2 cfg ep epId qPot tot virt qp z = .ok () u ∧
      ∃ r z1, u = { settleWrites cfg ep t z1 qPot qp tot r with
        logs := (settleWrites cfg ep t z1 qPot qp tot r).logs ++
          [s!"{EVT_SETTLE_EPOCH} {epId} {qp} {tot} {r}"] } ∧
        r.toNat = nextReserveRateNat (t.readU64 (cfg.dataPtr + RewOff.reserveRateE6)).toNat
          qPot.toNat tot.toNat virt.toNat ∧
        FrW t z1 (fun x => W x ∨ x.toNat < STACK_MEM_HI.toNat) ∧
        (∀ x, ¬ Wsettle cfg ep esc tm sink x → u.mem x = t.mem x) := by
  have hG := G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have nwC (off : UInt64) (ho : off.toNat + 8 ≤ 400) : (cfg.dataPtr + off).toNat + 8 < 2 ^ 64 := by
    have := dp_add cfg off (by omega)
    omega
  have nwE (off : UInt64) (ho : off.toNat + 8 ≤ 112) : (ep.dataPtr + off).toNat + 8 < 2 ^ 64 := by
    have := dp_add ep off (by omega)
    omega
  have hRollFit : (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + (qPot - qp).toNat < 2 ^ 64 := by
    rw [u64_sub_toNat_noWrap hLe]
    exact rollFit
  have hRdPrev : z.readU64 (cfg.dataPtr + RewOff.reserveRateE6) =
      t.readU64 (cfg.dataPtr + RewOff.reserveRateE6) :=
    hFr.rd64 _ (Nat.le_of_lt (nwC _ (by decide))) fun x hx hWx =>
      hWcfg x (sp_sub_dp (by decide) (by omega) hx) hWx
  refine seq_sub hLe (seq_ld64 hRdPrev (seq_nextRate room8 hVirt3 fun r z1 hFr1 _ hrNat => ?_))
  have hFrW1 : FrW t z1 (fun x => W x ∨ x.toNat < STACK_MEM_HI.toNat) := fun x hx =>
    (hFr1.2 x fun h => h.elim (fun h1 => hx (Or.inr h1)) id).trans (hFr x fun h => hx (Or.inl h))
  have hI3 := ((hFrW1.w8 (ep.dataPtr + EpochOff.settled) 1 fun _ => Or.inr).w64
    (ep.dataPtr + EpochOff.quotePaid) qp (nwE _ (by decide)) fun _ => Or.inr).w64
    (cfg.dataPtr + RewOff.activeQuote) 0 (nwC _ (by decide)) fun _ => Or.inr
  obtain ⟨hRdRoll, hRdPend, hRdTotQ, hRdTotB⟩ := settleRdFacts hG hWcfg hI3
  refine seq_w8 (seq_w64 (seq_w64 (seq_ld64 hRdRoll (seq_add hRollFit
    (seq_ld64 hRdPend (seq_add pendFit (seq_ld64 hRdTotQ (seq_ld64 hRdTotB ?_))))))))
  iterate 5 refine seq_w64 ?_
  refine ⟨_, rfl, r, z1, rfl, ?_, hFrW1, settleFinalFrame hG hWsub
    (((((hI3.w64 _ _ (nwC _ (by decide)) fun _ => Or.inr).w64 _ _ (nwC _ (by decide)) fun _ => Or.inr).w64
      _ _ (nwC _ (by decide)) fun _ => Or.inr).w64 _ _ (nwC _ (by decide)) fun _ => Or.inr).w64
      _ _ (nwC _ (by decide)) fun _ => Or.inr)⟩
  rw [hrNat, hQp, hTot, hVirt]

/-- Epoch fields preserved by settlement stores (`quotePot`, `virtBids`, `totalBids`, `claimed*`). -/
abbrev PreservedEpochFieldCore (off : UInt64) : Prop :=
  (48 ≤ off.toNat ∧ off.toNat + 8 ≤ 72) ∨ (96 ≤ off.toNat ∧ off.toNat + 8 ≤ 112)

/-- `SettlePost` strengthened with preservation of every `PreservedEpochFieldCore`. -/
def FineSettlePostCore (cfg ep esc tm sink : AccountView) (s t : SvmState) : Prop :=
  SettlePost cfg ep esc tm sink s t ∧
    ∀ off, PreservedEpochFieldCore off →
      t.readU64 (ep.dataPtr + off) = s.readU64 (ep.dataPtr + off)

theorem settleTail2_succeeds_fine_core (cfg ep esc tm tp au sink : AccountView)
    (epId qPot tot virt qp : UInt64) (t z : SvmState) (W : Ptr → Prop)
    (G : GeoS cfg ep au esc tm tp sink) (hFr : FrW t z W)
    (hWsub : ∀ x, W x → Wsettle cfg ep esc tm sink x)
    (hWcfg : ∀ x, Sp cfg.dataPtr 400 x → ¬ W x)
    (hWep : ∀ x, Sp ep.dataPtr 112 x → ¬ W x)
    (room8 : StackRoom z 8)
    (hQp : qPot = t.readU64 (ep.dataPtr + EpochOff.quotePot))
    (hTot : tot = t.readU64 (ep.dataPtr + EpochOff.totalBids))
    (hVirt : virt = t.readU64 (ep.dataPtr + EpochOff.virtBids))
    (hqp : qp.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hLe : qp.toNat ≤ qPot.toNat)
    (hVirt3 : virt.toNat + 3 < 2 ^ 64)
    (rollFit : (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      (qPot.toNat - qp.toNat) < 2 ^ 64)
    (pendFit : (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat + qp.toNat < 2 ^ 64) :
    ∃ u, settleTail2 cfg ep epId qPot tot virt qp z = .ok () u ∧
      FineSettlePostCore cfg ep esc tm sink t u := by
  obtain ⟨u, hrun, r, z1, rfl, hrNat, hFrW1, hFrFin⟩ :=
    settleTail2_run cfg ep esc tm tp au sink epId qPot tot virt qp t z W G hFr hWsub hWcfg
      room8 hQp hTot hVirt hqp hLe hVirt3 rollFit pendFit
  refine ⟨_, hrun, (settlePost_of_writes cfg ep esc tm tp au sink G t z1 W qPot qp tot virt r
    hFrW1 hWep hLe hqp (congrArg UInt64.toNat hQp) (congrArg UInt64.toNat hTot)
    (congrArg UInt64.toNat hVirt) hrNat (u64_sub_toNat_noWrap hLe ▸ rollFit)
    pendFit hFrFin).logs, fun off field => settlePostEpWord cfg ep esc tm tp au sink
      G t z1 W qPot qp tot r off (by omega) (by omega) (by omega) hFrW1 hWep⟩

private theorem fr_mem {t z : SvmState} (h : FrW t z (fun x => x.toNat < STACK_MEM_HI.toNat))
    {p : Ptr} {sz : UInt64} (hp : STACK_MEM_HI.toNat ≤ p.toNat) : memEqRange z.mem t.mem p sz :=
  fun x hx => h x (Nat.not_lt.mpr (Nat.le_trans hp hx.1))

private theorem fr_dp8 {t z : SvmState} (h : FrW t z (fun x => x.toNat < STACK_MEM_HI.toNat))
    {a : AccountView} {off : UInt64} (ha : STACK_MEM_HI.toNat ≤ a.toNat) (ho : off.toNat ≤ 400)
    (hnw : a.toNat + 88 + 400 < 2 ^ 64) : z.readU8 (a.dataPtr + off) = t.readU8 (a.dataPtr + off) := by
  have := dp_add a off (by omega)
  exact h _ (by omega)

private theorem fr_dp64 {t z : SvmState} (h : FrW t z (fun x => x.toNat < STACK_MEM_HI.toNat))
    {a : AccountView} {off : UInt64} (ha : STACK_MEM_HI.toNat ≤ a.toNat)
    (ho : off.toNat + 8 ≤ 400) (hnw : a.toNat + 88 + 400 < 2 ^ 64) :
    z.readU64 (a.dataPtr + off) = t.readU64 (a.dataPtr + off) :=
  have := dp_add a off (by omega)
  readU64_eq_of_memEqRange (by omega) (fr_mem h (by omega))

private theorem fr_dpPk {t z : SvmState} (h : FrW t z (fun x => x.toNat < STACK_MEM_HI.toNat))
    {a : AccountView} {off : UInt64} (ha : STACK_MEM_HI.toNat ≤ a.toNat)
    (ho : off.toNat + 32 ≤ 400) (hnw : a.toNat + 88 + 400 < 2 ^ 64) :
    readPubkey z (a.dataPtr + off) = readPubkey t (a.dataPtr + off) :=
  have := dp_add a off (by omega)
  readPubkey_eq_of_memEqRange (by omega) (fr_mem h (by omega))

private theorem fr_keyPk {t z : SvmState} (h : FrW t z (fun x => x.toNat < STACK_MEM_HI.toNat))
    {a : AccountView} (ha : STACK_MEM_HI.toNat ≤ a.toNat) (hnw : a.toNat + 88 < 2 ^ 64) :
    readPubkey z a.keyPtr = readPubkey t a.keyPtr :=
  have hkp : a.keyPtr.toNat = a.toNat + 8 := FrameAuto.keyPtr_noWrap hnw
  readPubkey_eq_of_memEqRange (by omega) (fr_mem h (by omega))

private theorem seq_pkEq {p1 p2 q1 q2 : Ptr} {err : UInt64} {k : SolanaM Unit}
    {s t : SvmState} {P : SvmState → Prop}
    (h1 : readPubkey s p1 = readPubkey t q1) (h2 : readPubkey s p2 = readPubkey t q2)
    (hEq : decide (readPubkey t q1 = readPubkey t q2) = true)
    (hk : ∃ u, k s = .ok () u ∧ P u) :
    ∃ u, (pubkeyEq p1 p2 >>= fun ok => SolanaM.require ok err >>= fun _ => k) s = .ok () u ∧ P u := by
  refine seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_
  rw [h1, h2]
  exact seq_req hEq hk

private theorem settleTail2_of_arm (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink) (r : UInt64)
    (hrNat : r.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (V : Ptr → Prop)
    (hV : ∀ x, V x → Sp esc.dataPtr 165 x ∨ Sp tm.dataPtr 82 x ∨ Sp sink.dataPtr 165 x)
    (hFr : FrW t z (fun x => x.toNat < STACK_MEM_HI.toNat ∨ V x))
    (hRoom : StackRoom z 8) :
    ∃ u, settleTail2 cfg ep (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) r z = .ok () u ∧
      FineSettlePostCore cfg ep esc tm sink t u := by
  obtain ⟨dEp, dCfg, dEsc, dTm, _, dSink, _⟩ := settleDpNat cfg ep au esc tm tp sink G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have disj (p : Ptr) (sz : Nat) (hp : STACK_MEM_HI.toNat ≤ p.toNat)
      (hdisj : p.toNat + sz ≤ esc.dataPtr.toNat) {x : Ptr} (hx : Sp p sz x) :
      ¬ (x.toNat < STACK_MEM_HI.toNat ∨ Sp esc.dataPtr 165 x ∨
        Sp tm.dataPtr 82 x ∨ Sp sink.dataPtr 165 x) := by
    intro h
    unfold Sp at hx
    rcases h with h | h | h | h
    · omega
    all_goals
      unfold Sp at h
      omega
  refine settleTail2_succeeds_fine_core cfg ep esc tm tp au sink _ _ _ _ _ t z _
    ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ (hFr.mono fun x hx => hx.elim Or.inl fun hv => Or.inr (hV x hv))
    (fun x hx => by
      rcases hx with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    (fun x hx => disj _ _ (by omega) (by omega) hx)
    (fun x hx => disj _ _ (by omega) (by omega) hx)
    hRoom rfl rfl rfl hrNat (hrNat ▸ (epochQuotePaid_le_pot _ _ _).1) I.virt3
    (hrNat ▸ I.rollFit) (hrNat ▸ I.pendFit)

/-- The framed read facts the sink arm guards and transfer consume, extracted
from the sink proof: the cursor reads on `tp`, the sink-token and escrow key
reads, the decimals read, the cfg-key, bump and authority-key reads the signed
transfer needs, the five account-span facts the transfer transport needs, and
the seed-span facts, bundled with the `SinkIn` contract itself. -/
theorem settleSink_loads (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z2 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink)
    (hFrW2 : FrW t z2 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (htotN : 0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (hbN : t.readU8 (cfg.dataPtr + RewOff.burnMode) ≠ 0) :
    SinkIn t cfg esc tm tp au sink (t.readU64 (ep.dataPtr + EpochOff.totalBids)) ∧
      (n ≥ 7) ∧
      z2.readU8 tp = t.readU8 tp ∧
      z2.readU64 (tp + ABI.accDataLenOffset) = t.readU64 (tp + ABI.accDataLenOffset) ∧
      z2.readU8 sink = t.readU8 sink ∧
      readPubkey z2 sink.keyPtr = readPubkey t sink.keyPtr ∧
      readPubkey z2 (cfg.dataPtr + RewOff.burnSinkTok) =
        readPubkey t (cfg.dataPtr + RewOff.burnSinkTok) ∧
      readPubkey z2 esc.keyPtr = readPubkey t esc.keyPtr ∧
      z2.readU8 (cfg.dataPtr + RewOff.targetDecimals) =
        t.readU8 (cfg.dataPtr + RewOff.targetDecimals) ∧
      readPubkey z2 cfg.keyPtr = readPubkey t cfg.keyPtr ∧
      z2.readU8 (cfg.dataPtr + RewOff.pdaBump) =
        t.readU8 (cfg.dataPtr + RewOff.pdaBump) ∧
      accKey z2 au = accKey t au ∧
      STACK_MEM_HI.toNat ≤ tp.toNat ∧
      STACK_MEM_HI.toNat ≤ esc.toNat ∧
      STACK_MEM_HI.toNat ≤ tm.toNat ∧
      STACK_MEM_HI.toNat ≤ sink.toNat ∧
      STACK_MEM_HI.toNat ≤ au.toNat ∧
      STACK_MEM_HI.toNat ≤ cfg.keyPtr.toNat ∧
      cfg.keyPtr.toNat + 32 < 2 ^ 64 := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have hKcfg : cfg.keyPtr.toNat = cfg.toNat + 8 := FrameAuto.keyPtr_noWrap (by omega)
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have e80 : (tp + ABI.accDataLenOffset).toNat = tp.toNat + 80 := u64_add_toNat_noWrap (by omega)
  obtain ⟨SI, hn7⟩ := I.sink htotN hbN
  exact ⟨SI, hn7, hFrW2 _ (by omega), readU64_eq_of_memEqRange (by omega) (fr_mem hFrW2 (by omega)),
    hFrW2 _ (by omega), fr_keyPk hFrW2 (by omega) (by omega),
    fr_dpPk hFrW2 (by omega) (by decide) (by omega), fr_keyPk hFrW2 (by omega) (by omega),
    fr_dp8 hFrW2 (by omega) (by decide) (by omega), fr_keyPk hFrW2 (by omega) (by omega),
    fr_dp8 hFrW2 (by omega) (by decide) (by omega), fr_keyPk hFrW2 (by omega) (by omega),
    by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- The SPL transfer contract and the PDA derivation for the sink arm,
transported from the entry-state `SinkIn` contract to the framed post-guard
state. -/
theorem settleSink_transport (cfg ep esc tm tp au sink : AccountView) (t z2 : SvmState)
    (SI : SinkIn t cfg esc tm tp au sink (t.readU64 (ep.dataPtr + EpochOff.totalBids)))
    (hFrW2 : FrW t z2 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hMetaT2 : TailMeta t z2)
    (hRdCfgKey : readPubkey z2 cfg.keyPtr = readPubkey t cfg.keyPtr)
    (_hRdBump : z2.readU8 (cfg.dataPtr + RewOff.pdaBump) =
      t.readU8 (cfg.dataPtr + RewOff.pdaBump))
    (hRdAuKey : accKey z2 au = accKey t au)
    (hTpS : STACK_MEM_HI.toNat ≤ tp.toNat) (hEscS : STACK_MEM_HI.toNat ≤ esc.toNat)
    (hTmS : STACK_MEM_HI.toNat ≤ tm.toNat) (hSinkS : STACK_MEM_HI.toNat ≤ sink.toNat)
    (hAuS : STACK_MEM_HI.toNat ≤ au.toNat) :
    TransferInputsGeneral z2 tp esc tm sink au
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU8 (cfg.dataPtr + RewOff.targetDecimals)) ∧
      pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey z2 cfg.keyPtr)
        (t.readU8 (cfg.dataPtr + RewOff.pdaBump))) z2.callerProgramId =
        pubkeyToBytes (accKey z2 au) := by
  refine ⟨LeanSVM.Verify.SplTransport.transfer_transport SI.spl hMetaT2 SI.base SI.linked
    (fr_mem hFrW2 hTpS) (fr_mem hFrW2 hEscS) (fr_mem hFrW2 hTmS)
    (fr_mem hFrW2 hSinkS) (fr_mem hFrW2 hAuS), ?_⟩
  rw [hRdCfgKey, hMetaT2.2.1, hRdAuKey]
  exact SI.pda

/-- The checked signed transfer execution certificate for the sink arm, from
the transported transfer contract at the framed post-guard state. -/
theorem settleSink_exec (cfg ep esc tm tp au sink : AccountView) (t z2 : SvmState)
    (SI : SinkIn t cfg esc tm tp au sink (t.readU64 (ep.dataPtr + EpochOff.totalBids)))
    (hMetaT2 : TailMeta t z2) (hRoom2 : StackRoom z2 457)
    (hRdAuKey : accKey z2 au = accKey t au)
    (hSeedLo : STACK_MEM_HI.toNat ≤ cfg.keyPtr.toNat)
    (hSeedHi : cfg.keyPtr.toNat + 32 < 2 ^ 64)
    (splT : TransferInputsGeneral z2 tp esc tm sink au
      (t.readU64 (ep.dataPtr + EpochOff.totalBids))
      (t.readU8 (cfg.dataPtr + RewOff.targetDecimals)))
    (hpdaT : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey z2 cfg.keyPtr)
      (t.readU8 (cfg.dataPtr + RewOff.pdaBump))) z2.callerProgramId =
        pubkeyToBytes (accKey z2 au)) :
    ∃ w, CPI.tokenTransferCheckedSigned tp esc tm sink au
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU8 (cfg.dataPtr + RewOff.targetDecimals)) TAG_REW_AUTH
        cfg.keyPtr (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z2 = .ok () w ∧
      TransferPost esc sink (t.readU64 (ep.dataPtr + EpochOff.totalBids)) z2 w :=
  tokenTransferCheckedSigned_exec_ok_general (seed := cfg.keyPtr) (tag := TAG_REW_AUTH)
    (bump := t.readU8 (cfg.dataPtr + RewOff.pdaBump)) splT (hRoom2.mono (by decide))
    ⟨hSeedLo, hSeedHi⟩ (hMetaT2.2.1.symm ▸ SI.callerLen) hpdaT (hRdAuKey.symm ▸ SI.off)

/-- The checked signed transfer of the sink arm succeeds from the framed
post-guard state, with the transfer frame and post-transfer stack room. -/
theorem settleSink_transfer (cfg ep esc tm tp au sink : AccountView) (t z2 : SvmState)
    (SI : SinkIn t cfg esc tm tp au sink (t.readU64 (ep.dataPtr + EpochOff.totalBids)))
    (hFrW2 : FrW t z2 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hMetaT2 : TailMeta t z2) (hRoom2 : StackRoom z2 457)
    (hRdCfgKey : readPubkey z2 cfg.keyPtr = readPubkey t cfg.keyPtr)
    (hRdBump : z2.readU8 (cfg.dataPtr + RewOff.pdaBump) =
      t.readU8 (cfg.dataPtr + RewOff.pdaBump))
    (hRdAuKey : accKey z2 au = accKey t au)
    (hTpS : STACK_MEM_HI.toNat ≤ tp.toNat) (hEscS : STACK_MEM_HI.toNat ≤ esc.toNat)
    (hTmS : STACK_MEM_HI.toNat ≤ tm.toNat) (hSinkS : STACK_MEM_HI.toNat ≤ sink.toNat)
    (hAuS : STACK_MEM_HI.toNat ≤ au.toNat)
    (hSeedLo : STACK_MEM_HI.toNat ≤ cfg.keyPtr.toNat)
    (hSeedHi : cfg.keyPtr.toNat + 32 < 2 ^ 64) :
    ∃ w, CPI.tokenTransferCheckedSigned tp esc tm sink au
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU8 (cfg.dataPtr + RewOff.targetDecimals)) TAG_REW_AUTH
        (AccountView.keyPtr cfg) (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z2 =
        .ok () w ∧
      FrW t w (fun x => x.toNat < STACK_MEM_HI.toNat ∨
        transferBalanceWrites esc sink x) ∧
      StackRoom w 8 := by
  obtain ⟨splT, hpdaT⟩ := settleSink_transport cfg ep esc tm tp au sink t z2 SI hFrW2
    hMetaT2 hRdCfgKey hRdBump hRdAuKey hTpS hEscS hTmS hSinkS hAuS
  obtain ⟨w, hrun, post⟩ := settleSink_exec cfg ep esc tm tp au sink t z2 SI hMetaT2
    hRoom2 hRdAuKey hSeedLo hSeedHi splT hpdaT
  refine ⟨w, hrun, fun x hx => (post.memory x fun h => h.elim (fun h1 => hx (Or.inl h1))
    (fun h1 => hx (Or.inr h1))).trans (hFrW2 x fun h => hx (Or.inl h)),
    SI.roomAfter z2 w hRoom2 (fun x hx => hFrW2 x (by omega)) hMetaT2 hrun⟩

/-- Finish the sink arm in a small context, independently of the CPI transport certificate. -/
theorem settleSink_finish_fine_core (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t w : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink) (r : UInt64)
    (hrNat : r.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hw : FrW t w (fun x => x.toNat < STACK_MEM_HI.toNat ∨
      transferBalanceWrites esc sink x) ∧ StackRoom w 8) :
    ∃ u, settleTail2 cfg ep (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) r w = .ok () u ∧
      FineSettlePostCore cfg ep esc tm sink t u := by
  have hG := G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  have dSink := dp_nat sink (by omega)
  have h64n : (64 : UInt64).toNat = 64 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have dSinkB := dp_add sink 64 (by omega)
  refine settleTail2_of_arm n cfg ep esc tm tp au sink t w hG I r hrNat
    (transferBalanceWrites esc sink) (fun x h => by
      unfold transferBalanceWrites inSpan at h
      rcases h with h | h
      · exact Or.inl (sp_sub_dp (by decide) (by omega) h)
      · exact Or.inr (Or.inr (by
          unfold Sp
          omega))) hw.1 hw.2

/-- The sink-burn arm of the settle midsection succeeds from the framed
post-payout state, producing the exact `SettlePost`. -/
theorem settleSink_succeeds_fine_core (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z2 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink)
    (hFrW2 : FrW t z2 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hMetaT2 : TailMeta t z2) (hRoom2 : StackRoom z2 457)
    (htotN : 0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (hbN : t.readU8 (cfg.dataPtr + RewOff.burnMode) ≠ 0)
    (r : UInt64)
    (hrNat : r.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) :
    ∃ u, settleSinkProg n cfg ep esc tm tp au sink
        (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) r
        (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z2 = .ok () u ∧
      FineSettlePostCore cfg ep esc tm sink t u := by
  obtain ⟨SI, hn7, hRdTp8, hRdTp64, hRdSink8, hRdSinkPk, hRdBurnPk, hRdEscPk, hRdDec,
    hRdCfgKey, hRdBump, hRdAuKey, hTpS, hEscS, hTmS, hSinkS, hAuS, hSeedLo, hSeedHi⟩ :=
    settleSink_loads n cfg ep esc tm tp au sink t z2 G I hFrW2 htotN hbN
  unfold settleSinkProg
  refine seq_req (decide_eq_true hn7) (seq_ld (nextCursor_congr SI.sinkCursor hRdTp8 hRdTp64) ?_)
  have hMem : z2.mem sink = ABI.nonDupMarker := hRdSink8.trans (beq_iff_eq.mp SI.sinkNonDup)
  refine seq_u (Q := fun w => w = z2) ⟨z2, (AccountView.requireNonDup_ok_iff sink
    PErr.aliasedAccounts z2 z2).mpr ⟨hMem, rfl⟩, rfl⟩ fun w hw => ?_
  rw [hw]
  refine seq_pkEq hRdSinkPk hRdBurnPk SI.sinkKey
    (seq_ld ((pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩) ?_)
  rw [hRdEscPk, hRdSinkPk]
  refine seq_req SI.escNeSink (seq_ld8 hRdDec (seq_u (Q := fun w => FrW t w (fun x =>
      x.toNat < STACK_MEM_HI.toNat ∨ transferBalanceWrites esc sink x) ∧ StackRoom w 8)
    (settleSink_transfer cfg ep esc tm tp au sink t z2 SI hFrW2 hMetaT2 hRoom2
      hRdCfgKey hRdBump hRdAuKey hTpS hEscS hTmS hSinkS hAuS hSeedLo hSeedHi)
    fun w hw => settleSink_finish_fine_core n cfg ep esc tm tp au sink t w G I r hrNat hw))

/-- The burn remainder of the settle midsection plus the second half. -/
def settleBurnProg (cfg ep esc tm tp au : AccountView)
    (epId qPot tot virt qp : UInt64) (bump : UInt8) : SolanaM Unit := do
  tokenBurnSigned tp esc tm au tot (AccountView.keyPtr cfg) bump
  settleTail2 cfg ep epId qPot tot virt qp

/-- The six pubkey reads the settle midsection performs on its framed entry
state still hold their entry values. -/
theorem settleMid_loadsPk (cfg ep esc tm tp au sink : AccountView) (t z1 : SvmState)
    (G : GeoS cfg ep au esc tm tp sink)
    (hFrW1 : FrW t z1 (fun x => x.toNat < STACK_MEM_HI.toNat)) :
    readPubkey z1 esc.keyPtr = readPubkey t esc.keyPtr ∧
      readPubkey z1 (cfg.dataPtr + RewOff.targetEscrow) =
        readPubkey t (cfg.dataPtr + RewOff.targetEscrow) ∧
      readPubkey z1 tm.keyPtr = readPubkey t tm.keyPtr ∧
      readPubkey z1 (cfg.dataPtr + RewOff.targetMint) =
        readPubkey t (cfg.dataPtr + RewOff.targetMint) ∧
      readPubkey z1 tp.keyPtr = readPubkey t tp.keyPtr ∧
      readPubkey z1 (cfg.dataPtr + RewOff.targetTokProg) =
        readPubkey t (cfg.dataPtr + RewOff.targetTokProg) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  exact ⟨fr_keyPk hFrW1 (by omega) (by omega), fr_dpPk hFrW1 (by omega) (by decide) (by omega),
    fr_keyPk hFrW1 (by omega) (by omega), fr_dpPk hFrW1 (by omega) (by decide) (by omega),
    fr_keyPk hFrW1 (by omega) (by omega), fr_dpPk hFrW1 (by omega) (by decide) (by omega)⟩

/-- The six field reads the settle midsection performs on its framed entry
state still hold their entry values. -/
theorem settleMid_loadsRd (cfg ep esc tm tp au sink : AccountView) (t z1 : SvmState)
    (G : GeoS cfg ep au esc tm tp sink)
    (hFrW1 : FrW t z1 (fun x => x.toNat < STACK_MEM_HI.toNat)) :
    z1.readU64 (ep.dataPtr + EpochOff.quotePot) =
        t.readU64 (ep.dataPtr + EpochOff.quotePot) ∧
      z1.readU64 (ep.dataPtr + EpochOff.virtBids) =
        t.readU64 (ep.dataPtr + EpochOff.virtBids) ∧
      z1.readU64 (ep.dataPtr + EpochOff.totalBids) =
        t.readU64 (ep.dataPtr + EpochOff.totalBids) ∧
      z1.readU64 (ep.dataPtr + EpochOff.epochId) =
        t.readU64 (ep.dataPtr + EpochOff.epochId) ∧
      z1.readU8 (cfg.dataPtr + RewOff.pdaBump) =
        t.readU8 (cfg.dataPtr + RewOff.pdaBump) ∧
      z1.readU8 (cfg.dataPtr + RewOff.burnMode) =
        t.readU8 (cfg.dataPtr + RewOff.burnMode) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  exact ⟨fr_dp64 hFrW1 (by omega) (by decide) (by omega), fr_dp64 hFrW1 (by omega) (by decide) (by omega),
    fr_dp64 hFrW1 (by omega) (by decide) (by omega), fr_dp64 hFrW1 (by omega) (by decide) (by omega),
    fr_dp8 hFrW1 (by omega) (by decide) (by omega), fr_dp8 hFrW1 (by omega) (by decide) (by omega)⟩

/-- The burn arm of the settle midsection succeeds from the framed
post-payout state, producing the exact `SettlePost`. -/
theorem settleBurn_succeeds_fine_core (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z2 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink)
    (hFrW2 : FrW t z2 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hMetaT2 : TailMeta t z2) (hRoom2 : StackRoom z2 457)
    (htotN : 0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (hb : t.readU8 (cfg.dataPtr + RewOff.burnMode) = 0)
    (r : UInt64)
    (hrNat : r.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) :
    ∃ u, settleBurnProg cfg ep esc tm tp au
        (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) r
        (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z2 = .ok () u ∧
      FineSettlePostCore cfg ep esc tm sink t u := by
  have hG := G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  unfold settleBurnProg
  obtain ⟨w, hrun, hroomw, hmetaw, hframew⟩ := I.burn htotN hb z2 hRoom2
    (fun x hx => hFrW2 x (by omega)) hMetaT2
  exact seq_u (Q := fun w => StackRoom w 8 ∧ TailMeta z2 w ∧
    (∀ x, ¬ (x.toNat < STACK_MEM_HI.toNat ∨
      Sp (esc.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8 x ∨ Sp (tm.dataPtr + 36) 8 x) → w.mem x = z2.mem x))
    ⟨w, hrun, hroomw, hmetaw, hframew⟩ fun w hw => settleTail2_of_arm n cfg ep esc tm tp au sink t w hG
      I r hrNat (fun x => Sp (esc.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8 x ∨ Sp (tm.dataPtr + 36) 8 x)
      (fun x h => h.elim (fun h1 => Or.inl (sp_sub_dp (by decide) (by omega) h1))
        (fun h1 => Or.inr (Or.inl (sp_sub_dp (by decide) (by omega) h1))))
      (fun x hx => (hw.2.2 x fun h => h.elim (fun h1 => hx (Or.inl h1))
        (fun h1 => hx (Or.inr h1))).trans (hFrW2 x fun h => hx (Or.inl h))) hw.1

/-- The zero-bid arm of the settle midsection succeeds from the framed entry
state, producing the exact `SettlePost` at zero quote paid. -/
theorem settleZero_succeeds_fine_core (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z1 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink)
    (hFrW1 : FrW t z1 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hRoom1 : StackRoom z1 8)
    (htot0 : (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat = 0) :
    ∃ u, settleTail2 cfg ep
        (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) 0 z1 = .ok () u ∧
      FineSettlePostCore cfg ep esc tm sink t u :=
  settleTail2_of_arm n cfg ep esc tm tp au sink t z1 G I 0 (by
    rw [show (0 : UInt64).toNat = 0 from rfl, htot0]
    simp [epochQuotePaidNat, batchPayoutNat]) (fun _ => False) (fun _ h => h.elim)
    (fun x hx => hFrW1 x fun h => hx (Or.inl h)) hRoom1

private theorem stackRoom_of_fr {s t : SvmState} {n r1 r2 : Nat}
    (hFr : Fr s t n) (hRoom : StackRoom s r1) (hle : n + r2 ≤ r1) : StackRoom t r2 := by
  have := hFr.1.1
  have := hRoom.1
  exact ⟨by omega, Nat.le_trans hFr.1.2 hRoom.2⟩

/-- The settle remainder succeeds from the framed post-prefix state, producing
the exact `SettlePost`, in both burn arms and in the zero-bid arm. -/
theorem settleMid_succeeds_fine_core (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z1 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink)
    (hFrW1 : FrW t z1 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hMeta1 : TailMeta t z1) (hRoom1 : StackRoom z1 8) (hRoom465 : StackRoom z1 465) :
    ∃ u, settleMid n cfg ep esc tm tp au z1 = .ok () u ∧
      FineSettlePostCore cfg ep esc tm sink t u := by
  obtain ⟨hl1, hl2, hl3, hl4, hl5, hl6⟩ := settleMid_loadsPk cfg ep esc tm tp au sink t z1 G hFrW1
  obtain ⟨hl7, hl8, hl9, hl10, hl11, hl12⟩ := settleMid_loadsRd cfg ep esc tm tp au sink t z1 G hFrW1
  unfold settleMid
  dsimp only
  refine seq_pkEq hl1 hl2 I.escKey (seq_pkEq hl3 hl4 I.tmKey (seq_pkEq hl5 hl6 I.tpKey
    (seq_ld64 hl7 (seq_ld64 hl8 (seq_ld64 hl9 (seq_ld64 hl10 (seq_ld8 hl11 (seq_ld8 hl12 ?_))))))))
  by_cases htot : (t.readU64 (ep.dataPtr + EpochOff.totalBids)) > 0
  · have htotN := UInt64.lt_iff_toNat_lt.mp htot
    rw [ite_eq_left htot]
    have hDen := u64_add_toNat_noWrap I.denomFit
    have hFl : floorMulDiv (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids) + t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat =
        epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
          (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
          (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat := by
      rw [hDen]
      unfold epochQuotePaidNat batchPayoutNat floorMulDiv
      rw [ite_eq_right (by omega)]
    have hNz : t.readU64 (ep.dataPtr + EpochOff.totalBids) +
        t.readU64 (ep.dataPtr + EpochOff.virtBids) ≠ 0 := fun h => by
      have hh := congrArg UInt64.toNat h
      rw [hDen, UInt64.toNat_zero] at hh
      omega
    have hBound : floorMulDiv (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids) +
          t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64 :=
      hFl ▸ Nat.lt_of_le_of_lt (epochQuotePaid_le_pot _ _ _).1
        (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat_lt
    refine seq_add I.denomFit (seq_mul_meta hNz hBound hRoom1 fun r z2 hFr2 hMeta2 hrNat => ?_)
    rw [hFl] at hrNat
    have hFrW2 := hFrW1.trans (FrW.ofFr hFr2)
    have hMetaT2 := hMeta1.trans hMeta2
    have hRoom2 : StackRoom z2 457 := stackRoom_of_fr hFr2 hRoom465 (by decide)
    by_cases hb : t.readU8 (cfg.dataPtr + RewOff.burnMode) = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hb)]
      exact settleBurn_succeeds_fine_core n cfg ep esc tm tp au sink t z2 G I hFrW2 hMetaT2 hRoom2
        htotN hb r hrNat
    · rw [ite_eq_right (by simp [beq_iff_eq, hb])]
      exact settleSink_succeeds_fine_core n cfg ep esc tm tp au sink t z2 G I hFrW2 hMetaT2
        hRoom2 htotN hb r hrNat
  · rw [ite_eq_right htot]
    exact settleZero_succeeds_fine_core n cfg ep esc tm tp au sink t z1 G I hFrW1 hRoom1 (by
      have h := mt UInt64.lt_iff_toNat_lt.mpr htot
      rw [UInt64.toNat_zero] at h
      omega)

/-- The settle tail succeeds from any entry state satisfying `SettleIn` under the
serialized geometry: permissionless, at `slot >= endSlot`, with the exact
`SettlePost`. The ended-epoch prefix runs inline, then the midsection. -/
theorem settleTail_succeeds_fine_core (n : UInt64) (cfg ep esc tm tp au sink : AccountView) (t : SvmState)
    (G : GeoS cfg ep au esc tm tp sink) (I : SettleIn t n cfg ep esc tm tp au sink) :
    ∃ u, settleTail n cfg ep esc tm tp au t = .ok () u ∧ FineSettlePostCore cfg ep esc tm sink t u := by
  have hG := G
  obtain ⟨o0, o1, o2, o3, o4, o5, hi, nw⟩ := G
  unfold settleTail
  refine seq_ld rfl (seq_req (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr I.activePos))
    (seq_pkEq rfl rfl I.epKey (seq_ld rfl (seq_req (beq_iff_eq.mpr I.settled0)
      (seq_getSlot (I.room.mono (by omega)) I.align fun z1 hFr1 hMeta1 _ => ?_)))))
  have hFrW1 : FrW t z1 (fun x => x.toNat < STACK_MEM_HI.toNat) := FrW.ofFr hFr1
  refine seq_ld64 (fr_dp64 hFrW1 (by omega) (by decide) (by omega))
    (seq_req (decide_eq_true (UInt64.le_iff_toNat_le.mpr I.slotGe))
      (settleMid_succeeds_fine_core n cfg ep esc tm tp au sink t z1 hG I hFrW1 hMeta1
        (stackRoom_of_fr hFr1 I.room (by decide)) (stackRoom_of_fr hFr1 I.room (by decide))))

theorem settleTail2_succeeds (cfg ep esc tm tp au sink : AccountView)
    (epId qPot tot virt qp : UInt64) (t z : SvmState) (W : Ptr → Prop)
    (G : GeoS cfg ep au esc tm tp sink) (hFr : FrW t z W)
    (hWsub : ∀ x, W x → Wsettle cfg ep esc tm sink x)
    (hWcfg : ∀ x, Sp cfg.dataPtr 400 x → ¬ W x)
    (hWep : ∀ x, Sp ep.dataPtr 112 x → ¬ W x)
    (room8 : StackRoom z 8)
    (hQp : qPot = t.readU64 (ep.dataPtr + EpochOff.quotePot))
    (hTot : tot = t.readU64 (ep.dataPtr + EpochOff.totalBids))
    (hVirt : virt = t.readU64 (ep.dataPtr + EpochOff.virtBids))
    (hqp : qp.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hLe : qp.toNat ≤ qPot.toNat)
    (hVirt3 : virt.toNat + 3 < 2 ^ 64)
    (rollFit : (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      (qPot.toNat - qp.toNat) < 2 ^ 64)
    (pendFit : (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat + qp.toNat < 2 ^ 64) :
    ∃ u, settleTail2 cfg ep epId qPot tot virt qp z = .ok () u ∧
      SettlePost cfg ep esc tm sink t u :=
  Exists.imp (fun _ h => ⟨h.1, h.2.1⟩) (settleTail2_succeeds_fine_core cfg ep esc tm tp au sink
    epId qPot tot virt qp t z W G hFr hWsub hWcfg hWep room8 hQp hTot hVirt hqp hLe hVirt3 rollFit pendFit)

theorem settleSink_finish (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t w : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink) (r : UInt64)
    (hrNat : r.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat)
    (hw : FrW t w (fun x => x.toNat < STACK_MEM_HI.toNat ∨
      transferBalanceWrites esc sink x) ∧ StackRoom w 8) :
    ∃ u, settleTail2 cfg ep (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) r w = .ok () u ∧
      SettlePost cfg ep esc tm sink t u :=
  Exists.imp (fun _ h => ⟨h.1, h.2.1⟩)
    (settleSink_finish_fine_core n cfg ep esc tm tp au sink t w G I r hrNat hw)

theorem settleSink_succeeds (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z2 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink)
    (hFrW2 : FrW t z2 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hMetaT2 : TailMeta t z2) (hRoom2 : StackRoom z2 457)
    (htotN : 0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (hbN : t.readU8 (cfg.dataPtr + RewOff.burnMode) ≠ 0)
    (r : UInt64)
    (hrNat : r.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) :
    ∃ u, settleSinkProg n cfg ep esc tm tp au sink
        (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) r
        (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z2 = .ok () u ∧
      SettlePost cfg ep esc tm sink t u :=
  Exists.imp (fun _ h => ⟨h.1, h.2.1⟩) (settleSink_succeeds_fine_core n cfg ep esc tm tp au sink
    t z2 G I hFrW2 hMetaT2 hRoom2 htotN hbN r hrNat)

theorem settleBurn_succeeds (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z2 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink)
    (hFrW2 : FrW t z2 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hMetaT2 : TailMeta t z2) (hRoom2 : StackRoom z2 457)
    (htotN : 0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat)
    (hb : t.readU8 (cfg.dataPtr + RewOff.burnMode) = 0)
    (r : UInt64)
    (hrNat : r.toNat = epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) :
    ∃ u, settleBurnProg cfg ep esc tm tp au
        (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) r
        (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z2 = .ok () u ∧
      SettlePost cfg ep esc tm sink t u :=
  Exists.imp (fun _ h => ⟨h.1, h.2.1⟩) (settleBurn_succeeds_fine_core n cfg ep esc tm tp au sink
    t z2 G I hFrW2 hMetaT2 hRoom2 htotN hb r hrNat)

theorem settleZero_succeeds (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z1 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink)
    (hFrW1 : FrW t z1 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hRoom1 : StackRoom z1 8)
    (htot0 : (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat = 0) :
    ∃ u, settleTail2 cfg ep
        (t.readU64 (ep.dataPtr + EpochOff.epochId))
        (t.readU64 (ep.dataPtr + EpochOff.quotePot))
        (t.readU64 (ep.dataPtr + EpochOff.totalBids))
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)) 0 z1 = .ok () u ∧
      SettlePost cfg ep esc tm sink t u :=
  Exists.imp (fun _ h => ⟨h.1, h.2.1⟩)
    (settleZero_succeeds_fine_core n cfg ep esc tm tp au sink t z1 G I hFrW1 hRoom1 htot0)

theorem settleMid_succeeds (n : UInt64) (cfg ep esc tm tp au sink : AccountView)
    (t z1 : SvmState) (G : GeoS cfg ep au esc tm tp sink)
    (I : SettleIn t n cfg ep esc tm tp au sink)
    (hFrW1 : FrW t z1 (fun x => x.toNat < STACK_MEM_HI.toNat))
    (hMeta1 : TailMeta t z1) (hRoom1 : StackRoom z1 8) (hRoom465 : StackRoom z1 465) :
    ∃ u, settleMid n cfg ep esc tm tp au z1 = .ok () u ∧
      SettlePost cfg ep esc tm sink t u :=
  Exists.imp (fun _ h => ⟨h.1, h.2.1⟩)
    (settleMid_succeeds_fine_core n cfg ep esc tm tp au sink t z1 G I hFrW1 hMeta1 hRoom1 hRoom465)

theorem settleTail_succeeds (n : UInt64) (cfg ep esc tm tp au sink : AccountView) (t : SvmState)
    (G : GeoS cfg ep au esc tm tp sink) (I : SettleIn t n cfg ep esc tm tp au sink) :
    ∃ u, settleTail n cfg ep esc tm tp au t = .ok () u ∧ SettlePost cfg ep esc tm sink t u :=
  Exists.imp (fun _ h => ⟨h.1, h.2.1⟩)
    (settleTail_succeeds_fine_core n cfg ep esc tm tp au sink t G I)

/-- Permissionless account validation before the settle tail. No signer guard is needed. -/
structure SettleGuards (s : SvmState) (n : UInt64) (cfg ep au esc tm tp : AccountView)
    (pid : Ptr) : Prop where
  six : (n ≥ 6) = true
  nd0 : (s.readU8 cfg == ABI.nonDupMarker) = true
  nd1 : (s.readU8 ep == ABI.nonDupMarker) = true
  nd2 : (s.readU8 au == ABI.nonDupMarker) = true
  nd3 : (s.readU8 esc == ABI.nonDupMarker) = true
  nd4 : (s.readU8 tm == ABI.nonDupMarker) = true
  nd5 : (s.readU8 tp == ABI.nonDupMarker) = true
  wCfg : (s.readU8 (cfg + ABI.accIsWritableOffset) != 0) = true
  wEp : (s.readU8 (ep + ABI.accIsWritableOffset) != 0) = true
  cfgOwn : decide (readPubkey s cfg.ownerPtr = readPubkey s pid) = true
  cfgLen : (s.readU64 (cfg + ABI.accDataLenOffset) == RewOff.size) = true
  cfgMagic : (s.readU32 (cfg.dataPtr + RewOff.magic) == MAGIC_REWARD) = true
  epOwn : decide (readPubkey s ep.ownerPtr = readPubkey s pid) = true
  epLen : (s.readU64 (ep + ABI.accDataLenOffset) == EpochOff.size) = true
  epMagic : (s.readU32 (ep.dataPtr + EpochOff.magic) == MAGIC_EPOCH) = true
  epCfg : decide (readPubkey s (ep.dataPtr + EpochOff.cfg) = readPubkey s cfg.keyPtr) = true

/-- The `WritesWithin` predicate specialized to a fixed, validated entry state.
Its universal closure is exactly the library's `WritesWithin`, without changing the runtime program. -/
def WritesWithinAt (W : Ptr → Prop) (m : SolanaM Unit) (s : SvmState) : Prop :=
  ∀ a u, m s = .ok a u → memEqOutside u.mem s.mem W

/-- State-indexed footprints are precisely the pointwise form of `WritesWithin`. -/
theorem writesWithin_iff_at (W : Ptr → Prop) (m : SolanaM Unit) :
    WritesWithin W m ↔ ∀ s, WritesWithinAt W m s := Iff.rfl

/-- Determinism turns the settle postcondition into the exact entry-state write certificate. -/
theorem SettlePost.writesWithinAt {cfg ep esc tm sink : AccountView} {s u : SvmState}
    {m : SolanaM Unit} (post : SettlePost cfg ep esc tm sink s u) (run : m s = .ok () u) :
    WritesWithinAt (Wsettle cfg ep esc tm sink) m s := by
  intro a v hv
  cases a
  rw [run] at hv
  cases hv
  exact post.2.2.2.2.2.2.2.2.2.2

/-- Constructive permissionless settlement at or after the end slot, with exact accounting and frame. -/
theorem handleSettleEpoch_exists_fine_core {input : Ptr} {s : SvmState} {n : UInt64}
    {cfg ep au esc tm tp sink : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, cfg, ix, pid) s)
    (c1 : AccountView.nextCursor cfg s = .ok ep s)
    (c2 : AccountView.nextCursor ep s = .ok au s)
    (c3 : AccountView.nextCursor au s = .ok esc s)
    (c4 : AccountView.nextCursor esc s = .ok tm s)
    (c5 : AccountView.nextCursor tm s = .ok tp s)
    (guards : SettleGuards s n cfg ep au esc tm tp pid)
    (geo : GeoS cfg ep au esc tm tp sink) (inputs : SettleIn s n cfg ep esc tm tp au sink) :
    ∃ u, RewardModule.handleSettleEpoch input s = .ok () u ∧
      FineSettlePostCore cfg ep esc tm sink s u ∧
      WritesWithinAt (Wsettle cfg ep esc tm sink) (RewardModule.handleSettleEpoch input) s := by
  have existsPost : ∃ u, RewardModule.handleSettleEpoch input s = .ok () u ∧
      FineSettlePostCore cfg ep esc tm sink s u := by
    obtain ⟨hn, n0, n1, n2, n3, n4, n5, w0, w1, o0, l0, m0, o1, l1, m1, k1⟩ := guards
    unfold RewardModule.handleSettleEpoch
    iterate 19 svm_fwd_step using [fwd_of_eq parse, fwd_of_eq c1, fwd_of_eq c2,
      fwd_of_eq c3, fwd_of_eq c4, fwd_of_eq c5]
    exact settleTail_succeeds_fine_core n cfg ep esc tm tp au sink s geo inputs
  obtain ⟨u, run, post⟩ := existsPost
  exact ⟨u, run, post, post.1.writesWithinAt run⟩

theorem handleSettleEpoch_exists {input : Ptr} {s : SvmState} {n : UInt64}
    {cfg ep au esc tm tp sink : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, cfg, ix, pid) s)
    (c1 : AccountView.nextCursor cfg s = .ok ep s)
    (c2 : AccountView.nextCursor ep s = .ok au s)
    (c3 : AccountView.nextCursor au s = .ok esc s)
    (c4 : AccountView.nextCursor esc s = .ok tm s)
    (c5 : AccountView.nextCursor tm s = .ok tp s)
    (guards : SettleGuards s n cfg ep au esc tm tp pid)
    (geo : GeoS cfg ep au esc tm tp sink) (inputs : SettleIn s n cfg ep esc tm tp au sink) :
    ∃ u, RewardModule.handleSettleEpoch input s = .ok () u ∧ SettlePost cfg ep esc tm sink s u ∧
      WritesWithinAt (Wsettle cfg ep esc tm sink) (RewardModule.handleSettleEpoch input) s :=
  Exists.imp (fun _ h => ⟨h.1, h.2.1.1, h.2.2⟩)
    (handleSettleEpoch_exists_fine_core parse c1 c2 c3 c4 c5 guards geo inputs)

/-- Direct lift through the runtime dispatcher. Its SettleEpoch opcode is 3 (4 is ClaimQuote). -/
theorem reward_settleEpoch_dispatch_exists {input : Ptr} {s : SvmState} {n : UInt64}
    {cfg ep au esc tm tp sink : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : parseIxOnly input s = .ok (n, cfg, ix, pid) s)
    (c1 : AccountView.nextCursor cfg s = .ok ep s)
    (c2 : AccountView.nextCursor ep s = .ok au s)
    (c3 : AccountView.nextCursor au s = .ok esc s)
    (c4 : AccountView.nextCursor esc s = .ok tm s)
    (c5 : AccountView.nextCursor tm s = .ok tp s)
    (guards : SettleGuards s n cfg ep au esc tm tp pid)
    (geo : GeoS cfg ep au esc tm tp sink) (inputs : SettleIn s n cfg ep esc tm tp au sink)
    (len : decide (ix.len ≥ 1) = true) (op : s.readU8 ix.ptr = 3) :
    ∃ u, RewardModule.dispatch input s = .ok () u ∧ SettlePost cfg ep esc tm sink s u ∧
      WritesWithinAt (Wsettle cfg ep esc tm sink) (RewardModule.dispatch input) s := by
  obtain ⟨u, run, post, -⟩ := handleSettleEpoch_exists parse c1 c2 c3 c4 c5 guards geo inputs
  have hdisp : RewardModule.dispatch input s = .ok () u := by
    unfold RewardModule.dispatch
    iterate 3 svm_fwd_step using [fwd_of_eq parse]
    simpa [op] using run
  exact ⟨u, hdisp, post, post.writesWithinAt hdisp⟩

/-- Concrete six-account ABI layout, with no signer bytes set. -/
def settleWitnessAccount (i : Nat) : AccountView :=
  ACC_MEM_LO + UInt64.ofNat ([8, 10744, 21192, 31528, 42032, 52456, 62792][i]!)

/-- Sparse words of an open epoch with ten quote units and zero bids, ending at slot zero. -/
def settleWitnessWords : List (Ptr × UInt64) :=
  [(ACC_MEM_LO, 6),
    (settleWitnessAccount 0, 65791), (settleWitnessAccount 0 + 80, 400),
    (settleWitnessAccount 0 + 88, MAGIC_REWARD.toUInt64),
    (settleWitnessAccount 0 + 88 + RewOff.activeQuote, 10),
    (settleWitnessAccount 1, 65791), (settleWitnessAccount 1 + 80, 112),
    (settleWitnessAccount 1 + 88, MAGIC_EPOCH.toUInt64),
    (settleWitnessAccount 1 + 88 + EpochOff.quotePot, 10),
    (settleWitnessAccount 2, 255),
    (settleWitnessAccount 3, 255), (settleWitnessAccount 3 + 80, 165),
    (settleWitnessAccount 4, 255), (settleWitnessAccount 4 + 80, 82),
    (settleWitnessAccount 5, 255),
    ((settleWitnessAccount 0).keyPtr, 1), ((settleWitnessAccount 1).keyPtr, 2),
    ((settleWitnessAccount 2).keyPtr, 3), ((settleWitnessAccount 3).keyPtr, 4),
    ((settleWitnessAccount 4).keyPtr, 5), ((settleWitnessAccount 5).keyPtr, 6),
    ((settleWitnessAccount 0).dataPtr + RewOff.activeEpochAcc, 2),
    ((settleWitnessAccount 0).dataPtr + RewOff.targetEscrow, 4),
    ((settleWitnessAccount 0).dataPtr + RewOff.targetMint, 5),
    ((settleWitnessAccount 0).dataPtr + RewOff.targetTokProg, 6),
    ((settleWitnessAccount 1).dataPtr + EpochOff.cfg, 1),
    (settleWitnessAccount 6, 1), (settleWitnessAccount 6 + 8, 3)]

/-- A real runtime state with sparse, byte-addressed serialized account memory. -/
def settleWitnessState : SvmState :=
  { mem := fun x =>
      match settleWitnessWords.find? (fun w => w.1 ≤ x && x < w.1 + 8) with
      | none => 0
      | some w => (w.2 >>> ((x - w.1) * 8)).toUInt8 }

/-- Every signer byte in the concrete ABI input is zero. -/
theorem settleWitness_no_signers :
    ([0, 1, 2, 3, 4, 5] : List Nat).all (fun i =>
      settleWitnessState.readU8 (settleWitnessAccount i + ABI.accIsSignerOffset) == 0) = true := by
  decide +kernel

private theorem skipAccounts_step {s : SvmState} {a b c : Ptr} {n : UInt64}
    (nz : n ≠ 0) (next : AccountView.nextCursor a s = .ok b s)
    (rest : skipAccounts b (n - 1) s = .ok c s) :
    skipAccounts a n s = .ok c s := by
  rw [skipAccounts, dite_eq_right nz, bind_ok_iff]
  exact ⟨b, s, next, rest⟩

private theorem parseIxOnly_skip {s : SvmState} {n : UInt64} {ixPtr : Ptr}
    (hn : s.readU64 ACC_MEM_LO = n) (hskip : skipAccounts (ACC_MEM_LO + 8) n s = .ok ixPtr s)
    (hlen : s.readU64 ixPtr = 1) :
    parseIxOnly ACC_MEM_LO s = .ok (n, ACC_MEM_LO + 8, ⟨ixPtr + 8, 1⟩, ixPtr + 8 + 1) s := by
  unfold parseIxOnly firstAccount
  rw [bind_ok_iff]
  refine ⟨n, s, (rawLoadU64_ok_iff ..).mpr ⟨hn.symm, rfl⟩, (bind_ok_iff ..).mpr ⟨ixPtr, s, hskip, ?_⟩⟩
  rw [bind_ok_iff]
  exact ⟨1, s, (rawLoadU64_ok_iff ..).mpr ⟨hlen.symm, rfl⟩, rfl⟩

private theorem settleWitness_geo :
    GeoS (settleWitnessAccount 0) (settleWitnessAccount 1) (settleWitnessAccount 2)
      (settleWitnessAccount 3) (settleWitnessAccount 4) (settleWitnessAccount 5)
      (settleWitnessAccount 6) := by
  constructor
  all_goals decide +kernel

/-- Kernel-checked non-vacuity: real permissionless dispatch settles the concrete open epoch. -/
theorem reward_settleEpoch_dispatch_nonvacuity :
    ∃ u, RewardModule.dispatch ACC_MEM_LO settleWitnessState = .ok () u ∧
      SettlePost (settleWitnessAccount 0) (settleWitnessAccount 1) (settleWitnessAccount 3)
        (settleWitnessAccount 4) (settleWitnessAccount 6) settleWitnessState u ∧
      WritesWithinAt (Wsettle (settleWitnessAccount 0) (settleWitnessAccount 1)
        (settleWitnessAccount 3) (settleWitnessAccount 4) (settleWitnessAccount 6))
        (RewardModule.dispatch ACC_MEM_LO) settleWitnessState := by
  have hparse : parseIxOnly ACC_MEM_LO settleWitnessState =
      .ok (6, settleWitnessAccount 0, ⟨settleWitnessAccount 6 + 8, 1⟩,
        settleWitnessAccount 6 + 9) settleWitnessState := by
    refine parseIxOnly_skip (by decide +kernel) ?_ (by decide +kernel)
    iterate 6 refine skipAccounts_step (by decide +kernel) rfl ?_
    rw [skipAccounts, dite_eq_left (by decide +kernel)]
    rfl
  have hIn : SettleIn settleWitnessState 6 (settleWitnessAccount 0) (settleWitnessAccount 1)
      (settleWitnessAccount 3) (settleWitnessAccount 4) (settleWitnessAccount 5)
      (settleWitnessAccount 2) (settleWitnessAccount 6) := by
    have zero : (settleWitnessState.readU64
        ((settleWitnessAccount 1).dataPtr + EpochOff.totalBids)).toNat = 0 := by decide +kernel
    constructor
    all_goals first
      | decide +kernel
      | exact ⟨by decide +kernel, by decide +kernel⟩
      | exact fun pos => (Nat.lt_irrefl 0 (zero ▸ pos)).elim
  exact reward_settleEpoch_dispatch_exists hparse rfl rfl rfl rfl rfl
    (by constructor
        all_goals decide +kernel)
    settleWitness_geo hIn (by decide +kernel) (by decide +kernel)

/-- An off-curve reward authority for cfg key 1, caller key zero, and bump 2. -/
def settlePositiveAuthority : Pubkey :=
  ⟨9068377242622758682, 11448869613565208533, 15477386028161981081, 13254376870828923399⟩

/-- Seven serialized accounts followed by the one-byte SettleEpoch instruction. -/
def settlePositiveIx : Ptr := settleWitnessAccount 6 + 10504

/-- Positive bids use the real SPL checked transfer to a distinct dead sink.
Ten quote units, two bids and two virtual bids pay five and roll five forward. -/
def settlePositiveWords : List (Ptr × UInt64) :=
  [(ACC_MEM_LO, 7),
    ((settleWitnessAccount 0).dataPtr + RewOff.pdaBump, 258),
    ((settleWitnessAccount 1).dataPtr + EpochOff.totalBids, 2),
    ((settleWitnessAccount 1).dataPtr + EpochOff.virtBids, 2),
    (settleWitnessAccount 3, 65791),
    ((settleWitnessAccount 3).dataPtr + 64, 2),
    ((settleWitnessAccount 3).dataPtr + 108, 1),
    ((settleWitnessAccount 4).dataPtr + 44, 256),
    (settleWitnessAccount 6, 65791), (settleWitnessAccount 6 + 80, 165),
    ((settleWitnessAccount 6).keyPtr, 7),
    ((settleWitnessAccount 6).dataPtr, 5),
    ((settleWitnessAccount 6).dataPtr + 108, 1),
    ((settleWitnessAccount 3).dataPtr, 5),
    ((settleWitnessAccount 0).dataPtr + RewOff.burnSinkTok, 7),
    (settlePositiveIx, 1), (settlePositiveIx + 8, 3)] ++
  ([((settleWitnessAccount 5).keyPtr),
    ((settleWitnessAccount 0).dataPtr + RewOff.targetTokProg),
    ((settleWitnessAccount 3).ownerPtr), ((settleWitnessAccount 4).ownerPtr),
    ((settleWitnessAccount 6).ownerPtr)].flatMap fun p =>
      [(p, splTokenProgId.w0), (p + 8, splTokenProgId.w1),
        (p + 16, splTokenProgId.w2), (p + 24, splTokenProgId.w3)]) ++
  ([((settleWitnessAccount 2).keyPtr), ((settleWitnessAccount 3).dataPtr + 32)].flatMap fun p =>
      [(p, settlePositiveAuthority.w0), (p + 8, settlePositiveAuthority.w1),
        (p + 16, settlePositiveAuthority.w2), (p + 24, settlePositiveAuthority.w3)]) ++
  settleWitnessWords

/-- Byte-addressed positive-bid state using the built-in SPL handler and no transaction signers. -/
def settlePositiveState : SvmState :=
  { mem := fun x =>
      match settlePositiveWords.find? (fun w => w.1 ≤ x && x < w.1 + 8) with
      | none => 0
      | some w => (w.2 >>> ((x - w.1) * 8)).toUInt8 }

private theorem settlePositive_roomAfter (z w : SvmState) (room : StackRoom z 457)
    (mem : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = settlePositiveState.mem x)
    (mt : TailMeta settlePositiveState z)
    (run : CPI.tokenTransferCheckedSigned (settleWitnessAccount 5) (settleWitnessAccount 3)
      (settleWitnessAccount 4) (settleWitnessAccount 6) (settleWitnessAccount 2) 2 0 TAG_REW_AUTH
      (settleWitnessAccount 0).keyPtr 2 z = .ok () w) : StackRoom w 8 := by
  have fr : FrW settlePositiveState z (fun x => x.toNat < STACK_MEM_HI.toNat) :=
    fun x hx => mem x (Nat.le_of_not_gt hx)
  have geo : SplTransferAuto.TransferGeometry z (settleWitnessAccount 5) (settleWitnessAccount 3)
      (settleWitnessAccount 4) (settleWitnessAccount 6) (settleWitnessAccount 2) := by
    constructor
    all_goals first
      | rw [show accKey z (settleWitnessAccount 5) = accKey settlePositiveState (settleWitnessAccount 5)
          from fr_keyPk fr (by decide +kernel) (by decide +kernel)]
        decide +kernel
      | decide +kernel
      | change _ + 88 + (z.readU64 (_ + 80)).toNat + 10240 < 2 ^ 64
        rw [readU64_eq_of_memEqRange (by decide +kernel) (fr_mem fr (by decide +kernel))]
        decide +kernel
      | intro heq
        have hK3 : accKey z (settleWitnessAccount 3) =
            accKey settlePositiveState (settleWitnessAccount 3) :=
          fr_keyPk fr (by decide +kernel) (by decide +kernel)
        have hK6 : accKey z (settleWitnessAccount 6) =
            accKey settlePositiveState (settleWitnessAccount 6) :=
          fr_keyPk fr (by decide +kernel) (by decide +kernel)
        exact absurd (hK3.symm.trans (heq.trans hK6)) (by decide +kernel)
  obtain ⟨-, -, -, sp, -⟩ := SplTransferAuto.spl_transfer_checked_signed_full_spec
    (mt.1 ▸ defaultCpiHandler_satisfies_cpiPolicyAgave _) (room.mono (by decide)) geo
    (by decide +kernel) (by decide +kernel) (fun _ => by
      unfold spansDisjoint
      decide +kernel) run
  have h1 := room.1
  have h2 := room.2
  have : w.stackSp.toNat = z.stackSp.toNat - 448 := by
    rw [sp, u64_sub_toNat_noWrap (by
      change 448 ≤ z.stackSp.toNat
      omega)]
    rfl
  exact ⟨by omega, by omega⟩

private theorem settlePositive_sink :
    SinkIn settlePositiveState (settleWitnessAccount 0) (settleWitnessAccount 3)
      (settleWitnessAccount 4) (settleWitnessAccount 5) (settleWitnessAccount 2)
      (settleWitnessAccount 6) 2 := by
  have hspl : TransferInputsGeneral settlePositiveState (settleWitnessAccount 5)
      (settleWitnessAccount 3) (settleWitnessAccount 4) (settleWitnessAccount 6)
      (settleWitnessAccount 2) 2 0 := by
    constructor
    all_goals first
      | rfl
      | decide +kernel
      | exact ⟨by decide +kernel, by decide +kernel⟩
      | unfold spansDisjoint
        decide +kernel
      | intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl
        all_goals exact ⟨by decide +kernel, by decide +kernel, rfl⟩
  exact ⟨rfl, rfl, by decide +kernel, hspl, by decide +kernel,
    by change ed25519IsOffCurve settlePositiveAuthority = true
       decide +kernel, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    settlePositive_roomAfter⟩

/-- Every field of the positive-bid settle contract is inhabited, including the quantified CPI contract. -/
theorem settlePositive_inputs :
    SettleIn settlePositiveState 7 (settleWitnessAccount 0) (settleWitnessAccount 1)
      (settleWitnessAccount 3) (settleWitnessAccount 4) (settleWitnessAccount 5)
      (settleWitnessAccount 2) (settleWitnessAccount 6) := by
  constructor
  all_goals first
    | decide +kernel
    | exact ⟨by decide +kernel, by decide +kernel⟩
    | intro _ mode
      have one : settlePositiveState.readU8
          ((settleWitnessAccount 0).dataPtr + RewOff.burnMode) = 1 := by decide +kernel
      rw [one] at mode
      exact ((by decide : (1 : UInt8) ≠ 0) mode).elim
    | intro _ _
      exact ⟨settlePositive_sink, by decide +kernel⟩

/-- Both permissionless entry points have a concrete positive-bid execution with exact accounting. -/
theorem settlePositive_entrypoints :
    ∃ h u, RewardModule.handleSettleEpoch ACC_MEM_LO settlePositiveState = .ok () h ∧
      RewardModule.dispatch ACC_MEM_LO settlePositiveState = .ok () u ∧
      SettlePost (settleWitnessAccount 0) (settleWitnessAccount 1) (settleWitnessAccount 3)
        (settleWitnessAccount 4) (settleWitnessAccount 6) settlePositiveState u := by
  have hparse : parseIxOnly ACC_MEM_LO settlePositiveState =
      .ok (7, settleWitnessAccount 0, ⟨settlePositiveIx + 8, 1⟩,
        settlePositiveIx + 9) settlePositiveState := by
    refine parseIxOnly_skip (by decide +kernel) ?_ (by decide +kernel)
    iterate 7 refine skipAccounts_step (by decide +kernel) rfl ?_
    rw [skipAccounts, dite_eq_left (by decide +kernel)]
    rfl
  have guards : SettleGuards settlePositiveState 7 (settleWitnessAccount 0) (settleWitnessAccount 1)
      (settleWitnessAccount 2) (settleWitnessAccount 3) (settleWitnessAccount 4)
      (settleWitnessAccount 5) (settlePositiveIx + 9) := by
    constructor
    all_goals decide +kernel
  obtain ⟨h, hr, -, -⟩ := handleSettleEpoch_exists hparse rfl rfl rfl rfl rfl
    guards settleWitness_geo settlePositive_inputs
  obtain ⟨u, ur, post, -⟩ := reward_settleEpoch_dispatch_exists hparse rfl rfl rfl rfl rfl
    guards settleWitness_geo settlePositive_inputs (by decide +kernel) (by decide +kernel)
  exact ⟨h, u, hr, ur, post⟩

/-- Kernel-checked positive bids, positive exact payout, and nonzero rollover, without transaction signers. -/
theorem reward_settleEpoch_dispatch_positive_nonvacuity :
    (settlePositiveState.readU64 ((settleWitnessAccount 1).dataPtr + EpochOff.totalBids)).toNat = 2 ∧
    settlePositiveState.readU8 ((settleWitnessAccount 0).dataPtr + RewOff.burnMode) = 1 ∧
    ([0, 1, 2, 3, 4, 5, 6] : List Nat).all (fun i =>
      settlePositiveState.readU8 (settleWitnessAccount i + ABI.accIsSignerOffset) == 0) = true ∧
    ∃ u, RewardModule.dispatch ACC_MEM_LO settlePositiveState = .ok () u ∧
      (u.readU64 ((settleWitnessAccount 1).dataPtr + EpochOff.quotePaid)).toNat =
        epochQuotePaidNat 10 2 2 ∧
      0 < (u.readU64 ((settleWitnessAccount 1).dataPtr + EpochOff.quotePaid)).toNat ∧
      (u.readU64 ((settleWitnessAccount 0).dataPtr + RewOff.rolloverQuote)).toNat = 5 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  obtain ⟨h, u, _, run, post⟩ := settlePositive_entrypoints
  refine ⟨u, run, post.2.1, ?_, post.2.2.2.1⟩
  rw [post.2.1]
  decide +kernel

end Percolator.Verify.TypedRewardSettleAndTrace

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardSettleAndTrace."
