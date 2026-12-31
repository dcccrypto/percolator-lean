/-
  Companions.PoolOrdersVerify: the central rules of priced orders, about the compiled functions of Companions.PoolOrders. Not part of an ELF.

  1. `fill_never_better`: a fast fill is never better for the trader than the mark, than any of the signed prices, and an opening pays the fee on top.
  2. `checkOrder_ok`: an order is filled only for its own seat, signed by the owner or a live trading key, with the seat's next number, before its last
     slot, on prices that are no older than itself; `nextSeq_ok`: the number then goes up by one, so the same order cannot pass again (`once`; resting orders: `restUse_ok`,
     `restCancel_all`); `triggerHit_ok`: a stop or a limit waits until every signed price is there.
  3. `first_price_is_unique`: of all updates of a Pyth feed exactly one can settle a wish, so nobody can choose.
  4. `isKey_ok`, `checkPusher_ok`: a price counts only with the signature of a live key of the pinned set; `storeRange_ok`, `widen_ok`, `thirdQuote_ok`: the range
     covers the first two prices and a third one. That the keys differ (`readQuotes`: indices in rising order) and all of the handlers around are tested, not proved.
  5. `pushes_take_a_tenth`: what a pool of a user's market can lose to whoever moves the price; `fadeOf_ok`, `room_comes_back`: no loss shuts it for good.
  6. `under_pays_at_most`, `perOne_ok`, `perOne_total`, `nearer_ok`, `underBase_ok`: a seat closed for too small a margin gets no price better than the mark or the source's, and
     never pays more than it has. `forcedNear_ok`, `pairNear_ok`: nor in the two other closes that its owner did not ask for.
  7. `the_mark_moves_only_on_a_price_that_closes`: the relay and the controller ask one function whether a price counts; `mayDrop_forced`, `stillForced_ok`, `forceGone_ok`: a close by the
     pool can be dropped or begun anew only after the last slot in which it can be filled; `askPrice_forced`: it waits for nothing and takes the prices that ops 22 and 23 take; `no_opening_at_the_stop`: where it can begin nobody opens against the pool again; `mayFill_ok`: meanwhile only closes are filled; `forced_part`: it
     closes no more than the pool holds of the other side and than the record covers; `ownOf_wishWord`, `takeOver_keeps`, `nearOnly_ok`, `askOwn_forced`, `askFits_ok`, `wishFits_forced`, `withOwn_ok`: what the owner asked for goes with
     it, asking does not put the pool's close off, and the pool's own part never gets smaller by that; `numbersOver_ok`: a seat that closes leaves no number to the next one.
  8. `a_wish_is_filled_only_at_a_later_price`, `the_owners_part_waits_too`: with our pushers no wish of an owner is filled at a post that landed less than 130 slots after it;
     `nobody_takes_a_wish_back_while_a_price_can_fill_it`, `a_new_key_does_not_take_a_wish_back`: and until its time is over it stays;
     `no_opening_on_a_silent_feed`, `closes_do_not_ask_the_feed`: openings need a price in the feed that would move the mark now, closes do not.
  9. `heldWord_ok`, `wasCut_ok`, `cut_waits`: when Core has cut the pool's position past this program the mark waits both ways until a look; `nothing_to_close_nothing_waits`: less than one contract stops nothing.
-/
import Companions.PoolOrders
import Companions.OpenGateVerify
import Companions.FeedRelayVerify
import LeanSVM.Verify

namespace Companions.PoolOrders.Verify

open LeanSVM LeanSVM.Verify LeanSVM.Math
open Percolator Companions.RiskController Companions.PoolOrders

/-! ### Small steps -/

private theorem bpure {α : Type} {x y : α} {s t : SvmState} (h : (pure x : SolanaM α) s = .ok y t) : y = x ∧ t = s := by
  simp only [Pure.pure, SolanaM.pure] at h; injection h with a b; exact ⟨a.symm, b.symm⟩

private theorem le_nat {a b : UInt64} (h : decide (a ≤ b) = true) : a.toNat ≤ b.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true h)

/-! ### 1. The price -/

/-- What the trader gets is the worst of the mark and all prices. -/
theorem baseU_worst (mark lo hi : UInt64) (buys : Bool) :
    if buys then mark.toNat ≤ (baseU mark lo hi buys).toNat ∧ hi.toNat ≤ (baseU mark lo hi buys).toNat
    else (baseU mark lo hi buys).toNat ≤ mark.toNat ∧ (baseU mark lo hi buys).toNat ≤ lo.toNat := by
  cases buys
  · simp only [baseU, lower, Bool.false_eq_true, if_false]
    split <;> rename_i h
    · exact ⟨Nat.le_refl _, Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)⟩
    · exact ⟨Nat.le_of_not_lt fun x => h (UInt64.lt_iff_toNat_lt.mpr x), Nat.le_refl _⟩
  · simp only [baseU, higher, if_true]
    split <;> rename_i h
    · exact ⟨Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h), Nat.le_refl _⟩
    · exact ⟨Nat.le_refl _, Nat.le_of_not_lt fun x => h (UInt64.lt_iff_toNat_lt.mpr x)⟩

/-- And nothing worse than that: the base is one of the prices. -/
theorem baseU_is_one (mark lo hi : UInt64) (buys : Bool) :
    baseU mark lo hi buys = mark ∨ baseU mark lo hi buys = (if buys then hi else lo) := by
  cases buys <;> simp only [baseU, lower, higher, Bool.false_eq_true, if_false, if_true] <;> split <;> simp

/-- The fee is on top, rounded against the trader. -/
theorem feePx_ok {base fee px : UInt64} {buys : Bool} {s t : SvmState} (h : feePx base fee buys s = .ok px t) (hsp : 8 ≤ s.stackSp.toNat) :
    fee.toNat ≤ 10000 ∧ (if buys then base.toNat * (10000 + fee.toNat) ≤ px.toNat * 10000 else px.toNat * 10000 ≤ base.toNat * (10000 - fee.toNat)) := by
  have eB : BPS_DEN.toNat = 10000 := by decide
  unfold feePx at h
  obtain ⟨hf, h⟩ := SvmPeel.bind_require_ok h
  have hf' : fee.toNat ≤ 10000 := by have := le_nat hf; rwa [eB] at this
  refine ⟨hf', ?_⟩
  cases buys
  · simp only [Bool.false_eq_true, if_false] at h ⊢
    obtain ⟨-, e, -⟩ := (Math.mulDiv64_ok_iff ..).mp h
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [eB]; exact hf')), eB] at e
    rw [e]; exact Nat.div_mul_le_self _ _
  · simp only [if_true] at h ⊢
    obtain ⟨-, e, -⟩ := Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ hsp h
    have ea : (BPS_DEN + fee).toNat = 10000 + fee.toNat := by rw [UInt64.toNat_add, eB, Nat.mod_eq_of_lt (by omega)]
    rw [ea, eB] at e; omega

theorem feePx_never_better {base fee px : UInt64} {buys : Bool} {s t : SvmState} (h : feePx base fee buys s = .ok px t) (hsp : 8 ≤ s.stackSp.toNat) :
    if buys then base.toNat ≤ px.toNat else px.toNat ≤ base.toNat := by
  obtain ⟨-, h⟩ := feePx_ok h hsp
  cases buys
  · simp only [Bool.false_eq_true, if_false] at h ⊢
    have : base.toNat * (10000 - fee.toNat) ≤ base.toNat * 10000 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega
  · simp only [if_true] at h ⊢
    rw [Nat.mul_add] at h; omega

/-- The price of a FastFill: the base for a covered exit; for an opening the gate held, and the price is `feePx` of the base with the pool's spread and
    a crowd fee. -/
theorem fastPx_ok {cData mData lpData rl sim q : Ptr} {base cap exitQ px : UInt64} {buys : Bool} {s t : SvmState}
    (h : fastPx cData mData lpData rl sim q base cap exitQ buys s = .ok px t) :
    (exitQ = 1 ∧ px = base) ∨ (exitQ ≠ 1 ∧ ∃ uf s1, feePx base (s1.readU64 (cData + CfgOff.spreadBps) + uf) buys s1 = .ok px t) := by
  unfold fastPx at h
  split at h
  · rename_i e; exact Or.inl ⟨by simpa using e, (bpure h).1⟩
  · rename_i e
    refine Or.inr ⟨by simpa using e, ?_⟩
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    obtain ⟨-, s1, -, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨cu, s2, -, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨uf, s3, -, h⟩ := (bind_ok_iff ..).mp h
    exact ⟨uf, s3, SvmPeel.bind_loadU64_ok h⟩

/-- **A fill is never better for the trader than the mark, nor than any price that a server signed.** `lo` and `hi` span the signed prices
    (`storeRange_ok`, `widen_ok`). `hsp`: the program's stack is not used up. -/
theorem fill_never_better {cData mData lpData rl sim q : Ptr} {mark lo hi cap exitQ px : UInt64} {buys : Bool} {s t : SvmState}
    (h : fastPx cData mData lpData rl sim q (baseU mark lo hi buys) cap exitQ buys s = .ok px t)
    (hsp : ∀ (uf : UInt64) (s1 : SvmState), feePx (baseU mark lo hi buys) (s1.readU64 (cData + CfgOff.spreadBps) + uf) buys s1 = .ok px t → 8 ≤ s1.stackSp.toNat) :
    if buys then mark.toNat ≤ px.toNat ∧ hi.toNat ≤ px.toNat else px.toNat ≤ mark.toNat ∧ px.toNat ≤ lo.toNat := by
  have b := baseU_worst mark lo hi buys
  rcases fastPx_ok h with ⟨-, rfl⟩ | ⟨-, uf, s1, h1⟩
  · exact b
  · have w := feePx_never_better h1 (hsp uf s1 h1)
    cases buys
    · simp only [Bool.false_eq_true, if_false] at b w ⊢; omega
    · simp only [if_true] at b w ⊢; omega

/-- The trader's worst price, as the program asks for it. -/
theorem worstOk_iff (px worst : UInt64) (buys : Bool) : worstOk px worst buys = true ↔ if buys then px.toNat ≤ worst.toNat else worst.toNat ≤ px.toNat := by
  cases buys <;> simp [worstOk, UInt64.le_iff_toNat_le]

/-- With one honest server that signs `p`, whatever the other one signs, the fill is no better for the trader than at `p`. So a second key, stolen or
    not, can only make a fill worse or stop it. -/
theorem one_honest_price_is_enough (mark p other : UInt64) (buys : Bool) :
    let b := baseU mark (lower p other) (higher p other) buys
    if buys then p.toNat ≤ b.toNat else b.toNat ≤ p.toNat := by
  intro b
  have w := baseU_worst mark (lower p other) (higher p other) buys
  cases buys
  · simp only [Bool.false_eq_true, if_false] at w ⊢
    refine Nat.le_trans w.2 ?_; simp only [lower]; split <;> rename_i h
    · exact Nat.le_refl _
    · exact Nat.le_of_not_lt fun x => h (UInt64.lt_iff_toNat_lt.mpr x)
  · simp only [if_true] at w ⊢
    refine Nat.le_trans ?_ w.2; simp only [higher]; split <;> rename_i h
    · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)
    · exact Nat.le_refl _

/-! ### 2. The order -/

theorem isKey_ok {sd k : Ptr} {i now r : UInt64} {s t : SvmState} (h : isKey sd k i now s = .ok r t) :
    t = s ∧ (r = 1 → readPubkey s (sd + SeatOff.keys + i * SeatOff.keySize) = readPubkey s k ∧
      now.toNat ≤ (s.readU64 (sd + SeatOff.keys + i * SeatOff.keySize + 32)).toNat) := by
  unfold isKey at h
  obtain ⟨b, s1, h0, h1⟩ := (bind_ok_iff ..).mp h
  clear h
  obtain ⟨hb, e⟩ := (pubkeyEq_ok_iff ..).mp h0
  subst e
  have h := h1; clear h1
  split at h
  · obtain ⟨e1, e2⟩ := bpure h; exact ⟨e2, fun x => absurd (e1.symm.trans x) (by decide)⟩
  · rename_i hn
    replace h := SvmPeel.bind_loadU64_ok h
    split at h
    · obtain ⟨e1, e2⟩ := bpure h; exact ⟨e2, fun x => absurd (e1.symm.trans x) (by decide)⟩
    · rename_i hl
      exact ⟨(bpure h).2, fun _ => ⟨by simpa [hb] using hn, Nat.le_of_not_lt fun x => hl (UInt64.lt_iff_toNat_lt.mpr x)⟩⟩

/-- Who may trade: the owner, or one of the four trading keys until its last slot. -/
def Trader (s : SvmState) (sd k : Ptr) (now : UInt64) : Prop :=
  readPubkey s (sd + SeatOff.owner) = readPubkey s k ∨
    ∃ i, i < KEYS ∧ readPubkey s (sd + SeatOff.keys + i * SeatOff.keySize) = readPubkey s k ∧
      now.toNat ≤ (s.readU64 (sd + SeatOff.keys + i * SeatOff.keySize + 32)).toNat

private theorem zero_same {p : Ptr} {b : Bool} {s t : SvmState} (h : OldKernels.pubkeyIsZero p s = .ok b t) : t = s := by
  unfold OldKernels.pubkeyIsZero at h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  exact (bpure h).2

theorem mayTrade_ok {sd k : Ptr} {now : UInt64} {s t : SvmState} (h : mayTrade sd k now s = .ok () t) : t = s ∧ Trader s sd k now := by
  unfold mayTrade at h
  obtain ⟨b, s1, h0, h1⟩ := (bind_ok_iff ..).mp h
  clear h
  obtain ⟨hb, e⟩ := (pubkeyEq_ok_iff ..).mp h0
  subst e
  have h := h1; clear h1
  split at h
  · rename_i e; exact ⟨(bpure h).2, Or.inl (by simpa [hb] using e)⟩
  · obtain ⟨z, sz, hz, h1⟩ := (bind_ok_iff ..).mp h
    clear h
    have ez := zero_same hz
    subst ez
    have h := h1; clear h1
    obtain ⟨-, h'⟩ := SvmPeel.bind_require_ok h
    clear h; have h := h'; clear h'
    obtain ⟨r0, s0, k0, h'⟩ := (bind_ok_iff ..).mp h
    clear h; have h := h'; clear h'
    obtain ⟨e0, k0⟩ := isKey_ok k0
    subst e0
    split at h
    · rename_i e; exact ⟨(bpure h).2, Or.inr ⟨0, by decide, k0 (by simpa using e)⟩⟩
    · obtain ⟨r1, s1, k1, h'⟩ := (bind_ok_iff ..).mp h
      clear h; have h := h'; clear h'
      obtain ⟨e1, k1⟩ := isKey_ok k1
      subst e1
      split at h
      · rename_i e; exact ⟨(bpure h).2, Or.inr ⟨1, by decide, k1 (by simpa using e)⟩⟩
      · obtain ⟨r2, s2, k2, h'⟩ := (bind_ok_iff ..).mp h
        clear h; have h := h'; clear h'
        obtain ⟨e2, k2⟩ := isKey_ok k2
        subst e2
        split at h
        · rename_i e; exact ⟨(bpure h).2, Or.inr ⟨2, by decide, k2 (by simpa using e)⟩⟩
        · obtain ⟨r3, s3, k3, h'⟩ := (bind_ok_iff ..).mp h
          clear h; have h := h'; clear h'
          obtain ⟨e3, k3⟩ := isKey_ok k3
          subst e3
          have z := (require_ok_iff ..).mp h
          exact ⟨z.2, Or.inr ⟨3, by decide, k3 (by simpa using z.1)⟩⟩

/-- A number that a resting order may use: one of the seat's 64 of now, and its bit is not set. -/
def RestFree (s : SvmState) (sd : Ptr) (n : UInt64) : Prop :=
  (s.readU64 (sd + SeatOff.restBase)).toNat ≤ n.toNat ∧ n.toNat < (s.readU64 (sd + SeatOff.restBase)).toNat + 64 ∧
    (s.readU64 (sd + SeatOff.restUsed) >>> (n - s.readU64 (sd + SeatOff.restBase))) &&& 1 = 0

/-- The order's number may be used: the seat's next one, or for a resting order a free one. -/
def Free (s : SvmState) (sd o : Ptr) : Prop :=
  (s.readU64 (o + OrdOff.flags) &&& 4 = 0 → s.readU64 (o + OrdOff.seq) = s.readU64 (sd + SeatOff.seq)) ∧
    (s.readU64 (o + OrdOff.flags) &&& 4 ≠ 0 → RestFree s sd (s.readU64 (o + OrdOff.seq)))

theorem restFree_ok {sd : Ptr} {n : UInt64} {s t : SvmState} (h : restFree sd n s = .ok () t) : t = s ∧ RestFree s sd n := by
  unfold restFree at h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨a, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨b, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨c, e⟩ := (require_ok_iff ..).mp h
  have a' := le_nat a
  have b' := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true b)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr a'), show (64 : UInt64).toNat = 64 from rfl] at b'
  exact ⟨e, a', by omega, by simpa using c⟩

theorem numberFree_ok {sd o : Ptr} {s t : SvmState} (h : numberFree sd o s = .ok () t) : t = s ∧ Free s sd o := by
  unfold numberFree at h
  replace h := SvmPeel.bind_loadU64_ok h
  split at h <;> rename_i f
  · have f' : s.readU64 (o + OrdOff.flags) &&& 4 = 0 := by simpa using f
    replace h := SvmPeel.bind_loadU64_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    obtain ⟨c, e⟩ := (require_ok_iff ..).mp h
    exact ⟨e, fun _ => by simpa using c, fun x => absurd f' x⟩
  · have f' : ¬ s.readU64 (o + OrdOff.flags) &&& 4 = 0 := by simpa using f
    replace h := SvmPeel.bind_loadU64_ok h
    obtain ⟨e, r⟩ := restFree_ok h
    exact ⟨e, fun x => absurd x f', fun _ => r⟩

/-- **What the program knows about an order that it goes on with.** `b` is the Ed25519 instruction that the runtime has checked: `b + 16` the key,
    `b + 112` the 88 signed bytes. -/
theorem checkOrder_ok {seat : AccountView} {b : Ptr} {seen now : UInt64} {s t : SvmState} (h : checkOrder seat b seen now s = .ok () t) :
    let o := b + 112
    t = s ∧ readPubkey s (o + OrdOff.seat) = readPubkey s (AccountView.keyPtr seat) ∧ Trader s (AccountView.dataPtr seat) (b + 16) now ∧
      Free s (AccountView.dataPtr seat) o ∧ s.readU64 (o + OrdOff.worst) ≠ 0 ∧
      now.toNat ≤ (s.readU64 (o + OrdOff.last)).toNat ∧ (s.readU64 (o + OrdOff.made)).toNat ≤ seen.toNat ∧ seen.toNat ≤ now.toNat ∧
      now.toNat ≤ seen.toNat + FRESH_SLOTS.toNat := by
  intro o
  unfold checkOrder at h
  obtain ⟨u0, s0, h0, h1⟩ := (bind_ok_iff ..).mp h
  clear h
  obtain ⟨e1, e⟩ := (requireKeyEq_ok_iff ..).mp h0
  subst e
  obtain ⟨u1, s1, h0, h⟩ := (bind_ok_iff ..).mp h1
  clear h1
  obtain ⟨e, tr⟩ := mayTrade_ok h0
  subst e
  obtain ⟨u2, s2, h0, h2⟩ := (bind_ok_iff ..).mp h
  clear h
  obtain ⟨e, e2⟩ := numberFree_ok h0
  subst e
  have h := h2; clear h2
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨-, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨e3, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨e4, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨e5, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨e6, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨e7, rfl⟩ := (require_ok_iff ..).mp h
  have g := le_nat e6
  have f := le_nat e7
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr g)] at f
  exact ⟨rfl, e1, tr, e2, by simpa using e3, le_nat e4, le_nat e5, g, by omega⟩

/-- The number goes up by one and does not wrap. -/
theorem nextSeq_ok {sd : Ptr} {s t : SvmState} (h : nextSeq sd s = .ok () t) :
    (t.readU64 (sd + SeatOff.seq)).toNat = (s.readU64 (sd + SeatOff.seq)).toNat + 1 := by
  unfold nextSeq at h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨n, s1, h0, h1⟩ := (bind_ok_iff ..).mp h
  obtain ⟨-, -, en, e⟩ := (checkedAdd64_ok_iff ..).mp h0
  subst e
  have ht : t = s1.writeU64 (sd + SeatOff.seq) n := by
    exact (storeU64_ok_iff ..).mp h1
  rw [ht, MemBytes.readU64_writeU64_self, en]; rfl

/-- **An order is filled at most once**: while the seat's number is past the order's, the order does not pass, whoever sends it and with what prices. -/
theorem once {seat : AccountView} {b : Ptr} {seen now : UInt64} {s t : SvmState} (hf : s.readU64 (b + 112 + OrdOff.flags) &&& 4 = 0)
    (hpast : (s.readU64 (b + 112 + OrdOff.seq)).toNat < (s.readU64 (AccountView.dataPtr seat + SeatOff.seq)).toNat) : checkOrder seat b seen now s ≠ .ok () t := by
  intro h
  have e := (checkOrder_ok h).2.2.2.1.1 hf
  rw [e] at hpast; exact Nat.lt_irrefl _ hpast

private theorem bit_set (u k : UInt64) : ((u ||| ((1 : UInt64) <<< k)) >>> k) &&& 1 = 1 := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_and, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq',
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, UInt64.toBitVec_one, BitVec.getLsbD_one]
  by_cases h : i = 0
  · subst h
    simp only [Nat.add_zero, Nat.sub_self]
    simp
    exact Or.inr (Nat.mod_lt _ (by decide))
  · simp [h]

/-- Using a resting number sets its bit, and then it is not free. -/
theorem restUse_ok {sd : Ptr} {n : UInt64} {s t : SvmState} (h : restUse sd n s = .ok () t) (hsd : sd.toNat + 320 ≤ 2 ^ 64) : ¬ RestFree t sd n := by
  unfold restUse at h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  have e := (storeU64_ok_iff ..).mp h
  subst e
  have a : (sd + SeatOff.restBase).toNat = sd.toNat + 304 := by rw [UInt64.toNat_add, show SeatOff.restBase.toNat = 304 from rfl, Nat.mod_eq_of_lt (by omega)]
  have b : (sd + SeatOff.restUsed).toNat = sd.toNat + 312 := by rw [UInt64.toNat_add, show SeatOff.restUsed.toNat = 312 from rfl, Nat.mod_eq_of_lt (by omega)]
  rintro ⟨-, -, c⟩
  rw [MemBytes.readU64_writeU64_self, MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega), bit_set] at c
  exact absurd c (by decide)

/-- Cancelling is the same as using: a number whose bit is in `which` is not free afterwards, and after "all of them" none of the 64 is. -/
theorem restCancel_all {sd : Ptr} {n : UInt64} {s t : SvmState} (h : restCancel sd 0xFFFFFFFFFFFFFFFF s = .ok () t) (hsd : sd.toNat + 320 ≤ 2 ^ 64)
    (hn : RestFree s sd n) : ¬ RestFree t sd n := by
  unfold restCancel at h
  rw [if_pos (by rfl)] at h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨m, s1, h0, h1⟩ := (bind_ok_iff ..).mp h
  obtain ⟨-, -, en, e⟩ := (checkedAdd64_ok_iff ..).mp h0
  subst e
  replace h1 := SvmPeel.bind_storeU64_ok h1
  have e := (storeU64_ok_iff ..).mp h1
  subst e
  have a : (sd + SeatOff.restBase).toNat = sd.toNat + 304 := by rw [UInt64.toNat_add, show SeatOff.restBase.toNat = 304 from rfl, Nat.mod_eq_of_lt (by omega)]
  have b : (sd + SeatOff.restUsed).toNat = sd.toNat + 312 := by rw [UInt64.toNat_add, show SeatOff.restUsed.toNat = 312 from rfl, Nat.mod_eq_of_lt (by omega)]
  rintro ⟨c, -, -⟩
  rw [MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega), MemBytes.readU64_writeU64_self, en, show (64 : UInt64).toNat = 64 from rfl] at c
  have := hn.2.1
  omega

/-- **An order with a trigger fills only when every signed price has reached it.** `q` holds the lowest and the highest signed price (`storeRange_ok`). -/
theorem triggerHit_ok {o q : Ptr} {s t : SvmState} (h : triggerHit o q s = .ok () t) (ht : s.readU64 (o + OrdOff.trigger) ≠ 0) :
    t = s ∧ (s.readU64 (o + OrdOff.flags) &&& 8 = 0 → (s.readU64 (q + 8)).toNat ≤ (s.readU64 (o + OrdOff.trigger)).toNat) ∧
      (s.readU64 (o + OrdOff.flags) &&& 8 ≠ 0 → (s.readU64 (o + OrdOff.trigger)).toNat ≤ (s.readU64 (q + 0)).toNat) := by
  unfold triggerHit at h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  split at h <;> rename_i f
  · exact absurd (by simpa using f) ht
  · split at h <;> rename_i g
    · replace h := SvmPeel.bind_loadU64_ok h
      obtain ⟨c, e⟩ := (require_ok_iff ..).mp h
      exact ⟨e, fun _ => le_nat c, fun x => absurd (by simpa using g) x⟩
    · replace h := SvmPeel.bind_loadU64_ok h
      obtain ⟨c, e⟩ := (require_ok_iff ..).mp h
      exact ⟨e, fun x => absurd (by simpa using x) g, fun _ => le_nat c⟩

/-! ### 3. The first price after a wish -/

theorem firstAfter_ok {start before made : UInt64} {s t : SvmState} (h : firstAfter start before made s = .ok () t) :
    before.toNat < start.toNat ∧ start.toNat ≤ made.toNat ∧ t = s := by
  unfold firstAfter at h
  obtain ⟨a, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨b, rfl⟩ := (require_ok_iff ..).mp h
  exact ⟨UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true b), le_nat a, rfl⟩

/-- **Nobody can choose the price of a wish.** Two updates of a feed, the second made after the first (so the time before it is at least the first one's
    time): not both can settle a wish that starts at `start`. -/
theorem first_price_is_unique {start b1 m1 b2 m2 : UInt64} {s s' t t' : SvmState} (hchain : m1.toNat ≤ b2.toNat)
    (h1 : firstAfter start b1 m1 s = .ok () t) : firstAfter start b2 m2 s' ≠ .ok () t' := by
  intro h2
  have a := firstAfter_ok h1
  have b := firstAfter_ok h2
  omega

/-! ### 4. The signed prices -/

/-- One signed price: a live key of the set, in force by now, that signed this transaction; the price is a price. -/
def Signed (s : SvmState) (sd : Ptr) (who : AccountView) (i px now : UInt64) : Prop :=
  (∃ s1, AccountView.isSigner who s = .ok true s1) ∧ i < PushFeed.KEYS_MAX ∧ s.readU8 (PushFeed.keyEnt sd i + PushFeed.KeyOff.live) = 1 ∧
    (s.readU64 (PushFeed.keyEnt sd i + PushFeed.KeyOff.activeFrom)).toNat ≤ now.toNat ∧
    readPubkey s (PushFeed.keyEnt sd i + PushFeed.KeyOff.key) = readPubkey s (AccountView.keyPtr who) ∧ px ≠ 0 ∧ px.toNat ≤ MAX_PRICE.toNat

theorem checkPusher_ok {sd : Ptr} {who : AccountView} {i px now : UInt64} {s t : SvmState} (h : checkPusher sd who i px now s = .ok () t) :
    t = s ∧ Signed s sd who i px now := by
  unfold checkPusher at h
  obtain ⟨sg, s1, h0, h1⟩ := (bind_ok_iff ..).mp h
  clear h
  have e : s1 = s := by
    unfold AccountView.isSigner at h0
    replace h0 := SvmPeel.bind_rawLoadU8_ok h0
    exact (bpure h0).2
  subst e
  obtain ⟨a1, h⟩ := SvmPeel.bind_require_ok h1
  subst a1
  obtain ⟨a2, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_loadU8_ok h
  obtain ⟨a3, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨a4, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨u2, s2, h2, h3⟩ := (bind_ok_iff ..).mp h
  clear h
  obtain ⟨a5, e⟩ := (requireKeyEq_ok_iff ..).mp h2
  subst e
  obtain ⟨a6, h⟩ := SvmPeel.bind_require_ok h3
  obtain ⟨a7, e⟩ := (require_ok_iff ..).mp h
  exact ⟨e, ⟨_, h0⟩, of_decide_eq_true a2, by simpa using a3, le_nat a4, a5, by simpa using a6, le_nat a7⟩

/-- The two words of the range, as numbers. -/
def Range (s : SvmState) (out : Ptr) (lo hi : Nat) : Prop := (s.readU64 out).toNat = lo ∧ (s.readU64 (out + 8)).toNat = hi

private theorem add8 {out : Ptr} (h : out.toNat + 16 ≤ 2 ^ 64) : (out + 8).toNat = out.toNat + 8 := by
  rw [UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]

theorem storeRange_ok {a b : UInt64} {out : Ptr} {s t : SvmState} (h : storeRange a b out s = .ok () t) (hout : out.toNat + 16 ≤ 2 ^ 64) :
    Range t out (min a.toNat b.toNat) (max a.toNat b.toNat) := by
  have e8 := add8 hout
  unfold storeRange at h
  split at h <;> rename_i c
  · have c' := UInt64.lt_iff_toNat_lt.mp c
    replace h := SvmPeel.bind_storeU64_ok h
    have e := (storeU64_ok_iff ..).mp h
    subst e
    refine ⟨?_, ?_⟩
    · rw [u64_add_0, MemBytes.readU64_writeU64_disj _ _ _ _ (by rw [e8]; omega) (by omega) (by rw [e8]; omega)]
      rw [MemBytes.readU64_writeU64_self]; omega
    · rw [MemBytes.readU64_writeU64_self]; omega
  · have c' : b.toNat ≤ a.toNat := Nat.le_of_not_lt fun x => c (UInt64.lt_iff_toNat_lt.mpr x)
    replace h := SvmPeel.bind_storeU64_ok h
    have e := (storeU64_ok_iff ..).mp h
    subst e
    refine ⟨?_, ?_⟩
    · rw [u64_add_0, MemBytes.readU64_writeU64_disj _ _ _ _ (by rw [e8]; omega) (by omega) (by rw [e8]; omega)]
      rw [MemBytes.readU64_writeU64_self]; omega
    · rw [MemBytes.readU64_writeU64_self]; omega

theorem widen_ok {p : UInt64} {out : Ptr} {lo hi : Nat} {s t : SvmState} (h : widen p out s = .ok () t) (hout : out.toNat + 16 ≤ 2 ^ 64)
    (r : Range s out lo hi) (hle : lo ≤ hi) : Range t out (min lo p.toNat) (max hi p.toNat) := by
  have e8 := add8 hout
  unfold widen at h
  replace h := SvmPeel.bind_loadU64_ok h
  rw [u64_add_0] at h
  split at h <;> rename_i c
  · have c' := UInt64.lt_iff_toNat_lt.mp c
    have e := (storeU64_ok_iff ..).mp h
    subst e
    rw [u64_add_0]
    refine ⟨by rw [MemBytes.readU64_writeU64_self]; have := r.1; omega, ?_⟩
    rw [MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by rw [e8]; omega) (by rw [e8]; omega)]
    have := r.1; have := r.2; omega
  · have c' : (s.readU64 out).toNat ≤ p.toNat := Nat.le_of_not_lt fun x => c (UInt64.lt_iff_toNat_lt.mpr x)
    replace h := SvmPeel.bind_loadU64_ok h
    split at h <;> rename_i d
    · have d' := UInt64.lt_iff_toNat_lt.mp d
      have e := (storeU64_ok_iff ..).mp h
      subst e
      refine ⟨?_, by rw [MemBytes.readU64_writeU64_self]; have := r.2; omega⟩
      rw [MemBytes.readU64_writeU64_disj _ _ _ _ (by rw [e8]; omega) (by omega) (by rw [e8]; omega)]
      have := r.1; omega
    · have d' : p.toNat ≤ (s.readU64 (out + 8)).toNat := Nat.le_of_not_lt fun x => d (UInt64.lt_iff_toNat_lt.mpr x)
      have e := (bpure h).2
      subst e
      exact ⟨by have := r.1; omega, by have := r.2; omega⟩

private theorem cursor_same {a c : AccountView} {s t : SvmState} (h : AccountView.nextCursor a s = .ok c t) : t = s := PureM.nextCursor a s c t h

/-- The third price joins the range, and its key comes after the second; with two, nothing changes. -/
theorem thirdQuote_ok {sd d : Ptr} {b : AccountView} {k ib now : UInt64} {out : Ptr} {lo hi : Nat} {s t : SvmState}
    (h : thirdQuote sd d b k ib now out s = .ok () t) (hout : out.toNat + 16 ≤ 2 ^ 64) (r : Range s out lo hi) (hle : lo ≤ hi) :
    (k = 2 ∧ t = s) ∨ (k = 3 ∧ ∃ (c : AccountView) (ic pc : UInt64) (s1 : SvmState), ib.toNat < ic.toNat ∧ Signed s1 sd c ic pc now ∧
      Range t out (min lo pc.toNat) (max hi pc.toNat)) := by
  unfold thirdQuote at h
  split at h <;> rename_i e
  · exact Or.inl ⟨by simpa using e, (bpure h).2⟩
  · refine Or.inr ?_
    obtain ⟨a1, h'⟩ := SvmPeel.bind_require_ok h
    clear h; have h := h'; clear h'
    obtain ⟨c, s1, h0, h1⟩ := (bind_ok_iff ..).mp h
    clear h
    have q := cursor_same h0
    subst q
    obtain ⟨u, s2, h2, h⟩ := (bind_ok_iff ..).mp h1
    clear h1
    have q := ((AccountView.requireNonDup_ok_iff ..).mp h2).2
    subst q
    replace h := SvmPeel.bind_loadU8_ok h
    replace h := SvmPeel.bind_loadU64_ok h
    obtain ⟨a2, h⟩ := SvmPeel.bind_require_ok h
    obtain ⟨u3, s3, h3, h4⟩ := (bind_ok_iff ..).mp h
    clear h
    obtain ⟨q, sg⟩ := checkPusher_ok h3
    subst q
    exact ⟨by simpa using a1, c, _, _, _, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true a2), sg, widen_ok h4 hout r hle⟩

/-! ### Whoever can move the price: what a pool of a user's market can lose -/

/-- The book never counts less than the loss before, without what it forgot, plus what the pool lost since. -/
theorem bookNext_loses (loss fade v : UInt64) :
    (bookNext loss fade v true).toNat = min (loss.toNat - fade.toNat + v.toNat) (2 ^ 64 - 1) := by
  have hl := loss.toNat_lt; have hf := fade.toNat_lt; have hv := v.toNat_lt
  unfold bookNext satAdd
  have hm : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := by decide
  by_cases h : loss < fade
  · have h' := UInt64.lt_iff_toNat_lt.mp h
    simp only [h, ↓reduceIte]
    split <;> rename_i c <;> simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_zero, hm] at * <;> omega
  · have h' : fade.toNat ≤ loss.toNat := Nat.le_of_not_lt fun x => h (UInt64.lt_iff_toNat_lt.mpr x)
    have hs : (loss - fade).toNat = loss.toNat - fade.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h')
    simp only [h, ↓reduceIte]
    split <;> rename_i c <;> simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_sub, UInt64.toNat_add, hs, hm] at * <;> omega

/-- The room in numbers: twice what is left of the tenth. -/
theorem bookRoom_eq (eq loss : UInt64) : (bookRoom eq loss).toNat = 2 * (eq.toNat / 10 - loss.toNat) := by
  have he := eq.toNat_lt
  have hq : (eq / LOSS_PARTS).toNat = eq.toNat / 10 := by simp [LOSS_PARTS, UInt64.toNat_div]
  unfold bookRoom
  simp only
  split <;> rename_i c
  · have := UInt64.lt_iff_toNat_lt.mp c; simp only [UInt64.toNat_zero]; omega
  · have c' : loss.toNat ≤ eq.toNat / 10 := by rw [← hq]; exact Nat.le_of_not_lt fun x => c (UInt64.lt_iff_toNat_lt.mpr x)
    have hs : (eq / LOSS_PARTS - loss).toNat = eq.toNat / 10 - loss.toNat := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hq]
    have h2 : (LOSS_LEVER : UInt64).toNat = 2 := rfl
    rw [UInt64.toNat_mul, hs, h2, Nat.mod_eq_of_lt (by omega)]; omega

/-- What the book forgets: a tenth of the pool for each day since the last look, for up to a year, and for a part of a day its part. -/
theorem fadeOf_ok {eq dt r : UInt64} {s t : SvmState} (h : fadeOf eq dt s = .ok r t) :
    r.toNat = eq.toNat / 10 * min dt.toNat (365 * 216000) / 216000 := by
  unfold fadeOf at h
  obtain ⟨-, e, -⟩ := (Math.mulDiv64_ok_iff ..).mp h
  have hq : (eq / LOSS_PARTS).toNat = eq.toNat / 10 := by simp [LOSS_PARTS, UInt64.toNat_div]
  have hd : (BOOK_DAY : UInt64).toNat = 216000 := rfl
  have hy : (BOOK_YEAR : UInt64).toNat = 365 * 216000 := rfl
  have hm : (if dt < BOOK_YEAR then dt else BOOK_YEAR).toNat = min dt.toNat (365 * 216000) := by
    split <;> rename_i c <;> simp only [UInt64.lt_iff_toNat_lt, hy] at c <;> omega
  rw [e, hq, hd, hm]

/-- **No loss shuts a market for good**: when the time since the last look has forgotten the loss, a side may be worth a fifth of the pool again, also when
    every opening before was refused and nobody holds a position. -/
theorem room_comes_back {eq loss fade : UInt64} (h : loss.toNat ≤ fade.toNat) :
    (bookRoom eq (bookNext loss fade 0 true)).toNat = 2 * (eq.toNat / 10) := by
  rw [bookRoom_eq, bookNext_loses]
  simp only [UInt64.toNat_zero, Nat.add_zero]
  omega

/-- One round: a side is worth no more than the room, and the price moves by at most a half of what it was. Then the book stays within the tenth. -/
theorem one_push {eq loss fade w v : UInt64} (hroom : w.toNat ≤ (bookRoom eq (bookNext loss fade 0 true)).toNat) (hmove : 2 * v.toNat ≤ w.toNat)
    (hin : (bookNext loss fade 0 true).toNat ≤ eq.toNat / 10) :
    (bookNext (bookNext loss fade 0 true) 0 v true).toNat ≤ eq.toNat / 10 := by
  rw [bookRoom_eq] at hroom
  rw [bookNext_loses (bookNext loss fade 0 true) 0 v]
  simp only [UInt64.toNat_zero, Nat.sub_zero]
  omega

/-- A round of a push: what the book forgot since the last one, and what the pool lost in it. -/
abbrev Round := Nat × Nat

/-- The pool's money and its book after some rounds. Money comes in by nothing but the rounds (what is paid in raises the pool, not the book). -/
def after : List Round → Nat × Nat → Nat × Nat
  | [], x => x
  | (fade, v) :: rs, (e, l) => after rs (e - v, l - fade + v)

/-- Every round obeys the size rule: with the money and the book of its beginning, its loss is at most half of the room. -/
def Sized : List Round → Nat × Nat → Prop
  | [], _ => True
  | (fade, v) :: rs, (e, l) => 2 * v ≤ 2 * (e / 10 - (l - fade)) ∧ Sized rs (e - v, l - fade + v)

private theorem push_sum (rs : List Round) : ∀ (e l m : Nat), Sized rs (e, l) → e / 10 ≤ m → l ≤ m →
    (rs.map Prod.snd).sum + l ≤ m + (rs.map Prod.fst).sum := by
  induction rs with
  | nil => intro e l m _ _ hl; simpa using hl
  | cons r rs ih =>
    obtain ⟨fade, v⟩ := r
    intro e l m h he hl
    obtain ⟨h1, h2⟩ := h
    have h3 := ih (e - v) (l - fade + v) m h2 (by omega) (by omega)
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **However often somebody lifts and drops the price by up to 50 %, the pool loses at most a tenth of what it had and what its book forgets meanwhile**
    (a tenth of the pool a day). No assumption about who trades, with how many wallets, or what the move costs him. -/
theorem pushes_take_a_tenth (rs : List Round) (e : Nat) (h : Sized rs (e, 0)) :
    (rs.map Prod.snd).sum ≤ e / 10 + (rs.map Prod.fst).sum := by
  simpa using push_sum rs e 0 (e / 10) h (Nat.le_refl _) (Nat.zero_le _)

/-- What the program computes is what the rounds above count: the room of a pool with `eq` and the book after forgetting. -/
theorem round_is_the_program (eq loss fade v : UInt64) (h : 2 * v.toNat ≤ (bookRoom eq (bookNext loss fade 0 true)).toNat) :
    2 * v.toNat ≤ 2 * (eq.toNat / 10 - (loss.toNat - fade.toNat)) := by
  have hl := loss.toNat_lt
  rw [bookRoom_eq, bookNext_loses] at h
  simp only [UInt64.toNat_zero, Nat.add_zero] at h
  omega

/-! ### Closing a seat whose margin is too small -/

/-- The price is on the worse side of the mark, not past `base`, and at most `most` from the mark. -/
theorem nearer_ok {mark base most px : UInt64} {buys : Bool} {s t : SvmState} (h : nearer mark base most buys s = .ok px t)
    (hside : if buys then mark.toNat ≤ base.toNat else base.toNat ≤ mark.toNat) :
    t = s ∧ if buys then mark.toNat ≤ px.toNat ∧ px.toNat ≤ base.toNat ∧ px.toNat - mark.toNat ≤ most.toNat
    else px.toNat ≤ mark.toNat ∧ base.toNat ≤ px.toNat ∧ mark.toNat - px.toNat ≤ most.toNat := by
  have hb := base.toNat_lt; have hm := mark.toNat_lt
  unfold nearer at h
  cases buys
  · simp only [Bool.false_eq_true, if_false] at h hside ⊢
    obtain ⟨e, st⟩ := bpure h
    have d := UInt64.toNat_sub_of_le mark base (UInt64.le_iff_toNat_le.mpr hside)
    refine ⟨st, ?_⟩
    split at e <;> rename_i c <;> rw [UInt64.lt_iff_toNat_lt, d] at c
    · subst e; omega
    · have x := UInt64.toNat_sub_of_le mark most (UInt64.le_iff_toNat_le.mpr (by omega)); subst e; omega
  · simp only [if_true] at h hside ⊢
    obtain ⟨e, st⟩ := bpure h
    have d := UInt64.toNat_sub_of_le base mark (UInt64.le_iff_toNat_le.mpr hside)
    refine ⟨st, ?_⟩
    split at e <;> rename_i c <;> rw [UInt64.lt_iff_toNat_lt, d] at c
    · subst e; omega
    · have x : (mark + most).toNat = mark.toNat + most.toNat := by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      subst e; omega

/-- `perOne` is the quotient rounded down, or the largest number there is if that does not fit. It is never refused, but for no contracts at all. -/
theorem perOne_ok {can qty most : UInt64} {s t : SvmState} (h : perOne can qty s = .ok most t) :
    t = s ∧ (most.toNat = can.toNat * 1000000 / qty.toNat ∨ (most.toNat = 2 ^ 64 - 1 ∧ qty.toNat * 2 ^ 64 ≤ can.toNat * 1000000)) := by
  have eP : POS_SCALE.toNat = 1000000 := by decide
  have eM : OldKernels.mulHi64 can POS_SCALE = LeanSVM.Verify.DslArithU128.mulHi64 can POS_SCALE := rfl
  have hi := LeanSVM.Verify.DslArithU128.mulHi64_toNat can POS_SCALE
  rw [← eM, eP] at hi
  unfold perOne at h
  split at h <;> rename_i c
  · obtain ⟨e, e2⟩ := bpure h
    refine ⟨e2, .inr ⟨by rw [e]; decide, ?_⟩⟩
    have c := UInt64.le_iff_toNat_le.mp c
    rw [hi] at c
    calc qty.toNat * 2 ^ 64 ≤ can.toNat * 1000000 / 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ c
      _ ≤ can.toNat * 1000000 := Nat.div_mul_le_self _ _
  · obtain ⟨-, e, e2⟩ := (Math.mulDiv64_ok_iff ..).mp h
    rw [eP] at e
    exact ⟨e2, .inl e⟩

theorem perOne_total (can qty : UInt64) (s : SvmState) (hq : qty ≠ 0) : ∃ most, perOne can qty s = .ok most s := by
  have eP : POS_SCALE.toNat = 1000000 := by decide
  have eM : OldKernels.mulHi64 can POS_SCALE = LeanSVM.Verify.DslArithU128.mulHi64 can POS_SCALE := rfl
  have hi := LeanSVM.Verify.DslArithU128.mulHi64_toNat can POS_SCALE
  rw [← eM] at hi
  have hp : 0 < qty.toNat := Nat.pos_of_ne_zero fun e => hq (UInt64.toNat_inj.mp e)
  unfold perOne
  split <;> rename_i c
  · exact ⟨_, rfl⟩
  · have c : can.toNat * POS_SCALE.toNat / 2 ^ 64 < qty.toNat := by
      rw [← hi]; exact Nat.lt_of_not_le fun x => c (UInt64.le_iff_toNat_le.mpr x)
    have fits : can.toNat * POS_SCALE.toNat / qty.toNat < 2 ^ 64 := by
      rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm (2 ^ 64)]
      exact (Nat.div_lt_iff_lt_mul (by decide)).mp c
    refine ⟨UInt64.ofNat (can.toNat * POS_SCALE.toNat / qty.toNat), (Math.mulDiv64_ok_iff ..).mpr ⟨hp, ?_, rfl⟩⟩
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits]

/-- **A seat that the pool closes never pays more than it has** (ops 16, 22 and 23): what Core takes for closing `qty` contracts at `d` from the mark, rounded
    up, is at most `can`: the seat's money after its loss, less the margin of what is left. -/
theorem under_pays_at_most {can qty most d : UInt64} {s t : SvmState} (h : perOne can qty s = .ok most t) (hd : d.toNat ≤ most.toNat) :
    (qty.toNat * d.toNat + (POS_SCALE.toNat - 1)) / POS_SCALE.toNat ≤ can.toNat := by
  have eP : POS_SCALE.toNat = 1000000 := by decide
  rw [eP]
  have h1 : qty.toNat * d.toNat ≤ can.toNat * 1000000 := by
    rcases (perOne_ok h).2 with e | ⟨e, big⟩
    · calc qty.toNat * d.toNat ≤ qty.toNat * (can.toNat * 1000000 / qty.toNat) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ can.toNat * 1000000 := Nat.mul_div_le _ _
    · exact Nat.le_trans (Nat.mul_le_mul_left _ (by have := d.toNat_lt; omega)) big
  omega

/-- The price that it is closed at is never better for it than the mark less the liquidation fee, nor than the source's price. -/
theorem underBase_ok {mData q : Ptr} {buys : Bool} {base : UInt64} {s t : SvmState} (h : underBase mData q buys s = .ok base t) (hsp : 8 ≤ s.stackSp.toNat) :
    ∃ px s1, feePx (s.readU64 (mData + MktOff.markPrice)) (s.readU64 (mData + MktOff.liqFeeBps)) buys s = .ok px s1 ∧
      (if buys then (s.readU64 (mData + MktOff.markPrice)).toNat ≤ px.toNat ∧ px.toNat ≤ base.toNat ∧ (s1.readU64 (q + 8)).toNat ≤ base.toNat
       else px.toNat ≤ (s.readU64 (mData + MktOff.markPrice)).toNat ∧ base.toNat ≤ px.toNat ∧ base.toNat ≤ (s1.readU64 (q + 0)).toNat) := by
  unfold underBase at h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨px, s1, hf, h⟩ := (bind_ok_iff ..).mp h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨rfl, -⟩ := bpure h
  have w := feePx_never_better hf hsp
  have b := baseU_worst px (s1.readU64 (q + 0)) (s1.readU64 (q + 8)) buys
  refine ⟨px, s1, hf, ?_⟩
  cases buys
  · simp only [Bool.false_eq_true, if_false] at b w ⊢; exact ⟨w, b.1, b.2⟩
  · simp only [if_true] at b w ⊢; exact ⟨w, b.1, b.2⟩

private theorem bind_run {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  show SolanaM.bind m f s = _
  unfold SolanaM.bind; rw [h]

/-! ### 6b. One function says whether a price of the pushers counts -/

/-- Reading the feed's limited price writes nothing. -/
theorem readPush_same {rl : Ptr} {feed : AccountView} {q : UInt64} {s t : SvmState} (h : FeedRelay.readPush rl feed s = .ok q t) : t = s := by
  unfold FeedRelay.readPush at h
  obtain ⟨⟨⟩, s1, a, h1⟩ := (bind_ok_iff ..).mp h; clear h
  obtain rfl := ((requireKeyEq_ok_iff ..).mp a).2; clear a
  obtain ⟨⟨⟩, s1, a, h2⟩ := (bind_ok_iff ..).mp h1; clear h1
  obtain rfl := ((requireKeyEq_ok_iff ..).mp a).2; clear a
  obtain ⟨n, s1, a, h3⟩ := (bind_ok_iff ..).mp h2; clear h2
  cases a
  obtain ⟨-, h4⟩ := SvmPeel.bind_require_ok h3; clear h3
  replace h4 := SvmPeel.bind_loadU32_ok h4
  obtain ⟨-, h5⟩ := SvmPeel.bind_require_ok h4; clear h4
  replace h5 := SvmPeel.bind_loadU32_ok h5
  obtain ⟨-, h6⟩ := SvmPeel.bind_require_ok h5; clear h5
  obtain ⟨⟨⟩, s1, a, h7⟩ := (bind_ok_iff ..).mp h6; clear h6
  obtain rfl := ((requireKeyEq_ok_iff ..).mp a).2; clear a
  replace h7 := SvmPeel.bind_loadU64_ok h7
  obtain ⟨-, h8⟩ := SvmPeel.bind_require_ok h7
  exact (bpure h8).2

/-- **The mark moves only on a price that closes.** If the relay takes the pushers' price in a slot (`crankPush`), then the controller takes the same price in the
    same slot for the pool's closes: ops 16, 22 and 23 with `maxSourceAge` ask `pushNow`, and it does not answer `notYet`. Both ask `FeedRelay.pushState`. So nobody can
    choose posts on which the mark goes on while the seats that stand against a losing pool cannot be closed. -/
theorem the_mark_moves_only_on_a_price_that_closes {rl out : Ptr} {feed : AccountView} {now ts p : UInt64} {s t : SvmState}
    (h : FeedRelay.crankPush rl feed now ts s = .ok p t) (hts : s.readU64 (out + 0) = ts) (hage : s.readU64 (out + 8) = s.readU64 (rl + FeedRelay.CfgOff.maxSourceAge)) :
    ∃ u, pushNow rl feed now out s = .ok () u := by
  unfold FeedRelay.crankPush at h
  obtain ⟨lim, s1, h1, h'⟩ := (bind_ok_iff ..).mp h
  clear h
  obtain rfl := readPush_same h1
  obtain ⟨⟨⟩, s2, h2, -⟩ := (bind_ok_iff ..).mp h'
  unfold FeedRelay.checkPushFresh at h2
  replace h2 := SvmPeel.bind_loadU64_ok h2
  obtain ⟨r, s3, h3, h4⟩ := (bind_ok_iff ..).mp h2
  obtain ⟨c, -⟩ := (require_ok_iff ..).mp h4
  have c : r = 0 := by simpa using c
  subst c
  have a1 : loadU64 out 0 s1 = .ok ts s1 := by rw [← hts]; rfl
  have a2 : loadU64 out 8 s1 = .ok (s1.readU64 (rl + FeedRelay.CfgOff.maxSourceAge)) s1 := by rw [← hage]; rfl
  have a3 : SolanaM.require ((0 : UInt64) == 0) OErr.notYet s3 = .ok () s3 := rfl
  have e : pushNow rl feed now out s1 = (do
      let raw ← loadU64 (AccountView.dataPtr feed) OracleAdapter.FeedOff.price
      storeU64 out 0 raw
      storeU64 out 8 raw) s3 := (bind_run a1).trans ((bind_run a2).trans ((bind_run h1).trans ((bind_run h3).trans (bind_run a3))))
  rw [e]
  exact ⟨_, rfl⟩

/-- 1 says: the pool closes this seat, and the last slot for that is not over. -/
theorem stillForced_ok {sd : Ptr} {now r : UInt64} {s t : SvmState} (h : stillForced sd now s = .ok r t) :
    t = s ∧ (r = 1 ↔ s.readU8 (sd + SeatOff.state) = FORCED ∧ now.toNat ≤ (s.readU64 (sd + SeatOff.askSlot) + PUSH_LIFE).toNat) := by
  unfold stillForced at h
  replace h := SvmPeel.bind_loadU8_ok h
  split at h <;> rename_i c
  · obtain ⟨e, e2⟩ := bpure h; subst e
    exact ⟨e2, by simp only [show ((0 : UInt64) = 1) = False from by decide, false_iff]; exact fun x => absurd x.1 (by simpa using c)⟩
  · have c : s.readU8 (sd + SeatOff.state) = FORCED := by simpa using c
    replace h := SvmPeel.bind_loadU64_ok h
    split at h <;> rename_i c2 <;> obtain ⟨e, e2⟩ := bpure h <;> subst e
    · have c2 := UInt64.lt_iff_toNat_lt.mp c2
      exact ⟨e2, by simp only [show ((0 : UInt64) = 1) = False from by decide, false_iff]; exact fun x => absurd x.2 (by omega)⟩
    · exact ⟨e2, by simp only [true_iff]; exact ⟨c, Nat.le_of_not_lt fun x => c2 (UInt64.lt_iff_toNat_lt.mpr x)⟩⟩

/-- **A close by the pool is not dropped while it can still be filled**: `askPrice` fills until `askSlot + PUSH_LIFE`, and dropping starts one slot after. -/
theorem mayDrop_forced {sd : Ptr} {now ts pyth : UInt64} {s t : SvmState} (h : mayDrop sd now ts pyth s = .ok () t) (hf : s.readU8 (sd + SeatOff.state) = FORCED) :
    t = s ∧ (s.readU64 (sd + SeatOff.askSlot) + PUSH_LIFE).toNat < now.toNat := by
  unfold mayDrop at h
  replace h := SvmPeel.bind_loadU8_ok h
  rw [hf] at h
  simp only [beq_self_eq_true, if_true] at h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨c, e⟩ := (require_ok_iff ..).mp h
  exact ⟨e, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true c)⟩

/-- **Nor is it begun anew**, which would put the time of the fill off: while it can be filled `stillForced` says so (`stillForced_ok`) and op 21 returns. After that,
    and only then, op 16 has nothing to do (`forceGone`). -/
theorem forceGone_ok {sd : Ptr} {now : UInt64} {s t : SvmState} (h : forceGone sd now s = .ok 1 t) :
    s.readU8 (sd + SeatOff.state) = FORCED ∧ (s.readU64 (sd + SeatOff.askSlot) + PUSH_LIFE).toNat < now.toNat := by
  unfold forceGone at h
  replace h := SvmPeel.bind_loadU8_ok h
  split at h
  · cases h
  rename_i c
  have c : s.readU8 (sd + SeatOff.state) = FORCED := by simpa using c
  obtain ⟨r, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨-, i⟩ := stillForced_ok h1
  split at h <;> rename_i g
  · cases h
  · exact ⟨c, Nat.lt_of_not_le fun x => g (by simpa using i.mpr ⟨c, x⟩)⟩

/-- **A close by the pool waits for nothing.** While it lasts, op 16 takes for it exactly the prices of our pushers that ops 22 and 23 take (`sourceNow`): each one
    that the relay still moves the mark on. Neither the slot nor the second of the close is asked for, so nobody wins time by beginning one anew. -/
theorem askPrice_forced {sd rl out : Ptr} {feed : AccountView} {now ts : UInt64} {s : SvmState}
    (hp : s.readU8 (rl + FeedRelay.CfgOff.sourceType) = FeedRelay.SRC_PUSH) (hf : s.readU8 (sd + SeatOff.state) = FORCED)
    (hl : ¬ s.readU64 (sd + SeatOff.askSlot) + PUSH_LIFE < now) :
    askPrice sd rl feed now ts out s = sourceNow rl feed now ts out s := by
  have h1 : stillForced sd now s = .ok 1 s := by
    show (if s.readU8 (sd + SeatOff.state) != FORCED then (pure 0 : SolanaM UInt64) else (do
      if now > (← loadU64 sd SeatOff.askSlot) + PUSH_LIFE then return 0
      return 1)) s = .ok 1 s
    rw [hf]
    show (if s.readU64 (sd + SeatOff.askSlot) + PUSH_LIFE < now then (pure 0 : SolanaM UInt64) else pure 1) s = .ok 1 s
    rw [if_neg hl]; rfl
  have a1 : loadU8 rl FeedRelay.CfgOff.sourceType s = .ok (s.readU8 (rl + FeedRelay.CfgOff.sourceType)) s := rfl
  have a2 : loadU8 sd SeatOff.state s = .ok (s.readU8 (sd + SeatOff.state)) s := rfl
  have a3 : SolanaM.require ((1 : UInt64) == 1) OErr.notYet s = .ok () s := rfl
  rw [hp] at a1; rw [hf] at a2
  have r : sourceNow rl feed now ts out s = (do storeTwo ts (← loadU64 rl FeedRelay.CfgOff.maxSourceAge) out; pushNow rl feed now out) s := by
    unfold sourceNow
    refine (bind_run a1).trans ?_
    simp only [beq_self_eq_true, if_true]
  rw [r]
  unfold askPrice
  refine (bind_run a1).trans ?_
  simp only [beq_self_eq_true, if_true]
  refine (bind_run a2).trans ?_
  simp only [beq_self_eq_true, if_true]
  refine (bind_run h1).trans ?_
  exact bind_run a3

/-- **Nobody opens against the pool again where its closes can begin for a loss**: over a fifth of what is left there is no room for a side, also if the money at
    risk were counted twice. So the pool's close at a price that is known already is a choice that a seat has once for a position, never a way to trade. -/
theorem no_opening_at_the_stop {eq risk loss : UInt64} (h : eq / LOSS_STOP < loss) (hr : risk.toNat ≤ 2 * eq.toNat) : (bookRoom risk loss).toNat = 0 := by
  have h := UInt64.lt_iff_toNat_lt.mp h
  rw [UInt64.toNat_div, show LOSS_STOP.toNat = 5 from rfl] at h
  rw [bookRoom_eq]
  omega

/-- While the pool closes a seat, only closes are filled: no order makes the position bigger. An owner's own wish stops them all. -/
theorem mayFill_ok {sd : Ptr} {flags : UInt64} {s t : SvmState} (h : mayFill sd flags s = .ok () t) :
    t = s ∧ (s.readU8 (sd + SeatOff.state) = 0 ∨ (s.readU8 (sd + SeatOff.state) = FORCED ∧ flags &&& 2 ≠ 0)) := by
  unfold mayFill at h
  replace h := SvmPeel.bind_loadU8_ok h
  by_cases c0 : s.readU8 (sd + SeatOff.state) = 0
  · simp only [c0, beq_self_eq_true, if_true] at h
    cases h
    exact ⟨rfl, .inl c0⟩
  · have e0 : (s.readU8 (sd + SeatOff.state) == 0) = false := by simpa using c0
    simp only [e0, Bool.false_eq_true, if_false] at h
    obtain ⟨c1, h⟩ := SvmPeel.bind_require_ok h
    obtain ⟨c2, e⟩ := (require_ok_iff ..).mp h
    exact ⟨e, .inr ⟨by simpa using c1, by simpa using c2⟩⟩

private theorem lower_le (a b : UInt64) : (lower a b).toNat ≤ a.toNat ∧ (lower a b).toNat ≤ b.toNat := by
  unfold lower; split <;> rename_i h
  · exact ⟨Nat.le_refl _, Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)⟩
  · exact ⟨Nat.le_of_not_lt fun x => h (UInt64.lt_iff_toNat_lt.mpr x), Nat.le_refl _⟩

theorem lowerOf_ok {a b r : UInt64} {s t : SvmState} (h : lowerOf a b s = .ok r t) : r = lower a b ∧ t = s := by
  unfold lowerOf at h; unfold lower
  split at h <;> rename_i c
  · rw [if_pos c]; exact bpure h
  · rw [if_neg c]; exact bpure h

/-- What the pool's own part of a forced close may be, the last step of `askNow`: no more than `poolSide`, so it never turns the pool's position round, and no
    more than the contracts of the record, so no rule for openings can refuse it. -/
theorem forced_part {ours his r : UInt64} {s t : SvmState} (h : lowerOf ours his s = .ok r t) :
    r.toNat ≤ ours.toNat ∧ r.toNat ≤ his.toNat := by
  obtain ⟨e, -⟩ := lowerOf_ok h; subst e; exact lower_le ours his


private theorem at_ (sd : Ptr) (o : UInt64) (ho : o.toNat < 320) (hsd : sd.toNat + 320 ≤ 2 ^ 64) : (sd + o).toNat = sd.toNat + o.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]

/-- **What the owner asks for does not put the pool's close off**: its slot and its state stay as they were, and there is one wish at a time. -/
theorem askOwn_forced {sd : Ptr} {qty worst now ts : UInt64} {s t : SvmState} (h : askOwn sd qty worst now ts s = .ok () t) (hsd : sd.toNat + 320 ≤ 2 ^ 64)
    (hf : s.readU8 (sd + SeatOff.state) = FORCED) (hl : now.toNat ≤ (s.readU64 (sd + SeatOff.askSlot) + PUSH_LIFE).toNat) :
    t.readU64 (sd + SeatOff.askSlot) = s.readU64 (sd + SeatOff.askSlot) ∧ t.readU8 (sd + SeatOff.state) = FORCED ∧ s.readU64 (sd + SeatOff.askQty) = 0 := by
  have a6 := at_ sd SeatOff.state (by decide) hsd; have a7 := at_ sd SeatOff.askNear (by decide) hsd
  have a112 := at_ sd SeatOff.askQty (by decide) hsd; have a120 := at_ sd SeatOff.askWorst (by decide) hsd
  have a128 := at_ sd SeatOff.askSlot (by decide) hsd; have a136 := at_ sd SeatOff.askTime (by decide) hsd
  simp only [show SeatOff.state.toNat = 6 from rfl, show SeatOff.askNear.toNat = 7 from rfl, show SeatOff.askQty.toNat = 112 from rfl, show SeatOff.askWorst.toNat = 120 from rfl,
    show SeatOff.askSlot.toNat = 128 from rfl, show SeatOff.askTime.toNat = 136 from rfl] at a6 a7 a112 a120 a128 a136
  unfold askOwn at h
  obtain ⟨r, s1, h0, g⟩ := (bind_ok_iff ..).mp h
  clear h
  obtain ⟨e, i⟩ := stillForced_ok h0
  rw [e, i.mpr ⟨hf, hl⟩] at g
  have h := g
  simp only [beq_self_eq_true, if_true] at h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨c, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_storeU64_ok h
  replace h := SvmPeel.bind_storeU64_ok h
  have e := (storeU64_ok_iff ..).mp h
  subst e
  refine ⟨?_, ?_, by simpa using c⟩
  · rw [MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega),
      MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega), MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega)]
  · rw [MemBytes.readU8_writeU64_disj _ _ _ _ (by omega) (by omega), MemBytes.readU8_writeU64_disj _ _ _ _ (by omega) (by omega),
      MemBytes.readU8_writeU64_disj _ _ _ _ (by omega) (by omega), hf]

private theorem mask32 (a : UInt64) : (a &&& 0xFFFFFFFF).toNat = a.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and, show UInt64.toNat 0xFFFFFFFF = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem mask_bit (i : Nat) : (UInt64.toBitVec 0xFFFFFFFF).getLsbD i = decide (i < 32) := by
  rw [show UInt64.toBitVec 0xFFFFFFFF = (BitVec.allOnes 32).setWidth 64 by decide, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases c : i < 32
  · simp [c, show i < 64 by omega]
  · simp [c]

private theorem high_wishWord (own ts : UInt64) : (wishWord own ts >>> 32).toNat = own.toNat % 2 ^ 32 := by
  have e : wishWord own ts >>> 32 = own &&& 0xFFFFFFFF := by
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have k : (UInt64.toBitVec 32 % 64).toNat = 32 := by decide
    unfold wishWord
    simp only [UInt64.toBitVec_shiftRight, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_and, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', k,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, mask_bit]
    by_cases c : i < 32
    · simp [c, show 32 + i < 64 by omega, show ¬ 32 + i < 32 by omega]
    · simp [c, show ¬ 32 + i < 64 by omega]
  rw [e, mask32]

private theorem low_wishWord (own ts : UInt64) : wishWord own ts &&& 0xFFFFFFFF = ts &&& 0xFFFFFFFF := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have k : (UInt64.toBitVec 32 % 64).toNat = 32 := by decide
  unfold wishWord
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_and, BitVec.shiftLeft_eq', k, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, mask_bit]
  by_cases c : i < 32 <;> simp [c]

/-- **The wish keeps its slot, exactly**: what the seat says beside a close by the pool of slot `at_` is the wish's own slot, whether it came up to `WISH_LIFE` slots before
    that close or up to `PUSH_LIFE` after it. So nobody makes a wish older or younger by marking the seat. -/
theorem ownOf_wishWord {at_ own ts : UInt64} (hb : at_.toNat ≤ own.toNat + 320) (hl : own.toNat ≤ at_.toNat + 150) : ownOf at_ (wishWord own ts) = own := by
  have hw := high_wishWord own ts
  have a := at_.toNat_lt; have o := own.toNat_lt
  have d1 : ((at_ - wishWord own ts >>> 32) &&& 0xFFFFFFFF).toNat = (at_.toNat + 2 ^ 32 - own.toNat % 2 ^ 32) % 2 ^ 32 := by
    rw [mask32, UInt64.toNat_sub, hw]; omega
  have d2 : ((wishWord own ts >>> 32 - at_) &&& 0xFFFFFFFF).toNat = (own.toNat + 2 ^ 32 - at_.toNat % 2 ^ 32) % 2 ^ 32 := by
    rw [mask32, UInt64.toNat_sub, hw]; omega
  unfold ownOf
  apply UInt64.toNat_inj.mp
  by_cases c : own.toNat ≤ at_.toNat
  · rw [if_pos (UInt64.le_iff_toNat_le.mpr (by rw [d1]; show _ ≤ 320; omega)), UInt64.toNat_sub, d1]; omega
  · rw [if_neg (fun x => by have := UInt64.le_iff_toNat_le.mp x; rw [d1] at this; replace this : _ ≤ 320 := this; omega),
      if_pos (UInt64.le_iff_toNat_le.mpr (by rw [d2]; show _ ≤ 150; omega)), UInt64.toNat_add, d2]; omega

/-- And its time, to the second. -/
theorem wishTime_wishWord {own ts : UInt64} (h : ts.toNat < 2 ^ 32) : wishWord own ts &&& 0xFFFFFFFF = ts := by
  rw [low_wishWord]; apply UInt64.toNat_inj.mp; rw [mask32]; omega

theorem wishTime_ok {sd : Ptr} {r : UInt64} {s t : SvmState} (h : wishTime sd s = .ok r t) : r = s.readU64 (sd + SeatOff.askTime) &&& 0xFFFFFFFF ∧ t = s := by
  unfold wishTime at h
  exact bpure (SvmPeel.bind_loadU64_ok h)

/-- Taking a wish back does not touch the slot. -/
theorem noWish_slot {sd : Ptr} {s t : SvmState} {u : Unit} (h : noWish sd s = .ok u t) (hsd : sd.toNat + 320 ≤ 2 ^ 64) :
    t.readU64 (sd + SeatOff.askSlot) = s.readU64 (sd + SeatOff.askSlot) := by
  have a6 := at_ sd SeatOff.state (by decide) hsd; have a7 := at_ sd SeatOff.askNear (by decide) hsd
  have a112 := at_ sd SeatOff.askQty (by decide) hsd; have a120 := at_ sd SeatOff.askWorst (by decide) hsd
  have a128 := at_ sd SeatOff.askSlot (by decide) hsd
  simp only [show SeatOff.state.toNat = 6 from rfl, show SeatOff.askNear.toNat = 7 from rfl, show SeatOff.askQty.toNat = 112 from rfl, show SeatOff.askWorst.toNat = 120 from rfl,
    show SeatOff.askSlot.toNat = 128 from rfl] at a6 a7 a112 a120 a128
  unfold noWish at h
  replace h := SvmPeel.bind_loadU8_ok h
  split at h
  · rw [(bpure h).2]
  replace h := SvmPeel.bind_loadU64_ok h
  split at h
  · rw [(bpure h).2]
  replace h := SvmPeel.bind_storeU64_ok h
  replace h := SvmPeel.bind_storeU64_ok h
  replace h := SvmPeel.bind_storeU8_ok h
  split at h
  · replace h := SvmPeel.bind_storeU8_ok h
    obtain ⟨w, s1, h1, h⟩ := (bind_ok_iff ..).mp h
    obtain rfl := (wishTime_ok h1).2
    unfold log64 sysLog64 at h
    cases h
    show SvmState.readU64 _ _ = _
    rw [show ∀ (x : SvmState) (l : List String) (p : Ptr), SvmState.readU64 { x with logs := l } p = x.readU64 p from fun _ _ _ => rfl,
      MemBytes.readU64_writeU8_disj _ _ _ _ (by omega) (by omega), MemBytes.readU64_writeU8_disj _ _ _ _ (by omega) (by omega),
      MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega), MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega)]
  · obtain ⟨w, s1, h1, h⟩ := (bind_ok_iff ..).mp h
    obtain rfl := (wishTime_ok h1).2
    unfold log64 sysLog64 at h
    cases h
    rw [show ∀ (x : SvmState) (l : List String) (p : Ptr), SvmState.readU64 { x with logs := l } p = x.readU64 p from fun _ _ _ => rfl,
      MemBytes.readU64_writeU8_disj _ _ _ _ (by omega) (by omega),
      MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega), MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega)]

/-- **A close by the pool leaves an own wish that can still be filled what it asked for**: its size, its worst price and (`ownOf_wishWord`) its own slot and time. The
    pool's close begins to wait now, so no price from before the pool had to close the seat fills it. -/
theorem takeOver_keeps {sd : Ptr} {now ts : UInt64} {s t : SvmState} (h : takeOver sd now ts s = .ok () t) (hsd : sd.toNat + 320 ≤ 2 ^ 64)
    (ha : s.readU8 (sd + SeatOff.state) = ASKED) (hl : now.toNat ≤ (s.readU64 (sd + SeatOff.askSlot) + WISH_LIFE).toNat) :
    t.readU64 (sd + SeatOff.askSlot) = now ∧
    t.readU64 (sd + SeatOff.askTime) = wishWord (s.readU64 (sd + SeatOff.askSlot)) (s.readU64 (sd + SeatOff.askTime) &&& 0xFFFFFFFF) ∧
    t.readU8 (sd + SeatOff.state) = FORCED ∧
    t.readU64 (sd + SeatOff.askQty) = s.readU64 (sd + SeatOff.askQty) ∧ t.readU64 (sd + SeatOff.askWorst) = s.readU64 (sd + SeatOff.askWorst) := by
  have a6 := at_ sd SeatOff.state (by decide) hsd; have a7 := at_ sd SeatOff.askNear (by decide) hsd
  have a112 := at_ sd SeatOff.askQty (by decide) hsd; have a120 := at_ sd SeatOff.askWorst (by decide) hsd
  have a128 := at_ sd SeatOff.askSlot (by decide) hsd; have a136 := at_ sd SeatOff.askTime (by decide) hsd
  simp only [show SeatOff.state.toNat = 6 from rfl, show SeatOff.askNear.toNat = 7 from rfl, show SeatOff.askQty.toNat = 112 from rfl, show SeatOff.askWorst.toNat = 120 from rfl,
    show SeatOff.askSlot.toNat = 128 from rfl, show SeatOff.askTime.toNat = 136 from rfl] at a6 a7 a112 a120 a128 a136
  unfold takeOver at h
  replace h := SvmPeel.bind_loadU8_ok h
  simp only [ha, beq_self_eq_true, if_true] at h
  replace h := SvmPeel.bind_loadU64_ok h
  rw [if_pos (UInt64.le_iff_toNat_le.mpr hl)] at h
  unfold forceBeside at h
  simp only [bind_assoc] at h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨w, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := wishTime_ok h1
  replace h := SvmPeel.bind_storeU64_ok h
  replace h := SvmPeel.bind_storeU8_ok h
  replace h := SvmPeel.bind_storeU64_ok h
  replace h := SvmPeel.bind_storeU8_ok h
  have e := (bpure h).2
  subst e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [MemBytes.readU64_writeU8_disj _ _ _ _ (by omega) (by omega), SvmState.readU64_writeU64_same]
  · rw [MemBytes.readU64_writeU8_disj _ _ _ _ (by omega) (by omega), MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega), MemBytes.readU64_writeU8_disj _ _ _ _ (by omega) (by omega),
      SvmState.readU64_writeU64_same]
  · rw [MemBytes.readU8_writeU8_self]
  · rw [MemBytes.readU64_writeU8_disj _ _ _ _ (by omega) (by omega), MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega), MemBytes.readU64_writeU8_disj _ _ _ _ (by omega) (by omega),
      MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega)]
  · rw [MemBytes.readU64_writeU8_disj _ _ _ _ (by omega) (by omega), MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega), MemBytes.readU64_writeU8_disj _ _ _ _ (by omega) (by omega),
      MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega)]

/-- How far from the mark a close by force may be: a tenth at most. -/
theorem forcedMost_ok {mData : Ptr} {mark r : UInt64} {s t : SvmState} (h : forcedMost mData mark s = .ok r t) : r.toNat ≤ mark.toNat / 10 := by
  unfold forcedMost at h
  obtain ⟨b, s1, -, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨e, -⟩ := lowerOf_ok h
  have l := (lower_le b (mark / 10)).2
  rw [← e, UInt64.toNat_div, show (10 : UInt64).toNat = 10 from rfl] at l
  exact l

/-- **A wish that stood beside a close by the pool closes at most a tenth from the mark**, like that close, also when its owner named no worst price. -/
theorem nearOnly_ok {sd mData : Ptr} {px : UInt64} {s t : SvmState} (h : nearOnly sd mData px s = .ok () t) (hs : s.readU8 (sd + SeatOff.state) ≠ FORCED)
    (hn : s.readU8 (sd + SeatOff.askNear) ≠ 0) :
    ∃ s1 s2 most far, forcedMost mData (s.readU64 (mData + MktOff.markPrice)) s1 = .ok most s2 ∧ far.toNat ≤ most.toNat ∧ most.toNat ≤ (s.readU64 (mData + MktOff.markPrice)).toNat / 10 ∧
      ∃ s0, apartBy px (s.readU64 (mData + MktOff.markPrice)) s0 = .ok far s1 := by
  unfold nearOnly at h
  replace h := SvmPeel.bind_loadU8_ok h
  rw [if_neg (by simpa using hs)] at h
  replace h := SvmPeel.bind_loadU8_ok h
  rw [if_neg (by simpa using hn)] at h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨far, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨most, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨c, -⟩ := (require_ok_iff ..).mp h
  exact ⟨s1, s2, most, far, h2, le_nat c, forcedMost_ok h2, _, h1⟩

/-- What `askFits` says is the rule for the worst price. -/
theorem askFits_ok {sd : Ptr} {px : UInt64} {buys : Bool} {s t : SvmState} (h : askFits sd px buys s = .ok 1 t) :
    s.readU64 (sd + SeatOff.askWorst) = 0 ∨ worstOk px (s.readU64 (sd + SeatOff.askWorst)) buys = true := by
  unfold askFits at h
  replace h := SvmPeel.bind_loadU64_ok h
  split at h <;> rename_i c
  · exact .inl (by simpa using c)
  · split at h <;> rename_i c2
    · exact .inr c2
    · obtain ⟨e, -⟩ := bpure h; exact absurd e (by decide)

/-- **A worst price never stops the pool's own close**: while the pool closes the seat, the wish's worst price is not asked again. -/
theorem wishFits_forced {sd : Ptr} {px r : UInt64} {buys : Bool} {s t : SvmState} (h : wishFits sd px buys s = .ok r t)
    (hs : s.readU8 (sd + SeatOff.state) = FORCED) : t = s ∧ r = 1 := by
  unfold wishFits at h
  replace h := SvmPeel.bind_loadU8_ok h
  simp only [hs, beq_self_eq_true, if_true] at h
  obtain ⟨e, e2⟩ := bpure h; exact ⟨e2, e⟩

/-- **What the owner asked for never makes the pool's own part smaller.** -/
theorem withOwn_ok {sd tb q : Ptr} {now part have_ r : UInt64} {s t : SvmState} (h : withOwn sd tb q now part have_ s = .ok r t)
    (hf : s.readU8 (sd + SeatOff.state) = FORCED) : part.toNat ≤ r.toNat := by
  unfold withOwn at h
  replace h := SvmPeel.bind_loadU8_ok h
  rw [hf] at h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨long, s1, -, h⟩ := (bind_ok_iff ..).mp h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨own, s2, -, h⟩ := (bind_ok_iff ..).mp h
  replace h := SvmPeel.bind_loadU64_ok h
  simp only [bne_self_eq_false, Bool.false_eq_true, if_false] at h
  split at h
  · obtain ⟨e, -⟩ := bpure h; subst e; exact Nat.le_refl _
  · obtain ⟨most, s3, -, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨w, s4, -, h⟩ := (bind_ok_iff ..).mp h
    split at h <;> rename_i c
    · obtain ⟨e, -⟩ := bpure h; subst e; exact Nat.le_refl _
    · have c := Nat.le_of_not_le fun x => c (UInt64.le_iff_toNat_le.mpr x)
      obtain ⟨k, s5, -, h⟩ := (bind_ok_iff ..).mp h
      split at h
      · obtain ⟨e, -⟩ := bpure h; subst e; exact Nat.le_refl _
      · obtain ⟨e, -⟩ := bpure h; subst e; exact c

/-- **A seat that closes has used no number that a seat opened in this slot or later begins with**: numbers begin at the slot times 65,536. -/
theorem numbersOver_ok {sd : Ptr} {s t : SvmState} (h : numbersOver sd s = .ok () t) :
    ∃ slot s1, OldKernels.getClockSlot s = .ok slot s1 ∧ (s1.readU64 (sd + SeatOff.seq)).toNat < (slot * 65536).toNat := by
  unfold numbersOver at h
  obtain ⟨slot, s1, h0, h⟩ := (bind_ok_iff ..).mp h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨c, -⟩ := SvmPeel.bind_require_ok h
  exact ⟨slot, s1, h0, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true c)⟩

/-! ### 7b. A wish is filled at a price from after it, and nobody takes it back while such a price can come -/

/-- What `pushNow` leaves of the memory below its `out` does not matter to these rules; that the slot of the price is read from the same feed does. -/
theorem laterPush_ok {rl out : Ptr} {feed : AccountView} {asked now : UInt64} {s t : SvmState} (h : laterPush rl feed asked now out s = .ok () t) :
    asked + PUSH_DELAY ≤ t.readU64 (AccountView.dataPtr feed + OracleAdapter.FeedOff.publishSlot) ∧ now ≤ asked + WISH_LIFE := by
  unfold laterPush at h
  obtain ⟨⟨⟩, s1, -, h⟩ := (bind_ok_iff ..).mp h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨c, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨c2, e⟩ := (require_ok_iff ..).mp h
  subst e
  exact ⟨of_decide_eq_true c, of_decide_eq_true c2⟩

/-- **A wish to close is filled only at a price from after it.** On a market of our pushers op 16 takes for an owner's wish that stands alone only a price whose post
    landed at least 130 slots after the wish, and only up to 320 slots after it. (That a post holds nothing that is older than 130 slots is the robots' part: `PUSH_DELAY`.) -/
theorem a_wish_is_filled_only_at_a_later_price {sd rl out : Ptr} {feed : AccountView} {now ts : UInt64} {s t : SvmState}
    (h : askPrice sd rl feed now ts out s = .ok () t) (hp : s.readU8 (rl + FeedRelay.CfgOff.sourceType) = FeedRelay.SRC_PUSH)
    (hs : s.readU8 (sd + SeatOff.state) ≠ FORCED) :
    ∃ asked, (∃ s1, storeTwo ts PUSH_AGE out s = .ok () s1 ∧ asked = s1.readU64 (sd + SeatOff.askSlot)) ∧
      asked + 130 ≤ t.readU64 (AccountView.dataPtr feed + OracleAdapter.FeedOff.publishSlot) ∧ now ≤ asked + 320 := by
  unfold askPrice at h
  replace h := SvmPeel.bind_loadU8_ok h
  rw [hp] at h
  simp only [beq_self_eq_true, if_true] at h
  replace h := SvmPeel.bind_loadU8_ok h
  rw [if_neg (by simpa using hs)] at h
  obtain ⟨⟨⟩, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  replace h := SvmPeel.bind_loadU64_ok h
  exact ⟨_, ⟨s1, h1, rfl⟩, laterPush_ok h⟩

theorem ownSlot_alone {sd : Ptr} {r : UInt64} {s t : SvmState} (h : ownSlot sd s = .ok r t) (hs : s.readU8 (sd + SeatOff.state) ≠ FORCED) :
    r = s.readU64 (sd + SeatOff.askSlot) ∧ t = s := by
  unfold ownSlot at h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU8_ok h
  rw [if_pos (by simpa using hs)] at h
  exact bpure h

theorem ownSlot_same {sd : Ptr} {r : UInt64} {s t : SvmState} (h : ownSlot sd s = .ok r t) : t = s := by
  unfold ownSlot at h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU8_ok h
  split at h
  · exact (bpure h).2
  · replace h := SvmPeel.bind_loadU64_ok h
    exact (bpure h).2

/-- **The owner's part beside a close by the pool waits just as long**: op 16 adds it (`partOnly` says 0) only at a price that landed 130 slots after the owner's own wish,
    and not after its 320 slots. -/
theorem the_owners_part_waits_too {sd d len now : UInt64} {feed : AccountView} {s t : SvmState} (h : partOnly sd d len feed now s = .ok 0 t)
    (hf : s.readU8 (sd + SeatOff.state) = FORCED) :
    ∃ own, ownSlot sd s = .ok own s ∧ ¬ s.readU64 (AccountView.dataPtr feed + OracleAdapter.FeedOff.publishSlot) < own + 130 ∧ ¬ own + 320 < now := by
  have rest : ∀ {s : SvmState}, (do
      let made ← loadU64 (AccountView.dataPtr feed) OracleAdapter.FeedOff.publishSlot
      if made + PUSH_AGE < now then return 1
      let own ← ownSlot sd
      if made < own + PUSH_DELAY then return 1
      if own + WISH_LIFE < now then return 1
      return 0 : SolanaM UInt64) s = .ok 0 t →
      ∃ own, ownSlot sd s = .ok own s ∧ ¬ s.readU64 (AccountView.dataPtr feed + OracleAdapter.FeedOff.publishSlot) < own + 130 ∧ ¬ own + 320 < now := by
    intro s h
    replace h := SvmPeel.bind_loadU64_ok h
    split at h
    · exact absurd (bpure h).1 (by decide)
    obtain ⟨own, s1, h1, g⟩ := (bind_ok_iff ..).mp h
    clear h
    obtain rfl := ownSlot_same h1
    split at g <;> rename_i c1
    · exact absurd (bpure g).1 (by decide)
    split at g <;> rename_i c2
    · exact absurd (bpure g).1 (by decide)
    exact ⟨own, h1, c1, c2⟩
  unfold partOnly at h
  replace h := SvmPeel.bind_loadU8_ok h
  simp only [hf, bne_self_eq_false, Bool.false_eq_true, if_false] at h
  split at h
  · replace h := SvmPeel.bind_loadU8_ok h
    split at h
    · exact absurd (bpure h).1 (by decide)
    · exact rest h
  · exact rest h

/-- What `ownOver` asks for: the wish's time in seconds is over, and its slots are, unless the market is proved to have a Pyth feed. -/
theorem ownOver_ok {sd : Ptr} {now ts pyth : UInt64} {s t : SvmState} (h : ownOver sd now ts pyth s = .ok 1 t) :
    t = s ∧ ¬ ts ≤ (s.readU64 (sd + SeatOff.askTime) &&& 0xFFFFFFFF) + ASK_LIFE ∧
      (pyth = 1 ∨ ∃ own, ownSlot sd s = .ok own s ∧ ¬ now ≤ own + 320) := by
  unfold ownOver at h
  obtain ⟨w, s1, h1, g⟩ := (bind_ok_iff ..).mp h
  clear h
  obtain ⟨rfl, rfl⟩ := wishTime_ok h1
  split at g <;> rename_i c
  · exact absurd (bpure g).1 (by decide)
  split at g <;> rename_i c1
  · exact ⟨(bpure g).2, c, .inl (by simpa using c1)⟩
  obtain ⟨own, s2, h2, f⟩ := (bind_ok_iff ..).mp g
  clear g
  obtain rfl := ownSlot_same h2
  split at f <;> rename_i c2
  · exact absurd (bpure f).1 (by decide)
  · exact ⟨(bpure f).2, c, .inr ⟨own, h2, c2⟩⟩

/-- **Nobody takes a wish back while a price can still fill it.** If op 17 lets the owner's wish go, then no price fills it any more, however it is priced: on a market of
    our pushers its 320 slots are over (op 16 asks `now ≤ askSlot + 320`), on a Pyth market its 20 seconds are (op 16 asks `ts ≤ asked + 20`). -/
theorem nobody_takes_a_wish_back_while_a_price_can_fill_it {sd : Ptr} {now ts pyth : UInt64} {s t : SvmState} (h : mayDrop sd now ts pyth s = .ok () t)
    (hs : s.readU8 (sd + SeatOff.state) ≠ FORCED) :
    ¬ ts ≤ (s.readU64 (sd + SeatOff.askTime) &&& 0xFFFFFFFF) + ASK_LIFE ∧ (pyth = 1 ∨ ¬ now ≤ s.readU64 (sd + SeatOff.askSlot) + 320) := by
  unfold mayDrop at h
  replace h := SvmPeel.bind_loadU8_ok h
  rw [if_neg (by simpa using hs)] at h
  obtain ⟨r, s1, h1, g⟩ := (bind_ok_iff ..).mp h
  obtain ⟨c, -⟩ := (require_ok_iff ..).mp g
  obtain rfl : r = 1 := by simpa using c
  obtain ⟨-, c1, c2⟩ := ownOver_ok h1
  refine ⟨c1, c2.imp id ?_⟩
  rintro ⟨own, h2, c3⟩
  rwa [← (ownSlot_alone h2 hs).1]

/-- Nor with a new trading key: a wish whose 320 slots are not over keeps its size, its worst price and its slot (it may only be held near the mark, `nearOnly`). -/
theorem a_new_key_does_not_take_a_wish_back {sd : Ptr} {now ts : UInt64} {s t : SvmState} (h : keysChanged sd now ts s = .ok () t) (hsd : sd.toNat + 320 ≤ 2 ^ 64)
    (ha : s.readU8 (sd + SeatOff.state) = ASKED) (hl : now ≤ s.readU64 (sd + SeatOff.askSlot) + 320) :
    t.readU8 (sd + SeatOff.state) = ASKED ∧ t.readU64 (sd + SeatOff.askSlot) = s.readU64 (sd + SeatOff.askSlot) ∧
    t.readU64 (sd + SeatOff.askQty) = s.readU64 (sd + SeatOff.askQty) ∧ t.readU64 (sd + SeatOff.askWorst) = s.readU64 (sd + SeatOff.askWorst) := by
  have a6 := at_ sd SeatOff.state (by decide) hsd; have a7 := at_ sd SeatOff.askNear (by decide) hsd
  have a112 := at_ sd SeatOff.askQty (by decide) hsd; have a120 := at_ sd SeatOff.askWorst (by decide) hsd
  have a128 := at_ sd SeatOff.askSlot (by decide) hsd
  simp only [show SeatOff.state.toNat = 6 from rfl, show SeatOff.askNear.toNat = 7 from rfl, show SeatOff.askQty.toNat = 112 from rfl, show SeatOff.askWorst.toNat = 120 from rfl,
    show SeatOff.askSlot.toNat = 128 from rfl] at a6 a7 a112 a120 a128
  have hs : s.readU8 (sd + SeatOff.state) ≠ FORCED := by rw [ha]; decide
  unfold keysChanged at h
  obtain ⟨⟨⟩, s1, h1, g⟩ := (bind_ok_iff ..).mp h
  clear h
  obtain rfl : s1 = s := by
    unfold forceOver at h1
    replace h1 := SvmPeel.bind_loadU8_ok h1
    rw [if_pos (by simpa using hs)] at h1
    exact (bpure h1).2
  obtain ⟨r, s2, h2, f⟩ := (bind_ok_iff ..).mp g
  clear g
  by_cases c : r = 1
  · subst c
    obtain ⟨-, -, c2⟩ := ownOver_ok h2
    rcases c2 with c2 | ⟨own, h3, c3⟩
    · exact absurd c2 (by decide)
    · exact absurd (by rw [(ownSlot_alone h3 hs).1]; exact hl) c3
  · obtain rfl : s2 = s1 := by
      unfold ownOver at h2
      obtain ⟨w, s3, h4, g2⟩ := (bind_ok_iff ..).mp h2
      clear h2
      obtain ⟨-, rfl⟩ := wishTime_ok h4
      split at g2
      · exact (bpure g2).2
      split at g2
      · exact (bpure g2).2
      obtain ⟨own, s4, h5, g3⟩ := (bind_ok_iff ..).mp g2
      clear g2
      obtain rfl := ownSlot_same h5
      split at g3 <;> exact (bpure g3).2
    have c' : (r == 1) = false := by simpa using c
    simp only [c', Bool.false_eq_true, if_false] at f
    replace f := SvmPeel.bind_loadU8_ok f
    simp only [ha, beq_self_eq_true, if_true] at f
    have h := f
    have e := (storeU8_ok_iff ..).mp h
    subst e
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [MemBytes.readU8_writeU8_disj _ _ _ _ (fun e => by have := congrArg UInt64.toNat e; omega), ha]
    · rw [MemBytes.readU64_writeU8_disj _ _ _ _ (by omega) (by omega)]
    · rw [MemBytes.readU64_writeU8_disj _ _ _ _ (by omega) (by omega)]
    · rw [MemBytes.readU64_writeU8_disj _ _ _ _ (by omega) (by omega)]

/-- **No opening on a silent feed.** On a market of our pushers an opening passes `freshFeed` only if the feed has a price that the relay would move the mark on now: the
    pushers agreed on it at most `maxSourceAge` slots and as many seconds ago. -/
theorem no_opening_on_a_silent_feed {rl : Ptr} {source : AccountView} {clk free : UInt64} {s t : SvmState} (h : freshFeed rl source clk free s = .ok () t)
    (hf : free ≠ 1) (hp : s.readU8 (rl + FeedRelay.CfgOff.sourceType) = FeedRelay.SRC_PUSH) :
    s.readU64 (AccountView.dataPtr source + OracleAdapter.FeedOff.price) ≠ 0 ∧ s.readU64 (AccountView.dataPtr source + OracleAdapter.FeedOff.publishSlot) ≤ s.readU64 (clk + 0) ∧
      s.readU64 (clk + 0) - s.readU64 (AccountView.dataPtr source + OracleAdapter.FeedOff.publishSlot) ≤ s.readU64 (rl + FeedRelay.CfgOff.maxSourceAge) ∧
      s.readU64 (clk + 32) ≤ s.readU64 (AccountView.dataPtr source + PushFeed.FeedOff.aggTime) + s.readU64 (rl + FeedRelay.CfgOff.maxSourceAge) := by
  unfold freshFeed at h
  rw [if_neg (by simpa using hf)] at h
  replace h := SvmPeel.bind_loadU8_ok h
  rw [hp] at h
  simp only [bne_self_eq_false, Bool.false_eq_true, if_false] at h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨r, s1, h1, g⟩ := (bind_ok_iff ..).mp h
  obtain ⟨c, -⟩ := (require_ok_iff ..).mp g
  obtain rfl : r = 0 := by simpa using c
  exact FeedRelay.pushState_ok h1

/-- **Closes are never refused for that**: an order that only closes, and a covered exit, pass whatever the feed says. -/
theorem closes_do_not_ask_the_feed {rl : Ptr} {source : AccountView} {clk flags exitQ : UInt64} {s : SvmState} (h : exitQ = 1 ∨ (flags >>> 1) &&& 1 = 1) :
    (do freshFeed rl source clk (← onlyOut flags exitQ)) s = .ok () s := by
  have e : onlyOut flags exitQ s = .ok 1 s := by
    unfold onlyOut
    by_cases c : exitQ = 1
    · rw [if_pos (by simpa using c)]; rfl
    · rw [if_neg (by simpa using c), h.resolve_left c]; rfl
  exact (bind_run e).trans rfl

/-! ### 8. Two seats against each other, and the end of a forced close's price -/

/-- **A close by force is at most a tenth from the mark**, never better for the position than the mark, and no further from it than the seat is worth. -/
theorem forcedNear_ok {sd mData tData : Ptr} {base qty px : UInt64} {buys : Bool} {s t : SvmState} (h : forcedNear sd mData tData base qty buys s = .ok px t)
    (hf : s.readU8 (sd + SeatOff.state) = FORCED)
    (hside : if buys then (s.readU64 (mData + MktOff.markPrice)).toNat ≤ base.toNat else base.toNat ≤ (s.readU64 (mData + MktOff.markPrice)).toNat) :
    ∃ s1 s2 can, payMost mData tData qty true s1 = .ok can s2 ∧
      if buys then (s.readU64 (mData + MktOff.markPrice)).toNat ≤ px.toNat ∧ px.toNat - (s.readU64 (mData + MktOff.markPrice)).toNat ≤ min can.toNat ((s.readU64 (mData + MktOff.markPrice)).toNat / 10)
      else px.toNat ≤ (s.readU64 (mData + MktOff.markPrice)).toNat ∧ (s.readU64 (mData + MktOff.markPrice)).toNat - px.toNat ≤ min can.toNat ((s.readU64 (mData + MktOff.markPrice)).toNat / 10) := by
  unfold forcedNear at h
  replace h := SvmPeel.bind_loadU8_ok h
  rw [hf] at h
  simp only [bne_self_eq_false, Bool.false_eq_true, if_false] at h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨fm, s1, hm, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨can, s2, hc, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨most, s3, hl, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨e, -⟩ := lowerOf_ok hl
  have l := lower_le fm can
  have m := forcedMost_ok hm
  rw [← e] at l
  refine ⟨s1, s2, can, hc, ?_⟩
  have n := (nearer_ok h hside).2
  cases buys
  · simp only [Bool.false_eq_true, if_false] at n ⊢; exact ⟨n.1, by omega⟩
  · simp only [if_true] at n ⊢; exact ⟨n.1, by omega⟩

/-- **The price at which two seats are closed against each other is at most a hundredth from the mark**, whatever the source says; and it is never past
    the source. -/
theorem pairPx_ok {mark lo hi px : UInt64} {s t : SvmState} (h : pairPx mark lo hi s = .ok px t) :
    px.toNat ≤ mark.toNat + mark.toNat * 100 / 10000 ∧ mark.toNat ≤ px.toNat + mark.toNat * 100 / 10000 ∧
    (mark.toNat < px.toNat → px.toNat ≤ lo.toNat) ∧ (px.toNat < mark.toNat → hi.toNat ≤ px.toNat) := by
  have e1 : ORDER_GAP.toNat = 100 := by decide
  have e2 : BPS_DEN.toNat = 10000 := by decide
  unfold pairPx at h
  obtain ⟨most, s1, hm, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨-, em, -⟩ := (Math.mulDiv64_ok_iff ..).mp hm
  rw [e1, e2] at em
  split at h
  · rename_i c
    have c := UInt64.lt_iff_toNat_lt.mp c
    have n := (nearer_ok h (by simp only [if_true]; omega)).2
    simp only [if_true] at n; omega
  · rename_i c
    split at h
    · rename_i c2
      have c2 := UInt64.lt_iff_toNat_lt.mp c2
      have n := (nearer_ok h (by simp only [Bool.false_eq_true, if_false]; omega)).2
      simp only [Bool.false_eq_true, if_false] at n; omega
    · obtain ⟨e, -⟩ := bpure h; subst e; omega

private theorem overOr0_ok {a b r : UInt64} {s t : SvmState} (h : overOr0 a b s = .ok r t) : t = s ∧ r.toNat = a.toNat - b.toNat := by
  unfold overOr0 at h
  split at h
  · rename_i c
    have c := UInt64.le_iff_toNat_le.mp c
    obtain ⟨e, es⟩ := bpure h; subst e; subst es
    refine ⟨rfl, ?_⟩; simp; omega
  · rename_i c
    have c : b.toNat ≤ a.toNat := Nat.le_of_lt (Nat.lt_of_not_le fun x => c (UInt64.le_iff_toNat_le.mpr x))
    obtain ⟨e, es⟩ := bpure h; subst e; subst es
    exact ⟨rfl, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr c)⟩

/-- **When the mark counts as having followed the source**: both ends of the source's price are at most a hundredth from it. Op 22 closes a seat that has Core's
    margin at the mark only then (`isUnder`), and op 23 goes down to half of the pool's money only then. -/
theorem markBehind_ok {mark lo hi r : UInt64} {s t : SvmState} (h : markBehind mark lo hi s = .ok r t) : r = 1 ∨ r = 0 ∧
    hi.toNat ≤ mark.toNat + mark.toNat * 100 / 10000 ∧ mark.toNat ≤ lo.toNat + mark.toNat * 100 / 10000 := by
  have e1 : ORDER_GAP.toNat = 100 := by decide
  have e2 : BPS_DEN.toNat = 10000 := by decide
  unfold markBehind at h
  obtain ⟨most, s1, hm, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨-, em, -⟩ := (Math.mulDiv64_ok_iff ..).mp hm
  rw [e1, e2] at em
  obtain ⟨a, s2, ha, h⟩ := (bind_ok_iff ..).mp h
  have ha := (overOr0_ok ha).2
  split at h
  · exact .inl (bpure h).1
  · rename_i c1
    have c1 : ¬ most.toNat < a.toNat := fun x => c1 (UInt64.lt_iff_toNat_lt.mpr x)
    obtain ⟨b, s3, hb, h⟩ := (bind_ok_iff ..).mp h
    have hb := (overOr0_ok hb).2
    split at h
    · exact .inl (bpure h).1
    · rename_i c2
      have c2 : ¬ most.toNat < b.toNat := fun x => c2 (UInt64.lt_iff_toNat_lt.mpr x)
      exact .inr ⟨(bpure h).1, by omega⟩

/-- **A side is cut to half of the pool's money only at a mark that has followed the source**: both ends of the source's price are at most a hundredth from it.
    Otherwise it may be worth all of it (the divisor is 1), so a jump that the mark does not show yet is not handed from the seat that wins to the one that loses. -/
theorem pairShare_ok {mark lo hi r : UInt64} {s t : SvmState} (h : pairShare mark lo hi s = .ok r t) : r = 1 ∨ r = POOL_SHARE ∧
    hi.toNat ≤ mark.toNat + mark.toNat * 100 / 10000 ∧ mark.toNat ≤ lo.toNat + mark.toNat * 100 / 10000 := by
  unfold pairShare at h
  obtain ⟨b, s1, hb, h⟩ := (bind_ok_iff ..).mp h
  have hb := markBehind_ok hb
  split at h
  · exact .inl (bpure h).1
  · rename_i c
    rcases hb with e | e
    · subst e; exact absurd rfl c
    · exact .inr ⟨(bpure h).1, e.2⟩

/-- **For a seat that has nearly nothing left it is nearer to the mark**, never past the price before, and no further from the mark than that seat's
    money goes. -/
theorem pairNear_ok {mData tb mark base qty px : UInt64} {s t : SvmState} (h : pairNear mData tb mark base qty s = .ok px t) (hne : base ≠ mark) :
    ∃ s1 s2 p can, payMost mData p qty false s1 = .ok can s2 ∧
      if mark < base then mark.toNat ≤ px.toNat ∧ px.toNat ≤ base.toNat ∧ px.toNat - mark.toNat ≤ can.toNat
      else px.toNat ≤ mark.toNat ∧ base.toNat ≤ px.toNat ∧ mark.toNat - px.toNat ≤ can.toNat := by
  unfold pairNear at h
  by_cases c : base < mark
  · rw [if_pos c] at h
    replace h := SvmPeel.bind_loadU64_ok h
    obtain ⟨can, s2, hc, h⟩ := (bind_ok_iff ..).mp h
    have lt := UInt64.lt_iff_toNat_lt.mp c
    have n := (nearer_ok h (by simpa using Nat.le_of_lt lt)).2
    refine ⟨_, s2, _, can, hc, ?_⟩
    rw [if_neg fun x => Nat.lt_asymm lt (UInt64.lt_iff_toNat_lt.mp x)]; simpa using n
  · rw [if_neg c] at h
    replace h := SvmPeel.bind_loadU64_ok h
    obtain ⟨can, s2, hc, h⟩ := (bind_ok_iff ..).mp h
    have le : mark.toNat ≤ base.toNat := Nat.le_of_not_lt fun x => c (UInt64.lt_iff_toNat_lt.mpr x)
    have lt : mark < base := UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_le_of_ne le fun x => hne (UInt64.toNat_inj.mp x.symm))
    have n := (nearer_ok h (by simpa using le)).2
    refine ⟨_, s2, _, can, hc, ?_⟩
    rw [if_pos lt]; simpa using n

/-- **Such a close takes no more than either seat holds, and no more than what the side is above its limit**: the last step of `pairQty`. So neither seat's
    position turns round, and no side gets under half of the pool's money by it. -/
theorem pair_part {over a b r : UInt64} {s t : SvmState} (h : (do lowerOf over (← lowerOf a b) : SolanaM UInt64) s = .ok r t) :
    r.toNat ≤ over.toNat ∧ r.toNat ≤ a.toNat ∧ r.toNat ≤ b.toNat := by
  obtain ⟨x, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
  obtain ⟨e1, -⟩ := lowerOf_ok h1; obtain ⟨e2, -⟩ := lowerOf_ok h2; subst e1; subst e2
  have p := lower_le over (lower a b); have q := lower_le a b
  omega

/-! ### What the pool held at the last look -/

/-- **The word that the book keeps says exactly what the pool held**: its contracts and its side, for any number that a side of a market can have, and it is never 0. -/
theorem heldWord_ok (m : UInt64) (long : Bool) (h : m.toNat < 2 ^ 62) : heldMag (heldWord m long) = m ∧ heldLong (heldWord m long) = long ∧ heldWord m long ≠ 0 := by
  have b : ∀ i, 62 ≤ i → m.toNat.testBit i = false := fun i hi => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi))
  have e : ∀ x y : UInt64, (∀ i, i < 64 → x.toNat.testBit i = y.toNat.testBit i) → x = y := fun x y q => by
    apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 64
    · exact q i hi
    · have k : ∀ z : UInt64, z.toNat.testBit i = false := fun z => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le z.toNat_lt (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hi)))
      rw [k, k]
  have c62 : (0x4000000000000000 : UInt64).toNat = 2 ^ 62 := rfl
  have c63 : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := rfl
  have cm : (0x3FFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 62 - 1 := rfl
  have w : ∀ i, (heldWord m long).toNat.testBit i = (m.toNat.testBit i || decide (62 = i) || (long && decide (63 = i))) := fun i => by
    unfold heldWord HELD_SEEN HELD_LONG
    cases long <;> simp only [Bool.false_eq_true, ite_false, ite_true, UInt64.toNat_or, Nat.testBit_or, c62, c63, Nat.testBit_two_pow, UInt64.toNat_zero, Nat.zero_testBit, Bool.false_and, Bool.true_and]
  refine ⟨e _ _ fun i _ => ?_, ?_, fun z => ?_⟩
  · unfold heldMag
    rw [UInt64.toNat_and, Nat.testBit_and, w, cm, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 62
    · simp [hi, show ¬ 62 = i by omega, show ¬ 63 = i by omega]
    · simp [hi, b i (by omega)]
  · have q : heldWord m long >>> 63 = if long then 1 else 0 := e _ _ fun i _ => by
      rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 from rfl, Nat.testBit_shiftRight, w, b (63 + i) (by omega)]
      by_cases hi : i = 0
      · subst hi; cases long <;> decide
      · have o : (if long then 1 else 0 : UInt64).toNat.testBit i = false := Nat.testBit_lt_two_pow (by cases long; exact Nat.two_pow_pos i; exact Nat.one_lt_two_pow hi)
        rw [o, decide_eq_false (show ¬ 62 = 63 + i by omega), decide_eq_false (show ¬ 63 = 63 + i by omega)]; cases long <;> rfl
    unfold heldLong; rw [q]; cases long <;> decide
  · have k := w 62; rw [z] at k; simp at k

/-- `wasCut`: the pool holds less than the book has written down, no more and no less than that. -/
theorem wasCut_ok {c m lp mid r : UInt64} {s t : SvmState} (h : wasCut c m lp mid s = .ok r t) :
    ∃ w s1, heldNow m lp mid s = .ok w s1 ∧ (r = 1 ↔ heldMag w < heldMag (s1.readU64 (c + RiskController.CfgOff.bookHeld))) ∧ (r = 1 ∨ r = 0) := by
  unfold wasCut at h
  obtain ⟨w, s1, hw, h⟩ := (bind_ok_iff ..).mp h
  replace h := SvmPeel.bind_loadU64_ok h
  refine ⟨w, s1, hw, ?_⟩
  split at h <;> rename_i c1
  · have e := (bpure h).1; subst e; exact ⟨by simp [c1], .inl rfl⟩
  · have e := (bpure h).1; subst e; exact ⟨by simp [c1], .inr rfl⟩

/-- **After a cut that the book has not seen the mark waits, whichever way it would go** (`up` is free), whatever the pool has lost and whatever is left of it. So the next look reckons
    the loss at the mark of the cut. -/
theorem cut_waits {c m lp now up mid : UInt64} {s s1 s2 s3 : SvmState} (hb : hasBook c m s = .ok 1 s1) (hm : loadU64 m MktOff.marketId s1 = .ok mid s2)
    (hc : wasCut c m lp mid s2 = .ok 1 s3) : markWaits c m lp now up s = .ok 1 s3 := by
  unfold markWaits
  refine (bind_ok_iff ..).mpr ⟨1, s1, hb, ?_⟩
  rw [if_neg (by decide)]
  refine (bind_ok_iff ..).mpr ⟨mid, s2, hm, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨1, s3, hc, ?_⟩
  rw [if_pos (by decide)]; rfl

/-- **Less than one contract does not stop the mark**: the wait asks `poolHas`, which is what the closes can take. -/
theorem nothing_to_close_nothing_waits {c m lp now up mid : UInt64} {s s1 s2 s3 s4 : SvmState} (hb : hasBook c m s = .ok 1 s1) (hm : loadU64 m MktOff.marketId s1 = .ok mid s2)
    (hc : wasCut c m lp mid s2 = .ok 0 s3) (hp : poolHas m lp mid s3 = .ok 0 s4) : markWaits c m lp now up s = .ok 0 s4 := by
  unfold markWaits
  refine (bind_ok_iff ..).mpr ⟨1, s1, hb, ?_⟩
  rw [if_neg (by decide)]
  refine (bind_ok_iff ..).mpr ⟨mid, s2, hm, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨0, s3, hc, ?_⟩
  rw [if_neg (by decide)]
  refine (bind_ok_iff ..).mpr ⟨0, s4, hp, ?_⟩
  rw [if_pos (by decide)]; rfl

/-- What a pool can lose when one side of `have` (worth at most half of its money `eq`) leaves and the price runs on until the pool is told to stop
    (its loss is a fifth of what is left): no more than a sixth of its money, whoever holds what. `e2e/rw/orders-attack.ts` measures what the time
    until the close adds. -/
theorem stop_is_a_sixth (eq loss : Nat) (h : loss * 5 ≤ eq - loss) : loss * 6 ≤ eq := by omega

end Companions.PoolOrders.Verify
