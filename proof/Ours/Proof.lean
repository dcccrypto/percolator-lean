import Ours.Machine
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Ours
open Awaitproof

theorem every_some {α : Type} (p : α → Bool) : ∀ l : List α, Js.every (fun a => some (p a)) l = some (l.all p)
  | [] => rfl
  | a :: r => by simp only [Js.every, every_some p r, List.all_cons]; cases p a <;> simp
theorem filter_some {α : Type} (p : α → Bool) : ∀ l : List α, Js.filter (fun a => some (p a)) l = some (l.filter p)
  | [] => rfl
  | a :: r => by simp only [Js.filter, filter_some p r, List.filter_cons]; cases p a <;> simp
theorem find_some {α : Type} (p : α → Bool) : ∀ l : List α, Js.find (fun a => some (p a)) l = some (l.find? p)
  | [] => rfl
  | a :: r => by simp only [Js.find, find_some p r, List.find?_cons]; cases p a <;> simp

/-! What each translated rule says. None of them throws. -/

theorem same_iff (x y : Signed) : Number.same x y = true ↔ x.o = y.o := by
  obtain ⟨⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩⟩ := x; obtain ⟨⟨⟨a'⟩, ⟨b'⟩, ⟨c'⟩⟩⟩ := y
  simp [Number.same, and_assoc]
  omega

def liveB (h : Held) (slot now : Int) : Bool :=
  !(h.out.all fun g => decide (¬ (now - (g.at.toNat : Int) < Number.LIVE_MS ∨ ((h.s.o.lastSlot.toNat : Int) ≥ slot ∧ (g.seen.toNat : Int) + Number.FRESH_SLOTS ≥ slot))))
theorem live_eq (h : Held) (slot now : Int) : Number.live h slot now = some (liveB h slot now) := by
  unfold Number.live liveB; rw [every_some]
  cases (h.out.all fun g => decide (¬ (now - (g.at.toNat : Int) < Number.LIVE_MS ∨ ((h.s.o.lastSlot.toNat : Int) ≥ slot ∧ (g.seen.toNat : Int) + Number.FRESH_SLOTS ≥ slot)))) <;> rfl
/-- not live: nothing that was signed for it can land in this slot or later -/
theorem not_live {h : Held} {slot now : Int} (l : liveB h slot now = false) : ∀ g ∈ h.out, (h.s.o.lastSlot.toNat : Int) < slot ∨ (g.seen.toNat : Int) + 10 < slot := by
  intro g hg
  simp only [liveB, Bool.not_eq_false'] at l
  have := of_decide_eq_true (List.all_eq_true.mp l g hg)
  simp only [Number.FRESH_SLOTS] at this
  omega

def aliveB (e : Entry) (slot now : Int) : Bool := decide (e.dead.toNat = 0) || liveB e.held slot now
theorem alive_eq (e : Entry) (slot now : Int) : Number.alive e slot now = some (aliveB e slot now) := by
  unfold Number.alive aliveB; rw [live_eq]
  by_cases d : e.dead.toNat = 0 <;> simp [d]

def sharesB (s x : Signed) : Bool := decide (¬ (x.o.lastSlot.toNat < s.o.madeSlot.toNat) ∧ ¬ (s.o.lastSlot.toNat < x.o.madeSlot.toNat))
theorem shares_eq (s x : Signed) : Number.shares s x = sharesB s x := by
  simp [Number.shares, sharesB, Number.after]

def blocksB (e : Entry) (s : Signed) (slot now : Int) : Bool :=
  (aliveB e slot now && sharesB s e.held.s) || !(e.before.all fun b => decide (¬ (liveB b slot now = true ∧ sharesB s b.s = true)))
theorem blocks_eq (e : Entry) (s : Signed) (slot now : Int) : Number.blocks e s slot now = some (blocksB e s slot now) := by
  unfold Number.blocks blocksB
  simp only [alive_eq, live_eq, shares_eq, Option.bind_eq_bind, Option.bind_some, every_some]
  cases aliveB e slot now <;> cases sharesB s e.held.s <;>
    cases (e.before.all fun b => decide (¬ (liveB b slot now = true ∧ sharesB s b.s = true))) <;> rfl

def standsB (e : Entry) (s : Signed) (slot now : Int) : Bool :=
  blocksB e s slot now || (decide (s.o.lastSlot.toNat < e.held.s.o.madeSlot.toNat) && aliveB e slot now)
theorem stands_eq (e : Entry) (s : Signed) (slot now : Int) : Number.stands e s slot now = some (standsB e s slot now) := by
  unfold Number.stands standsB
  simp only [alive_eq, blocks_eq, Option.bind_eq_bind, Option.bind_some, Number.after]
  by_cases a : s.o.lastSlot.toNat < e.held.s.o.madeSlot.toNat <;> cases aliveB e slot now <;> cases blocksB e s slot now <;> simp [a] <;> omega
/-- nothing stands in its way: what can still land here ends before the new one begins -/
theorem free {e : Entry} {s : Signed} {slot now : Int} (h : standsB e s slot now = false) :
    (liveB e.held slot now = true → e.held.s.o.lastSlot.toNat < s.o.madeSlot.toNat) ∧
    ∀ b ∈ e.before, liveB b slot now = true → b.s.o.lastSlot.toNat < s.o.madeSlot.toNat ∨ s.o.lastSlot.toNat < b.s.o.madeSlot.toNat := by
  simp only [standsB, blocksB, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun l => ?_, fun b hb l => ?_⟩
  · have al : aliveB e slot now = true := by simp [aliveB, l]
    simp [al, sharesB] at h1 h3; omega
  · have := List.all_eq_true.mp h2 b hb
    simp [l, sharesB] at this; omega

theorem next_eq (e : Entry) (slot now : Int) : Number.next e slot now = some (if liveB e.held slot now = true then [e.held] else e.before) := by
  unfold Number.next; rw [live_eq]; rfl

theorem form_ok {start slot ahead : Int} {s : Signed} (h : Number.form start s slot ahead = true) :
    (s.o.madeSlot.toNat : Int) < s.o.lastSlot.toNat ∧ start < s.o.madeSlot.toNat ∧ (s.o.madeSlot.toNat : Int) ≤ slot + ahead ∧ slot + 2 ≤ s.o.lastSlot.toNat := by
  unfold Number.form Number.LEFT at h
  repeat' split at h
  all_goals first | omega | cases h

theorem known_eq (v : List Buried) (s : Signed) : Number.known v s = some (v.any fun b => Number.same b.s s) := by
  unfold Number.known; rw [every_some]
  have : (v.all fun b => decide (¬ Number.same b.s s = true)) = !(v.any fun b => Number.same b.s s) := by
    induction v with
    | nil => rfl
    | cons a r ih => simp only [List.all_cons, List.any_cons, ih]; cases Number.same a.s s <;> simp
  rw [this]; cases (v.any fun b => Number.same b.s s) <;> rfl
theorem known_iff (v : List Buried) (s : Signed) : val (Number.known v s) = true ↔ ∃ b ∈ v, b.s.o = s.o := by
  rw [known_eq]; simp [val, List.any_eq_true, same_iff]

theorem neverBuried_eq (v : List Buried) (s : Signed) : Number.neverBuried v s = some (match v.find? fun b => Number.same b.s s with | none => false | some b => decide (b.gave.toNat = 0)) := by
  unfold Number.neverBuried; rw [find_some]
  cases (v.find? fun b => Number.same b.s s) <;> simp
theorem neverBuried_ok {v : List Buried} {s : Signed} (h : val (Number.neverBuried v s) = true) : ∃ b ∈ v, b.s.o = s.o ∧ b.gave.toNat = 0 := by
  rw [neverBuried_eq] at h
  cases f : (v.find? fun b => Number.same b.s s) with
  | none => simp [f, val] at h
  | some b => simp [f, val] at h; exact ⟨b, List.mem_of_find?_eq_some f, (same_iff _ _).mp (by simpa using List.find?_some f), h⟩

theorem bury_ok {v v' : List Buried} {s : Signed} {gave : N} {now : Int} {room : Bool} (h : bury v s gave now room = some v') :
    (∃ b ∈ v', b.s.o = s.o) ∧ (∀ b ∈ v, ∃ b' ∈ v', b'.s = b.s) ∧ (∀ b' ∈ v', b'.s = s ∨ ∃ b ∈ v, b.s = b'.s) ∧ (∀ b' ∈ v', b'.s.o ≠ s.o → b' ∈ v) ∧
    ∀ b' ∈ v', b'.s.o = s.o → gave.toNat ≠ 0 ∨ (∃ b ∈ v, b.s.o = s.o ∧ b.gave.toNat ≠ 0) → (∀ b ∈ v, b.s.o = s.o → b.gave.toNat ≠ 0) ∨ gave.toNat ≠ 0 → b'.gave.toNat ≠ 0 := by
  unfold bury at h
  split at h
  · rename_i k; obtain ⟨b0, hb0, e0⟩ := (known_iff v s).mp k
    cases h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨_, List.mem_map.mpr ⟨b0, hb0, rfl⟩, ?_⟩; split <;> exact e0
    · intro b hb; refine ⟨_, List.mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩; split <;> rfl
    · intro b' hb'; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'; right; refine ⟨b, hb, ?_⟩; split <;> rfl
    · intro b' hb' ne; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
      by_cases q : Number.same b.s s = true
      · simp only [q, if_true] at ne; exact absurd ((same_iff _ _).mp q) ne
      · simpa [q] using hb
    · intro b' hb' e _ all; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
      by_cases q : Number.same b.s s = true
      · have q' := (same_iff _ _).mp q
        simp only [q, if_true, n, Number.keptGave]
        rcases all with all | all
        · have := all b hb q'; split <;> omega
        · split <;> omega
      · simp only [q] at e; exact absurd ((same_iff _ _).mpr e) q
  · rename_i k
    have none_ : ∀ b ∈ v, b.s.o ≠ s.o := fun b hb e => k ((known_iff v s).mpr ⟨b, hb, e⟩)
    split at h
    · cases h
      refine ⟨⟨⟨s, gave, n now⟩, by simp, rfl⟩, fun b hb => ⟨b, by simp [hb], rfl⟩, ?_, ?_, ?_⟩
      · intro b' hb'; rcases List.mem_append.mp hb' with q | q
        · exact .inr ⟨b', q, rfl⟩
        · simp at q; subst q; exact .inl rfl
      · intro b' hb' ne; rcases List.mem_append.mp hb' with q | q
        · exact q
        · simp at q; subst q; exact absurd rfl ne
      · intro b' hb' e some_ _; rcases List.mem_append.mp hb' with q | q
        · exact absurd e (none_ b' q)
        · simp at q; subst q; rcases some_ with g | ⟨b, hb, e', _⟩
          · exact g
          · exact absurd e' (none_ b hb)
    · cases h

/-! ## What always holds -/

/-- from now on it can not land any more, whatever anybody does -/
def Settled (st : St) (x : Sent) : Prop := (x.o.lastSlot.toNat : Int) < st.chain ∨ (x.seen.toNat : Int) + 10 < st.chain
def Old (st : St) (x : Sent) : Prop := (x.o.madeSlot.toNat : Int) ≤ st.start ∧ (x.seen.toNat : Int) + 10 ≤ st.start
def InOut (x : Sent) (h : Held) : Prop := h.s.o = x.o ∧ ∃ g ∈ h.out, g.tx = x.tx ∧ g.seen = x.seen
/-- the number is held for it: it is out under the order that is open, or under the one before, which ends before this one begins -/
def Kept (e : Entry) (x : Sent) : Prop := InOut x e.held ∨ ∃ b ∈ e.before, InOut x b ∧ b.s.o.lastSlot.toNat < e.held.s.o.madeSlot.toNat
def IsOpen (st : St) (o : Order) : Prop := ∃ e, st.opened = some e ∧ e.held.s.o = o

structure Inv (st : St) : Prop where
  slot : st.slot ≤ st.chain
  opened : ∀ e, st.opened = some e → st.start < e.held.s.o.madeSlot.toNat ∧ (e.held.s.o.madeSlot.toNat : Int) ≤ st.slot + 1 ∧ e.held.s.o.madeSlot.toNat < e.held.s.o.lastSlot.toNat
  buried : ∀ b ∈ st.buried, st.start < b.s.o.madeSlot.toNat
  sent : ∀ x ∈ st.sent, x.o.madeSlot.toNat < x.o.lastSlot.toNat ∧ x.o.madeSlot.toNat ≤ x.seen.toNat
  here : ∀ x ∈ st.sent, Settled st x ∨ Old st x ∨ ∃ e, st.opened = some e ∧ Kept e x
  gave : ∀ x ∈ st.sent, Settled st x ∨ Old st x ∨ (∃ e, st.opened = some e ∧ e.held.s.o = x.o ∧ e.gave.toNat ≠ 0) ∨
    (¬ IsOpen st x.o ∧ (∃ b ∈ st.buried, b.s.o = x.o) ∧ ∀ b ∈ st.buried, b.s.o = x.o → b.gave.toNat ≠ 0)
  apart : ∀ x ∈ st.sent, ∀ y ∈ st.sent, x.o ≠ y.o → ∀ c, st.chain ≤ c → ¬ (Lands x c ∧ Lands y c)
  told : ∀ o ∈ st.told, (o.madeSlot.toNat : Int) ≤ st.start ∨ (o.lastSlot.toNat : Int) < st.slot ∨ (∃ e, st.opened = some e ∧ e.held.s.o = o ∧ e.dead.toNat ≠ 0) ∨
    (¬ IsOpen st o ∧ ∃ b ∈ st.buried, b.s.o = o)
  never : ∀ o ∈ st.told, ∀ x ∈ st.sent, x.o = o → Settled st x

theorem inv_start (chain slot now : Int) (more : Nat) (h : slot ≤ chain) : Inv ⟨chain, slot, now, Number.since slot + more, none, [], [], []⟩ := by
  constructor <;> simp [h]

theorem inv_chain {st : St} (i : Inv st) (k : Nat) : Inv { st with chain := st.chain + k } := by
  have s : ∀ x, Settled st x → Settled { st with chain := st.chain + k } x := by intro x h; simp only [Settled] at *; omega
  refine ⟨?_, i.opened, i.buried, i.sent, ?_, ?_, ?_, i.told, ?_⟩
  · have := i.slot; simp only; omega
  · intro x hx; exact (i.here x hx).imp (s x) id
  · intro x hx; exact (i.gave x hx).imp (s x) id
  · intro x hx y hy ne c hc; exact i.apart x hx y hy ne c (by simp only at hc; omega)
  · intro o ho x hx e; exact s x (i.never o ho x hx e)

theorem inv_hear {st : St} (i : Inv st) (v : Int) (h : st.slot ≤ v ∧ v ≤ st.chain) : Inv { st with slot := v } := by
  refine ⟨h.2, ?_, i.buried, i.sent, i.here, i.gave, i.apart, ?_, i.never⟩
  · intro e he; have := i.opened e he; simp only; omega
  · intro o ho; rcases i.told o ho with q | q | q
    · exact .inl q
    · right; left; simp only; omega
    · exact .inr (.inr q)

theorem inv_clock {st : St} (i : Inv st) (v : Int) : Inv { st with now := v } :=
  ⟨i.slot, i.opened, i.buried, i.sent, i.here, i.gave, i.apart, i.told, i.never⟩

/-- the open order is refused, and nothing else changes -/
theorem inv_dead {st : St} (i : Inv st) {e : Entry} (he : st.opened = some e) : Inv { st with opened := some { e with dead := n 1 } } := by
  refine ⟨i.slot, ?_, i.buried, i.sent, ?_, ?_, i.apart, ?_, i.never⟩
  · intro e' h; cases h; exact i.opened e he
  · intro x hx; rcases i.here x hx with q | q | ⟨e0, h0, k⟩
    · exact .inl q
    · exact .inr (.inl q)
    · rw [he] at h0; cases h0; exact .inr (.inr ⟨_, rfl, k⟩)
  · intro x hx; rcases i.gave x hx with q | q | ⟨e0, h0, k⟩ | ⟨a, b⟩
    · exact .inl q
    · exact .inr (.inl q)
    · rw [he] at h0; cases h0; exact .inr (.inr (.inl ⟨_, rfl, k⟩))
    · refine .inr (.inr (.inr ⟨?_, b⟩)); rintro ⟨e1, h1, q⟩; cases h1; exact a ⟨e, he, q⟩
  · intro o ho; rcases i.told o ho with q | q | ⟨e0, h0, k, _⟩ | ⟨a, b⟩
    · exact .inl q
    · exact .inr (.inl q)
    · rw [he] at h0; cases h0; exact .inr (.inr (.inl ⟨_, rfl, k, by simp [n]⟩))
    · refine .inr (.inr (.inr ⟨?_, b⟩)); rintro ⟨e1, h1, q⟩; cases h1; exact a ⟨e, he, q⟩

theorem inv_refuse {st : St} (i : Inv st) (s : Signed) : Inv (refuse st s) := by
  unfold refuse; split
  · rename_i e he; split
    · exact inv_dead i he
    · exact i
  · exact i

/-- an order that passes the door was not signed here, or what was signed can not land -/
theorem unsigned {st : St} (i : Inv st) {s : Signed} (made : st.start < s.o.madeSlot.toNat) (nk : ¬ ∃ b ∈ st.buried, b.s.o = s.o) (no : ¬ IsOpen st s.o) :
    ∀ x ∈ st.sent, x.o = s.o → Settled st x := by
  intro x hx e; rcases i.gave x hx with q | q | ⟨e0, h0, k, _⟩ | ⟨_, b, _⟩
  · exact q
  · have := q.1; rw [e] at this; omega
  · exact absurd ⟨e0, h0, k.trans e⟩ no
  · rw [e] at b; exact absurd b nk

theorem inv_take {st : St} (i : Inv st) (s : Signed) (room : Bool) : Inv (take st s room) := by
  unfold take; split
  · exact i
  rename_i door
  have f : Number.form st.start s st.slot Number.AHEAD = true := by
    cases q : Number.formTake st.start s st.slot with
    | true => exact q
    | false => exact absurd (.inl q) door
  have ⟨f1, f2, f3, f4⟩ := form_ok f
  simp only [Number.AHEAD] at f3
  have nk : ¬ ∃ b ∈ st.buried, b.s.o = s.o := fun q => door (.inr ((known_iff _ _).mpr q))
  have sl := i.slot
  split
  · rename_i ho
    have no : ¬ IsOpen st s.o := by rintro ⟨e, h, _⟩; rw [ho] at h; cases h
    have un := unsigned i f2 nk no
    refine ⟨i.slot, ?_, i.buried, i.sent, ?_, ?_, i.apart, ?_, i.never⟩
    · intro e h; cases h; simp only [fresh]; omega
    · intro x hx; rcases i.here x hx with q | q | ⟨e0, h0, _⟩
      · exact .inl q
      · exact .inr (.inl q)
      · rw [ho] at h0; cases h0
    · intro x hx; rcases i.gave x hx with q | q | ⟨e0, h0, _⟩ | ⟨a, b, c⟩
      · exact .inl q
      · exact .inr (.inl q)
      · rw [ho] at h0; cases h0
      · refine .inr (.inr (.inr ⟨?_, b, c⟩)); rintro ⟨e1, h1, q⟩; cases h1; exact nk (by rw [show s.o = x.o from q]; exact b)
    · intro o hm; rcases i.told o hm with q | q | ⟨e0, h0, _⟩ | ⟨a, b⟩
      · exact .inl q
      · exact .inr (.inl q)
      · rw [ho] at h0; cases h0
      · refine .inr (.inr (.inr ⟨?_, b⟩)); rintro ⟨e1, h1, q⟩; cases h1; exact nk (by rw [show s.o = o from q]; exact b)
  · rename_i e he; split
    · exact i
    rename_i pass
    have ne : e.held.s.o ≠ s.o := fun q => pass (.inl ((same_iff _ _).mpr q))
    have fr : standsB e s st.slot st.now = false := by
      cases q : standsB e s st.slot st.now with
      | false => rfl
      | true => exact absurd (.inr (by rw [stands_eq, q]; rfl)) pass
    have ⟨fr1, fr2⟩ := free fr
    split
    · exact inv_dead i he
    rename_i v hv
    have ⟨b1, b2, b3, b4, b5⟩ := bury_ok hv
    have ⟨o1, o2, o3⟩ := i.opened e he
    have no : ¬ IsOpen st s.o := by rintro ⟨e0, h, q⟩; rw [he] at h; cases h; exact ne q
    have open_ : ∀ o, (∃ e1, some (fresh s st.now ((Number.next e st.slot st.now).getD [])) = some e1 ∧ e1.held.s.o = o) → s.o = o := by
      rintro o ⟨e1, h1, q⟩; cases h1; exact q
    refine ⟨i.slot, ?_, ?_, i.sent, ?_, ?_, i.apart, ?_, i.never⟩
    · intro e' h; cases h; simp only [fresh]; omega
    · intro b' hb'; rcases b3 b' hb' with q | ⟨b, hb, q⟩
      · rw [q]; exact o1
      · rw [← q]; exact i.buried b hb
    · intro x hx; have ⟨x1, _⟩ := i.sent x hx
      rcases i.here x hx with q | q | ⟨e0, h0, k⟩
      · exact .inl q
      · exact .inr (.inl q)
      rw [he] at h0; cases h0
      by_cases l : liveB e.held st.slot st.now = true
      · rcases k with k | ⟨b, hb, ⟨k1, _⟩, k2⟩
        · refine .inr (.inr ⟨_, rfl, .inr ⟨e.held, ?_, k, fr1 l⟩⟩); simp [fresh, next_eq, l]
        · left; left; have := fr1 l; rw [← k1]; show (b.s.o.lastSlot.toNat : Int) < st.chain; omega
      · have l' : liveB e.held st.slot st.now = false := by simpa using l
        rcases k with ⟨k1, g, hg, _, k3⟩ | ⟨b, hb, k, k2⟩
        · left; have := not_live l' g hg; rw [k1, k3] at this; simp only [Settled]; omega
        · by_cases lb : liveB b st.slot st.now = true
          · have k0 := k.1
            refine .inr (.inr ⟨_, rfl, .inr ⟨b, ?_, k, ?_⟩⟩)
            · simp [fresh, next_eq, l, hb]
            · rcases fr2 b hb lb with q | q
              · exact q
              · rw [← k0] at x1; omega
          · have lb' : liveB b st.slot st.now = false := by simpa using lb
            obtain ⟨k1, g, hg, _, k3⟩ := k
            left; have := not_live lb' g hg; rw [k1, k3] at this; simp only [Settled]; omega
    · intro x hx
      by_cases xs : x.o = s.o
      · exact .inl (unsigned i f2 nk no x hx xs)
      have closed : ¬ IsOpen { st with opened := some (fresh s st.now ((Number.next e st.slot st.now).getD [])), buried := v } x.o := fun q => xs (open_ _ q).symm
      rcases i.gave x hx with q | q | ⟨e0, h0, k1, k2⟩ | ⟨a, ⟨b, hb, b0⟩, c⟩
      · exact .inl q
      · exact .inr (.inl q)
      · rw [he] at h0; cases h0
        refine .inr (.inr (.inr ⟨closed, ?_, ?_⟩))
        · obtain ⟨b, hb, q⟩ := b1; exact ⟨b, hb, q.trans k1⟩
        · intro b hb q; exact b5 b hb (q.trans k1.symm) (.inl k2) (.inr k2)
      · refine .inr (.inr (.inr ⟨closed, ?_, ?_⟩))
        · obtain ⟨b', hb', q⟩ := b2 b hb; exact ⟨b', hb', by rw [q]; exact b0⟩
        · intro b' hb' q
          have : b'.s.o ≠ e.held.s.o := fun r => a ⟨e, he, r.symm.trans q⟩
          exact c b' (b4 b' hb' this) q
    · intro o hm
      by_cases os : o = s.o
      · rcases i.told o hm with q | q | ⟨e0, h0, k, _⟩ | ⟨_, b⟩
        · exact .inl q
        · exact .inr (.inl q)
        · exact absurd ⟨e0, h0, k.trans os⟩ no
        · rw [os] at b; exact absurd b nk
      have closed : ¬ IsOpen { st with opened := some (fresh s st.now ((Number.next e st.slot st.now).getD [])), buried := v } o := fun q => os (open_ _ q).symm
      rcases i.told o hm with q | q | ⟨e0, h0, k, _⟩ | ⟨_, b, hb, b0⟩
      · exact .inl q
      · exact .inr (.inl q)
      · rw [he] at h0; cases h0; obtain ⟨b, hb, q⟩ := b1; exact .inr (.inr (.inr ⟨closed, b, hb, q.trans k⟩))
      · obtain ⟨b', hb', q⟩ := b2 b hb; exact .inr (.inr (.inr ⟨closed, b', hb', by rw [q]; exact b0⟩))

theorem inv_come {st : St} (i : Inv st) (s : Signed) (room : Bool) : Inv (come st s room) := by
  unfold come; split
  · exact i
  rename_i door
  have f : Number.form st.start s st.slot Number.FRESH_SLOTS = true := by
    cases q : Number.formCome st.start s st.slot with
    | true => exact q
    | false => exact absurd (.inl q) door
  have ⟨_, f2, _, _⟩ := form_ok f
  have nk : ¬ ∃ b ∈ st.buried, b.s.o = s.o := fun q => door (.inr ((known_iff _ _).mpr q))
  split
  · exact i
  split
  · exact i
  rename_i v hv
  have ⟨b1, b2, b3, b4, b5⟩ := bury_ok hv
  refine ⟨i.slot, i.opened, ?_, i.sent, i.here, ?_, i.apart, ?_, i.never⟩
  · intro b' hb'; rcases b3 b' hb' with q | ⟨b, hb, q⟩
    · rw [q]; exact f2
    · rw [← q]; exact i.buried b hb
  · intro x hx; rcases i.gave x hx with q | q | q | ⟨a, ⟨b, hb, b0⟩, c⟩
    · exact .inl q
    · exact .inr (.inl q)
    · exact .inr (.inr (.inl q))
    · have xs : x.o ≠ s.o := fun q => nk ⟨b, hb, b0.trans q⟩
      refine .inr (.inr (.inr ⟨a, ?_, ?_⟩))
      · obtain ⟨b', hb', q⟩ := b2 b hb; exact ⟨b', hb', by rw [q]; exact b0⟩
      · intro b' hb' q; exact c b' (b4 b' hb' (fun r => xs (q.symm.trans r))) q
  · intro o hm; rcases i.told o hm with q | q | q | ⟨a, b, hb, b0⟩
    · exact .inl q
    · exact .inr (.inl q)
    · exact .inr (.inr (.inl q))
    · obtain ⟨b', hb', q⟩ := b2 b hb; exact .inr (.inr (.inr ⟨a, b', hb', by rw [q]; exact b0⟩))

theorem inv_sign {st : St} (i : Inv st) (tx seen : N) : Inv (sign st tx seen) := by
  unfold sign; split
  case h_2 => exact i
  rename_i e he; split
  case isFalse => exact i
  rename_i ok; obtain ⟨k1, k2, k3⟩ := ok
  have ⟨o1, o2, o3⟩ := i.opened e he
  have sl := i.slot
  -- the new one shares no slot with any that was signed for another order
  have new : ∀ x ∈ st.sent, x.o ≠ e.held.s.o → ∀ c, st.chain ≤ c → ¬ (Lands x c ∧ Lands ⟨e.held.s.o, tx, seen⟩ c) := by
    rintro x hx ne c hc ⟨⟨l1, l2, l3⟩, ⟨m1, m2, m3⟩⟩
    simp only at m1 m2 m3
    rcases i.here x hx with q | q | ⟨e0, h0, k⟩
    · simp only [Settled] at q; omega
    · have := q.2; omega
    · rw [he] at h0; cases h0; rcases k with ⟨k, _⟩ | ⟨b, hb, ⟨k, _⟩, lt⟩
      · exact ne k.symm
      · rw [k] at lt; omega
  have told_ : ∀ o ∈ st.told, e.held.s.o = o → (o.lastSlot.toNat : Int) < st.slot := by
    intro o hm q; rcases i.told o hm with r | r | ⟨e0, h0, _, d⟩ | ⟨a, _⟩
    · rw [← q] at r; omega
    · exact r
    · rw [he] at h0; cases h0; exact absurd k1 d
    · exact absurd ⟨e, he, q⟩ a
  refine ⟨i.slot, ?_, i.buried, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e' h; cases h; exact ⟨o1, o2, o3⟩
  · intro x hx; rcases List.mem_append.mp hx with q | q
    · exact i.sent x q
    · simp at q; subst q; exact ⟨o3, k2⟩
  · intro x hx; rcases List.mem_append.mp hx with q | q
    · rcases i.here x q with r | r | ⟨e0, h0, k⟩
      · exact .inl r
      · exact .inr (.inl r)
      · rw [he] at h0; cases h0; refine .inr (.inr ⟨_, rfl, ?_⟩); rcases k with ⟨a, g, hg, b⟩ | k
        · exact .inl ⟨a, g, by simp [hg], b⟩
        · exact .inr k
    · simp at q; subst q; exact .inr (.inr ⟨_, rfl, .inl ⟨rfl, ⟨tx, seen, n st.now⟩, by simp, rfl, rfl⟩⟩)
  · intro x hx; rcases List.mem_append.mp hx with q | q
    · rcases i.gave x q with r | r | ⟨e0, h0, k, _⟩ | ⟨a, b⟩
      · exact .inl r
      · exact .inr (.inl r)
      · rw [he] at h0; cases h0; exact .inr (.inr (.inl ⟨_, rfl, k, by simp [n]⟩))
      · refine .inr (.inr (.inr ⟨?_, b⟩)); rintro ⟨e1, h1, q⟩; cases h1; exact a ⟨e, he, q⟩
    · simp at q; subst q; exact .inr (.inr (.inl ⟨_, rfl, rfl, by simp [n]⟩))
  · intro x hx y hy ne c hc
    rcases List.mem_append.mp hx with q | q <;> rcases List.mem_append.mp hy with r | r
    · exact i.apart x q y r ne c hc
    · simp at r; subst r; exact new x q ne c hc
    · simp at q; subst q; exact fun h => new y r (fun z => ne z.symm) c hc ⟨h.2, h.1⟩
    · simp at q r; subst q; subst r; exact absurd rfl ne
  · intro o hm; rcases i.told o hm with r | r | ⟨e0, h0, q, d⟩ | ⟨a, b⟩
    · exact .inl r
    · exact .inr (.inl r)
    · rw [he] at h0; cases h0; exact absurd k1 d
    · refine .inr (.inr (.inr ⟨?_, b⟩)); rintro ⟨e1, h1, q⟩; cases h1; exact a ⟨e, he, q⟩
  · intro o hm x hx q; rcases List.mem_append.mp hx with r | r
    · exact i.never o hm x r q
    · simp at r; subst r; have := told_ o hm q; left; simp only at q ⊢; rw [q]; omega

theorem notFell_eq (v : List Given) (tx : Int) : Number.notFell v tx = some (v.filter fun g => decide ((g.tx.toNat : Int) ≠ tx)) := by
  unfold Number.notFell; rw [filter_some]; rfl
theorem without_ok {x : Sent} {h : Held} {tx : N} (ne : x.tx ≠ tx) (i : InOut x h) : InOut x (without tx h) := by
  obtain ⟨a, g, hg, b, c⟩ := i
  refine ⟨a, g, ?_, b, c⟩
  simp only [without, notFell_eq, Option.getD_some, List.mem_filter, decide_eq_true_eq]
  refine ⟨hg, fun q => ne ?_⟩
  rw [← b]; cases h1 : g.tx; cases h2 : tx; rw [h1, h2] at q; simp only at q; congr; omega

theorem inv_fell {st : St} (i : Inv st) (tx : N) : Inv (fell st tx) := by
  have mem : ∀ x, x ∈ (fell st tx).sent → x ∈ st.sent ∧ x.tx ≠ tx := by intro x hx; simpa [fell] using hx
  have op : ∀ e, st.opened = some e → (fell st tx).opened = some { e with held := without tx e.held, before := e.before.map (without tx) } := by intro e he; simp [fell, he]
  have po : ∀ e', (fell st tx).opened = some e' → ∃ e, st.opened = some e ∧ e' = { e with held := without tx e.held, before := e.before.map (without tx) } := by
    intro e' h; cases q : st.opened with
    | none => simp [fell, q] at h
    | some e => simp [fell, q] at h; exact ⟨e, rfl, h.symm⟩
  have cl : ∀ o, ¬ IsOpen st o → ¬ IsOpen (fell st tx) o := by
    rintro o a ⟨e', h, q⟩; obtain ⟨e, he, rfl⟩ := po e' h; exact a ⟨e, he, q⟩
  refine ⟨i.slot, ?_, i.buried, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e' h; obtain ⟨e, he, rfl⟩ := po e' h; exact i.opened e he
  · intro x hx; exact i.sent x (mem x hx).1
  · intro x hx; have ⟨m, ne⟩ := mem x hx; rcases i.here x m with q | q | ⟨e, he, k⟩
    · exact .inl q
    · exact .inr (.inl q)
    · refine .inr (.inr ⟨_, op e he, ?_⟩); rcases k with k | ⟨b, hb, k, lt⟩
      · exact .inl (without_ok ne k)
      · exact .inr ⟨without tx b, List.mem_map.mpr ⟨b, hb, rfl⟩, without_ok ne k, lt⟩
  · intro x hx; have ⟨m, ne⟩ := mem x hx; rcases i.gave x m with q | q | ⟨e, he, k⟩ | ⟨a, b⟩
    · exact .inl q
    · exact .inr (.inl q)
    · exact .inr (.inr (.inl ⟨_, op e he, k⟩))
    · exact .inr (.inr (.inr ⟨cl _ a, b⟩))
  · intro x hx y hy; exact i.apart x (mem x hx).1 y (mem y hy).1
  · intro o ho; rcases i.told o ho with q | q | ⟨e, he, k⟩ | ⟨a, b⟩
    · exact .inl q
    · exact .inr (.inl q)
    · exact .inr (.inr (.inl ⟨_, op e he, k⟩))
    · exact .inr (.inr (.inr ⟨cl _ a, b⟩))
  · intro o ho x hx; exact i.never o ho x (mem x hx).1

theorem stays_eq (v : List Buried) (slot now : Int) : Number.buriedStays v slot now = some (v.filter fun b => decide (¬ ((b.s.o.lastSlot.toNat : Int) + 8 < slot ∧ now - (b.at.toNat : Int) > Number.KEEP_MS))) := by
  unfold Number.buriedStays; rw [filter_some]; rfl

theorem inv_buried {st : St} (i : Inv st) : Inv { st with buried := (Number.buriedStays st.buried st.slot st.now).getD [] } := by
  rw [stays_eq]
  have sl := i.slot
  have sub : ∀ b, b ∈ st.buried.filter (fun b => decide (¬ ((b.s.o.lastSlot.toNat : Int) + 8 < st.slot ∧ st.now - (b.at.toNat : Int) > Number.KEEP_MS))) → b ∈ st.buried := fun b h => (List.mem_filter.mp h).1
  have stay : ∀ b ∈ st.buried, (b.s.o.lastSlot.toNat : Int) < st.slot ∨ b ∈ st.buried.filter (fun b => decide (¬ ((b.s.o.lastSlot.toNat : Int) + 8 < st.slot ∧ st.now - (b.at.toNat : Int) > Number.KEEP_MS))) := by
    intro b hb
    by_cases q : (b.s.o.lastSlot.toNat : Int) + 8 < st.slot ∧ st.now - (b.at.toNat : Int) > Number.KEEP_MS
    · left; omega
    · right; exact List.mem_filter.mpr ⟨hb, decide_eq_true q⟩
  refine ⟨i.slot, i.opened, fun b hb => i.buried b (sub b hb), i.sent, i.here, ?_, i.apart, ?_, i.never⟩
  · intro x hx; rcases i.gave x hx with q | q | q | ⟨a, ⟨b, hb, b0⟩, c⟩
    · exact .inl q
    · exact .inr (.inl q)
    · exact .inr (.inr (.inl q))
    · rcases stay b hb with r | r
      · left; left; rw [← b0]; simp only; omega
      · exact .inr (.inr (.inr ⟨a, ⟨b, r, b0⟩, fun b' hb' => c b' (sub b' hb')⟩))
  · intro o ho; rcases i.told o ho with q | q | q | ⟨a, b, hb, b0⟩
    · exact .inl q
    · exact .inr (.inl q)
    · exact .inr (.inr (.inl q))
    · rcases stay b hb with r | r
      · right; left; rw [← b0]; exact r
      · exact .inr (.inr (.inr ⟨a, b, r, b0⟩))

theorem inv_gone {st : St} (i : Inv st) {e : Entry} (he : st.opened = some e) (over : (e.held.s.o.lastSlot.toNat : Int) < st.slot) : Inv { st with opened := none } := by
  have sl := i.slot; have ⟨o1, o2, o3⟩ := i.opened e he
  have cl : ∀ o, ¬ IsOpen { st with opened := none } o := by rintro o ⟨_, h, _⟩; cases h
  refine ⟨i.slot, (by intro _ h; cases h), i.buried, i.sent, ?_, ?_, i.apart, ?_, i.never⟩
  · intro x hx; rcases i.here x hx with q | q | ⟨e0, h0, k⟩
    · exact .inl q
    · exact .inr (.inl q)
    · rw [he] at h0; cases h0; left; left; rcases k with ⟨k, _⟩ | ⟨b, _, ⟨k, _⟩, lt⟩
      · rw [← k]; simp only; omega
      · rw [← k]; simp only; omega
  · intro x hx; rcases i.gave x hx with q | q | ⟨e0, h0, k, _⟩ | ⟨_, b⟩
    · exact .inl q
    · exact .inr (.inl q)
    · rw [he] at h0; cases h0; left; left; rw [← k]; simp only; omega
    · exact .inr (.inr (.inr ⟨cl _, b⟩))
  · intro o ho; rcases i.told o ho with q | q | ⟨e0, h0, k, _⟩ | ⟨_, b⟩
    · exact .inl q
    · exact .inr (.inl q)
    · rw [he] at h0; cases h0; right; left; rw [← k]; exact over
    · exact .inr (.inr (.inr ⟨cl _, b⟩))

theorem inv_clean {st : St} (i : Inv st) : Inv (clean st) := by
  unfold clean
  cases he : st.opened with
  | none => have := inv_buried i; rw [he] at this; simpa [he] using this
  | some e =>
    simp only
    split
    · rename_i q
      have q' : (e.held.s.o.lastSlot.toNat : Int) < st.slot := by simp only [Number.openOver, decide_eq_true_eq] at q; omega
      exact inv_buried (inv_gone i he q')
    · split
      · exact inv_buried (inv_dead i he)
      · have := inv_buried i; rw [he] at this; exact this

theorem inv_restart {st : St} (i : Inv st) (v : Int) (more : Nat) (h1 : v ≤ st.chain)
    (h2 : ∀ x ∈ st.sent, (x.o.madeSlot.toNat : Int) ≤ x.seen.toNat → (x.seen.toNat : Int) ≤ v + 4) (h3 : ∀ o ∈ st.told, (o.madeSlot.toNat : Int) ≤ v + 14) :
    Inv { st with slot := v, start := Number.since v + more, opened := none, buried := [] } := by
  have old : ∀ x ∈ st.sent, Old { st with slot := v, start := Number.since v + more, opened := none, buried := [] } x := by
    intro x hx; have ⟨_, a⟩ := i.sent x hx; have := h2 x hx (by omega); simp only [Old, Number.since, Number.FRESH_SLOTS]; omega
  refine ⟨h1, (by intro _ h; cases h), (by intro _ h; cases h), i.sent, fun x hx => .inr (.inl (old x hx)), fun x hx => .inr (.inl (old x hx)), i.apart, ?_, i.never⟩
  intro o ho; left; have := h3 o ho; simp only [Number.since, Number.FRESH_SLOTS]; omega

theorem inv_tell {st : St} (i : Inv st) (s : Signed) (h : never st s = true) : Inv { st with told := s.o :: st.told } := by
  have key : ((∃ e, st.opened = some e ∧ e.held.s.o = s.o ∧ e.dead.toNat ≠ 0 ∧ e.gave.toNat = 0) ∨ (¬ IsOpen st s.o ∧ ∃ b ∈ st.buried, b.s.o = s.o ∧ b.gave.toNat = 0)) := by
    unfold never at h; split at h
    · rename_i e he; split at h
      · rename_i q; left; refine ⟨e, he, (same_iff _ _).mp q, ?_⟩; simpa [Number.neverOpen] using h
      · rename_i q; right; refine ⟨?_, neverBuried_ok h⟩; rintro ⟨e0, h0, r⟩; rw [he] at h0; cases h0; exact q ((same_iff _ _).mpr r)
    · rename_i he; right; refine ⟨?_, neverBuried_ok h⟩; rintro ⟨e0, h0, r⟩; rw [he] at h0; cases h0
  refine ⟨i.slot, i.opened, i.buried, i.sent, i.here, i.gave, i.apart, ?_, ?_⟩
  · intro o ho; rcases List.mem_cons.mp ho with q | q
    · subst q; rcases key with ⟨e, he, a, d, _⟩ | ⟨a, b, hb, c, _⟩
      · exact .inr (.inr (.inl ⟨e, he, a, d⟩))
      · exact .inr (.inr (.inr ⟨a, b, hb, c⟩))
    · exact i.told o q
  · intro o ho x hx q; rcases List.mem_cons.mp ho with r | r
    · subst r
      rcases i.gave x hx with g | g | ⟨e0, h0, k, g⟩ | ⟨a, b, c⟩
      · exact g
      · exfalso; have g1 := g.1; rw [q] at g1; rcases key with ⟨e, he, a, _⟩ | ⟨_, b, hb, c, _⟩
        · have := (i.opened e he).1; rw [a] at this; omega
        · have := i.buried b hb; rw [c] at this; omega
      · exfalso; rcases key with ⟨e, he, _, _, z⟩ | ⟨a, _⟩
        · rw [he] at h0; cases h0; exact g z
        · exact a ⟨e0, h0, k.trans q⟩
      · exfalso; rcases key with ⟨e, he, k, _⟩ | ⟨_, b', hb, k, z⟩
        · exact a ⟨e, he, k.trans q.symm⟩
        · exact c b' hb (k.trans q.symm) z
    · exact i.never o r x hx q

theorem inv_step {st : St} (i : Inv st) (op : Op) : Inv (step st op) := by
  cases op with
  | chain k => exact inv_chain i k
  | hear v => simp only [step]; split; · exact inv_hear i v ‹_›
              · exact i
  | clock v => exact inv_clock i v
  | take s room => exact inv_take i s room
  | come s room => exact inv_come i s room
  | refuse s => exact inv_refuse i s
  | sign tx seen => exact inv_sign i tx seen
  | fell tx => exact inv_fell i tx
  | clean => exact inv_clean i
  | restart v more => simp only [step]; split; · rename_i h; exact inv_restart i v more h.1 h.2.1 h.2.2
                      · exact i
  | tell s => simp only [step]; split; · exact inv_tell i s ‹_›
              · exact i

theorem inv {st : St} (r : Reach st) : Inv st := by
  induction r with
  | start chain slot now more h => exact inv_start chain slot now more h
  | step op _ ih => exact inv_step ih op

/-- **One number, one order.** Whatever comes in, in any order and at any time, with restarts between: of two different orders with one number that this server has signed,
    there is no slot from now on in which both could be filled. -/
theorem one_number {st : St} (r : Reach st) {x y : Sent} (hx : x ∈ st.sent) (hy : y ∈ st.sent) (ne : x.o ≠ y.o) (c : Int) (hc : st.chain ≤ c) : ¬ (Lands x c ∧ Lands y c) :=
  (inv r).apart x hx y hy ne c hc
/-- **"Never" is never.** Once it has said so of an order, nothing that it has signed for that order, before or since, can fill any more. -/
theorem never_is_never {st : St} (r : Reach st) {o : Order} (ho : o ∈ st.told) {x : Sent} (hx : x ∈ st.sent) (e : x.o = o) (c : Int) (hc : st.chain ≤ c) : ¬ Lands x c := by
  have := (inv r).never o ho x hx e; rintro ⟨_, a, b⟩; simp only [Settled] at this; omega
end Ours
