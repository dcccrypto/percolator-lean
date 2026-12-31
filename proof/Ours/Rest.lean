import Ours.Strike
import Ours.Words
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Ours
open Awaitproof

theorem reduce_some {α β : Type} (f : β → α → β) : ∀ (l : List α) (s : β), Js.reduce (fun m x => some (f m x)) s l = some (l.foldl f s)
  | [], _ => rfl
  | a :: r, s => by simp only [Js.reduce, List.foldl_cons]; exact reduce_some f r (f s a)
theorem both (x y : List Int) : Js.flatMap (fun x => some x) [x, y] = some (x ++ y) := by simp [Js.flatMap, Js.map]

theorem low (v : List Int) : ∀ s : Int, (v.foldl (fun m x => if x < m then x else m) s = s ∨ v.foldl (fun m x => if x < m then x else m) s ∈ v) ∧
    v.foldl (fun m x => if x < m then x else m) s ≤ s ∧ ∀ x ∈ v, v.foldl (fun m x => if x < m then x else m) s ≤ x := by
  induction v with
  | nil => intro s; simp
  | cons a r ih =>
    intro s; simp only [List.foldl_cons, List.mem_cons]
    have ⟨h1, h2, h3⟩ := ih (if a < s then a else s)
    generalize r.foldl (fun m x => if x < m then x else m) (if a < s then a else s) = z at h1 h2 h3 ⊢
    refine ⟨?_, by split at h2 <;> omega, ?_⟩
    · rcases h1 with h | h
      · split at h
        · exact .inr (.inl h)
        · exact .inl h
      · exact .inr (.inr h)
    · rintro x (rfl | hx)
      · split at h2 <;> omega
      · exact h3 x hx
theorem high (v : List Int) : ∀ s : Int, (v.foldl (fun m x => if x > m then x else m) s = s ∨ v.foldl (fun m x => if x > m then x else m) s ∈ v) ∧
    s ≤ v.foldl (fun m x => if x > m then x else m) s ∧ ∀ x ∈ v, x ≤ v.foldl (fun m x => if x > m then x else m) s := by
  induction v with
  | nil => intro s; simp
  | cons a r ih =>
    intro s; simp only [List.foldl_cons, List.mem_cons]
    have ⟨h1, h2, h3⟩ := ih (if a > s then a else s)
    generalize r.foldl (fun m x => if x > m then x else m) (if a > s then a else s) = z at h1 h2 h3 ⊢
    refine ⟨?_, by split at h2 <;> omega, ?_⟩
    · rcases h1 with h | h
      · split at h
        · exact .inr (.inl h)
        · exact .inl h
      · exact .inr (.inr h)
    · rintro x (rfl | hx)
      · split at h2 <;> omega
      · exact h3 x hx

/-- the least of some words is one of them; `far` stands for Infinity -/
theorem least_ok {v : List Int} {far : Int} (ne : ¬ (v.length : Int) = 0) (h : ∀ x ∈ v, x ≤ far) : ∃ m ∈ v, Strike.least v far = some m := by
  have ⟨h1, h2, h3⟩ := low v far
  have e : Strike.least v far = some (v.foldl (fun m x => if x < m then x else m) far) := by unfold Strike.least; rw [reduce_some]; rfl
  refine ⟨_, ?_, e⟩
  rcases h1 with q | q
  · cases v with
    | nil => simp at ne
    | cons a r => have := h3 a (by simp); have := h a (by simp); rw [q] at *; rw [show far = a by omega]; simp
  · exact q
theorem most_ok {v : List Int} {far : Int} (ne : ¬ (v.length : Int) = 0) (h : ∀ x ∈ v, -far ≤ x) : ∃ m ∈ v, Strike.most v far = some m := by
  have ⟨h1, h2, h3⟩ := high v (-far)
  have e : Strike.most v far = some (v.foldl (fun m x => if x > m then x else m) (-far)) := by unfold Strike.most; rw [reduce_some]; rfl
  refine ⟨_, ?_, e⟩
  rcases h1 with q | q
  · cases v with
    | nil => simp at ne
    | cons a r => have := h3 a (by simp); have := h a (by simp); rw [q] at *; rw [show -far = a by omega]; simp
  · exact q

def Within (lo hi : Int) (v : List Int) : Prop := (∃ p ∈ v, p ≤ lo) ∧ ∃ q ∈ v, hi ≤ q
/-- **The price.** Whichever ONE of the three providers is wrong, and whatever it says: the lower price is not under the least word of the other two, and the higher one not over their greatest.
    So with `lo ≤ hi`, which `settle` asks for, both lie among what the right ones have said. -/
theorem price {a b c : List Int} {far lo hi : Int} (ha : ∀ x ∈ a, -far ≤ x ∧ x ≤ far) (hb : ∀ x ∈ b, -far ≤ x ∧ x ≤ far) (hc : ∀ x ∈ c, -far ≤ x ∧ x ≤ far)
    (h : Strike.strike a b c far = some (hi, lo)) : Within lo hi (b ++ c) ∧ Within lo hi (a ++ c) ∧ Within lo hi (a ++ b) := by
  have bc : ∀ x ∈ b ++ c, -far ≤ x ∧ x ≤ far := fun x hx => (List.mem_append.mp hx).elim (hb x) (hc x)
  have ac : ∀ x ∈ a ++ c, -far ≤ x ∧ x ≤ far := fun x hx => (List.mem_append.mp hx).elim (ha x) (hc x)
  have ab : ∀ x ∈ a ++ b, -far ≤ x ∧ x ≤ far := fun x hx => (List.mem_append.mp hx).elim (ha x) (hb x)
  unfold Strike.strike at h
  simp only [both, Option.bind_eq_bind, Option.bind_some] at h
  split at h
  · cases h
  rename_i n1
  obtain ⟨l1, i1, e1⟩ := least_ok n1 fun x hx => (bc x hx).2
  obtain ⟨g1, j1, f1⟩ := most_ok n1 fun x hx => (bc x hx).1
  simp only [e1, f1, Option.bind_some] at h
  split at h
  · cases h
  rename_i n2
  obtain ⟨l2, i2, e2⟩ := least_ok n2 fun x hx => (ac x hx).2
  obtain ⟨g2, j2, f2⟩ := most_ok n2 fun x hx => (ac x hx).1
  simp only [e2, f2, Option.bind_some] at h
  split at h
  · cases h
  rename_i n3
  obtain ⟨l3, i3, e3⟩ := least_ok n3 fun x hx => (ab x hx).2
  obtain ⟨g3, j3, f3⟩ := most_ok n3 fun x hx => (ab x hx).1
  simp only [e3, f3, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨⟨⟨l1, i1, ?_⟩, ⟨g1, j1, ?_⟩⟩, ⟨⟨l2, i2, ?_⟩, ⟨g2, j2, ?_⟩⟩, ⟨⟨l3, i3, ?_⟩, ⟨g3, j3, ?_⟩⟩⟩
  all_goals first
    | (rw [← h1]; clear h1 h2; repeat' split) <;> omega
    | (rw [← h2]; clear h1 h2; repeat' split) <;> omega

theorem of_ite {α : Type} {p : Prop} [Decidable p] {a b : α} (h : (if p then some a else none) = some b) : p ∧ a = b := by
  by_cases q : p
  · rw [if_pos q] at h; exact ⟨q, Option.some.inj h⟩
  · rw [if_neg q] at h; cases h

/-- **Two honest signers.** What a leader works out from its own slot and limit and from the other one's, the other one signs: unless its chain is two slots or more ahead by then,
    or (for an opening) its limit is more than twice the leader's. `b` is the slot of the second one's price; with `strict` the order's first slot is not after that. -/
theorem second_signs {o : WOrder} {mine other : WWords} {slotA slotB cap seen : Int} {opens strict : Bool}
    (h : Words.terms o mine other slotA opens = some (cap, seen)) (made : (o.madeSlot.toNat : Int) ≤ other.seen.toNat + (if strict = true then 0 else 1))
    (near : slotB ≤ slotA + 1) (limits : opens = true → (other.cap.toNat : Int) ≤ 2 * mine.cap.toNat) :
    Words.signs seen cap o other.seen.toNat slotB other.cap.toNat opens strict = true := by
  unfold Words.terms at h; dsimp only at h
  obtain ⟨⟨q1, q2⟩, e⟩ := of_ite h
  obtain ⟨h1, h2⟩ := Prod.mk.inj e
  simp only [Words.FRESH_SLOTS] at q1
  rw [h2] at q1; rw [h1] at q2
  unfold Words.signs; simp only [Words.FRESH_SLOTS, decide_eq_true_eq]
  cases opens <;> cases strict <;> simp at made limits q2 ⊢ <;> (repeat' split at h1) <;> (repeat' split at h2) <;> (repeat' split at q1) <;> (try (repeat' split at q2)) <;> omega
/-- and the slot and the limit are never more than either of them has -/
theorem not_more {o : WOrder} {mine other : WWords} {slot cap seen : Int} {opens : Bool} (h : Words.terms o mine other slot opens = some (cap, seen)) :
    cap ≤ mine.cap.toNat ∧ cap ≤ other.cap.toNat ∧ (o.madeSlot.toNat : Int) ≤ seen ∧ (seen ≤ o.madeSlot.toNat ∨ seen ≤ mine.seen.toNat ∧ seen ≤ other.seen.toNat) := by
  unfold Words.terms at h; dsimp only at h
  obtain ⟨_, e⟩ := of_ite h
  obtain ⟨h1, h2⟩ := Prod.mk.inj e
  rw [← h1, ← h2]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (repeat' split) <;> omega
end Ours
