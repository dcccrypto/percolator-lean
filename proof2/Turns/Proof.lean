import Turns.Claim
set_option autoImplicit false
namespace Turns
open Awaitproof

/-! ## Lists -/
section
variable {α : Type}

theorem nodup_le [DecidableEq α] : ∀ {l m : List α}, l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => by simp
  | a :: l, m, d, h => by
    have ha : a ∈ m := h a (by simp)
    have hd := List.nodup_cons.1 d
    have ih := nodup_le (l := l) (m := m.erase a) hd.2 fun x hx => by
      have ne : x ≠ a := fun e => hd.1 (e ▸ hx)
      exact (List.mem_erase_of_ne ne).2 (h x (by simp [hx]))
    rw [List.length_erase_of_mem ha] at ih
    have : 0 < m.length := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

theorem apart (p q : α → Bool) (h : ∀ a, q a = true → p a = true) : ∀ l : List α,
    (l.filter q).length + (l.filter fun a => p a && !q a).length = (l.filter p).length
  | [] => by simp
  | a :: l => by
    have ih := apart p q h l
    have ha := h a
    cases hp : p a <;> cases hq : q a <;> simp_all [List.filter_cons] <;> omega

theorem fewer {p : α → Bool} {x : α} (hx : p x = false) : ∀ {l : List α}, x ∈ l → (l.filter p).length + 1 ≤ l.length
  | a :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp only [List.filter_cons, hx, List.length_cons]
      have := List.length_filter_le p l
      simpa using this
    · have := fewer hx h
      simp only [List.filter_cons, List.length_cons]
      split <;> (try simp only [List.length_cons]) <;> omega
end

/-! ## The order of the line -/

theorem byLast_ok (l : List Wait) : Js.Consistent byLast l := by
  constructor
  · intro a _; unfold byLast; repeat' split
    all_goals omega
  · intro a _ b _; unfold byLast; repeat' split
    all_goals omega
  · intro a _ b _ c _; unfold byLast; repeat' split
    all_goals omega

theorem byLast_le {a b : Wait} (h : byLast a b ≤ 0) : a.last.toNat ≤ b.last.toNat := by
  revert h; unfold byLast; repeat' split
  all_goals omega

theorem clear_had (r : Round) (s : St) : (clear r s).had = s.had := by simp [clear, FORGET]

theorem mem_inLine {r : Round} {k : Nat} : k ∈ inLine r ↔ k ∈ r.waits ∧ r.ready k = true := by simp [inLine, READY]

section
variable (E : Js.Engine) (s : St) (r : Round)

theorem sorted_perm : (sorted E s r).Perm ((inLine r).map (card s r)) := (E.sorts byLast _ (byLast_ok _)).1
theorem sorted_order : (sorted E s r).Pairwise fun a b => byLast a b ≤ 0 := (E.sorts byLast _ (byLast_ok _)).2

theorem mem_sorted {w : Wait} (h : w ∈ sorted E s r) : ∃ k ∈ inLine r, card s r k = w := List.mem_map.1 ((sorted_perm E s r).mem_iff.1 h)

theorem ids_nodup (d : (inLine r).Nodup) : (ids (sorted E s r)).Nodup := by
  have p : (ids (sorted E s r)).Perm (inLine r) := by
    have := (sorted_perm E s r).map (fun w : Wait => w.k.toNat)
    simpa [ids, List.map_map, Function.comp_def, card] using this
  exact p.nodup_iff.2 d

/-! ## The first 25 -/

theorem more_starts : ∀ (n : Nat) (l plans : List Wait), ∃ t, (more r n l plans).2 = plans ++ t
  | 0, _, _ => ⟨[], by simp [more]⟩
  | _ + 1, [], _ => ⟨[], by simp [more]⟩
  | n + 1, w :: l, plans => by
    unfold more; split
    · obtain ⟨t, e⟩ := more_starts n ((w :: l).drop 25) (plans ++ ((w :: l).take PIECE).filter fun x => r.can x.k.toNat)
      exact ⟨_, by simp only [e, List.append_assoc]; rfl⟩
    · exact ⟨[], by simp⟩

theorem in_first {w : Wait} (h : w ∈ (sorted E s r).take 25) : w ∈ (line E s r).take PIECE := by
  have e : PIECE = 25 := rfl
  rw [e, line, List.take_append, List.take_take]
  exact List.mem_append.2 (.inl (by simpa using h))

theorem first_looked {w : Wait} (h : w ∈ (sorted E s r).take 25) : w ∈ (look r (line E s r)).1 :=
  List.mem_append.2 (.inl (in_first E s r h))

theorem first_planned {w : Wait} (h : w ∈ (sorted E s r).take 25) (can : r.can w.k.toNat = true) : w ∈ (look r (line E s r)).2 := by
  have hw : w ∈ ((line E s r).take PIECE).filter fun x => r.can x.k.toNat := List.mem_filter.2 ⟨in_first E s r h, can⟩
  obtain ⟨t, e⟩ := more_starts r (line E s r).length ((line E s r).drop 25) (((line E s r).take PIECE).filter fun x => r.can x.k.toNat)
  have short : (((line E s r).take PIECE).filter fun x => r.can x.k.toNat).length ≤ 25 :=
    Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; exact Nat.min_le_left _ _)
  show w ∈ (more r (line E s r).length ((line E s r).drop 25) (((line E s r).take PIECE).filter fun x => r.can x.k.toNat)).2.take 25
  rw [e, List.take_append, List.take_of_length_le short]
  exact List.mem_append.2 (.inl hw)
end

/-! ## What a round does to a market that is due and has no place -/

theorem pays_places {E : Js.Engine} {s : St} {r : Round} {k : Nat} (h : k ∈ pays E s r) : k ∈ places E s r := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
  exact List.mem_map.2 ⟨w, (List.mem_filter.1 hw).1, rfl⟩

theorem not_turned {E : Js.Engine} {s : St} {r : Round} {k : Nat} (can : r.can k = true) : k ∉ turned E s r := by
  intro h
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
  have := (List.mem_filter.1 hw).2
  simp [can] at this

theorem had_step (E : Js.Engine) (s : St) (r : Round) (k : Nat) :
    (step E s r).had k = if k ∈ turned E s r ∨ k ∈ places E s r then r.clock k else s.had k := by
  have e : (k ∈ turned E s r ∨ k ∈ pays E s r ∨ (OTHERS = true ∧ k ∈ places E s r)) ↔ (k ∈ turned E s r ∨ k ∈ places E s r) :=
    ⟨fun h => h.elim .inl fun h => .inr (h.elim pays_places And.right), fun h => h.elim .inl fun h => .inr (.inr ⟨rfl, h⟩)⟩
  show (if k ∈ turned E s r ∨ k ∈ pays E s r ∨ (OTHERS = true ∧ k ∈ places E s r) then r.clock k else (clear r s).had k) = _
  rw [clear_had]; simp only [e]

/-- 25 others that stood before it are behind it now. -/
theorem others_pass {E : Js.Engine} {s : St} {r : Round} {x : Nat} (later : ∀ j k, s.had j < r.clock k) (d : (inLine r).Nodup)
    (due : Due r x) (none : x ∉ places E s r) :
    ∃ F : List Nat, F.length = 25 ∧ F.Nodup ∧ ∀ k ∈ F, k ∈ inLine r ∧ k ≠ x ∧ s.had k ≤ s.had x ∧ s.had x < (step E s r).had k := by
  let c := clear r s
  have out : card c r x ∉ (sorted E c r).take 25 := fun h =>
    none (List.mem_map.2 ⟨_, first_planned E c r h due.2.2, rfl⟩)
  have mem : card c r x ∈ sorted E c r := (sorted_perm E c r).mem_iff.2 (List.mem_map.2 ⟨x, mem_inLine.2 ⟨due.1, due.2.1⟩, rfl⟩)
  have behind : card c r x ∈ (sorted E c r).drop 25 := by
    rw [← List.take_append_drop 25 (sorted E c r)] at mem
    exact (List.mem_append.1 mem).resolve_left out
  have long : 25 ≤ (sorted E c r).length := by
    have := List.length_pos_of_mem behind
    rw [List.length_drop] at this; omega
  have order := sorted_order E c r
  rw [← List.take_append_drop 25 (sorted E c r)] at order
  have before := (List.pairwise_append.1 order).2.2
  refine ⟨ids ((sorted E c r).take 25), ?_, ?_, ?_⟩
  · simp only [ids, List.length_map, List.length_take]; omega
  · have := ids_nodup E c r d
    simp only [ids, List.map_take] at this ⊢
    exact this.sublist (List.take_sublist _ _)
  · intro k hk
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hk
    obtain ⟨k, hk', rfl⟩ := mem_sorted E c r (List.mem_of_mem_take hw)
    have le : c.had k ≤ c.had x := byLast_le (before _ hw _ behind)
    have ec : c.had = s.had := clear_had r s
    rw [ec] at le
    refine ⟨hk', fun e => out (by have e' : k = x := e; rw [← e']; exact hw), le, ?_⟩
    have at_place : (card c r k).k.toNat ∈ turned E s r ∨ (card c r k).k.toNat ∈ places E s r := by
      cases can : r.can k with
      | true => exact .inr (List.mem_map.2 ⟨_, first_planned E c r hw can, rfl⟩)
      | false => exact .inl (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨first_looked E c r hw, by simp [card, can]⟩, rfl⟩)
    rw [had_step, ite_eq_left at_place]
    exact later _ _

/-! ## Each has its turn -/

/-- who stands before `x`, or beside it -/
def ahead (all : List Nat) (s : St) (x : Nat) : Nat := (all.filter fun k => decide (k ≠ x ∧ s.had k ≤ s.had x)).length

theorem ahead_less {E : Js.Engine} {s : St} {r : Round} {x : Nat} {all : List Nat} (later : ∀ j k, s.had j < r.clock k) (d : (inLine r).Nodup)
    (among : ∀ k ∈ inLine r, k ∈ all) (due : Due r x) (none : x ∉ places E s r) : ahead all (step E s r) x + 25 ≤ ahead all s x := by
  obtain ⟨F, len, nd, hF⟩ := others_pass later d due none
  have same : (step E s r).had x = s.had x := by
    rw [had_step, ite_eq_right fun h => h.elim (not_turned due.2.2) none]
  have := apart (fun k => decide (k ≠ x ∧ s.had k ≤ s.had x)) (fun k => decide (k ≠ x ∧ (step E s r).had k ≤ (step E s r).had x))
    (fun k hk => by
      simp only [decide_eq_true_eq] at hk ⊢
      refine ⟨hk.1, ?_⟩
      have h := hk.2
      rw [same, had_step] at h
      split at h
      · have := later x k; omega
      · exact h) all
  have le := nodup_le nd (m := all.filter fun k => decide (k ≠ x ∧ s.had k ≤ s.had x) && !decide (k ≠ x ∧ (step E s r).had k ≤ (step E s r).had x)) fun k hk => by
    obtain ⟨a, b, c, e⟩ := hF k hk
    refine List.mem_filter.2 ⟨among k a, ?_⟩
    have : ¬ (step E s r).had k ≤ (step E s r).had x := by rw [same]; omega
    simp [b, c, this]
  unfold ahead; omega

theorem ticks {E : Js.Engine} {s : St} {rs : Nat → Round} (h : Ticks s rs) : ∀ n j k, (after E s rs n).had j < (rs n).clock k
  | 0 => h.1
  | n + 1 => fun j k => by
    show (step E (after E s rs n) (rs n)).had j < _
    rw [had_step]
    split
    · exact h.2 n j k
    · exact Nat.lt_trans (ticks h n j j) (h.2 n j k)

theorem each_has_its_turn : EachHasItsTurn := by
  intro E all s rs x t tick among due
  apply Classical.byContradiction
  intro no
  have none : ∀ n, t ≤ n → n ≤ t + turn all → x ∉ places E (after E s rs n) (rs n) := fun n a b h => no ⟨n, a, b, h⟩
  have go : ∀ m, m ≤ turn all + 1 → ahead all (after E s rs (t + m)) x + 25 * m ≤ ahead all (after E s rs t) x := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h := ih (by omega)
      have := ahead_less (E := E) (all := all) (x := x) (ticks (E := E) tick (t + m)) ((among _).1.filter _) (among _).2 (due (t + m) (by omega) (by omega)) (none (t + m) (by omega) (by omega))
      have e : after E s rs (t + (m + 1)) = step E (after E s rs (t + m)) (rs (t + m)) := rfl
      rw [e]; omega
  have all_ := go (turn all + 1) (Nat.le_refl _)
  have mem : x ∈ all := (among t).2 x (mem_inLine.2 ((due t (Nat.le_refl _) (by omega)).imp id And.left))
  have most : ahead all (after E s rs t) x + 1 ≤ all.length := fewer (by simp) mem
  have t_ : turn all = (all.length - 1) / 25 := rfl
  omega

/-! ## A place is a payout -/

theorem oldest_spec (r : Round) (a : Nat) : ∀ (l : List Wait) (m : Option Wait),
    (∀ z ∈ l, r.makes z.k.toNat = some a → ∃ o, oldest r a l m = some o ∧ o.tried.toNat ≤ z.tried.toNat) ∧
    (∀ z, m = some z → ∃ o, oldest r a l m = some o ∧ o.tried.toNat ≤ z.tried.toNat) ∧
    (∀ o, oldest r a l m = some o → m = some o ∨ (o ∈ l ∧ r.makes o.k.toNat = some a))
  | [], m => ⟨by simp, fun z h => ⟨z, h, Nat.le_refl _⟩, fun o h => .inl h⟩
  | w :: l, m => by
    by_cases hw : r.makes w.k.toNat = some a
    · -- what is held after `w`
      have held : ∃ h, oldest r a (w :: l) m = oldest r a l (some h) ∧ h.tried.toNat ≤ w.tried.toNat ∧ (∀ z, m = some z → h.tried.toNat ≤ z.tried.toNat) ∧ (h = w ∨ m = some h) := by
        cases m with
        | none => exact ⟨w, by simp [oldest, hw], Nat.le_refl _, by simp, .inl rfl⟩
        | some o =>
          by_cases lt : older w o = true
          · refine ⟨w, by simp [oldest, hw, lt], Nat.le_refl _, ?_, .inl rfl⟩
            intro z e; cases e
            simp only [older, decide_eq_true_eq] at lt; omega
          · refine ⟨o, by simp [oldest, hw, lt], ?_, ?_, .inr rfl⟩
            · simp only [older, decide_eq_true_eq] at lt; omega
            · intro z e; cases e; exact Nat.le_refl _
      obtain ⟨h, e, low, low', which⟩ := held
      obtain ⟨A, B, C⟩ := oldest_spec r a l (some h)
      rw [e]
      obtain ⟨o, eo, ho⟩ := B h rfl
      refine ⟨fun z hz mz => ?_, fun z hz => ⟨o, eo, Nat.le_trans ho (low' z hz)⟩, fun o ho => ?_⟩
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨o, eo, Nat.le_trans ho low⟩
        · exact A z hz mz
      · rcases C o ho with h' | ⟨h1, h2⟩
        · cases h'
          rcases which with rfl | m'
          · exact .inr ⟨by simp, hw⟩
          · exact .inl m'
        · exact .inr ⟨by simp [h1], h2⟩
    · have e : oldest r a (w :: l) m = oldest r a l m := by simp [oldest, hw]
      obtain ⟨A, B, C⟩ := oldest_spec r a l m
      rw [e]
      refine ⟨fun z hz mz => ?_, B, fun o ho => (C o ho).imp id fun h => ⟨by simp [h.1], h.2⟩⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact absurd mz hw
      · exact A z hz mz

/-- what is looked at is as it was in the line -/
theorem more_mem (r : Round) {P : Wait → Prop} : ∀ (n : Nat) (l plans : List Wait), (∀ w ∈ l, P w) → (∀ w ∈ plans, P w) → ∀ w ∈ (more r n l plans).2, P w
  | 0, _, _, _, hp => by simpa [more] using hp
  | _ + 1, [], _, _, hp => by simpa [more] using hp
  | n + 1, v :: l, plans, hl, hp => by
    unfold more; split
    · exact more_mem r n _ _ (fun w h => hl w (List.mem_of_mem_drop h)) fun w h => (List.mem_append.1 h).elim (hp w) fun h => hl w (List.mem_of_mem_take (List.mem_filter.1 h).1)
    · exact hp

theorem a_place_is_a_payout_of (E : Js.Engine) (s : St) (r : Round) (x : Nat) (hx : x ∈ places E s r)
    (cards : ∀ w ∈ (look r (line E (clear r s) r)).2, w.tried.toNat = (clear r s).tried w.k.toNat) :
    (r.makes x = none → x ∈ pays E s r) ∧
    ∀ a, r.makes x = some a → ∃ y ∈ pays E s r, r.makes y = some a ∧ ∀ z ∈ places E s r, r.makes z = some a → (clear r s).tried y ≤ (clear r s).tried z := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
  refine ⟨fun none => List.mem_map.2 ⟨w, List.mem_filter.2 ⟨hw, by simp [goes, none]⟩, rfl⟩, fun a ha => ?_⟩
  obtain ⟨A, _, C⟩ := oldest_spec r a (look r (line E (clear r s) r)).2 none
  obtain ⟨o, eo, _⟩ := A w hw ha
  obtain ⟨ho, mo⟩ := (C o eo).resolve_left (by simp)
  refine ⟨o.k.toNat, List.mem_map.2 ⟨o, List.mem_filter.2 ⟨ho, by simp [goes, mo, eo]⟩, rfl⟩, mo, fun z hz mz => ?_⟩
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hz
  obtain ⟨o', eo', le⟩ := A v hv mz
  rw [eo] at eo'; cases eo'
  rw [← cards o ho, ← cards v hv]; exact le

theorem byVain_ok (l : List Wait) : Js.Consistent byVain l := by
  constructor
  · intro a _; unfold byVain; repeat' split
    all_goals omega
  · intro a _ b _; unfold byVain; repeat' split
    all_goals omega
  · intro a _ b _ c _; unfold byVain; repeat' split
    all_goals omega

theorem line_cards (E : Js.Engine) (s : St) (r : Round) : ∀ w ∈ line E s r, w.tried.toNat = s.tried w.k.toNat := by
  have S : ∀ w ∈ sorted E s r, w.tried.toNat = s.tried w.k.toNat := fun w hw => by
    obtain ⟨k, _, rfl⟩ := mem_sorted E s r hw; rfl
  intro w hw
  rcases List.mem_append.1 hw with h | h
  · exact S w (List.mem_of_mem_take h)
  · exact S w (List.mem_of_mem_drop ((E.sorts byVain _ (byVain_ok _)).1.mem_iff.1 h))

theorem who_is_gone_leaves_the_line : WhoIsGoneLeavesTheLine := by
  intro E s r x hx
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
  have S : ∀ w ∈ sorted E (clear r s) r, w.k.toNat ∈ inLine r := fun w hw => by
    obtain ⟨k, hk, rfl⟩ := mem_sorted E _ r hw; exact hk
  have L : ∀ w ∈ line E (clear r s) r, w.k.toNat ∈ inLine r := fun w hw =>
    (List.mem_append.1 hw).elim (fun h => S w (List.mem_of_mem_take h)) fun h => S w (List.mem_of_mem_drop ((E.sorts byVain _ (byVain_ok _)).1.mem_iff.1 h))
  exact mem_inLine.1 (more_mem r (P := fun w => w.k.toNat ∈ inLine r) _ _ _ (fun w h => L w (List.mem_of_mem_drop h))
    (fun w h => L w (List.mem_of_mem_take (List.mem_filter.1 h).1)) w (List.mem_of_mem_take hw))

theorem a_place_is_a_payout : APlaceIsAPayout := fun E s r x hx => a_place_is_a_payout_of E s r x hx fun w hw =>
  more_mem r (P := fun w => w.tried.toNat = (clear r s).tried w.k.toNat) _ _ _ (fun w h => line_cards E _ r w (List.mem_of_mem_drop h))
    (fun w h => line_cards E _ r w (List.mem_of_mem_take (List.mem_filter.1 h).1)) w (List.mem_of_mem_take hw)

/-! ## The nodes in turns -/

theorem tried_step (E : Js.Engine) (s : St) (r : Round) (k : Nat) :
    (step E s r).tried k = if k ∈ turned E s r ∨ k ∈ pays E s r then r.clock k else (clear r s).tried k := rfl
theorem sends_step (E : Js.Engine) (s : St) (r : Round) (k : Nat) :
    (step E s r).sends k = if k ∈ pays E s r then (if s.sends k = 0 ∧ r.makes k ≠ none then r.first k else s.sends k) + 1 else if (step E s r).tried k ≠ 0 then s.sends k else 0 := by
  have e : KEPT = true := rfl
  show (if k ∈ pays E s r then (if s.sends k = 0 ∧ r.makes k ≠ none then r.first k else s.sends k) + 1 else if KEPT = true ∧ (step E s r).tried k ≠ 0 then s.sends k else 0) = _
  simp only [e, true_and]

/-- what was sent was tried -/
def Known (s : St) : Prop := ∀ k, s.sends k ≠ 0 → s.tried k ≠ 0

theorem known {E : Js.Engine} {s : St} {rs : Nat → Round} (h : Ticks s rs) (start : Known s) : ∀ n, Known (after E s rs n)
  | 0 => start
  | n + 1 => fun k hk => by
    show (step E (after E s rs n) (rs n)).tried k ≠ 0
    change (step E (after E s rs n) (rs n)).sends k ≠ 0 at hk
    rw [sends_step] at hk
    split at hk
    · rename_i p
      rw [tried_step, ite_eq_left (.inr p)]
      have := ticks (E := E) h n k k; omega
    · split at hk
      · assumption
      · exact absurd rfl hk

/-- while its fees wait, the count goes on by one with each payout and not otherwise -/
theorem count {E : Js.Engine} {s : St} {r : Round} {x : Nat} (clock : 0 < r.clock x) (kn : Known s) (w : x ∈ r.waits) (own : r.makes x = none) :
    (step E s r).sends x = s.sends x + if x ∈ pays E s r then 1 else 0 := by
  rw [sends_step]
  by_cases p : x ∈ pays E s r
  · simp [p, own]
  · simp only [ite_eq_right p, Nat.add_zero]
    by_cases z : s.sends x = 0
    · simp [z]
    · rw [ite_eq_left]
      rw [tried_step]
      split
      · omega
      · have : (clear r s).tried x = s.tried x := by simp [clear, w]
        rw [this]; exact kn x z

/-- a count that goes up by steps of one passes every number -/
theorem passes (f : Nat → Nat) (c t : Nat) : ∀ m, (∀ n, t ≤ n → n < t + m → f (n + 1) ≤ f n + 1) → f t ≤ c → c < f (t + m) →
    ∃ n, t ≤ n ∧ n < t + m ∧ f n = c ∧ f (n + 1) = c + 1
  | 0, _, a, b => by simp at b; omega
  | m + 1, h, a, b => by
    by_cases q : c < f (t + m)
    · obtain ⟨n, x, y, z⟩ := passes f c t m (fun n a b => h n a (by omega)) a q
      exact ⟨n, x, by omega, z⟩
    · have := h (t + m) (by omega) (by omega)
      have e : f (t + (m + 1)) = f (t + m + 1) := rfl
      exact ⟨t + m, by omega, by omega, by omega, by omega⟩

/-- among `m` numbers one after the other is one with each remainder -/
theorem remainder (a m g : Nat) (h : g < m) : ∃ c, a ≤ c ∧ c < a + m ∧ c % m = g := by
  have e := Nat.div_add_mod a m
  have lt := Nat.mod_lt a (Nat.lt_of_le_of_lt (Nat.zero_le g) h)
  by_cases q : a % m ≤ g
  · refine ⟨m * (a / m) + g, by omega, by omega, ?_⟩
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  · have e' : m * (a / m + 1) = m * (a / m) + m := Nat.mul_succ _ _
    refine ⟨m * (a / m + 1) + g, by omega, by omega, ?_⟩
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h]

theorem nobody_waits_for_ever : NobodyWaitsForEver := by
  intro E all s rs x nodes good t tick among start lt own works due
  let f := fun n => (after E s rs n).sends x
  have one : ∀ n, t ≤ n → n ≤ t + nodes * (turn all + 1) → f (n + 1) = f n + if x ∈ pays E (after E s rs n) (rs n) then 1 else 0 := fun n a b =>
    count (by have := ticks (E := E) tick n x x; omega) (known tick start n) (due n a b).1 (own n)
  have grows : ∀ m, m ≤ nodes → f t + m ≤ f (t + m * (turn all + 1)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h := ih (by omega)
      have room : (m + 1) * (turn all + 1) ≤ nodes * (turn all + 1) := Nat.mul_le_mul_right _ hm
      have e : (m + 1) * (turn all + 1) = m * (turn all + 1) + (turn all + 1) := Nat.succ_mul _ _
      obtain ⟨n, a, b, p⟩ := each_has_its_turn E all s rs x (t + m * (turn all + 1)) tick among fun n a b => due n (by omega) (by omega)
      have p := (a_place_is_a_payout E _ _ _ p).1 (own n)
      have mono : ∀ j i, t ≤ i → i + j ≤ t + nodes * (turn all + 1) → f i ≤ f (i + j) := by
        intro j
        induction j with
        | zero => intro i _ _; exact Nat.le_refl _
        | succ j ih =>
          intro i a b
          have h1 := ih i a (by omega)
          have h2 := one (i + j) (by omega) (by omega)
          have e : f (i + (j + 1)) = f (i + j + 1) := rfl
          omega
      have up := one n (by omega) (by omega)
      rw [ite_eq_left p] at up
      have l := mono (n - (t + m * (turn all + 1))) (t + m * (turn all + 1)) (by omega) (by omega)
      have u := mono (t + (m + 1) * (turn all + 1) - (n + 1)) (n + 1) (by omega) (by omega)
      rw [show t + m * (turn all + 1) + (n - (t + m * (turn all + 1))) = n by omega] at l
      rw [show n + 1 + (t + (m + 1) * (turn all + 1) - (n + 1)) = t + (m + 1) * (turn all + 1) by omega] at u
      omega
  obtain ⟨c, a, b, e⟩ := remainder (f t) nodes good lt
  obtain ⟨n, h1, h2, h3, h4⟩ := passes f c t (nodes * (turn all + 1)) (fun n a b => by have := one n a (by omega); split at this <;> omega) a (Nat.lt_of_lt_of_le b (grows nodes (Nat.le_refl _)))
  have p : x ∈ pays E (after E s rs n) (rs n) := by
    apply Classical.byContradiction
    intro no
    have := one n h1 (by omega)
    rw [ite_eq_right no] at this; omega
  have there := (due (n + 1) (by omega) (by omega)).1
  exact works n p (by show f n % nodes = good; rw [h3, e]) there

end Turns
#print axioms Turns.who_is_gone_leaves_the_line
#print axioms Turns.each_has_its_turn
#print axioms Turns.a_place_is_a_payout
#print axioms Turns.nobody_waits_for_ever
