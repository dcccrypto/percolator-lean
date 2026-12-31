import Faucet.Claim
set_option autoImplicit false
namespace Faucet
open Awaitproof

/-! ## What always holds, and why each piece of code keeps it -/

/-- every grant has tickets with numbers below the limits -/
def Fine (o : Options) (g : Grant) : Prop := ∃ s, g.slot = some s ∧ Allowed o (.slot s)

/-- all of them do, and no two need the same ticket -/
def Good (o : Options) (s : Chain) : Prop := (∀ g ∈ s, Fine o g) ∧ s.Pairwise (fun a b => ¬ clashAfter a b)

abbrev G (o : Options) (s : Chain) (_ : Hold Unit) : Prop := Good o s

/-- started when all is good, all is good whenever others can run, and at the end -/
def Keeps (o : Options) {α : Type} (p : P α) : Prop := ∀ s r, G o s r → wp (G o) p (fun _ => G o) s r

section
variable {o : Options} {α β : Type}

theorem keeps_ret (a : α) : Keeps o (.ret a) := fun _ _ h => h
theorem keeps_throw (e : Err) : Keeps o (.throw e : P α) := fun _ _ h => h

theorem keeps_bind {p : P α} {f : α → P β} (hp : Keeps o p) (hf : ∀ a, Keeps o (f a)) : Keeps o (p.bind f) := fun s r h =>
  wp_bind _ (wp_mono _ (fun x s r g => by cases x with | ok a => exact hf a s r g | err e => exact g) (hp s r h))

theorem keeps_catch {p : P α} {f : Err → P α} (hp : Keeps o p) (hf : ∀ e, Keeps o (f e)) : Keeps o (p.catch_ f) := fun s r h =>
  wp_catch _ (wp_mono _ (fun x s r g => by cases x with | ok a => exact g | err e => exact hf e s r g) (hp s r h))

theorem keeps_any {γ : Type} {A : γ → Prop} {k : γ → P α} (hk : ∀ b, A b → Keeps o (k b)) : Keeps o (.any γ A k) :=
  fun s r h b hb => hk b hb s r h

theorem keeps_wait {γ : Type} {k : γ → P α} (hk : ∀ b, Keeps o (k b)) : Keeps o (.await γ (fun s _ s' => s' = s) k) := by
  intro s r h b s' e
  subst e
  exact ⟨Hold.none, Hold.none_nonneg, h, fun s₂ r₂ g => hk b s₂ _ g⟩

theorem keeps_tick : Keeps o Prog.tick := keeps_wait fun _ => keeps_ret _

theorem keeps_awaitAny : Keeps o (Prog.awaitAny α) := keeps_wait fun x => by
  cases x with
  | ok b => exact keeps_ret _
  | err e => exact keeps_throw _
theorem keeps_run : Keeps o (Prog.run α) := keeps_any fun x _ => by
  cases x with
  | ok b => exact keeps_ret _
  | err e => exact keeps_throw _
theorem keeps_anyOf : Keeps o (Prog.anyOf α) := keeps_any fun _ _ => keeps_ret _

theorem keeps_flow {p : P (Flow α)} {q : P α} (hp : Keeps o p) (hq : Keeps o q) : Keeps o (p.orElse q) :=
  keeps_bind hp fun | .done _ => keeps_ret _ | .next => hq

theorem keeps_join {p : P α} (hp : Keeps o p) : Keeps o p.join :=
  keeps_bind (keeps_catch hp fun _ => keeps_bind keeps_tick fun _ => keeps_throw _) fun _ => keeps_bind keeps_tick fun _ => keeps_ret _

theorem keeps_if {c : Prop} [Decidable c] {p q : P α} (hp : c → Keeps o p) (hq : ¬ c → Keeps o q) : Keeps o (if c then p else q) := by
  split
  · exact hp ‹_›
  · exact hq ‹_›

/-- the sending, where a `null` never gets -/
theorem keeps_send (w : String) (v : Val) (ok : Allowed o v) (there : v.truthy = true) : Keeps o (sendAfter w v) := by
  cases v with
  | undefined => simp [Val.truthy] at there
  | none => simp [Val.truthy] at there
  | word => exact keeps_awaitAny
  | slot t =>
    refine fun s r h => ⟨?_, keeps_awaitAny s r h⟩
    intro s r h _ s' e
    refine ⟨Hold.none, Hold.none_nonneg, ?_, fun _ _ g => g⟩
    rcases e with e | ⟨free, e⟩ <;> subst e
    · exact h
    · refine ⟨fun g hg => ?_, List.pairwise_cons.2 ⟨free, h.2⟩⟩
      rcases List.mem_cons.1 hg with rfl | hg
      · exact ⟨t, rfl, ok⟩
      · exact h.1 g hg
end

/-- what `read` gives back is what `takeSlot` can give back -/
theorem read_bind {o : Options} {β : Type} {f : Val → P β} (hf : ∀ v, Allowed o v → Keeps o (f v)) :
    Keeps o ((Prog.join (After.read o)).bind f) :=
  keeps_wait fun _ => keeps_any fun v hv => keeps_wait fun _ => hf v hv


/-- one line of the translated text after another -/
macro "keep" : tactic => `(tactic| repeat' first
  | exact keeps_run | exact keeps_awaitAny | exact keeps_anyOf | exact keeps_ret _ | exact keeps_throw _
  | exact keeps_send _ _ (by assumption) (by simp_all)
  | refine keeps_flow ?_ ?_ | refine keeps_catch ?_ fun _ => ?_
  | refine read_bind fun _ _ => ?_
  | refine keeps_if (fun _ => ?_) (fun _ => ?_)
  | refine keeps_bind ?_ fun _ => ?_)

theorem keeps_one (o : Options) : Keeps o (After.one o) := by unfold After.one; keep

theorem keeps_request (o : Options) : Keeps o (After.request o) :=
  keeps_bind (keeps_join (keeps_one o)) fun _ => keeps_ret _

theorem good (o : Options) {w} (h : Reach (After.request o) ⟨[], []⟩ w) : Good o w.state :=
  (always (G o) (fun _ _ _ _ g => g) (keeps_request o) ⟨by simp, .nil⟩ h).choose_spec.2

/-! ## Counting -/

theorem few (m : Nat) : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, x < m) → l.length ≤ m := by
  induction m with
  | zero => intro l _ h; cases l with | nil => simp | cons a t => exact absurd (h a (by simp)) (by omega)
  | succ m ih =>
    intro l d h
    have := ih (l.erase m) (d.erase m) fun x hx => by
      have := (d.mem_erase_iff).1 hx; have := h x this.2; omega
    rw [List.length_erase] at this
    split at this <;> omega

/-- grants that `p` picks and that all have a different number below `m` are at most `m` -/
theorem count_le {p : Grant → Bool} (num : Grant → Nat) {m : Nat} {s : Chain} (low : ∀ g ∈ s, p g → num g < m)
    (other : s.Pairwise fun a b => p a → p b → num a ≠ num b) : s.countP p ≤ m := by
  have := few m ((s.filter p).map num)
    (List.pairwise_map.2 ((List.pairwise_filter).2 (other.imp fun h a b => h a b)))
    (by simp only [List.mem_map, List.mem_filter]; rintro _ ⟨g, ⟨a, b⟩, rfl⟩; exact low g a b)
  simpa [List.countP_eq_length_filter] using this

/-- **The repaired faucet keeps its limits.** -/
theorem after_limits_hold (o : Options) : LimitsHold o (After.request o) := by
  intro w h
  obtain ⟨fine, apart⟩ := good o h
  refine ⟨fun who d => ?_, fun who d => ?_, fun h => ?_, ?_⟩
  · refine count_le (fun _ => 0) (fun _ _ _ => by omega) (apart.imp ?_)
    rintro ⟨w₁, _ | s⟩ ⟨w₂, _ | t⟩ no a b <;> simp_all [ofWallet, clashAfter]
  · refine count_le (fun g => ((g.slot.bind (·.caller)).map (·.2)).getD 0) ?_ (apart.imp ?_)
    · rintro ⟨w, s⟩ hg a
      obtain ⟨s, rfl, low⟩ := fine _ hg
      rcases s with ⟨day, hour, n, _ | ⟨c, i⟩⟩ <;> simp_all [ofAddress, Allowed]
    · rintro ⟨w₁, _ | ⟨d₁, h₁, n₁, _ | ⟨c₁, i₁⟩⟩⟩ ⟨w₂, _ | ⟨d₂, h₂, n₂, _ | ⟨c₂, i₂⟩⟩⟩ no a b <;>
        simp only [ofAddress, Option.any_none, Option.any_some, Bool.and_false, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at a b
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := And.intro a b
      intro (e : i₁ = i₂)
      exact no ⟨_, _, rfl, rfl, .inl (.inr ⟨_, i₁, rfl, by rw [e], rfl⟩)⟩
  · refine count_le (fun g => (g.slot.map (·.n)).getD 0) ?_ (apart.imp ?_)
    · rintro ⟨w, s⟩ hg a
      obtain ⟨s, rfl, low⟩ := fine _ hg
      simp_all [Allowed]
    · rintro ⟨w₁, _ | s⟩ ⟨w₂, _ | t⟩ no a b <;> simp_all [ofHour, clashAfter, Slot.meets]
  · refine List.countP_eq_zero.2 fun g hg => ?_
    obtain ⟨s, e, _⟩ := fine g hg
    simp [uncounted, e]

end Faucet
#print axioms Faucet.after_limits_hold
