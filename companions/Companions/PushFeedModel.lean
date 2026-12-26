/-
  Companions.PushFeedModel: pure Nat model of the PushFeed aggregation (design lane pushfeed-design, 22 Dec 2026; copied unchanged
  except the namespace). Not part of the ELF. The program's UInt64 aggregation is linked to `aggregate` in Companions.PushFeedVerify. `honest` is a ghost field: it exists only in the model, to state what a
  compromised pusher can do. Everything else mirrors SPEC.md §4 (Post) and §5 (Aggregate).
-/
namespace Companions.PushFeedModel

def MAX_PRICE : Nat := 1_000_000_000_000
def BPS : Nat := 10_000

structure Post where
  price    : Nat
  conf     : Nat
  pubTime  : Nat   -- unix seconds claimed by the pusher
  postSlot : Nat   -- Clock.slot when the post landed
  gen      : Nat   -- key generation the post was made under
  honest   : Bool  -- GHOST: not stored on chain
  deriving Repr

structure KeyEnt where
  live       : Bool  -- registered and not removed
  activeFrom : Nat   -- slot from which an added key counts (add delay)
  gen        : Nat   -- bumped on every add / remove of this index
  deriving Repr

structure Params where
  k           : Nat
  bandBps     : Nat
  confCapBps  : Nat   -- per-post cap: a post counts only if conf·1e4 ≤ confCapBps·price (review H3)
  maxAgeSlots : Nat
  maxAgeSecs  : Nat
  deriving Repr

structure Now where
  slot : Nat
  ts   : Nat

/-- A post counts toward the quorum: live, activated key of the same generation; landed no later than now and at most
    `maxAgeSlots` ago; claimed time at most `maxAgeSecs` old; price in Core's range. -/
def counts (p : Params) (now : Now) (ke : KeyEnt) (s : Post) : Bool :=
  ke.live && decide (ke.activeFrom ≤ now.slot) && decide (s.gen = ke.gen) &&
  decide (s.postSlot ≤ now.slot) && decide (now.slot - s.postSlot ≤ p.maxAgeSlots) &&
  decide (now.ts ≤ s.pubTime + p.maxAgeSecs) && decide (0 < s.price) && decide (s.price ≤ MAX_PRICE) &&
  decide (s.conf * BPS ≤ p.confCapBps * s.price)

def freshPosts (p : Params) (now : Now) (keys : List KeyEnt) (posts : List Post) : List Post :=
  ((keys.zip posts).filter (fun kp => counts p now kp.1 kp.2)).map Prod.snd

def cntLe (xs : List Nat) (v : Nat) : Nat := (xs.filter (fun x => decide (x ≤ v))).length
def cntGe (xs : List Nat) (v : Nat) : Nat := (xs.filter (fun x => decide (v ≤ x))).length
def midIdx (n : Nat) : Nat := (n - 1) / 2

/-- `m` is a lower median of `xs`: an element with at least `j+1` elements `≤ m` and at least `n-j` elements `≥ m`,
    `j = (n-1)/2`. -/
def IsLowerMedian (xs : List Nat) (m : Nat) : Prop :=
  m ∈ xs ∧ midIdx xs.length + 1 ≤ cntLe xs m ∧ xs.length - midIdx xs.length ≤ cntGe xs m

def minOf : List Nat → Nat
  | [] => 0
  | x :: r => r.foldl min x

/-- On-chain selection (O(N²), N ≤ 8): the least element with at least `j+1` elements at or below it. -/
def lowerMedian (xs : List Nat) : Nat :=
  minOf (xs.filter (fun v => decide (midIdx xs.length + 1 ≤ cntLe xs v)))

/-- The `k`-th newest slot: the least element with at least `length - k + 1` elements at or below it. -/
def kthNewest (k : Nat) (xs : List Nat) : Nat :=
  minOf (xs.filter (fun v => decide (xs.length - k + 1 ≤ cntLe xs v)))

def distN (a b : Nat) : Nat := if a ≤ b then b - a else a - b
def within (bandBps m x : Nat) : Bool := decide (distN x m * BPS ≤ bandBps * m)

def maxOf : List Nat → Nat
  | [] => 0
  | x :: r => r.foldl max x

/-- Aggregate: quorum of fresh posts, lower median `m` of their prices, agreement set `A` (posts within `bandBps` of `m`)
    must also reach the quorum. Output `(price, conf, publishSlot)` for Toly's Custom FEED record.
    v2 (review H3, M7): `conf` is the lower median of A's confs (no spread term); `publishSlot = max prevSlot (the k-th newest postSlot of A)`:
    `k` keys agreed on the price in posts at least that new, and an old post beside them does not make it older. -/
def aggregate (p : Params) (now : Now) (keys : List KeyEnt) (posts : List Post) (prevSlot : Nat := 0) :
    Option (Nat × Nat × Nat) :=
  let F := freshPosts p now keys posts
  if F.length < p.k ∨ p.k = 0 then none else
  let m := lowerMedian (F.map (·.price))
  let A := F.filter (fun s => within p.bandBps m s.price)
  if A.length < p.k then none else
  some (m, lowerMedian (A.map (·.conf)), max prevSlot (kthNewest p.k (A.map (·.postSlot))))

/-! ## Promises. Every theorem in this file is proved (no `sorry`; `lean PushFeedModel.lean` exit 0, axioms standard).
    Handler-level promises (PF4-PF9, refinement `aggU_eq`) are listed in SPEC.md §8 as build-plan items. -/

theorem cnt_filter_le (xs : List Nat) (P : Nat → Bool) : (xs.filter P).length ≤ xs.length :=
  List.length_filter_le _ _

/-- PF-MAJ (counting core): a lower median of `H ++ C` with `2|C| < |H|+|C|` has an honest element at or below it
    and one at or above it. -/
theorem median_honest_bracket (H C : List Nat) (m : Nat) (hm : IsLowerMedian (H ++ C) m)
    (hmaj : 2 * C.length < (H ++ C).length) :
    (∃ h ∈ H, h ≤ m) ∧ (∃ h ∈ H, m ≤ h) := by
  obtain ⟨_, hle, hge⟩ := hm
  have hn : (H ++ C).length = H.length + C.length := List.length_append
  have hC1 : cntLe C m ≤ C.length := cnt_filter_le _ _
  have hC2 : cntGe C m ≤ C.length := cnt_filter_le _ _
  have hsplitLe : cntLe (H ++ C) m = cntLe H m + cntLe C m := by
    unfold cntLe; rw [List.filter_append, List.length_append]
  have hsplitGe : cntGe (H ++ C) m = cntGe H m + cntGe C m := by
    unfold cntGe; rw [List.filter_append, List.length_append]
  unfold midIdx at hle hge
  constructor
  · have hpos : 0 < cntLe H m := by omega
    unfold cntLe at hpos
    obtain ⟨h, hh⟩ := List.exists_mem_of_length_pos hpos
    rw [List.mem_filter] at hh
    exact ⟨h, hh.1, by simpa using hh.2⟩
  · have hpos : 0 < cntGe H m := by omega
    unfold cntGe at hpos
    obtain ⟨h, hh⟩ := List.exists_mem_of_length_pos hpos
    rw [List.mem_filter] at hh
    exact ⟨h, hh.1, by simpa using hh.2⟩

theorem foldl_min_le (r : List Nat) (a : Nat) : r.foldl min a ≤ a ∧ ∀ s ∈ r, r.foldl min a ≤ s := by
  induction r generalizing a with
  | nil => simp
  | cons x r ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (min a x)
    refine ⟨by omega, ?_⟩
    rintro s (rfl | hs)
    · omega
    · exact h2 s hs

theorem foldl_min_mem (r : List Nat) (a : Nat) : r.foldl min a = a ∨ r.foldl min a ∈ r := by
  induction r generalizing a with
  | nil => simp
  | cons x r ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (min a x) with h | h
    · rw [h]; rcases Nat.le_total a x with hx | hx
      · left; exact Nat.min_eq_left hx
      · right; left; exact Nat.min_eq_right hx
    · right; right; exact h

theorem minOf_mem (xs : List Nat) (h : xs ≠ []) : minOf xs ∈ xs := by
  cases xs with
  | nil => exact absurd rfl h
  | cons x r =>
    show r.foldl min x ∈ x :: r
    rcases foldl_min_mem r x with h' | h'
    · rw [h']; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ h'

theorem minOf_le (xs : List Nat) (s : Nat) (hs : s ∈ xs) : minOf xs ≤ s := by
  cases xs with
  | nil => simp at hs
  | cons x r =>
    show r.foldl min x ≤ s
    obtain ⟨h1, h2⟩ := foldl_min_le r x
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h1
    · exact h2 s hs

theorem filter_len_mono (xs : List Nat) (p q : Nat → Bool) (h : ∀ x ∈ xs, p x = true → q x = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a List.mem_cons_self
    simp only [List.filter_cons]
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

theorem exists_max (xs : List Nat) (h : xs ≠ []) : ∃ v ∈ xs, ∀ x ∈ xs, x ≤ v := by
  induction xs with
  | nil => exact absurd rfl h
  | cons a r ih =>
    cases r with
    | nil => exact ⟨a, List.mem_cons_self, fun x hx => by simp at hx; omega⟩
    | cons b r' =>
      obtain ⟨v, hv, hvm⟩ := ih (by simp)
      rcases Nat.le_total a v with hav | hva
      · exact ⟨v, List.mem_cons_of_mem _ hv, fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hav
          · exact hvm x hx⟩
      · exact ⟨a, List.mem_cons_self, fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Nat.le_refl _
          · exact Nat.le_trans (hvm x hx) hva⟩

/-- A lower median does not depend on the order of the posts. -/
theorem isLowerMedian_perm {xs ys : List Nat} {m : Nat} (h : IsLowerMedian xs m) (hp : xs.Perm ys) :
    IsLowerMedian ys m := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨hp.mem_iff.mp h1, ?_, ?_⟩
  · unfold cntLe; rw [← (hp.filter _).length_eq, ← hp.length_eq]; exact h2
  · unfold cntGe; rw [← (hp.filter _).length_eq, ← hp.length_eq]; exact h3

/-- PF-MED (selection meets spec): the O(N²) selection returns a lower median. -/
theorem lowerMedian_spec (xs : List Nat) (h : xs ≠ []) : IsLowerMedian xs (lowerMedian xs) := by
  generalize hj : midIdx xs.length = j
  have hjn : j + 1 ≤ xs.length := by
    have : 0 < xs.length := List.length_pos_iff.mpr h
    rw [← hj]; unfold midIdx; omega
  -- S is nonempty: the maximum of xs is in it
  obtain ⟨v, hv, hvmax⟩ := exists_max xs h
  have hvS : v ∈ xs.filter (fun w => decide (j + 1 ≤ cntLe xs w)) := by
    rw [List.mem_filter]; refine ⟨hv, ?_⟩
    have : cntLe xs v = xs.length := by
      unfold cntLe; rw [List.filter_eq_self.mpr (fun x hx => by simpa using hvmax x hx)]
    simp [this, hjn]
  have hSne : xs.filter (fun w => decide (j + 1 ≤ cntLe xs w)) ≠ [] := List.ne_nil_of_mem hvS
  have hmS := minOf_mem _ hSne
  have hmin := fun s hs => minOf_le (xs.filter (fun w => decide (j + 1 ≤ cntLe xs w))) s hs
  unfold lowerMedian; rw [hj]
  generalize hm : minOf (xs.filter (fun w => decide (j + 1 ≤ cntLe xs w))) = m at hmS hmin
  rw [List.mem_filter] at hmS
  obtain ⟨hmx, hmc⟩ := hmS
  simp only [decide_eq_true_eq] at hmc
  unfold IsLowerMedian; rw [hj]
  refine ⟨hmx, hmc, ?_⟩
  -- elements below m number at most j
  have hlt : (xs.filter (fun x => !decide (m ≤ x))).length ≤ j := by
    apply Classical.byContradiction
    intro hc
    have hpos : 0 < (xs.filter (fun x => !decide (m ≤ x))).length := by omega
    have hLne : xs.filter (fun x => !decide (m ≤ x)) ≠ [] := List.ne_nil_of_length_pos hpos
    obtain ⟨u, hu, humax⟩ := exists_max _ hLne
    rw [List.mem_filter] at hu
    have hum : u < m := by simpa using hu.2
    have hcnt : (xs.filter (fun x => !decide (m ≤ x))).length ≤ cntLe xs u := by
      unfold cntLe
      exact filter_len_mono xs _ _ (fun x hx hp => by
        have : x ∈ xs.filter (fun x => !decide (m ≤ x)) := List.mem_filter.mpr ⟨hx, hp⟩
        exact decide_eq_true (humax x this))
    have huS : u ∈ xs.filter (fun w => decide (j + 1 ≤ cntLe xs w)) := by
      rw [List.mem_filter]; exact ⟨hu.1, by simp; omega⟩
    have := hmin u huS
    omega
  have hpart := (List.filter_append_perm (fun x => decide (m ≤ x)) xs).length_eq
  rw [List.length_append] at hpart
  unfold cntGe
  omega

/-- PF1 (quorum): an aggregate exists only with at least `k ≥ 1` fresh counted posts and at least `k` of them in the band. -/
theorem agg_needs_quorum (p : Params) (now : Now) (keys : List KeyEnt) (posts : List Post) (r : Nat × Nat × Nat)
    (h : aggregate p now keys posts = some r) :
    1 ≤ p.k ∧ p.k ≤ (freshPosts p now keys posts).length ∧
    p.k ≤ ((freshPosts p now keys posts).filter
      (fun s => within p.bandBps (lowerMedian ((freshPosts p now keys posts).map (·.price))) s.price)).length := by
  unfold aggregate at h
  simp only at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · rename_i h2
      refine ⟨by omega, by omega, by omega⟩

/-- PF2 (one compromised minority cannot leave the honest range): if compromised fresh posts are a strict minority of the
    fresh posts, the aggregate price lies between two honest fresh prices. -/
theorem agg_in_honest_range (p : Params) (now : Now) (keys : List KeyEnt) (posts : List Post) (m c s : Nat)
    (h : aggregate p now keys posts = some (m, c, s))
    (hmin : 2 * ((freshPosts p now keys posts).filter (fun x => !x.honest)).length
            < (freshPosts p now keys posts).length) :
    (∃ x ∈ freshPosts p now keys posts, x.honest ∧ x.price ≤ m) ∧
    (∃ x ∈ freshPosts p now keys posts, x.honest ∧ m ≤ x.price) := by
  have hm : m = lowerMedian ((freshPosts p now keys posts).map (·.price)) ∧ 1 ≤ (freshPosts p now keys posts).length := by
    unfold aggregate at h; simp only at h
    split at h
    · cases h
    · rename_i h1
      split at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨h.1.symm, by omega⟩
  obtain ⟨hm, hlen⟩ := hm
  generalize hF : freshPosts p now keys posts = F at *
  let H := (F.filter (fun x => x.honest)).map (·.price)
  let C := (F.filter (fun x => !x.honest)).map (·.price)
  have hperm : (F.map (·.price)).Perm (H ++ C) := by
    rw [← List.map_append]
    exact (List.filter_append_perm (fun x => x.honest) F).symm.map _
  have hne : F.map (·.price) ≠ [] := by
    intro he; rw [List.map_eq_nil_iff] at he; subst he; simp at hlen
  have hmed : IsLowerMedian (H ++ C) m := by
    rw [hm]; exact isLowerMedian_perm (lowerMedian_spec _ hne) hperm
  have hlenHC : (H ++ C).length = F.length := by
    rw [← hperm.length_eq]; simp
  have hmaj : 2 * C.length < (H ++ C).length := by
    rw [hlenHC]; simpa [C] using hmin
  obtain ⟨⟨a, ha, hal⟩, ⟨b, hb, hbl⟩⟩ := median_honest_bracket H C m hmed hmaj
  simp only [H, List.mem_map, List.mem_filter] at ha hb
  obtain ⟨x, ⟨hxF, hxh⟩, rfl⟩ := ha
  obtain ⟨y, ⟨hyF, hyh⟩, rfl⟩ := hb
  exact ⟨⟨x, hxF, hxh, hal⟩, ⟨y, hyF, hyh, hbl⟩⟩

/-- PF3 (fewer than k compromised keys: bounded by the band): if fewer than `k` fresh posts are compromised, some honest
    fresh post is within `bandBps` of the aggregate price. -/
theorem agg_near_honest (p : Params) (now : Now) (keys : List KeyEnt) (posts : List Post) (m c s : Nat)
    (h : aggregate p now keys posts = some (m, c, s))
    (hf : ((freshPosts p now keys posts).filter (fun x => !x.honest)).length < p.k) :
    ∃ x ∈ freshPosts p now keys posts, x.honest ∧ distN x.price m * BPS ≤ p.bandBps * m := by
  unfold aggregate at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hA
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hm, -, -⟩ := h
      subst hm
      -- A has ≥ k elements; at most < k of F are dishonest, so A has an honest element.
      generalize hF : freshPosts p now keys posts = F at *
      generalize hmed : lowerMedian (F.map (·.price)) = med at *
      have hAk : p.k ≤ (F.filter (fun s => within p.bandBps med s.price)).length := by omega
      have key : ∃ x ∈ F.filter (fun s => within p.bandBps med s.price), x.honest = true := by
        apply Classical.byContradiction
        intro hno
        have h1 : (F.filter (fun s => within p.bandBps med s.price)).filter (fun x => !x.honest)
                  = F.filter (fun s => within p.bandBps med s.price) := by
          apply List.filter_eq_self.mpr
          intro x hx
          cases hh : x.honest
          · rfl
          · exact absurd ⟨x, hx, hh⟩ hno
        have h2 : (F.filter (fun s => within p.bandBps med s.price)).filter (fun x => !x.honest)
                  = (F.filter (fun x => !x.honest)).filter (fun s => within p.bandBps med s.price) := by
          rw [List.filter_filter, List.filter_filter]
          congr 1; funext x; exact Bool.and_comm _ _
        have hsub : (F.filter (fun s => within p.bandBps med s.price)).length
                    ≤ (F.filter (fun x => !x.honest)).length := by
          rw [← h1, h2]; exact List.length_filter_le _ _
        omega
      obtain ⟨x, hx, hxh⟩ := key
      rw [List.mem_filter] at hx
      refine ⟨x, hx.1, hxh, ?_⟩
      have := hx.2
      unfold within at this
      simpa using this

/-- Every fresh post came from a live, activated key of the same generation and has a price in Core's range. -/
theorem mem_freshPosts (p : Params) (now : Now) (keys : List KeyEnt) (posts : List Post) (x : Post)
    (hx : x ∈ freshPosts p now keys posts) :
    ∃ ke, ke ∈ keys ∧ ke.live = true ∧ ke.activeFrom ≤ now.slot ∧ x.gen = ke.gen ∧
      x.postSlot ≤ now.slot ∧ now.slot - x.postSlot ≤ p.maxAgeSlots ∧ now.ts ≤ x.pubTime + p.maxAgeSecs ∧
      0 < x.price ∧ x.price ≤ MAX_PRICE ∧ x.conf * BPS ≤ p.confCapBps * x.price := by
  unfold freshPosts at hx
  rw [List.mem_map] at hx
  obtain ⟨⟨ke, y⟩, hkp, rfl⟩ := hx
  rw [List.mem_filter] at hkp
  obtain ⟨hz, hc⟩ := hkp
  unfold counts at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hc
  exact ⟨ke, (List.of_mem_zip hz).1, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- PF7 (range): the aggregate price is one of the fresh posted prices, so `0 < price ≤ MAX_PRICE` (Toly's Custom-branch
    check `price > 0 && price <= MAX_PRICE`, OracleAdapter.lean:388, always passes on a written record). -/
theorem agg_price_posted (p : Params) (now : Now) (keys : List KeyEnt) (posts : List Post) (m c s : Nat)
    (h : aggregate p now keys posts = some (m, c, s)) :
    ∃ x ∈ freshPosts p now keys posts, x.price = m ∧ 0 < m ∧ m ≤ MAX_PRICE := by
  unfold aggregate at h; simp only at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hm, -, -⟩ := h
      generalize hF : freshPosts p now keys posts = F at *
      have hne : F.map (·.price) ≠ [] := by
        intro he; rw [List.map_eq_nil_iff] at he; subst he; simp at h1
      have hmem := (lowerMedian_spec _ hne).1
      rw [hm, List.mem_map] at hmem
      obtain ⟨x, hxF, hxp⟩ := hmem
      have := mem_freshPosts p now keys posts x (hF ▸ hxF)
      obtain ⟨_, _, _, _, _, _, _, _, hp0, hpm, _⟩ := this
      exact ⟨x, hxF, hxp, hxp ▸ hp0, hxp ▸ hpm⟩

/-- PF6 (removal is immediate): a post whose key entry is not live, or whose generation differs from the entry's,
    never counts, whatever it contains. -/
theorem removed_key_ignored (p : Params) (now : Now) (ke : KeyEnt) (x : Post)
    (h : ke.live = false ∨ x.gen ≠ ke.gen) : counts p now ke x = false := by
  unfold counts
  rcases h with h | h
  · simp [h]
  · simp [h]

/-- PF8 (no quorum, no write): with fewer than `k` fresh posts there is no aggregate, so the FEED record is not
    written and its `publishSlot` ages (liveness then follows the existing stale rules). -/
theorem no_quorum_no_aggregate (p : Params) (now : Now) (keys : List KeyEnt) (posts : List Post)
    (h : (freshPosts p now keys posts).length < p.k) : aggregate p now keys posts = none := by
  unfold aggregate; simp only
  simp [h]

/-- Shape of a successful aggregate, for the proofs below. -/
theorem agg_some_shape (p : Params) (now : Now) (keys : List KeyEnt) (posts : List Post) (prevSlot m c s : Nat)
    (h : aggregate p now keys posts prevSlot = some (m, c, s)) :
    let F := freshPosts p now keys posts
    let A := F.filter (fun x => within p.bandBps m x.price)
    m = lowerMedian (F.map (·.price)) ∧ c = lowerMedian (A.map (·.conf)) ∧
    s = max prevSlot (kthNewest p.k (A.map (·.postSlot))) ∧ 1 ≤ p.k ∧ p.k ≤ A.length := by
  unfold aggregate at h; simp only at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · rename_i h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hm, hc, hs⟩ := h
      subst hm
      exact ⟨rfl, hc.symm, hs.symm, by omega, by omega⟩

/-- PF13 (conf bound, review H3): the published `conf` is one agreeing post's conf, so
    `conf · 1e8 ≤ confCapBps · (1e4 + bandBps) · price`, whoever posted. -/
theorem agg_conf_bound (p : Params) (now : Now) (keys : List KeyEnt) (posts : List Post) (prevSlot m c s : Nat)
    (h : aggregate p now keys posts prevSlot = some (m, c, s)) :
    c * BPS * BPS ≤ p.confCapBps * (BPS + p.bandBps) * m := by
  obtain ⟨_, hc, _, hk1, hkA⟩ := agg_some_shape p now keys posts prevSlot m c s h
  generalize hF : freshPosts p now keys posts = F at *
  generalize hA : F.filter (fun x => within p.bandBps m x.price) = A at *
  have hne : A.map (·.conf) ≠ [] := by
    intro he; rw [List.map_eq_nil_iff] at he; subst he; simp at hkA; omega
  have hmem := (lowerMedian_spec _ hne).1
  rw [← hc, List.mem_map] at hmem
  obtain ⟨x, hxA, hxc⟩ := hmem
  rw [← hA, List.mem_filter] at hxA
  obtain ⟨hxF, hxw⟩ := hxA
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hcap⟩ := mem_freshPosts p now keys posts x (hF ▸ hxF)
  unfold within distN at hxw
  have hband : x.price * BPS ≤ (BPS + p.bandBps) * m := by
    by_cases hle : x.price ≤ m
    · have : x.price * BPS ≤ m * BPS := Nat.mul_le_mul_right _ hle
      rw [Nat.add_mul]; rw [Nat.mul_comm BPS m]; omega
    · simp [hle] at hxw
      have hd : (x.price - m) * BPS ≤ p.bandBps * m := hxw
      have hx : x.price = m + (x.price - m) := by omega
      rw [hx, Nat.add_mul, Nat.add_mul, Nat.mul_comm BPS m]
      have : (x.price - m) * BPS ≤ p.bandBps * m := hd
      omega
  rw [← hxc]
  calc x.conf * BPS * BPS ≤ p.confCapBps * x.price * BPS := Nat.mul_le_mul_right _ hcap
    _ = p.confCapBps * (x.price * BPS) := by rw [Nat.mul_assoc]
    _ ≤ p.confCapBps * ((BPS + p.bandBps) * m) := Nat.mul_le_mul_left _ hband
    _ = p.confCapBps * (BPS + p.bandBps) * m := by rw [Nat.mul_assoc]

/-- PF13b (relay wide-conf never fires on a written record): if the relay's `maxConfBps` satisfies
    `confCapBps · (1e4 + bandBps) ≤ maxConfBps · 1e4`, the relay's check `conf ≤ ⌊price · maxConfBps / 1e4⌋` (FR wideConf) passes. -/
theorem agg_conf_passes_relay (p : Params) (now : Now) (keys : List KeyEnt) (posts : List Post) (prevSlot m c s rcb : Nat)
    (h : aggregate p now keys posts prevSlot = some (m, c, s))
    (hr : p.confCapBps * (BPS + p.bandBps) ≤ rcb * BPS) : c ≤ m * rcb / BPS := by
  have h1 := agg_conf_bound p now keys posts prevSlot m c s h
  have h2 : p.confCapBps * (BPS + p.bandBps) * m ≤ rcb * BPS * m := Nat.mul_le_mul_right _ hr
  apply (Nat.le_div_iff_mul_le (by decide : 0 < BPS)).mpr
  have h3 : c * BPS * BPS ≤ m * rcb * BPS := by
    calc c * BPS * BPS ≤ rcb * BPS * m := Nat.le_trans h1 h2
      _ = m * rcb * BPS := by rw [Nat.mul_comm (rcb * BPS) m, Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right h3 (by decide : 0 < BPS)

/-- The `k`-th newest slot is one of the slots, and at least `k` of them are as new. -/
theorem kthNewest_spec (k : Nat) (xs : List Nat) (hk : 1 ≤ k) (hn : k ≤ xs.length) :
    kthNewest k xs ∈ xs ∧ k ≤ cntGe xs (kthNewest k xs) := by
  have h : xs ≠ [] := by intro he; subst he; simp at hn; omega
  generalize hj : xs.length - k = j
  have hjn : j + 1 ≤ xs.length := by omega
  obtain ⟨v, hv, hvmax⟩ := exists_max xs h
  have hvS : v ∈ xs.filter (fun w => decide (j + 1 ≤ cntLe xs w)) := by
    rw [List.mem_filter]; refine ⟨hv, ?_⟩
    have : cntLe xs v = xs.length := by
      unfold cntLe; rw [List.filter_eq_self.mpr (fun x hx => by simpa using hvmax x hx)]
    simp [this, hjn]
  have hSne : xs.filter (fun w => decide (j + 1 ≤ cntLe xs w)) ≠ [] := List.ne_nil_of_mem hvS
  have hmS := minOf_mem _ hSne
  have hmin := fun s hs => minOf_le (xs.filter (fun w => decide (j + 1 ≤ cntLe xs w))) s hs
  unfold kthNewest; rw [hj]
  generalize hm : minOf (xs.filter (fun w => decide (j + 1 ≤ cntLe xs w))) = m at hmS hmin
  rw [List.mem_filter] at hmS
  obtain ⟨hmx, _⟩ := hmS
  refine ⟨hmx, ?_⟩
  have hlt : (xs.filter (fun x => !decide (m ≤ x))).length ≤ j := by
    apply Classical.byContradiction
    intro hc
    have hpos : 0 < (xs.filter (fun x => !decide (m ≤ x))).length := by omega
    have hLne : xs.filter (fun x => !decide (m ≤ x)) ≠ [] := List.ne_nil_of_length_pos hpos
    obtain ⟨u, hu, humax⟩ := exists_max _ hLne
    rw [List.mem_filter] at hu
    have hum : u < m := by simpa using hu.2
    have hcnt : (xs.filter (fun x => !decide (m ≤ x))).length ≤ cntLe xs u := by
      unfold cntLe
      exact filter_len_mono xs _ _ (fun x hx hp => by
        have : x ∈ xs.filter (fun x => !decide (m ≤ x)) := List.mem_filter.mpr ⟨hx, hp⟩
        exact decide_eq_true (humax x this))
    have huS : u ∈ xs.filter (fun w => decide (j + 1 ≤ cntLe xs w)) := by
      rw [List.mem_filter]; exact ⟨hu.1, by simp; omega⟩
    have := hmin u huS
    omega
  have hpart := (List.filter_append_perm (fun x => decide (m ≤ x)) xs).length_eq
  rw [List.length_append] at hpart
  unfold cntGe
  omega

/-- If `k` of the slots are not older than `T`, the `k`-th newest is not older than `T`, whatever the others are. -/
theorem kthNewest_ge (k T : Nat) (xs : List Nat) (hk : 1 ≤ k) (hT : k ≤ cntGe xs T) : T ≤ kthNewest k xs := by
  have hn : k ≤ xs.length := Nat.le_trans hT (List.length_filter_le _ _)
  have h : xs ≠ [] := by intro he; subst he; simp at hn; omega
  obtain ⟨v, hv, hvmax⟩ := exists_max xs h
  have hvS : v ∈ xs.filter (fun w => decide (xs.length - k + 1 ≤ cntLe xs w)) := by
    rw [List.mem_filter]; refine ⟨hv, ?_⟩
    have : cntLe xs v = xs.length := by
      unfold cntLe; rw [List.filter_eq_self.mpr (fun x hx => by simpa using hvmax x hx)]
    simp only [this, decide_eq_true_eq]; omega
  have hmS := minOf_mem _ (List.ne_nil_of_mem hvS)
  unfold kthNewest
  generalize minOf (xs.filter (fun w => decide (xs.length - k + 1 ≤ cntLe xs w))) = m at hmS ⊢
  rw [List.mem_filter] at hmS
  have hc : xs.length - k + 1 ≤ cntLe xs m := by simpa using hmS.2
  apply Classical.byContradiction
  intro hlt
  have hpart := (List.filter_append_perm (fun x => decide (x ≤ m)) xs).length_eq
  rw [List.length_append] at hpart
  have hsub : cntGe xs T ≤ (xs.filter (fun x => !decide (x ≤ m))).length := by
    unfold cntGe
    exact filter_len_mono xs _ _ (fun x _ hp => by
      have : T ≤ x := by simpa using hp
      have : ¬ x ≤ m := by omega
      simpa using this)
  unfold cntLe at hc
  omega

/-- PF4 (publishSlot, review M7): the written `publishSlot` never goes below the previous one and never exceeds the
    current slot when the previous one did not. -/
theorem agg_slot_mono (p : Params) (now : Now) (keys : List KeyEnt) (posts : List Post) (prevSlot m c s : Nat)
    (h : aggregate p now keys posts prevSlot = some (m, c, s)) (hprev : prevSlot ≤ now.slot) :
    prevSlot ≤ s ∧ s ≤ now.slot := by
  obtain ⟨_, _, hs, hk1, hkA⟩ := agg_some_shape p now keys posts prevSlot m c s h
  generalize hF : freshPosts p now keys posts = F at *
  generalize hA : F.filter (fun x => within p.bandBps m x.price) = A at *
  have hmem := (kthNewest_spec p.k (A.map (·.postSlot)) hk1 (by rw [List.length_map]; exact hkA)).1
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hmem
  have hxF : x ∈ F := by rw [← hA] at hx; exact (List.mem_filter.mp hx).1
  obtain ⟨_, _, _, _, _, hxs, _⟩ := mem_freshPosts p now keys posts x (hF ▸ hxF)
  subst hs
  constructor
  · exact Nat.le_max_left _ _
  · exact Nat.max_le.mpr ⟨hprev, by rw [← hxe]; exact hxs⟩

/-- PF4b (a quorum is as new as it says): a `publishSlot` that moved is backed by `k` agreeing posts that are not older. -/
theorem agg_slot_quorum (p : Params) (now : Now) (keys : List KeyEnt) (posts : List Post) (prevSlot m c s : Nat)
    (h : aggregate p now keys posts prevSlot = some (m, c, s)) (hs : prevSlot < s) :
    p.k ≤ cntGe (((freshPosts p now keys posts).filter (fun x => within p.bandBps m x.price)).map (·.postSlot)) s := by
  obtain ⟨_, _, hs', hk1, hkA⟩ := agg_some_shape p now keys posts prevSlot m c s h
  have := (kthNewest_spec p.k (((freshPosts p now keys posts).filter (fun x => within p.bandBps m x.price)).map (·.postSlot)) hk1
    (by rw [List.length_map]; exact hkA)).2
  have he : s = kthNewest p.k (((freshPosts p now keys posts).filter (fun x => within p.bandBps m x.price)).map (·.postSlot)) := by omega
  rw [he]; exact this

/-- PF4c (one old post does not hold the price back): with `k` agreeing posts from slot `T` or later, `publishSlot` is at least `T`,
    whatever the other keys posted and when. -/
theorem agg_slot_live (p : Params) (now : Now) (keys : List KeyEnt) (posts : List Post) (prevSlot m c s T : Nat)
    (h : aggregate p now keys posts prevSlot = some (m, c, s))
    (hT : p.k ≤ cntGe (((freshPosts p now keys posts).filter (fun x => within p.bandBps m x.price)).map (·.postSlot)) T) : T ≤ s := by
  obtain ⟨_, _, hs', hk1, _⟩ := agg_some_shape p now keys posts prevSlot m c s h
  have := kthNewest_ge p.k T _ hk1 hT
  omega

/-- PF4d (the price is as new as its slot): when a quorum is a strict majority of the posts that count, a price whose `publishSlot` moved lies
    between the prices of two posts that are not older than `publishSlot`. Older posts beside them cannot take it out of that range. -/
theorem agg_price_new (p : Params) (now : Now) (keys : List KeyEnt) (posts : List Post) (prevSlot m c s : Nat)
    (h : aggregate p now keys posts prevSlot = some (m, c, s)) (hs : prevSlot < s)
    (hq : (freshPosts p now keys posts).length < 2 * p.k) :
    (∃ x ∈ freshPosts p now keys posts, s ≤ x.postSlot ∧ x.price ≤ m) ∧
    (∃ x ∈ freshPosts p now keys posts, s ≤ x.postSlot ∧ m ≤ x.price) := by
  have hcnt := agg_slot_quorum p now keys posts prevSlot m c s h hs
  obtain ⟨hm, _, _, hk1, hkA⟩ := agg_some_shape p now keys posts prevSlot m c s h
  generalize hF : freshPosts p now keys posts = F at *
  have hN : p.k ≤ (F.filter (fun x => decide (s ≤ x.postSlot))).length := by
    refine Nat.le_trans hcnt ?_
    unfold cntGe
    rw [List.filter_map, List.length_map]
    exact (List.filter_sublist.filter _).length_le
  let H := (F.filter (fun x => decide (s ≤ x.postSlot))).map (·.price)
  let C := (F.filter (fun x => !decide (s ≤ x.postSlot))).map (·.price)
  have hperm : (F.map (·.price)).Perm (H ++ C) := by
    rw [← List.map_append]
    exact (List.filter_append_perm (fun x => decide (s ≤ x.postSlot)) F).symm.map _
  have hne : F.map (·.price) ≠ [] := by
    intro he; rw [List.map_eq_nil_iff] at he; subst he; simp at hN; omega
  have hmed : IsLowerMedian (H ++ C) m := by
    rw [hm]; exact isLowerMedian_perm (lowerMedian_spec _ hne) hperm
  have hlenHC : (H ++ C).length = F.length := by
    rw [← hperm.length_eq]; simp
  have hH : p.k ≤ H.length := by simpa [H] using hN
  have hmaj : 2 * C.length < (H ++ C).length := by
    have e : (H ++ C).length = H.length + C.length := List.length_append
    omega
  obtain ⟨⟨a, ha, hal⟩, ⟨b, hb, hbl⟩⟩ := median_honest_bracket H C m hmed hmaj
  simp only [H, List.mem_map, List.mem_filter, decide_eq_true_eq] at ha hb
  obtain ⟨x, ⟨hxF, hxh⟩, rfl⟩ := ha
  obtain ⟨y, ⟨hyF, hyh⟩, rfl⟩ := hb
  exact ⟨⟨x, hxF, hxh, hal⟩, ⟨y, hyF, hyh, hbl⟩⟩

/-! ## What makes a new agreement -/

/-- What a post of `price` writes (`PushFeed.aggregateFeed`): the aggregate, but only if the post itself is one of those that agree, and the
    agreement is newer than the last one (`prevSlot`). Otherwise nothing: not the price, not the slot, not the time. -/
def agree (p : Params) (now : Now) (keys : List KeyEnt) (posts : List Post) (prevSlot price : Nat) : Option (Nat × Nat × Nat) :=
  match aggregate p now keys posts prevSlot with
  | some r => if within p.bandBps r.1 price = true ∧ prevSlot < r.2.2 then some r else none
  | none => none

theorem agree_some (p : Params) (now : Now) (keys : List KeyEnt) (posts : List Post) (prevSlot price : Nat) (r : Nat × Nat × Nat)
    (h : agree p now keys posts prevSlot price = some r) :
    aggregate p now keys posts prevSlot = some r ∧ within p.bandBps r.1 price = true ∧ prevSlot < r.2.2 := by
  unfold agree at h
  split at h
  · rename_i r' hr
    split at h
    · rename_i hc; cases h; exact ⟨hr, hc⟩
    · cases h
  · cases h

/-- A post outside the agreeing set makes no agreement, whatever the others posted and however long ago. -/
theorem agree_outsider (p : Params) (now : Now) (keys : List KeyEnt) (posts : List Post) (prevSlot price m c s : Nat)
    (ha : aggregate p now keys posts prevSlot = some (m, c, s)) (h : within p.bandBps m price = false) :
    agree p now keys posts prevSlot price = none := by
  unfold agree; rw [ha]; simp [h]

/-- As long as fewer than `k` of the posts that agree are later than the last agreement, no post makes a new one: one robot that posts again and
    again beside an old post of another renews nothing. -/
theorem agree_needs_k_new (p : Params) (now : Now) (keys : List KeyEnt) (posts : List Post) (prevSlot price m c s : Nat)
    (ha : aggregate p now keys posts prevSlot = some (m, c, s))
    (h : cntGe (((freshPosts p now keys posts).filter (fun x => within p.bandBps m x.price)).map (·.postSlot)) (prevSlot + 1) < p.k) :
    agree p now keys posts prevSlot price = none := by
  cases hg : agree p now keys posts prevSlot price with
  | none => rfl
  | some r =>
    obtain ⟨h1, -, h3⟩ := agree_some _ _ _ _ _ _ _ hg
    rw [ha] at h1; cases h1
    have h4 := agg_slot_quorum p now keys posts prevSlot m c s ha h3
    have h5 : cntGe (((freshPosts p now keys posts).filter (fun x => within p.bandBps m x.price)).map (·.postSlot)) s ≤
        cntGe (((freshPosts p now keys posts).filter (fun x => within p.bandBps m x.price)).map (·.postSlot)) (prevSlot + 1) := by
      unfold cntGe
      exact filter_len_mono _ _ _ (fun x _ hx => by simp only [decide_eq_true_eq] at *; omega)
    omega

/-- The slot of a new agreement is the `k`-th newest post of those that agree, exactly, and the last one was earlier. -/
theorem agree_slot (p : Params) (now : Now) (keys : List KeyEnt) (posts : List Post) (prevSlot price m c s : Nat)
    (h : agree p now keys posts prevSlot price = some (m, c, s)) :
    prevSlot < s ∧ s = kthNewest p.k (((freshPosts p now keys posts).filter (fun x => within p.bandBps m x.price)).map (·.postSlot)) := by
  obtain ⟨h1, -, h3⟩ := agree_some _ _ _ _ _ _ _ h
  have h3 : prevSlot < s := h3
  obtain ⟨_, _, hs, _, _⟩ := agg_some_shape p now keys posts prevSlot m c s h1
  exact ⟨h3, by omega⟩

/-- The time of a new agreement (`now.ts`) is at most `maxAgeSecs` after the time that each of those who agree gave with its post. -/
theorem agree_time (p : Params) (now : Now) (keys : List KeyEnt) (posts : List Post) (prevSlot price m c s : Nat)
    (h : agree p now keys posts prevSlot price = some (m, c, s)) :
    p.k ≤ ((freshPosts p now keys posts).filter (fun x => within p.bandBps m x.price)).length ∧
    ∀ x ∈ (freshPosts p now keys posts).filter (fun x => within p.bandBps m x.price), now.ts ≤ x.pubTime + p.maxAgeSecs := by
  obtain ⟨h1, -, -⟩ := agree_some _ _ _ _ _ _ _ h
  obtain ⟨_, _, _, _, hk⟩ := agg_some_shape p now keys posts prevSlot m c s h1
  refine ⟨hk, fun x hx => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, ht, _⟩ := mem_freshPosts p now keys posts x (List.mem_filter.mp hx).1
  exact ht

end Companions.PushFeedModel
