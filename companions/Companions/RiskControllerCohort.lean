import Companions.RiskControllerCapitalV8

/-! # RC option A: cohort ranges (DECISION-rc-anchor-1219 option A; PREREVIEW-v8f HIGH-1 / HIGH-2 / MED-1)

The runtime (`RiskController.coRec`, `coOk`, `coCharge`) keeps up to `CO_K` cohorts, each with its own record sums and range
`[lo, hi]`; a record carries the epoch of its cohort; the lock is checked at both ends of every live cohort, with each cohort's exit
charge on its own band plus the exit fee. This file proves, in the exact model of `CapitalV8.Range` (scale ×1e14):

**Layer 1 (the lock over cohorts).**
* `cohort_lock`: the lock at both ends of every cohort ⇒ the lock at every mark of every cohort's range.
* `exit_long_c` / `exit_short_c`: a covered exit of a record of cohort `j` inside `j`'s band, paying Core's buyer fee from LP capital,
  keeps the lock at every mark `x ≥ 0` (the fee is what MED-1 found missing from v8f's model).
* `shrink_keeps` (SyncRec, a cohort dropping out), `eqX_px` (mark moves).
* `run_inv_c`: over any run of withdrawals, mark moves, SyncRecs, in-band exits and checked fills, the lock holds at the end at
  every mark of every live cohort.

**Layer 2 (holder coverage: the A2 invariant per cohort).** A Nat model of the cohort table and of the runtime's updates
(`coFindN`, `subAddN`, `joinN`, `mergeN`, `createN`, mirroring `coFind`, `coSubAdd`, `coJoin`, `coMerge`, `coCreate`). A holder
record (epoch `e`, side, magnitude `m > 0`, the hull `[rlo, rhi]` of its opening marks) is COVERED when the live cohort of its epoch
counts at least `m` on its side and its range contains `[rlo, hi]`. Every runtime update keeps every covered holder covered
(`cov_other`, `cov_join`, `cov_create`, `cov_own_cont`, `cov_own_fresh`), given exact accounting (the premise `hacc`: the cohort
of another record counts it on top of the holder; the runtime replaces a record's old contribution by its new one exactly).

**Layer 3.** `holder_safe`: a covered holder + the lock on every live cohort's range ⇒ the lock at every mark where the holder
opened (I-A2 for that holder, for the CURRENT book).

Out of scope (docs/risk-spec-2.11.md "What holds"): funding, exits outside the record's own cohort band, Core's per-exit fee
rounding (≤ 2 atoms per exit), the UInt64 → Nat refinement of the runtime (ASSUMED, as for v8f). -/

namespace Companions.RiskController.CapitalV8.Cohort
open Range ExitV7b

/-! ## Layer 1 -/

/-- A cohort in the exact model: effective record sums `aL`, `aS` (1e6 units) and its range `[lo, hi]` (atoms). -/
structure Co where
  aL : Int
  aS : Int
  lo : Int
  hi : Int

/-- The exit-fee bound (×1e14; `fee` bps): a long record of the cohort exits at most at `hi(1 + σ)`, paying at most
    `u·hi(1e4 + σ)·fee` per `u`; a short record's fee beyond its gain is at most `v·1e4·x·fee` at the mark `x` (`exit_short_c`). -/
def feeX (σ fee : Int) (c : Co) (x : Int) : Int := c.aL * fee * (c.hi * (10000 + σ)) + c.aS * fee * 10000 * x

/-- One cohort's charge at `x`: v8f's charge on the cohort's own band plus the fee bound. -/
def chC (σ fee : Int) (c : Co) (x : Int) : Int := chX σ c.lo c.hi c.aL c.aS x + feeX σ fee c x

/-- The charge of all cohorts at `x`. -/
def chSum (σ fee : Int) : List Co → Int → Int
  | [], _ => 0
  | c :: cs, x => chC σ fee c x + chSum σ fee cs x

/-- The lock at `x` over cohorts `cs` (totals `aL`, `aS` in the requirement; the cohorts in the charge). -/
def lockC (σ im fee mm : Int) (cs : List Co) (E s p aL aS x : Int) : Prop :=
  reqX σ im fee mm (Anchor.wI s aL aS) (Anchor.lstarI s aL aS) x + chSum σ fee cs x ≤ eqX E s p x

/-- Nonnegative sums and a range above 0 (a stored mark is > 0). -/
def CoOk (c : Co) : Prop := 0 ≤ c.aL ∧ 0 ≤ c.aS ∧ 0 ≤ c.lo ∧ c.lo ≤ c.hi

theorem feeX_affine (σ fee : Int) (c : Co) (x : Int) :
    feeX σ fee c x = (c.aS * fee * 10000) * x + c.aL * fee * (c.hi * (10000 + σ)) := by
  unfold feeX; omega

theorem chC_conv (σ fee : Int) (c : Co) (hc : CoOk c) (lo hi : Int) : Conv (chC σ fee c) lo hi :=
  conv_congr (g := fun x => chX σ c.lo c.hi c.aL c.aS x + feeX σ fee c x) (fun _ => rfl)
    (conv_add (chX_conv σ c.lo c.hi c.aL c.aS lo hi hc.1 hc.2.1)
      (conv_congr (feeX_affine σ fee c) (conv_affine _ _ lo hi)))

theorem chSum_conv (σ fee : Int) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 10000) (hfee : 0 ≤ fee) (cs : List Co) (hcs : ∀ c ∈ cs, CoOk c)
    (lo hi : Int) : Conv (chSum σ fee cs) lo hi := by
  induction cs with
  | nil => exact conv_congr (fun x => by simp [chSum]) (conv_affine 0 0 lo hi)
  | cons c cs ih =>
    exact conv_congr (g := fun x => chC σ fee c x + chSum σ fee cs x) (fun x => by simp only [chSum])
      (conv_add (chC_conv σ fee c (hcs c (by simp)) lo hi) (ih (fun d hd => hcs d (by simp [hd]))))

/-- **Ends suffice, per cohort.** The lock at `lo` and `hi` of every cohort ⇒ the lock at every mark of every cohort's range. -/
theorem cohort_lock (σ im fee mm : Int) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 10000) (hfee : 0 ≤ fee) (cs : List Co) (hcs : ∀ c ∈ cs, CoOk c)
    (E s p aL aS : Int) (hends : ∀ c ∈ cs, lockC σ im fee mm cs E s p aL aS c.lo ∧ lockC σ im fee mm cs E s p aL aS c.hi) :
    ∀ c ∈ cs, ∀ x, c.lo ≤ x → x ≤ c.hi → lockC σ im fee mm cs E s p aL aS x := by
  intro c hc x h1 h2
  have hconv := conv_add (reqX_conv σ im fee mm (Anchor.wI s aL aS) (Anchor.lstarI s aL aS) c.lo c.hi)
    (chSum_conv σ fee hσ hσ1 hfee cs hcs c.lo c.hi)
  have he : ∀ y, eqX E s p y = (s * 100000000) * y + (E - s * p * 100000000) := fun y => by unfold eqX; grind
  obtain ⟨hlo, hhi⟩ := hends c hc
  unfold lockC at hlo hhi ⊢
  rw [he] at hlo hhi ⊢
  exact endpoints (r := fun y => reqX σ im fee mm (Anchor.wI s aL aS) (Anchor.lstarI s aL aS) y + chSum σ fee cs y) _ _
    hconv hlo hhi x h1 h2

theorem chSum_modify (σ fee x : Int) (f : Co → Co) : ∀ (cs : List Co) (j : Nat) (hj : j < cs.length),
    chSum σ fee (cs.modify j f) x = chSum σ fee cs x - chC σ fee (cs[j]'hj) x + chC σ fee (f (cs[j]'hj)) x
  | [], j, hj => by simp at hj
  | c :: cs, 0, _ => by simp only [List.modify_zero_cons, chSum, List.getElem_cons_zero]; omega
  | c :: cs, j+1, hj => by
    simp only [List.modify_succ_cons, chSum, List.getElem_cons_succ]
    rw [chSum_modify σ fee x f cs j (by simp at hj; omega)]; omega

/-- Cohort `j` with `u` fewer longs. -/
def decL (cs : List Co) (j : Nat) (u : Int) : List Co := cs.modify j (fun c => { c with aL := c.aL - u })
/-- Cohort `j` with `v` fewer shorts. -/
def decS (cs : List Co) (j : Nat) (v : Int) : List Co := cs.modify j (fun c => { c with aS := c.aS - v })

/-- **A long record of cohort `j` exits inside `j`'s band, paying the buyer fee: the lock at every `x ≥ 0` survives.** The LP buys
    `u` back at `q`: `s + u`, totals `aL − u`, cohort `j`'s longs `− u`, settled equity `E + u·(p − q)·1e8 − u·q·fee·1e4`. -/
theorem exit_long_c (σ im fee mm : Int) (hσ : 0 ≤ σ) (him : 0 ≤ im) (hfee : 0 ≤ fee) (hmm : 0 ≤ mm)
    (cs : List Co) (j : Nat) (hj : j < cs.length) (E s p aL aS u q x : Int) (hx : 0 ≤ x) (hu : 0 ≤ u) (huL : u ≤ aL)
    (huj : u ≤ (cs[j]'hj).aL) (haS : 0 ≤ aS) (hq : q * 10000 ≤ (cs[j]'hj).hi * (10000 + σ))
    (h : lockC σ im fee mm cs E s p aL aS x) :
    lockC σ im fee mm (decL cs j u) (E + u * (p - q) * 100000000 - u * q * fee * 10000) (s + u) p (aL - u) aS x := by
  have ⟨hw, _⟩ := Anchor.exit_long_noninc s aL aS u hu huL haS
  have hl : Anchor.lstarI (s + u) (aL - u) aS + u ≤ Anchor.lstarI s aL aS := by
    unfold Anchor.lstarI Anchor.wLI Anchor.wSI; omega
  have hl0 : 0 ≤ Anchor.lstarI (s + u) (aL - u) aS := by unfold Anchor.lstarI Anchor.wLI Anchor.wSI; omega
  have hz : Anchor.wI s aL aS ≤ 0 → u = 0 := by unfold Anchor.wI Anchor.wLI Anchor.wSI; omega
  have hr := reqX_shift σ im fee mm _ _ _ _ u x hσ him hfee hmm hx hu hw hl0 hl hz
  have hmd := chSum_modify σ fee x (fun c => { c with aL := c.aL - u }) cs j hj
  unfold lockC at h ⊢
  unfold decL; rw [hmd]
  generalize cs[j]'hj = c at *
  have hm : (c.hi - x) * (10000 + σ) ≤ max 0 ((c.hi - x) * (10000 + σ)) := Int.le_max_right _ _
  have ex : (c.hi - x) * (10000 + σ) = c.hi * (10000 + σ) - x * 10000 - σ * x := by grind
  have hin : 0 ≤ (x - q) * 10000 + σ * x + max 0 ((c.hi - x) * (10000 + σ)) := by omega
  have key := Int.mul_nonneg hu hin
  have e3 : u * ((x - q) * 10000 + σ * x + max 0 ((c.hi - x) * (10000 + σ))) * 10000 =
      u * σ * 10000 * x + u * 10000 * max 0 ((c.hi - x) * (10000 + σ)) + u * (x - q) * 100000000 := by grind
  have e4 : chC σ fee { c with aL := c.aL - u } x + u * 10000 * max 0 ((c.hi - x) * (10000 + σ))
      + u * fee * (c.hi * (10000 + σ)) = chC σ fee c x := by unfold chC chX feeX; grind
  have e5 : eqX (E + u * (p - q) * 100000000 - u * q * fee * 10000) (s + u) p x
      = eqX E s p x + u * (x - q) * 100000000 - u * q * fee * 10000 := by unfold eqX; grind
  have hf : u * q * fee * 10000 ≤ u * fee * (c.hi * (10000 + σ)) := by
    have := Int.mul_le_mul_of_nonneg_left hq (Int.mul_nonneg hu hfee)
    have e : u * q * fee * 10000 = u * fee * (q * 10000) := by grind
    omega
  rw [e5]
  have : 0 ≤ u * ((x - q) * 10000 + σ * x + max 0 ((c.hi - x) * (10000 + σ))) * 10000 := Int.mul_nonneg key (by omega)
  omega

/-- **... and a short record's** (the LP sells `v` at `q ≥ lo(1 − σ)`; needs `fee ≤ 100%`). -/
theorem exit_short_c (σ im fee mm : Int) (hσ : 0 ≤ σ) (him : 0 ≤ im) (hfee : 0 ≤ fee) (hfee1 : fee ≤ 10000) (hmm : 0 ≤ mm)
    (cs : List Co) (j : Nat) (hj : j < cs.length) (E s p aL aS v q x : Int) (hx : 0 ≤ x) (hv : 0 ≤ v) (hvS : v ≤ aS)
    (hvj : v ≤ (cs[j]'hj).aS) (haL : 0 ≤ aL) (hq : (cs[j]'hj).lo * (10000 - σ) ≤ q * 10000)
    (h : lockC σ im fee mm cs E s p aL aS x) :
    lockC σ im fee mm (decS cs j v) (E + v * (q - p) * 100000000 - v * q * fee * 10000) (s - v) p aL (aS - v) x := by
  have ⟨hw, _⟩ := Anchor.exit_short_noninc s aL aS v hv hvS haL
  have hl : Anchor.lstarI (s - v) aL (aS - v) + v ≤ Anchor.lstarI s aL aS := by
    unfold Anchor.lstarI Anchor.wLI Anchor.wSI; omega
  have hl0 : 0 ≤ Anchor.lstarI (s - v) aL (aS - v) := by unfold Anchor.lstarI Anchor.wLI Anchor.wSI; omega
  have hz : Anchor.wI s aL aS ≤ 0 → v = 0 := by unfold Anchor.wI Anchor.wLI Anchor.wSI; omega
  have hr := reqX_shift σ im fee mm _ _ _ _ v x hσ him hfee hmm hx hv hw hl0 hl hz
  have hmd := chSum_modify σ fee x (fun c => { c with aS := c.aS - v }) cs j hj
  unfold lockC at h ⊢
  unfold decS; rw [hmd]
  generalize cs[j]'hj = c at *
  have hm : (x - c.lo) * (10000 - σ) ≤ max 0 ((x - c.lo) * (10000 - σ)) := Int.le_max_right _ _
  have hm0 : 0 ≤ max 0 ((x - c.lo) * (10000 - σ)) := Int.le_max_left _ _
  have ex : (x - c.lo) * (10000 - σ) = x * 10000 - σ * x - c.lo * (10000 - σ) := by grind
  have hin : 0 ≤ (q - x) * 10000 + σ * x + max 0 ((x - c.lo) * (10000 - σ)) := by omega
  have hsx : 0 ≤ σ * x := Int.mul_nonneg hσ hx
  have hin2 : 0 ≤ σ * x + max 0 ((x - c.lo) * (10000 - σ)) + (q - x) * (10000 - fee) := by
    by_cases hqx : x ≤ q
    · have := Int.mul_nonneg (show 0 ≤ q - x by omega) (show 0 ≤ 10000 - fee by omega)
      omega
    · have := Int.mul_nonneg (show 0 ≤ x - q by omega) hfee
      have e : (q - x) * (10000 - fee) = (q - x) * 10000 + (x - q) * fee := by grind
      omega
  have key := Int.mul_nonneg hv hin2
  have e3 : v * (σ * x + max 0 ((x - c.lo) * (10000 - σ)) + (q - x) * (10000 - fee)) * 10000 =
      v * σ * 10000 * x + v * 10000 * max 0 ((x - c.lo) * (10000 - σ)) + v * fee * 10000 * x
      + v * (q - x) * 100000000 - v * q * fee * 10000 := by grind
  have e4 : chC σ fee { c with aS := c.aS - v } x + v * 10000 * max 0 ((x - c.lo) * (10000 - σ))
      + v * fee * 10000 * x = chC σ fee c x := by unfold chC chX feeX; grind
  have e5 : eqX (E + v * (q - p) * 100000000 - v * q * fee * 10000) (s - v) p x
      = eqX E s p x + v * (q - x) * 100000000 - v * q * fee * 10000 := by unfold eqX; grind
  rw [e5]
  have : 0 ≤ v * (σ * x + max 0 ((x - c.lo) * (10000 - σ)) + (q - x) * (10000 - fee)) * 10000 :=
    Int.mul_nonneg key (by omega)
  omega

/-- `cs'` is `cs` with every cohort's sums lowered (same ranges): a SyncRec, or (with sums 0) a cohort that drops out of the
    charge. -/
def Shrinks : List Co → List Co → Prop
  | [], [] => True
  | c' :: cs', c :: cs => c'.lo = c.lo ∧ c'.hi = c.hi ∧ 0 ≤ c'.aL ∧ c'.aL ≤ c.aL ∧ 0 ≤ c'.aS ∧ c'.aS ≤ c.aS ∧ Shrinks cs' cs
  | _, _ => False

theorem chC_mono (σ fee x : Int) (hσ : 0 ≤ σ) (hfee : 0 ≤ fee) (hx : 0 ≤ x) (c c' : Co) (hc : CoOk c)
    (h1 : c'.lo = c.lo) (h2 : c'.hi = c.hi) (h3 : c'.aL ≤ c.aL) (h4 : c'.aS ≤ c.aS) : chC σ fee c' x ≤ chC σ fee c x := by
  obtain ⟨_, _, hlo, hlh⟩ := hc
  unfold chC chX feeX; rw [h1, h2]
  have m1 := Int.le_max_left 0 ((c.hi - x) * (10000 + σ))
  have m2 := Int.le_max_left 0 ((x - c.lo) * (10000 - σ))
  have a1 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right h3 (show (0:Int) ≤ 10000 by omega)) m1
  have a2 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right h4 (show (0:Int) ≤ 10000 by omega)) m2
  have a3 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right h3 hfee)
    (Int.mul_nonneg (show 0 ≤ c.hi by omega) (show (0:Int) ≤ 10000 + σ by omega))
  have a4 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right
    (Int.mul_le_mul_of_nonneg_right h4 hfee) (show (0:Int) ≤ 10000 by omega)) hx
  omega

theorem chSum_shrink (σ fee x : Int) (hσ : 0 ≤ σ) (hfee : 0 ≤ fee) (hx : 0 ≤ x) :
    ∀ (cs cs' : List Co), (∀ c ∈ cs, CoOk c) → Shrinks cs' cs → chSum σ fee cs' x ≤ chSum σ fee cs x
  | [], [], _, _ => Int.le_refl _
  | c :: cs, c' :: cs', hcs, hsh => by
    obtain ⟨h1, h2, _, h3, _, h4, h5⟩ := hsh
    have a := chC_mono σ fee x hσ hfee hx c c' (hcs c (by simp)) h1 h2 h3 h4
    have b := chSum_shrink σ fee x hσ hfee hx cs cs' (fun d hd => hcs d (by simp [hd])) h5
    simp only [chSum]; omega
  | [], _ :: _, _, hsh => absurd hsh (by simp [Shrinks])
  | _ :: _, [], _, hsh => absurd hsh (by simp [Shrinks])

/-- **Lower sums keep the lock at every `x ≥ 0`** (totals lowered too, leg and equity unchanged): SyncRec. -/
theorem shrink_keeps (σ im fee mm : Int) (hσ : 0 ≤ σ) (him : 0 ≤ im) (hfee : 0 ≤ fee) (hmm : 0 ≤ mm)
    (cs cs' : List Co) (hcs : ∀ c ∈ cs, CoOk c) (hsh : Shrinks cs' cs) (E s p aL aS aL' aS' x : Int) (hx : 0 ≤ x)
    (h1 : 0 ≤ aL') (h2 : aL' ≤ aL) (h3 : 0 ≤ aS') (h4 : aS' ≤ aS)
    (h : lockC σ im fee mm cs E s p aL aS x) : lockC σ im fee mm cs' E s p aL' aS' x := by
  have hw : Anchor.wI s aL' aS' ≤ Anchor.wI s aL aS := by unfold Anchor.wI Anchor.wLI Anchor.wSI; omega
  have hl : Anchor.lstarI s aL' aS' + 0 ≤ Anchor.lstarI s aL aS := by unfold Anchor.lstarI Anchor.wLI Anchor.wSI; omega
  have hl0 : 0 ≤ Anchor.lstarI s aL' aS' := by unfold Anchor.lstarI Anchor.wLI Anchor.wSI; omega
  have hr := reqX_shift σ im fee mm _ _ _ _ 0 x hσ him hfee hmm hx (Int.le_refl 0) hw hl0 hl (fun _ => rfl)
  simp only [Int.zero_mul, Int.add_zero] at hr
  have hc := chSum_shrink σ fee x hσ hfee hx cs cs' hcs hsh
  unfold lockC at h ⊢; omega

/-- **A cohort with zero sums contributes nothing**: dropping it leaves the charge, hence the lock, unchanged at every mark. -/
theorem drop_empty (σ fee : Int) (cs : List Co) (j : Nat) (hj : j < cs.length) (h0 : (cs[j]'hj).aL = 0) (h1 : (cs[j]'hj).aS = 0)
    (x : Int) : chSum σ fee (cs.eraseIdx j) x = chSum σ fee cs x := by
  induction cs generalizing j with
  | nil => simp at hj
  | cons c cs ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at h0 h1
      simp only [List.eraseIdx_cons_zero, chSum, chC, chX, feeX, h0, h1]; simp
    | succ j =>
      simp only [List.getElem_cons_succ] at h0 h1
      simp only [List.eraseIdx_cons_succ, chSum]
      rw [ih j (by simp at hj; omega) h0 h1]

/-! ### A run (Layer 1) -/

/-- RC/LP state between events: settled equity `E` (×1e14), leg `s`, mark `p`, totals `aL`, `aS`, cohorts `cs`. -/
structure CS where
  E : Int
  s : Int
  p : Int
  aL : Int
  aS : Int
  cs : List Co

/-- Events. `wd a`: LpWithdraw (lands iff the lock after it holds at both ends of every cohort, `coOk`). `px`: mark move.
    `exL j u q` / `exS j v q`: a covered exit of a record of cohort `j` at `q` (ungated), paying the fee. `sync aL aS cs`: SyncRec
    (lands iff it only lowers). `fill E s p aL aS cs`: a gated fill / σ raise in abstract: ANY new state, landing iff its cohorts
    are well formed and the lock holds at both ends of every cohort (`pfgLpGate` → `coOk`). -/
inductive CEv where
  | wd (a : Int)
  | px (p : Int)
  | exL (j : Nat) (u q : Int)
  | exS (j : Nat) (v q : Int)
  | sync (aL aS : Int) (cs : List Co)
  | fill (E s p aL aS : Int) (cs : List Co)

def lkC (σ im fee mm : Int) (st : CS) (x : Int) : Prop := lockC σ im fee mm st.cs st.E st.s st.p st.aL st.aS x

/-- The runtime check after a gated op: the lock at both ends of every cohort. -/
def endsOk (σ im fee mm : Int) (st : CS) : Prop := ∀ c ∈ st.cs, lkC σ im fee mm st c.lo ∧ lkC σ im fee mm st c.hi

open Classical in
noncomputable def cstep (σ im fee mm : Int) (st : CS) : CEv → CS
  | .wd a => if 0 ≤ a ∧ endsOk σ im fee mm { st with E := st.E - a * 100000000000000 } then
      { st with E := st.E - a * 100000000000000 } else st
  | .px p' => { st with E := st.E + st.s * (p' - st.p) * 100000000, p := p' }
  | .exL j u q => if h : j < st.cs.length then
      (if 0 ≤ u ∧ u ≤ st.aL ∧ u ≤ (st.cs[j]'h).aL then
        { st with E := st.E + u * (st.p - q) * 100000000 - u * q * fee * 10000, s := st.s + u, aL := st.aL - u, cs := decL st.cs j u }
      else st) else st
  | .exS j v q => if h : j < st.cs.length then
      (if 0 ≤ v ∧ v ≤ st.aS ∧ v ≤ (st.cs[j]'h).aS then
        { st with E := st.E + v * (q - st.p) * 100000000 - v * q * fee * 10000, s := st.s - v, aS := st.aS - v, cs := decS st.cs j v }
      else st) else st
  | .sync aL' aS' cs' => if 0 ≤ aL' ∧ aL' ≤ st.aL ∧ 0 ≤ aS' ∧ aS' ≤ st.aS ∧ Shrinks cs' st.cs then
      { st with aL := aL', aS := aS', cs := cs' } else st
  | .fill E' s' p' aL' aS' cs' =>
    if 0 ≤ aL' ∧ 0 ≤ aS' ∧ (∀ c ∈ cs', CoOk c) ∧ endsOk σ im fee mm { E := E', s := s', p := p', aL := aL', aS := aS', cs := cs' } then
      { E := E', s := s', p := p', aL := aL', aS := aS', cs := cs' } else st

noncomputable def crun (σ im fee mm : Int) (st : CS) (es : List CEv) : CS := es.foldl (cstep σ im fee mm) st

/-- Every exit in the run is inside the band of its own cohort, as that cohort stands at the exit. -/
def inBand (σ im fee mm : Int) : CS → List CEv → Prop
  | _, [] => True
  | st, e :: es => (match e with
      | .exL j _ q => ∀ h : j < st.cs.length, q * 10000 ≤ (st.cs[j]'h).hi * (10000 + σ)
      | .exS j _ q => ∀ h : j < st.cs.length, (st.cs[j]'h).lo * (10000 - σ) ≤ q * 10000
      | _ => True) ∧ inBand σ im fee mm (cstep σ im fee mm st e) es

/-- The invariant: nonnegative totals, well-formed cohorts, and the lock at every mark of every cohort's range. -/
def InvC (σ im fee mm : Int) (st : CS) : Prop :=
  0 ≤ st.aL ∧ 0 ≤ st.aS ∧ (∀ c ∈ st.cs, CoOk c) ∧ ∀ c ∈ st.cs, ∀ x, c.lo ≤ x → x ≤ c.hi → lkC σ im fee mm st x

theorem mem_modify {f : Co → Co} {cs : List Co} {j : Nat} {c : Co} (h : c ∈ cs.modify j f) :
    c ∈ cs ∨ ∃ hj : j < cs.length, c = f (cs[j]'hj) := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_modify] at he
  have hi' : i < cs.length := by simpa using hi
  split at he
  · rename_i hji; subst hji; exact Or.inr ⟨hi', he.symm⟩
  · exact Or.inl (he ▸ List.getElem_mem hi')

theorem modify_facts (f : Co → Co) (hf : ∀ c, (f c).lo = c.lo ∧ (f c).hi = c.hi) (cs : List Co) (j : Nat)
    (hcs : ∀ c ∈ cs, CoOk c) (hok : ∀ hj : j < cs.length, CoOk (f (cs[j]'hj))) :
    ∀ c ∈ cs.modify j f, CoOk c ∧ ∃ c0 ∈ cs, c0.lo = c.lo ∧ c0.hi = c.hi := by
  intro c hc
  rcases mem_modify hc with h | ⟨hj, rfl⟩
  · exact ⟨hcs c h, c, h, rfl, rfl⟩
  · exact ⟨hok hj, cs[j]'hj, List.getElem_mem hj, (hf _).1.symm, (hf _).2.symm⟩

theorem shrinks_facts : ∀ (cs cs' : List Co), (∀ c ∈ cs, CoOk c) → Shrinks cs' cs →
    ∀ c ∈ cs', CoOk c ∧ ∃ c0 ∈ cs, c0.lo = c.lo ∧ c0.hi = c.hi
  | [], [], _, _ => by simp
  | c :: cs, c' :: cs', hcs, hsh => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hsh
    intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hd
    · obtain ⟨_, _, k1, k2⟩ := hcs c (by simp)
      exact ⟨⟨h3, h5, by omega, by omega⟩, c, by simp, h1.symm, h2.symm⟩
    · obtain ⟨a, c0, hc0, b⟩ := shrinks_facts cs cs' (fun d hd => hcs d (by simp [hd])) h7 d hd
      exact ⟨a, c0, by simp [hc0], b⟩
  | [], _ :: _, _, hsh => absurd hsh (by simp [Shrinks])
  | _ :: _, [], _, hsh => absurd hsh (by simp [Shrinks])

theorem invC_step (σ im fee mm : Int) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 10000) (him : 0 ≤ im) (hfee : 0 ≤ fee) (hfee1 : fee ≤ 10000)
    (hmm : 0 ≤ mm) (st : CS) (e : CEv)
    (hq : match e with
      | .exL j _ q => ∀ h : j < st.cs.length, q * 10000 ≤ (st.cs[j]'h).hi * (10000 + σ)
      | .exS j _ q => ∀ h : j < st.cs.length, (st.cs[j]'h).lo * (10000 - σ) ≤ q * 10000
      | _ => True)
    (h : InvC σ im fee mm st) : InvC σ im fee mm (cstep σ im fee mm st e) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases e with
  | wd a =>
    simp only [cstep]; split
    · rename_i hc
      exact ⟨h1, h2, h3, cohort_lock σ im fee mm hσ hσ1 hfee _ h3 _ _ _ _ _ hc.2⟩
    · exact ⟨h1, h2, h3, h4⟩
  | px p' =>
    refine ⟨h1, h2, h3, fun c hc x a b => ?_⟩
    have := h4 c hc x a b; simp only [lkC, lockC, cstep] at this ⊢; rw [eqX_px]; exact this
  | exL j u q =>
    simp only [cstep]; split
    · rename_i hj; split
      · rename_i hc
        have hf := modify_facts (fun c => { c with aL := c.aL - u }) (fun _ => ⟨rfl, rfl⟩) st.cs j h3
          (fun hj' => by obtain ⟨k1, k2, k3, k4⟩ := h3 _ (List.getElem_mem hj'); exact ⟨by simp only; omega, k2, k3, k4⟩)
        refine ⟨by simp only; omega, h2, fun c hc' => (hf c hc').1, fun c hc' x a b => ?_⟩
        obtain ⟨_, c0, hc0, el, eh⟩ := hf c hc'
        have hx : 0 ≤ x := by have := (h3 c0 hc0).2.2.1; omega
        exact exit_long_c σ im fee mm hσ him hfee hmm st.cs j hj st.E st.s st.p st.aL st.aS u q x hx hc.1 hc.2.1 hc.2.2
          h2 (hq hj) (h4 c0 hc0 x (by omega) (by omega))
      · exact ⟨h1, h2, h3, h4⟩
    · exact ⟨h1, h2, h3, h4⟩
  | exS j v q =>
    simp only [cstep]; split
    · rename_i hj; split
      · rename_i hc
        have hf := modify_facts (fun c => { c with aS := c.aS - v }) (fun _ => ⟨rfl, rfl⟩) st.cs j h3
          (fun hj' => by obtain ⟨k1, k2, k3, k4⟩ := h3 _ (List.getElem_mem hj'); exact ⟨k1, by simp only; omega, k3, k4⟩)
        refine ⟨h1, by simp only; omega, fun c hc' => (hf c hc').1, fun c hc' x a b => ?_⟩
        obtain ⟨_, c0, hc0, el, eh⟩ := hf c hc'
        have hx : 0 ≤ x := by have := (h3 c0 hc0).2.2.1; omega
        exact exit_short_c σ im fee mm hσ him hfee hfee1 hmm st.cs j hj st.E st.s st.p st.aL st.aS v q x hx hc.1 hc.2.1 hc.2.2
          h1 (hq hj) (h4 c0 hc0 x (by omega) (by omega))
      · exact ⟨h1, h2, h3, h4⟩
    · exact ⟨h1, h2, h3, h4⟩
  | sync aL' aS' cs' =>
    simp only [cstep]; split
    · rename_i hc
      obtain ⟨c1, c2, c3, c4, c5⟩ := hc
      have hf := shrinks_facts st.cs cs' h3 c5
      refine ⟨c1, c3, fun c hc' => (hf c hc').1, fun c hc' x a b => ?_⟩
      obtain ⟨_, c0, hc0, el, eh⟩ := hf c hc'
      have hx : 0 ≤ x := by have := (h3 c0 hc0).2.2.1; omega
      exact shrink_keeps σ im fee mm hσ him hfee hmm st.cs cs' h3 c5 st.E st.s st.p st.aL st.aS aL' aS' x hx c1 c2 c3 c4
        (h4 c0 hc0 x (by omega) (by omega))
    · exact ⟨h1, h2, h3, h4⟩
  | fill E' s' p' aL' aS' cs' =>
    simp only [cstep]; split
    · rename_i hc
      obtain ⟨c1, c2, c3, c4⟩ := hc
      exact ⟨c1, c2, c3, cohort_lock σ im fee mm hσ hσ1 hfee _ c3 _ _ _ _ _ c4⟩
    · exact ⟨h1, h2, h3, h4⟩

/-- **The lock over a run (kernel-checked).** From a state where the invariant holds, over ANY sequence of LpWithdraws, mark moves,
    SyncRecs, checked fills / σ raises and covered exits inside their own cohort's band (paying the fee): the lock holds at the end
    at every mark of every cohort's range. No step checks an exit. -/
theorem run_inv_c (σ im fee mm : Int) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 10000) (him : 0 ≤ im) (hfee : 0 ≤ fee) (hfee1 : fee ≤ 10000)
    (hmm : 0 ≤ mm) : ∀ (es : List CEv) (st : CS), InvC σ im fee mm st → inBand σ im fee mm st es →
      InvC σ im fee mm (crun σ im fee mm st es)
  | [], st, h, _ => h
  | e :: es, st, h, hb => by
    have hr : crun σ im fee mm st (e :: es) = crun σ im fee mm (cstep σ im fee mm st e) es := rfl
    rw [hr]
    exact run_inv_c σ im fee mm hσ hσ1 him hfee hfee1 hmm es _ (invC_step σ im fee mm hσ hσ1 him hfee hfee1 hmm st e hb.1 h) hb.2

/-! ## Layer 2: the cohort table (Nat model of the runtime's updates) and holder coverage -/

/-- A cohort slot (`CoOff`): first epoch, raw sums, range. -/
structure Slot where
  fe : Nat
  aL : Nat
  aS : Nat
  lo : Nat
  hi : Nat

def Slot.live (c : Slot) : Prop := c.aL ≠ 0 ∨ c.aS ≠ 0
instance (c : Slot) : Decidable c.live := inferInstanceAs (Decidable (_ ∨ _))

/-- The table: `CO_K = 4` slots. -/
abbrev Tab := Fin 4 → Slot

/-- A store into slot `i`. -/
def upd (T : Tab) (i : Fin 4) (v : Slot) : Tab := fun k => if k = i then v else T k

def Slot.side (c : Slot) (long : Bool) : Nat := if long then c.aL else c.aS

/-- `coFindStep`: slot `i` replaces `best` if live with first epoch `≤ e` and above `best`'s. -/
def findStep (T : Tab) (e : Nat) (best : Option (Fin 4)) (i : Fin 4) : Option (Fin 4) :=
  if ¬ (T i).live ∨ (T i).fe > e then best
  else match best with
    | none => some i
    | some b => if (T i).fe > (T b).fe then some i else some b

/-- `coFind`: the live slot with the largest first epoch `≤ e`. -/
def coFindN (T : Tab) (e : Nat) : Option (Fin 4) :=
  findStep T e (findStep T e (findStep T e (findStep T e none 0) 1) 2) 3

/-- `coSubAdd`: side `long` of slot `i` loses `rM` (truncated) and gains `nM`. -/
def subAddN (T : Tab) (i : Fin 4) (long : Bool) (rM nM : Nat) : Tab :=
  upd T i (if long then { T i with aL := (T i).aL - rM + nM } else { T i with aS := (T i).aS - rM + nM })

/-- `coJoin`: add `nM` on side `long` of slot `i` and widen its range to `mark`. -/
def joinN (T : Tab) (i : Fin 4) (long : Bool) (nM mark : Nat) : Tab :=
  let T1 := subAddN T i long 0 nM
  upd T1 i { T1 i with lo := (if (T1 i).lo = 0 ∨ mark < (T1 i).lo then mark else (T1 i).lo),
                       hi := (if mark > (T1 i).hi then mark else (T1 i).hi) }

/-- `coMerge a b`: `a` takes `b`'s sums and the hull; `b` is freed. -/
def mergeN (T : Tab) (a b : Fin 4) : Tab :=
  let lo := if (T b).lo < (T a).lo then (T b).lo else (T a).lo
  let hi := if (T b).hi > (T a).hi then (T b).hi else (T a).hi
  let T1 := upd T a ⟨(T a).fe, (T a).aL + (T b).aL, (T a).aS + (T b).aS, lo, hi⟩
  upd T1 b ⟨(T1 b).fe, 0, 0, (T1 b).lo, (T1 b).hi⟩

/-- Table invariants the runtime keeps: every live slot's first epoch is at most the epoch counter `E`, live slots have distinct
    first epochs, and a live slot's range is a range of marks (`0 < lo ≤ hi`). -/
def TabOk (T : Tab) (E : Nat) : Prop :=
  (∀ i, (T i).live → (T i).fe ≤ E ∧ 0 < (T i).lo ∧ (T i).lo ≤ (T i).hi) ∧
  (∀ i j, (T i).live → (T j).live → (T i).fe = (T j).fe → i = j)

/-- A holder record is COVERED: the live slot of its epoch counts at least its magnitude on its side, and that slot's range contains
    the hull `[rlo, rhi]` of the holder's opening marks. -/
def Cov (T : Tab) (e : Nat) (long : Bool) (m rlo rhi : Nat) : Prop :=
  ∃ i, coFindN T e = some i ∧ m ≤ (T i).side long ∧ (T i).lo ≤ rlo ∧ rhi ≤ (T i).hi

/-- A candidate of `coFind e`: live with first epoch `≤ e`. -/
def cand (T : Tab) (e : Nat) (k : Fin 4) : Prop := (T k).live ∧ (T k).fe ≤ e

def FGood (T : Tab) (e : Nat) (best : Option (Fin 4)) (n : Nat) : Prop :=
  (best = none → ∀ k : Fin 4, k.val < n → ¬ cand T e k) ∧
  (∀ b, best = some b → cand T e b ∧ ∀ k : Fin 4, k.val < n → cand T e k → (T k).fe ≤ (T b).fe)

theorem fin_lt_succ (i k : Fin 4) (hk : k.val < i.val + 1) : k.val < i.val ∨ k = i := by
  by_cases h : k.val < i.val
  · exact Or.inl h
  · exact Or.inr (Fin.ext (by omega))

theorem findStep_good (T : Tab) (e : Nat) (best : Option (Fin 4)) (i : Fin 4) (h : FGood T e best i.val) :
    FGood T e (findStep T e best i) (i.val + 1) := by
  obtain ⟨h1, h2⟩ := h
  by_cases hc : ¬ (T i).live ∨ (T i).fe > e
  · have hnc : ¬ cand T e i := fun ⟨a, b⟩ => hc.elim (· a) (by omega)
    simp only [findStep, hc, ite_true]
    refine ⟨fun hb k hk' => ?_, fun b hb => ?_⟩
    · rcases fin_lt_succ i k hk' with h | h
      · exact h1 hb k h
      · subst h; exact hnc
    · obtain ⟨c, m⟩ := h2 b hb
      refine ⟨c, fun k hk' hck => ?_⟩
      rcases fin_lt_succ i k hk' with h | h
      · exact m k h hck
      · subst h; exact absurd hck hnc
  · have hci : cand T e i := ⟨Classical.byContradiction fun h => hc (Or.inl h), by omega⟩
    simp only [findStep, hc, ite_false]
    cases best with
    | none =>
      refine ⟨fun hb => (by cases hb), fun b hb => ?_⟩
      cases hb
      refine ⟨hci, fun k hk' hck => ?_⟩
      rcases fin_lt_succ i k hk' with h | h
      · exact absurd hck (h1 rfl k h)
      · subst h; exact Nat.le_refl _
    | some b0 =>
      obtain ⟨c0, m0⟩ := h2 b0 rfl
      simp only
      by_cases hgt : (T i).fe > (T b0).fe
      · simp only [hgt, ite_true]
        refine ⟨fun hb => (by cases hb), fun b hb => ?_⟩
        cases hb
        refine ⟨hci, fun k hk' hck => ?_⟩
        rcases fin_lt_succ i k hk' with h | h
        · have := m0 k h hck; omega
        · subst h; exact Nat.le_refl _
      · simp only [hgt, ite_false]
        refine ⟨fun hb => (by cases hb), fun b hb => ?_⟩
        cases hb
        refine ⟨c0, fun k hk' hck => ?_⟩
        rcases fin_lt_succ i k hk' with h | h
        · exact m0 k h hck
        · subst h; omega

theorem coFind_good (T : Tab) (e : Nat) : FGood T e (coFindN T e) 4 := by
  have h0 : FGood T e none 0 := ⟨fun _ k hk => absurd hk (by omega), fun b hb => by cases hb⟩
  exact findStep_good T e _ 3 (findStep_good T e _ 2 (findStep_good T e _ 1 (findStep_good T e _ 0 h0)))

theorem find_spec {T : Tab} {e : Nat} {c : Fin 4} (h : coFindN T e = some c) :
    cand T e c ∧ ∀ k, cand T e k → (T k).fe ≤ (T c).fe := by
  obtain ⟨c1, m⟩ := (coFind_good T e).2 c h
  exact ⟨c1, fun k hk => m k k.isLt hk⟩

theorem find_uniq (T : Tab) (e : Nat) (c : Fin 4) (hc : cand T e c) (hmax : ∀ k, cand T e k → (T k).fe ≤ (T c).fe)
    (hD : ∀ k, cand T e k → (T k).fe = (T c).fe → k = c) : coFindN T e = some c := by
  obtain ⟨g1, _⟩ := coFind_good T e
  cases h : coFindN T e with
  | none => exact absurd hc (g1 h c c.isLt)
  | some c' =>
    obtain ⟨hc', m⟩ := find_spec h
    have := m c hc; have := hmax c' hc'
    rw [hD c' hc' (by omega)]

theorem find_keep (T T' : Tab) (E e : Nat) (hT : TabOk T E) (c : Fin 4) (hcf : coFindN T e = some c)
    (hsub : ∀ k, cand T' e k → cand T e k ∧ (T' k).fe = (T k).fe) (hc' : cand T' e c) : coFindN T' e = some c := by
  obtain ⟨hc, hmax⟩ := find_spec hcf
  obtain ⟨_, hc2⟩ := hsub c hc'
  apply find_uniq T' e c hc'
  · intro k hk; obtain ⟨hk1, hk2⟩ := hsub k hk; rw [hk2, hc2]; exact hmax k hk1
  · intro k hk heq; obtain ⟨hk1, hk2⟩ := hsub k hk
    exact hT.2 k c hk1.1 hc.1 (by omega)

theorem live_of_side (c : Slot) (long : Bool) (h : 0 < c.side long) : c.live := by
  unfold Slot.live; unfold Slot.side at h; cases long <;> simp at h <;> omega

theorem lo_pos_of_live (c : Slot) (h : c.live) : c.aL ≠ 0 ∨ c.aS ≠ 0 := h

theorem upd_other (T : Tab) (i k : Fin 4) (v : Slot) (h : k ≠ i) : upd T i v k = T k := by simp [upd, h]
theorem upd_same (T : Tab) (i : Fin 4) (v : Slot) : upd T i v i = v := by simp [upd]

theorem subAdd_other (T : Tab) (i k : Fin 4) (l : Bool) (r n : Nat) (h : k ≠ i) : subAddN T i l r n k = T k := by
  simp [subAddN, upd, h]
theorem subAdd_at (T : Tab) (i : Fin 4) (l : Bool) (r n : Nat) (long : Bool) :
    (subAddN T i l r n i).fe = (T i).fe ∧ (subAddN T i l r n i).lo = (T i).lo ∧ (subAddN T i l r n i).hi = (T i).hi ∧
    (subAddN T i l r n i).side long = (if l = long then (T i).side long - r + n else (T i).side long) := by
  cases l <;> cases long <;> simp [subAddN, upd, Slot.side]

theorem join_other (T : Tab) (i k : Fin 4) (l : Bool) (n mk : Nat) (h : k ≠ i) : joinN T i l n mk k = T k := by
  simp [joinN, subAddN, upd, h]
theorem join_at (T : Tab) (i : Fin 4) (l : Bool) (n mk : Nat) (long : Bool) :
    (joinN T i l n mk i).fe = (T i).fe ∧
    (joinN T i l n mk i).lo = (if (T i).lo = 0 ∨ mk < (T i).lo then mk else (T i).lo) ∧
    (joinN T i l n mk i).hi = (if mk > (T i).hi then mk else (T i).hi) ∧
    (joinN T i l n mk i).side long = (if l = long then (T i).side long + n else (T i).side long) := by
  cases l <;> cases long <;> simp [joinN, subAddN, upd, Slot.side]

/-- **Another record leaves (any non-opening update, any SyncRec / Split / exit).** Record `r` (epoch `er`, side `rL`) goes from
    `rM` to `nM` in its own slot. With exact accounting (if `r` shares the holder's slot and side, that slot counts both), the
    holder stays covered. -/
theorem cov_other (T : Tab) (E e er : Nat) (long rL : Bool) (m rlo rhi rM nM : Nat) (hT : TabOk T E) (hm : 0 < m)
    (hc : Cov T e long m rlo rhi) (i : Fin 4) (hi : coFindN T er = some i)
    (hacc : coFindN T e = some i → rL = long → m + rM ≤ (T i).side long) :
    Cov (subAddN T i rL rM nM) e long m rlo rhi := by
  obtain ⟨c, hcf, hside, hlo, hhi⟩ := hc
  obtain ⟨hci, _⟩ := find_spec hi
  have hsub : ∀ k, cand (subAddN T i rL rM nM) e k → cand T e k ∧ (subAddN T i rL rM nM k).fe = (T k).fe := by
    intro k hk
    by_cases hki : k = i
    · subst hki; have hf := (subAdd_at T k rL rM nM long).1
      exact ⟨⟨hci.1, by rw [← hf]; exact hk.2⟩, hf⟩
    · unfold cand at hk; rw [subAdd_other T i k rL rM nM hki] at hk ⊢; exact ⟨hk, rfl⟩
  by_cases hci' : c = i
  · subst hci'
    obtain ⟨f1, f2, f3, f4⟩ := subAdd_at T c rL rM nM long
    have hs : m ≤ (subAddN T c rL rM nM c).side long := by
      rw [f4]; split
      · rename_i hl; have := hacc hcf hl; omega
      · exact hside
    have hc' : cand (subAddN T c rL rM nM) e c :=
      ⟨live_of_side _ long (by omega), by rw [f1]; exact (find_spec hcf).1.2⟩
    exact ⟨c, find_keep T _ E e hT c hcf hsub hc', hs, by rw [f2]; exact hlo, by rw [f3]; exact hhi⟩
  · have he := subAdd_other T i c rL rM nM hci'
    have hc' : cand (subAddN T i rL rM nM) e c := by unfold cand; rw [he]; exact (find_spec hcf).1
    exact ⟨c, find_keep T _ E e hT c hcf hsub hc', by rw [he]; exact hside, by rw [he]; exact hlo, by rw [he]; exact hhi⟩

/-- **Any record's opening part joins a slot** (`coJoin` on a live slot, or on the slot `coCreate` just opened, whose first epoch is
    above the holder's): the holder stays covered. -/
theorem cov_join (T : Tab) (E e : Nat) (long nL : Bool) (m rlo rhi nM mark : Nat) (hT : TabOk T E) (hm : 0 < m) (hmk : 0 < mark)
    (hc : Cov T e long m rlo rhi) (i : Fin 4) (hli : (T i).live ∨ e < (T i).fe) :
    Cov (joinN T i nL nM mark) e long m rlo rhi := by
  obtain ⟨c, hcf, hside, hlo, hhi⟩ := hc
  obtain ⟨hcc, _⟩ := find_spec hcf
  have hsub : ∀ k, cand (joinN T i nL nM mark) e k → cand T e k ∧ (joinN T i nL nM mark k).fe = (T k).fe := by
    intro k hk
    by_cases hki : k = i
    · subst hki; have hf := (join_at T k nL nM mark long).1
      refine ⟨⟨?_, by rw [← hf]; exact hk.2⟩, hf⟩
      rcases hli with h | h
      · exact h
      · have := hk.2; rw [hf] at this; omega
    · unfold cand at hk; rw [join_other T i k nL nM mark hki] at hk ⊢; exact ⟨hk, rfl⟩
  by_cases hci' : c = i
  · subst hci'
    obtain ⟨f1, f2, f3, f4⟩ := join_at T c nL nM mark long
    have hlo0 := (hT.1 c hcc.1).2.1
    have hs : m ≤ (joinN T c nL nM mark c).side long := by rw [f4]; split <;> omega
    have hc' : cand (joinN T c nL nM mark) e c := ⟨live_of_side _ long (by omega), by rw [f1]; exact hcc.2⟩
    refine ⟨c, find_keep T _ E e hT c hcf hsub hc', hs, ?_, ?_⟩
    · rw [f2]; split <;> omega
    · rw [f3]; split <;> omega
  · have he := join_other T i c nL nM mark hci'
    have hc' : cand (joinN T i nL nM mark) e c := by unfold cand; rw [he]; exact hcc
    exact ⟨c, find_keep T _ E e hT c hcf hsub hc', by rw [he]; exact hside, by rw [he]; exact hlo, by rw [he]; exact hhi⟩

/-- The runtime's `coOldest skip`: the live slot with the smallest first epoch other than `skip`. -/
def oldStep (T : Tab) (skip : Option (Fin 4)) (best : Option (Fin 4)) (i : Fin 4) : Option (Fin 4) :=
  if ¬ (T i).live ∨ skip = some i then best
  else match best with
    | none => some i
    | some b => if (T i).fe < (T b).fe then some i else some b
def oldestN (T : Tab) (skip : Option (Fin 4)) : Option (Fin 4) :=
  oldStep T skip (oldStep T skip (oldStep T skip (oldStep T skip none 0) 1) 2) 3
def freeStep (T : Tab) (best : Option (Fin 4)) (i : Fin 4) : Option (Fin 4) :=
  match best with
  | some b => some b
  | none => if (T i).live then none else some i
def freeN (T : Tab) : Option (Fin 4) := freeStep T (freeStep T (freeStep T (freeStep T none 0) 1) 2) 3

/-- `coCreate lo hi`: a free slot, or (every slot live) merge the two oldest and take the freed one; it gets epoch `E + 1` and the
    range `[lo, hi]` with no records yet. Returns the new table, the new counter and the slot. -/
def createN (T : Tab) (E lo hi : Nat) : Tab × Nat × Option (Fin 4) :=
  let (T1, f) := match freeN T with
    | some f => (T, some f)
    | none => match oldestN T none with
      | some a => match oldestN T (some a) with
        | some b => (mergeN T a b, some b)
        | none => (T, none)
      | none => (T, none)
  match f with
  | some f => (upd T1 f { T1 f with fe := E + 1, lo := lo, hi := hi }, E + 1, some f)
  | none => (T1, E, none)

def FrGood (T : Tab) (best : Option (Fin 4)) (n : Nat) : Prop :=
  (∀ f, best = some f → ¬ (T f).live) ∧ (best = none → ∀ k : Fin 4, k.val < n → (T k).live)

theorem freeStep_good (T : Tab) (best : Option (Fin 4)) (i : Fin 4) (h : FrGood T best i.val) :
    FrGood T (freeStep T best i) (i.val + 1) := by
  obtain ⟨h1, h2⟩ := h
  cases best with
  | some b => exact ⟨h1, fun hn => by cases hn⟩
  | none =>
    by_cases hl : (T i).live
    · simp only [freeStep, hl, ite_true]
      refine ⟨fun f hf => (by cases hf), fun _ k hk => ?_⟩
      rcases fin_lt_succ i k hk with h | h
      · exact h2 rfl k h
      · subst h; exact hl
    · simp only [freeStep, hl, ite_false]
      exact ⟨fun f hf => (by cases hf; exact hl), fun hn => (by cases hn)⟩

theorem freeN_spec (T : Tab) : (∀ f, freeN T = some f → ¬ (T f).live) ∧ (freeN T = none → ∀ k, (T k).live) := by
  have h0 : FrGood T none 0 := ⟨fun f hf => (by cases hf), fun _ k hk => absurd hk (by omega)⟩
  obtain ⟨a, b⟩ := freeStep_good T _ 3 (freeStep_good T _ 2 (freeStep_good T _ 1 (freeStep_good T _ 0 h0)))
  exact ⟨a, fun hn k => b hn k k.isLt⟩

def OGood (T : Tab) (skip best : Option (Fin 4)) (n : Nat) : Prop :=
  (best = none → ∀ k : Fin 4, k.val < n → (T k).live → skip = some k) ∧
  (∀ b, best = some b → (T b).live ∧ skip ≠ some b ∧
    ∀ k : Fin 4, k.val < n → (T k).live → skip ≠ some k → (T b).fe ≤ (T k).fe)

theorem oldStep_good (T : Tab) (skip best : Option (Fin 4)) (i : Fin 4) (h : OGood T skip best i.val) :
    OGood T skip (oldStep T skip best i) (i.val + 1) := by
  obtain ⟨h1, h2⟩ := h
  by_cases hc : ¬ (T i).live ∨ skip = some i
  · simp only [oldStep, hc, ite_true]
    refine ⟨fun hb k hk hl => ?_, fun b hb => ?_⟩
    · rcases fin_lt_succ i k hk with h | h
      · exact h1 hb k h hl
      · subst h; exact hc.resolve_left (fun h => h hl)
    · obtain ⟨c1, c2, m⟩ := h2 b hb
      refine ⟨c1, c2, fun k hk hl hs => ?_⟩
      rcases fin_lt_succ i k hk with h | h
      · exact m k h hl hs
      · subst h; exact absurd (hc.resolve_left (fun h => h hl)) hs
  · have hli : (T i).live := Classical.byContradiction fun h => hc (Or.inl h)
    have hsi : skip ≠ some i := fun h => hc (Or.inr h)
    simp only [oldStep, hc, ite_false]
    cases best with
    | none =>
      refine ⟨fun hb => (by cases hb), fun b hb => ?_⟩
      cases hb
      refine ⟨hli, hsi, fun k hk hl hs => ?_⟩
      rcases fin_lt_succ i k hk with h | h
      · exact absurd (h1 rfl k h hl) hs
      · subst h; exact Nat.le_refl _
    | some b0 =>
      obtain ⟨c1, c2, m0⟩ := h2 b0 rfl
      simp only
      by_cases hlt : (T i).fe < (T b0).fe
      · simp only [hlt, ite_true]
        refine ⟨fun hb => (by cases hb), fun b hb => ?_⟩
        cases hb
        refine ⟨hli, hsi, fun k hk hl hs => ?_⟩
        rcases fin_lt_succ i k hk with h | h
        · have := m0 k h hl hs; omega
        · subst h; exact Nat.le_refl _
      · simp only [hlt, ite_false]
        refine ⟨fun hb => (by cases hb), fun b hb => ?_⟩
        cases hb
        refine ⟨c1, c2, fun k hk hl hs => ?_⟩
        rcases fin_lt_succ i k hk with h | h
        · exact m0 k h hl hs
        · subst h; omega

theorem oldestN_spec (T : Tab) (skip : Option (Fin 4)) :
    (oldestN T skip = none → ∀ k, (T k).live → skip = some k) ∧
    (∀ b, oldestN T skip = some b → (T b).live ∧ skip ≠ some b ∧ ∀ k, (T k).live → skip ≠ some k → (T b).fe ≤ (T k).fe) := by
  have h0 : OGood T skip none 0 := ⟨fun _ k hk => absurd hk (by omega), fun b hb => by cases hb⟩
  obtain ⟨a, b⟩ := oldStep_good T skip _ 3 (oldStep_good T skip _ 2 (oldStep_good T skip _ 1 (oldStep_good T skip _ 0 h0)))
  refine ⟨fun hn k hl => a hn k k.isLt hl, fun c hc => ?_⟩
  obtain ⟨c1, c2, m⟩ := b c hc
  exact ⟨c1, c2, fun k hl hs => m k k.isLt hl hs⟩

theorem merge_b (T : Tab) (a b : Fin 4) (h : a ≠ b) : mergeN T a b b = ⟨(T b).fe, 0, 0, (T b).lo, (T b).hi⟩ := by
  simp [mergeN, upd, Ne.symm h]
theorem merge_a (T : Tab) (a b : Fin 4) (h : a ≠ b) : mergeN T a b a = ⟨(T a).fe, (T a).aL + (T b).aL, (T a).aS + (T b).aS,
    if (T b).lo < (T a).lo then (T b).lo else (T a).lo, if (T b).hi > (T a).hi then (T b).hi else (T a).hi⟩ := by
  simp [mergeN, upd, h]
theorem merge_other (T : Tab) (a b k : Fin 4) (ha : k ≠ a) (hb : k ≠ b) : mergeN T a b k = T k := by
  simp [mergeN, upd, ha, hb]

theorem create_cases (T : Tab) (E lo hi : Nat) :
    (∃ f, freeN T = some f ∧ createN T E lo hi = (upd T f { T f with fe := E + 1, lo := lo, hi := hi }, E + 1, some f)) ∨
    (∃ a b, freeN T = none ∧ oldestN T none = some a ∧ oldestN T (some a) = some b ∧
      createN T E lo hi = (upd (mergeN T a b) b { mergeN T a b b with fe := E + 1, lo := lo, hi := hi }, E + 1, some b)) ∨
    ((createN T E lo hi).1 = T ∧ (createN T E lo hi).2.2 = none) := by
  cases hfr : freeN T with
  | some f => exact Or.inl ⟨f, rfl, by simp only [createN, hfr]⟩
  | none =>
    cases ha : oldestN T none with
    | none => right; right; simp [createN, hfr, ha]
    | some a =>
      cases hb : oldestN T (some a) with
      | none => right; right; simp [createN, hfr, ha, hb]
      | some b => exact Or.inr (Or.inl ⟨a, b, rfl, rfl, hb, by simp only [createN, hfr, ha, hb]⟩)

/-- The merge case of `createN`: facts on the new table. -/
theorem merge_case (T : Tab) (E lo hi : Nat) (a b : Fin 4) (hfr : freeN T = none) (ha : oldestN T none = some a)
    (hb : oldestN T (some a) = some b) :
    let T' := upd (mergeN T a b) b { mergeN T a b b with fe := E + 1, lo := lo, hi := hi }
    a ≠ b ∧ (∀ k, (T k).live) ∧ (∀ k, (T a).fe ≤ (T k).fe) ∧ (∀ k, k ≠ a → (T b).fe ≤ (T k).fe) ∧
    (T' b).fe = E + 1 ∧ (T' b).lo = lo ∧ (T' b).hi = hi ∧ (T' b).aL = 0 ∧ (T' b).aS = 0 ∧
    T' a = ⟨(T a).fe, (T a).aL + (T b).aL, (T a).aS + (T b).aS,
      if (T b).lo < (T a).lo then (T b).lo else (T a).lo, if (T b).hi > (T a).hi then (T b).hi else (T a).hi⟩ ∧
    (∀ k, k ≠ a → k ≠ b → T' k = T k) := by
  intro T'
  have hall := (freeN_spec T).2 hfr
  obtain ⟨-, -, hamin⟩ := (oldestN_spec T none).2 a ha
  obtain ⟨-, hab', hbmin⟩ := (oldestN_spec T (some a)).2 b hb
  have hab : a ≠ b := fun h => hab' (h ▸ rfl)
  refine ⟨hab, hall, fun k => hamin k (hall k) (by simp), fun k hk => hbmin k (hall k) (fun h => hk (Option.some.inj h).symm),
    ?_, ?_, ?_, ?_, ?_, ?_, fun k hka hkb => ?_⟩
  · simp [T', upd_same]
  · simp [T', upd_same]
  · simp [T', upd_same]
  · simp [T', upd_same, merge_b T a b hab]
  · simp [T', upd_same, merge_b T a b hab]
  · simp only [T']; rw [upd_other _ b a _ hab, merge_a T a b hab]
  · simp only [T']; rw [upd_other _ b k _ hkb, merge_other T a b k hka hkb]

theorem create_struct (T : Tab) (E lo hi : Nat) (f : Fin 4) (hT : TabOk T E) (hf : (createN T E lo hi).2.2 = some f) :
    ((createN T E lo hi).1 f).fe = E + 1 ∧ ((createN T E lo hi).1 f).lo = lo ∧ ((createN T E lo hi).1 f).hi = hi ∧
    ((createN T E lo hi).1 f).aL = 0 ∧ ((createN T E lo hi).1 f).aS = 0 ∧
    (∀ k, k ≠ f → ((createN T E lo hi).1 k).live →
      ((createN T E lo hi).1 k).fe ≤ E ∧ 0 < ((createN T E lo hi).1 k).lo ∧ ((createN T E lo hi).1 k).lo ≤ ((createN T E lo hi).1 k).hi) ∧
    (∀ k k', k ≠ f → k' ≠ f → ((createN T E lo hi).1 k).live → ((createN T E lo hi).1 k').live →
      ((createN T E lo hi).1 k).fe = ((createN T E lo hi).1 k').fe → k = k') := by
  rcases create_cases T E lo hi with ⟨f0, hfr, hcr⟩ | ⟨a, b, hfr, ha, hb, hcr⟩ | ⟨_, hcr⟩
  · rw [hcr] at hf ⊢; simp only [Option.some.injEq] at hf; subst hf
    have hfd := (freeN_spec T).1 f0 hfr
    unfold Slot.live at hfd
    refine ⟨by simp [upd_same], by simp [upd_same], by simp [upd_same], by simp [upd_same]; omega,
      by simp [upd_same]; omega, fun k hk hl => ?_, fun k k' hk hk' hl hl' he => ?_⟩
    · simp only at hl ⊢; rw [upd_other T f0 k _ hk] at hl ⊢
      have := hT.1 k hl; omega
    · simp only at hl hl' he; rw [upd_other T f0 k _ hk] at hl he; rw [upd_other T f0 k' _ hk'] at hl' he
      exact hT.2 k k' hl hl' he
  · rw [hcr] at hf ⊢; simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨hab, hall, -, -, b1, b2, b3, b4, b5, hTa, hTo⟩ := merge_case T E lo hi a b hfr ha hb
    simp only at b1 b2 b3 b4 b5 hTa hTo ⊢
    have hfe : ∀ k, k ≠ b → (upd (mergeN T a b) b { mergeN T a b b with fe := E + 1, lo := lo, hi := hi } k).fe = (T k).fe := by
      intro k hkb; by_cases hka : k = a
      · subst hka; rw [hTa]
      · rw [hTo k hka hkb]
    refine ⟨b1, b2, b3, b4, b5, fun k hk hl => ?_, fun k k' hk hk' _ _ he => ?_⟩
    · by_cases hka : k = a
      · subst hka; rw [hTa]
        have h1 := hT.1 k (hall k); have h2 := hT.1 b (hall b)
        simp only; refine ⟨by omega, ?_, ?_⟩ <;> (repeat' split) <;> omega
      · rw [hTo k hka hk] at hl ⊢; have := hT.1 k hl; omega
    · rw [hfe k hk, hfe k' hk'] at he; exact hT.2 k k' (hall k) (hall k') he
  · rw [hcr] at hf; cases hf

/-- **Opening a new cohort (with a merge of the two oldest when every slot is live) keeps every covered holder covered** (its epoch
    is at most the counter: every record's epoch was some cohort's first epoch). -/
theorem cov_create (T : Tab) (E e : Nat) (long : Bool) (m rlo rhi lo hi : Nat) (hT : TabOk T E) (hm : 0 < m) (he : e ≤ E)
    (hc : Cov T e long m rlo rhi) : Cov (createN T E lo hi).1 e long m rlo rhi := by
  obtain ⟨c, hcf, hside, hlo, hhi⟩ := hc
  obtain ⟨hcc, hmax⟩ := find_spec hcf
  rcases create_cases T E lo hi with ⟨f, hfr, hcr⟩ | ⟨a, b, hfr, ha, hb, hcr⟩ | ⟨hcr, _⟩
  · rw [hcr]; show Cov (upd T f { T f with fe := E + 1, lo := lo, hi := hi }) e long m rlo rhi
    have hfd := (freeN_spec T).1 f hfr
    have hcf' : c ≠ f := fun h => hfd (h ▸ hcc.1)
    have hfd' : ¬ (upd T f { T f with fe := E + 1, lo := lo, hi := hi } f).live := by
      rw [upd_same]; exact hfd
    have hsub : ∀ k, cand (upd T f { T f with fe := E + 1, lo := lo, hi := hi }) e k →
        cand T e k ∧ (upd T f { T f with fe := E + 1, lo := lo, hi := hi } k).fe = (T k).fe := by
      intro k hk; by_cases hkf : k = f
      · subst hkf; exact absurd hk.1 hfd'
      · unfold cand at hk; rw [upd_other T f k _ hkf] at hk ⊢; exact ⟨hk, rfl⟩
    have he := upd_other T f c { T f with fe := E + 1, lo := lo, hi := hi } hcf'
    have hc' : cand (upd T f { T f with fe := E + 1, lo := lo, hi := hi }) e c := by unfold cand; rw [he]; exact hcc
    exact ⟨c, find_keep T _ E e hT c hcf hsub hc', by rw [he]; exact hside, by rw [he]; exact hlo, by rw [he]; exact hhi⟩
  · rw [hcr]
    obtain ⟨hab, hall, hamin, hbmin, -, -, -, b4, b5, hTa, hTo⟩ := merge_case T E lo hi a b hfr ha hb
    simp only at b4 b5 hTa hTo ⊢
    generalize upd (mergeN T a b) b { mergeN T a b b with fe := E + 1, lo := lo, hi := hi } = T' at *
    have hbd : ¬ (T' b).live := by unfold Slot.live; omega
    have hlivea : (T' a).live := by
      have := hall a; rw [hTa]; unfold Slot.live at this ⊢; simp only; omega
    have hfea : (T' a).fe = (T a).fe := by rw [hTa]
    have hsub : ∀ k, cand T' e k → cand T e k ∧ (T' k).fe = (T k).fe := by
      intro k hk
      by_cases hkb : k = b
      · subst hkb; exact absurd hk.1 hbd
      by_cases hka : k = a
      · subst hka; exact ⟨⟨hall k, by rw [← hfea]; exact hk.2⟩, hfea⟩
      · unfold cand at hk; rw [hTo k hka hkb] at hk ⊢; exact ⟨hk, rfl⟩
    by_cases hcb : c = b
    · subst hcb
      have hfe_ab := hamin c
      have hca' : cand T' e a := ⟨hlivea, by rw [hfea]; have := hcc.2; omega⟩
      have hnone : ∀ k, cand T' e k → k = a := by
        intro k hk
        refine Classical.byContradiction fun hka => ?_
        by_cases hkc : k = c
        · rw [hkc] at hk; exact hbd hk.1
        · unfold cand at hk; rw [hTo k hka hkc] at hk
          have h1 := hmax k hk
          have h2 := hbmin k hka
          exact hkc (hT.2 k c hk.1 (hall c) (by omega))
      refine ⟨a, find_uniq T' e a hca' (fun k hk => by rw [hnone k hk]; exact Nat.le_refl _) (fun k hk _ => hnone k hk),
        ?_, ?_, ?_⟩
      · rw [hTa]; unfold Slot.side at hside ⊢; cases long <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hside ⊢ <;> omega
      · rw [hTa]; simp only; split <;> omega
      · rw [hTa]; simp only; split <;> omega
    · have hc' : cand T' e c := by
        by_cases hca : c = a
        · rw [hca]; exact ⟨hlivea, by rw [hfea]; rw [hca] at hcc; exact hcc.2⟩
        · unfold cand; rw [hTo c hca hcb]; exact hcc
      refine ⟨c, find_keep T T' E e hT c hcf hsub hc', ?_⟩
      by_cases hca : c = a
      · subst hca; rw [hTa]
        refine ⟨?_, ?_, ?_⟩
        · unfold Slot.side at hside ⊢; cases long <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hside ⊢ <;> omega
        · simp only; split <;> omega
        · simp only; split <;> omega
      · rw [hTo c hca hcb]; exact ⟨hside, hlo, hhi⟩
  · rw [hcr]; exact ⟨c, hcf, hside, hlo, hhi⟩

/-- `createN` keeps the table invariants (the new slot's first epoch `E + 1` is above every live one) once the new slot is
    joined with a positive magnitude at a mark inside `[lo, hi]`. -/
theorem create_join_ok (T : Tab) (E lo hi : Nat) (long : Bool) (nM mark : Nat) (hT : TabOk T E) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (hmk : lo ≤ mark ∧ mark ≤ hi) (hn : 0 < nM) (f : Fin 4) (hf : (createN T E lo hi).2.2 = some f) :
    TabOk (joinN (createN T E lo hi).1 f long nM mark) (E + 1) := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := create_struct T E lo hi f hT hf
  generalize (createN T E lo hi).1 = T' at *
  obtain ⟨f1, f2, f3, f4⟩ := join_at T' f long nM mark long
  refine ⟨fun i hi => ?_, fun i j hi hj hij => ?_⟩
  · by_cases hif : i = f
    · subst hif; rw [f1, f2, f3, s1, s2, s3]
      refine ⟨by omega, ?_, ?_⟩ <;> (repeat' split) <;> omega
    · rw [join_other T' f i _ _ _ hif] at hi ⊢; have := s6 i hif hi; omega
  · by_cases hif : i = f <;> by_cases hjf : j = f
    · rw [hif, hjf]
    · subst hif; rw [join_other T' i j _ _ _ hjf] at hj hij; rw [f1, s1] at hij; have := (s6 j hjf hj).1; omega
    · subst hjf; rw [join_other T' j i _ _ _ hif] at hi hij; rw [f1, s1] at hij; have := (s6 i hif hi).1; omega
    · rw [join_other _ _ i _ _ _ hif] at hi hij; rw [join_other _ _ j _ _ _ hjf] at hj hij; exact s7 i j hif hjf hi hj hij

/-- **The holder's own continuing open** (`coCont`, its slot `c` live; its old magnitude `rM` leaves, `nM` enters): extended in
    place, the holder is covered with its new hull `[min(rlo, mark), max(rhi, mark)]` and magnitude `nM`. -/
theorem cov_own_cont (T : Tab) (E e : Nat) (long : Bool) (rM nM rlo rhi mark : Nat) (hT : TabOk T E) (hmk : 0 < mark)
    (hn : 0 < nM) (c : Fin 4) (hcf : coFindN T e = some c) (hcl : rlo ≤ rhi) (hcov : (T c).lo ≤ rlo ∧ rhi ≤ (T c).hi)
    (hacc : rM ≤ (T c).side long) :
    Cov (joinN (subAddN T c long rM 0) c long nM mark) e long nM (min rlo mark) (max rhi mark) := by
  obtain ⟨hcc, _⟩ := find_spec hcf
  have hlo0 := (hT.1 c hcc.1).2.1
  obtain ⟨g1, g2, g3, g4⟩ := subAdd_at T c long rM 0 long
  obtain ⟨f1, f2, f3, f4⟩ := join_at (subAddN T c long rM 0) c long nM mark long
  simp only [↓reduceIte] at g4 f4
  have hoth : ∀ k, k ≠ c → joinN (subAddN T c long rM 0) c long nM mark k = T k := fun k hk => by
    rw [join_other _ c k _ _ _ hk, subAdd_other T c k _ _ _ hk]
  have hsub : ∀ k, cand (joinN (subAddN T c long rM 0) c long nM mark) e k →
      cand T e k ∧ (joinN (subAddN T c long rM 0) c long nM mark k).fe = (T k).fe := by
    intro k hk; by_cases hkc : k = c
    · subst hkc; exact ⟨hcc, by rw [f1, g1]⟩
    · unfold cand at hk; rw [hoth k hkc] at hk ⊢; exact ⟨hk, rfl⟩
  have hc' : cand (joinN (subAddN T c long rM 0) c long nM mark) e c :=
    ⟨live_of_side _ long (by rw [f4]; omega), by rw [f1, g1]; exact hcc.2⟩
  refine ⟨c, find_keep T _ E e hT c hcf hsub hc', by rw [f4]; omega, ?_, ?_⟩
  · rw [f2, g2]; split <;> omega
  · rw [f3, g3]; split <;> omega

/-- **... or moved to a new cohort with range = the hull of its old cohort and the mark**: covered under the new epoch `E + 1`. -/
theorem cov_own_moved (T : Tab) (E : Nat) (long : Bool) (nM lo hi rlo rhi mark : Nat) (hT : TabOk T E) (hn : 0 < nM)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hmk : lo ≤ mark ∧ mark ≤ hi) (hr : lo ≤ rlo ∧ rhi ≤ hi) (f : Fin 4)
    (hf : (createN T E lo hi).2.2 = some f) :
    Cov (joinN (createN T E lo hi).1 f long nM mark) (E + 1) long nM rlo rhi := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := create_struct T E lo hi f hT hf
  generalize (createN T E lo hi).1 = T' at *
  obtain ⟨f1, f2, f3, f4⟩ := join_at T' f long nM mark long
  simp only [↓reduceIte] at f4
  have hside : (T' f).side long = 0 := by unfold Slot.side; cases long <;> simp [s4, s5]
  have hc' : cand (joinN T' f long nM mark) (E + 1) f :=
    ⟨live_of_side _ long (by rw [f4]; omega), by rw [f1, s1]; exact Nat.le_refl _⟩
  refine ⟨f, find_uniq _ _ f hc' ?_ ?_, by rw [f4]; omega, ?_, ?_⟩
  · intro k hk; by_cases hkf : k = f
    · rw [hkf]; exact Nat.le_refl _
    · unfold cand at hk; rw [join_other T' f k _ _ _ hkf] at hk ⊢; rw [f1, s1]; have := (s6 k hkf hk.1).1; omega
  · intro k hk heq; by_cases hkf : k = f
    · exact hkf
    · unfold cand at hk; rw [join_other T' f k _ _ _ hkf] at hk heq; rw [f1, s1] at heq
      have := (s6 k hkf hk.1).1; omega
  · rw [f2, s2]; split <;> omega
  · rw [f3, s3]; split <;> omega

/-- **A fresh open joining the newest live cohort** (epoch = that cohort's first epoch): covered with hull `[mark, mark]`. -/
theorem cov_own_fresh (T : Tab) (E : Nat) (long : Bool) (nM mark : Nat) (hT : TabOk T E) (hn : 0 < nM) (hmk : 0 < mark)
    (n : Fin 4) (hnf : coFindN T E = some n) :
    Cov (joinN T n long nM mark) (T n).fe long nM mark mark := by
  obtain ⟨hcn, hmaxn⟩ := find_spec hnf
  obtain ⟨f1, f2, f3, f4⟩ := join_at T n long nM mark long
  simp only [↓reduceIte] at f4
  have hc' : cand (joinN T n long nM mark) (T n).fe n := ⟨live_of_side _ long (by rw [f4]; omega), by rw [f1]; exact Nat.le_refl _⟩
  refine ⟨n, find_uniq _ _ n hc' ?_ ?_, by rw [f4]; omega, by rw [f2]; split <;> omega, by rw [f3]; split <;> omega⟩
  · intro k hk; by_cases hkn : k = n
    · subst hkn; exact Nat.le_refl _
    · unfold cand at hk; rw [join_other T n k _ _ _ hkn] at hk ⊢; rw [f1]
      exact hmaxn k ⟨hk.1, (hT.1 k hk.1).1⟩
  · intro k hk heq; by_cases hkn : k = n
    · exact hkn
    · unfold cand at hk; rw [join_other T n k _ _ _ hkn] at hk heq; rw [f1] at heq
      exact hT.2 k n hk.1 hcn.1 heq

/-! ### Rounding: the runtime's per-cohort charge is at least the exact one -/

/-- The runtime fee bound of one cohort (`coChargeOne`, Nat): `⌈⌈aL·qhi/1e6⌉·fee/1e4⌉ + ⌈⌈aS·x/1e6⌉·fee/1e4⌉`,
    `qhi = hi + ⌈hi·σ/1e4⌉`. -/
def feeN (σ fee hi aL aS x : Nat) : Nat :=
  cdivN (cdivN (aL * (hi + upN hi σ)) 1000000 * fee) 10000 + cdivN (cdivN (aS * x) 1000000 * fee) 10000

/-- **The runtime fee bound is at least the exact one.** -/
theorem fee_sound (σ fee lo hi aL aS x : Nat) :
    feeX σ fee ⟨aL, aS, lo, hi⟩ x ≤ 100000000000000 * (feeN σ fee hi aL aS x : Int) := by
  have hA : aL * fee * (hi * (10000 + σ)) ≤
      100000000000000 * cdivN (cdivN (aL * (hi + upN hi σ)) 1000000 * fee) 10000 := by
    have m1 := Nat.mul_le_mul_left (aL * fee) (pSig_ge hi σ)
    unfold pSigN at m1
    have m2 := Nat.mul_le_mul_left (10000 * fee) (le_mul_cdivN (aL * (hi + upN hi σ)) 1000000 (by decide))
    have m3 := Nat.mul_le_mul_left 10000000000
      (le_mul_cdivN (cdivN (aL * (hi + upN hi σ)) 1000000 * fee) 10000 (by decide))
    generalize cdivN (aL * (hi + upN hi σ)) 1000000 = C1 at *
    generalize cdivN (C1 * fee) 10000 = C2 at *
    generalize hi + upN hi σ = P at *
    have e1 : aL * fee * (10000 * P) = 10000 * fee * (aL * P) := by grind
    have e2 : 10000 * fee * (1000000 * C1) = 10000000000 * (C1 * fee) := by grind
    have e3 : 10000000000 * (10000 * C2) = 100000000000000 * C2 := by grind
    omega
  have hB : aS * fee * 10000 * x ≤ 100000000000000 * cdivN (cdivN (aS * x) 1000000 * fee) 10000 := by
    have m2 := Nat.mul_le_mul_left (10000 * fee) (le_mul_cdivN (aS * x) 1000000 (by decide))
    have m3 := Nat.mul_le_mul_left 10000000000 (le_mul_cdivN (cdivN (aS * x) 1000000 * fee) 10000 (by decide))
    generalize cdivN (aS * x) 1000000 = D1 at *
    generalize cdivN (D1 * fee) 10000 = D2 at *
    have e0 : aS * fee * 10000 * x = 10000 * fee * (aS * x) := by grind
    have e2 : 10000 * fee * (1000000 * D1) = 10000000000 * (D1 * fee) := by grind
    have e3 : 10000000000 * (10000 * D2) = 100000000000000 * D2 := by grind
    omega
  have hN := Int.ofNat_le.mpr (Nat.add_le_add hA hB)
  unfold feeN feeX
  simp only [Int.natCast_add, Int.natCast_mul, show ((10000 : Nat) : Int) = 10000 from rfl] at hN ⊢
  omega

/-- **The runtime's charge of one cohort (`coChargeOne` = v8f's `chargeN` + `feeN`) is at least the exact `chC`.** -/
theorem chC_sound (σ fee lo hi aL aS x : Nat) (hσ : σ ≤ 10000) (hlo : 0 < lo) :
    chC σ fee ⟨aL, aS, lo, hi⟩ x ≤ 100000000000000 * ((chargeN σ lo hi aL aS x + feeN σ fee hi aL aS x : Nat) : Int) := by
  have c := charge_sound σ lo hi aL aS x hσ hlo
  have f := fee_sound σ fee lo hi aL aS x
  unfold chC
  simp only [Int.natCast_add] at c f ⊢
  omega

/-! ## Layer 3 -/

/-- **Holder safety (I-A2 per cohort).** If the holder is covered by a live cohort whose range is the cohort `c` of the lock model
    (same range), and the lock holds at every mark of `c`'s range, it holds at every mark where the holder opened. -/
theorem holder_safe (σ im fee mm : Int) (cs : List Co) (E s p aL aS : Int) (c : Co) (hc : c ∈ cs)
    (hlock : ∀ x, c.lo ≤ x → x ≤ c.hi → lockC σ im fee mm cs E s p aL aS x) (rlo rhi : Int) (hr : c.lo ≤ rlo ∧ rhi ≤ c.hi) :
    ∀ x, rlo ≤ x → x ≤ rhi → lockC σ im fee mm cs E s p aL aS x :=
  fun x h1 h2 => hlock x (by omega) (by omega)


/-! ## Round 2 (PREREVIEW-A MED-1 / HIGH-1): the hull charge, the adjacent merge, a fresh open joining any cohort

**MED-1 (runtime `coCharge` / `coChargeStep` / `coEndOk`).** At an end `x` of live cohort `k`, every cohort `j` is charged on the
HULL of its range and `k`'s (`hullK k`): long band top `max(hi_j, hi_k)(1 + σ)`, short band bottom `min(lo_j, lo_k)(1 − σ)`.
`lockK … k` is that lock. `cohort_lock_k`: its two ends cover `k`'s range. `exit_long_k` / `exit_short_k`: an exit of a record of
ANY cohort `j` inside the hull band of `j` and `k` keeps `lockK … k` at every `x ≥ 0`; `exit_in_band_k`: an exit price inside
`k`'s own band is inside every such hull band. `run_inv_k` / `run_inv_k_band`: the per-cohort run invariant. (The runtime adds a
nonnegative receivers' term `rx` to the charge: dropping it only weakens the runtime check, so the model's check is implied.) -/

/-- Cohort `c` as charged at an end of cohort `k` (`coChargeStep`): its sums on the hull of its range and `k`'s. -/
def hullK (k c : Co) : Co := { c with lo := min c.lo k.lo, hi := max c.hi k.hi }

/-- The round-2 lock at `x` for cohort `k`: every cohort charged on its hull with `k` (`coEndOk` at `x ∈ {lo_k, hi_k}`). -/
def lockK (σ im fee mm : Int) (cs : List Co) (k : Co) (E s p aL aS x : Int) : Prop :=
  lockC σ im fee mm (cs.map (hullK k)) E s p aL aS x

theorem hullK_ok (k c : Co) (hk : 0 ≤ k.lo) (hc : CoOk c) : CoOk (hullK k c) := by
  obtain ⟨a, b, d, e⟩ := hc
  refine ⟨a, b, ?_, ?_⟩ <;> simp only [hullK] <;> omega

theorem hullK_congr {k k' : Co} (h1 : k'.lo = k.lo) (h2 : k'.hi = k.hi) : hullK k' = hullK k := by
  funext c; simp only [hullK, h1, h2]

theorem lockK_congr (σ im fee mm : Int) (cs : List Co) {k k' : Co} (h1 : k'.lo = k.lo) (h2 : k'.hi = k.hi)
    (E s p aL aS x : Int) : lockK σ im fee mm cs k' E s p aL aS x ↔ lockK σ im fee mm cs k E s p aL aS x := by
  unfold lockK; rw [hullK_congr h1 h2]

theorem map_modify_hull (k : Co) (f : Co → Co) (hf : ∀ c, hullK k (f c) = f (hullK k c)) :
    ∀ (cs : List Co) (j : Nat), (cs.modify j f).map (hullK k) = (cs.map (hullK k)).modify j f
  | [], _ => by simp
  | c :: cs, 0 => by simp [hf]
  | c :: cs, j+1 => by simp [map_modify_hull k f hf cs j]

theorem map_decL (k : Co) (cs : List Co) (j : Nat) (u : Int) : (decL cs j u).map (hullK k) = decL (cs.map (hullK k)) j u :=
  map_modify_hull k (fun c => { c with aL := c.aL - u }) (fun _ => rfl) cs j

theorem map_decS (k : Co) (cs : List Co) (j : Nat) (v : Int) : (decS cs j v).map (hullK k) = decS (cs.map (hullK k)) j v :=
  map_modify_hull k (fun c => { c with aS := c.aS - v }) (fun _ => rfl) cs j

/-- **Ends suffice for cohort `k` under the hull charge.** -/
theorem cohort_lock_k (σ im fee mm : Int) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 10000) (hfee : 0 ≤ fee) (cs : List Co)
    (hcs : ∀ c ∈ cs, CoOk c) (k : Co) (hk : 0 ≤ k.lo) (E s p aL aS : Int)
    (hlo : lockK σ im fee mm cs k E s p aL aS k.lo) (hhi : lockK σ im fee mm cs k E s p aL aS k.hi) :
    ∀ x, k.lo ≤ x → x ≤ k.hi → lockK σ im fee mm cs k E s p aL aS x := by
  intro x h1 h2
  have hcs' : ∀ c ∈ cs.map (hullK k), CoOk c := by
    intro c hc; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc; exact hullK_ok k d hk (hcs d hd)
  have hconv := conv_add (reqX_conv σ im fee mm (Anchor.wI s aL aS) (Anchor.lstarI s aL aS) k.lo k.hi)
    (chSum_conv σ fee hσ hσ1 hfee _ hcs' k.lo k.hi)
  have he : ∀ y, eqX E s p y = (s * 100000000) * y + (E - s * p * 100000000) := fun y => by unfold eqX; grind
  unfold lockK lockC at hlo hhi ⊢
  rw [he] at hlo hhi ⊢
  exact endpoints (r := fun y => reqX σ im fee mm (Anchor.wI s aL aS) (Anchor.lstarI s aL aS) y
    + chSum σ fee (cs.map (hullK k)) y) _ _ hconv hlo hhi x h1 h2

/-- **A long record of ANY cohort `j` exits at `q ≤ max(hi_j, hi_k)(1 + σ)`, paying the fee: `k`'s hull lock survives at every
    `x ≥ 0`.** -/
theorem exit_long_k (σ im fee mm : Int) (hσ : 0 ≤ σ) (him : 0 ≤ im) (hfee : 0 ≤ fee) (hmm : 0 ≤ mm)
    (cs : List Co) (k : Co) (j : Nat) (hj : j < cs.length) (E s p aL aS u q x : Int) (hx : 0 ≤ x) (hu : 0 ≤ u)
    (huL : u ≤ aL) (huj : u ≤ (cs[j]'hj).aL) (haS : 0 ≤ aS) (hq : q * 10000 ≤ max (cs[j]'hj).hi k.hi * (10000 + σ))
    (h : lockK σ im fee mm cs k E s p aL aS x) :
    lockK σ im fee mm (decL cs j u) k (E + u * (p - q) * 100000000 - u * q * fee * 10000) (s + u) p (aL - u) aS x := by
  unfold lockK at h ⊢
  rw [map_decL]
  have hj' : j < (cs.map (hullK k)).length := by simpa using hj
  have hg : (cs.map (hullK k))[j]'hj' = hullK k (cs[j]'hj) := by simp
  exact exit_long_c σ im fee mm hσ him hfee hmm _ j hj' E s p aL aS u q x hx hu huL (by rw [hg]; exact huj) haS
    (by rw [hg]; exact hq) h

/-- **... and a short record's** (`min(lo_j, lo_k)(1 − σ) ≤ q`). -/
theorem exit_short_k (σ im fee mm : Int) (hσ : 0 ≤ σ) (him : 0 ≤ im) (hfee : 0 ≤ fee) (hfee1 : fee ≤ 10000) (hmm : 0 ≤ mm)
    (cs : List Co) (k : Co) (j : Nat) (hj : j < cs.length) (E s p aL aS v q x : Int) (hx : 0 ≤ x) (hv : 0 ≤ v)
    (hvS : v ≤ aS) (hvj : v ≤ (cs[j]'hj).aS) (haL : 0 ≤ aL) (hq : min (cs[j]'hj).lo k.lo * (10000 - σ) ≤ q * 10000)
    (h : lockK σ im fee mm cs k E s p aL aS x) :
    lockK σ im fee mm (decS cs j v) k (E + v * (q - p) * 100000000 - v * q * fee * 10000) (s - v) p aL (aS - v) x := by
  unfold lockK at h ⊢
  rw [map_decS]
  have hj' : j < (cs.map (hullK k)).length := by simpa using hj
  have hg : (cs.map (hullK k))[j]'hj' = hullK k (cs[j]'hj) := by simp
  exact exit_short_c σ im fee mm hσ him hfee hfee1 hmm _ j hj' E s p aL aS v q x hx hv hvS (by rw [hg]; exact hvj) haL
    (by rw [hg]; exact hq) h

/-- An exit price inside `k`'s own band is inside the hull band of `k` and any cohort `c`. -/
theorem hull_band (σ : Int) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 10000) (c k : Co) (q : Int)
    (h1 : k.lo * (10000 - σ) ≤ q * 10000) (h2 : q * 10000 ≤ k.hi * (10000 + σ)) :
    q * 10000 ≤ max c.hi k.hi * (10000 + σ) ∧ min c.lo k.lo * (10000 - σ) ≤ q * 10000 := by
  have a := Int.mul_le_mul_of_nonneg_right (Int.le_max_right c.hi k.hi) (show (0:Int) ≤ 10000 + σ by omega)
  have b := Int.mul_le_mul_of_nonneg_right (Int.min_le_right c.lo k.lo) (show (0:Int) ≤ 10000 - σ by omega)
  omega

/-- **A2 for holders of `k` (MED-1 closed).** While the exit price is inside `k`'s own band, a covered exit of a record of ANY
    cohort `j` (long or short, paying the fee) keeps `k`'s hull lock at every `x ≥ 0`. -/
theorem exit_in_band_k (σ im fee mm : Int) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 10000) (him : 0 ≤ im) (hfee : 0 ≤ fee)
    (hfee1 : fee ≤ 10000) (hmm : 0 ≤ mm) (cs : List Co) (k : Co) (j : Nat) (hj : j < cs.length) (E s p aL aS q x : Int)
    (hx : 0 ≤ x) (hband : k.lo * (10000 - σ) ≤ q * 10000 ∧ q * 10000 ≤ k.hi * (10000 + σ))
    (h : lockK σ im fee mm cs k E s p aL aS x) :
    (∀ u, 0 ≤ u → u ≤ aL → u ≤ (cs[j]'hj).aL → 0 ≤ aS →
      lockK σ im fee mm (decL cs j u) k (E + u * (p - q) * 100000000 - u * q * fee * 10000) (s + u) p (aL - u) aS x) ∧
    (∀ v, 0 ≤ v → v ≤ aS → v ≤ (cs[j]'hj).aS → 0 ≤ aL →
      lockK σ im fee mm (decS cs j v) k (E + v * (q - p) * 100000000 - v * q * fee * 10000) (s - v) p aL (aS - v) x) := by
  have hb := hull_band σ hσ hσ1 (cs[j]'hj) k q hband.1 hband.2
  exact ⟨fun u hu huL huj haS => exit_long_k σ im fee mm hσ him hfee hmm cs k j hj E s p aL aS u q x hx hu huL huj haS hb.1 h,
    fun v hv hvS hvj haL => exit_short_k σ im fee mm hσ him hfee hfee1 hmm cs k j hj E s p aL aS v q x hx hv hvS hvj haL
      hb.2 h⟩

theorem shrinks_map (k : Co) : ∀ (cs cs' : List Co), Shrinks cs' cs → Shrinks (cs'.map (hullK k)) (cs.map (hullK k))
  | [], [], _ => trivial
  | c :: cs, c' :: cs', hsh => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hsh
    simp only [List.map_cons, Shrinks, hullK]
    exact ⟨by rw [h1], by rw [h2], h3, h4, h5, h6, shrinks_map k cs cs' h7⟩
  | [], _ :: _, hsh => absurd hsh (by simp [Shrinks])
  | _ :: _, [], hsh => absurd hsh (by simp [Shrinks])

/-- **Lower sums keep `k`'s hull lock at every `x ≥ 0`** (SyncRec; `k'` = `k` with its sums lowered, same range). -/
theorem shrink_keeps_k (σ im fee mm : Int) (hσ : 0 ≤ σ) (him : 0 ≤ im) (hfee : 0 ≤ fee) (hmm : 0 ≤ mm)
    (cs cs' : List Co) (hcs : ∀ c ∈ cs, CoOk c) (hsh : Shrinks cs' cs) (k k' : Co) (hk : 0 ≤ k.lo) (hlo : k'.lo = k.lo)
    (hhi : k'.hi = k.hi) (E s p aL aS aL' aS' x : Int) (hx : 0 ≤ x)
    (h1 : 0 ≤ aL') (h2 : aL' ≤ aL) (h3 : 0 ≤ aS') (h4 : aS' ≤ aS)
    (h : lockK σ im fee mm cs k E s p aL aS x) : lockK σ im fee mm cs' k' E s p aL' aS' x := by
  rw [lockK_congr σ im fee mm cs' hlo hhi]
  have hcs' : ∀ c ∈ cs.map (hullK k), CoOk c := by
    intro c hc; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc; exact hullK_ok k d hk (hcs d hd)
  exact shrink_keeps σ im fee mm hσ him hfee hmm _ _ hcs' (shrinks_map k cs cs' hsh) E s p aL aS aL' aS' x hx h1 h2 h3 h4 h

theorem map_eraseIdx_hull (k : Co) : ∀ (cs : List Co) (j : Nat), (cs.eraseIdx j).map (hullK k) = (cs.map (hullK k)).eraseIdx j
  | [], _ => rfl
  | c :: cs, 0 => by simp
  | c :: cs, j+1 => by simp [map_eraseIdx_hull k cs j]

/-- **A cohort with zero sums dropping out leaves `k`'s hull lock unchanged** (at every mark). -/
theorem drop_empty_k (σ im fee mm : Int) (cs : List Co) (j : Nat) (hj : j < cs.length) (h0 : (cs[j]'hj).aL = 0)
    (h1 : (cs[j]'hj).aS = 0) (k : Co) (E s p aL aS x : Int) :
    lockK σ im fee mm (cs.eraseIdx j) k E s p aL aS x ↔ lockK σ im fee mm cs k E s p aL aS x := by
  have hj' : j < (cs.map (hullK k)).length := by simpa using hj
  have hg : (cs.map (hullK k))[j]'hj' = hullK k (cs[j]'hj) := by simp
  unfold lockK lockC
  rw [map_eraseIdx_hull, drop_empty σ fee (cs.map (hullK k)) j hj' (by rw [hg]; exact h0) (by rw [hg]; exact h1) x]

/-! ### The per-cohort run (round 2) -/

def Co.live (c : Co) : Prop := c.aL ≠ 0 ∨ c.aS ≠ 0

def lkK (σ im fee mm : Int) (st : CS) (k : Co) (x : Int) : Prop :=
  lockK σ im fee mm st.cs k st.E st.s st.p st.aL st.aS x

/-- The round-2 runtime check after a gated op (`coOk` → `coOkStep` → `coEndOk`): at both ends of every LIVE cohort `k`, the lock
    with every cohort charged on its hull with `k`. -/
def endsOkK (σ im fee mm : Int) (st : CS) : Prop := ∀ k ∈ st.cs, k.live → lkK σ im fee mm st k k.lo ∧ lkK σ im fee mm st k k.hi

open Classical in
/-- `cstep` with the round-2 gate `endsOkK` (the other events are identical). -/
noncomputable def kstep (σ im fee mm : Int) (st : CS) : CEv → CS
  | .wd a => if 0 ≤ a ∧ endsOkK σ im fee mm { st with E := st.E - a * 100000000000000 } then
      { st with E := st.E - a * 100000000000000 } else st
  | .px p' => { st with E := st.E + st.s * (p' - st.p) * 100000000, p := p' }
  | .exL j u q => if h : j < st.cs.length then
      (if 0 ≤ u ∧ u ≤ st.aL ∧ u ≤ (st.cs[j]'h).aL then
        { st with E := st.E + u * (st.p - q) * 100000000 - u * q * fee * 10000, s := st.s + u, aL := st.aL - u, cs := decL st.cs j u }
      else st) else st
  | .exS j v q => if h : j < st.cs.length then
      (if 0 ≤ v ∧ v ≤ st.aS ∧ v ≤ (st.cs[j]'h).aS then
        { st with E := st.E + v * (q - st.p) * 100000000 - v * q * fee * 10000, s := st.s - v, aS := st.aS - v, cs := decS st.cs j v }
      else st) else st
  | .sync aL' aS' cs' => if 0 ≤ aL' ∧ aL' ≤ st.aL ∧ 0 ≤ aS' ∧ aS' ≤ st.aS ∧ Shrinks cs' st.cs then
      { st with aL := aL', aS := aS', cs := cs' } else st
  | .fill E' s' p' aL' aS' cs' =>
    if 0 ≤ aL' ∧ 0 ≤ aS' ∧ (∀ c ∈ cs', CoOk c) ∧ endsOkK σ im fee mm { E := E', s := s', p := p', aL := aL', aS := aS', cs := cs' } then
      { E := E', s := s', p := p', aL := aL', aS := aS', cs := cs' } else st

noncomputable def krun (σ im fee mm : Int) (st : CS) (es : List CEv) : CS := es.foldl (kstep σ im fee mm) st

/-- Every exit of a record of cohort `j` in the run is inside the HULL band of `j` and the tracked cohort (slot `i`), as they
    stand at the exit. -/
def inBandK (σ im fee mm : Int) (i : Nat) : CS → List CEv → Prop
  | _, [] => True
  | st, e :: es => (match e with
      | .exL j _ q => ∀ (hj : j < st.cs.length) (hi : i < st.cs.length),
          q * 10000 ≤ max (st.cs[j]'hj).hi (st.cs[i]'hi).hi * (10000 + σ)
      | .exS j _ q => ∀ (hj : j < st.cs.length) (hi : i < st.cs.length),
          min (st.cs[j]'hj).lo (st.cs[i]'hi).lo * (10000 - σ) ≤ q * 10000
      | _ => True) ∧ inBandK σ im fee mm i (kstep σ im fee mm st e) es

/-- Every exit in the run (of a record of ANY cohort) is at a price inside the tracked cohort's own band. -/
def inKBand (σ im fee mm : Int) (i : Nat) : CS → List CEv → Prop
  | _, [] => True
  | st, e :: es => (match e with
      | .exL _ _ q => ∀ hi : i < st.cs.length,
          (st.cs[i]'hi).lo * (10000 - σ) ≤ q * 10000 ∧ q * 10000 ≤ (st.cs[i]'hi).hi * (10000 + σ)
      | .exS _ _ q => ∀ hi : i < st.cs.length,
          (st.cs[i]'hi).lo * (10000 - σ) ≤ q * 10000 ∧ q * 10000 ≤ (st.cs[i]'hi).hi * (10000 + σ)
      | _ => True) ∧ inKBand σ im fee mm i (kstep σ im fee mm st e) es

/-- The per-cohort invariant for slot `i`: nonnegative totals, well-formed cohorts, and (if slot `i` is live) `i`'s hull lock at
    every mark of its range. -/
def InvK (σ im fee mm : Int) (i : Nat) (st : CS) : Prop :=
  0 ≤ st.aL ∧ 0 ≤ st.aS ∧ (∀ c ∈ st.cs, CoOk c) ∧
  ∀ hi : i < st.cs.length, (st.cs[i]'hi).live → ∀ x, (st.cs[i]'hi).lo ≤ x → x ≤ (st.cs[i]'hi).hi → lkK σ im fee mm st (st.cs[i]'hi) x

theorem modify_get (f : Co → Co) (cs : List Co) (j i : Nat) (h : i < (cs.modify j f).length) :
    ∃ h' : i < cs.length, (cs.modify j f)[i]'h = if j = i then f (cs[i]'h') else cs[i]'h' :=
  ⟨by simpa using h, by simp [List.getElem_modify]⟩

theorem decL_get (cs : List Co) (j : Nat) (u : Int) (i : Nat) (h : i < (decL cs j u).length) :
    ∃ h' : i < cs.length, ((decL cs j u)[i]'h).lo = (cs[i]'h').lo ∧ ((decL cs j u)[i]'h).hi = (cs[i]'h').hi ∧
      ((decL cs j u)[i]'h).aS = (cs[i]'h').aS ∧ ((decL cs j u)[i]'h).aL = (cs[i]'h').aL - (if j = i then u else 0) := by
  obtain ⟨h', e⟩ := modify_get (fun c => { c with aL := c.aL - u }) cs j i h
  have e' : (decL cs j u)[i]'h = if j = i then { cs[i]'h' with aL := (cs[i]'h').aL - u } else cs[i]'h' := e
  refine ⟨h', ?_⟩
  rw [e']; split <;> rename_i hji <;> simp [hji]

theorem decS_get (cs : List Co) (j : Nat) (v : Int) (i : Nat) (h : i < (decS cs j v).length) :
    ∃ h' : i < cs.length, ((decS cs j v)[i]'h).lo = (cs[i]'h').lo ∧ ((decS cs j v)[i]'h).hi = (cs[i]'h').hi ∧
      ((decS cs j v)[i]'h).aL = (cs[i]'h').aL ∧ ((decS cs j v)[i]'h).aS = (cs[i]'h').aS - (if j = i then v else 0) := by
  obtain ⟨h', e⟩ := modify_get (fun c => { c with aS := c.aS - v }) cs j i h
  have e' : (decS cs j v)[i]'h = if j = i then { cs[i]'h' with aS := (cs[i]'h').aS - v } else cs[i]'h' := e
  refine ⟨h', ?_⟩
  rw [e']; split <;> rename_i hji <;> simp [hji]

theorem shrinks_get : ∀ (cs cs' : List Co), Shrinks cs' cs → ∀ i (h : i < cs'.length), ∃ h' : i < cs.length,
    (cs'[i]'h).lo = (cs[i]'h').lo ∧ (cs'[i]'h).hi = (cs[i]'h').hi ∧ 0 ≤ (cs'[i]'h).aL ∧ (cs'[i]'h).aL ≤ (cs[i]'h').aL ∧
    0 ≤ (cs'[i]'h).aS ∧ (cs'[i]'h).aS ≤ (cs[i]'h').aS
  | [], [], _, i, h => by simp at h
  | c :: cs, c' :: cs', hsh, 0, h => by
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hsh
    exact ⟨by simp, by simp only [List.getElem_cons_zero]; exact ⟨h1, h2, h3, h4, h5, h6⟩⟩
  | c :: cs, c' :: cs', hsh, i+1, h => by
    obtain ⟨-, -, -, -, -, -, h7⟩ := hsh
    obtain ⟨h', r⟩ := shrinks_get cs cs' h7 i (by simpa using h)
    exact ⟨by simp; omega, by simpa using r⟩
  | [], _ :: _, hsh, _, _ => absurd hsh (by simp [Shrinks])
  | _ :: _, [], hsh, _, _ => absurd hsh (by simp [Shrinks])

/-- A gated state (well formed, `endsOkK`) satisfies the per-cohort invariant for every slot. -/
theorem invK_of_gate (σ im fee mm : Int) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 10000) (hfee : 0 ≤ fee) (st : CS) (h1 : 0 ≤ st.aL)
    (h2 : 0 ≤ st.aS) (h3 : ∀ c ∈ st.cs, CoOk c) (hg : endsOkK σ im fee mm st) (i : Nat) : InvK σ im fee mm i st := by
  refine ⟨h1, h2, h3, fun hi hl => ?_⟩
  have hm := List.getElem_mem hi
  obtain ⟨e1, e2⟩ := hg _ hm hl
  exact cohort_lock_k σ im fee mm hσ hσ1 hfee _ h3 _ (h3 _ hm).2.2.1 _ _ _ _ _ e1 e2

theorem invK_step (σ im fee mm : Int) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 10000) (him : 0 ≤ im) (hfee : 0 ≤ fee) (hfee1 : fee ≤ 10000)
    (hmm : 0 ≤ mm) (i : Nat) (st : CS) (e : CEv)
    (hq : match e with
      | .exL j _ q => ∀ (hj : j < st.cs.length) (hi : i < st.cs.length),
          q * 10000 ≤ max (st.cs[j]'hj).hi (st.cs[i]'hi).hi * (10000 + σ)
      | .exS j _ q => ∀ (hj : j < st.cs.length) (hi : i < st.cs.length),
          min (st.cs[j]'hj).lo (st.cs[i]'hi).lo * (10000 - σ) ≤ q * 10000
      | _ => True)
    (h : InvK σ im fee mm i st) : InvK σ im fee mm i (kstep σ im fee mm st e) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases e with
  | wd a =>
    simp only [kstep]; split
    · rename_i hc
      exact invK_of_gate σ im fee mm hσ hσ1 hfee ({ st with E := st.E - a * 100000000000000 }) h1 h2 h3 hc.2 i
    · exact ⟨h1, h2, h3, h4⟩
  | px p' =>
    refine ⟨h1, h2, h3, fun hi hl x a b => ?_⟩
    have := h4 hi hl x a b; simp only [lkK, lockK, lockC, kstep] at this ⊢; rw [eqX_px]; exact this
  | exL j u q =>
    simp only [kstep]; split
    · rename_i hj; split
      · rename_i hc
        have hf := modify_facts (fun c => { c with aL := c.aL - u }) (fun _ => ⟨rfl, rfl⟩) st.cs j h3
          (fun hj' => by obtain ⟨k1, k2, k3, k4⟩ := h3 _ (List.getElem_mem hj'); exact ⟨by simp only; omega, k2, k3, k4⟩)
        refine ⟨by simp only; omega, h2, fun c hc' => (hf c hc').1, fun hi hl x a b => ?_⟩
        obtain ⟨hi0, el, eh, eaS, eaL⟩ := decL_get st.cs j u i hi
        have hle : 0 ≤ (if j = i then u else 0) ∧ (if j = i then u else 0) ≤ (st.cs[i]'hi0).aL := by
          split
          · rename_i hji; subst hji; exact ⟨hc.1, hc.2.2⟩
          · exact ⟨Int.le_refl 0, (h3 _ (List.getElem_mem hi0)).1⟩
        have hl0 : (st.cs[i]'hi0).live := by
          unfold Co.live at hl ⊢; simp only at hl; rw [eaL, eaS] at hl
          generalize (if j = i then u else 0) = w at hl hle; omega
        have hx : 0 ≤ x := by have := (h3 _ (List.getElem_mem hi0)).2.2.1; simp only at a; omega
        simp only [lkK]
        rw [lockK_congr σ im fee mm _ el eh]
        exact exit_long_k σ im fee mm hσ him hfee hmm st.cs (st.cs[i]'hi0) j hj st.E st.s st.p st.aL st.aS u q x hx hc.1
          hc.2.1 hc.2.2 h2 (hq hj hi0) (h4 hi0 hl0 x (by simp only at a; omega) (by simp only at b; omega))
      · exact ⟨h1, h2, h3, h4⟩
    · exact ⟨h1, h2, h3, h4⟩
  | exS j v q =>
    simp only [kstep]; split
    · rename_i hj; split
      · rename_i hc
        have hf := modify_facts (fun c => { c with aS := c.aS - v }) (fun _ => ⟨rfl, rfl⟩) st.cs j h3
          (fun hj' => by obtain ⟨k1, k2, k3, k4⟩ := h3 _ (List.getElem_mem hj'); exact ⟨k1, by simp only; omega, k3, k4⟩)
        refine ⟨h1, by simp only; omega, fun c hc' => (hf c hc').1, fun hi hl x a b => ?_⟩
        obtain ⟨hi0, el, eh, eaL, eaS⟩ := decS_get st.cs j v i hi
        have hle : 0 ≤ (if j = i then v else 0) ∧ (if j = i then v else 0) ≤ (st.cs[i]'hi0).aS := by
          split
          · rename_i hji; subst hji; exact ⟨hc.1, hc.2.2⟩
          · exact ⟨Int.le_refl 0, (h3 _ (List.getElem_mem hi0)).2.1⟩
        have hl0 : (st.cs[i]'hi0).live := by
          unfold Co.live at hl ⊢; simp only at hl; rw [eaL, eaS] at hl
          generalize (if j = i then v else 0) = w at hl hle; omega
        have hx : 0 ≤ x := by have := (h3 _ (List.getElem_mem hi0)).2.2.1; simp only at a; omega
        simp only [lkK]
        rw [lockK_congr σ im fee mm _ el eh]
        exact exit_short_k σ im fee mm hσ him hfee hfee1 hmm st.cs (st.cs[i]'hi0) j hj st.E st.s st.p st.aL st.aS v q x hx
          hc.1 hc.2.1 hc.2.2 h1 (hq hj hi0) (h4 hi0 hl0 x (by simp only at a; omega) (by simp only at b; omega))
      · exact ⟨h1, h2, h3, h4⟩
    · exact ⟨h1, h2, h3, h4⟩
  | sync aL' aS' cs' =>
    simp only [kstep]; split
    · rename_i hc
      obtain ⟨c1, c2, c3, c4, c5⟩ := hc
      have hf := shrinks_facts st.cs cs' h3 c5
      refine ⟨c1, c3, fun c hc' => (hf c hc').1, fun hi hl x a b => ?_⟩
      obtain ⟨hi0, el, eh, g1, g2, g3, g4⟩ := shrinks_get st.cs cs' c5 i hi
      have hl0 : (st.cs[i]'hi0).live := by unfold Co.live at hl ⊢; simp only at hl; omega
      have hk0 := (h3 _ (List.getElem_mem hi0)).2.2.1
      have hx : 0 ≤ x := by simp only at a; omega
      exact shrink_keeps_k σ im fee mm hσ him hfee hmm st.cs cs' h3 c5 (st.cs[i]'hi0) (cs'[i]'hi) hk0 el eh st.E st.s st.p
        st.aL st.aS aL' aS' x hx c1 c2 c3 c4 (h4 hi0 hl0 x (by simp only at a; omega) (by simp only at b; omega))
    · exact ⟨h1, h2, h3, h4⟩
  | fill E' s' p' aL' aS' cs' =>
    simp only [kstep]; split
    · rename_i hc
      obtain ⟨c1, c2, c3, c4⟩ := hc
      exact invK_of_gate σ im fee mm hσ hσ1 hfee _ c1 c2 c3 c4 i
    · exact ⟨h1, h2, h3, h4⟩

/-- **The per-cohort lock over a run (round 2, kernel-checked).** Track slot `i`. Over ANY sequence of LpWithdraws and checked
    fills / σ raises (gated by `endsOkK`: the hull lock at both ends of every live cohort), mark moves, SyncRecs, and covered exits of
    records of ANY cohort `j` inside the hull band of `j` and `i`: if slot `i` is live at the end, its hull lock holds at every mark
    of its range. -/
theorem run_inv_k (σ im fee mm : Int) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 10000) (him : 0 ≤ im) (hfee : 0 ≤ fee) (hfee1 : fee ≤ 10000)
    (hmm : 0 ≤ mm) (i : Nat) : ∀ (es : List CEv) (st : CS), InvK σ im fee mm i st → inBandK σ im fee mm i st es →
      InvK σ im fee mm i (krun σ im fee mm st es)
  | [], st, h, _ => h
  | e :: es, st, h, hb => by
    have hr : krun σ im fee mm st (e :: es) = krun σ im fee mm (kstep σ im fee mm st e) es := rfl
    rw [hr]
    exact run_inv_k σ im fee mm hσ hσ1 him hfee hfee1 hmm i es _
      (invK_step σ im fee mm hσ hσ1 him hfee hfee1 hmm i st e hb.1 h) hb.2

theorem inBandK_of_kband (σ im fee mm : Int) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 10000) (i : Nat) :
    ∀ (es : List CEv) (st : CS), inKBand σ im fee mm i st es → inBandK σ im fee mm i st es
  | [], _, _ => trivial
  | e :: es, st, h => by
    refine ⟨?_, inBandK_of_kband σ im fee mm hσ hσ1 i es _ h.2⟩
    have h1 := h.1
    cases e with
    | exL j u q => intro hj hi; exact (hull_band σ hσ hσ1 _ _ q (h1 hi).1 (h1 hi).2).1
    | exS j v q => intro hj hi; exact (hull_band σ hσ hσ1 _ _ q (h1 hi).1 (h1 hi).2).2
    | wd _ => trivial
    | px _ => trivial
    | sync _ _ _ => trivial
    | fill _ _ _ _ _ _ => trivial

/-- **A2 for holders of slot `i` over a run:** every exit (of ANY cohort's record) at a price inside slot `i`'s own band keeps
    slot `i`'s hull lock on its whole range. -/
theorem run_inv_k_band (σ im fee mm : Int) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 10000) (him : 0 ≤ im) (hfee : 0 ≤ fee)
    (hfee1 : fee ≤ 10000) (hmm : 0 ≤ mm) (i : Nat) (es : List CEv) (st : CS) (h : InvK σ im fee mm i st)
    (hb : inKBand σ im fee mm i st es) : InvK σ im fee mm i (krun σ im fee mm st es) :=
  run_inv_k σ im fee mm hσ hσ1 him hfee hfee1 hmm i es st h (inBandK_of_kband σ im fee mm hσ hσ1 i es st hb)

/-- **The runtime's hull term (`coChargeStep`: `coChargeOne` on `[min(lo, kLo), max(hi, kHi)]`) is at least the exact one.** -/
theorem chK_sound (σ fee lo hi aL aS x : Nat) (k : Co) (kLo kHi : Nat) (hkl : k.lo = kLo) (hkh : k.hi = kHi)
    (hσ : σ ≤ 10000) (hlo : 0 < lo) (hk : 0 < kLo) :
    chC σ fee (hullK k ⟨aL, aS, lo, hi⟩) x ≤ 100000000000000 *
      ((chargeN σ (min lo kLo) (max hi kHi) aL aS x + feeN σ fee (max hi kHi) aL aS x : Nat) : Int) := by
  have c := chC_sound σ fee (min lo kLo) (max hi kHi) aL aS x hσ (by omega)
  have e : hullK k ⟨aL, aS, lo, hi⟩ = ⟨aL, aS, ((min lo kLo : Nat) : Int), ((max hi kHi : Nat) : Int)⟩ := by
    simp only [hullK, hkl, hkh, Co.mk.injEq, true_and]; omega
  rw [e]; exact c

/-! ### Layer 2, round 2: the epoch-adjacent merge (HIGH-1) and a fresh open joining any live cohort -/

/-- `coNextStep`: live slot `i` replaces `best` if its first epoch is above `fa` and below `best`'s. -/
def nextStep (T : Tab) (fa : Nat) (best : Option (Fin 4)) (i : Fin 4) : Option (Fin 4) :=
  if ¬ (T i).live ∨ (T i).fe ≤ fa then best
  else match best with
    | none => some i
    | some b => if (T i).fe < (T b).fe then some i else some b

/-- `coNext a`: the live slot with the smallest first epoch above `a`'s. -/
def nextN (T : Tab) (a : Fin 4) : Option (Fin 4) :=
  nextStep T (T a).fe (nextStep T (T a).fe (nextStep T (T a).fe (nextStep T (T a).fe none 0) 1) 2) 3

/-- `(a, b)` is an epoch-adjacent live pair: both live, `fe_a < fe_b`, and no live slot has a first epoch strictly between. -/
def Adj (T : Tab) (a b : Fin 4) : Prop :=
  (T a).live ∧ (T b).live ∧ (T a).fe < (T b).fe ∧ ∀ k, (T k).live → (T a).fe < (T k).fe → (T b).fe ≤ (T k).fe

def NGood (T : Tab) (fa : Nat) (best : Option (Fin 4)) (n : Nat) : Prop :=
  (best = none → ∀ k : Fin 4, k.val < n → (T k).live → (T k).fe ≤ fa) ∧
  (∀ b, best = some b → (T b).live ∧ fa < (T b).fe ∧ ∀ k : Fin 4, k.val < n → (T k).live → fa < (T k).fe → (T b).fe ≤ (T k).fe)

theorem nextStep_good (T : Tab) (fa : Nat) (best : Option (Fin 4)) (i : Fin 4) (h : NGood T fa best i.val) :
    NGood T fa (nextStep T fa best i) (i.val + 1) := by
  obtain ⟨h1, h2⟩ := h
  by_cases hc : ¬ (T i).live ∨ (T i).fe ≤ fa
  · simp only [nextStep, hc, ite_true]
    refine ⟨fun hb k hk hl => ?_, fun b hb => ?_⟩
    · rcases fin_lt_succ i k hk with h | h
      · exact h1 hb k h hl
      · subst h; exact hc.resolve_left (fun h => h hl)
    · obtain ⟨c1, c2, m⟩ := h2 b hb
      refine ⟨c1, c2, fun k hk hl hf => ?_⟩
      rcases fin_lt_succ i k hk with h | h
      · exact m k h hl hf
      · subst h; have := hc.resolve_left (fun h => h hl); omega
  · have hli : (T i).live := Classical.byContradiction fun h => hc (Or.inl h)
    have hfi : fa < (T i).fe := by have := fun h => hc (Or.inr h); omega
    simp only [nextStep, hc, ite_false]
    cases best with
    | none =>
      refine ⟨fun hb => (by cases hb), fun b hb => ?_⟩
      cases hb
      refine ⟨hli, hfi, fun k hk hl hf => ?_⟩
      rcases fin_lt_succ i k hk with h | h
      · have := h1 rfl k h hl; omega
      · subst h; exact Nat.le_refl _
    | some b0 =>
      obtain ⟨c1, c2, m0⟩ := h2 b0 rfl
      simp only
      by_cases hlt : (T i).fe < (T b0).fe
      · simp only [hlt, ite_true]
        refine ⟨fun hb => (by cases hb), fun b hb => ?_⟩
        cases hb
        refine ⟨hli, hfi, fun k hk hl hf => ?_⟩
        rcases fin_lt_succ i k hk with h | h
        · have := m0 k h hl hf; omega
        · subst h; exact Nat.le_refl _
      · simp only [hlt, ite_false]
        refine ⟨fun hb => (by cases hb), fun b hb => ?_⟩
        cases hb
        refine ⟨c1, c2, fun k hk hl hf => ?_⟩
        rcases fin_lt_succ i k hk with h | h
        · exact m0 k h hl hf
        · subst h; omega

/-- **`coNext` of a live slot returns an epoch-adjacent pair** (the pairs `coPairStep` considers). -/
theorem nextN_adj (T : Tab) (a b : Fin 4) (ha : (T a).live) (hb : nextN T a = some b) : Adj T a b := by
  have h0 : NGood T (T a).fe none 0 := ⟨fun _ k hk => absurd hk (by omega), fun b hb => by cases hb⟩
  obtain ⟨-, g⟩ := nextStep_good T _ _ 3 (nextStep_good T _ _ 2 (nextStep_good T _ _ 1 (nextStep_good T _ _ 0 h0)))
  obtain ⟨c1, c2, m⟩ := g b hb
  exact ⟨ha, c1, c2, fun k hl hf => m k k.isLt hl hf⟩

/-- `coMerge a b` for the overflow pair (the same store sequence as `mergeN`). -/
abbrev mergeAdjN (T : Tab) (a b : Fin 4) : Tab := mergeN T a b

/-- `coCreate lo hi` (round 2): a free slot, or (every slot live) merge the pair `(a, b)` (`coPairStep`'s choice: an epoch-adjacent
    live pair; which one, the narrowest hull, does not matter for coverage) and take the freed `b`; the slot gets epoch `E + 1` and
    the range `[lo, hi]` with no records yet. -/
def createAdjN (T : Tab) (E lo hi : Nat) (a b : Fin 4) : Tab × Nat × Option (Fin 4) :=
  match freeN T with
  | some f => (upd T f { T f with fe := E + 1, lo := lo, hi := hi }, E + 1, some f)
  | none => (upd (mergeAdjN T a b) b { mergeAdjN T a b b with fe := E + 1, lo := lo, hi := hi }, E + 1, some b)

theorem createAdj_cases (T : Tab) (E lo hi : Nat) (a b : Fin 4) :
    (∃ f, freeN T = some f ∧ createAdjN T E lo hi a b = (upd T f { T f with fe := E + 1, lo := lo, hi := hi }, E + 1, some f)) ∨
    (freeN T = none ∧ createAdjN T E lo hi a b =
      (upd (mergeN T a b) b { mergeN T a b b with fe := E + 1, lo := lo, hi := hi }, E + 1, some b)) := by
  cases hfr : freeN T with
  | some f => exact Or.inl ⟨f, rfl, by simp only [createAdjN, hfr]⟩
  | none => exact Or.inr ⟨rfl, by simp only [createAdjN, hfr]⟩

/-- The merge case of `createAdjN`: facts on the new table. -/
theorem mergeAdj_case (T : Tab) (E lo hi : Nat) (a b : Fin 4) (hfr : freeN T = none) (hadj : Adj T a b) :
    let T' := upd (mergeN T a b) b { mergeN T a b b with fe := E + 1, lo := lo, hi := hi }
    a ≠ b ∧ (∀ k, (T k).live) ∧
    (T' b).fe = E + 1 ∧ (T' b).lo = lo ∧ (T' b).hi = hi ∧ (T' b).aL = 0 ∧ (T' b).aS = 0 ∧
    T' a = ⟨(T a).fe, (T a).aL + (T b).aL, (T a).aS + (T b).aS,
      if (T b).lo < (T a).lo then (T b).lo else (T a).lo, if (T b).hi > (T a).hi then (T b).hi else (T a).hi⟩ ∧
    (∀ k, k ≠ a → k ≠ b → T' k = T k) := by
  intro T'
  have hall := (freeN_spec T).2 hfr
  have hab : a ≠ b := fun h => by have := hadj.2.2.1; rw [h] at this; omega
  refine ⟨hab, hall, ?_, ?_, ?_, ?_, ?_, ?_, fun k hka hkb => ?_⟩
  · simp [T', upd_same]
  · simp [T', upd_same]
  · simp [T', upd_same]
  · simp [T', upd_same, merge_b T a b hab]
  · simp [T', upd_same, merge_b T a b hab]
  · simp only [T']; rw [upd_other _ b a _ hab, merge_a T a b hab]
  · simp only [T']; rw [upd_other _ b k _ hkb, merge_other T a b k hka hkb]

/-- **The adjacent merge keeps the epoch mapping:** after `createAdjN` merges `(a, b)`, every record whose epoch mapped to `a` or
    to `b` maps to the merged slot `a`; every other record maps to the same slot as before. -/
theorem find_mergeAdj (T : Tab) (E lo hi e : Nat) (a b : Fin 4) (hT : TabOk T E) (hfr : freeN T = none) (hadj : Adj T a b)
    (c : Fin 4) (hcf : coFindN T e = some c) :
    coFindN (createAdjN T E lo hi a b).1 e = some (if c = b then a else c) := by
  rcases createAdj_cases T E lo hi a b with ⟨f, hf, _⟩ | ⟨_, hcr⟩
  · rw [hfr] at hf; cases hf
  rw [hcr]
  obtain ⟨hcc, hmax⟩ := find_spec hcf
  obtain ⟨hab, hall, -, -, -, b4, b5, hTa, hTo⟩ := mergeAdj_case T E lo hi a b hfr hadj
  simp only at b4 b5 hTa hTo ⊢
  generalize upd (mergeN T a b) b { mergeN T a b b with fe := E + 1, lo := lo, hi := hi } = T' at *
  have hbd : ¬ (T' b).live := by unfold Slot.live; omega
  have hlivea : (T' a).live := by
    have := hall a; rw [hTa]; unfold Slot.live at this ⊢; simp only; omega
  have hfea : (T' a).fe = (T a).fe := by rw [hTa]
  have hsub : ∀ k, cand T' e k → cand T e k ∧ (T' k).fe = (T k).fe := by
    intro k hk
    by_cases hkb : k = b
    · subst hkb; exact absurd hk.1 hbd
    by_cases hka : k = a
    · subst hka; exact ⟨⟨hall k, by rw [← hfea]; exact hk.2⟩, hfea⟩
    · unfold cand at hk; rw [hTo k hka hkb] at hk ⊢; exact ⟨hk, rfl⟩
  by_cases hcb : c = b
  · subst hcb
    simp only [ite_true]
    have hfab := hadj.2.2.1
    have hca' : cand T' e a := ⟨hlivea, by rw [hfea]; have := hcc.2; omega⟩
    apply find_uniq T' e a hca'
    · intro k hk
      obtain ⟨hk1, hk2⟩ := hsub k hk
      rw [hk2, hfea]
      by_cases hka : k = a
      · rw [hka]; exact Nat.le_refl _
      have hkc : k ≠ c := fun h => hbd (h ▸ hk.1)
      have h1 := hmax k hk1
      have h2 : (T k).fe ≠ (T c).fe := fun h => hkc (hT.2 k c hk1.1 hcc.1 h)
      have h3 := hadj.2.2.2 k hk1.1
      omega
    · intro k hk heq
      obtain ⟨hk1, hk2⟩ := hsub k hk
      rw [hk2, hfea] at heq
      exact hT.2 k a hk1.1 (hall a) heq
  · simp only [hcb, ite_false]
    have hc' : cand T' e c := by
      by_cases hca : c = a
      · rw [hca]; exact ⟨hlivea, by rw [hfea]; rw [hca] at hcc; exact hcc.2⟩
      · unfold cand; rw [hTo c hca hcb]; exact hcc
    exact find_keep T T' E e hT c hcf hsub hc'

/-- **Opening a new cohort with the adjacent merge (every slot live) keeps every covered holder covered** (a holder of `b` is
    now covered by the merged slot `a`, whose sums and range contain `b`'s). The pair hypothesis only matters when no slot is
    free (that is when the runtime merges). -/
theorem cov_createAdj (T : Tab) (E e : Nat) (long : Bool) (m rlo rhi lo hi : Nat) (a b : Fin 4) (hT : TabOk T E)
    (hadj : freeN T = none → Adj T a b) (hc : Cov T e long m rlo rhi) : Cov (createAdjN T E lo hi a b).1 e long m rlo rhi := by
  obtain ⟨c, hcf, hside, hlo, hhi⟩ := hc
  obtain ⟨hcc, _⟩ := find_spec hcf
  rcases createAdj_cases T E lo hi a b with ⟨f, hfr, hcr⟩ | ⟨hfr, hcr⟩
  · rw [hcr]; show Cov (upd T f { T f with fe := E + 1, lo := lo, hi := hi }) e long m rlo rhi
    have hfd := (freeN_spec T).1 f hfr
    have hcf' : c ≠ f := fun h => hfd (h ▸ hcc.1)
    have hfd' : ¬ (upd T f { T f with fe := E + 1, lo := lo, hi := hi } f).live := by
      rw [upd_same]; exact hfd
    have hsub : ∀ k, cand (upd T f { T f with fe := E + 1, lo := lo, hi := hi }) e k →
        cand T e k ∧ (upd T f { T f with fe := E + 1, lo := lo, hi := hi } k).fe = (T k).fe := by
      intro k hk; by_cases hkf : k = f
      · subst hkf; exact absurd hk.1 hfd'
      · unfold cand at hk; rw [upd_other T f k _ hkf] at hk ⊢; exact ⟨hk, rfl⟩
    have he := upd_other T f c { T f with fe := E + 1, lo := lo, hi := hi } hcf'
    have hc' : cand (upd T f { T f with fe := E + 1, lo := lo, hi := hi }) e c := by unfold cand; rw [he]; exact hcc
    exact ⟨c, find_keep T _ E e hT c hcf hsub hc', by rw [he]; exact hside, by rw [he]; exact hlo, by rw [he]; exact hhi⟩
  · have hadj' := hadj hfr
    have hfind := find_mergeAdj T E lo hi e a b hT hfr hadj' c hcf
    rw [hcr] at hfind ⊢
    obtain ⟨hab, -, -, -, -, -, -, hTa, hTo⟩ := mergeAdj_case T E lo hi a b hfr hadj'
    simp only at hTa hTo hfind ⊢
    generalize upd (mergeN T a b) b { mergeN T a b b with fe := E + 1, lo := lo, hi := hi } = T' at *
    refine ⟨_, hfind, ?_⟩
    by_cases hcb : c = b
    · subst hcb; simp only [ite_true]; rw [hTa]
      refine ⟨?_, ?_, ?_⟩
      · unfold Slot.side at hside ⊢; cases long <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hside ⊢ <;> omega
      · simp only; split <;> omega
      · simp only; split <;> omega
    · simp only [hcb, ite_false]
      by_cases hca : c = a
      · subst hca; rw [hTa]
        refine ⟨?_, ?_, ?_⟩
        · unfold Slot.side at hside ⊢; cases long <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hside ⊢ <;> omega
        · simp only; split <;> omega
        · simp only; split <;> omega
      · rw [hTo c hca hcb]; exact ⟨hside, hlo, hhi⟩

theorem createAdj_struct (T : Tab) (E lo hi : Nat) (a b f : Fin 4) (hT : TabOk T E) (hadj : freeN T = none → Adj T a b)
    (hf : (createAdjN T E lo hi a b).2.2 = some f) :
    ((createAdjN T E lo hi a b).1 f).fe = E + 1 ∧ ((createAdjN T E lo hi a b).1 f).lo = lo ∧
    ((createAdjN T E lo hi a b).1 f).hi = hi ∧
    ((createAdjN T E lo hi a b).1 f).aL = 0 ∧ ((createAdjN T E lo hi a b).1 f).aS = 0 ∧
    (∀ k, k ≠ f → ((createAdjN T E lo hi a b).1 k).live →
      ((createAdjN T E lo hi a b).1 k).fe ≤ E ∧ 0 < ((createAdjN T E lo hi a b).1 k).lo ∧
      ((createAdjN T E lo hi a b).1 k).lo ≤ ((createAdjN T E lo hi a b).1 k).hi) ∧
    (∀ k k', k ≠ f → k' ≠ f → ((createAdjN T E lo hi a b).1 k).live → ((createAdjN T E lo hi a b).1 k').live →
      ((createAdjN T E lo hi a b).1 k).fe = ((createAdjN T E lo hi a b).1 k').fe → k = k') := by
  rcases createAdj_cases T E lo hi a b with ⟨f0, hfr, hcr⟩ | ⟨hfr, hcr⟩
  · rw [hcr] at hf ⊢; simp only [Option.some.injEq] at hf; subst hf
    have hfd := (freeN_spec T).1 f0 hfr
    unfold Slot.live at hfd
    refine ⟨by simp [upd_same], by simp [upd_same], by simp [upd_same], by simp [upd_same]; omega,
      by simp [upd_same]; omega, fun k hk hl => ?_, fun k k' hk hk' hl hl' he => ?_⟩
    · simp only at hl ⊢; rw [upd_other T f0 k _ hk] at hl ⊢
      have := hT.1 k hl; omega
    · simp only at hl hl' he; rw [upd_other T f0 k _ hk] at hl he; rw [upd_other T f0 k' _ hk'] at hl' he
      exact hT.2 k k' hl hl' he
  · rw [hcr] at hf ⊢; simp only [Option.some.injEq] at hf; subst hf
    obtain ⟨hab, hall, b1, b2, b3, b4, b5, hTa, hTo⟩ := mergeAdj_case T E lo hi a b hfr (hadj hfr)
    simp only at b1 b2 b3 b4 b5 hTa hTo ⊢
    have hfe : ∀ k, k ≠ b → (upd (mergeN T a b) b { mergeN T a b b with fe := E + 1, lo := lo, hi := hi } k).fe = (T k).fe := by
      intro k hkb; by_cases hka : k = a
      · subst hka; rw [hTa]
      · rw [hTo k hka hkb]
    refine ⟨b1, b2, b3, b4, b5, fun k hk hl => ?_, fun k k' hk hk' _ _ he => ?_⟩
    · by_cases hka : k = a
      · subst hka; rw [hTa]
        have h1 := hT.1 k (hall k); have h2 := hT.1 b (hall b)
        simp only; refine ⟨by omega, ?_, ?_⟩ <;> (repeat' split) <;> omega
      · rw [hTo k hka hk] at hl ⊢; have := hT.1 k hl; omega
    · rw [hfe k hk, hfe k' hk'] at he; exact hT.2 k k' (hall k) (hall k') he

/-- `createAdjN` keeps the table invariants once the new slot is joined with a positive magnitude at a mark inside `[lo, hi]`. -/
theorem createAdj_join_ok (T : Tab) (E lo hi : Nat) (a b : Fin 4) (long : Bool) (nM mark : Nat) (hT : TabOk T E)
    (hadj : freeN T = none → Adj T a b) (hlo : 0 < lo) (hlh : lo ≤ hi) (hmk : lo ≤ mark ∧ mark ≤ hi) (f : Fin 4)
    (hf : (createAdjN T E lo hi a b).2.2 = some f) :
    TabOk (joinN (createAdjN T E lo hi a b).1 f long nM mark) (E + 1) := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := createAdj_struct T E lo hi a b f hT hadj hf
  generalize (createAdjN T E lo hi a b).1 = T' at *
  obtain ⟨f1, f2, f3, f4⟩ := join_at T' f long nM mark long
  refine ⟨fun i hi => ?_, fun i j hi hj hij => ?_⟩
  · by_cases hif : i = f
    · subst hif; rw [f1, f2, f3, s1, s2, s3]
      refine ⟨by omega, ?_, ?_⟩ <;> (repeat' split) <;> omega
    · rw [join_other T' f i _ _ _ hif] at hi ⊢; have := s6 i hif hi; omega
  · by_cases hif : i = f <;> by_cases hjf : j = f
    · rw [hif, hjf]
    · subst hif; rw [join_other T' i j _ _ _ hjf] at hj hij; rw [f1, s1] at hij; have := (s6 j hjf hj).1; omega
    · subst hjf; rw [join_other T' j i _ _ _ hif] at hi hij; rw [f1, s1] at hij; have := (s6 i hif hi).1; omega
    · rw [join_other _ _ i _ _ _ hif] at hi hij; rw [join_other _ _ j _ _ _ hjf] at hj hij; exact s7 i j hif hjf hi hj hij

/-- **A record moved to a new cohort opened by `createAdjN`** (`coCont` overflow): covered under the new epoch `E + 1`. -/
theorem cov_own_moved_adj (T : Tab) (E : Nat) (long : Bool) (nM lo hi rlo rhi mark : Nat) (a b : Fin 4) (hT : TabOk T E)
    (hadj : freeN T = none → Adj T a b) (hn : 0 < nM) (hlo : 0 < lo) (hmk : lo ≤ mark ∧ mark ≤ hi) (hr : lo ≤ rlo ∧ rhi ≤ hi) (f : Fin 4)
    (hf : (createAdjN T E lo hi a b).2.2 = some f) :
    Cov (joinN (createAdjN T E lo hi a b).1 f long nM mark) (E + 1) long nM rlo rhi := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := createAdj_struct T E lo hi a b f hT hadj hf
  generalize (createAdjN T E lo hi a b).1 = T' at *
  obtain ⟨f1, f2, f3, f4⟩ := join_at T' f long nM mark long
  simp only [↓reduceIte] at f4
  have hside : (T' f).side long = 0 := by unfold Slot.side; cases long <;> simp [s4, s5]
  have hc' : cand (joinN T' f long nM mark) (E + 1) f :=
    ⟨live_of_side _ long (by rw [f4]; omega), by rw [f1, s1]; exact Nat.le_refl _⟩
  refine ⟨f, find_uniq _ _ f hc' ?_ ?_, by rw [f4]; omega, ?_, ?_⟩
  · intro k hk; by_cases hkf : k = f
    · rw [hkf]; exact Nat.le_refl _
    · unfold cand at hk; rw [join_other T' f k _ _ _ hkf] at hk ⊢; rw [f1, s1]; have := (s6 k hkf hk.1).1; omega
  · intro k hk heq; by_cases hkf : k = f
    · exact hkf
    · unfold cand at hk; rw [join_other T' f k _ _ _ hkf] at hk heq; rw [f1, s1] at heq
      have := (s6 k hkf hk.1).1; omega
  · rw [f2, s2]; split <;> omega
  · rw [f3, s3]; split <;> omega

/-- **A fresh open joining ANY live cohort `n`** (round-2 `coFresh`: the newest cohort whose hull with the mark fits; the record
    takes `n`'s first epoch): covered with hull `[mark, mark]`. -/
theorem cov_own_fresh_any (T : Tab) (E : Nat) (long : Bool) (nM mark : Nat) (hT : TabOk T E) (hn : 0 < nM)
    (n : Fin 4) (hnl : (T n).live) : Cov (joinN T n long nM mark) (T n).fe long nM mark mark := by
  obtain ⟨f1, f2, f3, f4⟩ := join_at T n long nM mark long
  simp only [↓reduceIte] at f4
  have hc' : cand (joinN T n long nM mark) (T n).fe n :=
    ⟨live_of_side _ long (by rw [f4]; omega), by rw [f1]; exact Nat.le_refl _⟩
  refine ⟨n, find_uniq _ _ n hc' ?_ ?_, by rw [f4]; omega, by rw [f2]; split <;> omega, by rw [f3]; split <;> omega⟩
  · intro k hk; rw [f1]; exact hk.2
  · intro k hk heq; by_cases hkn : k = n
    · exact hkn
    · unfold cand at hk; rw [join_other T n k _ _ _ hkn] at hk heq; rw [f1] at heq
      exact hT.2 k n hk.1 hnl heq

/-- Joining a live slot at a mark `> 0` keeps the table invariants. -/
theorem join_live_ok (T : Tab) (E : Nat) (long : Bool) (nM mark : Nat) (hT : TabOk T E) (hmk : 0 < mark) (n : Fin 4)
    (hnl : (T n).live) : TabOk (joinN T n long nM mark) E := by
  obtain ⟨f1, f2, f3, -⟩ := join_at T n long nM mark long
  have hl : ∀ i, (joinN T n long nM mark i).live → (T i).live ∧ (joinN T n long nM mark i).fe = (T i).fe := by
    intro i hi; by_cases hin : i = n
    · subst hin; exact ⟨hnl, f1⟩
    · rw [join_other T n i _ _ _ hin] at hi ⊢; exact ⟨hi, rfl⟩
  refine ⟨fun i hi => ?_, fun i j hi hj hij => ?_⟩
  · by_cases hin : i = n
    · subst hin; have := hT.1 i hnl; rw [f1, f2, f3]
      refine ⟨this.1, ?_, ?_⟩ <;> (repeat' split) <;> omega
    · rw [join_other T n i _ _ _ hin] at hi ⊢; exact hT.1 i hi
  · obtain ⟨a1, a2⟩ := hl i hi; obtain ⟨b1, b2⟩ := hl j hj
    exact hT.2 i j a1 b1 (by rw [← a2, ← b2]; exact hij)

end Companions.RiskController.CapitalV8.Cohort
