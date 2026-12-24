/-
  Companions.EarnDirectModel: the whole-number model of `Companions.EarnDirect` and its theorems (0 `sorry`, standard axioms only).
  `EarnDirectVerify` proves that the program's `UInt64` arithmetic returns exactly these numbers.

  The one sentence this design has to meet (ROOTCAUSE of Earn v6 to v11):
    a user of the tranche can leave whenever a direct holder of the vault can, and gets the value of their shares, whatever
    strangers do.
  Its parts here: `run_mono` (nobody's action lowers anybody else's price), `senior_exit_checks` / `junior_exit_checks` (the program's
  own checks never stop an exit), `direct_same` (the vault pays the exit whenever it pays a direct holder as much), `exit_paid` (how much), `lock_over` (when),
  `notice_over` and `seniors_first` (juniors).
-/
namespace Companions.EarnDirectModel

def BPS : Nat := 10_000

/-! ### The split -/

/-- Senior value: the claim, or all there is. -/
def seniorVal (nav C : Nat) : Nat := min nav C
/-- Junior value: the rest. -/
def juniorVal (nav C : Nat) : Nat := nav - min nav C
/-- What the tranche's `R` of the vault's `T` shares are worth on the vault's paid capital `cap`. Unpaid profit counts for nobody. -/
def navNat (R cap T : Nat) : Nat := R * cap / T

theorem split_conserves (nav C : Nat) : seniorVal nav C + juniorVal nav C = nav := by
  unfold seniorVal juniorVal; omega

/-- Juniors lose first: a senior loses something only when the juniors have nothing left. -/
theorem juniors_first (nav nav' C : Nat) (hs : seniorVal nav' C < seniorVal nav C) :
    juniorVal nav' C = 0 := by
  unfold seniorVal juniorVal at *; omega

theorem div_mono_cross (x y T T' : Nat) (hT : 0 < T) (hT' : 0 < T') (h : x * T' ≤ y * T) : x / T ≤ y / T' := by
  apply (Nat.le_div_iff_mul_le hT').mpr
  have h1 : x / T * T ≤ x := Nat.div_mul_le_self _ _
  have h3 : x / T * T' * T ≤ y * T := by
    calc x / T * T' * T = x / T * T * T' := Nat.mul_right_comm _ _ _
      _ ≤ x * T' := Nat.mul_le_mul_right _ h1
      _ ≤ y * T := h
  exact Nat.le_of_mul_le_mul_right h3 hT

/-- A depositor pays at least the price: `m = a * N / V` new shares of a class worth `V` for `a` (the guards of `sdep` and `jdep`). -/
theorem mint_fair (a e N V : Nat) (ha : a ≤ e) : a * N / V * V ≤ e * N :=
  Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_right _ ha)

theorem ratio_trans (a A b B c C : Nat) (hB : 0 < B) (h1 : a * B ≤ b * A) (h2 : b * C ≤ c * B) : a * C ≤ c * A := by
  refine Nat.le_of_mul_le_mul_left ?_ hB
  calc B * (a * C) = (a * B) * C := by simp only [Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ (b * A) * C := Nat.mul_le_mul_right _ h1
    _ = (b * C) * A := by simp only [Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ (c * B) * A := Nat.mul_le_mul_right _ h2
    _ = B * (c * A) := by simp only [Nat.mul_comm, Nat.mul_left_comm]

/-! ### Gains (`Sync`): the seniors' claim grows by `bps` of their pro-rata part of a gain above the high-water mark -/

/-- `hw`: what the tranche's vault shares are worth at the mark's price. The last `min` only matters when the claim is above the mark. -/
def bumpNat (nav hw C bps S Sd : Nat) : Nat :=
  if S ≤ Sd then 0 else min (min (nav - hw) ((nav - hw) * C / hw) * bps / BPS) (nav - C)

theorem mul_div_le_left (g C h : Nat) (hc : C ≤ h) : g * C / h ≤ g := by
  rcases Nat.eq_zero_or_pos h with h0 | hp
  · subst h0; simp
  · have := Nat.div_le_div_right (c := h) (Nat.mul_le_mul_left g hc)
    rwa [Nat.mul_div_cancel _ hp] at this

/-- The first part is at most the seniors' pro-rata part of the gain, so the juniors keep at least theirs. -/
theorem bump_le_prorata (nav hw C bps S Sd : Nat) (hb : bps ≤ BPS) :
    bumpNat nav hw C bps S Sd * hw ≤ (nav - hw) * C := by
  unfold bumpNat
  split
  · simp
  · refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (mul_div_le_left _ _ _ hb) (Nat.min_le_right _ _))))
      (Nat.div_mul_le_self _ _)

/-- **The most the seniors get** of one gain: `bps` of their pro-rata part. -/
theorem bump_le_target (nav hw C bps S Sd : Nat) : bumpNat nav hw C bps S Sd * BPS * hw ≤ (nav - hw) * C * bps := by
  unfold bumpNat
  split
  · simp
  · have h1 : min (min (nav - hw) ((nav - hw) * C / hw) * bps / BPS) (nav - C) * BPS ≤ (nav - hw) * C / hw * bps :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left _ _))
        (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)))
    calc _ ≤ (nav - hw) * C / hw * bps * hw := Nat.mul_le_mul_right _ h1
      _ = (nav - hw) * C / hw * hw * bps := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

theorem bump_le_gain (nav hw C bps S Sd : Nat) (hb : bps ≤ BPS) : bumpNat nav hw C bps S Sd ≤ nav - hw := by
  unfold bumpNat
  split
  · omega
  · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (mul_div_le_left _ _ _ hb) (Nat.min_le_left _ _))

/-- A gain never lifts the claim above the NAV. -/
theorem bump_le_room (nav hw C bps S Sd : Nat) : bumpNat nav hw C bps S Sd ≤ nav - C := by
  unfold bumpNat
  split
  · omega
  · exact Nat.min_le_right _ _

theorem bump_zero (nav hw C bps S Sd : Nat) (h : nav ≤ hw) : bumpNat nav hw C bps S Sd = 0 := by
  unfold bumpNat
  have e : nav - hw = 0 := by omega
  simp [e]

theorem div_add_le (a d b h : Nat) (hb : b ≤ h) : (a + d) * b / h ≤ a * b / h + d := by
  rcases Nat.eq_zero_or_pos h with h0 | hp
  · subst h0; simp
  · have h1 : (a + d) * b ≤ a * b + d * h := by
      rw [Nat.add_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
    calc (a + d) * b / h ≤ (a * b + d * h) / h := Nat.div_le_div_right h1
      _ = a * b / h + d := Nat.add_mul_div_right _ _ hp

/-- A larger gain raises the bump by at most the difference: the juniors' value never falls because the vault earned more. -/
theorem bump_step (nav nav' hw C bps S Sd : Nat) (hb : bps ≤ BPS) (h : nav ≤ nav') :
    bumpNat nav hw C bps S Sd ≤ bumpNat nav' hw C bps S Sd ∧
    bumpNat nav' hw C bps S Sd ≤ bumpNat nav hw C bps S Sd + (nav' - nav) := by
  unfold bumpNat
  split
  · omega
  · have m1 : (nav - hw) * C / hw ≤ (nav' - hw) * C / hw := Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
    have m2 : min (nav - hw) ((nav - hw) * C / hw) ≤ min (nav' - hw) ((nav' - hw) * C / hw) := by omega
    have m3 : min (nav' - hw) ((nav' - hw) * C / hw) ≤ min (nav - hw) ((nav - hw) * C / hw) + (nav' - nav) := by
      rcases Nat.le_total C hw with hc | hc
      · have h1 : (nav' - hw) * C / hw ≤ (nav - hw) * C / hw + (nav' - nav) :=
          Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega : nav' - hw ≤ (nav - hw) + (nav' - nav))))
            (div_add_le _ _ _ _ hc)
        omega
      · rcases Nat.eq_zero_or_pos hw with h0 | hp
        · subst h0; simp
        · have h1 : nav - hw ≤ (nav - hw) * C / hw := (Nat.le_div_iff_mul_le hp).mpr (Nat.mul_le_mul_left _ hc)
          omega
    generalize min (nav - hw) ((nav - hw) * C / hw) = u at *
    generalize min (nav' - hw) ((nav' - hw) * C / hw) = u' at *
    have n1 : u * bps / BPS ≤ u' * bps / BPS := Nat.div_le_div_right (Nat.mul_le_mul_right _ m2)
    have n2 : u' * bps / BPS ≤ u * bps / BPS + (nav' - nav) :=
      Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ m3)) (div_add_le _ _ _ _ hb)
    omega

/-- **What a gain brings the seniors depends on two prices only**: the vault's price `cap / T` and the mark `mc / mt`. The claim grows by `bps` of
    `C * (price / mark - 1)`, less at most three atoms, however many vault shares `R` the tranche has: it makes no difference whether juniors
    came, left before the gain, or left after a loss. This is one step; for many see `gain_floor`. -/
theorem gain_by_price (R cap T mc mt C bps S Sd : Nat) (hT : 0 < T) (hS : Sd < S) (hb : bps ≤ BPS)
    (h0 : 0 < navNat R mc mt) (hc : C ≤ navNat R mc mt) :
    C * bps * (cap * mt) ≤ C * bps * (mc * T) + (bumpNat (navNat R cap T) (navNat R mc mt) C bps S Sd + 3) * BPS * (mc * T) := by
  have a1 : R * cap < (navNat R cap T + 1) * T := by
    have := Nat.lt_div_mul_add (a := R * cap) hT
    rw [Nat.add_mul, Nat.one_mul]; exact this
  have a2 : navNat R mc mt * mt ≤ R * mc := Nat.div_mul_le_self _ _
  have hR : 0 < R := by
    rcases Nat.eq_zero_or_pos R with e | e
    · subst e; simp [navNat] at h0
    · exact e
  generalize navNat R cap T = nav at *
  generalize navNat R mc mt = hw at *
  have b0 : bumpNat nav hw C bps S Sd = (nav - hw) * C / hw * bps / BPS := by
    unfold bumpNat
    have k1 := mul_div_le_left (nav - hw) C hw hc
    have k2 := mul_div_le_left ((nav - hw) * C / hw) bps BPS hb
    rw [Nat.min_eq_right k1, ite_eq_right (by omega)]
    exact Nat.min_eq_left (by omega)
  rw [b0]
  have b1 : (nav - hw) * C < ((nav - hw) * C / hw + 1) * hw := by
    have := Nat.lt_div_mul_add (a := (nav - hw) * C) h0
    rw [Nat.add_mul, Nat.one_mul]; exact this
  generalize (nav - hw) * C / hw = p at *
  have b2 : p * bps < (p * bps / BPS + 1) * BPS := by
    have := Nat.lt_div_mul_add (a := p * bps) (b := BPS) (by decide)
    rw [Nat.add_mul, Nat.one_mul]; exact this
  generalize p * bps / BPS = b at *
  have c1 : (nav + 1) * C ≤ (p + 2 + C) * hw := by
    have e1 : nav * C ≤ (nav - hw) * C + hw * C := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have e2 : (p + 2 + C) * hw = (p + 1) * hw + hw + hw * C := by
      rw [Nat.add_mul, Nat.mul_comm C hw]; congr 1; rw [Nat.add_mul, Nat.add_mul]; omega
    rw [Nat.add_mul, Nat.one_mul, e2]; omega
  have c2 : C * (cap * mt) ≤ (p + 2 + C) * (mc * T) := by
    apply Nat.le_of_mul_le_mul_left _ hR
    calc R * (C * (cap * mt)) = (R * cap) * (C * mt) := by ac_rfl
      _ ≤ ((nav + 1) * T) * (C * mt) := Nat.mul_le_mul_right _ (Nat.le_of_lt a1)
      _ = ((nav + 1) * C) * (T * mt) := by ac_rfl
      _ ≤ ((p + 2 + C) * hw) * (T * mt) := Nat.mul_le_mul_right _ c1
      _ = (hw * mt) * ((p + 2 + C) * T) := by ac_rfl
      _ ≤ (R * mc) * ((p + 2 + C) * T) := Nat.mul_le_mul_right _ a2
      _ = R * ((p + 2 + C) * (mc * T)) := by ac_rfl
  have c3 : (p + 2 + C) * bps ≤ C * bps + (b + 3) * BPS := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul b 3] at *; omega
  calc C * bps * (cap * mt) = C * (cap * mt) * bps := by ac_rfl
    _ ≤ (p + 2 + C) * (mc * T) * bps := Nat.mul_le_mul_right _ c2
    _ = (p + 2 + C) * bps * (mc * T) := by ac_rfl
    _ ≤ (C * bps + (b + 3) * BPS) * (mc * T) := Nat.mul_le_mul_right _ c3
    _ = _ := Nat.add_mul _ _ _

/-! ### Whoever syncs, and how often: the claim compounds, and never by less than `(price / mark) ^ (bps / BPS)` -/

/-- A weighted mean of `x` and `y` is at least their weighted geometric mean, one `y` among `n + 1` numbers. -/
theorem tangent (x y : Nat) : ∀ n : Nat, (n + 1) * (x ^ n * y) ≤ n * x ^ (n + 1) + y ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    have ih := Nat.mul_le_mul_right y (tangent x y n)
    have sq : 2 * (x * y) ≤ x * x + y * y := by
      rcases Nat.le_total x y with h | h <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h <;> grind
    have s := Nat.mul_le_mul_left ((n + 1) * x ^ n) sq
    simp only [Nat.pow_succ] at *
    generalize x ^ n = u at *
    generalize y ^ n = v at *
    grind

/-- One more number `c` beside `n` numbers with the sum `A`. -/
theorem mean_step (n A c : Nat) : (n + 1) ^ (n + 1) * (A ^ n * c) ≤ n ^ n * (A + c) ^ (n + 1) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp
  · have t := tangent ((n + 1) * A) (n * (A + c)) n
    apply Nat.le_of_mul_le_mul_left _ hn
    simp only [Nat.mul_pow, Nat.pow_succ] at *
    generalize (n + 1) ^ n = p at *
    generalize A ^ n = q at *
    generalize n ^ n = r at *
    generalize (A + c) ^ n = s at *
    grind

/-- The weighted mean of `i` times `m` and `j` times `P` is at least their geometric mean, without fractions or roots. -/
theorem mean_pow (m P i : Nat) : ∀ j : Nat, (i + j) ^ (i + j) * (m ^ i * P ^ j) ≤ (i * m + j * P) ^ (i + j)
  | 0 => by simp [Nat.mul_pow]
  | j + 1 => by
    have ih := mean_pow m P i j
    have s := mean_step (i + j) (i * m + j * P) P
    have hp : 0 < (i + j) ^ (i + j) := by
      rcases Nat.eq_zero_or_pos (i + j) with h | h
      · rw [h]; decide
      · exact Nat.pow_pos h
    apply Nat.le_of_mul_le_mul_left _ hp
    have e : i * m + (j + 1) * P = i * m + j * P + P := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [e, ← Nat.add_assoc i j 1]
    refine Nat.le_trans ?_ s
    calc (i + j) ^ (i + j) * ((i + j + 1) ^ (i + j + 1) * (m ^ i * P ^ (j + 1)))
        = (i + j + 1) ^ (i + j + 1) * ((i + j) ^ (i + j) * (m ^ i * P ^ j) * P) := by rw [Nat.pow_succ P j]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ih)

/-- A claim that grows by `b / n` of `C * (P / m - 1)` grows at least by the factor `(P / m) ^ (b / n)`. -/
theorem floor_of_linear (C X m P b n : Nat) (hb : b ≤ n) (hm : 0 < m) (hn : 0 < n)
    (h : C * b * P ≤ C * b * m + (X - C) * n * m) (hX : C ≤ X) : C ^ n * P ^ b ≤ X ^ n * m ^ b := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hX
  have h1 : C * (i * m + b * P) ≤ (C + d) * ((b + i) * m) := by
    rw [Nat.add_sub_cancel_left] at h; grind
  have h2 := Nat.pow_le_pow_left h1 (b + i)
  have h3 := mean_pow m P i b
  rw [Nat.add_comm i b] at h3
  have hp : 0 < (b + i) ^ (b + i) * m ^ i := Nat.mul_pos (Nat.pow_pos hn) (Nat.pow_pos hm)
  apply Nat.le_of_mul_le_mul_left _ hp
  calc (b + i) ^ (b + i) * m ^ i * (C ^ (b + i) * P ^ b)
      = C ^ (b + i) * ((b + i) ^ (b + i) * (m ^ i * P ^ b)) := by ac_rfl
    _ ≤ C ^ (b + i) * (i * m + b * P) ^ (b + i) := Nat.mul_le_mul_left _ h3
    _ = (C * (i * m + b * P)) ^ (b + i) := (Nat.mul_pow _ _ _).symm
    _ ≤ _ := h2
    _ = (b + i) ^ (b + i) * m ^ i * ((C + d) ^ (b + i) * m ^ b) := by
      rw [Nat.mul_pow, Nat.mul_pow, Nat.add_comm b i, Nat.pow_add m i b]; ac_rfl

/-- **The floor of the seniors' part.** One `Sync` (or deposit, or exit) at the price `cap / T` lifts the claim at least by the factor
    `(price / mark) ^ (bps / BPS)`, less three atoms. The factors of two steps multiply to the factor of the whole way, so this floor is the same
    however often anybody syncs in between; only the atoms add up. Written without roots: both sides to the power `BPS`. -/
theorem gain_floor (R cap T mc mt C bps S Sd : Nat) (hT : 0 < T) (hS : Sd < S) (hb : bps ≤ BPS)
    (h0 : 0 < navNat R mc mt) (hc : C ≤ navNat R mc mt) (hm : 0 < mc) :
    C ^ BPS * (cap * mt) ^ bps ≤ (C + (bumpNat (navNat R cap T) (navNat R mc mt) C bps S Sd + 3)) ^ BPS * (mc * T) ^ bps :=
  floor_of_linear C _ (mc * T) (cap * mt) bps BPS hb (Nat.mul_pos hm hT) (by decide)
    (by rw [Nat.add_sub_cancel_left]; exact gain_by_price R cap T mc mt C bps S Sd hT hS hb h0 hc) (Nat.le_add_right _ _)

/-- With `a + b = BPS`: the factor of a gain shared out in two parts (`m0` to `m1`, `m1` to `m2`) is at most the factor of the same gain in one. -/
theorem split_le (a b m0 m1 m2 : Nat) (h1 : m0 ≤ m1) (h2 : m1 ≤ m2) :
    (a * m0 + b * m1) * (a * m1 + b * m2) ≤ (a * m0 + b * m2) * ((a + b) * m1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h2
  have : (a * m0 + b * (m0 + d + e)) * ((a + b) * (m0 + d)) = (a * m0 + b * (m0 + d)) * (a * (m0 + d) + b * (m0 + d + e)) + a * b * (d * e) := by grind
  omega

/-! ### One exit -/

/-- Value of `x` of the `N` shares of a class worth `V`. -/
def valNat (x V N : Nat) : Nat := x * V / N
/-- Vault shares that pay a value `v`, at the vault's own price (paid capital `cap` over all `T` shares). -/
def burnNat (v T cap : Nat) : Nat := v * T / cap
/-- What the vault pays for `q` shares (`PercolatorVault`, Op 3 on a vault without a delay). -/
def paidNat (q T cap : Nat) : Nat := q * cap / T

/-- **How much**: at most the value of the shares, and less by at most the price of one vault share and one atom. -/
theorem exit_paid (v T cap : Nat) (hT : 0 < T) (hcap : 0 < cap) :
    paidNat (burnNat v T cap) T cap ≤ v ∧ v ≤ paidNat (burnNat v T cap) T cap + cap / T + 1 := by
  unfold paidNat burnNat
  have h : v * T / cap * cap ≤ v * T := Nat.div_mul_le_self _ _
  have h1 : v * T < (v * T / cap + 1) * cap := by
    have := Nat.lt_div_mul_add (a := v * T) hcap
    rw [Nat.add_mul, Nat.one_mul]; exact this
  constructor
  · calc v * T / cap * cap / T ≤ v * T / T := Nat.div_le_div_right h
      _ = v := Nat.mul_div_cancel _ hT
  · rw [Nat.add_mul, Nat.one_mul] at h1
    generalize v * T / cap * cap = a at *
    have ha := Nat.div_add_mod a T
    have hc := Nat.div_add_mod cap T
    have ra := Nat.mod_lt a hT
    have rc := Nat.mod_lt cap hT
    have : v * T < (a / T + cap / T + 2) * T := by
      have e : (a / T + cap / T + 2) * T = T * (a / T) + T * (cap / T) + 2 * T := by
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm (a / T), Nat.mul_comm (cap / T)]
      omega
    have := Nat.lt_of_mul_lt_mul_right this
    omega

theorem val_le (x V N : Nat) (h : x ≤ N) : valNat x V N ≤ V := by
  unfold valNat
  rcases Nat.eq_zero_or_pos N with h0 | hp
  · subst h0; simp
  · have := Nat.div_le_div_right (c := N) (Nat.mul_le_mul_right V h)
    rwa [Nat.mul_div_cancel_left _ hp] at this

/-- Who leaves with `x` of the `N` shares of a class burns at most `x / N` of the tranche's vault shares: the part of later profit that
    belongs to those who stay in the class does not shrink. -/
theorem burn_le_fraction (x N V R T cap : Nat) (hcap : 0 < cap) (hV : V ≤ navNat R cap T) :
    burnNat (valNat x V N) T cap * N ≤ x * R := by
  unfold burnNat valNat
  have h1 : x * V / N * T / cap * cap ≤ x * V / N * T := Nat.div_mul_le_self _ _
  have h2 : x * V / N * N ≤ x * V := Nat.div_mul_le_self _ _
  have h3 : V * T ≤ R * cap := Nat.le_trans (Nat.mul_le_mul_right _ hV) (Nat.div_mul_le_self _ _)
  apply Nat.le_of_mul_le_mul_right _ hcap
  calc x * V / N * T / cap * N * cap = x * V / N * T / cap * cap * N := Nat.mul_right_comm _ _ _
    _ ≤ x * V / N * T * N := Nat.mul_le_mul_right _ h1
    _ = x * V / N * N * T := Nat.mul_right_comm _ _ _
    _ ≤ x * V * T := Nat.mul_le_mul_right _ h2
    _ = x * (V * T) := Nat.mul_assoc _ _ _
    _ ≤ x * (R * cap) := Nat.mul_le_mul_left _ h3
    _ = x * R * cap := (Nat.mul_assoc _ _ _).symm

/-- An exit worth `v` takes at most `v` out of the tranche, and adds nothing to it. -/
theorem exit_nav (R v T cap : Nat) (hq : burnNat v T cap < T) (hR : burnNat v T cap ≤ R) :
    navNat R cap T ≤ navNat (R - burnNat v T cap) (cap - paidNat (burnNat v T cap) T cap) (T - burnNat v T cap) + v := by
  have hT : 0 < T := by omega
  generalize hqe : burnNat v T cap = q at *
  have hv : q * cap ≤ v * T := by rw [← hqe]; exact Nat.div_mul_le_self _ _
  have hp : paidNat q T cap * T ≤ q * cap := Nat.div_mul_le_self _ _
  generalize paidNat q T cap = p at *
  unfold navNat
  have h1 : R * cap / T ≤ (R - q) * cap / T + v := by
    have e : R * cap = (R - q) * cap + q * cap := by rw [← Nat.add_mul]; congr 1; omega
    calc R * cap / T ≤ ((R - q) * cap + v * T) / T := Nat.div_le_div_right (by omega)
      _ = (R - q) * cap / T + v := Nat.add_mul_div_right _ _ hT
  have h2 : (R - q) * cap / T ≤ (R - q) * (cap - p) / (T - q) := by
    apply div_mono_cross _ _ _ _ hT (by omega)
    have : cap * (T - q) ≤ (cap - p) * T := by
      rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm cap q]; omega
    calc (R - q) * cap * (T - q) = (R - q) * (cap * (T - q)) := Nat.mul_assoc _ _ _
      _ ≤ (R - q) * ((cap - p) * T) := Nat.mul_le_mul_left _ this
      _ = (R - q) * (cap - p) * T := (Nat.mul_assoc _ _ _).symm
  omega

/-! ### The vault's own rule, and a direct holder beside the tranche -/

/-- When the vault pays a holder for `q` shares: 1,000 dead shares stay, Core has the money free, and after it the vault keeps five
    times the margin of its open positions (`pvRequireExitGate`), and Core's own margin rule. -/
def vaultPays (q T cap free im : Nat) : Prop :=
  q + 1000 ≤ T ∧ paidNat q T cap ≤ free ∧ im + paidNat q T cap ≤ cap ∧ (im = 0 ∨ im ≤ (cap - paidNat q T cap) / 5)

/-- **Whenever the vault pays a direct holder `v` or more, it pays the exit worth `v` too**, in the same state. -/
theorem direct_same (q' v T cap free im : Nat) (hcap : 0 < cap) (h : vaultPays q' T cap free im) (hv : v ≤ paidNat q' T cap) :
    vaultPays (burnNat v T cap) T cap free im := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hT : 0 < T := by omega
  have hp : v * T ≤ q' * cap := Nat.le_trans (Nat.mul_le_mul_right _ hv) (Nat.div_mul_le_self _ _)
  have hq : burnNat v T cap ≤ q' := by
    have := Nat.div_le_div_right (c := cap) hp
    rwa [Nat.mul_div_cancel _ hcap] at this
  have hm : paidNat (burnNat v T cap) T cap ≤ paidNat q' T cap := Nat.div_le_div_right (Nat.mul_le_mul_right _ hq)
  refine ⟨by omega, by omega, by omega, ?_⟩
  rcases h4 with h4 | h4
  · exact Or.inl h4
  · exact Or.inr (Nat.le_trans h4 (Nat.div_le_div_right (by omega)))

/-- A vault filled up to its market maker's entry limit (margin at most a tenth of its capital) still pays out half of its capital. -/
theorem half_can_leave (q T cap free im : Nat) (hq : q + 1000 ≤ T) (hf : paidNat q T cap ≤ free) (him : im ≤ cap / 10)
    (hh : 2 * paidNat q T cap ≤ cap) : vaultPays q T cap free im := by
  refine ⟨hq, hf, by omega, Or.inr ?_⟩
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)

/-! ### The tranche over any sequence of actions by anybody -/

/-- Vault: the tranche's shares `R` of `T`, paid capital `cap`. Tranche: senior claim `C`, the mark `mc / mt` (the vault's capital and shares at
    the last high: a price), class shares `S` and `J` with their dead shares `Sd`, `Jd`, and the junior shares `pj` whose owners asked to leave. -/
structure St where
  R : Nat
  T : Nat
  cap : Nat
  C : Nat
  mc : Nat
  mt : Nat
  S : Nat
  Sd : Nat
  J : Nat
  Jd : Nat
  pj : Nat

def St.nav (s : St) : Nat := navNat s.R s.cap s.T
/-- The tranche's shares at the mark's price. -/
def St.hw (s : St) : Nat := navNat s.R s.mc s.mt
/-- The claim after `Sync`; every deposit and exit syncs first. -/
def St.claim (bps : Nat) (s : St) : Nat := s.C + bumpNat s.nav s.hw s.C bps s.S s.Sd
/-- The mark follows the vault's price up while somebody has senior shares, and never down. -/
def St.raise (s : St) : St :=
  { s with mc := if s.Sd < s.S ∧ s.hw < s.nav then s.cap else s.mc, mt := if s.Sd < s.S ∧ s.hw < s.nav then s.T else s.mt }
def St.sync (bps : Nat) (s : St) : St := St.raise { s with C := s.claim bps }
/-- What the classes are worth now. -/
def St.sv (bps : Nat) (s : St) : Nat := seniorVal s.nav (s.claim bps)
def St.jv (bps : Nat) (s : St) : Nat := juniorVal s.nav (s.claim bps)

inductive Ev where
  | vault (T' cap' : Nat)  -- anything others do at the vault: deposits, withdrawals, donations, profit paid to it
  | sync
  -- A deposit is two steps. First `vault`: the vault takes the money and mints whole shares (`mint_price`), which can lift its price. Then
  -- the tranche shares that rise out and adds the new shares at the new price:
  | sdep (k m : Nat)       -- senior deposit: `k` of the vault's shares become the tranche's, the class mints `m`
  | jdep (k m : Nat)
  | sfirst (k d : Nat)     -- the first deposit of a class; `d` of its shares are nobody's
  | jfirst (k d : Nat)
  | jask (x : Nat)         -- a junior asks to leave / takes it back (a senior's request changes no number here)
  | jback (x : Nat)
  | sexit (x : Nat)
  | jexit (x : Nat)

def exitTo (s : St) (v : Nat) : St :=
  { s with R := s.R - burnNat v s.T s.cap, T := s.T - burnNat v s.T s.cap,
           cap := s.cap - paidNat (burnNat v s.T s.cap) s.T s.cap }

/-- `k` more of the vault's shares are the tranche's, before the class shares are booked. -/
def depTo (s : St) (k : Nat) : St := { s with R := s.R + k }

def step (bps : Nat) (s : St) : Ev → St
  | .vault T' cap' => { s with T := T', cap := cap' }
  | .sync => s.sync bps
  | .sdep k m =>
      let e := depTo (s.sync bps) k
      St.raise { e with C := s.claim bps + (e.nav - s.nav), S := s.S + m }
  | .jdep k m => St.raise { depTo (s.sync bps) k with J := s.J + m }
  | .sfirst k d =>
      let e := depTo (s.sync bps) k
      St.raise { e with C := s.claim bps + (e.nav - s.nav), S := e.nav - s.nav, Sd := d }
  | .jfirst k d =>
      let e := depTo (s.sync bps) k
      St.raise { e with J := s.jv bps + (e.nav - s.nav), Jd := d }
  | .jask x => { s with pj := s.pj + x }
  | .jback x => { s with pj := s.pj - x }
  | .sexit x =>
      St.raise { exitTo (s.sync bps) (valNat x (s.sv bps) s.S) with C := s.claim bps - valNat x (s.claim bps) s.S, S := s.S - x }
  | .jexit x => St.raise { exitTo (s.sync bps) (valNat x (s.jv bps) s.J) with J := s.J - x, pj := s.pj - x }

/-- What has to be true for each action to go through. For `vault`: the price of a vault share does not fall, which is what the vault
    guarantees for everything but its trading results. A loss of the vault is not an action of this list (`juniors_first`). -/
def guard (bps : Nat) (s : St) : Ev → Prop
  | .vault T' cap' => s.R ≤ T' ∧ 0 < T' ∧ s.cap * T' ≤ cap' * s.T
  | .sync => True
  | .sdep k m => 0 < s.S ∧ s.R + k ≤ s.T ∧ s.claim bps ≤ s.nav ∧
      m * s.claim bps ≤ (navNat (s.R + k) s.cap s.T - s.nav) * s.S
  | .jdep k m => 0 < s.J ∧ s.R + k ≤ s.T ∧ s.claim bps ≤ s.nav ∧
      m * s.jv bps ≤ (navNat (s.R + k) s.cap s.T - s.nav) * s.J
  | .sfirst k d => s.S = 0 ∧ s.R + k ≤ s.T ∧ 0 < d ∧
      d ≤ navNat (s.R + k) s.cap s.T - s.nav
  | .jfirst k d => s.J = 0 ∧ s.R + k ≤ s.T ∧ s.claim bps ≤ s.nav ∧ 0 < d ∧
      d ≤ s.jv bps + (navNat (s.R + k) s.cap s.T - s.nav)
  | .jask x => s.pj + x + s.Jd ≤ s.J
  | .jback x => x ≤ s.pj
  | .sexit x => 0 < x ∧ x + s.Sd ≤ s.S ∧ 0 < s.cap
  | .jexit x => 0 < x ∧ x ≤ s.pj ∧ 0 < s.cap

/-- **What the vault does with a deposit of `a` is an allowed `vault` step**: it mints `k = a * T / cap` whole shares and keeps all the money, so its price
    does not fall. -/
theorem mint_price (T cap a k : Nat) (hk : k ≤ a * T / cap) : cap * (T + k) ≤ (cap + a) * T := by
  have h : k * cap ≤ a * T := Nat.le_trans (Nat.mul_le_mul_right _ hk) (Nat.div_mul_le_self _ _)
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm cap k]; omega

/-- New shares never lower what the tranche has. -/
theorem nav_grows (R k cap T : Nat) : navNat R cap T ≤ navNat (R + k) cap T :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

/-- **A depositor is never credited more than they paid**: `k` shares minted for `a` add at most `a` to the NAV, at the vault's price after the mint. -/
theorem credit_le_paid (R T cap a k : Nat) (hT : 0 < T) (hk : k ≤ a * T / cap) :
    navNat (R + k) (cap + a) (T + k) ≤ navNat R (cap + a) (T + k) + a := by
  have h := mint_price T cap a k hk
  have e : k * (cap + a) ≤ a * (T + k) := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm a k]; rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm cap k] at h; omega
  unfold navNat
  calc (R + k) * (cap + a) / (T + k) ≤ (R * (cap + a) + a * (T + k)) / (T + k) := Nat.div_le_div_right (by rw [Nat.add_mul]; omega)
    _ = _ := Nat.add_mul_div_right _ _ (by omega)

/-- True for every tranche on a vault that has shares (`new_inv`), and kept by everything (`step_inv`). -/
def Inv (s : St) : Prop :=
  s.R ≤ s.T ∧ 0 < s.T ∧ (s.S = 0 → s.C = 0) ∧ (0 < s.S → 0 < s.Sd) ∧ s.Sd ≤ s.S ∧ (0 < s.J → 0 < s.Jd) ∧ s.pj + s.Jd ≤ s.J

/-- A new tranche: no vault shares, no class shares, claim 0, no mark. -/
theorem new_inv (T cap : Nat) (hT : 0 < T) : Inv ⟨0, T, cap, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  refine ⟨?_, hT, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

/-- After `raise` nothing is left to share out. -/
theorem raise_synced (bps : Nat) (s : St) : s.raise.claim bps = s.C := by
  show s.C + bumpNat s.nav s.raise.hw s.C bps s.S s.Sd = s.C
  by_cases h0 : s.S ≤ s.Sd
  · unfold bumpNat; simp [h0]
  · have h : s.nav ≤ s.raise.hw := by
      show navNat s.R s.cap s.T ≤ navNat s.R (if s.Sd < s.S ∧ s.hw < s.nav then s.cap else s.mc) (if s.Sd < s.S ∧ s.hw < s.nav then s.T else s.mt)
      by_cases h : s.Sd < s.S ∧ s.hw < s.nav
      · rw [ite_eq_left h, ite_eq_left h]; exact Nat.le_refl _
      · rw [ite_eq_right h, ite_eq_right h]; exact Nat.le_of_not_lt fun g => h ⟨by omega, g⟩
    rw [bump_zero _ _ _ _ _ _ h]; rfl

/-- The exit's shares are in the receipt, and one stays: with `x < N` shares of a class worth at most the NAV, `q` is below `R`, or
    both are 0. -/
theorem burn_le_R (x N V R T cap : Nat) (hN : 0 < N) (hx : x ≤ N) (hcap : 0 < cap) (hV : V ≤ navNat R cap T) :
    burnNat (valNat x V N) T cap ≤ R := by
  have h := burn_le_fraction x N V R T cap hcap hV
  have h2 : burnNat (valNat x V N) T cap * N ≤ R * N := by
    rw [Nat.mul_comm R N]; exact Nat.le_trans h (Nat.mul_le_mul_right _ hx)
  exact Nat.le_of_mul_le_mul_right h2 hN

theorem burn_lt (x N V R T cap : Nat) (hx : x < N) (hcap : 0 < cap) (hV : V ≤ navNat R cap T) (hR : 0 < R) :
    burnNat (valNat x V N) T cap < R := by
  have hN : 0 < N := by omega
  have h := burn_le_fraction x N V R T cap hcap hV
  have h2 : burnNat (valNat x V N) T cap * N < R * N := by
    rw [Nat.mul_comm R N]; exact Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right hx hR)
  exact Nat.lt_of_mul_lt_mul_right h2

theorem sv_le_nav (bps : Nat) (s : St) : s.sv bps ≤ s.nav := by unfold St.sv seniorVal; omega
theorem jv_le_nav (bps : Nat) (s : St) : s.jv bps ≤ s.nav := by unfold St.jv juniorVal; omega

/-- The burned shares are worth at least what is paid for them, and the rounding that stays in the vault is less than that. So the NAV
    of those who stay does not rise by an exit either. -/
theorem exit_nav_le (R q T cap : Nat) (hR : R ≤ T) (hqR : q ≤ R) (hqT : q < T) :
    navNat (R - q) (cap - paidNat q T cap) (T - q) ≤ navNat R cap T := by
  have hT : 0 < T := by omega
  unfold navNat
  apply div_mono_cross _ _ _ _ (by omega) hT
  have hd := Nat.div_add_mod (q * cap) T
  have hr := Nat.mod_lt (q * cap) hT
  unfold paidNat
  generalize q * cap / T = p at *
  generalize hre : q * cap % T = r at *
  have hpc : p ≤ cap := by
    have h1 : T * p ≤ T * cap := by
      calc T * p ≤ q * cap := by omega
        _ ≤ T * cap := Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left h1 hT
  have e1 : (cap - p) * T = cap * (T - q) + r := by
    rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_comm p T, Nat.mul_comm cap q]
    have : q * cap ≤ cap * T := by rw [Nat.mul_comm cap T]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have e2 : (R - q) * r ≤ (T - q) * (q * cap) := Nat.mul_le_mul (by omega) (by omega)
  have e3 : R * cap * (T - q) = (R - q) * (cap * (T - q)) + (T - q) * (q * cap) := by
    have : R = (R - q) + q := by omega
    calc R * cap * (T - q) = R * (cap * (T - q)) := Nat.mul_assoc _ _ _
      _ = ((R - q) + q) * (cap * (T - q)) := by rw [← this]
      _ = (R - q) * (cap * (T - q)) + q * (cap * (T - q)) := Nat.add_mul _ _ _
      _ = _ := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm]
  calc (R - q) * (cap - p) * T = (R - q) * ((cap - p) * T) := Nat.mul_assoc _ _ _
    _ = (R - q) * (cap * (T - q)) + (R - q) * r := by rw [e1, Nat.mul_add]
    _ ≤ R * cap * (T - q) := by omega

/-- Facts about an exit of `x < N` shares of a class worth `V`, in one place. -/
theorem exit_facts (s : St) (x N V : Nat) (hi : Inv s) (hx : x < N) (hcap : 0 < s.cap) (hV : V ≤ s.nav) :
    burnNat (valNat x V N) s.T s.cap ≤ s.R ∧
    0 < s.T - burnNat (valNat x V N) s.T s.cap ∧
    s.nav ≤ (exitTo s (valNat x V N)).nav + valNat x V N ∧
    (exitTo s (valNat x V N)).nav ≤ s.nav := by
  obtain ⟨hRT, hT, _⟩ := hi
  have hq : burnNat (valNat x V N) s.T s.cap ≤ s.R := burn_le_R x N V s.R s.T s.cap (by omega) (by omega) hcap hV
  have hqT : burnNat (valNat x V N) s.T s.cap < s.T := by
    rcases Nat.eq_zero_or_pos s.R with h0 | hp
    · omega
    · exact Nat.lt_of_lt_of_le (burn_lt x N V s.R s.T s.cap hx hcap hV hp) hRT
  exact ⟨hq, by omega, exit_nav s.R _ s.T s.cap hqT hq, exit_nav_le s.R _ s.T s.cap hRT hq hqT⟩

/-- **The program's own checks never stop an exit** of a senior ticket of `x` shares (`Inv` holds in every state that can be reached,
    `reach_inv`): the shares, the vault shares and the claim are there to subtract from, and the NAV falls by no more than
    the value paid. What is left is the wait, an exit worth less than one atom, the owner's own minimum, and the vault (`direct_same`). -/
theorem senior_exit_checks (bps : Nat) (s : St) (x : Nat) (hi : Inv s) (hcap : 0 < s.cap) (h0 : 0 < x)
    (hx : x + s.Sd ≤ s.S) :
    x < s.S ∧ burnNat (valNat x (s.sv bps) s.S) s.T s.cap ≤ s.R ∧
    valNat x (s.claim bps) s.S ≤ s.claim bps ∧
    s.nav ≤ (exitTo s (valNat x (s.sv bps) s.S)).nav + valNat x (s.sv bps) s.S := by
  have h4 := hi.2.2.2.1 (by omega)
  have f := exit_facts s x s.S _ hi (by omega) hcap (sv_le_nav bps s)
  exact ⟨by omega, f.1, val_le x (s.claim bps) s.S (by omega), f.2.2.1⟩

/-- The same for a junior ticket; the seniors' cover comes on top (`notice_over`). -/
theorem junior_exit_checks (bps : Nat) (s : St) (x : Nat) (hi : Inv s) (hcap : 0 < s.cap) (h0 : 0 < x) (hx : x ≤ s.pj) :
    x < s.J ∧ burnNat (valNat x (s.jv bps) s.J) s.T s.cap ≤ s.R ∧
    s.nav ≤ (exitTo s (valNat x (s.jv bps) s.J)).nav + valNat x (s.jv bps) s.J := by
  have h7 := hi.2.2.2.2.2.2
  have h6 := hi.2.2.2.2.2.1 (by omega)
  have f := exit_facts s x s.J _ hi (by omega) hcap (jv_le_nav bps s)
  exact ⟨by omega, f.1, f.2.2.1⟩

/-- Taking `d ≤ x / S` of the senior value out, with the same part of the claim, costs no other senior and no junior anything. -/
theorem senior_leaves (x S nav C d : Nat) (hx : x < S) (hd : d ≤ valNat x (seniorVal nav C) S) :
    seniorVal nav C * (S - x) ≤ seniorVal (nav - d) (C - valNat x C S) * S ∧
    juniorVal nav C ≤ juniorVal (nav - d) (C - valNat x C S) := by
  have key : ∀ V e : Nat, e ≤ x * V / S → V * (S - x) ≤ (V - e) * S := fun V e he => by
    have hq : e * S ≤ x * V := Nat.le_trans (Nat.mul_le_mul_right S he) (Nat.div_mul_le_self _ _)
    rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm V x]; omega
  have hcC := val_le x C S (by omega)
  have hc := key C (valNat x C S) (Nat.le_refl _)
  by_cases h : C ≤ nav
  · have e1 : seniorVal nav C = C := by unfold seniorVal; omega
    rw [e1] at hd
    have e2 : seniorVal (nav - d) (C - valNat x C S) = C - valNat x C S := by unfold seniorVal; omega
    rw [e1, e2]
    exact ⟨hc, by unfold juniorVal; omega⟩
  · have e1 : seniorVal nav C = nav := by unfold seniorVal; omega
    rw [e1] at hd
    have hn := key nav d hd
    rw [e1]
    refine ⟨?_, by unfold juniorVal; omega⟩
    have hm : nav * (S - x) ≤ C * (S - x) := Nat.mul_le_mul_right _ (by omega)
    unfold seniorVal
    rcases Nat.le_total (nav - d) (C - valNat x C S) with hh | hh
    · rw [Nat.min_eq_left hh]; exact hn
    · rw [Nat.min_eq_right hh]; omega

/-- The same for a junior: the seniors' value stays, the other juniors lose nothing. -/
theorem junior_leaves (x J nav C d : Nat) (hx : x < J) (hd : d ≤ valNat x (juniorVal nav C) J) :
    seniorVal (nav - d) C = seniorVal nav C ∧
    juniorVal nav C * (J - x) ≤ juniorVal (nav - d) C * J := by
  have hq : d * J ≤ x * juniorVal nav C := Nat.le_trans (Nat.mul_le_mul_right J hd) (Nat.div_mul_le_self _ _)
  have hv : d ≤ juniorVal nav C := Nat.le_trans hd (val_le _ _ _ (by omega))
  have e : juniorVal (nav - d) C = juniorVal nav C - d := by unfold juniorVal at *; omega
  refine ⟨by unfold seniorVal; unfold juniorVal at hv; omega, ?_⟩
  rw [e, Nat.mul_sub, Nat.sub_mul, Nat.mul_comm (juniorVal nav C) x]; omega

/-- After every deposit, exit and sync there is nothing left to share out. -/
theorem synced_after (bps : Nat) (s : St) (e : Ev)
    (he : ∀ T' cap', e ≠ .vault T' cap') (ha : ∀ x, e ≠ .jask x) (hk : ∀ x, e ≠ .jback x) :
    (step bps s e).claim bps = (step bps s e).C := by
  cases e with
  | vault T' cap' => exact absurd rfl (he _ _)
  | jask x => exact absurd rfl (ha _)
  | jback x => exact absurd rfl (hk _)
  | sfirst k d => exact raise_synced _ _
  | sdep k m => exact raise_synced _ _
  | jfirst k d => exact raise_synced _ _
  | sync => exact raise_synced _ _
  | jdep k m => exact raise_synced _ _
  | sexit x => exact raise_synced _ _
  | jexit x => exact raise_synced _ _

/-- A mark that `raise` changes is the price of that moment, and that is higher (cross-multiplied). -/
theorem raise_mark (u : St) (hT : 0 < u.T) (hm : 0 < u.mt) :
    ((u.raise.mc = u.mc ∧ u.raise.mt = u.mt) ∨ (u.raise.mc = u.cap ∧ u.raise.mt = u.T)) ∧
    0 < u.raise.mt ∧ u.mc * u.raise.mt ≤ u.raise.mc * u.mt := by
  by_cases h : u.Sd < u.S ∧ u.hw < u.nav
  · have e1 : u.raise.mc = u.cap := ite_eq_left h
    have e2 : u.raise.mt = u.T := ite_eq_left h
    rw [e1, e2]
    refine ⟨Or.inr ⟨rfl, rfl⟩, hT, Nat.le_of_not_lt fun g => ?_⟩
    have : navNat u.R u.cap u.T ≤ navNat u.R u.mc u.mt := by
      unfold navNat
      refine div_mono_cross _ _ _ _ hT hm ?_
      calc u.R * u.cap * u.mt = u.R * (u.cap * u.mt) := Nat.mul_assoc _ _ _
        _ ≤ u.R * (u.mc * u.T) := Nat.mul_le_mul_left _ (Nat.le_of_lt g)
        _ = u.R * u.mc * u.T := (Nat.mul_assoc _ _ _).symm
    exact absurd h.2 (Nat.not_lt.mpr this)
  · have e1 : u.raise.mc = u.mc := ite_eq_right h
    have e2 : u.raise.mt = u.mt := ite_eq_right h
    rw [e1, e2]
    exact ⟨Or.inl ⟨rfl, rfl⟩, hm, Nat.le_refl _⟩

/-- The price after an exit is the price before it, up to the one atom of rounding that stays in the vault. -/
theorem exit_price (q T cap : Nat) (hT : 0 < T) : (cap - paidNat q T cap) * T ≤ cap * (T - q) + T := by
  have h : q * cap < (paidNat q T cap + 1) * T := by
    have := Nat.lt_div_mul_add (a := q * cap) hT
    rw [Nat.add_mul, Nat.one_mul]; exact this
  rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_comm cap q]
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

theorem step_inv (bps : Nat) (s : St) (e : Ev) (hi : Inv s) (hg : guard bps s e) : Inv (step bps s e) := by
  have hi' := hi
  have hc0 : s.S = 0 → s.claim bps = 0 := fun h => by
    unfold St.claim bumpNat; simp [hi.2.2.1 h, h]
  obtain ⟨h1, h2, h0, h4, h5, h6, h7⟩ := hi
  cases e with
  | vault T' cap' => obtain ⟨a, b, _⟩ := hg; exact ⟨a, b, h0, h4, h5, h6, h7⟩
  | sync => exact ⟨h1, h2, hc0, h4, h5, h6, h7⟩
  | sdep k m =>
    obtain ⟨g0, gR, _⟩ := hg
    exact ⟨gR, h2, fun h => absurd h (by show s.S + m ≠ 0; omega), fun _ => h4 g0,
      Nat.le_trans h5 (Nat.le_add_right _ _), h6, h7⟩
  | jdep k m =>
    obtain ⟨g0, gR, _⟩ := hg
    exact ⟨gR, h2, hc0, h4, h5, fun _ => h6 g0,
      Nat.le_trans h7 (Nat.le_add_right _ _)⟩
  | sfirst k d =>
    obtain ⟨g1, g2, g3, g4⟩ := hg
    refine ⟨g2, h2, ?_, fun _ => g3, g4, h6, h7⟩
    show navNat (s.R + k) s.cap s.T - s.nav = 0 → s.claim bps + (navNat (s.R + k) s.cap s.T - s.nav) = 0
    have := hc0 g1; omega
  | jfirst k d =>
    obtain ⟨g1, g2, g3, g4, g5⟩ := hg
    refine ⟨g2, h2, hc0, h4, h5, fun _ => g4, ?_⟩
    show s.pj + d ≤ s.jv bps + (navNat (s.R + k) s.cap s.T - s.nav)
    omega
  | jask x => refine ⟨h1, h2, h0, h4, h5, h6, ?_⟩; simp only [step, guard] at *; omega
  | jback x => refine ⟨h1, h2, h0, h4, h5, h6, ?_⟩; simp only [step, guard] at *; omega
  | sexit x =>
    obtain ⟨hpos, hx, hcap⟩ := hg
    have f := exit_facts s x s.S _ hi' (by omega) hcap (sv_le_nav bps s)
    refine ⟨Nat.sub_le_sub_right h1 _, f.2.1, ?_, fun _ => h4 (by omega), ?_, h6, h7⟩
    · show s.S - x = 0 → _
      intro h; have := h4 (by omega); omega
    · show s.Sd ≤ s.S - x
      omega
  | jexit x =>
    obtain ⟨hpos, hx, hcap⟩ := hg
    have f := exit_facts s x s.J _ hi' (by omega) hcap (jv_le_nav bps s)
    refine ⟨Nat.sub_le_sub_right h1 _, f.2.1, hc0, h4, h5, fun _ => h6 (by omega), ?_⟩
    show s.pj - x + s.Jd ≤ s.J - x
    omega

/-- **The mark is a price, it never falls, and nobody's coming or going moves it**: after any action it is the old mark, or the vault's price before or
    after the action, and in that case that price was higher. (`0 < s.mt`: the tranche has had a senior.) -/
theorem mark_never_falls (bps : Nat) (s : St) (e : Ev) (hi : Inv s) (hg : guard bps s e) (hm : 0 < s.mt) :
    let t := step bps s e
    ((t.mc = s.mc ∧ t.mt = s.mt) ∨ (t.mc = s.cap ∧ t.mt = s.T) ∨ (t.mc = t.cap ∧ t.mt = t.T)) ∧ 0 < t.mt ∧ s.mc * t.mt ≤ t.mc * s.mt := by
  have hT := (step_inv bps s e hi hg).2.1
  have a := raise_mark { s with C := s.claim bps } hi.2.1 hm
  have two : ∀ u : St, 0 < u.T → u.mc = (s.sync bps).mc → u.mt = (s.sync bps).mt →
      ((u.raise.mc = s.mc ∧ u.raise.mt = s.mt) ∨ (u.raise.mc = s.cap ∧ u.raise.mt = s.T) ∨ (u.raise.mc = u.raise.cap ∧ u.raise.mt = u.raise.T)) ∧
      0 < u.raise.mt ∧ s.mc * u.raise.mt ≤ u.raise.mc * s.mt := fun u h0 e1 e2 => by
    have b := raise_mark u h0 (by rw [e2]; exact a.2.1)
    refine ⟨?_, b.2.1, ?_⟩
    · rcases b.1 with h | h
      · rw [h.1, h.2, e1, e2]
        rcases a.1 with g | g
        · exact Or.inl g
        · exact Or.inr (Or.inl g)
      · exact Or.inr (Or.inr h)
    · refine ratio_trans _ _ (s.sync bps).mc (s.sync bps).mt _ _ a.2.1 a.2.2 ?_
      rw [← e1, ← e2]; exact b.2.2
  cases e with
  | vault T' cap' => exact ⟨Or.inl ⟨rfl, rfl⟩, hm, Nat.le_refl _⟩
  | jask x => exact ⟨Or.inl ⟨rfl, rfl⟩, hm, Nat.le_refl _⟩
  | jback x => exact ⟨Or.inl ⟨rfl, rfl⟩, hm, Nat.le_refl _⟩
  | sync =>
    refine ⟨?_, a.2⟩
    rcases a.1 with g | g
    · exact Or.inl g
    · exact Or.inr (Or.inl g)
  | sdep k m => exact two _ hT rfl rfl
  | sfirst k d => exact two _ hT rfl rfl
  | jdep k m => exact two _ hT rfl rfl
  | jfirst k d => exact two _ hT rfl rfl
  | sexit x => exact two _ hT rfl rfl
  | jexit x => exact two _ hT rfl rfl

/-- Nobody's price fell from `a` to `b`: neither a senior share's nor a junior share's, and a class that has shares keeps some. -/
def Mono (bps : Nat) (a b : St) : Prop :=
  (0 < a.S → 0 < b.S ∧ a.sv bps * b.S ≤ b.sv bps * a.S) ∧ (0 < a.J → 0 < b.J ∧ a.jv bps * b.J ≤ b.jv bps * a.J)

theorem step_mono (bps : Nat) (s : St) (e : Ev) (hb : bps ≤ BPS) (hi : Inv s) (hg : guard bps s e) : Mono bps s (step bps s e) := by
  have hi' := hi
  have hsync := synced_after bps s e
  obtain ⟨h1, h2, h0, h4, h5, h6, h7⟩ := hi
  unfold Mono
  suffices h : (0 < s.S → 0 < (step bps s e).S) ∧ (0 < s.J → 0 < (step bps s e).J) ∧
      (0 < s.S → s.sv bps * (step bps s e).S ≤ (step bps s e).sv bps * s.S) ∧
      (0 < s.J → s.jv bps * (step bps s e).J ≤ (step bps s e).jv bps * s.J) from
    ⟨fun hs => ⟨h.1 hs, h.2.2.1 hs⟩, fun hj => ⟨h.2.1 hj, h.2.2.2 hj⟩⟩
  cases e with
  | jask x => exact ⟨id, id, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | jback x => exact ⟨id, id, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | sfirst k d =>
    have hq := hsync (by simp) (by simp) (by simp)
    obtain ⟨g1, _⟩ := hg
    have hn := nav_grows s.R k s.cap s.T
    change s.nav ≤ _ at hn
    have e2 : (step bps s (.sfirst k d)).jv bps = juniorVal (navNat (s.R + k) s.cap s.T)
        (s.claim bps + (navNat (s.R + k) s.cap s.T - s.nav)) := by unfold St.jv; rw [hq]; rfl
    refine ⟨fun h => absurd h (by omega), id, fun h => absurd h (by omega), fun _ => ?_⟩
    rw [e2]
    show s.jv bps * s.J ≤ _
    generalize navNat (s.R + k) s.cap s.T = n at *
    exact Nat.mul_le_mul_right _ (by unfold St.jv juniorVal; omega)
  | jfirst k d =>
    have hq := hsync (by simp) (by simp) (by simp)
    obtain ⟨g1, _⟩ := hg
    have hn := nav_grows s.R k s.cap s.T
    change s.nav ≤ _ at hn
    have e1 : (step bps s (.jfirst k d)).sv bps = seniorVal (navNat (s.R + k) s.cap s.T) (s.claim bps) := by
      unfold St.sv; rw [hq]; rfl
    refine ⟨id, fun h => absurd h (by omega), fun _ => ?_, fun h => absurd h (by omega)⟩
    rw [e1]
    show s.sv bps * s.S ≤ _
    generalize navNat (s.R + k) s.cap s.T = n at *
    exact Nat.mul_le_mul_right _ (by unfold St.sv seniorVal; omega)
  | vault T' cap' =>
    suffices h : s.sv bps * (step bps s (.vault T' cap')).S ≤ (step bps s (.vault T' cap')).sv bps * s.S ∧
        s.jv bps * (step bps s (.vault T' cap')).J ≤ (step bps s (.vault T' cap')).jv bps * s.J from
      ⟨id, id, fun _ => h.1, fun _ => h.2⟩
    obtain ⟨ha, hb', hc⟩ := hg
    have hn : s.nav ≤ (step bps s (.vault T' cap')).nav := by
      simp only [step, St.nav, navNat]
      apply div_mono_cross _ _ _ _ h2 hb'
      calc s.R * s.cap * T' = s.R * (s.cap * T') := Nat.mul_assoc _ _ _
        _ ≤ s.R * (cap' * s.T) := Nat.mul_le_mul_left _ hc
        _ = s.R * cap' * s.T := (Nat.mul_assoc _ _ _).symm
    have hs := bump_step s.nav (step bps s (.vault T' cap')).nav s.hw s.C bps s.S s.Sd hb hn
    have hcl : (step bps s (.vault T' cap')).claim bps =
        s.C + bumpNat (step bps s (.vault T' cap')).nav s.hw s.C bps s.S s.Sd := rfl
    have hcl0 : s.claim bps = s.C + bumpNat s.nav s.hw s.C bps s.S s.Sd := rfl
    constructor
    · refine Nat.mul_le_mul ?_ (Nat.le_refl _)
      unfold St.sv seniorVal; omega
    · refine Nat.mul_le_mul ?_ (Nat.le_refl _)
      unfold St.jv juniorVal; omega
  | sync =>
    suffices h : s.sv bps * (step bps s (.sync)).S ≤ (step bps s (.sync)).sv bps * s.S ∧
        s.jv bps * (step bps s (.sync)).J ≤ (step bps s (.sync)).jv bps * s.J from
      ⟨id, id, fun _ => h.1, fun _ => h.2⟩
    have hq := hsync (by simp) (by simp) (by simp)
    have e1 : (step bps s .sync).sv bps = s.sv bps := by unfold St.sv; rw [hq]; rfl
    have e2 : (step bps s .sync).jv bps = s.jv bps := by unfold St.jv; rw [hq]; rfl
    rw [e1, e2]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | sdep k m =>
    suffices h : s.sv bps * (step bps s (.sdep k m)).S ≤ (step bps s (.sdep k m)).sv bps * s.S ∧
        s.jv bps * (step bps s (.sdep k m)).J ≤ (step bps s (.sdep k m)).jv bps * s.J from
      ⟨fun h => Nat.lt_of_lt_of_le h (Nat.le_add_right _ _), id, fun _ => h.1, fun _ => h.2⟩
    have hq := hsync (by simp) (by simp) (by simp)
    obtain ⟨_, _, hw, hm⟩ := hg
    have hn := nav_grows s.R k s.cap s.T
    change s.nav ≤ _ at hn
    have e1 : (step bps s (.sdep k m)).sv bps = seniorVal (navNat (s.R + k) s.cap s.T)
        (s.claim bps + (navNat (s.R + k) s.cap s.T - s.nav)) := by unfold St.sv; rw [hq]; rfl
    have e2 : (step bps s (.sdep k m)).jv bps = juniorVal (navNat (s.R + k) s.cap s.T)
        (s.claim bps + (navNat (s.R + k) s.cap s.T - s.nav)) := by unfold St.jv; rw [hq]; rfl
    rw [e1, e2]
    show s.sv bps * (s.S + m) ≤ _ ∧ s.jv bps * s.J ≤ _
    generalize navNat (s.R + k) s.cap s.T = n at *
    have e3 : s.sv bps = s.claim bps := by unfold St.sv seniorVal; omega
    have e4 : seniorVal n (s.claim bps + (n - s.nav)) = s.claim bps + (n - s.nav) := by unfold seniorVal; omega
    rw [e3, e4]
    refine ⟨?_, Nat.mul_le_mul_right _ (by unfold St.jv juniorVal; omega)⟩
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm (s.claim bps) m]; omega
  | jdep k m =>
    suffices h : s.sv bps * (step bps s (.jdep k m)).S ≤ (step bps s (.jdep k m)).sv bps * s.S ∧
        s.jv bps * (step bps s (.jdep k m)).J ≤ (step bps s (.jdep k m)).jv bps * s.J from
      ⟨id, fun h => Nat.lt_of_lt_of_le h (Nat.le_add_right _ _), fun _ => h.1, fun _ => h.2⟩
    have hq := hsync (by simp) (by simp) (by simp)
    obtain ⟨_, _, hw, hm⟩ := hg
    have hn := nav_grows s.R k s.cap s.T
    change s.nav ≤ _ at hn
    have e1 : (step bps s (.jdep k m)).sv bps = seniorVal (navNat (s.R + k) s.cap s.T) (s.claim bps) := by
      unfold St.sv; rw [hq]; rfl
    have e2 : (step bps s (.jdep k m)).jv bps = juniorVal (navNat (s.R + k) s.cap s.T) (s.claim bps) := by
      unfold St.jv; rw [hq]; rfl
    rw [e1, e2]
    show s.sv bps * s.S ≤ _ ∧ s.jv bps * (s.J + m) ≤ _
    generalize navNat (s.R + k) s.cap s.T = n at *
    have e4 : juniorVal n (s.claim bps) = s.jv bps + (n - s.nav) := by unfold St.jv juniorVal; omega
    rw [e4]
    refine ⟨Nat.mul_le_mul_right _ (by unfold St.sv seniorVal; omega), ?_⟩
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm (s.jv bps) m]; omega
  | sexit x =>
    suffices h : s.sv bps * (step bps s (.sexit x)).S ≤ (step bps s (.sexit x)).sv bps * s.S ∧
        s.jv bps * (step bps s (.sexit x)).J ≤ (step bps s (.sexit x)).jv bps * s.J from
      ⟨fun h => (by have := h4 h; obtain ⟨_, hx, _⟩ := hg; show 0 < s.S - x; omega), id, fun _ => h.1, fun _ => h.2⟩
    have hq := hsync (by simp) (by simp) (by simp)
    obtain ⟨hpos, hx, hcap⟩ := hg
    have f := exit_facts s x s.S _ hi' (by omega) hcap (sv_le_nav bps s)
    have e1 : (step bps s (.sexit x)).sv bps =
        seniorVal (exitTo s (valNat x (s.sv bps) s.S)).nav (s.claim bps - valNat x (s.claim bps) s.S) := by unfold St.sv; rw [hq]; rfl
    have e2 : (step bps s (.sexit x)).jv bps =
        juniorVal (exitTo s (valNat x (s.sv bps) s.S)).nav (s.claim bps - valNat x (s.claim bps) s.S) := by unfold St.jv; rw [hq]; rfl
    rw [e1, e2]
    show s.sv bps * (s.S - x) ≤ _ * s.S ∧ s.jv bps * s.J ≤ _ * s.J
    obtain ⟨_, _, f3, f4⟩ := f
    generalize (exitTo s (valNat x (s.sv bps) s.S)).nav = n at *
    have ho := senior_leaves x s.S s.nav (s.claim bps) (s.nav - n) (by omega) (by show _ ≤ valNat x (s.sv bps) s.S; omega)
    have en : s.nav - (s.nav - n) = n := by omega
    rw [en] at ho
    exact ⟨ho.1, Nat.mul_le_mul_right _ ho.2⟩
  | jexit x =>
    suffices h : s.sv bps * (step bps s (.jexit x)).S ≤ (step bps s (.jexit x)).sv bps * s.S ∧
        s.jv bps * (step bps s (.jexit x)).J ≤ (step bps s (.jexit x)).jv bps * s.J from
      ⟨id, fun h => (by have := h6 h; obtain ⟨_, hx, _⟩ := hg; show 0 < s.J - x; omega), fun _ => h.1, fun _ => h.2⟩
    have hq := hsync (by simp) (by simp) (by simp)
    obtain ⟨hpos, hx, hcap⟩ := hg
    have f := exit_facts s x s.J _ hi' (by omega) hcap (jv_le_nav bps s)
    have e1 : (step bps s (.jexit x)).sv bps = seniorVal (exitTo s (valNat x (s.jv bps) s.J)).nav (s.claim bps) := by
      unfold St.sv; rw [hq]; rfl
    have e2 : (step bps s (.jexit x)).jv bps = juniorVal (exitTo s (valNat x (s.jv bps) s.J)).nav (s.claim bps) := by
      unfold St.jv; rw [hq]; rfl
    rw [e1, e2]
    show s.sv bps * s.S ≤ _ * s.S ∧ s.jv bps * (s.J - x) ≤ _ * s.J
    obtain ⟨_, _, f3, f4⟩ := f
    generalize (exitTo s (valNat x (s.jv bps) s.J)).nav = n at *
    have ho := junior_leaves x s.J s.nav (s.claim bps) (s.nav - n) (by omega) (by show _ ≤ valNat x (s.jv bps) s.J; omega)
    have en : s.nav - (s.nav - n) = n := by omega
    rw [en] at ho
    exact ⟨Nat.mul_le_mul_right _ (Nat.le_of_eq ho.1.symm), ho.2⟩

def run (bps : Nat) : St → List Ev → St
  | s, [] => s
  | s, e :: es => run bps (step bps s e) es

def guarded (bps : Nat) : St → List Ev → Prop
  | _, [] => True
  | s, e :: es => guard bps s e ∧ guarded bps (step bps s e) es

theorem run_inv (bps : Nat) : ∀ (es : List Ev) (s : St), Inv s → guarded bps s es → Inv (run bps s es)
  | [], _, hi, _ => hi
  | e :: es, s, hi, hg => run_inv bps es (step bps s e) (step_inv bps s e hi hg.1) hg.2

/-- Every state that can come after `a`: actions of anybody, and any trading result of the vault, losses included. -/
inductive Reach (bps : Nat) (a : St) : St → Prop where
  | start : Reach bps a a
  | act (s : St) (e : Ev) (h : Reach bps a s) (hg : guard bps s e) : Reach bps a (step bps s e)
  | market (s : St) (cap' : Nat) (h : Reach bps a s) : Reach bps a { s with cap := cap' }

theorem reach_inv (bps : Nat) (a s : St) (hi : Inv a) (h : Reach bps a s) : Inv s := by
  induction h with
  | start => exact hi
  | act s e _ hg ih => exact step_inv bps s e ih hg
  | market s cap' _ ih => exact ih

/-- **Nobody takes anything from anybody**: over any sequence of deposits, requests, cancels, exits, syncs and vault actions, by
    anybody, in any order, the value of a senior share and of a junior share never falls. Only a loss of the vault itself lowers them. -/
theorem run_mono (bps : Nat) (hb : bps ≤ BPS) : ∀ (es : List Ev) (s : St), Inv s → guarded bps s es → Mono bps s (run bps s es)
  | [], _, _, _ => ⟨fun h => ⟨h, Nat.le_refl _⟩, fun h => ⟨h, Nat.le_refl _⟩⟩
  | e :: es, s, hi, hg => by
    have h1 := step_mono bps s e hb hi hg.1
    have hi' := step_inv bps s e hi hg.1
    have h2 := run_mono bps hb es (step bps s e) hi' hg.2
    exact ⟨fun h => have a := h1.1 h; have b := h2.1 a.1; ⟨b.1, ratio_trans _ _ _ _ _ _ a.1 a.2 b.2⟩,
      fun h => have a := h1.2 h; have b := h2.2 a.1; ⟨b.1, ratio_trans _ _ _ _ _ _ a.1 a.2 b.2⟩⟩

/-- **A ticket keeps its value** while its owner waits: `x` shares are worth at least as much after anything others did. -/
theorem ticket_keeps_value (bps : Nat) (hb : bps ≤ BPS) (es : List Ev) (s : St) (x : Nat) (hi : Inv s) (hg : guarded bps s es) :
    valNat x (s.sv bps) s.S ≤ valNat x ((run bps s es).sv bps) (run bps s es).S ∧
    valNat x (s.jv bps) s.J ≤ valNat x ((run bps s es).jv bps) (run bps s es).J := by
  obtain ⟨m1, m2⟩ := run_mono bps hb es s hi hg
  have k : ∀ u U v V : Nat, u * V ≤ v * U → x * u * V ≤ x * v * U := fun u U v V h => by
    rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h
  unfold valNat
  constructor
  · rcases Nat.eq_zero_or_pos s.S with h | h
    · rw [h, Nat.div_zero]; exact Nat.zero_le _
    · exact div_mono_cross _ _ _ _ h (m1 h).1 (k _ _ _ _ (m1 h).2)
  · rcases Nat.eq_zero_or_pos s.J with h | h
    · rw [h, Nat.div_zero]; exact Nat.zero_le _
    · exact div_mono_cross _ _ _ _ h (m2 h).1 (k _ _ _ _ (m2 h).2)

/-! ### When -/

/-- **The vault's lockup is over** in the rest of every cycle: deposits are taken only in the first `W` slots of each `every`, and a
    deposit locks the receipt for `L` slots. So the lock that somebody's deposits can cause lasts at most `W + L` slots of a cycle; the program
    asks for `2 * (W + L) ≤ every`, so exits are open at least half of the time. -/
theorem lock_over (d slot every W L : Nat) (hd : d ≤ slot) (h1 : d % every < W) (h2 : W + L ≤ slot % every) : d + L < slot := by
  have hq : every * (d / every) ≤ every * (slot / every) := Nat.mul_le_mul_left _ (Nat.div_le_div_right hd)
  have e1 := Nat.div_add_mod d every
  have e2 := Nat.div_add_mod slot every
  omega

/-- From any slot on, such a slot is at most `W + L` slots away. -/
theorem open_soon (slot every W L : Nat) (he : 2 * (W + L) ≤ every) (hp : 0 < every) :
    ∃ t, slot ≤ t ∧ t ≤ slot + (W + L) ∧ W + L ≤ t % every := by
  have hlt := Nat.mod_lt slot hp
  by_cases h : W + L ≤ slot % every
  · exact ⟨slot, Nat.le_refl _, by omega, h⟩
  · refine ⟨slot + (W + L - slot % every), by omega, by omega, ?_⟩
    have e : slot + (W + L - slot % every) = (W + L) + every * (slot / every) := by
      have := Nat.div_add_mod slot every; omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    exact Nat.le_refl _

/-! ### The seniors' cover -/

def ceilBps (x bps : Nat) : Nat := (x * bps + BPS - 1) / BPS

/-- The cover rule of a junior exit: the juniors who stay cover the seniors, or the leaver's notice is over. -/
def mayLeave (vj C minBps slot asked notice : Nat) : Prop := ceilBps C minBps ≤ vj ∨ asked + notice ≤ slot

/-- **A junior waits at most the notice**, whatever others deposit. -/
theorem notice_over (vj C minBps slot asked notice : Nat) (h : asked + notice ≤ slot) : mayLeave vj C minBps slot asked notice := Or.inr h

/-- The part of the juniors' value `vj` that belongs to juniors who have not asked to leave. Only this counts when a senior comes in. -/
def firmNat (vj J pj : Nat) : Nat := (J - pj) * vj / J

/-- After every junior who has asked is gone, at most at the value of their shares, the rest still has at least the firm part. -/
theorem firm_stays (vj J pj d : Nat) (hJ : 0 < J) (hp : pj ≤ J) (hd : d ≤ valNat pj vj J) : firmNat vj J pj ≤ vj - d := by
  unfold firmNat
  have h1 : (J - pj) * vj / J * J ≤ (J - pj) * vj := Nat.div_mul_le_self _ _
  have h2 : d * J ≤ pj * vj := Nat.le_trans (Nat.mul_le_mul_right J hd) (Nat.div_mul_le_self _ _)
  have h3 : (J - pj) * vj + pj * vj = J * vj := by rw [← Nat.add_mul]; congr 1; omega
  have h4 : ((J - pj) * vj / J + d) * J ≤ vj * J := by
    rw [Nat.add_mul, Nat.mul_comm vj J]; omega
  have := Nat.le_of_mul_le_mul_right h4 hJ
  omega

/-- A stranger who comes in as a junior and asks to leave at once does not lower the firm cover: they can only withhold their own. -/
theorem stranger_keeps_firm (vj J pj a m : Nat) (hJ : 0 < J) (hm : m * vj ≤ a * J) :
    firmNat vj J pj ≤ firmNat (vj + a) (J + m) (pj + m) := by
  unfold firmNat
  have e : J + m - (pj + m) = J - pj := by omega
  rw [e]
  apply div_mono_cross _ _ _ _ hJ (by omega)
  have : vj * (J + m) ≤ (vj + a) * J := by rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm vj m]; omega
  calc (J - pj) * vj * (J + m) = (J - pj) * (vj * (J + m)) := Nat.mul_assoc _ _ _
    _ ≤ (J - pj) * ((vj + a) * J) := Nat.mul_le_mul_left _ this
    _ = (J - pj) * (vj + a) * J := (Nat.mul_assoc _ _ _).symm

/-- **Seniors can go first**: a senior who asks within half the notice after a junior did is past their own wait and the vault's lock
    before the junior may leave without the cover (`2 * (wait + every) ≤ notice`, checked when the tranche is made). -/
theorem seniors_first (askedJ askedS wait every WL notice : Nat) (h : 2 * (wait + every) ≤ notice) (hw : WL ≤ every)
    (hs : askedS ≤ askedJ + notice / 2) : askedS + wait + WL ≤ askedJ + notice := by
  omega

end Companions.EarnDirectModel
