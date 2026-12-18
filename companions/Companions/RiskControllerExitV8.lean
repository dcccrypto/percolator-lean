/-! # RiskController v8: solo exit over the runtime trade kernels of percolator-lean a653dcf

Nat transcription of `Percolator/Core/Kernels.lean` at a653dcf (Toly round-15 mainnet bytes, includes the #192 fix 6ad27d5):
`legCloseCap` (K:246), `sideCapAndRedU64` (K:889), `proportionalRawRedU64` (K:514), `bilateralReduceCore` (K:901),
`tradeCore` modes 1/2/3 (K:1018-1110), `tradeNettedCore` mode 4 (K:1152), and `closeSingleLegSide` on ACTIVE (K:489, F1).
`RiskControllerExitV8Refine.lean` ties `lcc` to the runtime `legCloseCap` (SolanaM) through lean-svm `mulDiv64_lift`.
No imports: the file is checked by the bare kernel. -/

namespace ExitV8

/-- `legCloseCap` (percolator-lean a653dcf `Percolator/Core/Kernels.lean:246`). -/
def lcc (rawB oi raw : Nat) : Nat :=
  if raw = 0 then 0 else if raw ≤ oi then rawB else rawB * oi / raw

/-- The cap inside `sideCapAndRedU64` (K:893-896). -/
def scap (oi R rLeg : Nat) : Nat :=
  if oi = R then min rLeg oi else min (rLeg * oi / R) oi

/-- `proportionalRawRedU64` (K:514); `mulDiv64Ceil a b d` is `(a*b + d - 1) / d` for `d > 0`. -/
def prr (qty rawLeg rawSide oiSide : Nat) : Nat :=
  if oiSide = 0 ∨ rawSide = 0 then rawLeg
  else if oiSide = rawSide then min qty rawLeg
  else
    let c := (qty * rawSide + oiSide - 1) / oiSide
    min (if c = 0 then 1 else c) rawLeg

/-- `sideCapAndRedU64` (K:889-897): `none` = the runtime refuses (`invalidParams`). -/
def scr (oi R rLeg qty : Nat) : Option Nat :=
  if qty ≤ oi ∧ 0 < rLeg ∧ 0 < R then
    if qty ≤ scap oi R rLeg then
      let red := if qty = scap oi R rLeg then rLeg else prr qty rLeg R oi
      if 0 < red ∧ red ≤ rLeg ∧ red ≤ R then some red else none
    else none
  else none

theorem ite_t {c : Prop} [Decidable c] {α : Type} (a b : α) (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ite_f {c : Prop} [Decidable c] {α : Type} (a b : α) (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

theorem div_sand (a d : Nat) (hd : 0 < d) : d * (a / d) ≤ a ∧ a < d * (a / d) + d := by
  have h1 := Nat.div_add_mod a d
  have h2 := Nat.mod_lt a hd
  omega

/-- `k * R ≤ a * O`, `O * d ≤ b * R`, `0 < R` give `k * d ≤ a * b`. -/
theorem mul3 (a b d k O R : Nat) (hR : 0 < R) (h1 : k * R ≤ a * O) (h2 : O * d ≤ b * R) :
    k * d ≤ a * b := by
  have e1 : k * d * R ≤ a * b * R := by
    calc k * d * R = (k * R) * d := by rw [Nat.mul_assoc, Nat.mul_comm d R, ← Nat.mul_assoc]
      _ ≤ (a * O) * d := Nat.mul_le_mul_right d h1
      _ = a * (O * d) := by rw [Nat.mul_assoc]
      _ ≤ a * (b * R) := Nat.mul_le_mul_left a h2
      _ = a * b * R := by rw [Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right e1 hR

/-- Cap facts under the Core invariants `O ≤ R`, `h ≤ R`. -/
theorem lcc_le (h O R : Nat) (hOR : O ≤ R) (hhR : h ≤ R) : lcc h O R ≤ O ∧ lcc h O R ≤ h := by
  unfold lcc
  by_cases hR0 : R = 0
  · simp [hR0]
  · simp only [hR0, ite_false]
    by_cases hle : R ≤ O
    · simp only [hle, ite_true]; omega
    · simp only [hle, ite_false]
      have hR : 0 < R := by omega
      have ⟨s1, _⟩ := div_sand (h * O) R hR
      have m1 : h * O ≤ R * O := Nat.mul_le_mul_right O hhR
      have m2 : h * O ≤ h * R := Nat.mul_le_mul_left h hOR
      refine ⟨?_, ?_⟩
      · apply Nat.le_of_mul_le_mul_left _ hR
        omega
      · apply Nat.le_of_mul_le_mul_left _ hR
        rw [Nat.mul_comm R h]; omega

theorem scap_eq (h O R : Nat) (hOR : O ≤ R) (hhR : h ≤ R) : scap O R h = lcc h O R := by
  have ⟨c1, _⟩ := lcc_le h O R hOR hhR
  unfold scap
  unfold lcc at c1 ⊢
  by_cases hOR' : O = R
  · subst hOR'
    by_cases h0 : O = 0
    · subst h0; simp
    · simp [h0]; omega
  · have hR0 : R ≠ 0 := by omega
    have hn : ¬ R ≤ O := by omega
    simp only [hOR', hR0, hn, ite_false] at c1 ⊢
    omega

/-- Full close of a leg at its cap: `sideCapAndRedU64` returns the whole leg, and the side's `oi' ≤ raw'`. -/
theorem full_close (h O R : Nat) (hOR : O ≤ R) (hhR : h ≤ R) (hq : 0 < lcc h O R) :
    scr O R h (lcc h O R) = some h ∧ O - lcc h O R ≤ R - h := by
  have ⟨c1, c2⟩ := lcc_le h O R hOR hhR
  have hs := scap_eq h O R hOR hhR
  have hh : 0 < h := by omega
  have hR : 0 < R := by omega
  refine ⟨?_, ?_⟩
  · unfold scr
    rw [hs]
    simp only [c1, hh, hR, Nat.le_refl, and_self, ite_true, hhR]
  · -- h - q ≤ R - O
    unfold lcc at hq c2 ⊢
    have hR0 : R ≠ 0 := by omega
    simp only [hR0, ite_false] at hq c2 ⊢
    by_cases hle : R ≤ O
    · simp only [hle, ite_true]; omega
    · simp only [hle, ite_false] at hq c2 ⊢
      have ⟨_, s2⟩ := div_sand (h * O) R hR
      -- (h - q - 1) * R < h * (R - O) ≤ R * (R - O)
      generalize hq' : h * O / R = q at *
      have e1 : h * (R - O) = h * R - h * O := Nat.mul_sub h R O
      have e2 : h * (R - O) ≤ R * (R - O) := Nat.mul_le_mul_right _ hhR
      have e3 : R * (R - O) = R * R - R * O := Nat.mul_sub R R O
      have e4 : h * O ≤ h * R := Nat.mul_le_mul_left h (by omega)
      by_cases hk : h ≤ q
      · omega
      · have e5 : (h - q) * R = h * R - q * R := Nat.sub_mul h q R
        have e6 : (h - q) * R < (R - O + 1) * R := by
          rw [Nat.mul_comm R q] at s2
          have : (R - O + 1) * R = R * (R - O) + R := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
          have e7 : q * R ≤ h * R := Nat.mul_le_mul_right R (by omega)
          omega
        have := Nat.lt_of_mul_lt_mul_right e6
        omega

/-- `q = lcc x O R` is the floor of `x * O / R` under `O ≤ R`: `q * R ≤ x * O < q * R + R`. -/
theorem lcc_sand (x O R : Nat) (hOR : O ≤ R) (hR : 0 < R) :
    lcc x O R * R ≤ x * O ∧ x * O < lcc x O R * R + R := by
  unfold lcc
  have hR0 : R ≠ 0 := by omega
  simp only [hR0, ite_false]
  by_cases hle : R ≤ O
  · simp only [hle, ↓reduceIte]
    have hOR2 : O = R := by omega
    rw [hOR2]; constructor <;> omega
  · simp only [hle, ite_false]
    have ⟨s1, s2⟩ := div_sand (x * O) R hR
    rw [Nat.mul_comm (x * O / R) R]; omega

theorem lcc_ge (x O R k : Nat) (hOR : O ≤ R) (hR : 0 < R) (hk : k * R ≤ x * O) : k ≤ lcc x O R := by
  have ⟨_, s2⟩ := lcc_sand x O R hOR hR
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_right (a := R)
  rw [Nat.succ_mul]; omega

theorem lcc_le_of (x O R k : Nat) (hOR : O ≤ R) (hR : 0 < R) (hk : x * O < (k + 1) * R) : lcc x O R ≤ k := by
  have ⟨s1, _⟩ := lcc_sand x O R hOR hR
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_right (a := R)
  rw [Nat.succ_mul]; rw [Nat.add_mul, Nat.one_mul] at hk; omega

/-- A partial reduce/hand-off of `qty ≤ q - 2` takes `red` raw with the ceiling sandwich
    `qty * R ≤ red * O < qty * R + O` and leaves `0 < h - red`. -/
theorem partial_red (h O R qty : Nat) (hOR : O ≤ R) (hhR : h ≤ R) (hq0 : 0 < qty)
    (hq : qty + 2 ≤ lcc h O R) :
    ∃ red, scr O R h qty = some red ∧ red < h ∧ qty * R ≤ red * O ∧ red * O < qty * R + O := by
  have ⟨c1, c2⟩ := lcc_le h O R hOR hhR
  have hs := scap_eq h O R hOR hhR
  have hR : 0 < R := by omega
  have hO : 0 < O := by omega
  have ⟨q1, q2⟩ := lcc_sand h O R hOR hR
  generalize hqq : lcc h O R = q at *
  have e1 : (qty + 2) * R ≤ q * R := Nat.mul_le_mul_right R hq
  rw [Nat.add_mul] at e1
  -- the ceiling red
  have hred : ∃ red, prr qty h R O = red ∧ red < h ∧ qty * R ≤ red * O ∧ red * O < qty * R + O := by
    unfold prr
    have hO0 : O ≠ 0 := by omega
    have hR0 : R ≠ 0 := by omega
    simp only [hO0, hR0, or_self, ite_false]
    by_cases hE : O = R
    · subst hE
      simp only [ite_true]
      refine ⟨qty, by omega, by omega, Nat.le_refl _, by omega⟩
    · simp only [hE, ite_false]
      have ⟨d1, d2⟩ := div_sand (qty * R + O - 1) O hO
      generalize hc : (qty * R + O - 1) / O = c at *
      have hqR : 0 < qty * R := Nat.mul_pos hq0 hR
      have hc0 : c ≠ 0 := by
        intro h0; subst h0; omega
      simp only [hc0, ite_false]
      rw [Nat.mul_comm O c] at d1 d2
      have hch : c < h := by
        apply Nat.lt_of_not_le; intro hle
        have : h * O ≤ c * O := Nat.mul_le_mul_right O hle
        omega
      refine ⟨c, by omega, hch, by omega, by omega⟩
  obtain ⟨red, hpr, r1, r2, r3⟩ := hred
  refine ⟨red, ?_, r1, r2, r3⟩
  have hr0 : 0 < red := by
    apply Nat.pos_of_ne_zero; intro h0
    rw [h0, Nat.zero_mul] at r2
    have := Nat.mul_pos hq0 hR; omega
  unfold scr
  rw [hs, hpr]
  have hne : qty ≠ q := by omega
  simp only [show qty ≤ O by omega, show 0 < h by omega, hR, and_self, ite_true,
    show qty ≤ q by omega, hne, ite_false, hr0,
    show red ≤ h by omega, show red ≤ R by omega]

/-- Lemma A (mode 1): after reducing `qty ≤ q - 2`, the side keeps `oi' ≤ raw'` and the leg's new cap is `≥ q - qty - 1`. -/
theorem lemmaA (h O R qty red : Nat) (hOR : O ≤ R) (hhR : h ≤ R) (hq : qty + 2 ≤ lcc h O R)
    (r1 : red < h) (r2 : qty * R ≤ red * O) (r3 : red * O < qty * R + O) :
    O - qty ≤ R - red ∧ lcc h O R - qty - 1 ≤ lcc (h - red) (O - qty) (R - red) := by
  have ⟨c1, _⟩ := lcc_le h O R hOR hhR
  have hR : 0 < R := by omega
  have ⟨q1, q2⟩ := lcc_sand h O R hOR hR
  generalize hqq : lcc h O R = q at *
  -- O - qty ≤ R - red: red ≤ qty + (R - O)
  obtain ⟨k, rfl⟩ : ∃ k, R = O + k := ⟨R - O, by omega⟩
  have hko : k * qty ≤ k * O := Nat.mul_le_mul_left k (by omega)
  have hA : O - qty ≤ O + k - red := by
    apply Nat.le_of_not_lt; intro hlt
    have : (qty + k + 1) * O ≤ red * O := Nat.mul_le_mul_right O (by omega)
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at this
    rw [Nat.mul_add] at r3
    rw [Nat.mul_comm k qty] at hko
    omega
  refine ⟨hA, ?_⟩
  apply lcc_ge _ _ _ _ hA (by omega)
  apply mul3 (h - red) (O - qty) (O + k - red) (q - qty - 1) O (O + k) hR
  · -- (q - qty - 1) * R ≤ (h - red) * O
    rw [Nat.sub_mul, Nat.sub_mul, Nat.sub_mul, Nat.one_mul]
    have : red * O ≤ h * O := Nat.mul_le_mul_right O (by omega)
    have : qty * (O + k) ≤ q * (O + k) := Nat.mul_le_mul_right _ (by omega)
    omega
  · -- O * (R - red) ≤ (O - qty) * R
    rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm O red, Nat.mul_comm O (O + k)]
    have : qty * (O + k) ≤ O * (O + k) := Nat.mul_le_mul_right _ (by omega)
    have : red * O ≤ (O + k) * O := Nat.mul_le_mul_right O (by omega)
    rw [Nat.mul_comm (O + k) O] at this
    omega

/-- Lemma B (hand-off: `oi`, `raw` unchanged): the seller's new cap is in `[q - j - 1, q - j]`. -/
theorem lemmaB (h O R j red : Nat) (hOR : O ≤ R) (hhR : h ≤ R) (hq : j + 2 ≤ lcc h O R)
    (r1 : red < h) (r2 : j * R ≤ red * O) (r3 : red * O < j * R + O) :
    lcc h O R - j - 1 ≤ lcc (h - red) O R ∧ lcc (h - red) O R ≤ lcc h O R - j := by
  have ⟨c1, _⟩ := lcc_le h O R hOR hhR
  have hR : 0 < R := by omega
  have ⟨q1, q2⟩ := lcc_sand h O R hOR hR
  generalize hqq : lcc h O R = q at *
  have hjq : j * R ≤ q * R := Nat.mul_le_mul_right R (by omega)
  have hrh : red * O ≤ h * O := Nat.mul_le_mul_right O (by omega)
  have hOR' : O ≤ R := hOR
  have hOR2 : O * 1 ≤ R * 1 := by omega
  refine ⟨?_, ?_⟩
  · apply lcc_ge _ _ _ _ hOR hR
    rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul, Nat.sub_mul]
    omega
  · apply lcc_le_of _ _ _ _ hOR hR
    rw [Nat.sub_mul, Nat.add_mul, Nat.one_mul, Nat.sub_mul]
    omega

/-- F1 keeps `oi ≤ raw`: a cap-0 leg `l` (`l * O < R`) satisfies `O + l ≤ R`. -/
theorem dust_clear_inv (l O R : Nat) (hOR : O ≤ R) (hlR : l ≤ R) (hl : 0 < l) (h0 : lcc l O R = 0) :
    O ≤ R - l := by
  have hR : 0 < R := by omega
  have ⟨_, s2⟩ := lcc_sand l O R hOR hR
  rw [h0, Nat.zero_mul, Nat.zero_add] at s2
  by_cases hO : O = 0
  · omega
  · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    obtain ⟨O', rfl⟩ : ∃ O', O = O' + 1 := ⟨O - 1, by omega⟩
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at s2
    omega

/-! ## Exit state and the runtime steps -/

/-- `legCloseCapU64` (K:1131) on a present leg of the target side. -/
def ccap (oi R rLeg : Nat) : Nat :=
  if rLeg = 0 ∨ oi = 0 ∨ R = 0 then 0 else scap oi R rLeg

theorem ccap_eq (h O R : Nat) (hOR : O ≤ R) (hhR : h ≤ R) : ccap O R h = lcc h O R := by
  unfold ccap
  rw [scap_eq h O R hOR hhR]
  have ⟨a, b⟩ := lcc_le h O R hOR hhR
  split
  · omega
  · rfl

/-- One market, side `x` holding the exiting holder `H`, side `o` the other side. Legs are rawBasis (`0` = flat). -/
structure St where
  O : Nat      -- `oi` side x
  R : Nat      -- `rawBasis` side x
  O2 : Nat     -- `oi` side o
  R2 : Nat     -- `rawBasis` side o
  h : Nat      -- H's leg (side x)
  l : Nat      -- the RC LP's leg
  lOpp : Bool  -- the LP leg is on side o (else side x)
  rx : Nat     -- the side-x receiver's leg
deriving Repr, DecidableEq

/-- Core invariants used (Core proves them: `TypedOiLeRawClose`, leg ≤ side raw). -/
structure Inv (s : St) : Prop where
  oR : s.O ≤ s.R
  oR2 : s.O2 ≤ s.R2
  hR : s.h ≤ s.R
  lR : s.lOpp = true → s.l ≤ s.R2

/-- `tradeCore` mode 1 (K:1018-1049) + `bilateralReduceCore` (K:901-938), H on side x against the LP on side o, at mark
    (`execPrice == markPrice`: no IM check). Settle refusals (107) are outside the model (capital, `ASSUMED`). -/
def m1 (s : St) (qty : Nat) : Option St :=
  if 0 < qty ∧ 0 < s.h ∧ 0 < s.l ∧ s.lOpp = true then
    match scr s.O s.R s.h qty, scr s.O2 s.R2 s.l qty with
    | some rH, some rL =>
      if qty ≤ s.O ∧ qty ≤ s.O2 ∧ 0 < rH ∧ 0 < rL ∧ rH ≤ s.R ∧ rL ≤ s.R2 ∧ rH ≤ s.h ∧ rL ≤ s.l ∧
         s.O - qty ≤ s.R - rH ∧ s.O2 - qty ≤ s.R2 - rL ∧
         (0 < s.h - rH → 0 < lcc (s.h - rH) (s.O - qty) (s.R - rH)) ∧
         (0 < s.l - rL → 0 < lcc (s.l - rL) (s.O2 - qty) (s.R2 - rL)) then
        some { s with O := s.O - qty, R := s.R - rH, O2 := s.O2 - qty, R2 := s.R2 - rL,
                      h := s.h - rH, l := s.l - rL }
      else none
    | _, _ => none
  else none

/-- `tradeCore` mode 2/3 hand-off (K:1050-1110): `oi`, `raw`, `adl` unchanged; returns the raw moved.
    The buyer's fee (108) and IM (107) are outside the model (capital gates, `ASSUMED`). -/
def handOff (O R sell qty : Nat) : Option Nat :=
  if 0 < qty ∧ 0 < O ∧ qty ≤ O ∧ 0 < sell then
    match scr O R sell qty with
    | some red => if 0 < sell - red → 0 < lcc (sell - red) O R then some red else none
    | none => none
  else none

/-- Hand-off H → LP; the buyer must be flat or on side x (121). -/
def handLp (s : St) (qty : Nat) : Option St :=
  if s.l = 0 ∨ s.lOpp = false then
    (handOff s.O s.R s.h qty).map fun red => { s with h := s.h - red, l := s.l + red, lOpp := false }
  else none

/-- Hand-off H → the side-x receiver (flat or side x by the receiver gate). -/
def handRx (s : St) (qty : Nat) : Option St :=
  (handOff s.O s.R s.h qty).map fun red => { s with h := s.h - red, rx := s.rx + red }

/-- `closeSingleLegSide` on `STATUS_ACTIVE` after the #192 fix (6ad27d5, K:496-503): `oi == 0 || legCloseCap == 0`,
    `oi` kept, `raw -= rawB` (`checkedSub64`). -/
def clearSide (oi r rawB : Nat) : Option Nat :=
  if 0 < rawB ∧ (oi = 0 ∨ lcc rawB oi r = 0) ∧ rawB ≤ r then some (r - rawB) else none

def clearH (s : St) : Option St := (clearSide s.O s.R s.h).map fun r' => { s with R := r', h := 0 }

def clearLp (s : St) : Option St :=
  if s.lOpp = true then (clearSide s.O2 s.R2 s.l).map fun r' => { s with R2 := r', l := 0, lOpp := false } else none

/-- `tradeNettedCore` mode 4 (K:1152-1192), seller H (side x), buyer the LP. Branches the route never reaches
    (reverse hand-off, mode-0 open of a remainder) are `none`. -/
def net (s : St) (qty : Nat) : Option St :=
  if 0 < qty then
    let closeB := if s.lOpp = true then ccap s.O2 s.R2 s.l else 0
    let closeS := ccap s.O s.R s.h
    let cb := min qty (min closeB closeS)
    match (if 0 < cb then m1 s cb else some s) with
    | none => none
    | some s1 =>
      if qty - cb = 0 then some s1
      else
        let remS := ccap s1.O s1.R s1.h
        if 0 < remS then
          match handLp s1 (min (qty - cb) remS) with
          | none => none
          | some s2 => if qty - cb - min (qty - cb) remS = 0 then some s2 else none
        else none
  else none

inductive Step where
  | clearH | clearLp | m1 (q : Nat) | net (q : Nat) | handLp (q : Nat) | handRx (q : Nat)
deriving Repr, DecidableEq

def step (s : St) : Step → Option St
  | .clearH => clearH s
  | .clearLp => clearLp s
  | .m1 q => m1 s q
  | .net q => net s q
  | .handLp q => handLp s q
  | .handRx q => handRx s q

def run (s : St) : List Step → Option St
  | [] => some s
  | x :: xs => match step s x with
    | some s' => run s' xs
    | none => none

/-- The RC v8 exit route (DESIGN.md §4): H's cap `q`, the LP's opposite cap `c`; receivers only on `|q - c| = 1`. -/
def route (s : St) : List Step :=
  let q := lcc s.h s.O s.R
  if q = 0 then [.clearH]
  else if s.l = 0 ∨ s.lOpp = false then [.handLp q]
  else
    let c := lcc s.l s.O2 s.R2
    if c = 0 then [.clearLp, .handLp q]
    else if c = q ∨ q + 2 ≤ c then [.m1 q]
    else if c + 2 ≤ q then
      match m1 s c with
      | some s1 => [.net (c + lcc s1.h s1.O s1.R)]
      | none => [.net c]
    else if 4 ≤ c then
      match handRx s (q + 2 - c) with
      | some s1 => [.handRx (q + 2 - c), .m1 (lcc s1.h s1.O s1.R)]
      | none => [.handRx (q + 2 - c)]
    else [.handRx q]

/-! ## Step lemmas -/

theorem side_red (h O R qty : Nat) (hOR : O ≤ R) (hhR : h ≤ R) (hq0 : 0 < qty)
    (hc : qty = lcc h O R ∨ qty + 2 ≤ lcc h O R) :
    ∃ red, scr O R h qty = some red ∧ 0 < red ∧ red ≤ h ∧ red ≤ R ∧ qty ≤ O ∧ O - qty ≤ R - red ∧
      (0 < h - red → 0 < lcc (h - red) (O - qty) (R - red)) ∧
      (qty = lcc h O R → red = h) ∧
      (qty + 2 ≤ lcc h O R → lcc h O R - qty - 1 ≤ lcc (h - red) (O - qty) (R - red)) := by
  have ⟨c1, c2⟩ := lcc_le h O R hOR hhR
  rcases hc with hc | hc
  · subst hc
    have ⟨f1, f2⟩ := full_close h O R hOR hhR hq0
    refine ⟨h, f1, by omega, Nat.le_refl _, hhR, c1, f2, by omega, fun _ => rfl, by omega⟩
  · obtain ⟨red, p1, r1, r2, r3⟩ := partial_red h O R qty hOR hhR hq0 hc
    have ⟨a1, a2⟩ := lemmaA h O R qty red hOR hhR hc r1 r2 r3
    have hr0 : 0 < red := by
      apply Nat.pos_of_ne_zero; intro h0
      rw [h0, Nat.zero_mul] at r2
      have := Nat.mul_pos hq0 (show 0 < R by omega); omega
    refine ⟨red, p1, hr0, by omega, by omega, by omega, a1, fun _ => by omega, by omega, fun _ => a2⟩

theorem m1_ok (s : St) (qty : Nat) (hi : Inv s) (hopp : s.lOpp = true) (hq0 : 0 < qty)
    (hH : qty = lcc s.h s.O s.R ∨ qty + 2 ≤ lcc s.h s.O s.R)
    (hL : qty = lcc s.l s.O2 s.R2 ∨ qty + 2 ≤ lcc s.l s.O2 s.R2) :
    ∃ s', m1 s qty = some s' ∧ Inv s' ∧ s'.lOpp = true ∧ s'.O2 = s.O2 - qty ∧
      (qty = lcc s.h s.O s.R → s'.h = 0) ∧ (qty = lcc s.l s.O2 s.R2 → s'.l = 0) ∧
      (qty + 2 ≤ lcc s.h s.O s.R → lcc s.h s.O s.R - qty - 1 ≤ lcc s'.h s'.O s'.R) ∧
      (qty + 2 ≤ lcc s.l s.O2 s.R2 → lcc s.l s.O2 s.R2 - qty - 1 ≤ lcc s'.l s'.O2 s'.R2) := by
  have hlR := hi.lR hopp
  have ⟨ch, dh⟩ := lcc_le s.h s.O s.R hi.oR hi.hR
  have ⟨cl, dl⟩ := lcc_le s.l s.O2 s.R2 hi.oR2 hlR
  obtain ⟨rH, eH, h1, h2, h3, h4, h5, h6, h7, h8⟩ := side_red s.h s.O s.R qty hi.oR hi.hR hq0 hH
  obtain ⟨rL, eL, l1, l2, l3, l4, l5, l6, l7, l8⟩ := side_red s.l s.O2 s.R2 qty hi.oR2 hlR hq0 hL
  have hh0 : 0 < s.h := by omega
  have hl0 : 0 < s.l := by omega
  refine ⟨{ s with O := s.O - qty, R := s.R - rH, O2 := s.O2 - qty, R2 := s.R2 - rL,
                   h := s.h - rH, l := s.l - rL }, ?_, ?_, hopp, rfl, ?_, ?_, h8, l8⟩
  · unfold m1
    rw [ite_t _ _ ⟨hq0, hh0, hl0, hopp⟩, eH, eL]
    simp only
    rw [ite_t _ _ ⟨h4, l4, h1, l1, h3, l3, h2, l2, h5, l5, h6, l6⟩]
  · have := hi.hR
    exact ⟨h5, l5, by simp; omega, fun _ => by simp; omega⟩
  · intro e; simp [h7 e]
  · intro e; simp [l7 e]

theorem hand_ok (h O R qty : Nat) (hOR : O ≤ R) (hhR : h ≤ R) (hq0 : 0 < qty)
    (hc : qty = lcc h O R ∨ qty + 2 ≤ lcc h O R) :
    ∃ red, handOff O R h qty = some red ∧ red ≤ h ∧ (qty = lcc h O R → red = h) ∧
      (qty + 2 ≤ lcc h O R → lcc h O R - qty - 1 ≤ lcc (h - red) O R ∧ lcc (h - red) O R ≤ lcc h O R - qty) := by
  have ⟨c1, c2⟩ := lcc_le h O R hOR hhR
  have hpre : 0 < qty ∧ 0 < O ∧ qty ≤ O ∧ 0 < h := by omega
  rcases hc with hc | hc
  · subst hc
    have ⟨f1, _⟩ := full_close h O R hOR hhR hq0
    refine ⟨h, ?_, Nat.le_refl _, fun _ => rfl, by omega⟩
    unfold handOff; rw [ite_t _ _ hpre, f1]; simp
  · obtain ⟨red, p1, r1, r2, r3⟩ := partial_red h O R qty hOR hhR hq0 hc
    have ⟨b1, b2⟩ := lemmaB h O R qty red hOR hhR hc r1 r2 r3
    refine ⟨red, ?_, by omega, fun e => by omega, fun _ => ⟨b1, b2⟩⟩
    unfold handOff; rw [ite_t _ _ hpre, p1]
    simp only
    rw [ite_t _ _ (fun _ => by omega)]

theorem handLp_full (s : St) (hi : Inv s) (hfree : s.l = 0 ∨ s.lOpp = false) (hq : 0 < lcc s.h s.O s.R) :
    ∃ s', handLp s (lcc s.h s.O s.R) = some s' ∧ s'.h = 0 := by
  obtain ⟨red, e, _, f, _⟩ := hand_ok s.h s.O s.R _ hi.oR hi.hR hq (Or.inl rfl)
  refine ⟨{ s with h := s.h - red, l := s.l + red, lOpp := false }, ?_, by simp [f rfl]⟩
  unfold handLp; rw [ite_t _ _ hfree, e]; rfl
  
theorem handRx_full (s : St) (hi : Inv s) (hq : 0 < lcc s.h s.O s.R) :
    ∃ s', handRx s (lcc s.h s.O s.R) = some s' ∧ s'.h = 0 := by
  obtain ⟨red, e, _, f, _⟩ := hand_ok s.h s.O s.R _ hi.oR hi.hR hq (Or.inl rfl)
  refine ⟨{ s with h := s.h - red, rx := s.rx + red }, ?_, by simp [f rfl]⟩
  unfold handRx; rw [e]; rfl

/-! ## Solo exit -/

theorem run_one (s s' : St) (x : Step) (h : step s x = some s') : run s [x] = some s' := by
  simp [run, h]

theorem run_two (s s1 s2 : St) (x y : Step) (h1 : step s x = some s1) (h2 : step s1 y = some s2) :
    run s [x, y] = some s2 := by
  simp [run, h1, h2]

/-- **Solo exit (v8).** Under the Core invariants, the RC route takes any holder leg to flat through Toly's runtime
    kernels (a653dcf): ClearDeadLeg (F1), mode 1 at mark, mode 2/3 hand-offs and mode 4 netting, with no refusal for
    rounding (103 / `invalidParams`) or side (121). Capital refusals (settle 107, buyer fee 108 / IM 107) and oracle
    freshness are outside this theorem (the RC's lock and receiver gates; DESIGN.md §5). -/
theorem solo_exit_v8 (s : St) (hi : Inv s) (hh : 0 < s.h) :
    ∃ s', run s (route s) = some s' ∧ s'.h = 0 := by
  have ⟨cq, dq⟩ := lcc_le s.h s.O s.R hi.oR hi.hR
  unfold route
  simp only []
  by_cases hq0 : lcc s.h s.O s.R = 0
  · -- case 0: H is dust: ClearDeadLeg(H)
    rw [ite_t _ _ hq0]
    refine ⟨{ s with R := s.R - s.h, h := 0 }, run_one _ _ _ ?_, rfl⟩
    have hc : 0 < s.h ∧ (s.O = 0 ∨ lcc s.h s.O s.R = 0) ∧ s.h ≤ s.R := ⟨hh, Or.inr hq0, hi.hR⟩
    simp only [step, clearH, clearSide, ite_t _ _ hc]; rfl
  rw [ite_f _ _ hq0]
  have hqp : 0 < lcc s.h s.O s.R := Nat.pos_of_ne_zero hq0
  by_cases hfree : s.l = 0 ∨ s.lOpp = false
  · -- case 2: LP flat or on H's side: full hand-off into the LP
    rw [ite_t _ _ hfree]
    obtain ⟨s', e, h0⟩ := handLp_full s hi hfree hqp
    exact ⟨s', run_one _ _ _ e, h0⟩
  rw [ite_f _ _ hfree]
  have hopp : s.lOpp = true := by cases h : s.lOpp <;> simp_all
  have hlR := hi.lR hopp
  have ⟨cc, dc⟩ := lcc_le s.l s.O2 s.R2 hi.oR2 hlR
  by_cases hc0 : lcc s.l s.O2 s.R2 = 0
  · -- case 1: the LP leg is dust: ClearDeadLeg(LP), then case 2
    rw [ite_t _ _ hc0]
    have hl0 : 0 < s.l := by omega
    let s1 : St := { s with R2 := s.R2 - s.l, l := 0, lOpp := false }
    have e1 : step s .clearLp = some s1 := by
      have hc : 0 < s.l ∧ (s.O2 = 0 ∨ lcc s.l s.O2 s.R2 = 0) ∧ s.l ≤ s.R2 := ⟨hl0, Or.inr hc0, hlR⟩
      simp only [step, clearLp, hopp, ite_true, clearSide, ite_t _ _ hc]; rfl
    have hi1 : Inv s1 := ⟨hi.oR, dust_clear_inv s.l s.O2 s.R2 hi.oR2 hlR hl0 hc0, hi.hR, by simp [s1]⟩
    obtain ⟨s2, e2, h0⟩ := handLp_full s1 hi1 (Or.inl rfl) hqp
    exact ⟨s2, run_two _ _ _ _ _ e1 e2, h0⟩
  rw [ite_f _ _ hc0]
  have hcp : 0 < lcc s.l s.O2 s.R2 := Nat.pos_of_ne_zero hc0
  by_cases hA : lcc s.l s.O2 s.R2 = lcc s.h s.O s.R ∨ lcc s.h s.O s.R + 2 ≤ lcc s.l s.O2 s.R2
  · -- cases 3a / 3b: mode 1 at H's cap
    rw [ite_t _ _ hA]
    have hL : lcc s.h s.O s.R = lcc s.l s.O2 s.R2 ∨ lcc s.h s.O s.R + 2 ≤ lcc s.l s.O2 s.R2 := by omega
    obtain ⟨s', e, _, _, _, hH0, _⟩ := m1_ok s _ hi hopp hqp (Or.inl rfl) hL
    exact ⟨s', run_one _ _ _ e, hH0 rfl⟩
  rw [ite_f _ _ hA]
  by_cases hB : lcc s.l s.O2 s.R2 + 2 ≤ lcc s.h s.O s.R
  · -- case 3c: mode 4 netting `c + q2` (LP closes fully, H's remainder is handed to the LP)
    rw [ite_t _ _ hB]
    obtain ⟨s1, e1, hi1, _, _, _, hL0, hq2, _⟩ := m1_ok s _ hi hopp hcp (Or.inr hB) (Or.inl rfl)
    have hl1 : s1.l = 0 := hL0 rfl
    have hq2' := hq2 hB
    have hq2p : 0 < lcc s1.h s1.O s1.R := by omega
    rw [e1]; simp only []
    obtain ⟨s2, e2, h0⟩ := handLp_full s1 hi1 (Or.inl hl1) hq2p
    refine ⟨s2, run_one _ _ _ ?_, h0⟩
    simp only [step, net, hopp, ↓reduceIte]
    rw [ite_t _ _ (show 0 < lcc s.l s.O2 s.R2 + lcc s1.h s1.O s1.R by omega),
      ccap_eq _ _ _ hi.oR2 hlR, ccap_eq _ _ _ hi.oR hi.hR]
    have hmin : min (lcc s.l s.O2 s.R2 + lcc s1.h s1.O s1.R) (min (lcc s.l s.O2 s.R2) (lcc s.h s.O s.R))
        = lcc s.l s.O2 s.R2 := by omega
    rw [hmin, ite_t _ _ hcp, e1]
    simp only []
    rw [ite_f _ _ (by omega), ccap_eq _ _ _ hi1.oR hi1.hR, ite_t _ _ hq2p]
    have hm2 : min (lcc s.l s.O2 s.R2 + lcc s1.h s1.O s1.R - lcc s.l s.O2 s.R2) (lcc s1.h s1.O s1.R)
        = lcc s1.h s1.O s1.R := by omega
    rw [hm2, e2]
    simp only []
    rw [ite_t _ _ (by omega)]
  rw [ite_f _ _ hB]
  have hq1 : lcc s.h s.O s.R = lcc s.l s.O2 s.R2 + 1 ∨ lcc s.h s.O s.R + 1 = lcc s.l s.O2 s.R2 := by omega
  by_cases hC : 4 ≤ lcc s.l s.O2 s.R2
  · -- case 3d: hand j ∈ {1, 3} to the receiver, then mode 1 at H's new cap (≤ c - 2)
    rw [ite_t _ _ hC]
    have hj : lcc s.h s.O s.R + 2 - lcc s.l s.O2 s.R2 + 2 ≤ lcc s.h s.O s.R := by omega
    obtain ⟨red, e, hred, _, hb⟩ := hand_ok s.h s.O s.R _ hi.oR hi.hR (by omega) (Or.inr hj)
    have ⟨b1, b2⟩ := hb hj
    let s1 : St := { s with h := s.h - red, rx := s.rx + red }
    have e1 : handRx s (lcc s.h s.O s.R + 2 - lcc s.l s.O2 s.R2) = some s1 := by
      unfold handRx; rw [e]; rfl
    rw [e1]; simp only []
    have hi1 : Inv s1 := ⟨hi.oR, hi.oR2, by simp [s1]; have := hi.hR; omega, hi.lR⟩
    have hq' : 0 < lcc s1.h s1.O s1.R := by simp [s1]; omega
    have hL : lcc s1.h s1.O s1.R + 2 ≤ lcc s1.l s1.O2 s1.R2 := by simp [s1]; omega
    obtain ⟨s2, e2, _, _, _, hH0, _⟩ := m1_ok s1 _ hi1 hopp hq' (Or.inl rfl) (Or.inr hL)
    exact ⟨s2, run_two _ _ _ _ _ e1 e2, hH0 rfl⟩
  · -- case 3e: q ≤ 4: full hand-off of H into the receiver
    rw [ite_f _ _ hC]
    obtain ⟨s', e, h0⟩ := handRx_full s hi hqp
    exact ⟨s', run_one _ _ _ e, h0⟩

/-- The receiver absorbs at most 4 atoms per exit, and only on `|q - c| = 1`. -/
theorem route_rx_le4 (s : St) (j : Nat) (hj : Step.handRx j ∈ route s) :
    j ≤ 4 ∧ (lcc s.h s.O s.R = lcc s.l s.O2 s.R2 + 1 ∨ lcc s.h s.O s.R + 1 = lcc s.l s.O2 s.R2) := by
  unfold route at hj
  simp only [] at hj
  split at hj
  · simp at hj
  split at hj
  · simp at hj
  split at hj
  · simp at hj
  split at hj
  · simp at hj
  split at hj
  · split at hj <;> simp at hj
  split at hj
  · split at hj <;> simp at hj <;> omega
  · simp at hj; omega

/-! ## Why receivers: no {H, LP}-only route exists in general -/

/-- Balanced OI 4/4; H holds 1 of an un-haircut long side (q = 1); the LP holds raw 3 of a short side at ratio 4/6 (c = 2). -/
def witness : St := { O := 4, R := 4, O2 := 4, R2 := 6, h := 1, l := 3, lOpp := true, rx := 0 }

theorem witness_m1 (k : Nat) : m1 witness k = none := by
  rcases k with _ | _ | k
  · decide
  · decide
  · have : scr 4 4 1 (k + 2) = none := by
      unfold scr; simp only [scap]; split <;> simp_all <;> omega
    simp [m1, witness, this]

/-- In the witness every step between H and the LP alone is refused: mode 1 at any size (103 / `invalidParams`),
    mode 4 at any size (its first sub-step is mode 1 of `min(k, 2, 1) = 1`), ClearDeadLeg on either leg (neither is
    dust), and a hand-off into the LP (121, opposite side). Only a third account (the receiver) can take H's atom. -/
theorem witness_stuck_without_receiver :
    lcc witness.h witness.O witness.R = 1 ∧ lcc witness.l witness.O2 witness.R2 = 2 ∧ Inv witness ∧
    (∀ k, m1 witness k = none) ∧ (∀ k, 0 < k → net witness k = none) ∧
    clearH witness = none ∧ clearLp witness = none ∧ (∀ k, handLp witness k = none) ∧
    (∃ s', run witness (route witness) = some s' ∧ s'.h = 0) := by
  refine ⟨by decide, by decide, ⟨by decide, by decide, by decide, fun _ => by decide⟩, witness_m1, ?_, by decide,
    by decide, fun k => by simp [handLp, witness], by decide⟩
  intro k hk
  have hc : min k (min (if witness.lOpp = true then ccap witness.O2 witness.R2 witness.l else 0)
      (ccap witness.O witness.R witness.h)) = 1 := by
    have e1 : ccap witness.O2 witness.R2 witness.l = 2 := by decide
    have e2 : ccap witness.O witness.R witness.h = 1 := by decide
    simp only [witness] at e1 e2 ⊢; simp only [↓reduceIte, e1, e2]; omega
  unfold net
  rw [ite_t _ _ hk]
  simp only []
  rw [hc, ite_t _ _ (by decide : 0 < 1), witness_m1]

end ExitV8
