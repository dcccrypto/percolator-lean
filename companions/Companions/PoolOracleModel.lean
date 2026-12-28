/-
  Companions.PoolOracleModel
    Pure Nat specification of the v2 permissionless on-chain pool oracle (Companions.PoolOracle):
    - Multi-pool aggregation (1, 2, or 3 pools with dead-pool exclusion and real-depth sustained revival guard)
    - Multi-slot ring-buffer median with trimmed confidence (immune to 1-slot outlier DoS)
    - PushFeed-compatible rate limiter (max 10% / 150 slots)
    - 2-pool min-depth counted depth (`2 * min(d0, d1)`) and 90% LP-safe on-chain OI cap
-/
namespace Companions.PoolOracle.Model

def MAX_PRICE     : Nat := 1_000_000_000_000 -- 1e12
def BPS_DEN       : Nat := 10_000
def LIM_BPS       : Nat := 1_000
def LIM_SLOTS     : Nat := 150
def LIM_DIV       : Nat := 1_500
def LIM_FIRST_MIN : Nat := 10_000
def LIM_LEAST     : Nat := 10
def CAP_MAX_USD   : Nat := 20_000            -- $20,000 max OI per side (whole USD)
def FULL_FEE_BP   : Nat := 25

/-- Two prices agree within `maxSpreadBps`: `(hi - lo) * 20_000 <= maxSpreadBps * (lo + hi)`.
    Exact integer form of `(hi - lo) * 10_000 <= maxSpreadBps * ((lo + hi) / 2)`. -/
def spreadOkN (a b maxSpreadBps : Nat) : Bool :=
  let lo := min a b
  let hi := max a b
  decide ((hi - lo) * 20_000 ≤ maxSpreadBps * (lo + hi))

/-- Mean of two positive prices (floor). -/
def mean2N (a b : Nat) : Nat := (a + b) / 2

/-- Median of three numbers. -/
def median3N (a b c : Nat) : Nat :=
  if a ≤ b then
    if b ≤ c then b else if a ≤ c then c else a
  else
    if a ≤ c then a else if b ≤ c then c else b

/-- Multi-pool aggregation with dead-pool rule (oracle-keeper#618 + N1):
    - 0 live pools -> none (0)
    - 1 live pool of 1 configured -> p0
    - 1 live pool of 2 or 3 configured -> none (0): never fall back to a single pool
    - 2 live pools -> mean if within maxSpreadBps, else none (0)
    - 3 live pools -> median3 -/
def aggPoolsN (numCfg : Nat) (live : List Nat) (maxSpreadBps : Nat) : Nat :=
  match live with
  | [p0] => if numCfg == 1 then p0 else 0
  | [p0, p1] => if spreadOkN p0 p1 maxSpreadBps then mean2N p0 p1 else 0
  | [p0, p1, p2] => median3N p0 p1 p2
  | _ => 0

/-- Count of elements in `xs` that are `≤ v`. -/
def cntLeN (xs : List Nat) (v : Nat) : Nat :=
  xs.foldl (fun acc x => if x ≤ v then acc + 1 else acc) 0

/-- Lower median of a non-empty list: least element `x ∈ xs` with `cntLeN xs x ≥ (xs.length - 1)/2 + 1`. -/
def lowerMedianN (xs : List Nat) : Nat :=
  let need := (xs.length - 1) / 2 + 1
  xs.foldl (fun best x => if cntLeN xs x ≥ need && x < best then x else best) (2 ^ 64 - 1)

/-- Rate limiter (exact copy of PushFeedLimit): at most 10% per 150 slots. -/
def limitN (lim raw dt : Nat) : Nat :=
  let d := min dt LIM_SLOTS
  if lim = 0 then (if LIM_FIRST_MIN ≤ raw then raw else 0)
  else if lim ≤ raw then min raw (lim + lim * d / LIM_DIV)
  else max raw (lim - lim * d / LIM_DIV)

/-- Counted depth across 1..3 pools (v2):
    - 1 pool: `d0`
    - 2 pools: `2 * min(d0, d1)` (pushing the smaller pool by `+2δ` moves the mean by `+δ`,
      so effective manipulation depth is `2 * min(d0, d1)`, NOT `d0 + d1`!)
    - 3 pools: `d0 + d1 + d2 - max(d0, d1, d2)` (the two smallest pools must be moved) -/
def countedDepthN (numCfg d0 d1 d2 : Nat) : Nat :=
  if numCfg == 1 then d0
  else if numCfg == 2 then 2 * min d0 d1
  else if numCfg == 3 then d0 + d1 + d2 - max d0 (max d1 d2)
  else 0

/-- Required pushed slots to move an `m`-sample median: `(m + 1) / 2` (2 for 3, 3 for 5, 4 for 7). -/
def kNeedN (minSamples : Nat) : Nat := (minSamples + 1) / 2

/-- v2 On-chain OI cap (whole USD), sized against a 90% LP attacker (both keep-LP double-swing
    and withdraw-90%-LP single-swing + 0.1x short, even at 0% perp fee and $0 Jito tips):
    `min(20_000, floor(kNeed * min(feeBp, 25) * countedDepth / (25 * 10_000)))`.
    At `kNeed = 4` (`minSamples = 7`) and `feeBp = 25`: `0.04% * D = 0.16 * f * D`. -/
def capOfUsdN (countedDepthUsd feeBp kNeed : Nat) : Nat :=
  let effFee := min feeBp FULL_FEE_BP
  min CAP_MAX_USD (kNeed * effFee * countedDepthUsd / (FULL_FEE_BP * BPS_DEN))

/-! ### Core Security Theorems -/

theorem median3N_bounds (a b c : Nat) :
    min a (min b c) ≤ median3N a b c ∧ median3N a b c ≤ max a (max b c) := by
  unfold median3N
  split <;> split <;> (try split) <;> omega

/-- Replacing any ONE of three pools by an arbitrary value `x` (0 or 10^12) leaves `median3N`
    within the range `[min a b, max a b]` of the two honest pools. -/
theorem median3N_one_corrupt (a b x : Nat) :
    min a b ≤ median3N a b x ∧ median3N a b x ≤ max a b := by
  unfold median3N
  split <;> split <;> (try split) <;> omega

/-- One live pool never speaks for a 2-pool or 3-pool feed. -/
theorem aggPoolsN_no_fallback (numCfg p0 spread : Nat) (h : numCfg ≥ 2) :
    aggPoolsN numCfg [p0] spread = 0 := by
  unfold aggPoolsN
  have : (numCfg == 1) = false := by
    apply beq_false_of_ne; omega
  simp [this]

/-- 2-pool counted depth is bounded by twice each pool's depth (closing asymmetric `$10k+$10M` hijack). -/
theorem countedDepthN_two_le (d0 d1 d2 : Nat) :
    countedDepthN 2 d0 d1 d2 ≤ 2 * d0 ∧ countedDepthN 2 d0 d1 d2 ≤ 2 * d1 := by
  simp [countedDepthN]
  omega

/-- Setting any pool's depth to 0 never increases `countedDepthN`. -/
theorem countedDepthN_dead_mono_0 (numCfg d0 d1 d2 : Nat) :
    countedDepthN numCfg 0 d1 d2 ≤ countedDepthN numCfg d0 d1 d2 := by
  unfold countedDepthN
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem countedDepthN_dead_mono_1 (numCfg d0 d1 d2 : Nat) :
    countedDepthN numCfg d0 0 d2 ≤ countedDepthN numCfg d0 d1 d2 := by
  unfold countedDepthN
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem countedDepthN_dead_mono_2 (numCfg d0 d1 d2 : Nat) :
    countedDepthN numCfg d0 d1 0 ≤ countedDepthN numCfg d0 d1 d2 := by
  unfold countedDepthN
  split
  · omega
  · split
    · omega
    · split <;> omega

/-- Rate limiter: one step never moves more than 10% regardless of gap `dt` or input `raw`. -/
theorem limitN_step_tenth (lim raw dt : Nat) (h : lim ≠ 0) :
    10 * limitN lim raw dt ≤ 11 * lim ∧ 9 * lim ≤ 10 * limitN lim raw dt := by
  unfold limitN LIM_SLOTS LIM_DIV
  simp only [h, ↓reduceIte]
  have hd : min dt 150 ≤ 150 := Nat.min_le_right _ _
  have h1 : lim * min dt 150 ≤ lim * 150 := Nat.mul_le_mul_left _ hd
  have h2 : 10 * (lim * min dt 150 / 1500) ≤ lim := by
    have := Nat.mul_div_le (lim * min dt 150) 1500
    omega
  split <;> omega

/-- v2 90%-LP attack-cost dominance theorem:
    `25 * BPS_DEN * capOfUsdN D fBp kNeed ≤ kNeed * fBp * D` (i.e. `cap ≤ 0.04 * kNeed * f * D`).
    Since a 90% LP attacker pays at least `0.208 * f` kept-in (double-swing break-even `0.052 * kNeed * f * D`)
    or `0.10 * f` after withdrawing 90% LP (close + 0.1x short break-even `0.0437 * kNeed * f * D`),
    both strategies are strictly unprofitable even at 0% perp fee, $0 Jito tips, and zero arbitrageurs. -/
theorem cap_below_lp90_attack_cost (D fBp kNeed : Nat) (hf : fBp ≤ FULL_FEE_BP) :
    FULL_FEE_BP * BPS_DEN * capOfUsdN D fBp kNeed ≤ kNeed * fBp * D := by
  unfold capOfUsdN FULL_FEE_BP BPS_DEN CAP_MAX_USD at *
  dsimp only
  rw [Nat.min_eq_left hf]
  generalize kNeed * fBp * D = x
  have hcap : min 20000 (x / (25 * 10000)) ≤ x / 250000 := Nat.min_le_right _ _
  have hdiv : 250000 * (x / 250000) ≤ x := Nat.mul_div_le x 250000
  omega

end Companions.PoolOracle.Model
