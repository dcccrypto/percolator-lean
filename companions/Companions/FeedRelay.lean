/-
  Companions.FeedRelay
  Halt lever + long-tail spot source for Toly's `OracleAdapter` (unmodified), a companion over
  UNMODIFIED Toly Core (`percolator-lean` d8dee78), written in the style of his companions
  (`OracleAdapter`, `EwmaOracle`): zero admin after init (except the one `halt` bit), client
  pre-created program-owned accounts that must sign their own initialization, no CPI in the
  publisher class.

  Spec: ~/orch-lab/kb/lean/specs/feed-relay.md. Pin UP-011: percolator-lean d8dee78 + lean-svm 4adb202.

  Why a relay can pause a market on unmodified Core (all `d8dee78`, file:line relative to the repo):
  - The adapter reads a Custom `FEED` (`magic "FEED"@0, price@8, conf@16, publishSlot@24`) and requires
    `curSlot - publishSlot <= maxFeedAge`, else `OErr.feedStale 300` (`OracleAdapter.lean:263-271`
    `parseOracleFeed` Custom branch); the adapter pins `feedAccount` AND `feedOwner` at init (`:588-589`).
  - A feed that is owned by THIS program is therefore written only by this program (Solana owner rule),
    so "stop publishing" == "stop the oracle": the adapter crank fails stale, Core's mark ages
    (`Core/SimpleOps.lean:179-258`: price moves only through `UpdateOracle`), opens/liquidations are
    refused on a stale oracle, mode-1 reduce still works, and after `maxStaleness` anyone may wind
    the market down (`SimpleOps.lean:272-284`).

  Instructions (1-byte opcode):
  0. `InitRelay` — one-shot; immutable except `halt`. Mode 0 = FEED publisher for the adapter.
     Mode 1 = the relay itself is the market's `oracleAuth` (premium-funding class, op 3).
  1. `Push` — permissionless, mode 0, `halt == 0` only: re-publish the validated source price
     into the FEED (price := Toly's `parseOracleFeed` result, no transform).
  2. `SetHalt` — guardian only: flips the halt bit, touches nothing else.
  3. `Crank` — permissionless, mode 1 only (see the section below).

  Fix round for council `lean-feedrelay-r1` (PASS WITH NOTES 7.6), all in this file:
  - #1 funding was floored every crank, so frequent cranks paid 0: the unpaid remainder is now carried in
    `cfg.fundCarry` (< 1 funding unit, with its direction), so total funding matches the formula for any crank
    frequency (`fundRun_total`), and a crank that would leave a whole unit unpaid only because of Core's own
    per-update cap is refused until `minFundDt` (so a payer cannot zero funding by cranking every slot);
  - #2 `InitRelay` (mode 1) refuses `minFundDt > maxStaleness / 2` (a flat source could otherwise be forced into
    WINDDOWN through Core Op 14 because the keeper is never allowed to refresh in time);
  - #5 the premium is charged as its time-weighted average over the gap under Core's linear decay (never above the
    undecayed premium: `avgPrem_le`).
  #3 (launcher-side parameter bounds) is the launcher lane's; this file exports `minFundDtOk` for it.
-/
import LeanSVM
import Percolator.Layout
import Percolator.OracleAdapter

namespace Companions.FeedRelay

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

def MAGIC_FRLY : UInt32 := 0x594C5246 -- "FRLY"
def TAG_FRLY   : UInt32 := 0x796C7266 -- "frly"
def EVT_PUSH     : UInt64 := 121
def EVT_HALT     : UInt64 := 122
def EVT_CRANK    : UInt64 := 123

namespace RErr
  def progMismatch   : UInt64 := 960
  def halted         : UInt64 := 961
  def notGuardian    : UInt64 := 962
  def badParams      : UInt64 := 963
  def sourceMismatch : UInt64 := 964
  def wideConf       : UInt64 := 965
  def feedMismatch   : UInt64 := 966
  def badPda         : UInt64 := 967
  def cfgMismatch    : UInt64 := 968
  def marketMismatch : UInt64 := 969
  def wrongMode      : UInt64 := 970
  def tooSoon        : UInt64 := 971
  def notActive      : UInt64 := 972
  def badSource      : UInt64 := 973
end RErr

/-! ### Exact byte offsets: `RelayCfg` (352 B) and the `InitRelay` instruction data -/

namespace CfgOff
  def size          : UInt64 := 352
  def magic         : UInt64 := 0   -- u32 "FRLY"
  def version       : UInt64 := 4   -- u8 (1)
  def sourceType    : UInt64 := 5   -- u8 (OracleAdapter feed type: 1 Pyth V2, 3 Switchboard)
  def mode          : UInt64 := 6   -- u8 (0 = FEED publisher, 1 = oracleAuth/Crank)
  def halt          : UInt64 := 7   -- u8 (the ONLY mutable config byte; written by SetHalt only)
  def percProg      : UInt64 := 8   -- Pubkey (info; mode 1: checked on every Crank)
  def feed          : UInt64 := 40  -- Pubkey (mode 0: the FEED this program owns and writes)
  def sourceAccount : UInt64 := 72  -- Pubkey (pinned source feed account)
  def sourceOwner   : UInt64 := 104 -- Pubkey (pinned owner of the source account)
  def sourceFeedId  : UInt64 := 136 -- [u8;32] (Pyth feed id; all-zero = not pinned)
  def guardian      : UInt64 := 168 -- Pubkey (Squads vault PDA in production)
  def maxSourceAge  : UInt64 := 200 -- u64 (Pyth: seconds; Switchboard: slots)
  def maxConfBps    : UInt64 := 208 -- u64
  def lastPushSlot  : UInt64 := 216 -- u64
  def pushCount     : UInt64 := 224 -- u64
  def market        : UInt64 := 232 -- Pubkey (mode 1)
  def marketId      : UInt64 := 264 -- u64 (mode 1: binds this Core market instance)
  def pdaBump       : UInt64 := 272 -- u8  (mode 1: bump of PDA ["frly", cfg])
  def ewmaAlphaBps  : UInt64 := 280 -- u64 (mode 1: Toly's `ewmaBlendU64` weight; 0 = pass-through)
  def ewmaMaxDevBps : UInt64 := 288 -- u64 (mode 1)
  def ewmaPrice     : UInt64 := 296 -- u64 (mode 1: current smoothed source price)
  def multBps       : UInt64 := 304 -- u64 (mode 1: premium multiplier, 10000 = 1x per 8h)
  def minFundDt     : UInt64 := 312 -- u64 (mode 1: min slots between price-unchanged cranks)
  def crankCount    : UInt64 := 320 -- u64
  def cumFundE6     : UInt64 := 328 -- u64 (mode 1: sum of fundE6 sent, statistics)
  def fundCarry     : UInt64 := 336 -- u64 (mode 1: unpaid funding numerator in 1/FUND_DEN units, always < FUND_DEN)
  def carrySign     : UInt64 := 344 -- u8  (mode 1: direction of `fundCarry`: 0 = longs pay, 1 = shorts pay)
end CfgOff

-- `InitRelay` instruction data (88 B).
namespace InitIx
  def size          : UInt64 := 88
  def sourceType    : UInt64 := 1
  def mode          : UInt64 := 2
  def pdaBump       : UInt64 := 3
  def maxSourceAge  : UInt64 := 8
  def maxConfBps    : UInt64 := 16
  def feedId        : UInt64 := 24  -- 32 B
  def ewmaAlphaBps  : UInt64 := 56
  def ewmaMaxDevBps : UInt64 := 64
  def multBps       : UInt64 := 72
  def minFundDt     : UInt64 := 80
end InitIx

theorem relay_layout_sizes_valid :
    CfgOff.cumFundE6 + 8 ≤ CfgOff.size ∧ CfgOff.size % 8 == 0 ∧
    CfgOff.fundCarry = CfgOff.cumFundE6 + 8 ∧ CfgOff.carrySign = CfgOff.fundCarry + 8 ∧
    CfgOff.carrySign + 1 ≤ CfgOff.size ∧
    CfgOff.pdaBump + 1 ≤ CfgOff.ewmaAlphaBps ∧
    CfgOff.marketId + 8 ≤ CfgOff.pdaBump ∧
    InitIx.minFundDt + 8 = InitIx.size ∧
    InitIx.feedId + 32 ≤ InitIx.ewmaAlphaBps := by
  decide

/-! ### Pure model of the halt gate and its proofs (0 `sorry`, 0 custom axioms)

`Push` is the only instruction that writes the FEED. The model keeps exactly what it can write
(`price, conf, slot`) plus the halt bit. A `push` carries the reading that Toly's `parseOracleFeed`
returned; whatever it returns is stored verbatim (R2). -/

structure RelayModel where
  halt  : Bool
  price : Nat
  conf  : Nat
  slot  : Nat

inductive RelayOp where
  | push (p c s : Nat)
  | setHalt (h : Bool)

def step (m : RelayModel) : RelayOp → RelayModel
  | .push p c s => if m.halt then m else { m with price := p, conf := c, slot := s }
  | .setHalt h  => { m with halt := h }

def run (m : RelayModel) (ops : List RelayOp) : RelayModel := ops.foldl step m

/-- **R1 (`push_halted_noop`)**: while halted, a Push writes nothing. -/
theorem push_halted_noop (m : RelayModel) (p c s : Nat) (h : m.halt = true) :
    step m (.push p c s) = m := by
  simp [step, h]

/-- **R2 (`push_writes_source`)**: an unhalted Push stores the parsed source reading verbatim. -/
theorem push_writes_source (m : RelayModel) (p c s : Nat) (h : m.halt = false) :
    (step m (.push p c s)).price = p ∧ (step m (.push p c s)).conf = c ∧
    (step m (.push p c s)).slot = s := by
  simp [step, h]

/-- **R3/R4 (`setHalt_preserves_feed`)**: SetHalt cannot change `price/conf/publishSlot`, so the
    guardian can never publish (or alter) a price: its only effect is the halt bit. -/
theorem setHalt_preserves_feed (m : RelayModel) (b : Bool) :
    (step m (.setHalt b)).price = m.price ∧ (step m (.setHalt b)).conf = m.conf ∧
    (step m (.setHalt b)).slot = m.slot ∧ (step m (.setHalt b)).halt = b := by
  simp [step]

/-- Any run of Pushes on a halted relay leaves the whole state unchanged. -/
theorem pushes_halted_noop (m : RelayModel) (ops : List RelayOp)
    (hp : ∀ o ∈ ops, ∃ p c s, o = RelayOp.push p c s) (h : m.halt = true) :
    run m ops = m := by
  induction ops generalizing m with
  | nil => rfl
  | cons o tl ih =>
    obtain ⟨p, c, s, rfl⟩ := hp o (List.mem_cons_self ..)
    have h1 : step m (.push p c s) = m := push_halted_noop m p c s h
    unfold run at ih ⊢
    simp only [List.foldl_cons, h1]
    exact ih m (fun o' ho' => hp o' (List.mem_cons_of_mem _ ho')) h

/-- **Provenance (`price_provenance`)**: after any sequence of operations the FEED price is either
    the initial one or the price of some Push in the sequence, i.e. a source reading. No instruction
    can create a price from nothing (there is no price field in `SetHalt`). -/
theorem price_provenance (m : RelayModel) (ops : List RelayOp) :
    (run m ops).price = m.price ∨ ∃ p c s, RelayOp.push p c s ∈ ops ∧ (run m ops).price = p := by
  induction ops generalizing m with
  | nil => left; rfl
  | cons o tl ih =>
    have key : (run (step m o) tl).price = (step m o).price ∨
        ∃ p c s, RelayOp.push p c s ∈ tl ∧ (run (step m o) tl).price = p := ih (step m o)
    have hrun : run m (o :: tl) = run (step m o) tl := rfl
    rw [hrun]
    rcases key with k | ⟨p, c, s, hm, hp⟩
    · cases o with
      | push p c s =>
        by_cases hh : m.halt = true
        · left; rw [k]; simp [step, hh]
        · right
          refine ⟨p, c, s, List.mem_cons_self .., ?_⟩
          rw [k]; simp [step, hh]
      | setHalt b => left; rw [k]; simp [step]
    · right; exact ⟨p, c, s, List.mem_cons_of_mem _ hm, hp⟩


/-! ### Pure funding model (mode 1) and its proofs (0 `sorry`, 0 custom axioms)

Mirrors the runtime `relayRateU64` / fund sizing in `handleCrank`. `Nat` model, like Toly's
`ewmaBlendNat` / `clampedFundingNat` in `OracleAdapter.lean`; the link to the `UInt64` code is by
structure and comments (the e2e rows FR-M1/FR-C1 check the runtime against the same formulas). -/

def SLOTS_8H_NAT : Nat := 72_000
def POS_SCALE_NAT : Nat := 1_000_000

/-- Core's `maxFundDelta` (`Core/SimpleOps.lean:221-227`): `⌊oldP · maxFundE6 · min(dt, 10·72000) / (1e6 · 72000)⌋`,
    0 when `dt = 0` or the price step used the whole move budget. -/
def coreMaxFundDelta (oldP maxFundE6 dt remBudget : Nat) : Nat :=
  if min dt (SLOTS_8H_NAT * 10) = 0 ∨ remBudget = 0 then 0
  else oldP * (maxFundE6 * min dt (SLOTS_8H_NAT * 10)) / (POS_SCALE_NAT * SLOTS_8H_NAT)

/-- Core's exact `fundCap` (`SimpleOps.lean:228`). Core rejects any `fundE6 > fundCap` (`PErr.oracleClamp`). -/
def coreFundCap (oldP maxFundE6 dt remBudget : Nat) : Nat :=
  min (coreMaxFundDelta oldP maxFundE6 dt remBudget) remBudget

/-- The signed funding rate (E6 per 8h) from Core's premium EWMA: `(longsPay, magnitude)`.
    `premAbs` = `|premiumEwma - PREM_ZERO|`, `premPos` = mark above spot; deadband first, then
    `multBps/1e4`, then `+ baseInt` toward longs, then the cap `maxFund8hBps·100`. -/
def relayRate (premPos : Bool) (premAbs dead mult base cap : Nat) : Bool × Nat :=
  let mag := (premAbs - dead) * mult / 10_000
  if premPos then (true, min (mag + base) cap)
  else if base ≥ mag then (true, min (base - mag) cap)
  else (false, min (mag - base) cap)

/-- `fundE6` the relay sends: 0 on an empty market / `fundingCfg = 0` / zero rate; else the
    per-update amount `⌊oldP · rate · min(dt, 10·72000) / (1e6 · 72000)⌋` clamped to Core's `fundCap`. -/
def relayFund (empty off : Bool) (oldP rate dt capCore : Nat) : Nat :=
  if empty ∨ off ∨ rate = 0 then 0
  else min (oldP * (rate * min dt (SLOTS_8H_NAT * 10)) / (POS_SCALE_NAT * SLOTS_8H_NAT)) capCore

/-- **F4 (`relay_rate_bounded`)**: `|rate| ≤ maxFund8hBps·100` whatever the premium, multiplier and base. -/
theorem relay_rate_bounded (premPos : Bool) (premAbs dead mult base cap : Nat) :
    (relayRate premPos premAbs dead mult base cap).2 ≤ cap := by
  unfold relayRate
  dsimp only
  split
  · exact Nat.min_le_right _ _
  · split
    · exact Nat.min_le_right _ _
    · exact Nat.min_le_right _ _

/-- **F1 (`relay_fund_le_cap`)**: the relay never sends more than Core's `fundCap`, so Core never
    rejects a relay update for funding. -/
theorem relay_fund_le_cap (empty off : Bool) (oldP rate dt capCore : Nat) :
    relayFund empty off oldP rate dt capCore ≤ capCore := by
  unfold relayFund
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_right _ _

/-- **F3 (`relay_fund_zero_when_empty`)**: empty market, `fundingCfg = 0` or zero rate ⇒ no funding
    (Core would reject any nonzero funding in the first two cases). -/
theorem relay_fund_zero_when_empty (off : Bool) (oldP rate dt capCore : Nat) :
    relayFund true off oldP rate dt capCore = 0 := by
  simp [relayFund]

theorem relay_fund_zero_when_off (empty : Bool) (oldP rate dt capCore : Nat) :
    relayFund empty true oldP rate dt capCore = 0 := by
  simp [relayFund]

theorem relay_fund_zero_when_rate_zero (empty off : Bool) (oldP dt capCore : Nat) :
    relayFund empty off oldP 0 dt capCore = 0 := by
  simp [relayFund]

/-- **F2a (`relay_sign_pos`)**: mark above spot (positive premium) ⇒ longs pay (`fundSign = 0`). -/
theorem relay_sign_pos (premAbs dead mult base cap : Nat) :
    (relayRate true premAbs dead mult base cap).1 = true := by
  simp [relayRate]

/-- **F2b (`relay_sign_neg`)**: mark below spot with a deadbanded, multiplied premium larger than
    the base interest ⇒ shorts pay (`fundSign = 1`). -/
theorem relay_sign_neg (premAbs dead mult base cap : Nat)
    (h : base < (premAbs - dead) * mult / 10_000) :
    (relayRate false premAbs dead mult base cap).1 = false := by
  unfold relayRate
  dsimp only
  have : ¬ (base ≥ (premAbs - dead) * mult / 10_000) := by omega
  simp [this]

/-- **F5a (`relay_rate_mono`)**: for a positive premium the rate is non-decreasing in `|premium|`. -/
theorem relay_rate_mono (a1 a2 dead mult base cap : Nat) (h : a1 ≤ a2) :
    (relayRate true a1 dead mult base cap).2 ≤ (relayRate true a2 dead mult base cap).2 := by
  simp only [relayRate, ↓reduceIte]
  have h1 : (a1 - dead) * mult / 10_000 ≤ (a2 - dead) * mult / 10_000 :=
    Nat.div_le_div_right (Nat.mul_le_mul_right mult (Nat.sub_le_sub_right h dead))
  omega

/-- **F5b (`relay_fund_mono`)**: for fixed `(oldP, dt, cap)` the funding amount is non-decreasing in the rate. -/
theorem relay_fund_mono (empty off : Bool) (oldP r1 r2 dt capCore : Nat) (h : r1 ≤ r2) :
    relayFund empty off oldP r1 dt capCore ≤ relayFund empty off oldP r2 dt capCore := by
  unfold relayFund
  by_cases h1 : empty = true ∨ off = true ∨ r1 = 0
  · simp only [h1, ↓reduceIte]; exact Nat.zero_le _
  · have h2 : ¬ (empty = true ∨ off = true ∨ r2 = 0) := by
      intro hh; apply h1; rcases hh with a | a | a
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (by omega))
    simp only [h1, h2, ↓reduceIte]
    have hd : oldP * (r1 * min dt (SLOTS_8H_NAT * 10)) / (POS_SCALE_NAT * SLOTS_8H_NAT) ≤
        oldP * (r2 * min dt (SLOTS_8H_NAT * 10)) / (POS_SCALE_NAT * SLOTS_8H_NAT) :=
      Nat.div_le_div_right (Nat.mul_le_mul_left oldP (Nat.mul_le_mul_right _ h))
    omega

/-- **F1' (`relay_fund_core_cap_not_binding`)**: when the rate respects the market's own cap
    (`rate ≤ maxFundE6`, F4), Core's `maxFundDelta` never binds the relay: the amount sent is
    `min(raw, remBudget)` — the only loss is the shared price-move budget (spec "Price-move budget"). -/
theorem relay_fund_core_cap_not_binding (oldP maxFundE6 rate dt remBudget : Nat)
    (hr : rate ≤ maxFundE6) (hne : rate ≠ 0) :
    relayFund false false oldP rate dt (coreFundCap oldP maxFundE6 dt remBudget) =
    if min dt (SLOTS_8H_NAT * 10) = 0 ∨ remBudget = 0 then 0
    else min (oldP * (rate * min dt (SLOTS_8H_NAT * 10)) / (POS_SCALE_NAT * SLOTS_8H_NAT)) remBudget := by
  unfold relayFund coreFundCap coreMaxFundDelta
  have hrate : ¬ (false = true ∨ false = true ∨ rate = 0) := by simp [hne]
  simp only [hrate, ↓reduceIte]
  by_cases hz : min dt (SLOTS_8H_NAT * 10) = 0 ∨ remBudget = 0
  · simp only [hz, ↓reduceIte]
    have : min dt (SLOTS_8H_NAT * 10) = 0 ∨ remBudget = 0 := hz
    rcases this with a | a
    · simp [a]
    · simp [a]
  · simp only [hz, ↓reduceIte]
    have hraw : oldP * (rate * min dt (SLOTS_8H_NAT * 10)) / (POS_SCALE_NAT * SLOTS_8H_NAT) ≤
        oldP * (maxFundE6 * min dt (SLOTS_8H_NAT * 10)) / (POS_SCALE_NAT * SLOTS_8H_NAT) :=
      Nat.div_le_div_right (Nat.mul_le_mul_left oldP (Nat.mul_le_mul_right _ hr))
    omega

/-! ### Funding carry, crank gate and premium average (fix round for council `lean-feedrelay-r1`)

`Nat` models of what `handleCrank` does with the unpaid funding remainder, the crank gate and the decayed
premium. Same status as the models above: kernel-checked on `Nat`; the runtime link is by structure (and the
exact-split theorem `carry_split_eq` for the one place the `UInt64` code is not a literal copy of the model),
and the e2e rows FR-K0/FR-K1/FR-K3/FR-L1 compare the runtime with the same formulas written independently in TS. -/

/-- Funding carry denominator `POS_SCALE * SLOTS_PER_8H` (= Core's `fundE6` scale): the carry is a numerator over it. -/
def FUND_DEN_NAT : Nat := POS_SCALE_NAT * SLOTS_8H_NAT

theorem fund_den_eq : FUND_DEN_NAT = 72_000_000_000 := by decide

/-- One funding step with carry. `owed` = carry in (already direction-filtered), `accr` = `oldP · rate · dtCap`
    (this crank's accrual numerator), `capCore` = Core's `fundCap`. Pays `⌊(owed + accr)/DEN⌋` capped by Core's cap
    and keeps the rest as the new carry; if Core's cap cuts the payment, the carry saturates at `DEN - 1` (one unit
    owed at most, never an unbounded debt). -/
def fundStep (owed accr capCore : Nat) : Nat × Nat :=
  if (owed + accr) / FUND_DEN_NAT ≤ capCore then ((owed + accr) / FUND_DEN_NAT, (owed + accr) % FUND_DEN_NAT)
  else (capCore, FUND_DEN_NAT - 1)

/-- **K1 (`fundStep_le_cap`)**: never pays more than Core's `fundCap`, so Core cannot reject a relay update for funding. -/
theorem fundStep_le_cap (owed accr capCore : Nat) : (fundStep owed accr capCore).1 ≤ capCore := by
  unfold fundStep; split <;> simp_all

/-- **K2 (`fundStep_carry_lt`)**: the carry stays below one funding unit. -/
theorem fundStep_carry_lt (owed accr capCore : Nat) : (fundStep owed accr capCore).2 < FUND_DEN_NAT := by
  unfold fundStep; rw [fund_den_eq]; split <;> simp <;> omega

/-- **K3 (`fundStep_no_overpay`)**: paid + carried never exceeds what accrued (plus the carry brought in). -/
theorem fundStep_no_overpay (owed accr capCore : Nat) :
    (fundStep owed accr capCore).1 * FUND_DEN_NAT + (fundStep owed accr capCore).2 ≤ owed + accr := by
  unfold fundStep; rw [fund_den_eq]; split <;> simp <;> omega

/-- **K4 (`fundStep_exact`)**: when Core's cap does not bind, paid + carried is exactly accrued: nothing is lost to flooring. -/
theorem fundStep_exact (owed accr capCore : Nat) (h : (owed + accr) / FUND_DEN_NAT ≤ capCore) :
    (fundStep owed accr capCore).1 * FUND_DEN_NAT + (fundStep owed accr capCore).2 = owed + accr := by
  unfold fundStep; rw [fund_den_eq] at *; simp [h]; omega

/-- Total paid and final carry of a run of cranks with accruals `l` starting from carry `c` (cap never binding). -/
def fundRun (c : Nat) : List Nat → Nat × Nat
  | [] => (0, c)
  | a :: tl => ((c + a) / FUND_DEN_NAT + (fundRun ((c + a) % FUND_DEN_NAT) tl).1, (fundRun ((c + a) % FUND_DEN_NAT) tl).2)

/-- **K5 (`fundRun_total`)**: for any sequence of cranks, total paid = `⌊(c + Σ accr) / DEN⌋` and the final carry is the
    remainder. This is "total funding over time matches the formula" (council #1). -/
theorem fundRun_total (l : List Nat) : ∀ c : Nat, c < FUND_DEN_NAT →
    fundRun c l = ((c + l.sum) / FUND_DEN_NAT, (c + l.sum) % FUND_DEN_NAT) := by
  induction l with
  | nil => intro c hc; rw [fund_den_eq] at *; simp [fundRun]; omega
  | cons a tl ih =>
    intro c hc
    have h1 : (c + a) % FUND_DEN_NAT < FUND_DEN_NAT := by rw [fund_den_eq]; omega
    simp only [fundRun, ih _ h1, List.sum_cons]
    rw [fund_den_eq]; ext <;> simp <;> omega

/-- **K6 (`fundRun_frequency_independent`)**: cranking every slot or in one chunk pays the same total (the attack in
    council #1 — "anyone can crank every slot and push funding to 0" — has no effect on the total). -/
theorem fundRun_frequency_independent (l : List Nat) (c : Nat) (hc : c < FUND_DEN_NAT) :
    (fundRun c l).1 = (fundRun c [l.sum]).1 := by
  rw [fundRun_total l c hc, fundRun_total [l.sum] c hc]; simp

/-- **K7 (`carry_split_eq`)**: the runtime splits the accrual `a = oldP · X` with `whole0 = ⌊a/DEN⌋` and the exact wrapping
    remainder `a - whole0·DEN`, then folds in the carry with one conditional subtraction. This is `(c + a) / DEN`, `% DEN`. -/
theorem carry_split_eq (a c : Nat) (hc : c < FUND_DEN_NAT) :
    a / FUND_DEN_NAT + (if c + (a - a / FUND_DEN_NAT * FUND_DEN_NAT) ≥ FUND_DEN_NAT then 1 else 0) = (c + a) / FUND_DEN_NAT ∧
    c + (a - a / FUND_DEN_NAT * FUND_DEN_NAT) - (if c + (a - a / FUND_DEN_NAT * FUND_DEN_NAT) ≥ FUND_DEN_NAT then 1 else 0) * FUND_DEN_NAT
      = (c + a) % FUND_DEN_NAT := by
  rw [fund_den_eq] at *; split <;> constructor <;> omega

/-- **K8 (`carry_exceeds_core_cap_by_one`)**: with a rate within the market's own cap (accrual ≤ the raw Core bound `b`), the
    carry can make the relay ask for at most ONE unit more than Core's per-update cap `⌊b/DEN⌋`. That is the only case in which
    Core's cap binds the relay, and the gate below refuses it while `dt < minFundDt`. -/
theorem carry_exceeds_core_cap_by_one (owed a b : Nat) (ho : owed < FUND_DEN_NAT) (hab : a ≤ b) :
    (owed + a) / FUND_DEN_NAT ≤ b / FUND_DEN_NAT + 1 := by
  rw [fund_den_eq] at *; omega

/-- The crank gate. `priceUnchanged` cranks are refused while `dt < minFundDt` (reviewed behaviour). A price-moving crank is
    refused while `dt < minFundDt` only if it would leave a whole funding unit unpaid because of Core's per-update cap
    (`pCap` = Core's `⌊oldP·maxFund·dtCap/DEN⌋` before the price-move budget; the budget itself keeps priority: if the move used
    it all (`remBudget = 0`) or is the tighter limit, funding is starved by the price step, documented "lost" C2, and the crank runs). -/
def gateRefuses (dt minFundDt : Nat) (priceUnchanged : Bool) (pCap remBudget whole : Nat) : Bool :=
  decide (dt < minFundDt) &&
    (priceUnchanged || (decide (0 < remBudget) && decide (pCap ≤ remBudget) && decide (pCap < whole)))

/-- Largest `minFundDt` `InitRelay` accepts for a market with this `maxStaleness`. -/
def minFundDtOkNat (minFundDt maxStal : Nat) : Bool := decide (minFundDt ≤ maxStal / 2)

/-- **G1 (`gate_open_after_min`)**: once `dt ≥ minFundDt`, no crank is refused. -/
theorem gate_open_after_min (dt minFundDt : Nat) (pu : Bool) (pc rb w : Nat) (h : minFundDt ≤ dt) :
    gateRefuses dt minFundDt pu pc rb w = false := by
  unfold gateRefuses; simp; omega

/-- **G2 (`relay_heartbeat_window`)**: with the `InitRelay` bound, a keeper has the whole window `[minFundDt, maxStaleness]`
    (at least `maxStaleness / 2` slots wide) in which a crank is never refused, whatever the price and funding do. So a
    flat source can always be kept fresh (council #2: nobody can force WINDDOWN by refusing the heartbeat). -/
theorem relay_heartbeat_window (minFundDt maxStal : Nat) (hb : minFundDtOkNat minFundDt maxStal = true) :
    minFundDt ≤ maxStal ∧ maxStal / 2 ≤ maxStal - minFundDt ∧
    ∀ dt, minFundDt ≤ dt → dt ≤ maxStal → ∀ pu pc rb w, gateRefuses dt minFundDt pu pc rb w = false := by
  unfold minFundDtOkNat at hb; simp at hb
  refine ⟨by omega, by omega, fun dt h1 _ pu pc rb w => gate_open_after_min dt minFundDt pu pc rb w h1⟩

/-- Time-weighted average premium over `dt` slots under Core's linear per-update decay over `S` slots
    (`S = 0`: no decay). The relay charges the funding rate of THIS value, not the stale stored premium. -/
def avgPremAbs (p0 dt S : Nat) : Nat :=
  if S = 0 ∨ dt = 0 then p0
  else if dt ≤ S then p0 * (2 * S - dt) / (2 * S)
  else p0 * S / (2 * dt)

/-- **A1 (`avgPrem_le`)**: the average never exceeds the undecayed premium, so the fix can only reduce the charge. -/
theorem avgPrem_le (p0 dt S : Nat) : avgPremAbs p0 dt S ≤ p0 := by
  unfold avgPremAbs
  split
  · exact Nat.le_refl _
  · split
    · apply Nat.div_le_of_le_mul
      calc p0 * (2 * S - dt) ≤ p0 * (2 * S) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = 2 * S * p0 := Nat.mul_comm _ _
    · rename_i h1 h2
      apply Nat.div_le_of_le_mul
      have : S ≤ 2 * dt := by omega
      calc p0 * S ≤ p0 * (2 * dt) := Nat.mul_le_mul_left _ this
        _ = 2 * dt * p0 := Nat.mul_comm _ _

/-- **A2 (`avgPrem_no_decay`)**: with no decay configured (`decaySlots = 0`) the charge is unchanged. -/
theorem avgPrem_no_decay (p0 dt : Nat) : avgPremAbs p0 dt 0 = p0 := by
  simp [avgPremAbs]

/-- **A3 (`avgPrem_mono`)**: the average is non-decreasing in the premium, so F5 (monotone funding) still holds. -/
theorem avgPrem_mono (p1 p2 dt S : Nat) (h : p1 ≤ p2) : avgPremAbs p1 dt S ≤ avgPremAbs p2 dt S := by
  unfold avgPremAbs
  split
  · exact h
  · split
    · exact Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
    · exact Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

/-! ### Runtime helpers (same shapes as `Companions.Launcher`) -/

def requireNonDup (acc : AccountView) : SolanaM Unit :=
  AccountView.requireNonDup acc PErr.aliasedAccounts

def getClock : SolanaM (UInt64 × UInt64) := OracleAdapter.getClockSlotAndTs

def keyIsZero (p : Ptr) : SolanaM Bool := do
  let a ← loadU64 p 0; let b ← loadU64 p 8; let c ← loadU64 p 16; let d ← loadU64 p 24
  return (a ||| b ||| c ||| d) == 0

/-- Largest `minFundDt` `InitRelay` accepts: `minFundDt ≤ maxStaleness / 2` (mirror of `minFundDtOkNat`). The launcher lane can
    use it to pin the relay parameters at `Activate` (council note #3). -/
def minFundDtOk (minFundDt maxStal : UInt64) : Bool := minFundDt <= (maxStal >>> 1)

/-- Funding carry denominator `POS_SCALE * SLOTS_PER_8H` (runtime mirror of `FUND_DEN_NAT`). -/
def FUND_DEN : UInt64 := POS_SCALE * SLOTS_PER_8H

def checkCfg (cfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) CfgOff.magic) == MAGIC_FRLY) PErr.invalidMagic

/-- A source reading as Toly's own parser sees it: key + owner pinned, discriminator, format,
    freshness and (Pyth) feed id enforced by `OracleAdapter.parseOracleFeed` (unmodified). -/
def readSource (cData : Ptr) (source : AccountView) (allowStale : Bool) (curSlot curTs : UInt64) :
    SolanaM (UInt64 × UInt64) := do
  let st ← loadU8 cData CfgOff.sourceType
  let pin := !(← keyIsZero (cData + CfgOff.sourceFeedId))
  OracleAdapter.parseOracleFeed source
    (cData + CfgOff.sourceAccount) (cData + CfgOff.sourceOwner) (cData + CfgOff.sourceFeedId)
    st pin allowStale (← loadU64 cData CfgOff.maxSourceAge) curSlot curTs

/-- `SHA-256(tag4 ‖ key ‖ bump ‖ prog ‖ "ProgramDerivedAddress") == *expectPtr`: the 3-seed
    `[tag, key, bump]` PDA check of Toly's `RewardModule.verifyRewAuthPda` / `EwmaOracle.verifyEwoPda`.
    Like those, it does not prove the digest is off-curve; a non-canonical bump whose digest is
    on-curve would only produce a market nobody can crank (the SDK derives the canonical bump). -/
@[noinline] def verifyPda3 (tag : UInt32) (keyPtr : Ptr) (bump : UInt8) (progPtr expectPtr : Ptr)
    (err : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 144
  storeU32 buf 0  tag
  storeU8  buf 4  bump
  storeU64 buf 8  0x446d6172676f7250 -- "ProgramD"
  storeU64 buf 16 0x6441646576697265 -- "erivedAd"
  storeU32 buf 24 0x73657264         -- "dres"
  storeU8  buf 28 0x73               -- "s"
  let vec := buf + 32
  storeU64 vec 0  buf;       storeU64 vec 8  4
  storeU64 vec 16 keyPtr;    storeU64 vec 24 32
  storeU64 vec 32 (buf + 4); storeU64 vec 40 1
  storeU64 vec 48 progPtr;   storeU64 vec 56 32
  storeU64 vec 64 (buf + 8); storeU64 vec 72 21
  let outPtr := buf + 112
  let rc ← sysSha256 vec 5 outPtr
  SolanaM.require (rc == 0) Err.invalidAccountData
  SolanaM.require (← pubkeyEq outPtr expectPtr) err

/-! ### Instructions -/

/-- Op 0 (`InitRelay`). Accounts (≥ 5):
    `0. cfg (W, S)` fresh 352 B owned by this program, `1. percProg`, `2. source` (the pinned source
    feed account), `3. guardian`, and
    `4.` mode 0: `feed (W, S)` fresh 32 B owned by this program (Toly's Custom FEED);
         mode 1: `market` (a Core market whose `oracleAuth` is already `PDA["frly", cfg, pdaBump]`).
    Ix data (88 B, `InitIx`). -/
def handleInitRelay (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 5 && ix.len >= InitIx.size) Err.invalidInstructionData
  let percProg ← AccountView.nextCursor cfg
  let source   ← AccountView.nextCursor percProg
  let guardian ← AccountView.nextCursor source
  let slot4    ← AccountView.nextCursor guardian
  requireNonDup cfg; requireNonDup percProg; requireNonDup source; requireNonDup guardian
  requireNonDup slot4
  SolanaM.require (← AccountView.isSigner cfg) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) CfgOff.magic) == 0) Err.accountAlreadyInitialized
  let sourceType    ← loadU8  ix.ptr InitIx.sourceType
  let mode          ← loadU8  ix.ptr InitIx.mode
  let pdaBump       ← loadU8  ix.ptr InitIx.pdaBump
  let maxSourceAge  ← loadU64 ix.ptr InitIx.maxSourceAge
  let maxConfBps    ← loadU64 ix.ptr InitIx.maxConfBps
  let alphaBps      ← loadU64 ix.ptr InitIx.ewmaAlphaBps
  let maxDevBps     ← loadU64 ix.ptr InitIx.ewmaMaxDevBps
  let multBps       ← loadU64 ix.ptr InitIx.multBps
  let minFundDt     ← loadU64 ix.ptr InitIx.minFundDt
  -- Source types: 1 = Pyth V2, 3 = Switchboard (spec); 16+ reserved for DEX sources (not shipped).
  SolanaM.require (sourceType == OracleAdapter.FEED_PYTH_V2 ||
                   sourceType == OracleAdapter.FEED_SWITCHBOARD) RErr.badParams
  SolanaM.require (mode <= 1) RErr.badParams
  SolanaM.require (maxSourceAge >= 1 && maxSourceAge <= OracleAdapter.MAX_ORACLE_STALENESS &&
                   maxConfBps <= BPS_DEN) RErr.badParams
  SolanaM.require (alphaBps <= BPS_DEN && maxDevBps <= BPS_DEN) RErr.badParams
  SolanaM.require (multBps <= 100 * BPS_DEN && minFundDt <= 7200) RErr.badParams
  -- A Pyth source must pin its feed id (a relay that accepts any Pyth account would be a spoofable source).
  let fidSet := !(← keyIsZero (ix.ptr + InitIx.feedId))
  SolanaM.require (sourceType != OracleAdapter.FEED_PYTH_V2 || fidSet) RErr.badParams
  SolanaM.require (!(← keyIsZero (AccountView.keyPtr guardian))) RErr.badParams
  let cData := AccountView.dataPtr cfg
  zeroWords cData 0 (CfgOff.size >>> 3)
  pubkeyCopy (cData + CfgOff.sourceAccount) (AccountView.keyPtr source)
  pubkeyCopy (cData + CfgOff.sourceOwner)   (AccountView.ownerPtr source)
  if fidSet then pubkeyCopy (cData + CfgOff.sourceFeedId) (ix.ptr + InitIx.feedId)
  storeU8 cData CfgOff.sourceType sourceType
  storeU64 cData CfgOff.maxSourceAge maxSourceAge
  -- The source must already be a well-formed feed of its type (key/owner pinned from the account
  -- itself, so this checks format + feed id); staleness is allowed here and re-checked on every use.
  let (curSlot, curTs) ← getClock
  let _ ← readSource cData source true curSlot curTs
  storeU8  cData CfgOff.version 1
  storeU8  cData CfgOff.mode mode
  storeU8  cData CfgOff.halt 0
  pubkeyCopy (cData + CfgOff.percProg) (AccountView.keyPtr percProg)
  pubkeyCopy (cData + CfgOff.guardian) (AccountView.keyPtr guardian)
  storeU64 cData CfgOff.maxConfBps maxConfBps
  if mode == 0 then
    -- Toly's Custom FEED: client pre-created, owned by us, 32 B, must sign (blocks a 2-tx hijack).
    let feed := slot4
    SolanaM.require (← AccountView.isSigner feed) Err.missingRequiredSignature
    SolanaM.require (← AccountView.isWritable feed) Err.invalidAccountData
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr feed) progId) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen feed) == OracleAdapter.FeedOff.size) Err.invalidAccountData
    SolanaM.require ((← loadU32 (AccountView.dataPtr feed) OracleAdapter.FeedOff.magic) == 0)
      Err.accountAlreadyInitialized
    let fData := AccountView.dataPtr feed
    zeroWords fData 0 (OracleAdapter.FeedOff.size >>> 3)
    storeU32 fData OracleAdapter.FeedOff.magic OracleAdapter.MAGIC_FEED
    pubkeyCopy (cData + CfgOff.feed) (AccountView.keyPtr feed)
  else
    -- mode 1: this program is the market's `oracleAuth` (premium-funding class, op 3).
    let mkt := slot4
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
    let mData := AccountView.dataPtr mkt
    SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
    SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_ACTIVE) RErr.notActive
    -- The market's birth-frozen oracleAuth must be exactly this relay's PDA.
    verifyPda3 TAG_FRLY (AccountView.keyPtr cfg) pdaBump progId (mData + MktOff.oracleAuth) RErr.badPda
    -- fix #2: the keeper must be able to refresh a flat source inside `maxStaleness`, else anyone can force WINDDOWN (Op 14)
    SolanaM.require (minFundDtOk minFundDt (← loadU64 mData MktOff.maxStaleness)) RErr.badParams
    pubkeyCopy (cData + CfgOff.market) (AccountView.keyPtr mkt)
    storeU64 cData CfgOff.marketId (← loadU64 mData MktOff.marketId)
    storeU8  cData CfgOff.pdaBump pdaBump
    storeU64 cData CfgOff.ewmaAlphaBps alphaBps
    storeU64 cData CfgOff.ewmaMaxDevBps maxDevBps
    storeU64 cData CfgOff.multBps multBps
    storeU64 cData CfgOff.minFundDt minFundDt
  storeU32 cData CfgOff.magic MAGIC_FRLY -- last: a failed init leaves the cfg uninitialised
  log64 EVT_HALT 0 mode.toUInt64 0 0

/-- Op 1 (`Push`): permissionless; mode 0 only; refused while halted.
    Accounts (3): `0. cfg (W)`, `1. feed (W)`, `2. source`. Ix data: `[1]`. -/
def handlePush (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 3) Err.notEnoughAccountKeys
  let feed   ← AccountView.nextCursor cfg
  let source ← AccountView.nextCursor feed
  requireNonDup cfg; requireNonDup feed; requireNonDup source
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable feed) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  SolanaM.require ((← loadU8 cData CfgOff.mode) == 0) RErr.wrongMode
  -- R1: the halt gate comes before any read of the source and before any write.
  SolanaM.require ((← loadU8 cData CfgOff.halt) == 0) RErr.halted
  requireKeyEq (AccountView.keyPtr feed) (cData + CfgOff.feed) RErr.feedMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr feed) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen feed) == OracleAdapter.FeedOff.size) Err.invalidAccountData
  let fData := AccountView.dataPtr feed
  SolanaM.require ((← loadU32 fData OracleAdapter.FeedOff.magic) == OracleAdapter.MAGIC_FEED) PErr.invalidMagic
  let (curSlot, curTs) ← getClock
  -- R2: price/conf are exactly Toly's parser output for the pinned source (no transform).
  let (p, c) ← readSource cData source false curSlot curTs
  SolanaM.require (p > 0) RErr.badSource
  let maxC ← mulDiv64 p (← loadU64 cData CfgOff.maxConfBps) BPS_DEN
  SolanaM.require (c <= maxC) RErr.wideConf
  storeU64 fData OracleAdapter.FeedOff.price p
  storeU64 fData OracleAdapter.FeedOff.conf c
  storeU64 fData OracleAdapter.FeedOff.publishSlot curSlot
  storeU64 cData CfgOff.lastPushSlot curSlot
  let cnt ← checkedAdd64 (← loadU64 cData CfgOff.pushCount) 1
  storeU64 cData CfgOff.pushCount cnt
  log64 EVT_PUSH p c curSlot cnt

/-- Op 2 (`SetHalt`): guardian only. Accounts (2): `0. cfg (W)`, `1. guardian (S)`.
    Ix data (2 B): `[2, halt]`, `halt ∈ {0,1}`. Writes ONLY `cfg.halt` (R3). -/
def handleSetHalt (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 2 && ix.len >= 2) Err.invalidInstructionData
  let guardian ← AccountView.nextCursor cfg
  requireNonDup cfg; requireNonDup guardian
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  SolanaM.require (← AccountView.isSigner guardian) Err.missingRequiredSignature
  requireKeyEq (AccountView.keyPtr guardian) (cData + CfgOff.guardian) RErr.notGuardian
  let h ← loadU8 ix.ptr 1
  SolanaM.require (h <= 1) RErr.badParams
  storeU8 cData CfgOff.halt h
  log64 EVT_HALT h.toUInt64 0 0 0


/-! ### Mode 1: relay as the market's `oracleAuth` (premium funding)

Same Core rules as Toly's adapter (`Core/SimpleOps.lean:179-258`), but the relay computes the
funding from Core's own `premiumEwma` instead of the adapter's flat `fundingBpsPerStep`. -/

/-- Seeds `["frly", cfgKey, bump]` in `sbuf` (72 B): returns the 1-entry signer array
    (same shape as `OracleAdapter.writeOracPdaSeeds`). -/
def writeRelaySeeds (sbuf : Ptr) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 TAG_FRLY
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf;       storeU64 seedsArr 8  4
  storeU64 seedsArr 16 cfgKeyPtr;  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4); storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  return signersArr

/-- CPI `percolator::UpdateOracle(mkt[W], relayPda[S], newP, fundSign, fundE6)` signed by
    `["frly", cfg, bump]` (same builder as `OracleAdapter.invokeOracleUpdate`, OA:728-746). -/
@[noinline] def cpiUpdateOracle (cfg mkt relayPda percProg : AccountView)
    (newP : UInt64) (fundSign : UInt8) (fundE6 : UInt64) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 280
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  let sbuf  := buf + 208
  storeU8  data 0  IxOp.updateOracle
  storeU64 data 1  newP
  storeU8  data 9  fundSign
  storeU64 data 10 fundE6
  writeMeta metas        mkt      1 0
  writeMeta (metas + 16) relayPda 0 1
  writeAccountInfo infos        mkt
  writeAccountInfo (infos + 56) relayPda
  writeInstruction buf (AccountView.keyPtr percProg) metas 2 data 18
  let signersArr ← writeRelaySeeds sbuf (AccountView.keyPtr cfg) bump
  let rc ← sysInvokeSignedC buf infos 2 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Toly's smoothing, exactly as in `OracleAdapter.handleCrank` (OA:790-806): outlier clamp by
    `ewmaMaxDevBps` around the previous EWMA, then his `ewmaBlendU64`. `alphaBps = 0` = pass-through. -/
def smoothSource (cData : Ptr) (rawP : UInt64) : SolanaM UInt64 := do
  let alphaBps ← loadU64 cData CfgOff.ewmaAlphaBps
  if alphaBps == 0 then return rawP
  let prevEwma  ← loadU64 cData CfgOff.ewmaPrice
  let maxDevBps ← loadU64 cData CfgOff.ewmaMaxDevBps
  let clamped ← if maxDevBps > 0 && prevEwma > 0 then do
      let maxDev ← mulDiv64Ceil prevEwma maxDevBps BPS_DEN
      if rawP > prevEwma then
        let d := rawP - prevEwma
        pure (if d > maxDev then prevEwma + maxDev else rawP)
      else
        let d := prevEwma - rawP
        pure (if d > maxDev then (if prevEwma > maxDev then prevEwma - maxDev else 1) else rawP)
    else pure rawP
  let next := OracleAdapter.ewmaBlendU64 prevEwma clamped alphaBps
  storeU64 cData CfgOff.ewmaPrice next
  return next

/-- Runtime `avgPremAbs` (mirror of the `Nat` model; `dt` is capped at 2^40 slots only to keep `2 * dt` from wrapping). -/
def avgPremU64 (p0 dt0 S : UInt64) : SolanaM UInt64 := do
  let dt := if dt0 < 0x10000000000 then dt0 else 0x10000000000
  if S == 0 || dt == 0 then return p0
  else if dt <= S then mulDiv64 p0 (2 * S - dt) (2 * S)
  else mulDiv64 p0 S (2 * dt)

/-- Runtime `relayRate` (mirror of the `Nat` model): returns `(fundSign, rate)` with
    `fundSign = 0` ⇔ longs pay. `prem` is Core's biased `premiumEwma` (0 = legacy neutral). -/
def relayRateU64 (prem fundingCfg multBps dt : UInt64) : SolanaM (UInt8 × UInt64) := do
  let stored  := if prem == 0 then PREM_ZERO else prem
  let dead    := (fundingCfg >>> 16) &&& 0xFFFF
  let base    := fundingCfg &&& 0xFFFF
  let cap     := ((fundingCfg >>> 32) &&& 0xFFFF) * 100
  let premPos := stored >= PREM_ZERO
  let premAbs := if premPos then stored - PREM_ZERO else PREM_ZERO - stored
  -- fix #5: the premium Core decays at the END of each update is charged as its average over the elapsed `dt`
  let premAvg ← avgPremU64 premAbs dt ((fundingCfg >>> 48) &&& 0xFFFF)
  let mag ← mulDiv64 (if premAvg > dead then premAvg - dead else 0) multBps BPS_DEN
  if premPos then
    let r := mag + base
    return (0, if r < cap then r else cap)
  else if base >= mag then
    let r := base - mag
    return (0, if r < cap then r else cap)
  else
    let r := mag - base
    return (1, if r < cap then r else cap)

/-- Op 3 (`Crank`): permissionless; mode 1 only; refused while halted. Price from the pinned
    source (Toly's parser, optional Toly EWMA), clamped by Toly's `computeCrankStep` with
    `fundBps = 0`; funding from Core's premium; one CPI into Core Op 4 signed by `["frly", cfg]`.
    Accounts (5): `0. cfg (W)`, `1. mkt (W)`, `2. source`, `3. relayPda`, `4. percProg`. Ix data: `[3]`. -/
def handleCrank (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 5) Err.notEnoughAccountKeys
  let mkt      ← AccountView.nextCursor cfg
  let source   ← AccountView.nextCursor mkt
  let relayPda ← AccountView.nextCursor source
  let percProg ← AccountView.nextCursor relayPda
  requireNonDup cfg; requireNonDup mkt; requireNonDup source; requireNonDup relayPda
  requireNonDup percProg
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable mkt) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  SolanaM.require ((← loadU8 cData CfgOff.mode) == 1) RErr.wrongMode
  SolanaM.require ((← loadU8 cData CfgOff.halt) == 0) RErr.halted   -- R1 for the oracleAuth class
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) RErr.progMismatch
  requireKeyEq (AccountView.keyPtr mkt) (cData + CfgOff.market) RErr.marketMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  -- same Core market instance as at init, and its birth-frozen oracleAuth is our PDA
  SolanaM.require ((← loadU64 mData MktOff.marketId) == (← loadU64 cData CfgOff.marketId)) RErr.marketMismatch
  SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_ACTIVE) RErr.notActive
  SolanaM.require (!(← AccountView.isSigner relayPda)) RErr.badPda
  verifyPda3 TAG_FRLY (AccountView.keyPtr cfg) (← loadU8 cData CfgOff.pdaBump) progId
    (AccountView.keyPtr relayPda) RErr.badPda
  requireKeyEq (mData + MktOff.oracleAuth) (AccountView.keyPtr relayPda) RErr.badPda

  let (curSlot, curTs) ← getClock
  -- price: Toly's parser (stale => fails here, so no CPI and Core ages) + confidence gate + Toly's EWMA
  let (rawP, c) ← readSource cData source false curSlot curTs
  SolanaM.require (rawP > 0) RErr.badSource
  SolanaM.require (c <= (← mulDiv64 rawP (← loadU64 cData CfgOff.maxConfBps) BPS_DEN)) RErr.wideConf
  let target ← smoothSource cData rawP

  let oldP     ← loadU64 mData MktOff.markPrice
  let lastSlot ← loadU64 mData MktOff.lastOracleSlot
  let oiL ← loadU64 mData MktOff.oiLong
  let oiS ← loadU64 mData MktOff.oiShort
  let rL  ← loadU64 mData MktOff.rawBasisLong
  let rS  ← loadU64 mData MktOff.rawBasisShort
  let isEmpty := oiL == 0 && oiS == 0 && rL == 0 && rS == 0
  let rawMaxMove ← loadU64 mData MktOff.maxMoveBps
  let fundingCfg ← loadU64 mData MktOff.fundingCfg
  -- Toly's verified clamped step; `fundBps = 0` returns `(np, 0, 0)` (OA:669 needs `fundBps > 0`).
  let (np, _, _) ← OracleAdapter.computeCrankStep oldP target rawMaxMove 0 0 curSlot lastSlot isEmpty
  let dt := if curSlot > lastSlot then curSlot - lastSlot else 0

  -- Core's exact `fundCap` (SimpleOps.lean:217-229) from the same inputs Core will use.
  let effMaxMove :=
    if curSlot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
  let maxAllowed ← mulDiv64 oldP effMaxMove BPS_DEN
  let diff := if np >= oldP then np - oldP else oldP - np
  let remBudget := if maxAllowed >= diff then maxAllowed - diff else 0
  let maxFundE6 := ((fundingCfg >>> 32) &&& 0xFFFF) * 100
  let dtCap := if dt < SLOTS_PER_8H * 10 then dt else SLOTS_PER_8H * 10
  let pCap ← if dtCap == 0 then pure 0 else mulDiv64 oldP (maxFundE6 * dtCap) (POS_SCALE * SLOTS_PER_8H)
  let maxFundDelta := if remBudget == 0 then 0 else pCap
  let fundCap := if maxFundDelta < remBudget then maxFundDelta else remBudget

  -- funding rate from Core's premium EWMA (read BEFORE the CPI; charged at its decay-average over `dt`), amount, direction
  let prem ← loadU64 mData MktOff.premiumEwma
  let (rSign, rate) ← relayRateU64 prem fundingCfg (← loadU64 cData CfgOff.multBps) dt
  let due := !(isEmpty || fundingCfg == 0 || rate == 0 || dtCap == 0)
  -- fix #1: carry the unpaid remainder. The carry only applies in the direction it was accrued in; an empty / unfunded /
  -- zero-rate crank clears it. Accrual numerator `oldP * rate * dtCap` is split exactly: `whole0 = ⌊·/DEN⌋`, `accRem` = the
  -- exact wrapping remainder (< DEN < 2^64, same trick as `mulDiv64Ceil`), then the carry is folded in (`carry_split_eq`).
  let carryIn0 ← loadU64 cData CfgOff.fundCarry
  let carryDir ← loadU8 cData CfgOff.carrySign
  let carryIn := if due && carryDir == rSign && carryIn0 < FUND_DEN then carryIn0 else 0
  let x := rate * dtCap
  let whole0 ← if due then mulDiv64 oldP x FUND_DEN else pure 0
  let accRem := if due then oldP * x - whole0 * FUND_DEN else 0
  let tot := carryIn + accRem
  let bump : UInt64 := if tot >= FUND_DEN then 1 else 0
  let whole := whole0 + bump
  let frac := tot - bump * FUND_DEN
  let fundE6 := if whole < fundCap then whole else fundCap
  let carryOut : UInt64 := if due then (if whole <= fundCap then frac else FUND_DEN - 1) else 0
  let fundSign : UInt8 := if fundE6 == 0 then 0 else rSign

  -- crank gate (`gateRefuses`): an unchanged-price crank before `minFundDt` is refused (reviewed behaviour); a price-moving
  -- one is refused before `minFundDt` only if it would leave a whole unit unpaid because of Core's per-update cap.
  let minDt ← loadU64 cData CfgOff.minFundDt
  let capStarved := remBudget > 0 && pCap <= remBudget && pCap < whole
  SolanaM.require (!(dt < minDt && (np == oldP || capStarved))) RErr.tooSoon

  cpiUpdateOracle cfg mkt relayPda percProg np fundSign fundE6 (← loadU8 cData CfgOff.pdaBump)
  let cnt ← checkedAdd64 (← loadU64 cData CfgOff.crankCount) 1
  storeU64 cData CfgOff.crankCount cnt
  storeU64 cData CfgOff.fundCarry carryOut
  storeU8  cData CfgOff.carrySign rSign
  storeU64 cData CfgOff.cumFundE6 (← checkedAdd64 (← loadU64 cData CfgOff.cumFundE6) fundE6)
  log64 EVT_CRANK np fundSign.toUInt64 fundE6 cnt

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInitRelay input
  else if op == 1 then handlePush input
  else if op == 2 then handleSetHalt input
  else if op == 3 then handleCrank input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Companions.FeedRelay
