/-
  Companions.RiskController (v1)
  The v2.2 growth controller (dynamic, capital-derived leverage and capacity) and the LevGuard
  tighten-only overlay, re-implemented as a companion over UNMODIFIED Toly Core (`percolator-lean`
  d8dee78). Spec: ~/orch-lab/kb/lean/specs/risk-v22.md.

  Why a companion can enforce it (Core facts, d8dee78):
  - A portfolio's `owner` is written once by Op 5 (`Core/SimpleOps.lean:261-269`) and never changed.
    This program creates the LP portfolio with `owner = rcPda`, so only this program can sign for it.
  - Op 11 `Trade` needs BOTH owners' signatures (`Core/TradeAndLiqOps.lean:123-147`), and Op 23 needs
    `lpPfl.matcherCtx != 0` (`TradeAndLiqOps.lean:690-691`); the LP never binds a matcher, so every fill
    against the LP goes through `Trade` below.
  - After the Op 11 CPI returns, the Core accounts hold the post-fill state, so the v2.2 gate runs where
    Rust ran it: after the fill (ours-prog `v16_program.rs:50889`), and a refusal reverts the whole tx.
  - Core Op 11 also lets ANY two users trade P2P (no RC). So the LP side is bounded on EVERY RC fill
    (`lpGrowOk`: a fill that grows |LP| must end with |LP| ≤ N = λ·C/P on an ACTIVE market), not only on
    risk-increasing takers (council lean-risk-r1 #1).

  Instructions (1-byte opcode):
  0 InitRisk  `[rcfg(W,S fresh 464 B), payer(S), percProg, dex(W), mkt, lpPfl(W fresh Core pfl), rcPda]`
  1 Trade     `[rcfg(W), percProg, dex(W), mkt(W), lpPfl(W), rcPda, takerPfl(W), takerOwner(S), +≤8 markets]`
              data `[1, takerBuys u8, pad6, qty u64 @8, limitPx u64 @16]`
  2 Crank     `[rcfg(W), mkt, lpPfl]` (permissionless: stress + ratchet)
  3 Report    `[rcfg(W), riskKey(S)]` data `[3, pad7, lCapX100 @8, nMultBps @16, attestedDepth @24]`
  4 SetDials  `[rcfg(W), riskAuth(S)]` data `[4, pad7, lambda @8, kink @16, utilMax @24, thr0..2 @32.., lev1..3 @56..]`
  5 LpWithdraw `[rcfg, percProg, dex(W), lpPfl(W), rcPda, lpAuth(S), destTok(W), mint, vaultPda(W), tokProg, mkt]`
              data `[5, pad7, amount @8]`; Core Op 7 then the OI lock.
-/
import LeanSVM
import Percolator.Layout
import Percolator.Core.Kernels

namespace Companions.Variants.RcNoGate

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

def MAGIC_RCFG : UInt32 := 0x43524C50 -- "PLRC"
def TAG_RC     : UInt32 := 0x63726c70 -- "plrc"
def EVT_INIT   : UInt64 := 151
def EVT_FILL   : UInt64 := 152
def EVT_CRANK  : UInt64 := 153
def EVT_REPORT : UInt64 := 154
def EVT_DIALS  : UInt64 := 155
def EVT_LPWD   : UInt64 := 156

-- Error band 1020-1039 (specs/README.md, risk-v22.md).
namespace RErr
  def progMismatch   : UInt64 := 1020
  def bindMismatch   : UInt64 := 1021 -- dex/market/lpPfl/marketId differ from the cfg
  def badPda         : UInt64 := 1022
  def badParams      : UInt64 := 1023 -- dial / tier / fee validation
  def capacityFull   : UInt64 := 1024 -- users OI on the taker's side would exceed N (GrowthCapacityFull)
  def leverage       : UInt64 := 1025 -- taker below the dynamic IM (GrowthLeverageExceeded)
  def tooYoung       : UInt64 := 1026 -- LevGuard age gate (no opens before t0 + minAge)
  def limitPrice     : UInt64 := 1027
  def unauthorized   : UInt64 := 1028 -- risk key / risk authority / lp authority
  def oiLock         : UInt64 := 1029 -- LP withdrawal would strand open capacity
  def birthMismatch  : UInt64 := 1030
  def lpCapacity     : UInt64 := 1031 -- an RC fill would grow |LP| past N = λ·C/P, or grow it off an ACTIVE market
end RErr

/-! ### Exact byte offsets: `RiskCfg` (464 B). All u64 fields 8-aligned. -/
namespace CfgOff
  def size          : UInt64 := 464
  def magic         : UInt64 := 0    -- u32 "PLRC"
  def bump          : UInt64 := 4    -- u8 bump of rcPda = PDA["plrc", rcfg, bump]
  def venueMode     : UInt64 := 5    -- u8: 0 = book tier only, 1 = venue (attested) tier required
  def attMaxTier    : UInt64 := 6    -- u8: attested venue tier cap (v2.2 ATTESTED_MAX_TIER_DEFAULT = 1)
  def version       : UInt64 := 7    -- u8 = 1
  def percProg      : UInt64 := 8
  def dex           : UInt64 := 40
  def market        : UInt64 := 72
  def lpPfl         : UInt64 := 104
  def riskAuth      : UInt64 := 136  -- dial setter (zero = frozen)
  def lpAuth        : UInt64 := 168  -- LP withdrawal authority (LongTailVault PDA / Squads)
  def riskKey       : UInt64 := 200  -- LevGuard report key (zero = no reports)
  def marketId      : UInt64 := 232
  def lambdaBps     : UInt64 := 240
  def kinkBps       : UInt64 := 248
  def utilMaxBps    : UInt64 := 256
  def spreadBps     : UInt64 := 264
  def lLaunch       : UInt64 := 272  -- x100
  def lTier         : UInt64 := 280  -- x100 = floor(1e6 / mkt.imBps)
  def thr0          : UInt64 := 288  -- tier thresholds, collateral atoms
  def thr1          : UInt64 := 296
  def thr2          : UInt64 := 304
  def lev1          : UInt64 := 312  -- tier leverage x100 (tier 0 = lLaunch)
  def lev2          : UInt64 := 320
  def lev3          : UInt64 := 328
  def epochSlots    : UInt64 := 336  -- ratchet epoch (v2.2 RATCHET_EPOCH_SLOTS = 9000)
  def minAgeSlots   : UInt64 := 344  -- LevGuard age gate (v2.2: 6 h = 54000)
  def t0Slot        : UInt64 := 352
  def ceilX100      : UInt64 := 360  -- stored ratcheted ceiling
  def ceilSlot      : UInt64 := 368
  def badDebtSeen   : UInt64 := 376  -- last seen mkt.cumBadDebtPaid
  def badDebtSlot   : UInt64 := 384  -- slot it last advanced (0 = never)
  def repLCap       : UInt64 := 392
  def repNMult      : UInt64 := 400
  def repDepth      : UInt64 := 408
  def repSlot       : UInt64 := 416  -- 0 = no report
  def reportTtl     : UInt64 := 424
  def nFloorAtoms   : UInt64 := 432  -- LevGuard N_floor ($200 in collateral atoms)
  def fills         : UInt64 := 440
  def lastStress    : UInt64 := 448
  def lastTarget    : UInt64 := 456
end CfgOff

theorem rc_layout_sizes_valid :
    CfgOff.lastTarget + 8 = CfgOff.size ∧ CfgOff.size % 8 == 0 ∧
    CfgOff.percProg + 32 = CfgOff.dex ∧ CfgOff.dex + 32 = CfgOff.market ∧
    CfgOff.market + 32 = CfgOff.lpPfl ∧ CfgOff.lpPfl + 32 = CfgOff.riskAuth ∧
    CfgOff.riskAuth + 32 = CfgOff.lpAuth ∧ CfgOff.lpAuth + 32 = CfgOff.riskKey ∧
    CfgOff.riskKey + 32 = CfgOff.marketId := by
  decide

/-! ## Pure model of the v2.2 growth controller (Nat; mirrors the runtime functions below 1:1)
  Rust references: ours-prog 43363b4a `growth_v19.rs` (G), `lev_guard_v22.rs` (LG). -/

def BPS : Nat := 10000
def MAXL : Nat := 65535
/-- Saturation of `N` (units at E6). Core's `MAX_OI` is 1e13, so a capacity of 1e18 is never binding;
    the cap only keeps `N` inside u64 at tiny marks (council lean-risk-r1 #3). -/
def NCAP_MAX_N : Nat := 1000000000000000000
/-- Above this `N` the utilisation ratio is evaluated on `(users, N)` divided by a common factor so that
    `users·1e4`, `kink·N` and `N·(1e4−kink)` stay below `1e19 < 2^64` (council lean-risk-r1 #3). -/
def NSCALE_N : Nat := 1000000000000000

/-- `N = min(⌊⌊C·λ/1e4⌋·1e6/price⌋, 1e18)` (G:252 `n_cap_q`, evaluated as two floors so it fits u64; never
    larger than G's). -/
def nCapN (c lam price : Nat) : Nat := if price = 0 then 0 else min ((c * lam / BPS) * 1000000 / price) NCAP_MAX_N

/-- `(min(users, n), n)`, divided by `s = ⌊n/1e15⌋ + 1` when `n > 1e15`. -/
def scaleUN (users n : Nat) : Nat × Nat :=
  if n ≤ NSCALE_N then (min users n, n)
  else (min users n / (n / NSCALE_N + 1), n / (n / NSCALE_N + 1))

/-- `base = max(⌈1e6/L⌉, engineImr)` (G:91 `ceiling_imr_bps`). -/
def baseImrN (engineImr l : Nat) : Nat := max ((1000000 + l - 1) / l) engineImr

/-- Kinked dynamic IMR (G:292-321). Caller guarantees `0 < n`, `users ≤ n`, `kink < 1e4`, `base ≤ 1e4`. -/
def dynImrN (users n base kink : Nat) : Nat :=
  if users * BPS ≤ kink * n then base
  else if base + ((BPS - base) * (users * BPS - kink * n) + n * (BPS - kink) - 1) / (n * (BPS - kink)) < BPS
  then base + ((BPS - base) * (users * BPS - kink * n) + n * (BPS - kink) - 1) / (n * (BPS - kink))
  else BPS

/-- Ratchet (G:204-240): rise at most +100 per epoch towards the target, fall to it at once. -/
def ratchetN (prev prevSlot target now epoch : Nat) : Nat × Nat :=
  if target = prev then (prev, prevSlot)
  else if target < prev then (target, now)
  else if prevSlot + epoch ≤ now then (min (prev + 100) target, now)
  else (prev, prevSlot)

/-- Target ceiling (G:2549 `target_ceiling_x100`): launch if not graduated or stress ≥ 3. -/
def targetN (grad : Bool) (stress launch lTier signal scap : Nat) : Nat :=
  if !grad || 3 ≤ stress then min launch lTier
  else min (max (min launch lTier) (min signal scap)) lTier

/-- Utilisation fee (G:696): 0 up to the kink, then linear to `max` at full use. -/
def utilFeeN (users n kink maxFee : Nat) : Nat :=
  if n = 0 ∨ users * BPS ≤ kink * n ∨ maxFee = 0 then 0
  else min ((maxFee * (users * BPS - kink * n) + n * (BPS - kink) - 1) / (n * (BPS - kink))) maxFee

/-- Risk-increasing taker fill (G:323): `after ≠ 0 ∧ (before = 0 ∨ flip ∨ |after| > |before|)`.
    Positions as (isLong, magnitude). -/
def riskIncN (bLong : Bool) (bMag : Nat) (aLong : Bool) (aMag : Nat) : Bool :=
  aMag != 0 && (bMag == 0 || bLong != aLong || bMag < aMag)

/-- Capacity part of the gate (G:455-491): admitted iff `0 < n ∧ users ≤ n`. -/
def capOkN (users n : Nat) : Bool := 0 < n && users ≤ n

theorem nCap_mono_capital (c1 c2 lam price : Nat) (h : c1 ≤ c2) :
    nCapN c1 lam price ≤ nCapN c2 lam price := by
  unfold nCapN
  split
  · exact Nat.le_refl _
  · have hx : (c1 * lam / BPS) * 1000000 / price ≤ (c2 * lam / BPS) * 1000000 / price := by
      apply Nat.div_le_div_right
      apply Nat.mul_le_mul_right
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul_right _ h
    omega

theorem nCap_le_max (c lam price : Nat) : nCapN c lam price ≤ NCAP_MAX_N := by
  unfold nCapN; split <;> omega

/-- The scaled pair keeps `users ≤ n ≤ 1e15`, so every product in `dynImr`/`utilFee` is `≤ 1e19 < 2^64`
    (the runtime `checkedMul64` there can no longer fail; council lean-risk-r1 #3). -/
theorem scaleUN_bounds (users n : Nat) :
    (scaleUN users n).1 ≤ (scaleUN users n).2 ∧ (scaleUN users n).2 ≤ NSCALE_N := by
  unfold scaleUN
  split
  · constructor
    · exact Nat.min_le_right _ _
    · assumption
  · rename_i hn
    have hs : 0 < n / NSCALE_N + 1 := Nat.succ_pos _
    constructor
    · exact Nat.div_le_div_right (Nat.min_le_right _ _)
    · have : n / (n / NSCALE_N + 1) < NSCALE_N := by
        rw [Nat.div_lt_iff_lt_mul hs]
        unfold NSCALE_N at *
        omega
      omega

theorem scaleUN_pos (users n : Nat) (h : 0 < n) : 0 < (scaleUN users n).2 := by
  unfold scaleUN
  split
  · exact h
  · rename_i hn
    apply Nat.div_pos _ (Nat.succ_pos _)
    unfold NSCALE_N at *
    omega

theorem scaleUN_small (users n : Nat) (hn : n ≤ NSCALE_N) (hu : users ≤ n) : scaleUN users n = (users, n) := by
  unfold scaleUN
  rw [if_pos hn, Nat.min_eq_left hu]

/-- No-overflow witness for the three u64 products of the runtime `dynImr` / `utilFee`. -/
theorem scaled_products_fit (users n kink : Nat) (hk : kink < BPS) :
    (scaleUN users n).1 * BPS < 2 ^ 64 ∧ kink * (scaleUN users n).2 < 2 ^ 64 ∧
    (scaleUN users n).2 * (BPS - kink) < 2 ^ 64 := by
  have ⟨h1, h2⟩ := scaleUN_bounds users n
  unfold NSCALE_N at h2
  unfold BPS at *
  refine ⟨?_, ?_, ?_⟩
  · have := Nat.mul_le_mul_right 10000 (Nat.le_trans h1 h2); omega
  · have := Nat.mul_le_mul (Nat.le_of_lt hk) h2; omega
  · have := Nat.mul_le_mul h2 (Nat.sub_le 10000 kink); omega

/-- The ceiling never makes the requirement looser than Core's birth IMR (Kani `t1_ceiling_never_looser`). -/
theorem baseImr_ge_engine (engineImr l : Nat) : engineImr ≤ baseImrN engineImr l :=
  Nat.le_max_right _ _

theorem dynImr_ge_base (users n base kink : Nat) (hb : base ≤ BPS) :
    base ≤ dynImrN users n base kink := by
  unfold dynImrN
  by_cases h1 : users * BPS ≤ kink * n
  · simp [h1]
  · rw [if_neg h1]
    split
    · exact Nat.le_add_right _ _
    · exact hb

theorem dynImr_le_max (users n base kink : Nat) (hb : base ≤ BPS) :
    dynImrN users n base kink ≤ BPS := by
  unfold dynImrN
  by_cases h1 : users * BPS ≤ kink * n
  · rw [if_pos h1]; exact hb
  · rw [if_neg h1]
    split
    · rename_i h2; exact Nat.le_of_lt h2
    · exact Nat.le_refl _

/-- Below the kink the dynamic IMR is exactly the base (G:303). -/
theorem dynImr_below_kink (users n base kink : Nat) (h : users * BPS ≤ kink * n) :
    dynImrN users n base kink = base := by
  unfold dynImrN; rw [if_pos h]

/-- Ratchet: a rise is at most +100 (one x) per step (Kani `t6_ratchet_single_step`). -/
theorem ratchet_step_le (prev prevSlot target now epoch : Nat) :
    (ratchetN prev prevSlot target now epoch).1 ≤ prev + 100 := by
  unfold ratchetN
  by_cases h1 : target = prev
  · rw [if_pos h1]; exact Nat.le_add_right _ _
  · rw [if_neg h1]
    by_cases h2 : target < prev
    · rw [if_pos h2]; exact Nat.le_trans (Nat.le_of_lt h2) (Nat.le_add_right _ _)
    · rw [if_neg h2]
      by_cases h3 : prevSlot + epoch ≤ now
      · rw [if_pos h3]; exact Nat.min_le_left _ _
      · rw [if_neg h3]; exact Nat.le_add_right _ _

/-- Ratchet: a lower target binds at once (G:204 "falls at once"). -/
theorem ratchet_falls_at_once (prev prevSlot target now epoch : Nat) (h : target < prev) :
    (ratchetN prev prevSlot target now epoch).1 = target := by
  unfold ratchetN
  have h1 : ¬ target = prev := Nat.ne_of_lt h
  rw [if_neg h1, if_pos h]

/-- Ratchet: when rising it never overshoots the target. -/
theorem ratchet_le_target_rising (prev prevSlot target now epoch : Nat) (h : prev ≤ target) :
    (ratchetN prev prevSlot target now epoch).1 ≤ target := by
  unfold ratchetN
  by_cases h1 : target = prev
  · rw [if_pos h1]; exact h
  · rw [if_neg h1]
    have h2 : ¬ target < prev := Nat.not_lt.mpr h
    rw [if_neg h2]
    by_cases h3 : prevSlot + epoch ≤ now
    · rw [if_pos h3]; exact Nat.min_le_right _ _
    · rw [if_neg h3]; exact h

/-- In force = min(stored, live target) is never above the live target (G:2585). -/
theorem inForce_le_target (stored target : Nat) : min stored target ≤ target := Nat.min_le_right _ _

/-- Target never exceeds the market ceiling `L_tier` (Kani `t6_ceiling_bounded`). -/
theorem target_le_tier (grad : Bool) (stress launch lTier signal scap : Nat) :
    targetN grad stress launch lTier signal scap ≤ lTier := by
  unfold targetN
  split
  · exact Nat.min_le_right _ _
  · exact Nat.min_le_right _ _

/-- Stress ≥ 3 pins the target to launch leverage. -/
theorem target_stress3 (grad : Bool) (stress launch lTier signal scap : Nat) (h : 3 ≤ stress) :
    targetN grad stress launch lTier signal scap = min launch lTier := by
  unfold targetN
  simp [h]

/-- A reducing / closing fill is never gated (Kani `t3_reductions_always_pass`). -/
theorem gate_reduce_allows (bLong : Bool) (bMag : Nat) (aMag : Nat) (h : aMag ≤ bMag) :
    riskIncN bLong bMag bLong aMag = false := by
  unfold riskIncN
  by_cases ha : aMag = 0
  · simp [ha]
  · have : ¬ bMag < aMag := by omega
    have hb : ¬ bMag = 0 := by omega
    simp [this, hb]

/-- Admitted ⇒ users OI on the taker's side ≤ N (the capacity half of Kani `t5_capacity_invariant`).
    Model lemma (true by the definition of `capOkN`); it says nothing about the LP — see `lp_run_bound`. -/
theorem capacity_after_admit (users n : Nat) (h : capOkN users n = true) : users ≤ n := by
  unfold capOkN at h
  simp at h
  exact h.2

/-- Pure arithmetic: `|uS − uL| ≤ max(uL, uS)`. It bounds `|LP|` only when the LP is the ONLY counterparty
    of users' net flow (v2.2's exclusivity). Over Lean Core P2P OI breaks that premise (council lean-risk-r1
    #1/#4); the deployed LP bound is `lpGrowOk` / `lp_run_bound`. -/
theorem lp_abs_le_max_users (uL uS : Nat) : (uS - uL) + (uL - uS) ≤ max uL uS := by
  omega

theorem utilFee_le_max (users n kink maxFee : Nat) : utilFeeN users n kink maxFee ≤ maxFee := by
  unfold utilFeeN
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_right _ _

/-! ### LP-side bound (council lean-risk-r1 #1)
  Every RC fill, whatever the taker does (open, reduce, close, flip), is admitted on the LP side iff it does
  not grow `|LP|`, or it leaves `|LP| ≤ N = λ·C/P` on an ACTIVE market. The runtime calls exactly `lpGrowOk`
  (UInt64) below, so the theorems about it are about the deployed decision, not a model of it. -/

/-- The runtime LP-side decision (used verbatim by `postFillGate`). -/
def lpGrowOk (lbM laM n : UInt64) (active : Bool) : Bool := laM <= lbM || (active && laM <= n)

def lpGrowOkN (lbM laM n : Nat) (active : Bool) : Bool := decide (laM ≤ lbM) || (active && decide (laM ≤ n))

theorem lpGrowOk_toNat (lbM laM n : UInt64) (active : Bool) :
    lpGrowOk lbM laM n active = lpGrowOkN lbM.toNat laM.toNat n.toNat active := by
  unfold lpGrowOk lpGrowOkN
  simp [UInt64.le_iff_toNat_le]

/-- An admitted fill that grows `|LP|` leaves `|LP| ≤ N` on an ACTIVE market. -/
theorem lpGrow_admit_bound (lbM laM n : UInt64) (active : Bool) (h : lpGrowOk lbM laM n active = true)
    (hg : lbM < laM) : laM ≤ n ∧ active = true := by
  unfold lpGrowOk at h
  have hnot : ¬ laM ≤ lbM := UInt64.not_le.mpr hg
  simp [hnot] at h
  exact ⟨h.2, h.1⟩

/-- Chained RC fills on the LP: each step is `(|LP| after, N at that fill, market ACTIVE)`; `none` = some step
    refused (the whole tx reverts, state unchanged). -/
def lpRun (start : Nat) : List (Nat × Nat × Bool) → Option Nat
  | [] => some start
  | (la, n, act) :: rest => if lpGrowOkN start la n act then lpRun la rest else none

/-- After ANY sequence of admitted RC fills, `|LP| ≤ max(|LP| at the start, N at each fill)`: with
    `B ≥ N_i` for every fill, `|LP|` ends `≤ B`. Moves of `|LP|` that are not RC fills (Core ADL, liquidation
    of the LP, deposits/losses changing `C`) are outside this statement (spec §2.6). -/
theorem lp_run_bound (B : Nat) : ∀ (fills : List (Nat × Nat × Bool)) (start r : Nat),
    start ≤ B → (∀ f ∈ fills, f.2.1 ≤ B) → lpRun start fills = some r → r ≤ B
  | [], start, r, hs, _, h => by
      simp [lpRun] at h; omega
  | (la, n, act) :: rest, start, r, hs, hn, h => by
      simp only [lpRun] at h
      split at h
      · rename_i hok
        have hnB : n ≤ B := hn (la, n, act) (List.mem_cons_self ..)
        have hla : la ≤ B := by
          unfold lpGrowOkN at hok
          by_cases h1 : la ≤ start
          · omega
          · simp [h1] at hok; omega
        exact lp_run_bound B rest la r hla (fun f hf => hn f (List.mem_cons_of_mem _ hf)) h
      · simp at h

/-! ### Runtime helpers -/

def requireNonDup (acc : AccountView) : SolanaM Unit :=
  AccountView.requireNonDup acc PErr.aliasedAccounts

def writeRcSeeds (sbuf : Ptr) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 TAG_RC
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf;       storeU64 seedsArr 8  4
  storeU64 seedsArr 16 cfgKeyPtr;  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4); storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  return signersArr

/-- `SHA-256(tag4 ‖ key ‖ bump ‖ prog ‖ "ProgramDerivedAddress") == *expectPtr` (RM:524-544 style). -/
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

def checkCfg (rcfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr rcfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen rcfg) == CfgOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr rcfg) CfgOff.magic) == MAGIC_RCFG) PErr.invalidMagic

/-- Core accounts bound in the cfg: owner == percProg, size, magic, key == cfg field. -/
def checkBoundMkt (mkt : AccountView) (cData : Ptr) : SolanaM Unit := do
  requireKeyEq (AccountView.ownerPtr mkt) (cData + CfgOff.percProg) RErr.progMismatch
  SolanaM.require ((← AccountView.dataLen mkt) == Market.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr mkt) 0) == MAGIC_MARKET) PErr.invalidMagic
  requireKeyEq (AccountView.keyPtr mkt) (cData + CfgOff.market) RErr.bindMismatch
  SolanaM.require ((← Market.get_marketId (AccountView.dataPtr mkt)) == (← loadU64 cData CfgOff.marketId))
    RErr.bindMismatch

def checkBoundLp (lpPfl : AccountView) (cData : Ptr) : SolanaM Unit := do
  requireKeyEq (AccountView.ownerPtr lpPfl) (cData + CfgOff.percProg) RErr.progMismatch
  SolanaM.require ((← AccountView.dataLen lpPfl) == PflOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr lpPfl) 0) == MAGIC_PORTFOLIO) PErr.invalidMagic
  requireKeyEq (AccountView.keyPtr lpPfl) (cData + CfgOff.lpPfl) RErr.bindMismatch

def ceilDiv (a b : UInt64) : UInt64 := (a + b - 1) / b

def NCAP_MAX : UInt64 := 1000000000000000000
def NSCALE : UInt64 := 1000000000000000

/-- Runtime `nCapN` (u64, 128-bit intermediates; saturates at 1e18 instead of failing at tiny marks:
    `x/price ≥ 1e12` ⇔ `⌊x·1e6/price⌋ ≥ 1e18`, otherwise the quotient is `< 1e18 + 1e6`). -/
def nCap (c lam price : UInt64) : SolanaM UInt64 := do
  if price == 0 then return 0
  let x ← mulDiv64 c lam BPS_DEN
  if x / price >= 1000000000000 then return NCAP_MAX
  let v ← mulDiv64 x POS_SCALE price
  return (if v < NCAP_MAX then v else NCAP_MAX)

/-- Runtime `scaleUN`. -/
def scaleU (users n : UInt64) : UInt64 × UInt64 :=
  let u := if users < n then users else n
  if n <= NSCALE then (u, n)
  else
    let s := n / NSCALE + 1
    (u / s, n / s)

/-- Runtime `baseImrN`; `l ≥ 100` is a cfg invariant. -/
def baseImr (engineImr l : UInt64) : UInt64 :=
  let x := ceilDiv 1000000 l
  if x < engineImr then engineImr else x

/-- Runtime `dynImrN` on the scaled pair (caller: `0 < n`, `kink < 1e4`, `base ≤ 1e4`). -/
def dynImr (users0 n0 base kink : UInt64) : SolanaM UInt64 := do
  let (users, n) := scaleU users0 n0
  let lhs ← checkedMul64 users BPS_DEN
  let rhs ← checkedMul64 kink n
  if lhs <= rhs then return base
  let den ← checkedMul64 n (BPS_DEN - kink)
  let extra ← mulDiv64Ceil (BPS_DEN - base) (lhs - rhs) den
  let v ← checkedAdd64 base extra
  return (if v < BPS_DEN then v else BPS_DEN)

/-- Runtime `utilFeeN` on the scaled pair (`users ≥ n` gives `maxFee` either way). -/
def utilFee (users0 n0 kink maxFee : UInt64) : SolanaM UInt64 := do
  if n0 == 0 || maxFee == 0 then return 0
  let (users, n) := scaleU users0 n0
  let lhs ← checkedMul64 users BPS_DEN
  let rhs ← checkedMul64 kink n
  if lhs <= rhs then return 0
  let den ← checkedMul64 n (BPS_DEN - kink)
  let f ← mulDiv64Ceil maxFee (lhs - rhs) den
  return (if f < maxFee then f else maxFee)

def tierOf (d t0 t1 t2 : UInt64) : UInt64 :=
  if d == 0 then 0 else if d >= t2 then 3 else if d >= t1 then 2 else if d >= t0 then 1 else 0

def tableAt (tier launch l1 l2 l3 : UInt64) : UInt64 :=
  if tier == 0 then launch else if tier == 1 then l1 else if tier == 2 then l2 else l3

def targetCeil (grad : Bool) (stress launch lTier signal scap : UInt64) : UInt64 :=
  let launch' := if launch < lTier then launch else lTier
  if !grad || stress >= 3 then launch'
  else
    let s := if signal < scap then signal else scap
    let up := if launch' < s then s else launch'
    if up < lTier then up else lTier

/-- Signed effective position of `pflData` on market `mid`: `(isLong, |eff|)` with Core's own
    `effQtyCeil` (K:238-244) against the live market sides. Flat / absent = `(false, 0)`. -/
def legPos (pflData mData mid : UInt64) : SolanaM (Bool × UInt64) := do
  let slot ← Core.Kernels.findLegLoop pflData mid 0
  if slot >= MAX_LEGS then return (false, 0)
  let lp := Core.Kernels.legPtrAt pflData slot
  let side ← Leg.get_side lp
  let rawB ← Leg.get_rawBasis lp
  if side == SIDE_FLAT || rawB == 0 then return (false, 0)
  let isLong := side == SIDE_LONG
  let oi  ← loadU64 mData (if isLong then Market.oiLongOff else Market.oiShortOff)
  let raw ← loadU64 mData (if isLong then Market.rawBasisLongOff else Market.rawBasisShortOff)
  let e ← Core.Kernels.effQtyCeil rawB oi raw
  return (isLong, e)

/-- Users' OI on a side = side effective OI minus the LP's own leg on that side (G:602). -/
def usersSide (mData : Ptr) (long : Bool) (lpLong : Bool) (lpMag : UInt64) : SolanaM UInt64 := do
  let oi ← if long then Market.get_oiLong mData else Market.get_oiShort mData
  if lpMag != 0 && lpLong == long then
    return (if oi >= lpMag then oi - lpMag else 0)
  return oi

/-- Stress level from Core state (spec §2.3 mapping of G:162-176). -/
def stressOf (cData mData : Ptr) (now : UInt64) : SolanaM UInt64 := do
  let st ← Market.get_status mData
  if st != STATUS_ACTIVE then return 3
  let aL ← Market.get_adlLong mData
  let aS ← Market.get_adlShort mData
  if aL < ADL_ONE || aS < ADL_ONE then return 2
  let bds ← loadU64 cData CfgOff.badDebtSlot
  let ep ← loadU64 cData CfgOff.epochSlots
  if bds != 0 && now < bds + ep then return 1
  return 0

/-- Record a bad-debt advance (`mkt.cumBadDebtPaid` changed) at `now` (stored as ≥ 1). -/
def noteBadDebt (cData mData : Ptr) (now : UInt64) : SolanaM Unit := do
  let cur ← Market.get_cumBadDebtPaid mData
  if cur != (← loadU64 cData CfgOff.badDebtSeen) then
    storeU64 cData CfgOff.badDebtSeen cur
    storeU64 cData CfgOff.badDebtSlot (if now == 0 then 1 else now)

def reportFresh (cData : Ptr) (now : UInt64) : SolanaM Bool := do
  let rs ← loadU64 cData CfgOff.repSlot
  if rs == 0 || now < rs then return false
  return now - rs <= (← loadU64 cData CfgOff.reportTtl)

/-- Live target ceiling (x100) from capital C, mark price and stress. -/
def liveTarget (cData mData : Ptr) (c now : UInt64) : SolanaM UInt64 := do
  let lam ← loadU64 cData CfgOff.lambdaBps
  let lamB := if lam < BPS_DEN then lam else BPS_DEN
  let bookDepth ← mulDiv64 c lamB BPS_DEN
  let t0 ← loadU64 cData CfgOff.thr0
  let t1 ← loadU64 cData CfgOff.thr1
  let t2 ← loadU64 cData CfgOff.thr2
  let bookTier := tierOf bookDepth t0 t1 t2
  let fresh ← reportFresh cData now
  let vm ← loadU8 cData CfgOff.venueMode
  let attMax := (← loadU8 cData CfgOff.attMaxTier).toUInt64
  let attTier := tierOf (← loadU64 cData CfgOff.repDepth) t0 t1 t2
  let venueTier : UInt64 :=
    if vm == 0 then 3 else if fresh then (if attTier < attMax then attTier else attMax) else 0
  let tier := if venueTier < bookTier then venueTier else bookTier
  let launch ← loadU64 cData CfgOff.lLaunch
  let lTier ← loadU64 cData CfgOff.lTier
  let l1 ← loadU64 cData CfgOff.lev1
  let l2 ← loadU64 cData CfgOff.lev2
  let l3 ← loadU64 cData CfgOff.lev3
  let signal := tableAt tier launch l1 l2 l3
  let stress ← stressOf cData mData now
  let scap : UInt64 :=
    if stress == 0 then 0xFFFF
    else if stress >= 3 then launch
    else tableAt (if tier >= stress then tier - stress else 0) launch l1 l2 l3
  return targetCeil (tier >= 1) stress launch lTier signal scap

/-- Ratchet touch (G:204): records the live target and moves the stored ceiling toward it. -/
def ratchetTouch (cData : Ptr) (target now : UInt64) : SolanaM Unit := do
  let prev ← loadU64 cData CfgOff.ceilX100
  let prevSlot ← loadU64 cData CfgOff.ceilSlot
  let ep ← loadU64 cData CfgOff.epochSlots
  storeU64 cData CfgOff.lastTarget target
  if target == prev then return ()
  if target < prev then
    storeU64 cData CfgOff.ceilX100 target
    storeU64 cData CfgOff.ceilSlot now
  else if prevSlot + ep <= now then
    storeU64 cData CfgOff.ceilX100 (if prev + 100 < target then prev + 100 else target)
    storeU64 cData CfgOff.ceilSlot now

/-- Leverage in force (x100): `min(stored, live target)`, then the LevGuard report cap
    `max(min(2x, L_tier), lCap)` (LG:222-274; floors only lift the overlay term). -/
def lInForce (cData : Ptr) (target now : UInt64) : SolanaM UInt64 := do
  let stored ← loadU64 cData CfgOff.ceilX100
  let l := if stored < target then stored else target
  if !(← reportFresh cData now) then return l
  let cap ← loadU64 cData CfgOff.repLCap
  if cap == 0 then return l
  let lTier ← loadU64 cData CfgOff.lTier
  let lFloor := if 200 < lTier then 200 else lTier
  let ov := if cap < lFloor then lFloor else cap
  return (if ov < l then ov else l)

/-- LevGuard size overlay `n_eff = min(N, max(⌊N·nMult/1e4⌋, min(N_floor, N)))` (LG:284-299). -/
def nEff (cData : Ptr) (n price now : UInt64) : SolanaM UInt64 := do
  if !(← reportFresh cData now) then return n
  let m ← loadU64 cData CfgOff.repNMult
  let scaled ← mulDiv64 n (if m < BPS_DEN then m else BPS_DEN) BPS_DEN
  let fl ← nCap (← loadU64 cData CfgOff.nFloorAtoms) BPS_DEN price
  let flN := if fl < n then fl else n
  let v := if scaled < flN then flN else scaled
  return (if v < n then v else n)

/-- LP conservative equity as Core counts it in its IM check (K:420-423): `capital + totalLockedMm`. -/
def lpEquity (lpData : Ptr) : SolanaM UInt64 := do
  checkedAdd64 (← PortfolioHeader.get_capital lpData) (← PortfolioHeader.get_totalLockedMm lpData)

/-! ### CPIs -/

/-- Core Op 5 `InitPortfolio` `[dex(W), pfl(W), owner = rcPda (S)]`, PDA-signed. -/
@[noinline] def cpiInitPortfolio (percProg dex pfl rcPda : AccountView)
    (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 336
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  let sbuf  := buf + 264
  storeU8 data 0 IxOp.initPortfolio
  writeMeta metas        dex   1 0
  writeMeta (metas + 16) pfl   1 0
  writeMeta (metas + 32) rcPda 0 1
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  pfl
  writeAccountInfo (infos + 112) rcPda
  writeInstruction buf (AccountView.keyPtr percProg) metas 3 data 1
  let signersArr ← writeRcSeeds sbuf cfgKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 3 signersArr 1
  SolanaM.require (rc == 0) rc

def appendTrailLoop (cur : AccountView) (metas infos : Ptr) (i nTrail : UInt64) : SolanaM Unit := do
  if _h : i < 16 then
    if i < nTrail then
      requireNonDup cur
      let wr ← AccountView.isWritable cur
      writeMeta (metas + i * 16) cur (if wr then 1 else 0) 0
      writeAccountInfo (infos + i * 56) cur
      if i + 1 < nTrail then
        let next ← AccountView.nextCursor cur
        appendTrailLoop next metas infos (i + 1) nTrail
termination_by (16 - i.toNat)
decreasing_by
  have hlt : i.toNat < 16 := UInt64.lt_iff_toNat_lt.mp _h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Core Op 11 `Trade` mode 4 `[dex(W), mkt(W), pflL(W), ownerL(S), pflS(W), ownerS(S), +markets]`,
    data `[11, 4, qty, execPx]` (18 B). One of the owners is rcPda (seeds), the other signed at top level. -/
@[noinline] def cpiTrade (percProg dex mkt pflL ownL pflS ownS : AccountView)
    (qty px : UInt64) (trailStart : AccountView) (nTrail : UInt64)
    (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  SolanaM.require (nTrail <= 8) RErr.badParams
  let buf ← stackAlloc 1728
  let metas := buf + 40
  let infos := buf + 392
  let data  := buf + 1624
  let sbuf  := buf + 1648
  storeU8  data 0 IxOp.trade
  storeU8  data 1 4
  storeU64 data 2 qty
  storeU64 data 10 px
  writeMeta metas        dex  1 0
  writeMeta (metas + 16) mkt  1 0
  writeMeta (metas + 32) pflL 1 0
  writeMeta (metas + 48) ownL 0 1
  writeMeta (metas + 64) pflS 1 0
  writeMeta (metas + 80) ownS 0 1
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  mkt
  writeAccountInfo (infos + 112) pflL
  writeAccountInfo (infos + 168) ownL
  writeAccountInfo (infos + 224) pflS
  writeAccountInfo (infos + 280) ownS
  if nTrail > 0 then
    appendTrailLoop trailStart (metas + 96) (infos + 336) 0 nTrail
  let nAccs := 6 + nTrail
  writeInstruction buf (AccountView.keyPtr percProg) metas nAccs data 18
  let signersArr ← writeRcSeeds sbuf cfgKeyPtr bump
  let rc ← sysInvokeSignedC buf infos nAccs signersArr 1
  SolanaM.require (rc == 0) rc

/-- Core Op 7 `WithdrawCollateral` `[dex(W), pfl(W), owner = rcPda (S), destTok(W), mint, vaultPda(W), tokProg, mkt]`. -/
@[noinline] def cpiWithdraw (percProg dex pfl rcPda destTok mint vaultPda tokProg mkt : AccountView)
    (amount : UInt64) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 816
  let metas := buf + 40
  let infos := buf + 168
  let data  := buf + 616
  let sbuf  := buf + 632
  storeU8  data 0 IxOp.withdrawCollateral
  storeU64 data 1 amount
  writeMeta metas         dex      1 0
  writeMeta (metas + 16)  pfl      1 0
  writeMeta (metas + 32)  rcPda    0 1
  writeMeta (metas + 48)  destTok  1 0
  writeMeta (metas + 64)  mint     0 0
  writeMeta (metas + 80)  vaultPda 1 0
  writeMeta (metas + 96)  tokProg  0 0
  writeMeta (metas + 112) mkt      0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  pfl
  writeAccountInfo (infos + 112) rcPda
  writeAccountInfo (infos + 168) destTok
  writeAccountInfo (infos + 224) mint
  writeAccountInfo (infos + 280) vaultPda
  writeAccountInfo (infos + 336) tokProg
  writeAccountInfo (infos + 392) mkt
  writeInstruction buf (AccountView.keyPtr percProg) metas 8 data 9
  let signersArr ← writeRcSeeds sbuf cfgKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 8 signersArr 1
  SolanaM.require (rc == 0) rc

/-! ### Dial validation (v2.2 `growth_dials_ok` G:828, `tier_config_ok` G:1807, fee fit G:759) -/

def dialsOk (lam kink util spread im mm launch lTier t0 t1 t2 l1 l2 l3 : UInt64) : Bool :=
  lam >= 1 && lam <= 100000 && kink < BPS_DEN && util <= 2000 &&
  im > mm && spread + util < im - mm &&
  launch >= 100 && launch <= lTier &&
  t0 >= 1 && t0 < t1 && t1 < t2 &&
  launch <= l1 && l1 <= l2 && l2 <= l3 && l3 <= lTier

/-! ### Handlers -/

/-- Op 0 `InitRisk`. Ix data (≥ 168 B):
    `[0, bump, venueMode, attMaxTier, pad4, lambda@8, kink@16, utilMax@24, spread@32, lLaunch@40,
      thr0@48, thr1@56, thr2@64, lev1@72, lev2@80, lev3@88, epochSlots@96, minAgeSlots@104,
      reportTtl@112, nFloorAtoms@120, riskAuth@128(32), lpAuth@160(32), riskKey@192(32)]` = 224 B. -/
def handleInit (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 7 && ix.len >= 224) Err.invalidInstructionData
  let payer    ← AccountView.nextCursor rcfg
  let percProg ← AccountView.nextCursor payer
  let dex      ← AccountView.nextCursor percProg
  let mkt      ← AccountView.nextCursor dex
  let lpPfl    ← AccountView.nextCursor mkt
  let rcPda    ← AccountView.nextCursor lpPfl
  requireNonDup rcfg; requireNonDup payer; requireNonDup percProg; requireNonDup dex
  requireNonDup mkt; requireNonDup lpPfl; requireNonDup rcPda
  SolanaM.require (← AccountView.isSigner rcfg) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr rcfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen rcfg) == CfgOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr rcfg) 0) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr percProg) progId)) RErr.progMismatch
  -- percProg must at least be a program; WHICH Core it is cannot be fixed on-chain (deployments differ), so
  -- clients check `cfg.percProg` against their Core id (client/risk.ts `assertCfgBound`; council #5).
  SolanaM.require (← AccountView.isExecutable percProg) RErr.progMismatch
  -- Core dex + market (genuine, same dex)
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen dex) == Dex.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr dex) 0) == MAGIC_DEX) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == Market.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData 0) == MAGIC_MARKET) PErr.invalidMagic
  requireKeyEq (mData + Market.dexOff) (AccountView.keyPtr dex) RErr.bindMismatch
  -- PDA
  let bump ← loadU8 ix.ptr 1
  SolanaM.require (!(← AccountView.isSigner rcPda)) RErr.badPda
  verifyPda3 TAG_RC (AccountView.keyPtr rcfg) bump progId (AccountView.keyPtr rcPda) RErr.badPda
  -- dials
  let im ← Market.get_imBps mData
  let mm ← Market.get_mmBps mData
  SolanaM.require (im > 0 && im <= BPS_DEN) RErr.badParams
  let lTier := 1000000 / im
  let lam ← loadU64 ix.ptr 8
  let kink ← loadU64 ix.ptr 16
  let util ← loadU64 ix.ptr 24
  let spread ← loadU64 ix.ptr 32
  let launch ← loadU64 ix.ptr 40
  let t0 ← loadU64 ix.ptr 48
  let t1 ← loadU64 ix.ptr 56
  let t2 ← loadU64 ix.ptr 64
  let l1 ← loadU64 ix.ptr 72
  let l2 ← loadU64 ix.ptr 80
  let l3 ← loadU64 ix.ptr 88
  let ep ← loadU64 ix.ptr 96
  let vm ← loadU8 ix.ptr 2
  let am ← loadU8 ix.ptr 3
  SolanaM.require (dialsOk lam kink util spread im mm launch lTier t0 t1 t2 l1 l2 l3) RErr.badParams
  SolanaM.require (ep >= 1 && ep <= 216000 && vm <= 1 && am <= 3) RErr.badParams
  -- a zero LP authority would lock the LP capital for good (council lean-risk-r1 #5)
  SolanaM.require (!(← Core.Kernels.pubkeyIsZero (ix.ptr + 160))) RErr.badParams
  -- LP portfolio: Core Op 5 with owner = rcPda
  cpiInitPortfolio percProg dex lpPfl rcPda (AccountView.keyPtr rcfg) bump
  let fData := AccountView.dataPtr lpPfl
  SolanaM.require ((← loadU32 fData 0) == MAGIC_PORTFOLIO) RErr.birthMismatch
  requireKeyEq (fData + PflOff.owner) (AccountView.keyPtr rcPda) RErr.birthMismatch
  let now ← Core.Kernels.getClockSlot
  let cData := AccountView.dataPtr rcfg
  zeroWords cData 0 (CfgOff.size >>> 3)
  storeU32 cData CfgOff.magic MAGIC_RCFG
  storeU8  cData CfgOff.bump bump
  storeU8  cData CfgOff.venueMode vm
  storeU8  cData CfgOff.attMaxTier am
  storeU8  cData CfgOff.version 1
  pubkeyCopy (cData + CfgOff.percProg) (AccountView.keyPtr percProg)
  pubkeyCopy (cData + CfgOff.dex)      (AccountView.keyPtr dex)
  pubkeyCopy (cData + CfgOff.market)   (AccountView.keyPtr mkt)
  pubkeyCopy (cData + CfgOff.lpPfl)    (AccountView.keyPtr lpPfl)
  pubkeyCopy (cData + CfgOff.riskAuth) (ix.ptr + 128)
  pubkeyCopy (cData + CfgOff.lpAuth)   (ix.ptr + 160)
  pubkeyCopy (cData + CfgOff.riskKey)  (ix.ptr + 192)
  storeU64 cData CfgOff.marketId (← Market.get_marketId mData)
  storeU64 cData CfgOff.lambdaBps lam
  storeU64 cData CfgOff.kinkBps kink
  storeU64 cData CfgOff.utilMaxBps util
  storeU64 cData CfgOff.spreadBps spread
  storeU64 cData CfgOff.lLaunch launch
  storeU64 cData CfgOff.lTier lTier
  storeU64 cData CfgOff.thr0 t0
  storeU64 cData CfgOff.thr1 t1
  storeU64 cData CfgOff.thr2 t2
  storeU64 cData CfgOff.lev1 l1
  storeU64 cData CfgOff.lev2 l2
  storeU64 cData CfgOff.lev3 l3
  storeU64 cData CfgOff.epochSlots ep
  storeU64 cData CfgOff.minAgeSlots (← loadU64 ix.ptr 104)
  storeU64 cData CfgOff.t0Slot now
  storeU64 cData CfgOff.ceilX100 launch
  storeU64 cData CfgOff.ceilSlot now
  storeU64 cData CfgOff.badDebtSeen (← Market.get_cumBadDebtPaid mData)
  storeU64 cData CfgOff.reportTtl (← loadU64 ix.ptr 112)
  storeU64 cData CfgOff.nFloorAtoms (← loadU64 ix.ptr 120)
  storeU64 cData CfgOff.lastTarget launch
  log64 EVT_INIT now lTier launch lam

/-- Post-fill gate. (1) LP side, EVERY fill whatever the taker does: a fill that grows `|LP|` must leave
    `|LP| ≤ N = λ·C/P` on an ACTIVE market (`lpGrowOk`; council lean-risk-r1 #1: a P2P-opened position closed
    into the LP is the v2.2 "F-7 dump" that exclusivity prevented in Rust, G:438-446). (2) Taker side, on a
    risk-increasing taker only (G:455-491, G:361; LG age gate). -/
@[noinline] def postFillGate (cData mData lpData takerData : Ptr) (mid now : UInt64)
    (tbL : Bool) (tbM : UInt64) (lbL : Bool) (lbM : UInt64) : SolanaM Unit := do
  let (laL, laM) ← legPos lpData mData mid
  let mark ← Market.get_markPrice mData
  let c ← lpEquity lpData
  let n0 ← nCap c (← loadU64 cData CfgOff.lambdaBps) mark
  let active := (← Market.get_status mData) == STATUS_ACTIVE
  SolanaM.require (lpGrowOk lbM laM n0 active) RErr.lpCapacity
  let (taL, taM) ← legPos takerData mData mid
  if true then return () -- (mutant: growth gate removed)
  if !(taM != 0 && (tbM == 0 || tbL != taL || tbM < taM)) then return ()
  -- LevGuard D-j: no opens before t0 + minAge
  SolanaM.require (now >= (← loadU64 cData CfgOff.t0Slot) + (← loadU64 cData CfgOff.minAgeSlots)) RErr.tooYoung
  let n ← nEff cData n0 mark now
  let users ← usersSide mData taL laL laM
  SolanaM.require (n > 0 && users <= n) RErr.capacityFull
  -- crowd: the LP's |position| after the taker's reducing part grows (G:332, G:586)
  -- lpMid magnitude: reduce -> lb + (tb - ta) toward ..., flip/open handled by sign algebra below
  let tReduce := tbM != 0 && taL == tbL && taM <= tbM
  let flip := tbM != 0 && taL != tbL
  -- signed values biased by 2^62 (|x| ≤ 1e16 here)
  let B : UInt64 := 0x4000000000000000
  let sb := if tbL then B + tbM else B - tbM
  let sa := if taL then B + taM else B - taM
  let lb := if lbL then B + lbM else B - lbM
  let la := if laL then B + laM else B - laM
  let mid' := if tReduce then lb + sb - sa else if flip then lb + sb - B else lb
  let absMid := if mid' >= B then mid' - B else B - mid'
  let absLa := if la >= B then la - B else B - la
  let crowd := absLa > absMid
  let target ← liveTarget cData mData c now
  let l ← lInForce cData target now
  let im ← Market.get_imBps mData
  let base := baseImr im l
  let kink ← loadU64 cData CfgOff.kinkBps
  let imr ← if crowd then dynImr users n base kink else pure base
  -- taker requirement: totalIm − leg.cachedIm + legIm(@imr) ≤ capital + totalLockedMm (G:361 with Core's totalIm)
  let slot ← Core.Kernels.findLegLoop takerData mid 0
  let lp := Core.Kernels.legPtrAt takerData slot
  let cachedIm ← Leg.get_cachedIm lp
  let oi  ← loadU64 mData (if taL then Market.oiLongOff else Market.oiShortOff)
  let raw ← loadU64 mData (if taL then Market.rawBasisLongOff else Market.rawBasisShortOff)
  let minMm ← Market.get_minMm mData
  let dyn0 ← Core.Kernels.computeMarginWithAdlFloor taM oi raw mark imr minMm
  let dyn := if dyn0 < cachedIm then cachedIm else dyn0
  let totIm ← PortfolioHeader.get_totalIm takerData
  let req ← checkedAdd64 (if totIm >= cachedIm then totIm - cachedIm else 0) dyn
  let eq ← checkedAdd64 (← PortfolioHeader.get_capital takerData) (← PortfolioHeader.get_totalLockedMm takerData)
  SolanaM.require (eq >= req) RErr.leverage
  log64 EVT_FILL imr users n l

/-- Op 1 `Trade`: taker vs the RC-owned LP. -/
def handleTrade (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 8 && n <= 16 && ix.len >= 24) Err.invalidInstructionData
  let percProg   ← AccountView.nextCursor rcfg
  let dex        ← AccountView.nextCursor percProg
  let mkt        ← AccountView.nextCursor dex
  let lpPfl      ← AccountView.nextCursor mkt
  let rcPda      ← AccountView.nextCursor lpPfl
  let takerPfl   ← AccountView.nextCursor rcPda
  let takerOwner ← AccountView.nextCursor takerPfl
  requireNonDup rcfg; requireNonDup percProg; requireNonDup dex; requireNonDup mkt
  requireNonDup lpPfl; requireNonDup rcPda; requireNonDup takerPfl; requireNonDup takerOwner
  checkCfg rcfg progId
  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData
  let cData := AccountView.dataPtr rcfg
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) RErr.progMismatch
  requireKeyEq (AccountView.keyPtr dex) (cData + CfgOff.dex) RErr.bindMismatch
  checkBoundMkt mkt cData
  checkBoundLp lpPfl cData
  SolanaM.require (!(← AccountView.isSigner rcPda)) RErr.badPda
  verifyPda3 TAG_RC (AccountView.keyPtr rcfg) (← loadU8 cData CfgOff.bump) progId (AccountView.keyPtr rcPda) RErr.badPda
  SolanaM.require (← AccountView.isSigner takerOwner) Err.missingRequiredSignature
  requireKeyEq (AccountView.ownerPtr takerPfl) (cData + CfgOff.percProg) RErr.progMismatch
  SolanaM.require ((← AccountView.dataLen takerPfl) == PflOff.size) Err.invalidAccountData
  let takerBuys ← loadU8 ix.ptr 1
  SolanaM.require (takerBuys <= 1) RErr.badParams
  let qty ← loadU64 ix.ptr 8
  let limitPx ← loadU64 ix.ptr 16
  SolanaM.require (qty > 0) RErr.badParams
  let mData := AccountView.dataPtr mkt
  let lpData := AccountView.dataPtr lpPfl
  let tData := AccountView.dataPtr takerPfl
  let mid ← loadU64 cData CfgOff.marketId
  let now ← Core.Kernels.getClockSlot
  noteBadDebt cData mData now
  -- pre-fill state
  let (tbL, tbM) ← legPos tData mData mid
  let (lbL, lbM) ← legPos lpData mData mid
  let mark ← Market.get_markPrice mData
  let c ← lpEquity lpData
  let n0 ← nCap c (← loadU64 cData CfgOff.lambdaBps) mark
  let nPre ← nEff cData n0 mark now
  -- opening part of this fill for the taker (G:721) and the side it opens on
  let buys := takerBuys == 1
  let sameDir := tbM == 0 || tbL == buys
  let opening := if sameDir then qty else (if qty > tbM then qty - tbM else 0)
  -- util fee only on the opening part (a pure reduce/close never computes it: council lean-risk-r1 #3);
  -- pro-rata rounded up, toward the LP (#6)
  let uf ← if opening == 0 then pure 0 else do
    let usersPre ← usersSide mData buys lbL lbM
    let usersEst ← checkedAdd64 usersPre opening
    utilFee usersEst nPre (← loadU64 cData CfgOff.kinkBps) (← loadU64 cData CfgOff.utilMaxBps)
  let ufFill ← if opening == 0 || uf == 0 then pure 0 else mulDiv64Ceil uf opening qty
  let feeBps := (← loadU64 cData CfgOff.spreadBps) + ufFill
  let px ← if buys then mulDiv64Ceil mark (BPS_DEN + feeBps) BPS_DEN
           else mulDiv64 mark (BPS_DEN - feeBps) BPS_DEN
  if limitPx != 0 then
    SolanaM.require (if buys then px <= limitPx else px >= limitPx) RErr.limitPrice
  let trailStart ← if n > 8 then AccountView.nextCursor takerOwner else pure 0
  let bump ← loadU8 cData CfgOff.bump
  if buys then
    cpiTrade percProg dex mkt takerPfl takerOwner lpPfl rcPda qty px trailStart (n - 8) (AccountView.keyPtr rcfg) bump
  else
    cpiTrade percProg dex mkt lpPfl rcPda takerPfl takerOwner qty px trailStart (n - 8) (AccountView.keyPtr rcfg) bump
  postFillGate cData mData lpData tData mid now tbL tbM lbL lbM
  -- best-effort ratchet touch on the post-fill LP equity (G: post-fill writer)
  let c' ← lpEquity lpData
  let tgt ← liveTarget cData mData c' now
  ratchetTouch cData tgt now
  storeU64 cData CfgOff.fills ((← loadU64 cData CfgOff.fills) + 1)
  log64 EVT_FILL qty px ufFill (if buys then 1 else 0)

/-- Op 2 `Crank` (permissionless): stress snapshot + ratchet toward the live target. -/
def handleCrank (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 3) Err.invalidInstructionData
  let mkt   ← AccountView.nextCursor rcfg
  let lpPfl ← AccountView.nextCursor mkt
  requireNonDup rcfg; requireNonDup mkt; requireNonDup lpPfl
  checkCfg rcfg progId
  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData
  let cData := AccountView.dataPtr rcfg
  checkBoundMkt mkt cData
  checkBoundLp lpPfl cData
  let mData := AccountView.dataPtr mkt
  let now ← Core.Kernels.getClockSlot
  noteBadDebt cData mData now
  let c ← lpEquity (AccountView.dataPtr lpPfl)
  let tgt ← liveTarget cData mData c now
  ratchetTouch cData tgt now
  let st ← stressOf cData mData now
  storeU64 cData CfgOff.lastStress st
  log64 EVT_CRANK tgt (← loadU64 cData CfgOff.ceilX100) st c

/-- Op 3 `Report` (risk key): LevGuard REPORT subset (LG:117-134, W:50243-50269). -/
def handleReport (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 2 && ix.len >= 32) Err.invalidInstructionData
  let key ← AccountView.nextCursor rcfg
  requireNonDup rcfg; requireNonDup key
  checkCfg rcfg progId
  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData
  let cData := AccountView.dataPtr rcfg
  SolanaM.require (!(← Core.Kernels.pubkeyIsZero (cData + CfgOff.riskKey))) RErr.unauthorized
  requireKeyEq (AccountView.keyPtr key) (cData + CfgOff.riskKey) RErr.unauthorized
  SolanaM.require (← AccountView.isSigner key) Err.missingRequiredSignature
  let lCap ← loadU64 ix.ptr 8
  let nMult ← loadU64 ix.ptr 16
  SolanaM.require (nMult <= BPS_DEN && lCap <= 0xFFFF) RErr.badParams
  let now ← Core.Kernels.getClockSlot
  storeU64 cData CfgOff.repLCap lCap
  storeU64 cData CfgOff.repNMult nMult
  storeU64 cData CfgOff.repDepth (← loadU64 ix.ptr 24)
  storeU64 cData CfgOff.repSlot (if now == 0 then 1 else now)
  log64 EVT_REPORT lCap nMult (← loadU64 ix.ptr 24) now

/-- Op 4 `SetDials` (risk authority): v2.2 tag 93 V22Tiers semantics; the stored ceiling is untouched. -/
def handleSetDials (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3 && ix.len >= 80) Err.invalidInstructionData
  let auth ← AccountView.nextCursor rcfg
  let mkt  ← AccountView.nextCursor auth
  requireNonDup rcfg; requireNonDup auth; requireNonDup mkt
  checkCfg rcfg progId
  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData
  let cData := AccountView.dataPtr rcfg
  checkBoundMkt mkt cData
  SolanaM.require (!(← Core.Kernels.pubkeyIsZero (cData + CfgOff.riskAuth))) RErr.unauthorized
  requireKeyEq (AccountView.keyPtr auth) (cData + CfgOff.riskAuth) RErr.unauthorized
  SolanaM.require (← AccountView.isSigner auth) Err.missingRequiredSignature
  let mData := AccountView.dataPtr mkt
  let lam ← loadU64 ix.ptr 8
  let kink ← loadU64 ix.ptr 16
  let util ← loadU64 ix.ptr 24
  let t0 ← loadU64 ix.ptr 32
  let t1 ← loadU64 ix.ptr 40
  let t2 ← loadU64 ix.ptr 48
  let l1 ← loadU64 ix.ptr 56
  let l2 ← loadU64 ix.ptr 64
  let l3 ← loadU64 ix.ptr 72
  SolanaM.require (dialsOk lam kink util (← loadU64 cData CfgOff.spreadBps) (← Market.get_imBps mData)
    (← Market.get_mmBps mData) (← loadU64 cData CfgOff.lLaunch) (← loadU64 cData CfgOff.lTier)
    t0 t1 t2 l1 l2 l3) RErr.badParams
  storeU64 cData CfgOff.lambdaBps lam
  storeU64 cData CfgOff.kinkBps kink
  storeU64 cData CfgOff.utilMaxBps util
  storeU64 cData CfgOff.thr0 t0
  storeU64 cData CfgOff.thr1 t1
  storeU64 cData CfgOff.thr2 t2
  storeU64 cData CfgOff.lev1 l1
  storeU64 cData CfgOff.lev2 l2
  storeU64 cData CfgOff.lev3 l3
  log64 EVT_DIALS lam kink util 0

/-- Op 5 `LpWithdraw` (lp authority): Core Op 7, then the OI lock on the LP's OWN exposure
    `N(C_after) ≥ |LP|`. v2.2 (W:42398) also counted `max(usersLong, usersShort)` because there every user
    faced the LP; here users OI includes P2P OI the LP never backs (council lean-risk-r1 #2), and every
    later RC fill that grows `|LP|` is bounded by `N` at that fill (`lpGrowOk`), so the LP-safety bound does
    not need the users term. Residual (spec §2.6 R14): after a withdrawal an RC-opened user's close that
    would grow `|LP|` past the new `N` is refused by the RC (they close P2P or partly). -/
def handleLpWithdraw (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 11 && ix.len >= 16) Err.invalidInstructionData
  let percProg ← AccountView.nextCursor rcfg
  let dex      ← AccountView.nextCursor percProg
  let lpPfl    ← AccountView.nextCursor dex
  let rcPda    ← AccountView.nextCursor lpPfl
  let lpAuth   ← AccountView.nextCursor rcPda
  let destTok  ← AccountView.nextCursor lpAuth
  let mint     ← AccountView.nextCursor destTok
  let vaultPda ← AccountView.nextCursor mint
  let tokProg  ← AccountView.nextCursor vaultPda
  let mkt      ← AccountView.nextCursor tokProg
  requireNonDup rcfg; requireNonDup percProg; requireNonDup dex; requireNonDup lpPfl
  requireNonDup rcPda; requireNonDup lpAuth; requireNonDup destTok; requireNonDup mint
  requireNonDup vaultPda; requireNonDup tokProg; requireNonDup mkt
  checkCfg rcfg progId
  let cData := AccountView.dataPtr rcfg
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) RErr.progMismatch
  requireKeyEq (AccountView.keyPtr dex) (cData + CfgOff.dex) RErr.bindMismatch
  checkBoundMkt mkt cData
  checkBoundLp lpPfl cData
  SolanaM.require (!(← Core.Kernels.pubkeyIsZero (cData + CfgOff.lpAuth))) RErr.unauthorized
  requireKeyEq (AccountView.keyPtr lpAuth) (cData + CfgOff.lpAuth) RErr.unauthorized
  SolanaM.require (← AccountView.isSigner lpAuth) Err.missingRequiredSignature
  SolanaM.require (!(← AccountView.isSigner rcPda)) RErr.badPda
  let bump ← loadU8 cData CfgOff.bump
  verifyPda3 TAG_RC (AccountView.keyPtr rcfg) bump progId (AccountView.keyPtr rcPda) RErr.badPda
  let amount ← loadU64 ix.ptr 8
  cpiWithdraw percProg dex lpPfl rcPda destTok mint vaultPda tokProg mkt amount (AccountView.keyPtr rcfg) bump
  -- OI lock on the post-withdraw state
  let mData := AccountView.dataPtr mkt
  let lpData := AccountView.dataPtr lpPfl
  let (_, lM) ← legPos lpData mData (← loadU64 cData CfgOff.marketId)
  let c ← lpEquity lpData
  let nc ← nCap c (← loadU64 cData CfgOff.lambdaBps) (← Market.get_markPrice mData)
  SolanaM.require (lM <= nc) RErr.oiLock
  log64 EVT_LPWD amount c nc lM

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInit input
  else if op == 1 then handleTrade input
  else if op == 2 then handleCrank input
  else if op == 3 then handleReport input
  else if op == 4 then handleSetDials input
  else if op == 5 then handleLpWithdraw input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Companions.Variants.RcNoGate
