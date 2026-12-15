/-
  Companions.RiskController (v5)
  The v2.2 growth controller (dynamic, capital-derived leverage and capacity) and the LevGuard
  tighten-only overlay, re-implemented as a companion over UNMODIFIED Toly Core (`percolator-lean`
  d8dee78). Spec: ~/orch-lab/kb/lean/specs/risk-v22.md.

  Why a companion can enforce it (Core facts, d8dee78):
  - A portfolio's `owner` is written once by Op 5 (`Core/SimpleOps.lean:261-269`) and never changed.
    This program creates the LP portfolio with `owner = rcPda`, so only this program can sign for it.
  - Op 11 `Trade` needs BOTH owners' signatures (`Core/TradeAndLiqOps.lean:126-127, :145-146`), and Op 23 needs
    `lpPfl.matcherCtx != 0` (`TradeAndLiqOps.lean:690-691`); the LP never binds a matcher, so every fill
    against the LP goes through `Trade` below.
  - After the Op 11 CPI returns, the Core accounts hold the post-fill state, so the v2.2 gate runs where
    Rust ran it: after the fill (ours-prog `v16_program.rs:50889`), and a refusal reverts the whole tx.
  - Core Op 11 also lets ANY two users trade P2P (no RC), so v2.2's exclusivity is gone: a position opened P2P
    can be closed INTO the LP. v2 (council lean-risk-r2) tells the two apart with a per-portfolio coverage
    record `TakerRec = PDA["plrt", rcfg, takerPfl]` = the quantity this portfolio opened THROUGH the RC and still
    holds, in Core RAW-BASIS units (`Leg.rawBasis`; v3, council lean-risk-r3 #1). A leg's raw basis changes only by
    the holder's own fills / liquidation, never by ADL or by other traders' fills (those move the side's `(oi, raw)`),
    so a portfolio that traded only through the RC has record == leg raw exactly (`rec_tracks_leg`) and its closes are
    pure covered exits with no tolerance. Each fill splits (measured pre/post RAW legs) into a covered reduction
    (≤ record), an uncovered reduction (a hand-off of a non-RC position to the LP) and an opening part:
      * a pure covered reduction is NEVER gated (v2.2 Kani t3: an RC-opened position can always be closed), and a
        reducing order of a covered leg is quoted at exactly mark, so Core's spread-payer IM check (K:1055-1059) never
        runs on it (r3 #3); a reducing order never flips by Core's ADL'd-side netting rounding (qty pre-capped);
      * every other fill must not grow `W = max(s + rcL, rcS − s)` (s = signed LP, rcL/rcS = Σ records per
        side converted to effective units at the side's live `(oi, raw)` with Core's `effQtyCeil`), except that a fill with no hand-off part (an RC open) may grow it up to `N = λ·C/P` on an ACTIVE
        market. W is the LP's worst |exposure| after any set of covered exits; covered exits never grow W
        (`covered_long_close_W_noninc`), `|LP| ≤ W` (`w_ge_abs`), and with no hand-offs `W = max(rcL, rcS)` =
        v2.2's `max(uL, uS)` (`w_no_handoff`). So the LP grows only through RC opens (v2.2 exclusivity for LP
        growth), and exits are never refused.
  - v4 (council lean-risk-r4): Core itself refuses some single mode-4 exits (103 when a mode-1/2/3 step would leave the
    taker's or the LP's remaining leg with floor close cap 0, K:921-926 / K:1092; 121 when the hand-off must enter an LP
    holding a close-cap-0 dust leg on the other side, K:1082). A reducing order is therefore planned by an exact
    simulation of Core's netting (`simM0`/`simM1`/`simM23`/`simM4`, `planExit`): one order; or a split into two mode-4
    orders; or a dust sweep (ClearDeadLeg, Core Op 13, on WINDDOWN; or a 1-3 atom grow-then-close on ACTIVE). One Core
    fill per instruction (lean-svm TraceSpillSafe), so the two-step plans are multi-instruction routes in one transaction
    (client/risk-plan.ts `exitRoute`); reduce-only close-all sends a split's first order itself. W grows, and the LP withdraws, only while the LP can margin all of W in one hand-off at
    Core's own buyer requirement (`lpImCovers`, r4 #3). What Core can still refuse: spec R22.
  - v5 (council lean-risk-r5): NO RC open gate is on any exit path. v4's grow sweep was the exiting holder's own RC open, so
    a P2P OI pump (1024), the whole-leg dynamic IMR (1025) and the holder's Core IM could refuse the only ACTIVE exit from an
    LP dust state. A LIFT (Trade flags 2) replaces it: ≤ LIFT_MAX = 3 atoms from ANY portfolio (the holder's fresh helper)
    that grow the LP's leg or the sender's own Core-dust leg, quoted at mark, without the age / capacity / leverage gates;
    the sender's leg must end with close cap ≤ 3. The W gate is skipped only when the grown leg is Core dust: Core's mode 0
    ends both legs with close cap > 0 (K:992-993), so a lift removes the dust it was exempted for, and dust arises only from
    Core ADL / liquidation. Every refusal left on an exit path is Core's: spec §2.7.
  - v6 (council lean-risk-r6 veto: an outsider holds OI at maxOi, and v5's LIFT is a Core mode-0 open, refused 114): the LIFT
    is REMOVED (flags 2 → 1023). Exits use RC-owned inventory instead: reserves = Core portfolios of the bound dex owned by
    rcPda (op 8 InitReserve, op 9 Seed). Op 10 CURE (permissionless, ACTIVE) hands ONE atom from a reserve into the LP's
    Core-dust leg; op 11 SINK hands ≤ SINK_MAX atoms of a holder's leg into a same-side or flat reserve; op 11 GIVE hands ONE
    atom from a same-side reserve above RES_FLOOR into the holder's own dust leg. All are Core mode 2/3 hand-offs at mark
    (OI unchanged; the RC checks it), so no exit step is a Core mode 0 and maxOi (114/115) cannot block an exit.
    `ExitN.exit_route_ok`: the route (client `fullExitRoute`) lands and leaves the holder flat in every outsider-reachable
    state, given reserves with close cap ≥ RES_MIN; `cure_W_bound` / `sink_W_noninc`: W grows ≤ 2 per CURE, not at all on
    a SINK. Refusal codes on exit paths and their cures: REASSESSMENT.md / spec §2.7.

  Instructions (1-byte opcode):
  0 InitRisk  `[rcfg(W,S fresh 464 B), payer(S), percProg, dex(W), mkt, lpPfl(W fresh Core pfl), rcPda]`
  1 Trade     `[rcfg(W), percProg, dex(W), mkt(W), lpPfl(W), rcPda, takerPfl(W), takerOwner(S,W), takerRec(W),
               systemProgram, +≤8 markets]`
              data `[1, takerBuys u8, recBump u8 (unused), flags u8, pad4, qty u64 @8, limitPx u64 @16, splitHint u64 @24
              (optional, v4: a client-computed first split order for reduce-only close-all, client/risk-plan.ts findSplitHint)]`; flags bit 0 =
              reduce-only (qty clamped to Core's close cap of the taker's leg; refused 1023 if the order does not reduce);
              flags ≥ 2 refused 1023 (v6: the v5 LIFT is removed);
              creates `takerRec` (payer takerOwner) on the portfolio's first RC fill.
  2 Crank     `[rcfg(W), mkt, lpPfl]` (permissionless: stress + ratchet)
  3 Report    `[rcfg(W), riskKey(S)]` data `[3, pad7, lCapX100 @8, nMultBps @16, attestedDepth @24]`
  4 SetDials  `[rcfg(W), riskAuth(S)]` data `[4, pad7, lambda @8, kink @16, utilMax @24, thr0..2 @32.., lev1..3 @56..]`
  5 LpWithdraw `[rcfg, percProg, dex(W), lpPfl(W), rcPda, lpAuth(S), destTok(W), mint, vaultPda(W), tokProg, mkt]`
              data `[5, pad7, amount @8]`; Core Op 7 then the lock `W ≤ N(C_after)`.
  6 SyncRec   `[rcfg(W), takerRec(W), takerPfl, mkt]` (permissionless): clamps a record to the portfolio's live
              position (a position moved away P2P or liquidated stops counting in rcL/rcS).
  7 InitRec   `[rcfg, payer(S,W), takerPfl, takerRec(W), systemProgram]`: creates a record ahead of the first fill;
              also the path for an address someone pre-funded (Allocate, then Assign: one CPI per call).
  8 InitReserve `[rcfg, percProg, dex(W), resPfl(W fresh Core pfl), rcPda]` (anyone): Core Op 5 with rcPda as owner.
  9 Seed      `[rcfg, percProg, dex(W), mkt(W), rcPda, resLong(W), resShort(W)]` data `[9, pad7, qty @8]` (anyone): resLong
              buys qty from resShort at mark (Core mode 0); both reserves end with close cap in 1..RES_SEED_MAX.
  10 Cure     `[rcfg, percProg, dex(W), mkt(W), lpPfl(W), rcPda, res(W)]` (permissionless, ACTIVE): 1 atom from a reserve
              into the LP's Core-dust leg (cureOk); OI unchanged; the LP's cap ends > 0.
  11 ResTaker `[rcfg(W), percProg, dex(W), mkt(W), rcPda, res(W), takerPfl(W), takerOwner(S), takerRec(W), +≤8 markets]`
              data `[11, kind u8, pad6, qty u64 @8]`: kind 0 SINK (sinkOk), kind 1 GIVE (giveOk, ACTIVE); OI unchanged;
              the record follows the leg (SINK lowers it). 1033 = not a reserve of this cfg.
-/
import LeanSVM
import Percolator.Layout
import Percolator.Core.Kernels

namespace Companions.Variants.RcEffRec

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
def EVT_SYNC   : UInt64 := 157
def EVT_PLAN   : UInt64 := 158 -- [plan kind 0-4, q1, order sent, its simulated taker raw burn]
def EVT_RES    : UInt64 := 160 -- v6 reserve ops [kind 0 init / 1 seed / 2 cure / 3 sink / 4 give, qty, side (1 long, 2 short), W after]
/-- v6 (council lean-risk-r6): the most a holder may SINK into a reserve in one order (atoms of close cap). With the CURE of one
    atom, it makes every full close a sequence of Core mode 1/2/3 fills that pass Core's rounding checks (`exit_route_ok`). -/
def SINK_MAX   : UInt64 := 4
/-- A reserve gives (CURE, GIVE) only while its own close cap is at least this, so its remainder keeps cap ≥ 1 (K:1092-1093). -/
def RES_MIN    : UInt64 := 3
/-- GIVE (own dust) only draws on a reserve above this close cap: the rest stays for the LP's CURE (spec §2.7 drain bound). -/
def RES_FLOOR  : UInt64 := 256
/-- SEED: the most close cap a seeded reserve leg may end with (1000 atoms = 0.001 unit). -/
def RES_SEED_MAX : UInt64 := 1000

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
  def lpCapacity     : UInt64 := 1031 -- a non-exit RC fill would grow W past N = λ·C/P, or grow it off an ACTIVE market
  def recMismatch    : UInt64 := 1032 -- takerRec is not this (rcfg, takerPfl)'s record / not a record
  def resMismatch    : UInt64 := 1033 -- v6: not a reserve (a Core portfolio of the bound dex owned by rcPda, not the LP)
end RErr

/-! ### Exact byte offsets: `RiskCfg` (464 B). All u64 fields 8-aligned. -/
namespace CfgOff
  def size          : UInt64 := 464
  def magic         : UInt64 := 0    -- u32 "PLRC"
  def bump          : UInt64 := 4    -- u8 bump of rcPda = PDA["plrc", rcfg, bump]
  def venueMode     : UInt64 := 5    -- u8: 0 = book tier only, 1 = venue (attested) tier required
  def attMaxTier    : UInt64 := 6    -- u8: attested venue tier cap (v2.2 ATTESTED_MAX_TIER_DEFAULT = 1)
  def version       : UInt64 := 7    -- u8 = 3 (v3: rcLong/rcShort in raw-basis units); `checkCfg` requires it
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
  def rcLong        : UInt64 := 440  -- v3: Σ long records, raw-basis units (RC-routed long raw still held)
  def rcShort       : UInt64 := 448  -- v3: Σ short records, raw-basis units
  def lastTarget    : UInt64 := 456
end CfgOff

/-! ### `TakerRec` (80 B) = PDA["plrt", rcfg, takerPfl, bump] owned by this program -/
namespace RecOff
  def size    : UInt64 := 80
  def magic   : UInt64 := 0   -- u32 "PLRT"
  def bump    : UInt64 := 4
  def isLong  : UInt64 := 5   -- u8
  def version : UInt64 := 6   -- u8 = 2 (v3: raw-basis units); `checkRec` requires it
  def mag     : UInt64 := 8   -- u64 RC-routed quantity still held, Core RAW-BASIS units (`Leg.rawBasis`)
  def rcfg    : UInt64 := 16
  def pfl     : UInt64 := 48
end RecOff
def MAGIC_REC : UInt32 := 0x54524C50 -- "PLRT"
def CFG_VERSION : UInt8 := 3
def REC_VERSION : UInt8 := 2
def TAG_REC   : UInt32 := 0x74726c70 -- "plrt"
/-- Rent-exempt minimum for 80 B at the default rent (`(128 + 80)·3480·2`). -/
def REC_RENT  : UInt64 := 1447680

theorem rec_layout_valid : RecOff.rcfg + 32 = RecOff.pfl ∧ RecOff.pfl + 32 = RecOff.size := by decide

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

/-- `N = min(⌊C·λ·100/price⌋, 1e18)` = `⌊(C·λ/1e4)·1e6/price⌋` in one floor (G:252 `n_cap_q`). The runtime evaluates it
    as `⌊C/P⌋·m + ⌊(C mod P)·m/P⌋` (`nCap_split`), so it is total over u64 (council lean-risk-r2 #6). -/
def nCapN (c lam price : Nat) : Nat := if price = 0 then 0 else min (c * (lam * 100) / price) NCAP_MAX_N

/-- The runtime's split evaluation is exactly the one-floor quotient. -/
theorem nCap_split (c m p : Nat) (hp : 0 < p) : (c / p) * m + (c % p) * m / p = c * m / p := by
  have h0 := Nat.div_add_mod c p
  have h1 : c * m = p * ((c / p) * m) + (c % p) * m := by
    calc c * m = (p * (c / p) + c % p) * m := by rw [h0]
      _ = p * ((c / p) * m) + (c % p) * m := by rw [Nat.add_mul, Nat.mul_assoc]
  rw [h1, Nat.mul_add_div hp]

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
  · have hx : c1 * (lam * 100) / price ≤ c2 * (lam * 100) / price := by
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
  rw [ite_eq_left hn, Nat.min_eq_left hu]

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
  · rw [ite_eq_right h1]
    split
    · exact Nat.le_add_right _ _
    · exact hb

theorem dynImr_le_max (users n base kink : Nat) (hb : base ≤ BPS) :
    dynImrN users n base kink ≤ BPS := by
  unfold dynImrN
  by_cases h1 : users * BPS ≤ kink * n
  · rw [ite_eq_left h1]; exact hb
  · rw [ite_eq_right h1]
    split
    · rename_i h2; exact Nat.le_of_lt h2
    · exact Nat.le_refl _

/-- Below the kink the dynamic IMR is exactly the base (G:303). -/
theorem dynImr_below_kink (users n base kink : Nat) (h : users * BPS ≤ kink * n) :
    dynImrN users n base kink = base := by
  unfold dynImrN; rw [ite_eq_left h]

/-- Ratchet: a rise is at most +100 (one x) per step (Kani `t6_ratchet_single_step`). -/
theorem ratchet_step_le (prev prevSlot target now epoch : Nat) :
    (ratchetN prev prevSlot target now epoch).1 ≤ prev + 100 := by
  unfold ratchetN
  by_cases h1 : target = prev
  · rw [ite_eq_left h1]; exact Nat.le_add_right _ _
  · rw [ite_eq_right h1]
    by_cases h2 : target < prev
    · rw [ite_eq_left h2]; exact Nat.le_trans (Nat.le_of_lt h2) (Nat.le_add_right _ _)
    · rw [ite_eq_right h2]
      by_cases h3 : prevSlot + epoch ≤ now
      · rw [ite_eq_left h3]; exact Nat.min_le_left _ _
      · rw [ite_eq_right h3]; exact Nat.le_add_right _ _

/-- Ratchet: a lower target binds at once (G:204 "falls at once"). -/
theorem ratchet_falls_at_once (prev prevSlot target now epoch : Nat) (h : target < prev) :
    (ratchetN prev prevSlot target now epoch).1 = target := by
  unfold ratchetN
  have h1 : ¬ target = prev := Nat.ne_of_lt h
  rw [ite_eq_right h1, ite_eq_left h]

/-- Ratchet: when rising it never overshoots the target. -/
theorem ratchet_le_target_rising (prev prevSlot target now epoch : Nat) (h : prev ≤ target) :
    (ratchetN prev prevSlot target now epoch).1 ≤ target := by
  unfold ratchetN
  by_cases h1 : target = prev
  · rw [ite_eq_left h1]; exact h
  · rw [ite_eq_right h1]
    have h2 : ¬ target < prev := Nat.not_lt.mpr h
    rw [ite_eq_right h2]
    by_cases h3 : prevSlot + epoch ≤ now
    · rw [ite_eq_left h3]; exact Nat.min_le_right _ _
    · rw [ite_eq_right h3]; exact h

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
    Model lemma (true by the definition of `capOkN`); it says nothing about the LP — see `w_run_bound`. -/
theorem capacity_after_admit (users n : Nat) (h : capOkN users n = true) : users ≤ n := by
  unfold capOkN at h
  simp at h
  exact h.2

/-- Pure arithmetic: `|uS − uL| ≤ max(uL, uS)`. It bounds `|LP|` only when the LP is the ONLY counterparty
    of users' net flow (v2.2's exclusivity). Over Lean Core P2P OI breaks that premise (council lean-risk-r1
    #1/#4); the deployed LP bound is `wGateOk` / `w_run_bound` with `w_ge_abs`. -/
theorem lp_abs_le_max_users (uL uS : Nat) : (uS - uL) + (uL - uS) ≤ max uL uS := by
  omega

theorem utilFee_le_max (users n kink maxFee : Nat) : utilFeeN users n kink maxFee ≤ maxFee := by
  unfold utilFeeN
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_right _ _

/-! ### LP-side bound with exits never refused (council lean-risk-r1 #1, lean-risk-r2 #1)
  `s` = signed LP position (long > 0), `rcL`/`rcS` = Σ RC coverage records per side.
  `W = max(s + rcL, rcS − s)` is the LP's |exposure| in the worst case where every RC-covered long (or every
  covered short) exits: a covered long close of `x` moves `s → s + x`, `rcL → rcL − x`. -/

/-- `W` on integers (model). -/
def wZ (s : Int) (rcL rcS : Nat) : Int := if s + rcL ≤ rcS - s then rcS - s else s + rcL

/-- `|LP| ≤ W`: a bound on W is a bound on the LP, long or short. -/
theorem w_ge_abs (s : Int) (rcL rcS : Nat) : s ≤ wZ s rcL rcS ∧ -s ≤ wZ s rcL rcS := by
  unfold wZ; split <;> omega

/-- A covered LONG close of `x ≤ rcL` (the LP buys `x`, the record and `rcL` drop by `x`) never increases W. -/
theorem covered_long_close_W_noninc (s : Int) (rcL rcS x : Nat) (hx : x ≤ rcL) :
    wZ (s + x) (rcL - x) rcS ≤ wZ s rcL rcS := by
  unfold wZ; split <;> split <;> omega

/-- A covered SHORT close of `x ≤ rcS` (the LP sells `x`) never increases W. -/
theorem covered_short_close_W_noninc (s : Int) (rcL rcS x : Nat) (hx : x ≤ rcS) :
    wZ (s - x) rcL (rcS - x) ≤ wZ s rcL rcS := by
  unfold wZ; split <;> split <;> omega

/-- An RC open of `x` (the record and `rcL` grow by `x`, the LP sells `x`) grows W by at most `x`: the gate
    then needs `W ≤ N`. -/
theorem long_open_W (s : Int) (rcL rcS x : Nat) :
    wZ (s - x) (rcL + x) rcS ≤ wZ s rcL rcS + x := by
  unfold wZ; split <;> split <;> omega

/-- An RC open of `x` on the SHORT side (the record and `rcS` grow by `x`, the LP buys `x`) grows W by at most `x`. -/
theorem short_open_W (s : Int) (rcL rcS x : Nat) :
    wZ (s + x) rcL (rcS + x) ≤ wZ s rcL rcS + x := by
  unfold wZ; split <;> split <;> omega

/-- v6 CURE (council lean-risk-r6 #6): a reserve hands ONE atom into the LP's Core-dust leg; the LP's effective leg moves by
    `d ≤ 2` atoms (from the dust's `effQtyCeil` of 1 to at most 3) and no record changes, so W grows by at most 2, either
    side. A CURE needs ACTIVE and a dust leg on the LP (cap 0), and leaves the LP's leg with cap ≥ 1, so the next one needs a
    new Core dust event (ADL / liquidation rounding); a CURE never runs on WINDDOWN (spec R17). -/
theorem cure_W_bound (s : Int) (rcL rcS d : Nat) (hd : d ≤ 2) :
    wZ (s + d) rcL rcS ≤ wZ s rcL rcS + 2 ∧ wZ (s - d) rcL rcS ≤ wZ s rcL rcS + 2 := by
  unfold wZ; constructor <;> split <;> split <;> omega

/-- v6 SINK: a holder hands part of her leg into a reserve (the LP is not touched); her record, hence `rcL` or `rcS`, can only
    fall, and W is monotone in both sums, so a SINK never grows W (GIVE and SEED touch neither the LP nor a record). -/
theorem sink_W_noninc (s : Int) (rcL rcS rcL' rcS' : Nat) (hl : rcL' ≤ rcL) (hs : rcS' ≤ rcS) :
    wZ s rcL' rcS' ≤ wZ s rcL rcS := by
  unfold wZ; split <;> split <;> omega

/-- With no hand-offs the LP is exactly the mirror of RC-routed OI (`s = rcS − rcL`) and
    `W = max(rcL, rcS)`: v2.2's `max(uL, uS)` restricted to RC-routed OI. -/
theorem w_no_handoff (rcL rcS : Nat) :
    wZ ((rcS : Int) - rcL) rcL rcS = (if rcS ≤ rcL then (rcL : Int) else rcS) := by
  unfold wZ; split <;> split <;> omega

/-- The runtime W (u64, saturating; `lpLong`/`m` = side and magnitude of the LP leg). -/
def satAdd (a b : UInt64) : UInt64 := if a + b < a then 0xFFFFFFFFFFFFFFFF else a + b
def wOf (lpLong : Bool) (m rcL rcS : UInt64) : UInt64 :=
  if lpLong then (let x := satAdd m rcL; let y := if rcS >= m then rcS - m else 0; if x < y then y else x)
  else (let x := if rcL >= m then rcL - m else 0; let y := satAdd rcS m; if x < y then y else x)

/-- The runtime LP-side decision for every fill that is not a pure covered exit (used verbatim by `postFillGate`):
    W does not grow; or, for a fill with NO hand-off part, it ends `≤ N` on an ACTIVE market. A hand-off (the
    uncovered reduction of a position not opened through the RC) may only shrink or keep W, so the LP's exposure
    grows only through RC opens at the RC's leverage, capacity and price (v2.2 exclusivity for LP growth;
    council lean-risk-r1 #1, lean-risk-r2 #3). -/
def wGateOk (wb wa n : UInt64) (active handoff : Bool) : Bool := wa <= wb || (!handoff && active && wa <= n)

def wGateOkN (wb wa n : Nat) (active handoff : Bool) : Bool :=
  decide (wa ≤ wb) || (!handoff && active && decide (wa ≤ n))

theorem wGateOk_toNat (wb wa n : UInt64) (active handoff : Bool) :
    wGateOk wb wa n active handoff = wGateOkN wb.toNat wa.toNat n.toNat active handoff := by
  unfold wGateOk wGateOkN
  simp [UInt64.le_iff_toNat_le]

/-- An admitted fill that grows W leaves `W ≤ N`, on an ACTIVE market, and was not a hand-off. -/
theorem wGate_admit_bound (wb wa n : UInt64) (active handoff : Bool) (h : wGateOk wb wa n active handoff = true)
    (hg : wb < wa) : wa ≤ n ∧ active = true ∧ handoff = false := by
  unfold wGateOk at h
  have hnot : ¬ wa ≤ wb := UInt64.not_le.mpr hg
  simp [hnot] at h
  exact ⟨h.2, h.1.2, h.1.1⟩

/-- A hand-off never grows W. -/
theorem wGate_handoff_noninc (wb wa n : UInt64) (active : Bool) (h : wGateOk wb wa n active true = true) :
    wa ≤ wb := by
  unfold wGateOk at h
  simpa using h

/-- A chain of RC fills: each step is `(W after, N at that fill, ACTIVE, pure covered exit?)`; a hand-off step is
    modelled as an opening step (it is only weaker: `wGateOkN … true ≤ wGateOkN … false`). The runtime does
    not gate a pure exit; that it does not grow W is `covered_long_close_W_noninc` / `covered_short_close_W_noninc`
    (modelled as the `wa ≤ start` side of the step). `none` = some step refused (the whole tx reverts). -/
def wRun (start : Nat) : List (Nat × Nat × Bool × Bool) → Option Nat
  | [] => some start
  | (wa, n, act, ex) :: rest =>
      if (ex && decide (wa ≤ start)) || wGateOkN start wa n act false then wRun wa rest else none

/-- After ANY sequence of admitted RC fills (exits included), `W ≤ B` whenever `B` bounds the start and N at every
    fill. With `w_ge_abs`, `|LP| ≤ B`. Moves that are not RC fills (Core ADL or liquidation of the LP shrink |LP|;
    C moving N) are outside this statement (spec §2.6). -/
theorem w_run_bound (B : Nat) : ∀ (fills : List (Nat × Nat × Bool × Bool)) (start r : Nat),
    start ≤ B → (∀ f ∈ fills, f.2.1 ≤ B) → wRun start fills = some r → r ≤ B
  | [], start, r, hs, _, h => by
      simp [wRun] at h; omega
  | (wa, n, act, ex) :: rest, start, r, hs, hn, h => by
      simp only [wRun] at h
      split at h
      · rename_i hok
        have hnB : n ≤ B := hn (wa, n, act, ex) (List.mem_cons_self ..)
        have hwa : wa ≤ B := by
          unfold wGateOkN at hok
          by_cases h1 : wa ≤ start
          · omega
          · simp [h1] at hok; omega
        exact w_run_bound B rest wa r hwa (fun f hf => hn f (List.mem_cons_of_mem _ hf)) h
      · simp at h

/-! ### Fill split (model of the runtime split in `handleTrade`)
  Positions as (isLong, magnitude): taker before `b`, after `a`, record `r`. -/

/-- Reducing part of the taker's fill (the part of `b` closed). -/
def redN (bL : Bool) (bM : Nat) (aL : Bool) (aM : Nat) : Nat :=
  if bM = 0 then 0 else if aM ≠ 0 ∧ aL = bL then bM - aM else bM

/-- Opening part (new exposure on the after side). -/
def openN (bL : Bool) (bM : Nat) (aL : Bool) (aM : Nat) : Nat :=
  if aM = 0 then 0 else if bM ≠ 0 ∧ aL = bL then aM - bM else aM

/-- Covered part = the reduction up to the record, if the record is on the side being reduced. -/
def covN (bL : Bool) (bM : Nat) (aL : Bool) (aM : Nat) (rL : Bool) (rM : Nat) : Nat :=
  if rM ≠ 0 ∧ bM ≠ 0 ∧ rL = bL then min (redN bL bM aL aM) rM else 0

theorem cov_le_red (bL : Bool) (bM : Nat) (aL : Bool) (aM : Nat) (rL : Bool) (rM : Nat) :
    covN bL bM aL aM rL rM ≤ redN bL bM aL aM := by
  unfold covN; split <;> omega

theorem cov_le_rec (bL : Bool) (bM : Nat) (aL : Bool) (aM : Nat) (rL : Bool) (rM : Nat) :
    covN bL bM aL aM rL rM ≤ rM := by
  unfold covN; split <;> omega

/-- A record only ever covers what it holds: the reduction is split exactly into covered + uncovered. -/
theorem split_exact (bL : Bool) (bM : Nat) (aL : Bool) (aM : Nat) (rL : Bool) (rM : Nat) :
    covN bL bM aL aM rL rM + (redN bL bM aL aM - covN bL bM aL aM rL rM) = redN bL bM aL aM := by
  have := cov_le_red bL bM aL aM rL rM; omega

/-- A full close of an RC-opened position whose record covers it is a pure covered exit:
    `aM = 0`, record on the same side with `rM ≥ bM` ⇒ uncovered part is 0 and nothing opens. -/
theorem full_close_is_exit (bL : Bool) (bM : Nat) (aL : Bool) (rM : Nat) (h : bM ≤ rM) (hb : bM ≠ 0) :
    redN bL bM aL 0 - covN bL bM aL 0 bL rM = 0 ∧ openN bL bM aL 0 = 0 := by
  have hr : rM ≠ 0 := by omega
  simp only [redN, covN, openN, hb]
  simp [hr, hb]
  omega

/-- A partial close inside the record is a pure covered exit. -/
theorem partial_close_is_exit (bL : Bool) (bM aM rM : Nat) (h1 : aM ≤ bM) (h2 : bM - aM ≤ rM)
    (hb : bM ≠ 0) (hr : rM ≠ 0) : redN bL bM bL aM - covN bL bM bL aM bL rM = 0 ∧ openN bL bM bL aM = 0 := by
  simp only [redN, covN, openN]
  by_cases ha : aM = 0
  · simp [ha, hb, hr]; omega
  · simp [ha, hb, hr]; omega

/-! ### Raw-basis records (council lean-risk-r3 #1, #4)
  Records are in Core raw-basis units, the split above runs on the measured RAW legs, so a record never drifts against
  its leg: Core ADL and other traders' fills change a side's `(oi, raw)`, never a leg's `rawBasis`. -/

/-- The runtime record update of `postFillGate` (raw units): what is left of the record on the reduced side plus the
    opening part, never more than the live leg. -/
def recNextN (bL : Bool) (bM : Nat) (aL : Bool) (aM : Nat) (rL : Bool) (rM : Nat) : Nat :=
  let r1 := if rM ≠ 0 ∧ bM ≠ 0 ∧ rL = bL then rM - covN bL bM aL aM rL rM else 0
  let op := openN bL bM aL aM
  let r2 := if op > 0 then (if bM ≠ 0 ∧ aM ≠ 0 ∧ aL = bL then r1 + op else op) else r1
  if aM = 0 then 0 else min r2 aM

/-- A portfolio whose record equals its leg (every fill through the RC) keeps record == leg after ANY RC fill
    (open, partial / full close, flip). With `full_close_is_exit` / `partial_close_is_exit` (bM ≤ rM): every close of an
    RC-only position is a pure covered exit, with no tolerance (r3 #1; the r2 `unc ≤ 1` allowance is gone, r3 #4). -/
theorem rec_tracks_leg (bL : Bool) (bM : Nat) (aL : Bool) (aM : Nat) (rL : Bool)
    (hside : bM = 0 ∨ rL = bL) : recNextN bL bM aL aM rL bM = aM := by
  unfold recNextN covN redN openN
  by_cases ha : aM = 0
  · simp [ha]
  · by_cases hb : bM = 0
    · simp [ha, hb]; split <;> omega
    · have hr : rL = bL := hside.resolve_left hb
      subst hr
      by_cases hs : aL = rL
      · subst hs; simp [ha, hb]; split <;> omega
      · simp [ha, hb, hs]; split <;> omega

/-- Core moves outside the RC (ADL or liquidation of the LP leg: `s → s'`; ADL / liquidation / P2P of covered takers
    only shrink the effective value of the records: `rcL' ≤ rcL`, `rcS' ≤ rcS`) grow W by at most `|s − s'|` (r3 #5: they
    do NOT only shrink it; spec §2.6 R15). -/
theorem w_core_move_bound (s s' : Int) (rcL rcS rcL' rcS' : Nat) (hl : rcL' ≤ rcL) (hs : rcS' ≤ rcS) :
    wZ s' rcL' rcS' ≤ wZ s rcL rcS + max (s - s') (s' - s) := by
  unfold wZ; split <;> split <;> omega

/-- λ tie (r3 #2): with `λ·(im + fee) ≤ 1e8` an LP leg of `w ≤ N = ⌊C·λ·100/P⌋` atoms needs IM + buyer fee
    `w·P·(im + fee) / 1e10 ≤ C` (notional `w·P/1e6`, bps `/1e4`), before Core's ceil atoms and the minMm floor. -/
theorem lam_tie_im (w p c lam imFee : Nat) (hw : w ≤ c * (lam * 100) / p) (ht : lam * imFee ≤ 100000000) :
    w * p * imFee ≤ c * 10000000000 := by
  have h1 : w * p ≤ c * (lam * 100) := by
    rcases Nat.eq_zero_or_pos p with hp | hp
    · subst hp; simp
    · have := (Nat.le_div_iff_mul_le hp).mp hw; omega
  have h2 : w * p * imFee ≤ c * (lam * 100) * imFee := Nat.mul_le_mul_right _ h1
  have h3 : c * (lam * 100) * imFee = c * 100 * (lam * imFee) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have h4 : c * 100 * (lam * imFee) ≤ c * 100 * 100000000 := Nat.mul_le_mul_left _ ht
  omega

/-- r4 #3 (spec R22 ii): two hand-offs pay at most ONE fee atom more than one hand-off of their sum (Core's fee is a
    per-fill ceil, `⌈x/d⌉`); by induction k hand-offs pay at most k − 1 atoms more than `lpImCovers` priced at W. -/
theorem fee_ceil_split (a b d : Nat) : (a + d - 1) / d + (b + d - 1) / d ≤ (a + b + d - 1) / d + 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have ha := Nat.div_add_mod (a + d - 1) d
  have hb := Nat.div_add_mod (b + d - 1) d
  have hc := Nat.div_add_mod (a + b + d - 1) d
  have ma := Nat.mod_lt (a + d - 1) hd
  have mb := Nat.mod_lt (b + d - 1) hd
  have mc := Nat.mod_lt (a + b + d - 1) hd
  have key : d * ((a + d - 1) / d + (b + d - 1) / d) < d * ((a + b + d - 1) / d + 2) := by
    rw [Nat.mul_add, Nat.mul_add]; omega
  have := Nat.lt_of_mul_lt_mul_left key
  omega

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
  -- v3 aggregates are raw-basis units: an older cfg must not be read as one (council lean-risk-r3 note)
  SolanaM.require ((← loadU8 (AccountView.dataPtr rcfg) CfgOff.version) == CFG_VERSION) Err.invalidAccountData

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

/-- Runtime `nCapN`, total over u64 (council lean-risk-r2 #6): with `m = λ·100 ≤ 1e7`, `a = ⌊C/P⌋`, `b = C mod P`,
    `N = a·m + ⌊b·m/P⌋` (`nCap_split`); `a > ⌊1e18/m⌋` already means `N > 1e18` (saturate), otherwise `a·m ≤ 1e18`
    and `⌊b·m/P⌋ < m`, so nothing overflows; `b·m < P·m ≤ 1e12·1e7` fits the 128-bit `mulDiv64`. -/
def nCap (c lam price : UInt64) : SolanaM UInt64 := do
  if price == 0 || lam == 0 then return 0
  let m := (if lam < 100000 then lam else 100000) * 100
  let a := c / price
  if a > NCAP_MAX / m then return NCAP_MAX
  let lo ← mulDiv64 (c % price) m price
  let v := a * m + lo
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

/-- Raw-basis leg of `pflData` on market `mid`: `(isLong, Leg.rawBasis)`; flat / absent = `(false, 0)`. Unlike the
    effective quantity, a leg's raw basis moves only with its holder's own fills / liquidation (r3 #1). -/
def legRaw (pflData mid : UInt64) : SolanaM (Bool × UInt64) := do
  let slot ← Core.Kernels.findLegLoop pflData mid 0
  if slot >= MAX_LEGS then return (false, 0)
  let lp := Core.Kernels.legPtrAt pflData slot
  let side ← Leg.get_side lp
  let rawB ← Leg.get_rawBasis lp
  if side == SIDE_FLAT || rawB == 0 then return (false, 0)
  return (side == SIDE_LONG, rawB)

/-- Effective value of a raw quantity on a side at the live `(oi, raw)` (Core `effQtyCeil`, K:238). -/
def sideEff (mData : Ptr) (long : Bool) (q : UInt64) : SolanaM UInt64 := do
  let oi  ← loadU64 mData (if long then Market.oiLongOff else Market.oiShortOff)
  let raw ← loadU64 mData (if long then Market.rawBasisLongOff else Market.rawBasisShortOff)
  Core.Kernels.effQtyCeil q oi raw

/-- Live W (effective units): the LP leg `(lpLong, m)` (effective) and the raw record aggregates converted with each
    side's live `(oi, raw)`. -/
def wLive (mData : Ptr) (lpLong : Bool) (m rcLraw rcSraw : UInt64) : SolanaM UInt64 := do
  let rcL ← sideEff mData true rcLraw
  let rcS ← sideEff mData false rcSraw
  return wOf lpLong m rcL rcS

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

/-- λ tie (council lean-risk-r3 #2): W ≤ N = λ·C/P keeps the LP's IM + Core's buyer fee on any covered exit ≤ C
    (`lam_tie_im`). `im, fee ≤ 1e4` (Core market params) and `λ ≤ 1e5`, so the product cannot wrap. -/
def tieOk (lam im fee : UInt64) : Bool :=
  lam <= 100000 && im <= BPS_DEN && fee <= BPS_DEN && lam * (im + fee) <= 100000000

def dialsOk (lam kink util spread im mm fee launch lTier t0 t1 t2 l1 l2 l3 : UInt64) : Bool :=
  tieOk lam im fee &&
  (lam >= 1 && kink < BPS_DEN && util <= 2000 &&
  im > mm && spread + util < im - mm &&
  launch >= 100 && launch <= lTier &&
  t0 >= 1 && t0 < t1 && t1 < t2 &&
  launch <= l1 && l1 <= l2 && l2 <= l3 && l3 <= lTier)

/-- `tieOk` is exactly `λ·(im + fee) ≤ 1e8` on the naturals (no wrap). -/
theorem tieOk_nat (lam im fee : UInt64) (h : tieOk lam im fee = true) :
    lam.toNat * (im.toNat + fee.toNat) ≤ 100000000 := by
  unfold tieOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl, hi⟩, hf⟩, ht⟩ := h
  have hl' := UInt64.le_iff_toNat_le.mp hl
  have hi' := UInt64.le_iff_toNat_le.mp hi
  have hf' := UInt64.le_iff_toNat_le.mp hf
  have ht' := UInt64.le_iff_toNat_le.mp ht
  have hB : (BPS_DEN : UInt64).toNat = 10000 := rfl
  have hl2 : (100000 : UInt64).toNat = 100000 := rfl
  have h8 : (100000000 : UInt64).toNat = 100000000 := rfl
  rw [hB] at hi' hf'
  rw [hl2] at hl'
  have hm : lam.toNat * (im.toNat + fee.toNat) ≤ 100000 * 20000 := Nat.mul_le_mul hl' (by omega)
  rw [h8, UInt64.toNat_mul, UInt64.toNat_add, Nat.mod_eq_of_lt (a := im.toNat + fee.toNat) (by omega),
    Nat.mod_eq_of_lt (by omega)] at ht'
  exact ht'

/-- `dialsOk` admits only λ with `λ·(im + fee) ≤ 1e8` (r3 #2). -/
theorem dialsOk_tie (lam kink util spread im mm fee launch lTier t0 t1 t2 l1 l2 l3 : UInt64)
    (h : dialsOk lam kink util spread im mm fee launch lTier t0 t1 t2 l1 l2 l3 = true) :
    lam.toNat * (im.toNat + fee.toNat) ≤ 100000000 := by
  unfold dialsOk at h
  exact tieOk_nat lam im fee ((Bool.and_eq_true _ _).mp h).1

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
  SolanaM.require (dialsOk lam kink util spread im mm (← Market.get_tradeFeeBps mData) launch lTier t0 t1 t2 l1 l2 l3)
    RErr.badParams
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
  storeU8  cData CfgOff.version CFG_VERSION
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

/-! ### Coverage records
  Creation never needs more than one CPI per instruction (lean-svm TraceSpillSafe): `Trade` creates a fresh record
  with ONE `CreateAccount` after the Core fill; an address someone pre-funded is initialised by `InitRec`
  (op 7) in two single-CPI steps (Allocate, then Assign), so pre-funding cannot block a portfolio. -/

/-- Canonical record PDA of `(rcfg, takerPfl)` must equal `rec`; returns its bump. -/
@[noinline] def recCanonBump (cfgKey pflKey progId recKey : Ptr) : SolanaM UInt64 := do
  let buf ← stackAlloc 104
  storeU32 buf 0 TAG_REC
  let seeds := buf + 8
  storeU64 seeds 0  buf;    storeU64 seeds 8  4
  storeU64 seeds 16 cfgKey; storeU64 seeds 24 32
  storeU64 seeds 32 pflKey; storeU64 seeds 40 32
  let out := buf + 56
  let bumpPtr := buf + 88
  let rc ← tryFindProgramAddress seeds 3 progId out bumpPtr
  SolanaM.require (rc == 0) RErr.recMismatch
  SolanaM.require (← pubkeyEq out recKey) RErr.recMismatch
  return (← loadU8 bumpPtr 0).toUInt64

/-- Validate an existing record of `(rcfg, takerPfl)`. -/
def checkRec (rec : AccountView) (cfgKey pflKey progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr rec) progId) RErr.recMismatch
  SolanaM.require ((← AccountView.dataLen rec) == RecOff.size) RErr.recMismatch
  let rData := AccountView.dataPtr rec
  SolanaM.require ((← loadU32 rData RecOff.magic) == MAGIC_REC) RErr.recMismatch
  SolanaM.require ((← loadU8 rData RecOff.version) == REC_VERSION) RErr.recMismatch
  requireKeyEq (rData + RecOff.rcfg) cfgKey RErr.recMismatch
  requireKeyEq (rData + RecOff.pfl) pflKey RErr.recMismatch

/-- Write the record header (after the account became ours). -/
def initRecData (rData : Ptr) (cfgKey pflKey : Ptr) (bump : UInt64) : SolanaM Unit := do
  zeroWords rData 0 (RecOff.size >>> 3)
  storeU32 rData RecOff.magic MAGIC_REC
  storeU8  rData RecOff.bump bump.toUInt8
  storeU8  rData RecOff.version REC_VERSION
  pubkeyCopy (rData + RecOff.rcfg) cfgKey
  pubkeyCopy (rData + RecOff.pfl) pflKey

/-- One system CPI on the record PDA, signed with `["plrt", rcfg, takerPfl, bump]`:
    `kind` 0 = CreateAccount(payer → rec, rent, 80, owner = this program), 8 = Allocate(80), 1 = Assign(this program). -/
@[noinline] def recSystemCpi (sysProg payer rec : AccountView) (cfgKey pflKey progId : Ptr) (bump kind : UInt64) :
    SolanaM Unit := do
  let buf ← stackAlloc 328
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  let sbuf  := buf + 240
  let signersArr ← writePdaSigner4 sbuf TAG_REC cfgKey pflKey bump.toUInt8
  if kind == 0 then
    storeU32 data 0 0
    storeU64 data 4 REC_RENT
    storeU64 data 12 RecOff.size
    pubkeyCopy (data + 20) progId
    writeMeta metas        payer 1 1
    writeMeta (metas + 16) rec   1 1
    writeAccountInfo infos        payer
    writeAccountInfo (infos + 56) rec
    writeInstruction buf (AccountView.keyPtr sysProg) metas 2 data 52
    let rc ← sysInvokeSignedC buf infos 2 signersArr 1
    SolanaM.require (rc == 0) rc
  else
    if kind == 8 then
      storeU32 data 0 8
      storeU64 data 4 RecOff.size
    else
      storeU32 data 0 1
      pubkeyCopy (data + 4) progId
    writeMeta metas rec 1 1
    writeAccountInfo infos rec
    writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data (if kind == 8 then 12 else 36)
    let rc ← sysInvokeSignedC buf infos 1 signersArr 1
    SolanaM.require (rc == 0) rc

/-- Replace a record `(rL, rM)` by `(nL, nM)` in the cfg aggregates (saturating: never reverts). -/
def updateAgg (cData : Ptr) (rL : Bool) (rM : UInt64) (nL : Bool) (nM : UInt64) : SolanaM (UInt64 × UInt64) := do
  let rcL ← loadU64 cData CfgOff.rcLong
  let rcS ← loadU64 cData CfgOff.rcShort
  let oL := if rL then rM else 0
  let oS := if rL then 0 else rM
  let l1 := if rcL >= oL then rcL - oL else 0
  let s1 := if rcS >= oS then rcS - oS else 0
  let l2 := satAdd l1 (if nL then nM else 0)
  let s2 := satAdd s1 (if nL then 0 else nM)
  storeU64 cData CfgOff.rcLong l2
  storeU64 cData CfgOff.rcShort s2
  return (l2, s2)

/-- r4 #3: Core's own requirement on an LP that takes `w` (effective) in one covered-exit hand-off (mode 2/3, K:1063-1121):
    the leg IM with the ADL dust margin and the minMm floor (`computeMarginWithAdlFloor` K:282 as `syncLegMargins`
    K:573-575; the worse side's `(oi, raw)`), plus the buyer fee (`computeMarginReq` at `tradeFeeBps`, K:1100-1103), within
    the LP's IM equity `capital + totalLockedMm` (K:420-423). Both terms are monotone in `w`, so every hand-off of a
    covered exit whose LP leg ends ≤ `w` needs no more (up to the per-fill fee ceil atom; spec R22). -/
@[noinline] def lpImCovers (mData : Ptr) (w c : UInt64) : SolanaM Bool := do
  if w == 0 then return true
  let mark ← Market.get_markPrice mData
  let im ← Market.get_imBps mData
  let minMm ← Market.get_minMm mData
  let fee ← Core.Kernels.computeMarginReq w mark (← Market.get_tradeFeeBps mData)
  let imL0 ← Core.Kernels.computeMarginWithAdlFloor w (← Market.get_oiLong mData) (← Market.get_rawBasisLong mData) mark im minMm
  let imS0 ← Core.Kernels.computeMarginWithAdlFloor w (← Market.get_oiShort mData) (← Market.get_rawBasisShort mData) mark im minMm
  let imL := if imL0 < minMm then minMm else imL0
  let imS := if imS0 < minMm then minMm else imS0
  let imW := if imL < imS then imS else imL
  let req := imW + fee
  return req >= imW && req <= c

/-- Post-fill gate + record update (council lean-risk-r2 #1, r3 #1/#4). The fill is split from the measured taker RAW
    legs (model `redN` / `openN` / `covN`, raw-basis units): covered reduction (≤ record), uncovered reduction (hand-off
    of a non-RC position to the LP), opening. A PURE COVERED EXIT (no opening, no uncovered part) is never gated (an
    RC-opened position can always be closed; v2.2 Kani t3). There is no rounding tolerance: raw records are exact
    (`rec_tracks_leg`). Every other fill: on an opening part the LevGuard age gate and the v2.2 taker gate (G:455-491,
    G:361); then the LP side `wGateOk`: W does not grow, or (no hand-off part) ends `≤ N = λ·C/P` on an ACTIVE market.
    `pre` (64 B): `[tbL u8 @0, tbR @8 (raw), tbM @16 (eff), lbL u8 @24, lbM @32 (eff), wb @40, rL u8 @48, rR @56 (raw)]`. -/
@[noinline] def postFillGate (cData mData lpData takerData pre recOut : Ptr) (mid now : UInt64) : SolanaM Unit := do
  let tbL := (← loadU8 pre 0) == 1
  let tbR ← loadU64 pre 8
  let tbM ← loadU64 pre 16
  let lbL := (← loadU8 pre 24) == 1
  let lbM ← loadU64 pre 32
  let wb  ← loadU64 pre 40
  let rL := (← loadU8 pre 48) == 1
  let rR ← loadU64 pre 56
  let (laL, laM) ← legPos lpData mData mid
  let (taL, taR) ← legPos takerData mData mid -- (mutant: effective records)
  let same := taR != 0 && tbR != 0 && taL == tbL
  let red := if tbR == 0 then 0 else if same then (if taR < tbR then tbR - taR else 0) else tbR
  let opening := if taR == 0 then 0 else if same then (if taR > tbR then taR - tbR else 0) else taR
  let rValid := rR != 0 && tbR != 0 && rL == tbL
  let cov := if rValid then (if red < rR then red else rR) else 0
  let unc := red - cov
  -- record: what is left of it on the reduced side, plus the opening part; never more than the live leg (raw)
  let r1 := if rValid then rR - cov else 0
  let r2 := if opening > 0 then (if same then satAdd r1 opening else opening) else r1
  let nM := if taR == 0 then 0 else if r2 < taR then r2 else taR
  let nL := taL && nM != 0
  let (rcL', rcS') ← updateAgg cData rL rR nL nM
  storeU8  recOut 0 (if nL then 1 else 0)
  storeU64 recOut 8 nM
  if opening == 0 && unc == 0 then
    log64 EVT_FILL 0 cov rcL' rcS'
    return ()
  let mark ← Market.get_markPrice mData
  let c ← lpEquity lpData
  let n0 ← nCap c (← loadU64 cData CfgOff.lambdaBps) mark
  if opening > 0 then
    -- LevGuard D-j: no opens before t0 + minAge
    SolanaM.require (now >= (← loadU64 cData CfgOff.t0Slot) + (← loadU64 cData CfgOff.minAgeSlots)) RErr.tooYoung
    let n ← nEff cData n0 mark now
    let users ← usersSide mData taL laL laM
    SolanaM.require (n > 0 && users <= n) RErr.capacityFull
    let taM ← sideEff mData taL taR
    -- crowd: the LP's |position| after the taker's reducing part grows (G:332, G:586); effective units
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
  -- LP side: an open may grow W up to N on an ACTIVE market; a hand-off may not grow W at all
  let active := (← Market.get_status mData) == STATUS_ACTIVE
  let wa ← wLive mData laL laM rcL' rcS'
  SolanaM.require (wGateOk wb wa n0 active (unc > 0)) RErr.lpCapacity
  -- r4 #3: W grows only while the LP can margin all of it in one hand-off at Core's own buyer requirement (`lpImCovers`)
  if wa > wb then
    SolanaM.require (← lpImCovers mData wa c) RErr.lpCapacity
  log64 EVT_FILL wa n0 rcL' rcS'

/-! ### Exit planner (council lean-risk-r4 #1/#2): an exact simulation of Core's Op 11 raw-basis netting

Core refuses a covered exit in states the RC can route around (council lean-risk-r4):
- 103 (`bilateralReduceCore` K:921-926): a mode-1 step that would leave either leg a nonzero raw basis with floor close
  cap 0. On an ADL'd side the LP's leg can sit 1 effective atom above the taker's (an outsider can shape it with one RC
  open), and then the taker's FULL close is exactly such a step; so is the last atom after a cap−1 close;
- 121 (K:1082): the LP's opposite leg is Core dust (raw > 0, close cap 0, e.g. a 1-atom LP leg after an ADL), so
  mode 4 nets 0 and its hand-off into an LP that holds the opposite side is refused.
The RC simulates Core's own state machine (`tradeNettedCore` K:1141-1192 over `tradeCore` modes 0-3, with Core's
`proportionalRawRedU64` / `legCloseCap` / `postAdlRawAddU64` rounding) on the (market, taker, LP) raw state and finds the
first plan Core accepts that is a pure reduction of the taker's leg (flat iff the order is a full close):
  0 `[M4(q)]` (as before);
  1 split `[M4(q1), M4(q2)]`: a first close of `q1` that absorbs the ADL rounding, then the rest (both caps snap);
  3 sweep `[ClearDeadLeg(LP), M4(q)]`: Core Op 13 on the LP's dust leg (WINDDOWN, or the side's oi is 0);
  2 sweep `[M4 reverse(x), M4(q2)]`: the simulation's witness that the LP's dust leg must be cured first; this plan is
    never sent: v6 routes it as a CURE (op 10) then the close (client fullExitRoute);
  4 none passes.
One instruction makes ONE Core fill: lean-svm's TraceSpillSafe gate (SpillSafe.lean:425-437, pin UP-011) refuses a second
CPI that touches the same accounts in one instruction, so a two-step plan is a multi-instruction route in one transaction
(each step is its own RC Trade or the permissionless Core Op 13; client/risk-plan.ts `exitRoute`). In this instruction the
RC sends kind 0's order; for a reduce-only close-all of a kind-1 state the split's first order (so `[close-all,
close-all]` ends flat); otherwise the v3 single order, and Core's refusal stands (spec §2.6 R22). Event 158 reports the
plan. The simulation only changes how Core is called: the post-fill gate still measures the real pre/post legs, so a
mis-simulation can cost a refusal, never a gate. -/

/-- Simulated raw state (64 B): `[oiL @0, oiS @8, rawL @16, rawS @24, side₀ @32, raw₀ @40, side₁ @48, raw₁ @56]`,
    party 0 = taker, 1 = LP; sides as Core (`0` flat, `1` long, `2` short). -/
-- (constant offsets per branch, so lean-svm can bound every access inside the buffer; party ∈ {0, 1})
@[inline] def pSideOff (p : UInt64) : UInt64 := if p == 0 then 32 else 48
@[inline] def pRawOff (p : UInt64) : UInt64 := if p == 0 then 40 else 56
@[inline] def sOiOff (side : UInt64) : UInt64 := if side == 1 then 0 else 8
@[inline] def sRawOff (side : UInt64) : UInt64 := if side == 1 then 16 else 24

def simCopy (dst src : Ptr) : SolanaM Unit := do
  storeU64 dst 0 (← loadU64 src 0); storeU64 dst 8 (← loadU64 src 8)
  storeU64 dst 16 (← loadU64 src 16); storeU64 dst 24 (← loadU64 src 24)
  storeU64 dst 32 (← loadU64 src 32); storeU64 dst 40 (← loadU64 src 40)
  storeU64 dst 48 (← loadU64 src 48); storeU64 dst 56 (← loadU64 src 56)

def simLoad (s mData tData lpData : Ptr) (mid : UInt64) : SolanaM Unit := do
  storeU64 s 0 (← Market.get_oiLong mData)
  storeU64 s 8 (← Market.get_oiShort mData)
  storeU64 s 16 (← Market.get_rawBasisLong mData)
  storeU64 s 24 (← Market.get_rawBasisShort mData)
  let (tL, tR) ← legRaw tData mid
  storeU64 s 32 (if tR == 0 then 0 else if tL then 1 else 2)
  storeU64 s 40 tR
  let (lL, lR) ← legRaw lpData mid
  storeU64 s 48 (if lR == 0 then 0 else if lL then 1 else 2)
  storeU64 s 56 lR

/-- Core `legCloseCapU64` (K:1128) of party `p` on `side` in the simulated state. -/
@[noinline] def simCap (s : Ptr) (p side : UInt64) : SolanaM UInt64 := do
  let ps ← loadU64 s (pSideOff p)
  let r ← loadU64 s (pRawOff p)
  if side == 0 || ps != side || r == 0 then return 0
  let oi ← loadU64 s (sOiOff side)
  let raw ← loadU64 s (sRawOff side)
  if oi == 0 || raw == 0 then return 0
  if oi == raw then return (if r < oi then r else oi)
  let q ← mulDiv64 r oi raw
  return (if q < oi then q else oi)

/-- Core `sideCapAndRedU64` (K:888) without failing: the raw burn, or 0 where Core refuses (Core's burn is always > 0). -/
@[noinline] def simCapRed (oi rM rLeg qty : UInt64) : SolanaM UInt64 := do
  if !(qty <= oi && rLeg > 0 && rM > 0) then return 0
  let cap ← if oi == rM then pure (if rLeg < oi then rLeg else oi)
            else do let q ← mulDiv64 rLeg oi rM; pure (if q < oi then q else oi)
  if qty > cap then return 0
  let red0 ← Core.Kernels.proportionalRawRedU64 qty rLeg rM oi
  let red := if qty == cap then rLeg else red0
  if red > 0 && rLeg >= red && rM >= red then return red
  return 0

def simDebit (s : Ptr) (p r : UInt64) : SolanaM Unit := do
  let x := (← loadU64 s (pRawOff p)) - r
  storeU64 s (pRawOff p) x
  if x == 0 then storeU64 s (pSideOff p) 0

def simCredit (s : Ptr) (p side r : UInt64) : SolanaM Unit := do
  storeU64 s (pSideOff p) side
  storeU64 s (pRawOff p) ((← loadU64 s (pRawOff p)) + r)

/-- Core `tradeCore` mode 1 (K:1012-1050, `bilateralReduceCore` K:900-934): `pL` sells its long, `pS` buys back its short. -/
@[noinline] def simM1 (s : Ptr) (pL pS qty : UInt64) : SolanaM Bool := do
  if qty == 0 then return false
  if (← loadU64 s (pSideOff pL)) != 1 || (← loadU64 s (pSideOff pS)) != 2 then return false
  let oiL ← loadU64 s 0
  let oiS ← loadU64 s 8
  let rML ← loadU64 s 16
  let rMS ← loadU64 s 24
  let rL ← loadU64 s (pRawOff pL)
  let rS ← loadU64 s (pRawOff pS)
  let redL ← simCapRed oiL rML rL qty
  let redS ← simCapRed oiS rMS rS qty
  if redL == 0 || redS == 0 then return false
  let oiL' := oiL - qty
  let oiS' := oiS - qty
  let rML' := rML - redL
  let rMS' := rMS - redS
  if !(oiL' <= rML' && oiS' <= rMS') then return false
  if rL - redL > 0 then
    if (← Core.Kernels.legCloseCap (rL - redL) oiL' rML') == 0 then return false
  if rS - redS > 0 then
    if (← Core.Kernels.legCloseCap (rS - redS) oiS' rMS') == 0 then return false
  storeU64 s 0 oiL'
  storeU64 s 8 oiS'
  storeU64 s 16 rML'
  storeU64 s 24 rMS'
  simDebit s pL redL
  simDebit s pS redS
  return true

/-- Core `tradeCore` mode 2 / 3 (K:1063-1121): `pSell` hands `qty` of its `side` leg to `pBuy` (flat or same side). -/
@[noinline] def simM23 (s : Ptr) (pSell pBuy side qty : UInt64) : SolanaM Bool := do
  if qty == 0 then return false
  let oi ← loadU64 s (sOiOff side)
  let rM ← loadU64 s (sRawOff side)
  if !(oi > 0 && qty <= oi) then return false
  if (← loadU64 s (pSideOff pSell)) != side then return false
  let sb ← loadU64 s (pSideOff pBuy)
  if !(sb == 0 || sb == side) then return false
  let rSell ← loadU64 s (pRawOff pSell)
  let x ← simCapRed oi rM rSell qty
  if x == 0 then return false
  if rSell - x > 0 then
    if (← Core.Kernels.legCloseCap (rSell - x) oi rM) == 0 then return false
  simDebit s pSell x
  simCredit s pBuy side x
  return true

/-- Core `postAdlRawAddU64` (K:527) without failing (0 where Core refuses; its result is ≥ qty > 0 otherwise). -/
@[noinline] def simRawAdd (qty oi raw : UInt64) : SolanaM UInt64 := do
  if raw == 0 then return qty
  if oi == 0 || oi > raw then return 0
  if oi == raw then return qty
  let r ← mulDiv64 qty raw oi
  return (if r < qty then qty else r)

/-- Core `tradeCore` mode 0 (K:952-1010) raw flow: `pL` opens long, `pS` opens short (ACTIVE only). -/
@[noinline] def simM0 (s : Ptr) (pL pS qty : UInt64) (active : Bool) : SolanaM Bool := do
  if qty == 0 || !active then return false
  let sL ← loadU64 s (pSideOff pL)
  let sS ← loadU64 s (pSideOff pS)
  if !((sL == 0 || sL == 1) && (sS == 0 || sS == 2)) then return false
  let oiL ← loadU64 s 0
  let oiS ← loadU64 s 8
  let rML ← loadU64 s 16
  let rMS ← loadU64 s 24
  let aL ← simRawAdd qty oiL rML
  let aS ← simRawAdd qty oiS rMS
  if aL == 0 || aS == 0 then return false
  let oiL' := oiL + qty
  let oiS' := oiS + qty
  let rML' := rML + aL
  let rMS' := rMS + aS
  if oiL' < oiL || oiS' < oiS || rML' < rML || rMS' < rMS then return false
  if !(oiL' <= rML' && oiS' <= rMS') then return false
  let nL := (← loadU64 s (pRawOff pL)) + aL
  let nS := (← loadU64 s (pRawOff pS)) + aS
  if (← Core.Kernels.legCloseCap nL oiL' rML') == 0 then return false
  if (← Core.Kernels.legCloseCap nS oiS' rMS') == 0 then return false
  storeU64 s 0 oiL'
  storeU64 s 8 oiS'
  storeU64 s 16 rML'
  storeU64 s 24 rMS'
  simCredit s pL 1 aL
  simCredit s pS 2 aS
  return true

/-- Core `tradeNettedCore` (K:1141-1192): `pB` buys `qty` from `pSl` (close both, hand off, open the rest). -/
@[noinline] def simM4 (s : Ptr) (pB pSl qty : UInt64) (active : Bool) : SolanaM Bool := do
  if qty == 0 then return false
  let closeB ← simCap s pB 2
  let closeS ← simCap s pSl 1
  let minCS := if closeB < closeS then closeB else closeS
  let cBoth := if qty < minCS then qty else minCS
  if cBoth > 0 then
    let ok ← simM1 s pSl pB cBoth
    if !ok then return false
  let rem1 := qty - cBoth
  if rem1 == 0 then return true
  let remS ← simCap s pSl 1
  let remB ← simCap s pB 2
  let cHo := if remS > 0 then (if rem1 < remS then rem1 else remS)
             else if remB > 0 then (if rem1 < remB then rem1 else remB) else 0
  if remS > 0 then
    let ok ← simM23 s pSl pB 1 cHo
    if !ok then return false
  else if remB > 0 then
    let ok ← simM23 s pB pSl 2 cHo
    if !ok then return false
  let rem2 := rem1 - cHo
  if rem2 == 0 then return true
  simM0 s pB pSl rem2 active

/-- Core Op 13 `ClearDeadLeg` (TL:382-426) of the LP's leg, only a dust leg (close cap 0): WINDDOWN, or the side's oi is 0. -/
@[noinline] def simClearLp (s : Ptr) (winddown : Bool) : SolanaM Bool := do
  let side ← loadU64 s 48
  let r ← loadU64 s 56
  if side == 0 || r == 0 then return false
  if (← simCap s 1 side) != 0 then return false
  let oi ← loadU64 s (sOiOff side)
  let raw ← loadU64 s (sRawOff side)
  if (!winddown && oi != 0) || raw < r then return false
  let oiRed ← if !winddown || oi == 0 then pure 0 else if r == raw then pure oi else mulDiv64 r oi raw
  if oiRed > oi then return false
  storeU64 s (sOiOff side) (oi - oiRed)
  storeU64 s (sRawOff side) (raw - r)
  storeU64 s 48 0
  storeU64 s 56 0
  return true

/-- Reducing-order sizing (r3 #1 clamp + Core netting), on the simulated state. For an order that reduces the taker's
    leg with `qty ≤ capT`: when the LP's opposite leg can absorb only part (`0 < cLP < qty`), Core's mode 4 first closes
    `cLP` bilaterally (mode 1) and hands off the rest (mode 2/3) capped at the taker's REMAINING close cap; on an ADL'd side
    that cap can be 1 below `qty − cLP`, and Core would then OPEN the 1-atom remainder (a flip). The order is capped there
    (Core's own `sideCapAndRedU64` K:888 burn and `legCloseCap` K:246), so a reducing order never opens anything. -/
@[noinline] def simReduceQty (s : Ptr) (tLong : Bool) (capT qty : UInt64) : SolanaM UInt64 := do
  if qty > capT then return qty
  let cLP ← simCap s 1 (if tLong then 2 else 1)
  if cLP == 0 || cLP >= qty then return qty
  let oiT ← loadU64 s (if tLong then 0 else 8)
  let rawT ← loadU64 s (if tLong then 16 else 24)
  let tbR ← loadU64 s 40
  let red1 ← simCapRed oiT rawT tbR cLP
  if red1 == 0 then return qty
  let cap2 ← Core.Kernels.legCloseCap (tbR - red1) (oiT - cLP) (rawT - red1)
  let rest := qty - cLP
  return cLP + (if rest < cap2 then rest else cap2)

/-- Simulate plan `kind` (0 single, 1 split, 2 grow, 3 sweep) on a copy `w` of `s0`. The last order is the RC's sizing
    of the taker's whole remaining close cap for a full close, else `qty` (0), `qty − q1` (1) or `qty + q1` (2). Returns
    that last order when Core accepts every step and the plan is a pure reduction of the taker's leg (flat iff `full`),
    else 0; `w` then holds the simulated end state. -/
@[noinline] def simPlan (s0 w : Ptr) (kind q1 qty : UInt64) (tBuys full active winddown : Bool) : SolanaM UInt64 := do
  simCopy w s0
  let tSide ← loadU64 w 32
  let tR0 ← loadU64 w 40
  if tSide == 0 || tR0 == 0 then return 0
  let pB : UInt64 := if tBuys then 0 else 1
  let pSl : UInt64 := if tBuys then 1 else 0
  if kind == 1 then
    if q1 == 0 || q1 >= qty then return 0
    let ok ← simM4 w pB pSl q1 active
    if !ok then return 0
  else if kind == 2 then
    if q1 == 0 then return 0
    let ok ← simM4 w pSl pB q1 active
    if !ok then return 0
  else if kind == 3 then
    let ok ← simClearLp w winddown
    if !ok then return 0
  if (← loadU64 w 32) != tSide then return 0
  let capT ← simCap w 0 tSide
  let want := if full then capT else if kind == 1 then qty - q1 else if kind == 2 then qty + q1 else qty
  if want == 0 then return 0
  let q2 ← simReduceQty w (tSide == 1) capT want
  let ok ← simM4 w pB pSl q2 active
  if !ok then return 0
  let tS ← loadU64 w 32
  let tR ← loadU64 w 40
  if full then return (if tR == 0 then q2 else 0)
  return (if tS == tSide && tR != 0 && tR < tR0 then q2 else 0)

/-- Split candidates: the taker's hint (data @24), `qty − 1 … qty − 12` (a first close absorbing the ADL rounding), `1 … 4`. -/
def planCand (i qty hint : UInt64) : UInt64 :=
  if i == 0 then hint else if i <= 12 then (if qty > i then qty - i else 0) else i - 12

def planSplitLoop (s0 w out : Ptr) (qty hint : UInt64) (tBuys full active wd : Bool) (i : UInt64) : SolanaM Bool := do
  if _h : i < 17 then
    let q1 := planCand i qty hint
    let q2 ← if q1 == 0 || q1 >= qty then pure 0 else simPlan s0 w 1 q1 qty tBuys full active wd
    if q2 != 0 then
      storeU64 out 0 1
      storeU64 out 8 q1
      storeU64 out 16 q2
      return true
    planSplitLoop s0 w out qty hint tBuys full active wd (i + 1)
  else
    return false
termination_by (17 - i.toNat)
decreasing_by
  have hlt : i.toNat < 17 := UInt64.lt_iff_toNat_lt.mp _h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Exit plan for a reducing order of `qty` (≤ the taker's close cap): `out = [kind @0, q1 @8, q2 @16, burn @24]`, burn =
    the taker's simulated raw burn (`u64::MAX` when no plan passed: then `[M4(q2)]` as before and Core decides). -/
def planFin (s0 w out : Ptr) : SolanaM Unit := do
  let tR0 ← loadU64 s0 40
  let tS0 ← loadU64 s0 32
  let tS ← loadU64 w 32
  let tR ← loadU64 w 40
  storeU64 out 24 (if tR <= tR0 && (tS == 0 || tS == tS0) then tR0 - tR else 0xFFFFFFFFFFFFFFFF)

def planSet (out : Ptr) (kind q1 q2 : UInt64) : SolanaM Unit := do
  storeU64 out 0 kind
  storeU64 out 8 q1
  storeU64 out 16 q2

@[noinline] def planExit (s0 w out : Ptr) (qty hint : UInt64) (tBuys full active wd : Bool) : SolanaM Unit := do
  let q0 ← simPlan s0 w 0 0 qty tBuys full active wd
  if q0 != 0 then
    planSet out 0 0 q0
    planFin s0 w out
    return ()
  if (← planSplitLoop s0 w out qty hint tBuys full active wd 0) then
    planFin s0 w out
    return ()
  let q3 ← simPlan s0 w 3 0 qty tBuys full active wd
  if q3 != 0 then
    planSet out 3 0 q3
    planFin s0 w out
    return ()
  let g1 ← simPlan s0 w 2 1 qty tBuys full active wd
  if g1 != 0 then
    planSet out 2 1 g1
    planFin s0 w out
    return ()
  let g2 ← simPlan s0 w 2 2 qty tBuys full active wd
  if g2 != 0 then
    planSet out 2 2 g2
    planFin s0 w out
    return ()
  let g3 ← simPlan s0 w 2 3 qty tBuys full active wd
  if g3 != 0 then
    planSet out 2 3 g3
    planFin s0 w out
    return ()
  -- no plan passes: the old single order (Core's refusal stands; spec R22)
  let tSide ← loadU64 s0 32
  planSet out 4 0 (← simReduceQty s0 (tSide == 1) (← simCap s0 0 tSide) qty)
  storeU64 out 24 0xFFFFFFFFFFFFFFFF

/-- The taker's simulated raw burn of one mode-4 order `q` (`u64::MAX` when the simulation refuses it or it would flip). -/
@[noinline] def simBurn (s0 w : Ptr) (q : UInt64) (tBuys active : Bool) : SolanaM UInt64 := do
  simCopy w s0
  let ok ← simM4 w (if tBuys then 0 else 1) (if tBuys then 1 else 0) q active
  let tR0 ← loadU64 s0 40
  let tS0 ← loadU64 s0 32
  let tS ← loadU64 w 32
  let tR ← loadU64 w 40
  return (if ok && tR <= tR0 && (tS == 0 || tS == tS0) then tR0 - tR else 0xFFFFFFFFFFFFFFFF)

/-- The taker's Core Op 11 mode-4 fill against the LP (`buys` = the taker buys). -/
def cpiTaker (percProg dex mkt lpPfl rcPda takerPfl takerOwner : AccountView) (buys : Bool) (q px : UInt64)
    (trailStart : AccountView) (nTrail : UInt64) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  if buys then
    cpiTrade percProg dex mkt takerPfl takerOwner lpPfl rcPda q px trailStart nTrail cfgKeyPtr bump
  else
    cpiTrade percProg dex mkt lpPfl rcPda takerPfl takerOwner q px trailStart nTrail cfgKeyPtr bump

/-- Op 1 `Trade`: taker vs the RC-owned LP. -/
def handleTrade (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 10 && n <= 18 && ix.len >= 24) Err.invalidInstructionData
  let percProg   ← AccountView.nextCursor rcfg
  let dex        ← AccountView.nextCursor percProg
  let mkt        ← AccountView.nextCursor dex
  let lpPfl      ← AccountView.nextCursor mkt
  let rcPda      ← AccountView.nextCursor lpPfl
  let takerPfl   ← AccountView.nextCursor rcPda
  let takerOwner ← AccountView.nextCursor takerPfl
  let takerRec   ← AccountView.nextCursor takerOwner
  let sysProg    ← AccountView.nextCursor takerRec
  requireNonDup rcfg; requireNonDup percProg; requireNonDup dex; requireNonDup mkt
  requireNonDup lpPfl; requireNonDup rcPda; requireNonDup takerPfl; requireNonDup takerOwner
  requireNonDup takerRec; requireNonDup sysProg
  checkCfg rcfg progId
  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable takerRec) Err.invalidAccountData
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
  let flags ← loadU8 ix.ptr 3
  -- v6 (council lean-risk-r6 veto): the v5 LIFT (flags 2, a Core mode-0 open: Core 114 at maxOi) is removed; the OI-neutral
  -- reserve ops 10/11 replace it on every exit path
  SolanaM.require (flags <= 1) RErr.badParams
  let qtyIn ← loadU64 ix.ptr 8
  let limitPx ← loadU64 ix.ptr 16
  let hint ← if ix.len >= 32 then loadU64 ix.ptr 24 else pure 0
  SolanaM.require (qtyIn > 0) RErr.badParams
  -- coverage record: bound, or created after the fill (first RC fill of this portfolio)
  let cfgKey := AccountView.keyPtr rcfg
  let pflKey := AccountView.keyPtr takerPfl
  let fresh ← pubkeyEq (AccountView.ownerPtr takerRec) progId
  let newBump ← if fresh then do
      checkRec takerRec cfgKey pflKey progId
      pure 256
    else do
      checkSystemProg sysProg
      SolanaM.require ((← AccountView.lamports takerRec) == 0) RErr.recMismatch -- pre-funded: InitRec (op 7) first
      recCanonBump cfgKey pflKey progId (AccountView.keyPtr takerRec)
  let rData := AccountView.dataPtr takerRec
  let rL ← if newBump == 256 then pure ((← loadU8 rData RecOff.isLong) == 1) else pure false
  let rM ← if newBump == 256 then loadU64 rData RecOff.mag else pure 0
  let mData := AccountView.dataPtr mkt
  let lpData := AccountView.dataPtr lpPfl
  let tData := AccountView.dataPtr takerPfl
  let mid ← loadU64 cData CfgOff.marketId
  let now ← Core.Kernels.getClockSlot
  noteBadDebt cData mData now
  -- pre-fill state: taker raw leg (record units) and effective leg, LP effective leg, W at the pre-fill (oi, raw)
  let (tbL, tbR) ← legPos tData mData mid -- (mutant: effective records)
  let tbM ← if tbR == 0 then pure 0 else sideEff mData tbL tbR
  let (lbL, lbM) ← legPos lpData mData mid
  let wb ← wLive mData lbL lbM (← loadU64 cData CfgOff.rcLong) (← loadU64 cData CfgOff.rcShort)
  let buys := takerBuys == 1
  -- a reducing order: the taker holds a leg and trades against it
  let reducing := tbR != 0 && tbL != buys
  SolanaM.require (flags != 1 || reducing) RErr.badParams
  let capT ← if reducing then Core.Kernels.legCloseCapU64 mData tData mid (if tbL then SIDE_LONG else SIDE_SHORT)
             else pure 0
  -- reduce-only (flag bit 0): clamp to Core's close cap of the leg ("close all" = qty u64::MAX)
  let qty1 := if flags == 1 && qtyIn > capT then capT else qtyIn
  SolanaM.require (qty1 > 0) RErr.badParams
  -- exit plan (council lean-risk-r4 #1/#2): an exact simulation of Core's netting finds how Core accepts the reducing order
  -- (spec §2.2 v4). ONE Core fill per instruction (lean-svm TraceSpillSafe refuses a second CPI on the same accounts,
  -- SpillSafe.lean:425-437): a single order the simulation accepts is sent; reduce-only close-all on a split state sends
  -- the split's first order (a second close-all ends flat); every other plan is a multi-instruction route the client
  -- builds (client/risk-plan.ts `exitRoute`); the RC then sends the v3 single order and Core decides
  -- [s0 64 | sw 64 | plan 32 | recOut 16 | pre 64] (one buffer, allocated before any branch)
  let sim ← stackAlloc 240
  let s0 := sim
  let sw := sim + 64
  let plan := sim + 128
  planSet plan 0 0 qty1
  storeU64 plan 24 0xFFFFFFFFFFFFFFFF
  if reducing && qty1 <= capT then
    simLoad s0 mData tData lpData mid
    let st ← Market.get_status mData
    planExit s0 sw plan qty1 hint buys (qty1 == capT) (st == STATUS_ACTIVE) (st == STATUS_WINDDOWN)
  let kind ← loadU64 plan 0
  let q1 ← loadU64 plan 8
  let q2 ← loadU64 plan 16
  let simOk := reducing && qty1 <= capT
  let qty ← if !simOk || kind == 0 || kind == 4 then pure q2
            else if flags == 1 && kind == 1 then pure q1
            else simReduceQty s0 tbL capT qty1
  let burn ← if simOk then simBurn s0 sw qty buys ((← Market.get_status mData) == STATUS_ACTIVE)
             else pure 0xFFFFFFFFFFFFFFFF
  -- covered exit quote (r3 #3): a reducing order whose (simulated) raw burn the record covers trades at exactly mark, so
  -- Core skips the spread-payer IM check (K:1055-1059); a leg the record covers whole always qualifies
  let rValid := newBump == 256 && rM != 0 && rL == tbL && reducing && qty1 <= capT
  let exitQuote := rValid && (rM >= tbR || burn <= rM)
  let mark ← Market.get_markPrice mData
  let c ← lpEquity lpData
  let n0 ← nCap c (← loadU64 cData CfgOff.lambdaBps) mark
  let nPre ← nEff cData n0 mark now
  -- opening part of this fill for the taker (G:721)
  let sameDir := tbM == 0 || tbL == buys
  let opening := if sameDir then qty else (if qty > tbM then qty - tbM else 0)
  -- util fee only on the opening part (a reduce/close never computes it: council lean-risk-r1 #3);
  -- pro-rata rounded up, toward the LP (r1 #6)
  let uf ← if opening == 0 then pure 0 else do
    let usersPre ← usersSide mData buys lbL lbM
    let usersEst ← checkedAdd64 usersPre opening
    utilFee usersEst nPre (← loadU64 cData CfgOff.kinkBps) (← loadU64 cData CfgOff.utilMaxBps)
  let ufFill ← if opening == 0 || uf == 0 then pure 0 else mulDiv64Ceil uf opening qty
  let feeBps := (← loadU64 cData CfgOff.spreadBps) + ufFill
  let px0 ← if buys then mulDiv64Ceil mark (BPS_DEN + feeBps) BPS_DEN
            else mulDiv64 mark (BPS_DEN - feeBps) BPS_DEN
  -- inside Core's exec clamp |px − mark| ≤ ⌊mark·(im−mm)/1e4⌋ (K:836-839) after rounding (council r2 #4)
  let im0 ← Market.get_imBps mData
  let mm0 ← Market.get_mmBps mData
  let slip ← mulDiv64 mark (if im0 > mm0 then im0 - mm0 else 0) BPS_DEN
  let px := if exitQuote then mark
            else if buys then (if px0 > mark + slip then mark + slip else px0)
            else (if px0 + slip < mark then mark - slip else px0)
  if limitPx != 0 then
    SolanaM.require (if buys then px <= limitPx else px >= limitPx) RErr.limitPrice
  let trailStart ← if n > 10 then AccountView.nextCursor sysProg else pure 0
  let bump ← loadU8 cData CfgOff.bump
  cpiTaker percProg dex mkt lpPfl rcPda takerPfl takerOwner buys qty px trailStart (n - 10) (AccountView.keyPtr rcfg) bump
  log64 EVT_PLAN kind q1 qty burn
  let recOut := sim + 160
  let pre := sim + 176
  storeU8  pre 0 (if tbL then 1 else 0)
  storeU64 pre 8 tbR
  storeU64 pre 16 tbM
  storeU8  pre 24 (if lbL then 1 else 0)
  storeU64 pre 32 lbM
  storeU64 pre 40 wb
  storeU8  pre 48 (if rL then 1 else 0)
  storeU64 pre 56 rM
  postFillGate cData mData lpData tData pre recOut mid now
  -- best-effort ratchet touch on the post-fill LP equity (G: post-fill writer)
  let c' ← lpEquity lpData
  let tgt ← liveTarget cData mData c' now
  ratchetTouch cData tgt now
  if newBump != 256 then
    recSystemCpi sysProg takerOwner takerRec cfgKey pflKey progId newBump 0
    initRecData rData cfgKey pflKey newBump
  storeU8  rData RecOff.isLong (← loadU8 recOut 0)
  storeU64 rData RecOff.mag (← loadU64 recOut 8)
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
    (← Market.get_mmBps mData) (← Market.get_tradeFeeBps mData) (← loadU64 cData CfgOff.lLaunch) (← loadU64 cData CfgOff.lTier)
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

/-- Op 5 `LpWithdraw` (lp authority): Core Op 7, then the lock `W ≤ N(C_after)` with
    `W = max(s + rcL, rcS − s)` (effective units at the live `(oi, raw)`): v2.2's `max(uL, uS) ≤ N` (W:42398) restricted to RC-routed OI plus the LP's own
    position. P2P OI never enters W (council lean-risk-r1 #2), and a hand-off only enters it through the gated RC
    fill that made it (≤ N at that fill, at the RC's price; council lean-risk-r2 #3). A stale record is cleared by
    anyone with `SyncRec`. -/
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
  let (lL, lM) ← legPos lpData mData (← loadU64 cData CfgOff.marketId)
  let w ← wLive mData lL lM (← loadU64 cData CfgOff.rcLong) (← loadU64 cData CfgOff.rcShort)
  let c ← lpEquity lpData
  let nc ← nCap c (← loadU64 cData CfgOff.lambdaBps) (← Market.get_markPrice mData)
  SolanaM.require (w <= nc) RErr.oiLock
  -- r4 #3: nor below what the LP needs to take all of W in one covered-exit hand-off (`lpImCovers`)
  SolanaM.require (← lpImCovers mData w c) RErr.oiLock
  log64 EVT_LPWD amount c nc w

/-- Op 6 `SyncRec` (permissionless): clamp a record to its portfolio's live RAW leg on the cfg's market
    (`r ≤ rawBasis`, same side, else 0). ADL never changes a leg's raw basis, so a sync after ADL changes nothing; it
    clears records of positions moved away P2P or liquidated. A record never grows here. A portfolio that is no longer a live Core
    portfolio counts as flat. -/
def handleSyncRec (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 4) Err.invalidInstructionData
  let rec      ← AccountView.nextCursor rcfg
  let takerPfl ← AccountView.nextCursor rec
  let mkt      ← AccountView.nextCursor takerPfl
  requireNonDup rcfg; requireNonDup rec; requireNonDup takerPfl; requireNonDup mkt
  checkCfg rcfg progId
  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable rec) Err.invalidAccountData
  let cData := AccountView.dataPtr rcfg
  checkBoundMkt mkt cData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr rec) progId) RErr.recMismatch
  SolanaM.require ((← AccountView.dataLen rec) == RecOff.size) RErr.recMismatch
  let rData := AccountView.dataPtr rec
  SolanaM.require ((← loadU32 rData RecOff.magic) == MAGIC_REC) RErr.recMismatch
  SolanaM.require ((← loadU8 rData RecOff.version) == REC_VERSION) RErr.recMismatch
  requireKeyEq (rData + RecOff.rcfg) (AccountView.keyPtr rcfg) RErr.recMismatch
  requireKeyEq (rData + RecOff.pfl) (AccountView.keyPtr takerPfl) RErr.recMismatch
  let live := (← pubkeyEq (AccountView.ownerPtr takerPfl) (cData + CfgOff.percProg)) &&
    (← AccountView.dataLen takerPfl) == PflOff.size
  let (pL, pM) ← if live then do
      if (← loadU32 (AccountView.dataPtr takerPfl) 0) == MAGIC_PORTFOLIO then
        legPos (AccountView.dataPtr takerPfl) (AccountView.dataPtr mkt) (← loadU64 cData CfgOff.marketId)
      else pure (false, 0)
    else pure (false, 0)
  let rL := (← loadU8 rData RecOff.isLong) == 1
  let rM ← loadU64 rData RecOff.mag
  let nM := if pM == 0 || pL != rL then 0 else if rM < pM then rM else pM
  let nL := rL && nM != 0
  let (l2, s2) ← updateAgg cData rL rM nL nM
  storeU8  rData RecOff.isLong (if nL then 1 else 0)
  storeU64 rData RecOff.mag nM
  log64 EVT_SYNC rM nM l2 s2

/-- Op 7 `InitRec` `[rcfg, payer(S,W), takerPfl, takerRec(W), systemProgram]` (anyone may pay): create the record of a
    Core portfolio ahead of its first RC fill. One system CPI per call: fresh address → CreateAccount; an address
    someone pre-funded → Allocate (the caller tops it up to the rent minimum in the same tx), then a second call
    Assigns it to this program and writes the header. An existing record is left as it is. -/
def handleInitRec (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 5) Err.invalidInstructionData
  let payer    ← AccountView.nextCursor rcfg
  let takerPfl ← AccountView.nextCursor payer
  let rec      ← AccountView.nextCursor takerPfl
  let sysProg  ← AccountView.nextCursor rec
  requireNonDup rcfg; requireNonDup payer; requireNonDup takerPfl; requireNonDup rec; requireNonDup sysProg
  checkCfg rcfg progId
  let cData := AccountView.dataPtr rcfg
  requireKeyEq (AccountView.ownerPtr takerPfl) (cData + CfgOff.percProg) RErr.progMismatch
  SolanaM.require ((← AccountView.dataLen takerPfl) == PflOff.size) Err.invalidAccountData
  let cfgKey := AccountView.keyPtr rcfg
  let pflKey := AccountView.keyPtr takerPfl
  if (← pubkeyEq (AccountView.ownerPtr rec) progId) then
    checkRec rec cfgKey pflKey progId
    return ()
  checkSystemProg sysProg
  SolanaM.require (← AccountView.isWritable rec) Err.invalidAccountData
  let bump ← recCanonBump cfgKey pflKey progId (AccountView.keyPtr rec)
  let rData := AccountView.dataPtr rec
  if (← AccountView.lamports rec) == 0 then
    SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
    recSystemCpi sysProg payer rec cfgKey pflKey progId bump 0
    initRecData rData cfgKey pflKey bump
  else if (← AccountView.dataLen rec) == 0 then
    recSystemCpi sysProg payer rec cfgKey pflKey progId bump 8
  else
    SolanaM.require ((← AccountView.dataLen rec) == RecOff.size) RErr.recMismatch
    recSystemCpi sysProg payer rec cfgKey pflKey progId bump 1
    initRecData rData cfgKey pflKey bump

/-! ### v6 reserves (council lean-risk-r6 veto): RC-owned inventory for OI-neutral exit steps

After an ADL leaves the LP a Core-dust leg (raw > 0, close cap 0, K:246), every hand-off into the LP on the other side is
refused 121 (K:1082). On ACTIVE with side oi > 0 Core lets that leg change only by a mode-0 open (Core 114 once anyone holds
OI at `maxOi`, K:977: the r6 veto) or by a mode-2/3 hand-off from a portfolio that already holds the same side with close
cap ≥ 1 (OI-invariant, K:1062-1121). v6 gives the RC such portfolios: a **reserve** is a Core portfolio of the bound dex owned
by this cfg's rcPda other than the LP (op 8; only this program can create one, Core Op 5 needs the owner's signature,
TypedAccounts:64-68). Two reserves are seeded against each other (op 9, mode 0 between two RC portfolios, net zero) and
funded by anyone (Core Op 6). Every v6 exit step is then a Core mode 1/2/3 fill (never mode 0, so never 114 / 115), into a
receiver on the same side or flat (never 121), sized by the rounding rule of spec §2.7 (never 103, `exit_route_ok`):
  10 CURE (permissionless, ACTIVE): a reserve on the LP's dust side hands ONE atom into the LP's dust leg (cap ≥ 1 after);
  11 kind 0 SINK (holder signs): ≤ SINK_MAX atoms of the holder's leg into a reserve on her side (or flat);
  11 kind 1 GIVE (holder signs, ACTIVE): one atom from a same-side reserve above RES_FLOOR into the holder's own dust leg.
Each op checks after the fill that neither side's open interest grew. All fills are at mark (no spread, no fee to the RC). -/

/-- Admission of a CURE (op 10), the decision the handler calls verbatim. -/
def cureOk (active : Bool) (lpRaw lpCap : UInt64) (resSame : Bool) (resCap : UInt64) : Bool :=
  active && lpRaw != 0 && lpCap == 0 && resSame && resCap >= RES_MIN
/-- Admission of a SINK of `q` (op 11 kind 0): a reduction of at most SINK_MAX within the holder's close cap, into a reserve on
    her side or flat. -/
def sinkOk (q cap : UInt64) (resOk : Bool) : Bool := q != 0 && q <= SINK_MAX && q <= cap && resOk
/-- Admission of a GIVE (op 11 kind 1): the holder's own leg is Core dust and her record covers that side; the reserve is on
    her side above RES_FLOOR (the rest of its inventory is kept for CUREs). -/
def giveOk (active : Bool) (raw cap : UInt64) (covered resSame : Bool) (resCap : UInt64) : Bool :=
  active && raw != 0 && cap == 0 && covered && resSame && resCap > RES_FLOOR

/-- v6: the RC's reserve gates admit every step of the exit route (`ExitN.exit_route_ok`): a SINK of 1..SINK_MAX within the
    close cap, a CURE of an LP dust leg from a reserve with cap ≥ RES_MIN, a GIVE into an own dust leg from a reserve above
    RES_FLOOR. -/
theorem route_gates_ok :
    (∀ q cap : UInt64, q.toNat ≤ cap.toNat → 1 ≤ q.toNat → q.toNat ≤ 4 → sinkOk q cap true = true) ∧
    (∀ raw resCap : UInt64, raw ≠ 0 → 3 ≤ resCap.toNat → cureOk true raw 0 true resCap = true) ∧
    (∀ raw resCap : UInt64, raw ≠ 0 → 256 < resCap.toNat → giveOk true raw 0 true true resCap = true) := by
  refine ⟨fun q cap h1 h2 h3 => ?_, fun raw rc h1 h2 => ?_, fun raw rc h1 h2 => ?_⟩
  · have : q ≠ 0 := by intro e; subst e; simp at h2
    simp [sinkOk, SINK_MAX, this, UInt64.le_iff_toNat_le]; omega
  · simp [cureOk, RES_MIN, h1, UInt64.le_iff_toNat_le]; omega
  · simp [giveOk, RES_FLOOR, h1, UInt64.lt_iff_toNat_lt]; omega
/-- v6 drain guards: a CURE needs ACTIVE, an LP Core-dust leg and a same-side reserve with cap ≥ RES_MIN; a GIVE needs ACTIVE,
    the holder's own covered dust leg and a reserve above RES_FLOOR; a SINK is 1..SINK_MAX atoms within the close cap. -/
theorem reserve_drain_guards :
    (∀ a raw cap s rc, cureOk a raw cap s rc = true → a = true ∧ raw ≠ 0 ∧ cap = 0 ∧ s = true ∧ 3 ≤ rc.toNat) ∧
    (∀ a raw cap cv s rc, giveOk a raw cap cv s rc = true → a = true ∧ raw ≠ 0 ∧ cap = 0 ∧ cv = true ∧ s = true ∧ 256 < rc.toNat) ∧
    (∀ q cap r, sinkOk q cap r = true → q ≠ 0 ∧ q.toNat ≤ 4 ∧ q.toNat ≤ cap.toNat ∧ r = true) := by
  refine ⟨fun a raw cap s rc h => ?_, fun a raw cap cv s rc h => ?_, fun q cap r h => ?_⟩
  · simp only [cureOk, RES_MIN, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · simp only [giveOk, RES_FLOOR, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, gt_iff_lt, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · simp only [sinkOk, SINK_MAX, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, UInt64.le_iff_toNat_le] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- v6 reserve: a Core portfolio of the bound dex whose Core owner is this cfg's rcPda, other than the LP. -/
def checkReserve (res : AccountView) (cData rcPdaKey : Ptr) : SolanaM Unit := do
  requireKeyEq (AccountView.ownerPtr res) (cData + CfgOff.percProg) RErr.progMismatch
  SolanaM.require ((← AccountView.dataLen res) == PflOff.size) Err.invalidAccountData
  let d := AccountView.dataPtr res
  SolanaM.require ((← loadU32 d 0) == MAGIC_PORTFOLIO) PErr.invalidMagic
  PortfolioHeader.require_owner d rcPdaKey RErr.resMismatch
  PortfolioHeader.require_dex d (cData + CfgOff.dex) RErr.resMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr res) (cData + CfgOff.lpPfl))) RErr.resMismatch

/-- rcfg / percProg / dex / mkt / rcPda checks shared by ops 9-11; returns the rcPda bump. -/
def checkResCommon (rcfg percProg dex mkt rcPda : AccountView) (progId : Ptr) : SolanaM UInt8 := do
  checkCfg rcfg progId
  let cData := AccountView.dataPtr rcfg
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) RErr.progMismatch
  requireKeyEq (AccountView.keyPtr dex) (cData + CfgOff.dex) RErr.bindMismatch
  checkBoundMkt mkt cData
  SolanaM.require (!(← AccountView.isSigner rcPda)) RErr.badPda
  let bump ← loadU8 cData CfgOff.bump
  verifyPda3 TAG_RC (AccountView.keyPtr rcfg) bump progId (AccountView.keyPtr rcPda) RErr.badPda
  return bump

/-- Close cap of `pflData`'s leg if it is on `long`'s side, else 0. -/
def capOn (mData pflData mid : UInt64) (long : Bool) : SolanaM UInt64 :=
  Core.Kernels.legCloseCapU64 mData pflData mid (if long then SIDE_LONG else SIDE_SHORT)

/-- Op 8 `InitReserve` `[rcfg, percProg, dex(W), resPfl(W, fresh Core portfolio account), rcPda]` (anyone; the caller pays the
    account's rent): Core Op 5 with owner = rcPda (PDA-signed), as InitRisk does for the LP. -/
def handleInitReserve (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 5) Err.invalidInstructionData
  let percProg ← AccountView.nextCursor rcfg
  let dex      ← AccountView.nextCursor percProg
  let res      ← AccountView.nextCursor dex
  let rcPda    ← AccountView.nextCursor res
  requireNonDup rcfg; requireNonDup percProg; requireNonDup dex; requireNonDup res; requireNonDup rcPda
  checkCfg rcfg progId
  let cData := AccountView.dataPtr rcfg
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) RErr.progMismatch
  requireKeyEq (AccountView.keyPtr dex) (cData + CfgOff.dex) RErr.bindMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr res) (cData + CfgOff.lpPfl))) RErr.resMismatch
  SolanaM.require (!(← AccountView.isSigner rcPda)) RErr.badPda
  let bump ← loadU8 cData CfgOff.bump
  verifyPda3 TAG_RC (AccountView.keyPtr rcfg) bump progId (AccountView.keyPtr rcPda) RErr.badPda
  cpiInitPortfolio percProg dex res rcPda (AccountView.keyPtr rcfg) bump
  log64 EVT_RES 0 0 0 0

/-- Op 9 `Seed` `[rcfg, percProg, dex(W), mkt(W), rcPda, resLong(W), resShort(W)]`, data `[9, pad7, qty @8]` (anyone): `resLong`
    (flat or long) buys `qty` from `resShort` (flat or short) at mark, a Core mode-0 open between two RC portfolios (net zero for
    the RC). Each leg ends with close cap in `[1, RES_SEED_MAX]`. Needs OI headroom (Core 114), which is why it is not an exit step. -/
def handleSeed (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 7 && ix.len >= 16) Err.invalidInstructionData
  let percProg ← AccountView.nextCursor rcfg
  let dex      ← AccountView.nextCursor percProg
  let mkt      ← AccountView.nextCursor dex
  let rcPda    ← AccountView.nextCursor mkt
  let resB     ← AccountView.nextCursor rcPda
  let resS     ← AccountView.nextCursor resB
  requireNonDup rcfg; requireNonDup percProg; requireNonDup dex; requireNonDup mkt; requireNonDup rcPda
  requireNonDup resB; requireNonDup resS
  let bump ← checkResCommon rcfg percProg dex mkt rcPda progId
  let cData := AccountView.dataPtr rcfg
  checkReserve resB cData (AccountView.keyPtr rcPda)
  checkReserve resS cData (AccountView.keyPtr rcPda)
  let qty ← loadU64 ix.ptr 8
  SolanaM.require (qty > 0 && qty <= RES_SEED_MAX) RErr.badParams
  let mData := AccountView.dataPtr mkt
  let mid ← loadU64 cData CfgOff.marketId
  let bData := AccountView.dataPtr resB
  let sData := AccountView.dataPtr resS
  let (bL, bR) ← legRaw bData mid
  let (sL, sR) ← legRaw sData mid
  SolanaM.require ((bR == 0 || bL) && (sR == 0 || !sL)) RErr.resMismatch
  let mark ← Market.get_markPrice mData
  cpiTrade percProg dex mkt resB rcPda resS rcPda qty mark 0 0 (AccountView.keyPtr rcfg) bump
  let cB ← capOn mData bData mid true
  let cS ← capOn mData sData mid false
  SolanaM.require (cB > 0 && cS > 0 && cB <= RES_SEED_MAX && cS <= RES_SEED_MAX) RErr.badParams
  log64 EVT_RES 1 qty cB cS

/-- Op 10 `Cure` `[rcfg, percProg, dex(W), mkt(W), lpPfl(W), rcPda, res(W)]` (permissionless, ACTIVE only): a reserve on the
    side of the LP's Core-dust leg hands ONE atom into it at mark (Core mode 2 / 3 with the LP as buyer: OI-invariant, same side,
    so neither 114 nor 121); the LP's leg ends with close cap ≥ 1. Not W-gated: the LP's effective leg moves by ≤ 2
    (`cure_W_bound`), once per Core dust leg. -/
def handleCure (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 7) Err.invalidInstructionData
  let percProg ← AccountView.nextCursor rcfg
  let dex      ← AccountView.nextCursor percProg
  let mkt      ← AccountView.nextCursor dex
  let lpPfl    ← AccountView.nextCursor mkt
  let rcPda    ← AccountView.nextCursor lpPfl
  let res      ← AccountView.nextCursor rcPda
  requireNonDup rcfg; requireNonDup percProg; requireNonDup dex; requireNonDup mkt; requireNonDup lpPfl
  requireNonDup rcPda; requireNonDup res
  let bump ← checkResCommon rcfg percProg dex mkt rcPda progId
  let cData := AccountView.dataPtr rcfg
  checkBoundLp lpPfl cData
  checkReserve res cData (AccountView.keyPtr rcPda)
  let mData := AccountView.dataPtr mkt
  let lpData := AccountView.dataPtr lpPfl
  let rData := AccountView.dataPtr res
  let mid ← loadU64 cData CfgOff.marketId
  let active := (← Market.get_status mData) == STATUS_ACTIVE
  let (lL, lR) ← legRaw lpData mid
  let lCap ← if lR == 0 then pure 0 else capOn mData lpData mid lL
  let (rL, rR) ← legRaw rData mid
  let rCap ← if rR == 0 then pure 0 else capOn mData rData mid lL
  SolanaM.require (cureOk active lR lCap (rR != 0 && rL == lL) rCap) RErr.badParams
  let oiL0 ← Market.get_oiLong mData
  let oiS0 ← Market.get_oiShort mData
  let mark ← Market.get_markPrice mData
  if lL then cpiTrade percProg dex mkt lpPfl rcPda res rcPda 1 mark 0 0 (AccountView.keyPtr rcfg) bump
  else cpiTrade percProg dex mkt res rcPda lpPfl rcPda 1 mark 0 0 (AccountView.keyPtr rcfg) bump
  SolanaM.require ((← Market.get_oiLong mData) == oiL0 && (← Market.get_oiShort mData) == oiS0) RErr.badParams
  let (lL2, lR2) ← legRaw lpData mid
  let lCap2 ← if lR2 == 0 then pure 0 else capOn mData lpData mid lL2
  SolanaM.require (lR2 != 0 && lL2 == lL && lCap2 > 0) RErr.badParams
  let (laL, laM) ← legPos lpData mData mid
  let wa ← wLive mData laL laM (← loadU64 cData CfgOff.rcLong) (← loadU64 cData CfgOff.rcShort)
  log64 EVT_RES 2 1 (if lL then 1 else 2) wa

/-- Op 11 `ResTaker` `[rcfg(W), percProg, dex(W), mkt(W), rcPda, res(W), takerPfl(W), takerOwner(S), takerRec(W), +≤8 markets]`,
    data `[11, kind u8, pad6, qty u64 @8]` (the holder signs; her record must exist):
    kind 0 SINK: the holder hands `min(qty, close cap)` (≤ SINK_MAX) of her leg into a reserve on her side or flat, at mark (Core
    mode 2/3, OI-invariant; the holder is the seller, so Core runs no IM check on her). Her record falls by the covered part
    of the raw burn, like a covered exit; W does not grow (`sink_W_noninc`). Any market status Core allows (ACTIVE, WINDDOWN).
    kind 1 GIVE (ACTIVE): her own leg is Core dust (raw > 0, cap 0) on the side her record covers; a same-side reserve above
    RES_FLOOR hands her ONE atom (she is the buyer: Core checks her whole-portfolio IM and fresh legs, K:1114 + K:387-403, so
    the trailing markets are her other legs' markets). Her record is unchanged; she then SINKs the whole leg. -/
def handleResTaker (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 9 && n <= 17 && ix.len >= 16) Err.invalidInstructionData
  let percProg   ← AccountView.nextCursor rcfg
  let dex        ← AccountView.nextCursor percProg
  let mkt        ← AccountView.nextCursor dex
  let rcPda      ← AccountView.nextCursor mkt
  let res        ← AccountView.nextCursor rcPda
  let takerPfl   ← AccountView.nextCursor res
  let takerOwner ← AccountView.nextCursor takerPfl
  let takerRec   ← AccountView.nextCursor takerOwner
  requireNonDup rcfg; requireNonDup percProg; requireNonDup dex; requireNonDup mkt; requireNonDup rcPda
  requireNonDup res; requireNonDup takerPfl; requireNonDup takerOwner; requireNonDup takerRec
  let bump ← checkResCommon rcfg percProg dex mkt rcPda progId
  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable takerRec) Err.invalidAccountData
  let cData := AccountView.dataPtr rcfg
  checkReserve res cData (AccountView.keyPtr rcPda)
  SolanaM.require (← AccountView.isSigner takerOwner) Err.missingRequiredSignature
  requireKeyEq (AccountView.ownerPtr takerPfl) (cData + CfgOff.percProg) RErr.progMismatch
  SolanaM.require ((← AccountView.dataLen takerPfl) == PflOff.size) Err.invalidAccountData
  checkRec takerRec (AccountView.keyPtr rcfg) (AccountView.keyPtr takerPfl) progId
  let kind ← loadU8 ix.ptr 1
  SolanaM.require (kind <= 1) RErr.badParams
  let qtyIn ← loadU64 ix.ptr 8
  let mData := AccountView.dataPtr mkt
  let tData := AccountView.dataPtr takerPfl
  let resData := AccountView.dataPtr res
  let recData := AccountView.dataPtr takerRec
  let mid ← loadU64 cData CfgOff.marketId
  let active := (← Market.get_status mData) == STATUS_ACTIVE
  let (tL, tR) ← legRaw tData mid
  SolanaM.require (tR != 0) RErr.badParams
  let tCap ← capOn mData tData mid tL
  let (rL, rR) ← legRaw resData mid
  let rCap ← if rR == 0 then pure 0 else capOn mData resData mid tL
  let resSame := rR != 0 && rL == tL
  let recL := (← loadU8 recData RecOff.isLong) == 1
  let recM ← loadU64 recData RecOff.mag
  let q := if kind == 0 then (if qtyIn > tCap then tCap else qtyIn) else 1
  if kind == 0 then
    SolanaM.require (sinkOk q tCap (rR == 0 || resSame)) RErr.badParams
  else
    SolanaM.require (giveOk active tR tCap (recM != 0 && recL == tL) resSame rCap) RErr.badParams
  let oiL0 ← Market.get_oiLong mData
  let oiS0 ← Market.get_oiShort mData
  let mark ← Market.get_markPrice mData
  let trailStart ← if n > 9 then AccountView.nextCursor takerRec else pure 0
  let key := AccountView.keyPtr rcfg
  -- the holder sells (SINK of a long, GIVE to a short) or buys (SINK of a short, GIVE to a long); mode 4 nets to 2/3 only
  let holderSells := (kind == 0) == tL
  if holderSells then cpiTrade percProg dex mkt res rcPda takerPfl takerOwner q mark trailStart (n - 9) key bump
  else cpiTrade percProg dex mkt takerPfl takerOwner res rcPda q mark trailStart (n - 9) key bump
  SolanaM.require ((← Market.get_oiLong mData) == oiL0 && (← Market.get_oiShort mData) == oiS0) RErr.badParams
  let (tL2, tR2) ← legRaw tData mid
  let (rL2, rR2) ← legRaw resData mid
  SolanaM.require ((tR2 == 0 || tL2 == tL) && rR2 != 0 && rL2 == tL) RErr.badParams
  if kind == 0 then
    -- the covered part of the raw burn leaves the record (as a covered exit); the record never exceeds the live leg
    let burn := if tR2 < tR then tR - tR2 else 0
    let rValid := recM != 0 && recL == tL
    let cov := if rValid then (if burn < recM then burn else recM) else 0
    let r1 := if rValid then recM - cov else 0
    let nM := if tR2 == 0 then 0 else if r1 < tR2 then r1 else tR2
    let nL := tL && nM != 0
    let _ ← updateAgg cData recL recM nL nM
    storeU8  recData RecOff.isLong (if nL then 1 else 0)
    storeU64 recData RecOff.mag nM
  else
    SolanaM.require (tR2 > tR && (← capOn mData tData mid tL) > 0) RErr.badParams
  let (_, resEff) ← legPos resData mData mid
  log64 EVT_RES (if kind == 0 then 3 else 4) q (if tL then 1 else 2) resEff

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
  else if op == 6 then handleSyncRec input
  else if op == 7 then handleInitRec input
  else if op == 8 then handleInitReserve input
  else if op == 9 then handleSeed input
  else if op == 10 then handleCure input
  else if op == 11 then handleResTaker input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

/-! ## v6 solo-exit theorem (council lean-risk-r6 veto; REASSESSMENT.md exit model; spec §2.7)
A Nat transcription of Core d8dee78's raw-basis rounding on the exit steps (`legCloseCap` K:246, `proportionalRawRedU64`
K:514, `sideCapAndRedU64` K:888, `bilateralReduceCore` K:913-926, mode 2/3 K:1087-1093, `tradeNettedCore` K:1151-1192) and the
v6 route (client `fullExitRoute`). `exit_route_ok`: every route step lands (no 103 / 121, never mode 0, so no 114 / 115) and
the holder ends flat, for every outsider-reachable shape of the two sides, the LP and the holder, given reserves with close
cap ≥ RES_MIN. `orderN_eq`: the order `closeN` executes is the RC's own `simReduceQty` order. The Nat ↔ UInt64 correspondence
of Core's code is by transcription (TESTED on the real Core by the e2e). -/

/-- Core `legCloseCap` (K:246) for a leg `r ≤ R` of a side with `0 < O ≤ R`: `⌊r·O/R⌋` (equals `min(r, O)` at `O = R`). -/
def ExitN.capN (O R r : Nat) : Nat := r * O / R
/-- Core `proportionalRawRedU64` (K:514) for `0 < q`: `⌈q·R/O⌉` (equals `q` at `O = R`). -/
def ExitN.redN (O R q : Nat) : Nat := (q * R + O - 1) / O
/-- Core `sideCapAndRedU64` (K:888-897): the raw burned for `q` of the leg `r`: all of it at `q = cap` (snap), else `redN`. -/
def ExitN.burnN (O R r q : Nat) : Nat := if q = capN O R r then r else min (redN O R q) r

/-- Core mode 2/3 seller of `q` (K:1087-1093; side totals unchanged): `none` = Core 103. Returns (seller's remaining raw,
    raw handed to the receiver). -/
def ExitN.sellN (O R r q : Nat) : Option (Nat × Nat) :=
  if 1 ≤ q ∧ q ≤ capN O R r then
    if r - burnN O R r q > 0 ∧ capN O R (r - burnN O R r q) = 0 then none
    else some (r - burnN O R r q, burnN O R r q)
  else none

/-- One side of Core mode 1 (`bilateralReduceCore` K:913-926): `q` leaves the side's OI, the party's burn leaves its raw;
    `none` = Core 103 (post OI > post raw, or a nonzero remainder whose post-fill close cap is 0). Returns (O', R', r'). -/
def ExitN.reduceN (O R r q : Nat) : Option (Nat × Nat × Nat) :=
  if 1 ≤ q ∧ q ≤ capN O R r then
    if O - q ≤ R - burnN O R r q ∧ ¬ (r - burnN O R r q > 0 ∧ capN (O - q) (R - burnN O R r q) (r - burnN O R r q) = 0)
    then some (O - q, R - burnN O R r q, r - burnN O R r q) else none
  else none

/-- E (RC reduce-only close-all; Core `tradeNettedCore` K:1151-1192) of the holder's leg `h` on side X against the LP's leg
    `ℓ` on the other side Y, for the order `Q = min(q,c) + (the holder's cap after the netting)`: mode 1 of `min(q, c)`,
    then the holder's whole remaining cap as a mode 2/3 hand-off into the LP (flat by then). `true` = Core lands it with
    the holder flat and no mode 0 (so no 114/115). `ℓ = 0`: the LP holds nothing on Y (flat or on X). -/
def ExitN.closeN (OX RX h OY RY ℓ : Nat) : Bool :=
  let q := capN OX RX h; let c := capN OY RY ℓ
  if ℓ = 0 then (match sellN OX RX h q with | some (0, _) => true | _ => false)
  else if c = 0 then false
  else if q ≤ c then
    (match reduceN OX RX h q, reduceN OY RY ℓ q with | some (_, _, 0), some _ => true | _, _ => false)
  else
    (match reduceN OY RY ℓ c, reduceN OX RX h c with
     | some (_, _, 0), some (OX', RX', h') => (match sellN OX' RX' h' (capN OX' RX' h') with | some (0, _) => true | _ => false)
     | _, _ => false)

/-- The v6 full-exit route (spec §2.7; client `fullExitRoute`) on ACTIVE with a fresh oracle, the holder's side OI > 0:
    holder `h` (side X), LP `ℓ` (side Y), reserves `rx` (side X) and `ry` (side Y). Every step is Core mode 1/2/3. -/
def ExitN.routeOkN (OX RX OY RY h ℓ rx ry : Nat) : Bool :=
  let q := capN OX RX h; let c := capN OY RY ℓ
  if q = 0 then  -- own Core dust: GIVE 1 atom from the same-side reserve, then SINK the whole leg into it
    (match sellN OX RX rx 1 with
     | some (_, b) => (match sellN OX RX (h + b) (capN OX RX (h + b)) with | some (0, _) => decide (capN OX RX (h + b) ≤ 4) | _ => false)
     | none => false)
  else if q ≤ 4 then (match sellN OX RX h q with | some (0, _) => true | _ => false)  -- SINK all
  else if ℓ = 0 then closeN OX RX h OY RY ℓ
  else if c = 0 then (match sellN OY RY ry 1 with | some (_, b) => closeN OX RX h OY RY (ℓ + b) | none => false)  -- CURE, E
  else if c = q + 1 then (match sellN OX RX h 1 with | some (h', _) => closeN OX RX h' OY RY ℓ | none => false)  -- SINK 1, E
  else if c + 1 = q then (match sellN OX RX h 3 with | some (h', _) => closeN OX RX h' OY RY ℓ | none => false)  -- SINK 3, E
  else closeN OX RX h OY RY ℓ

/-! ## Core rounding facts -/

theorem ExitN.cap_mul_le (O R r : Nat) : capN O R r * R ≤ r * O := Nat.div_mul_le_self _ _

theorem ExitN.lt_cap_succ (O R r : Nat) (hR : 0 < R) : r * O < (capN O R r + 1) * R := by
  unfold capN
  have h1 := Nat.div_add_mod (r * O) R; have h2 := Nat.mod_lt (r * O) hR
  have h3 : (r * O / R + 1) * R = R * (r * O / R) + R := by rw [Nat.succ_mul, Nat.mul_comm]
  omega

theorem ExitN.le_cap_of (O R r k : Nat) (hR : 0 < R) (h : k * R ≤ r * O) : k ≤ capN O R r := (Nat.le_div_iff_mul_le hR).2 h

theorem ExitN.cap_lt_of (O R r k : Nat) (hR : 0 < R) (h : r * O < k * R) : capN O R r < k := (Nat.div_lt_iff_lt_mul hR).2 h

theorem ExitN.red_ge (O R q : Nat) (hO : 0 < O) : q * R ≤ redN O R q * O := by
  unfold redN
  have h1 := Nat.div_add_mod (q * R + O - 1) O; have h2 := Nat.mod_lt (q * R + O - 1) hO
  have h3 : (q * R + O - 1) / O * O = O * ((q * R + O - 1) / O) := Nat.mul_comm _ _
  omega

theorem ExitN.red_lt (O R q : Nat) (hO : 0 < O) : redN O R q * O < q * R + O := by
  unfold redN
  have h1 := Nat.div_add_mod (q * R + O - 1) O
  have h3 : (q * R + O - 1) / O * O = O * ((q * R + O - 1) / O) := Nat.mul_comm _ _
  omega

theorem ExitN.cap_le_O (O R r : Nat) (hR : 0 < R) (hr : r ≤ R) : capN O R r ≤ O := by
  have h1 := cap_mul_le O R r
  have h2 : r * O ≤ R * O := Nat.mul_le_mul_right O hr
  have h3 : capN O R r * R ≤ O * R := by rw [Nat.mul_comm O R]; omega
  exact Nat.le_of_mul_le_mul_right h3 hR

/-- Snap (K:895): the whole leg at `q = cap` leaves the side's post OI ≤ post raw. -/
theorem ExitN.snap_oi (O R r : Nat) (hO : 0 < O) (hOR : O ≤ R) (hr : r ≤ R) : O - capN O R r ≤ R - r := by
  have hR : 0 < R := by omega
  suffices h : O - (R - r) ≤ capN O R r by omega
  apply le_cap_of O R r _ hR
  have e1 : (O - (R - r)) * R = O * R - (R - r) * R := Nat.sub_mul _ _ _
  have e2 : (R - r) * O ≤ (R - r) * R := Nat.mul_le_mul_left _ hOR
  have e3 : r * O + (R - r) * O = O * R := by rw [← Nat.add_mul, Nat.add_sub_cancel' hr, Nat.mul_comm]
  omega

/-- A partial burn `1 ≤ q < cap` (mode 2/3 seller; side totals unchanged): the burn is `redN`, less than the leg, and the
    remainder's cap is `cap − q − 1` or `cap − q`. -/
theorem ExitN.sell_part (O R r q : Nat) (hO : 0 < O) (hOR : O ≤ R) (hq : 1 ≤ q) (hqc : q < capN O R r) :
    burnN O R r q = redN O R q ∧ 1 ≤ redN O R q ∧ redN O R q < r ∧
    capN O R r - q - 1 ≤ capN O R (r - redN O R q) ∧ capN O R (r - redN O R q) ≤ capN O R r - q := by
  have hR : 0 < R := by omega
  have hc := cap_mul_le O R r; have hc2 := lt_cap_succ O R r hR
  have hb1 := red_ge O R q hO; have hb2 := red_lt O R q hO
  have hq1 : (q + 1) * R ≤ capN O R r * R := Nat.mul_le_mul_right R hqc
  have e0 : (q + 1) * R = q * R + R := Nat.succ_mul _ _
  have hlt : redN O R q * O < r * O := by omega
  have hbr : redN O R q < r := Nat.lt_of_mul_lt_mul_right hlt
  have hqR : R ≤ q * R := Nat.le_mul_of_pos_left R hq
  have hb0 : 1 ≤ redN O R q := by
    rcases Nat.eq_zero_or_pos (redN O R q) with h | h
    · rw [h, Nat.zero_mul] at hb1; omega
    · exact h
  refine ⟨?_, hb0, hbr, ?_, ?_⟩
  · unfold burnN; rw [ite_eq_right (by omega)]; exact Nat.min_eq_left (Nat.le_of_lt hbr)
  · apply le_cap_of O R _ _ hR
    have e1 : (capN O R r - q - 1) * R = capN O R r * R - q * R - R := by rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul]
    have e2 : (r - redN O R q) * O = r * O - redN O R q * O := Nat.sub_mul _ _ _
    omega
  · have : capN O R (r - redN O R q) < capN O R r - q + 1 := by
      apply cap_lt_of O R _ _ hR
      have e1 : (capN O R r - q + 1) * R = (capN O R r + 1) * R - q * R := by
        rw [show capN O R r - q + 1 = capN O R r + 1 - q by omega, Nat.sub_mul]
      have e2 : (r - redN O R q) * O = r * O - redN O R q * O := Nat.sub_mul _ _ _
      omega
    omega

/-- A credit of `redN O R k` raw (a mode 2/3 receipt of `k`) raises the receiver's cap by at least `k`. -/
theorem ExitN.credit_up (O R x k : Nat) (hO : 0 < O) (hOR : O ≤ R) : capN O R x + k ≤ capN O R (x + redN O R k) := by
  have hR : 0 < R := by omega
  apply le_cap_of O R _ _ hR
  have h1 := cap_mul_le O R x; have h2 := red_ge O R k hO
  rw [Nat.add_mul, Nat.add_mul]; omega

/-- A dust leg (cap 0) that receives one atom has cap at most 2. -/
theorem ExitN.credit_dust_le2 (O R x : Nat) (hO : 0 < O) (hOR : O ≤ R) (hx : capN O R x = 0) : capN O R (x + redN O R 1) ≤ 2 := by
  have hR : 0 < R := by omega
  have h1 := lt_cap_succ O R x hR; rw [hx] at h1
  have h2 := red_lt O R 1 hO
  have : capN O R (x + redN O R 1) < 3 := by apply cap_lt_of O R _ _ hR; rw [Nat.add_mul]; omega
  omega

theorem ExitN.sell_snap (O R r : Nat) (hc : 1 ≤ capN O R r) : sellN O R r (capN O R r) = some (0, r) := by
  unfold sellN; rw [ite_eq_left ⟨hc, Nat.le_refl _⟩]
  have hb : burnN O R r (capN O R r) = r := by unfold burnN; rw [ite_eq_left rfl]
  rw [hb, Nat.sub_self]; simp

theorem ExitN.sell_part_some (O R r q : Nat) (hO : 0 < O) (hOR : O ≤ R) (hq : 1 ≤ q) (hqc : q + 2 ≤ capN O R r) :
    sellN O R r q = some (r - redN O R q, redN O R q) := by
  obtain ⟨hb, _, _, hlo, _⟩ := sell_part O R r q hO hOR hq (by omega)
  unfold sellN; rw [ite_eq_left ⟨hq, by omega⟩, hb, ite_eq_right (by omega)]

/-- Mode 1, partial side (`1 ≤ q`, `q + 2 ≤ cap`): Core lands it; the remainder's post-fill cap is ≥ `cap − q − 1 ≥ 1`. -/
theorem ExitN.reduce_part (O R r q : Nat) (hO : 0 < O) (hOR : O ≤ R) (hr : r ≤ R) (hq : 1 ≤ q) (hqc : q + 2 ≤ capN O R r) :
    reduceN O R r q = some (O - q, R - redN O R q, r - redN O R q) ∧
    capN O R r - q - 1 ≤ capN (O - q) (R - redN O R q) (r - redN O R q) ∧ O - q ≤ R - redN O R q := by
  have hR : 0 < R := by omega
  obtain ⟨hb, hb0, hbr, hlo, _⟩ := sell_part O R r q hO hOR hq (by omega)
  have hcO := cap_le_O O R r hR hr
  have hb1 := red_ge O R q hO; have hb2 := red_lt O R q hO
  -- post OI ≤ post raw: redN ≤ R − O + q (from b·O < q·R + O and q ≤ O ≤ R)
  have hoi : O - q ≤ R - redN O R q := by
    have : redN O R q + O ≤ R + q := by
      apply Nat.le_of_lt_succ
      apply Nat.lt_of_mul_lt_mul_right (a := O)
      have e1 : (redN O R q + O) * O = redN O R q * O + O * O := Nat.add_mul _ _ _
      have e2 : (R + q).succ * O = R * O + q * O + O := by rw [Nat.succ_mul, Nat.add_mul]
      have e3 : q * (R - O) ≤ O * (R - O) := Nat.mul_le_mul_right _ (by omega)
      have e4 : q * (R - O) = q * R - q * O := Nat.mul_sub _ _ _
      have e5 : O * (R - O) = O * R - O * O := Nat.mul_sub _ _ _
      have e6 : q * O ≤ q * R := Nat.mul_le_mul_left _ hOR
      have e7 : O * O ≤ O * R := Nat.mul_le_mul_left _ hOR
      have e8 : O * R = R * O := Nat.mul_comm _ _
      omega
    omega
  -- remainder cap with post totals: k·(R−b) ≤ (r−b)·(O−q), from k·R ≤ (r−b)·O and O·(R−b) ≤ (O−q)·R
  have hk : (capN O R r - q - 1) * R ≤ (r - redN O R q) * O := by
    have := hlo; have hc := cap_mul_le O R (r - redN O R q)
    exact Nat.le_trans (Nat.mul_le_mul_right R this) hc
  have h2 : O * (R - redN O R q) ≤ (O - q) * R := by
    rw [Nat.mul_sub, Nat.sub_mul]
    have : O * redN O R q = redN O R q * O := Nat.mul_comm _ _
    have : O * R ≥ O * redN O R q := Nat.mul_le_mul_left _ (by omega)
    omega
  have hR' : 0 < R - redN O R q := by omega
  have hpost : capN O R r - q - 1 ≤ capN (O - q) (R - redN O R q) (r - redN O R q) := by
    apply le_cap_of _ _ _ _ hR'
    have e1 : (capN O R r - q - 1) * R * (R - redN O R q) ≤ (r - redN O R q) * O * (R - redN O R q) := Nat.mul_le_mul_right _ hk
    have e2 : (r - redN O R q) * (O * (R - redN O R q)) ≤ (r - redN O R q) * ((O - q) * R) := Nat.mul_le_mul_left _ h2
    have : (capN O R r - q - 1) * (R - redN O R q) * R ≤ (r - redN O R q) * (O - q) * R := by
      calc (capN O R r - q - 1) * (R - redN O R q) * R = (capN O R r - q - 1) * R * (R - redN O R q) := Nat.mul_right_comm _ _ _
        _ ≤ (r - redN O R q) * O * (R - redN O R q) := e1
        _ = (r - redN O R q) * (O * (R - redN O R q)) := Nat.mul_assoc _ _ _
        _ ≤ (r - redN O R q) * ((O - q) * R) := e2
        _ = (r - redN O R q) * (O - q) * R := (Nat.mul_assoc _ _ _).symm
    exact Nat.le_of_mul_le_mul_right this hR
  refine ⟨?_, hpost, hoi⟩
  unfold reduceN; rw [ite_eq_left ⟨hq, by omega⟩, hb, ite_eq_left ⟨hoi, by omega⟩]

/-- Mode 1, snapping side (`q = cap ≥ 1`): the whole leg leaves; Core lands it with the party flat on this side. -/
theorem ExitN.reduce_snap (O R r : Nat) (hO : 0 < O) (hOR : O ≤ R) (hr : r ≤ R) (hc : 1 ≤ capN O R r) :
    reduceN O R r (capN O R r) = some (O - capN O R r, R - r, 0) := by
  have hs := snap_oi O R r hO hOR hr
  have hb : burnN O R r (capN O R r) = r := by unfold burnN; rw [ite_eq_left rfl]
  unfold reduceN; rw [ite_eq_left ⟨hc, Nat.le_refl _⟩, hb, Nat.sub_self, ite_eq_left ⟨hs, by omega⟩]

/-- After a mode-1 burn of `q < cap`, the remainder's post-fill cap is at most `cap − q` (so the RC's order
    `simReduceQty = c + min(q − c, cap₂)` is exactly `c + cap₂`). -/
theorem ExitN.post_cap_le (O R r q : Nat) (hO : 0 < O) (hOR : O ≤ R) (hr : r ≤ R) (hq : 1 ≤ q) (hqc : q < capN O R r) :
    capN (O - q) (R - redN O R q) (r - redN O R q) ≤ capN O R r - q := by
  have hR : 0 < R := by omega
  obtain ⟨_, _, hbr, _, _⟩ := sell_part O R r q hO hOR hq hqc
  have hb1 := red_ge O R q hO
  have hcO := cap_le_O O R r hR hr
  have hc := cap_mul_le O R r; have hc2 := lt_cap_succ O R r hR
  have hqR : q * R ≤ r * O := Nat.le_trans (Nat.mul_le_mul_right R (Nat.le_of_lt hqc)) hc
  have hR' : 0 < R - redN O R q := by omega
  have key : (r - redN O R q) * (O - q) * R ≤ (r * O - q * R) * (R - redN O R q) := by
    have h1 : redN O R q ≤ r := Nat.le_of_lt hbr
    have h2 : q ≤ O := by omega
    have h4 : redN O R q ≤ R := by omega
    rw [← Int.ofNat_le, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.ofNat_sub h1, Int.ofNat_sub h2,
      Int.ofNat_sub hqR, Int.ofNat_sub h4, Int.natCast_mul, Int.natCast_mul]
    have h5 : (0:Int) ≤ ((R:Int) - r) * ((redN O R q : Int) * O - (q:Int) * R) := Int.mul_nonneg (by omega) (by omega)
    grind
  have hm := cap_mul_le (O - q) (R - redN O R q) (r - redN O R q)
  have e1 : capN (O - q) (R - redN O R q) (r - redN O R q) * (R - redN O R q) * R ≤ (r * O - q * R) * (R - redN O R q) :=
    Nat.le_trans (Nat.mul_le_mul_right R hm) key
  have e2 : capN (O - q) (R - redN O R q) (r - redN O R q) * R ≤ r * O - q * R := by
    rw [Nat.mul_right_comm] at e1; exact Nat.le_of_mul_le_mul_right e1 hR'
  have : capN (O - q) (R - redN O R q) (r - redN O R q) < capN O R r - q + 1 := by
    apply Nat.lt_of_mul_lt_mul_right (a := R)
    have e3 : (capN O R r - q + 1) * R = (capN O R r + 1) * R - q * R := by
      rw [show capN O R r - q + 1 = capN O R r + 1 - q by omega, Nat.sub_mul]
    omega
  omega

/-- The RC's runtime order for a full close (`simReduceQty`, RiskController.lean; client `reduceQty`), transcribed. -/
def ExitN.orderN (OX RX h OY RY ℓ : Nat) : Nat :=
  let q := capN OX RX h; let c := capN OY RY ℓ
  if c = 0 ∨ q ≤ c then q else c + min (q - c) (capN (OX - c) (RX - redN OX RX c) (h - redN OX RX c))

/-- In the netting-then-hand-off case the RC's order is exactly `c + cap₂`, the order `closeN` executes; in every other
    case it is `q`. So `closeN` is Core's `tradeNettedCore` on the order the RC itself sends. -/
theorem ExitN.orderN_eq (OX RX h OY RY ℓ : Nat) (hX : 0 < OX) (hXR : OX ≤ RX) (hh : h ≤ RX)
    (hc1 : 1 ≤ capN OY RY ℓ) (hgt : capN OY RY ℓ + 2 ≤ capN OX RX h) :
    orderN OX RX h OY RY ℓ = capN OY RY ℓ + capN (OX - capN OY RY ℓ) (RX - redN OX RX (capN OY RY ℓ)) (h - redN OX RX (capN OY RY ℓ)) := by
  have := post_cap_le OX RX h (capN OY RY ℓ) hX hXR hh hc1 (by omega)
  unfold orderN; rw [ite_eq_right (by omega), Nat.min_eq_right this]

/-! ## E lands in every E-safe state -/

/-- E-safe: the LP holds nothing on Y, or its cap `c ≥ 1` is `q`, or differs from `q` by at least 2. -/
theorem ExitN.closeN_ok (OX RX h OY RY ℓ : Nat) (hX : 0 < OX) (hXR : OX ≤ RX) (hY : 0 < OY) (hYR : OY ≤ RY)
    (hh : h ≤ RX) (hl : ℓ ≤ RY) (hq : 1 ≤ capN OX RX h)
    (hsafe : ℓ = 0 ∨ (1 ≤ capN OY RY ℓ ∧ (capN OY RY ℓ = capN OX RX h ∨ capN OX RX h + 2 ≤ capN OY RY ℓ ∨ capN OY RY ℓ + 2 ≤ capN OX RX h))) :
    closeN OX RX h OY RY ℓ = true := by
  unfold closeN
  rcases hsafe with h0 | ⟨hc1, hc⟩
  · simp only [h0, ite_true, sell_snap OX RX h hq]
  have hl0 : ℓ ≠ 0 := by intro e; subst e; unfold capN at hc1; simp at hc1
  simp only [hl0, ite_false, show capN OY RY ℓ ≠ 0 by omega]
  rcases hc with heq | hlt | hgt
  · rw [ite_eq_left (by omega), reduce_snap OX RX h hX hXR hh hq, ← heq, reduce_snap OY RY ℓ hY hYR hl hc1]
    rfl
  · rw [ite_eq_left (by omega), reduce_snap OX RX h hX hXR hh hq, (reduce_part OY RY ℓ _ hY hYR hl hq hlt).1]
    rfl
  · rw [ite_eq_right (by omega), reduce_snap OY RY ℓ hY hYR hl hc1]
    obtain ⟨hr, hpost, hoi⟩ := reduce_part OX RX h (capN OY RY ℓ) hX hXR hh hc1 hgt
    rw [hr]
    have hR := cap_le_O OX RX h (by omega) hh
    simp only
    rw [sell_snap _ _ _ (by omega)]
    rfl

/-! ## The solo-exit theorem -/

/-- **Every route step lands and the holder ends flat**, in every state with `0 < oi ≤ raw` on both sides, any holder leg
    (dust or not, any ADL ratio), any LP leg on the other side (dust, `c = q ± 1`, any shape an outsider can force), and
    reserves on both sides with close cap ≥ 3 (RES_MIN). No step is a Core mode 0, so no 114 (maxOi) / 115 / RC open gate. -/
theorem ExitN.exit_route_ok (OX RX OY RY h ℓ rx ry : Nat) (hX : 0 < OX) (hXR : OX ≤ RX) (hY : 0 < OY) (hYR : OY ≤ RY)
    (hhx : h + rx ≤ RX) (hly : ℓ + ry ≤ RY) (hrx : 3 ≤ capN OX RX rx) (hry : 3 ≤ capN OY RY ry) :
    routeOkN OX RX OY RY h ℓ rx ry = true := by
  unfold routeOkN
  by_cases hq0 : capN OX RX h = 0
  · -- GIVE then SINK all
    simp only [hq0, ite_true]
    rw [sell_part_some OX RX rx 1 hX hXR (Nat.le_refl 1) (by omega)]
    obtain ⟨_, hb0, hbr, _, _⟩ := sell_part OX RX rx 1 hX hXR (Nat.le_refl 1) (by omega)
    have hup := credit_up OX RX h 1 hX hXR
    have hle := credit_dust_le2 OX RX h hX hXR hq0
    simp only
    rw [sell_snap _ _ _ (by omega)]
    simp; omega
  simp only [hq0, ite_false]
  have hqpos : 1 ≤ capN OX RX h := by omega
  by_cases hq4 : capN OX RX h ≤ 4
  · simp only [hq4, ite_true, sell_snap OX RX h hqpos]
  simp only [hq4, ite_false]
  by_cases hl0 : ℓ = 0
  · simp only [hl0, ite_true]; exact closeN_ok _ _ _ _ _ _ hX hXR hY hYR (by omega) (by omega) hqpos (Or.inl rfl)
  simp only [hl0, ite_false]
  by_cases hc0 : capN OY RY ℓ = 0
  · -- CURE: the Y reserve hands 1 atom into the LP's dust leg; its cap becomes 1 or 2 ≤ q − 3
    simp only [hc0, ite_true]
    rw [sell_part_some OY RY ry 1 hY hYR (Nat.le_refl 1) (by omega)]
    obtain ⟨_, hb0, hbr, _, _⟩ := sell_part OY RY ry 1 hY hYR (Nat.le_refl 1) (by omega)
    have hup := credit_up OY RY ℓ 1 hY hYR
    have hle := credit_dust_le2 OY RY ℓ hY hYR hc0
    simp only
    exact closeN_ok _ _ _ _ _ _ hX hXR hY hYR (by omega) (by omega) hqpos (Or.inr ⟨by omega, Or.inr (Or.inr (by omega))⟩)
  simp only [hc0, ite_false]
  by_cases hcp : capN OY RY ℓ = capN OX RX h + 1
  · -- SINK 1: the holder's cap falls to q − 2 or q − 1, now ≥ 2 below c
    simp only [hcp, ite_true]
    rw [sell_part_some OX RX h 1 hX hXR (Nat.le_refl 1) (by omega)]
    obtain ⟨_, _, hbr, hlo, hhi⟩ := sell_part OX RX h 1 hX hXR (Nat.le_refl 1) (by omega)
    simp only
    exact closeN_ok _ _ _ _ _ _ hX hXR hY hYR (by omega) (by omega) (by omega) (Or.inr ⟨by omega, Or.inr (Or.inl (by omega))⟩)
  simp only [hcp, ite_false]
  by_cases hcm : capN OY RY ℓ + 1 = capN OX RX h
  · -- SINK 3: the holder's cap falls to q − 4 or q − 3, now ≥ 2 below c = q − 1
    simp only [hcm, ite_true]
    rw [sell_part_some OX RX h 3 hX hXR (by omega) (by omega)]
    obtain ⟨_, _, hbr, hlo, hhi⟩ := sell_part OX RX h 3 hX hXR (by omega) (by omega)
    simp only
    exact closeN_ok _ _ _ _ _ _ hX hXR hY hYR (by omega) (by omega) (by omega) (Or.inr ⟨by omega, Or.inr (Or.inl (by omega))⟩)
  simp only [hcm, ite_false]
  exact closeN_ok _ _ _ _ _ _ hX hXR hY hYR (by omega) (by omega) hqpos (Or.inr ⟨by omega, by omega⟩)


end Companions.Variants.RcEffRec
