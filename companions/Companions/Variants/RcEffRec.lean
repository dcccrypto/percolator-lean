/-
  Companions.RiskController (v7b)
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
  - v6 (council lean-risk-r6 veto) added RC-owned reserves; council lean-risk-r7 vetoed them (an ADL scales a reserve like any
    leg, so one outsider tx left the LP's dust leg with no reserve able to cure it while OI sat at maxOi). Lane
    lean-risk-rootcause showed the class is Toly's Core: after an ADL no ACTIVE op can trade against a close-cap-0 leg on the
    other side (K:893 103, K:964 / K:1082 121, K:977 114, K:499 118), reproduced on his ELF with no RC.
  - v7 (decision PROD-010, design (b) of lean-risk-rootcause): the exit never needs a counterparty on the other side.
    * Two rcPda-owned Core portfolios per market: LP_L (`lpPfl`, long or nothing) and LP_S (`lpShort`, short or nothing).
      Every RC fill has the taker's direction pick the book: a taker who SELLS trades with LP_L (LP_L buys), a taker who BUYS
      with LP_S (LP_S sells) (`bookIsLong`). A buyer only gains long or loses short, a seller the reverse, so no RC route can
      put a book on the other side; Core's side checks (K:963-964, K:1077, K:1082) back this up.
    * Exit = one RC Trade, reduce-only close-all: the holder's WHOLE close cap at mark into the book on her own side, a Core
      mode-2/3 hand-off (seller flat by the K:895 snap; OI unchanged, so no 114/115; receiver on the same side, so no 121;
      no remainder, so no 103). A reducing order goes to the OPPOSITE book instead (a pure mode 1 that releases margin) only
      when the exact simulation `simM1` of Core lands the whole order (`useOpp`). WINDDOWN / side oi 0: Core ClearDeadLeg on
      the holder's own leg (permissionless); stale oracle: crank (Core UpdateOracle), or StartWindDown after maxStaleness.
    * Min leg: an RC fill leaves the taker's raw leg 0 or ≥ RAW_MIN = 1000 (= ADL_ONE/ADL_MIN), else 1034 (`legMinOk`);
      close-all (raw 0) is always admitted. With Toly's ADL floor (raw ≤ 1000·oi on ACTIVE, TypedAdlSafety:49) a leg of
      ≥ 1000 raw keeps close cap ≥ 1 (`cap_ge_of_raw_ge`), so an ADL never makes an RC leg Core dust.
    * Op 13 Net (permissionless): LP_S buys from LP_L, a pure mode 1 sized by `simM1`, skipped when none lands; it lowers
      OI and gross IM. No exit depends on it.
    * W/N over s = LP_L − LP_S, C = C_L + C_S. A per-book rule (`bookCovers`: Core IM with the ADL floor + buyer fee + a
      stress pad `padBps` on the book's leg plus every covered record on its side, ≤ the book's IM equity) gates opens and
      uncovered hand-offs only, never a covered exit (1035), and LP withdrawals (1029). Capital moves between books by
      LpWithdraw (RC-signed Core Op 7) from one book and a Core Op 6 deposit (any depositor) into the other.
    * The v6 reserves (ops 8-11) and the v5 LIFT are removed (invalid instruction / 1023); so is the v4 split/grow/sweep
      planner (every hand-off into a same-side book lands, `full_handoff_lands`).
  - v7b (council lean-risk-r8 narrow round, lane lean-risk-v7b):
    * Settled equity (r8 #2): the per-book rule (`booksCover`, opens / uncovered fills 1035, LpWithdraw 1029, Net) and the lock
      equity read each book's equity AFTER the settle Core would do on the market's live kLong/kShort (`freshState`: Core's
      settleAndRefreshLeg loss ceil(rawB·(entryK − kSide)/(POS_SCALE·K_SCALE)) burns posPnl, then capital + lockedMm;
      `settledEq` / `settledDebt`). Mark moves and funding both enter kSide only through UpdateOracle, so the rule holds against
      the live mark and funding with no RefreshLeg of either book. A pending GAIN is not counted (`settledEq_le`).
    * Net post-check (r8 #1): Net reverts 1035 unless both books pass their rule after it (`netPostOk`), so Net can never
      take away the only landing exit of a holder: every covered exit hand-off into a book that passes its rule lands
      (`handoff_covered`, `net_keeps_exits`). Net stays permissionless and outside Crank (client/risk-keeper.ts runs it).
    * Op 14 Rebalance (r8 #3, V7-R1): RC-signed Core Op 7 out of one book into an rcPda escrow token account, then Core Op 6
      into the other book, in one instruction. Anyone may move up to the destination's deficit to its padded rule plus its
      bad debt; the LP authority (signed) any amount. Either way the source keeps its padded rule, or (destination under its
      no-pad rule) its own no-pad rule (`rebalOk`, else 1036). Not subject to the LpWithdraw lock 1029: capital stays in C.
      The holder's client prepends it to an own-side exit when the receiving book is under its rule (client/risk-exit.ts),
      so no holder gift is needed while C covers both books' no-pad rules.
    * padBps floor PAD_MIN = 100 bps (r8 #5; `padOk`, 1023).
    * Route 1 no longer tests legMin before the simulation (equivalent to the post-fill 1034 check, which still runs).
    Theorems: `ExitV7.*` and `ExitV7b.*` below (RC runtime decisions) and Companions/RiskControllerExit.lean (Toly's pure Core trade model
    `PureTradeCore` and the runtime kernel `sideCapAndRedU64`). Spec: risk-v22.md §2.8.

  Instructions (1-byte opcode):
  0 InitRisk  `[rcfg(W,S fresh 504 B), payer(S), percProg, dex(W), mkt, lpPfl(W fresh Core pfl = LP_L), rcPda]`, data 232 B
              (v7: `padBps` u64 @224, ≤ PAD_MAX; v7b: ≥ PAD_MIN)
  1 Trade     `[rcfg(W), percProg, dex(W), mkt(W), lpL(W), lpS(W), rcPda, takerPfl(W), takerOwner(S,W), takerRec(W),
               systemProgram, +≤8 markets]`
              data `[1, takerBuys u8, recBump u8 (unused), flags u8, pad4, qty u64 @8, limitPx u64 @16]`; flags bit 0 =
              reduce-only (qty clamped to Core's close cap of the taker's leg; refused 1023 if the order does not reduce;
              "close all" = qty u64::MAX); flags ≥ 2 refused 1023; creates `takerRec` (payer takerOwner) on the portfolio's
              first RC fill. Event 161 `[route (0 own-side book, 1 opposite book mode 1), qty, book (1 LP_L, 2 LP_S), burn]`.
  2 Crank     `[rcfg(W), mkt, lpL, lpS]` (permissionless: stress + ratchet)
  3 Report    `[rcfg(W), riskKey(S)]` data `[3, pad7, lCapX100 @8, nMultBps @16, attestedDepth @24]`
  4 SetDials  `[rcfg(W), riskAuth(S), mkt]` data `[4, pad7, lambda @8, kink @16, utilMax @24, thr0..2 @32.., lev1..3 @56..,
              padBps @80 (optional, v7)]`
  5 LpWithdraw `[rcfg, percProg, dex(W), book(W), rcPda, lpAuth(S), destTok(W), mint, vaultPda(W), tokProg, mkt, otherBook]`
              data `[5, pad7, amount @8]`; Core Op 7 from `book` (LP_L or LP_S), then the lock `W ≤ N(C_L + C_S)` and
              `bookCovers` on both books.
  6 SyncRec   `[rcfg(W), takerRec(W), takerPfl, mkt]` (permissionless): clamps a record to the portfolio's live
              position (a position moved away P2P, liquidated or cleared stops counting in rcL/rcS).
  7 InitRec   `[rcfg, payer(S,W), takerPfl, takerRec(W), systemProgram]`: creates a record ahead of the first fill;
              also the path for an address someone pre-funded (Allocate, then Assign: one CPI per call).
  8-11        removed in v7 (the v6 reserves): invalid instruction.
  12 InitBook `[rcfg(W), percProg, dex(W), lpS(W fresh Core pfl), rcPda]` (anyone, once): Core Op 5 with rcPda as owner;
              records LP_S in the cfg. Until then every Trade / Crank / Net refuses (1021).
  13 Net      `[rcfg, percProg, dex(W), mkt(W), lpL(W), lpS(W), rcPda]` data `[13, pad7, qty @8 (0 = as much as lands)]`
              (permissionless): LP_S buys from LP_L at mark, a pure Core mode 1; event 162 `[landed 0/1, qty, capL, capS]`;
              v7b: reverts 1035 unless both books pass their rule afterwards.
  14 Rebalance `[rcfg, percProg, dex(W), mkt, src(W), dst(W), rcPda, escrow(W), mint, vaultPda(W), tokProg, caller(S if LP)]`
              data `[14, pad7, amount @8]` (permissionless, capped; uncapped for the signed LP authority): Core Op 7 src ->
              escrow (rcPda's token account), Core Op 6 escrow -> dst; 1036 if nothing may move; event 164
              `[amount, eqSrc, eqDst, 1 L->S / 2 S->L]`.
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
def EVT_ROUTE  : UInt64 := 161 -- v7 [route 0 own-side book / 1 opposite book (mode 1), qty, book 1 LP_L / 2 LP_S, taker raw burn]
def EVT_NET    : UInt64 := 162 -- v7 Net [landed 0/1, qty, LP_L close cap after, LP_S close cap after]
def EVT_BOOK   : UInt64 := 163 -- v7 InitBook [0, 0, 0, 0]
def EVT_REBAL  : UInt64 := 164 -- v7b Rebalance [amount, source fresh equity before, destination fresh equity before, source 1 LP_L / 2 LP_S]
/-- v7 min leg (council lean-risk-r7, lane lean-risk-rootcause): an RC fill leaves the taker's raw leg 0 or at least this
    (= ADL_ONE / ADL_MIN = 1e9 / 1e6; 0.001 unit). With Toly's ADL floor such a leg keeps close cap ≥ 1 on ACTIVE. -/
def RAW_MIN    : UInt64 := 1000
/-- The largest stress pad (bps of the book's notional) a cfg may set. -/
def PAD_MAX    : UInt64 := 5000
/-- v7b (council lean-risk-r8 #9): the smallest stress pad. 1% of the notional a book may receive covers the per-exit rounding of
    Core's fee and IM ceilings (≤ 2 atoms per exit, `fee_ceil_split`) for any leg of ≥ RAW_MIN raw at any mark ≥ 1. -/
def PAD_MIN    : UInt64 := 100
/-- v7b: an admissible stress pad (InitRisk, SetDials). -/
def padOk (pad : UInt64) : Bool := PAD_MIN <= pad && pad <= PAD_MAX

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
  def bookMismatch   : UInt64 := 1033 -- v7: LP_S already set / not a fresh rcPda-owned Core portfolio (was v6 resMismatch)
  def legMin         : UInt64 := 1034 -- v7: the fill would leave the taker's raw leg strictly between 0 and RAW_MIN
  def bookIm         : UInt64 := 1035 -- v7: an open / uncovered hand-off the books cannot margin with the stress pad; v7b: also a Net
                                      -- that would leave a book under its rule
  def rebalance      : UInt64 := 1036 -- v7b: a book-to-book Rebalance the rule does not admit (nothing to move, or the source would
                                      -- fall under its rule)
end RErr

/-! ### Exact byte offsets: `RiskCfg` (504 B, v7). All u64 fields 8-aligned. -/
namespace CfgOff
  def size          : UInt64 := 504
  def magic         : UInt64 := 0    -- u32 "PLRC"
  def bump          : UInt64 := 4    -- u8 bump of rcPda = PDA["plrc", rcfg, bump]
  def venueMode     : UInt64 := 5    -- u8: 0 = book tier only, 1 = venue (attested) tier required
  def attMaxTier    : UInt64 := 6    -- u8: attested venue tier cap (v2.2 ATTESTED_MAX_TIER_DEFAULT = 1)
  def version       : UInt64 := 7    -- u8 = 4 (v7: two books; v3 raw-basis aggregates); `checkCfg` requires it
  def percProg      : UInt64 := 8
  def dex           : UInt64 := 40
  def market        : UInt64 := 72
  def lpPfl         : UInt64 := 104  -- v7: LP_L, the long book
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
  def lpShort       : UInt64 := 464  -- v7: LP_S, the short book (zero until op 12 InitBook)
  def padBps        : UInt64 := 496  -- v7: stress pad of the per-book rule, bps of notional (≤ PAD_MAX)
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
def CFG_VERSION : UInt8 := 4
def REC_VERSION : UInt8 := 2
def TAG_REC   : UInt32 := 0x74726c70 -- "plrt"
/-- Rent-exempt minimum for 80 B at the default rent (`(128 + 80)·3480·2`). -/
def REC_RENT  : UInt64 := 1447680

theorem rec_layout_valid : RecOff.rcfg + 32 = RecOff.pfl ∧ RecOff.pfl + 32 = RecOff.size := by decide

theorem rc_layout_sizes_valid :
    CfgOff.lastTarget + 8 = CfgOff.lpShort ∧ CfgOff.lpShort + 32 = CfgOff.padBps ∧ CfgOff.padBps + 8 = CfgOff.size ∧
    CfgOff.size % 8 == 0 ∧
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

/-- v7 Net: LP_S buys `q` back from LP_L (both reduce); the net `s` moves only by Core's effective-unit rounding `d` and no record
    changes, so W moves by at most `d` either way (Net is not W-gated; it lowers gross OI and IM). -/
theorem net_W_bound (s : Int) (rcL rcS d : Nat) :
    wZ (s + d) rcL rcS ≤ wZ s rcL rcS + d ∧ wZ (s - d) rcL rcS ≤ wZ s rcL rcS + d := by
  unfold wZ; constructor <;> split <;> split <;> omega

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

/-- A Core portfolio bound in the cfg at `off` (`CfgOff.lpPfl` = LP_L, `CfgOff.lpShort` = LP_S). -/
def checkBoundBook (book : AccountView) (cData : Ptr) (off : UInt64) : SolanaM Unit := do
  requireKeyEq (AccountView.ownerPtr book) (cData + CfgOff.percProg) RErr.progMismatch
  SolanaM.require ((← AccountView.dataLen book) == PflOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr book) 0) == MAGIC_PORTFOLIO) PErr.invalidMagic
  SolanaM.require (!(← Core.Kernels.pubkeyIsZero (cData + off))) RErr.bindMismatch
  requireKeyEq (AccountView.keyPtr book) (cData + off) RErr.bindMismatch

/-- v7: both books, `lpL` = LP_L and `lpS` = LP_S (LP_S must have been created by op 12). -/
def checkBooks (lpL lpS : AccountView) (cData : Ptr) : SolanaM Unit := do
  checkBoundBook lpL cData CfgOff.lpPfl
  checkBoundBook lpS cData CfgOff.lpShort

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

/-- Users' OI on a side = side effective OI minus the RC book on that side (G:602; v7: LP_L on the long side, LP_S on the
    short side). -/
def usersSide (mData : Ptr) (long : Bool) (effL effS : UInt64) : SolanaM UInt64 := do
  let oi ← if long then Market.get_oiLong mData else Market.get_oiShort mData
  let b := if long then effL else effS
  return (if oi >= b then oi - b else 0)

/-- v7: the LP's net effective position over both books, `s = LP_L − LP_S` as `(s ≥ 0, |s|)`, with LP_L's long and LP_S's
    short effective legs. A book leg is counted with its own sign (routing keeps LP_L long-or-flat and LP_S short-or-flat). -/
def booksNet (mData lData sData mid : UInt64) : SolanaM (Bool × UInt64 × UInt64 × UInt64) := do
  let (lL, lM) ← legPos lData mData mid
  let (sL, sM) ← legPos sData mData mid
  let pos := satAdd (if lL then lM else 0) (if sL then sM else 0)
  let neg := satAdd (if lL then 0 else lM) (if sL then 0 else sM)
  let effL := if lL then lM else 0
  let effS := if sL then 0 else sM
  if pos >= neg then return (true, pos - neg, effL, effS) else return (false, neg - pos, effL, effS)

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

/-- v7b (council lean-risk-r8 #2): pure form of `freshEquity`: the IM equity `eq = capital + totalLockedMm` a book keeps after
    Core settles a pending loss `loss` of its leg, which first burns the leg's unrealized `posPnl`, then free capital, then the
    leg's `lockedMm` (`settleFirewallLoss` K:760-790); beyond that it is bad debt (eq 0). A pending GAIN is not counted. -/
def settledEq (eq loss posPnl : UInt64) : UInt64 :=
  let net := if loss > posPnl then loss - posPnl else 0
  if net >= eq then 0 else eq - net

/-- v7b: the bad debt the same settle would leave (Core's shortfall `sf`, refused 107 on a trade, K:697-699): `net − eq` when the loss
    exceeds the book's equity, else 0. A Rebalance into a bankrupt book must also fill it. -/
def settledDebt (eq loss posPnl : UInt64) : UInt64 :=
  let net := if loss > posPnl then loss - posPnl else 0
  if net > eq then net - eq else 0

/-- v7b (council lean-risk-r8 #2): a book's IM equity as Core will count it once it settles: Core books a portfolio's mark and
    funding loss into its capital only when that leg settles (`settleAndRefreshLeg` K:793-820: `loss = ⌈rawB·(entryK − kSide) /
    (POS_SCALE·K_SCALE)⌉`, and UpdateOracle moves `kSide` by the price move and funding together, SO:217-247). The RC reads the
    stored `capital + totalLockedMm` and subtracts the loss it would settle against the market's live `kSide`, so the per-book rule
    and N never read a stale book. A book that is fresh (`entryK == kSide`, e.g. the book a fill just settled) reads as stored. -/
@[noinline] def freshState (mData lpData : Ptr) (mid : UInt64) : SolanaM (UInt64 × UInt64) := do
  let eq ← lpEquity lpData
  let slot ← Core.Kernels.findLegLoop lpData mid 0
  if slot >= MAX_LEGS then return (eq, 0)
  let lp := Core.Kernels.legPtrAt lpData slot
  let side ← Leg.get_side lp
  let rawB ← Leg.get_rawBasis lp
  if side == SIDE_FLAT || rawB == 0 then return (eq, 0)
  let kSide ← loadU64 mData (if side == SIDE_LONG then Market.kLongOff else Market.kShortOff)
  let entryK ← Leg.get_entryK lp
  if entryK <= kSide then return (eq, 0)
  let loss ← Core.Kernels.mulDiv64CeilSat rawB (entryK - kSide) (POS_SCALE * K_SCALE)
  let pp ← Leg.get_posPnl lp
  return (settledEq eq loss pp, settledDebt eq loss pp)

/-- v7b: `freshState`'s settled equity (the per-book rule and N read this). -/
def freshEquity (mData lpData : Ptr) (mid : UInt64) : SolanaM UInt64 := do
  return (← freshState mData lpData mid).1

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

/-- v7b Core Op 6 `DepositCollateral` `[dex(W), pfl(W), owner = rcPda (S), ownerTok(W), mint, vaultPda(W), tokProg]`, data
    `[6, amount u64]`: the rcPda-owned escrow token account pays `amount` into `pfl` (rcPda signs the SPL transfer). -/
@[noinline] def cpiDeposit (percProg dex pfl rcPda srcTok mint vaultPda tokProg : AccountView)
    (amount : UInt64) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 760
  let metas := buf + 40
  let infos := buf + 152
  let data  := buf + 560
  let sbuf  := buf + 576
  storeU8  data 0 IxOp.depositCollateral
  storeU64 data 1 amount
  writeMeta metas         dex      1 0
  writeMeta (metas + 16)  pfl      1 0
  writeMeta (metas + 32)  rcPda    0 1
  writeMeta (metas + 48)  srcTok   1 0
  writeMeta (metas + 64)  mint     0 0
  writeMeta (metas + 80)  vaultPda 1 0
  writeMeta (metas + 96)  tokProg  0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  pfl
  writeAccountInfo (infos + 112) rcPda
  writeAccountInfo (infos + 168) srcTok
  writeAccountInfo (infos + 224) mint
  writeAccountInfo (infos + 280) vaultPda
  writeAccountInfo (infos + 336) tokProg
  writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  let signersArr ← writeRcSeeds sbuf cfgKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 7 signersArr 1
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
      reportTtl@112, nFloorAtoms@120, riskAuth@128(32), lpAuth@160(32), riskKey@192(32), padBps@224 (v7)]` = 232 B.
    v7: `lpPfl` becomes LP_L (the long book); LP_S is created by op 12 InitBook. -/
def handleInit (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 7 && ix.len >= 232) Err.invalidInstructionData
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
  let pad ← loadU64 ix.ptr 224
  SolanaM.require (padOk pad) RErr.badParams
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
  storeU64 cData CfgOff.padBps pad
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

/-- v7 per-book rule, the decision `bookCovers` returns: the book's requirement (Core's IM with the ADL dust margin and the
    minMm floor, plus Core's buyer fee, plus the stress pad, all on `w`) is within its IM equity `c`. -/
def bookOk (imW fee padR c : UInt64) : Bool := satAdd (satAdd imW fee) padR <= c

/-- v7 (PROD-010 (b)) per-book rule: a book on side `long` must be able to take `w` = its own effective leg plus every covered
    record on its side (the most it can receive when every RC holder on that side exits into it) at Core's own buyer
    requirement for a hand-off (K:1063-1121: `computeMarginWithAdlFloor` on the side's `(oi, raw)` as `syncLegMargins`
    K:573-575, the minMm floor, the buyer fee `computeMarginReq` at `tradeFeeBps` K:1100-1103), plus a stress pad
    (`computeMarginReq` at `padBps`) for a price move before the next deposit, within its IM equity `capital + totalLockedMm`
    (K:420-423). All terms are monotone in `w`. It gates opens and uncovered hand-offs (and LP withdrawals), never a covered exit:
    an under-funded book makes a covered exit wait for a deposit (Core 107 / 108), spec §2.8 residual R1. -/
@[noinline] def bookCovers (mData : Ptr) (long : Bool) (w c pad : UInt64) : SolanaM Bool := do
  if w == 0 then return true
  let mark ← Market.get_markPrice mData
  let im ← Market.get_imBps mData
  let minMm ← Market.get_minMm mData
  let fee ← Core.Kernels.computeMarginReq w mark (← Market.get_tradeFeeBps mData)
  let padR ← Core.Kernels.computeMarginReq w mark pad
  let oi  ← loadU64 mData (if long then Market.oiLongOff else Market.oiShortOff)
  let raw ← loadU64 mData (if long then Market.rawBasisLongOff else Market.rawBasisShortOff)
  let im0 ← Core.Kernels.computeMarginWithAdlFloor w oi raw mark im minMm
  let imW := if im0 < minMm then minMm else im0
  return bookOk imW fee padR c

/-- v7b: the per-book requirement itself (the left side of `bookOk`, saturating): Core IM with the ADL dust margin and the minMm
    floor + buyer fee + `pad` bps, on `w`; 0 for `w = 0`. `bookCovers mData long w c pad = (bookReq mData long w pad ≤ c)`. -/
@[noinline] def bookReq (mData : Ptr) (long : Bool) (w pad : UInt64) : SolanaM UInt64 := do
  if w == 0 then return 0
  let mark ← Market.get_markPrice mData
  let im ← Market.get_imBps mData
  let minMm ← Market.get_minMm mData
  let fee ← Core.Kernels.computeMarginReq w mark (← Market.get_tradeFeeBps mData)
  let padR ← Core.Kernels.computeMarginReq w mark pad
  let oi  ← loadU64 mData (if long then Market.oiLongOff else Market.oiShortOff)
  let raw ← loadU64 mData (if long then Market.rawBasisLongOff else Market.rawBasisShortOff)
  let im0 ← Core.Kernels.computeMarginWithAdlFloor w oi raw mark im minMm
  let imW := if im0 < minMm then minMm else im0
  return satAdd (satAdd imW fee) padR

/-- v7: both books pass `bookCovers` with the records converted at the live `(oi, raw)` of each side; v7b: on each book's
    SETTLED equity (`freshEquity`, council lean-risk-r8 #2), so the rule holds against the live mark and funding, not the book's
    last settle. -/
@[noinline] def booksCover (cData mData lData sData : Ptr) (mid effL effS rcLraw rcSraw : UInt64) : SolanaM Bool := do
  let pad ← loadU64 cData CfgOff.padBps
  let rcL ← sideEff mData true rcLraw
  let rcS ← sideEff mData false rcSraw
  let okL ← bookCovers mData true (satAdd effL rcL) (← freshEquity mData lData mid) pad
  let okS ← bookCovers mData false (satAdd effS rcS) (← freshEquity mData sData mid) pad
  return okL && okS

/-- v7: the LP's capital C = C_L + C_S (IM equity of both books); v7b: settled (`freshEquity`). -/
def booksEquity (mData lData sData : Ptr) (mid : UInt64) : SolanaM UInt64 := do
  return satAdd (← freshEquity mData lData mid) (← freshEquity mData sData mid)

/-- v7: the fill needs the open gates (taker gate on an opening part; W gate, book rule on anything that is not a pure
    covered exit). A pure covered exit (no opening part, no uncovered reduction) is never gated. -/
def gated (opening unc : UInt64) : Bool := opening != 0 || unc != 0

/-- v7: the min-leg rule on the taker's post-fill raw leg (`RAW_MIN`). -/
def legMinOk (raw : UInt64) : Bool := raw == 0 || raw >= RAW_MIN

/-- Post-fill gate + record update (council lean-risk-r2 #1, r3 #1/#4; v7 two books). The fill is split from the measured taker
    RAW legs (model `redN` / `openN` / `covN`, raw-basis units): covered reduction (≤ record), uncovered reduction (hand-off
    of a non-RC position to a book), opening. A PURE COVERED EXIT (no opening, no uncovered part) is never gated (an
    RC-opened position can always be closed; v2.2 Kani t3). Every other fill: on an opening part the LevGuard age gate and
    the v2.2 taker gate (G:455-491, G:361); then the LP side `wGateOk` over `s = LP_L − LP_S` and `N = λ·(C_L + C_S)/P`;
    then the per-book rule `booksCover` (1035).
    `pre` (64 B): `[tbL u8 @0, tbR @8 (raw), tbM @16 (eff), lbL u8 @24, lbM @32 (eff), wb @40, rL u8 @48, rR @56 (raw)]`. -/
@[noinline] def postFillGate (cData mData lData sData takerData pre recOut : Ptr) (mid now : UInt64) : SolanaM Unit := do
  let tbL := (← loadU8 pre 0) == 1
  let tbR ← loadU64 pre 8
  let tbM ← loadU64 pre 16
  let lbL := (← loadU8 pre 24) == 1
  let lbM ← loadU64 pre 32
  let wb  ← loadU64 pre 40
  let rL := (← loadU8 pre 48) == 1
  let rR ← loadU64 pre 56
  let (laL, laM, effL, effS) ← booksNet mData lData sData mid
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
  if !(gated opening unc) then
    log64 EVT_FILL 0 cov rcL' rcS'
    return ()
  let mark ← Market.get_markPrice mData
  let c ← booksEquity mData lData sData mid
  let n0 ← nCap c (← loadU64 cData CfgOff.lambdaBps) mark
  if opening > 0 then
    -- LevGuard D-j: no opens before t0 + minAge
    SolanaM.require (now >= (← loadU64 cData CfgOff.t0Slot) + (← loadU64 cData CfgOff.minAgeSlots)) RErr.tooYoung
    let n ← nEff cData n0 mark now
    let users ← usersSide mData taL effL effS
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
  -- v7: each book can still take every covered exit on its side, with the stress pad (never on a pure covered exit)
  SolanaM.require (← booksCover cData mData lData sData mid effL effS rcL' rcS') RErr.bookIm
  log64 EVT_FILL wa n0 rcL' rcS'

/-- Close cap of `pflData`'s leg if it is on `long`'s side, else 0 (Core `legCloseCapU64` K:1128). -/
def capOn (mData pflData mid : UInt64) (long : Bool) : SolanaM UInt64 :=
  Core.Kernels.legCloseCapU64 mData pflData mid (if long then SIDE_LONG else SIDE_SHORT)

/-! ### Exact simulation of Core's mode 1 (v7: the opposite-book option of a reducing order, and op 13 Net)
A transcription of Core's `bilateralReduceCore` (K:900-934) with `sideCapAndRedU64` (K:888) and `legCloseCap` (K:246) on the
(market, party 0, party 1) raw state. The simulation only decides how Core is called: the post-fill gate measures the real
legs, so a mis-simulation can cost a refusal, never a gate. -/

/-- Simulated raw state (64 B): `[oiL @0, oiS @8, rawL @16, rawS @24, side₀ @32, raw₀ @40, side₁ @48, raw₁ @56]`,
    party 0 = taker, 1 = LP; sides as Core (`0` flat, `1` long, `2` short). -/
-- (constant offsets per branch, so lean-svm can bound every access inside the buffer; party ∈ {0, 1})
@[inline] def pSideOff (p : UInt64) : UInt64 := if p == 0 then 32 else 48
@[inline] def pRawOff (p : UInt64) : UInt64 := if p == 0 then 40 else 56
@[inline] def sOiOff (side : UInt64) : UInt64 := if side == 1 then 0 else 8
@[inline] def sRawOff (side : UInt64) : UInt64 := if side == 1 then 16 else 24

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

/-- v7 Trade flags: bit 0 reduce-only, bit 2 own-side only; every other bit (the v5 LIFT bit 1 included) refused. -/
def flagsOk (flags : UInt8) : Bool := (flags &&& 0xFA) == 0

/-- v7 route decision (the handler calls it verbatim): `true` = a REDUCING order goes to the OPPOSITE book as a pure Core
    mode 1 (it releases margin and gross OI): only when the order is within both close caps and the exact simulation `simM1`
    lands it (`simOk`). Otherwise the order goes to the book on the taker's own
    side (`bookIsLong`), where a reduction is a mode-2/3 hand-off. -/
def useOpp (reducing simOk : Bool) (qty capT capOpp : UInt64) : Bool :=
  reducing && qty <= capT && qty <= capOpp && simOk

/-- v7 book of a fill: `true` = LP_L. A taker who sells trades with LP_L (LP_L buys), a taker who buys with LP_S (LP_S
    sells); the opposite book only on `useOpp`. So LP_L only ever buys and LP_S only ever sells in an RC Trade. -/
def bookIsLong (takerBuys opp : Bool) : Bool := if opp then takerBuys else !takerBuys

/-- The taker's Core Op 11 mode-4 fill against `book` (`buys` = the taker buys). -/
def cpiTaker (percProg dex mkt book rcPda takerPfl takerOwner : AccountView) (buys : Bool) (q px : UInt64)
    (trailStart : AccountView) (nTrail : UInt64) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  if buys then
    cpiTrade percProg dex mkt takerPfl takerOwner book rcPda q px trailStart nTrail cfgKeyPtr bump
  else
    cpiTrade percProg dex mkt book rcPda takerPfl takerOwner q px trailStart nTrail cfgKeyPtr bump

/-- Op 1 `Trade` (v7): taker vs the RC book picked by `bookIsLong`. -/
def handleTrade (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 11 && n <= 19 && ix.len >= 24) Err.invalidInstructionData
  let percProg   ← AccountView.nextCursor rcfg
  let dex        ← AccountView.nextCursor percProg
  let mkt        ← AccountView.nextCursor dex
  let lpL        ← AccountView.nextCursor mkt
  let lpS        ← AccountView.nextCursor lpL
  let rcPda      ← AccountView.nextCursor lpS
  let takerPfl   ← AccountView.nextCursor rcPda
  let takerOwner ← AccountView.nextCursor takerPfl
  let takerRec   ← AccountView.nextCursor takerOwner
  let sysProg    ← AccountView.nextCursor takerRec
  requireNonDup rcfg; requireNonDup percProg; requireNonDup dex; requireNonDup mkt
  requireNonDup lpL; requireNonDup lpS; requireNonDup rcPda; requireNonDup takerPfl; requireNonDup takerOwner
  requireNonDup takerRec; requireNonDup sysProg
  checkCfg rcfg progId
  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable takerRec) Err.invalidAccountData
  let cData := AccountView.dataPtr rcfg
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) RErr.progMismatch
  requireKeyEq (AccountView.keyPtr dex) (cData + CfgOff.dex) RErr.bindMismatch
  checkBoundMkt mkt cData
  checkBooks lpL lpS cData
  SolanaM.require (!(← AccountView.isSigner rcPda)) RErr.badPda
  verifyPda3 TAG_RC (AccountView.keyPtr rcfg) (← loadU8 cData CfgOff.bump) progId (AccountView.keyPtr rcPda) RErr.badPda
  SolanaM.require (← AccountView.isSigner takerOwner) Err.missingRequiredSignature
  requireKeyEq (AccountView.ownerPtr takerPfl) (cData + CfgOff.percProg) RErr.progMismatch
  SolanaM.require ((← AccountView.dataLen takerPfl) == PflOff.size) Err.invalidAccountData
  let takerBuys ← loadU8 ix.ptr 1
  SolanaM.require (takerBuys <= 1) RErr.badParams
  let flags ← loadU8 ix.ptr 3
  -- flags: bit 0 reduce-only, bit 2 own-side only (v7: never the opposite book); the v5 LIFT (bit 1) stays removed
  SolanaM.require (flagsOk flags) RErr.badParams
  let ro := (flags &&& 1) == 1
  let ownOnly := (flags &&& 4) == 4
  let qtyIn ← loadU64 ix.ptr 8
  let limitPx ← loadU64 ix.ptr 16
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
  let lData := AccountView.dataPtr lpL
  let sData := AccountView.dataPtr lpS
  let tData := AccountView.dataPtr takerPfl
  let mid ← loadU64 cData CfgOff.marketId
  let now ← Core.Kernels.getClockSlot
  noteBadDebt cData mData now
  -- pre-fill state: taker raw leg (record units) and effective leg, the LP's net s over both books, W at the pre-fill (oi, raw)
  let (tbL, tbR) ← legPos tData mData mid -- (mutant: effective records)
  let tbM ← if tbR == 0 then pure 0 else sideEff mData tbL tbR
  let (lbL, lbM, effL0, effS0) ← booksNet mData lData sData mid
  let wb ← wLive mData lbL lbM (← loadU64 cData CfgOff.rcLong) (← loadU64 cData CfgOff.rcShort)
  let buys := takerBuys == 1
  -- a reducing order: the taker holds a leg and trades against it
  let reducing := tbR != 0 && tbL != buys
  SolanaM.require ((!ro && !ownOnly) || reducing) RErr.badParams
  let capT ← if reducing then Core.Kernels.legCloseCapU64 mData tData mid (if tbL then SIDE_LONG else SIDE_SHORT)
             else pure 0
  -- reduce-only (flag bit 0): clamp to Core's close cap of the leg ("close all" = qty u64::MAX)
  let qty := if ro && qtyIn > capT then capT else qtyIn
  SolanaM.require (qty > 0) RErr.badParams
  -- v7 route: the book on the taker's own side (a mode-2/3 hand-off for a reduction) unless the opposite book takes the
  -- whole reducing order as a pure mode 1 (exact simulation)
  let oppData := if buys then lData else sData
  let oppOk := reducing && !ownOnly
  let capOpp ← if oppOk then capOn mData oppData mid (!tbL) else pure 0
  let sim ← stackAlloc 208
  let simOk ← if oppOk && qty <= capT && qty <= capOpp then do
      simLoad sim mData tData oppData mid
      -- (v7b: no min-leg test here; the post-fill 1034 check refuses a leg of 0 < raw < RAW_MIN identically on either route, the
      -- taker's raw burn being Core's `sideCapAndRedU64` on both, so a test here could only change which route is refused)
      simM1 sim (if tbL then 0 else 1) (if tbL then 1 else 0) qty
    else pure false
  let opp := useOpp oppOk simOk qty capT capOpp
  let bookL := bookIsLong buys opp
  -- the taker's raw burn for a reduction within the cap (Core's `sideCapAndRedU64` K:888: the whole leg at the cap)
  let burn ← if reducing && qty <= capT then do
      let oiT  ← loadU64 mData (if tbL then Market.oiLongOff else Market.oiShortOff)
      let rawT ← loadU64 mData (if tbL then Market.rawBasisLongOff else Market.rawBasisShortOff)
      let b ← simCapRed oiT rawT tbR qty
      pure (if b == 0 then 0xFFFFFFFFFFFFFFFF else b)
    else pure 0xFFFFFFFFFFFFFFFF
  -- covered exit quote (r3 #3): a reducing order whose raw burn the record covers trades at exactly mark, so Core skips the
  -- spread-payer IM check (K:1055-1059); a leg the record covers whole always qualifies
  let rValid := newBump == 256 && rM != 0 && rL == tbL && reducing && qty <= capT
  let exitQuote := rValid && (rM >= tbR || burn <= rM)
  let mark ← Market.get_markPrice mData
  let c ← booksEquity mData lData sData mid
  let n0 ← nCap c (← loadU64 cData CfgOff.lambdaBps) mark
  let nPre ← nEff cData n0 mark now
  -- opening part of this fill for the taker (G:721)
  let sameDir := tbM == 0 || tbL == buys
  let opening := if sameDir then qty else (if qty > tbM then qty - tbM else 0)
  -- util fee only on the opening part (a reduce/close never computes it: council lean-risk-r1 #3);
  -- pro-rata rounded up, toward the LP (r1 #6)
  let uf ← if opening == 0 then pure 0 else do
    let usersPre ← usersSide mData buys effL0 effS0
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
  let trailStart ← if n > 11 then AccountView.nextCursor sysProg else pure 0
  let bump ← loadU8 cData CfgOff.bump
  if bookL then
    cpiTaker percProg dex mkt lpL rcPda takerPfl takerOwner buys qty px trailStart (n - 11) (AccountView.keyPtr rcfg) bump
  else
    cpiTaker percProg dex mkt lpS rcPda takerPfl takerOwner buys qty px trailStart (n - 11) (AccountView.keyPtr rcfg) bump
  log64 EVT_ROUTE (if opp then 1 else 0) qty (if bookL then 1 else 2) burn
  -- v7 min leg: the taker's raw leg ends 0 or ≥ RAW_MIN (close-all ends 0: always admitted)
  let (_, taR) ← legRaw tData mid
  SolanaM.require (legMinOk taR) RErr.legMin
  let recOut := sim + 64
  let pre := sim + 80
  storeU8  pre 0 (if tbL then 1 else 0)
  storeU64 pre 8 tbR
  storeU64 pre 16 tbM
  storeU8  pre 24 (if lbL then 1 else 0)
  storeU64 pre 32 lbM
  storeU64 pre 40 wb
  storeU8  pre 48 (if rL then 1 else 0)
  storeU64 pre 56 rM
  postFillGate cData mData lData sData tData pre recOut mid now
  -- best-effort ratchet touch on the post-fill LP equity (G: post-fill writer)
  let c' ← booksEquity mData lData sData mid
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
  SolanaM.require (n >= 4) Err.invalidInstructionData
  let mkt ← AccountView.nextCursor rcfg
  let lpL ← AccountView.nextCursor mkt
  let lpS ← AccountView.nextCursor lpL
  requireNonDup rcfg; requireNonDup mkt; requireNonDup lpL; requireNonDup lpS
  checkCfg rcfg progId
  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData
  let cData := AccountView.dataPtr rcfg
  checkBoundMkt mkt cData
  checkBooks lpL lpS cData
  let mData := AccountView.dataPtr mkt
  let now ← Core.Kernels.getClockSlot
  noteBadDebt cData mData now
  let c ← booksEquity mData (AccountView.dataPtr lpL) (AccountView.dataPtr lpS) (← loadU64 cData CfgOff.marketId)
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
  -- v7: optional stress pad of the per-book rule @80
  if ix.len >= 88 then
    let pad ← loadU64 ix.ptr 80
    SolanaM.require (padOk pad) RErr.badParams
    storeU64 cData CfgOff.padBps pad
  log64 EVT_DIALS lam kink util (← loadU64 cData CfgOff.padBps)

/-- Op 5 `LpWithdraw` (lp authority): Core Op 7 from `book` (LP_L or LP_S; `otherBook` is the other one), then the lock
    `W ≤ N(C_L + C_S)` with `W = max(s + rcL, rcS − s)`, `s = LP_L − LP_S` (effective units at the live `(oi, raw)`): v2.2's
    `max(uL, uS) ≤ N` (W:42398) restricted to RC-routed OI plus the LP's own position, and (v7) both books still pass
    `bookCovers`. P2P OI never enters W (council lean-risk-r1 #2), and a hand-off only enters it through the gated RC fill that
    made it (council lean-risk-r2 #3). A stale record is cleared by anyone with `SyncRec`. Moving capital between books =
    a Core Op 6 deposit into one book (any depositor) and this withdrawal from the other, in one tx. -/
def handleLpWithdraw (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 12 && ix.len >= 16) Err.invalidInstructionData
  let percProg ← AccountView.nextCursor rcfg
  let dex      ← AccountView.nextCursor percProg
  let book     ← AccountView.nextCursor dex
  let rcPda    ← AccountView.nextCursor book
  let lpAuth   ← AccountView.nextCursor rcPda
  let destTok  ← AccountView.nextCursor lpAuth
  let mint     ← AccountView.nextCursor destTok
  let vaultPda ← AccountView.nextCursor mint
  let tokProg  ← AccountView.nextCursor vaultPda
  let mkt      ← AccountView.nextCursor tokProg
  let other    ← AccountView.nextCursor mkt
  requireNonDup rcfg; requireNonDup percProg; requireNonDup dex; requireNonDup book
  requireNonDup rcPda; requireNonDup lpAuth; requireNonDup destTok; requireNonDup mint
  requireNonDup vaultPda; requireNonDup tokProg; requireNonDup mkt; requireNonDup other
  checkCfg rcfg progId
  let cData := AccountView.dataPtr rcfg
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) RErr.progMismatch
  requireKeyEq (AccountView.keyPtr dex) (cData + CfgOff.dex) RErr.bindMismatch
  checkBoundMkt mkt cData
  let isL ← pubkeyEq (AccountView.keyPtr book) (cData + CfgOff.lpPfl)
  if isL then checkBooks book other cData else checkBooks other book cData
  SolanaM.require (!(← Core.Kernels.pubkeyIsZero (cData + CfgOff.lpAuth))) RErr.unauthorized
  requireKeyEq (AccountView.keyPtr lpAuth) (cData + CfgOff.lpAuth) RErr.unauthorized
  SolanaM.require (← AccountView.isSigner lpAuth) Err.missingRequiredSignature
  SolanaM.require (!(← AccountView.isSigner rcPda)) RErr.badPda
  let bump ← loadU8 cData CfgOff.bump
  verifyPda3 TAG_RC (AccountView.keyPtr rcfg) bump progId (AccountView.keyPtr rcPda) RErr.badPda
  let amount ← loadU64 ix.ptr 8
  cpiWithdraw percProg dex book rcPda destTok mint vaultPda tokProg mkt amount (AccountView.keyPtr rcfg) bump
  -- OI lock on the post-withdraw state
  let mData := AccountView.dataPtr mkt
  let lData := AccountView.dataPtr (if isL then book else other)
  let sData := AccountView.dataPtr (if isL then other else book)
  let mid ← loadU64 cData CfgOff.marketId
  let (lL, lM, effL, effS) ← booksNet mData lData sData mid
  let rcLraw ← loadU64 cData CfgOff.rcLong
  let rcSraw ← loadU64 cData CfgOff.rcShort
  let w ← wLive mData lL lM rcLraw rcSraw
  let c ← booksEquity mData lData sData mid
  let nc ← nCap c (← loadU64 cData CfgOff.lambdaBps) (← Market.get_markPrice mData)
  SolanaM.require (w <= nc) RErr.oiLock
  -- v7: nor below what each book needs to take every covered exit on its side (`bookCovers`)
  SolanaM.require (← booksCover cData mData lData sData mid effL effS rcLraw rcSraw) RErr.oiLock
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

/-! ### v7 books (decision PROD-010): LP_S creation and the netting crank -/

/-- rcfg / percProg / dex / mkt / rcPda checks shared by ops 12-13; returns the rcPda bump. -/
def checkCommon (rcfg percProg dex rcPda : AccountView) (progId : Ptr) : SolanaM UInt8 := do
  checkCfg rcfg progId
  let cData := AccountView.dataPtr rcfg
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) RErr.progMismatch
  requireKeyEq (AccountView.keyPtr dex) (cData + CfgOff.dex) RErr.bindMismatch
  SolanaM.require (!(← AccountView.isSigner rcPda)) RErr.badPda
  let bump ← loadU8 cData CfgOff.bump
  verifyPda3 TAG_RC (AccountView.keyPtr rcfg) bump progId (AccountView.keyPtr rcPda) RErr.badPda
  return bump

/-- Op 12 `InitBook` `[rcfg(W), percProg, dex(W), lpS(W, fresh Core portfolio account), rcPda]` (anyone, once; the caller pays the
    account's rent): Core Op 5 with owner = rcPda (PDA-signed), as InitRisk does for LP_L; the cfg records it as LP_S. Only this
    program can sign for it, so it changes only through RC routes (Core Op 11 needs both owners, TradeAndLiqOps:126-127). -/
def handleInitBook (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 5) Err.invalidInstructionData
  let percProg ← AccountView.nextCursor rcfg
  let dex      ← AccountView.nextCursor percProg
  let lpS      ← AccountView.nextCursor dex
  let rcPda    ← AccountView.nextCursor lpS
  requireNonDup rcfg; requireNonDup percProg; requireNonDup dex; requireNonDup lpS; requireNonDup rcPda
  let bump ← checkCommon rcfg percProg dex rcPda progId
  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData
  let cData := AccountView.dataPtr rcfg
  SolanaM.require (← Core.Kernels.pubkeyIsZero (cData + CfgOff.lpShort)) RErr.bookMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr lpS) (cData + CfgOff.lpPfl))) RErr.bookMismatch
  cpiInitPortfolio percProg dex lpS rcPda (AccountView.keyPtr rcfg) bump
  let fData := AccountView.dataPtr lpS
  SolanaM.require ((← loadU32 fData 0) == MAGIC_PORTFOLIO) RErr.birthMismatch
  requireKeyEq (fData + PflOff.owner) (AccountView.keyPtr rcPda) RErr.birthMismatch
  pubkeyCopy (cData + CfgOff.lpShort) (AccountView.keyPtr lpS)
  log64 EVT_BOOK 0 0 0 0

/-- Net candidates: `q0, q0 − 1, …, q0 − 12` (the largest mode 1 Core accepts; a smaller order can avoid a remainder with
    close cap 0 on either book, K:921-926). -/
def netLoop (sim : Ptr) (q0 : UInt64) (i : UInt64) : SolanaM UInt64 := do
  if _h : i < 13 then
    if q0 <= i then return 0
    let q := q0 - i
    let ok ← simM1 sim 0 1 q
    if ok then return q
    netLoop sim q0 (i + 1)
  else
    return 0
termination_by (13 - i.toNat)
decreasing_by
  have hlt : i.toNat < 13 := UInt64.lt_iff_toNat_lt.mp _h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- v7b: Net's post-state decision (the handler calls it verbatim): admitted only when both books pass their rule after it. -/
def netPostOk (booksOk : Bool) : Bool := booksOk

/-- Op 13 `Net` `[rcfg, percProg, dex(W), mkt(W), lpL(W), lpS(W), rcPda]`, data `[13, pad7, qty @8 (0 = as much as lands)]`
    (permissionless): LP_S buys back `q` of its short from LP_L's long at mark, a pure Core mode 1 (both books reduce, OI −q on
    both sides, gross IM falls, `s` moves only by rounding: `net_W_bound`). `q` is the largest of `min(qty, capL, capS) − i`,
    `i < 13`, that the exact simulation `simM1` lands; none → nothing is sent (event 162 with 0). Liveness of exits never
    depends on it (an exit hands into the book on the holder's own side). v7b (council lean-risk-r8 #1): the Net reverts (1035)
    unless both books pass their rule after it (`netPostOk`), so it can never strip a holder's only landing exit. Not part of
    Crank: it is optional, needs the Core accounts, and is refused whenever a book is under its rule (client/risk-keeper.ts). -/
def handleNet (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 7 && ix.len >= 16) Err.invalidInstructionData
  let percProg ← AccountView.nextCursor rcfg
  let dex      ← AccountView.nextCursor percProg
  let mkt      ← AccountView.nextCursor dex
  let lpL      ← AccountView.nextCursor mkt
  let lpS      ← AccountView.nextCursor lpL
  let rcPda    ← AccountView.nextCursor lpS
  requireNonDup rcfg; requireNonDup percProg; requireNonDup dex; requireNonDup mkt; requireNonDup lpL
  requireNonDup lpS; requireNonDup rcPda
  let bump ← checkCommon rcfg percProg dex rcPda progId
  let cData := AccountView.dataPtr rcfg
  checkBoundMkt mkt cData
  checkBooks lpL lpS cData
  let mData := AccountView.dataPtr mkt
  let lData := AccountView.dataPtr lpL
  let sData := AccountView.dataPtr lpS
  let mid ← loadU64 cData CfgOff.marketId
  let capL ← capOn mData lData mid true
  let capS ← capOn mData sData mid false
  let qtyIn ← loadU64 ix.ptr 8
  let m0 := if capL < capS then capL else capS
  let q0 := if qtyIn != 0 && qtyIn < m0 then qtyIn else m0
  let sim ← stackAlloc 64
  simLoad sim mData lData sData mid
  let q ← if q0 == 0 then pure 0 else netLoop sim q0 0
  if q == 0 then
    log64 EVT_NET 0 0 capL capS
    return ()
  let mark ← Market.get_markPrice mData
  cpiTrade percProg dex mkt lpS rcPda lpL rcPda q mark 0 0 (AccountView.keyPtr rcfg) bump
  -- v7b (council lean-risk-r8 #1): Net may never take away a holder's landing exit. After it, each book must still pass the
  -- per-book rule for every covered record on its side (both books were just settled by this mode 1), so every covered holder's
  -- own-side hand-off lands (`ExitV7b.net_keeps_exits`); otherwise the whole Net reverts (1035).
  let (_, _, effL, effS) ← booksNet mData lData sData mid
  SolanaM.require (netPostOk (← booksCover cData mData lData sData mid effL effS (← loadU64 cData CfgOff.rcLong)
    (← loadU64 cData CfgOff.rcShort))) RErr.bookIm
  log64 EVT_NET 1 q (← capOn mData lData mid true) (← capOn mData sData mid false)

/-- v7b Rebalance amount (the handler calls it verbatim): the LP authority moves what it asks; anyone else moves at most the
    destination's deficit to its full rule (pad included; plus the bad debt its settle would leave, `settledDebt`), so a permissionless call can only cure, never shuffle surplus; never more
    than the source's free capital (Core Op 7 withdraws free capital only, VaultOps:94). -/
def rebalAmt (isLp : Bool) (amount free eqDst debtDst reqDst : UInt64) : UInt64 :=
  let defi := if eqDst < reqDst then satAdd (reqDst - eqDst) debtDst else 0
  let a1 := if isLp then amount else (if amount < defi then amount else defi)
  if a1 < free then a1 else free

/-- v7b Rebalance admission (the handler calls it verbatim): something moves, and the source keeps its full rule (pad included),
    or, when the destination cannot even take its covered exits (under its rule without the pad: its exits would get Core
    107/108), the source keeps its rule without the pad (so its own covered exits still land). Not 1029: C = C_L + C_S, W and N are
    unchanged by a move between the books. -/
def rebalOk (a eqSrc reqSrc reqSrc0 eqDst reqDst0 : UInt64) : Bool :=
  a != 0 && a <= eqSrc && (eqSrc - a >= reqSrc || (eqDst < reqDst0 && eqSrc - a >= reqSrc0))

/-- Op 14 `Rebalance` `[rcfg, percProg, dex(W), mkt, src(W), dst(W), rcPda, escrow(W), mint, vaultPda(W), tokProg, caller]`, data
    `[14, pad7, amount @8]` (v7b, council lean-risk-r8 #3): moves LP capital from one book to the other with two RC-signed Core
    CPIs: Op 7 withdraw from `src` into `escrow` (an SPL token account whose authority is rcPda), then Op 6 deposit from `escrow`
    into `dst`. Permissionless (any keeper, or the exiting holder in her exit tx); `caller` = the LP authority (signer) lifts the
    deficit cap (`rebalAmt`). Admission `rebalOk` on both books' settled equity and their rule requirements (records converted at
    the live `(oi, raw)`), all decided BEFORE the CPIs. Core needs `src`'s leg refreshed this slot (RefreshLeg in the same tx). So an
    under-capitalised book is cured from the other book's capital, with no gift from the holder, whenever the LP's two books
    together still cover both sides' covered exits (`ExitV7b.rebal_cures`). -/
def handleRebalance (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 12 && ix.len >= 16) Err.invalidInstructionData
  let percProg ← AccountView.nextCursor rcfg
  let dex      ← AccountView.nextCursor percProg
  let mkt      ← AccountView.nextCursor dex
  let src      ← AccountView.nextCursor mkt
  let dst      ← AccountView.nextCursor src
  let rcPda    ← AccountView.nextCursor dst
  let escrow   ← AccountView.nextCursor rcPda
  let mint     ← AccountView.nextCursor escrow
  let vaultPda ← AccountView.nextCursor mint
  let tokProg  ← AccountView.nextCursor vaultPda
  let caller   ← AccountView.nextCursor tokProg
  requireNonDup rcfg; requireNonDup percProg; requireNonDup dex; requireNonDup mkt; requireNonDup src; requireNonDup dst
  requireNonDup rcPda; requireNonDup escrow; requireNonDup mint; requireNonDup vaultPda; requireNonDup tokProg
  requireNonDup caller
  let bump ← checkCommon rcfg percProg dex rcPda progId
  let cData := AccountView.dataPtr rcfg
  checkBoundMkt mkt cData
  let srcL ← pubkeyEq (AccountView.keyPtr src) (cData + CfgOff.lpPfl)
  if srcL then checkBooks src dst cData else checkBooks dst src cData
  -- the escrow is an SPL token account of `tokProg` (Core checks tokProg / mint / vault against the dex) whose authority is
  -- rcPda: only this program can move what the withdrawal puts there, and the deposit takes it straight back out
  requireKeyEq (AccountView.ownerPtr escrow) (AccountView.keyPtr tokProg) RErr.bindMismatch
  SolanaM.require ((← AccountView.dataLen escrow) >= 72) Err.invalidAccountData
  requireKeyEq (AccountView.dataPtr escrow) (AccountView.keyPtr mint) RErr.bindMismatch
  requireKeyEq (AccountView.dataPtr escrow + 32) (AccountView.keyPtr rcPda) RErr.badPda
  let isLp := !(← Core.Kernels.pubkeyIsZero (cData + CfgOff.lpAuth)) &&
    (← pubkeyEq (AccountView.keyPtr caller) (cData + CfgOff.lpAuth)) && (← AccountView.isSigner caller)
  let mData := AccountView.dataPtr mkt
  let mid ← loadU64 cData CfgOff.marketId
  let srcData := AccountView.dataPtr src
  let dstData := AccountView.dataPtr dst
  let (_, _, effL, effS) ← booksNet mData (if srcL then srcData else dstData) (if srcL then dstData else srcData) mid
  let pad ← loadU64 cData CfgOff.padBps
  let wL := satAdd effL (← sideEff mData true (← loadU64 cData CfgOff.rcLong))
  let wS := satAdd effS (← sideEff mData false (← loadU64 cData CfgOff.rcShort))
  let wSrc := if srcL then wL else wS
  let wDst := if srcL then wS else wL
  let eqSrc ← freshEquity mData srcData mid
  let (eqDst, debtDst) ← freshState mData dstData mid
  let reqSrc ← bookReq mData srcL wSrc pad
  let reqSrc0 ← bookReq mData srcL wSrc 0
  let reqDst ← bookReq mData (!srcL) wDst pad
  let reqDst0 ← bookReq mData (!srcL) wDst 0
  let a := rebalAmt isLp (← loadU64 ix.ptr 8) (← PortfolioHeader.get_capital srcData) eqDst debtDst reqDst
  SolanaM.require (rebalOk a eqSrc reqSrc reqSrc0 eqDst reqDst0) RErr.rebalance
  cpiWithdraw percProg dex src rcPda escrow mint vaultPda tokProg mkt a (AccountView.keyPtr rcfg) bump
  cpiDeposit percProg dex dst rcPda escrow mint vaultPda tokProg a (AccountView.keyPtr rcfg) bump
  log64 EVT_REBAL a eqSrc eqDst (if srcL then 1 else 2)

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
  else if op == 12 then handleInitBook input
  else if op == 13 then handleNet input
  else if op == 14 then handleRebalance input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

/-! ## v7 exit theorems over the RC's runtime decisions (decision PROD-010; spec §2.8)
The handler calls `bookIsLong`, `useOpp`, `legMinOk` and `gated` verbatim. Companions/RiskControllerExit.lean proves the Core
side over Toly's own record model of `tradeNettedCore` / `tradeCore` (Percolator.Verify.PureTradeCore) and the runtime kernel. -/

namespace ExitV7

/-- Flags bit 2 (own-side only): the handler passes `reducing && !ownOnly` to `useOpp`, so the order never goes to the
    opposite book; with `bookIsLong` it goes to the book on the taker's own side (`exit_book_own_side`). -/
theorem own_only_never_opp (reducing simOk : Bool) (qty capT capOpp : UInt64) :
    useOpp (reducing && !true) simOk qty capT capOpp = false := by
  simp [useOpp]

/-- Flags: reduce-only (1), own-side only (4) and both (5) are admitted; the removed LIFT bit (2) is refused. -/
theorem flags_admitted : flagsOk 0 = true ∧ flagsOk 1 = true ∧ flagsOk 4 = true ∧ flagsOk 5 = true ∧
    flagsOk 2 = false ∧ flagsOk 3 = false := by decide

/-- The holder's reduce-only close-all is routed to the book on her OWN side unless `useOpp`: a long holder sells (taker
    sells → LP_L), a short holder buys (taker buys → LP_S). -/
theorem exit_book_own_side (holderLong : Bool) : bookIsLong (!holderLong) false = holderLong := by
  cases holderLong <;> rfl

/-- The opposite book only ever takes a reducing order that both close caps cover and the exact simulation lands. -/
theorem opp_only_sim (reducing simOk : Bool) (qty capT capOpp : UInt64)
    (h : useOpp reducing simOk qty capT capOpp = true) :
    reducing = true ∧ qty.toNat ≤ capT.toNat ∧ qty.toNat ≤ capOpp.toNat ∧ simOk = true := by
  simp only [useOpp, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, UInt64.le_iff_toNat_le.mp h.1.1.2, UInt64.le_iff_toNat_le.mp h.1.2, h.2⟩

/-- On the opposite route the book is the one on the OTHER side of the holder (a pure mode 1 reduces both). -/
theorem opp_book_other_side (holderLong : Bool) : bookIsLong (!holderLong) true = !holderLong := rfl

/-- Without the opposite route, a taker who sells always meets LP_L and a taker who buys always meets LP_S: LP_L is never the
    seller and LP_S never the buyer of a default fill, so a default fill never moves a book off its side (a buyer only gains
    long or loses short, K:1012-1121). -/
theorem default_book (buys : Bool) : bookIsLong buys false = !buys := by cases buys <;> rfl

/-- Min leg: close-all (raw 0 after the fill) is always admitted. -/
theorem legMin_close_all : legMinOk 0 = true := rfl

/-- Min leg: exactly the post-fill legs strictly between 0 and RAW_MIN raw are refused (1034). -/
theorem legMin_iff (r : UInt64) : legMinOk r = false ↔ 0 < r.toNat ∧ r.toNat < 1000 := by
  have h0 : (r == 0) = decide (r.toNat = 0) := by
    by_cases h : r.toNat = 0
    · have : r = 0 := UInt64.toNat_inj.mp (by simpa using h)
      simp [this]
    · have : r ≠ 0 := fun e => h (by simp [e])
      simp [this, h]
  have h1 : decide (r ≥ RAW_MIN) = decide (1000 ≤ r.toNat) := by
    simp [RAW_MIN, UInt64.le_iff_toNat_le]
  unfold legMinOk
  rw [h0, h1]
  by_cases a : r.toNat = 0 <;> by_cases b : 1000 ≤ r.toNat <;> simp [a, b] <;> omega

/-- A pure covered exit (no opening part, no uncovered reduction) is never gated: no taker gate, no W gate, no book rule. -/
theorem covered_exit_ungated : gated 0 0 = false := rfl

/-- Every fill with an opening part or an uncovered hand-off is gated. -/
theorem open_gated (opening unc : UInt64) (h : opening ≠ 0 ∨ unc ≠ 0) : gated opening unc = true := by
  unfold gated; rcases h with h | h <;> simp [h]

/-- ADL floor (lane lean-risk-rootcause DustFacts): on a side with `raw ≤ 1000·oi` (Toly: `adl ≥ ADL_MIN` on ACTIVE,
    Verify/TypedAdlSafety.lean:49) every leg's floor close cap is at least `⌊rawB / 1000⌋`. -/
theorem cap_ge_raw_div_1000 (rawB oi raw : Nat) (hraw : 0 < raw) (hfloor : raw ≤ 1000 * oi) :
    rawB / 1000 ≤ rawB * oi / raw := by
  apply (Nat.le_div_iff_mul_le hraw).mpr
  calc rawB / 1000 * raw ≤ rawB / 1000 * (1000 * oi) := Nat.mul_le_mul_left _ hfloor
    _ = rawB / 1000 * 1000 * oi := by rw [Nat.mul_assoc]
    _ ≤ rawB * oi := Nat.mul_le_mul_right _ (Nat.div_mul_le_self rawB 1000)

/-- So a leg of at least RAW_MIN raw keeps close cap ≥ 1 under any ADL that keeps the floor: Core's `legCloseCap` (K:246,
    `rawB` when `oi ≥ raw`, else `⌊rawB·oi/raw⌋`) is ≥ 1, so an ADL never makes an RC leg Core dust. -/
theorem raw_min_cap_pos (rawB oi raw : Nat) (hraw : 0 < raw) (hfloor : raw ≤ 1000 * oi)
    (hmin : 1000 ≤ rawB) : 1 ≤ (if oi ≥ raw then rawB else rawB * oi / raw) := by
  split
  · omega
  · have := cap_ge_raw_div_1000 rawB oi raw hraw hfloor
    have : 1 ≤ rawB / 1000 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    omega

end ExitV7

/-! ## v7b (r8 narrow round): Net exit-preservation, settled equity, Rebalance bounds, pad floor -/
namespace ExitV7b

/-! ### Nat model of the per-book rule (`bookReq`) and of Core's hand-off requirement on the receiving book -/
def cdivN (a b : Nat) : Nat := (a + b - 1) / b
/-- Core `computeMarginReq` (K:273). -/
def mReqN (w p bps : Nat) : Nat := if w = 0 then 0 else cdivN (cdivN (w * p) 1000000 * bps) 10000
/-- Core `adlDustMargin` (K:269). -/
def dustN (w oi raw : Nat) : Nat := if raw = 0 ∨ raw ≤ oi ∨ w = 0 then 0 else (w - 1) / 2000000 + 1
/-- Core `computeMarginWithAdlFloor` (K:282) with the minMm floor `bookReq` applies. -/
def imN (w oi raw p im minMm : Nat) : Nat := if w = 0 then 0 else max (mReqN w p im + dustN w oi raw) minMm
/-- `bookReq` (RC): IM + buyer fee + pad on `w`. -/
def bookReqN (w oi raw p im minMm fee pad : Nat) : Nat := imN w oi raw p im minMm + mReqN w p fee + mReqN w p pad
/-- Core's hand-off requirement on the receiving book (K:1096-1110): the fee on the handed qty `q` out of free capital, then
    `requirePortfolioIm` on its whole new leg `w`. -/
def handReqN (w q oi raw p im minMm fee : Nat) : Nat := imN w oi raw p im minMm + mReqN q p fee
/-- Core `effQtyCeil` (K:238). -/
def effN (r oi raw : Nat) : Nat := if raw = 0 then 0 else if raw ≤ oi then r else cdivN (r * oi) raw

theorem cdivN_mono {a b d : Nat} (h : a ≤ b) : cdivN a d ≤ cdivN b d := by
  unfold cdivN; exact Nat.div_le_div_right (by omega)

theorem le_mul_cdivN (x d : Nat) (hd : 0 < d) : x ≤ d * cdivN x d := by
  unfold cdivN
  have h1 := Nat.div_add_mod (x + d - 1) d
  have h2 := Nat.mod_lt (x + d - 1) hd
  omega

theorem cdivN_add_le (x y d : Nat) (hd : 0 < d) : cdivN (x + y) d ≤ cdivN x d + cdivN y d := by
  have hx := le_mul_cdivN x d hd
  have hy := le_mul_cdivN y d hd
  unfold cdivN
  apply (Nat.div_le_iff_le_mul_add_pred hd).2
  rw [Nat.mul_add]
  unfold cdivN at hx hy
  omega

theorem mReqN_mono {w w' : Nat} (p bps : Nat) (h : w ≤ w') : mReqN w p bps ≤ mReqN w' p bps := by
  unfold mReqN
  by_cases hw : w = 0
  · simp [hw]
  · have hw' : w' ≠ 0 := by omega
    simp only [hw, hw', ite_false]
    exact cdivN_mono (Nat.mul_le_mul_right _ (cdivN_mono (Nat.mul_le_mul_right _ h)))

theorem dustN_mono {w w' : Nat} (oi raw : Nat) (h : w ≤ w') : dustN w oi raw ≤ dustN w' oi raw := by
  unfold dustN
  by_cases hw : w = 0
  · simp [hw]
  · have hw' : w' ≠ 0 := by omega
    by_cases hc : raw = 0 ∨ raw ≤ oi
    · have h1 : raw = 0 ∨ raw ≤ oi ∨ w = 0 := by rcases hc with hc | hc <;> simp [hc]
      have h2 : raw = 0 ∨ raw ≤ oi ∨ w' = 0 := by rcases hc with hc | hc <;> simp [hc]
      simp only [h1, h2, ite_true]; exact Nat.le_refl 0
    · have h1 : ¬ (raw = 0 ∨ raw ≤ oi ∨ w = 0) := by omega
      have h2 : ¬ (raw = 0 ∨ raw ≤ oi ∨ w' = 0) := by omega
      simp only [h1, h2, ite_false]
      exact Nat.succ_le_succ (Nat.div_le_div_right (by omega))

theorem imN_mono {w w' : Nat} (oi raw p im minMm : Nat) (h : w ≤ w') : imN w oi raw p im minMm ≤ imN w' oi raw p im minMm := by
  unfold imN
  by_cases hw : w = 0
  · simp [hw]
  · have hw' : w' ≠ 0 := by omega
    simp only [hw, hw', ite_false]
    have := mReqN_mono p im h; have := dustN_mono oi raw h
    omega

theorem effN_mono {r r' : Nat} (oi raw : Nat) (h : r ≤ r') : effN r oi raw ≤ effN r' oi raw := by
  unfold effN
  by_cases h0 : raw = 0
  · simp [h0]
  · by_cases h1 : raw ≤ oi
    · simp [h0, h1, h]
    · simp only [h0, h1, ite_false]; exact cdivN_mono (Nat.mul_le_mul_right _ h)

theorem effN_add_le (a b oi raw : Nat) : effN (a + b) oi raw ≤ effN a oi raw + effN b oi raw := by
  unfold effN
  by_cases h0 : raw = 0
  · simp [h0]
  · by_cases h1 : raw ≤ oi
    · simp [h0, h1]
    · simp only [h0, h1, ite_false]; rw [Nat.add_mul]; exact cdivN_add_le _ _ _ (by omega)

/-- (r8 #1, the core lemma) If a book passes the RC's per-book rule for `w = eff(own raw) + eff(records on its side)` within
    its settled equity `c`, then the hand-off of ANY covered holder on that side (her raw `rH ≤` the side's records, handed qty
    `q ≤ eff(rH)`) meets Core's requirement on the receiving book: IM on its whole new leg `eff(rB + rH)` plus the fee on `q`. -/
theorem handoff_covered (rB rH rc q oi raw p im minMm fee pad c : Nat)
    (hrH : rH ≤ rc) (hq : q ≤ effN rH oi raw)
    (hok : bookReqN (effN rB oi raw + effN rc oi raw) oi raw p im minMm fee pad ≤ c) :
    handReqN (effN (rB + rH) oi raw) q oi raw p im minMm fee ≤ c := by
  unfold bookReqN at hok; unfold handReqN
  have hw : effN (rB + rH) oi raw ≤ effN rB oi raw + effN rc oi raw :=
    Nat.le_trans (effN_add_le rB rH oi raw) (Nat.add_le_add_left (effN_mono oi raw hrH) _)
  have hi := imN_mono oi raw p im minMm hw
  have hq' : q ≤ effN rB oi raw + effN rc oi raw :=
    Nat.le_trans hq (Nat.le_trans (effN_mono oi raw hrH) (Nat.le_add_left _ _))
  have hf := mReqN_mono p fee hq'
  omega

/-- The pad never lowers the requirement (the no-pad rule is weaker). -/
theorem mReqN_zero_bps (w p : Nat) : mReqN w p 0 = 0 := by
  unfold mReqN cdivN; split
  · rfl
  · simp

theorem bookReqN_pad_mono (w oi raw p im minMm fee pad : Nat) :
    bookReqN w oi raw p im minMm fee 0 ≤ bookReqN w oi raw p im minMm fee pad := by
  unfold bookReqN; rw [mReqN_zero_bps]; omega

/-- (r8 #1) `net_keeps_exits`: Net is admitted only on `netPostOk (both books pass their rule on settled equity)`; then every
    covered holder on either side has a landing own-side hand-off in the post-Net state (the book's requirement, by
    `handoff_covered`). So Net can never take away a holder's only landing exit. -/
theorem net_keeps_exits (booksOk : Bool) (h : netPostOk booksOk = true)
    (rB rH rc q oi raw p im minMm fee pad c : Nat)
    (hbook : booksOk = true → bookReqN (effN rB oi raw + effN rc oi raw) oi raw p im minMm fee pad ≤ c)
    (hrH : rH ≤ rc) (hq : q ≤ effN rH oi raw) :
    handReqN (effN (rB + rH) oi raw) q oi raw p im minMm fee ≤ c :=
  handoff_covered rB rH rc q oi raw p im minMm fee pad c hrH hq (hbook h)

/-! ### Settled equity (r8 #2) -/
theorem netOf_toNat (loss pp : UInt64) :
    (if loss > pp then loss - pp else (0 : UInt64)).toNat = loss.toNat - pp.toNat := by
  split
  · next h => rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h)]
  · next h =>
    have : ¬ pp.toNat < loss.toNat := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h')
    simp; omega

/-- (r8 #2) The RC's settled equity is exactly Core's post-settle `capital + lockedMm` on the loss side: `eq − (loss − posPnl)`,
    truncated at 0 (`settleFirewallLoss` burns posPnl, then free capital, then the leg's lockedMm). -/
theorem settledEq_toNat (eq loss pp : UInt64) :
    (settledEq eq loss pp).toNat = eq.toNat - (loss.toNat - pp.toNat) := by
  have hn := netOf_toNat loss pp
  unfold settledEq; dsimp only
  generalize (if loss > pp then loss - pp else (0 : UInt64)) = net at hn ⊢
  split
  · next h => have := UInt64.le_iff_toNat_le.mp h; simp; omega
  · next h =>
    have h' : ¬ eq.toNat ≤ net.toNat := fun h' => h (UInt64.le_iff_toNat_le.mpr h')
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega

/-- (r8 #2) The bad debt the same settle leaves: `(loss − posPnl) − eq`, truncated. -/
theorem settledDebt_toNat (eq loss pp : UInt64) :
    (settledDebt eq loss pp).toNat = (loss.toNat - pp.toNat) - eq.toNat := by
  have hn := netOf_toNat loss pp
  unfold settledDebt; dsimp only
  generalize (if loss > pp then loss - pp else (0 : UInt64)) = net at hn ⊢
  split
  · next h => have := UInt64.lt_iff_toNat_lt.mp h; rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h)]; omega
  · next h => have : ¬ eq.toNat < net.toNat := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h'); simp; omega

/-- (r8 #2) Settled equity never exceeds the stored equity (a pending gain is not counted), and equity + net loss balances
    stored equity + debt exactly. -/
theorem settledEq_le (eq loss pp : UInt64) : (settledEq eq loss pp).toNat ≤ eq.toNat := by
  rw [settledEq_toNat]; omega
theorem settled_balance (eq loss pp : UInt64) :
    (settledEq eq loss pp).toNat + (loss.toNat - pp.toNat) = eq.toNat + (settledDebt eq loss pp).toNat := by
  rw [settledEq_toNat, settledDebt_toNat]; omega


theorem umin_le_right (x y : UInt64) : (if x < y then x else y) ≤ y := by
  split
  · next h => exact UInt64.le_of_lt h
  · exact UInt64.le_refl _
theorem umin_le_left (x y : UInt64) : (if x < y then x else y) ≤ x := by
  split
  · exact UInt64.le_refl _
  · next h => exact UInt64.not_lt.mp h

/-- (r8 #3) Rebalance never moves more than the source's free capital (Core Op 7 would refuse more anyway). -/
theorem rebalAmt_le_free (isLp : Bool) (amount free eqDst debtDst reqDst : UInt64) :
    rebalAmt isLp amount free eqDst debtDst reqDst ≤ free := by
  unfold rebalAmt; dsimp only; exact umin_le_right _ _

/-- (r8 #3) A permissionless (non-LP) caller moves at most the destination's deficit to its padded rule plus its bad debt. -/
theorem rebalAmt_stranger_le (amount free eqDst debtDst reqDst : UInt64) :
    rebalAmt false amount free eqDst debtDst reqDst ≤
      (if eqDst < reqDst then satAdd (reqDst - eqDst) debtDst else 0) := by
  unfold rebalAmt; dsimp only
  generalize (if eqDst < reqDst then satAdd (reqDst - eqDst) debtDst else 0) = d
  simp only [Bool.false_eq_true, ite_false]
  exact UInt64.le_trans (umin_le_left _ _) (umin_le_right _ _)

/-- (r8 #3) A stranger can never move anything out of a book when the destination already passes its rule. -/
theorem rebal_stranger_needs_deficit (amount free eqDst debtDst reqDst eqSrc reqSrc reqSrc0 reqDst0 : UInt64)
    (h : reqDst ≤ eqDst) :
    rebalOk (rebalAmt false amount free eqDst debtDst reqDst) eqSrc reqSrc reqSrc0 eqDst reqDst0 = false := by
  have hle := rebalAmt_stranger_le amount free eqDst debtDst reqDst
  have hn : ¬ eqDst < reqDst := fun h' => absurd h (UInt64.not_le.mpr h')
  simp only [hn, ite_false] at hle
  have h0 : rebalAmt false amount free eqDst debtDst reqDst = 0 := by
    have := UInt64.le_iff_toNat_le.mp hle; apply UInt64.toNat_inj.mp; simp at this ⊢; omega
  rw [h0]; simp [rebalOk]

/-- (r8 #3) What Rebalance admits: a non-zero amount within the source's equity that leaves the source at its padded rule, or
    (destination under its no-pad rule) at its own no-pad rule. Either way the source keeps at least its no-pad requirement
    whenever that is below the padded one, so a cure never breaks the source's exits. -/
theorem rebalOk_src (a eqSrc reqSrc reqSrc0 eqDst reqDst0 : UInt64) (hp : reqSrc0 ≤ reqSrc)
    (h : rebalOk a eqSrc reqSrc reqSrc0 eqDst reqDst0 = true) :
    a ≠ 0 ∧ a ≤ eqSrc ∧ reqSrc0 ≤ eqSrc - a := by
  unfold rebalOk at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  rcases h3 with h3 | ⟨_, h3⟩
  · exact UInt64.le_trans hp h3
  · exact h3

/-- (r8 #5) The padBps floor: every admitted pad is in [PAD_MIN, PAD_MAX] = [100, 5000] bps. -/
theorem padOk_bounds (pad : UInt64) (h : padOk pad = true) : 100 ≤ pad.toNat ∧ pad.toNat ≤ 5000 := by
  unfold padOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  exact ⟨UInt64.le_iff_toNat_le.mp h1, UInt64.le_iff_toNat_le.mp h2⟩

end ExitV7b

end Companions.Variants.RcEffRec
