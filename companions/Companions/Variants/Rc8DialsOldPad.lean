/-
  Companions.RiskController (v8c)
  The v2.2 growth controller (dynamic, capital-derived leverage and capacity) and the LevGuard
  tighten-only overlay, re-implemented as a companion over UNMODIFIED Toly Core (`percolator-lean`
  a653dcf, round-15 mainnet bytes, including the #192 fix 6ad27d5). Spec: ~/orch-lab/kb/lean/specs/risk-v22.md §2.10.

  Why a companion can enforce it (Core facts, d8dee78 line numbers; unchanged at a653dcf except `closeSingleLegSide`):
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
      * a pure covered reduction is NEVER gated by the RC's own gates (v2.2 Kani t3; Core can still refuse it, see v4 below, and what
        a holder can count on is stated only in docs/risk-spec-2.11.md), and a
        reducing order of a covered leg is quoted at exactly mark, so Core's spread-payer IM check (K:1055-1059) never
        runs on it (r3 #3); a reducing order never flips by Core's ADL'd-side netting rounding (qty pre-capped);
      * every other fill must not grow `W = max(s + rcL, rcS − s)` (s = signed LP, rcL/rcS = Σ records per
        side converted to effective units at the side's live `(oi, raw)` with Core's `effQtyCeil`), except that a fill with no hand-off part (an RC open) may grow it up to `N = λ·C/P` on an ACTIVE
        market. W is the LP's worst |exposure| after any set of covered exits; covered exits never grow W
        (`covered_long_close_W_noninc`), `|LP| ≤ W` (`w_ge_abs`), and with no hand-offs `W = max(rcL, rcS)` =
        v2.2's `max(uL, uS)` (`w_no_handoff`). So the LP grows only through RC opens (v2.2 exclusivity for LP
        growth), and the RC's own gates do not refuse a covered exit.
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
  - v7 / v7b (decision PROD-010) used two sided books LP_L / LP_S with Net and Rebalance; council lean-risk-r9 vetoed them (an
    outsider shapes the records and Nets one book flat, so the stated exit window depended on the record mix).
  - v8 (lane lean-risk-v8, DESIGN.md there): Toly's #192 fix (6ad27d5) lets Core ClearDeadLeg (Op 13, permissionless) clear a
    close-cap-0 dust leg on ACTIVE (F1). With it ONE LP suffices, plus two rcPda-owned receivers that take at most 4 atoms per
    exit on the holder's own side:
    * One LP (`lpPfl`, either side). W = max(s + rcL + rxL, rcS + rxS − s) over the signed LP leg s, the records at the live
      (oi, raw) and the receivers' legs; C = the LP's settled equity. The LP lock (`lpCovers`: Core IM with the ADL floor +
      buyer fee on W at the STRESSED mark p·(1 + σ), plus the loss over a ±σ band on the loss leg L* = max(wL + aL, wS + aS),
      ≤ settled equity; σ = `padBps` ≥ PAD_MIN = 2000; what the lock buys: docs/risk-spec-2.11.md "The risk window") gates opens
      and uncovered fills (1035), LpWithdraw (1029),
      Drain (1035) and (v8f) a SetDials σ raise (1035), never a covered exit. Default σ PAD_DEFAULT = 2000 bps.
    * Receivers RX_L / RX_S (op 12, anyone, once per side). Each must cover IM(leg + RX_ATOMS) + fee (`rxCovers`, 1037) after
      every gated fill, every receiver withdrawal and every Split into it (self-attack A6).
    * Exit of a holder with close cap q against the LP's opposite cap c (`exitCase`, the first step of the route
      `ExitV8.route` that `ExitV8.solo_exit_v8` proves leaves the holder flat over Toly's runtime kernels):
      q = 0: Core ClearDeadLeg of her own leg (F1); LP flat / same side: the whole cap handed into the LP (case 0, a mode-2/3
      hand-off); c = 0: Core ClearDeadLeg of the LP's leg first (case 1); c = q or c ≥ q + 2: mode 1 of q (3); c ≤ q − 2: one
      mode-4 fill of exactly c + q2 (4, `simM1` sizes q2); |q − c| = 1: op 13 Split hands j = `splitJ q c` ≤ 4 atoms to her
      side's receiver at mark (case 5), then case 3. A reduce-only close-all sends the exact size of its case (no mode-0 step,
      so no 114 at maxOi). ExitV8.route_rx_le4: a receiver never takes more than 4 atoms per exit.
    * Op 14 Drain (permissionless) moves a receiver's leg into the LP by the same case split. No exit depends on it.
    * Removed: LP_S, Net, Rebalance, RAW_MIN / 1034 (legs of any size have a route), flags bit 2.
    Theorems: Companions/RiskControllerExitV8.lean (`solo_exit_v8`, Lemmas A/B, F1 invariant), RiskControllerExitV8Refine.lean
    (the Nat transcription == the compiled Core kernels), RiskControllerV8Link.lean (`exitCase` / `splitJ` == the route's first
    step), `ExitV7.*` below (retained decisions), RiskControllerExit.lean (cross-check against Toly's pure model).

  Instructions (1-byte opcode):
  0 InitRisk  `[rcfg(W,S fresh 552 B), payer(S), percProg, dex(W), mkt, lpPfl(W fresh Core pfl), rcPda, mrec?]`, data 232 B
              (`padBps` = the stress σ, u64 @224: 0 = PAD_DEFAULT 2000, else PAD_MIN 2000..PAD_MAX 5000)
              v8c (M4b): the payer must control the market's immutable `rewardRecipient` (1039), else no cfg: spec
              docs/risk-spec-2.11.md "InitRisk authority". `mrec` = the Launcher MarketRecord, read only when the payer is not the
              recipient (`initAuthOk`, `recAuthority`).
  1 Trade     `[rcfg(W), percProg, dex(W), mkt(W), lp(W), rxL(W), rxS(W), rcPda, takerPfl(W), takerOwner(S,W), takerRec(W),
               systemProgram, +≤8 markets]`
              data `[1, takerBuys u8, recBump u8 (unused), flags u8, pad4, qty u64 @8, limitPx u64 @16]`; flags bit 0 =
              reduce-only (qty clamped to Core's close cap; refused 1023 if the order does not reduce; "close all" = qty ≥ the
              cap); every other flag bit refused 1023; a close-all in case 5 that Core's own netting would not close: 1038.
              Creates `takerRec` (payer takerOwner) on the first RC fill. Event 161 `[exitCase (9 = not a close-all), qty, c, burn]`.
  2 Crank     `[rcfg(W), mkt, lp]` (permissionless: stress + ratchet)
  3 Report    `[rcfg(W), riskKey(S)]` data `[3, pad7, lCapX100 @8, nMultBps @16, attestedDepth @24]`
  4 SetDials  `[rcfg(W), riskAuth(S), mkt]` (+ `[lp, rxL, rxS]` for a σ raise) data `[4, pad7, lambda @8, kink @16, utilMax @24,
              thr0..2 @32.., lev1..3 @56.., padBps @80 (optional)]`; a σ raise reads the three accounts and runs `lpCovers`
              (1035; docs/risk-spec-2.11.md "The anchor")
  5 LpWithdraw `[rcfg(W), percProg, dex(W), lp(W), rcPda, lpAuth(S), destTok(W), mint, vaultPda(W), tokProg, mkt, rxL(W), rxS(W)]`
              data `[5, src u8 (0 LP / 1 RX_L / 2 RX_S), pad6, amount @8]`; Core Op 7 from the source, then for the LP
              `W ≤ N(C)` and `lpCovers` (1029), for a receiver `rxCovers` (1037).
              v8e: from the LP under open holder records, also the lock at the anchor mark p0 (`lpHeadP`, 1029; rcfg
              writable, else 1029); docs/risk-spec-2.11.md "The anchor".
              v8d: a CLOSED bound market (`boundMktClosed`) takes the flat-portfolio branch instead (docs/risk-spec-2.11.md
              "Closed market (v8d)").
  6 SyncRec   `[rcfg(W), takerRec(W), takerPfl, mkt]` (permissionless): clamps a record to the portfolio's live position.
  7 InitRec   `[rcfg, payer(S,W), takerPfl, takerRec(W), systemProgram]`: creates a record ahead of the first fill.
  8-11        removed (v7): invalid instruction.
  12 InitReceiver `[rcfg(W), percProg, dex(W), rx(W fresh Core pfl), rcPda]` data `[12, side (1 RX_L / 2 RX_S)]` (anyone, once
              per side; 1033 if set or equal to another RC portfolio). Until both exist every Trade / LpWithdraw / Split /
              Drain refuses (1033).
  13 Split    `[rcfg(W), percProg, dex(W), mkt(W), lp, rxL(W), rxS(W), rcPda, holderPfl(W), holderOwner(S), holderRec(W),
              (holderTok(W), mint, vaultPda(W), tokProg)?]`
              data `[13]`: exit case 5 only (else 1038); j = `splitJ q c` covered atoms (else 1032) to the same-side receiver
              at mark; event 166 `[j, q, c, burn]`. v8b (council r10c #3/#4): with the 4 token accounts the RC itself deposits the
              receiver's shortfall (`rxTopUp`: IM(e + j + 1 + RX_ATOMS) + fee(e + j + 1 + RX_ATOMS) + fee(j) + its settle debt − its
              settled equity) from the holder's token account (holder signs) before the hand-off, and adds it to `rxHeld` of that
              side, which LpWithdraw never takes (event 168 `[topUp, side, held, 0]`).
  14 Drain    `[rcfg, percProg, dex(W), mkt(W), lp(W), rxL(W), rxS(W), rcPda]` data `[14, side]` (permissionless): the
              receiver's leg into the LP by `exitCase` (cases 0 / 3 / 4; otherwise a no-op); event 167 `[landed, qty, case, side]`.
-/
import LeanSVM
import Percolator.Layout
import Percolator.Core.Kernels

namespace Companions.Variants.Rc8DialsOldPad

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
def EVT_ROUTE  : UInt64 := 161 -- v8 [exitCase (0 hand-off / 1 LP dust / 3 mode 1 / 4 netted / 5 |q-c|=1; 9 not a close-all), qty, LP opposite cap c, taker raw burn]
def EVT_RXINIT : UInt64 := 165 -- v8 InitReceiver [side 1 long / 2 short, 0, 0, 0]
def EVT_SPLIT  : UInt64 := 166 -- v8 Split [j, q, c, holder raw burn]
def EVT_DRAIN  : UInt64 := 167 -- v8 Drain [landed 0/1, qty, exitCase, side 1 rxL / 2 rxS]
def EVT_TOPUP  : UInt64 := 168 -- v8b Split top-up [atoms deposited, side 1 rxL / 2 rxS, rxHeld of that side after, 0]
def EVT_GROW   : UInt64 := 170 -- A GrowCfg [legacy rcLong, rcShort, lo, hi]
def EVT_LPWD_CLOSED : UInt64 := 169 -- v8d LpWithdraw on a CLOSED bound market [amount, src 0 LP / 1 rxL / 2 rxS, 0, 0]
/-- The largest stress σ (bps of the mark) a cfg may set. -/
def PAD_MAX    : UInt64 := 5000
/-- v8b (PROD-016): the smallest stress σ (bps of the mark; 2000 = 20%). σ is the band of the LP lock `lpCovers`. What a lock
    that holds buys, which parts of it the runtime ensures, and where it is anchored are stated in
    docs/risk-spec-2.11.md ("The risk window", "The anchor") and nowhere else; the formal statement is `CapitalV8.window_path`. -/
def PAD_MIN    : UInt64 := 2000
/-- An admissible stress σ (InitRisk, SetDials). -/
def padOk (pad : UInt64) : Bool := PAD_MIN <= pad && pad <= PAD_MAX
/-- v8b default stress σ = PAD_MIN (20%); InitRisk pad 0 = default. -/
def PAD_DEFAULT : UInt64 := 2000
/-- σ is bits 0-15 of the cfg word @496 (v8e: bits 16-63 hold the anchor mark p0, `anchorP0`). -/
def PAD_MASK : UInt64 := 0xFFFF
/-- v8: the most a receiver absorbs per exit (route 3d hands 1 or 3 atoms, 3e at most 4: `ExitV8.route_rx_le4`). -/
def RX_ATOMS : UInt64 := 4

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
  def rxMismatch     : UInt64 := 1033 -- v8: a receiver already set / not a fresh rcPda-owned Core portfolio / the LP's key
  -- 1034 (v7 legMin) is retired in v8: a leg of any size has a route (`ExitV8.solo_exit_v8`)
  def lpLock         : UInt64 := 1035 -- v8: an open / uncovered fill / Drain hand-off / (v8f) SetDials σ raise the LP cannot margin on both worst-case sides
  -- 1036 (v7b Rebalance) is retired in v8 (one LP, nothing to rebalance)
  def rxIm           : UInt64 := 1037 -- v8: a receiver cannot margin its leg + RX_ATOMS (gates opens and its own withdrawals)
  def splitFirst     : UInt64 := 1038 -- v8: a close-all on |q - c| = 1 that Core would refuse (send op 13 Split first), or a
                                      -- Split outside that case
  def notAuthority   : UInt64 := 1039 -- v8c (M4b): InitRisk payer does not control the market's immutable rewardRecipient
end RErr

/-! ### Exact byte offsets: `RiskCfg` (504 B, v7). All u64 fields 8-aligned. -/
namespace CfgOff
  def size          : UInt64 := 552
  def magic         : UInt64 := 0    -- u32 "PLRC"
  def bump          : UInt64 := 4    -- u8 bump of rcPda = PDA["plrc", rcfg, bump]
  def venueMode     : UInt64 := 5    -- u8: 0 = book tier only, 1 = venue (attested) tier required
  def attMaxTier    : UInt64 := 6    -- u8: attested venue tier cap (v2.2 ATTESTED_MAX_TIER_DEFAULT = 1)
  def version       : UInt64 := 7    -- u8 = 6 (v8b: stress lock + rxHeld; v8: one LP + two receivers); `checkCfg` requires it
  def percProg      : UInt64 := 8
  def dex           : UInt64 := 40
  def market        : UInt64 := 72
  def lpPfl         : UInt64 := 104  -- the LP (v8: the only LP portfolio)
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
  def rxLong        : UInt64 := 464  -- v8: RX_L, the long receiver (zero until op 12 InitReceiver side 1)
  def padBps        : UInt64 := 496  -- v8b: the stress σ of the LP lock, bps of the mark (PAD_MIN 2000..PAD_MAX; default 2000), bits 0-15;
                                     -- v8e: bits 16-55 = the anchor mark p0, bits 56-63 = P0_TAG when stored (`anchorP0`)
  def rxShort       : UInt64 := 504  -- v8: RX_S, the short receiver (zero until op 12 InitReceiver side 2)
  def rxHeldL       : UInt64 := 536  -- v8b: Σ holder top-ups into RX_L (Split, r10c #3/#4); LpWithdraw keeps them in RX_L
  def rxHeldS       : UInt64 := 544  -- v8b: the same for RX_S
  -- A (cohort ranges, DECISION-rc-anchor-1219 option A): the cfg is GROWN to `sizeA` (op 15 GrowCfg on a 552 B cfg; InitRisk takes
  -- `sizeA` fresh); version byte 6 and every field below 552 unchanged (LongTailVault reads bytes < 456 only, `dataLen >= 456`).
  def coEpoch       : UInt64 := 552  -- A: the epoch of the newest cohort ever opened (0 = only the legacy cohort of GrowCfg)
  def coTab         : UInt64 := 560  -- A: CO_K cohort slots of CO_STRIDE bytes: `[fe, aLraw, aSraw, lo, hi]` (`CoOff`)
  def sizeA         : UInt64 := 720  -- A: 560 + CO_K·CO_STRIDE
end CfgOff

/-- A: the number of cohort slots. -/
def CO_K : UInt64 := 4
/-- A: bytes per cohort slot. -/
def CO_STRIDE : UInt64 := 40
/-! A cohort slot (`CfgOff.coTab + CO_STRIDE·i`): `fe` = its first epoch (a record with epoch `e` belongs to the live slot with the
  largest `fe ≤ e`), `aL` / `aS` = the raw-basis sums of the long / short records in it, `[lo, hi]` = the marks of every opening fill
  of those records (exact; Core MAX_PRICE < 2^40). A slot is live iff `aL ||| aS ≠ 0`. -/
namespace CoOff
  def fe : UInt64 := 0
  def aL : UInt64 := 8
  def aS : UInt64 := 16
  def lo : UInt64 := 24
  def hi : UInt64 := 32
end CoOff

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
  def epoch   : UInt64 := 80  -- A (record v3, 88 B): the epoch of the cohort the record's opening fills joined (`coFind`)
  def sizeA   : UInt64 := 88  -- A: record v3 (version 3); a v2 record (80 B) reads epoch 0 (the legacy cohort)
end RecOff
def MAGIC_REC : UInt32 := 0x54524C50 -- "PLRT"
def CFG_VERSION : UInt8 := 6
def REC_VERSION : UInt8 := 2
/-- A: record v3 (88 B, `RecOff.epoch`). -/
def REC_VERSION_A : UInt8 := 3
def TAG_REC   : UInt32 := 0x74726c70 -- "plrt"
/-- Rent-exempt minimum for 80 B at the default rent (`(128 + 80)·3480·2`). -/
def REC_RENT  : UInt64 := 1447680
/-- A: rent-exempt minimum for an 88 B record v3 at the default rent (`(128 + 88)·3480·2`; the live 2575/byte needs less). -/
def REC_RENT_A : UInt64 := 1503360
/-- A: rent-exempt minimum for the grown 720 B cfg at the default rent (`(128 + 720)·3480·2`). -/
def CFG_RENT_A : UInt64 := 5902080

theorem rec_layout_valid : RecOff.rcfg + 32 = RecOff.pfl ∧ RecOff.pfl + 32 = RecOff.size := by decide

theorem rc_layout_sizes_valid :
    CfgOff.lastTarget + 8 = CfgOff.rxLong ∧ CfgOff.rxLong + 32 = CfgOff.padBps ∧ CfgOff.padBps + 8 = CfgOff.rxShort ∧
    CfgOff.rxShort + 32 = CfgOff.rxHeldL ∧ CfgOff.rxHeldL + 8 = CfgOff.rxHeldS ∧ CfgOff.rxHeldS + 8 = CfgOff.size ∧
    CfgOff.size % 8 == 0 ∧
    CfgOff.percProg + 32 = CfgOff.dex ∧ CfgOff.dex + 32 = CfgOff.market ∧
    CfgOff.market + 32 = CfgOff.lpPfl ∧ CfgOff.lpPfl + 32 = CfgOff.riskAuth ∧
    CfgOff.riskAuth + 32 = CfgOff.lpAuth ∧ CfgOff.lpAuth + 32 = CfgOff.riskKey ∧
    CfgOff.riskKey + 32 = CfgOff.marketId := by
  decide

/-- A: the grown layout: the cohort header and table follow the v8b fields, in 8-aligned words, and records v3 add one word. -/
theorem co_layout_valid :
    CfgOff.size = CfgOff.coEpoch ∧ CfgOff.coEpoch + 8 = CfgOff.coTab ∧ CfgOff.coTab + CO_K * CO_STRIDE = CfgOff.sizeA ∧
    CfgOff.sizeA % 8 == 0 ∧ CoOff.hi + 8 = CO_STRIDE ∧ RecOff.size = RecOff.epoch ∧ RecOff.epoch + 8 = RecOff.sizeA ∧
    REC_RENT_A = (128 + RecOff.sizeA) * 3480 * 2 ∧ CFG_RENT_A = (128 + CfgOff.sizeA) * 3480 * 2 := by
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

/-! ### LP-side bound, covered exits not gated (council lean-risk-r1 #1, lean-risk-r2 #1)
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
  -- A: only a grown cfg (720 B, the cohort table); a 552 B cfg takes op 15 GrowCfg first
  SolanaM.require ((← AccountView.dataLen rcfg) == CfgOff.sizeA) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr rcfg) CfgOff.magic) == MAGIC_RCFG) PErr.invalidMagic
  -- v3 aggregates are raw-basis units: an older cfg must not be read as one (council lean-risk-r3 note)
  SolanaM.require ((← loadU8 (AccountView.dataPtr rcfg) CfgOff.version) == CFG_VERSION) Err.invalidAccountData

/-- Core accounts bound in the cfg: owner == percProg, size, magic, key == cfg field, marketId == cfg field, (v8d) dex == cfg field. -/
@[noinline] def checkBoundMkt (mkt : AccountView) (cData : Ptr) : SolanaM Unit := do
  requireKeyEq (AccountView.ownerPtr mkt) (cData + CfgOff.percProg) RErr.progMismatch
  SolanaM.require ((← AccountView.dataLen mkt) == Market.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr mkt) 0) == MAGIC_MARKET) PErr.invalidMagic
  requireKeyEq (AccountView.keyPtr mkt) (cData + CfgOff.market) RErr.bindMismatch
  SolanaM.require ((← Market.get_marketId (AccountView.dataPtr mkt)) == (← loadU64 cData CfgOff.marketId))
    RErr.bindMismatch
  requireKeyEq (AccountView.dataPtr mkt + Market.dexOff) (cData + CfgOff.dex) RErr.bindMismatch

/-- v8d (LOW-1) pure model of LpWithdraw's branch choice: `keyOk` = the account passed is at the cfg's market key; `owner`, `size`,
    `magic`, `dex`, `mid` = it is owned by cfg.percProg, has Market.size bytes, MAGIC_MARKET, market.dex == cfg.dex and
    market.marketId == cfg.marketId (the facts `checkBoundMkt` requires besides the key). CLOSED = the key matches and one fact
    fails. Spec: docs/risk-spec-2.11.md "Closed market (v8d)". -/
def mktClosedB (keyOk owner size magic dex mid : Bool) : Bool := keyOk && !(owner && size && magic && dex && mid)

/-- The closed branch is never taken for an account `checkBoundMkt` accepts (all six facts hold), so a live bound market always
    takes the unchanged path. -/
theorem mktClosed_never_bound : mktClosedB true true true true true true = false := by decide

/-- The closed branch is taken only at the cfg's market key, and only when the owner is not Core or the bound identity is gone. -/
theorem mktClosed_only_if (k o z m d i : Bool) (h : mktClosedB k o z m d i = true) :
    k = true ∧ (o = false ∨ z = false ∨ m = false ∨ d = false ∨ i = false) := by
  cases k <;> cases o <;> cases z <;> cases m <;> cases d <;> cases i <;> simp_all [mktClosedB]

/-- A wrong key never takes the closed branch (a substitute account goes to `checkBoundMkt`, which refuses it). -/
theorem mktClosed_needs_key (o z m d i : Bool) : mktClosedB false o z m d i = false := by simp [mktClosedB]

/-- v8d (LOW-1): runtime `mktClosedB` over the account passed as `mkt`, written as early returns in the order owner, size,
    magic, dex, marketId (lean-svm 24dcb46's strict replay rejects the inlined `&&` chain; same style as `legLong`). Market data
    is read only after owner and size passed (a deleted account has 0 bytes). Why it cannot fire on a live market: Core a653dcf
    writes a market's magic, marketId and dex only in CreateMarket (on a fresh account) and the magic again only in CloseAccount
    (RESOLVED and drained); nothing in Core reassigns or resizes a market; marketId comes from the dex's strictly increasing
    nextMarketId and a dex cannot be closed. InitRisk checked owner, size, magic and dex and copied the key and marketId. So while
    the bound market exists all six facts hold. -/
@[noinline] def boundMktClosed (mkt : AccountView) (cData : Ptr) : SolanaM Bool := do
  if !(← pubkeyEq (AccountView.keyPtr mkt) (cData + CfgOff.market)) then return false
  if !(← pubkeyEq (AccountView.ownerPtr mkt) (cData + CfgOff.percProg)) then return true
  if (← AccountView.dataLen mkt) != Market.size then return true
  let mData := AccountView.dataPtr mkt
  if (← loadU32 mData 0) != MAGIC_MARKET then return true
  if !(← pubkeyEq (mData + Market.dexOff) (cData + CfgOff.dex)) then return true
  return (← Market.get_marketId mData) != (← loadU64 cData CfgOff.marketId)

/-- A Core portfolio bound in the cfg at `off` (`CfgOff.lpPfl` = the LP, `CfgOff.rxLong` / `CfgOff.rxShort` = receivers). -/
def checkBoundBook (book : AccountView) (cData : Ptr) (off : UInt64) : SolanaM Unit := do
  requireKeyEq (AccountView.ownerPtr book) (cData + CfgOff.percProg) RErr.progMismatch
  SolanaM.require ((← AccountView.dataLen book) == PflOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr book) 0) == MAGIC_PORTFOLIO) PErr.invalidMagic
  SolanaM.require (!(← Core.Kernels.pubkeyIsZero (cData + off))) RErr.bindMismatch
  requireKeyEq (AccountView.keyPtr book) (cData + off) RErr.bindMismatch

/-- v8: the LP. -/
def checkLp (lp : AccountView) (cData : Ptr) : SolanaM Unit := checkBoundBook lp cData CfgOff.lpPfl

/-- v8: both receivers, `rxL` = RX_L and `rxS` = RX_S (op 12 must have created both: an RC position is only opened while
    every exit route exists). -/
def checkRx (rxL rxS : AccountView) (cData : Ptr) : SolanaM Unit := do
  checkBoundBook rxL cData CfgOff.rxLong
  checkBoundBook rxS cData CfgOff.rxShort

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

/-- v8: the divisor of `scaleU` as a scalar (`scaleU users n = (min users n / scaleDiv n, n / scaleDiv n)`; `x / 1 = x`), so the
    runtime builds the pair without a pair-valued branch (lean-svm 24dcb46 strict replay). Equality: `ExitV8.Link.scaleU_eq_scaleDiv`
    (kept out of this module: a theorem here changes the certified ELF bytes). -/
def scaleDiv (n : UInt64) : UInt64 := if n <= NSCALE then 1 else n / NSCALE + 1

/-- Runtime `baseImrN`; `l ≥ 100` is a cfg invariant. -/
def baseImr (engineImr l : UInt64) : UInt64 :=
  -- = `ceilDiv 1000000 l` (same u64 sum, `1000000 + l − 1 = l + 999999`); one constant add (v8: the two-step form, inlined into
  -- `postFillGate`, hit a lean-svm forwardOpt validator incompleteness, logs/optdiag2.log)
  let x := (l + 999999) / l
  if x < engineImr then engineImr else x

/-- Runtime `dynImrN` on the scaled pair (caller: `0 < n`, `kink < 1e4`, `base ≤ 1e4`). -/
@[noinline] def dynImr (users0 n0 base kink : UInt64) : SolanaM UInt64 := do
  let sd := scaleDiv n0
  let users := (if users0 < n0 then users0 else n0) / sd
  let n := n0 / sd
  let lhs ← checkedMul64 users BPS_DEN
  let rhs ← checkedMul64 kink n
  if lhs <= rhs then return base
  let den ← checkedMul64 n (BPS_DEN - kink)
  let extra ← mulDiv64Ceil (BPS_DEN - base) (lhs - rhs) den
  let v ← checkedAdd64 base extra
  return (if v < BPS_DEN then v else BPS_DEN)

/-- Runtime `utilFeeN` on the scaled pair (`users ≥ n` gives `maxFee` either way). -/
@[noinline] def utilFee (users0 n0 kink maxFee : UInt64) : SolanaM UInt64 := do
  if n0 == 0 || maxFee == 0 then return 0
  let sd := scaleDiv n0
  let users := (if users0 < n0 then users0 else n0) / sd
  let n := n0 / sd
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

/-- v8: the leg helpers return scalars, not pairs. lean-svm 24dcb46's strict lowering replay rejects an inlined helper that returns a
    pair from several exits ("replay inline returns disagree on resume location", logs/certify-v8.md); `legLong` / `legRawMag`
    / `legPosMag` are exactly the components of v7b's `legRaw` / `legPos`.
    `legLong`: the leg of `pflData` on market `mid` is long with a nonzero raw basis (flat / absent / zero raw = false). -/
def legLong (pflData mid : UInt64) : SolanaM Bool := do
  let slot ← Core.Kernels.findLegLoop pflData mid 0
  if slot >= MAX_LEGS then return false
  let lp := Core.Kernels.legPtrAt pflData slot
  let side ← Leg.get_side lp
  let rawB ← Leg.get_rawBasis lp
  if side == SIDE_FLAT || rawB == 0 then return false
  return side == SIDE_LONG

/-- Raw basis `Leg.rawBasis` of the leg of `pflData` on market `mid` (flat / absent = 0). Unlike the effective quantity, a leg's
    raw basis moves only with its holder's own fills / liquidation (r3 #1). -/
def legRawMag (pflData mid : UInt64) : SolanaM UInt64 := do
  let slot ← Core.Kernels.findLegLoop pflData mid 0
  if slot >= MAX_LEGS then return 0
  let lp := Core.Kernels.legPtrAt pflData slot
  let side ← Leg.get_side lp
  if side == SIDE_FLAT then return 0
  Leg.get_rawBasis lp

/-- Effective value of a raw quantity on a side at the live `(oi, raw)` (Core `effQtyCeil`, K:238). -/
def sideEff (mData : Ptr) (long : Bool) (q : UInt64) : SolanaM UInt64 := do
  let oi  ← loadU64 mData (if long then Market.oiLongOff else Market.oiShortOff)
  let raw ← loadU64 mData (if long then Market.rawBasisLongOff else Market.rawBasisShortOff)
  Core.Kernels.effQtyCeil q oi raw

/-- `|eff|` of the leg of `pflData` on market `mid` with Core's own `effQtyCeil` (K:238-244) against the live market side
    (flat / absent = 0); its side is `legLong`. -/
def legPosMag (pflData mData mid : UInt64) : SolanaM UInt64 := do
  let slot ← Core.Kernels.findLegLoop pflData mid 0
  if slot >= MAX_LEGS then return 0
  let lp := Core.Kernels.legPtrAt pflData slot
  let side ← Leg.get_side lp
  let rawB ← Leg.get_rawBasis lp
  if side == SIDE_FLAT || rawB == 0 then return 0
  sideEff mData (side == SIDE_LONG) rawB

/-- Live W (effective units): the LP leg `(lpLong, m)` (effective), the raw record aggregates converted with each side's live
    `(oi, raw)`, and (v8) the receivers' effective legs `rxLe` / `rxSe` on their sides (a receiver drains into the LP). -/
@[noinline] def wLive (mData : Ptr) (lpLong : Bool) (m rcLraw rcSraw rxLe rxSe : UInt64) : SolanaM UInt64 := do
  let rcL ← sideEff mData true rcLraw
  let rcS ← sideEff mData false rcSraw
  return wOf lpLong m (satAdd rcL rxLe) (satAdd rcS rxSe)

/-- Users' OI on a side = side effective OI minus the RC inventory on that side (G:602; v8: the LP's leg `(lpLong, m)` if on that
    side and the receivers' legs on that side, `rxLe` / `rxSe`). -/
@[noinline] def usersSide (mData : Ptr) (long lpLong : Bool) (m rxOn : UInt64) : SolanaM UInt64 := do
  -- v8: `rxOn` = the receivers' legs on side `long` (`rxLe` / `rxSe`), chosen by the caller: ≤ 5 arguments (lean-svm 24dcb46's
  -- strict replay has no rule for a packed-argument helper that cannot fail)
  let oi ← if long then Market.get_oiLong mData else Market.get_oiShort mData
  let lpOn := if lpLong == long then m else 0
  let b := satAdd lpOn rxOn
  return (if oi >= b then oi - b else 0)

/-- v8: the receivers' effective legs counted on side `long`, each by its actual side (RX_L is long or flat and RX_S short or
    flat: only Split / Drain move them and Core's side checks hold them, DESIGN §5 I1). The LP's leg is `legLong` / `legPosMag`. -/
@[noinline] def rxSideEff (mData rxLData rxSData mid : UInt64) (long : Bool) : SolanaM UInt64 := do
  let aL ← legLong rxLData mid
  let aM ← legPosMag rxLData mData mid
  let bL ← legLong rxSData mid
  let bM ← legPosMag rxSData mData mid
  return satAdd (if aL == long then aM else 0) (if bL == long then bM else 0)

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

/-- Record a bad-debt advance (`mkt.cumBadDebtPaid` changed) at `now` (stored as ≥ 1). Its own function (v8): inlined, its
    store-or-nothing return hit lean-svm 24dcb46's strict replay ("inline returns disagree on resume representation"). -/
@[noinline] def noteBadDebt (cData mData : Ptr) (now : UInt64) : SolanaM Unit := do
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
@[noinline] def lInForce (cData : Ptr) (target now : UInt64) : SolanaM UInt64 := do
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
@[noinline] def nEff (cData : Ptr) (n price now : UInt64) : SolanaM UInt64 := do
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
    exceeds the book's equity, else 0. -/
def settledDebt (eq loss posPnl : UInt64) : UInt64 :=
  let net := if loss > posPnl then loss - posPnl else 0
  if net > eq then net - eq else 0

/-- v7b (council lean-risk-r8 #2): a book's IM equity as Core will count it once it settles: Core books a portfolio's mark and
    funding loss into its capital only when that leg settles (`settleAndRefreshLeg` K:793-820: `loss = ⌈rawB·(entryK − kSide) /
    (POS_SCALE·K_SCALE)⌉`, and UpdateOracle moves `kSide` by the price move and funding together, SO:217-247). The RC reads the
    stored `capital + totalLockedMm` and subtracts the loss it would settle against the market's live `kSide`, so the per-book rule
    and N never read a stale book. A book that is fresh (`entryK == kSide`, e.g. the book a fill just settled) reads as stored. -/
@[noinline] def freshEquity (mData lpData : Ptr) (mid : UInt64) : SolanaM UInt64 := do
  let eq ← lpEquity lpData
  let slot ← Core.Kernels.findLegLoop lpData mid 0
  if slot >= MAX_LEGS then return eq
  let lp := Core.Kernels.legPtrAt lpData slot
  let side ← Leg.get_side lp
  let rawB ← Leg.get_rawBasis lp
  if side == SIDE_FLAT || rawB == 0 then return eq
  let kSide ← loadU64 mData (if side == SIDE_LONG then Market.kLongOff else Market.kShortOff)
  let entryK ← Leg.get_entryK lp
  if entryK <= kSide then return eq
  let loss ← Core.Kernels.mulDiv64CeilSat rawB (entryK - kSide) (POS_SCALE * K_SCALE)
  let pp ← Leg.get_posPnl lp
  return settledEq eq loss pp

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

/-- v8d (LOW-1): Core Op 7 `WithdrawCollateral` with NO trailing account `[dex(W), pfl(W), rcPda(S), destTok(W), mint, vaultPda(W),
    tokProg]`, data `[7, amount]`, signed by rcPda. Used only on a CLOSED bound market. Core's backstop (VaultOps.lean:79-90,
    Kernels.lean:370-403): with no market in the trail every active non-flat leg fails `stalePortfolioLeg`, so this lands only for a
    portfolio whose every leg is flat, and Core's own `capital + totalLockedMm ≥ totalIm` check still runs. -/
@[noinline] def cpiWithdrawFlat (percProg dex pfl rcPda destTok mint vaultPda tokProg : AccountView)
    (amount : UInt64) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 720
  let metas := buf + 40
  let infos := buf + 152
  let data  := buf + 544
  let sbuf  := buf + 560
  storeU8  data 0 IxOp.withdrawCollateral
  storeU64 data 1 amount
  writeMeta metas         dex      1 0
  writeMeta (metas + 16)  pfl      1 0
  writeMeta (metas + 32)  rcPda    0 1
  writeMeta (metas + 48)  destTok  1 0
  writeMeta (metas + 64)  mint     0 0
  writeMeta (metas + 80)  vaultPda 1 0
  writeMeta (metas + 96)  tokProg  0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  pfl
  writeAccountInfo (infos + 112) rcPda
  writeAccountInfo (infos + 168) destTok
  writeAccountInfo (infos + 224) mint
  writeAccountInfo (infos + 280) vaultPda
  writeAccountInfo (infos + 336) tokProg
  writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  let signersArr ← writeRcSeeds sbuf cfgKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 7 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Core Op 6 `DepositCollateral` `[dex(W), pfl(W), depositor(S), srcTok(W), mint, vaultPda(W), tokProg]`, data `[6, amount]`;
    the depositor signed the outer transaction (no PDA seeds). v8b: the Split top-up from the holder into a receiver. -/
@[noinline] def cpiDeposit (percProg dex pfl depositor srcTok mint dexVault tokProg : AccountView)
    (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 632
  let metas := buf + 40
  let infos := buf + 152
  let data  := buf + 544
  storeU8  data 0 IxOp.depositCollateral
  storeU64 data 1 amount
  writeMeta metas        dex       1 0
  writeMeta (metas + 16) pfl       1 0
  writeMeta (metas + 32) depositor 0 1
  writeMeta (metas + 48) srcTok    1 0
  writeMeta (metas + 64) mint      0 0
  writeMeta (metas + 80) dexVault  1 0
  writeMeta (metas + 96) tokProg   0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  pfl
  writeAccountInfo (infos + 112) depositor
  writeAccountInfo (infos + 168) srcTok
  writeAccountInfo (infos + 224) mint
  writeAccountInfo (infos + 280) dexVault
  writeAccountInfo (infos + 336) tokProg
  writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  let rc ← sysInvokeSignedC buf infos 7 0 0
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

/-! ### InitRisk authority (M4b, v8c)

Who may bind an RC to a market: spec docs/risk-spec-2.11.md "InitRisk authority" (the one statement). The record constants below are
the Launcher's MarketRecord layout (Companions/Launcher.lean `RecOff`, `MAGIC_LREC`, `TAG_SPLIT`); ci/check-rc-launcher-layout.sh
keeps them equal. -/
def MREC_SIZE    : UInt64 := 272
def MREC_MAGIC   : UInt32 := 0x524D4C50 -- "PLMR"
def MREC_BUMP    : UInt64 := 4          -- u8 splitBump
def MREC_MARKET  : UInt64 := 40         -- Pubkey
def MREC_CREATOR : UInt64 := 72         -- Pubkey
def TAG_SPLIT    : UInt32 := 0x6C70736C -- "lspl"

/-- The record conjuncts (the 8th account); `recAuthority` checks each as one revert. -/
def recAuthOk (lenOk magicOk marketOk creatorOk pdaOk : Bool) : Bool :=
  lenOk && magicOk && marketOk && creatorOk && pdaOk

/-- THE InitRisk decision, as a model: the handler's `recAuthority` reverts `RErr.notAuthority` exactly when
    `initAuthOk isRecip (recAuthOk ..)` is false (the payer is the market's rewardRecipient, or a record vouches for it). The link
    is the native execution cases (ci/check-rc-initauth-native.lean) and the e2e rows, not a refinement theorem. -/
def initAuthOk (isRecipient recOk : Bool) : Bool := isRecipient || recOk

/-- A recipient wallet always passes (mode B). -/
theorem initAuthOk_recipient (r : Bool) : initAuthOk true r = true := rfl

/-- A payer that is not the recipient passes only through the record. -/
theorem initAuthOk_stranger (r : Bool) (h : initAuthOk false r = true) : r = true := by
  simpa [initAuthOk] using h

/-- The record route needs every conjunct: size, magic, market, creator == payer, and the PDA binding to the recipient. -/
theorem recAuthOk_iff (a b c d e : Bool) :
    recAuthOk a b c d e = true ↔ a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true := by
  simp [recAuthOk, Bool.and_assoc]

/-- Not the recipient and any broken conjunct (here: the record does not name the payer, does not name the market, or its PDA is not
    the recipient) is refused. -/
theorem initAuthOk_refuses (a b c d e : Bool) (h : c = false ∨ d = false ∨ e = false) :
    initAuthOk false (recAuthOk a b c d e) = false := by
  rcases h with h | h | h <;> simp [initAuthOk, recAuthOk, h]

/-- The record route of InitRisk, taken only when the payer is not the market's rewardRecipient (`initAuthOk` with `isRecipient =
    false`): an 8th account `mrec` must follow `rcPda` and every conjunct of `recAuthOk` must hold, else `RErr.notAuthority`:
    size 272, magic "PLMR", `market` == mkt, `creator` == payer, and the PDA ["lspl", mrec, splitBump] under the owner of `mrec`
    == the market's rewardRecipient. Each conjunct is a revert (no Bool-valued helper: lean-svm 24dcb46 strict replay rejects an
    inlined Bool-returning record helper here). Its own function (an inlined effectful `if` hit the same replay). -/
@[noinline] def recAuthority (n : UInt64) (isRecip : Bool) (rcPda mkt payer : AccountView) : SolanaM Unit := do
  if !isRecip then
    SolanaM.require (n >= 8) RErr.notAuthority
    let mrec ← AccountView.nextCursor rcPda
    requireNonDup mrec
    let rData := AccountView.dataPtr mrec
    SolanaM.require ((← AccountView.dataLen mrec) == MREC_SIZE) RErr.notAuthority
    SolanaM.require ((← loadU32 rData 0) == MREC_MAGIC) RErr.notAuthority
    requireKeyEq (rData + MREC_MARKET) (AccountView.keyPtr mkt) RErr.notAuthority
    requireKeyEq (rData + MREC_CREATOR) (AccountView.keyPtr payer) RErr.notAuthority
    verifyPda3 TAG_SPLIT (AccountView.keyPtr mrec) (← loadU8 rData MREC_BUMP) (AccountView.ownerPtr mrec)
      (AccountView.dataPtr mkt + Market.rewardRecipientOff) RErr.notAuthority

/-! ### Handlers -/

/-- Op 0 `InitRisk`. Ix data (≥ 168 B):
    `[0, bump, venueMode, attMaxTier, pad4, lambda@8, kink@16, utilMax@24, spread@32, lLaunch@40,
      thr0@48, thr1@56, thr2@64, lev1@72, lev2@80, lev3@88, epochSlots@96, minAgeSlots@104,
      reportTtl@112, nFloorAtoms@120, riskAuth@128(32), lpAuth@160(32), riskKey@192(32), padBps@224 (v7)]` = 232 B.
    v7: `lpPfl` becomes LP_L (the long book); LP_S is created by op 12 InitBook.
    v8c (M4b): accounts gain an optional 8th `mrec`; the payer must control the market's rewardRecipient (`initAuthOk`, 1039). -/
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
  SolanaM.require ((← AccountView.dataLen rcfg) == CfgOff.sizeA) Err.invalidAccountData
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
  -- v8c (M4b): WHO may bind an RC to this market. The payer (a signer, above) must control the market's immutable
  -- rewardRecipient: be it (wallet-fee market), or vouch through the optional 8th account (`recAuthority`). A stranger gets 1039.
  let isRecip ← pubkeyEq (mData + Market.rewardRecipientOff) (AccountView.keyPtr payer)
  recAuthority n isRecip rcPda mkt payer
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
  let pad0 ← loadU64 ix.ptr 224
  let pad := if pad0 == 0 then PAD_DEFAULT else pad0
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
  zeroWords cData 0 (CfgOff.sizeA >>> 3)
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

/-- A: a record's (size, version) pair: v2 (80 B, version 2) or v3 (88 B, version 3, `RecOff.epoch`). -/
def recShapeOk (len : UInt64) (ver : UInt8) : Bool :=
  (len == RecOff.size && ver == REC_VERSION) || (len == RecOff.sizeA && ver == REC_VERSION_A)

/-- Validate an existing record of `(rcfg, takerPfl)`. -/
def checkRec (rec : AccountView) (cfgKey pflKey progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr rec) progId) RErr.recMismatch
  let rData := AccountView.dataPtr rec
  SolanaM.require (recShapeOk (← AccountView.dataLen rec) (← loadU8 rData RecOff.version)) RErr.recMismatch
  SolanaM.require ((← loadU32 rData RecOff.magic) == MAGIC_REC) RErr.recMismatch
  requireKeyEq (rData + RecOff.rcfg) cfgKey RErr.recMismatch
  requireKeyEq (rData + RecOff.pfl) pflKey RErr.recMismatch

/-- A: the epoch of a validated record (v3 @80; a v2 record: 0 = the legacy cohort of GrowCfg). -/
@[noinline] def recEpoch (rec : AccountView) : SolanaM UInt64 := do
  if (← AccountView.dataLen rec) == RecOff.sizeA then loadU64 (AccountView.dataPtr rec) RecOff.epoch else return 0

/-- Write the record header (after the account became ours). -/
def initRecData (rData : Ptr) (cfgKey pflKey : Ptr) (bump : UInt64) : SolanaM Unit := do
  zeroWords rData 0 (RecOff.sizeA >>> 3)
  storeU32 rData RecOff.magic MAGIC_REC
  storeU8  rData RecOff.bump bump.toUInt8
  storeU8  rData RecOff.version REC_VERSION_A
  pubkeyCopy (rData + RecOff.rcfg) cfgKey
  pubkeyCopy (rData + RecOff.pfl) pflKey

/-- One system CPI on the record PDA, signed with `["plrt", rcfg, takerPfl, bump]`:
    `kind` 0 = CreateAccount(payer → rec, rent, 88, owner = this program), 8 = Allocate(88), 1 = Assign(this program) (A: record v3). -/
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
    storeU64 data 4 REC_RENT_A
    storeU64 data 12 RecOff.sizeA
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
      storeU64 data 4 RecOff.sizeA
    else
      storeU32 data 0 1
      pubkeyCopy (data + 4) progId
    writeMeta metas rec 1 1
    writeAccountInfo infos rec
    writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data (if kind == 8 then 12 else 36)
    let rc ← sysInvokeSignedC buf infos 1 signersArr 1
    SolanaM.require (rc == 0) rc

/-- Replace a record `(rL, rM)` by `(nL, nM)` in the cfg aggregates (saturating: never reverts). Its own function (v8, lean-svm
    24dcb46 strict replay). -/
@[noinline] def updateAgg (cData : Ptr) (rL : Bool) (rM : UInt64) (nL : Bool) (nM : UInt64) : SolanaM Unit := do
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
  -- Core `computeMarginReq` / `computeMarginWithAdlFloor` (K:273-286) on `w`, written without their `w == 0` early returns
  -- (v8: inlined, those hit lean-svm 24dcb46's strict replay). Same value: `mulDiv64Ceil` of a 0 operand is 0 (no error, the
  -- denominators are constants), so for `w ≠ 0` every term is Core's, and `w = 0` returns 0 as before.
  let mark ← Market.get_markPrice mData
  let im ← Market.get_imBps mData
  let minMm ← Market.get_minMm mData
  let feeBps ← Market.get_tradeFeeBps mData
  let oi  ← loadU64 mData (if long then Market.oiLongOff else Market.oiShortOff)
  let raw ← loadU64 mData (if long then Market.rawBasisLongOff else Market.rawBasisShortOff)
  let notional ← mulDiv64Ceil w mark POS_SCALE
  let fee ← mulDiv64Ceil notional feeBps BPS_DEN
  let padR ← mulDiv64Ceil notional pad BPS_DEN
  let r0 ← mulDiv64Ceil notional im BPS_DEN
  let r ← checkedAdd64 r0 (Core.Kernels.adlDustMargin w oi raw)
  let imW := if r < minMm then minMm else r
  return (if w == 0 then 0 else satAdd (satAdd imW fee) padR)

/-- v8b stress kernel (pure, ≤ 5 arguments; `CapitalV8.stressImFee_ok`): Core's buyer requirement on `w` effective units at the
    stressed mark `pS` = Core `computeMarginWithAdlFloor` (K:282) with the WORST-CASE ADL dust margin `⌊(w − 1)/2e6⌋ + 1`
    (K:269 with `oi < raw`, so it does not depend on the side's live `(oi, raw)`) and the minMm floor, plus the buyer fee
    `computeMarginReq w pS fee` (K:1102); 0 for `w = 0`. -/
@[noinline] def stressImFee (w pS im minMm feeBps : UInt64) : SolanaM UInt64 := do
  let notional ← mulDiv64Ceil w pS POS_SCALE
  let r0 ← mulDiv64Ceil notional im BPS_DEN
  let r := satAdd r0 ((w - 1) / 2000000 + 1)
  let imW := if r < minMm then minMm else r
  let fee ← mulDiv64Ceil notional feeBps BPS_DEN
  return (if w == 0 then 0 else satAdd imW fee)

/-- v8b stress requirement of the LP lock (owner decision PROD-016) at the mark `mark` (v8e: the live mark, or the anchor mark p0):
    with `up = ⌈mark·σ/1e4⌉` and `pS = mark + up`,
    `stressImFee w pS` + `⌈l·up/1e6⌉` on the loss leg `l` (= L*, see `lpCovers`); saturating (a wrapped term can only refuse a
    gated action). Nat model: `CapitalV8.stressReqN`. What a lock that holds buys is stated only in
    docs/risk-spec-2.11.md ("The risk window"); `CapitalV8.window_path` is the theorem. Nothing here restates it. -/
@[noinline] def stressReqAt (mData : Ptr) (mark w l sigma : UInt64) : SolanaM UInt64 := do
  let up ← mulDiv64Ceil mark sigma BPS_DEN
  let imf ← stressImFee w (← checkedAdd64 mark up) (← Market.get_imBps mData) (← Market.get_minMm mData) (← Market.get_tradeFeeBps mData)
  let loss ← mulDiv64Ceil l up POS_SCALE
  return (if w == 0 then 0 else satAdd imf loss)

/-- v8b `stressReqAt` at the live mark. -/
@[noinline] def stressReq (mData : Ptr) (w l sigma : UInt64) : SolanaM UInt64 := do
  stressReqAt mData (← Market.get_markPrice mData) w l sigma

/-- v8e: the LP's settled equity `eq` with its current effective leg `(lpLong, m)` re-marked from the live mark `pm` to `p0`
    (price only: funding Core already charged, the leg's entry and any pending gain stay as `freshEquity` counts them). A re-mark that is
    a loss for the leg costs `⌈m·|p0 − pm|/1e6⌉` (equity floored at 0); one that is a gain adds `⌊(m − 1)·|p0 − pm|/1e6⌋` (`m` is Core's
    `effQtyCeil`, so `m − 1` is below the leg's exact effective size). `m = 0` or `p0 = pm`: `eq`. Nat model and why this is the
    equity at p0: `CapitalV8.Anchor` (`rewind_px`, `window_rewind`). -/
@[noinline] def eqAt (eq m pm p0 : UInt64) (lpLong : Bool) : SolanaM UInt64 := do
  if m == 0 then return eq
  if p0 == pm then return eq
  let d := if p0 > pm then p0 - pm else pm - p0
  -- a long leg gains when the mark rises to p0, a short one when it falls to p0
  if (p0 > pm) == lpLong then
    let g ← mulDiv64 (m - 1) d POS_SCALE
    return satAdd eq g
  else
    let l ← mulDiv64Ceil m d POS_SCALE
    return (if l >= eq then 0 else eq - l)

/-! ### v8e: the LP-withdrawal anchor mark p0
  The cfg word @496 holds σ in bits 0-15 (`padBps` ≤ PAD_MAX < 2^16), the anchor mark p0 in bits 16-55 (Core's MAX_PRICE = 1e12 <
  2^40, so every mark Core admits is stored exactly) and the tag `P0_TAG` in bits 56-63 when a p0 is stored. Any other top byte means
  no p0: a v8c word (bits 16-63 zero) and a v8d (PROD-030) word (bits 16-63 = its old budget code, < 2^48, top byte ≠ P0_TAG unless
  the code lies in [0xE8·2^40, 0xE9·2^40)) both read as "no p0". p0 is the mark of the landed lock check that found records open and no
  p0 stored: the fill that takes the records from flat to open (or, on a cfg upgraded in place with records open, the first landed
  lock check: an open / uncovered fill, a σ raise or an LpWithdraw from the LP). On v8e fills never moved a stored p0; on v8f an
  opening below it lowers it (it is the range's `lo`, `loNext`). Records at zero clear it (`updateAgg`). While records are open on a market that is not RESOLVED / TOMBSTONED, an LpWithdraw from the LP must leave the lock
  holding at p0 as well as live (`lpHeadP … p0`; v8f: at both ends of the range, `rangeOk`). What this buys: docs/risk-spec-2.11.md "The anchor"; the theorems:
  `CapitalV8.Anchor`. -/
def P0_TAG : UInt64 := 0xE8
/-- 40 bits: Core's MAX_PRICE = 1e12 < 2^40. -/
def P0_MASK : UInt64 := 0xFFFFFFFFFF
/-- The stored anchor mark of the word @496 (0 = none): bits 16-55 when bits 56-63 are `P0_TAG`. Written with divisions by powers
    of two (no bit tricks) so the lemmas below are kernel-checked by `omega`. -/
def anchorP0 (w : UInt64) : UInt64 := if w / 0x100000000000000 == P0_TAG then (w / 0x10000) % 0x10000000000 else 0
/-- The word @496 with the tag, anchor mark `p0` (bits 16-55) and the σ bits 0-15 of `w`. -/
def packP0 (p0 w : UInt64) : UInt64 := P0_TAG * 0x100000000000000 + (p0 % 0x10000000000) * 0x10000 + (w &&& PAD_MASK)
/-- The word @496 with σ `pad` (< 2^16) and bits 16-63 of `w` (SetDials). -/
def setPad (w pad : UInt64) : UInt64 := w / 0x10000 * 0x10000 + pad
/-- The word after a landed lock check at mark `mark` that does not need p0 (a fill, a σ raise, or an LpWithdraw finding none):
    `opn` = `rcLong ||| rcShort` after it. Records flat: σ only (no p0). A p0 stored: unchanged (fills never move it). None: `mark`. -/
def anchorNext (opn w mark : UInt64) : UInt64 :=
  if opn == 0 then w &&& PAD_MASK else if anchorP0 w != 0 then w else packP0 mark w

theorem pad_toNat (x : UInt64) : (x &&& PAD_MASK).toNat = x.toNat % 65536 := by
  unfold PAD_MASK; rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 16

theorem packP0_toNat (p0 w : UInt64) : (packP0 p0 w).toNat = 232 * 2^56 + (p0.toNat % 2^40) * 65536 + w.toNat % 65536 := by
  unfold packP0
  have h := pad_toNat w
  have hp := p0.toNat_lt
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, h]
  simp only [P0_TAG, UInt64.reduceToNat]
  omega

/-- σ survives every anchor store. -/
theorem packP0_pad (p0 w : UInt64) : packP0 p0 w &&& PAD_MASK = w &&& PAD_MASK := by
  apply UInt64.toNat_inj.mp
  rw [pad_toNat, pad_toNat, packP0_toNat]; omega

/-- A stored mark reads back exactly (every mark ≤ 2^40 − 1; `maxPrice_fits`). -/
theorem anchorP0_pack (p0 w : UInt64) (h : p0 ≤ P0_MASK) : anchorP0 (packP0 p0 w) = p0 := by
  have hn : p0.toNat ≤ 2^40 - 1 := by have := UInt64.le_iff_toNat_le.mp h; simpa [P0_MASK] using this
  have ht := packP0_toNat p0 w
  unfold anchorP0
  have e1 : packP0 p0 w / 0x100000000000000 = P0_TAG := by
    apply UInt64.toNat_inj.mp; rw [UInt64.toNat_div, ht]; simp only [P0_TAG, UInt64.reduceToNat]; omega
  rw [e1]; simp only [beq_self_eq_true, ↓reduceIte]
  apply UInt64.toNat_inj.mp; rw [UInt64.toNat_mod, UInt64.toNat_div, ht]; simp only [UInt64.reduceToNat]; omega

/-- Core's MAX_PRICE fits: no mark is truncated. -/
theorem maxPrice_fits : Percolator.MAX_PRICE ≤ P0_MASK := by decide

/-- A word without the tag stores no p0: every v8c word (σ only, < 2^16) and every v8d word whose old budget code is below 2^40
    (word < 2^56). -/
theorem anchorP0_untagged (w : UInt64) (h : w.toNat / 2^56 ≠ 232) : anchorP0 w = 0 := by
  unfold anchorP0
  have : (w / 0x100000000000000 == P0_TAG) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro e
    have := congrArg UInt64.toNat e; rw [UInt64.toNat_div] at this; simp only [P0_TAG, UInt64.reduceToNat] at this; omega
  simp [this]

/-- A σ change (SetDials) keeps p0. -/
theorem anchorP0_setPad (w pad : UInt64) (h : pad.toNat < 65536) : anchorP0 (setPad w pad) = anchorP0 w := by
  have hw := w.toNat_lt
  have ht : (setPad w pad).toNat = w.toNat / 65536 * 65536 + pad.toNat := by
    unfold setPad; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.reduceToNat]; omega
  have e1 : setPad w pad / 0x100000000000000 = w / 0x100000000000000 := by
    apply UInt64.toNat_inj.mp; rw [UInt64.toNat_div, UInt64.toNat_div, ht]; simp only [UInt64.reduceToNat]; omega
  have e2 : setPad w pad / 0x10000 % 0x10000000000 = w / 0x10000 % 0x10000000000 := by
    apply UInt64.toNat_inj.mp; rw [UInt64.toNat_mod, UInt64.toNat_div, UInt64.toNat_mod, UInt64.toNat_div, ht]; simp only [UInt64.reduceToNat]; omega
  unfold anchorP0; rw [e1, e2]

/-- `anchorNext` never moves a stored p0: with records open and a p0 stored, the word is unchanged (v8f fills use `loNext`). -/
theorem anchorNext_keeps (opn w mark : UInt64) (ho : opn ≠ 0) (hp : anchorP0 w ≠ 0) : anchorNext opn w mark = w := by
  simp [anchorNext, ho, hp]

/-- With records open and none stored, the check stores its own mark. -/
theorem anchorNext_sets (opn w mark : UInt64) (ho : opn ≠ 0) (hp : anchorP0 w = 0) (hm : mark ≤ P0_MASK) :
    anchorP0 (anchorNext opn w mark) = mark := by
  simp only [anchorNext, ho, hp, beq_iff_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  exact anchorP0_pack mark w hm

/-- Records at zero clear p0. -/
theorem anchorNext_flat (w mark : UInt64) : anchorP0 (anchorNext 0 w mark) = 0 := by
  simp only [anchorNext, beq_self_eq_true, ↓reduceIte]
  apply anchorP0_untagged; rw [pad_toNat]; omega

/-! ### v8f: the anchor RANGE `[lo, hi]`
  `lo` is the v8e anchor mark (word @496 bits 16-55, tag `P0_TAG`); `hi` is the same 40-bit field of the word @264 (bits 0-15 the spread
  `spreadBps`, which `dialsOk` keeps below 1e4 < 2^16; every reader masks it with `PAD_MASK`). An untagged @264 word (every v8c / v8e cfg)
  reads as `hi = lo`, so a v8e cfg upgraded in place has the range `[p0, p0]`, the v8e lock. Both marks are stored exactly (40 bits ≥ Core's
  MAX_PRICE), so the stored range is the true range (outward rounding with zero error). A landed gated fill with an opening part (`extOk`)
  extends the range to its mark; uncovered hand-offs, exits, Drains and SyncRec never move it. Records at zero clear it. What the range lock buys: docs/risk-spec-2.11.md "The anchor"; theorems:
  `CapitalV8.Range`. -/

/-- The high end of the range (0 = no range): the tagged bits 16-55 of the word @264 when a low end is stored, else `lo`. -/
def rangeHi (wlo whi : UInt64) : UInt64 :=
  if anchorP0 wlo == 0 then 0 else if anchorP0 whi == 0 then anchorP0 wlo else anchorP0 whi

/-- A fill extends the range iff it has an opening part (1 = extends, 0 = not; a word, not a `Bool`). There is no dust floor: a fill
    below a floor would leave its record outside the range, and its exit outside the band would lower the lock (a sub-floor HIGH-2; and
    sub-floor fills add up in one record). docs/risk-spec-2.11.md "The anchor" discloses the 1-atom pin this allows. -/
def extOk (opening : UInt64) : UInt64 := if opening == 0 then 0 else 1

/-- The word @496 after a landed gated fill at `mark` (`opn` = records after it, `ext` = `extOk`): records flat: σ only; no range: an
    opening stores `mark`; a range: an opening below `lo` lowers it. -/
def loNext (opn wlo mark ext : UInt64) : UInt64 :=
  if opn == 0 then wlo &&& PAD_MASK
  else if ext == 0 then wlo
  else if anchorP0 wlo == 0 then packP0 mark wlo
  else if mark < anchorP0 wlo then packP0 mark wlo else wlo

/-- The word @264 after the same fill: records flat or a fresh range: the spread only (`hi = lo`); a range: an opening stores
    `max(mark, hi)` TAGGED, so a later lowering of `lo` cannot pull an untagged `hi` down with it (`range_extends`). -/
def hiNext (opn wlo whi mark ext : UInt64) : UInt64 :=
  if opn == 0 then whi &&& PAD_MASK
  else if ext == 0 then whi
  else if anchorP0 wlo == 0 then whi &&& PAD_MASK
  else packP0 (if mark > rangeHi wlo whi then mark else rangeHi wlo whi) whi

/-- Every stored mark is at most 2^40 − 1. -/
theorem anchorP0_le (w : UInt64) : anchorP0 w ≤ P0_MASK := by
  unfold anchorP0; split
  · apply UInt64.le_iff_toNat_le.mpr; rw [UInt64.toNat_mod, UInt64.toNat_div]; simp only [P0_MASK, UInt64.reduceToNat]; omega
  · exact UInt64.le_iff_toNat_le.mpr (by simp [P0_MASK])

/-- An untagged @264 word (every v8c / v8e cfg, a fresh range) reads `hi = lo`. -/
theorem rangeHi_untagged (wlo whi : UInt64) (h : anchorP0 whi = 0) : rangeHi wlo whi = anchorP0 wlo := by
  unfold rangeHi; by_cases h0 : anchorP0 wlo = 0 <;> simp [h0, h]

theorem rangeHi_tagged (wlo whi : UInt64) (h0 : anchorP0 wlo ≠ 0) (h1 : anchorP0 whi ≠ 0) : rangeHi wlo whi = anchorP0 whi := by
  unfold rangeHi; simp [h0, h1]

theorem pad_pad (w : UInt64) : (w &&& PAD_MASK) &&& PAD_MASK = w &&& PAD_MASK := by
  apply UInt64.toNat_inj.mp; rw [pad_toNat, pad_toNat]; omega

/-- A masked word stores no mark: every store of `w &&& PAD_MASK` (records flat, a fresh range, LpWithdraw / SetDials storing a fresh
    `lo`) leaves the @264 word untagged, so whatever InitRisk wrote above bit 15 of the spread word is dropped before any `hi` is read
    (`rangeHi` reads @264 only while `lo` is stored, and the first `lo` store masks @264). -/
theorem pad_untagged (w : UInt64) : anchorP0 (w &&& PAD_MASK) = 0 := by
  apply anchorP0_untagged; rw [pad_toNat]; omega

/-- A spread below 2^16 reads back unchanged through the mask (every reader masks @264). -/
theorem spread_mask_id (sp : UInt64) (h : sp.toNat < 65536) : sp &&& PAD_MASK = sp := by
  apply UInt64.toNat_inj.mp; rw [pad_toNat]; omega

/-- σ (bits 0-15 of @496) survives every range update. -/
theorem loNext_pad (opn wlo mark ext : UInt64) : loNext opn wlo mark ext &&& PAD_MASK = wlo &&& PAD_MASK := by
  unfold loNext
  repeat' split
  all_goals first | rfl | exact pad_pad _ | exact packP0_pad _ _

/-- The spread (bits 0-15 of @264) survives every range update. -/
theorem hiNext_pad (opn wlo whi mark ext : UInt64) : hiNext opn wlo whi mark ext &&& PAD_MASK = whi &&& PAD_MASK := by
  unfold hiNext
  repeat' split
  all_goals first | rfl | exact pad_pad _ | exact packP0_pad _ _

/-- Records at zero clear the range. -/
theorem range_flat (wlo whi mark ext : UInt64) : anchorP0 (loNext 0 wlo mark ext) = 0 ∧ rangeHi (loNext 0 wlo mark ext) (hiNext 0 wlo whi mark ext) = 0 := by
  have h : anchorP0 (loNext 0 wlo mark ext) = 0 := by
    simp only [loNext, beq_self_eq_true, ↓reduceIte]; apply anchorP0_untagged; rw [pad_toNat]; omega
  exact ⟨h, by unfold rangeHi; simp [h]⟩

/-- A fill with no opening part does not move the range. -/
theorem range_noext (opn wlo whi mark : UInt64) (ho : opn ≠ 0) : loNext opn wlo mark 0 = wlo ∧ hiNext opn wlo whi mark 0 = whi := by
  simp [loNext, hiNext, ho]

/-- The first opening stores `[mark, mark]` (the @264 word keeps only the spread). -/
theorem range_fresh (opn wlo whi mark ext : UInt64) (ho : opn ≠ 0) (he : ext ≠ 0) (h0 : anchorP0 wlo = 0) (hm : mark ≤ P0_MASK) :
    anchorP0 (loNext opn wlo mark ext) = mark ∧ rangeHi (loNext opn wlo mark ext) (hiNext opn wlo whi mark ext) = mark := by
  have hl : anchorP0 (loNext opn wlo mark ext) = mark := by
    simp only [loNext, ho, he, h0, beq_iff_eq, ↓reduceIte]; exact anchorP0_pack mark wlo hm
  refine ⟨hl, ?_⟩
  have hh : anchorP0 (hiNext opn wlo whi mark ext) = 0 := by
    simp only [hiNext, ho, he, h0, beq_iff_eq, ↓reduceIte]; apply anchorP0_untagged; rw [pad_toNat]; omega
  rw [rangeHi_untagged _ _ hh, hl]

/-- **An opening extends the range to its mark, exactly** (`lo' = min(mark, lo)`, `hi' = max(mark, hi)`), so every mark at which an
    open record was opened stays inside `[lo, hi]` until records are flat; and `hi'` is stored tagged, so a later lowering of `lo` does
    not pull it down (the v8f-b ELF b68089a7 stored `hi` only when the mark was above it, and an untagged `hi` read as the NEW `lo`). -/
theorem range_extends (opn wlo whi mark ext : UInt64) (ho : opn ≠ 0) (he : ext ≠ 0) (h0 : anchorP0 wlo ≠ 0) (hm0 : mark ≠ 0)
    (hm : mark ≤ P0_MASK) :
    anchorP0 (loNext opn wlo mark ext) = (if mark < anchorP0 wlo then mark else anchorP0 wlo) ∧
    rangeHi (loNext opn wlo mark ext) (hiNext opn wlo whi mark ext) =
      (if mark > rangeHi wlo whi then mark else rangeHi wlo whi) := by
  have hl : anchorP0 (loNext opn wlo mark ext) = (if mark < anchorP0 wlo then mark else anchorP0 wlo) := by
    simp only [loNext, ho, he, h0, beq_iff_eq, ↓reduceIte]
    by_cases hc : mark < anchorP0 wlo
    · simp only [hc, ↓reduceIte]; exact anchorP0_pack mark wlo hm
    · simp [hc]
  refine ⟨hl, ?_⟩
  have hrh : rangeHi wlo whi ≤ P0_MASK := by
    unfold rangeHi; split
    · exact UInt64.le_iff_toNat_le.mpr (by simp [P0_MASK])
    · split <;> exact anchorP0_le _
  have hv : (if mark > rangeHi wlo whi then mark else rangeHi wlo whi) ≤ P0_MASK := by split <;> assumption
  have hh : anchorP0 (hiNext opn wlo whi mark ext) = (if mark > rangeHi wlo whi then mark else rangeHi wlo whi) := by
    simp only [hiNext, ho, he, h0, beq_iff_eq, ↓reduceIte]; exact anchorP0_pack _ whi hv
  have hl0 : anchorP0 (loNext opn wlo mark ext) ≠ 0 := by rw [hl]; split <;> assumption
  have hh0 : (if mark > rangeHi wlo whi then mark else rangeHi wlo whi) ≠ 0 := by
    split
    · exact hm0
    · rename_i hc; intro hz; apply hm0
      have : mark ≤ rangeHi wlo whi := by
        rcases UInt64.lt_or_le (rangeHi wlo whi) mark with h | h
        · exact absurd h hc
        · exact h
      rw [hz] at this; exact UInt64.le_antisymm this (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))
  rw [rangeHi_tagged _ _ hl0 (by rw [hh]; exact hh0), hh]

/-! ### A: cohort ranges (DECISION-rc-anchor-1219 option A)
  v8f kept ONE range `[lo, hi]` of every opening mark since records were last flat, so a mark stayed after the records that set it
  had closed (PREREVIEW-v8f HIGH-1: drift and the free 1-atom pin). A keeps up to `CO_K` cohorts, each with its own record sums and
  range; a record carries the epoch of its cohort (record v3 @80), its updates move the sums of THAT cohort only, and a cohort whose
  sums reach zero drops out with its marks. The lock is checked at both ends of every live cohort (`coOk`), with each cohort's exit
  charge on its own band (`coCharge`). Theorems: `CapitalV8.Cohort`; encoding: `coFindN`, `coWideN` below. -/

/-- Byte offset of field `f` of cohort slot `i`. -/
def coOff (i f : UInt64) : UInt64 := CfgOff.coTab + i * CO_STRIDE + f

/-- A cohort `[lo, hi]` is WIDER than the join width `σ` (a fresh open may not join it): `hi·1e4 > lo·(1e4 + σ)`. Marks are
    ≤ Core MAX_PRICE < 2^40 and σ ≤ PAD_MAX, so neither side wraps. -/
def coWide (lo hi pad : UInt64) : Bool := hi * 10000 > lo * (10000 + pad)

/-- Slot `i`'s base pointer (loads and stores then use constant field offsets: lean-svm's optimizer validator does not follow
    variable-index address arithmetic `coTab + i·40 + f`). -/
@[noinline] def coSlot (cData : Ptr) (i : UInt64) : SolanaM Ptr := return cData + CfgOff.coTab + i * CO_STRIDE

/-- Slot `i`'s first epoch. -/
@[noinline] def coFe (cData : Ptr) (i : UInt64) : SolanaM UInt64 := do
  loadU64 (← coSlot cData i) CoOff.fe

/-- Slot `i`'s record sums OR-ed (0 = the slot is dead). -/
@[noinline] def coSums (cData : Ptr) (i : UInt64) : SolanaM UInt64 := do
  let b ← coSlot cData i
  return (← loadU64 b CoOff.aL) ||| (← loadU64 b CoOff.aS)

/-- One step of the cohort scan: the live slot `i` replaces `best` (a slot, or `CO_K` = none) if its first epoch is at most `e`
    and above `best`'s. -/
@[noinline] def coFindStep (cData : Ptr) (e best i : UInt64) : SolanaM UInt64 := do
  if (← coSums cData i) == 0 then return best
  let fe ← coFe cData i
  if fe > e then return best
  if best == CO_K then return i
  let fb ← coFe cData best
  if fe > fb then return i
  return best

/-- The live slot of epoch `e`: the live slot with the largest first epoch `≤ e` (`CO_K` = none). With `e = 2^64 − 1`: the
    newest live cohort. Model: `coFindN`. -/
@[noinline] def coFind (cData : Ptr) (e : UInt64) : SolanaM UInt64 := do
  let b0 ← coFindStep cData e CO_K 0
  let b1 ← coFindStep cData e b0 1
  let b2 ← coFindStep cData e b1 2
  coFindStep cData e b2 3

/-- One step of the free-slot scan (a slot with zero sums; the first one wins). -/
@[noinline] def coFreeStep (cData : Ptr) (best i : UInt64) : SolanaM UInt64 := do
  if best != CO_K then return best
  if (← coSums cData i) == 0 then return i
  return best

/-- A free slot (`CO_K` = all live). -/
@[noinline] def coFree (cData : Ptr) : SolanaM UInt64 := do
  let b0 ← coFreeStep cData CO_K 0
  let b1 ← coFreeStep cData b0 1
  let b2 ← coFreeStep cData b1 2
  coFreeStep cData b2 3

/-- Remove `rM` (raw) from side `rL` of slot `i` and add `nM` on the same side (saturating; `i = CO_K`: nothing). The callers keep
    the sums exact (each record is counted once, in the slot of its epoch), so the saturation never binds. -/
@[noinline] def coSubAdd (cData : Ptr) (i : UInt64) (rL : Bool) (rM nM : UInt64) : SolanaM Unit := do
  if i == CO_K then return ()
  let b ← coSlot cData i
  if rL then
    let v ← loadU64 b CoOff.aL
    storeU64 b CoOff.aL (satAdd (if v >= rM then v - rM else 0) nM)
  else
    let v ← loadU64 b CoOff.aS
    storeU64 b CoOff.aS (satAdd (if v >= rM then v - rM else 0) nM)

/-- Add `nM` on side `nL` of slot `i` and widen its range to `mark`. -/
@[noinline] def coJoin (cData : Ptr) (i : UInt64) (nL : Bool) (nM mark : UInt64) : SolanaM Unit := do
  coSubAdd cData i nL 0 nM
  let lo ← loadU64 (← coSlot cData i) CoOff.lo
  let hi ← loadU64 (← coSlot cData i) CoOff.hi
  storeU64 (← coSlot cData i) CoOff.lo (if lo == 0 || mark < lo then mark else lo)
  storeU64 (← coSlot cData i) CoOff.hi (if mark > hi then mark else hi)

/-- Merge live slot `b` into live slot `a` (sums added, range = the hull, `a` keeps its first epoch) and free `b`. -/
@[noinline] def coMerge (cData : Ptr) (a b : UInt64) : SolanaM Unit := do
  storeU64 (← coSlot cData a) CoOff.aL (satAdd (← loadU64 (← coSlot cData a) CoOff.aL) (← loadU64 (← coSlot cData b) CoOff.aL))
  storeU64 (← coSlot cData a) CoOff.aS (satAdd (← loadU64 (← coSlot cData a) CoOff.aS) (← loadU64 (← coSlot cData b) CoOff.aS))
  let loA ← loadU64 (← coSlot cData a) CoOff.lo
  let loB ← loadU64 (← coSlot cData b) CoOff.lo
  let hiA ← loadU64 (← coSlot cData a) CoOff.hi
  let hiB ← loadU64 (← coSlot cData b) CoOff.hi
  storeU64 (← coSlot cData a) CoOff.lo (if loB < loA then loB else loA)
  storeU64 (← coSlot cData a) CoOff.hi (if hiB > hiA then hiB else hiA)
  storeU64 (← coSlot cData b) CoOff.aL 0
  storeU64 (← coSlot cData b) CoOff.aS 0

/-- One step of the successor scan: the live slot `i` replaces `best` if its first epoch is above `fa` and below `best`'s. -/
@[noinline] def coNextStep (cData : Ptr) (fa best i : UInt64) : SolanaM UInt64 := do
  if (← coSums cData i) == 0 then return best
  let fe ← coFe cData i
  if fe <= fa then return best
  if best == CO_K then return i
  let fb ← coFe cData best
  if fe < fb then return i
  return best

/-- The epoch successor of live slot `a`: the live slot with the smallest first epoch above `a`'s (`CO_K` = none). -/
@[noinline] def coNext (cData : Ptr) (a : UInt64) : SolanaM UInt64 := do
  let fa ← loadU64 (← coSlot cData a) CoOff.fe
  let b0 ← coNextStep cData fa CO_K 0
  let b1 ← coNextStep cData fa b0 1
  let b2 ← coNextStep cData fa b1 2
  coNextStep cData fa b2 3

/-- One candidate of the overflow merge (PREREVIEW-A HIGH-1): the epoch-adjacent live pair `(a, coNext a)`; its hull width
    `⌊hi·1e6/lo⌋` replaces the best so far in scratch `s` (`[a @0, b @8, width @16]`) if strictly smaller (ties: the first
    candidate in slot order). -/
@[noinline] def coPairStep (cData s : Ptr) (a : UInt64) : SolanaM Unit := do
  if ((← loadU64 (← coSlot cData a) CoOff.aL) ||| (← loadU64 (← coSlot cData a) CoOff.aS)) == 0 then return ()
  let b ← coNext cData a
  if b == CO_K then return ()
  let loA ← loadU64 (← coSlot cData a) CoOff.lo
  let loB ← loadU64 (← coSlot cData b) CoOff.lo
  let hiA ← loadU64 (← coSlot cData a) CoOff.hi
  let hiB ← loadU64 (← coSlot cData b) CoOff.hi
  let lo := if loB < loA then loB else loA
  let hi := if hiB > hiA then hiB else hiA
  let w ← mulDiv64 hi 1000000 (if lo == 0 then 1 else lo)
  if (← loadU64 s 0) == CO_K || w < (← loadU64 s 16) then
    storeU64 s 0 a
    storeU64 s 8 b
    storeU64 s 16 w

/-- Open a new cohort `[lo, hi]` with no records yet and the next epoch. With every slot live, first merge the epoch-ADJACENT live
    pair whose hull is narrowest (PREREVIEW-A HIGH-1: merging the two oldest could fold a long-lived cohort into a far one; the
    narrowest pair adds the nearest ends). Adjacent epochs keep the mapping: every record of either maps to the merged slot,
    which keeps the older first epoch (`coFindN` after `mergeN`). Returns the slot. -/
@[noinline] def coCreate (cData : Ptr) (lo hi : UInt64) : SolanaM UInt64 := do
  let f0 ← coFree cData
  let f ← if f0 != CO_K then pure f0 else do
      let s ← stackAlloc 24
      storeU64 s 0 CO_K
      storeU64 s 8 CO_K
      storeU64 s 16 0
      coPairStep cData s 0
      coPairStep cData s 1
      coPairStep cData s 2
      coPairStep cData s 3
      let a ← loadU64 s 0
      let b ← loadU64 s 8
      coMerge cData a b
      pure b
  let e := (← loadU64 cData CfgOff.coEpoch) + 1
  storeU64 cData CfgOff.coEpoch e
  storeU64 (← coSlot cData f) CoOff.fe e
  storeU64 (← coSlot cData f) CoOff.lo lo
  storeU64 (← coSlot cData f) CoOff.hi hi
  return f

/-- One step of the join scan: live slot `i` replaces `best` if its range plus `mark` stays within the width and its first epoch is
    above `best`'s. -/
@[noinline] def coFitStep (cData : Ptr) (best i mark pad : UInt64) : SolanaM UInt64 := do
  if (← coSums cData i) == 0 then return best
  let lo ← loadU64 (← coSlot cData i) CoOff.lo
  let hi ← loadU64 (← coSlot cData i) CoOff.hi
  let lo' := if mark < lo then mark else lo
  let hi' := if mark > hi then mark else hi
  if coWide lo' hi' pad then return best
  if best == CO_K then return i
  let fe ← coFe cData i
  let fb ← coFe cData best
  if fe > fb then return i
  return best

/-- A fresh or flipped record's opening part (after its old part left its cohort): join the newest live cohort whose range plus
    `mark` stays within the width (any live cohort, not only the newest: a mark round trip does not burn a slot), else open a
    cohort `[mark, mark]`. The record takes the joined cohort's first epoch. Returns that epoch. -/
@[noinline] def coFresh (cData : Ptr) (nL : Bool) (nM mark pad : UInt64) : SolanaM UInt64 := do
  let n0 ← coFitStep cData CO_K 0 mark pad
  let n1 ← coFitStep cData n0 1 mark pad
  let n2 ← coFitStep cData n1 2 mark pad
  let n ← coFitStep cData n2 3 mark pad
  let t ← if n != CO_K then pure n else coCreate cData mark mark
  coJoin cData t nL nM mark
  loadU64 (← coSlot cData t) CoOff.fe

/-- A continuing record (same side, part of it still held) with an opening part, in live slot `c`: extend `c` in place when its
    range plus `mark` stays within the width or the record is its only member; otherwise the record alone moves to a new cohort
    whose range is the hull of `c` and `mark` (its earlier opening marks are somewhere in `c`). `sim`: rL @128, rR @136, nM @72,
    eOld @384, mark @344, σ @408. Returns the epoch. -/
@[noinline] def coCont (cData sim : Ptr) (c : UInt64) : SolanaM UInt64 := do
  let rL := (← loadU8 sim 128) == 1
  let rR ← loadU64 sim 136
  let nM ← loadU64 sim 72
  let mark ← loadU64 sim 344
  let pad ← loadU64 sim 408
  let lo ← loadU64 (← coSlot cData c) CoOff.lo
  let hi ← loadU64 (← coSlot cData c) CoOff.hi
  let lo' := if mark < lo then mark else lo
  let hi' := if mark > hi then mark else hi
  let vL ← loadU64 (← coSlot cData c) CoOff.aL
  let vS ← loadU64 (← coSlot cData c) CoOff.aS
  let own := if rL then vL else vS
  let oth := if rL then vS else vL
  let sole := own == rR && oth == 0
  coSubAdd cData c rL rR 0
  if sole || !coWide lo' hi' pad then
    coJoin cData c rL nM mark
    return (← loadU64 sim 384)
  let t ← coCreate cData lo' hi'
  coJoin cData t rL nM mark
  loadU64 (← coSlot cData t) CoOff.fe

/-- `postFillGate` stage 1b (A, EVERY fill, pure covered exits included): the record's old `(rL, rR)` leaves its cohort and the new
    `(nL, nM)` enters one (`sim`: rL @128, rR @136, nL @64, nM @72, opening @256, eOld @384, continuing flag @400). No opening part:
    the same cohort, range unchanged. An opening part: `coCont` / `coFresh`. Writes the record's new epoch @392 and the mark @344,
    σ @408. -/
@[noinline] def coRec (cData mData sim : Ptr) : SolanaM Unit := do
  let rL := (← loadU8 sim 128) == 1
  let rR ← loadU64 sim 136
  let nL := (← loadU8 sim 64) == 1
  let nM ← loadU64 sim 72
  let opn ← loadU64 sim 256
  let eOld ← loadU64 sim 384
  let mark ← Market.get_markPrice mData
  let pad := (← loadU64 cData CfgOff.padBps) &&& PAD_MASK -- σ: the join width
  storeU64 sim 344 mark
  storeU64 sim 408 pad
  let c ← if rR == 0 then pure CO_K else coFind cData eOld
  -- (nested ifs, no `&&` on `c`: lean-svm cannot lower the shared lazy condition `c != CO_K`)
  if c != CO_K then
    if opn == 0 then
      coSubAdd cData c rL rR nM
      storeU64 sim 392 eOld
      return ()
  if nM == 0 then
    coSubAdd cData c rL rR 0
    storeU64 sim 392 eOld
    return ()
  let cont ← loadU64 sim 400
  if c != CO_K then
    if cont == 1 then
      storeU64 sim 392 (← coCont cData sim c)
      return ()
  coSubAdd cData c rL rR 0
  storeU64 sim 392 (← coFresh cData nL nM mark pad)

/-- A record update with no opening part outside Trade (SyncRec, Split): `(rL, rM)` → `(rL, nM)` in the cohort of epoch `e`. -/
@[noinline] def coMove (cData : Ptr) (e : UInt64) (rL : Bool) (rM nM : UInt64) : SolanaM Unit := do
  if rM == 0 then return ()
  coSubAdd cData (← coFind cData e) rL rM nM

/-- The exit charge of one live cohort at `x` (σ `pad`, fee `fee` bps; `aL` / `aS` effective units of the cohort): its long records
    may still exit as high as `qhi = hi + ⌈hi·σ⌉`, its short ones as low as `qlo = lo − ⌈lo·σ⌉`; beyond the `up(x)` the requirement's
    loss term reserves, that costs `⌈aL·(qhi − x − ⌊xσ⌋)⁺/1e6⌉ + ⌈aS·(x − ⌊xσ⌋ − qlo)⁺/1e6⌉` (v8f's charge on the cohort's own band),
    plus the buyer fee Core takes from the LP on each hand-off (PREREVIEW-v8f MED-1): at most `⌈⌈aL·qhi/1e6⌉·fee/1e4⌉` for the longs
    and `⌈⌈aS·x/1e6⌉·fee/1e4⌉` for the shorts (`CapitalV8.Cohort.exit_long_c` / `exit_short_c`). -/
@[noinline] def coChargeOne (lo hi x aL aS : UInt64) (pad fee : UInt64) : SolanaM UInt64 := do
  let upF ← mulDiv64 x pad BPS_DEN
  let qhi := hi + (← mulDiv64Ceil hi pad BPS_DEN)
  let qlo := lo - (← mulDiv64Ceil lo pad BPS_DEN)
  let xh := x + upF
  let xl := x - upF
  let chL ← mulDiv64Ceil aL (if qhi > xh then qhi - xh else 0) POS_SCALE
  let chS ← mulDiv64Ceil aS (if xl > qlo then xl - qlo else 0) POS_SCALE
  let fL ← mulDiv64Ceil (← mulDiv64Ceil aL qhi POS_SCALE) fee BPS_DEN
  let fS ← mulDiv64Ceil (← mulDiv64Ceil aS x POS_SCALE) fee BPS_DEN
  return satAdd (satAdd chL chS) (satAdd fL fS)

/-- One slot's term of `coCharge` (0 for a dead slot); `acc` = the sum so far. The slot is charged on the hull of its own range
    and the evaluated cohort's range `[kLo @0, kHi @8]` of `h` (PREREVIEW-A MED-1: a record of an older cohort may exit anywhere
    in the evaluated cohort's band while the mark stays there). -/
@[noinline] def coChargeStep (cData mData h : Ptr) (x pad i acc : UInt64) : SolanaM UInt64 := do
  let aLr ← loadU64 (← coSlot cData i) CoOff.aL
  let aSr ← loadU64 (← coSlot cData i) CoOff.aS
  if (aLr ||| aSr) == 0 then return acc
  let aL ← sideEff mData true aLr
  let aS ← sideEff mData false aSr
  let lo ← loadU64 (← coSlot cData i) CoOff.lo
  let hi ← loadU64 (← coSlot cData i) CoOff.hi
  let kLo ← loadU64 h 0
  let kHi ← loadU64 h 8
  let t ← coChargeOne (if kLo < lo then kLo else lo) (if kHi > hi then kHi else hi) x aL aS pad (← Market.get_tradeFeeBps mData)
  return satAdd acc t

/-- One slot's contribution to the hull `[lo @16, hi @24]` of `h` over the live cohorts. -/
@[noinline] def coHullStep (cData h : Ptr) (i : UInt64) : SolanaM Unit := do
  if ((← loadU64 (← coSlot cData i) CoOff.aL) ||| (← loadU64 (← coSlot cData i) CoOff.aS)) == 0 then return ()
  let lo ← loadU64 (← coSlot cData i) CoOff.lo
  let hi ← loadU64 (← coSlot cData i) CoOff.hi
  let l0 ← loadU64 h 16
  let h0 ← loadU64 h 24
  storeU64 h 16 (if l0 == 0 || lo < l0 then lo else l0)
  storeU64 h 24 (if hi > h0 then hi else h0)

/-- A: the exit charge at an end `x` of the live cohort `[kLo, kHi]`: every live cohort's term (`coChargeOne`) on the hull of its own
    range and `[kLo, kHi]`, plus the receivers' legs `rxLe` / `rxSe` (a few atoms per exit, any record's) on the hull of all live
    cohorts. 0 with no live cohort. -/
@[noinline] def coCharge (cData mData : Ptr) (x rxLe rxSe pad kLo kHi : UInt64) : SolanaM UInt64 := do
  let h ← stackAlloc 32
  storeU64 h 0 kLo
  storeU64 h 8 kHi
  storeU64 h 16 0
  storeU64 h 24 0
  let c0 ← coChargeStep cData mData h x pad 0 0
  let c1 ← coChargeStep cData mData h x pad 1 c0
  let c2 ← coChargeStep cData mData h x pad 2 c1
  let c3 ← coChargeStep cData mData h x pad 3 c2
  coHullStep cData h 0
  coHullStep cData h 1
  coHullStep cData h 2
  coHullStep cData h 3
  let lo ← loadU64 h 16
  if lo == 0 then return c3
  let rx ← coChargeOne lo (← loadU64 h 24) x rxLe rxSe pad (← Market.get_tradeFeeBps mData)
  return satAdd c3 rx

/-- v8 LP lock decision (the handlers call it verbatim): the LP's settled equity covers the requirement on BOTH worst-case sides. -/
def lpLockOk (reqL reqS eq : UInt64) : Bool := reqL <= eq && reqS <= eq

/-- v8b LP lock (one LP): `stressReq` on W = max(wL, wS) and L* = max(wL + aL, wS + aS), at σ = the cfg's `padBps`, is ≤ the
    LP's SETTLED equity (`freshEquity`). Here `wL = s + aL`, `wS = aS − s` (each floored at 0), `aL = rcL + rxL`, `aS = rcS + rxS`,
    `s` the signed LP leg and the records converted at the live `(oi, raw)`. Which calls run it, and what a landed call
    anchors and buys: docs/risk-spec-2.11.md ("The anchor", "The risk window") only. Returns the headroom code `eq − req + 1`
    (saturating) when the lock holds, 0 when it fails; `lpCovers` is `lpHead ≠ 0`. v8e: `lpHeadP … p0` is the same lock
    evaluated at the anchor mark `p0` (`p0 = 0`: the live mark): the requirement at p0 (`stressReqAt`) on the CURRENT W and L*
    (records and legs at the live `(oi, raw)`, σ the cfg's), within the settled equity re-marked to p0 (`eqAt`). -/
@[noinline] def lpHeadP (cData mData lpData : Ptr) (mid : UInt64) (lpLong : Bool) (m rcLraw rcSraw rxLe rxSe p0 : UInt64) :
    SolanaM UInt64 := do
  let pad := (← loadU64 cData CfgOff.padBps) &&& PAD_MASK
  let rcL ← sideEff mData true rcLraw
  let rcS ← sideEff mData false rcSraw
  let aL := satAdd rcL rxLe
  let aS := satAdd rcS rxSe
  let wL := if lpLong then satAdd m aL else (if aL >= m then aL - m else 0)
  let wS := if lpLong then (if aS >= m then aS - m else 0) else satAdd aS m
  -- v8b: IM + fee at the stressed mark on W = max(wL, wS), and the loss over the band on the loss leg L* = max(wL + aL, wS + aS)
  -- (why L*: `CapitalV8.Path.path_drain`, `tv_le_lstar`; ROOTCAUSE.md, self-attack r3 OSC). Which premises of that bound this
  -- function checks: docs/risk-spec-2.11.md (binder table).
  let lL := satAdd wL aL
  let lS := satAdd wS aS
  let pm ← Market.get_markPrice mData
  let px := if p0 == 0 then pm else p0
  let req0 ← stressReqAt mData px (if wL < wS then wS else wL) (if lL < lS then lS else lL) pad
  let eq ← eqAt (← freshEquity mData lpData mid) m pm px lpLong
  -- A: at a cohort end the exit charge (`coCharge`, which depends on the cohort) is taken from this headroom by `coOkStep`
  return (if lpLockOk req0 req0 eq then satAdd (eq - req0) 1 else 0)

/-- v8b LP lock at the live mark (`lpHeadP … 0`). -/
@[noinline] def lpHead (cData mData lpData : Ptr) (mid : UInt64) (lpLong : Bool) (m rcLraw rcSraw rxLe rxSe : UInt64) :
    SolanaM UInt64 :=
  lpHeadP cData mData lpData mid lpLong m rcLraw rcSraw rxLe rxSe 0

/-- v8b LP lock decision (`lpHead` holds). -/
@[noinline] def lpCovers (cData mData lpData : Ptr) (mid : UInt64) (lpLong : Bool) (m rcLraw rcSraw rxLe rxSe : UInt64) :
    SolanaM Bool := do
  return (← lpHead cData mData lpData mid lpLong m rcLraw rcSraw rxLe rxSe) != 0

/-- One end `x` of live cohort `[lo, hi]` in `coOk`: 1 = the headroom at `x` (`lpHeadP … x` = eq − req + 1, 0 = fails) covers the
    exit charge at `x` for this cohort (`coCharge … lo hi`), 0 = it does not. Scratch `a` as in `coOkStep`. -/
@[noinline] def coEndOk (cData mData lpData a : Ptr) (x lo hi : UInt64) : SolanaM UInt64 := do
  let lpLong := (← loadU64 a 0) == 1
  let h ← lpHeadP cData mData lpData (← loadU64 a 48) lpLong (← loadU64 a 8) (← loadU64 a 16) (← loadU64 a 24) (← loadU64 a 32)
    (← loadU64 a 40) x
  if h == 0 then return 0
  let pad := (← loadU64 cData CfgOff.padBps) &&& PAD_MASK -- σ of the charge
  let ch ← coCharge cData mData x (← loadU64 a 32) (← loadU64 a 40) pad lo hi
  return (if h - 1 >= ch then 1 else 0)

/-- One live slot's ends in `coOk`: 1 = the lock with the charge holds at its `lo` and its `hi` (or the slot is dead), 0 = it fails
    at one of them. `sim`-style scratch `a`: `[lpLong 0/1 @0, m @8, rcLraw @16, rcSraw @24, rxLe @32, rxSe @40, mid @48]`. -/
@[noinline] def coOkStep (cData mData lpData a : Ptr) (i : UInt64) : SolanaM UInt64 := do
  if ((← loadU64 (← coSlot cData i) CoOff.aL) ||| (← loadU64 (← coSlot cData i) CoOff.aS)) == 0 then return 1
  let lo ← loadU64 (← coSlot cData i) CoOff.lo
  let hi ← loadU64 (← coSlot cData i) CoOff.hi
  if (← coEndOk cData mData lpData a lo lo hi) == 0 then return 0
  if hi == lo then return 1
  coEndOk cData mData lpData a hi lo hi

/-- A: the cohort lock: the lock with the exit charge holds at BOTH ends of EVERY live cohort (`lpHeadP … lo`, `… hi`). By convexity
    in the mark (`CapitalV8.Range.endpoints`) the two ends of a cohort cover every mark of its range (`CapitalV8.Cohort.cohort_lock`).
    No live cohort: true. -/
@[noinline] def coOk (cData mData lpData : Ptr) (mid : UInt64) (lpLong : Bool) (m rcLraw rcSraw rxLe rxSe : UInt64) :
    SolanaM Bool := do
  let a ← stackAlloc 56
  storeU64 a 0 (if lpLong then 1 else 0)
  storeU64 a 8 m
  storeU64 a 16 rcLraw
  storeU64 a 24 rcSraw
  storeU64 a 32 rxLe
  storeU64 a 40 rxSe
  storeU64 a 48 mid
  let k0 ← coOkStep cData mData lpData a 0
  let k1 ← coOkStep cData mData lpData a 1
  let k2 ← coOkStep cData mData lpData a 2
  let k3 ← coOkStep cData mData lpData a 3
  return (k0 &&& k1 &&& k2 &&& k3) == 1

/-- v8 receiver gate (1037): a receiver's settled equity covers Core's buyer requirement (IM with the ADL dust margin and the
    minMm floor, plus the fee) on its leg plus `RX_ATOMS`, the most one exit hands it (`ExitV8.route_rx_le4`). -/
@[noinline] def rxCovers (mData rxData : Ptr) (mid : UInt64) (long : Bool) : SolanaM Bool := do
  let e ← legPosMag rxData mData mid
  let req ← bookReq mData long (satAdd e RX_ATOMS) 0
  return req <= (← freshEquity mData rxData mid)

/-- v8b (council r10c #4): a receiver withdrawal by lpAuth must leave the receiver's gate (`rxCovers`) AND the holder top-ups held
    in it (`rxHeld` of its side): settled equity ≥ IM(leg + RX_ATOMS) + fee + held. -/
@[noinline] def rxWdOk (mData rxData : Ptr) (mid held : UInt64) (long : Bool) : SolanaM Bool := do
  let e ← legPosMag rxData mData mid
  let req ← bookReq mData long (satAdd e RX_ATOMS) 0
  return satAdd req held <= (← freshEquity mData rxData mid)

/-- v8b (council r10c #3): the settled equity a receiver needs before a Split of `j` into it, as the RC tops it up on-chain:
    IM(e + j + 1 + RX_ATOMS) + fee on that (the post-Split `rxCovers` on a leg grown by ≤ j + 1, the +1 for an ADL'd side's
    rounding) + Core's buyer fee on `j` (K:1102). -/
@[noinline] def rxSplitNeed (mData rxData : Ptr) (mid j : UInt64) (long : Bool) : SolanaM UInt64 := do
  let e ← legPosMag rxData mData mid
  let req ← bookReq mData long (satAdd (satAdd e j) (RX_ATOMS + 1)) 0
  return satAdd req (← mulDiv64Ceil (← mulDiv64Ceil j (← Market.get_markPrice mData) POS_SCALE) (← Market.get_tradeFeeBps mData) BPS_DEN)

/-- v8b: the net loss Core's settle would charge a portfolio's leg on `mid` (`loss − posPnl`, 0 if none), as `freshEquity`. -/
@[noinline] def settleNet (mData pflData : Ptr) (mid : UInt64) : SolanaM UInt64 := do
  let slot ← Core.Kernels.findLegLoop pflData mid 0
  if slot >= MAX_LEGS then return 0
  let lp := Core.Kernels.legPtrAt pflData slot
  let side ← Leg.get_side lp
  let rawB ← Leg.get_rawBasis lp
  if side == SIDE_FLAT || rawB == 0 then return 0
  let kSide ← loadU64 mData (if side == SIDE_LONG then Market.kLongOff else Market.kShortOff)
  let entryK ← Leg.get_entryK lp
  if entryK <= kSide then return 0
  let loss ← Core.Kernels.mulDiv64CeilSat rawB (entryK - kSide) (POS_SCALE * K_SCALE)
  let pp ← Leg.get_posPnl lp
  return (if loss > pp then loss - pp else 0)

/-- v8b (council r10c #3): the deposit that brings a portfolio's SETTLED equity to `need` after Core settles its leg on `mid`:
    `need + (loss − posPnl) − (capital + totalLockedMm)`, saturating at 0 (`settleNet` is the net loss `freshEquity` subtracts).
    Unlike `freshEquity`, a settle debt (net loss beyond the equity) is not truncated: the deposit covers the debt first. -/
@[noinline] def shortfallTo (mData pflData : Ptr) (mid need : UInt64) : SolanaM UInt64 := do
  let eq ← lpEquity pflData
  let tot := satAdd need (← settleNet mData pflData mid)
  return (if tot > eq then tot - eq else 0)

/-- Core `computeMarginWithAdlFloor` (K:282) of `eff` effective units on side `long` at `imr` bps (the taker requirement of
    `postFillGate`, G:361). Its own function (v8): inlined into `postFillGate` it hit a lean-svm forwardOpt validator
    incompleteness (two add-offset facts for one register, step #4), see logs/optdiag.log. -/
@[noinline] def sideMarginAdl (mData : Ptr) (long : Bool) (eff mark imr : UInt64) : SolanaM UInt64 := do
  let oi  ← loadU64 mData (if long then Market.oiLongOff else Market.oiShortOff)
  let raw ← loadU64 mData (if long then Market.rawBasisLongOff else Market.rawBasisShortOff)
  let minMm ← Market.get_minMm mData
  -- = `computeMarginWithAdlFloor eff oi raw mark imr minMm` (K:282) without its `eff == 0` early return (as `bookReq`)
  let r0 ← mulDiv64Ceil (← mulDiv64Ceil eff mark POS_SCALE) imr BPS_DEN
  let r ← checkedAdd64 r0 (Core.Kernels.adlDustMargin eff oi raw)
  return (if eff == 0 then 0 else if r < minMm then minMm else r)

/-- `Leg.cachedIm` of `pflData`'s leg on `mid` (the slot `findLegLoop` finds; read as before at that slot). Its own function (v8,
    lean-svm 24dcb46 strict replay). -/
@[noinline] def legCachedIm (pflData mid : UInt64) : SolanaM UInt64 := do
  let slot ← Core.Kernels.findLegLoop pflData mid 0
  Leg.get_cachedIm (Core.Kernels.legPtrAt pflData slot)

/-- `postFillGate`'s record update: the pre-fill record `(rL, rR)` (`sim` @128, @136) is replaced by `(taL ∧ nM ≠ 0, nM)` in the
    cfg aggregates (`updateAgg`) and written to `recOut` (`sim` @64: `[isLong u8 @0, mag @8]`); `taLc` is taL as 0/1. Its own
    function (v8, as `writeRec`); it takes `sim` itself, not `sim + k` (lean-svm 24dcb46's replay rejects a reused offset pointer). -/
@[noinline] def recUpdate (cData sim : Ptr) (taLc nM : UInt64) : SolanaM Unit := do
  let rL := (← loadU8 sim 128) == 1
  let rR ← loadU64 sim 136
  let nL := taLc == 1 && nM != 0
  updateAgg cData rL rR nL nM
  storeU8  sim 64 (if nL then 1 else 0)
  storeU64 sim 72 nM

/-- v7: the fill needs the open gates (taker gate on an opening part; W gate, LP lock on anything that is not a pure covered
    exit). A pure covered exit (no opening part, no uncovered reduction) is never gated. -/
def gated (opening unc : UInt64) : Bool := opening != 0 || unc != 0

/-- `postFillGate` stage 1 (v8): the taker's post-fill raw leg against the pre-fill one in `sim` (`pre` @80) gives the covered
    reduction, the uncovered reduction and the opening; the record update (`recUpdate`, into `recOut` @64). Stores opening @256,
    unc @264, cov @272, taL (0/1) @280, taR @288. -/
@[noinline] def pfgRec (cData takerData sim : Ptr) : SolanaM Unit := do
  let mid ← loadU64 sim 240
  let tbL := (← loadU8 sim 80) == 1
  let tbR ← loadU64 sim 88
  let rL := (← loadU8 sim 128) == 1
  let rR ← loadU64 sim 136
  let taL ← legLong takerData mid
  let taR ← legRawMag takerData mid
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
  let taLc : UInt64 := if taL then 1 else 0
  recUpdate cData sim taLc nM
  storeU64 sim 256 opening
  storeU64 sim 264 unc
  storeU64 sim 272 cov
  storeU64 sim 280 taLc
  storeU64 sim 288 taR
  -- A: a continuing record (same side, part of the old record still held) for `coRec`: `rValid ∧ same ∧ r1 > 0`; `r1 > 0` gives
  -- `rValid` (so `tbR ≠ 0`, `rL = tbL`), and then `same` is `taR ≠ 0 ∧ taL = rL` (nested ifs: no third use of `same`, which
  -- lean-svm cannot lower as a shared lazy condition)
  let cont : UInt64 := if r1 > 0 then (if taR != 0 then (if taL == rL then 1 else 0) else 0) else 0
  storeU64 sim 400 cont

/-- `postFillGate` stage 0 (v8): the LP's post-fill side and effective leg, both receivers' effective sides (receiver data pointers @224, @232). Stores laL (0/1)
    @296, laM @304, rxLe @312, rxSe @320. -/
@[noinline] def pfgLp (mData lpData sim : Ptr) : SolanaM Unit := do
  let mid ← loadU64 sim 240
  let rxLData ← loadU64 sim 224
  let rxSData ← loadU64 sim 232
  -- the receiver reads come before the `laL` case split: inside it Lean's compiler would pass `laL` for the literal `true`
  storeU64 sim 312 (← rxSideEff mData rxLData rxSData mid true)
  storeU64 sim 320 (← rxSideEff mData rxLData rxSData mid false)
  storeU64 sim 304 (← legPosMag lpData mData mid)
  let laL ← legLong lpData mid
  storeU64 sim 296 (if laL then 1 else 0)

/-- `postFillGate` stage 2 (v8, opening part only): LevGuard D-j age gate, the user-count capacity gate, the taker's effective
    post-fill leg and whether the LP's |position| grows (crowd). Stores n @352, users @360, taM @368, crowd (0/1) @376. -/
@[noinline] def pfgCap (cData mData sim : Ptr) : SolanaM Unit := do
  let now ← loadU64 sim 248
  let tbL := (← loadU8 sim 80) == 1
  let tbM ← loadU64 sim 96
  let lbL := (← loadU8 sim 104) == 1
  let lbM ← loadU64 sim 112
  let taL := (← loadU64 sim 280) == 1
  let taR ← loadU64 sim 288
  let laL := (← loadU64 sim 296) == 1
  let laM ← loadU64 sim 304
  let rxOn ← if taL then loadU64 sim 312 else loadU64 sim 320
  let n0 ← loadU64 sim 336
  let mark ← loadU64 sim 344
  -- LevGuard D-j: no opens before t0 + minAge
  SolanaM.require (now >= (← loadU64 cData CfgOff.t0Slot) + (← loadU64 cData CfgOff.minAgeSlots)) RErr.tooYoung
  let n ← nEff cData n0 mark now
  let users ← usersSide mData taL laL laM rxOn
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
  storeU64 sim 352 n
  storeU64 sim 360 users
  storeU64 sim 368 taM
  storeU64 sim 376 (if absLa > absMid then 1 else 0)

/-- `postFillGate` stage 3 (v8, opening part only): the taker requirement at the (crowd-dynamic) IMR,
    totalIm − leg.cachedIm + legIm(@imr) ≤ capital + totalLockedMm (G:361 with Core's totalIm). -/
@[noinline] def pfgReq (cData mData takerData sim : Ptr) : SolanaM Unit := do
  let mid ← loadU64 sim 240
  let now ← loadU64 sim 248
  let taL := (← loadU64 sim 280) == 1
  let c ← loadU64 sim 328
  let mark ← loadU64 sim 344
  let n ← loadU64 sim 352
  let users ← loadU64 sim 360
  let taM ← loadU64 sim 368
  let crowd := (← loadU64 sim 376) == 1
  let target ← liveTarget cData mData c now
  let l ← lInForce cData target now
  let im ← Market.get_imBps mData
  let base := baseImr im l
  let kink ← loadU64 cData CfgOff.kinkBps
  let imr ← if crowd then dynImr users n base kink else pure base
  let cachedIm ← legCachedIm takerData mid
  let dyn0 ← sideMarginAdl mData taL taM mark imr
  let dyn := if dyn0 < cachedIm then cachedIm else dyn0
  let totIm ← PortfolioHeader.get_totalIm takerData
  let req ← checkedAdd64 (if totIm >= cachedIm then totIm - cachedIm else 0) dyn
  let eq ← checkedAdd64 (← PortfolioHeader.get_capital takerData) (← PortfolioHeader.get_totalLockedMm takerData)
  SolanaM.require (eq >= req) RErr.leverage

/-- `postFillGate` stage 4 (v8, every gated fill): the LP side. An open may grow W up to N on an ACTIVE market, a hand-off may
    not grow W at all (`wGateOk`); the LP lock `lpCovers`; both receivers' `rxCovers`. Reads `sim` (W before @120, unc @264,
    N @336, laM @304, rxLe @312, rxSe @320, receivers @224/@232, mid @240) and the post-update cfg aggregates. -/
@[noinline] def pfgLpGate (cData mData lpData sim : Ptr) : SolanaM Unit := do
  let mid ← loadU64 sim 240
  let rxLData ← loadU64 sim 224
  let rxSData ← loadU64 sim 232
  let rcL' ← loadU64 cData CfgOff.rcLong
  let rcS' ← loadU64 cData CfgOff.rcShort
  let n0 ← loadU64 sim 336
  let laL ← legLong lpData mid
  let laM ← loadU64 sim 304
  let rxLe ← loadU64 sim 312
  let rxSe ← loadU64 sim 320
  let wb ← loadU64 sim 120
  let unc ← loadU64 sim 264
  let active := (← Market.get_status mData) == STATUS_ACTIVE
  let wa ← wLive mData laL laM rcL' rcS' rxLe rxSe
  SolanaM.require (wGateOk wb wa n0 active (unc > 0)) RErr.lpCapacity
  -- v8: the LP can still take every covered exit on both sides with the stress pad (never on a pure covered exit)
  let hc ← lpHead cData mData lpData mid laL laM rcL' rcS' rxLe rxSe
  SolanaM.require (hc != 0) RErr.lpLock
  -- A: the cohort lock at both ends of every live cohort (1035); `coRec` already moved the record into its cohort (an opening
  -- part's mark is an end of that cohort)
  SolanaM.require (← coOk cData mData lpData mid laL laM rcL' rcS' rxLe rxSe) RErr.lpLock
  -- v8: each receiver can still take one more split (≤ RX_ATOMS), so every covered exit keeps its route (DESIGN §3 3d/3e)
  SolanaM.require (← rxCovers mData rxLData mid true) RErr.rxIm
  SolanaM.require (← rxCovers mData rxSData mid false) RErr.rxIm
  log64 EVT_FILL wa n0 rcL' rcS'

/-- Post-fill gate + record update (council lean-risk-r2 #1, r3 #1/#4; v8 one LP + receivers). The fill is split from the measured
    taker RAW legs (model `redN` / `openN` / `covN`, raw-basis units): covered reduction (≤ record), uncovered reduction (hand-off
    of a non-RC position to the LP), opening. A PURE COVERED EXIT (no opening, no uncovered part) is never gated by the RC (v2.2 Kani t3;
    Core's own refusals and the risk window are in docs/risk-spec-2.11.md). Every other fill: on an opening part the LevGuard age gate and the v2.2 taker
    gate (G:455-491, G:361); then the LP side `wGateOk` over the LP leg `s` and `N = λ·C/P`; then the LP lock `lpCovers` (1035)
    and both receivers' gate `rxCovers` (1037).
    Reads the pre-fill state from `sim` (`pre` @80: `[tbL u8 @0, tbR @8 (raw), tbM @16 (eff), lbL u8 @24, lbM @32 (eff), wb @40,
    rL u8 @48, rR @56 (raw)]`), mid @240, now @248; staged (`pfgLp`, `pfgRec`, `pfgCap`, `pfgReq`, `pfgLpGate`) for lean-svm 24dcb46's strict replay. -/
@[noinline] def postFillGate (cData mData lpData takerData sim : Ptr) : SolanaM Unit := do
  pfgLp mData lpData sim
  pfgRec cData takerData sim
  -- A: the record leaves its cohort and enters one (every fill)
  coRec cData mData sim
  let rcL' ← loadU64 cData CfgOff.rcLong
  let rcS' ← loadU64 cData CfgOff.rcShort
  -- `!gated opening unc` as one word test ((opening ||| unc) = 0 ⟺ opening = 0 ∧ unc = 0): an inlined `||` returns a Bool from
  -- two exits, which lean-svm 24dcb46's replay rejects
  if ((← loadU64 sim 256) ||| (← loadU64 sim 264)) == 0 then
    log64 EVT_FILL 0 (← loadU64 sim 272) rcL' rcS'
    return ()
  let mid ← loadU64 sim 240
  let mark ← Market.get_markPrice mData
  let c ← freshEquity mData lpData mid
  let n0 ← nCap c (← loadU64 cData CfgOff.lambdaBps) mark
  storeU64 sim 328 c
  storeU64 sim 336 n0
  storeU64 sim 344 mark
  if (← loadU64 sim 256) > 0 then
    pfgCap cData mData sim
    pfgReq cData mData takerData sim
  pfgLpGate cData mData lpData sim

/-- Close cap of `pflData`'s leg if it is on `long`'s side, else 0 (Core `legCloseCapU64` K:1128). -/
@[noinline] def capOn (mData pflData mid : UInt64) (side : UInt8) : SolanaM UInt64 :=
  Core.Kernels.legCloseCapU64 mData pflData mid side

/-- Core side code of a Bool side (callers pass Core's `SIDE_*` byte, not a Bool: lean-svm 24dcb46's strict replay rejects a Bool
    literal the Lean compiler replaced by a variable known to hold it). -/
@[inline] def sideCode (long : Bool) : UInt8 := if long then SIDE_LONG else SIDE_SHORT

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
  let tL ← legLong tData mid
  let tR ← legRawMag tData mid
  storeU64 s 32 (if tR == 0 then 0 else if tL then 1 else 2)
  storeU64 s 40 tR
  let lL ← legLong lpData mid
  let lR ← legRawMag lpData mid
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

/-- v8 Trade flags: bit 0 reduce-only; every other bit refused (v7's own-side bit 2 went with the books, v5's LIFT bit 1 stays
    removed). -/
def flagsOk (flags : UInt8) : Bool := (flags &&& 0xFE) == 0

/-- v8 exit case of a holder with close cap `q` against the LP (DESIGN.md §3; the handlers call it verbatim):
    `lpOpp` = the LP holds a leg on the other side, `c` = that leg's close cap.
    0: the LP is flat or on the holder's side: one hand-off of the whole cap into the LP (case 2);
    1: the LP's opposite leg is Core dust (`c = 0`): Core ClearDeadLeg (Op 13, permissionless, F1) on it first (case 1);
    3: `c = q` or `c ≥ q + 2`: mode 1 of `q` (cases 3a/3b; no capital);
    4: `c ≤ q − 2`: mode 4 of `c + q2` (case 3c: the LP closes, the holder's remainder is handed to the LP);
    5: `|q − c| = 1`: Split (op 13) into the same-side receiver first (cases 3d/3e). -/
def exitCase (lpOpp : Bool) (q c : UInt64) : UInt64 :=
  if !lpOpp then 0
  else if c == 0 then 1
  else if c == q || c >= q + 2 then 3
  else if c + 2 <= q then 4
  else 5

/-- v8 Split size (case 3d/3e): `j = q − c + 2 ∈ {1, 3}` when `c ≥ 4` (the holder keeps a cap `q' ≤ c − 2`, then case 3b),
    else the whole cap `q ≤ 4`. -/
def splitJ (q c : UInt64) : UInt64 := if c >= 4 then q + 2 - c else q

/-- `capOn` of a nonzero raw leg `raw` on Core side `side`, else 0 (v8: its own function, no fallible join in the handler). -/
@[noinline] def capNz (raw mData pflData mid : UInt64) (side : UInt8) : SolanaM UInt64 :=
  if raw == 0 then pure 0 else capOn mData pflData mid side

/-- The LP's close cap `c` on the side opposite a holder on `holderLong` when the LP's leg is on that side (`lpOpp`), else 0. -/
@[noinline] def capOpp (mData lpData mid : UInt64) (holderLong : Bool) : SolanaM UInt64 := do
  let lpRL ← legLong lpData mid
  let lpRR ← legRawMag lpData mid
  if lpRR != 0 && lpRL != holderLong then capOn mData lpData mid (sideCode (!holderLong)) else pure 0

/-- Drain's case (v8: its own function, the handler only carries scalars): 9 for a receiver with no cap (`q = 0`), else
    `exitCase lpOpp q c` with the LP's leg read here. -/
@[noinline] def drainEc (lpData mid : UInt64) (holderLong : Bool) (q c : UInt64) : SolanaM UInt64 := do
  let lpRL ← legLong lpData mid
  let lpRR ← legRawMag lpData mid
  let lpOpp := lpRR != 0 && lpRL != holderLong
  return (if q == 0 then 9 else exitCase lpOpp q c)

/-- Trade's quantity in exit cases 4 / 5 (DESIGN §3) on the simulation `s` loaded by `simLoad` (party 0 = taker on Core side
    `tSide`, 1 = LP; Core's mode 1 has the long party sell and the short party buy back). Case 4 (3c): Core's mode 4 runs mode 1
    of `c` (the LP closes) then hands the holder's remaining cap `q2` to the LP: `c + q2`. Case 5 (|q − c| = 1): the plain order
    `q` only if Core's own netting closes the leg (exact simulation), else 1038 (Split first). Its own function (v8, lean-svm
    24dcb46 strict replay). -/
@[noinline] def exitQty (s : Ptr) (ec q c tSide : UInt64) : SolanaM UInt64 := do
  let pL : UInt64 := if tSide == 1 then 0 else 1
  let pS : UInt64 := if tSide == 1 then 1 else 0
  if ec == 4 then
    SolanaM.require (← simM1 s pL pS c) RErr.splitFirst
    return c + (← simCap s 0 tSide)
  let m := if c < q then c else q
  SolanaM.require (← simM1 s pL pS m) RErr.splitFirst
  SolanaM.require ((← simCap s 0 tSide) == q - m) RErr.splitFirst
  return q

/-- The taker's raw burn for a reduction of `qty` within the cap on Core side `tSide` (Core's `sideCapAndRedU64` K:889: the
    whole leg at the cap); `u64::MAX` when Core would burn nothing (no covered quote). Its own function (v8). -/
@[noinline] def burnOf (mData : Ptr) (tSide tbR qty : UInt64) : SolanaM UInt64 := do
  let oiT  ← loadU64 mData (if tSide == 1 then Market.oiLongOff else Market.oiShortOff)
  let rawT ← loadU64 mData (if tSide == 1 then Market.rawBasisLongOff else Market.rawBasisShortOff)
  let b ← simCapRed oiT rawT tbR qty
  return (if b == 0 then 0xFFFFFFFFFFFFFFFF else b)

/-- Trade stage 1 (v8): the reducing flag, the taker's cap `q = capT`, the LP's opposite cap `c = cOpp` and the exit case `ec`
    of a reduce-only close-all (DESIGN §3; 9 = not a close-all). `sim` (384 B): `[simulation 0..63 (simLoad), recOut 64..79,
    pre 80..143 (postFillGate's `pre`: tbL u8 @80, tbR @88, tbM @96, lbL u8 @104, lbM @112, wb @120, rL u8 @128, rM @136),
    qtyIn @144, limitPx @152, flags @160 (1 buys, 2 reduce-only, 4 record bound, 8 reducing), capT @168, cOpp @176, ec @184,
    qty @192, burn @200, rxLe0 @208, rxSe0 @216, rxLData @224, rxSData @232, mid @240, now @248, postFillGate stages 256..383]`. -/
@[noinline] def tradeCase (mData tData lpData sim : Ptr) : SolanaM UInt64 := do
  let mid ← loadU64 sim 240
  let tbL := (← loadU8 sim 80) == 1
  let tbR ← loadU64 sim 88
  let qtyIn ← loadU64 sim 144
  let fl ← loadU64 sim 160
  let buys := (fl &&& 1) != 0
  let ro := (fl &&& 2) != 0
  -- a reducing order: the taker holds a leg and trades against it
  let reducing := tbR != 0 && tbL != buys
  SolanaM.require (!ro || reducing) RErr.badParams
  let capT ← capNz (if reducing then 1 else 0) mData tData mid (sideCode tbL)
  -- v8 exit case of a reduce-only close-all (DESIGN §3): the LP's opposite cap `c`
  let lpRL ← legLong lpData mid
  let lpRR ← legRawMag lpData mid
  let lpOpp := reducing && lpRR != 0 && lpRL != tbL
  let cOpp ← capNz (if lpOpp then 1 else 0) mData lpData mid (sideCode (!tbL))
  let closeAll := ro && reducing && qtyIn >= capT && capT > 0
  let ec := if closeAll then exitCase lpOpp capT cOpp else 9
  storeU64 sim 160 (if reducing then fl ||| 8 else fl)
  storeU64 sim 168 capT
  storeU64 sim 176 cOpp
  storeU64 sim 184 ec
  return ec

/-- Trade stage 2 (v8): the quantity sent to Core (the exact close-all in cases 4 / 5, `exitQty`; reduce-only capped at `capT`)
    and the taker's raw burn for a reduction within the cap (Core's `sideCapAndRedU64` K:889: the whole leg at the cap). -/
@[noinline] def tradeQty (mData tData lpData sim : Ptr) (ec : UInt64) : SolanaM UInt64 := do
  let mid ← loadU64 sim 240
  let tbL := (← loadU8 sim 80) == 1
  let tbR ← loadU64 sim 88
  let qtyIn ← loadU64 sim 144
  let fl ← loadU64 sim 160
  let ro := (fl &&& 2) != 0
  let reducing := (fl &&& 8) != 0
  let capT ← loadU64 sim 168
  let cOpp ← loadU64 sim 176
  -- party 0 = taker, 1 = LP; Core's mode 1 has the long party sell and the short party buy back
  let tSide : UInt64 := if tbL then 1 else 2
  let qty0 := if ro && qtyIn > capT then capT else qtyIn
  let qty ← if ec == 4 || ec == 5 then do
      simLoad sim mData tData lpData mid
      exitQty sim ec capT cOpp tSide
    else pure qty0
  SolanaM.require (qty > 0) RErr.badParams
  let burn ← if ec == 4 then pure tbR -- case 3c ends flat (the hand-off of `q2` snaps the rest of the leg)
    else if reducing && qty <= capT then burnOf mData tSide tbR qty
    else pure 0xFFFFFFFFFFFFFFFF
  storeU64 sim 192 qty
  storeU64 sim 200 burn
  return qty

/-- Trade stage 3 (v8): covered exit quote (r3 #3): a reducing order whose raw burn the record covers trades at exactly mark, so
    Core skips the spread-payer IM check (K:1043-1048); a leg the record covers whole always qualifies. 1 = exit quote. -/
@[noinline] def quoteExit (sim : Ptr) : SolanaM UInt64 := do
  let tbL := (← loadU8 sim 80) == 1
  let tbR ← loadU64 sim 88
  let rL := (← loadU8 sim 128) == 1
  let rM ← loadU64 sim 136
  let fl ← loadU64 sim 160
  let bound := (fl &&& 4) != 0
  let reducing := (fl &&& 8) != 0
  let capT ← loadU64 sim 168
  let ec ← loadU64 sim 184
  let qty ← loadU64 sim 192
  let burn ← loadU64 sim 200
  let rValid := bound && rM != 0 && rL == tbL && reducing && (qty <= capT || ec == 4)
  let exitQuote := rValid && (rM >= tbR || burn <= rM)
  return (if exitQuote then 1 else 0)

/-- Trade stage 4 (v8): the utilization fee bps on this fill: only on the opening part for the taker (G:721; a reduce/close never
    computes it: council lean-risk-r1 #3), pro-rata rounded up, toward the LP (r1 #6). -/
@[noinline] def quoteFee (cData mData lpData sim : Ptr) : SolanaM UInt64 := do
  let tbL := (← loadU8 sim 80) == 1
  let tbM ← loadU64 sim 96
  let lbL := (← loadU8 sim 104) == 1
  let lbM ← loadU64 sim 112
  let buys := ((← loadU64 sim 160) &&& 1) != 0
  let qty ← loadU64 sim 192
  let rxLe0 ← loadU64 sim 208
  let rxSe0 ← loadU64 sim 216
  let mid ← loadU64 sim 240
  let now ← loadU64 sim 248
  let mark ← Market.get_markPrice mData
  let c ← freshEquity mData lpData mid
  let n0 ← nCap c (← loadU64 cData CfgOff.lambdaBps) mark
  let nPre ← nEff cData n0 mark now
  let sameDir := tbM == 0 || tbL == buys
  let opening := if sameDir then qty else (if qty > tbM then qty - tbM else 0)
  if opening == 0 then return 0
  let usersPre ← usersSide mData buys lbL lbM (if buys then rxLe0 else rxSe0)
  let usersEst ← checkedAdd64 usersPre opening
  let uf ← utilFee usersEst nPre (← loadU64 cData CfgOff.kinkBps) (← loadU64 cData CfgOff.utilMaxBps)
  if uf == 0 then return 0
  mulDiv64Ceil uf opening qty

/-- Trade stage 5 (v8): the fill price: mark ± (spread + util fee) bps, inside Core's exec clamp |px − mark| ≤ ⌊mark·(im−mm)/1e4⌋
    (K:836-839) after rounding (council r2 #4); exactly mark on an exit quote; then the taker's limit price. -/
@[noinline] def quotePx (cData mData sim : Ptr) (exitQ ufFill : UInt64) : SolanaM UInt64 := do
  let buys := ((← loadU64 sim 160) &&& 1) != 0
  let limitPx ← loadU64 sim 152
  let mark ← Market.get_markPrice mData
  let feeBps := ((← loadU64 cData CfgOff.spreadBps) &&& PAD_MASK) + ufFill
  let px0 ← if buys then mulDiv64Ceil mark (BPS_DEN + feeBps) BPS_DEN
            else mulDiv64 mark (BPS_DEN - feeBps) BPS_DEN
  let im0 ← Market.get_imBps mData
  let mm0 ← Market.get_mmBps mData
  let slip ← mulDiv64 mark (if im0 > mm0 then im0 - mm0 else 0) BPS_DEN
  let px := if exitQ == 1 then mark
            else if buys then (if px0 > mark + slip then mark + slip else px0)
            else (if px0 + slip < mark then mark - slip else px0)
  if limitPx != 0 then
    SolanaM.require (if buys then px <= limitPx else px >= limitPx) RErr.limitPrice
  return px

/-- Trade pre-fill stage A (v8): the taker's raw leg (record units: side, raw) and effective leg, the LP's side and effective leg,
    on `mid` (`sim`+240), into `sim` 80..119. `legPosMag` is `sideEff` of the raw leg, 0 when absent/flat. -/
@[noinline] def tradePreLegs (mData tData lpData sim : Ptr) : SolanaM Unit := do
  let mid ← loadU64 sim 240
  let tbL ← legLong tData mid
  storeU8  sim 80 (if tbL then 1 else 0)
  storeU64 sim 88 (← legRawMag tData mid)
  storeU64 sim 96 (← legPosMag tData mData mid)
  let lbL ← legLong lpData mid
  storeU8  sim 104 (if lbL then 1 else 0)
  storeU64 sim 112 (← legPosMag lpData mData mid)

/-- Trade pre-fill stage B (v8): the receivers' effective sides and W at the pre-fill (oi, raw), into `sim` 120, 208, 216. -/
@[noinline] def tradePreW (cData mData rxLData rxSData sim : Ptr) : SolanaM Unit := do
  let mid ← loadU64 sim 240
  let rxLe0 ← rxSideEff mData rxLData rxSData mid true
  let rxSe0 ← rxSideEff mData rxLData rxSData mid false
  let lbL := (← loadU8 sim 104) == 1
  let lbM ← loadU64 sim 112
  let wb ← wLive mData lbL lbM (← loadU64 cData CfgOff.rcLong) (← loadU64 cData CfgOff.rcShort) rxLe0 rxSe0
  storeU64 sim 120 wb
  storeU64 sim 208 rxLe0
  storeU64 sim 216 rxSe0

/-- Op 1 `Trade` (v8): the taker vs the single LP, one Core Op 11 mode-4 fill. A reduce-only close-all sends the exact size
    of its exit case (`exitCase`): the whole cap, or `c + q2` with `q2` the holder's cap after Core's mode 1 of `c` (exact
    simulation `simM1`), so no step of Core's netting is a mode-0 open (no 114 at maxOi). -/
def handleTrade (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 12 && n <= 20 && ix.len >= 24) Err.invalidInstructionData
  let percProg   ← AccountView.nextCursor rcfg
  let dex        ← AccountView.nextCursor percProg
  let mkt        ← AccountView.nextCursor dex
  let lp         ← AccountView.nextCursor mkt
  let rxL        ← AccountView.nextCursor lp
  let rxS        ← AccountView.nextCursor rxL
  let rcPda      ← AccountView.nextCursor rxS
  let takerPfl   ← AccountView.nextCursor rcPda
  let takerOwner ← AccountView.nextCursor takerPfl
  let takerRec   ← AccountView.nextCursor takerOwner
  let sysProg    ← AccountView.nextCursor takerRec
  requireNonDup rcfg; requireNonDup percProg; requireNonDup dex; requireNonDup mkt
  requireNonDup lp; requireNonDup rxL; requireNonDup rxS; requireNonDup rcPda; requireNonDup takerPfl
  requireNonDup takerOwner; requireNonDup takerRec; requireNonDup sysProg
  checkCfg rcfg progId
  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable takerRec) Err.invalidAccountData
  let cData := AccountView.dataPtr rcfg
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) RErr.progMismatch
  requireKeyEq (AccountView.keyPtr dex) (cData + CfgOff.dex) RErr.bindMismatch
  checkBoundMkt mkt cData
  checkLp lp cData
  checkRx rxL rxS cData
  SolanaM.require (!(← AccountView.isSigner rcPda)) RErr.badPda
  verifyPda3 TAG_RC (AccountView.keyPtr rcfg) (← loadU8 cData CfgOff.bump) progId (AccountView.keyPtr rcPda) RErr.badPda
  SolanaM.require (← AccountView.isSigner takerOwner) Err.missingRequiredSignature
  requireKeyEq (AccountView.ownerPtr takerPfl) (cData + CfgOff.percProg) RErr.progMismatch
  SolanaM.require ((← AccountView.dataLen takerPfl) == PflOff.size) Err.invalidAccountData
  let takerBuys ← loadU8 ix.ptr 1
  SolanaM.require (takerBuys <= 1) RErr.badParams
  let flags ← loadU8 ix.ptr 3
  SolanaM.require (flagsOk flags) RErr.badParams
  let ro := (flags &&& 1) == 1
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
  let rLb ← if newBump == 256 then loadU8 rData RecOff.isLong else pure 0
  let rM ← if newBump == 256 then loadU64 rData RecOff.mag else pure 0
  -- A: the record's cohort epoch (v3 @80; a v2 record or a new one: 0)
  let recV3 := newBump == 256 && (← AccountView.dataLen takerRec) == RecOff.sizeA
  let eOld ← if recV3 then loadU64 rData RecOff.epoch else pure 0
  let mData := AccountView.dataPtr mkt
  let lpData := AccountView.dataPtr lp
  let rxLData := AccountView.dataPtr rxL
  let rxSData := AccountView.dataPtr rxS
  let tData := AccountView.dataPtr takerPfl
  let mid ← loadU64 cData CfgOff.marketId
  let now ← Core.Kernels.getClockSlot
  noteBadDebt cData mData now
  -- v8: the order is decided in stages (`tradeCase`, `tradeQty`, `quoteExit`, `quoteFee`, `quotePx`) that pass their values in
  -- `sim` (layout at `tradeCase`); one function would be too many sequential joins for lean-svm 24dcb46's strict replay
  let sim ← stackAlloc 416
  storeU64 sim 384 eOld
  storeU64 sim 400 0
  -- pre-fill state: taker raw leg (record units) and effective leg, the LP leg and receivers, W at the pre-fill (oi, raw)
  storeU64 sim 224 rxLData
  storeU64 sim 232 rxSData
  storeU64 sim 240 mid
  storeU64 sim 248 now
  tradePreLegs mData tData lpData sim
  tradePreW cData mData rxLData rxSData sim
  storeU8  sim 128 (if rLb == 1 then 1 else 0)
  storeU64 sim 136 rM
  storeU64 sim 144 qtyIn
  storeU64 sim 152 limitPx
  storeU64 sim 160 ((if takerBuys == 1 then 1 else 0) ||| (if ro then 2 else 0) ||| (if newBump == 256 then 4 else 0))
  let ec ← tradeCase mData tData lpData sim
  let qty ← tradeQty mData tData lpData sim ec
  let exitQ ← quoteExit sim
  let ufFill ← quoteFee cData mData lpData sim
  let px ← quotePx cData mData sim exitQ ufFill
  let buys := takerBuys == 1
  let trailStart ← if n > 12 then AccountView.nextCursor sysProg else pure 0
  let bump ← loadU8 cData CfgOff.bump
  let pA := if buys then takerPfl else lp
  let oA := if buys then takerOwner else rcPda
  let pB := if buys then lp else takerPfl
  let oB := if buys then rcPda else takerOwner
  cpiTrade percProg dex mkt pA oA pB oB qty px trailStart (n - 12) (AccountView.keyPtr rcfg) bump
  log64 EVT_ROUTE ec qty (← loadU64 sim 176) (← loadU64 sim 200)
  let recOut := sim + 64
  postFillGate cData mData lpData tData sim
  -- best-effort ratchet touch on the post-fill LP equity (G: post-fill writer)
  let c' ← freshEquity mData lpData mid
  let tgt ← liveTarget cData mData c' now
  ratchetTouch cData tgt now
  if newBump != 256 then
    recSystemCpi sysProg takerOwner takerRec cfgKey pflKey progId newBump 0
    initRecData rData cfgKey pflKey newBump
  storeU8  rData RecOff.isLong (← loadU8 recOut 0)
  storeU64 rData RecOff.mag (← loadU64 recOut 8)
  -- A: the record's new cohort epoch (`coRec`); a v2 record (80 B) can only keep epoch 0: InitRec (op 7) upgrades it first (1032)
  let eNew ← loadU64 sim 392
  if newBump != 256 || recV3 then
    storeU64 rData RecOff.epoch eNew
  else
    SolanaM.require (eNew == eOld) RErr.recMismatch
  log64 EVT_FILL qty px ufFill (if buys then 1 else 0)

/-- Op 2 `Crank` `[rcfg(W), mkt, lp]` (permissionless): stress snapshot + ratchet toward the live target. -/
def handleCrank (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 3) Err.invalidInstructionData
  let mkt ← AccountView.nextCursor rcfg
  let lp  ← AccountView.nextCursor mkt
  requireNonDup rcfg; requireNonDup mkt; requireNonDup lp
  checkCfg rcfg progId
  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData
  let cData := AccountView.dataPtr rcfg
  checkBoundMkt mkt cData
  checkLp lp cData
  let mData := AccountView.dataPtr mkt
  let now ← Core.Kernels.getClockSlot
  noteBadDebt cData mData now
  let c ← freshEquity mData (AccountView.dataPtr lp) (← loadU64 cData CfgOff.marketId)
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

/-- Op 4 `SetDials` (risk authority): v2.2 tag 93 V22Tiers semantics; the stored ceiling is untouched. A σ raise
    (`padBps` @80 above the stored one) also takes `[lp, rxL, rxS]` and runs `lpCovers` at the new σ; why: docs/risk-spec-2.11.md "The anchor". -/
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
  SolanaM.require (dialsOk lam kink util ((← loadU64 cData CfgOff.spreadBps) &&& PAD_MASK) (← Market.get_imBps mData)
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
  -- optional stress pad of the LP lock @80
  if ix.len >= 88 then
    let pad ← loadU64 ix.ptr 80
    SolanaM.require (padOk pad) RErr.badParams
    let oldW ← loadU64 cData CfgOff.padBps
    let oldPad := oldW &&& PAD_MASK
    -- A (PREREVIEW-v8f HIGH-2): no σ lowering while holder records are open (1035): a record's band is the σ it opened under, and
    -- the cohort lock with a smaller σ would let the LP withdraw past an in-band close. Flat: allowed.
    SolanaM.require (pad >= oldPad || ((← loadU64 cData CfgOff.rcLong) ||| (← loadU64 cData CfgOff.rcShort)) == 0) RErr.lpLock
    -- A raise of σ runs `lpCovers` and the cohort lock at the new σ (1035); the same σ, or a lowering with records flat, runs no
    -- check and takes no accounts. Why: docs/risk-spec-2.11.md "The anchor" (σ row).
    if oldPad < pad then
      SolanaM.require (n >= 6) RErr.lpLock
      let lp  ← AccountView.nextCursor mkt
      let rxL ← AccountView.nextCursor lp
      let rxS ← AccountView.nextCursor rxL
      requireNonDup lp; requireNonDup rxL; requireNonDup rxS
      checkLp lp cData
      checkRx rxL rxS cData
      let lpData := AccountView.dataPtr lp
      let mid ← loadU64 cData CfgOff.marketId
      let lL ← legLong lpData mid
      let lM ← legPosMag lpData mData mid
      let rxLe ← rxSideEff mData (AccountView.dataPtr rxL) (AccountView.dataPtr rxS) mid true
      let rxSe ← rxSideEff mData (AccountView.dataPtr rxL) (AccountView.dataPtr rxS) mid false
      let hc ← lpHead cData mData lpData mid lL lM (← loadU64 cData CfgOff.rcLong) (← loadU64 cData CfgOff.rcShort) rxLe rxSe
      SolanaM.require (hc != 0) RErr.lpLock
      -- A: the cohort lock at both ends of every live cohort at the new σ (none live: true)
      SolanaM.require (← coOk cData mData lpData mid lL lM (← loadU64 cData CfgOff.rcLong) (← loadU64 cData CfgOff.rcShort) rxLe rxSe)
        RErr.lpLock
    storeU64 cData CfgOff.padBps (setPad (← loadU64 cData CfgOff.padBps) pad) -- (mutant: the raise is checked at the OLD σ)
  log64 EVT_DIALS lam kink util ((← loadU64 cData CfgOff.padBps) &&& PAD_MASK)

/-- v8d (LOW-1): LpWithdraw on a CLOSED bound market (`boundMktClosed`). Reads no market: Core Op 7 from `pfl` with no trailing
    account (`cpiWithdrawFlat`; Core refuses unless every leg is flat), then for a receiver (src 1 / 2) its holder top-ups stay:
    `rxHeld ≤ capital + totalLockedMm` after the withdrawal (1037; the LP's held is 0). Event 169. Spec: docs/risk-spec-2.11.md "Closed market (v8d)". -/
@[noinline] def lpWithdrawClosed (percProg dex pfl rcPda destTok mint vaultPda tokProg : AccountView) (cData : Ptr) (src : UInt8)
    (amount : UInt64) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  cpiWithdrawFlat percProg dex pfl rcPda destTok mint vaultPda tokProg amount cfgKeyPtr bump
  -- the LP (src 0) holds no top-ups: held 0
  let heldOff := if src == 1 then CfgOff.rxHeldL else CfgOff.rxHeldS
  let held ← if src == 0 then pure 0 else loadU64 cData heldOff
  SolanaM.require (held <= (← lpEquity (AccountView.dataPtr pfl))) RErr.rxIm
  log64 EVT_LPWD_CLOSED amount src.toUInt64 0 0

/-- Op 5 `LpWithdraw` `[rcfg(W), percProg, dex(W), lp(W), rcPda, lpAuth(S), destTok(W), mint, vaultPda(W), tokProg, mkt, rxL(W),
    rxS(W)]`, data `[5, src u8 @1 (0 LP / 1 RX_L / 2 RX_S), pad6, amount @8]` (lp authority): Core Op 7 from the source. From the
    LP: then the lock `W ≤ N(C)` with `W = max(s + rcL + rxL, rcS + rxS − s)` (effective units at the live `(oi, raw)`): v2.2's
    `max(uL, uS) ≤ N` (W:42398) restricted to RC-routed OI plus the LP's own position, and (v8) the LP lock `lpCovers` (1029).
    From a receiver: then the receiver gate `rxCovers` (1037). P2P OI never enters W (council lean-risk-r1 #2), and a hand-off
    only enters it through the gated RC fill that made it (council lean-risk-r2 #3). A stale record is cleared by anyone with
    `SyncRec`. v8d (LOW-1): when `mkt` is at the cfg's market key but is no longer the bound market (`boundMktClosed`), the
    market checks are skipped and `lpWithdrawClosed` runs; every other case is unchanged. v8e (anchor p0): from the LP under open
    holder records on a market that is not RESOLVED / TOMBSTONED, `rcfg` must be writable (1029), and the lock must also hold at
    the stored anchor mark p0 (`lpHeadP … p0`, 1029; none stored: this check stores its mark); docs/risk-spec-2.11.md "The anchor". -/
def handleLpWithdraw (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 13 && ix.len >= 16) Err.invalidInstructionData
  let percProg ← AccountView.nextCursor rcfg
  let dex      ← AccountView.nextCursor percProg
  let lp       ← AccountView.nextCursor dex
  let rcPda    ← AccountView.nextCursor lp
  let lpAuth   ← AccountView.nextCursor rcPda
  let destTok  ← AccountView.nextCursor lpAuth
  let mint     ← AccountView.nextCursor destTok
  let vaultPda ← AccountView.nextCursor mint
  let tokProg  ← AccountView.nextCursor vaultPda
  let mkt      ← AccountView.nextCursor tokProg
  let rxL      ← AccountView.nextCursor mkt
  let rxS      ← AccountView.nextCursor rxL
  requireNonDup rcfg; requireNonDup percProg; requireNonDup dex; requireNonDup lp
  requireNonDup rcPda; requireNonDup lpAuth; requireNonDup destTok; requireNonDup mint
  requireNonDup vaultPda; requireNonDup tokProg; requireNonDup mkt; requireNonDup rxL; requireNonDup rxS
  checkCfg rcfg progId
  let cData := AccountView.dataPtr rcfg
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) RErr.progMismatch
  requireKeyEq (AccountView.keyPtr dex) (cData + CfgOff.dex) RErr.bindMismatch
  let closed ← boundMktClosed mkt cData
  if !closed then checkBoundMkt mkt cData
  checkLp lp cData
  checkRx rxL rxS cData
  SolanaM.require (!(← Core.Kernels.pubkeyIsZero (cData + CfgOff.lpAuth))) RErr.unauthorized
  requireKeyEq (AccountView.keyPtr lpAuth) (cData + CfgOff.lpAuth) RErr.unauthorized
  SolanaM.require (← AccountView.isSigner lpAuth) Err.missingRequiredSignature
  SolanaM.require (!(← AccountView.isSigner rcPda)) RErr.badPda
  let bump ← loadU8 cData CfgOff.bump
  verifyPda3 TAG_RC (AccountView.keyPtr rcfg) bump progId (AccountView.keyPtr rcPda) RErr.badPda
  let src ← loadU8 ix.ptr 1
  SolanaM.require (src <= 2) RErr.badParams
  let amount ← loadU64 ix.ptr 8
  let mData := AccountView.dataPtr mkt
  let mid ← loadU64 cData CfgOff.marketId
  if closed then
    if src == 1 then lpWithdrawClosed percProg dex rxL rcPda destTok mint vaultPda tokProg cData src amount (AccountView.keyPtr rcfg) bump
    else if src == 2 then lpWithdrawClosed percProg dex rxS rcPda destTok mint vaultPda tokProg cData src amount (AccountView.keyPtr rcfg) bump
    else lpWithdrawClosed percProg dex lp rcPda destTok mint vaultPda tokProg cData src amount (AccountView.keyPtr rcfg) bump
  else if src == 1 then
    cpiWithdraw percProg dex rxL rcPda destTok mint vaultPda tokProg mkt amount (AccountView.keyPtr rcfg) bump
    SolanaM.require (← rxWdOk mData (AccountView.dataPtr rxL) mid (← loadU64 cData CfgOff.rxHeldL) true) RErr.rxIm
    log64 EVT_LPWD amount 1 0 0
  else if src == 2 then
    cpiWithdraw percProg dex rxS rcPda destTok mint vaultPda tokProg mkt amount (AccountView.keyPtr rcfg) bump
    SolanaM.require (← rxWdOk mData (AccountView.dataPtr rxS) mid (← loadU64 cData CfgOff.rxHeldS) false) RErr.rxIm
    log64 EVT_LPWD amount 2 0 0
  else
    cpiWithdraw percProg dex lp rcPda destTok mint vaultPda tokProg mkt amount (AccountView.keyPtr rcfg) bump
    -- OI lock on the post-withdraw state
    let lpData := AccountView.dataPtr lp
    let lL ← legLong lpData mid
    let lM ← legPosMag lpData mData mid
    let rxLe ← rxSideEff mData (AccountView.dataPtr rxL) (AccountView.dataPtr rxS) mid true
    let rxSe ← rxSideEff mData (AccountView.dataPtr rxL) (AccountView.dataPtr rxS) mid false
    let rcLraw ← loadU64 cData CfgOff.rcLong
    let rcSraw ← loadU64 cData CfgOff.rcShort
    let w ← wLive mData lL lM rcLraw rcSraw rxLe rxSe
    let c ← freshEquity mData lpData mid
    let nc ← nCap c (← loadU64 cData CfgOff.lambdaBps) (← Market.get_markPrice mData)
    SolanaM.require (w <= nc) RErr.oiLock
    -- v8: nor below what the LP needs to take every covered exit on both sides (`lpCovers`)
    let hc ← lpHead cData mData lpData mid lL lM rcLraw rcSraw rxLe rxSe
    SolanaM.require (hc != 0) RErr.oiLock
    -- v8e: under open holder records on a market that is not RESOLVED / TOMBSTONED, the lock must also hold at the anchor
    -- mark p0 (current W and L*, equity re-marked to p0; 1029); a cfg with no p0 (records opened before v8e) stores this check's
    -- mark; the cfg must be writable either way (else 1029)
    let st ← Market.get_status mData
    if (rcLraw ||| rcSraw) != 0 && st != STATUS_RESOLVED && st != STATUS_TOMBSTONED then
      SolanaM.require (← AccountView.isWritable rcfg) RErr.oiLock
      -- A: the cohort lock at both ends of every live cohort (1029)
      SolanaM.require (← coOk cData mData lpData mid lL lM rcLraw rcSraw rxLe rxSe) RErr.oiLock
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
  let rData := AccountView.dataPtr rec
  SolanaM.require (recShapeOk (← AccountView.dataLen rec) (← loadU8 rData RecOff.version)) RErr.recMismatch
  SolanaM.require ((← loadU32 rData RecOff.magic) == MAGIC_REC) RErr.recMismatch
  requireKeyEq (rData + RecOff.rcfg) (AccountView.keyPtr rcfg) RErr.recMismatch
  requireKeyEq (rData + RecOff.pfl) (AccountView.keyPtr takerPfl) RErr.recMismatch
  let live := (← pubkeyEq (AccountView.ownerPtr takerPfl) (cData + CfgOff.percProg)) &&
    (← AccountView.dataLen takerPfl) == PflOff.size
  let mid ← loadU64 cData CfgOff.marketId
  let pM ← if live then do
      if (← loadU32 (AccountView.dataPtr takerPfl) 0) == MAGIC_PORTFOLIO then
        legRawMag (AccountView.dataPtr takerPfl) mid
      else pure 0
    else pure 0
  let pL ← if pM == 0 then pure false else legLong (AccountView.dataPtr takerPfl) mid
  let rL := (← loadU8 rData RecOff.isLong) == 1
  let rM ← loadU64 rData RecOff.mag
  let nM := if pM == 0 || pL != rL then 0 else if rM < pM then rM else pM
  let nL := rL && nM != 0
  updateAgg cData rL rM nL nM
  -- A: the same change in the record's cohort (a SyncRec never opens)
  coMove cData (← recEpoch rec) rL rM nM
  let l2 ← loadU64 cData CfgOff.rcLong
  let s2 ← loadU64 cData CfgOff.rcShort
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
    -- A: a v2 record (80 B) is upgraded in place to v3 (88 B, epoch 0 = its legacy cohort); the caller tops its lamports up to the
    -- rent minimum of 88 B in the same tx (the runtime refuses a non-rent-exempt result). A v3 record is left as it is.
    if (← AccountView.dataLen rec) == RecOff.size then
      SolanaM.require (← AccountView.isWritable rec) Err.invalidAccountData
      rawStoreU64 (rec + ABI.accDataLenOffset) RecOff.sizeA
      let rData := AccountView.dataPtr rec
      storeU64 rData RecOff.epoch 0
      storeU8 rData RecOff.version REC_VERSION_A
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
    SolanaM.require ((← AccountView.dataLen rec) == RecOff.sizeA) RErr.recMismatch
    recSystemCpi sysProg payer rec cfgKey pflKey progId bump 1
    initRecData rData cfgKey pflKey bump

/-! ### v8 receivers (DESIGN.md §3): creation, Split, Drain -/

/-- rcfg / percProg / dex / rcPda checks shared by ops 12-14; returns the rcPda bump. -/
def checkCommon (rcfg percProg dex rcPda : AccountView) (progId : Ptr) : SolanaM UInt8 := do
  checkCfg rcfg progId
  let cData := AccountView.dataPtr rcfg
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) RErr.progMismatch
  requireKeyEq (AccountView.keyPtr dex) (cData + CfgOff.dex) RErr.bindMismatch
  SolanaM.require (!(← AccountView.isSigner rcPda)) RErr.badPda
  let bump ← loadU8 cData CfgOff.bump
  verifyPda3 TAG_RC (AccountView.keyPtr rcfg) bump progId (AccountView.keyPtr rcPda) RErr.badPda
  return bump

/-- Op 12 `InitReceiver` `[rcfg(W), percProg, dex(W), rx(W, fresh Core portfolio account), rcPda]`, data `[12, side u8 (1 long /
    2 short)]` (anyone, once per side; the caller pays the account's rent): Core Op 5 with owner = rcPda (PDA-signed); the cfg
    records it as RX_L / RX_S. Only this program can sign for it, and only Split (op 13) and Drain (op 14) trade it. Until both
    exist every Trade refuses (1021). -/
def handleInitRx (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 5 && ix.len >= 2) Err.invalidInstructionData
  let percProg ← AccountView.nextCursor rcfg
  let dex      ← AccountView.nextCursor percProg
  let rx       ← AccountView.nextCursor dex
  let rcPda    ← AccountView.nextCursor rx
  requireNonDup rcfg; requireNonDup percProg; requireNonDup dex; requireNonDup rx; requireNonDup rcPda
  let bump ← checkCommon rcfg percProg dex rcPda progId
  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData
  let cData := AccountView.dataPtr rcfg
  let side ← loadU8 ix.ptr 1
  SolanaM.require (side == 1 || side == 2) RErr.badParams
  if side == 1 then
    SolanaM.require (← Core.Kernels.pubkeyIsZero (cData + CfgOff.rxLong)) RErr.rxMismatch
  else
    SolanaM.require (← Core.Kernels.pubkeyIsZero (cData + CfgOff.rxShort)) RErr.rxMismatch
  let key := AccountView.keyPtr rx
  SolanaM.require (!(← pubkeyEq key (cData + CfgOff.lpPfl))) RErr.rxMismatch
  SolanaM.require (!(← pubkeyEq key (cData + CfgOff.rxLong))) RErr.rxMismatch
  SolanaM.require (!(← pubkeyEq key (cData + CfgOff.rxShort))) RErr.rxMismatch
  cpiInitPortfolio percProg dex rx rcPda (AccountView.keyPtr rcfg) bump
  let fData := AccountView.dataPtr rx
  SolanaM.require ((← loadU32 fData 0) == MAGIC_PORTFOLIO) RErr.birthMismatch
  requireKeyEq (fData + PflOff.owner) (AccountView.keyPtr rcPda) RErr.birthMismatch
  if side == 1 then
    pubkeyCopy (cData + CfgOff.rxLong) key
  else
    pubkeyCopy (cData + CfgOff.rxShort) key
  log64 EVT_RXINIT side.toUInt64 0 0 0

/-- Replace the record in `rData` by `(hL ∧ nM ≠ 0, nM)`: the cfg aggregates (`updateAgg`, from the record's stored `(rL, rM)`) and
    the record bytes. Its own function with ≤ 5 arguments (v8, lean-svm 24dcb46 strict replay: a Bool crossing the handler's
    join was rejected, and a packed-argument Unit helper has no replay destination). -/
@[noinline] def writeRec (cData rData : Ptr) (hL : Bool) (nM e : UInt64) : SolanaM Unit := do
  let rL := (← loadU8 rData RecOff.isLong) == 1
  let rM ← loadU64 rData RecOff.mag
  let nL := hL && nM != 0
  updateAgg cData rL rM nL nM
  -- A: the same change in the record's cohort `e` (a Split only reduces, on the record's side)
  coMove cData e rL rM (if nL == rL then nM else 0)
  storeU8  rData RecOff.isLong (if nL then 1 else 0)
  storeU64 rData RecOff.mag nM

/-- Op 13 `Split` `[rcfg(W), percProg, dex(W), mkt(W), lp, rxL(W), rxS(W), rcPda, holderPfl(W), holderOwner(S), holderRec(W)]`,
    data `[13]` (the holder signs): exit cases 3d/3e (`|q − c| = 1`, `exitCase = 5`). The holder hands `j = splitJ q c` (≤ 4)
    atoms of its leg to the receiver on its own side, one Core Op 11 mode-4 fill at mark that Core runs as a mode-2/3 hand-off
    (the receiver is flat or on that side). Only a covered leg (the raw moved ≤ the record), only in that case (else 1038), so a
    receiver never takes more than 4 atoms per exit or anything else; the record shrinks by the raw moved. After it the holder's
    cap is `q' ≤ c − 2` (case 3b, Lemma B) or 0 (3e). Not gated (an exit); the receiver's fee and IM are Core's (107/108),
    covered by the receiver gate (1037) on every open, and the Split itself must leave the receiver covering one more exit
    (1037, post-check): a receiver short of that is topped up by the exiting holder's client (any deposit into it cures). -/
def handleSplit (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 11) Err.invalidInstructionData
  let percProg    ← AccountView.nextCursor rcfg
  let dex         ← AccountView.nextCursor percProg
  let mkt         ← AccountView.nextCursor dex
  let lp          ← AccountView.nextCursor mkt
  let rxL         ← AccountView.nextCursor lp
  let rxS         ← AccountView.nextCursor rxL
  let rcPda       ← AccountView.nextCursor rxS
  let holderPfl   ← AccountView.nextCursor rcPda
  let holderOwner ← AccountView.nextCursor holderPfl
  let holderRec   ← AccountView.nextCursor holderOwner
  requireNonDup rcfg; requireNonDup percProg; requireNonDup dex; requireNonDup mkt; requireNonDup lp
  requireNonDup rxL; requireNonDup rxS; requireNonDup rcPda; requireNonDup holderPfl; requireNonDup holderOwner
  requireNonDup holderRec
  let bump ← checkCommon rcfg percProg dex rcPda progId
  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable holderRec) Err.invalidAccountData
  let cData := AccountView.dataPtr rcfg
  checkBoundMkt mkt cData
  checkLp lp cData
  checkRx rxL rxS cData
  SolanaM.require (← AccountView.isSigner holderOwner) Err.missingRequiredSignature
  requireKeyEq (AccountView.ownerPtr holderPfl) (cData + CfgOff.percProg) RErr.progMismatch
  SolanaM.require ((← AccountView.dataLen holderPfl) == PflOff.size) Err.invalidAccountData
  let cfgKey := AccountView.keyPtr rcfg
  checkRec holderRec cfgKey (AccountView.keyPtr holderPfl) progId
  let rData := AccountView.dataPtr holderRec
  let rL := (← loadU8 rData RecOff.isLong) == 1
  let rM ← loadU64 rData RecOff.mag
  let mData := AccountView.dataPtr mkt
  let tData := AccountView.dataPtr holderPfl
  let lpData := AccountView.dataPtr lp
  let mid ← loadU64 cData CfgOff.marketId
  let hL ← legLong tData mid
  let hR ← legRawMag tData mid
  SolanaM.require (hR != 0) RErr.splitFirst
  let q ← capOn mData tData mid (sideCode hL)
  let lpRL ← legLong lpData mid
  let lpRR ← legRawMag lpData mid
  let lpOpp := lpRR != 0 && lpRL != hL
  let c ← if lpOpp then capOn mData lpData mid (sideCode (!hL)) else pure 0
  SolanaM.require (exitCase lpOpp q c == 5) RErr.splitFirst
  let j := splitJ q c
  -- the raw Core moves (`sideCapAndRedU64` on the holder's side, unchanged by a hand-off) must be covered by the record
  let oiT  ← loadU64 mData (if hL then Market.oiLongOff else Market.oiShortOff)
  let rawT ← loadU64 mData (if hL then Market.rawBasisLongOff else Market.rawBasisShortOff)
  let burn ← simCapRed oiT rawT hR j
  SolanaM.require (burn != 0 && rM != 0 && rL == hL && burn <= rM) RErr.recMismatch
  -- v8b (council r10c #3/#4): with the holder's token accounts, the RC tops the receiver up to its Split need itself (settle debt
  -- included) and keeps the top-up out of lpAuth's reach (`rxHeld`, `rxWdOk`)
  let rxP := if hL then rxL else rxS
  if n >= 15 then
    let holderTok ← AccountView.nextCursor holderRec
    let mint      ← AccountView.nextCursor holderTok
    let vaultPda  ← AccountView.nextCursor mint
    let tokProg   ← AccountView.nextCursor vaultPda
    requireNonDup holderTok; requireNonDup mint; requireNonDup vaultPda; requireNonDup tokProg
    let need ← rxSplitNeed mData (AccountView.dataPtr rxP) mid j hL
    let topUp ← shortfallTo mData (AccountView.dataPtr rxP) mid need
    if topUp > 0 then
      cpiDeposit percProg dex rxP holderOwner holderTok mint vaultPda tokProg topUp
      let hOff := if hL then CfgOff.rxHeldL else CfgOff.rxHeldS
      let held := satAdd (← loadU64 cData hOff) topUp
      storeU64 cData hOff held
      log64 EVT_TOPUP topUp (if hL then 1 else 2) held 0
  let mark ← Market.get_markPrice mData
  -- a long holder sells `j` to RX_L (Core mode 2), a short holder buys `j` back from RX_S (Core mode 3)
  let pA := if hL then rxL else holderPfl
  let oA := if hL then rcPda else holderOwner
  let pB := if hL then holderPfl else rxS
  let oB := if hL then holderOwner else rcPda
  cpiTrade percProg dex mkt pA oA pB oB j mark 0 0 cfgKey bump
  -- self-attack A6: the receiver that took `j` must still cover one more exit (IM(e + RX_ATOMS) + fee, 1037), so an outsider's
  -- Split cannot spend the headroom the gate left for the next holder; a short receiver is cured by any deposit into it
  SolanaM.require (← rxCovers mData (AccountView.dataPtr rxP) mid hL) RErr.rxIm
  -- record: the covered part handed to the receiver leaves it; never more than the live leg
  let taL ← legLong tData mid
  let taR ← legRawMag tData mid
  let r1 := rM - burn
  let nM := if taR == 0 || taL != hL then 0 else if r1 < taR then r1 else taR
  writeRec cData rData hL nM (← recEpoch holderRec)
  log64 EVT_SPLIT j q c burn

/-- Op 14 `Drain` `[rcfg(W), percProg, dex(W), mkt(W), lp(W), rxL(W), rxS(W), rcPda]`, data `[14, side u8 (1 RX_L / 2 RX_S)]`
    (permissionless): moves the receiver's leg into the LP by the same case split as a holder exit (`exitCase`, with the receiver
    as the holder): a hand-off into a flat / same-side LP (case 0), mode 1 against an opposite LP (3), or mode 4 of `c + q2` (4);
    in cases 1 (LP dust: Core ClearDeadLeg first) and 5 (|q − c| = 1), and for a receiver with no leg or a dust leg (Core
    ClearDeadLeg on it, permissionless), nothing is sent (event 167 with 0). Both sides of the fill are rcPda's. The RC
    inventory `s + rx` is unchanged, so W is; a fill the LP takes capital for (cases 0, 4) must leave the LP lock holding (1035).
    No exit depends on it. -/
def handleDrain (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 8 && ix.len >= 2) Err.invalidInstructionData
  let percProg ← AccountView.nextCursor rcfg
  let dex      ← AccountView.nextCursor percProg
  let mkt      ← AccountView.nextCursor dex
  let lp       ← AccountView.nextCursor mkt
  let rxL      ← AccountView.nextCursor lp
  let rxS      ← AccountView.nextCursor rxL
  let rcPda    ← AccountView.nextCursor rxS
  requireNonDup rcfg; requireNonDup percProg; requireNonDup dex; requireNonDup mkt; requireNonDup lp
  requireNonDup rxL; requireNonDup rxS; requireNonDup rcPda
  let bump ← checkCommon rcfg percProg dex rcPda progId
  let cData := AccountView.dataPtr rcfg
  checkBoundMkt mkt cData
  checkLp lp cData
  checkRx rxL rxS cData
  let side ← loadU8 ix.ptr 1
  SolanaM.require (side == 1 || side == 2) RErr.badParams
  let sideW : UInt64 := if side == 1 then 1 else 2  -- = `side.toUInt64` (side ∈ {1, 2}); the strict replay has no u8 widening rule
  let mData := AccountView.dataPtr mkt
  let lpData := AccountView.dataPtr lp
  let xData := AccountView.dataPtr (if side == 1 then rxL else rxS)
  let mid ← loadU64 cData CfgOff.marketId
  let aL ← legLong xData mid
  let aR ← legRawMag xData mid
  let q ← capNz aR mData xData mid (sideCode aL)
  let c ← capOpp mData lpData mid aL
  let ec ← drainEc lpData mid aL q c
  let sim ← stackAlloc 64
  let pL : UInt64 := if aL then 0 else 1
  let pS : UInt64 := if aL then 1 else 0
  let xSide : UInt64 := if aL then 1 else 2
  let qty ← if ec == 0 || ec == 3 then pure q
    else if ec == 4 then do
      simLoad sim mData xData lpData mid
      let ok ← simM1 sim pL pS c
      if ok then pure (c + (← simCap sim 0 xSide)) else pure 0
    else pure 0
  if qty == 0 then
    log64 EVT_DRAIN 0 0 ec sideW
    return ()
  let mark ← Market.get_markPrice mData
  -- the receiver is the taker: a long receiver sells to the LP, a short one buys from it
  let rx := if side == 1 then rxL else rxS
  let pA := if aL then lp else rx
  let pB := if aL then rx else lp
  cpiTrade percProg dex mkt pA rcPda pB rcPda qty mark 0 0 (AccountView.keyPtr rcfg) bump
  if ec != 3 then
    let lL ← legLong lpData mid
    let lM ← legPosMag lpData mData mid
    let rxLe ← rxSideEff mData (AccountView.dataPtr rxL) (AccountView.dataPtr rxS) mid true
    let rxSe ← rxSideEff mData (AccountView.dataPtr rxL) (AccountView.dataPtr rxS) mid false
    SolanaM.require (← lpCovers cData mData lpData mid lL lM (← loadU64 cData CfgOff.rcLong) (← loadU64 cData CfgOff.rcShort)
      rxLe rxSe) RErr.lpLock
    -- v8f: no range check here. A Drain moves a receiver leg (≤ RX_ATOMS + the split, counted in aL / aS) into the LP at the live
    -- mark, as a covered exit does: inside the band it keeps the range lock (`CapitalV8.Range.exit_long` / `exit_short`)
  log64 EVT_DRAIN 1 qty ec sideW

/-- Op 15 `GrowCfg` `[rcfg(W), mkt]` (A, permissionless): a 552 B cfg (v8b..v8f) grows to 720 B in place (realloc; version byte 6
    and every field below 552 unchanged). The caller tops the cfg's lamports up to the rent minimum of 720 B in the same tx (the
    runtime refuses a non-rent-exempt result). Every record open at this point is a v2 record (epoch 0) or a v3 record with epoch 0,
    so the legacy cohort (slot 0, first epoch 0) takes the record sums `rcLong` / `rcShort` and the v8f range `[lo, hi]` (a v8e p0:
    `[p0, p0]`; none stored, a v8c cfg: the live mark, as v8e stored its first p0). The v8e/v8f words @496 / @264 keep only σ and the
    spread. Every other op refuses a 552 B cfg (`checkCfg`). -/
def handleGrowCfg (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 2) Err.invalidInstructionData
  let mkt ← AccountView.nextCursor rcfg
  requireNonDup rcfg; requireNonDup mkt
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr rcfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen rcfg) == CfgOff.size) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData
  let cData := AccountView.dataPtr rcfg
  SolanaM.require ((← loadU32 cData CfgOff.magic) == MAGIC_RCFG) PErr.invalidMagic
  SolanaM.require ((← loadU8 cData CfgOff.version) == CFG_VERSION) Err.invalidAccountData
  checkBoundMkt mkt cData
  let rcL ← loadU64 cData CfgOff.rcLong
  let rcS ← loadU64 cData CfgOff.rcShort
  let wlo ← loadU64 cData CfgOff.padBps
  let whi ← loadU64 cData CfgOff.spreadBps
  let mark ← Market.get_markPrice (AccountView.dataPtr mkt)
  let lo0 := anchorP0 wlo
  let lo := if lo0 == 0 then mark else lo0
  let hi := if lo0 == 0 then mark else rangeHi wlo whi
  rawStoreU64 (rcfg + ABI.accDataLenOffset) CfgOff.sizeA
  zeroWords cData CfgOff.size ((CfgOff.sizeA - CfgOff.size) >>> 3)
  if (rcL ||| rcS) != 0 then
    storeU64 (← coSlot cData 0) CoOff.aL rcL
    storeU64 (← coSlot cData 0) CoOff.aS rcS
    storeU64 (← coSlot cData 0) CoOff.lo lo
    storeU64 (← coSlot cData 0) CoOff.hi hi
  storeU64 cData CfgOff.padBps (wlo &&& PAD_MASK)
  storeU64 cData CfgOff.spreadBps (whi &&& PAD_MASK)
  log64 EVT_GROW rcL rcS lo hi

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
  else if op == 12 then handleInitRx input
  else if op == 13 then handleSplit input
  else if op == 14 then handleDrain input
  else if op == 15 then handleGrowCfg input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

/-! ## Exit theorems over the RC's runtime decisions (v8: `ExitV8.solo_exit_v8` in Companions/RiskControllerExitV8.lean proves
the route over Toly's runtime trade kernels; Companions/RiskControllerV8Link.lean ties `exitCase` / `splitJ` to it) -/

namespace ExitV7

/-- v8 flags: only reduce-only (bit 0) is admitted. -/
theorem flags_admitted : flagsOk 0 = true ∧ flagsOk 1 = true ∧ flagsOk 2 = false ∧ flagsOk 4 = false ∧
    flagsOk 5 = false := by decide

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

/-- So a leg of at least 1000 raw keeps close cap ≥ 1 under any ADL that keeps the floor: Core's `legCloseCap` (K:246,
    `rawB` when `oi ≥ raw`, else `⌊rawB·oi/raw⌋`) is ≥ 1, so an ADL never makes an RC leg Core dust. -/
theorem raw_min_cap_pos (rawB oi raw : Nat) (hraw : 0 < raw) (hfloor : raw ≤ 1000 * oi)
    (hmin : 1000 ≤ rawB) : 1 ≤ (if oi ≥ raw then rawB else rawB * oi / raw) := by
  split
  · omega
  · have := cap_ge_raw_div_1000 rawB oi raw hraw hfloor
    have : 1 ≤ rawB / 1000 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    omega

end ExitV7

/-! ## v7b (r8 narrow round): settled equity, pad floor (kept in v8) -/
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

/-- (v8b, PROD-016) The stress floor: every admitted σ is in [PAD_MIN, PAD_MAX] = [2000, 5000] bps. -/
theorem padOk_bounds (pad : UInt64) (h : padOk pad = true) : 2000 ≤ pad.toNat ∧ pad.toNat ≤ 5000 := by
  unfold padOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  exact ⟨UInt64.le_iff_toNat_le.mp h1, UInt64.le_iff_toNat_le.mp h2⟩

end ExitV7b

end Companions.Variants.Rc8DialsOldPad
