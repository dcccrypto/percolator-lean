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
  - #1 funding was floored every crank, so frequent cranks paid 0: the unpaid amount is carried in `cfg.fundCarry`;
  - #2 `InitRelay` (mode 1) refuses `minFundDt > maxStaleness / 2` (a flat source could otherwise be forced into
    WINDDOWN through Core Op 14 because the keeper is never allowed to refresh in time);
  - #5 the premium is charged as its time-weighted average over the gap under Core's linear decay (never above the
    undecayed premium: `avgPrem_le`).
  Fix round 2 for council `lean-feedrelay-r2` (FAIL 5.6):
  - #1 the carry is now FULL: the floor remainder AND the part Core's per-update cap cut are carried (r2 reset the carry to
    `DEN - 1` when the cap bound, which dropped the excess), netted by sign (an opposite accrual reduces it, never wipes it),
    kept up to `capHold` whole units (Core's cap over the hold window; the exact residual is `fundStep_exact_residual`);
  - #1 the cap gate no longer ends at the creator-chosen `minFundDt`: a crank whose new whole units Core's cap cannot pay is
    held (round 2: until `maxStaleness / 2`; round 3: until `holdDtOf maxStaleness`, below) (`gateRefuses`), so a run of gated
    cranks pays exactly `⌊formula⌋` whatever the cadence (`gatedRun_total`, `fundStep_whole_nonincreasing`), and the heartbeat
    window `[holdDt, maxStaleness]` stays open (`relay_heartbeat_window`). Price-lag trade-off: `gate_hold_price_lag`;
  - #2 `minFundDtOk` requires `1 ≤ minFundDt ≤ maxStaleness / 2`; InitRelay uses it. (Launcher v7/v8 does not call it: its relay
    class checks `minFundDt ∈ [1, 600]` and `2 · minFundDt ≤ maxStaleness`; `minFundDtOk_eq_launcher` proves the shared part equal.)
  Fix round 3 (council `lean-feedrelay-r3` FAIL 5.4 and `lean-ltv-r3` veto #2), cfg version 2:
  - Source IDENTITY, not just owner program: one relay root per program (canonical PDA `["frrt"]`, created by `InitRoot`, which only
    the program's upgrade authority may sign) lists exact source ACCOUNTS. Only the root's `registrar` registers (`RegisterSource`) or
    retires (`RetireSource`, final) them, by the launcher's rule (`Launcher.lean` `handleRegisterFeed`, same 176 B entry layout):
    Pyth = a Full `PriceUpdateV2` at the push-oracle PDA `[shard u16 LE, feed_id]` under the root's push program (a keypair account a
    creator posts and alone refreshes never passes). Round 3 also registered Chainlink (owner@10 + writer@74 snapshot) and Switchboard
    (authority@2056 + feed_hash@2120 snapshot); round 4 removed them (below). `InitRelay` requires its source to be a live entry
    (`cfg.rootIdx`), and `Push` / `Crank` re-check the entry on EVERY call (`checkSourceIdentity`): a retired entry, or a source that
    is re-owned, re-formatted or has another feed id, stops the relay (fail closed: the mark ages exactly as under the guardian's
    halt). Version-1 cfgs are refused (`checkCfg`).
  - capHold=0 band (r3 #1): the hold window is `holdDtOf maxStaleness = maxStaleness − max(1, maxStaleness/8)` (was `/2`), and the
    carry bound is Core's cap over it, so the hold now covers every gap at which Core can pay a unit except the last
    `max(1, maxStaleness/8)` slots, which stay open for the heartbeat (`relay_heartbeat_window`). Exact residual: `capHold_zero_no_pay`.
  - r3 #4: `gatedRun` models every landed crank, gated (`need ≤ cap`) or exempt (the three runtime exemptions, `gateExempt`), from any
    carry (caps may bind): `gatedRun_conserve`, `gatedRun_gated_no_drop`, `gatedRun_gated_pays`, `gatedRun_total`, `gate_land_cases`.
  Fix round 4 (council `lean-feedrelay-r4` FAIL 5.83, 0 vetoes), cfg version unchanged (2):
  - r4 #2 a dt = 1 crank under Core's half clamp (`halved`) is refused before `holdDt` unless Core's `fundCap` pays its new whole
    units (was: exempt when `remBudget = 0` or `remBudget < pCap`, so an every-slot payer dropped funding: 160456 of 179999 paid).
    `halfClamp_gated`; cost: one more slot of price lag at dt = 1 when funding is owed.
  - r4 #3 Pyth push feeds only (`relayAcceptsType`, `notPinnable` 981), like launcher v8: Chainlink and Switchboard cannot be pinned by
    account bytes (Switchboard config and queue, a Chainlink owner swapping and restoring the writer in one transaction).
    `ci/check-identity-rule.sh` fails when the relay and the launcher differ on accepted types, owner pin, the push-PDA rule or the
    entry layout. Consumers (LTV) must drop Switchboard relays and require relay cfg version 2 (STEER note; not this file).
  - r4 #5 the crank gate and the funding split are the pure `gateRefusesU` / `fundSplitU`, called by `handleCrank`, and proved equal to
    the Nat model on the numbers (`gateRefusesU_eq`, `fundSplitU_eq`). `drop_needs_exempt_or_shrunk`: the per-crank bound moves with
    the price, so a gated crank can drop only when the price fell below the carried whole units.
  - Residuals stated, not closed: the `capHold = 0` band (`capHold_zero_iff`; corrected in round 6: Core pays one unit per gap in
    `[G, maxStaleness]`, the relay never holds past `holdDt`, so it collects 0 there; an oracle that waits to `G` can collect it at the risk of
    Op 14 if it misses the last `maxStaleness − G + 1` slots); at rate = cap the hold is the steady
    state (see "price lag at rate = cap" in the spec).
  Fix round 5 (council `lean-feedrelay-r5` FAIL 5.5, 0 vetoes), cfg version 3:
  - r5 #1 (HIGH, funding lost outside the band): the crank that lands after a hold had `remBudget = 0` when the source moved a whole clamp step
    meanwhile, so it paid nothing and, at `rate = cap`, the carry filled and was dropped ($100, -9%/h: 192002 of 342149). The price step now leaves room
    for the funding: the target is pulled back by `reserve = min(pCap, owedWhole, maxAllowed/2)` atoms before Toly's `computeCrankStep` (`reserveOfU`, `reserveTargetU`;
    `reserve_room`, `reserve_pays`, `reserve_pays_exact`: with `2·pCap ≤ maxAllowed` the crank sends exactly `min(owedWhole, pCap)`; `reserve_progress`: the mark always advances at least half the clamp, so no funding cap can freeze it; `reserve_lag_le`: the mark
    lags Core's clamped target by at most `reserve`; `reserve_zero`: a crank that owes nothing is unchanged; `reserveTargetU_dist`: the `UInt64` code
    moves the mark exactly `stepNat`). The hold and the exemptions stay for what they are for; the remBudget exemptions cost no funding any more.
  - r5 #3, #4 (the residual, exactly): `fundRunB_gap_le` / `fundRunB_conserve`: over any run of landed cranks the shortfall against the formula is at most
    `⌊c₀/D⌋ + Σ max(0, need_i − k_i)`, counted per landing; `grow_le_one` / `reserved_landing_grow`: at most 1 unit per landing when the rate is within
    the market's cap; `holdover_count_le`: at most one such landing per `holdDt` slots. `tests/FeedRelayFundingSim.lean` and `e2e/feedrelay-longrun-e2e.ts`
    measure it over thousands of every-slot cranks. The zero regime is restated in units (spec; client `fundingGapSlots`, `fundingRegime`): Core pays a
    unit only for a gap of `G = ⌈DEN/(oldP·maxFund)⌉` slots with budget left, so a source that moves faster than `maxMove/G` per slot collects about 0.
  - r5 #2: `InitRelay` (mode 1) refuses `maxMoveBps < 2` (the launcher's `CANON_MIN_MOVE_BPS`).
  - r5 #5, #6: the accepted-type guard also runs in `readSource` and at the top of Push / Crank (`notPinnable`), `checkSourceIdentity` repeats it, and
    `RELAY_VERSION` is 3 so a cfg an earlier build created is refused. `ci/check-identity-rule.sh` runs the compiled guards (term check) and the
    handlers (native execution) instead of grepping the source (`ci/check-identity-mutants.sh`: 16 of 16 mutants killed at round 5; 19 of 19 at round 9).
  Fix round 6 (council `lean-feedrelay-r6` FAIL 4.5, 1 veto), cfg version unchanged (3):
  - r6 #1 (veto, mark frozen on trends at rate = cap): the reserve left Core's budget ≥ pCap, so the hold refused every crank, price included,
    until `holdDt`. The hold now applies only while the source is LESS than one reserved clamp step from the mark (`trackLim`, G7
    `gate_tracking_lands`), the next slot still fits (`fits`), and Core's cap over the gap is below `HOLD_UNITS_NAT` = 256 units.
    `trk_run_bound` (T1): with an every-slot keeper the mark stays within one clamp step + one slot of source movement of the source.
  - r6 #2 (stated bound broken at launcher-legal maxMove 2-3 / maxStaleness 1500 / cap 1%): `fits` (`2·pCap(dt+1) ≤ maxAllowed`) ends the hold
    before the reserve would be capped, so every landing after a hold pays `min(owedWhole, pCap)` (`fits_next_reserve`, `held_landing_grow`):
    at most one unit unpaid per landing at every term set, relay-side; no launcher cross-term check is needed.
  - r6 #3 ("Core-inherent" inexact): `pCap_zero_below_G` / `pCap_unfundable` state exactly what Core can never pay; the tracking-priority
    zero (the relay lands whenever the mark is one clamp step behind, so a source that leaves that band in fewer than `G` slots pays 0 at
    those landings) is labelled as the relay's choice, not Core's (spec "Funding residual").
  - r6 #4 (flat price near the cap loose): a crank that would neither move the price nor pay a whole unit while funding is owed is refused
    before `holdDt` (G9 `gate_noop_refused`); it only turned Core's floor into carry fraction ($0.13 at the cap: 84.5% → 97.2% in the sim).
    A market that owes nothing (empty, funding off) keeps the `minFundDt` rule (G9b `gate_noop_owes_nothing`).
  - Funding paid per landing is unchanged: `min(owed, Core's fundCap)` with the reserve; only the landings marked tracking / heartbeat /
    fit / ≥ 256 units / capHold = 0 can leave a unit unpaid, at most one each (`tests/FeedRelayFundingSim.lean` checks every landing).
  Fix round 7 (council `lean-feedrelay-r7` FAIL 5.5, 1 veto), cfg version unchanged (3):
  - r7 veto (the r6 freeze returned through the relay EWMA: `smoothSource` stored the EWMA before the gate, a refusal was a failed
    transaction, so the EWMA advanced only on landings, and `trackLim` measured the mark against that frozen blend): a gate refusal is now a
    HOLD, a successful crank without the Core CPI (EVT_HOLD 127). The EWMA it stored persists, at most once per slot (`CfgOff.ewmaTag`, former
    zero padding). With an every-slot keeper the target is therefore Core-alone-with-the-same-EWMA's, whatever the funding does. A crank
    bundled into a user transaction no longer fails it.
  - r7 #2 (G1 against the RAW source): T1R `trk_gate_run_bound` decides every slot with `gateRefuses` itself (funding inputs arbitrary) and
    bounds the mark within `C` (one clamp step) of the target; `ewma_step` on Toly's exact `ewmaBlendU64` (`ewmaBlendU64_eq`) bounds the
    EWMA within `L = ⌈(10⁴ − α)·v/α⌉` of the raw source; T1S `trk_raw_bound`: the mark is within `C + L` of the raw source at every α
    (`trk_raw_bound_alpha0`: `C` at α = 0). LTV's α ∈ [1, 5000] is inside what is proved; `L` is Toly's own smoothing lag.
  - r7 #3 (lossy landings on a trend): G11 `gate_zero_pay_held` holds a crank that would pay nothing while whole units are owed (unless
    tracking-limited or outside the hold), so the zero-pay halved landings that reset Core's gap are gone; G12 `gate_land_before_hold`
    classifies every landing before `holdDt`; T2 `trk_count_bound`: tracking landings × min room ≤ initial distance + the target's
    total variation.
  - r7 #4: G10 `gate_halved_tracking_held`: a dt = 1 crank whose source is a half-clamp room away is held to dt = 2 (Core's full clamp), so
    the halved clamp (`maxMove >>> 1`, odd `maxMove`) does not slow an every-slot relay. (The r7 wording "never slower than a cadence-2
    Core keeper" was false with funding owed, council r8 #2; the exact statement is T1R / T1R-C, fix round 8 below.)
  - r7 #5: the no-op refusal needs `capHold > 0` (G9, G9c: when Core cannot pay a unit within `holdDt`, waiting buys nothing);
    G2b `relay_window_before_launcher_limit`: `holdDt + ms/16 ≤ ms − ms/16`, the launcher's relay mark-age limit.
  Fix round 8 (council `lean-feedrelay-r8` FAIL 6.67, no veto), cfg version unchanged (3):
  - r8 #1 (G6): a crank at `dt = 0` (Core already took an update this slot) is a hold (`crankHoldsU`, L6 `crankHoldsU_eq`, G13
    `crank_same_slot_held`, G14 `crankHolds_pos`): Core's same-slot refusal 126 never fails a transaction that bundles a crank.
  - r8 #2 / #4 (the reserve cost tracking; C was a whole 1% step at mm100): the price side is the pure `pricePlanU` (L5 `pricePlanU_eq`):
    lag budget `lc = min(⌈5 bp⌉, maxAllowed/2)`; reserve 0 beyond `maxAllowed + lc`, else cut to `maxAllowed + lc − dist` (P1
    `plan_post_le`: the mark ends ≤ `lc` behind, or `dist − maxAllowed` beyond); full-clamp hold threshold `min(⌈5 bp⌉, room)`. T1R
    `trk_gate_run_bound`: within `B = max(thr, lc + v)` of the target under `2v ≤` the full clamp (no reserve in the premise); T1R-C
    `trk_gate_run_bound_C`: within one clamp step under a cadence-2 keeper's premise.
  Fix round 9 (council `lean-feedrelay-r9` FAIL 6.8, no veto), cfg version unchanged (3):
  - r9 #1 (ONE hold-distance rule): at `dt ≥ 1` a crank is held only while the target is less than `H = ⌈oldP·5 bp⌉` from the mark
    (`nearU`, L8 `nearU_eq`; `crankHoldsU dt … near …` = `dt = 0 ∨ (near ∧ gateRefusesU …)`, G15 `crankHolds_near`, G15b
    `crankHolds_far_lands`), on EVERY gate path including the dt = 1 halved branch (the r9 code held a dt = 1 crank up to one half clamp
    away: 49 bp at mm100). Stated against Core alone: T1H `trk_hold_dist_bound` (the mark within `H` of the target on every slot while
    the target moves no faster than Core's dt = 1 half clamp) and T1H-C `relay_vs_core_alone` (within `H` of Core alone; under that same
    premise Core alone sits exactly on the target, so T1H-C is T1H restated against Core alone's mark, self-attack SA-2; "within Core
    alone's lag + `H`" for a LAGGING Core alone is TESTED only: sim VS-CORE, e2e `vs-core-alone-h`, V1-V3). T1R is
    restated two-level (`trk_gate_run_bound2`: after a landing / after a hold).
  - r9 #1, the one bounded exception (fix round 9b, `farTrackU`, L10 `farTrackU_eq`): a dt = 1 tracking-limited crank whose target is
    beyond `H + maxFull` is still held (G10: it lands a slot later with Core's full clamp) where that gains speed over Core alone
    and its one held slot costs less than `H`: exactly where `2·maxAllowed < maxFull` and `maxAllowed < H` (`maxAllowed` = Core's floored dt = 1 half clamp; in practice odd maxMove ≤ 11 at almost every price, even maxMove ≤ 10 at about half of prices where the half clamp floors down, and any maxMove at prices so small that flooring dominates, e.g. maxMove 13 at 3000 atoms; self-attack SA-1). It never fires
    under T1H's premise (`gStep_holdDist`); without it a source faster than Core's half clamp that once got `H` ahead was followed at Core
    alone's speed (e2e V1: 717 bp behind, Core alone 766 bp); with it the mark stays within `H + maxFull + 2v` (e2e `far-regime-bound`).
  - r9 #6 (launcher hand-off): the hold horizon is `holdHznOf ms = ms − max(max(1, ms/8), min(ms/2, 300))` (L9 `holdHznOf_eq`, G16
    `hold_tolerance`), so after the longest hold Core's Op 14 window still has `min(ms/2, 300)` slots (slot arithmetic: about 12 s at ms 60, 60 s at ms 300 at 400 ms slots,
    120 s at ms ≥ 600) of source outage before anyone can wind the market down. Cost: markets whose funding gap G exceeds the horizon
    (e.g. cap 1%/8h under $0.048 at ms 300, cap 5 bp/8h under $0.96) are in the stated residual. `holdDtOf` keeps its value (Launcher).
  - r9 #4: a crank on a market that is not ACTIVE (Core Op 14 WINDDOWN, …) is a hold (EVT_HOLD target 0, dt 0, need 0, the status):
    a bundled [crank, close] after a wind-down no longer fails 972. A halted relay still fails its cranks (961).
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
def EVT_HOLD     : UInt64 := 127   -- fix round 7: a held crank (no Core update; the EWMA advanced)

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
  -- fix round 3: source identity (relay root)
  def notRegistrar   : UInt64 := 974 -- RegisterSource / RetireSource not signed by the root's registrar
  def badRoot        : UInt64 := 975 -- not THE relay root / root full / duplicate source / bad index / bad source format
  def notRegistered  : UInt64 := 976 -- the cfg's root entry is not this source (account, owner, type, Pyth feed id)
  def sourceRetired  : UInt64 := 977 -- the source's root entry was retired
  def sourceDrift    : UInt64 := 978 -- the source's controller changed since registration (owner, format, Pyth feed id,
                                      --  Chainlink owner/writer, Switchboard authority/feed_hash)
  def notPushFeed    : UInt64 := 979 -- RegisterSource: a Pyth account that is not the push-oracle PDA of its feed id
  def notUpgradeAuth : UInt64 := 980 -- InitRoot not signed by this program's upgrade authority
  def notPinnable    : UInt64 := 981 -- fix round 4: a Chainlink / Switchboard source (launcher v8: only a Pyth push feed can be pinned)
end RErr

def MAGIC_FRRT : UInt32 := 0x54525246 -- "FRRT" (relay root)
def TAG_FRRT   : UInt32 := 0x74727266 -- "frrt" (root PDA seed)
def RELAY_VERSION : UInt8 := 3        -- cfg version (2 = identity-pinned source, fix round 3; 3 = Pyth-only, fix round 5: r3-era cfgs are refused)
def EVT_ROOT     : UInt64 := 124
def EVT_REGISTER : UInt64 := 125
def EVT_RETIRE   : UInt64 := 126

-- Relay root (`["frrt"]` PDA, one per program): a 192 B header and `ROOT_MAX` entries of 176 B.
namespace RootOff
  def size        : UInt64 := 10_048 -- 192 + 56 * 176 (≤ 10 KiB: one system CPI may create it)
  def magic       : UInt64 := 0   -- u32 "FRRT"
  def version     : UInt64 := 4   -- u8 (1)
  def bump        : UInt64 := 5   -- u8 (canonical bump of ["frrt"])
  def count       : UInt64 := 8   -- u64 (entries in use)
  def registrar   : UInt64 := 16  -- Pubkey (the only key that registers / retires sources; production: protocol Squads vault)
  def pythPushProg : UInt64 := 48 -- Pubkey (Pyth push-oracle program; zero = no Pyth source can be registered)
  def ownerPyth   : UInt64 := 80  -- Pubkey (the one owner a Pyth source may have: the Pyth receiver; zero = Pyth off)
  def ownerChainlink : UInt64 := 112 -- Pubkey (Chainlink store program; zero = Chainlink off)
  def ownerSwitchboard : UInt64 := 144 -- Pubkey (Switchboard on-demand program; zero = Switchboard off)
  def entries     : UInt64 := 192
end RootOff
def ROOT_MAX  : UInt64 := 56
/-- Rent-exempt minimum of the root: `(128 + size) · 3480 · 2` lamports (Rent::default). -/
def ROOT_RENT : UInt64 := 70_824_960

-- One registered source (same layout and meaning as `Launcher.EntOff`, launcher v8; checked by ci/check-identity-rule).
namespace EntOff
  def size        : UInt64 := 176
  def feedAccount : UInt64 := 0   -- Pubkey (the exact source account)
  def feedOwner   : UInt64 := 32  -- Pubkey (its owner program at registration = the root's owner for its type)
  def feedId      : UInt64 := 64  -- [u8;32] (Pyth feed id; zero otherwise)
  def ctl1        : UInt64 := 96  -- Pubkey (Chainlink owner / Switchboard authority; zero for Pyth)
  def ctl2        : UInt64 := 128 -- [u8;32] (Chainlink writer / Switchboard feed_hash; zero for Pyth)
  def feedType    : UInt64 := 160 -- u8 (OracleAdapter enum: 1 Pyth V2, 2 Chainlink, 3 Switchboard)
  def status      : UInt64 := 161 -- u8 (1 = live, 2 = retired; retired is final)
  def shard       : UInt64 := 162 -- u16 (Pyth push-oracle shard)
  def regSlot     : UInt64 := 168 -- u64
end EntOff

/-- Controller fields read for the identity snapshot (Launcher `CL_OWNER`/`CL_WRITER`/`SB_AUTHORITY`/`SB_FEEDHASH`; unreachable since round 4: only Pyth is registered). -/
def CL_OWNER     : UInt64 := 10
def CL_WRITER    : UInt64 := 74
def SB_AUTHORITY : UInt64 := 2056
def SB_FEEDHASH  : UInt64 := 2120

/-! ### Exact byte offsets: `RelayCfg` (352 B) and the `InitRelay` instruction data -/

namespace CfgOff
  def size          : UInt64 := 352
  def magic         : UInt64 := 0   -- u32 "FRLY"
  def version       : UInt64 := 4   -- u8 (`RELAY_VERSION` = 2; version-1 cfgs are refused)
  def sourceType    : UInt64 := 5   -- u8 (OracleAdapter feed type: 1 Pyth V2, 2 Chainlink, 3 Switchboard)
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
  def rootIdx       : UInt64 := 346 -- u8 (v2: index of the source's entry in the relay root)
  def ewmaTag       : UInt64 := 348 -- u32 (fix round 7: low 32 bits of `slot + 1` of the slot whose crank last blended the EWMA; 0 = none.
                                    --  Was zero padding, so a cfg created by an earlier v3 build starts untagged; no version change)
end CfgOff

-- `InitRelay` instruction data (96 B; v2 adds `rootIdx`).
namespace InitIx
  def size          : UInt64 := 96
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
  def rootIdx       : UInt64 := 88  -- u8 (v2)
end InitIx

theorem relay_layout_sizes_valid :
    CfgOff.cumFundE6 + 8 ≤ CfgOff.size ∧ CfgOff.size % 8 == 0 ∧
    CfgOff.fundCarry = CfgOff.cumFundE6 + 8 ∧ CfgOff.carrySign = CfgOff.fundCarry + 8 ∧
    CfgOff.carrySign + 1 ≤ CfgOff.rootIdx ∧ CfgOff.rootIdx + 1 ≤ CfgOff.size ∧
    CfgOff.pdaBump + 1 ≤ CfgOff.ewmaAlphaBps ∧
    CfgOff.marketId + 8 ≤ CfgOff.pdaBump ∧
    InitIx.minFundDt + 8 = InitIx.rootIdx ∧ InitIx.rootIdx + 1 ≤ InitIx.size ∧ ROOT_MAX ≤ 255 ∧
    RootOff.entries + ROOT_MAX * EntOff.size = RootOff.size ∧ RootOff.size ≤ 10_240 ∧
    RootOff.ownerSwitchboard + 32 ≤ RootOff.entries ∧ EntOff.regSlot + 8 = EntOff.size ∧
    ROOT_RENT = (128 + RootOff.size) * 6960 ∧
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

`Nat` models of what `handleCrank` does with the unpaid funding (full carry, fix round 2), the crank gate and the decayed
premium. Same status as the models above: kernel-checked on `Nat`; the runtime link is by structure (and the exact-split
theorems `carry_split_eq` / `pair_sub_eq` for the places the `UInt64` code keeps amounts as `(whole, frac)` pairs), and the
e2e rows FR-K*/FR-CAD*/FR-C2/FR-L1 compare the runtime with the same formulas written independently in TS. -/

/-- Funding carry denominator `POS_SCALE * SLOTS_PER_8H` (= Core's `fundE6` scale): the carry is a numerator over it. -/
def FUND_DEN_NAT : Nat := POS_SCALE_NAT * SLOTS_8H_NAT

theorem fund_den_eq : FUND_DEN_NAT = 72_000_000_000 := by decide

/-- Signed amounts are `(longsPay, magnitude)`; `sgnAmt` is the integer value (longs pay = positive). -/
def sgnAmt (longsPay : Bool) (x : Nat) : Int := if longsPay then (x : Int) else -(x : Int)

/-- Net the carried amount `(cd, c)` with this crank's accrual `(ad, a)` (fix round 2: an opposite-direction accrual
    reduces the carry, it never wipes it). -/
def netOwed (cd : Bool) (c : Nat) (ad : Bool) (a : Nat) : Bool × Nat :=
  if cd = ad then (ad, c + a) else if a ≤ c then (cd, c - a) else (ad, a - c)

/-- **N1 (`netOwed_exact`)**: netting is exact on signed values: owed = carry + accrual, nothing created or dropped. -/
theorem netOwed_exact (cd ad : Bool) (c a : Nat) :
    sgnAmt (netOwed cd c ad a).1 (netOwed cd c ad a).2 = sgnAmt cd c + sgnAmt ad a := by
  unfold netOwed sgnAmt
  by_cases h : a ≤ c <;> cases cd <;> cases ad <;> simp [h] <;> omega

/-- One funding step with the FULL carry (fix round 2). `o` = owed numerator (carry netted with this crank's accrual),
    `capCore` = Core's `fundCap`, `bound` = largest number of whole units kept in the carry. Pays
    `min(⌊o/DEN⌋, capCore)` and carries ALL the rest (the floor remainder and the part Core's cap cut), keeping at most
    `bound` whole units. -/
def fundStep (o capCore bound : Nat) : Nat × Nat :=
  let p := min (o / FUND_DEN_NAT) capCore
  let rest := o - p * FUND_DEN_NAT
  (p, if rest / FUND_DEN_NAT ≤ bound then rest else bound * FUND_DEN_NAT + rest % FUND_DEN_NAT)

/-- **K1 (`fundStep_le_cap`)**: never pays more than Core's `fundCap`, so Core cannot reject a relay update for funding. -/
theorem fundStep_le_cap (o capCore bound : Nat) : (fundStep o capCore bound).1 ≤ capCore := by
  simp only [fundStep]; exact Nat.min_le_right _ _

/-- **K2 (`fundStep_carry_lt`)**: the carry stays below `bound + 1` whole units (u64-safe for `bound ≤ 2^27`). -/
theorem fundStep_carry_lt (o capCore bound : Nat) :
    (fundStep o capCore bound).2 < (bound + 1) * FUND_DEN_NAT := by
  simp only [fundStep]; rw [fund_den_eq]; split <;> omega

/-- **K3 (`fundStep_exact_residual`)**: the exact residual. Paid + carried + dropped = owed, where the only drop is the whole
    units above `bound` (`(rest/DEN - bound)·DEN`, zero when the carry is under its bound). -/
theorem fundStep_exact_residual (o capCore bound : Nat) :
    (fundStep o capCore bound).1 * FUND_DEN_NAT + (fundStep o capCore bound).2 +
      ((o - (fundStep o capCore bound).1 * FUND_DEN_NAT) / FUND_DEN_NAT - bound) * FUND_DEN_NAT = o := by
  simp only [fundStep]; rw [fund_den_eq]
  have hp : min (o / 72000000000) capCore ≤ o / 72000000000 := Nat.min_le_left _ _
  generalize min (o / 72000000000) capCore = p at *
  split <;> omega

/-- **K4 (`fundStep_binding_cap_carries`)**: the binding-cap case (council r2 #1/#5). When Core's cap is below what is owed,
    the relay pays exactly the cap and carries ALL of the excess (nothing is lost while the carry is under its bound).
    The r2 code reset the carry to `DEN - 1` here. -/
theorem fundStep_binding_cap_carries (o capCore bound : Nat) (hb : capCore < o / FUND_DEN_NAT)
    (hk : (o - capCore * FUND_DEN_NAT) / FUND_DEN_NAT ≤ bound) :
    (fundStep o capCore bound).1 = capCore ∧
    (fundStep o capCore bound).1 * FUND_DEN_NAT + (fundStep o capCore bound).2 = o := by
  have hm : min (o / FUND_DEN_NAT) capCore = capCore := Nat.min_eq_right (Nat.le_of_lt hb)
  simp only [fundStep, hm, hk, ↓reduceIte]; rw [fund_den_eq] at *
  refine ⟨by simp, ?_⟩; omega

/-- **K5 (`fundStep_cap_slack`)**: when Core's cap covers the owed whole units, everything whole is paid and the carry
    is the remainder (< 1 unit). -/
theorem fundStep_cap_slack (o capCore bound : Nat) (h : o / FUND_DEN_NAT ≤ capCore) :
    (fundStep o capCore bound).1 = o / FUND_DEN_NAT ∧ (fundStep o capCore bound).2 = o % FUND_DEN_NAT := by
  have hm : min (o / FUND_DEN_NAT) capCore = o / FUND_DEN_NAT := Nat.min_eq_left h
  simp only [fundStep, hm]; rw [fund_den_eq] at *
  have h1 : (o - o / 72000000000 * 72000000000) / 72000000000 = 0 := by omega
  simp only [h1, Nat.zero_le, ↓reduceIte]
  refine ⟨by simp, ?_⟩; omega

/-- **K6 (`fundStep_whole_nonincreasing`)**: if Core's cap covers the NEW whole units of this crank
    (`need = ⌊o/DEN⌋ - ⌊c/DEN⌋`, `c` = carry in), the carry's whole units do not grow. This is the property the crank gate
    enforces for every crank it lets through that is not exempt (`gate_landed_pays_need`, `gate_land_cases`), so frequent
    cranks cannot defer funding outside the exemptions (`gateExempt`; the stated residual band is `capHold_zero_iff`). -/
theorem fundStep_whole_nonincreasing (o c capCore bound : Nat)
    (hn : o / FUND_DEN_NAT - c / FUND_DEN_NAT ≤ capCore) :
    (fundStep o capCore bound).2 / FUND_DEN_NAT ≤ c / FUND_DEN_NAT := by
  simp only [fundStep]; rw [fund_den_eq] at *
  have hp1 : min (o / 72000000000) capCore ≤ o / 72000000000 := Nat.min_le_left _ _
  have hp2 : o / 72000000000 - c / 72000000000 ≤ min (o / 72000000000) capCore := by omega
  generalize min (o / 72000000000) capCore = p at *
  split <;> omega

/-- Total paid and final carry of a run of cranks with accruals `l` starting from carry `c` (cap never binding). -/
def fundRun (c : Nat) : List Nat → Nat × Nat
  | [] => (0, c)
  | a :: tl => ((c + a) / FUND_DEN_NAT + (fundRun ((c + a) % FUND_DEN_NAT) tl).1, (fundRun ((c + a) % FUND_DEN_NAT) tl).2)

/-- **K7 (`fundRun_total`)**: for any sequence of cranks, total paid = `⌊(c + Σ accr) / DEN⌋` and the final carry is the
    remainder, when Core's cap never binds. -/
theorem fundRun_total (l : List Nat) : ∀ c : Nat, c < FUND_DEN_NAT →
    fundRun c l = ((c + l.sum) / FUND_DEN_NAT, (c + l.sum) % FUND_DEN_NAT) := by
  induction l with
  | nil => intro c hc; rw [fund_den_eq] at *; simp [fundRun]; omega
  | cons a tl ih =>
    intro c hc
    have h1 : (c + a) % FUND_DEN_NAT < FUND_DEN_NAT := by rw [fund_den_eq]; omega
    simp only [fundRun, ih _ h1, List.sum_cons]
    rw [fund_den_eq]; ext <;> simp <;> omega

/-- **K8 (`fundRun_frequency_independent`)**: cranking every slot or in one chunk pays the same total (cap not binding). -/
theorem fundRun_frequency_independent (l : List Nat) (c : Nat) (hc : c < FUND_DEN_NAT) :
    (fundRun c l).1 = (fundRun c [l.sum]).1 := by
  rw [fundRun_total l c hc, fundRun_total [l.sum] c hc]; simp

/-- Whole units one step DROPS: the owed whole units left above `bound` after paying (0 while the carry is under its bound). -/
def dropOf (o capCore bound : Nat) : Nat := (o - (fundStep o capCore bound).1 * FUND_DEN_NAT) / FUND_DEN_NAT - bound

/-- **K3' (`fundStep_conserve`)**: per step, paid + carried + dropped = owed (K3 with `dropOf`). -/
theorem fundStep_conserve (o k bound : Nat) :
    (fundStep o k bound).1 * FUND_DEN_NAT + (fundStep o k bound).2 + dropOf o k bound * FUND_DEN_NAT = o :=
  fundStep_exact_residual o k bound

/-- **K2' (`fundStep_carry_whole_le`)**: after any step the carry holds at most `bound` whole units (so every crank, gated or
    exempt, leaves the next one's carry within its bound). -/
theorem fundStep_carry_whole_le (o k bound : Nat) : (fundStep o k bound).2 / FUND_DEN_NAT ≤ bound := by
  have h := fundStep_carry_lt o k bound
  rw [fund_den_eq] at *; omega

/-- **K6' (`fundStep_gated`)**: a GATED crank (Core's cap covers its new whole units, `need ≤ k`), from a carry within its bound,
    drops nothing and does not grow the carry's whole units, whether or not Core's cap binds (the carry may already hold whole
    units, so `⌊(c+a)/DEN⌋ > k` is allowed). -/
theorem fundStep_gated (c a k bound : Nat) (hn : (c + a) / FUND_DEN_NAT - c / FUND_DEN_NAT ≤ k)
    (hb : c / FUND_DEN_NAT ≤ bound) :
    dropOf (c + a) k bound = 0 ∧ (fundStep (c + a) k bound).2 / FUND_DEN_NAT ≤ c / FUND_DEN_NAT := by
  simp only [dropOf, fundStep]; rw [fund_den_eq] at *
  have hp1 : min ((c + a) / 72000000000) k ≤ (c + a) / 72000000000 := Nat.min_le_left _ _
  have hp2 : (c + a) / 72000000000 - c / 72000000000 ≤ min ((c + a) / 72000000000) k := by omega
  generalize min ((c + a) / 72000000000) k = p at *
  constructor
  · omega
  · split <;> omega

/-- **K14 (`drop_needs_exempt`)**: a crank that drops whole units cannot have been gated: only an EXEMPT crank (see `gateExempt`)
    can drop, and only the units above `bound`. -/
theorem drop_needs_exempt (c a k bound : Nat) (hb : c / FUND_DEN_NAT ≤ bound) (hd : 0 < dropOf (c + a) k bound) :
    ¬ ((c + a) / FUND_DEN_NAT - c / FUND_DEN_NAT ≤ k) := fun hn => by
  have := (fundStep_gated c a k bound hn hb).1; omega

/-- **K14' (`drop_needs_exempt_or_shrunk`, council r4 #5)**: at runtime the bound is per crank (`carryMaxW` = Core's cap over the hold
    window at THIS crank's price). A crank that drops whole units is either exempt, or the bound had fallen below the carried
    whole units (the price fell): a gated crank from a carry within its bound never drops (`drop_needs_exempt`). -/
theorem drop_needs_exempt_or_shrunk (c a k bound : Nat) (hd : 0 < dropOf (c + a) k bound) :
    ¬ ((c + a) / FUND_DEN_NAT - c / FUND_DEN_NAT ≤ k) ∨ bound < c / FUND_DEN_NAT := by
  by_cases hb : c / FUND_DEN_NAT ≤ bound
  · left; exact drop_needs_exempt c a k bound hb hd
  · right; omega

/-- Fix round 6 (council r6 #1, #2): the hold may keep a crank only while holding still buys funding at a negligible price lag. It never holds
    while Core's per-update cap over this gap already reaches `HOLD_UNITS_NAT` whole units (a landing then loses at most 1 unit in 256). -/
def HOLD_UNITS_NAT : Nat := 256

/-- The runtime gate's exemptions from the cap hold (fix round 3, council r3 #4): the hold has run out (`holdDt ≤ dt`), the price
    step is the tighter limit (`remBudget = 0` or `remBudget < pCap`), or Core cannot pay one unit even over the whole hold window
    (`capHold = 0`). Fix round 4: not for a halved dt = 1 crank (`halfClamp_gated`). Fix round 6 (council r6): also exempt are a crank
    whose source is at least one reserved clamp step from the mark (`trackLim`: the price is never held for funding), a crank after which
    holding one more slot would push Core's cap past half the move budget (`fits = false`: the next landing's reserve would be capped), and
    a crank whose gap already lets Core pay `HOLD_UNITS_NAT` units. -/
def gateExempt (dt holdDt pCap remBudget capHold : Nat) (trackLim fits : Bool) : Bool :=
  decide (holdDt ≤ dt) || decide (remBudget = 0) || decide (remBudget < pCap) || decide (capHold = 0) ||
  trackLim || !fits || decide (HOLD_UNITS_NAT ≤ pCap)

/-- A run of LANDED cranks, each `(accrual, Core's fundCap, exempt)`, from carry `c` (which may hold whole units; caps may bind).
    A crank lands if it is exempt or Core's cap covers its new whole units (`need`); any other crank is refused (`none`). Returns
    `(paid, final carry, dropped whole units)`. With `gate_land_cases`, every crank the runtime gate lets through is one of these. -/
def gatedRun (bound c : Nat) : List (Nat × Nat × Bool) → Option (Nat × Nat × Nat)
  | [] => some (0, c, 0)
  | (a, k, ex) :: tl =>
    if ex = true ∨ (c + a) / FUND_DEN_NAT - c / FUND_DEN_NAT ≤ k then
      match gatedRun bound (fundStep (c + a) k bound).2 tl with
      | some r => some ((fundStep (c + a) k bound).1 + r.1, r.2.1, dropOf (c + a) k bound + r.2.2)
      | none => none
    else none

/-- **K9a (`gatedRun_conserve`)**: for ANY run of landed cranks (gated or exempt, binding caps, any start carry), funding is conserved
    exactly: `paid·DEN + final carry + dropped·DEN = c + Σ accruals`. -/
theorem gatedRun_conserve (bound : Nat) (l : List (Nat × Nat × Bool)) : ∀ c P r D : Nat,
    gatedRun bound c l = some (P, r, D) → P * FUND_DEN_NAT + r + D * FUND_DEN_NAT = c + (l.map Prod.fst).sum := by
  induction l with
  | nil =>
    intro c P r D h; simp only [gatedRun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | cons x tl ih =>
    obtain ⟨a, k, ex⟩ := x
    intro c P r D h
    unfold gatedRun at h
    split at h
    · split at h
      · rename_i r' hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨r1, r2, r3⟩ := r'
        have h1 := ih _ r1 r2 r3 hr
        have h2 := fundStep_conserve (c + a) k bound
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [List.map_cons, List.sum_cons, Nat.add_mul] at h1 h2 ⊢
        omega
      · simp at h
    · simp at h

/-- **K9b (`gatedRun_gated_no_drop`)**: a run with NO exempt crank (every crank gated), from a carry within its bound, drops nothing
    and never grows the carry's whole units, even where Core's cap binds. -/
theorem gatedRun_gated_no_drop (bound : Nat) (l : List (Nat × Nat × Bool)) : ∀ c P r D : Nat,
    (∀ x ∈ l, x.2.2 = false) → c / FUND_DEN_NAT ≤ bound → gatedRun bound c l = some (P, r, D) →
    D = 0 ∧ r / FUND_DEN_NAT ≤ c / FUND_DEN_NAT := by
  induction l with
  | nil =>
    intro c P r D _ _ h; simp only [gatedRun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | cons x tl ih =>
    obtain ⟨a, k, ex⟩ := x
    intro c P r D hex hb h
    have hx : ex = false := hex (a, k, ex) (List.mem_cons_self ..)
    unfold gatedRun at h
    split at h
    · rename_i hg
      have hn : (c + a) / FUND_DEN_NAT - c / FUND_DEN_NAT ≤ k := by
        rcases hg with h' | h'
        · rw [hx] at h'; exact absurd h' (by decide)
        · exact h'
      have hs := fundStep_gated c a k bound hn hb
      split at h
      · rename_i r' hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨r1, r2, r3⟩ := r'
        have hi := ih _ r1 r2 r3 (fun y hy => hex y (List.mem_cons_of_mem _ hy)) (Nat.le_trans hs.2 hb) hr
        obtain ⟨_, rfl, rfl⟩ := h
        exact ⟨by simp [hs.1, hi.1], Nat.le_trans hi.2 hs.2⟩
      · simp at h
    · simp at h

/-- **K9c (`gatedRun_gated_pays`)**: the binding-cap theorem for runs (council r2 #1/#5, r3 #4). Whatever the cadence and whatever
    Core's caps (binding or not), a run of gated cranks from a carry within its bound pays `⌊(c + Σ accr)/DEN⌋` minus the final carry's
    whole units, which never exceed the start carry's: frequent cranking cannot lower funding below the formula minus the carry in. -/
theorem gatedRun_gated_pays (bound : Nat) (l : List (Nat × Nat × Bool)) (c P r D : Nat)
    (hex : ∀ x ∈ l, x.2.2 = false) (hb : c / FUND_DEN_NAT ≤ bound) (h : gatedRun bound c l = some (P, r, D)) :
    D = 0 ∧ P + r / FUND_DEN_NAT = (c + (l.map Prod.fst).sum) / FUND_DEN_NAT ∧
      (c + (l.map Prod.fst).sum) / FUND_DEN_NAT - c / FUND_DEN_NAT ≤ P := by
  have h1 := gatedRun_conserve bound l c P r D h
  obtain ⟨hD, hr⟩ := gatedRun_gated_no_drop bound l c P r D hex hb h
  subst hD
  rw [fund_den_eq] at *
  refine ⟨rfl, ?_, ?_⟩ <;> omega

/-- **K9 (`gatedRun_total`)**: from a carry below one unit, a run of gated cranks pays EXACTLY `⌊(c + Σ accr)/DEN⌋`, keeps the
    remainder, drops nothing (caps may bind on any crank). -/
theorem gatedRun_total (bound : Nat) (l : List (Nat × Nat × Bool)) (c P r D : Nat) (hc : c < FUND_DEN_NAT)
    (hex : ∀ x ∈ l, x.2.2 = false) (h : gatedRun bound c l = some (P, r, D)) :
    P = (c + (l.map Prod.fst).sum) / FUND_DEN_NAT ∧ r = (c + (l.map Prod.fst).sum) % FUND_DEN_NAT ∧ D = 0 := by
  have hb : c / FUND_DEN_NAT ≤ bound := by rw [fund_den_eq] at *; omega
  have h1 := gatedRun_conserve bound l c P r D h
  obtain ⟨hD, hr⟩ := gatedRun_gated_no_drop bound l c P r D hex hb h
  subst hD
  rw [fund_den_eq] at *
  refine ⟨?_, ?_, rfl⟩ <;> omega

/-- **K9d (`gatedRun_drop_bound`)**: with exempt cranks too, whatever was not paid or dropped is still in the carry, and the final
    carry holds at most `bound` whole units (Core's cap over the hold window): `paid ≥ ⌊(c+Σa)/DEN⌋ − bound − dropped`. Drops happen
    only on exempt cranks (`drop_needs_exempt`). -/
theorem gatedRun_drop_bound (bound : Nat) (l : List (Nat × Nat × Bool)) (c P r D : Nat) (hb : c / FUND_DEN_NAT ≤ bound)
    (h : gatedRun bound c l = some (P, r, D)) :
    r / FUND_DEN_NAT ≤ bound ∧ (c + (l.map Prod.fst).sum) / FUND_DEN_NAT ≤ P + bound + D := by
  have h1 := gatedRun_conserve bound l c P r D h
  have hr : r / FUND_DEN_NAT ≤ bound := by
    cases l with
    | nil => simp only [gatedRun, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl, _⟩ := h; exact hb
    | cons x tl =>
      -- the final carry is some step's output carry
      have key : ∀ (l : List (Nat × Nat × Bool)) (c P r D : Nat), l ≠ [] → gatedRun bound c l = some (P, r, D) →
          r / FUND_DEN_NAT ≤ bound := by
        intro l
        induction l with
        | nil => intro _ _ _ _ hne; exact absurd rfl hne
        | cons y tl' ih =>
          obtain ⟨a, k, ex⟩ := y
          intro c P r D _ h
          unfold gatedRun at h
          split at h
          · split at h
            · rename_i r' hr'
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨r1, r2, r3⟩ := r'
              obtain ⟨_, rfl, _⟩ := h
              cases tl' with
              | nil => simp only [gatedRun, Option.some.injEq, Prod.mk.injEq] at hr'; obtain ⟨_, rfl, _⟩ := hr'
                       exact fundStep_carry_whole_le _ _ _
              | cons z tl'' => exact ih _ r1 r2 r3 (by simp) hr'
            · simp at h
          · simp at h
      exact key (x :: tl) c P r D (by simp) h
  refine ⟨hr, ?_⟩
  rw [fund_den_eq] at *; omega

/-- The same run with no gate and no bound (every crank lands, Core's cap may bind): paid and carried. -/
def cappedRun (c : Nat) : List (Nat × Nat) → Nat × Nat
  | [] => (0, c)
  | (a, k) :: tl =>
    let p := min ((c + a) / FUND_DEN_NAT) k
    ((p + (cappedRun (c + a - p * FUND_DEN_NAT) tl).1), (cappedRun (c + a - p * FUND_DEN_NAT) tl).2)

/-- **K10 (`cappedRun_conserve`)**: with the full carry, binding caps defer funding but never lose it:
    `paid · DEN + carry = c + Σ accr` for ANY caps. So cumulative funding matches the formula as soon as some crank's cap
    covers the carry (K5). -/
theorem cappedRun_conserve (l : List (Nat × Nat)) : ∀ c : Nat,
    (cappedRun c l).1 * FUND_DEN_NAT + (cappedRun c l).2 = c + (l.map Prod.fst).sum := by
  induction l with
  | nil => intro c; simp [cappedRun]
  | cons x tl ih =>
    obtain ⟨a, k⟩ := x
    intro c
    simp only [cappedRun, List.map_cons, List.sum_cons]
    have := ih (c + a - min ((c + a) / FUND_DEN_NAT) k * FUND_DEN_NAT)
    have hp : min ((c + a) / FUND_DEN_NAT) k ≤ (c + a) / FUND_DEN_NAT := Nat.min_le_left _ _
    have hq : min ((c + a) / FUND_DEN_NAT) k * FUND_DEN_NAT ≤ c + a :=
      Nat.le_trans (Nat.mul_le_mul_right _ hp) (Nat.div_mul_le_self _ _)
    generalize min ((c + a) / FUND_DEN_NAT) k = p at *
    rw [Nat.add_mul]; generalize p * FUND_DEN_NAT = q at *; omega

/-- **K11 (`carry_split_eq`)**: the runtime splits the accrual `a = oldP · X` with `whole0 = ⌊a/DEN⌋` and the exact wrapping
    remainder `a - whole0·DEN`, then folds in the carry's fractional part with one conditional subtraction. -/
theorem carry_split_eq (a c : Nat) (hc : c < FUND_DEN_NAT) :
    a / FUND_DEN_NAT + (if c + (a - a / FUND_DEN_NAT * FUND_DEN_NAT) ≥ FUND_DEN_NAT then 1 else 0) = (c + a) / FUND_DEN_NAT ∧
    c + (a - a / FUND_DEN_NAT * FUND_DEN_NAT) - (if c + (a - a / FUND_DEN_NAT * FUND_DEN_NAT) ≥ FUND_DEN_NAT then 1 else 0) * FUND_DEN_NAT
      = (c + a) % FUND_DEN_NAT := by
  rw [fund_den_eq] at *; split <;> constructor <;> omega

/-- **K12 (`pair_sub_eq`)**: the runtime subtracts two amounts kept as `(whole, frac)` pairs (`frac < DEN`) with one borrow.
    The result is the pair of the exact difference (used for the opposite-direction netting). -/
theorem pair_sub_eq (hW hF lW lF : Nat) (hh : hF < FUND_DEN_NAT) (hl : lF < FUND_DEN_NAT)
    (hge : lW * FUND_DEN_NAT + lF ≤ hW * FUND_DEN_NAT + hF) :
    (if lF ≤ hF then (hW - lW) * FUND_DEN_NAT + (hF - lF) else (hW - lW - 1) * FUND_DEN_NAT + (hF + FUND_DEN_NAT - lF))
      = (hW * FUND_DEN_NAT + hF) - (lW * FUND_DEN_NAT + lF) := by
  rw [fund_den_eq] at *; split
  · rw [Nat.sub_mul]; omega
  · rw [Nat.sub_mul, Nat.sub_mul]; omega

/-- **K13 (`carry_exceeds_core_cap_by_one`)**: with a rate within the market's own cap (accrual ≤ the raw Core bound `b`), a
    carry below one unit adds at most ONE unit above Core's per-update cap `⌊b/DEN⌋`: the gate's `need` is at most `pCap + 1`. -/
theorem carry_exceeds_core_cap_by_one (owed a b : Nat) (ho : owed < FUND_DEN_NAT) (hab : a ≤ b) :
    (owed + a) / FUND_DEN_NAT ≤ b / FUND_DEN_NAT + 1 := by
  rw [fund_den_eq] at *; omega

/-! #### The exact funding residual (fix round 5, council r5 #3, #4)

A landed crank sends `p = min(⌊o/DEN⌋, k)` whole units (`k` = Core's `fundCap` at that crank, `o = c + a` the owed numerator) and keeps the
rest up to its bound `b` (`carryMaxW`, which moves with the price). Whatever the gate, exemptions, binding caps, cadence or price
path, the total shortfall against the formula `⌊(c + Σ a)/DEN⌋` is counted PER LANDING by the whole units Core's cap did not cover:
`growOf c a k = max(0, need − k)` with `need = ⌊(c+a)/DEN⌋ − ⌊c/DEN⌋`. `fundRunB_gap_le` is the stated residual; `grow_le_one` and
`reserved_landing_grow` bound each landing by 1 when the rate is within the market's own cap, and `holdover_count_le` bounds the number of
landings that can be left unpaid by the hold window. -/

/-- Whole units this landing adds beyond what Core's cap `k` covers: `max(0, need − k)`, `need = ⌊(c+a)/DEN⌋ − ⌊c/DEN⌋`. -/
def growOf (c a k : Nat) : Nat := (c + a) / FUND_DEN_NAT - c / FUND_DEN_NAT - k

theorem fundStep_keep_drop_le (c a k b : Nat) :
    dropOf (c + a) k b + (fundStep (c + a) k b).2 / FUND_DEN_NAT ≤ c / FUND_DEN_NAT + growOf c a k := by
  simp only [dropOf, fundStep, growOf]; rw [fund_den_eq]
  have hp : min ((c + a) / 72000000000) k ≤ (c + a) / 72000000000 := Nat.min_le_left _ _
  have hq : min ((c + a) / 72000000000) k ≤ k := Nat.min_le_right _ _
  have hm : min ((c + a) / 72000000000) k = (c + a) / 72000000000 ∨ min ((c + a) / 72000000000) k = k := by
    simp only [Nat.min_def]; split <;> simp
  generalize min ((c + a) / 72000000000) k = p at *
  split <;> omega

def fundRunB (c : Nat) : List (Nat × Nat × Nat) → Nat × Nat × Nat × Nat
  | [] => (0, c, 0, 0)
  | (a, k, b) :: tl =>
    let r := fundRunB (fundStep (c + a) k b).2 tl
    ((fundStep (c + a) k b).1 + r.1, r.2.1, dropOf (c + a) k b + r.2.2.1, growOf c a k + r.2.2.2)

/-- **R-CONS (`fundRunB_conserve`)**: paid + final carry + dropped = c + Σ accruals, for any run (K3' over a run, per-crank bounds). -/
theorem fundRunB_conserve (l : List (Nat × Nat × Nat)) : ∀ c : Nat,
    (fundRunB c l).1 * FUND_DEN_NAT + (fundRunB c l).2.1 + (fundRunB c l).2.2.1 * FUND_DEN_NAT = c + (l.map Prod.fst).sum := by
  induction l with
  | nil => intro c; simp [fundRunB]
  | cons x tl ih =>
    obtain ⟨a, k, b⟩ := x
    intro c
    have h1 := ih (fundStep (c + a) k b).2
    have h2 := fundStep_conserve (c + a) k b
    simp only [fundRunB, List.map_cons, List.sum_cons, Nat.add_mul] at h1 h2 ⊢
    omega

/-- **R-GAP (`fundRunB_gap_le`, council r5 #3, #4)**: over ANY run of landed cranks `(accrual, Core's fundCap, carry bound)` from carry `c`, the formula
    `⌊(c + Σ accr)/DEN⌋` exceeds what was paid by at most `⌊c/DEN⌋ + Σ growOf` (units Core's cap did not cover, per landing). Covers the
    drop of an exempt crank and the drop when the price fell under the carried units (the bound moved). The final carry is part of the
    gap: what is still owed is not lost. -/
theorem fundRunB_gap_le (l : List (Nat × Nat × Nat)) : ∀ c : Nat,
    (c + (l.map Prod.fst).sum) / FUND_DEN_NAT ≤ (fundRunB c l).1 + c / FUND_DEN_NAT + (fundRunB c l).2.2.2 := by
  induction l with
  | nil => intro c; simp [fundRunB]
  | cons x tl ih =>
    obtain ⟨a, k, b⟩ := x
    intro c
    have h1 := ih (fundStep (c + a) k b).2
    have h2 := fundStep_conserve (c + a) k b
    have h3 := fundStep_keep_drop_le c a k b
    simp only [fundRunB, List.map_cons, List.sum_cons]
    generalize (tl.map Prod.fst).sum = S at *
    generalize (fundStep (c + a) k b).1 = p at *
    generalize (fundStep (c + a) k b).2 = c' at *
    generalize dropOf (c + a) k b = d at *
    generalize growOf c a k = g at *
    rw [fund_den_eq] at *
    omega

/-- **R-NEED (`need_le_accr_add_one`)**: a landing's new whole units exceed its accrual's whole units by at most 1 (K13 for any carry). -/
theorem need_le_accr_add_one (c a : Nat) :
    (c + a) / FUND_DEN_NAT - c / FUND_DEN_NAT ≤ a / FUND_DEN_NAT + 1 := by
  rw [fund_den_eq]; omega

/-- **R-GROW (`grow_le_one`)**: with the rate within the market's own cap (`a ≤ b`, `b` = Core's raw bound) and Core's cap covering `⌊b/DEN⌋`,
    a landing leaves at most 1 whole unit unpaid. -/
theorem grow_le_one (c a b k : Nat) (hab : a ≤ b) (hk : b / FUND_DEN_NAT ≤ k) :
    (c + a) / FUND_DEN_NAT - c / FUND_DEN_NAT - k ≤ 1 := by
  have := need_le_accr_add_one c a
  have h2 : a / FUND_DEN_NAT ≤ b / FUND_DEN_NAT := Nat.div_le_div_right hab
  omega

/-- **R-COUNT (`holdover_count_le`)**: landings that each follow a gap of at least `hd` slots number at most `(Σ gaps)/hd`: the unpaid landings
    the hold window cannot prevent (`dt ≥ holdDt`) are at most one per `holdDt` slots. -/
theorem holdover_count_le (hd : Nat) (l : List Nat) (hl : ∀ x ∈ l, hd ≤ x) : hd * l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x tl ih =>
    have h1 := hl x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons, List.sum_cons, Nat.mul_succ]; omega

/-- The crank gate (fix round 6 terms: `trackLim`, `fits`, `HOLD_UNITS_NAT`, the no-op refusal; see the section "Fix round 6" below).
    A price-unchanged crank is refused while `dt < minFundDt`, and (round 6) before `holdDt` whenever it would pay no whole unit (`fundE6 = 0`)
    while funding is owed (`owes`: the netted carry is non-zero; an empty or funding-off market owes nothing and keeps the `minFundDt` rule). A crank whose funding Core's per-update cap cannot
    cover (`pCap < need`, `need` = this crank's new whole units) is refused while `dt < holdDt` (fix round 3: `holdDtNat maxStaleness
    = maxStaleness − max(1, maxStaleness/8)`, independent of `minFundDt`), unless it is exempt (`gateExempt`): the price step is the
    tighter limit (`remBudget = 0` or `remBudget < pCap`: the move keeps priority and the funding is carried), or Core cannot pay a
    single unit even over the whole hold window (`capHold = 0`: holding would only lag the price; see `capHold_zero_no_pay`).
    Fix round 4 (council r4 #2): none of those exemptions applies to a HALVED crank (`halved`: Core's dt = 1 half clamp, SimpleOps
    `effMaxMove`). Core halves the move budget there, so a source move between half and one step leaves `remBudget = 0` (or a small
    `remBudget < pCap`) although the full clamp one slot later would leave room: such a crank is refused before `holdDt` unless Core's
    `fundCap = min(pCap, remBudget)` pays all its new whole units (`halfClamp_gated`). The next slot is not halved. -/
def gateRefuses (dt minFundDt holdDt : Nat) (priceUnchanged halved trackLim fits owes owesW : Bool) (pCap remBudget need capHold fundE6 : Nat) : Bool :=
  (decide (dt < minFundDt) && priceUnchanged) ||
  (decide (dt < holdDt) && priceUnchanged && decide (fundE6 = 0) && owes && decide (0 < capHold)) ||
  (decide (dt < holdDt) && !trackLim && fits && decide (pCap < HOLD_UNITS_NAT) && decide (0 < capHold) &&
    ((decide (0 < remBudget) && decide (pCap ≤ remBudget) && decide (pCap < need)) || (decide (fundE6 = 0) && owesW))) ||
  (halved && decide (dt < holdDt) && (decide (min pCap remBudget < need) || trackLim))

/-- `minFundDt` bounds `InitRelay` accepts for a market with this `maxStaleness`. -/
def minFundDtOkNat (minFundDt maxStal : Nat) : Bool := decide (1 ≤ minFundDt ∧ minFundDt ≤ maxStal / 2)

/-- **G0 (`minFundDtOk_eq_launcher`)**: `minFundDtOk` is exactly launcher v8's relay test (unchanged since v7) `minFundDt ≥ 1 ∧ 2·minFundDt ≤ maxStaleness`
    (`Launcher.lean` `checkRelayOracle`, which additionally caps `minFundDt ≤ 600`). The launcher does not call this function; this is
    why the two agree. -/
theorem minFundDtOk_eq_launcher (m s : Nat) : minFundDtOkNat m s = decide (1 ≤ m ∧ m * 2 ≤ s) := by
  simp only [minFundDtOkNat, decide_eq_decide]; omega

/-- The hold window (fix round 3, council r3 #1): `maxStaleness − max(1, maxStaleness/8)` slots (fix round 2: `maxStaleness / 2`). -/
def holdDtNat (maxStal : Nat) : Nat := maxStal - max 1 (maxStal / 8)

/-- **G1 (`gate_open_after_hold`)**: once `dt ≥ minFundDt` and `dt ≥ holdDt`, no crank is refused. -/
theorem gate_open_after_hold (dt minFundDt holdDt : Nat) (pu ha tl ft ow owW : Bool) (pc rb nd ch fe : Nat)
    (h1 : minFundDt ≤ dt) (h2 : holdDt ≤ dt) :
    gateRefuses dt minFundDt holdDt pu ha tl ft ow owW pc rb nd ch fe = false := by
  unfold gateRefuses; simp; omega

/-- **G2 (`relay_heartbeat_window`)**: with the `InitRelay` bound, `minFundDt ≤ holdDt < maxStaleness`, and the window
    `[holdDt, maxStaleness]` (at least `max(1, maxStaleness/8) + 1` slots) never refuses a crank, whatever the price and the funding
    do: a keeper can always refresh the market before Core's Op 14 wind-down (council r1 #2). -/
theorem relay_heartbeat_window (minFundDt maxStal : Nat) (hb : minFundDtOkNat minFundDt maxStal = true) :
    minFundDt ≤ holdDtNat maxStal ∧ holdDtNat maxStal < maxStal ∧ max 1 (maxStal / 8) ≤ maxStal - holdDtNat maxStal ∧
    ∀ dt, holdDtNat maxStal ≤ dt → dt ≤ maxStal → ∀ pu ha tl ft ow owW pc rb nd ch fe,
      gateRefuses dt minFundDt (holdDtNat maxStal) pu ha tl ft ow owW pc rb nd ch fe = false := by
  unfold minFundDtOkNat at hb; simp at hb
  have hm : max 1 (maxStal / 8) = (if 1 ≤ maxStal / 8 then maxStal / 8 else 1) := by
    simp only [Nat.max_def]
  unfold holdDtNat; rw [hm]
  refine ⟨by split <;> omega, by split <;> omega, by split <;> omega,
    fun dt h1 _ pu ha tl ft ow owW pc rb nd ch fe => gate_open_after_hold dt minFundDt _ pu ha tl ft ow owW pc rb nd ch fe (by split at h1 <;> omega) h1⟩

/-- **G2b (`relay_window_before_launcher_limit`, fix round 7, council r7 #5)**: the launcher's relay-class mark-age limit is
    `ms − ms/16` (`Launcher.markAgeLimitU`, class 1). The relay never refuses a crank at a gap `≥ holdDt` (G1), and
    `holdDt + ms/16 ≤ ms − ms/16` at every `maxStaleness`: a flat market that the relay holds until `holdDt` (no-op refusal G9, a hold)
    still has `ms/16` slots (18 at the launcher's minimum `ms = 300`) in which any landed crank keeps the mark verified. -/
theorem relay_window_before_launcher_limit (ms : Nat) :
    holdDtNat ms + ms / 16 ≤ ms - ms / 16 ∧ (300 ≤ ms → 18 ≤ ms / 16) := by
  unfold holdDtNat
  refine ⟨?_, fun h => by omega⟩
  rcases Nat.lt_or_ge ms 8 with h | h
  · have : ms / 16 = 0 := by omega
    simp [this]
  · have h1 : 1 ≤ ms / 8 := by omega
    have : max 1 (ms / 8) = ms / 8 := Nat.max_eq_right h1
    rw [this]; omega

/-! #### Fix round 9 (launcher hand-off lean-launcher-fix11): the hold horizon leaves a bad-source window

`holdDtNat` is the outer hold window (the launcher's `holdHorizonU` reads `holdDtOf`, which stays as it is: an upper bound). After a full
hold to `ms − ms/8`, a source that is unreadable for only `ms/8` slots (15-75 s) let anyone wind the market down through Core Op 14
before the launcher's 120 s relay grace. The relay now stops holding at `holdHznNat ms = ms − max(max(1, ms/8), min(ms/2, 300))`, so
after ANY hold at least `min(ms/2, 300)` slots (120 s at 0.4 s slots from `ms = 600`, 60 s at the launcher minimum `ms = 300`) of bad
source pass before Core's wind-down, and never fewer than `ms/8`. -/

/-- The bad-source tolerance the hold must leave (fix round 9): 300 slots = 120 s at 0.4 s slots, the launcher's relay grace. -/
def HOLD_TOL_NAT : Nat := 300

/-- The hold horizon the runtime uses (fix round 9): `ms − max(max(1, ms/8), min(ms/2, 300))`. -/
def holdHznNat (maxStal : Nat) : Nat := maxStal - max (max 1 (maxStal / 8)) (min (maxStal / 2) HOLD_TOL_NAT)

/-- **G16 (`hold_tolerance`, fix round 9, PROVEN)**: the hold horizon is inside the outer window (`holdHznNat ≤ holdDtNat`, so the
    launcher's `holdDtOf`-based limits stay valid upper bounds), and after any hold Core's wind-down is at least `min(ms/2, 300)` and at
    least `max(1, ms/8)` slots of unreadable source away; the canonical horizons are 150 (ms 300), 300 (ms 600), 1200 (ms 1500). -/
theorem hold_tolerance (ms : Nat) :
    holdHznNat ms ≤ holdDtNat ms ∧ min (ms / 2) HOLD_TOL_NAT ≤ ms - holdHznNat ms ∧ (1 ≤ ms → max 1 (ms / 8) ≤ ms - holdHznNat ms) ∧
    holdHznNat 300 = 150 ∧ holdHznNat 600 = 300 ∧ holdHznNat 1500 = 1200 := by
  unfold holdHznNat holdDtNat HOLD_TOL_NAT
  refine ⟨by omega, by omega, fun _ => by omega, by decide, by decide, by decide⟩

/-- **G2h (`relay_heartbeat_window_hzn`, fix round 9)**: G2 at the horizon the runtime uses: with the `InitRelay` bound,
    `minFundDt ≤ holdHzn < maxStaleness` and no crank is refused in `[holdHzn, maxStaleness]`, a window of at least `min(ms/2, 300)` slots. -/
theorem relay_heartbeat_window_hzn (minFundDt maxStal : Nat) (hb : minFundDtOkNat minFundDt maxStal = true) :
    minFundDt ≤ holdHznNat maxStal ∧ holdHznNat maxStal < maxStal ∧ min (maxStal / 2) HOLD_TOL_NAT ≤ maxStal - holdHznNat maxStal ∧
    ∀ dt, holdHznNat maxStal ≤ dt → dt ≤ maxStal → ∀ pu ha tl ft ow owW pc rb nd ch fe,
      gateRefuses dt minFundDt (holdHznNat maxStal) pu ha tl ft ow owW pc rb nd ch fe = false := by
  unfold minFundDtOkNat at hb; simp at hb
  unfold holdHznNat HOLD_TOL_NAT
  refine ⟨by omega, by omega, by omega,
    fun dt h1 _ pu ha tl ft ow owW pc rb nd ch fe => gate_open_after_hold dt minFundDt _ pu ha tl ft ow owW pc rb nd ch fe (by omega) h1⟩

/-- **G3 (`gate_landed_pays_need`)**: a crank the gate lets through before `holdDt`, with the price step not the tighter limit, a non-zero
    hold cap, and none of the round-6 exemptions (not tracking-limited, the next slot still fits, Core's cap below `HOLD_UNITS_NAT`), has
    Core's `fundCap = min(pCap, remBudget)` at least its new whole units. With K6, the carry's whole units do not grow on such a crank. -/
theorem gate_landed_pays_need (dt minFundDt holdDt : Nat) (pu ha tl ft ow owW : Bool) (pCap remBudget need capHold fe : Nat)
    (hg : gateRefuses dt minFundDt holdDt pu ha tl ft ow owW pCap remBudget need capHold fe = false)
    (hd : dt < holdDt) (hr : 0 < remBudget) (hpr : pCap ≤ remBudget) (hc : 0 < capHold)
    (htl : tl = false) (hft : ft = true) (hk : pCap < HOLD_UNITS_NAT) :
    need ≤ min pCap remBudget := by
  subst htl hft
  unfold gateRefuses at hg
  by_cases hn : need ≤ min pCap remBudget
  · exact hn
  · exfalso
    have hlt : pCap < need := by omega
    simp [hd, hr, hpr, hlt, hc, hk] at hg

/-- **G5 (`gate_land_cases`)**: every crank the runtime gate lets through is either exempt (`gateExempt`) or gated with Core's
    `fundCap = min(pCap, remBudget)` covering its new whole units, i.e. it is a step of `gatedRun` (council r3 #4). -/
theorem gate_land_cases (dt minFundDt holdDt : Nat) (pu ha tl ft ow owW : Bool) (pCap remBudget need capHold fe : Nat)
    (hg : gateRefuses dt minFundDt holdDt pu ha tl ft ow owW pCap remBudget need capHold fe = false) :
    gateExempt dt holdDt pCap remBudget capHold tl ft = true ∨ need ≤ min pCap remBudget := by
  unfold gateExempt
  by_cases h1 : holdDt ≤ dt
  · left; simp [h1]
  by_cases h2 : remBudget = 0
  · left; simp [h2]
  by_cases h3 : remBudget < pCap
  · left; simp [h3]
  by_cases h4 : capHold = 0
  · left; simp [h4]
  cases tl
  · cases ft
    · left; simp
    · by_cases h5 : HOLD_UNITS_NAT ≤ pCap
      · left; simp [h5]
      right
      exact gate_landed_pays_need dt minFundDt holdDt pu ha false true ow owW pCap remBudget need capHold fe hg
        (by omega) (by omega) (by omega) (by omega) rfl rfl (by omega)
  · left; simp

/-- **G4 (`gate_hold_price_lag`)**: the price-lag trade-off. A price-moving crank is only ever refused before `holdDt`, and (fix round 6,
    council r6 veto) only while the source is LESS than one reserved clamp step from the mark (`trackLim = false`), except on Core's dt = 1
    half-clamp slot (`halved`, one slot), and only while the price step leaves budget unused (`remBudget > 0`) or the crank would pay
    nothing (`fundE6 = 0`, round 7 H2). -/
theorem gate_hold_price_lag (dt minFundDt holdDt : Nat) (ha tl ft ow owW : Bool) (pCap remBudget need capHold fe : Nat)
    (hg : gateRefuses dt minFundDt holdDt false ha tl ft ow owW pCap remBudget need capHold fe = true) :
    dt < holdDt ∧ (0 < remBudget ∨ fe = 0 ∨ ha = true) ∧ (tl = false ∨ ha = true) := by
  unfold gateRefuses at hg
  cases ha <;> cases tl <;> simp at hg ⊢ <;> omega

/-- **G6 (`halfClamp_gated`, council r4 #2, r7 #4)**: a halved crank (dt = 1 under Core's half clamp) that the gate lets through before
    `holdDt` is GATED, never exempt: Core's `fundCap = min(pCap, remBudget)` covers its new whole units, so it drops nothing
    (`fundStep_gated`), and (round 7) it is not tracking-limited: its source is within one HALF-clamp room of the mark. -/
theorem halfClamp_gated (dt minFundDt holdDt : Nat) (pu tl ft ow owW : Bool) (pCap remBudget need capHold fe : Nat)
    (hg : gateRefuses dt minFundDt holdDt pu true tl ft ow owW pCap remBudget need capHold fe = false) (hd : dt < holdDt) :
    need ≤ min pCap remBudget ∧ tl = false := by
  unfold gateRefuses at hg; cases tl <;> simp at hg ⊢ <;> omega

/-- **G7 (`gate_tracking_lands`, fix round 6, council r6 veto)**: a price-moving crank whose source is at least one reserved clamp step from
    the mark (`trackLim`) is NEVER refused outside Core's dt = 1 half-clamp slot, whatever the funding owes: the price is never held for
    funding. (The runtime computes `trackLim := |target − oldP| ≥ maxAllowed − reserve`, i.e. the reserved step is budget-limited.) -/
theorem gate_tracking_lands (dt minFundDt holdDt : Nat) (ft ow owW : Bool) (pCap remBudget need capHold fe : Nat) :
    gateRefuses dt minFundDt holdDt false false true ft ow owW pCap remBudget need capHold fe = false := by
  simp [gateRefuses]

/-- **G8 (`gate_hold_fits`)**: a price-moving, non-halved crank that the gate refuses is one the HOLD refused, so it is within one reserved
    clamp step of the source, the next slot still fits (`2·pCap(dt+1) ≤ maxAllowed`), Core's cap over this gap is below `HOLD_UNITS_NAT`
    units and over the hold window is non-zero, and either Core's cap cannot pay the new whole units (H1) or the crank would pay nothing
    while whole units are owed (H2, round 7). -/
theorem gate_hold_fits (dt minFundDt holdDt : Nat) (tl ft ow owW : Bool) (pCap remBudget need capHold fe : Nat)
    (hg : gateRefuses dt minFundDt holdDt false false tl ft ow owW pCap remBudget need capHold fe = true) :
    tl = false ∧ ft = true ∧ pCap < HOLD_UNITS_NAT ∧ dt < holdDt ∧ 0 < capHold ∧ (pCap < need ∨ (fe = 0 ∧ owW = true)) := by
  unfold gateRefuses at hg
  cases tl <;> cases ft <;> cases owW <;> simp at hg ⊢ <;> omega

/-- **G9 (`gate_noop_refused`, fix round 6, council r6 #4)**: before `holdDt` a crank that would neither move the price nor pay a whole unit
    while funding is owed is refused (it would only turn Core's floor into carry fraction), as long as Core can pay a unit within the hold
    window (`capHold > 0`, round 7 #5: otherwise waiting buys nothing and the crank keeps the `minFundDt` rule); the heartbeat window
    `[holdDt, maxStaleness]` is untouched (G1, G2), and a market that owes nothing keeps the `minFundDt` rule (G9b). -/
theorem gate_noop_refused (dt minFundDt holdDt : Nat) (ha tl ft owW : Bool) (pCap remBudget need capHold : Nat) (hd : dt < holdDt)
    (hc : 0 < capHold) :
    gateRefuses dt minFundDt holdDt true ha tl ft true owW pCap remBudget need capHold 0 = true := by
  simp [gateRefuses, hd, hc]

/-- **G9b (`gate_noop_owes_nothing`)**: a price-unchanged crank on a market that owes nothing (empty, funding off, or rate and carry 0), whose
    source is not a full room away (`trackLim = false`: a price-unchanged crank has the source at the mark unless Core's budget is 0), is
    refused only by `minFundDt`: round 6/7 change nothing there. -/
theorem gate_noop_owes_nothing (dt minFundDt holdDt : Nat) (ha ft : Bool) (pCap remBudget capHold fe : Nat) (hm : minFundDt ≤ dt) :
    gateRefuses dt minFundDt holdDt true ha false ft false false pCap remBudget 0 capHold fe = false := by
  simp [gateRefuses]; omega

/-- **G9c (`gate_noop_unpayable_lands`, round 7 #5)**: when Core cannot pay a single unit over the whole hold window (`capHold = 0`, the
    band of `capHold_zero_no_pay`), a price-unchanged crank is refused only by `minFundDt`, whatever is owed. -/
theorem gate_noop_unpayable_lands (dt minFundDt holdDt : Nat) (ha ft ow owW : Bool) (pCap remBudget need fe : Nat) (hm : minFundDt ≤ dt)
    (hn : min pCap remBudget < need → ha = false) :
    gateRefuses dt minFundDt holdDt true ha false ft ow owW pCap remBudget need 0 fe = false := by
  unfold gateRefuses; cases ha <;> simp at hn ⊢ <;> omega

/-- **G10 (`gate_halved_tracking_held`, fix round 7, council r7 #4)**: a dt = 1 crank (Core's half clamp, `maxMove >>> 1`) whose source is at
    least one HALF-clamp room from the mark is held: the relay lands it one slot later with Core's full clamp, which moves the mark at least
    as far over two slots as two halved landings (strictly further at odd `maxMove`), so T1R below needs no half-clamp premise. (Fix round
    8, council r8 #2: the r7 corollary "never slower than a cadence-2 Core keeper" did not hold with the funding reserve; the exact bound
    is T1R / T1R-C.) -/
theorem gate_halved_tracking_held (dt minFundDt holdDt : Nat) (pu ft ow owW : Bool) (pCap remBudget need capHold fe : Nat)
    (hd : dt < holdDt) :
    gateRefuses dt minFundDt holdDt pu true true ft ow owW pCap remBudget need capHold fe = true := by
  simp [gateRefuses, hd]

/-- **G11 (`gate_zero_pay_held`, fix round 7, council r7 #3)**: before `holdDt`, a crank that would pay nothing while whole units are owed
    (`fundE6 = 0`, `owesW`) is held unless it is tracking-limited or outside the hold (next slot does not fit, ≥ 256 units, `capHold = 0`).
    Such a landing only reset Core's gap (r7 Risk trace: zero-pay halved landings after each tracking landing). -/
theorem gate_zero_pay_held (dt minFundDt holdDt : Nat) (pu ha ow : Bool) (pCap remBudget need capHold : Nat)
    (hd : dt < holdDt) (hk : pCap < HOLD_UNITS_NAT) (hc : 0 < capHold) :
    gateRefuses dt minFundDt holdDt pu ha false true ow true pCap remBudget need capHold 0 = true := by
  simp [gateRefuses, hd, hk, hc]

/-- **G12 (`gate_land_before_hold`, fix round 7, council r7 #3)**: every crank that LANDS before `holdDt` pays at least one whole unit, or
    owes no whole unit, or is tracking-limited (and then not halved), or is outside the hold (`!fits`, ≥ 256 units, `capHold = 0`). With
    the per-landing bound (≤ 1 unit, `held_landing_grow`), the lossy landings are the tracking ones (counted by `trk_count_bound`), the
    heartbeat ones (`holdover_count_le`) and the exempt ones. -/
theorem gate_land_before_hold (dt minFundDt holdDt : Nat) (pu ha tl ft ow owW : Bool) (pCap remBudget need capHold fe : Nat)
    (hg : gateRefuses dt minFundDt holdDt pu ha tl ft ow owW pCap remBudget need capHold fe = false) (hd : dt < holdDt) :
    0 < fe ∨ owW = false ∨ (tl = true ∧ ha = false) ∨ ft = false ∨ HOLD_UNITS_NAT ≤ pCap ∨ capHold = 0 := by
  unfold gateRefuses at hg
  cases tl <;> cases ft <;> cases owW <;> cases ha <;> simp at hg ⊢ <;> omega

/-- Core's per-update cap in whole units over a gap `dt` (`coreMaxFundDelta` with move budget left): `⌊oldP·maxFund·min(dt,720000)/DEN⌋`.
    The runtime's `pCap`, and at `dt = holdDt` its `capHold`. -/
def pCapNat (oldP maxFundE6 dt : Nat) : Nat := oldP * (maxFundE6 * min dt (SLOTS_8H_NAT * 10)) / FUND_DEN_NAT

theorem pCap_mono (oldP mf d1 d2 : Nat) (h : d1 ≤ d2) : pCapNat oldP mf d1 ≤ pCapNat oldP mf d2 := by
  unfold pCapNat
  have hm : min d1 (SLOTS_8H_NAT * 10) ≤ min d2 (SLOTS_8H_NAT * 10) := by
    simp only [Nat.min_def]; split <;> split <;> omega
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm))

/-- **B1 (`band_now_held`)**: the r3 band. Wherever Core can pay one unit within the hold window (`DEN ≤ oldP·maxFund·holdDt`) the
    hold is ON (`capHold > 0`): a crank whose new units Core cannot pay is refused until it can or until `holdDt`, so a frequent cranker
    no longer zeroes funding there (G3 + K9). Of the fix-2 band `oldP·maxFund·⌊maxStal/2⌋ < DEN ≤ oldP·maxFund·maxStal` this leaves
    only `oldP·maxFund·holdDt < DEN ≤ oldP·maxFund·maxStal` (B2: a ratio `maxStal/holdDt ≤ 8/7` for `maxStal ≥ 8`). -/
theorem band_now_held (oldP mf holdDt : Nat) (hh : holdDt ≤ SLOTS_8H_NAT * 10) (hp : FUND_DEN_NAT ≤ oldP * (mf * holdDt)) :
    0 < pCapNat oldP mf holdDt := by
  unfold pCapNat
  rw [Nat.min_eq_left hh]
  exact Nat.div_pos hp (by rw [fund_den_eq]; decide)

/-- **B2 (`capHold_zero_no_pay`)**: the exact residual band. When the hold is off (`capHold = 0`), Core's own cap pays 0 on EVERY gap up to
    `holdDt`; Core pays a unit only on gaps in `(holdDt, maxStaleness]`, which whoever updates first pre-empts: a payer cranking every slot, and
    equally any permissionless oracle crank on a market with NO relay (Core floors its cap per update). So, for `oldP·maxFund·holdDt < DEN`,
    funding below one unit per such gap is lost to Core's cap, not created by the relay; the relay cannot close it without holding to
    `maxStaleness`, which Op 14 forbids (about one slot left). -/
theorem capHold_zero_no_pay (oldP mf holdDt : Nat) (h0 : pCapNat oldP mf holdDt = 0) :
    ∀ dt, dt ≤ holdDt → pCapNat oldP mf dt = 0 := fun dt hd => by
  have := pCap_mono oldP mf dt holdDt hd; omega

theorem capHold_zero_iff (oldP mf holdDt : Nat) (hh : holdDt ≤ SLOTS_8H_NAT * 10) :
    pCapNat oldP mf holdDt = 0 ↔ oldP * (mf * holdDt) < FUND_DEN_NAT := by
  unfold pCapNat; rw [Nat.min_eq_left hh, Nat.div_eq_zero_iff]; rw [fund_den_eq]; omega

/-! ### The funding reserve inside the price step (fix round 5, council r5 #1)

Core pays funding only out of the move budget the price step leaves: `fundCap = min(maxFundDelta, remBudget)`, `maxFundDelta = 0` once the step used
the whole budget (`SimpleOps.lean:226-228`). Until round 4 the relay let the price take all of it, so the crank that landed after a hold (the
source had moved a whole clamp step) was exempt and paid little; at `rate = cap` the carry never drained and filled to `capHold`, and the excess was
dropped (paid 192002 of 342149). The relay now pulls the price target back by `reserve = min(pCap, owedWhole, maxAllowed/2)` (`stepNat`, `reserveOf`): Core's remaining
budget is at least the units it can pay (`reserve_room`, `reserve_pays`), and the mark lags Core's clamped target by at most `reserve` atoms
(`reserve_lag_le`; 13 units a slot against a 50000-unit clamp at $100). -/

def distNat (a b : Nat) : Nat := if a ≤ b then b - a else a - b

/-- Distance the mark moves on a crank: the source distance, limited to the move budget minus the reserve. -/
def stepNat (oldP target maxAllowed reserve : Nat) : Nat :=
  min (distNat oldP target) (maxAllowed - min reserve maxAllowed)

/-- Core's funding cap after the price step (SimpleOps.lean:226-228): `min(maxFundDelta, remBudget)`, `maxFundDelta = 0` once the step used the whole budget. -/
def fundCapNat (pCap maxAllowed step : Nat) : Nat :=
  let rem := maxAllowed - step
  min (if rem = 0 then 0 else pCap) rem

/-- **V1 (`reserve_room`)**: after the reserved step Core's budget `maxAllowed − step` still holds the reserve. -/
theorem reserve_room (oldP target maxAllowed reserve : Nat) :
    min reserve maxAllowed ≤ maxAllowed - stepNat oldP target maxAllowed reserve := by
  unfold stepNat; omega

/-- **V2 (`reserve_lag_le`)**: the reserve moves the mark at most `min reserve maxAllowed` atoms less than Core's own clamp (and never more). -/
theorem reserve_lag_le (oldP target maxAllowed reserve : Nat) :
    min (distNat oldP target) maxAllowed - stepNat oldP target maxAllowed reserve ≤ min reserve maxAllowed ∧
    stepNat oldP target maxAllowed reserve ≤ min (distNat oldP target) maxAllowed := by
  unfold stepNat; omega

/-- **V3 (`reserve_zero`)**: with nothing to reserve the step is Core's clamp unchanged (a crank that owes no funding moves the mark exactly as before). -/
theorem reserve_zero (oldP target maxAllowed : Nat) :
    stepNat oldP target maxAllowed 0 = min (distNat oldP target) maxAllowed := by
  unfold stepNat; simp

/-- The runtime reserve (`reserveOfU`): `min(pCap, owedWhole)`, never more than half the move budget, so the price step always keeps the other half. -/
def reserveOf (pCap oW maxAllowed : Nat) : Nat := min (min pCap oW) (maxAllowed / 2)

/-- **V3b (`reserveOf_eq`)**: while Core's per-update cap is at most half the move budget (`2·pCap ≤ maxAllowed`) the half-budget cap changes nothing. Round 5 claimed
    the launcher's terms never break this; council r6 #2 showed they do (maxMove 2-3, maxStaleness up to 1500, cap 1%). Round 6 makes the hold
    keep it instead (`fits`: the hold needs `2·pCap(dt+1) ≤ maxAllowed`, `fits_next_reserve`). -/
theorem reserveOf_eq (pCap oW maxAllowed : Nat) (h : 2 * pCap ≤ maxAllowed) : reserveOf pCap oW maxAllowed = min pCap oW := by
  unfold reserveOf; omega

/-- **V3c (`reserve_progress`)**: whatever the funding terms (a funding cap per update far above the move budget included), the reserved step moves the mark
    at least half the clamp towards the target (or all the way): funding can never freeze the price. -/
theorem reserve_progress (oldP target maxAllowed pCap oW : Nat) :
    min (distNat oldP target) (maxAllowed - maxAllowed / 2) ≤ stepNat oldP target maxAllowed (reserveOf pCap oW maxAllowed) := by
  unfold stepNat reserveOf; omega

/-- **V4 (`reserve_pays`)**: when Core's per-update cap fits the move budget (`pCap ≤ maxAllowed`) the reserved step leaves Core a `fundCap`
    of at least `min(pCap, owedWhole)` and at most `pCap`: the remBudget exemptions (`remBudget = 0`, `remBudget < pCap`) cost no funding.
    (`reserve` here is `min(pCap, owedWhole)`; the runtime also caps it at `maxAllowed/2` (`reserveOf`), which changes nothing while `2·pCap ≤ maxAllowed`,
    `reserveOf_eq`, and keeps the mark moving otherwise, `reserve_progress`.) -/
theorem reserve_pays (pCap maxAllowed oW oldP target : Nat) (h : pCap ≤ maxAllowed) :
    min pCap oW ≤ fundCapNat pCap maxAllowed (stepNat oldP target maxAllowed (min pCap oW)) ∧
    fundCapNat pCap maxAllowed (stepNat oldP target maxAllowed (min pCap oW)) ≤ pCap := by
  have hr := reserve_room oldP target maxAllowed (min pCap oW)
  unfold fundCapNat
  dsimp only
  constructor <;> split <;> omega

/-- **V5 (`reserve_pays_exact`)**: so the crank sends exactly `min(owedWhole, pCap)`: everything Core's per-update cap allows. -/
theorem reserve_pays_exact (pCap maxAllowed oW oldP target : Nat) (h : pCap ≤ maxAllowed) :
    min oW (fundCapNat pCap maxAllowed (stepNat oldP target maxAllowed (min pCap oW))) = min oW pCap := by
  have := reserve_pays pCap maxAllowed oW oldP target h
  omega


/-- **V6 (`reserved_landing_grow`)**: a landing with the reserve (`pCap = ⌊b/DEN⌋`, `2·pCap ≤ maxAllowed`, rate within the market's own cap `a ≤ b`) leaves at most 1
    whole unit unpaid, and none when Core's per-update cap covers the owed units. -/
theorem reserved_landing_grow (c a b maxAllowed oldP target : Nat) (hab : a ≤ b) (hP : 2 * (b / FUND_DEN_NAT) ≤ maxAllowed) :
    growOf c a (fundCapNat (b / FUND_DEN_NAT) maxAllowed (stepNat oldP target maxAllowed (reserveOf (b / FUND_DEN_NAT) ((c + a) / FUND_DEN_NAT) maxAllowed))) ≤ 1 := by
  have hr := reserveOf_eq (b / FUND_DEN_NAT) ((c + a) / FUND_DEN_NAT) maxAllowed hP
  rw [hr]
  have hp := reserve_pays (b / FUND_DEN_NAT) maxAllowed ((c + a) / FUND_DEN_NAT) oldP target (by omega)
  have hn := need_le_accr_add_one c a
  have h2 : a / FUND_DEN_NAT ≤ b / FUND_DEN_NAT := Nat.div_le_div_right hab
  unfold growOf
  generalize fundCapNat (b / FUND_DEN_NAT) maxAllowed (stepNat oldP target maxAllowed (min (b / FUND_DEN_NAT) ((c + a) / FUND_DEN_NAT))) = k at *
  generalize b / FUND_DEN_NAT = pc at *
  rw [fund_den_eq] at *
  omega

/-! ### Fix round 6 (council `lean-feedrelay-r6` FAIL 4.5, veto): the price is never held for funding

Round 5's reserve left Core's budget at least `pCap`, which removed the only thing that ended a hold early (`remBudget < pCap`). The hold then
refused every crank, price included, until `holdDt`, and the mark froze on trends at rate = cap (veto: 263-452 bp behind the source at Toly's
terms). Round 6 changes WHEN a crank may be held, not how it pays:
- `trackLim` (G7 `gate_tracking_lands`): a crank whose source is at least one reserved clamp step from the mark lands (Core's dt = 1 half clamp
  may delay it one slot); so the hold only ever keeps the mark within one clamp step (`trk_run_bound` below);
- `fits` (#2): the hold needs `2·pCap(dt+1) ≤ maxAllowed`, so the landing after a hold never meets a capped reserve (`fits_next_reserve`,
  `held_landing_grow`): at most one unit unpaid per landing at EVERY term set, with no launcher cross-term check;
- `HOLD_UNITS_NAT`: no hold once Core's cap over the gap reaches 256 units (a landing then loses ≤ 1 unit in 256);
- no-op refusal (#4, G9): a crank that moves nothing and pays nothing while funding is owed waits (it only converted Core's floor into
  carry fraction); a market that owes nothing keeps the `minFundDt` rule (G9b). -/

/-- **R1 (`fits_next_reserve`)**: if the gate held a crank at gap `dt` (so `fits`: `2·pCap(dt+1) ≤ maxAllowed`, G8), the crank at the next slot
    (gap `dt + 1 ≥ 2`, Core's full clamp) has the uncapped reserve `min(pCap, owedWhole)`. -/
theorem fits_next_reserve (oldP mf dt oW maxAllowed : Nat) (hf : 2 * pCapNat oldP mf (dt + 1) ≤ maxAllowed) :
    reserveOf (pCapNat oldP mf (dt + 1)) oW maxAllowed = min (pCapNat oldP mf (dt + 1)) oW :=
  reserveOf_eq _ _ _ hf

/-- **R2 (`held_landing_grow`)**: so that landing leaves at most ONE whole unit unpaid when the rate is within the market's cap
    (accrual `a ≤ b`, `b` = the accrual at the cap, whose whole units are Core's `pCap`): the bound of council r6 #2 holds at every term set
    for an every-slot keeper. -/
theorem held_landing_grow (c a b maxAllowed oldP target : Nat) (hab : a ≤ b) (hf : 2 * (b / FUND_DEN_NAT) ≤ maxAllowed) :
    growOf c a (fundCapNat (b / FUND_DEN_NAT) maxAllowed
      (stepNat oldP target maxAllowed (reserveOf (b / FUND_DEN_NAT) ((c + a) / FUND_DEN_NAT) maxAllowed))) ≤ 1 :=
  reserved_landing_grow c a b maxAllowed oldP target hab hf

/-- **R3 (`pCap_zero_below_G`, Core-inherent, exact)**: on an update `dt` slots after the previous one with `dt·oldP·maxFund < DEN` (i.e.
    `dt < G = ⌈DEN/(oldP·maxFund)⌉`), Core's cap is 0 whole units: NO oracle, relay or not, can pay funding on that update. -/
theorem pCap_zero_below_G (oldP mf dt : Nat) (h : dt * (oldP * mf) < FUND_DEN_NAT) : pCapNat oldP mf dt = 0 := by
  unfold pCapNat
  apply Nat.div_eq_of_lt
  have hm : min dt (SLOTS_8H_NAT * 10) ≤ dt := Nat.min_le_left _ _
  calc oldP * (mf * min dt (SLOTS_8H_NAT * 10)) ≤ oldP * (mf * dt) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)
    _ = dt * (oldP * mf) := by rw [Nat.mul_comm mf dt, ← Nat.mul_assoc, Nat.mul_comm oldP dt, Nat.mul_assoc]
    _ < FUND_DEN_NAT := h

/-- **R4 (`pCap_unfundable`, Core-inherent, exact)**: if even `maxStaleness` slots cannot pay a unit, no update Core accepts before its Op 14
    wind-down (gap `≤ maxStaleness`) ever pays funding. -/
theorem pCap_unfundable (oldP mf maxStal : Nat) (h : maxStal * (oldP * mf) < FUND_DEN_NAT) :
    ∀ dt, dt ≤ maxStal → pCapNat oldP mf dt = 0 := fun dt hd =>
  pCap_zero_below_G oldP mf dt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hd) h)

/-! #### Tracking bound (council r6 veto): a run-level model of the mark under an every-slot keeper

One slot: the target moves to `x`; the relay's crank is either held or lands, moving the mark toward `x` by at most `room` (the reserved
step: `rmH` on Core's dt = 1 half-clamp slot, i.e. right after a landing, `rmF` otherwise). The funding part of the gate may want any hold
(`wantHold`), but by G7 a non-halved crank is held only while the source is closer than one reserved step (`dist < rmF`). -/

/-- Move `m` toward `x` by at most `r` (Toly's clamp toward the reserved target; never past it). -/
def moveToward (m x r : Nat) : Nat := if m ≤ x then m + min (x - m) r else m - min (m - x) r

theorem dist_moveToward (m x r : Nat) : distNat (moveToward m x r) x = distNat m x - min (distNat m x) r := by
  unfold moveToward distNat
  by_cases h : m ≤ x
  · simp only [h, ite_true]; split <;> omega
  · simp only [h, ite_false]; split <;> omega

structure TrkSlot where
  x : Nat
  rmH : Nat
  rmF : Nat
  wantHold : Bool

/-- State `(mark, previous slot landed)`. A crank right after a landing is on Core's half clamp and may be held for any reason (G6 term);
    any other crank is held only if the funding part wants it AND the source is within one reserved step (G7). -/
def trkStep (s : Nat × Bool) (sl : TrkSlot) : Nat × Bool :=
  if sl.wantHold && (s.2 || decide (distNat s.1 sl.x < sl.rmF)) then (s.1, false)
  else (moveToward s.1 sl.x (if s.2 then sl.rmH else sl.rmF), true)

/-- The invariant: after a landing the mark is within `C` of its target, after a hold within `C + v`. -/
def trkInv (C v xPrev : Nat) (s : Nat × Bool) : Prop := if s.2 then distNat s.1 xPrev ≤ C else distNat s.1 xPrev ≤ C + v

theorem distNat_tri (a b c : Nat) : distNat a c ≤ distNat a b + distNat b c := by unfold distNat; split <;> split <;> split <;> omega

theorem trk_step_inv (C v xPrev : Nat) (s : Nat × Bool) (sl : TrkSlot) (hi : trkInv C v xPrev s)
    (hv : distNat xPrev sl.x ≤ v) (hH : v ≤ sl.rmH) (hF : 2 * v ≤ sl.rmF) (hC : sl.rmF ≤ C) :
    trkInv C v sl.x (trkStep s sl) := by
  obtain ⟨m, lp⟩ := s
  have ht := distNat_tri m xPrev sl.x
  have hmv := dist_moveToward m sl.x sl.rmH
  have hmf := dist_moveToward m sl.x sl.rmF
  unfold trkInv at hi ⊢
  unfold trkStep
  cases lp <;> cases hw : sl.wantHold
  · simp [dist_moveToward] at hi ⊢; omega
  · by_cases hd : distNat m sl.x < sl.rmF
    · simp [hd] at hi ⊢; omega
    · simp [hd, dist_moveToward] at hi ⊢; omega
  · simp [dist_moveToward] at hi ⊢; omega
  · simp at hi ⊢; omega

/-- The source moves at most `v` per slot. -/
def trkChain (v : Nat) : Nat → List TrkSlot → Prop
  | _, [] => True
  | xp, sl :: tl => distNat xp sl.x ≤ v ∧ trkChain v sl.x tl

/-- After every slot the mark is within `C + v` of that slot's source. -/
def trkOk (C v : Nat) : Nat × Bool → List TrkSlot → Prop
  | _, [] => True
  | s, sl :: tl => distNat (trkStep s sl).1 sl.x ≤ C + v ∧ trkOk C v (trkStep s sl) tl

/-- **T1 (`trk_run_bound`, council r6 veto, PROVEN)**: with an every-slot keeper, a source that moves at most `v` per slot, a half-clamp room
    `≥ v` and a full room `≥ 2v`, each at most `C` (one clamp step at the mark), the relay's mark is never more than `C + v` from the
    source after any slot, whatever the funding wants: one Core clamp step plus one slot of source movement. (At Toly's terms, $100, maxMove 5:
    C = 50000 atoms = 5 bp. Round 7, council r7 #4: Core's dt = 1 clamp is `maxMove >>> 1` = 2 bp at maxMove 5, so the half-room premise
    `v ≤ rmH` holds only up to 2 bp per slot (180% per hour) minus the reserve, and between that and half the full room an every-slot
    keeper of r7 fell behind a cadence-2 keeper. Superseded by T1R `trk_gate_run_bound` (round 7), which is stated over the runtime gate,
    has no half-room premise (G10 holds a dt = 1 crank that is a half room behind), and bounds the mark within `C`.) -/
theorem trk_run_bound (C v : Nat) : ∀ (l : List TrkSlot) (xPrev : Nat) (s : Nat × Bool), trkInv C v xPrev s →
    trkChain v xPrev l → (∀ sl ∈ l, v ≤ sl.rmH ∧ 2 * v ≤ sl.rmF ∧ sl.rmF ≤ C) → trkOk C v s l := by
  intro l
  induction l with
  | nil => intros; trivial
  | cons sl tl ih =>
    intro xPrev s hi hch hr
    have h1 := hr sl (List.mem_cons_self ..)
    have hn := trk_step_inv C v xPrev s sl hi hch.1 h1.1 h1.2.1 h1.2.2
    refine ⟨?_, ih sl.x (trkStep s sl) hn hch.2 (fun y hy => hr y (List.mem_cons_of_mem _ hy))⟩
    unfold trkInv at hn; split at hn <;> omega


/-! ### Fix round 7 (council r7 veto, #2, #3, #4): the run bound over the RUNTIME gate, against the raw source

`trk_run_bound` (T1) took the hold as an abstract `wantHold` and the target as an outside sequence. At r7 the target was the relay EWMA, which
a refused crank (a failed transaction) did not advance, so the target depended on the landings (council r7 veto). Round 7 makes every
crank that passes the source checks store the EWMA, once per slot, and turns a refusal into a successful no-CPI hold (`handleCrank`).
With an every-slot keeper the target sequence is then the EWMA of the raw source alone. The model below decides each slot with
`gateRefuses` itself (= `gateRefusesU` by L1), every funding input left arbitrary per slot. -/

/-- One slot of the runtime-gate run model: the target `x` (alpha 0: the raw source; alpha > 0: the EWMA after this slot's blend), Core's
    move budgets on the dt = 1 half clamp (`fH`) and the full clamp (`fF`) with the reserve and lag budget the price plan takes at each
    (`rsvH`/`lrH`, `rsv`/`lr`), the full-clamp hold threshold `rmF`, the hold distance `hd` (fix round 9), and every funding-side gate input,
    unconstrained. -/
structure GSlot where
  x : Nat
  /-- fix round 9: Core's dt = 1 half budget (`maxMove >>> 1` at the mark) and the reserve / lag budget `pricePlanU` takes there -/
  fH : Nat
  rsvH : Nat := 0
  lrH : Nat := 0
  rmF : Nat
  /-- fix round 8: Core's full move budget at this slot (`maxAllowed` at a gap ≥ 2) and the reserve a full-clamp crank would take -/
  fF : Nat := rmF
  rsv : Nat := 0
  /-- fix round 8: the lag budget `min(holdCap, maxAllowed/2)`: the reserve never leaves the mark further than this behind -/
  lr : Nat := 0
  /-- fix round 9: the hold distance `H = ⌈oldP·HOLD_DIST_BPS/10⁴⌉`: a crank at dt ≥ 1 this far or further from the target is never held -/
  hd : Nat
  /-- fix round 9b: the bounded far tracking hold may apply at this slot (runtime `farTrackU` without its distance term: halved, tracking
      limited, a cadence-2 gain `2·fH < fF` and a one-slot cost `fH < hd`); arbitrary in every theorem -/
  farOk : Bool := false
  minFundDt : Nat
  holdDt : Nat
  fits : Bool
  owes : Bool
  owesW : Bool
  pCap : Nat
  remBudget : Nat
  need : Nat
  capHold : Nat
  fundE6 : Nat

/-- Fix round 8 (`pricePlanU`): the step budget of a landing at source distance `d` with move budget `f`, uncut reserve `r` and lag
    budget `l`: `f` beyond `f + l` (no reserve, `plan_post_le`), within it the room `f − min(r, f + l − d)`. -/
def landX (f r l d : Nat) : Nat := if f + l < d then f else f - min (min r (f + l - d)) f

/-- The full-clamp step budget (`k > 0`). -/
def landF (sl : GSlot) (d : Nat) : Nat := landX sl.fF sl.rsv sl.lr d

/-- Fix round 9: the halved step budget (`k = 0`, Core's dt = 1 half clamp): the same plan at the half budget. -/
def landH (sl : GSlot) (d : Nat) : Nat := landX sl.fH sl.rsvH sl.lrH d

/-- P1 in the run model: a landing leaves the mark at most `l` from the target within `f + l`, exactly `d − f` beyond. -/
theorem landX_post (f r l d : Nat) : d - min d (landX f r l d) ≤ (if f + l < d then d - f else l) := by
  unfold landX; split <;> omega

/-- The step budget of this slot's crank from state `(mark, k)`: the halved plan on Core's dt = 1 half clamp, the full plan otherwise. -/
def gRoom (s : Nat × Nat) (sl : GSlot) : Nat :=
  if s.2 = 0 then landH sl (distNat s.1 sl.x) else landF sl (distNat s.1 sl.x)

/-- Is this slot's crank refused (held) from state `(mark, slots since the last landing)`? `dt = k + 1`; `halved` = the previous slot
    landed (Core's dt = 1 half clamp); `trackLim` = the source is at least the hold threshold away (the halved room on the half clamp, as
    `pricePlanU`; `rmF` = `min(reserved room, holdCap)` on the full clamp); `priceUnchanged` = the step is 0. Fix round 9: the hold
    distance rule `near` (`dist < hd`) is AND-ed onto every gate path (`crankHolds`, G15); fix round 9b: or, at a halved slot only, the
  bounded far tracking hold (`farOk` and the target beyond `hd + fF`, runtime `farTrackU`). -/
def gHeld (s : Nat × Nat) (sl : GSlot) : Bool :=
  let thr := if s.2 = 0 then landH sl (distNat s.1 sl.x) else sl.rmF
  (decide (distNat s.1 sl.x < sl.hd) || (decide (s.2 = 0) && sl.farOk && decide (sl.hd + sl.fF < distNat s.1 sl.x))) &&
  gateRefuses (s.2 + 1) sl.minFundDt sl.holdDt (decide (moveToward s.1 sl.x (gRoom s sl) = s.1)) (decide (s.2 = 0))
    (decide (thr ≤ distNat s.1 sl.x)) sl.fits sl.owes sl.owesW sl.pCap sl.remBudget sl.need sl.capHold sl.fundE6

/-- One slot: a hold keeps the mark (`k + 1`), a landing moves it toward the target by at most the step budget (`k = 0`). -/
def gStep (s : Nat × Nat) (sl : GSlot) : Nat × Nat :=
  if gHeld s sl then (s.1, s.2 + 1) else (moveToward s.1 sl.x (gRoom s sl), 0)

/-- The invariant: after a landing the mark is within `C − v` of its target, after a hold within `C`. -/
def gInv (C v xPrev : Nat) (s : Nat × Nat) : Prop := if s.2 = 0 then distNat s.1 xPrev + v ≤ C else distNat s.1 xPrev ≤ C

/-- Fix round 9: the two-level invariant: after a landing the mark is within `A` of its target, after a hold within `B`. -/
def gInv2 (A B xPrev : Nat) (s : Nat × Nat) : Prop := if s.2 = 0 then distNat s.1 xPrev ≤ A else distNat s.1 xPrev ≤ B

theorem gInv_to_gInv2 (B v xPrev : Nat) (s : Nat × Nat) (hi : gInv B v xPrev s) (hvB : v ≤ B) : gInv2 (B - v) B xPrev s := by
  unfold gInv gInv2 at *; split at hi <;> simp_all <;> omega

theorem moveToward_ne (m x r : Nat) (hr : 0 < r) (hd : r ≤ distNat m x) : moveToward m x r ≠ m := by
  unfold moveToward distNat at *; split <;> split at hd <;> omega

/-- G15 in the run model: a held crank is within the hold distance of its target, or (fix round 9b) it is a halved slot whose target is
    beyond the hold distance plus one full clamp step (the bounded far tracking hold). -/
theorem gHeld_near (s : Nat × Nat) (sl : GSlot) (h : gHeld s sl = true) :
    distNat s.1 sl.x < sl.hd ∨ (s.2 = 0 ∧ sl.hd + sl.fF < distNat s.1 sl.x) := by
  unfold gHeld at h; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.1 with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1.1.1, h1.2⟩

theorem gHeld_halved_track (m : Nat) (sl : GSlot) (hd : landH sl (distNat m sl.x) ≤ distNat m sl.x) (hn : distNat m sl.x < sl.hd)
    (hh : 2 ≤ sl.holdDt) : gHeld (m, 0) sl = true := by
  have := gate_halved_tracking_held 1 sl.minFundDt sl.holdDt (decide (moveToward m sl.x (gRoom (m, 0) sl) = m)) sl.fits sl.owes sl.owesW
    sl.pCap sl.remBudget sl.need sl.capHold sl.fundE6 (by omega)
  have e2 : decide (landH sl (distNat m sl.x) ≤ distNat m sl.x) = true := by simpa using hd
  have e3 : decide (distNat m sl.x < sl.hd) = true := by simpa using hn
  simp only [gHeld, ite_true, e2, e3, Bool.true_and, Bool.true_or]; simpa using this

/-- G7 in the run model: a full-clamp crank at least the hold threshold from the target that would move the mark is never held. -/
theorem gHeld_full_track (m k : Nat) (sl : GSlot) (hk : k ≠ 0) (hne : moveToward m sl.x (gRoom (m, k) sl) ≠ m)
    (hd : sl.rmF ≤ distNat m sl.x) : gHeld (m, k) sl = false := by
  have := gate_tracking_lands (k + 1) sl.minFundDt sl.holdDt sl.fits sl.owes sl.owesW sl.pCap sl.remBudget sl.need sl.capHold sl.fundE6
  have e1 : decide (moveToward m sl.x (gRoom (m, k) sl) = m) = false := by simpa using hne
  have e2 : decide (sl.rmF ≤ distNat m sl.x) = true := by simpa using hd
  simp only [gHeld, hk, ite_false, e1, e2, Bool.and_eq_false_iff]; exact Or.inr this

theorem moveToward_eq_self (m x r : Nat) (h : moveToward m x r = m) : distNat m x = 0 ∨ r = 0 := by
  unfold moveToward distNat at *; split at h <;> split <;> omega

/-- One slot of T1R (fix rounds 8-9), two-level form. After a landing the mark is within `A` of its target, after a hold within `B`.
    Premises per slot: `A + v ≤ B` (a halved slot after a landing), `B + v ≤ fF + A` (a full-clamp landing beyond its budget leaves
    `D − fF`), the lag budgets `lr, lrH ≤ A`, the full-clamp threshold `rmF ≤ B`, and (fix round 9, the hold-distance rule) `v ≤ fH` (Core
    alone's every-slot speed limit) or `A + v < hd` (the G10 hold to the full clamp is within the hold distance). -/
theorem gStep_inv2 (A B v xPrev : Nat) (s : Nat × Nat) (sl : GSlot) (hi : gInv2 A B xPrev s)
    (hv : distNat xPrev sl.x ≤ v) (hAB : A + v ≤ B) (hF : B + v ≤ sl.fF + A) (hT : sl.rmF ≤ B) (hR : sl.lr ≤ A) (hRH : sl.lrH ≤ A)
    (hHD : v ≤ sl.fH ∨ A + v < sl.hd) (hh : 2 ≤ sl.holdDt) :
    gInv2 A B sl.x (gStep s sl) ∧ distNat (gStep s sl).1 sl.x ≤ B := by
  obtain ⟨m, k⟩ := s
  have ht := distNat_tri m xPrev sl.x
  unfold gInv2 at hi
  by_cases hk : k = 0
  · subst hk
    simp only [ite_true] at hi
    have hroom : gRoom (m, 0) sl = landH sl (distNat m sl.x) := by simp [gRoom]
    have hmH := dist_moveToward m sl.x (gRoom (m, 0) sl)
    have hpost := landX_post sl.fH sl.rsvH sl.lrH (distNat m sl.x)
    cases hg : gHeld (m, 0) sl
    · -- a halved landing: within the halved room it reaches the target; a tracking-limited one lands only at the hold distance or beyond
      simp only [gStep, gInv2, hg, Bool.false_eq_true, ite_false, ite_true]
      rw [hmH, hroom]
      rcases Nat.lt_or_ge (distNat m sl.x) (landH sl (distNat m sl.x)) with h | h
      · omega
      · have hfar : sl.hd ≤ distNat m sl.x := by
          rcases Nat.lt_or_ge (distNat m sl.x) sl.hd with h2 | h2
          · rw [gHeld_halved_track m sl h h2 hh] at hg; exact absurd hg (by simp)
          · exact h2
        have hvH : v ≤ sl.fH := by rcases hHD with h3 | h3; exact h3; omega
        unfold landH at h ⊢; split at hpost <;> omega
    · simp only [gStep, gInv2, hg]; simp; omega
  · simp only [hk, ite_false] at hi
    have hmF := dist_moveToward m sl.x (gRoom (m, k) sl)
    have hroom : gRoom (m, k) sl = landF sl (distNat m sl.x) := by simp [gRoom, hk]
    cases hg : gHeld (m, k) sl
    · -- a landing: beyond `fF + lr` Core's full clamp (`D − fF ≤ A`), within it at most the lag budget is left
      simp only [gStep, gInv2, hg, Bool.false_eq_true, ite_false, ite_true]
      rw [hmF, hroom]; unfold landF landX; split <;> omega
    · -- a held full-clamp crank is within the hold threshold (G7), or would not move the mark
      have hnt : distNat m sl.x ≤ B := by
        rcases Nat.lt_or_ge (distNat m sl.x) sl.rmF with h | h
        · omega
        · by_cases hne : moveToward m sl.x (gRoom (m, k) sl) = m
          · rcases moveToward_eq_self m sl.x _ hne with h0 | h0
            · omega
            · rw [hroom] at h0; unfold landF landX at h0; split at h0 <;> omega
          · rw [gHeld_full_track m k sl hk hne h] at hg; exact absurd hg (by simp)
      simp only [gStep, gInv2, hg]; simp; omega

theorem gInv2_to_gInv (B v xPrev : Nat) (s : Nat × Nat) (hi : gInv2 (B - v) B xPrev s) (hvB : v ≤ B) : gInv B v xPrev s := by
  unfold gInv gInv2 at *; split at hi <;> simp_all <;> omega

/-- One slot of T1R in the one-level form (`A = B − v`), for T1S. -/
theorem gStep_inv (B v xPrev : Nat) (s : Nat × Nat) (sl : GSlot) (hi : gInv B v xPrev s)
    (hv : distNat xPrev sl.x ≤ v) (hF : 2 * v ≤ sl.fF) (hT : sl.rmF ≤ B) (hR : sl.lr + v ≤ B) (hRH : sl.lrH + v ≤ B)
    (hHD : v ≤ sl.fH ∨ B < sl.hd) (hh : 2 ≤ sl.holdDt) :
    gInv B v sl.x (gStep s sl) ∧ distNat (gStep s sl).1 sl.x ≤ B := by
  have hvB : v ≤ B := by omega
  have := gStep_inv2 (B - v) B v xPrev s sl (gInv_to_gInv2 B v xPrev s hi hvB) hv (by omega) (by omega) hT (by omega) (by omega)
    (by rcases hHD with h1 | h1; exact Or.inl h1; exact Or.inr (by omega)) hh
  exact ⟨gInv2_to_gInv B v sl.x _ this.1 hvB, this.2⟩

/-- The target moves at most `v` per slot. -/
def gChain (v : Nat) : Nat → List GSlot → Prop
  | _, [] => True
  | xp, sl :: tl => distNat xp sl.x ≤ v ∧ gChain v sl.x tl

/-- After every slot the mark is within `C` of that slot's target. -/
def gOk (C : Nat) : Nat × Nat → List GSlot → Prop
  | _, [] => True
  | s, sl :: tl => distNat (gStep s sl).1 sl.x ≤ C ∧ gOk C (gStep s sl) tl

/-- **T1R2 (`trk_gate_run_bound2`, fix round 9, PROVEN)**: the two-level run bound. With an every-slot keeper, whatever every funding
    input of the RUNTIME gate is on every slot, a target that moves at most `v` per slot, and per slot `A + v ≤ B`, `B + v ≤ fF + A`
    (so `2v ≤ fF`: Core's full clamp, the speed limit of a cadence-2 Core keeper), `lr, lrH ≤ A`, `rmF ≤ B`, `v ≤ fH` or `A + v < hd`, and a
    hold window of at least 2 slots: the relay's mark is within `B` of the target after every slot. Take `B = max(rmF, lr + v)` and
    `A = max(lr, B + v − fF)`. -/
theorem trk_gate_run_bound2 (A B v : Nat) : ∀ (l : List GSlot) (xPrev : Nat) (s : Nat × Nat), gInv2 A B xPrev s →
    gChain v xPrev l → (∀ sl ∈ l, A + v ≤ B ∧ B + v ≤ sl.fF + A ∧ sl.rmF ≤ B ∧ sl.lr ≤ A ∧ sl.lrH ≤ A ∧ (v ≤ sl.fH ∨ A + v < sl.hd) ∧
      2 ≤ sl.holdDt) → gOk B s l := by
  intro l
  induction l with
  | nil => intros; trivial
  | cons sl tl ih =>
    intro xPrev s hi hch hr
    have h1 := hr sl (List.mem_cons_self ..)
    have hn := gStep_inv2 A B v xPrev s sl hi hch.1 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1 h1.2.2.2.2.2.2
    exact ⟨hn.2, ih sl.x (gStep s sl) hn.1 hch.2 (fun y hy => hr y (List.mem_cons_of_mem _ hy))⟩

/-- **T1R (`trk_gate_run_bound`, fix rounds 8-9, PROVEN)**: T1R2 with `A = B − v`: with an every-slot keeper, whatever every funding input of
    the RUNTIME gate is on every slot, a target that moves at most `v` per slot with `2v ≤ fF` (a cadence-2 Core keeper's speed limit), and a
    hold window of at least 2 slots, the relay's mark is within `B` of the target after every slot, for any `B` with `rmF ≤ B` (the full-clamp
    hold threshold), `lr + v ≤ B` and `lrH + v ≤ B` (the lag budgets), and (fix round 9) `v ≤ fH` (Core alone's every-slot speed limit;
    the same as `2v ≤ fF` at even maxMove) or `B < hd`. Beyond them (odd maxMove ≥ 11, `fH < v ≤ fF/2`) the relay lands every slot like
    Core alone. The bound that does not grow with `v` is T1H (`trk_hold_dist_bound`). -/
theorem trk_gate_run_bound (B v : Nat) (l : List GSlot) (xPrev : Nat) (s : Nat × Nat) (hi : gInv B v xPrev s) (hch : gChain v xPrev l)
    (hr : ∀ sl ∈ l, 2 * v ≤ sl.fF ∧ sl.rmF ≤ B ∧ sl.lr + v ≤ B ∧ sl.lrH + v ≤ B ∧ (v ≤ sl.fH ∨ B < sl.hd) ∧ 2 ≤ sl.holdDt) :
    gOk B s l := by
  cases l with
  | nil => trivial
  | cons sl0 tl =>
    have hvB : v ≤ B := by have := hr sl0 (List.mem_cons_self ..); omega
    exact trk_gate_run_bound2 (B - v) B v (sl0 :: tl) xPrev s (gInv_to_gInv2 B v xPrev s hi hvB) hch (fun sl h => by
      have := hr sl h
      refine ⟨by omega, by omega, this.2.1, by omega, by omega, by rcases this.2.2.2.2.1 with h1 | h1; exact Or.inl h1; exact Or.inr (by omega),
        this.2.2.2.2.2⟩)

/-- **T1R-C (`trk_gate_run_bound_C`, fix rounds 8-9)**: under a cadence-2 Core keeper's premise (`2v ≤ fF ≤ C`, one clamp step), with the
    runtime's threshold `rmF ≤ fF`, lag budgets `lr ≤ fF/2`, `lrH ≤ fF/2` (`plan_post_le`), and `v ≤ fH` or `C < hd`, the relay's mark is
    within one clamp step `C` of the target after every slot. -/
theorem trk_gate_run_bound_C (C v : Nat) (l : List GSlot) (xPrev : Nat) (s : Nat × Nat) (hi : gInv C v xPrev s) (hch : gChain v xPrev l)
    (hr : ∀ sl ∈ l, 2 * v ≤ sl.fF ∧ sl.fF ≤ C ∧ sl.rmF ≤ sl.fF ∧ sl.lr ≤ sl.fF / 2 ∧ sl.lrH ≤ sl.fF / 2 ∧ (v ≤ sl.fH ∨ C < sl.hd) ∧
      2 ≤ sl.holdDt) : gOk C s l :=
  trk_gate_run_bound C v l xPrev s hi hch (fun sl h => by
    have := hr sl h
    refine ⟨this.1, by omega, by omega, by omega, this.2.2.2.2.2.1, this.2.2.2.2.2.2⟩)

/-! #### Fix round 9 (council `lean-feedrelay-r9` #1): ONE hold-distance rule, stated against Core alone

r9 #1: the 5 bp hold cap of round 8 bounded the full-clamp hold only; a dt = 1 halved crank was held whenever Core's cap could not pay its
new whole units (gate branch 4) at any distance up to the half room, so at maxMove 100 with funding at the cap the mark sat one slot's
move (10-49 bp) behind while Core alone tracked exactly. Round 9 puts one rule on EVERY hold path at every dt ≥ 1: a crank whose target is
`H = ⌈oldP·5 bp⌉` or more from the mark is never held (`crankHolds`, G15 `crankHolds_near`; the dt = 0 hold is Core's own same-slot
refusal). In the run model the rule alone (no gate property) gives T1H: wherever Core alone keeps the mark on the target (`v ≤ fH`, its
dt = 1 half clamp), the relay is within `H` of the target after every slot, hence within `H` of Core alone (`relay_vs_core_alone`). -/

/-- One slot of T1H: from a mark within `H` of the previous target, the mark ends within `H` of this slot's target. Premises: the target
    moved at most `v ≤ fH ≤`… (`v ≤ fH`, `v ≤ fF`), the lag budgets and the hold distance at most `H`. No gate property is used. -/
theorem gStep_holdDist (H v xPrev : Nat) (s : Nat × Nat) (sl : GSlot) (hi : distNat s.1 xPrev ≤ H) (hv : distNat xPrev sl.x ≤ v)
    (hvH : v ≤ sl.fH) (hvF : v ≤ sl.fF) (hl : sl.lr ≤ H) (hlH : sl.lrH ≤ H) (hdH : sl.hd ≤ H) (hfar : H + sl.fH ≤ sl.hd + sl.fF) :
    distNat (gStep s sl).1 sl.x ≤ H := by
  obtain ⟨m, k⟩ := s
  have hi' : distNat m xPrev ≤ H := hi
  have ht := distNat_tri m xPrev sl.x
  cases hg : gHeld (m, k) sl
  · have hmv := dist_moveToward m sl.x (gRoom (m, k) sl)
    simp only [gStep, hg, Bool.false_eq_true, ite_false]
    rw [hmv]
    by_cases hk : k = 0
    · subst hk
      have hroom : gRoom (m, 0) sl = landX sl.fH sl.rsvH sl.lrH (distNat m sl.x) := by simp [gRoom, landH]
      have hp := landX_post sl.fH sl.rsvH sl.lrH (distNat m sl.x)
      rw [hroom]; split at hp <;> omega
    · have hroom : gRoom (m, k) sl = landX sl.fF sl.rsv sl.lr (distNat m sl.x) := by simp [gRoom, landF, hk]
      have hp := landX_post sl.fF sl.rsv sl.lr (distNat m sl.x)
      rw [hroom]; split at hp <;> omega
  · -- held: within the hold distance; the far tracking hold needs the target beyond `hd + fF ≥ H + v`, which one slot cannot reach
    have h0 : distNat m sl.x < sl.hd := by
      rcases gHeld_near (m, k) sl hg with h0 | ⟨_, h0⟩
      · exact h0
      · have h0' : sl.hd + sl.fF < distNat m sl.x := h0
        omega
    simp only [gStep, hg, ite_true]; omega

/-- **T1H (`trk_hold_dist_bound`, fix round 9, council r9 #1, PROVEN)**: with an every-slot keeper, whatever the gate and every funding
    input decide on every slot, a target moving at most `v` per slot with `v ≤ fH` (Core's dt = 1 half clamp at the mark: the speed at
    which Core alone, cranked every slot, keeps the mark on the target) and the hold distance and both lag budgets at most `H`: the relay's
    mark is within `H` of the target after EVERY slot, on every hold path (halved, full clamp, funding, no-op, G10) and every dt. With
    the runtime terms (`H = ⌈oldP·5 bp⌉`, `lr = min(H, fF/2)`, `lrH = min(H, fH/2)`, `pricePlanU`) the bound is 5 bp at any maxMove.
    This is a run-model result: the runtime pieces equal the model (L1, L5, L8, L9, L10), but no single lemma states that handleCrank's
    state step is `gStep`.
    Fix round 9b: `H + fH ≤ hd + fF` (each slot's hold distance at most `fF − fH ≥ fH` below `H`, i.e. the price varies by less than
    a half clamp's share of 5 bp over the run) keeps the bounded far tracking hold (`farTrackU`, beyond `hd + fF`) out of the run. -/
theorem trk_hold_dist_bound (H v : Nat) : ∀ (l : List GSlot) (xPrev : Nat) (s : Nat × Nat), distNat s.1 xPrev ≤ H →
    gChain v xPrev l → (∀ sl ∈ l, v ≤ sl.fH ∧ v ≤ sl.fF ∧ sl.lr ≤ H ∧ sl.lrH ≤ H ∧ sl.hd ≤ H ∧ H + sl.fH ≤ sl.hd + sl.fF) → gOk H s l := by
  intro l
  induction l with
  | nil => intros; trivial
  | cons sl tl ih =>
    intro xPrev s hi hch hr
    have h1 := hr sl (List.mem_cons_self ..)
    have hn := gStep_holdDist H v xPrev s sl hi hch.1 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2
    exact ⟨hn, ih sl.x (gStep s sl) hn hch.2 (fun y hy => hr y (List.mem_cons_of_mem _ hy))⟩

theorem moveToward_reach (m x r : Nat) (h : distNat m x ≤ r) : moveToward m x r = x := by
  unfold moveToward distNat at *; split <;> split at h <;> omega

/-- A joint run: each slot's relay inputs and Core alone's dt = 1 half clamp `h` at Core alone's own mark. -/
def jChain (v : Nat) : Nat → List (GSlot × Nat) → Prop
  | _, [] => True
  | xp, p :: tl => distNat xp p.1.x ≤ v ∧ jChain v p.1.x tl

/-- After every slot the relay's mark is within `D` of Core alone's (Toly's clamp toward the same target on every slot, no hold). -/
def jOk (D : Nat) : Nat × Nat → Nat → List (GSlot × Nat) → Prop
  | _, _, [] => True
  | s, c, p :: tl => distNat (gStep s p.1).1 (moveToward c p.1.x p.2) ≤ D ∧ jOk D (gStep s p.1) (moveToward c p.1.x p.2) tl

/-- **T1H-C (`relay_vs_core_alone`, fix round 9, council r9 #1 "stated against Core alone", PROVEN)**: Core alone (Toly's adapter with
    the same target, cranked every slot, its dt = 1 half clamp `h` at its own mark) and the relay start on the target; while the target
    moves at most `v` per slot with `v ≤ h` and `v ≤ fH` (both inside Core alone's every-slot speed limit, at each one's mark), Core alone
    stays exactly on the target and the relay's mark is within `H` (5 bp) of Core alone's after every slot, whatever the funding does.
    This restates T1H (Core alone's lag is 0 under this premise); the comparison with a lagging Core alone is tested, not proven. -/
theorem relay_vs_core_alone (H v : Nat) : ∀ (l : List (GSlot × Nat)) (xPrev : Nat) (s : Nat × Nat), distNat s.1 xPrev ≤ H →
    jChain v xPrev l → (∀ p ∈ l, v ≤ p.2 ∧ v ≤ p.1.fH ∧ v ≤ p.1.fF ∧ p.1.lr ≤ H ∧ p.1.lrH ≤ H ∧ p.1.hd ≤ H ∧ H + p.1.fH ≤ p.1.hd + p.1.fF) →
    jOk H s xPrev l := by
  intro l
  induction l with
  | nil => intros; trivial
  | cons p tl ih =>
    intro xPrev s hi hch hr
    have h1 := hr p (List.mem_cons_self ..)
    have hn := gStep_holdDist H v xPrev s p.1 hi hch.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1 h1.2.2.2.2.2.2
    have hc : moveToward xPrev p.1.x p.2 = p.1.x := moveToward_reach _ _ _ (by have := hch.1; omega)
    refine ⟨by rw [hc]; exact hn, ?_⟩
    rw [hc]; exact ih p.1.x (gStep s p.1) hn hch.2 (fun y hy => hr y (List.mem_cons_of_mem _ hy))

/-- Tracking landings of a run: slots on the full clamp (`k > 0`) whose source is at least the room away and that land. -/
def gTrkCount : Nat × Nat → List GSlot → Nat
  | _, [] => 0
  | s, sl :: tl => (if s.2 ≠ 0 ∧ sl.rmF ≤ distNat s.1 sl.x ∧ gHeld s sl = false then 1 else 0) + gTrkCount (gStep s sl) tl

/-- Total variation of the target over a run. -/
def gTV : Nat → List GSlot → Nat
  | _, [] => 0
  | xp, sl :: tl => distNat xp sl.x + gTV sl.x tl

/-- **T2 (`trk_count_bound`, fix rounds 7-8, council r7 #3, PROVEN)**: over ANY run (any gate decisions), each tracking landing moves the
    mark at least its hold threshold toward the target (`plan_track_moves`; premise `rmF ≤ fF − rsv`, true of the runtime's threshold),
    so the number of tracking landings times the smallest threshold is at most the initial distance plus the target's total variation. On
    a trend of `v` per slot over `T` slots: at most `(d₀ + T·v) / rmin` tracking landings; with G12 and `holdover_count_le` this bounds the
    landings that can leave units unpaid. -/
theorem trk_count_bound (rmin : Nat) : ∀ (l : List GSlot) (xPrev : Nat) (s : Nat × Nat),
    (∀ sl ∈ l, rmin ≤ sl.rmF ∧ sl.rmF ≤ sl.fF - min sl.rsv sl.fF) →
    gTrkCount s l * rmin ≤ distNat s.1 xPrev + gTV xPrev l := by
  intro l
  induction l with
  | nil => intros; simp [gTrkCount, gTV]
  | cons sl tl ih =>
    intro xPrev s hr
    have h1 := hr sl (List.mem_cons_self ..)
    have ih' := ih sl.x (gStep s sl) (fun y hy => hr y (List.mem_cons_of_mem _ hy))
    obtain ⟨m, k⟩ := s
    have ht := distNat_tri m xPrev sl.x
    have hmF := dist_moveToward m sl.x (gRoom (m, k) sl)
    simp only [gTrkCount, gTV] at ih' ⊢
    unfold gStep at ih' ⊢
    cases hg : gHeld (m, k) sl
    · by_cases hk : k = 0
      · subst hk; simp [hg] at ih' ⊢; omega
      · have hroom : gRoom (m, k) sl = landF sl (distNat m sl.x) := by simp [gRoom, hk]
        by_cases ht2 : sl.rmF ≤ distNat m sl.x
        · simp [hg, hk, ht2] at ih' ⊢
          generalize gTrkCount (moveToward m sl.x (gRoom (m, k) sl), 0) tl = n at *
          have hl : sl.rmF ≤ gRoom (m, k) sl := by rw [hroom]; unfold landF landX; split <;> omega
          have e : (1 + n) * rmin = rmin + n * rmin := by rw [Nat.add_mul, Nat.one_mul]
          rw [e]; omega
        · simp [hg, hk, ht2] at ih' ⊢; omega
    · simp [hg] at ih' ⊢; omega


/-! #### The relay EWMA against the raw source (fix round 7, council r7 #2)

Toly's `ewmaBlendU64` moves the EWMA toward the source by `⌈gap·α/10⁴⌉`, never past it. `ewma_step`: if the raw source moves at most `v`
per slot and `(10⁴ − α)·v ≤ α·L`, the EWMA stays within `L` of the raw source and itself moves at most `⌈(L + v)·α/10⁴⌉` per slot. So the
smallest lag is `L = ⌈(10⁴ − α)·v/α⌉`: `v` at α = 5000 (the launcher's minimum), `9v` at α = 1000, `99v` at α = 100. This is Toly's own
smoothing lag: Core alone with the same EWMA and an every-slot keeper has exactly this target. -/

/-- Toly's `ewmaBlendU64` (OracleAdapter.lean:386-399, d8dee78) on `Nat`: move `prev` toward `spot` by `⌈|spot − prev|·α/10⁴⌉`, never past it. -/
def ewmaBlendNat (prev spot a : Nat) : Nat :=
  if prev = 0 ∨ a = 0 ∨ 10000 ≤ a then spot else moveToward prev spot ((distNat prev spot * a + 9999) / 10000)

theorem ewmaBlendU64_eq (prev spot a : UInt64) (hp : prev.toNat < 2 ^ 50) (hs : spot.toNat < 2 ^ 50) :
    (OracleAdapter.ewmaBlendU64 prev spot a).toNat = ewmaBlendNat prev.toNat spot.toNat a.toNat := by
  unfold OracleAdapter.ewmaBlendU64 ewmaBlendNat
  have hB : (Percolator.BPS_DEN : UInt64).toNat = 10000 := by decide
  have e0 : ((prev == 0 || a == 0 || a ≥ Percolator.BPS_DEN) = true) ↔ (prev.toNat = 0 ∨ a.toNat = 0 ∨ 10000 ≤ a.toNat) := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, hB]
    constructor
    · rintro ((h | h) | h)
      · left; simp [h]
      · right; left; simp [h]
      · right; right; exact h
    · rintro (h | h | h)
      · left; left; exact UInt64.toNat_inj.mp (by simpa using h)
      · left; right; exact UInt64.toNat_inj.mp (by simpa using h)
      · right; exact h
  by_cases h : (prev == 0 || a == 0 || a ≥ Percolator.BPS_DEN) = true
  · simp only [h, e0.mp h, ite_true]
  · simp only [h, ite_false, Bool.false_eq_true]
    have hn : ¬ (prev.toNat = 0 ∨ a.toNat = 0 ∨ 10000 ≤ a.toNat) := fun x => h (e0.mpr x)
    simp only [hn, ite_false]
    have ha : a.toNat < 10000 := by omega
    have hb1 : (Percolator.BPS_DEN - 1).toNat = 9999 := by decide
    unfold moveToward distNat
    by_cases hc : spot > prev
    · have hc' : prev.toNat < spot.toNat := UInt64.lt_iff_toNat_lt.mp hc
      simp only [hc, (by omega : prev.toNat ≤ spot.toNat), ite_true]
      have hd : (spot - prev).toNat = spot.toNat - prev.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hc)
      have hm : (spot.toNat - prev.toNat) * a.toNat < 2 ^ 50 * 10000 := by
        calc (spot.toNat - prev.toNat) * a.toNat ≤ (spot.toNat - prev.toNat) * 10000 := Nat.mul_le_mul_left _ (by omega)
          _ < 2 ^ 50 * 10000 := by omega
      have hst : (((spot - prev) * a + (Percolator.BPS_DEN - 1)) / Percolator.BPS_DEN).toNat
          = ((spot.toNat - prev.toNat) * a.toNat + 9999) / 10000 := by
        rw [UInt64.toNat_div, UInt64.toNat_add, UInt64.toNat_mul, hd, hb1, hB,
          Nat.mod_eq_of_lt (by omega : (spot.toNat - prev.toNat) * a.toNat < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (spot.toNat - prev.toNat) * a.toNat + 9999 < 2 ^ 64)]
      split
      · rename_i hl; have hl' := UInt64.lt_iff_toNat_lt.mp hl; rw [hst, hd] at hl'
        rw [UInt64.toNat_add, hst, Nat.mod_eq_of_lt (by omega)]; omega
      · rename_i hl; have hl' : ¬ (_ < _) := fun x => hl (UInt64.lt_iff_toNat_lt.mpr x); rw [hst, hd] at hl'
        rw [UInt64.toNat_add, hd, Nat.mod_eq_of_lt (by omega)]; omega
    · have hc' : spot.toNat ≤ prev.toNat := by
        have : ¬ prev.toNat < spot.toNat := fun x => hc (UInt64.lt_iff_toNat_lt.mpr x)
        omega
      simp only [hc, ite_false]
      have hd : (prev - spot).toNat = prev.toNat - spot.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hc')
      have hm : (prev.toNat - spot.toNat) * a.toNat < 2 ^ 50 * 10000 := by
        calc (prev.toNat - spot.toNat) * a.toNat ≤ (prev.toNat - spot.toNat) * 10000 := Nat.mul_le_mul_left _ (by omega)
          _ < 2 ^ 50 * 10000 := by omega
      have hst : (((prev - spot) * a + (Percolator.BPS_DEN - 1)) / Percolator.BPS_DEN).toNat
          = ((prev.toNat - spot.toNat) * a.toNat + 9999) / 10000 := by
        rw [UInt64.toNat_div, UInt64.toNat_add, UInt64.toNat_mul, hd, hb1, hB,
          Nat.mod_eq_of_lt (by omega : (prev.toNat - spot.toNat) * a.toNat < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (prev.toNat - spot.toNat) * a.toNat + 9999 < 2 ^ 64)]
      by_cases heq : prev.toNat = spot.toNat
      · simp only [(by omega : prev.toNat ≤ spot.toNat), ite_true]
        have : prev = spot := UInt64.toNat_inj.mp heq
        subst this; simp
      have hnl : ¬ prev.toNat ≤ spot.toNat := by omega
      simp only [hnl, ite_false]
      split
      · rename_i hl; have hl' := UInt64.lt_iff_toNat_lt.mp hl; rw [hst, hd] at hl'
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hst]; omega)), hst]; omega
      · rename_i hl; have hl' : ¬ (_ < _) := fun x => hl (UInt64.lt_iff_toNat_lt.mpr x); rw [hst, hd] at hl'
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hd]; omega)), hd]; omega

theorem ewma_step (e r' a L v : Nat) (he : 0 < e) (hD : distNat e r' ≤ L + v) (hk : (10000 - a) * v ≤ a * L) (ha0 : 0 < a) :
    distNat (ewmaBlendNat e r' a) r' ≤ L ∧ distNat e (ewmaBlendNat e r' a) ≤ ((L + v) * a + 9999) / 10000 := by
  unfold ewmaBlendNat
  by_cases hs : e = 0 ∨ a = 0 ∨ 10000 ≤ a
  · simp only [hs, ite_true]
    have h0 : distNat r' r' = 0 := by unfold distNat; simp
    have ha : 10000 ≤ a := by omega
    refine ⟨by omega, ?_⟩
    have : (L + v) * 10000 ≤ (L + v) * a := Nat.mul_le_mul_left _ ha
    have : (L + v) * 10000 / 10000 ≤ ((L + v) * a + 9999) / 10000 := Nat.div_le_div_right (by omega)
    rw [Nat.mul_div_cancel _ (by decide)] at this; omega
  · simp only [hs, ite_false]
    have ha : a < 10000 := by omega
    generalize hd : distNat e r' = d at hD
    have hmv := dist_moveToward e r' ((d * a + 9999) / 10000)
    rw [hd] at hmv
    have hq := Nat.div_add_mod (d * a + 9999) 10000
    have hr := Nat.mod_lt (d * a + 9999) (show 0 < 10000 by decide)
    have hab : (10000 - a) + a = 10000 := by omega
    generalize hb : 10000 - a = b at hk hab
    have hLa : L * b + L * a = L * 10000 := by rw [← Nat.mul_add, hab]
    have hda : d * b + d * a = d * 10000 := by rw [← Nat.mul_add, hab]
    have hdb : d * b ≤ (L + v) * b := Nat.mul_le_mul_right _ hD
    have hda' : d * a ≤ (L + v) * a := Nat.mul_le_mul_right _ hD
    have hmono : (d * a + 9999) / 10000 ≤ ((L + v) * a + 9999) / 10000 := Nat.div_le_div_right (by omega)
    have hLv : (L + v) * b = L * b + v * b := Nat.add_mul _ _ _
    have hvb : v * b = b * v := Nat.mul_comm _ _
    have hLa2 : a * L = L * a := Nat.mul_comm _ _
    have hsym : distNat e (moveToward e r' ((d * a + 9999) / 10000)) = min d ((d * a + 9999) / 10000) := by
      rw [← hd]; unfold moveToward distNat; split <;> split <;> omega
    constructor
    · rw [hmv]; omega
    · rw [hsym]; omega

/-- `ewmaBlendNat` keeps a positive price positive. -/
theorem ewma_pos (e r a : Nat) (he : 0 < e) (hr : 0 < r) : 0 < ewmaBlendNat e r a := by
  unfold ewmaBlendNat; split
  · exact hr
  · unfold moveToward distNat; split <;> omega


/-- One slot of the raw-source run: the gate inputs `p.1` and the raw confidence-checked source price `p.2`; the slot's target `p.1.x` is the
    relay EWMA after this slot's blend, which round 7 stores on EVERY crank of the slot, held or landed (`smoothSource`, `handleCrank`). -/
def rChain (a v : Nat) : Nat → Nat → List (GSlot × Nat) → Prop
  | _, _, [] => True
  | e, rp, p :: tl => 0 < p.2 ∧ distNat rp p.2 ≤ v ∧ p.1.x = ewmaBlendNat e p.2 a ∧ rChain a v p.1.x p.2 tl

/-- After every slot the mark is within `D` of that slot's RAW source. -/
def rOk (D : Nat) : Nat × Nat → List (GSlot × Nat) → Prop
  | _, [] => True
  | s, p :: tl => distNat (gStep s p.1).1 p.2 ≤ D ∧ rOk D (gStep s p.1) tl

/-- **T1S (`trk_raw_bound`, fix round 7, council r7 veto / G1 against the RAW source, PROVEN)**: with an every-slot keeper, the runtime gate
    deciding every slot (any funding inputs), EWMA weight `α > 0` (Toly's `ewmaBlendU64`, outlier clamp off or not binding), a raw source
    moving at most `v` per slot, `(10⁴ − α)·v ≤ α·L`, and the EWMA's per-slot move `vₑ = ⌈(L + v)·α/10⁴⌉` with `2·vₑ ≤` the full reserved
    room `≤ C` (one clamp step) and a hold window ≥ 2: the mark is within `C + L` of the RAW source after every slot. `C` is the relay's
    own term (one clamp step, the hold); `L` is the EWMA's lag, the same as Core alone with that EWMA. At α = 0 the target is the raw
    source and T1R gives `C` (`trk_raw_bound_alpha0`). -/
theorem trk_raw_bound (C L v a : Nat) (ha : 0 < a) (hk : (10000 - a) * v ≤ a * L) :
    ∀ (l : List (GSlot × Nat)) (e r : Nat) (s : Nat × Nat), 0 < e → distNat e r ≤ L →
      gInv C (((L + v) * a + 9999) / 10000) e s → rChain a v e r l →
      (∀ p ∈ l, 2 * (((L + v) * a + 9999) / 10000) ≤ p.1.fF ∧ p.1.rmF ≤ C ∧ p.1.lr + ((L + v) * a + 9999) / 10000 ≤ C ∧
        p.1.lrH + ((L + v) * a + 9999) / 10000 ≤ C ∧ (((L + v) * a + 9999) / 10000 ≤ p.1.fH ∨ C < p.1.hd) ∧
        2 ≤ p.1.holdDt) → rOk (C + L) s l := by
  intro l
  induction l with
  | nil => intros; trivial
  | cons p tl ih =>
    intro e r s he hL hi hch hr
    obtain ⟨hp, hv, hx, hch'⟩ := hch
    have h1 := hr p (List.mem_cons_self ..)
    have ht := distNat_tri e r p.2
    have hst := ewma_step e p.2 a L v he (by omega) hk ha
    rw [← hx] at hst
    have hn := gStep_inv C (((L + v) * a + 9999) / 10000) e s p.1 hi hst.2 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2
    have ht2 := distNat_tri (gStep s p.1).1 p.1.x p.2
    refine ⟨by omega, ih p.1.x p.2 (gStep s p.1) (by rw [hx]; exact ewma_pos e p.2 a he hp) hst.1 hn.1 hch'
      (fun y hy => hr y (List.mem_cons_of_mem _ hy))⟩

/-- **T1S0 (`trk_raw_bound_alpha0`)**: at α = 0 `smoothSource` passes the raw source through, so the target IS the raw source and T1R
    bounds the mark within `C` (one clamp step) of the raw source after every slot, for a source moving at most `v` per slot with
    `2v ≤` the full reserved room `≤ C`. -/
theorem trk_raw_bound_alpha0 (C v : Nat) (l : List GSlot) (r0 : Nat) (s : Nat × Nat) (hi : gInv C v r0 s) (hch : gChain v r0 l)
    (hr : ∀ sl ∈ l, 2 * v ≤ sl.fF ∧ sl.rmF ≤ C ∧ sl.lr + v ≤ C ∧ sl.lrH + v ≤ C ∧ (v ≤ sl.fH ∨ C < sl.hd) ∧ 2 ≤ sl.holdDt) : gOk C s l :=
  trk_gate_run_bound C v l r0 s hi hch hr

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

/-! ### Relay root model (fix round 3): only the registrar changes the root, an entry's identity never changes, retirement is final

`count` entries; entry `i` has an identity `key i` (account, owner, type, feed id, controller snapshot, abstracted to one `Nat`) and a
`live` bit. `register` appends a live entry for a fresh identity and `retire i` clears entry `i`'s live bit; both land only when the
registrar signed (`signed`), like `handleRegisterSource` / `handleRetireSource`. A relay accepts its source only while
`sourceOk` holds (`checkSourceIdentity`). -/

structure RootM where
  count : Nat
  key   : Nat → Nat
  live  : Nat → Bool

inductive RootOp where
  | register (signed fresh : Bool) (k : Nat)
  | retire (signed : Bool) (i : Nat)

def rootStep (m : RootM) : RootOp → RootM
  | .register s f k => if s && f then
      { count := m.count + 1, key := fun j => if j = m.count then k else m.key j,
        live := fun j => if j = m.count then true else m.live j } else m
  | .retire s i => if s && decide (i < m.count) then { m with live := fun j => if j = i then false else m.live j } else m

def rootRun (m : RootM) (ops : List RootOp) : RootM := ops.foldl rootStep m

/-- The relay accepts source identity `k` at entry `i` (`checkSourceIdentity`: index in range, same identity, live). -/
def sourceOk (m : RootM) (i k : Nat) : Bool := decide (i < m.count) && decide (m.key i = k) && m.live i

/-- **I1 (`root_unsigned_noop`)**: an operation the registrar did not sign changes nothing. -/
theorem root_unsigned_noop (m : RootM) (f : Bool) (k i : Nat) :
    rootStep m (.register false f k) = m ∧ rootStep m (.retire false i) = m := by
  simp [rootStep]

/-- **I2 (`root_entry_stable`)**: an existing entry keeps its identity through any operation sequence (a registered source can never be
    re-pointed at another account or controller). -/
theorem root_entry_stable (m : RootM) (ops : List RootOp) (i : Nat) (hi : i < m.count) :
    i < (rootRun m ops).count ∧ (rootRun m ops).key i = m.key i := by
  induction ops generalizing m with
  | nil => exact ⟨hi, rfl⟩
  | cons o tl ih =>
    have hs : i < (rootStep m o).count ∧ (rootStep m o).key i = m.key i := by
      cases o with
      | register s f k =>
        have hne : i ≠ m.count := by omega
        cases s <;> cases f <;> simp [rootStep, hne] <;> omega
      | retire s j =>
        cases s <;> simp [rootStep] <;> (try split) <;> simp [hi]
    have := ih (rootStep m o) hs.1
    exact ⟨this.1, this.2.trans hs.2⟩

/-- **I3 (`root_retired_final`)**: a retired entry stays retired whatever happens next, so a relay whose source was retired can never be
    accepted again (`sourceOk` false from then on). -/
theorem root_retired_final (m : RootM) (ops : List RootOp) (i : Nat) (hi : i < m.count) (hr : m.live i = false) :
    (rootRun m ops).live i = false ∧ sourceOk (rootRun m ops) i ((rootRun m ops).key i) = false := by
  have key : ∀ (ops : List RootOp) (m : RootM), i < m.count → m.live i = false → (rootRun m ops).live i = false := by
    intro ops
    induction ops with
    | nil => intro m _ h; exact h
    | cons o tl ih =>
      intro m hi hr
      apply ih (rootStep m o)
      · exact (root_entry_stable m [o] i hi).1
      · have hne : i ≠ m.count := by omega
        cases o with
        | register s f k => cases s <;> cases f <;> simp [rootStep, hne, hr]
        | retire s j =>
          by_cases hij : i = j
          · subst hij; cases s <;> simp [rootStep, hr] <;> split <;> simp [hr]
          · cases s <;> simp [rootStep, hr] <;> split <;> simp [hij, hr]
  have h := key ops m hi hr
  exact ⟨h, by simp [sourceOk, h]⟩

/-! ### Runtime helpers (same shapes as `Companions.Launcher`) -/

def requireNonDup (acc : AccountView) : SolanaM Unit :=
  AccountView.requireNonDup acc PErr.aliasedAccounts

def getClock : SolanaM (UInt64 × UInt64) := OracleAdapter.getClockSlotAndTs

def keyIsZero (p : Ptr) : SolanaM Bool := do
  let a ← loadU64 p 0; let b ← loadU64 p 8; let c ← loadU64 p 16; let d ← loadU64 p 24
  return (a ||| b ||| c ||| d) == 0

/-- `minFundDt` bounds: `1 ≤ minFundDt ≤ maxStaleness / 2` (mirror of `minFundDtOkNat`). `InitRelay` (mode 1) requires it. The
    launcher does NOT call this function: launcher v8 `checkRelayOracle` tests `minFundDt ∈ [1, 600]` and `2·minFundDt ≤ maxStaleness`
    at `Activate`, which `minFundDtOk_eq_launcher` proves equal to this bound plus the launcher's own `≤ 600` cap. -/
def minFundDtOk (minFundDt maxStal : UInt64) : Bool := minFundDt >= 1 && minFundDt <= (maxStal >>> 1)

/-- Hard cap on the whole funding units kept in `fundCarry` (`2^27`): keeps `units · FUND_DEN + frac < 2^64`. The semantic bound
    (`capHold`, Core's cap over the hold window) is far below it for any real market. -/
def CARRY_MAX_UNITS : UInt64 := 0x8000000

/-- Funding carry denominator `POS_SCALE * SLOTS_PER_8H` (runtime mirror of `FUND_DEN_NAT`). -/
def FUND_DEN : UInt64 := POS_SCALE * SLOTS_PER_8H

/-! ### The runtime gate and funding split as pure functions (fix round 4, council r4 #5)

`handleCrank` calls exactly `gateRefusesU` and `fundSplitU`; `gateRefusesU_eq` and `fundSplitU_eq` prove them equal to the `Nat`
model (`gateRefuses`, `fundStep`) over the whole `UInt64` range, so the run theorems (`gatedRun_*`) describe what the program does.
The per-crank bound is `carryMaxW`, which moves with the price: see `drop_needs_exempt_or_shrunk`. -/

/-- The crank gate over `UInt64` (`handleCrank` refuses with `tooSoon` when this is true). -/
def HOLD_UNITS : UInt64 := 256

def gateRefusesU (dt minFundDt holdDt : UInt64) (priceUnchanged halved trackLim fits owes owesW : Bool) (pCap remBudget need capHold fundE6 : UInt64) : Bool :=
  (dt < minFundDt && priceUnchanged) ||
  (dt < holdDt && priceUnchanged && fundE6 == 0 && owes && capHold > 0) ||
  (dt < holdDt && !trackLim && fits && pCap < HOLD_UNITS && capHold > 0 &&
    ((remBudget > 0 && pCap <= remBudget && pCap < need) || (fundE6 == 0 && owesW))) ||
  (halved && dt < holdDt && ((if pCap < remBudget then pCap else remBudget) < need || trackLim))

/-- **L1 (`gateRefusesU_eq`)**: the runtime gate is `gateRefuses` on the numbers. -/
theorem gateRefusesU_eq (dt minFundDt holdDt : UInt64) (pu ha tl ft ow owW : Bool) (pCap remBudget need capHold fe : UInt64) :
    gateRefusesU dt minFundDt holdDt pu ha tl ft ow owW pCap remBudget need capHold fe =
    gateRefuses dt.toNat minFundDt.toNat holdDt.toNat pu ha tl ft ow owW pCap.toNat remBudget.toNat need.toNat capHold.toNat fe.toNat := by
  unfold gateRefusesU gateRefuses
  have hmin : (if pCap < remBudget then pCap else remBudget).toNat = min pCap.toNat remBudget.toNat := by
    split
    · rename_i h; rw [UInt64.lt_iff_toNat_lt] at h; omega
    · rename_i h; rw [UInt64.lt_iff_toNat_lt] at h; omega
  have e1 : decide ((if pCap < remBudget then pCap else remBudget) < need) = decide (min pCap.toNat remBudget.toNat < need.toNat) := by
    rw [← hmin]; simp only [UInt64.lt_iff_toNat_lt]
  have e3 : (fe == 0) = decide (fe.toNat = 0) := by
    by_cases h : fe = 0
    · subst h; rfl
    · have : fe.toNat ≠ 0 := fun h0 => h (UInt64.toNat_inj.mp (by simpa using h0))
      simp [h, this]
  rw [e1, e3]
  simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_zero] at *
  simp only [show HOLD_UNITS.toNat = HOLD_UNITS_NAT from rfl]

/-- The funding split of one crank (everything `handleCrank` does between the netted owed amount `(oW, oF)` and the stored carry):
    `fundE6 = min(oW, Core's fundCap)`, the unpaid whole units kept up to the bound `carryMaxW`, the carry `keepW·DEN + oF`. -/
def fundSplitU (oW oF fundCap carryMaxW : UInt64) : UInt64 × UInt64 × UInt64 :=
  let fundE6 := if oW < fundCap then oW else fundCap
  let restW := oW - fundE6
  let keepW := if restW < carryMaxW then restW else carryMaxW
  (fundE6, keepW, keepW * FUND_DEN + oF)

/-- **L2 (`fundSplitU_eq`)**: with the owed amount `o = oW·DEN + oF` (`oF < DEN`) and a bound within `CARRY_MAX_UNITS`, the runtime
    split is `fundStep o fundCap carryMaxW` exactly: the amount paid and the stored carry. -/
theorem fundSplitU_eq (oW oF fundCap carryMaxW : UInt64) (hF : oF.toNat < FUND_DEN_NAT)
    (hb : carryMaxW.toNat ≤ 0x8000000) :
    (fundSplitU oW oF fundCap carryMaxW).1.toNat = (fundStep (oW.toNat * FUND_DEN_NAT + oF.toNat) fundCap.toNat carryMaxW.toNat).1 ∧
    (fundSplitU oW oF fundCap carryMaxW).2.2.toNat = (fundStep (oW.toNat * FUND_DEN_NAT + oF.toNat) fundCap.toNat carryMaxW.toNat).2 := by
  have hD : FUND_DEN.toNat = 72000000000 := by decide
  unfold fundSplitU fundStep
  rw [fund_den_eq] at *
  have hk : ∀ x : UInt64, x.toNat ≤ 0x8000000 → (x * FUND_DEN).toNat = x.toNat * 72000000000 := fun x hx => by
    rw [UInt64.toNat_mul, hD]; exact Nat.mod_eq_of_lt (by omega)
  have hlt1 : ∀ a b : UInt64, (if a < b then a else b).toNat = min a.toNat b.toNat := fun a b => by
    split
    · rename_i h; rw [UInt64.lt_iff_toNat_lt] at h; omega
    · rename_i h; rw [UInt64.lt_iff_toNat_lt] at h; omega
  have hf := hlt1 oW fundCap
  have hdiv : (oW.toNat * 72000000000 + oF.toNat) / 72000000000 = oW.toNat := by omega
  simp only [hdiv]
  have hr : (oW - (if oW < fundCap then oW else fundCap)).toNat = oW.toNat - min oW.toNat fundCap.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hf]; omega), hf]
  have hkeep := hlt1 (oW - (if oW < fundCap then oW else fundCap)) carryMaxW
  rw [hr] at hkeep
  refine ⟨hf, ?_⟩
  show ((if oW - (if oW < fundCap then oW else fundCap) < carryMaxW then oW - (if oW < fundCap then oW else fundCap) else carryMaxW) * FUND_DEN + oF).toNat = _
  rw [UInt64.toNat_add, hk _ (by omega), hkeep]
  have := hf
  split <;> omega

/-- The price target of one crank with the funding reserve (fix round 5): `target` moved away from `oldP` by at most `maxAllowed − reserve`
    (saturating), in the shape of Toly's `computeCrankStep` clamp (`oldP − s`, floor 1). `handleCrank` hands it to `computeCrankStep` as the
    target; it is not used for an empty market (which snaps) or a zero reserve. -/
def reserveTargetU (oldP target maxAllowed reserve : UInt64) : UInt64 :=
  let room := if reserve < maxAllowed then maxAllowed - reserve else 0
  if target >= oldP then
    let raw := target - oldP
    oldP + (if raw < room then raw else room)
  else
    let raw := oldP - target
    let s := if raw < room then raw else room
    if oldP > s then oldP - s else 1

theorem ite_lt_toNat (a b : UInt64) : (if a < b then a else b).toNat = min a.toNat b.toNat := by
  split
  · rename_i h; rw [UInt64.lt_iff_toNat_lt] at h; omega
  · rename_i h; rw [UInt64.lt_iff_toNat_lt] at h; omega

/-- **L3 (`reserveTargetU_dist`)**: the runtime reserved target moves the mark exactly `stepNat` (Core's clamp limited to `maxAllowed − reserve`),
    when the budget fits the price (`maxAllowed < oldP`, no overflow: Core's `maxMoveBps ≤ 1500`). -/
theorem reserveTargetU_dist (oldP target maxAllowed reserve : UInt64)
    (h1 : maxAllowed.toNat < oldP.toNat) (h2 : oldP.toNat + maxAllowed.toNat < 18446744073709551616) :
    distNat oldP.toNat (reserveTargetU oldP target maxAllowed reserve).toNat =
      stepNat oldP.toNat target.toNat maxAllowed.toNat reserve.toNat := by
  have hroom : (if reserve < maxAllowed then maxAllowed - reserve else 0).toNat = maxAllowed.toNat - min reserve.toNat maxAllowed.toNat := by
    split
    · rename_i h; rw [UInt64.lt_iff_toNat_lt] at h
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)]; omega
    · rename_i h; rw [UInt64.lt_iff_toNat_lt] at h; simp; omega
  unfold reserveTargetU stepNat distNat
  dsimp only
  generalize (if reserve < maxAllowed then maxAllowed - reserve else 0) = room at *
  have hro : room.toNat ≤ maxAllowed.toNat := by omega
  by_cases hg : oldP ≤ target
  · have hg' : oldP.toNat ≤ target.toNat := UInt64.le_iff_toNat_le.mp hg
    have hge : target ≥ oldP := hg
    have hraw : (target - oldP).toNat = target.toNat - oldP.toNat := UInt64.toNat_sub_of_le _ _ hg
    have hm := ite_lt_toNat (target - oldP) room
    rw [hraw] at hm
    simp only [hge, ite_true]
    generalize (if target - oldP < room then target - oldP else room) = s at *
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have e1 : oldP.toNat ≤ oldP.toNat + s.toNat := by omega
    simp only [e1, hg', ite_true]
    omega
  · have hg' : ¬ oldP.toNat ≤ target.toNat := fun h => hg (UInt64.le_iff_toNat_le.mpr h)
    have hge : ¬ (target ≥ oldP) := hg
    have hlt : target.toNat < oldP.toNat := by omega
    have hraw : (oldP - target).toNat = oldP.toNat - target.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    have hm := ite_lt_toNat (oldP - target) room
    rw [hraw] at hm
    simp only [hge, ite_false]
    generalize (if oldP - target < room then oldP - target else room) = s at *
    have hgt : s < oldP := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hgt' : oldP > s := hgt
    simp only [hgt', ite_true]
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    simp only [hg', ite_false]
    split <;> omega

/-- The runtime reserve: `min(pCap, owedWhole, maxAllowed/2)` (`reserveOf`). -/
def reserveOfU (pCap oW maxAllowed : UInt64) : UInt64 :=
  let r := if pCap < oW then pCap else oW
  let h := maxAllowed >>> 1
  if r < h then r else h

/-- **L4 (`reserveOfU_eq`)**: the runtime reserve is `reserveOf` on the numbers. -/
theorem reserveOfU_eq (pCap oW maxAllowed : UInt64) :
    (reserveOfU pCap oW maxAllowed).toNat = reserveOf pCap.toNat oW.toNat maxAllowed.toNat := by
  have hs : (maxAllowed >>> 1).toNat = maxAllowed.toNat / 2 := by
    rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have h1 := ite_lt_toNat pCap oW
  unfold reserveOfU reserveOf
  dsimp only
  generalize (if pCap < oW then pCap else oW) = r at *
  have h2 := ite_lt_toNat r (maxAllowed >>> 1)
  rw [h2, hs, h1]

/-! ### Fix round 8 (council `lean-feedrelay-r8` FAIL 6.67, 0 vetoes): price first beyond one clamp step; a 5 bp hold distance; dt = 0 holds

The price side of one crank is the pure `pricePlanU` (`handleCrank` calls exactly it; `pricePlanU_eq` is its `Nat` reading):
- r8 #2 (Risk): the funding reserve may leave the mark at most `lagCap = min(holdCap, maxAllowed/2)` behind the target after a landing
  (a fixed lag budget, not one reserve per landing): the reserve is cut to `maxAllowed + lagCap − dist`, and dropped once the source is
  more than `maxAllowed + lagCap` away, where the crank takes Toly's full clamp as Core alone does and the funding stays in the carry.
  So on Core's own speed limit the relay pays funding until the budget is used and never drifts (`plan_post_le`, T1R below); an
  ordinary trend keeps the whole reserve (the source is within `maxAllowed − reserve + v` at its landing).
- r8 #4 (Risk): the hold threshold on Core's full clamp is `min(reserved room, ⌈oldP·HOLD_DIST_BPS/10⁴⌉)` (5 bp): a crank whose source is
  5 bp or more from the mark is tracking-limited and lands. Unchanged at maxMove ≤ 5 (the room is already ≤ 5 bp). Core's dt = 1 half clamp
  keeps the room threshold (G10 holds a dt = 1 crank a half room behind to dt = 2, where the full clamp moves it further).
- r8 #1 (G6): a crank at `dt = 0` (Core already took an update in this slot, or the clock is behind it) is a hold (`crankHoldsU`): Core
  refuses a same-slot update (`oracleSameSlot` 126, SimpleOps.lean:191-193), so the crank succeeds without the CPI and a user transaction
  it is bundled in never fails for it. The EWMA tag already makes a second crank in the slot reuse the stored blend. -/

/-- The fixed hold distance (fix round 8; fix round 9: on every hold path): no crank at dt ≥ 1 is held while its target is this far
    (`⌈oldP·5/10⁴⌉`, 5 bp of the mark) or more from the mark (`crankHolds`, G15 `crankHolds_near`). Round 8 applied it to the full-clamp
    threshold only; a dt = 1 halved hold could keep the mark up to the half room (49 bp at maxMove 100) off (council r9 #1). -/
def HOLD_DIST_BPS : UInt64 := 5

/-- The price side of one crank (fix round 8): returns `(reserve, target', trackLim)`. `reserve` = `reserveOfU` cut so that the reserved
    step leaves the mark at most `lagCap = min(holdCap, maxAllowed/2)` from the target (`maxAllowed + lagCap − dist`), 0 beyond
    `maxAllowed + lagCap`; `target'` = the target pulled back by the reserve (`reserveTargetU`; unchanged for an empty market or a zero
    reserve); `trackLim` = the source is at least the hold threshold from the mark (`halved`: the reserved room; else
    `min(reserved room, holdCap)`, `holdCap` = `⌈oldP·HOLD_DIST_BPS/10⁴⌉`). -/
def pricePlanU (oldP target maxAllowed pCap oW holdCap : UInt64) (halved isEmpty : Bool) : UInt64 × UInt64 × Bool :=
  let dist := if target >= oldP then target - oldP else oldP - target
  let half := maxAllowed >>> 1
  let lagCap := if holdCap < half then holdCap else half
  let r0 := reserveOfU pCap oW maxAllowed
  let reserve := if dist > maxAllowed + lagCap then 0 else (let b := maxAllowed + lagCap - dist; if r0 < b then r0 else b)
  let room := if reserve < maxAllowed then maxAllowed - reserve else 0
  let thr := if halved then room else (if holdCap < room then holdCap else room)
  let target' := if isEmpty || reserve == 0 then target else reserveTargetU oldP target maxAllowed reserve
  (reserve, target', dist >= thr)

/-- The `Nat` reading of `pricePlanU`: `(reserve, the mark's step toward the target, trackLim)`. -/
def pricePlan (oldP target maxAllowed pCap oW holdCap : Nat) (halved : Bool) : Nat × Nat × Bool :=
  let d := distNat oldP target
  let lc := min holdCap (maxAllowed / 2)
  let r := if maxAllowed + lc < d then 0 else min (reserveOf pCap oW maxAllowed) (maxAllowed + lc - d)
  let room := maxAllowed - min r maxAllowed
  (r, stepNat oldP target maxAllowed r, decide ((if halved then room else min holdCap room) ≤ d))

/-- **P1 (`plan_post_le`, fix round 8, council r8 #2)**: the mark's distance to the target after the planned step is at most the lag budget
    `min(holdCap, maxAllowed/2)` while the source is within `maxAllowed` + that budget, and exactly `dist − maxAllowed` beyond it (Core's
    own full clamp: no reserve). -/
theorem plan_post_le (oldP target maxAllowed pCap oW holdCap : Nat) (ha : Bool) :
    distNat oldP target - (pricePlan oldP target maxAllowed pCap oW holdCap ha).2.1 ≤
      (if maxAllowed + min holdCap (maxAllowed / 2) < distNat oldP target then distNat oldP target - maxAllowed
       else min holdCap (maxAllowed / 2)) := by
  unfold pricePlan stepNat
  dsimp only
  split <;> omega

/-- **P2 (`plan_reserve_le`)**: the reserve is at most half the move budget and at most Core's per-update cap `pCap` (so at most `pCap`
    atoms of lag per landing, `reserve_lag_le`). -/
theorem plan_reserve_le (oldP target maxAllowed pCap oW holdCap : Nat) (ha : Bool) :
    (pricePlan oldP target maxAllowed pCap oW holdCap ha).1 ≤ maxAllowed / 2 ∧ (pricePlan oldP target maxAllowed pCap oW holdCap ha).1 ≤ pCap := by
  unfold pricePlan reserveOf; dsimp only; split <;> omega

/-- **P2b (`plan_full_reserve`)**: within the move budget minus the reserve plus the lag budget the reserve is the whole `reserveOf` (an
    ordinary trend's landing pays exactly as in round 7, `reserve_pays_exact`). -/
theorem plan_full_reserve (oldP target maxAllowed pCap oW holdCap : Nat) (ha : Bool)
    (h : distNat oldP target + reserveOf pCap oW maxAllowed ≤ maxAllowed + min holdCap (maxAllowed / 2)) :
    (pricePlan oldP target maxAllowed pCap oW holdCap ha).1 = reserveOf pCap oW maxAllowed := by
  unfold pricePlan; dsimp only; split <;> omega

/-- **P3 (`plan_track_moves`)**: a tracking-limited crank moves the mark at least its hold threshold toward the target (at least
    `min(holdCap, reserved room)` on the full clamp), so T2's count bound applies with that threshold. -/
theorem plan_track_moves (oldP target maxAllowed pCap oW holdCap : Nat)
    (ht : (pricePlan oldP target maxAllowed pCap oW holdCap false).2.2 = true) :
    min holdCap (maxAllowed - min (pricePlan oldP target maxAllowed pCap oW holdCap false).1 maxAllowed) ≤
      (pricePlan oldP target maxAllowed pCap oW holdCap false).2.1 := by
  unfold pricePlan stepNat at *
  simp only [decide_eq_true_eq, Bool.false_eq_true, ite_false] at ht ⊢
  split at ht <;> split <;> omega

/-- **L7 (`plan_room_eq_landF`, fix round 8, council r8 #5 LOW: the price plan tied to the run model)**: with the run model's slot
    terms read from the crank (`fF` = Core's full budget, `lr` = the lag budget, `rsv` = the uncut reserve `reserveOf`), the room the
    runtime plan leaves for the price step is exactly the model's step budget `landF` at the same source distance, so `gStep`'s
    landing is the crank's (with L5 `pricePlanU_eq` for the UInt64 side). -/
theorem plan_room_eq_landF (oldP target maxAllowed pCap oW holdCap : Nat) (ha : Bool) (sl : GSlot) (hf : sl.fF = maxAllowed)
    (hl : sl.lr = min holdCap (maxAllowed / 2)) (hr : sl.rsv = reserveOf pCap oW maxAllowed) :
    maxAllowed - min (pricePlan oldP target maxAllowed pCap oW holdCap ha).1 maxAllowed = landF sl (distNat oldP target) := by
  unfold pricePlan landF landX
  simp only [hf, hl, hr]
  split <;> simp

/-- **L7b (`plan_room_eq_landH`, fix round 9)**: the same tie on Core's dt = 1 half clamp: with `fH` = the halved budget, `lrH` its lag
    budget and `rsvH` the uncut reserve there, the room of the halved plan is the run model's halved step budget `landH`. -/
theorem plan_room_eq_landH (oldP target maxAllowed pCap oW holdCap : Nat) (sl : GSlot) (hf : sl.fH = maxAllowed)
    (hl : sl.lrH = min holdCap (maxAllowed / 2)) (hr : sl.rsvH = reserveOf pCap oW maxAllowed) :
    maxAllowed - min (pricePlan oldP target maxAllowed pCap oW holdCap true).1 maxAllowed = landH sl (distNat oldP target) := by
  unfold pricePlan landH landX
  simp only [hf, hl, hr]
  split <;> simp

/-- **L5 (`pricePlanU_eq`, fix round 8, O11 for the price side)**: the runtime plan is `pricePlan` on the numbers: the same reserve, the
    clamp toward the planned target (`min(dist, maxAllowed)`, Toly's `computeCrankStep` on a non-empty market) moves the mark exactly the
    model's step (`reserveTargetU_dist`), and the same `trackLim`, when the budget fits the
    price (`maxAllowed < oldP`, no overflow) and the market is not empty. -/
theorem pricePlanU_eq (oldP target maxAllowed pCap oW holdCap : UInt64) (ha : Bool)
    (h1 : maxAllowed.toNat < oldP.toNat) (h2 : oldP.toNat + maxAllowed.toNat < 18446744073709551616) :
    (pricePlanU oldP target maxAllowed pCap oW holdCap ha false).1.toNat
      = (pricePlan oldP.toNat target.toNat maxAllowed.toNat pCap.toNat oW.toNat holdCap.toNat ha).1 ∧
    min (distNat oldP.toNat (pricePlanU oldP target maxAllowed pCap oW holdCap ha false).2.1.toNat) maxAllowed.toNat
      = (pricePlan oldP.toNat target.toNat maxAllowed.toNat pCap.toNat oW.toNat holdCap.toNat ha).2.1 ∧
    (pricePlanU oldP target maxAllowed pCap oW holdCap ha false).2.2
      = (pricePlan oldP.toNat target.toNat maxAllowed.toNat pCap.toNat oW.toNat holdCap.toNat ha).2.2 := by
  unfold pricePlanU pricePlan
  dsimp only
  have hdist : (if target >= oldP then target - oldP else oldP - target).toNat = distNat oldP.toNat target.toNat := by
    unfold distNat
    by_cases hg : oldP ≤ target
    · have hg' : oldP.toNat ≤ target.toNat := UInt64.le_iff_toNat_le.mp hg
      have hge : target ≥ oldP := hg
      simp only [hge, ite_true, hg', UInt64.toNat_sub_of_le _ _ hg]
    · have hg' : ¬ oldP.toNat ≤ target.toNat := fun h => hg (UInt64.le_iff_toNat_le.mpr h)
      have hge : ¬ (target ≥ oldP) := hg
      simp only [hge, ite_false, hg']
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
  have hhalf : (maxAllowed >>> 1).toNat = maxAllowed.toNat / 2 := by
    rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have hlc : (if holdCap < maxAllowed >>> 1 then holdCap else maxAllowed >>> 1).toNat = min holdCap.toNat (maxAllowed.toNat / 2) := by
    rw [ite_lt_toNat, hhalf]
  generalize (if holdCap < maxAllowed >>> 1 then holdCap else maxAllowed >>> 1) = lcU at *
  rw [← hlc]
  have hlcle : lcU.toNat ≤ maxAllowed.toNat / 2 := by omega
  have hsum : (maxAllowed + lcU).toNat = maxAllowed.toNat + lcU.toNat := by
    rw [UInt64.toNat_add]; apply Nat.mod_eq_of_lt; omega
  have hstep : ∀ r : Nat, stepNat oldP.toNat target.toNat maxAllowed.toNat r =
      min (if target >= oldP then target - oldP else oldP - target).toNat (maxAllowed.toNat - min r maxAllowed.toNat) := by
    intro r; unfold stepNat; rw [hdist]
  generalize (if target >= oldP then target - oldP else oldP - target) = dd at *
  rw [← hdist]
  have hres : (if dd > maxAllowed + lcU then 0 else
        (if reserveOfU pCap oW maxAllowed < maxAllowed + lcU - dd then reserveOfU pCap oW maxAllowed else maxAllowed + lcU - dd)).toNat
      = (if maxAllowed.toNat + lcU.toNat < dd.toNat then 0 else
          min (reserveOf pCap.toNat oW.toNat maxAllowed.toNat) (maxAllowed.toNat + lcU.toNat - dd.toNat)) := by
    by_cases hc : dd > maxAllowed + lcU
    · have hc' : maxAllowed.toNat + lcU.toNat < dd.toNat := by rw [← hsum]; exact UInt64.lt_iff_toNat_lt.mp hc
      simp only [hc, ite_true, hc', UInt64.toNat_zero]
    · have hc' : ¬ maxAllowed.toNat + lcU.toNat < dd.toNat := fun h => hc (UInt64.lt_iff_toNat_lt.mpr (by rw [hsum]; exact h))
      simp only [hc, ite_false, hc']
      rw [ite_lt_toNat, reserveOfU_eq, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hsum]; omega)), hsum]
  generalize (if dd > maxAllowed + lcU then 0 else
        (if reserveOfU pCap oW maxAllowed < maxAllowed + lcU - dd then reserveOfU pCap oW maxAllowed else maxAllowed + lcU - dd)) = R at *
  generalize (if maxAllowed.toNat + lcU.toNat < dd.toNat then 0 else
          min (reserveOf pCap.toNat oW.toNat maxAllowed.toNat) (maxAllowed.toNat + lcU.toNat - dd.toNat)) = Rn at *
  subst hres
  have hroom : (if R < maxAllowed then maxAllowed - R else 0).toNat = maxAllowed.toNat - min R.toNat maxAllowed.toNat := by
    split
    · rename_i h; rw [UInt64.lt_iff_toNat_lt] at h
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)]; omega
    · rename_i h; rw [UInt64.lt_iff_toNat_lt] at h; simp; omega
  refine ⟨rfl, ?_, ?_⟩
  · rw [hstep]
    by_cases hz : R = 0
    · subst hz
      have e0 : ((false || (0 : UInt64) == 0) = true) := by decide
      simp only [e0, ite_true, UInt64.toNat_zero]
      rw [hdist]; omega
    · have hz' : (R == 0) = false := by simpa using hz
      simp only [Bool.false_or, hz', Bool.false_eq_true, ite_false]
      rw [reserveTargetU_dist oldP target maxAllowed R h1 h2, hstep]
      omega
  · generalize (if R < maxAllowed then maxAllowed - R else 0) = room at hroom
    cases ha
    · simp only [Bool.false_eq_true, ite_false]
      have hm := ite_lt_toNat holdCap room
      rw [hroom] at hm
      generalize (if holdCap < room then holdCap else room) = t at *
      rw [← hm]; simp only [ge_iff_le, UInt64.le_iff_toNat_le]
    · simp only [ite_true]
      rw [← hroom]; simp only [ge_iff_le, UInt64.le_iff_toNat_le]

/-- Fix round 9 (council r9 #1): the hold-distance rule's input: the target is less than `holdCap` (`⌈oldP·HOLD_DIST_BPS/10⁴⌉`) from the mark. -/
def nearU (oldP target holdCap : UInt64) : Bool :=
  (if target >= oldP then target - oldP else oldP - target) < holdCap

/-- **L8 (`nearU_eq`)**: `nearU` is `dist < holdCap` on the numbers. -/
theorem nearU_eq (oldP target holdCap : UInt64) :
    nearU oldP target holdCap = decide (distNat oldP.toNat target.toNat < holdCap.toNat) := by
  unfold nearU distNat
  by_cases hg : oldP ≤ target
  · have hg' : oldP.toNat ≤ target.toNat := UInt64.le_iff_toNat_le.mp hg
    have hge : target ≥ oldP := hg
    simp only [hge, ite_true, hg', UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ hg]
  · have hg' : ¬ oldP.toNat ≤ target.toNat := fun h => hg (UInt64.le_iff_toNat_le.mpr h)
    have hge : ¬ (target ≥ oldP) := hg
    simp only [hge, ite_false, hg', UInt64.lt_iff_toNat_lt]
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]

/-- Fix round 9b (council r9 #1, the one exception, bounded): the cadence-2 tracking hold beyond the hold distance. A halved (dt = 1)
    tracking-limited crank may still be held (G10: it lands one slot later with Core's FULL clamp) when the target is beyond the hold
    distance plus one full clamp step (`holdCap + maxFull < dist`), but only where that is a gain over Core alone and costs less than the
    hold distance: `2·maxAllowed < maxFull` (two floored half clamps move less than one full clamp) and `maxAllowed < holdCap` (the
    one held slot leaves the mark at most one half clamp, under 5 bp, behind Core alone). The scope is these two terms, not a maxMove
    list: odd maxMove ≤ 11 at almost every price, even maxMove ≤ 10 at about half of prices, any maxMove at tiny prices (SA-1). Without it a source faster than Core's dt = 1
    half clamp that once got `H` ahead could never be caught up again (Core alone's own speed limit); with it the relay keeps Core's
    cadence-2 speed. It never fires under T1H's premise (`gStep_holdDist`), so T1H / T1H-C are unchanged. -/
def farTrackU (halved trackLim : Bool) (oldP target maxAllowed maxFull holdCap : UInt64) : Bool :=
  let dist := if target >= oldP then target - oldP else oldP - target
  halved && trackLim && maxAllowed <= maxFull && maxAllowed < maxFull - maxAllowed && maxAllowed < holdCap &&
    holdCap < dist && maxFull < dist - holdCap

/-- **L10 (`farTrackU_eq`)**: `farTrackU` on the numbers. -/
theorem farTrackU_eq (halved trackLim : Bool) (oldP target a f h : UInt64) :
    farTrackU halved trackLim oldP target a f h = (halved && trackLim && decide (2 * a.toNat < f.toNat) && decide (a.toNat < h.toNat) &&
      decide (h.toNat + f.toNat < distNat oldP.toNat target.toNat)) := by
  have hd : (if target >= oldP then target - oldP else oldP - target).toNat = distNat oldP.toNat target.toNat := by
    unfold distNat
    by_cases hg : oldP ≤ target
    · have hg' : oldP.toNat ≤ target.toNat := UInt64.le_iff_toNat_le.mp hg
      have hge : target ≥ oldP := hg
      simp only [hge, ite_true, hg', UInt64.toNat_sub_of_le _ _ hg]
    · have hg' : ¬ oldP.toNat ≤ target.toNat := fun h => hg (UInt64.le_iff_toNat_le.mpr h)
      have hge : ¬ (target ≥ oldP) := hg
      simp only [hge, ite_false, hg']
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
  unfold farTrackU
  generalize hD : (if target >= oldP then target - oldP else oldP - target) = D at hd ⊢
  rw [← hd, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hh, ht⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
    have h1' := UInt64.le_iff_toNat_le.mp h1
    have h4' := UInt64.lt_iff_toNat_lt.mp h4
    have h2' := UInt64.lt_iff_toNat_lt.mp h2
    rw [UInt64.toNat_sub_of_le _ _ h1] at h2'
    have h5' := UInt64.lt_iff_toNat_lt.mp h5
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt h4'))] at h5'
    exact ⟨⟨⟨⟨hh, ht⟩, by omega⟩, UInt64.lt_iff_toNat_lt.mp h3⟩, by omega⟩
  · rintro ⟨⟨⟨⟨hh, ht⟩, h1⟩, h3⟩, h5⟩
    have hle : a ≤ f := UInt64.le_iff_toNat_le.mpr (by omega)
    have hlt' : h.toNat < D.toNat := by omega
    have hlt : h < D := UInt64.lt_iff_toNat_lt.mpr hlt'
    refine ⟨⟨⟨⟨⟨⟨hh, ht⟩, hle⟩, ?_⟩, UInt64.lt_iff_toNat_lt.mpr h3⟩, hlt⟩, ?_⟩
    · rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ hle]; omega
    · rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hlt'))]; omega

/-- The crank's hold decision (fix round 8, council r8 #1; fix round 9, council r9 #1): `dt = 0` (Core already took an update this slot),
    or the target is within the hold distance (`near`) AND the gate refuses. The hold-distance rule is AND-ed onto EVERY gate path
    (`gateRefuses` branches 1-4: the flat-source and no-op holds, the full-clamp funding hold, the dt = 1 halved funding hold and the G10
    halved tracking hold), so a crank at dt ≥ 1 is held only with `near` true (G15 `crankHolds_near`). In `handleCrank`, `near` is
    `nearU` (the target under `H = ⌈5 bp⌉` from the mark, L8) or the bounded far tracking hold `farTrackU` (L10): the one case where a
    crank whose target is `H` or more away is held. -/
def crankHoldsU (dt minFundDt holdDt : UInt64) (near priceUnchanged halved trackLim fits owes owesW : Bool) (pCap remBudget need capHold fundE6 : UInt64) : Bool :=
  dt == 0 || (near && gateRefusesU dt minFundDt holdDt priceUnchanged halved trackLim fits owes owesW pCap remBudget need capHold fundE6)

def crankHolds (dt minFundDt holdDt : Nat) (near priceUnchanged halved trackLim fits owes owesW : Bool) (pCap remBudget need capHold fundE6 : Nat) : Bool :=
  decide (dt = 0) || (near && gateRefuses dt minFundDt holdDt priceUnchanged halved trackLim fits owes owesW pCap remBudget need capHold fundE6)

/-- **L6 (`crankHoldsU_eq`)**: the runtime hold decision is `crankHolds` on the numbers. -/
theorem crankHoldsU_eq (dt minFundDt holdDt : UInt64) (nr pu ha tl ft ow owW : Bool) (pCap remBudget need capHold fe : UInt64) :
    crankHoldsU dt minFundDt holdDt nr pu ha tl ft ow owW pCap remBudget need capHold fe =
    crankHolds dt.toNat minFundDt.toNat holdDt.toNat nr pu ha tl ft ow owW pCap.toNat remBudget.toNat need.toNat capHold.toNat fe.toNat := by
  unfold crankHoldsU crankHolds
  rw [gateRefusesU_eq]
  have : (dt == 0) = decide (dt.toNat = 0) := by
    by_cases h : dt = 0
    · subst h; rfl
    · have : dt.toNat ≠ 0 := fun h0 => h (UInt64.toNat_inj.mp (by simpa using h0))
      simp [h, this]
  rw [this]

/-- **G13 (`crank_same_slot_held`, fix round 8, council r8 #1 / G6)**: a crank at `dt = 0` is always held (a success without the Core
    CPI), whatever the price, the funding and the gate inputs. -/
theorem crank_same_slot_held (minFundDt holdDt : Nat) (nr pu ha tl ft ow owW : Bool) (pCap remBudget need capHold fe : Nat) :
    crankHolds 0 minFundDt holdDt nr pu ha tl ft ow owW pCap remBudget need capHold fe = true := by
  simp [crankHolds]

/-- **G14 (`crankHolds_pos`)**: at a positive gap the hold decision is the hold-distance rule AND the gate (`gateRefuses`): the run model
    (an every-slot keeper has `dt = k + 1 ≥ 1`, `gHeld`) decides exactly this. -/
theorem crankHolds_pos (dt minFundDt holdDt : Nat) (nr pu ha tl ft ow owW : Bool) (pCap remBudget need capHold fe : Nat) (h : 0 < dt) :
    crankHolds dt minFundDt holdDt nr pu ha tl ft ow owW pCap remBudget need capHold fe =
    (nr && gateRefuses dt minFundDt holdDt pu ha tl ft ow owW pCap remBudget need capHold fe) := by
  have : decide (dt = 0) = false := by simp; omega
  simp [crankHolds, this]

/-- **G15 (`crankHolds_near`, fix round 9, council r9 #1, PROVEN)**: ONE hold-distance rule for every hold path and every dt ≥ 1: a crank
    that holds at a positive gap has `near` true, whichever gate branch refused it (in `handleCrank`: the target within the hold distance,
    `dist < ⌈oldP·5 bp⌉`, `nearU_eq`, or the bounded far tracking hold `farTrackU`, L10) (flat / no-op, full-clamp funding, dt = 1 halved funding, G10 halved tracking). At dt = 0 Core itself refuses the update
    (`oracleSameSlot` 126). -/
theorem crankHolds_near (dt minFundDt holdDt : Nat) (nr pu ha tl ft ow owW : Bool) (pCap remBudget need capHold fe : Nat) (h : 0 < dt)
    (hh : crankHolds dt minFundDt holdDt nr pu ha tl ft ow owW pCap remBudget need capHold fe = true) : nr = true := by
  rw [crankHolds_pos dt minFundDt holdDt nr pu ha tl ft ow owW pCap remBudget need capHold fe h] at hh
  simp only [Bool.and_eq_true] at hh; exact hh.1

/-- **G15b (`crankHolds_far_lands`)**: a crank at dt ≥ 1 with `near` false always lands (calls Core), on every gate path. In `handleCrank`
    `near` is false when the target is the hold distance or more from the mark and the bounded far tracking hold (`farTrackU`) does not apply. -/
theorem crankHolds_far_lands (dt minFundDt holdDt : Nat) (pu ha tl ft ow owW : Bool) (pCap remBudget need capHold fe : Nat) (h : 0 < dt) :
    crankHolds dt minFundDt holdDt false pu ha tl ft ow owW pCap remBudget need capHold fe = false := by
  rw [crankHolds_pos dt minFundDt holdDt false pu ha tl ft ow owW pCap remBudget need capHold fe h]; simp

def checkCfg (cfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) CfgOff.magic) == MAGIC_FRLY) PErr.invalidMagic
  -- fix round 3: a version-1 cfg (source pinned by owner program only) is never accepted after the upgrade
  SolanaM.require ((← loadU8 (AccountView.dataPtr cfg) CfgOff.version) == RELAY_VERSION) RErr.cfgMismatch

/-- Fix round 4 (council r4 #3): the source types this relay registers and serves. Launcher v8 refuses Chainlink and Switchboard
    (`notPinnable`: who controls their price cannot be pinned by account bytes), so the relay refuses them too; one policy for the
    relay, the launcher and every consumer that reads a relay. `ci/check-identity-rule.sh` fails when the launcher's accepted set
    differs. The `ctlState` branches for the other types are unreachable (kept so `ctlState` stays equal to the launcher's). -/
def relayAcceptsType (t : UInt8) : Bool := t == OracleAdapter.FEED_PYTH_V2

theorem relayAcceptsType_iff (t : UInt8) : relayAcceptsType t = true ↔ t = OracleAdapter.FEED_PYTH_V2 := by
  simp [relayAcceptsType]

/-- A source reading as Toly's own parser sees it: key + owner pinned, discriminator, format,
    freshness and (Pyth) feed id enforced by `OracleAdapter.parseOracleFeed` (unmodified). -/
def readSource (cData : Ptr) (source : AccountView) (allowStale : Bool) (curSlot curTs : UInt64) :
    SolanaM (UInt64 × UInt64) := do
  let st ← loadU8 cData CfgOff.sourceType
  -- fix round 5 (council r5 #6): Pyth only before ANY parse, on every path (InitRelay, Push, Crank), not only at creation
  SolanaM.require (relayAcceptsType st) RErr.notPinnable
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

/-- Hold window (fix round 3; runtime mirror of `holdDtNat`): `maxStaleness − max(1, maxStaleness/8)`. -/
def holdDtOf (maxStal : UInt64) : UInt64 :=
  let w := maxStal >>> 3
  let w := if w < 1 then 1 else w
  if maxStal > w then maxStal - w else 0

/-- Fix round 9: the cap on the Op 14 room the hold horizon leaves (`min(ms/2, HOLD_TOL_SLOTS)` slots after the longest hold). -/
def HOLD_TOL_SLOTS : UInt64 := 300

/-- Fix round 9: the hold horizon `handleCrank` uses (runtime mirror of `holdHznNat`): `ms − max(max(1, ms/8), min(ms/2, 300))`. -/
def holdHznOf (maxStal : UInt64) : UInt64 :=
  let w := maxStal >>> 3
  let w := if w < 1 then 1 else w
  let h := maxStal >>> 1
  let t := if h < HOLD_TOL_SLOTS then h else HOLD_TOL_SLOTS
  let w := if w < t then t else w
  if maxStal > w then maxStal - w else 0

/-- Helper for L9: the UInt64 `max` written as an `if` is `max` on the numbers. -/
theorem ite_lt_toNat_max (a b : UInt64) : (if a < b then b else a).toNat = max a.toNat b.toNat := by
  split <;> rename_i h <;> rw [UInt64.lt_iff_toNat_lt] at h <;> omega

/-- **L9 (`holdHznOf_eq`)**: the runtime horizon is `holdHznNat` on the numbers. -/
theorem holdHznOf_eq (ms : UInt64) : (holdHznOf ms).toNat = holdHznNat ms.toNat := by
  have h3 : (ms >>> 3).toNat = ms.toNat / 8 := by rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have h1 : (ms >>> 1).toNat = ms.toNat / 2 := by rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have hT : HOLD_TOL_SLOTS.toNat = 300 := by decide
  have e1 := ite_lt_toNat_max (ms >>> 3) (1 : UInt64)
  have e2 := ite_lt_toNat (ms >>> 1) HOLD_TOL_SLOTS
  unfold holdHznOf holdHznNat HOLD_TOL_NAT
  dsimp only
  generalize (if ms >>> 3 < (1 : UInt64) then (1 : UInt64) else ms >>> 3) = w1 at *
  generalize (if ms >>> 1 < HOLD_TOL_SLOTS then ms >>> 1 else HOLD_TOL_SLOTS) = t at *
  have e3 := ite_lt_toNat_max w1 t
  generalize (if w1 < t then t else w1) = w2 at *
  simp only [UInt64.toNat_one] at e1
  rw [h3] at e1; rw [h1, hT] at e2
  split
  · rename_i h; have h' : w2.toNat < ms.toNat := UInt64.lt_iff_toNat_lt.mp h
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega
  · rename_i h; have h' : ¬ w2.toNat < ms.toNat := fun h2 => h (UInt64.lt_iff_toNat_lt.mpr h2)
    simp; omega

/-- THE relay root: owned by this program, `RootOff.size` bytes, magic "FRRT". Only `InitRoot` writes that magic, and only into
    the canonical `["frrt"]` PDA it has just created (`rootCanonBump`), so these three facts identify the one root. -/
def checkRoot (root : AccountView) (progId : Ptr) : SolanaM Ptr := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr root) progId) RErr.badRoot
  SolanaM.require ((← AccountView.dataLen root) == RootOff.size) RErr.badRoot
  let g := AccountView.dataPtr root
  SolanaM.require ((← loadU32 g RootOff.magic) == MAGIC_FRRT) RErr.badRoot
  return g

/-- 0 while the live source still has the identity its root entry `e` recorded; 1 once it is re-owned, re-formatted, its Pyth feed
    id differs (the same test as Launcher v8 `ctlState`). For the only type registered today (Pyth) it checks the owner, the
    discriminator / size and the feed id; the Chainlink / Switchboard branches are unreachable since round 4. It does NOT detect a change of who can
    post prices to a Pyth push feed: that is the push program's own rule, pinned by the PDA at registration. -/
@[noinline] def ctlState (src : AccountView) (ftype : UInt8) (e : Ptr) : SolanaM UInt64 := do
  if !(← pubkeyEq (AccountView.ownerPtr src) (e + EntOff.feedOwner)) then return 1
  let dLen ← AccountView.dataLen src
  let fData := AccountView.dataPtr src
  if ftype == OracleAdapter.FEED_PYTH_V2 then
    if dLen < OracleAdapter.PythOff.minSize then return 1
    if (← loadU64 fData 0) != OracleAdapter.DISC_PYTH_V2 then return 1
    if !(← pubkeyEq (fData + OracleAdapter.PythOff.feedId) (e + EntOff.feedId)) then return 1
    return 0
  else if ftype == OracleAdapter.FEED_CHAINLINK then
    if dLen < OracleAdapter.ChainlinkOff.headerTotal then return 1
    if (← loadU64 fData 0) != OracleAdapter.DISC_CHAINLINK then return 1
    if !(← pubkeyEq (fData + CL_OWNER) (e + EntOff.ctl1)) then return 1
    if !(← pubkeyEq (fData + CL_WRITER) (e + EntOff.ctl2)) then return 1
    return 0
  else
    if dLen < OracleAdapter.SwitchboardOff.minSize then return 1
    if (← loadU64 fData 0) != OracleAdapter.DISC_SWITCHBOARD then return 1
    if !(← pubkeyEq (fData + SB_AUTHORITY) (e + EntOff.ctl1)) then return 1
    if !(← pubkeyEq (fData + SB_FEEDHASH) (e + EntOff.ctl2)) then return 1
    return 0

/-- Fix round 3 (LTV r3 veto #2): the cfg's source is root entry `cfg.rootIdx` (same account, owner, type and Pyth feed id: else
    `notRegistered` 976), the entry is live (`sourceRetired` 977) and the source's controller is unchanged since registration
    (`sourceDrift` 978). `InitRelay`, `Push` and `Crank` all call it, so a retired or drifted source can never publish. -/
@[noinline] def checkSourceIdentity (cData : Ptr) (source root : AccountView) (progId : Ptr) : SolanaM Unit := do
  let g ← checkRoot root progId
  let idx := (← loadU8 cData CfgOff.rootIdx).toUInt64
  SolanaM.require (idx < (← loadU64 g RootOff.count)) RErr.notRegistered
  let e := g + RootOff.entries + idx * EntOff.size
  requireKeyEq (AccountView.keyPtr source) (cData + CfgOff.sourceAccount) RErr.notRegistered
  requireKeyEq (e + EntOff.feedAccount) (cData + CfgOff.sourceAccount) RErr.notRegistered
  requireKeyEq (e + EntOff.feedOwner) (cData + CfgOff.sourceOwner) RErr.notRegistered
  let st ← loadU8 cData CfgOff.sourceType
  -- fix round 5 (council r5 #6): Pyth only on EVERY call, not just at creation (a cfg from an earlier build that names Chainlink / Switchboard stops)
  SolanaM.require (relayAcceptsType st) RErr.notPinnable
  SolanaM.require ((← loadU8 e EntOff.feedType) == st) RErr.notRegistered
  if st == OracleAdapter.FEED_PYTH_V2 then
    requireKeyEq (e + EntOff.feedId) (cData + CfgOff.sourceFeedId) RErr.notRegistered
  SolanaM.require ((← loadU8 e EntOff.status) == 1) RErr.sourceRetired
  SolanaM.require ((← ctlState source st e) == 0) RErr.sourceDrift

/-- `*expectPtr` is the Pyth push-oracle price-feed PDA `[shard u16 LE, feedId, bump]` under `progPtr` (copy of Launcher v8
    `verifyPushPda`; Toly, percolator-cli src/lean/pyth.ts:62-66). Only the push program signs for that address, so only it can create
    or write the account (it takes newer verified updates for that feed id, from anyone); a keypair `PriceUpdateV2` a creator posts and
    alone refreshes never passes. Digest comparison, like `verifyPda3`. -/
@[noinline] def verifyPushPda (shard : UInt16) (fidPtr : Ptr) (bump : UInt8) (progPtr expectPtr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 160
  storeU16 buf 0  shard
  storeU8  buf 2  bump
  storeU64 buf 8  0x446d6172676f7250 -- "ProgramD"
  storeU64 buf 16 0x6441646576697265 -- "erivedAd"
  storeU32 buf 24 0x73657264         -- "dres"
  storeU8  buf 28 0x73               -- "s"
  let vec := buf + 32
  storeU64 vec 0  buf;       storeU64 vec 8  2
  storeU64 vec 16 fidPtr;    storeU64 vec 24 32
  storeU64 vec 32 (buf + 2); storeU64 vec 40 1
  storeU64 vec 48 progPtr;   storeU64 vec 56 32
  storeU64 vec 64 (buf + 8); storeU64 vec 72 21
  let outPtr := buf + 112
  let rc ← sysSha256 vec 5 outPtr
  SolanaM.require (rc == 0) Err.invalidAccountData
  SolanaM.require (← pubkeyEq outPtr expectPtr) RErr.notPushFeed

/-- `p` holds the BPF upgradeable loader id (copy of Launcher v5). -/
def isUpgradeableLoader (p : Ptr) : SolanaM Bool := do
  let a ← loadU64 p 0; let b ← loadU64 p 8; let c ← loadU64 p 16; let d ← loadU64 p 24
  return a == 0xb0a1884e91f6a802 && b == 0x2bae63f73e1510e2 && c == 0xd224c1163db9c200 &&
    d == 0x00008004107a53c0

/-- `authority` signs and is the upgrade authority of THIS program (copy of Launcher v5 `requireUpgradeAuthority`). -/
def requireUpgradeAuthority (progAcc programData authority : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner authority) RErr.notUpgradeAuth
  SolanaM.require (← pubkeyEq (AccountView.keyPtr progAcc) progId) RErr.notUpgradeAuth
  SolanaM.require (← isUpgradeableLoader (AccountView.ownerPtr progAcc)) RErr.notUpgradeAuth
  SolanaM.require ((← AccountView.dataLen progAcc) >= 36) RErr.notUpgradeAuth
  let pa := AccountView.dataPtr progAcc
  SolanaM.require ((← loadU32 pa 0) == 2) RErr.notUpgradeAuth
  SolanaM.require (← pubkeyEq (pa + 4) (AccountView.keyPtr programData)) RErr.notUpgradeAuth
  SolanaM.require (← isUpgradeableLoader (AccountView.ownerPtr programData)) RErr.notUpgradeAuth
  SolanaM.require ((← AccountView.dataLen programData) >= 45) RErr.notUpgradeAuth
  let pd := AccountView.dataPtr programData
  SolanaM.require ((← loadU32 pd 0) == 3) RErr.notUpgradeAuth
  SolanaM.require ((← loadU8 pd 12) == 1) RErr.notUpgradeAuth
  SolanaM.require (← pubkeyEq (pd + 13) (AccountView.keyPtr authority)) RErr.notUpgradeAuth

/-- The canonical root PDA `["frrt"]` must equal `rootKey`; returns its bump. -/
@[noinline] def rootCanonBump (progId rootKey : Ptr) : SolanaM UInt8 := do
  let buf ← stackAlloc 72
  storeU32 buf 0 TAG_FRRT
  let seeds := buf + 8
  storeU64 seeds 0 buf; storeU64 seeds 8 4
  let out := buf + 24
  let bumpPtr := buf + 56
  let rc ← tryFindProgramAddress seeds 1 progId out bumpPtr
  SolanaM.require (rc == 0) RErr.badRoot
  SolanaM.require (← pubkeyEq out rootKey) RErr.badRoot
  loadU8 bumpPtr 0

/-- One system CPI on the root PDA, signed with `["frrt", bump]`: `kind` 0 = CreateAccount(payer → root, ROOT_RENT, RootOff.size,
    owner = this program), 8 = Allocate(RootOff.size), 1 = Assign(this program) (RiskController `recSystemCpi` shape). -/
@[noinline] def rootSystemCpi (sysProg payer root : AccountView) (progId : Ptr) (bump : UInt8) (kind : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 304
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  let sbuf  := buf + 240
  let signersArr ← writePdaSigner2 sbuf TAG_FRRT bump
  if kind == 0 then
    storeU32 data 0 0
    storeU64 data 4 ROOT_RENT
    storeU64 data 12 RootOff.size
    pubkeyCopy (data + 20) progId
    writeMeta metas        payer 1 1
    writeMeta (metas + 16) root  1 1
    writeAccountInfo infos        payer
    writeAccountInfo (infos + 56) root
    writeInstruction buf (AccountView.keyPtr sysProg) metas 2 data 52
    let rc ← sysInvokeSignedC buf infos 2 signersArr 1
    SolanaM.require (rc == 0) rc
  else
    if kind == 8 then
      storeU32 data 0 8
      storeU64 data 4 RootOff.size
    else
      storeU32 data 0 1
      pubkeyCopy (data + 4) progId
    writeMeta metas root 1 1
    writeAccountInfo infos root
    writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data (if kind == 8 then 12 else 36)
    let rc ← sysInvokeSignedC buf infos 1 signersArr 1
    SolanaM.require (rc == 0) rc

/-- No entry `i ∈ [i0, count)` of the root at `g` lists the source account `keyPtr` (each source is registered once, so its entry, and
    its retirement, are unique; a retired source can never come back). -/
def rootDupLoop (g keyPtr : Ptr) (count i : UInt64) : SolanaM Unit := do
  if h : i >= count then
    return ()
  else
    let e := g + RootOff.entries + i * EntOff.size
    SolanaM.require (!(← pubkeyEq (e + EntOff.feedAccount) keyPtr)) RErr.badRoot
    rootDupLoop g keyPtr count (i + 1)
termination_by (count - i).toNat
decreasing_by
  have hlt : i.toNat < count.toNat := by
    have : ¬ (i >= count) := h
    exact Nat.lt_of_not_ge (fun hge => this (UInt64.le_iff_toNat_le.mpr hge))
  have hc : count.toNat < 18446744073709551616 := count.toNat_lt
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  change (count - (i + 1)).toNat < (count - i).toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]
  omega

/-! ### Instructions -/

/-- Op 0 (`InitRelay`). Accounts (6):
    `0. cfg (W, S)` fresh 352 B owned by this program, `1. percProg`, `2. source` (the pinned source
    feed account), `3. guardian`,
    `4.` mode 0: `feed (W, S)` fresh 32 B owned by this program (Toly's Custom FEED);
         mode 1: `market` (a Core market whose `oracleAuth` is already `PDA["frly", cfg, pdaBump]`),
    `5. root` (v2: THE relay root; the source must be its live entry `rootIdx`, `checkSourceIdentity`).
    Ix data (96 B, `InitIx`). -/
def handleInitRelay (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 6 && ix.len >= InitIx.size) Err.invalidInstructionData
  let percProg ← AccountView.nextCursor cfg
  let source   ← AccountView.nextCursor percProg
  let guardian ← AccountView.nextCursor source
  let slot4    ← AccountView.nextCursor guardian
  let root     ← AccountView.nextCursor slot4
  requireNonDup cfg; requireNonDup percProg; requireNonDup source; requireNonDup guardian
  requireNonDup slot4; requireNonDup root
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
  -- Source types: 1 = Pyth V2, 2 = Chainlink (v2), 3 = Switchboard; every one must be a live root entry (`checkSourceIdentity`).
  SolanaM.require (sourceType == OracleAdapter.FEED_PYTH_V2 || sourceType == OracleAdapter.FEED_CHAINLINK ||
                   sourceType == OracleAdapter.FEED_SWITCHBOARD) RErr.badParams
  -- fix round 4 (council r4 #3): Pyth push feeds only, like launcher v8 (`notPinnable`)
  SolanaM.require (relayAcceptsType sourceType) RErr.notPinnable
  SolanaM.require (mode <= 1) RErr.badParams
  SolanaM.require (maxSourceAge >= 1 && maxSourceAge <= OracleAdapter.MAX_ORACLE_STALENESS &&
                   maxConfBps <= BPS_DEN) RErr.badParams
  SolanaM.require (alphaBps <= BPS_DEN && maxDevBps <= BPS_DEN) RErr.badParams
  SolanaM.require (multBps <= 100 * BPS_DEN && minFundDt <= 7200) RErr.badParams
  -- A Pyth source must pin its feed id (a relay that accepts any Pyth account would be a spoofable source).
  let fidSet := !(← keyIsZero (ix.ptr + InitIx.feedId))
  SolanaM.require (sourceType != OracleAdapter.FEED_PYTH_V2 || fidSet) RErr.badParams
  SolanaM.require (sourceType == OracleAdapter.FEED_PYTH_V2 || !fidSet) RErr.badParams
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
  -- v2 (fix round 3): the source is a live, unchanged entry of THE relay root (identity, not just owner program)
  storeU8 cData CfgOff.rootIdx (← loadU8 ix.ptr InitIx.rootIdx)
  checkSourceIdentity cData source root progId
  storeU8  cData CfgOff.version RELAY_VERSION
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
    -- r1 #2 / r2 #2: `1 ≤ minFundDt ≤ maxStaleness / 2`: the keeper must be able to refresh a flat source inside `maxStaleness`
    -- (else anyone can force WINDDOWN, Op 14), and a zero minimum would let price-unchanged cranks run every slot
    SolanaM.require (minFundDtOk minFundDt (← loadU64 mData MktOff.maxStaleness)) RErr.badParams
    -- fix round 5 (council r5 #2, Upstream LOW): `maxMoveBps ≥ 2` (the launcher's `CANON_MIN_MOVE_BPS`): with 0 or 1 the mark cannot move at the
    -- dt = 1 half clamp, and with `⌊oldP·maxMove/1e4⌋ = 0` Core pays 0 on every gap
    SolanaM.require ((← loadU64 mData MktOff.maxMoveBps) >= 2) RErr.badParams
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
    Accounts (4): `0. cfg (W)`, `1. feed (W)`, `2. source`, `3. root` (v2). Ix data: `[1]`. -/
def handlePush (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 4) Err.notEnoughAccountKeys
  let feed   ← AccountView.nextCursor cfg
  let source ← AccountView.nextCursor feed
  let root   ← AccountView.nextCursor source
  requireNonDup cfg; requireNonDup feed; requireNonDup source; requireNonDup root
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable feed) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  -- fix round 5 (council r5 #6): a cfg that names a type other than Pyth stops here (no parse, no write)
  SolanaM.require (relayAcceptsType (← loadU8 cData CfgOff.sourceType)) RErr.notPinnable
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
  checkSourceIdentity cData source root progId   -- v2: still a live, unchanged root entry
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
    `ewmaMaxDevBps` around the previous EWMA, then his `ewmaBlendU64`. `alphaBps = 0` = pass-through.
    Fix round 7 (council r7 veto): the blend is stored by EVERY crank that passes the source checks, held or landed (a hold is a
    successful crank without the Core CPI, see `handleCrank`), at most once per slot (`ewmaTag`): a second crank in the same slot reuses
    the stored value. Toly's adapter blends once per landed crank and Core takes one update per slot, so with an every-slot keeper the
    relay's EWMA is exactly Core-alone-with-the-same-EWMA's, whatever the funding hold does (T1S `trk_raw_bound`). -/
def smoothSource (cData : Ptr) (rawP curSlot : UInt64) : SolanaM UInt64 := do
  let alphaBps ← loadU64 cData CfgOff.ewmaAlphaBps
  if alphaBps == 0 then return rawP
  let prevEwma  ← loadU64 cData CfgOff.ewmaPrice
  let tag := (curSlot + 1).toUInt32
  if prevEwma > 0 && (← loadU32 cData CfgOff.ewmaTag) == tag then return prevEwma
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
  storeU32 cData CfgOff.ewmaTag tag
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

/-- Net the carry `(cDir; cW·DEN + cF)` with this crank's accrual `(aDir; aW·DEN + aF)` (runtime `netOwed`, amounts kept as
    `(whole, frac)` pairs with `frac < DEN` so nothing overflows): returns `(dir, oW, oF)`. Same direction: add with one carry
    (`carry_split_eq`); opposite: subtract the smaller from the larger with one borrow (`pair_sub_eq`). -/
def netCarry (cDir : UInt8) (cW cF : UInt64) (aDir : UInt8) (aW aF : UInt64) : SolanaM (UInt8 × UInt64 × UInt64) := do
  if cDir == aDir then
    let tot := cF + aF
    let bump : UInt64 := if tot >= FUND_DEN then 1 else 0
    return (aDir, cW + aW + bump, tot - bump * FUND_DEN)
  else
    let cGe := cW > aW || (cW == aW && cF >= aF)
    if cGe then
      if cF >= aF then return (cDir, cW - aW, cF - aF) else return (cDir, cW - aW - 1, cF + FUND_DEN - aF)
    else
      if aF >= cF then return (aDir, aW - cW, aF - cF) else return (aDir, aW - cW - 1, aF + FUND_DEN - cF)

/-- Op 3 (`Crank`): permissionless; mode 1 only; refused while halted. Price from the pinned
    source (Toly's parser, optional Toly EWMA), clamped by Toly's `computeCrankStep` with
    `fundBps = 0`; funding from Core's premium; one CPI into Core Op 4 signed by `["frly", cfg]`.
    Accounts (6): `0. cfg (W)`, `1. mkt (W)`, `2. source`, `3. relayPda`, `4. percProg`, `5. root` (v2). Ix data: `[3]`. -/
def handleCrank (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 6) Err.notEnoughAccountKeys
  let mkt      ← AccountView.nextCursor cfg
  let source   ← AccountView.nextCursor mkt
  let relayPda ← AccountView.nextCursor source
  let percProg ← AccountView.nextCursor relayPda
  let root     ← AccountView.nextCursor percProg
  requireNonDup cfg; requireNonDup mkt; requireNonDup source; requireNonDup relayPda
  requireNonDup percProg; requireNonDup root
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable mkt) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  -- fix round 5 (council r5 #6): a cfg that names a type other than Pyth stops here (no parse, no CPI)
  SolanaM.require (relayAcceptsType (← loadU8 cData CfgOff.sourceType)) RErr.notPinnable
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
  SolanaM.require (!(← AccountView.isSigner relayPda)) RErr.badPda
  verifyPda3 TAG_FRLY (AccountView.keyPtr cfg) (← loadU8 cData CfgOff.pdaBump) progId
    (AccountView.keyPtr relayPda) RErr.badPda
  requireKeyEq (mData + MktOff.oracleAuth) (AccountView.keyPtr relayPda) RErr.badPda
  -- fix round 9 (council r9 #4): a market that is not ACTIVE (Core Op 14 WINDDOWN, ...) takes no oracle update; the crank is a hold
  -- (success, no CPI, nothing written, EVT_HOLD with target 0 and the status), so a [crank, close] bundle after a wind-down never fails
  -- for the relay. Every account check above still applies.
  let status ← loadU8 mData MktOff.status
  if status != STATUS_ACTIVE then
    log64 EVT_HOLD 0 0 0 status.toUInt64
    return

  let (curSlot, curTs) ← getClock
  -- price: Toly's parser (stale => fails here, so no CPI and Core ages) + confidence gate + Toly's EWMA
  let (rawP, c) ← readSource cData source false curSlot curTs
  checkSourceIdentity cData source root progId   -- v2: still a live, unchanged root entry
  SolanaM.require (rawP > 0) RErr.badSource
  SolanaM.require (c <= (← mulDiv64 rawP (← loadU64 cData CfgOff.maxConfBps) BPS_DEN)) RErr.wideConf
  let target ← smoothSource cData rawP curSlot

  let oldP     ← loadU64 mData MktOff.markPrice
  let lastSlot ← loadU64 mData MktOff.lastOracleSlot
  let oiL ← loadU64 mData MktOff.oiLong
  let oiS ← loadU64 mData MktOff.oiShort
  let rL  ← loadU64 mData MktOff.rawBasisLong
  let rS  ← loadU64 mData MktOff.rawBasisShort
  let isEmpty := oiL == 0 && oiS == 0 && rL == 0 && rS == 0
  let rawMaxMove ← loadU64 mData MktOff.maxMoveBps
  let fundingCfg ← loadU64 mData MktOff.fundingCfg
  let dt := if curSlot > lastSlot then curSlot - lastSlot else 0

  -- Core's exact `fundCap` inputs (SimpleOps.lean:217-229): the move budget `maxAllowed` and Core's per-update cap `pCap` at this gap
  let halved := curSlot == lastSlot + 1 && rawMaxMove > 1
  let effMaxMove := if halved then rawMaxMove >>> 1 else rawMaxMove
  let maxAllowed ← mulDiv64 oldP effMaxMove BPS_DEN
  let maxFundE6 := ((fundingCfg >>> 32) &&& 0xFFFF) * 100
  let dtCap := if dt < SLOTS_PER_8H * 10 then dt else SLOTS_PER_8H * 10
  let pCap ← if dtCap == 0 then pure 0 else mulDiv64 oldP (maxFundE6 * dtCap) (POS_SCALE * SLOTS_PER_8H)

  -- fix round 3: the hold window is `holdDtOf maxStaleness = maxStaleness − max(1, maxStaleness/8)` (fix round 2: `/2`; never
  -- `minFundDt`); `capHold` = Core's per-update cap over it (the carry bound)
  -- fix round 9 (launcher hand-off): the hold stops at the horizon `holdHznOf ms = ms − max(max(1, ms/8), min(ms/2, 300))` (G16
  -- `hold_tolerance`), so after any hold at least `min(ms/2, 300)` slots of bad source pass before Core's wind-down
  let holdDt := holdHznOf (← loadU64 mData MktOff.maxStaleness)
  let holdCap := if holdDt < SLOTS_PER_8H * 10 then holdDt else SLOTS_PER_8H * 10
  let capHold ← if holdCap == 0 then pure 0 else mulDiv64 oldP (maxFundE6 * holdCap) FUND_DEN
  let carryMaxW := if capHold < CARRY_MAX_UNITS then capHold else CARRY_MAX_UNITS

  -- funding rate from Core's premium EWMA (read BEFORE the CPI; charged at its decay-average over `dt`), amount, direction
  let prem ← loadU64 mData MktOff.premiumEwma
  let (rSign, rate) ← relayRateU64 prem fundingCfg (← loadU64 cData CfgOff.multBps) dt
  -- Core accepts funding only on a non-empty market with funding configured; otherwise nothing is owed and the carry clears.
  let active := !(isEmpty || fundingCfg == 0)
  let accrues := active && rate != 0 && dtCap != 0
  -- accrual numerator `oldP * rate * dtCap` split exactly: `aW = ⌊·/DEN⌋`, `aF` = the exact wrapping remainder (< DEN < 2^64)
  let x := rate * dtCap
  let aW ← if accrues then mulDiv64 oldP x FUND_DEN else pure 0
  let aF := if accrues then oldP * x - aW * FUND_DEN else 0
  -- fix round 2: the FULL carry (floor remainder AND whatever Core's cap cut), netted by sign with this accrual
  let carryRaw ← loadU64 cData CfgOff.fundCarry
  let carryIn := if active then carryRaw else 0
  let cW := carryIn / FUND_DEN
  let (oDir, oW, oF) ← netCarry (← loadU8 cData CfgOff.carrySign) cW (carryIn % FUND_DEN) rSign aW aF

  -- price: Toly's clamped step (`fundBps = 0` returns `(np, 0, 0)`, OA:669 needs `fundBps > 0`). Fix round 5 (council r5 #1): the price
  -- step may not take the budget Core's funding needs. Core pays `min(maxFundDelta, remBudget)` and 0 once the step used the whole
  -- budget, so the target is first pulled back to `oldP ± (maxAllowed − reserve)` with `reserve = min(pCap, oW)`, the whole units this
  -- crank can send (`reserveTargetU`, `reserve_room`, `reserve_pays`). An empty market snaps (no clamp, no funding) and a zero reserve
  -- leaves the target alone, so only a crank that owes funding moves the mark less, by at most `reserve` atoms (`reserve_lag_le`).
  -- fix round 6 (council r6 veto): `trackLim` = the source is at least the hold threshold from the mark: such a crank is never held
  -- (`gate_tracking_lands`). Fix round 8 (council r8 #2, #4): the price side is the pure `pricePlanU`: no reserve once the source is
  -- beyond the move budget (the price keeps Core's full clamp, `plan_post_le`), and on Core's full clamp the threshold is at most
  -- `HOLD_DIST_BPS` (5 bp) of the mark (`holdCap`). Fix round 9 (council r9 #1): the hold distance applies to EVERY hold path (below).
  let holdCapP ← mulDiv64Ceil oldP HOLD_DIST_BPS BPS_DEN
  let (_, target', trackLim) := pricePlanU oldP target maxAllowed pCap oW holdCapP (halved && !isEmpty) isEmpty
  -- fix round 6 (council r6 #2): the hold needs the NEXT slot (gap dt + 1, Core's full clamp) to keep `2·pCap ≤ maxAllowed`, so the landing
  -- after a hold always has the uncapped reserve and pays `min(owedWhole, pCap)` (`fits_next_reserve`, `held_landing_grow`)
  let maxFull ← mulDiv64 oldP rawMaxMove BPS_DEN
  let dtNext := if dtCap < SLOTS_PER_8H * 10 then dtCap + 1 else dtCap
  let pNext ← mulDiv64 oldP (maxFundE6 * dtNext) FUND_DEN
  let fits := pNext <= (maxFull >>> 1)
  let (np, _, _) ← OracleAdapter.computeCrankStep oldP target' rawMaxMove 0 0 curSlot lastSlot isEmpty
  let diff := if np >= oldP then np - oldP else oldP - np
  let remBudget := if maxAllowed >= diff then maxAllowed - diff else 0
  let maxFundDelta := if remBudget == 0 then 0 else pCap
  let fundCap := if maxFundDelta < remBudget then maxFundDelta else remBudget
  -- fix round 4 (council r4 #5): the split is the pure `fundSplitU` (`fundSplitU_eq`: = `fundStep` with bound `carryMaxW`)
  let (fundE6, _, carryStore) := fundSplitU oW oF fundCap carryMaxW
  let carryOut := if active then carryStore else 0
  let fundSign : UInt8 := if fundE6 == 0 then 0 else oDir

  -- crank gate (`gateRefuses`): a price-unchanged crank before `minFundDt` is refused, and (round 6) before `holdDt` when it pays nothing
  -- while funding is owed;
  -- a crank whose new whole units (`need`) Core's per-update cap cannot pay is refused before `holdDt` only while the source is within one
  -- reserved clamp step (`!trackLim`), the next slot fits (`fits`) and Core's cap is below 256 units (`gateExempt` lists the exemptions).
  let minDt ← loadU64 cData CfgOff.minFundDt
  let need := if oW > cW then oW - cW else 0
  -- fix round 4 (council r4 #2, #5): the gate is the pure `gateRefusesU` (`gateRefusesU_eq`: = `gateRefuses`); a halved dt = 1
  -- crank is refused unless Core's cap pays its new whole units (`halfClamp_gated`)
  -- round 6: `owes` = the netted carry is non-zero (an empty or funding-off market owes nothing: the no-op refusal does not apply)
  let owes := oW != 0 || oF != 0
  -- fix round 7 (council r7 veto): a refusal is a HOLD, not a failure. The crank succeeds without calling Core, so the EWMA the source
  -- checks above stored (`smoothSource`, once per slot) persists and the smoothing never depends on the hold. Nothing else is written.
  -- round 7 also holds a dt = 1 crank whose source is one half-clamp room away (`gate_halved_tracking_held`) and a crank that would pay
  -- nothing while whole units are owed (`owesW`, `gate_zero_pay_held`); the no-op refusal needs `capHold > 0`. An empty market snaps
  -- (Core applies no clamp and nothing is owed), so its crank is never treated as halved.
  -- fix round 8 (council r8 #1): a crank at dt = 0 is a hold (`crank_same_slot_held`): Core would refuse it (126), so a bundled crank
  -- never fails the user's transaction.
  -- fix round 9 (council r9 #1): ONE hold-distance rule on every hold path at dt ≥ 1: a crank whose target is `holdCapP` (5 bp) or more
  -- from the mark is never held (`near`, G15 `crankHolds_near`, T1H `trk_hold_dist_bound`), halved or not, funding or tracking.
  -- fix round 9b: the one bounded exception, the cadence-2 tracking hold beyond `holdCap + maxFull` where `2·maxAllowed < maxFull` and
  -- `maxAllowed < holdCap` (`farTrackU`, L10)
  let near := nearU oldP target holdCapP || farTrackU (halved && !isEmpty) trackLim oldP target maxAllowed maxFull holdCapP
  if crankHoldsU dt minDt holdDt near (np == oldP) (halved && !isEmpty) trackLim fits owes (oW != 0) pCap remBudget need capHold fundE6 then
    log64 EVT_HOLD target dt need fundE6
    return

  cpiUpdateOracle cfg mkt relayPda percProg np fundSign fundE6 (← loadU8 cData CfgOff.pdaBump)
  let cnt ← checkedAdd64 (← loadU64 cData CfgOff.crankCount) 1
  storeU64 cData CfgOff.crankCount cnt
  storeU64 cData CfgOff.fundCarry carryOut
  storeU8  cData CfgOff.carrySign (if active then oDir else 0)
  storeU64 cData CfgOff.cumFundE6 (← checkedAdd64 (← loadU64 cData CfgOff.cumFundE6) fundE6)
  log64 EVT_CRANK np fundSign.toUInt64 fundE6 cnt

/-! ### Relay root (fix round 3) -/

namespace RootIx
  def size        : UInt64 := 168
  def registrar   : UInt64 := 8
  def pythPushProg : UInt64 := 40
  def ownerPyth   : UInt64 := 72
  def ownerChainlink : UInt64 := 104
  def ownerSwitchboard : UInt64 := 136
end RootIx

theorem root_ix_layout_valid : RootIx.ownerSwitchboard + 32 = RootIx.size := by decide

/-- Write the root header (after the account became ours). Entries are already zero (fresh allocation). -/
def initRootData (g ix : Ptr) (bump : UInt8) : SolanaM Unit := do
  zeroWords g 0 (RootOff.entries >>> 3)
  storeU8  g RootOff.version 1
  storeU8  g RootOff.bump bump
  pubkeyCopy (g + RootOff.registrar) (ix + RootIx.registrar)
  pubkeyCopy (g + RootOff.pythPushProg) (ix + RootIx.pythPushProg)
  pubkeyCopy (g + RootOff.ownerPyth) (ix + RootIx.ownerPyth)
  pubkeyCopy (g + RootOff.ownerChainlink) (ix + RootIx.ownerChainlink)
  pubkeyCopy (g + RootOff.ownerSwitchboard) (ix + RootIx.ownerSwitchboard)
  storeU32 g RootOff.magic MAGIC_FRRT -- last

/-- Op 4 (`InitRoot`): create THE relay root, the canonical PDA `["frrt"]` of this program, signed by this program's UPGRADE
    AUTHORITY (no one can front-run it with their own registrar). Accounts (5): `0. root (W)`, `1. upgrade authority (S, W; pays
    rent)`, `2. systemProgram`, `3. this program`, `4. its programData`. Ix data (168 B): `[4, pad×7, registrar, pythPushProg,
    ownerPyth, ownerChainlink, ownerSwitchboard]` (a zero owner disables that source type; zero `pythPushProg` disables Pyth).
    One system CPI per call (RiskController `InitRec`): a fresh address is created in one call; an address someone pre-funded is
    Allocated in a first call (the caller tops it up to rent in the same tx) and Assigned + written in a second. An initialized root
    is final. -/
def handleInitRoot (input : Ptr) : SolanaM Unit := do
  let (n, root, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 5 && ix.len >= RootIx.size) Err.invalidInstructionData
  let auth    ← AccountView.nextCursor root
  let sysProg ← AccountView.nextCursor auth
  let progAcc ← AccountView.nextCursor sysProg
  let pdata   ← AccountView.nextCursor progAcc
  requireNonDup root; requireNonDup auth; requireNonDup sysProg; requireNonDup progAcc; requireNonDup pdata
  requireUpgradeAuthority progAcc pdata auth progId
  let payer := auth
  SolanaM.require (!(← keyIsZero (ix.ptr + RootIx.registrar))) RErr.badParams
  let bump ← rootCanonBump progId (AccountView.keyPtr root)
  SolanaM.require (← AccountView.isWritable root) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.ownerPtr root) progId)) Err.accountAlreadyInitialized
  checkSystemProg sysProg
  let g := AccountView.dataPtr root
  if (← AccountView.lamports root) == 0 then
    SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
    rootSystemCpi sysProg payer root progId bump 0
    initRootData g ix.ptr bump
    log64 EVT_ROOT bump.toUInt64 0 0 0
  else if (← AccountView.dataLen root) == 0 then
    rootSystemCpi sysProg payer root progId bump 8
  else
    SolanaM.require ((← AccountView.dataLen root) == RootOff.size) RErr.badRoot
    rootSystemCpi sysProg payer root progId bump 1
    initRootData g ix.ptr bump
    log64 EVT_ROOT bump.toUInt64 1 0 0

/-- Op 5 (`RegisterSource`): the root's `registrar` adds one exact source ACCOUNT (launcher v8 `RegisterFeed` rule: Pyth push feeds only, `notPinnable` otherwise). The account
    must be owned by the root's owner program FOR ITS TYPE, have that type's format, and not be listed yet:
    - Pyth V2: a Full-verification `PriceUpdateV2` that is the push-oracle PDA `[shard, its feed_id]` under `root.pythPushProg`
      (`verifyPushPda`); the entry keeps the feed id and shard;
    Chainlink and Switchboard are refused (`notPinnable` 981, fix round 4: like launcher v8, their price controller cannot be pinned by
    account bytes; the format branches below are unreachable). Accounts (3): `0. root (W)`, `1. registrar (S)`, `2. source`.
    Ix data (5 B): `[5, sourceType:u8, shard:u16 LE, pdaBump:u8]` (shard and bump only for Pyth). -/
def handleRegisterSource (input : Ptr) : SolanaM Unit := do
  let (n, root, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3 && ix.len >= 5) Err.invalidInstructionData
  let registrar ← AccountView.nextCursor root
  let feed      ← AccountView.nextCursor registrar
  requireNonDup root; requireNonDup registrar; requireNonDup feed
  SolanaM.require (← AccountView.isWritable root) Err.invalidAccountData
  let g ← checkRoot root progId
  SolanaM.require (← AccountView.isSigner registrar) RErr.notRegistrar
  requireKeyEq (AccountView.keyPtr registrar) (g + RootOff.registrar) RErr.notRegistrar
  let count ← loadU64 g RootOff.count
  SolanaM.require (count < ROOT_MAX) RErr.badRoot
  rootDupLoop g (AccountView.keyPtr feed) count 0
  let ftype ← loadU8 ix.ptr 1
  let ownerOff : UInt64 :=
    if ftype == OracleAdapter.FEED_PYTH_V2 then RootOff.ownerPyth
    else if ftype == OracleAdapter.FEED_CHAINLINK then RootOff.ownerChainlink
    else if ftype == OracleAdapter.FEED_SWITCHBOARD then RootOff.ownerSwitchboard
    else 0
  SolanaM.require (ownerOff != 0) RErr.badParams
  -- fix round 4 (council r4 #3): Pyth push feeds only, like launcher v8 `RegisterFeed` (`notPinnable`)
  SolanaM.require (relayAcceptsType ftype) RErr.notPinnable
  SolanaM.require (!(← keyIsZero (g + ownerOff))) RErr.badRoot
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr feed) (g + ownerOff)) RErr.badRoot
  let e := g + RootOff.entries + count * EntOff.size
  zeroWords e 0 (EntOff.size >>> 3)
  pubkeyCopy (e + EntOff.feedAccount) (AccountView.keyPtr feed)
  pubkeyCopy (e + EntOff.feedOwner) (AccountView.ownerPtr feed)
  let dLen ← AccountView.dataLen feed
  let fData := AccountView.dataPtr feed
  if ftype == OracleAdapter.FEED_PYTH_V2 then
    SolanaM.require (dLen >= OracleAdapter.PythOff.minSize) RErr.badRoot
    SolanaM.require ((← loadU64 fData 0) == OracleAdapter.DISC_PYTH_V2) RErr.badRoot
    SolanaM.require ((← loadU8 fData OracleAdapter.PythOff.verLevel) == 1) RErr.badRoot
    let fid := fData + OracleAdapter.PythOff.feedId
    SolanaM.require (!(← keyIsZero fid)) RErr.badRoot
    SolanaM.require (!(← keyIsZero (g + RootOff.pythPushProg))) RErr.notPushFeed
    let shard ← loadU16 ix.ptr 2
    verifyPushPda shard fid (← loadU8 ix.ptr 4) (g + RootOff.pythPushProg) (AccountView.keyPtr feed)
    pubkeyCopy (e + EntOff.feedId) fid
    storeU16 e EntOff.shard shard
  else if ftype == OracleAdapter.FEED_CHAINLINK then
    SolanaM.require (dLen >= OracleAdapter.ChainlinkOff.headerTotal + OracleAdapter.ChainlinkOff.entrySize) RErr.badRoot
    SolanaM.require ((← loadU64 fData 0) == OracleAdapter.DISC_CHAINLINK) RErr.badRoot
    SolanaM.require ((← loadU8 fData OracleAdapter.ChainlinkOff.version) == 2) RErr.badRoot
    pubkeyCopy (e + EntOff.ctl1) (fData + CL_OWNER)
    pubkeyCopy (e + EntOff.ctl2) (fData + CL_WRITER)
  else
    SolanaM.require (dLen >= OracleAdapter.SwitchboardOff.minSize) RErr.badRoot
    SolanaM.require ((← loadU64 fData 0) == OracleAdapter.DISC_SWITCHBOARD) RErr.badRoot
    pubkeyCopy (e + EntOff.ctl1) (fData + SB_AUTHORITY)
    pubkeyCopy (e + EntOff.ctl2) (fData + SB_FEEDHASH)
  storeU8  e EntOff.feedType ftype
  storeU8  e EntOff.status 1
  storeU64 e EntOff.regSlot (← getClock).1
  storeU64 g RootOff.count (count + 1)
  log64 EVT_REGISTER count ftype.toUInt64 0 0

/-- Op 6 (`RetireSource`): the registrar retires root entry `idx` for good (`rootDupLoop` keeps it from ever being registered again).
    Every relay on it stops at its next Push / Crank (`sourceRetired` 977): its market goes stale exactly as under a guardian halt.
    Accounts (2): `0. root (W)`, `1. registrar (S)`. Ix data (2 B): `[6, idx:u8]`. -/
def handleRetireSource (input : Ptr) : SolanaM Unit := do
  let (n, root, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 2 && ix.len >= 2) Err.invalidInstructionData
  let registrar ← AccountView.nextCursor root
  requireNonDup root; requireNonDup registrar
  SolanaM.require (← AccountView.isWritable root) Err.invalidAccountData
  let g ← checkRoot root progId
  SolanaM.require (← AccountView.isSigner registrar) RErr.notRegistrar
  requireKeyEq (AccountView.keyPtr registrar) (g + RootOff.registrar) RErr.notRegistrar
  let idx := (← loadU8 ix.ptr 1).toUInt64
  SolanaM.require (idx < (← loadU64 g RootOff.count)) RErr.badRoot
  let e := g + RootOff.entries + idx * EntOff.size
  SolanaM.require ((← loadU8 e EntOff.status) == 1) RErr.badRoot
  storeU8 e EntOff.status 2
  log64 EVT_RETIRE idx 0 0 0

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInitRelay input
  else if op == 1 then handlePush input
  else if op == 2 then handleSetHalt input
  else if op == 3 then handleCrank input
  else if op == 4 then handleInitRoot input
  else if op == 5 then handleRegisterSource input
  else if op == 6 then handleRetireSource input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Companions.FeedRelay
