/**
 * Rows of the FeedRelay `cm` suite (feedrelay-crankmath-e2e.ts): one exact relay cfg + Core market state per row, cranked at a FROZEN slot.
 * `targets` lists the generated mutants (ci/gen-feedrelay-mutants.py ids) the row is built to separate from the head; the kill table
 * (e2e/out/cm-kill-table.tsv) is what was observed on each mutant ELF. `want` is the head's outcome kind (also checked against the mirror).
 * State provenance: every field is in the range Core a653dcf / InitRelay can write (markPrice <= MAX_PRICE, maxMoveBps 2..1500,
 * maxStaleness <= 9000, maxFund8hBps 1..1000, |premiumEwma - PREM_ZERO| <= 150000, lastOracleSlot <= clock slot, relay carry
 * <= CARRY_MAX_UNITS whole units) unless the row is named `CM.forged.*` (a state no instruction of Core / this relay writes; defence-in-depth
 * as the id suite's `ID.forged.*` rows). `travel`: the row runs after a forward clock jump (surfnet_timeTravel); these rows run last.
 */
import { Cfg, Mkt, FUND_DEN as F, PREM_ZERO as PZ, packFunding } from "./feedrelay-crankmath-mirror.js";

export type Row = {
  id: string; why: string; targets: string[]; want: "crank" | "hold";
  cfg?: Partial<Cfg>; mkt?: Partial<Omit<Mkt, "lastSlot">>; rawP?: bigint;
  /** cur - lastOracleSlot (negative: lastOracleSlot ahead of the clock) */ dt?: bigint;
  /** ewmaTag := low 32 bits of (cur + 1) (the tag the crank computes this slot) */ tagNow?: boolean;
  travel?: "past-720k" | "tag-wrap" | "plus-2^41";
};
export const BASE_CFG: Cfg = { alpha: 0n, maxDev: 0n, ewma: 0n, tag: 0n, mult: 10_000n, minFundDt: 1n, crankCount: 0n, cumFund: 0n, carry: 0n, carrySign: 0 };
export const BASE_MKT: Omit<Mkt, "lastSlot"> = { markPrice: 100_000_000n, oiL: 1_000_000n, oiS: 1_000_000n, rL: 1_000_000n, rS: 1_000_000n, maxMove: 50n,
  fundingCfg: 0n, prem: PZ, maxStal: 600n };
const EMPTY = { oiL: 0n, oiS: 0n, rL: 0n, rS: 0n };
const FUND = packFunding({ maxFundBps: 1000n });            // maxFundE6 = 100000 (Core MAX_FUND_8H_BPS), no base / deadband / decay
/** netCarry rows: accrual of a NEGATIVE premium 100 E6 (direction 1, rate 100) over dt 10 at mark 361000: aW = 50 K units, aF = 1e6 (of F = 7.2e6); carry direction 0 */
const NC = (cW: bigint, cF: bigint): Pick<Row, "cfg" | "mkt"> => ({ cfg: { carry: cW * F + cF, carrySign: 0 }, mkt: { markPrice: 361_000n, fundingCfg: FUND, prem: PZ - 100n } });
/** fits rows (dt 2, source at the mark, rate = cap = premium): the hold needs pCap < 256 K units, so the next slot's cap is at most one price unit and `fits` can only turn on
 *  a full step of 0 or 1 units (half 0) against 2 or 3 (half 1). Carry fraction F - aF, so that the accrual carries one bump unit (need = pCap + 1). */
const fitRow = (markPrice: bigint, maxMove: bigint, cap: bigint): Pick<Row, "cfg" | "mkt" | "rawP" | "dt"> => ({ dt: 2n, rawP: markPrice,
  cfg: { carry: F - ((markPrice * cap * 2n) % F), carrySign: 0 }, mkt: { markPrice, maxMove, fundingCfg: packFunding({ maxFundBps: cap / 100n }), prem: PZ + cap } });

export const ROWS: Row[] = [
  // ---------------------------------------------------------------- smoothSource (FeedRelay.lean:2436-2455)
  { id: "CM.ewma-maxdev-0-no-clamp", targets: ["L2443CMP1"], want: "crank", why: "alpha 5000, maxDevBps 0, EWMA 1e8, source 1.02e8: no outlier clamp (maxDevBps 0 = off), EWMA steps half way",
    cfg: { alpha: 5_000n, maxDev: 0n, ewma: 100_000_000n }, rawP: 102_000_000n },
  { id: "CM.ewma-clamp-down", targets: ["L2445IFT1", "L2450IFF1", "L2450IFF2", "L2450ARI1"], want: "crank", why: "alpha 5000, maxDevBps 100, EWMA 1e8, source 9e7: clamp to EWMA - 1% then step",
    cfg: { alpha: 5_000n, maxDev: 100n, ewma: 100_000_000n }, rawP: 90_000_000n },
  { id: "CM.ewma-clamp-up", targets: [], want: "crank", why: "alpha 5000, maxDevBps 100, EWMA 1e8, source 1.1e8: clamp to EWMA + 1% then step (mirror coverage)",
    cfg: { alpha: 5_000n, maxDev: 100n, ewma: 100_000_000n }, rawP: 110_000_000n },
  { id: "CM.ewma-same-slot-reuse", targets: [], want: "crank", why: "alpha 5000, EWMA 1e8 already blended this slot (tag = slot + 1): the stored EWMA is the target, source ignored",
    cfg: { alpha: 5_000n, maxDev: 100n, ewma: 100_000_000n }, tagNow: true, rawP: 150_000_000n },
  { id: "CM.forged.ewma-zero-tag-now", targets: ["L2441CMP1"], want: "crank", why: "alpha 5000, EWMA word 0 with this slot's tag (never written: a blended EWMA is > 0): blend from the source",
    cfg: { alpha: 5_000n, ewma: 0n }, tagNow: true, rawP: 100_100_000n },
  // ---------------------------------------------------------------- avgPremU64 (2457-2461) and relayRateU64 (2463-2480)
  { id: "CM.prem-decay-early", targets: ["L2460IFF1", "L2460ARI1"], want: "crank", why: "premium +50000, decay 100 slots, dt 10 (dt <= S): average 50000*(200-10)/200 = 47500 -> rate 47500",
    mkt: { fundingCfg: packFunding({ maxFundBps: 1000n, decay: 100n }), prem: PZ + 50_000n } },
  { id: "CM.prem-decay-late", targets: [], want: "crank", why: "premium +50000, decay 10 slots, dt 20 (dt > S): average 50000*10/40 = 12500 (mirror coverage)",
    dt: 20n, mkt: { fundingCfg: packFunding({ maxFundBps: 1000n, decay: 10n }), prem: PZ + 50_000n } },
  { id: "CM.rate-neg-base-covers", targets: ["L2475IFF1", "L2476ARI1", "L2477IFF1"], want: "crank", why: "base 3000, premium -1000 (mag 1000 <= base): rate base - mag = 2000, direction 0",
    mkt: { fundingCfg: packFunding({ base: 3_000n, maxFundBps: 1000n }), prem: PZ - 1_000n } },
  { id: "CM.rate-neg-base-over-cap", targets: ["L2477IFT1"], want: "crank", why: "base 3000, premium -1000, maxFund8hBps 10 (cap 1000): rate min(2000, 1000) = 1000",
    mkt: { fundingCfg: packFunding({ base: 3_000n, maxFundBps: 10n }), prem: PZ - 1_000n } },
  { id: "CM.rate-neg-mag-over-base", targets: ["L2479ARI1"], want: "crank", why: "base 1000, premium -5000 (mag > base): rate mag - base = 4000, direction 1",
    mkt: { fundingCfg: packFunding({ base: 1_000n, maxFundBps: 1000n }), prem: PZ - 5_000n } },
  { id: "CM.rate-neg-mag-over-cap", targets: ["L2480IFT1"], want: "crank", why: "base 1000, premium -5000, cap 1000: rate min(4000, 1000) = 1000, direction 1",
    mkt: { fundingCfg: packFunding({ base: 1_000n, maxFundBps: 10n }), prem: PZ - 5_000n } },
  { id: "CM.forged.premium-word-zero", targets: ["L2464IFF1"], want: "crank", why: "premiumEwma word 0 (Core writes PREM_ZERO +- 150000 only): read as zero premium, rate 0",
    mkt: { fundingCfg: FUND, prem: 0n } },
  // ---------------------------------------------------------------- netCarry (2482-2492): carry direction 0 vs accrual direction 1 (aW 50 K units, aF 1e6)
  { id: "CM.carry-ge-frac-ge", targets: ["L2488LOG1", "L2489IFF1", "L2490IFF1", "L2490ARI1", "L2490ARI2"], want: "crank", why: "carry 100 units + 3e6 vs accrual 50 + 1e6: net (0, 50, 2e6)", ...NC(100n, 3_000_000n) },
  { id: "CM.carry-ge-frac-lt", targets: ["L2490IFT1", "L2490ARI3", "L2490ARI4", "L2490ARI5", "L2490ARI6"], want: "crank", why: "carry 100 + 5e5 vs 50 + 1e6: borrow, net (0, 49, 6.7e6)", ...NC(100n, 500_000n) },
  { id: "CM.carry-ge-frac-eq", targets: ["L2490CMP1"], want: "crank", why: "carry 100 + 1e6 vs 50 + 1e6: net (0, 50, 0)", ...NC(100n, 1_000_000n) },
  { id: "CM.carry-equal-cancels", targets: ["L2488CMP3"], want: "crank", why: "carry 50 + 1e6 vs 50 + 1e6: net zero; the stored carry sign keeps the carry's direction 0", ...NC(50n, 1_000_000n) },
  { id: "CM.carry-lt-frac-lt", targets: ["L2492ARI1"], want: "crank", why: "carry 10 + 5e5 vs 50 + 1e6: accrual wins, net (1, 40, 5e5)", ...NC(10n, 500_000n) },
  { id: "CM.carry-lt-frac-eq", targets: ["L2492CMP1"], want: "crank", why: "carry 10 + 1e6 vs 50 + 1e6: net (1, 40, 0)", ...NC(10n, 1_000_000n) },
  { id: "CM.carry-lt-frac-gt", targets: ["L2492ARI3", "L2492ARI4", "L2492ARI5", "L2492ARI6"], want: "crank", why: "carry 10 + 3e6 vs 50 + 1e6: borrow, net (1, 39, 5.2e6)", ...NC(10n, 3_000_000n) },
  // ---------------------------------------------------------------- handleCrank (2537-2605)
  { id: "CM.carry-cap-at-max-units", targets: ["L1608CST1", "L2558IFT1"], want: "crank", why: "mark 1e11, maxStaleness 9000 (capHold 1.09e13 K units > CARRY_MAX_UNITS), carry 2^27 * 1e4 K units, accrual 1.39e10, price takes the whole budget (fundK 0): kept carry = 2^27 * 1e4 K units",
    cfg: { carry: 0x8000000n * 10_000n * F }, mkt: { markPrice: 100_000_000_000n, maxStal: 9_000n, fundingCfg: FUND, prem: PZ + 100_000n }, rawP: 101_000_000_000n },
  { id: "CM.empty-market-carry-ignored", targets: ["L2569IFT1"], want: "crank", why: "empty market (OI and basis 0), funding on, carry 5 units: the carry is not read (fundK 0, carry cleared)",
    cfg: { carry: 5n * F }, mkt: { ...EMPTY, fundingCfg: FUND }, rawP: 100_100_000n },
  { id: "CM.empty-market-carry-sign-cleared", targets: ["L2603IFT1", "L2586IFF1"], want: "crank", why: "empty market, carry 0 with sign 1: fundSign 0 sent, stored carry sign 0",
    cfg: { carry: 0n, carrySign: 1 }, mkt: { ...EMPTY, fundingCfg: FUND }, rawP: 100_100_000n },
  { id: "CM.forged.isempty-short-basis-only", targets: ["L2543LOG1", "L2543LOG2", "L2543LOG3"], want: "crank", why: "OI long/short 0, basis long 0, basis short 1: not empty, the step is clamped to maxMove (5e5)",
    mkt: { oiL: 0n, oiS: 0n, rL: 0n, rS: 1n }, rawP: 102_000_000n },
  { id: "CM.forged.last-oracle-slot-ahead", targets: ["L2546IFT1"], want: "hold", why: "lastOracleSlot 5 slots after the clock slot: dt 0, a hold", dt: -5n, rawP: 102_000_000n },
  { id: "CM.forged.max-move-1-next-slot", targets: ["L2548CMP2"], want: "crank", why: "maxMoveBps 1 (Core allows it; InitRelay refuses < 2), dt 1: no halving at 1 bp: the source 4900 away is inside the full step 1e4, lands and pays (with a half step of 5000 it would be tracking-limited and held)",
    dt: 1n, mkt: { maxMove: 1n, fundingCfg: FUND, prem: PZ + 100_000n }, rawP: 100_004_900n },
  { id: "CM.forged.staleness-over-dt-cap", targets: ["L2556IFT1"], want: "crank", why: "maxStaleness 1e6 (> MAX_STALENESS; hold horizon 875000 > 720000), mark 1e6, maxFund8hBps 1, carry 5e7 K units: carry kept = capHold at 720000 slots = 1e7 K units",
    cfg: { carry: 50_000_000n * F }, mkt: { markPrice: 1_000_000n, maxStal: 1_000_000n, fundingCfg: packFunding({ maxFundBps: 1n }), prem: PZ + 100n }, rawP: 1_020_000n },
  { id: "CM.fits-false-lands", targets: ["L2576ARI1"], want: "crank", why: "mark 5000, maxMoveBps 2 (full step 1, half 0), cap 1000: pCap 1 K unit (0 one slot earlier), next-slot cap 2 K units needs 1 price unit > 0 (fits false): the gate does not hold need 2, lands", ...fitRow(5_000n, 2n, 1_000n) },
  { id: "CM.fits-at-half-holds", targets: ["L2578CMP1"], want: "hold", why: "mark 10000, maxMoveBps 2 (full step 2, half 1), cap 1000: pCap 2 K units, next-slot cap 4 needs 1 price unit = the half (fits true), need 3 > pCap: held", ...fitRow(10_000n, 2n, 1_000n) },
  { id: "CM.need-below-carry-halved", targets: ["L2592IFT1"], want: "crank", why: "dt 1 (halved), near, carry 100 units dir 0 vs accrual 10 units dir 1: owed 90 < carry 100, need 0, lands",
    dt: 1n, cfg: { carry: 100n * F + 3_000_000n }, mkt: { markPrice: 730_000n, fundingCfg: FUND, prem: PZ - 100n }, rawP: 730_010n },
  { id: "CM.down-move-funds", targets: ["L2580IFT1", "L2580ARI2"], want: "crank", why: "source 1e5 below the mark, premium +100000: price step down 1e5, remaining budget 4e5, funding 13888888 K units",
    mkt: { fundingCfg: FUND, prem: PZ + 100_000n }, rawP: 99_900_000n },
  // ---------------------------------------------------------------- wholeFunding: a side cut by a bankruptcy (raw basis above open interest); premium +50000 is 6944444 K units due
  { id: "CM.reduced-payer", targets: [], want: "crank", why: "longs pay and stand at 1/100 of their raw basis: 6944400 K units sent, 44 K units stay in the carry",
    mkt: { fundingCfg: FUND, prem: PZ + 50_000n, rL: 100_000_000n } },
  { id: "CM.reduced-receiver", targets: [], want: "crank", why: "shorts receive and stand at 1/100 of their raw basis: 6944400 K units sent, the rest stays in the carry",
    mkt: { fundingCfg: FUND, prem: PZ + 50_000n, rS: 100_000_000n } },
  { id: "CM.reduced-both-uneven", targets: [], want: "crank", why: "shorts pay at 1000000 of 7000003 raw, longs receive at 1000000 of 3000001: cut on the payer's side first, then on the receiver's; Core's charge beyond the amount sent comes off the carry",
    mkt: { fundingCfg: FUND, prem: PZ - 50_000n, rL: 3_000_001n, rS: 7_000_003n } },
  { id: "CM.reduced-all-carried", targets: [], want: "crank", why: "mark 361000, premium +100: 50 K units due, less than one per raw unit at 1/100: 0 sent, all of it carried; the source moved, so the crank lands",
    mkt: { markPrice: 361_000n, fundingCfg: FUND, prem: PZ + 100n, rL: 100_000_000n }, rawP: 362_000n },
  { id: "CM.reduced-uneven-lands", targets: [], want: "crank", why: "mark 361000, premium +5: 2.5 K units due, longs pay at 10/19 of their raw basis: 1 K unit sent. The source rose 1000 units and Core rounds move and funding once: this 1 K unit costs the longs nothing, so it goes back to the carry",
    mkt: { markPrice: 361_000n, fundingCfg: FUND, prem: PZ + 5n, rL: 1_900_000n }, rawP: 362_000n },
  { id: "CM.reduced-uneven-full-step", targets: [], want: "crank", why: "the source rose 957 units: here the same 1 K unit costs the longs a whole step, 1.9 K units, and 1.9 come off the carry",
    mkt: { markPrice: 361_000n, fundingCfg: FUND, prem: PZ + 5n, rL: 1_900_000n }, rawP: 361_957n },
  { id: "CM.reduced-uneven-falls-nothing", targets: [], want: "crank", why: "the source fell 951 units, the longs lose the move and pay the funding: Core's one rounding up hides the 1 K unit",
    mkt: { markPrice: 361_000n, fundingCfg: FUND, prem: PZ + 5n, rL: 1_900_000n }, rawP: 360_049n },
  { id: "CM.reduced-uneven-falls-full-step", targets: [], want: "crank", why: "the source fell 954 units: the 1 K unit costs a whole step, 1.9 K units",
    mkt: { markPrice: 361_000n, fundingCfg: FUND, prem: PZ + 5n, rL: 1_900_000n }, rawP: 360_046n },
  { id: "CM.reduced-uneven-waits", targets: [], want: "hold", why: "the same with an unchanged source: Core's rounding would keep 0.9 of 1.9, more than a sixteenth: a hold",
    mkt: { markPrice: 361_000n, fundingCfg: FUND, prem: PZ + 5n, rL: 1_900_000n }, rawP: 361_000n },
  { id: "CM.reduced-uneven-shorts-land", targets: [], want: "crank", why: "premium -5: the shorts pay, at 10/19; the longs at 10/11 receive",
    mkt: { markPrice: 361_000n, fundingCfg: FUND, prem: PZ - 5n, rL: 1_100_000n, rS: 1_900_000n }, rawP: 362_000n },
  { id: "CM.reduced-receiver-waits", targets: [], want: "hold", why: "premium +30: 15 K units due, shorts receive at 10/11: under 16 K units their loss of up to one could be a sixteenth: a hold",
    mkt: { markPrice: 361_000n, fundingCfg: FUND, prem: PZ + 30n, rS: 1_100_000n }, rawP: 361_000n },
  { id: "CM.same-slot-holds", targets: [], want: "hold", why: "dt 0 (Core already updated this slot): a hold", dt: 0n, rawP: 102_000_000n },
  { id: "CM.min-fund-dt-holds", targets: [], want: "hold", why: "minFundDt 20, dt 10, price unchanged: a hold", cfg: { minFundDt: 20n } },
  // ---------------------------------------------------------------- forward clock jumps (run last, in this order)
  { id: "CM.dt-past-ten-8h-windows", targets: ["L2552IFT1"], want: "crank", travel: "past-720k", why: "dt 800000 > 720000: funding over 720000 slots = 1e7 K units (Core's own cap)",
    dt: 800_000n, mkt: { markPrice: 1_000_000n, fundingCfg: packFunding({ maxFundBps: 1n }), prem: PZ + 100n }, rawP: 1_000_000n },
  { id: "CM.ewma-first-crank-at-tag-wrap-slot", targets: ["L2441CMP1"], want: "crank", travel: "tag-wrap", why: "fresh EWMA (0, tag 0) cranked at a slot s with s + 1 = 0 mod 2^32 (tag 0): blend from the source",
    cfg: { alpha: 5_000n }, rawP: 100_100_000n },
  { id: "CM.forged.prem-avg-dt-past-2^40", targets: ["L2458IFT1"], want: "crank", travel: "plus-2^41", why: "premium +1e9 (forged), decay 65535, dt 2^41: average uses dt 2^40 -> 29, funding 2900000 K units",
    dt: 1n << 41n, mkt: { markPrice: 1_000_000n, fundingCfg: packFunding({ maxFundBps: 1000n, decay: 65_535n }), prem: PZ + 1_000_000_000n }, rawP: 1_000_000n },
];

/** the cfg, market and source price a row sets up at clock slot `cur` */
export function rowState(r: Row, cur: bigint): { c: Cfg; mk: Mkt; rawP: bigint } {
  const c = { ...BASE_CFG, ...r.cfg } as Cfg; if (r.tagNow) c.tag = (cur + 1n) & 0xFFFFFFFFn;
  const m0 = { ...BASE_MKT, ...r.mkt }; const mk = { ...m0, lastSlot: cur - (r.dt ?? 10n) } as Mkt;
  return { c, mk, rawP: r.rawP ?? m0.markPrice };
}
