/**
 * v8e client unit (no chain): the anchor word @496 as `parseRiskCfg` reads it (Lean `anchorP0` / `packP0`, RiskController.lean) and
 * the re-mark `eqAt` (Lean `eqAt`). v8f: the high end @264 (Lean `rangeHi`, spread masked) and the exit charge (Lean `rangeCharge`).
 * A: the cohort table of a 720 B cfg (Lean `CoOff`), the per-cohort charge with the exit fee (Lean `coChargeOne`, `coCharge`); the
 * legacy words are read from a 552 B cfg. Run: tsx e2e/risk-anchor-client-unit.ts (exit 1 on any failure).
 * Expected values are worked by hand from the Lean definitions; spec docs/risk-spec-2.11.md "The anchor".
 */
import * as rc from "../client/risk.js";

let failed = 0;
const check = (id: string, ok: boolean, detail: string) => { if (!ok) failed++; console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const cfgWith = (w: bigint) => { const b = Buffer.alloc(rc.RC_CFG_SIZE_V8); b.writeUInt32LE(0x43524c50, 0); b.writeUInt8(rc.RC_CFG_VERSION, 7); b.writeBigUInt64LE(w, 496); return rc.parseRiskCfg(b); };
const TAG = 0xe8n << 56n;
const cfg2 = (w: bigint, w264: bigint) => { const b = Buffer.alloc(rc.RC_CFG_SIZE_V8); b.writeUInt32LE(0x43524c50, 0); b.writeUInt8(rc.RC_CFG_VERSION, 7); b.writeBigUInt64LE(w, 496); b.writeBigUInt64LE(w264, 264); return rc.parseRiskCfg(b); };

// the word @496: σ bits 0-15, p0 bits 16-55, tag 0xE8 bits 56-63
{ const c = cfgWith(2000n); check("A1.v8c-word-no-p0", c.anchorP0 === 0n && c.padBps === 2000n, `σ only: p0 ${c.anchorP0}, σ ${c.padBps}`); }
{ const c = cfgWith((483_599_991n << 16n) | 2000n); check("A2.v8d-code-no-p0", c.anchorP0 === 0n && c.padBps === 2000n, `v8d budget code 483599991: p0 ${c.anchorP0}, σ ${c.padBps}`); }
{ const c = cfgWith(TAG | (100_000_000n << 16n) | 3000n); check("A3.tagged-p0", c.anchorP0 === 100_000_000n && c.padBps === 3000n, `tagged: p0 ${c.anchorP0}, σ ${c.padBps}`); }
{ const c = cfgWith(TAG | (1_000_000_000_000n << 16n) | 5000n); check("A4.max-price-fits", c.anchorP0 === 1_000_000_000_000n && c.padBps === 5000n, `MAX_PRICE 1e12: p0 ${c.anchorP0}`); }
{ const c = cfgWith((0xe7n << 56n) | (100_000_000n << 16n) | 2000n); check("A5.other-tag-no-p0", c.anchorP0 === 0n, `top byte 0xE7: p0 ${c.anchorP0}`); }

// eqAt: loss ⌈m·d/1e6⌉ (floored at 0), gain ⌊(m−1)·d/1e6⌋, no move or no leg: unchanged
check("E1.same-mark", rc.eqAt(1_000_000_000n, 20_000_000n, true, 100_000_000n, 100_000_000n) === 1_000_000_000n, "p0 == mark: unchanged");
check("E2.no-leg", rc.eqAt(1_000_000_000n, 0n, true, 84_000_000n, 100_000_000n) === 1_000_000_000n, "m 0: unchanged");
check("E3.long-gain-to-p0", rc.eqAt(1_000_000_000n, 20_000_000n, true, 84_000_000n, 100_000_000n) === 1_319_999_984n, `long 20 u, 84 -> 100: +⌊19999999·16e6/1e6⌋ = ${rc.eqAt(1_000_000_000n, 20_000_000n, true, 84_000_000n, 100_000_000n)}`);
check("E4.short-loss-to-p0", rc.eqAt(1_000_000_000n, 20_000_000n, false, 84_000_000n, 100_000_000n) === 680_000_000n, "short 20 u, 84 -> 100: −⌈20e6·16e6/1e6⌉");
check("E5.loss-rounds-up", rc.eqAt(1_000n, 3n, false, 1n, 2n) === 999n, "short 3 atoms, d 1: −⌈3/1e6⌉ = −1");
check("E6.gain-rounds-down", rc.eqAt(1_000n, 3n, true, 1n, 2n) === 1_000n, "long 3 atoms, d 1: +⌊2/1e6⌋ = 0");
check("E7.loss-floors-at-0", rc.eqAt(100_000_000n, 20_000_000n, false, 84_000_000n, 100_000_000n) === 0n, "loss 320 > eq 100: 0");
check("E8.long-loss-down", rc.eqAt(1_000_000_000n, 20_000_000n, true, 119_000_000n, 100_000_000n) === 620_000_000n, "long 20 u, 119 -> 100: −380");
check("E9.short-gain-down", rc.eqAt(1_000_000_000n, 20_000_000n, false, 119_000_000n, 100_000_000n) === 1_379_999_981n, "short 20 u, 119 -> 100: +⌊19999999·19e6/1e6⌋");

// v8f: hi = the tagged bits 16-55 of @264 when lo is stored, else lo; the spread is bits 0-15 of @264
{ const c = cfg2(TAG | (100_000_000n << 16n) | 2000n, 30n); check("R1.untagged-hi-reads-lo", c.anchorHi === 100_000_000n && c.spreadBps === 30n, `hi ${c.anchorHi}, spread ${c.spreadBps}`); }
{ const c = cfg2(TAG | (80_000_000n << 16n) | 2000n, TAG | (120_000_000n << 16n) | 30n); check("R2.tagged-hi", c.anchorP0 === 80_000_000n && c.anchorHi === 120_000_000n && c.spreadBps === 30n, `[${c.anchorP0}, ${c.anchorHi}], spread ${c.spreadBps}`); }
{ const c = cfg2(2000n, TAG | (120_000_000n << 16n) | 30n); check("R3.no-lo-no-range", c.anchorP0 === 0n && c.anchorHi === 0n && c.spreadBps === 30n, `lo untagged: hi ${c.anchorHi}`); }
// rangeCharge: ⌈aL·(qhi − x − ⌊xσ⌋)⁺/1e6⌉ + ⌈aS·(x − ⌊xσ⌋ − qlo)⁺/1e6⌉, qhi = hi + ⌈hiσ⌉, qlo = lo − ⌈loσ⌉
check("C1.no-range", rc.rangeCharge(0n, 0n, 100_000_000n, 20_000_000n, 20_000_000n, 2000n) === 0n, "lo 0: 0");
check("C2.single-mark", rc.rangeCharge(100_000_000n, 100_000_000n, 100_000_000n, 20_000_000n, 20_000_000n, 2000n) === 0n, "[100, 100] at 100: the loss term covers the band");
check("C3.long-at-lo", rc.rangeCharge(80_000_000n, 100_000_000n, 80_000_000n, 1_000_000n, 1_000_000n, 2000n) === 24_000_000n, "[80, 100] at 80, 1 u each side: long 120 − 96 = 24, short 0");
check("C4.short-at-hi", rc.rangeCharge(80_000_000n, 100_000_000n, 100_000_000n, 1_000_000n, 1_000_000n, 2000n) === 16_000_000n, "[80, 100] at 100: short 80 − 64 = 16, long 0");
check("C5.rounds-up", rc.rangeCharge(100_000_000n, 100_000_001n, 100_000_000n, 3n, 0n, 0n) === 1n, "3 atoms × 1 atom / 1e6: ⌈⌉ = 1");

// A: the cohort charge (Lean `coChargeOne`): v8f's charge on the cohort's own band + ⌈⌈aL·qhi/1e6⌉·fee/1e4⌉ + ⌈⌈aS·x/1e6⌉·fee/1e4⌉
check("CO1.single-mark-no-fee", rc.coChargeOne(100_000_000n, 100_000_000n, 100_000_000n, 20_000_000n, 20_000_000n, 2000n, 0n) === 0n, "[100, 100] at 100, fee 0: 0");
check("CO2.long-fee-at-qhi", rc.coChargeOne(100_000_000n, 100_000_000n, 100_000_000n, 20_000_000n, 0n, 2000n, 10n) === 2_400_000n, "20 u long, qhi 120, 10 bps: 2400 notional -> 2.40");
check("CO3.short-fee-at-x", rc.coChargeOne(100_000_000n, 100_000_000n, 100_000_000n, 0n, 20_000_000n, 2000n, 10n) === 2_000_000n, "20 u short at x 100, 10 bps: 2.00");
const M = { markPrice: 100_000_000n, imBps: 3000n, minMm: 1_000_000n, tradeFeeBps: 10n, oiLong: 1_000_000_000_000n, oiShort: 1_000_000_000_000n, rawBasisLong: 1_000_000_000_000n, rawBasisShort: 1_000_000_000_000n, kLong: 0n, kShort: 0n };
const co = (slot: number, aL: bigint, aS: bigint, lo: bigint, hi: bigint) => ({ slot, fe: BigInt(slot), aL, aS, lo, hi, live: (aL | aS) !== 0n });
{ const t = rc.coCharge(M, [co(0, 1_000_000n, 0n, 100_000_000n, 100_000_000n), co(1, 1_000_000n, 0n, 300_000_000n, 300_000_000n)], 100_000_000n, 0n, 0n, 2000n);
  check("CO4.two-cohorts-own-bands", t === 240_480_000n, `[100] and [300], 1 u long each, at 100: 0 + 0.12 fee + 240 + 0.36 fee = ${t} (v8f one range [100, 300]: ${rc.rangeCharge(100_000_000n, 300_000_000n, 100_000_000n, 2_000_000n, 0n, 2000n)})`); }
{ const t = rc.coCharge(M, [co(0, 1_000_000n, 0n, 100_000_000n, 100_000_000n), co(1, 0n, 0n, 300_000_000n, 300_000_000n)], 100_000_000n, 0n, 0n, 2000n);
  check("CO5.dead-cohort-adds-nothing", t === 120_000n, `the [300] slot has zero sums: only cohort 0's fee 0.12 = ${t}`); }
// PREREVIEW-A MED-1: at an end of cohort k, cohort j is charged on the hull of its range and k's
{ const j = co(1, 0n, 1_000_000n, 125_000_000n, 125_000_000n), k = co(0, 1_000_000n, 0n, 100_000_000n, 115_000_000n);
  const own = rc.coCharge(M, [k, j], 115_000_000n, 0n, 0n, 2000n), hull = rc.coCharge(M, [k, j], 115_000_000n, 0n, 0n, 2000n, k);
  check("CO7.hull-charge-at-k-end", hull - own === 12_000_000n, `j = [125] 1 u short at k = [100, 115]'s end 115: own qlo 100 -> 0; hull qlo 80, x − ⌊xσ⌋ = 92 -> 12.00 more (own ${own}, hull ${hull})`); }
{ const b = Buffer.alloc(rc.RC_CFG_SIZE); b.writeUInt32LE(0x43524c50, 0); b.writeUInt8(rc.RC_CFG_VERSION, 7); b.writeBigUInt64LE(2000n, 496);
  b.writeBigUInt64LE(7n, rc.CO_EPOCH_OFF);
  const put = (i: number, fe: bigint, aL: bigint, aS: bigint, lo: bigint, hi: bigint) => { const o = rc.CO_TAB_OFF + i * rc.CO_STRIDE; b.writeBigUInt64LE(fe, o); b.writeBigUInt64LE(aL, o + 8); b.writeBigUInt64LE(aS, o + 16); b.writeBigUInt64LE(lo, o + 24); b.writeBigUInt64LE(hi, o + 32); };
  put(0, 3n, 5n, 0n, 100_000_000n, 115_000_000n); put(1, 1n, 0n, 0n, 40_000_000n, 40_000_000n); put(2, 7n, 0n, 9n, 125_000_000n, 125_000_000n);
  const c = rc.parseRiskCfg(b); const live = (c.cohorts ?? []).filter((k) => k.live);
  check("CO6.parse-cohorts-hull", c.coEpoch === 7n && live.length === 2 && c.anchorP0 === 100_000_000n && c.anchorHi === 125_000_000n && c.padBps === 2000n,
    `coEpoch ${c.coEpoch}; live ${live.map((k) => `${k.slot}[${k.lo},${k.hi}]`).join(" ")}; hull [${c.anchorP0}, ${c.anchorHi}] (the dead [40] slot ignored)`); }

console.log(failed ? `\nANCHOR CLIENT UNIT: ${failed} failed` : "\nANCHOR CLIENT UNIT: all ok");
process.exit(failed ? 1 : 0);
