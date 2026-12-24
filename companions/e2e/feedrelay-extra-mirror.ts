/**
 * Mirror of handleCrank for the `ex` suite (feedrelay-extra-e2e.ts): the same head formula as feedrelay-crankmath-mirror.ts `crank` (it reuses
 * that file's helpers), with hooks for the crank-math mutants of the appended operators (ci/gen-feedrelay-mutants.py MDC / MUL):
 *   L2444MDC1 smoothSource maxDev mulDiv64Ceil -> mulDiv64       L2460MDC1 avgPremU64 (dt <= S) mulDiv64 -> mulDiv64Ceil
 *   L2471MDC1 relayRateU64 mag mulDiv64 -> mulDiv64Ceil           L2534MDC1 Crank wideConf bound mulDiv64 -> mulDiv64Ceil
 *   L2552MUL1 / L2556MUL1 / L2576MUL1  `SLOTS_PER_8H * 10` -> `SLOTS_PER_8H + 10` in the compare of dtCap / holdCap / dtNext
 * `crankX(c, mk, rawP, conf, cur)` with no mutant must equal the cm mirror's `crank` (the suite checks this on every row).
 */
import {
  mulDiv, mulDivCeil, ewmaBlend, netCarry, fundSplit, pricePlan, nearU, farTrack, gateRefuses, holdHzn, crankStep, coreRefusal, ArithFail,
  wholeFunding, BPS, K_SCALE, unitsCeil, FUND_DEN, PREM_ZERO, HOLD_DIST_BPS, MASK, Cfg, Mkt, Outcome,
} from "./feedrelay-crankmath-mirror.js";

const w = (x: bigint) => ((x % (1n << 64n)) + (1n << 64n)) % (1n << 64n);
const S8H = 72_000n, DT_MAX = S8H * 10n, DT_MUT = S8H + 10n, CARRY_MAX = 0x8000000n * K_SCALE;
export const EX_MUTANTS = ["L2444MDC1", "L2460MDC1", "L2471MDC1", "L2534MDC1", "L2552MUL1", "L2556MUL1", "L2576MUL1"] as const;

function smooth(c: Cfg, rawP: bigint, cur: bigint, m?: string) {
  const keep = { ewma: c.ewma, tag: c.tag };
  if (c.alpha === 0n) return { target: rawP, ...keep };
  const prev = c.ewma, tag = (cur + 1n) & 0xFFFFFFFFn;
  if (prev > 0n && c.tag === tag) return { target: prev, ...keep };
  let cl = rawP;
  if (c.maxDev > 0n && prev > 0n) {
    const md = m === "L2444MDC1" ? mulDiv(prev, c.maxDev, BPS) : mulDivCeil(prev, c.maxDev, BPS);
    if (rawP > prev) { const d = rawP - prev; cl = d > md ? w(prev + md) : rawP; }
    else { const d = prev - rawP; cl = d > md ? (prev > md ? prev - md : 1n) : rawP; }
  }
  const next = ewmaBlend(prev, cl, c.alpha);
  return { target: next, ewma: next, tag };
}
function avgPrem(p0: bigint, dt0: bigint, S: bigint, m?: string): bigint {
  const L = 0x10000000000n, dt = dt0 < L ? dt0 : L;
  if (S === 0n || dt === 0n) return p0;
  if (dt <= S) return (m === "L2460MDC1" ? mulDivCeil : mulDiv)(p0, w(2n * S - dt), w(2n * S));
  return mulDiv(p0, S, w(2n * dt));
}
function relayRate(prem: bigint, fc: bigint, mult: bigint, dt: bigint, m?: string): [number, bigint] {
  const stored = prem === 0n ? PREM_ZERO : prem;
  const dead = (fc >> 16n) & 0xFFFFn, base = fc & 0xFFFFn, cap = ((fc >> 32n) & 0xFFFFn) * 100n;
  const pos = stored >= PREM_ZERO, abs = pos ? w(stored - PREM_ZERO) : w(PREM_ZERO - stored);
  const avg = avgPrem(abs, dt, (fc >> 48n) & 0xFFFFn, m);
  const mag = (m === "L2471MDC1" ? mulDivCeil : mulDiv)(avg > dead ? w(avg - dead) : 0n, mult, BPS);
  if (pos) { const r = w(mag + base); return [0, r < cap ? r : cap]; }
  if (base >= mag) { const r = base - mag; return [0, r < cap ? r : cap]; }
  const r = mag - base; return [1, r < cap ? r : cap];
}

/** handleCrank from the wideConf check (FeedRelay.lean:2534) on, for a Pyth reading (rawP, conf) at slot `cur`; `maxConfBps` from the cfg */
export function crankX(c: Cfg, mk: Mkt, rawP: bigint, conf: bigint, maxConfBps: bigint, cur: bigint, m?: string): Outcome {
  let ew = { ewma: c.ewma, tag: c.tag };
  try {
    const bound = (m === "L2534MDC1" ? mulDivCeil : mulDiv)(rawP, maxConfBps, BPS);
    if (!(conf <= bound)) return { kind: "fail", why: "wideConf 965" };
    const sm = smooth(c, rawP, cur, m); ew = { ewma: sm.ewma, tag: sm.tag }; const target = sm.target;
    const oldP = mk.markPrice, last = mk.lastSlot, fc = mk.fundingCfg, rawMaxMove = mk.maxMove;
    const isEmpty = mk.oiL === 0n && mk.oiS === 0n && mk.rL === 0n && mk.rS === 0n;
    const dt = cur > last ? cur - last : 0n;
    const halved = cur === w(last + 1n) && rawMaxMove > 1n;
    const maxAllowed = mulDiv(oldP, rawMaxMove, halved ? 2n * BPS : BPS);
    if (halved && !isEmpty && maxAllowed === 0n) return { kind: "hold", target, dt, need: 0n, fundK: 0n, ...ew };
    const mf = ((fc >> 32n) & 0xFFFFn) * 100n;
    const dtCap = dt < (m === "L2552MUL1" ? DT_MUT : DT_MAX) ? dt : DT_MAX;
    const pCap = dtCap === 0n ? 0n : mulDiv(oldP, w(mf * dtCap), FUND_DEN);
    const holdDt = holdHzn(mk.maxStal);
    const holdCap = holdDt < (m === "L2556MUL1" ? DT_MUT : DT_MAX) ? holdDt : DT_MAX;
    const capHold = holdCap === 0n ? 0n : mulDiv(oldP, w(mf * holdCap), FUND_DEN);
    const carryMaxW = capHold < CARRY_MAX ? capHold : CARRY_MAX;
    const [rSign, rate] = relayRate(mk.prem, fc, c.mult, dt, m);
    const active = !(isEmpty || fc === 0n), accrues = active && rate !== 0n && dtCap !== 0n;
    const x = w(rate * dtCap), aW = accrues ? mulDiv(oldP, x, FUND_DEN) : 0n, aF = accrues ? w(w(oldP * x) - w(aW * FUND_DEN)) : 0n;
    const carryIn = active ? c.carry : 0n, cW = carryIn / FUND_DEN;
    const [oDir, oW, oF] = netCarry(c.carrySign, cW, carryIn % FUND_DEN, rSign, aW, aF);
    const holdCapP = mulDivCeil(oldP, HOLD_DIST_BPS, BPS);
    const [, t2, trackLim] = pricePlan(oldP, target, maxAllowed, unitsCeil(pCap), unitsCeil(oW), holdCapP, halved && !isEmpty, isEmpty);
    const maxFull = mulDiv(oldP, rawMaxMove, BPS);
    const dtNext = dtCap < (m === "L2576MUL1" ? DT_MUT : DT_MAX) ? w(dtCap + 1n) : dtCap;
    const fits = unitsCeil(mulDiv(oldP, w(mf * dtNext), FUND_DEN)) <= (maxFull >> 1n);
    const np = crankStep(oldP, t2, rawMaxMove, cur, last, isEmpty);
    const diff = np >= oldP ? np - oldP : oldP - np, rem = (maxAllowed >= diff ? maxAllowed - diff : 0n) * K_SCALE;
    const mfd = rem === 0n ? 0n : pCap, fundCap = mfd < rem ? mfd : rem;
    const [fundK, , carryStore] = fundSplit(oW, oF, wholeFunding(oDir, oW < fundCap ? oW : fundCap, mk), carryMaxW);
    const carryOut = active ? carryStore : 0n, fundSign = fundK === 0n ? 0 : oDir;
    const need = oW > cW ? oW - cW : 0n, owes = oW !== 0n || oF !== 0n;
    const near = nearU(oldP, target, holdCapP) || farTrack(halved && !isEmpty, trackLim, oldP, target, maxAllowed, maxFull, holdCapP);
    const hold = dt === 0n || (near && gateRefuses(dt, c.minFundDt, holdDt, np === oldP, halved && !isEmpty, trackLim, fits, owes, oW !== 0n, pCap, rem, need, capHold, fundK));
    if (hold) return { kind: "hold", target, dt, need, fundK, ...ew };
    const ref = coreRefusal(mk, cur, np, fundSign, fundK);
    if (ref) return { kind: "fail", why: "Core " + ref };
    if (c.crankCount + 1n > MASK || c.cumFund + fundK > MASK) return { kind: "fail", why: "checkedAdd64" };
    return { kind: "crank", np, fundSign, fundK, cnt: c.crankCount + 1n, ...ew, carry: carryOut, carrySign: active ? oDir : 0, cumFund: c.cumFund + fundK };
  } catch (e) {
    if (e instanceof ArithFail) return { kind: "fail", why: e.message };
    throw e;
  }
}
