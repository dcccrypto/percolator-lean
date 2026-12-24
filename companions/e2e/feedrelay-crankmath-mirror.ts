/**
 * BigInt mirror of the FeedRelay crank math (Companions/FeedRelay.lean: smoothSource 2436, avgPremU64 2457, relayRateU64 2463,
 * netCarry 2482, handleCrank 2530-2605, and the pure helpers fundSplitU 1645, reserveTargetU 1679, reserveOfU 1735, pricePlanU 1758,
 * nearU 1897, farTrackU 1913, gateRefusesU 1617, crankHoldsU 1953, holdHznOf 2048) plus Toly's helpers it calls (a653dcf:
 * OracleAdapter.ewmaBlendU64, OracleAdapter.computeCrankStep, LeanSVM mulDiv64 / mulDiv64Ceil) and Core UpdateOracle's acceptance
 * checks (SimpleOps.lean handleUpdateOracle). UInt64 `+ - *` wrap (mod 2^64) exactly as in Lean.
 *
 * `mut` (optional) names one generated mutant (ci/gen-feedrelay-mutants.py id) and applies its one-token change: used only by the
 * offline predictor / fuzzer (feedrelay-crankmath-predict.ts). The e2e suite calls the mirror with no mutant (the head's formula).
 */
export const MASK = (1n << 64n) - 1n;
const w = (x: bigint) => ((x % (1n << 64n)) + (1n << 64n)) % (1n << 64n);
export const BPS = 10_000n, POS_SCALE = 1_000_000n, S8H = 72_000n, K_SCALE = 10_000n, FUND_DEN = POS_SCALE * S8H / K_SCALE, PREM_ZERO = 1n << 62n;
export const DT_MAX = S8H * 10n, HOLD_DIST_BPS = 5n, HOLD_UNITS = 256n, HOLD_TOL = 300n, MAX_PRICE = 1_000_000_000_000n;
export const MAX_MKT_NOTIONAL = 100_000_000_000_000_000n;
const CARRY_MAX = (m?: string) => (m === "L1608CST1" ? 0x8000001n : 0x8000000n) * K_SCALE;
/** unitsCeil: price units that hold `k` K units */
export const unitsCeil = (k: bigint) => k / K_SCALE + (k % K_SCALE === 0n ? 0n : 1n);

/** OracleAdapter.wholeFunding: on a side cut by a bankruptcy (raw > oi) the payer's charge is cut to whole K units per raw unit, then the least amount that gives the receiver the same is sent */
export function wholeFunding(sign: number, f: bigint, mk: Mkt): bigint {
  const { oiL, oiS, rL, rS } = mk;
  if (f === 0n || (rL <= oiL && rS <= oiS)) return f;
  const [oiP, rP, oiR, rR] = sign === 0 ? [oiL, rL, oiS, rS] : [oiS, rS, oiL, rL];
  const pay = rP <= oiP || oiP === 0n ? f : mulDiv(mulDiv(oiP, f, rP), rP, oiP);
  return rR <= oiR || oiR === 0n ? pay : mulDivCeil(mulDiv(oiR, pay, rR), rR, oiR);
}

/** Core's charge per raw unit for the funding `sent` in a crank whose price move is `mv` K units: Core rounds price move and funding once, together (`up`: the payer gains the move) */
export function payerCharge(oi: bigint, raw: bigint, sent: bigint, mv: bigint, up: boolean): bigint {
  if (!up) return mulDivCeil(oi, w(mv + sent), raw) - mulDivCeil(oi, mv, raw);
  return mv < sent ? mulDiv(oi, mv, raw) + mulDivCeil(oi, sent - mv, raw) : mulDiv(oi, mv, raw) - mulDiv(oi, mv - sent, raw);
}
/** Core's charge `c` per raw unit against `sent` per contract: [Core took less, the difference in 1/FUND_DEN K units (up when it took more, down when less)] */
export function payerExtra(oi: bigint, raw: bigint, sent: bigint, c: bigint): [boolean, bigint] {
  if (sent === 0n || raw <= oi || oi === 0n) return [false, 0n];
  const d = c * raw - sent * oi;
  return d >= 0n ? [false, mulDivCeil(d, FUND_DEN, oi)] : [true, mulDiv(-d, FUND_DEN, oi)];
}

/** the funding of one crank: [sent, amount the gate counts (0 when Core's rounding would add or take away a sixteenth or more), carry kept] */
export function relayFunding(dir: number, oW: bigint, oF: bigint, cap: bigint, carryMaxW: bigint, mk: Mkt, oldP: bigint, np: bigint): [bigint, bigint, bigint] {
  const [oiP, rP, oiR, rR] = dir === 0 ? [mk.oiL, mk.rL, mk.oiS, mk.rS] : [mk.oiS, mk.rS, mk.oiL, mk.rL];
  const whole = wholeFunding(dir, oW < cap ? oW : cap, mk), cut = whole !== 0n && rP > oiP && oiP !== 0n;
  const [less, extra] = payerExtra(oiP, rP, whole, cut ? payerCharge(oiP, rP, whole, (np >= oldP ? np - oldP : oldP - np) * K_SCALE, np < oldP === (dir === 1)) : 0n);
  const [, nW, nF] = netCarry(dir, oW, oF, less ? dir : dir === 0 ? 1 : 0, extra / FUND_DEN, extra % FUND_DEN);
  const [fundK, , store] = fundSplit(nW, nF, whole, carryMaxW);
  const lossy = (extra + (rR > oiR ? FUND_DEN : 0n)) / (FUND_DEN / 16n) >= fundK;
  return [fundK, lossy ? 0n : fundK, store];
}

/** an arithmetic failure inside the program (mulDiv quotient overflow, checkedAdd64): the transaction fails */
export class ArithFail extends Error {}
export function mulDiv(a: bigint, b: bigint, d: bigint): bigint {
  if (d === 0n) throw new ArithFail("mulDiv denom 0");
  if (a === 0n || b === 0n) return 0n;
  const q = (a * b) / d; if (q > MASK) throw new ArithFail("mulDiv overflow"); return q;
}
export function mulDivCeil(a: bigint, b: bigint, d: bigint): bigint {
  if (d === 0n) throw new ArithFail("mulDiv denom 0");
  if (a === 0n || b === 0n) return 0n;
  const q = mulDiv(a, b, d);
  if ((a | b) <= 0xFFFFFFFFn) { if ((a * b) % d === 0n) return q; }
  else if (w(q * d) === w(a * b)) return q;
  if (q + 1n > MASK) throw new ArithFail("checkedAdd64"); return q + 1n;
}
/** Toly's ewmaBlendU64 @ a653dcf (ceiling step toward spot, never past it) */
export function ewmaBlend(prev: bigint, spot: bigint, a: bigint): bigint {
  if (prev === 0n || a === 0n || a >= BPS) return spot;
  if (spot > prev) { const d = spot - prev, st = w(w(d * a) + BPS - 1n) / BPS; return w(prev + (st < d ? st : d)); }
  const d = prev - spot, st = w(w(d * a) + BPS - 1n) / BPS; return w(prev - (st < d ? st : d));
}

export type Cfg = { alpha: bigint; maxDev: bigint; ewma: bigint; tag: bigint; mult: bigint; minFundDt: bigint; crankCount: bigint; cumFund: bigint; carry: bigint; carrySign: number };
export type Mkt = { markPrice: bigint; lastSlot: bigint; oiL: bigint; oiS: bigint; rL: bigint; rS: bigint; maxMove: bigint; fundingCfg: bigint; prem: bigint; maxStal: bigint };
export type Outcome =
  | { kind: "fail"; why: string; ewma?: bigint; tag?: bigint }
  | { kind: "hold"; target: bigint; dt: bigint; need: bigint; fundK: bigint; ewma: bigint; tag: bigint }
  | { kind: "crank"; np: bigint; fundSign: number; fundK: bigint; cnt: bigint; ewma: bigint; tag: bigint; carry: bigint; carrySign: number; cumFund: bigint };

export function smoothSource(c: Cfg, rawP: bigint, curSlot: bigint, m?: string): { target: bigint; ewma: bigint; tag: bigint } {
  const keep = { ewma: c.ewma, tag: c.tag };
  if (c.alpha === 0n) return { target: rawP, ...keep };
  const prev = c.ewma, tag = (curSlot + 1n) & 0xFFFFFFFFn;
  if ((m === "L2441CMP1" ? prev >= 0n : prev > 0n) && c.tag === tag) return { target: prev, ...keep };
  let cl = rawP;
  if ((m === "L2443CMP1" ? c.maxDev >= 0n : c.maxDev > 0n) && prev > 0n) {
    const md = mulDivCeil(prev, c.maxDev, BPS);
    const up = m === "L2445IFT1" ? true : m === "L2445CMP1" ? rawP >= prev : rawP > prev;
    if (up) { const d = w(rawP - prev); cl = (m === "L2447CMP1" ? d >= md : d > md) ? w(prev + md) : rawP; }
    else {
      const d = w(prev - rawP);
      const g1 = m === "L2450IFF1" ? false : m === "L2450CMP1" ? d >= md : d > md;
      const g2 = m === "L2450IFF2" ? false : m === "L2450IFT2" ? true : m === "L2450CMP2" ? prev >= md : prev > md;
      cl = g1 ? (g2 ? (m === "L2450ARI1" ? w(prev + md) : w(prev - md)) : 1n) : rawP;
    }
  }
  const next = ewmaBlend(prev, cl, c.alpha);
  return { target: next, ewma: next, tag };
}

export function avgPrem(p0: bigint, dt0: bigint, S: bigint, m?: string): bigint {
  const L = 0x10000000000n;
  const dt = (m === "L2458IFT1" ? true : m === "L2458CMP1" ? dt0 <= L : dt0 < L) ? dt0 : L;
  if (S === 0n || dt === 0n) return p0;
  const le = m === "L2460IFF1" ? false : m === "L2460CMP1" ? dt < S : dt <= S;
  if (le) return mulDiv(p0, m === "L2460ARI1" ? w(2n * S + dt) : w(2n * S - dt), w(2n * S));
  return mulDiv(p0, S, w(2n * dt));
}

export function relayRate(prem: bigint, fc: bigint, mult: bigint, dt: bigint, m?: string): [number, bigint] {
  const stored = (m === "L2464IFF1" ? false : prem === 0n) ? PREM_ZERO : prem;
  const dead = (fc >> 16n) & 0xFFFFn, base = fc & 0xFFFFn, cap = ((fc >> 32n) & 0xFFFFn) * 100n;
  const pos = m === "L2468CMP1" ? stored > PREM_ZERO : stored >= PREM_ZERO;
  const abs = pos ? w(stored - PREM_ZERO) : w(PREM_ZERO - stored);
  const avg = avgPrem(abs, dt, (fc >> 48n) & 0xFFFFn, m);
  const mag = mulDiv((m === "L2471CMP1" ? avg >= dead : avg > dead) ? w(avg - dead) : 0n, mult, BPS);
  if (pos) { const r = w(mag + base); return [0, (m === "L2474CMP1" ? r <= cap : r < cap) ? r : cap]; }
  const ge = m === "L2475IFF1" ? false : m === "L2475CMP1" ? base > mag : base >= mag;
  if (ge) {
    const r = m === "L2476ARI1" ? w(base + mag) : w(base - mag);
    const lt = m === "L2477IFF1" ? false : m === "L2477IFT1" ? true : m === "L2477CMP1" ? r <= cap : r < cap;
    return [0, lt ? r : cap];
  }
  const r = m === "L2479ARI1" ? w(mag + base) : w(mag - base);
  return [1, (m === "L2480IFT1" ? true : m === "L2480CMP1" ? r <= cap : r < cap) ? r : cap];
}

export function netCarry(cDir: number, cW: bigint, cF: bigint, aDir: number, aW: bigint, aF: bigint, m?: string): [number, bigint, bigint] {
  const D = FUND_DEN;
  if (cDir === aDir) { const tot = w(cF + aF), b = tot >= D ? 1n : 0n; return [aDir, w(cW + aW + b), w(tot - b * D)]; }
  const fge = m === "L2488CMP3" ? cF > aF : cF >= aF;
  const cGe = m === "L2488LOG1" ? (cW > aW && (cW === aW && fge)) : (cW > aW || (cW === aW && fge));
  if (m === "L2489IFF1" ? false : cGe) {
    const c1 = m === "L2490IFF1" ? false : m === "L2490IFT1" ? true : m === "L2490CMP1" ? cF > aF : cF >= aF;
    if (c1) return [cDir, m === "L2490ARI1" ? w(cW + aW) : w(cW - aW), m === "L2490ARI2" ? w(cF + aF) : w(cF - aF)];
    let W = m === "L2490ARI3" ? w(cW + aW) : w(cW - aW); W = m === "L2490ARI4" ? w(W + 1n) : w(W - 1n);
    let F = m === "L2490ARI5" ? w(cF - D) : w(cF + D); F = m === "L2490ARI6" ? w(F + aF) : w(F - aF);
    return [cDir, W, F];
  }
  if (m === "L2492CMP1" ? aF > cF : aF >= cF) return [aDir, m === "L2492ARI1" ? w(aW + cW) : w(aW - cW), w(aF - cF)];
  let W = m === "L2492ARI3" ? w(aW + cW) : w(aW - cW); W = m === "L2492ARI4" ? w(W + 1n) : w(W - 1n);
  let F = m === "L2492ARI5" ? w(aF - D) : w(aF + D); F = m === "L2492ARI6" ? w(F + cF) : w(F - cF);
  return [aDir, W, F];
}

const min = (a: bigint, b: bigint) => (a < b ? a : b);
const distOf = (oldP: bigint, t: bigint) => (t >= oldP ? t - oldP : oldP - t);
export function fundSplit(oW: bigint, oF: bigint, fundCap: bigint, cmw: bigint): [bigint, bigint, bigint] {
  const f = oW < fundCap ? oW : fundCap, rest = w(oW - f), keep = rest < cmw ? rest : cmw;
  return [f, keep, w(w(keep * FUND_DEN) + oF)];
}
export function reserveTarget(oldP: bigint, target: bigint, maxAllowed: bigint, reserve: bigint, m?: string): bigint {
  const room = reserve < maxAllowed ? maxAllowed - reserve : 0n;
  if (target >= oldP) { const raw = target - oldP; return w(oldP + (raw < room ? raw : room)); }
  const raw = oldP - target, s = raw < room ? raw : room;
  return (m === "L1687IFT1" ? true : oldP > s) ? w(oldP - s) : 1n;
}
export const reserveOf = (pCap: bigint, oW: bigint, maxAllowed: bigint) => { const r = pCap < oW ? pCap : oW, h = maxAllowed >> 1n; return r < h ? r : h; };
export function pricePlan(oldP: bigint, target: bigint, maxAllowed: bigint, pCap: bigint, oW: bigint, holdCap: bigint, halved: boolean, isEmpty: boolean, m?: string): [bigint, bigint, boolean] {
  const dist = distOf(oldP, target), half = maxAllowed >> 1n, lagCap = holdCap < half ? holdCap : half;
  const r0 = reserveOf(pCap, oW, maxAllowed);
  const reserve = dist > w(maxAllowed + lagCap) ? 0n : min(r0, w(w(maxAllowed + lagCap) - dist));
  const room = reserve < maxAllowed ? maxAllowed - reserve : 0n;
  const thr = halved ? room : (holdCap < room ? holdCap : room);
  const t2 = isEmpty || reserve === 0n ? target : reserveTarget(oldP, target, maxAllowed, reserve, m);
  return [reserve, t2, dist >= thr];
}
export const nearU = (oldP: bigint, target: bigint, holdCap: bigint) => distOf(oldP, target) < holdCap;
export function farTrack(halved: boolean, tl: boolean, oldP: bigint, target: bigint, a: bigint, f: bigint, h: bigint): boolean {
  const dist = distOf(oldP, target);
  return halved && tl && a <= f && a < w(f - a) && a < h && h < dist && f < w(dist - h);
}
export function gateRefuses(dt: bigint, minDt: bigint, holdDt: bigint, pu: boolean, ha: boolean, tl: boolean, fits: boolean, owes: boolean, owesW: boolean,
  pCap: bigint, rem: bigint, need: bigint, capHold: bigint, fundK: bigint): boolean {
  return (dt < minDt && pu) || (dt < holdDt && pu && fundK === 0n && owes && capHold > 0n) ||
    (dt < holdDt && !tl && fits && pCap < HOLD_UNITS && capHold > 0n && ((rem > 0n && pCap <= rem && pCap < need) || (fundK === 0n && owesW))) ||
    (ha && dt < holdDt && (min(pCap, rem) < need || tl));
}
export function holdHzn(ms: bigint): bigint {
  let x = ms >> 3n; x = x < 1n ? 1n : x; const h = ms >> 1n, t = h < HOLD_TOL ? h : HOLD_TOL; x = x < t ? t : x; return ms > x ? ms - x : 0n;
}
export function crankStep(oldP: bigint, feed: bigint, rawMaxMove: bigint, cur: bigint, last: bigint, isEmpty: boolean): bigint {
  if (isEmpty) return feed;
  const a = mulDiv(oldP, rawMaxMove, cur === w(last + 1n) && rawMaxMove > 1n ? 2n * BPS : BPS);
  if (feed !== oldP && a === 0n && (oldP + 1n) * rawMaxMove >= BPS) throw new ArithFail("oracleClamp(no room)");  // refusesStuck: lower prices confirm the mark
  if (feed >= oldP) { const raw = feed - oldP; return w(oldP + (raw < a ? raw : a)); }
  const raw = oldP - feed, s = raw < a ? raw : a; return oldP > s ? oldP - s : 1n;
}
/** Core UpdateOracle (a653dcf SimpleOps.lean:179-258) acceptance: null = accepted, else the refusal */
export function coreRefusal(mk: Mkt, cur: bigint, np: bigint, sign: number, fundK: bigint): string | null {
  if (!(cur > mk.lastSlot)) return "oracleSameSlot";
  if (!(np > 0n && np <= MAX_PRICE)) return "invalidParams";
  const oldP = mk.markPrice, diff = distOf(oldP, np);
  const empty = mk.oiL === 0n && mk.oiS === 0n && mk.rL === 0n && mk.rS === 0n;
  if (empty) { if (!(sign === 0 && fundK === 0n)) return "oracleClamp(empty)"; }
  else {
    const a = mulDiv(oldP, mk.maxMove, cur === w(mk.lastSlot + 1n) && mk.maxMove > 1n ? 2n * BPS : BPS);
    if (diff > a) return "oracleClamp(move)";
    if (mk.fundingCfg === 0n) { if (!(sign === 0 && fundK === 0n)) return "oracleClamp(nofunding)"; }
    else {
      const mf = ((mk.fundingCfg >> 32n) & 0xFFFFn) * 100n, rem = a * K_SCALE - diff * K_SCALE, dt = cur - mk.lastSlot, dtCap = dt < DT_MAX ? dt : DT_MAX;
      const mfd = dtCap === 0n || rem === 0n ? 0n : mulDiv(oldP, w(mf * dtCap), FUND_DEN), cap = mfd < rem ? mfd : rem;
      if (!(sign <= 1 && fundK <= cap)) return "oracleClamp(funding)";
    }
  }
  const mo = mk.oiL > mk.oiS ? mk.oiL : mk.oiS;
  if (mo > 0n && mulDivCeil(mo, np, POS_SCALE) > MAX_MKT_NOTIONAL) return "oiLimitExceeded";
  return null;
}

/** handleCrank (FeedRelay.lean:2530-2605) after the account / identity guards, for a Pyth reading `rawP` at slot `cur` */
export function crank(c: Cfg, mk: Mkt, rawP: bigint, cur: bigint, m?: string): Outcome {
  let ew = { ewma: c.ewma, tag: c.tag };
  try {
    const sm = smoothSource(c, rawP, cur, m); ew = { ewma: sm.ewma, tag: sm.tag }; const target = sm.target;
    const oldP = mk.markPrice, last = mk.lastSlot, fc = mk.fundingCfg, rawMaxMove = mk.maxMove;
    const { oiL, oiS, rL, rS } = mk;
    const isEmpty = m === "L2543LOG1" ? (oiL === 0n || (oiS === 0n && rL === 0n && rS === 0n))
      : m === "L2543LOG2" ? ((oiL === 0n && oiS === 0n) || (rL === 0n && rS === 0n))
      : m === "L2543LOG3" ? ((oiL === 0n && oiS === 0n && rL === 0n) || rS === 0n)
      : oiL === 0n && oiS === 0n && rL === 0n && rS === 0n;
    const dt = (m === "L2546IFT1" ? true : m === "L2546CMP1" ? cur >= last : cur > last) ? w(cur - last) : 0n;
    const halved = cur === w(last + 1n) && (m === "L2548CMP2" ? rawMaxMove >= 1n : rawMaxMove > 1n);
    const moveDen = halved ? 2n * BPS : BPS;
    const maxAllowed = mulDiv(oldP, rawMaxMove, moveDen);
    if (halved && !isEmpty && maxAllowed === 0n) return { kind: "hold", target, dt, need: 0n, fundK: 0n, ...ew };   // no room in this slot
    const mf = ((fc >> 32n) & 0xFFFFn) * 100n;
    const dtCap = (m === "L2552IFT1" ? true : m === "L2552CMP1" ? dt <= DT_MAX : dt < DT_MAX) ? dt : DT_MAX;
    const pCap = (m === "L2553IFF1" ? false : dtCap === 0n) ? 0n : mulDiv(oldP, w(mf * dtCap), FUND_DEN);
    const holdDt = holdHzn(mk.maxStal);
    const holdCap = (m === "L2556IFT1" ? true : m === "L2556CMP1" ? holdDt <= DT_MAX : holdDt < DT_MAX) ? holdDt : DT_MAX;
    const capHold = (m === "L2557IFF1" ? false : holdCap === 0n) ? 0n : mulDiv(oldP, w(mf * holdCap), FUND_DEN);
    const CM = CARRY_MAX(m);
    const carryMaxW = (m === "L2558IFT1" ? true : m === "L2558CMP1" ? capHold <= CM : capHold < CM) ? capHold : CM;
    const [rSign, rate] = relayRate(mk.prem, fc, c.mult, dt, m);
    const active = !(isEmpty || fc === 0n);
    const accrues = active && rate !== 0n && dtCap !== 0n;
    const x = w(rate * dtCap);
    const aW = accrues ? mulDiv(oldP, x, FUND_DEN) : 0n;
    const aF = accrues ? w(w(oldP * x) - w(aW * FUND_DEN)) : 0n;
    const carryIn = (m === "L2569IFT1" ? true : active) ? c.carry : 0n;
    const cW = carryIn / FUND_DEN;
    const [oDir, oW, oF] = netCarry(c.carrySign, cW, carryIn % FUND_DEN, rSign, aW, aF, m);
    const holdCapP = mulDivCeil(oldP, HOLD_DIST_BPS, BPS);
    const ppH = m === "L2574LOG1" ? (halved || !isEmpty) : m === "L2574NEG1" ? (halved && isEmpty) : (halved && !isEmpty);
    const [, t2, trackLim] = pricePlan(oldP, target, maxAllowed, unitsCeil(pCap), unitsCeil(oW), holdCapP, ppH, isEmpty, m);
    const maxFull = mulDiv(oldP, rawMaxMove, BPS);
    const dtNext = (m === "L2576IFF1" ? false : m === "L2576IFT1" ? true : m === "L2576CMP1" ? dtCap <= DT_MAX : dtCap < DT_MAX)
      ? (m === "L2576ARI1" ? w(dtCap - 1n) : w(dtCap + 1n)) : dtCap;
    const pNext = mulDiv(oldP, w(mf * dtNext), FUND_DEN);
    const fits = m === "L2578CMP1" ? unitsCeil(pNext) < (maxFull >> 1n) : unitsCeil(pNext) <= (maxFull >> 1n);
    const np = crankStep(oldP, t2, rawMaxMove, cur, last, isEmpty);
    const diff = (m === "L2580IFT1" ? true : m === "L2580CMP1" ? np > oldP : np >= oldP) ? w(np - oldP) : (m === "L2580ARI2" ? w(oldP + np) : w(oldP - np));
    const rem = ((m === "L2581IFT1" ? true : m === "L2581CMP1" ? maxAllowed > diff : maxAllowed >= diff) ? w(maxAllowed - diff) : 0n) * K_SCALE;
    const mfd = (m === "L2582IFF1" ? false : rem === 0n) ? 0n : pCap;
    const fundCap = (m === "L2583CMP1" ? mfd <= rem : mfd < rem) ? mfd : rem;
    const [fundK, fundG, carryStore] = relayFunding(oDir, oW, oF, fundCap, carryMaxW, mk, oldP, np);
    const carryOut = (m === "L2585IFT1" ? true : active) ? carryStore : 0n;
    const fundSign = (m === "L2586IFF1" ? false : fundK === 0n) ? 0 : oDir;
    const need = (m === "L2592IFT1" ? true : m === "L2592CMP1" ? oW >= cW : oW > cW) ? w(oW - cW) : 0n;
    const owes = oW !== 0n || oF !== 0n;
    const nH = m === "L2594LOG2" ? (halved || !isEmpty) : (halved && !isEmpty);
    const near = nearU(oldP, target, holdCapP) || farTrack(nH, trackLim, oldP, target, maxAllowed, maxFull, holdCapP);
    const hold = dt === 0n || (near && gateRefuses(dt, c.minFundDt, holdDt, np === oldP, halved && !isEmpty, trackLim, fits, owes, oW !== 0n, pCap, rem, need, capHold, fundG));
    if (hold) return { kind: "hold", target, dt, need, fundK, ...ew };
    const ref = coreRefusal(mk, cur, np, fundSign, fundK);
    if (ref) return { kind: "fail", why: "Core " + ref };
    if (c.crankCount + 1n > MASK || c.cumFund + fundK > MASK) return { kind: "fail", why: "checkedAdd64" };
    return { kind: "crank", np, fundSign, fundK, cnt: c.crankCount + 1n, ...ew, carry: carryOut, carrySign: (m === "L2603IFT1" ? true : active) ? oDir : 0, cumFund: c.cumFund + fundK };
  } catch (e) {
    if (e instanceof ArithFail) return { kind: "fail", why: e.message };
    throw e;
  }
}
/** stable text of an outcome (what a row compares) */
export const show = (o: Outcome) => JSON.stringify(o, (_, v) => (typeof v === "bigint" ? v.toString() : v));
/** fundingCfg packing (Core Layout: baseIntE6:u16 | deadbandE6:u16<<16 | maxFund8hBps:u16<<32 | decaySlots:u16<<48) */
export const packFunding = (o: { base?: bigint; dead?: bigint; maxFundBps?: bigint; decay?: bigint }) =>
  (o.base ?? 0n) | ((o.dead ?? 0n) << 16n) | ((o.maxFundBps ?? 0n) << 32n) | ((o.decay ?? 0n) << 48n);
