/**
 * Exit planner model for Companions.RiskController v4 (council lean-risk-r4 #1/#2): a line-by-line port of the Lean
 * `simCap … planExit` functions, which are themselves an exact transcription of Core d8dee78's Op 11 raw-basis netting
 * (`tradeNettedCore` K:1141-1192 over `tradeCore` modes 0-3, `sideCapAndRedU64`, `proportionalRawRedU64`, `legCloseCap`,
 * `postAdlRawAddU64`) and Op 13 `ClearDeadLeg` on a dust leg.
 *
 * Uses: predict what the RC sends for a reducing order (`planExit`), find a split hint off-chain when the RC's own
 * candidates fail (`findSplitHint`: data @24 of Trade), and name the Core rule behind a refused exit (`explainExit`).
 * The on-chain program decides; this model is for clients and the e2e.
 */
export type Side = 0 | 1 | 2; // Core: 0 flat, 1 long, 2 short
export interface SimState { oiL: bigint; oiS: bigint; rawL: bigint; rawS: bigint; t: { side: Side; raw: bigint }; lp: { side: Side; raw: bigint } }
type Party = "t" | "lp";
const clone = (s: SimState): SimState => ({ ...s, t: { ...s.t }, lp: { ...s.lp } });
const oiOf = (s: SimState, side: Side) => (side === 1 ? s.oiL : s.oiS);
const rawOf = (s: SimState, side: Side) => (side === 1 ? s.rawL : s.rawS);
const setSide = (s: SimState, side: Side, oi: bigint, raw: bigint) => { if (side === 1) { s.oiL = oi; s.rawL = raw; } else { s.oiS = oi; s.rawS = raw; } };
const cdiv = (a: bigint, b: bigint) => (a + b - 1n) / b;
const min = (a: bigint, b: bigint) => (a < b ? a : b);

/** Core `legCloseCap` (K:246). */
export const legCloseCap = (rawB: bigint, oi: bigint, raw: bigint) => (raw === 0n ? 0n : oi >= raw ? rawB : (rawB * oi) / raw);
/** Core `legCloseCapU64` (K:1128) of a party on `side`. */
export function simCap(s: SimState, p: Party, side: Side): bigint {
  const l = s[p]; if (side === 0 || l.side !== side || l.raw === 0n) return 0n;
  const oi = oiOf(s, side), raw = rawOf(s, side); if (oi === 0n || raw === 0n) return 0n;
  if (oi === raw) return min(l.raw, oi);
  return min((l.raw * oi) / raw, oi);
}
/** Core `proportionalRawRedU64` (K:514). */
const propRed = (qty: bigint, rLeg: bigint, rM: bigint, oi: bigint) => { if (oi === 0n || rM === 0n) return rLeg; if (oi === rM) return min(qty, rLeg);
  const c = cdiv(qty * rM, oi); return min(c === 0n ? 1n : c, rLeg); };
/** Core `sideCapAndRedU64` (K:888): raw burn, 0 where Core refuses. */
export function simCapRed(oi: bigint, rM: bigint, rLeg: bigint, qty: bigint): bigint {
  if (!(qty <= oi && rLeg > 0n && rM > 0n)) return 0n;
  const cap = oi === rM ? min(rLeg, oi) : min((rLeg * oi) / rM, oi);
  if (qty > cap) return 0n;
  const red = qty === cap ? rLeg : propRed(qty, rLeg, rM, oi);
  return red > 0n && rLeg >= red && rM >= red ? red : 0n;
}
const debit = (s: SimState, p: Party, r: bigint) => { s[p].raw -= r; if (s[p].raw === 0n) s[p].side = 0; };
const credit = (s: SimState, p: Party, side: Side, r: bigint) => { s[p].side = side; s[p].raw += r; };
/** Core mode 1 (K:1012-1050, `bilateralReduceCore` K:900-934). Error code on refusal, null on success. */
function m1(s: SimState, pL: Party, pS: Party, qty: bigint): number | null {
  if (qty === 0n) return 103;
  if (s[pL].side !== 1 || s[pS].side !== 2) return 121;
  const redL = simCapRed(s.oiL, s.rawL, s[pL].raw, qty), redS = simCapRed(s.oiS, s.rawS, s[pS].raw, qty);
  if (redL === 0n || redS === 0n) return 103;
  const oiL = s.oiL - qty, oiS = s.oiS - qty, rML = s.rawL - redL, rMS = s.rawS - redS;
  if (!(oiL <= rML && oiS <= rMS)) return 103;
  if (s[pL].raw - redL > 0n && legCloseCap(s[pL].raw - redL, oiL, rML) === 0n) return 103;
  if (s[pS].raw - redS > 0n && legCloseCap(s[pS].raw - redS, oiS, rMS) === 0n) return 103;
  s.oiL = oiL; s.oiS = oiS; s.rawL = rML; s.rawS = rMS; debit(s, pL, redL); debit(s, pS, redS); return null;
}
/** Core mode 2/3 (K:1063-1121): `pSell` hands `qty` of its `side` leg to `pBuy`. */
function m23(s: SimState, pSell: Party, pBuy: Party, side: Side, qty: bigint): number | null {
  if (qty === 0n) return 103;
  const oi = oiOf(s, side), rM = rawOf(s, side);
  if (!(oi > 0n && qty <= oi)) return 103;
  if (s[pSell].side !== side) return 121;
  if (!(s[pBuy].side === 0 || s[pBuy].side === side)) return 121;
  const x = simCapRed(oi, rM, s[pSell].raw, qty); if (x === 0n) return 103;
  if (s[pSell].raw - x > 0n && legCloseCap(s[pSell].raw - x, oi, rM) === 0n) return 103;
  debit(s, pSell, x); credit(s, pBuy, side, x); return null;
}
const rawAdd = (qty: bigint, oi: bigint, raw: bigint) => { if (raw === 0n) return qty; if (oi === 0n || oi > raw) return 0n; if (oi === raw) return qty; const r = (qty * raw) / oi; return r < qty ? qty : r; };
/** Core mode 0 raw flow (K:952-1010), ACTIVE only (oracle / IM / fee / maxOi are not modelled). */
function m0(s: SimState, pL: Party, pS: Party, qty: bigint, active: boolean): number | null {
  if (qty === 0n) return 103; if (!active) return 102;
  if (!((s[pL].side === 0 || s[pL].side === 1) && (s[pS].side === 0 || s[pS].side === 2))) return 121;
  const aL = rawAdd(qty, s.oiL, s.rawL), aS = rawAdd(qty, s.oiS, s.rawS); if (aL === 0n || aS === 0n) return 103;
  const oiL = s.oiL + qty, oiS = s.oiS + qty, rML = s.rawL + aL, rMS = s.rawS + aS;
  if (!(oiL <= rML && oiS <= rMS)) return 103;
  if (legCloseCap(s[pL].raw + aL, oiL, rML) === 0n || legCloseCap(s[pS].raw + aS, oiS, rMS) === 0n) return 103;
  s.oiL = oiL; s.oiS = oiS; s.rawL = rML; s.rawS = rMS; credit(s, pL, 1, aL); credit(s, pS, 2, aS); return null;
}
/** Core `tradeNettedCore` (K:1141-1192): `pB` buys `qty` from `pSl`. Mutates `s`; error code or null. */
export function m4(s: SimState, pB: Party, pSl: Party, qty: bigint, active = true): number | null {
  if (qty === 0n) return 103;
  const cBoth = min(qty, min(simCap(s, pB, 2), simCap(s, pSl, 1)));
  if (cBoth > 0n) { const e = m1(s, pSl, pB, cBoth); if (e !== null) return e; }
  const rem1 = qty - cBoth; if (rem1 === 0n) return null;
  const remS = simCap(s, pSl, 1), remB = simCap(s, pB, 2);
  let cHo = 0n;
  if (remS > 0n) { cHo = min(rem1, remS); const e = m23(s, pSl, pB, 1, cHo); if (e !== null) return e; }
  else if (remB > 0n) { cHo = min(rem1, remB); const e = m23(s, pB, pSl, 2, cHo); if (e !== null) return e; }
  const rem2 = rem1 - cHo; if (rem2 === 0n) return null;
  return m0(s, pB, pSl, rem2, active);
}
/** Core Op 13 on the LP's dust leg (WINDDOWN, or the side's oi is 0). */
function clearLp(s: SimState, winddown: boolean): boolean {
  const side = s.lp.side, r = s.lp.raw; if (side === 0 || r === 0n) return false;
  if (simCap(s, "lp", side) !== 0n) return false;
  const oi = oiOf(s, side), raw = rawOf(s, side); if ((!winddown && oi !== 0n) || raw < r) return false;
  const oiRed = !winddown || oi === 0n ? 0n : r === raw ? oi : (r * oi) / raw; if (oiRed > oi) return false;
  setSide(s, side, oi - oiRed, raw - r); s.lp = { side: 0, raw: 0n }; return true;
}
/** RC `simReduceQty`: cap a reducing order so Core's ADL'd-side netting never opens a 1-atom flip. */
export function reduceQty(s: SimState, tLong: boolean, capT: bigint, qty: bigint): bigint {
  if (qty > capT) return qty;
  const cLP = simCap(s, "lp", tLong ? 2 : 1); if (cLP === 0n || cLP >= qty) return qty;
  const oiT = tLong ? s.oiL : s.oiS, rawT = tLong ? s.rawL : s.rawS;
  const red1 = simCapRed(oiT, rawT, s.t.raw, cLP); if (red1 === 0n) return qty;
  const cap2 = legCloseCap(s.t.raw - red1, oiT - cLP, rawT - red1);
  return cLP + min(qty - cLP, cap2);
}
/** kind: 0 single, 1 split, 2 grow sweep, 3 ClearDeadLeg sweep, 4 none passes (q2 = the v3 single order). */
export type Plan = { kind: 0 | 1 | 2 | 3 | 4; q1: bigint; q2: bigint; end: SimState | null; burn: bigint | null };
/** RC `simPlan`: q2 > 0 when Core accepts every step and the taker's leg only shrinks (flat iff full). */
export function simPlan(s0: SimState, kind: 0 | 1 | 2 | 3, q1: bigint, qty: bigint, tBuys: boolean, full: boolean, active: boolean, wd: boolean): { q2: bigint; end: SimState | null } {
  const w = clone(s0); const tSide = w.t.side, tR0 = w.t.raw; if (tSide === 0 || tR0 === 0n) return { q2: 0n, end: null };
  const pB: Party = tBuys ? "t" : "lp", pSl: Party = tBuys ? "lp" : "t";
  if (kind === 1) { if (q1 === 0n || q1 >= qty || m4(w, pB, pSl, q1, active) !== null) return { q2: 0n, end: null }; }
  else if (kind === 2) { if (q1 === 0n || m4(w, pSl, pB, q1, active) !== null) return { q2: 0n, end: null }; }
  else if (kind === 3) { if (!clearLp(w, wd)) return { q2: 0n, end: null }; }
  if (w.t.side !== tSide) return { q2: 0n, end: null };
  const capT = simCap(w, "t", tSide);
  const want = full ? capT : kind === 1 ? qty - q1 : kind === 2 ? qty + q1 : qty; if (want === 0n) return { q2: 0n, end: null };
  const q2 = reduceQty(w, tSide === 1, capT, want);
  if (m4(w, pB, pSl, q2, active) !== null) return { q2: 0n, end: null };
  const ok = full ? w.t.raw === 0n : w.t.side === tSide && w.t.raw !== 0n && w.t.raw < tR0;
  return ok ? { q2, end: w } : { q2: 0n, end: null };
}
const cand = (i: bigint, qty: bigint, hint: bigint) => (i === 0n ? hint : i <= 12n ? (qty > i ? qty - i : 0n) : i - 12n);
/** RC `planExit` (same candidate order). `full` = the order is the taker's whole close cap. */
export function planExit(s0: SimState, qty: bigint, hint: bigint, tBuys: boolean, full: boolean, active: boolean, wd: boolean): Plan {
  const done = (kind: 0 | 1 | 2 | 3, q1: bigint, r: { q2: bigint; end: SimState | null }): Plan =>
    ({ kind, q1, q2: r.q2, end: r.end, burn: r.end ? s0.t.raw - r.end.t.raw : null });
  let r = simPlan(s0, 0, 0n, qty, tBuys, full, active, wd); if (r.q2) return done(0, 0n, r);
  for (let i = 0n; i < 17n; i++) { const q1 = cand(i, qty, hint); if (q1 === 0n || q1 >= qty) continue;
    r = simPlan(s0, 1, q1, qty, tBuys, full, active, wd); if (r.q2) return done(1, q1, r); }
  r = simPlan(s0, 3, 0n, qty, tBuys, full, active, wd); if (r.q2) return done(3, 0n, r);
  for (const x of [1n, 2n, 3n]) { r = simPlan(s0, 2, x, qty, tBuys, full, active, wd); if (r.q2) return done(2, x, r); }
  return { kind: 4, q1: 0n, q2: reduceQty(s0, s0.t.side === 1, simCap(s0, "t", s0.t.side), qty), end: null, burn: null };
}
/** The order the RC itself sends in ONE Trade instruction (RC v4 handleTrade): kind 0's order; for a reduce-only order
 *  of a kind-1 state the split's first order; else the v3 single order. `qty` is already clamped to the close cap for
 *  reduce-only. Returns the plan event the RC logs (158: kind, q1, order). */
export function rcOrder(s0: SimState, qty: bigint, hint: bigint, tBuys: boolean, ro: boolean, active: boolean, wd: boolean) {
  const capT = s0.t.side ? simCap(s0, "t", s0.t.side) : 0n;
  const p = planExit(s0, qty, hint, tBuys, qty === capT, active, wd);
  const order = p.kind === 0 || p.kind === 4 ? p.q2 : ro && p.kind === 1 ? p.q1 : reduceQty(s0, s0.t.side === 1, capT, qty);
  return { kind: p.kind, q1: p.q1, order, plan: p };
}
/** One step of an exit route: an RC Trade instruction of the holder (`closeAll` = reduce-only close-all), the permissionless
 *  Core Op 13 ClearDeadLeg on the LP portfolio, or a v5 LIFT (RC Trade flags 2, ≤ LIFT_MAX atoms at mark, no RC open gate):
 *  `by: "helper"` = sent from a fresh helper portfolio of the holder (grows the LP's leg opposite the holder; the holder's
 *  own margin, other markets and the RC's dynamic IMR are not involved), `by: "self"` = the holder grows her own Core-dust leg. */
export type RouteStep = { op: "trade"; buys: boolean; qty: bigint; closeAll: boolean } | { op: "clearLp" }
  | { op: "lift"; by: "helper" | "self"; buys: boolean; qty: bigint; helper?: number };
/** v5 LIFT model (council lean-risk-r5): a fresh FLAT helper trades `x` against the LP's side, so Core nets nothing and
 *  opens `x` (mode 0, K:952-1010): the LP's leg grows by `x` (raw `postAdlRawAdd`), the helper opens `x` on the other side.
 *  Null where Core refuses the raw flow (103 / 115 / 121). Oracle, IM, fee and maxOi are not modelled (spec R22). */
export function simLift(s0: SimState, x: bigint, active = true): SimState | null {
  if (!active || x === 0n || s0.lp.side === 0 || s0.lp.raw === 0n) return null;
  const s = clone(s0); const ls = s.lp.side as 1 | 2; const os: Side = ls === 1 ? 2 : 1;
  const oiLp = oiOf(s, ls), rLp = rawOf(s, ls), oiO = oiOf(s, os), rO = rawOf(s, os);
  const aLp = rawAdd(x, oiLp, rLp), aO = rawAdd(x, oiO, rO); if (aLp === 0n || aO === 0n) return null;
  const oiLp2 = oiLp + x, rLp2 = rLp + aLp, oiO2 = oiO + x, rO2 = rO + aO;
  if (!(oiLp2 <= rLp2 && oiO2 <= rO2)) return null;
  if (legCloseCap(s.lp.raw + aLp, oiLp2, rLp2) === 0n || legCloseCap(aO, oiO2, rO2) === 0n) return null;
  setSide(s, ls, oiLp2, rLp2); setSide(s, os, oiO2, rO2); s.lp.raw += aLp; return s;
}
const MAXQ = (1n << 64n) - 1n;
function stepsOf(p: Plan, q: bigint, full: boolean, tBuys: boolean): RouteStep[] {
  const last = (n: bigint): RouteStep => (full ? { op: "trade", buys: tBuys, qty: MAXQ, closeAll: true } : { op: "trade", buys: tBuys, qty: n, closeAll: false });
  if (p.kind === 1) return [{ op: "trade", buys: tBuys, qty: p.q1, closeAll: false }, last(p.q2)];
  if (p.kind === 3) return [{ op: "clearLp" }, last(q)];
  return [{ op: "trade", buys: tBuys, qty: q, closeAll: false }];
}
/** The multi-instruction route (ONE transaction) that closes `qty` of the taker's leg where Core refuses the single order
 *  (spec §2.6 R22): lean-svm allows one Core fill per RC instruction, so each step is its own instruction. Every step is a
 *  covered exit of the holder, the permissionless Core Op 13, or a v5 LIFT; no step passes an RC open gate.
 *  - kind 0 single, 1 split, 3 ClearDeadLeg sweep (WINDDOWN): as v4;
 *  - kind 2 LIFT route (v5, replaces v4's own-leg grow sweep): `[LIFT x ≤ 3 from a helper, <the plan on the lifted state>]`
 *    when the LP's leg opposite the taker blocks every plan (Core dust → W-exempt lift; else the lift is W-gated), or
 *    `[self LIFT x, close-all]` when the taker's own leg is Core dust (close cap 0);
 *  - kind 4 none (the v3 single order; Core decides). `lift.dust` = the lift is W-exempt (the grown leg is Core dust). */
export function exitRoute(s0: SimState, qty: bigint, tBuys: boolean, active: boolean, wd: boolean, hint = 0n, depth = 0): { plan: Plan; steps: RouteStep[]; lift?: { x: bigint; by: "helper" | "self"; dust: boolean; helpers: number } } {
  const capT = s0.t.side ? simCap(s0, "t", s0.t.side) : 0n;
  const none = (q: bigint): { plan: Plan; steps: RouteStep[] } => ({ plan: { kind: 4, q1: 0n, q2: q, end: null, burn: null }, steps: q ? [{ op: "trade", buys: tBuys, qty: q, closeAll: false }] : [] });
  if (s0.t.side !== 0 && s0.t.raw > 0n && capT === 0n) {
    // own Core dust (raw > 0, close cap 0): nothing can close it on ACTIVE until the holder lifts it (self LIFT, W-exempt)
    for (const x of [1n, 2n, 3n]) { const w = clone(s0); if (m4(w, tBuys ? "lp" : "t", tBuys ? "t" : "lp", x, active) !== null || w.t.side !== s0.t.side) continue;
      const c2 = simCap(w, "t", w.t.side); if (c2 === 0n || c2 > 3n) continue;
      const sub = exitRoute(w, c2, tBuys, active, wd); if (sub.plan.kind === 4 || sub.lift?.by === "self") continue;
      return { plan: { ...sub.plan, kind: 2, q1: x }, steps: [{ op: "lift", by: "self", buys: !tBuys, qty: x }, ...sub.steps], lift: { x, by: "self", dust: true, helpers: sub.lift?.helpers ?? 0 } }; }
    return none(0n);
  }
  const q = qty > capT ? capT : qty; const full = q === capT;
  let p = planExit(s0, q, hint, tBuys, full, active, wd);
  if (p.kind === 4) { const h = findSplitHint(s0, q, tBuys, full, active, wd); if (h) p = planExit(s0, q, h, tBuys, full, active, wd); }
  if (p.kind === 0 || p.kind === 1 || p.kind === 3) return { plan: p, steps: stepsOf(p, q, full, tBuys) };
  // kind 2 / 4: grow the LP's leg opposite the taker by a helper LIFT of x ≤ 3 atoms, then re-plan on the lifted state
  if (s0.lp.side !== 0 && s0.lp.side !== s0.t.side) {
    const dust = simCap(s0, "lp", s0.lp.side) === 0n;
    for (const x of [1n, 2n, 3n]) { const w = simLift(s0, x, active); if (!w) continue;
      const c2 = simCap(w, "t", s0.t.side); const want = full ? c2 : q; if (want === 0n || want > c2) continue;
      let p2 = planExit(w, want, 0n, tBuys, full, active, wd);
      if (p2.kind === 4) { const h = findSplitHint(w, want, tBuys, full, active, wd); if (h) p2 = planExit(w, want, h, tBuys, full, active, wd); }
      if (p2.kind === 0 || p2.kind === 1 || p2.kind === 3)
        return { plan: { ...p2, kind: 2, q1: x }, steps: [{ op: "lift", by: "helper", buys: !tBuys, qty: x, helper: depth }, ...stepsOf(p2, want, full, tBuys)], lift: { x, by: "helper", dust, helpers: depth + 1 } }; }
    // rare (model: 26 of 1.85M random ADL'd LP-dust full closes): a second, W-gated lift from a second helper
    if (depth === 0) for (const x of [1n, 2n, 3n]) { const w = simLift(s0, x, active); if (!w) continue;
      const c2 = simCap(w, "t", s0.t.side); const want = full ? c2 : q; if (want === 0n || want > c2) continue;
      const sub = exitRoute(w, full ? MAXQ : want, tBuys, active, wd, 0n, 1);
      if (sub.plan.kind !== 4 && sub.lift?.by === "helper")
        return { plan: { ...sub.plan, kind: 2, q1: x }, steps: [{ op: "lift", by: "helper", buys: !tBuys, qty: x, helper: 0 }, ...sub.steps], lift: { x, by: "helper", dust, helpers: 2 } }; }
  }
  return none(p.q2);
}
/** Off-chain split search for the residual cases (the RC tries the hint first): near-full and small first closes, then
 *  continued-fraction denominators of the LP side's raw/oi (where Core's ceil burn absorbs the most rounding). */
export function findSplitHint(s0: SimState, qty: bigint, tBuys: boolean, full: boolean, active: boolean, wd: boolean, budget = 20000): bigint {
  const tryQ = (q: bigint) => q > 0n && q < qty && simPlan(s0, 1, q, qty, tBuys, full, active, wd).q2 !== 0n;
  const lim = BigInt(budget);
  for (let j = 1n; j <= lim && j < qty; j++) { if (tryQ(qty - j)) return qty - j; if (tryQ(j)) return j; }
  const side = s0.lp.side === 0 ? (s0.t.side === 1 ? 2 : 1) : s0.lp.side; let a = rawOf(s0, side as Side), b = oiOf(s0, side as Side);
  let q0 = 0n, q1 = 1n;
  while (b > 0n) { const t = a / b; for (const k of [1n, t / 2n, t]) { const q = q0 + k * q1; for (const d of [-1n, 0n, 1n]) if (tryQ(q + d)) return q + d; }
    [q0, q1] = [q1, q0 + t * q1]; [a, b] = [b, a - t * b]; if (q1 >= qty) break; }
  return 0n;
}
/** Name the Core rule that refuses the plain order (spec §2.6 R22), from the model. */
export function explainExit(s0: SimState, qty: bigint, tBuys: boolean, active: boolean): string {
  const w = clone(s0); const e = m4(w, tBuys ? "t" : "lp", tBuys ? "lp" : "t", qty, active);
  if (e === null) return "Core accepts the single order";
  const lpCap = s0.lp.side ? simCap(s0, "lp", s0.lp.side) : 0n;
  if (e === 121 && s0.lp.side !== 0 && s0.lp.raw > 0n && lpCap === 0n) return "121: the LP's leg is Core dust (close cap 0) on the side the hand-off must enter (K:1082-1087; R22 iv). Way out: a LIFT of 1-3 atoms from a fresh helper portfolio (RC Trade flags 2, no RC gate), then the close (exitRoute kind 2)";
  if (e === 103) return "103: a mode-1/2/3 step would leave the taker's or the LP's remaining leg with floor close cap 0 (K:921-926, K:1092; R22 iii). Way out: exitRoute (split, or a helper LIFT then the close)";
  return `Core ${e}`;
}
/** Build the simulated state from parsed Core accounts. */
export function simFrom(m: { oiLong: bigint; oiShort: bigint; rawBasisLong: bigint; rawBasisShort: bigint },
  tLeg: { sideName: string; rawBasis: bigint } | undefined, lpLeg: { sideName: string; rawBasis: bigint } | undefined): SimState {
  const leg = (l: { sideName: string; rawBasis: bigint } | undefined) => (!l || l.rawBasis === 0n || l.sideName === "flat" ? { side: 0 as Side, raw: 0n } : { side: (l.sideName === "long" ? 1 : 2) as Side, raw: l.rawBasis });
  return { oiL: m.oiLong, oiS: m.oiShort, rawL: m.rawBasisLong, rawS: m.rawBasisShort, t: leg(tLeg), lp: leg(lpLeg) };
}
