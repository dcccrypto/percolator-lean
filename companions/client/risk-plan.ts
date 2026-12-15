/**
 * Exit planner model for Companions.RiskController v4 (council lean-risk-r4 #1/#2): a line-by-line port of the Lean
 * `simCap … planExit` functions, which are themselves an exact transcription of Core d8dee78's Op 11 raw-basis netting
 * (`tradeNettedCore` K:1141-1192 over `tradeCore` modes 0-3, `sideCapAndRedU64`, `proportionalRawRedU64`, `legCloseCap`,
 * `postAdlRawAddU64`) and Op 13 `ClearDeadLeg` on a dust leg.
 *
 * Uses: predict what the RC sends for a reducing order (`planExit`), find a split hint off-chain when the RC's own
 * candidates fail (`findSplitHint`: data @24 of Trade), name the Core rule behind a refused exit (`explainExit`), and the
 * v6 full-exit route (`fullExitRoute`; client/risk-exit.ts turns it into instructions).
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
/** One step of an exit route (each its own instruction; lean-svm allows one Core fill per RC instruction):
 *  - `trade`: an RC Trade of the holder (`closeAll` = reduce-only close-all, qty u64::MAX);
 *  - `clearLp` / `clearOwn`: the permissionless Core Op 13 ClearDeadLeg on the LP's / the holder's own leg (WINDDOWN, or ACTIVE
 *    with that side's OI at 0, K:495-502);
 *  - `windDown`: Core Op 14 StartWindDown (permissionless once the oracle is older than maxStaleness, SO:272), then `clearOwn`;
 *  - v6 reserve ops (spec §2.7): `cure` = RC Op 10 (a reserve hands ONE atom into the LP's Core-dust leg; permissionless),
 *    `sink` = RC Op 11 kind 0 (the holder hands `qty` ≤ SINK_MAX atoms into a reserve on her side), `give` = RC Op 11 kind 1
 *    (a same-side reserve hands ONE atom into the holder's own Core-dust leg). Every step leaves OI unchanged or smaller. */
export type RouteStep = { op: "trade"; buys: boolean; qty: bigint; closeAll: boolean } | { op: "clearLp" } | { op: "clearOwn" } | { op: "windDown" }
  | { op: "cure" } | { op: "sink"; qty: bigint } | { op: "give" };
export const SINK_MAX = 4n;
const MAXQ = (1n << 64n) - 1n;
function stepsOf(p: Plan, q: bigint, full: boolean, tBuys: boolean): RouteStep[] {
  const last = (n: bigint): RouteStep => (full ? { op: "trade", buys: tBuys, qty: MAXQ, closeAll: true } : { op: "trade", buys: tBuys, qty: n, closeAll: false });
  if (p.kind === 1) return [{ op: "trade", buys: tBuys, qty: p.q1, closeAll: false }, last(p.q2)];
  if (p.kind === 3) return [{ op: "clearLp" }, last(q)];
  return [{ op: "trade", buys: tBuys, qty: q, closeAll: false }];
}
/** v6 FULL exit of the holder's leg (spec §2.7, REASSESSMENT.md exit model; checked against a Core-exact 4-party model on
 *  3.03M random outsider-reachable states, 0 failures, and proved as `exit_route_ok` in RiskController.lean). With q = the
 *  holder's close cap, ℓ / c = the LP's raw / close cap on the OTHER side:
 *    stale oracle (age > maxStaleness, ACTIVE) → [windDown, clearOwn];  WINDDOWN, or the holder's side OI 0 → [clearOwn];
 *    q = 0 (own Core dust) → [give, sink all];  q ≤ SINK_MAX → [sink all];  ℓ = 0 → [close];  c = 0 → [cure, close];
 *    c = q + 1 → [sink 1, close];  c + 1 = q → [sink 3, close];  else [close].
 *  No step is a Core mode 0 open (so 114 maxOi and the RC open gates never apply), and no step needs a counterparty signature. */
export function fullExitRoute(s0: SimState, o: { tBuys: boolean; active: boolean; wd: boolean; stale?: boolean; ownOi?: bigint }): RouteStep[] {
  const x = s0.t.side; if (x === 0 || s0.t.raw === 0n) return [];
  if (o.active && o.stale) return [{ op: "windDown" }, { op: "clearOwn" }];
  if (o.wd || oiOf(s0, x) === 0n) return [{ op: "clearOwn" }];
  const close: RouteStep = { op: "trade", buys: o.tBuys, qty: MAXQ, closeAll: true };
  const q = simCap(s0, "t", x);
  if (q === 0n) return [{ op: "give" }, { op: "sink", qty: MAXQ }];
  if (q <= SINK_MAX) return [{ op: "sink", qty: MAXQ }];
  const ox: Side = x === 1 ? 2 : 1;
  if (s0.lp.side !== ox || s0.lp.raw === 0n) return [close];
  const c = simCap(s0, "lp", ox);
  if (c === 0n) return [{ op: "cure" }, close];
  if (c === q + 1n) return [{ op: "sink", qty: 1n }, close];
  if (c + 1n === q) return [{ op: "sink", qty: 3n }, close];
  return [close];
}
/** Route for `qty` of the taker's leg. `qty` ≥ the close cap → `fullExitRoute`. A PARTIAL close is the v4 plan (single,
 *  split, ClearDeadLeg sweep); where Core refuses every partial plan (kind 4) the holder closes fully instead (spec R22:
 *  a full exit always exists; a partial size is not guaranteed). */
export function exitRoute(s0: SimState, qty: bigint, tBuys: boolean, active: boolean, wd: boolean, hint = 0n, o: { stale?: boolean } = {}): { plan: Plan; steps: RouteStep[]; full: boolean } {
  const capT = s0.t.side ? simCap(s0, "t", s0.t.side) : 0n;
  const full = qty >= capT;
  if (full) return { plan: { kind: 0, q1: 0n, q2: capT, end: null, burn: null }, steps: fullExitRoute(s0, { tBuys, active, wd, stale: o.stale }), full: true };
  let p = planExit(s0, qty, hint, tBuys, false, active, wd);
  if (p.kind === 4) { const h = findSplitHint(s0, qty, tBuys, false, active, wd); if (h) p = planExit(s0, qty, h, tBuys, false, active, wd); }
  if (p.kind === 0 || p.kind === 1 || p.kind === 3) return { plan: p, steps: stepsOf(p, qty, false, tBuys), full: false };
  // the LP's leg opposite the taker is Core dust (121): CURE it first (op 10, permissionless), then plan on the cured state
  const ox: Side = s0.t.side === 1 ? 2 : 1;
  if (active && s0.lp.side === ox && s0.lp.raw > 0n && simCap(s0, "lp", ox) === 0n) {
    const w = simCure(s0); if (w) { let p2 = planExit(w, qty, hint, tBuys, false, active, wd);
      if (p2.kind === 4) { const h = findSplitHint(w, qty, tBuys, false, active, wd); if (h) p2 = planExit(w, qty, h, tBuys, false, active, wd); }
      if (p2.kind === 0 || p2.kind === 1 || p2.kind === 3) return { plan: p2, steps: [{ op: "cure" }, ...stepsOf(p2, qty, false, tBuys)], full: false }; }
  }
  return { plan: p, steps: [], full: false };
}
/** The LP's leg after a CURE (op 10): a reserve on the LP's side hands it ONE atom, Core mode 2/3 (side totals unchanged; the
 *  LP receives the reserve's raw burn ⌈R/O⌉, K:514). Null when the LP has no leg. */
export function simCure(s0: SimState): SimState | null {
  if (s0.lp.side === 0 || s0.lp.raw === 0n) return null; const s = clone(s0); const x = s.lp.side;
  const oi = oiOf(s, x), raw = rawOf(s, x); if (oi === 0n) return null;
  s.lp.raw += oi === raw ? 1n : cdiv(raw, oi); return s;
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
/** Name the Core rule that refuses the plain order (spec §2.6 R22), from the model, and the v6 way out. */
export function explainExit(s0: SimState, qty: bigint, tBuys: boolean, active: boolean): string {
  const w = clone(s0); const e = m4(w, tBuys ? "t" : "lp", tBuys ? "lp" : "t", qty, active);
  if (e === null) return "Core accepts the single order";
  const lpCap = s0.lp.side ? simCap(s0, "lp", s0.lp.side) : 0n;
  if (e === 121 && s0.lp.side !== 0 && s0.lp.raw > 0n && lpCap === 0n) return "121: the LP's leg is Core dust (close cap 0) on the side the hand-off must enter (K:1082-1087; R22 iv). Way out: RC Cure (op 10, permissionless: a reserve hands 1 atom into the LP's leg), then the close (fullExitRoute)";
  if (e === 103) return "103: a mode-1/2/3 step would leave the taker's or the LP's remaining leg with floor close cap 0 (K:921-926, K:1092; R22 iii). Way out: fullExitRoute (sink ≤ 4 atoms into a reserve, then the close)";
  return `Core ${e}`;
}
/** Build the simulated state from parsed Core accounts. */
export function simFrom(m: { oiLong: bigint; oiShort: bigint; rawBasisLong: bigint; rawBasisShort: bigint },
  tLeg: { sideName: string; rawBasis: bigint } | undefined, lpLeg: { sideName: string; rawBasis: bigint } | undefined): SimState {
  const leg = (l: { sideName: string; rawBasis: bigint } | undefined) => (!l || l.rawBasis === 0n || l.sideName === "flat" ? { side: 0 as Side, raw: 0n } : { side: (l.sideName === "long" ? 1 : 2) as Side, raw: l.rawBasis });
  return { oiL: m.oiLong, oiS: m.oiShort, rawL: m.rawBasisLong, rawS: m.rawBasisShort, t: leg(tLeg), lp: leg(lpLeg) };
}
