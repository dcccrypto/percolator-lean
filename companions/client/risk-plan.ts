/**
 * Route model for Companions.RiskController v7 (decision PROD-010, two books). A line-by-line port of the Lean
 * `simCap`, `simCapRed`, `simM1` (Core d8dee78 `legCloseCap` K:246, `sideCapAndRedU64` K:888, mode 1 `bilateralReduceCore`
 * K:900-934) and of handleTrade's route rule: a reducing order goes to the opposite book as ONE Core mode 1 only when the
 * exact simulation lands it whole and leaves the taker 0 or >= RAW_MIN raw; otherwise it goes to the book on the taker's own
 * side (Core mode 4 = a pure mode-2/3 hand-off for a reduction, a mode-0 open for an opening order).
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
export function m1(s: SimState, pL: Party, pS: Party, qty: bigint): number | null {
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

/** v7 min leg (RC 1034): a taker raw leg ends 0 or >= RAW_MIN. */
export const RAW_MIN = 1000n;
export const legMinOk = (raw: bigint) => raw === 0n || raw >= RAW_MIN;
/** handleTrade's route: `s.t` = taker leg, `s.lp` = the OPPOSITE book's leg (LP_L when the taker buys, LP_S when it sells). */
export function rcRoute(s: SimState, qty: bigint, tBuys: boolean, ro = false) {
  const tLong = s.t.side === 1; const reducing = s.t.side !== 0 && tLong !== tBuys;
  const capT = reducing ? simCap(s, "t", s.t.side) : 0n;
  const q = ro && qty > capT ? capT : qty;
  const capOpp = reducing ? simCap(s, "lp", tLong ? 2 : 1) : 0n;
  let opp = false;
  if (reducing && q <= capT && q <= capOpp) { const w = clone(s); const e = tLong ? m1(w, "t", "lp", q) : m1(w, "lp", "t", q); opp = e === null; } // v7b: no min-leg test on the route (the RC's post-fill 1034 decides on either route)
  const bookLong = opp ? tBuys : !tBuys;
  const burn = reducing && q <= capT ? simCapRed(tLong ? s.oiL : s.oiS, tLong ? s.rawL : s.rawS, s.t.raw, q) : 0n;
  return { opp, bookLong, qty: q, capT, capOpp, burn };
}
/** Build the simulated state from parsed Core accounts. */
export function simFrom(m: { oiLong: bigint; oiShort: bigint; rawBasisLong: bigint; rawBasisShort: bigint },
  tLeg: { sideName: string; rawBasis: bigint } | undefined, lpLeg: { sideName: string; rawBasis: bigint } | undefined): SimState {
  const leg = (l: { sideName: string; rawBasis: bigint } | undefined) => (!l || l.rawBasis === 0n || l.sideName === "flat" ? { side: 0 as Side, raw: 0n } : { side: (l.sideName === "long" ? 1 : 2) as Side, raw: l.rawBasis });
  return { oiL: m.oiLong, oiS: m.oiShort, rawL: m.rawBasisLong, rawS: m.rawBasisShort, t: leg(tLeg), lp: leg(lpLeg) };
}
