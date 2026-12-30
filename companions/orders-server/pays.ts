/**
 * Can a seat pay an opening? By the program's own sums (RiskController op 14: the price with spread and crowd fee, Core's fill, the leverage in force), on what is kept here of the accounts. The servers ask it of the
 * seat as it was when they took the order: so the answer hangs on that and on the price, and on nothing that the trader does later. e2e/rw/orders-pays.ts holds it against the real programs.
 */
import type { PublicKey } from "@solana/web3.js";
import * as ord from "../client/orders.js";
import * as rc from "../client/risk.js";
import { simulateRefresh, simulateTrade, type Market, type Portfolio } from "../core2/index.js";
import { check, No, opens } from "./rules.js";

/** the pool as it is: its settings (the account `pool.cfg`), Core's market and the pool's own portfolio */
export type PoolNow = { cfg: Buffer; at: PublicKey; market: Market; lp: Portfolio; slot: bigint; /** the limit on a side, 1e-6 USD */ cap: bigint };
/** who has too little for the fill, and the number that the program says then; undefined: nobody, or it is refused for another reason */
export type Short = { who: "seat" | "pool"; code: 107 | 108 | 1025 };
const BPS = 10_000n, U = 1_000_000n, min = (a: bigint, b: bigint) => (a < b ? a : b), max = (a: bigint, b: bigint) => (a > b ? a : b), mag = (x: bigint) => (x < 0n ? -x : x), up = (a: bigint, b: bigint) => (a + b - 1n) / b;
/** more than any order needs: whoever has it is not the one who is short */
const RICH = 1_000_000_000_000_000n, rich = (f: Portfolio): Portfolio => ({ ...f, capital: f.capital + RICH });
/** contracts in this market, long above 0, rounded up as `legPosMag` does */
const held = (f: Portfolio, m: Market, at: PublicKey) => { const l = f.legs.find((x) => x.side !== 0 && x.market.equals(at)); if (!l) return 0n; const long = l.side === 1, n = rc.effCeil(l.rawBasis, long ? m.oiLong : m.oiShort, long ? m.rawBasisLong : m.rawBasisShort); return long ? n : -n; };
/** the same rounded down, as the loss book wants it (`orders.contractsOf`); it takes what the pool held at the last look out of `cfg` itself, for a fill looks first */
const sure = (f: Portfolio, m: Market, at: PublicKey) => { const l = f.legs.find((x) => x.side !== 0 && x.market.equals(at)); if (!l) return 0n; const long = l.side === 1, n = ord.contractsOf(l.rawBasis, long ? m.oiLong : m.oiShort, long ? m.rawBasisLong : m.rawBasisShort); return long ? n : -n; };
const table = (tier: number, c: rc.RiskCfg) => (tier === 0 ? c.lLaunch : c.lev[tier - 1]);

/** contracts that the portfolio holds in the pool's market, long above 0 */
export const holding = (f: Portfolio, w: PoolNow) => held(f, w.market, w.at);

/** The price of an order that opens something, with the spread and the crowd fee on top, as `fastPx` in PoolOrders.lean makes it; undefined: it only makes the position smaller (that has no fee), or there is no price */
function quote(o: Pick<ord.Order, "buys" | "qty">, prices: bigint[], seat: Portfolio, w: PoolNow) {
  const c = rc.parseRiskCfg(w.cfg), m = w.market, mark = m.markPrice, now = w.slot; if (mark === 0n) return;
  const tb = held(seat, m, w.at), lb = held(w.lp, m, w.at), same = tb === 0n || tb > 0n === o.buys, opening = same ? o.qty : max(o.qty - mag(tb), 0n); if (opening === 0n) return;
  /* the transaction refreshes the seat first, then the pool: what the seat has lost goes into the market, and out of that a gain of the pool is paid. So the pool's money is that after both */ const id = w.at.toBase58(); let k = new Map([[id, m]]), lp = w.lp;
  for (const f of [seat, w.lp]) if (f.legs.length) { const r = simulateRefresh(f, k, now); if (r.ok) { k = r.markets; if (f === w.lp) lp = r.portfolio; } }
  const eq = rc.freshEq(k.get(id)!, lp, w.at), book = ord.lossBook(w.cfg, { maxMoveBps: m.maxMoveBps, mark, slot: now, equity: eq, position: sure(w.lp, m, w.at) }), lam = min(c.lambdaBps, BPS);
  const fresh = c.repSlot !== 0n && now >= c.repSlot && now - c.repSlot <= c.reportTtl;
  /** `nEff` of `sideMost`: contracts that a side may hold for this much money of the pool */
  const room = (e: bigint) => { const n = book ? rc.nCap(2n * max(e / 10n - book.loss, 0n), lam, mark) : rc.nCap(e, c.lambdaBps, mark); return fresh ? min(max((n * min(c.repNMult, BPS)) / BPS, min(rc.nCap(c.nFloorAtoms, BPS, mark), n)), n) : n; };
  /** open interest of a side without the pool's */
  const users = (k: Market, lp: bigint, long: boolean) => max((long ? k.oiLong : k.oiShort) - (lp !== 0n && lp > 0n === long ? mag(lp) : 0n), 0n);
  const uf = rc.utilFee(users(m, lb, o.buys) + opening, min(rc.nCap(w.cap, BPS, mark), room(eq)), c.kinkBps, c.utilMaxBps), fee = c.spreadBps + (uf === 0n ? 0n : up(uf * opening, o.qty));
  const base = [mark, ...prices].reduce((x, y) => (o.buys ? max(x, y) : min(x, y))), px = o.buys ? up(base * (BPS + fee), BPS) : (base * (BPS - fee)) / BPS; if (px <= 0n) return;
  return { px, c, m, mark, now, tb, lb, same, lam, fresh, room, users };
}
/** Is the price with the fee past the worst price of the order? The program refuses it then (1049), and the servers pay for that. An order that opens nothing: `check` in rules.ts */
export function dear(o: Pick<ord.Order, "buys" | "qty" | "worst">, prices: bigint[], seat: Portfolio, w: PoolNow): boolean { const q = quote(o, prices, seat, w); return !!q && (o.buys ? q.px > o.worst : q.px < o.worst); }

/** What `lead` would say of this order a moment later if the price stays as it is now: an order that can not fill would take a place of the entrance for nothing, again and again. `px` 0: there is no price, or an old one, and then nothing is said */
export function hopeless(o: ord.Order, px: bigint, pos: bigint, seat: Portfolio, w: PoolNow): No | undefined {
  if (!px) return; try { return check(o, w.market.markPrice, [px], pos) ?? (opens(o, pos) && dear(o, [px], seat, w) ? new No("worst", "the price with the pool's fee has passed the worst price of the order") : undefined); } catch { return; }
}

/** `slack`: money that has to be left over, said of the seat after its refresh: a gain that is not booked yet counts, as it does for the program */
export function short(o: Pick<ord.Order, "buys" | "qty">, /** the prices of the servers */ prices: bigint[], seat: Portfolio, w: PoolNow, slack: (refreshed: Portfolio) => bigint = () => 0n): Short | undefined {
  const q = quote(o, prices, seat, w); if (!q) return; const { px, c, m, mark, now, tb, lb, same, lam, fresh, room, users } = q;
  // as the transaction does it: both are refreshed, the seat first, and then the fill
  const id = w.at.toBase58(), fill = (s: Portfolio, l: Portfolio, less = (_: Portfolio) => 0n) => {
    let k = new Map([[id, m]]); const own = (f: Portfolio) => { if (!f.legs.length) return f; const r = simulateRefresh(f, k, now); if (!r.ok) return r; k = r.markets; return r.portfolio; }, z = own(s); if ("ok" in z) return z; const x = { ...z, capital: z.capital - less(z) }; if (x.capital < 0n) return { ok: false as const, code: 107 }; const y = own(l); if ("ok" in y) return y;
    return simulateTrade({ buyer: o.buys ? x : y, seller: o.buys ? y : x, markets: k, slot: now, orders: [{ market: w.at, qty: o.qty, price: px }] });
  };
  const a = fill(seat, rich(w.lp), slack); if (!a.ok) return a.code === 107 || a.code === 108 ? { who: "seat", code: a.code } : undefined;
  const b = fill(rich(seat), w.lp); if (!b.ok && (b.code === 107 || b.code === 108)) return { who: "pool", code: b.code };
  // the leverage in force (`pfgReq`): the seat's money covers the margin of its whole position at that rate
  { const k = a.markets.get(id)!, s = o.buys ? a.a : a.b, l = o.buys ? a.b : a.a, ta = held(s, k, w.at), la = held(l, k, w.at), e = rc.freshEq(k, l, w.at) - RICH, n = room(e), u = users(k, la, ta > 0n); if (n === 0n || u > n) return; // full
    const tier = Math.min(rc.tierOf((e * lam) / BPS, c.thr), c.venueMode === 0 ? 3 : fresh ? Math.min(rc.tierOf(c.repDepth, c.thr), c.attMaxTier) : 0), bad = m.buffer < c.bufferSeen || (c.badDebtSlot !== 0n && now < c.badDebtSlot + c.epochSlots);
    const stress = k.status !== 0 ? 3 : k.oiLong < k.rawBasisLong || k.oiShort < k.rawBasisShort ? 2 : bad ? 1 : 0, launch = min(c.lLaunch, c.lTier), most = stress === 0 ? 0xffffn : table(Math.max(tier - stress, 0), c);
    const target = tier === 0 || stress === 3 ? launch : min(max(launch, min(table(tier, c), most)), c.lTier), stored = min(c.ceilX100, target), lev = fresh && c.repLCap !== 0n ? min(max(c.repLCap, min(200n, c.lTier)), stored) : stored;
    const crowd = mag(la) > mag(same ? lb : lb + tb), flat = rc.baseImr(m.imBps, lev), rate = crowd ? rc.dynImr(u, n, flat, c.kinkBps) : flat, side = ta > 0n ? [k.oiLong, k.rawBasisLong] : [k.oiShort, k.rawBasisShort], cached = s.legs.find((x) => x.market.equals(w.at))?.cachedIm ?? 0n;
    const need = s.totalIm - cached + max(cached, max(rc.marginReq(mag(ta), mark, rate) + rc.adlDust(mag(ta), side[0], side[1]), m.minMm)); if (s.capital + s.totalLockedMm < need) return { who: "seat", code: 1025 }; }
}
