/**
 * Is anybody doing the keeper's work? A pool of a user's market is safe only while somebody sends ops 21, 16, 22 and 23 and Core's 12 and 13 within about 25 slots; without that it can lose all of its money
 * (docs/pool-orders.md, "What the pool owes at most"). Nobody has to say that the keeper lives: what is due stands on chain, each server reads it from its own node, and work that nobody did for a while says
 * that openings must wait, whether the keeper is gone, cut off, out of money or runs without doing anything. Closing is never refused for this.
 */
import * as ord from "../client/orders.js";
import * as core from "../core2/index.js";
import { adlDust, isUserMarket, parseRiskCfg, RC_CFG_ORDERS } from "../client/risk.js";

type Market = ReturnType<typeof core.parseMarket>; type Portfolio = ReturnType<typeof core.parsePortfolio>;
export type Sitting = { id: string; asked: boolean; forced: boolean; askSlot: bigint; portfolio: Portfolio };
/** the feed that the relay reads (`parseFeed`) */ export type Feed = { price: bigint; conf: bigint; publishSlot: bigint; /** the price that the mark follows */ limPrice: bigint; /** the slot in which they agreed on it last */ lastAggSlot: bigint; posts: { postSlot: bigint; pubTime: bigint }[] };
/** `cfg`: the pool's account; `lp`: its portfolio; `id`: the market; `relay`: its limits (`parseRelayCfg`) */
export type Sight = { cfg: Uint8Array; id: string; m: Market; lp: Portfolio; seats: Sitting[]; feed?: Feed; relay?: { halt: number; maxSourceAge: bigint; maxConfBps: bigint }; slot: bigint; /** the chain's clock, in seconds */ unix?: bigint };
/** an asked close fills at a price of a later second (op 16): not before so many slots */
export const SETTLE = ord.PUSH_DELAY, /** and only at a price that is no older; a close by the pool takes one of `ord.FORCE_AGE` */ PUSH_AGE = ord.PUSH_AGE;
const P = 1_000_000n, abs = (x: bigint) => (x < 0n ? -x : x), max0 = (x: bigint) => (x > 0n ? x : 0n), up = (a: bigint, b: bigint) => (a + b - 1n) / b;
/** contracts (long > 0) and money of a portfolio in this market, with everything that the market owes it or it owes the market; nothing has to be refreshed for it. `sure`: without what the market owes it; `raw`: units */
function sum(p: Portfolio, id: string, m: Market): { pos: bigint; settled: bigint; all: bigint; sure: bigint; raw: bigint } {
  const settled = p.capital + p.totalLockedMm; let pos = 0n, all = settled, sure = settled, raw = 0n;
  for (const l of p.legs) { if (l.side === 0 || l.rawBasis === 0n || l.market.toBase58() !== id) continue; const q = core.legEffQty(m, l), u = core.unsettledPnl(m, l); pos += l.side === 1 ? q : -q; raw += l.rawBasis; all += u + l.posPnl; if (u < 0n) sure = max0(settled - max0(-u - l.posPnl)); }
  return { pos, settled, all, sure, raw };
}
/** Has the pool rules of its own (`lossBook`)? Only then there is work for ops 16 and 21 to 23, and somebody has to be found for all that is open. On a public feed others may trade in Core as well, and hold a part */
export const ruled = (cfg: Uint8Array, m: Market) => parseRiskCfg(Buffer.from(cfg)).version === RC_CFG_ORDERS && isUserMarket(m);
/** contracts that op 23 closes on both sides now */ export const sideOver = (x: Sight, pool = sum(x.lp, x.id, x.m)) => ord.sideOver(x.cfg, { ...x.m, equity: pool.settled, owed: pool.all - pool.settled, position: pool.pos });
/** Core's margin for `q` contracts on a side of the market: with its extra for a side that a liquidation has cut, and never less than the market's least (`sideMarginAdl`) */
const margin = (m: Market, long: boolean, q: bigint, bps: bigint) => { if (q === 0n) return 0n; const r = up(up(q * m.markPrice, P) * bps, 10_000n) + adlDust(q, long ? m.oiLong : m.oiShort, long ? m.rawBasisLong : m.rawBasisShort); return r < m.minMm ? m.minMm : r; };
/** How old the feed's price is for ops 16, 22 and 23 (`pushNow`): the slots since the one of the price, or the seconds since the newest post until they agreed, whichever is more: no slot passes while the chain stands still */
const ageOf = ({ feed: f, slot, unix }: Sight): bigint => { const slots = slot - f!.publishSlot, secs = unix === undefined ? 0n : unix - f!.posts.reduce((t, x) => (x.postSlot <= f!.lastAggSlot && x.pubTime > t ? x.pubTime : t), 0n); return secs > slots ? secs : slots; };
/** Core takes no trade at such a mark */ const stale = (x: Sight) => x.slot > x.m.lastOracleSlot + x.m.maxStaleness;
/** The feed's price, if op 16 takes it in this slot for a close that an owner asked for (`age`: for one by the pool up to `ord.FORCE_AGE`, ops 22 and 23 as old as the relay does: as long as the mark moves on it) */
const fits = (x: Sight, age = PUSH_AGE) => !!x.feed && x.feed.price > 0n && x.feed.publishSlot <= x.slot && ageOf(x) <= age;
/** ops 22 and 23 also want a mark that is not too old for Core (106); op 16 closes at such a mark as well */ const taken = (x: Sight) => fits(x, x.relay?.maxSourceAge ?? 0n) && !stale(x);
/** A price that only a close by the pool takes, and not for long: it was 61 to 75 slots old when the pushers agreed on it, or op 16 did not come. Then nobody waits for anybody */
export const brief = (x: Sight) => !fits(x) && fits(x, ord.FORCE_AGE);
/** a crank would do something: the relay is not halted and its price is not too old and not unsure */
const cranks = ({ feed: f, relay: r, slot }: Sight) => !!f && !!r && !r.halt && f.price > 0n && f.limPrice > 0n && f.publishSlot <= slot && slot - f.publishSlot <= r.maxSourceAge && f.conf <= (f.price * r.maxConfBps) / 10_000n;
/** The mark waits on purpose, as the keeper lets it wait (rewrite/prices.ts): the price is too old for op 16 to close who asked, and the pool loses when the mark goes there, or a side is too large (`over`). With a crank a gain would grow that nobody can stop */
const holds = (x: Sight, pos: bigint, over: bigint) => ageOf(x) > PUSH_AGE && !stale(x) && ((x.feed!.limPrice > x.m.markPrice ? pos < 0n : pos > 0n) || over > 0n);
/** Work of this kind can not be done by anybody now, because its price is missing: what waits goes on waiting, and the slots do not count (`Silent.note`) */
export const stopped = (x: Sight) => { const on = x.m.status === 0, f = on && !fits(x, ord.FORCE_AGE), u = on && !taken(x), c = on && !cranks(x); return (name: string) => (name.startsWith("forced/") ? f : /^(two|under)\//.test(name) ? u : name.startsWith("mark/") && c); };
/**
 * The names of all that is due now, `kind/address`, as the keeper says them in its health file. Only what the program would do if somebody asked it: a seat that it leaves out is not work that nobody did, and
 * an op that it refuses, or that changes nothing, is not either.
 * under/portfolio (op 22), winner/portfolio (21: also a seat with a wish of its own, and a forced close that nobody filled: from `ord.FORCE_AGAIN` on op 21 makes it go on without a new wait), forced/portfolio (16, once a price of a later slot is there), two/market (23), dead/market
 * (Core 13), mark/market: positions are open and the mark stands 1 % or more from the price that it follows, or it is too old for Core (also when nothing is open: then nobody can open); not while it waits on purpose (`holds`). Nobody is under a mark that nobody moves, so without the last one a silence of everybody
 * would look like a calm market. What follows a # is the mark, or the slot of a close by the pool: when it moves, the clock starts again. rec/market (op 6): a record says more than its seat holds, after somebody sent Core's op 12 alone; that stops the
 * pool's owner, not the safety, so it never stops openings.
 */
export function due(x: Sight): string[] {
  const { m, cfg, slot, feed } = x; if (m.status !== 0 || m.markPrice === 0n) return [];
  const pool = sum(x.lp, x.id, m), out: string[] = [], book = ord.lossBook(cfg, { maxMoveBps: m.maxMoveBps, mark: m.markPrice, slot, equity: pool.settled, owed: pool.all - pool.settled, position: pool.pos });
  if (!book) return []; // a market on a public feed: these rules are not for it
  const line = ord.closeLineBps({ book: true, imBps: m.imBps, mmBps: m.mmBps }), closes = fits(x, ord.FORCE_AGE), old = taken(x), sides = [0, 0], size = abs(pool.pos), units = (o: number) => Buffer.from(cfg).readBigUInt64LE(o);
  if ((m.oiLong === 0n && m.rawBasisLong > 0n) || (m.oiShort === 0n && m.rawBasisShort > 0n)) out.push(`dead/${x.id}`);
  if (units(440) > m.rawBasisLong - (pool.pos > 0n ? pool.raw : 0n) || units(448) > m.rawBasisShort - (pool.pos < 0n ? pool.raw : 0n)) out.push(`rec/${x.id}`);
  /** The pool's money reaches for closing so many contracts of a seat on this side, and Core's fee: for the margin of what it holds after that, less if it holds the other side now (`ours`) */
  const carries = (q: bigint, long: boolean, ours: bigint) => margin(m, long, ours ? max0(q - ours) : size + q, m.imBps) + up(up(q * (m.markPrice + (m.markPrice * max0(m.imBps - m.mmBps)) / 10_000n), P) * m.tradeFeeBps, 10_000n) <= pool.sure;
  for (const s of x.seats) {
    const y = sum(s.portfolio, x.id, m), long = y.pos > 0n, q = abs(y.pos); if (q === 0n) continue; sides[long ? 0 : 1]++; const against = pool.pos !== 0n && long !== pool.pos > 0n, live = s.asked && s.forced && slot <= s.askSlot + ord.PUSH_LIFE;
    if (old) {
      // at the mark and with the gain up to the source's price; under the maintenance margin whatever the source says, and whoever owes more than he has goes to Core
      const ahead = up(q * max0(long ? feed!.price - m.markPrice : m.markPrice - feed!.price), P), under = (m.mmBps < line && y.all < margin(m, long, q, m.mmBps)) || y.all + ahead < margin(m, long, q, line);
      if (y.all < 0n || (under && ((against && q <= size) || carries(q, long, against ? size : 0n)))) out.push(`under/${s.id}`);
    }
    if (closes && live && feed!.publishSlot >= s.askSlot + SETTLE) out.push(`forced/${s.id}`);
    if (book.closeWinners && against && (!live || slot >= s.askSlot + ord.FORCE_AGAIN[0])) out.push(`winner/${s.id}${s.asked && s.forced ? `#${s.askSlot}` : ""}`);
  }
  // The keeper cuts a side to exactly half of the pool's money and the price goes on, so a side is a little over it all the time: from a twentieth of the money on it is work that waits
  const over = sides[0] && sides[1] ? sideOver(x, pool) : 0n; if (old && over && (over * m.markPrice) / P > max0(pool.all) / 20n) out.push(`two/${x.id}`);
  if (cranks(x) && (m.markPrice * m.maxMoveBps) / 10_000n > 0n && (stale(x) || ((m.oiLong > 0n || m.oiShort > 0n) && abs(feed!.limPrice - m.markPrice) * 100n >= m.markPrice)) && !holds(x, pool.pos, over)) out.push(`mark/${x.id}#${m.markPrice}`);
  return out;
}
/** Since when each thing has been due without a break */
export class Silent {
  private since = new Map<string, bigint>(); private last = 0n; /** what was due in the first round after a start: nobody here knows for how long */ private before = new Set<string>(); private begun = false;
  /** `stopped`: what is not named now for want of a price stays, and the slots since the last round do not count for it */
  note(names: string[], slot: bigint, stopped: (name: string) => boolean = () => false) {
    const now = new Set(names), gone = max0(slot - this.last); this.last = slot;
    for (const [k, s] of this.since) if (!now.has(k)) { if (stopped(k)) this.since.set(k, s + gone); else { this.since.delete(k); this.before.delete(k); } }
    for (const k of now) if (!this.since.has(k)) { this.since.set(k, slot); if (!this.begun) this.before.add(k); } this.begun = true;
  }
  /** the node had said a wrong slot: from now on it is `by` more (or less), and what waits has waited as long as before */
  shift(by: bigint) { for (const [k, s] of this.since) this.since.set(k, s + by); this.last += by; }
  has(what: string) { return this.since.has(what); }
  /** everything that waits, the longest first, for people */
  all(slot: bigint) { return [...this.since].map(([what, s]) => ({ what: what.split("#")[0], slots: Number(max0(slot - s)) })).sort((a, b) => b.slots - a.slots); }
  /** all that has waited for more than `most` slots */
  late(slot: bigint, most: bigint): string[] { return [...this.since].filter(([, s]) => slot > s + most).map(([k]) => k); }
  /** what has waited longest */
  oldest(slot: bigint): { what: string; slots: bigint } | undefined { let r: { what: string; slots: bigint } | undefined; for (const [what, s] of this.since) if (!r || slot - s > r.slots) r = { what, slots: max0(slot - s) }; return r; }
  /** openings must wait: something waits for more than `most` slots, or since before this server started */
  stops(slot: bigint, most: bigint) { for (const [k, s] of this.since) if (!k.startsWith("rec/") && (slot > s + most || this.before.has(k))) return true; return false; }
}
