/**
 * The rules of a price server, without any network. Three servers hold one key each of the pinned pusher set; two of them must sign a fill
 * (RiskController op 14). An honest server
 *   1. gives an order ONE price: the first that the exchange (or the DEX) made after the order had arrived here. Never a second one, also not for another
 *      order with the same number while anything that it signed for the first one can land. "Arrived" is the moment when nothing is left to decide but the
 *      price: the seat, the key and the number have been checked, so the trader has no answer in their hand that they could give later;
 *   2. gives nobody but the other servers that price before the fill is on its way;
 *   3. signs only a transaction that it has built itself from the order it holds, its own price and its own limit;
 *   4. passes every order that it has taken on to the other two, whoever the trader sent it to, and signs neither of two orders with one number. So a
 *      server that keeps a whole fill in its hand does not keep it for long: the honest two have the same order and fill it without the third.
 */
import { ComputeBudgetProgram, Keypair, PublicKey, TransactionInstruction, TransactionMessage, VersionedTransaction } from "@solana/web3.js";
import { createHash, verify as check25519 } from "node:crypto";
import * as ord from "../client/orders.js";
import type { Portfolio } from "../core2/index.js";
import { K_SCALE, POS_SCALE } from "../core2/constants.js";

/** Is this signature good? By the machine's own library, about 15 times as fast as one in JavaScript. Anything that is no key or no signature is false */
export function signedBy(sig: Uint8Array, msg: Uint8Array, key: Uint8Array): boolean { try { return sig.length === 64 && key.length === 32 && check25519(null, msg, { key: Buffer.concat([SPKI, key]), format: "der", type: "spki" }, sig); } catch { return false; } }
const SPKI = Buffer.from("302a300506032b6570032100", "hex");
/** `long`: what a buyer pays, `short`: what a seller gets. They differ only while one of the three nodes that the feed asks is away and the other two do not say the same; `px` is the middle, for show and for the sizes */
export type Tick = { at: number; px: bigint; long?: bigint; short?: bigint };
/** A line of the feed. Undefined, or an exception: no price. Two prices the wrong way round would be a gift to every trader, and one alone is half a line */
export function tickOf(x: { at?: unknown; px: string; long?: string | null; short?: string | null }, /** this machine's clock: a price from the future would stay the newest one after the feed has died, and hide the true ones that come after it. So it counts as one of now */ now = Infinity): Required<Tick> | undefined {
  if (typeof x.at !== "number" || !Number.isFinite(x.at) || x.at > now + 5_000) return; const px = BigInt(x.px), one = x.long == null && x.short == null, long = one ? px : BigInt(x.long!), short = one ? px : BigInt(x.short!);
  return px > 0n && short > 0n && short <= px && px <= long && long <= MOST ? { at: Math.min(x.at, now), px, long, short } : undefined;
}
const MOST = (1n << 64n) - 1n;
/** Is this price the next one of its market? Not one that is older than the last. `last` later than `now`: this machine's clock has been set back since, and the prices go on from the first one that is stamped (`stamp`, as the feed wrote it) by the clock as it is now */
export const follows = (stamp: number, at: number, last: number, now: number) => (last > now ? stamp <= now : at >= last);
/** The pool's limit as the feed says it. The transaction holds 64 bits, and with a limit below nothing the servers would find each other's words useless, for closes too: such a line opens nothing, and closing goes on */
export const capOf = (x: string | number) => { let c = 0n; try { c = BigInt(x); } catch {} return c < 0n ? 0n : c > MOST ? MOST : c; };
const PNL_DEN = POS_SCALE * K_SCALE;
/** What the wallet has put in, less what it has taken out and what its trades have cost: a position counts as if it had been opened at a counter of zero (`entryK`; Core's settle moves its win or loss into the money and `entryK` along with it).
 *  So no price, no funding, no stranger's refresh and no payment of a gain changes it, and taking money out does. `few`: each settling rounds one atom away, at most one a slot; without a position nothing is settled and every atom counts */
export type Money = { cash: bigint; held: string; few: bigint };
export function moneyIn(f: Pick<Portfolio, "capital" | "totalLockedMm"> & { legs: Pick<Portfolio["legs"][number], "side" | "marketId" | "rawBasis" | "entryK" | "posPnl">[] }): Money {
  const open = f.legs.filter((l) => l.side !== 0); return { cash: f.legs.reduce((n, l) => n + l.posPnl, f.capital + f.totalLockedMm) - open.reduce((n, l) => n + (l.rawBasis * l.entryK) / PNL_DEN, 0n), held: open.map((l) => `${l.marketId}/${l.side}/${l.rawBasis}`).join(), few: 25n * BigInt(open.length) };
}
/** a read did not find the seat (`fresh`): so often in a row. Two answers within half a second say one thing, for a node that errs errs for a moment, and the reads of a seat alone and of all that a fill needs can leave together */
export const missed = (y: { gone?: number; missed?: number }, now: number) => { if (!y.gone || now - (y.missed ?? 0) >= 500) { y.gone = (y.gone ?? 0) + 1; y.missed = now; } return y.gone; };
/** has money gone since? With another position by now (the pool, or a wish on chain, has closed some of it) that can not be said */
export const gone = (had: Money, x: Money | undefined) => !!x && x.held === had.held && x.cash + had.few + x.few < had.cash;
/** why this server will never sign an order (docs/pool-orders.md); the text is for people */
export type Code = "form" | "old" | "over" | "long" | "number" | "seat" | "key" | "asked" | "pool" | "small" | "price" | "spoil" | "busy" | "far" | "worst" | "failed" | "flat" | "twice" | /** the seat can not pay it: the program's own numbers, for which the app has words */ "107" | "108" | "1025";
export class No extends Error { constructor(public code: Code, why: string) { super(why); } }
export type Signed = { key: PublicKey; sig: Uint8Array; o: ord.Order; portfolio: PublicKey };
export type Market = { pool: ord.Pool; relayCfg: PublicKey; relayRoot: PublicKey; pusherSet: PublicKey; /** what the relay reads (`relayCfg` byte 72) */ source: PublicKey; /** ms: nothing is signed at a price older than this (`maxAgeMs` in the market's line). None: only the slots say it */ oldest?: number; /** ms: how long a fill has after its price was made (`landMs` in the market's line): an opening is signed to land within about this (`seenFor`; with slots that get much slower the signed time ends it some seconds later), a close has six slots at least. None: 10 slots after the price came */ land?: number; /** bps: how far two servers' prices may be apart for a close (`closeGapBps` in the market's line). None: as for an opening */ closeGap?: bigint };
/** Whose price is `at` old: no signature. Two clocks of one machine are compared, the feed's and this server's */
export const tooOld = (at: number | undefined, now: number, most: number | undefined): No | undefined => (most !== undefined && !(at !== undefined && now - at <= most) ? new No("price", "the price has grown too old: send the order again") : undefined);
/** `maxAgeMs` in the market's line. Left out: no such limit. Anything there that is no time, `null` too (what JSON makes of a broken number), lets nothing be signed */
export const oldestOf = (x: { maxAgeMs?: unknown }): number | undefined => { if (x.maxAgeMs === undefined) return undefined; const v = Number(x.maxAgeMs); return Number.isFinite(v) && v > 0 ? v : 0; };
/** a price that has less than this left when it comes is no order's one price: the two signatures would come too late */
export const SIGN_ROOM_MS = 1000;
/** all that is not in the order; `a` leads and pays, `b` is the other signer */
export type Fill = { a: number; b: number; pa: bigint; pb: bigint; cap: bigint; seen: bigint; /** the leader's clock, unix s: after a halt of the chain the fill is refused */ time: number; blockhash: string; refreshTrader: boolean; refreshPool: boolean };
export const idOf = (o: ord.Order) => `${o.seat.toBase58()}/${o.seq}`;
/** one signed order, for the trader: the number and how the signature begins. Whoever signs chooses that beginning, so two orders can have one such name; the servers go by it nowhere */
export const saidId = (s: Pick<Signed, "o" | "sig">) => `${idOf(s.o)}/${Buffer.from(s.sig.subarray(0, 8)).toString("hex")}`;
const OWN = 40, digest = (n: number, ...x: Uint8Array[]) => { const h = createHash("sha256"); for (const y of x) h.update(y); return h.digest("hex").slice(0, n); };
/** The same between the servers, with a digest of the key, the order and the whole signature after it: nobody can make two of them alike (council rw-final-doors-1227-r7, F1: under one name a second order ended the first one, when its price was known).
 *  The same number may come again in another order after a refusal, and one order may come under several signatures */
export const jobId = (s: Signed) => `${saidId(s)}${digest(OWN, s.key.toBytes(), ord.orderMessage(s.o), s.sig)}`, saidOf = (job: string) => job.slice(0, -OWN);
/** For the log, where orders are counted: the number, 32 digits for the order, 16 for this signature of it (docs/pool-orders.md, "What a free look is still worth"): neither can be made like another one's */
export const logId = (s: Pick<Signed, "o" | "sig">) => `${idOf(s.o)}/${digest(32, ord.orderMessage(s.o))}${digest(16, s.sig)}`;
/** the whole order: what is signed, by whom, for which portfolio */
const whole = (s: Signed) => `${ord.orderMessage(s.o).toString("base64")}/${s.key.toBase58()}/${s.portfolio.toBase58()}`;
export const same = (x: Signed, y: Signed) => whole(x) === whole(y);
/** what the trader has signed. Portfolio and pool come beside it and anybody can change them on the way, so a copy with another portfolio is not another order */
const signed = (s: Signed) => `${ord.orderMessage(s.o).toString("base64")}/${s.key.toBase58()}`;

/** An order is taken when its first slot has come: the chain is one further than what our node has said. Not before, or its price would stand while the trader can still put a later order in its place */
export const AHEAD = 1n;
/** so many slots an order must have left when it comes */
export const LEFT = 2n;
/** a transaction that this server has signed: `lead` pays, and its signature is the transaction's name */
type Given = { msg: Uint8Array; lead: PublicKey; seen: bigint; /** this machine's clock when it was signed */ at: number };
type Held = { s: Signed; /** the transactions with it that may still land */ out: Given[] };
type Entry = Held & { arrived: number; px?: bigint; /** from when the price is, as its line says */ pxAt?: number; /** the slot in which the price came, or what is signed in its place (`seenFor`) */ pxSlot: bigint; /** the price is one for an opening under `landMs`: only then may one be signed at it */ strict?: boolean; dead?: No; /** a signature of it has left this server, whatever became of it */ gave?: boolean; /** the order before this one, if it was signed here: this one took its place, and it may still land in its own slots */ before?: Held; told: { ok: (px: bigint) => void; no: (e: No) => void }[] };
/** `y` was signed for slots in which `x` can not land any more. The orders say so themselves and the program holds both to it, so every server knows the same, whatever its node has heard. Not one slot in
 *  common: in that one a server could sign both, and until then a trader could take the first one back for nothing */
export const after = (y: Signed, x: Signed) => y.o.madeSlot > x.o.lastSlot;
const OVER = new No("over", "its last slot has passed");
/** Rule 1, for one market. Times are this machine's clock, in ms; `at` of a tick is the exchange's own time. */
export class Answers {
  /** whose signature was found good here: it is checked once for each order, however often the order comes to the door */ private sure = new WeakSet<Signed>();
  private open = new Map<string, Entry>(); /** by the whole order: a no stays a no until the order's last slot, whatever other order takes its number */ private buried = new Map<string, { no: No; last: bigint; at: number; gave: boolean; key: string }>(); /** how many of them each key has signed */ private by = new Map<string, number>();
  /** `startSlot`: this server does not know what it has signed before it started, so it takes no order for a slot in which that could still land (`since` in server.ts) */
  constructor(private startSlot: bigint, private mostBuried = 20_000, private eachBuried = 200) {}
  /** what an order must be before anything is done for it; also for one that comes a second time */
  /** what the order itself says: costs nothing to check, so it is checked before anything is spent on the order */
  form(s: Signed, slot: bigint, ahead = AHEAD) {
    if (s.o.resting || s.o.trigger) throw new No("form", "these servers do not take resting orders yet");
    if (s.o.lastSlot <= s.o.madeSlot) throw new No("form", "its last slot is not after its first one");
    if (s.o.madeSlot <= this.startSlot) throw new No("old", "signed before this server started: look at the position before you sign again");
    if (s.o.madeSlot > slot + ahead) throw new No("busy", "signed for a slot that has not come here yet"); // a price must not be older than the slot from which the fill counts
    if (s.o.lastSlot < slot + LEFT) throw new No("over", "its last slot has passed, or is too near"); // the fill would come too late and cost the servers a fee
    if (s.o.lastSlot > slot + 50n) throw new No("long", "it lives longer than 50 slots");
  }
  door(s: Signed, slot: bigint, ahead = AHEAD) {
    this.form(s, slot, ahead);
    if (!this.sure.has(s)) { if (!signedBy(s.sig, ord.orderMessage(s.o), s.key.toBytes())) throw new No("form", WRONG); this.sure.add(s); } // last: it costs the most
    const b = this.buried.get(whole(s)); if (b) throw b.no;
  }
  /** `arrived`: the moment from which the trader can do nothing any more to stop the fill for nothing. The seat was waiting for exactly this order then
   *  (seat, key, number: `seatReady`), so no answer of the chain that he brings about decides later whether this price counts. */
  take(s: Signed, arrived: number, slot: bigint): Promise<bigint> {
    this.door(s, slot); const id = idOf(s.o); let e = this.open.get(id);
    let before: Held | undefined;
    if (e && !same(e.s, s)) {
      const r = this.blocks(e, s, slot, arrived) ?? (after(e.s, s) && this.alive(e, slot, arrived) ? e.s : undefined); if (r) throw new No("number", `another order has this number until slot ${r.o.lastSlot}`);
      // this one was signed for later slots, and the first of them has come; or the one before was refused, and nothing that was signed for it can land
      this.refuse(e.s, OVER); before = this.live(e, slot, arrived) ? { s: e.s, out: e.out } : e.before; if (!this.bury(e.s, e.dead!, arrived, e.gave, false, 2 * this.mostBuried)) throw new No("busy", "too many orders"); this.open.delete(id); e = undefined;
    }
    if (e?.dead) throw e.dead;
    if (!e) this.open.set(id, (e = { s, arrived, pxSlot: 0n, out: [], before, told: [] }));
    return e.px !== undefined ? Promise.resolve(e.px) : new Promise((ok, no) => e!.told.push({ ok, no }));
  }
  /** By the slot, and by the clock as well: one wrong answer of a node must not free a number while a transaction with it is on its way. */
  private live(e: Held, slot: bigint, now: number) { return e.out.some((g) => now - g.at < LIVE_MS || (e.s.o.lastSlot >= slot && g.seen + ord.FRESH_SLOTS >= slot)); }
  private alive(e: Entry, slot: bigint, now: number) { return !e.dead || this.live(e, slot, now); }
  /** What stands in the way of `s`: an order with its number that can still fill and shares a slot with it. The one that is open here, or the one whose place that took: both `take` and `rival` ask this, so what one
   *  server refuses is also what it tells the others */
  private blocks(e: Entry, s: Signed, slot: bigint, now: number): Signed | undefined {
    const shares = (x: Signed) => !after(s, x) && !after(x, s); if (this.alive(e, slot, now) && shares(e.s)) return e.s; return e.before && this.live(e.before, slot, now) && shares(e.before.s) ? e.before.s : undefined;
  }
  /** a new price of the market; every order that arrived before it was made and has none yet gets it */
  tick(t: Tick, slot: bigint, /** the market's line says `landMs`. `seen`: `seenFor` of this price */ land?: { seen?: bigint; opens: (s: Signed) => boolean }) { for (const e of this.open.values()) if (e.px === undefined && !e.dead && t.at > e.arrived) {
    // the program takes no slot before the order's own. So with long slots a price that came soon after the order can not be bound to `landMs`: an opening waits for the next one. A close takes it
    const strict = !!land?.opens(e.s); if (strict && (land!.seen === undefined || land!.seen < e.s.o.madeSlot)) continue; e.strict = strict; const px = (e.s.o.buys ? t.long : t.short) ?? t.px; e.px = px; e.pxAt = t.at; e.pxSlot = strict ? land!.seen! : land ? closeSeen(land.seen, slot) : slot; e.told.forEach((f) => f.ok(px)); e.told = []; } }
  /** from now on this order gets no signature here */
  refuse(s: Signed, why: No) { const e = this.open.get(idOf(s.o)); if (e && same(e.s, s) && !e.dead) { e.dead = why; e.told.forEach((f) => f.no(why)); e.told = []; } }
  /** the same for an order that never got as far as `take`; false: no room to remember it, so nobody may be told that it is dead. A second copy of an order that waits here
   *  says nothing about the first one: that one goes on, and it may be signed. `strange`: by a key that is not the seat's; those get half of the room. One key gets a hundredth of it, and what makes way for the next order with its number (`take`) finds as much room again */
  bury(s: Signed, why: No, at: number, gave = false, strange = false, room = strange ? this.mostBuried / 2 : this.mostBuried) {
    const k = whole(s), e = this.open.get(idOf(s.o)), key = s.key.toBase58(), n = this.by.get(key) ?? 0; if (this.buried.has(k) || (e && !e.dead && same(e.s, s))) return true;
    if (this.buried.size >= room || n >= this.eachBuried * (room > this.mostBuried ? 2 : 1)) return false; this.buried.set(k, { no: why, last: s.o.lastSlot, at, gave, key }); this.by.set(key, n + 1); return true;
  }
  /** this server signs it: no other order may have its number here while this can land. Any two pairs of three servers share one, so with honest servers two
   *  orders with one number are never both signed twice. A bad server can be the one that both pairs share: it can get the second signature for one order from
   *  each of the others, and then choose for `FRESH_SLOTS` which one it sends, or none. So the servers pass every order on, the leader hears the third one before it
   *  signs (`rival`: a server that has another order with its number open says so), whoever signs second sends the fill at once and itself (`coSign` asks for the
   *  leader's signature first), and a server that takes a signature and keeps it is asked last (`Partners`). */
  sign(id: string, g: Given) { const e = this.open.get(id); if (!e || e.dead) throw new Error("sign: no such order here"); e.gave = true; e.out.push(g); }
  /** another order with the number of this one that can still fill: open here, or signed here a moment ago */
  rival(s: Signed, slot: bigint, now: number): Signed | undefined { const e = this.open.get(idOf(s.o)), r = e && this.blocks(e, s, slot, now); return r && signed(r) !== signed(s) ? r : undefined; }
  /** the chain took a transaction and refused it: that one can never come again. `sig`: its first signature; it counts only if it is one that was signed here */
  fell(id: string, sig: Uint8Array) { const e = this.open.get(id); for (const x of [e, e?.before]) if (x) x.out = x.out.filter((g) => { try { return !signedBy(sig, g.msg, g.lead.toBytes()); } catch { return true; } }); }
  /** refused, and this server has never signed it in any transaction: with three of these an order can not fill any more, and the trader may sign a new one at
   *  once. After a signature a no is not that: the other signer can keep the transaction and send it until the order's last slot */
  never(s: Signed) { const e = this.open.get(idOf(s.o)); if (e && same(e.s, s)) return !!e.dead && !e.gave; const b = this.buried.get(whole(s)); return !!b && !b.gave; }
  /** was this very order refused here before? */
  refusedBefore(s: Signed) { return this.buried.has(whole(s)); }
  /** the slot in which its price came; 0: none */
  pxSlotOf(s: Signed) { const e = this.open.get(idOf(s.o)); return e && same(e.s, s) ? e.pxSlot : 0n; }
  get(id: string) { const e = this.open.get(id); return e && !e.dead ? { s: e.s, px: e.px, pxAt: e.pxAt, pxSlot: e.pxSlot, strict: e.strict, gave: e.gave } : undefined; }
  /** What is over can never land, so its number is free again. Not by the slot alone, which one bad answer of a node could move: an order lives at most 50
   *  slots, so what is younger than `KEEP_MS` stays. */
  clean(slot: bigint, now: number) {
    for (const [id, e] of this.open) if (e.s.o.lastSlot < slot) { this.refuse(e.s, new No("over", "no price came in time")); if (e.s.o.lastSlot + 8n < slot && now - e.arrived > KEEP_MS) this.open.delete(id); }
    for (const [k, b] of this.buried) if (b.last + 8n < slot && now - b.at > KEEP_MS) { this.buried.delete(k); const n = this.by.get(b.key)! - 1; if (n) this.by.set(b.key, n); else this.by.delete(b.key); }
  }
}
/** The way of an order into a server: the checks that need no chain, then `ready` (the slot of the order has come, the seat waits for exactly this order), and only then the moment from which
 *  its price counts. An order that `ready` refuses can never come back. */
export async function accept(a: Answers, s: Signed, ready: () => Promise<void>, now: () => number, slot: () => bigint): Promise<{ arrived: number; got: Promise<bigint> }> {
  a.door(s, slot(), ord.FRESH_SLOTS); // our node may be behind the one that the trader reads: `ready` waits for the slot, and `take` asks for it
  try { await ready(); } catch (e) { const no = e instanceof No ? e : new No("busy", "try again"); a.bury(s, no, now()); throw no; }
  const arrived = now(), got = a.take(s, arrived, slot()); got.catch(() => {}); return { arrived, got };
}
/** 58 slots, also of a slow chain (0.6 s) and a bit */
export const KEEP_MS = 50_000, /** 10 slots of that */ LIVE_MS = 10_000;
/** The slot of this server: the one that its node says, unless the clock does not explain it (0.1 s a slot is faster than any chain of ours, and 50 slots to
 *  spare). Forward only. A step of more than ten slots that no time explains counts only when the node goes on from there for three answers: one wrong number would refuse everybody's orders until the chain has come so far. */
export class Slots {
  slot = 0n; private at = 0; private odd = { slot: 0n, n: 0 }; private was: { slot: bigint; at: number }[] = [];
  /** ms a slot takes: the longer one of the last 5 s and the last 20 s; undefined: not known yet, or no slot for 3 s */
  ms(now: number): number | undefined { const over = (span: number) => { const x = this.was.find((w) => this.at - w.at <= span); return x && this.at - x.at >= span * 0.6 ? (this.at - x.at) / Number(this.slot - x.slot) : undefined; }; if (now - this.at > 3_000) return; const a = over(5_000), b = over(20_000); return a === undefined ? undefined : Math.max(a, b ?? 0); }
  hear(s: bigint, now: number) { if (s <= this.slot) return false; const far = this.slot ? s - this.slot - BigInt(Math.floor(Math.max(0, now - this.at) / 100)) : 0n; if (far > 50n) return false;
    if (far > 10n) { const o = this.odd; if (s === o.slot) return false; this.odd = { slot: s, n: o.n && s > o.slot && s - o.slot <= 10n ? o.n + 1 : 1 }; if (this.odd.n < 3) return false; } this.odd.n = 0; if (now < this.at) this.was = []; /* the clock has been set back: how long a slot takes is measured anew, as after a start */ this.slot = s; this.at = now; this.was.push({ slot: s, at: now }); while (now - this.was[0].at > 21_000) this.was.shift(); return true; }
}

/** A trader who lets his own fills fail after seeing where the price went (a new number, no money) has an option for nothing. So each of them costs the seat a wait before its next opening: 10 s, a minute, five, then a quarter of an hour each
 *  time; after an hour without one it begins anew. Closing always works. Not longer, because we may be wrong about somebody: then it is a nuisance and shuts nobody out. What a free look is worth in spite of the waits: docs/pool-orders.md, `spoilt` */
export class Waits {
  private by = new Map<string, { n: number; at: number }>();
  constructor(private steps = [10_000, 60_000, 300_000, 900_000], private forget = 3_600_000) {}
  note(seat: string, now: number) { const x = this.by.get(seat); this.by.set(seat, { n: x && now - x.at < this.forget ? x.n + 1 : 1, at: now }); }
  /** ms until this seat may open again; 0: now */
  left(seat: string, now: number) { const x = this.by.get(seat); if (!x) return 0; if (now - x.at >= this.forget) { this.by.delete(seat); return 0; } return Math.max(0, x.at + this.steps[Math.min(x.n, this.steps.length) - 1] - now); }
}
/** What happened to a seat: at most so many in so much time */
export class Spoilt {
  private at = new Map<string, number[]>();
  constructor(private most = 3, private span = 86_400_000) {}
  note(seat: string, now: number) { this.at.set(seat, [...(this.at.get(seat) ?? []).filter((x) => now - x < this.span), now]); }
  /** never locked out: when it is over the limit, one try each `every` ms after the last one that was noted */
  mayTry(seat: string, now: number, every: number) { return this.mayOpen(seat, now) || now - this.at.get(seat)!.at(-1)! >= every; }
  mayOpen(seat: string, now: number) { const v = (this.at.get(seat) ?? []).filter((x) => now - x < this.span); if (v.length) this.at.set(seat, v); else this.at.delete(seat); return v.length < this.most; }
}
/**
 * Refused openings cost the servers' keys, and whoever sends them pays a quarter of that. So a market has so many a day (`day`), at most `most` at once; what is on its way holds one until it is known what became of it. There is no debt: when they are
 * used up, the next one comes after 86400 / `day` seconds. A seat that has not earned its place stops for a day after its `EACH`th refusal of a kind that it could have caused. One that has earned it (five filled openings, and ten for each such refusal) does not wait for the others'.
 */
/** Does a refused opening count for the seat's allowance of the day? Not when the number is used because a fill of the same order has gone through: both servers send, and the second one is refused. 1042 counts at once and is looked up then (`poolCloses` in server.ts) */
export const ownRefusal = (code: number, filled: boolean): boolean => { const w = REFUSED[code]?.whose; return w === "seat" || (w === "look" && !(filled && code === 1045)); };
export class Budget {
  private left: number; private at: number; private by = new Map<string, { good: number; bad: number; at: number; /** taken back in the day from `since` on */ spared?: number; since?: number }>(); /** orders that are on their way */ private out = new Map<string, number>();
  constructor(private day: number, private most: number, now: number, had?: { left: number; at: number }) { const ok_ = !!had && Number.isFinite(had.left) && had.left >= 0 && Number.isFinite(had.at) && had.at <= now; this.left = ok_ ? Math.min(most, had!.left) : most; this.at = ok_ ? had!.at : now; }
  static EACH = 3;
  private fill(now: number) { if (now > this.at) this.left = Math.min(this.most, this.left + ((now - this.at) * this.day) / 86_400_000); this.at = now; for (const [id, at] of this.out) if (now - at > LIVE_MS) this.out.delete(id); }
  private of(seat: string) { const x = this.by.get(seat) ?? { good: 0, bad: 0, at: 0 }; this.by.delete(seat); this.by.set(seat, x); if (this.by.size > 20_000) this.by.delete(this.by.keys().next().value!); return x; }
  private earned(seat: string) { const x = this.by.get(seat); return !!x && x.good >= 5 && x.good >= 10 * x.bad; }
  /** an opening with a whole signature has left */ sent(seat: string, id: string, now: number) { if (!this.earned(seat)) this.out.set(id, now); }
  /** `own`: by something that the seat's owner can do (`REFUSED`) */ refused(seat: string, now: number, id: string, own: boolean) { this.fill(now); this.out.delete(id); this.left = Math.max(0, this.left - 1); if (own) { const x = this.of(seat); x.bad++; x.at = now; } }
  /** so many of a seat in a day are taken back: each costs the market's budget all the same */ static SPARES = 20;
  /** a refusal that was counted as its own and was the pool's (`poolCloses` in server.ts) */ spare(seat: string, now: number) { const x = this.by.get(seat); if (!x || !x.bad) return; if (now - (x.since ?? -Infinity) >= 86_400_000) { x.since = now; x.spared = 0; } if (x.spared! >= Budget.SPARES) return; x.spared!++; x.bad--; }
  landed(seat: string, id: string) { this.out.delete(id); this.of(seat).good++; }
  /** why this seat may not open now: undefined, it may */
  may(seat: string, now: number, /** the order that asks; one that is on its way already has its place */ id = ""): "seat" | "market" | undefined {
    this.fill(now); if (this.earned(seat)) return; const x = this.by.get(seat); if (x && x.bad >= Budget.EACH) { if (now - x.at < 86_400_000) return "seat"; x.bad = 0; } return this.left - this.out.size + (this.out.has(id) ? 1 : 0) >= 1 ? undefined : "market";
  }
  /** for the file and the status page */ state(now: number) { this.fill(now); return { left: Math.floor(this.left * 100) / 100, at: now }; }
}
/** Has the end of a creator's locked pool come at `now` (ms)? The lock stands in the 32 bytes at 200 of the pool's account (PoolLock.lean): the end in the chain's seconds, or all ones until notice is given, and a mark that counts with the top bit of byte 6. A pool without it has no end */
export function lockOver(cfg: Uint8Array, now: number): boolean {
  const b = Buffer.from(cfg.buffer, cfg.byteOffset, cfg.byteLength); if (b.length < 232 || !(b[6] & 0x80) /* (the program's own bit: before the lock whoever made a pool could choose the mark's bytes himself) */ || b.readBigUInt64LE(216) !== 0x31765f4b434f4c50n || b.readBigUInt64LE(224) !== 0xd3a97c1e5b60f284n) return false; return BigInt(Math.floor(now / 1000)) >= b.readBigUInt64LE(200);
}
/** the text of a wrong signature: whoever sends one is cut off (server.ts) */ export const WRONG = "wrong signature";
/**
 * Places for the orders whose seat is being looked at. One seat has a few and not more, so nobody fills the room with one, and the last of them are for whoever closes a position that this server knows: closing must
 * work while others push.
 */
export class Places {
  private by = new Map<string, number>(); private n = 0;
  constructor(private all = 5_000, private kept = 1_000, private each = 6) {}
  /** `closes`: this order can only make a position smaller, and the seat has one. Gives the way out, to be called once */
  take(seat: string, closes: boolean): () => void {
    this.may(seat, closes); this.n++; this.by.set(seat, (this.by.get(seat) ?? 0) + 1); let in_ = true;
    return () => { if (!in_) return; in_ = false; this.n--; const k = this.by.get(seat)! - 1; if (k) this.by.set(seat, k); else this.by.delete(seat); };
  }
  may(seat: string, closes: boolean) { if ((this.by.get(seat) ?? 0) >= this.each) throw new No("busy", "too many orders of this seat at once"); if (this.n >= (closes ? this.all : this.all - this.kept)) throw new No("busy", "too many orders"); }
  get size() { return this.n; }
}
/** What one address may do, whatever it opens: `most` connections, `burst` messages at once and `rate` a second. An IPv6 network of 64 bits is one address. */
export class Addresses {
  private at = new Map<string, { n: number; left: number; t: number }>();
  constructor(private most = 40, private burst = 120, private rate = 40) {}
  /** `v`: what a proxy says about who calls. Some write a list, and only its last entry is their own: the rest is what the caller has sent */
  static said(v: string) { return Addresses.of(v.slice(v.lastIndexOf(",") + 1).trim()); }
  static of(ip: string) { const v = ip.replace(/^::ffff:(?=\d+\.)/, ""); if (!v.includes(":")) return v; const [a, b] = v.split("::"), x = a ? a.split(":") : [], y = b ? b.split(":") : []; return [...x, ...(b === undefined ? [] : Array(Math.max(0, 8 - x.length - y.length)).fill("0")), ...y].slice(0, 4).map((h) => h.toLowerCase().replace(/^0+(?=.)/, "")).join(":"); }
  private fined = new WeakMap<object, number>();
  /** `fine`, but at most once in `every` for an address: further wrong signatures do not push its neighbours further into debt (other fines still do). False: not fined, it was not long ago */
  fineOnce(ip: string, now: number, n: number, every = 10_000) { const x = this.one(ip, now); if (now - (this.fined.get(x) ?? -Infinity) < every) return false; this.fined.set(x, now); x.left -= n; return true; }
  private one(ip: string, now: number) { let x = this.at.get(ip); if (!x) this.at.set(ip, (x = { n: 0, left: this.burst, t: now })); x.left = Math.min(this.burst, x.left + (Math.max(0, now - x.t) * this.rate) / 1000); x.t = now; return x; }
  enter(ip: string, now: number): (() => void) | undefined { const x = this.one(ip, now); if (x.n >= this.most) return; x.n++; let in_ = true; return () => { if (in_) x.n--; in_ = false; }; }
  /** `cost`: more than one for what costs more */
  may(ip: string, now: number, cost = 1) { const x = this.one(ip, now); if (x.left < cost) return false; x.left -= cost; return true; }
  /** a fine: also more than there is, up to a whole `burst`, so for a while nothing of this address is taken */
  fine(ip: string, now: number, cost: number) { const x = this.one(ip, now); x.left = Math.max(-this.burst, x.left - cost); }
  /** who is gone and has everything back is forgotten */
  clean(now: number) { for (const [ip, x] of this.at) if (!x.n && x.left + (Math.max(0, now - x.t) * this.rate) / 1000 >= this.burst) this.at.delete(ip); }
  get size() { return this.at.size; }
}
/** The seats that are on chain, by their address: the whole list now and then, new ones also by news. It only opens a way in: who is not in it is treated as without a list, but for the tenth of the budget that is held for the others (`SeatBudget`). At most `most`: who was in it stays */
export class Listed {
  private at = new Set<string>(); private news = new Set<string>(); /** the news of the time before the read that is asked for now: a node that lags does not have them yet */ private before = new Set<string>();
  constructor(private most = 20_000) {}
  has(id: string) { return this.at.has(id); }
  /** is this what a seat begins with? An account that is not opened yet has no mark */
  static seat(b: Buffer) { return b.length >= 6 && b.readUInt32LE(0) === ord.SEAT_MAGIC && b[5] === 1; }
  add(id: string) { if (this.news.size < this.most) this.news.add(id); if (this.at.size < this.most) this.at.add(id); }
  /** the node says that there is no such seat: it was closed, and a closed one brings no news. Else it would stay until the next read, and whoever names it would ask again and again as one that is in the list */
  drop(id: string) { this.at.delete(id); this.news.delete(id); this.before.delete(id); }
  /** the whole list is asked for now. Its answer replaces the old one: what is gone goes, and what the news brought meanwhile, or since the read before, stays. True: there were more than it holds */
  reading() { this.before = this.news; this.news = new Set(); return (ids: readonly string[]) => { const next = new Set<string>(), add = (id: string) => { if (next.size < this.most) next.add(id); }; for (const id of ids) if (this.at.has(id)) add(id); this.before.forEach(add); this.news.forEach(add); ids.forEach(add); this.at = next; return ids.length > this.most; }; }
  get size() { return this.at.size; }
}
/** A budget of new seats, `most` at once and `rate` a second. While there is a list of seats a tenth of it is held for who is in the list; what of that is not needed goes back to all. Never more for the node than the budget */
export class SeatBudget {
  private left: number; private held = 0; private at?: number;
  constructor(private most: number, private rate: number) { this.left = most; }
  /** `has`: the seat is in the list, and may draw on what is held for those. `list`: there is one */
  may(now: number, has: boolean, list: boolean) {
    const part = list ? 0.1 : 0, add = (Math.max(0, now - (this.at ?? now)) * this.rate) / 1000, held = this.held + add * part; this.at = now;
    this.held = Math.min(this.most * part, held); this.left = Math.min(this.most * (1 - part), this.left + add * (1 - part) + Math.max(0, held - this.held));
    if (this.left >= 1) this.left--; else if (has && this.held >= 1) this.held--; else return false;
    return true;
  }
}
/** Who gets this server's signature first and has a whole fill in its hand: it can hold it back to see where the price goes. After more than `most` requests
 *  in an hour that it did not answer in time, if that is more than one in five (one in fifty for an order that the third server has no price for), it is
 *  asked only if no better one is connected. */
export class Partners {
  private v = new Map<number, { at: number; lost: boolean }[]>();
  constructor(private most = 5, private span = 3_600_000) {}
  note(i: number, lost: boolean, now: number) { this.v.set(i, [...(this.v.get(i) ?? []).filter((x) => now - x.at < this.span).slice(-999), { at: now, lost }]); }
  may(i: number, now: number, oneIn = 5) { const v = (this.v.get(i) ?? []).filter((x) => now - x.at < this.span), n = v.filter((x) => x.lost).length; return n <= this.most || n * oneIn <= v.length; }
  /** whom to ask now. `told`: who has told a price for the order; `up`: the others that are connected. The trader decides whom he sends an order to, and
   *  so who has a price first: a good server without a price is waited for, it has the order from us. */
  of(told: number[], up: number[], now: number) { const one = up.some((i) => !told.includes(i)) ? 50 : 5, good = [...new Set([...told, ...up])].filter((i) => this.may(i, now, one)); return good.length ? told.filter((i) => good.includes(i)) : told; }
}
/** The words of another server that cost the trader something and break no rule: a price more than 0.05 % from ours, or for an opening a limit under nine tenths of ours (the fee for a crowded side is counted from it). One
 *  such order can be chance, so it is no reason to refuse; but somebody better comes first. */
export const off = (mine: { px: bigint; cap: bigint }, px: bigint, cap: bigint, opening: boolean) => (px > mine.px ? px - mine.px : mine.px - px) * 10_000n > mine.px * 5n || (opening && cap * 10n < mine.cap * 9n);
/** Always a little, always against the trader: honest servers hear the same prices, so half of the time the one is higher and half of the time the other. `note`: how much worse for the trader its price was than ours (bps).
 *  Ten orders of a day are enough: a bad server can divide its orders between the two others, and a quiet market has few. A wrong guess costs nothing, it only decides who is asked first. */
export class Leaning {
  private v = new Map<number, { at: number; bps: number }[]>();
  constructor(private least = 10, private most = 2, private span = 86_400_000) {}
  note(i: number, bps: number, now: number) { this.v.set(i, [...(this.v.get(i) ?? []).filter((x) => now - x.at < this.span).slice(-199), { at: now, bps }]); }
  is(i: number, now: number) { const v = (this.v.get(i) ?? []).filter((x) => now - x.at < this.span).map((x) => x.bps).sort((x, y) => x - y); return v.length >= this.least && v[(v.length - 1) >> 1] > this.most; }
}
/** What a server says with its price: the slot in which it came and the pool's limit there. */
export type Words = { seen: bigint; cap: bigint };
/** the next slots may take so much longer than the last ones (30 Dec 2026, 8 min of mainnet: 99 of 100 times less than 1.2, 1.39 at most) */ export const STRETCH = 1.25;
/**
 * The slot that stands for "seen" in a fill whose price was made at `at` and which may land until `land` ms after that. The program refuses a fill later than FRESH_SLOTS after that slot (1046), so it is counted back from the last slot in
 * which the fill may land: slots measured at 600 ms make the time no longer, and nobody's promise is needed. Never a slot that has not come. undefined: it can not land in time, or nobody knows how long a slot takes
 */
export function seenFor(at: number, land: number, now: number, slot: bigint, slotMs: number | undefined): bigint | undefined {
  if (!slotMs || !Number.isFinite(at)) return; const left = Math.floor((at + land - now) / (slotMs * STRETCH)); if (left < 2) return; const seen = slot + BigInt(left) - ord.FRESH_SLOTS; return seen < slot ? seen : slot;
}
/** The same for what only makes a position smaller: it has the slots up to `land`, six at least; when fewer than two are left, or nobody knows how long a slot takes, it has the usual ten. Nobody is kept in a position by this rule */
export const closeSeen = (seen: bigint | undefined, slot: bigint) => (seen === undefined ? slot : seen < slot - 4n ? slot - 4n : seen);
/** An opening may not land after `until`, the last slot in which the owner's own close on the chain still takes the robots' price (`until` in a price line): whatever fails, opening stops before closing. The program refuses it by the slot too */
export const untilOf = (seen: bigint, until: bigint | undefined) => (until === undefined || seen + ord.FRESH_SLOTS <= until ? seen : until - ord.FRESH_SLOTS);
/** s: PoolOrders.lean, `FRESH_TIME` */ const FRESH_TIME = 20;
/** s: after a halt the slots say nothing, so the time in the fill is counted back as well: the program refuses it FRESH_TIME s after that by the chain's own clock, which is `chain` ms ahead of ours (mostly behind: under 0). It moves in whole
 *  seconds and not evenly, so with 2 s to spare */
export const timeFor = (at: number, land: number, chain: number) => Math.ceil((at + land + 2_000 + chain) / 1000) - FRESH_TIME;
/** may the other one's time stand? Its price may be some seconds older than ours, not newer by more than 2 */ export const timeFits = (theirs: number, ours: number) => theirs <= ours + 2 && theirs >= ours - 6;
/** What both signers can stand behind: the older of the two slots and the smaller limit, so an honest one never has to refuse a fill for them. Nothing if the
 *  other one's words would only spoil the fill (too old to land, or less than half of our limit). */
export function terms(o: ord.Order, mine: Words, other: Words, slot: bigint, /** does it open anything? */ opens_ = !o.reduceOnly): Words | undefined {
  const older = other.seen < mine.seen ? other.seen : mine.seen, seen = older > o.madeSlot ? older : o.madeSlot, cap = other.cap < mine.cap ? other.cap : mine.cap;
  return seen + ord.FRESH_SLOTS >= slot + 2n && (!opens_ || cap * 2n >= mine.cap) ? { seen, cap } : undefined; // (the limit is for openings: a close asks a server without one too, as `coSign` does)
}
/** how far the prices of two servers may be apart (bps): what our pusher sets say (`bandBps`), and the program refuses more */
export const SERVER_GAP = 50n;
/** `landMs` in the market's line. What is no time lets no opening land */ export const landOf = (x: { landMs?: unknown }): number | undefined => (x.landMs === undefined ? undefined : Number.isFinite(x.landMs) && (x.landMs as number) > 0 ? (x.landMs as number) : 0);
/** `closeGapBps` in the market's line: what the chain's own set allows. In a fast minute two honest prices are farther apart than an opening may have, and the robots go on with theirs: whoever wants out must not wait for that. The program takes the price that is worse for the seat */
export const closeGapOf = (x: { closeGapBps?: unknown }): bigint | undefined => (Number.isInteger(x.closeGapBps) && (x.closeGapBps as number) > 0 && (x.closeGapBps as number) <= 1000 ? BigInt(x.closeGapBps as number) : undefined);
/** `pos`: contracts that the seat holds now (long > 0) */
export const idle = (o: ord.Order, pos: bigint): No | undefined => (o.reduceOnly && (pos === 0n || pos > 0n === o.buys) ? new No("flat", "there is no position that this order would close") : undefined);
/** does it open anything? What only makes a position smaller does not, also without `reduceOnly` */
export const opens = (o: ord.Order, pos: bigint) => !(o.reduceOnly || (pos !== 0n && pos > 0n !== o.buys && o.qty <= (pos < 0n ? -pos : pos)));
/** A fill that the chain would refuse for certain is not signed: then the order's number is free at once. `pos`: contracts that the seat holds now (long > 0).
 *  `closeBand`: how far the prices may be apart for what only makes the position smaller. */
export function check(o: ord.Order, mark: bigint, prices: bigint[], pos: bigint, closeBand = SERVER_GAP): No | undefined {
  const all = [mark, ...prices], base = all.reduce((x, y) => ((o.buys ? y > x : y < x) ? y : x)), against = pos !== 0n && pos > 0n !== o.buys, held = pos < 0n ? -pos : pos, /** also an order that turns the position: the program holds it to the rules of an opening */ opens = !o.reduceOnly && (!against || o.qty > held), d = (mark * ord.ORDER_GAP) / 10_000n;
  const lo = prices.reduce((x, y) => (y < x ? y : x)), hi = prices.reduce((x, y) => (y > x ? y : x));
  { const e = idle(o, pos); if (e) return e; }
  if ((hi - lo) * 10_000n > lo * (opens ? SERVER_GAP : closeBand)) return new No("far", "the prices of the servers are too far apart: try again");
  if (opens && prices.some((p) => p > mark + d || mark > p + d)) return new No("far", "the price has moved more than the market has followed yet: openings wait, closing works");
  if (o.buys ? base > o.worst : base < o.worst) return new No("worst", "the price has passed the worst price of the order");
}
/** Openings from `min` (1e-6 USD) on. Closing a part from a fifth of that on, because each fill costs the servers money; closing all of it always. */
export function big(o: ord.Order, px: bigint, pos: bigint, min: bigint): No | undefined {
  const usd = (o.qty * px) / 1_000_000n, held = pos < 0n ? -pos : pos;
  if (!o.reduceOnly) return usd < min ? new No("small", `openings from ${min} (1e-6 USD)`) : undefined;
  if (o.qty < held && usd < min / 5n) return new No("small", `closing a part from ${min / 5n} (1e-6 USD), or all of it`);
}
/**
 * Whose is it when the chain refuses a fill of ours? One row for each number; the waits follow from this table and from nothing else. `seat`: something in the trader's seat, which only the trader can change after the price is known: it counts
 * (`Waits`). `pool`, `chain` (price, mark, slot), `servers`: it never counts. `look`: the number alone does not say it, `byTrader` in server.ts does. `free`: it does not even count as a refused fill (`costly`).
 */
export type Whose = "seat" | "pool" | "chain" | "servers" | "look";
export const REFUSED: Readonly<Record<number, { whose: Whose; free?: true; why: string }>> = {
  107: { whose: "look", why: "too little margin (Core): the seat's if the seat, as it was when we took the order, could have paid at every mark since then, and the pool too" },
  108: { whose: "look", why: "too little money (Core): the same" },
  1025: { whose: "look", why: "more leverage than the pool allows: the same" },
  1041: { whose: "seat", why: "no seat of this pool any more, or another portfolio: only its owner closes a seat" },
  1044: { whose: "seat", why: "the key may no longer trade: only the owner takes it away or lets it run out" },
  1042: { whose: "look", free: true, why: "a wish to close is open: the seat's if the owner wrote it, not if the pool closes the seat (op 21, by anybody)" },
  1045: { whose: "look", free: true, why: "the number is used: the seat's if no fill of ours with this number has landed; else that one was faster, or a block was dropped" },
  1023: { whose: "pool", why: "there is no position to make smaller: a close by the pool or for the margin came first; the owner's own way takes 12 slots and says 1042 meanwhile" },
  1024: { whose: "pool", why: "the side is full" }, 1026: { whose: "pool", why: "too young" }, 1031: { whose: "pool", why: "the pool has no room" }, 1034: { whose: "chain", why: "the feed is halted, paused or old" }, 1035: { whose: "pool", why: "the pool's own cover" },
  1057: { whose: "pool", why: "the end of a locked pool has come (docs/creator-lock.md): nobody opens, anybody closes" }, 1051: { whose: "pool", why: "over the limit of a side; the servers' own affair if the leader named a lower one than ours" }, 101: { whose: "pool", why: "the market winds down" }, 114: { whose: "pool", why: "Core's limit on a side" },
  106: { whose: "chain", why: "the mark is old" }, 130: { whose: "chain", why: "the price is outside Core's band around the mark" }, 1046: { whose: "chain", why: "too late or too early: the order's slots are signed before there is a price" },
  1049: { whose: "chain", why: "the mark has passed the order's worst price, which is signed before there is a price" }, 1050: { whose: "chain", why: "the mark is too far from a price" },
  122: { whose: "servers", free: true, why: "a refresh too few or too many: somebody's fill came between" }, 1043: { whose: "servers", why: "not an order: we check that first" }, 1047: { whose: "servers", why: "a price key" }, 1048: { whose: "servers", why: "our prices are apart" },
};
/** too little money, too much leverage */ export const MONEY = new Set<number>([107, 108, 1025]);
/** Core: a portfolio in the transaction was not refreshed, or refreshed for a market where it holds nothing */
export const STALE = 122;
/** errors that whoever leads a fill can bring about: a limit that is too low, an old slot. Not `STALE`: the second signer has seen the same positions (`coSign`), so somebody's fill came between. A trader can do that with a few seats in a quiet
 *  market: one closes the pool's only position, the others open at the same moment. It counted against the server that led them, and shut it out of all markets for an hour (e2e/rw/orders-servers.ts, flat-pool) */
export const LEADERS_DOING = new Set<number>([ord.OERR.full, ord.OERR.expired]);
/** why a second signer says no when the two servers do not see the same positions: the leader looks again, then asks again */
export const UNLIKE = "sign: the positions seen here are others";

/** The transaction. Both signers build it for themselves, so nothing but numbers travels between them. */
export function fillTx(m: Market, keys: PublicKey[], s: Signed, f: Fill): VersionedTransaction {
  const qs = [{ keyIdx: f.a, key: keys[f.a], price: f.pa }, { keyIdx: f.b, key: keys[f.b], price: f.pb }].sort((x, y) => x.keyIdx - y.keyIdx), p = m.pool;
  const fresh = (portfolio: PublicKey) => ord.fresh(p, portfolio);
  const ixs: TransactionInstruction[] = [ord.orderIx(s.key, s.sig, s.o), ComputeBudgetProgram.setComputeUnitLimit({ units: 60_000 }), ...(f.refreshTrader ? [fresh(s.portfolio)] : []), ...(f.refreshPool ? [fresh(p.lpPortfolio)] : []),
    ord.fastFill(p, { seat: s.o.seat, portfolio: s.portfolio, relayCfg: m.relayCfg, relayRoot: m.relayRoot, pusherSet: m.pusherSet, source: m.source, quotes: qs, capUsd: f.cap, seenSlot: f.seen, time: f.time })];
  return new VersionedTransaction(new TransactionMessage({ payerKey: keys[f.a], recentBlockhash: f.blockhash, instructions: ixs }).compileToLegacyMessage());
}

/** What a server says to another one when it connects: it signs the other one's fresh number with its price key. No transaction begins like this. */
export const greeting = (from: number, to: number, nonce: string) => Buffer.from(`PLPEER1/${from}/${to}/${nonce}`);

/** the clocks of two servers may differ by so many seconds */
export const TIME_OFF = 5;
/** from here on it is said, while they still sign; at start a server more than `TIME_START` s from a quorum of the others, or more than `TIME_CHAIN_START` s behind the chain without one, does not start */
export const TIME_ALARM = 2, TIME_START = 4, TIME_CHAIN_START = 10;
/** True when a quorum of the other servers agree with each other (within `TIME_ALARM`) and all differ from this server by more than `limit` s in the same direction.
 *  Because agreeing peers must lie within `TIME_ALARM <= limit`, at most one of three servers (and never a quorum) can ever be refused at start. */
export function clockSkewedFromPeers(clocks: (number | null)[], total = clocks.length, limit = TIME_START): { bad: boolean; dir: -1 | 0 | 1; peers: number[] } {
  const quorum = Math.ceil(total / 2), seen = clocks.filter((x): x is number => x !== null && Number.isFinite(x));
  if (seen.length < quorum) return { bad: false, dir: 0, peers: seen };
  for (const dir of [1, -1] as const) {
    const side = seen.filter((x) => dir * x > limit).sort((a, b) => a - b);
    for (let i = 0; i + quorum <= side.length; i++) if (side[i + quorum - 1] - side[i] <= TIME_ALARM) return { bad: true, dir, peers: side.slice(i, i + quorum) };
  }
  return { bad: false, dir: 0, peers: seen };
}
/** True when a quorum of the other servers are within `tol` s of this server's clock. */
export function clockMatchesPeers(clocks: (number | null)[], total = clocks.length, tol = TIME_ALARM): boolean {
  const quorum = Math.ceil(total / 2);
  return clocks.filter((x): x is number => x !== null && Number.isFinite(x) && Math.abs(x) <= tol).length >= quorum;
}
/** Startup clock check: refuses only if a quorum of running peers agree and are > `TIME_START` s off in the same direction, or (without an agreeing quorum) this machine is > `TIME_CHAIN_START` s behind the chain's clock. */
export function startClockProblem(clocks: (number | null)[], total: number, chainBehindSec: number | null): string | null {
  const p = clockSkewedFromPeers(clocks, total);
  if (p.bad) { const mid = p.peers[Math.floor(p.peers.length / 2)]; return `the clock of this machine is ${Math.abs(mid).toFixed(1)} s ${p.dir > 0 ? "behind" : "ahead of"} ${p.peers.length} other servers (${p.peers.join(", ")} s): set it (chrony, timesyncd)`; }
  if (chainBehindSec !== null && Number.isFinite(chainBehindSec) && chainBehindSec > TIME_CHAIN_START && !clockMatchesPeers(clocks, total)) return `the clock of this machine is ${Math.round(chainBehindSec)} s behind the chain's: set it (chrony, timesyncd)`;
  return null;
}
/** Rule 3: the whole fill with the second signer's signature, or an error. The leader has signed it before (`first`), so the second signer can send it itself:
 *  nobody gets a signature here that they could keep in their hand. `mark` and `pos` as this server sees them. */
export function coSign(me: { /** the order as the other one has it: the trader may have signed the same order twice, with two signatures */ s?: Signed;  idx: number; now: number; key: Keypair; keys: PublicKey[]; m: Market; cap: bigint; slot: bigint; /** `timeFor` of this server's own price; undefined: the time is that of the clock */ time?: number; /** of the last price line (`untilOf`) */ until?: bigint; mark: bigint; pos: bigint; /** who holds something in this market, as this server sees it */ holds: { trader: boolean; pool: boolean } }, a: Answers, id: string, f: Fill, first: Uint8Array): VersionedTransaction {
  const e = a.get(id); if (!e || e.px === undefined) throw new Error("sign: no price for this order here");
  if (f.b !== me.idx || f.a === f.b || !me.keys[f.a]) throw new Error("sign: not for this server");
  if (f.pb !== e.px) throw new Error("sign: not the price given here"); if (tooOld(e.pxAt, me.now, me.m.oldest)) throw new Error("sign: the price has grown too old");
  if (f.cap > me.cap) throw new Error("sign: over the limit seen here");
  if (!f.cap && opens(e.s.o, me.pos)) throw new Error("sign: no openings now"); // (the feed has said 0 since the order came)
  // the leader's own words must not spoil the fill either: the same bound as in `terms`, and nothing that the chain is sure to refuse
  if (opens(e.s.o, me.pos) && f.cap * 2n < me.cap) throw new Error("sign: far under the limit seen here"); if (f.refreshTrader !== me.holds.trader || f.refreshPool !== me.holds.pool) throw new Error(UNLIKE);
  // a price is good for `FRESH_SLOTS` from the slot in which it came, not from the slot in which somebody asks: else he could wait and choose
  const strict = me.m.land !== undefined && opens(e.s.o, me.pos); if (strict && !e.strict) throw new Error("sign: slot"); // (it was a close when its price came)
  if (f.seen > e.pxSlot + (strict ? 0n : 2n) || f.seen + ord.FRESH_SLOTS < me.slot + 1n || f.seen < e.s.o.madeSlot || (opens(e.s.o, me.pos) && untilOf(f.seen, me.until) !== f.seen)) throw new Error("sign: slot");
  if (!Number.isInteger(f.time) || (strict ? me.time === undefined || !timeFits(f.time, me.time) : Math.abs(f.time - me.now / 1000) > TIME_OFF)) throw new Error("sign: time");
  const no = check(e.s.o, me.mark, [f.pa, f.pb], me.pos, me.m.closeGap); if (no) throw new Error(`sign: ${no.message}`);
  const tx = fillTx(me.m, me.keys, me.s && same(me.s, e.s) ? me.s : e.s, f), msg = tx.message.serialize(); if (!signedBy(first, msg, me.keys[f.a].toBytes())) throw new Error("sign: the leader has not signed it");
  a.sign(id, { msg, lead: me.keys[f.a], seen: f.seen, at: me.now }); tx.sign([me.key]); tx.addSignature(me.keys[f.a], first); return tx;
}
/** the signature of one of the signers in a transaction */
export const sigOf = (tx: VersionedTransaction, k: PublicKey) => tx.signatures[tx.message.staticAccountKeys.findIndex((x) => x.equals(k))];
