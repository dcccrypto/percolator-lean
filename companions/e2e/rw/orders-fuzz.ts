/**
 * Random life of 2 or 3 pools that open only by priced orders, against a second model written from IFACE.md and the rules of the task, not from the program.
 * The model keeps for every seat: the next order number, the keys with their ends, state, wish, position and the average entry price (and the cash of all
 * fills). For every call it says "must land" or "must be refused" (with the codes IFACE.md names). Where Core's margin rules decide, it does not predict.
 * After Core's op 12 has closed a portfolio that lost all its money, the pool-holds-the-other-side check is off for that market, and a seat that is
 * still owed an unpaid gain there may stay open (Core refuses its CloseSeat, 119).
 * Resting orders (limit, stop loss, take profit) have a number of their own out of 64 (restBase, one bit each in restUsed), may wait long, and any order may
 * carry a trigger that every signed price has to reach. They are signed into a list, tried later (some must land, some must not) and cancelled at random.
 * Pools of a user's market keep a loss book (the model keeps its own, from its own positions and marks) that limits openings (1024) and lets anybody close
 * winners (op 21). Openings stop while the relay is halted, the feed paused or the Pyth source retired (1034); the feed's own cap counts too (1051).
 * In phases the outside price of a user's market runs far one way while a rich seat fills the room.
 * Env: SEED (1), RUNS (4), STEPS (220); LIE=1 (price rule off by one), 2 (numbers may repeat), 3 (key ends ignored), 4 (cancelled orders may still fill),
 * 5 (loss book ignored) must fail; TRACE=1 prints the Core decisions.
 */
import { Ed25519Program, Keypair, PublicKey } from "@solana/web3.js";
// @ts-ignore a directory chosen by run.sh
import { OrderWorld, MAX, NO_CAP, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { check, finish, events, U, TOKEN } from "@litesvm/world.js";
import * as ord from "../../client/orders.js";
import * as rc from "../../client/risk.js";
import * as PF from "../../client/pushfeed.js";
import * as fr from "../../client/feedrelay.js";
import * as core from "../../core2/index.js";

const SEED = Number(process.env.SEED ?? 1), RUNS = Number(process.env.RUNS ?? 4), STEPS = Number(process.env.STEPS ?? 220), LIE = Number(process.env.LIE ?? 0), ONLYRUN = process.env.ONLYRUN;
let seed = 0n; const rnd = (n: number) => { seed = (seed * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n); return Number((seed >> 33n) % BigInt(n)); };
const pick = <T>(x: T[]): T => x[rnd(x.length)], abs = (x: bigint) => (x < 0n ? -x : x), min = (a: bigint, b: bigint) => (a < b ? a : b), max = (a: bigint, b: bigint) => (a > b ? a : b);

// Core's own refusals (margin, leverage, money, its band around the mark): the codes are Core's, below our programs' 1000, plus 1025 ("as today").
// 103 bad params (a takeover against a position of the other side), 106 no young mark, 107 margin, 108 money, 114 market's OI limit, 116 position healthy, 130 price too far from the mark.
const coreCode = (c: any) => [103, 106, 107, 108, 114, 116, 130, 1025].includes(c);
const counts: Record<string, [number, number]> = {}, core_: Record<string, number> = {}, refusedBy: Record<string, number> = {};
const bad: string[] = []; const seen: Record<string, number> = {};
let fills = 0, landedFills = 0, undecided = 0, takeovers = 0, winnersClosed = 0, noRoom = 0, lossChecks = 0, lost = 0, waiting = 0, cuts = 0, outSeats = 0, totalSteps = 0, runsDone = 0, broke = 0;
const note = (k: string) => { seen[k] = (seen[k] ?? 0) + 1; };
class Disagree extends Error {}

type MSeat = { s: Seat; w: number; m: number; name: string; seq: bigint; used: Set<bigint>; keys: ({ kp: Keypair; end: bigint } | null)[]; wish: null | { qty: bigint; worst: bigint; slot: bigint; time: bigint };
  pos: bigint; entry: bigint; cash: bigint; dep: bigint; out: bigint; taken: boolean; old: Keypair[]; open: boolean;
  /** resting numbers: where the 64 begin, the bits of those that are over; cancelled: those that a cancel ended; gone: every one ever filled or cancelled */ rbase: bigint; rused: bigint; cancelled: Set<bigint>; gone: Set<bigint> };
type Mkt = { p: GPool; user: boolean; spread: bigint; truth: bigint; /** the loss book as of the last look */ loss: bigint; seenMark: bigint; seenSlot: bigint; /** openings are stopped */ stopped: string; feedCap: bigint };
const DAY = 216_000n, max0 = (v: bigint) => (v > 0n ? v : 0n);
type Intent = { seq: bigint; signer: Keypair; qty: bigint; worst: bigint | null; buys: boolean; ro: boolean; made: bigint; last: bigint; seen: bigint; px: bigint[]; idx: number[]; keys: Keypair[]; set: PublicKey; cap: bigint; orderSeat: PublicKey; ixSigned?: any; rest?: boolean; trigger?: bigint; above?: boolean; /** a flag that does not exist is set in the signed bytes */ flag16?: boolean };
const REST0 = 1n << 63n, FULL = (1n << 64n) - 1n;
const isFree = (x: MSeat, n: bigint) => n >= x.rbase && n < x.rbase + 64n && !((x.rused >> (n - x.rbase)) & 1n);

function world(run: number) {
  seed = BigInt(SEED) * 1_000_003n + BigInt(run) * 7919n + 17n; for (let i = 0; i < 5; i++) rnd(2);
  const W = new OrderWorld(), nm = 2 + rnd(2), mk: Mkt[] = [];
  const kinds = nm === 2 ? (rnd(2) ? [false, true] : [true, false]) : [false, true, rnd(2) === 0];
  for (const user of kinds) {
    const spread = BigInt(user ? pick([100, 100, 120, 200]) : pick([20, 20, 25, 30, 60, 100])), money = BigInt(5_000 + rnd(45_000)) * U;
    const p: GPool = user ? W.user(money, { fundingCfg: 0n }, { spreadBps: spread }) : W.pyth(money, { maxMoveBps: 40n, fundingCfg: 0n }, { spreadBps: spread });
    mk.push({ p, user, spread, truth: 100n * U, loss: 0n, seenMark: 0n, seenSlot: 0n, stopped: "", feedCap: user ? PF.parseFeed(W.data(p.src.key)).capUsd : NO_CAP });
  }
  const otherSet = W.newSet(W.pushers), stranger = Keypair.generate(); W.lamports(stranger.publicKey, 1_000_000_000);
  const live = [true, true, true], wallets = Array.from({ length: 3 + rnd(3) }, () => Keypair.generate()), /** markets where Core closed a broke position: what is left of its book is Core's */ cut = new Set<number>(), seats: MSeat[] = [], replays: { x: MSeat; q: Intent }[] = [];

  const sit = (w: number, m: number) => {
    const money = BigInt(pick([60, 200, 1_000, 3_000, 20_000])) * U, s: Seat = W.sit(mk[m].p, money, 30_000n * U, wallets[w]);
    return { s, w, m, name: `w${w}m${m}`, seq: s.first, used: new Set<bigint>(), keys: [{ kp: s.key, end: MAX }, null, null, null], wish: null, pos: 0n, entry: 0n, cash: 0n, dep: money, out: 0n, taken: false, old: [], open: true, rbase: s.first + REST0, rused: 0n, cancelled: new Set<bigint>(), gone: new Set<bigint>() } as MSeat;
  };
  wallets.forEach((_, w) => { const skip = nm === 3 && rnd(3) === 0 ? rnd(3) : -1; for (let m = 0; m < nm; m++) if (m !== skip) seats.push(sit(w, m)); });

  let step = 0, where = "";
  const fail = (what: string): never => { throw new Disagree(`seed ${SEED} run ${run} step ${step} ${where}: ${what}`); };
  const open = () => seats.filter((x) => x.open), M = (x: MSeat) => mk[x.m], mark = (m: number) => W.markOf(mk[m].p) as bigint;
  const recKey = (x: MSeat) => rc.deriveTakerRec(W.rc, M(x).p.rcfg, x.s.pfl)[0];
  const image = (k: PublicKey) => { const a = W.get(k); return a ? `${a.owner.toBase58()} ${a.lamports} ${a.data.toString("base64")}` : "none"; };
  const tracked = () => { const o: { id: string; k: PublicKey; seat?: MSeat; mkt?: number }[] = [{ id: "vault", k: W.vault }];
    mk.forEach((q, m) => o.push({ id: `market${m}`, k: q.p.l.market.publicKey, mkt: m }, { id: `pool${m}`, k: q.p.lp, mkt: m }, { id: `rcfg${m}`, k: q.p.rcfg, mkt: m }));
    for (const x of open()) o.push({ id: `${x.name}.seat`, k: x.s.seat, seat: x }, { id: `${x.name}.portfolio`, k: x.s.pfl, seat: x }, { id: `${x.name}.record`, k: recKey(x), seat: x }, { id: `${x.name}.token`, k: x.s.tok, seat: x });
    return o; };
  const snap = () => tracked().map((t) => ({ ...t, was: image(t.k), data: t.id.endsWith(".seat") ? Buffer.from(W.data(t.k)) : undefined }));

  /** the seat account must be the old one with exactly the fields of the model written into it */
  const seatBytes = (x: MSeat, old: Buffer) => {
    const now = W.data(x.s.seat), want = Buffer.from(old); want.writeBigUInt64LE(x.seq, 8); want[6] = x.wish ? 1 : 0; want.writeBigUInt64LE(x.rbase, 304); want.writeBigUInt64LE(x.rused, 312);
    if (x.wish) { want.writeBigUInt64LE(x.wish.qty, 112); want.writeBigUInt64LE(x.wish.worst, 120); want.writeBigUInt64LE(x.wish.slot, 128); want.writeBigUInt64LE(x.wish.time, 136); }
    else now.copy(want, 112, 112, 144); // what stays of an ended wish says nothing
    x.keys.forEach((k, i) => { const at = 144 + 40 * i; if (k) { k.kp.publicKey.toBuffer().copy(want, at); want.writeBigUInt64LE(k.end, at + 32); } else { want.fill(0, at, at + 32); now.copy(want, at + 32, at + 32, at + 40); } });
    if (!now.equals(want)) { const d = [...now.keys()].filter((i) => now[i] !== want[i]); fail(`seat ${x.name}: bytes ${d[0]}..${d[d.length - 1]} differ from the model (chain number ${now.readBigUInt64LE(8)}, model ${x.seq}, state ${now[6]})`); }
    if (x.seq < old.readBigUInt64LE(8)) fail(`seat ${x.name}: its number went back`);
  };
  /** checks 2, 3, 4, 7 and the positions; `inv` are the seats of the call */
  const after = (before: ReturnType<typeof snap>, ok: boolean, inv: MSeat[]) => {
    for (const t of before) {
      if (!ok) { if (image(t.k) !== t.was) fail(`a refused call changed ${t.id}`); continue; }
      if (t.seat && !t.seat.open) continue;
      if (t.seat && !inv.includes(t.seat) && image(t.k) !== t.was) fail(`${t.id} changed, but the call was not about it`);
      if (t.data && t.seat) seatBytes(t.seat, t.data);
      if (t.mkt !== undefined && inv.length && t.mkt !== inv[0].m && image(t.k) !== t.was) fail(`${t.id} changed by a call in another market`);
    }
    mk.forEach((q, m) => {
      let longs = 0n, shorts = 0n, recL = 0n, recS = 0n, posL = 0n, posS = 0n, sum = 0n;
      for (const x of open().filter((y) => y.m === m)) {
        const z = W.size(q.p, x.s) as bigint; if (z !== x.pos) fail(`seat ${x.name}: position ${z}, the model ${x.pos}`); sum += z; if (z > 0n) posL += z; else posS -= z;
        const r = W.get(recKey(x)) ? (W.recOf(q.p, x.s.pfl) as bigint) : 0n; if (r > 0n) recL += r; else recS -= r;
      }
      const lp = W.size(q.p, { pfl: q.p.lp }) as bigint; longs = posL + (lp > 0n ? lp : 0n); shorts = posS + (lp < 0n ? -lp : 0n);
      if (cut.has(m)) return;
      if (lp !== -sum) fail(`market ${m}: the pool holds ${lp}, the seats ${sum}`);
      if (W.of(q.p.l.market.publicKey, "oiLong") !== longs || longs !== shorts) fail(`market ${m}: open interest ${W.of(q.p.l.market.publicKey, "oiLong")}, longs ${longs}, shorts ${shorts}`);
      if (recL > posL || recS > posS) fail(`market ${m}: records ${recL}/${recS} above the positions ${posL}/${posS}`);
    });
  };
  const count = (kind: string, ok: boolean) => { (counts[kind] ??= [0, 0])[ok ? 0 : 1]++; };
  /** `no`: the rules that the call breaks, each with the codes allowed for it (null = any). Returns whether it landed. */
  const judge = (kind: string, s: any, no: { why: string; code: number | null }[], mayCore: boolean, detail = "") => {
    count(kind, s.ok);
    // the cap is looked at after the trade: Core may refuse the trade before that
    if (no.length && !s.ok && no.every((n) => n.why === "cap" || n.why === "room") && (coreCode(s.code) || (no.some((n) => n.why === "room") && (s.code === 1031 || s.code === 1035)))) { core_[`${kind}:${s.code}:over-the-cap`] = (core_[`${kind}:${s.code}:over-the-cap`] ?? 0) + 1; }
    else if (no.length) {
      if (s.ok) fail(`${kind} LANDED, the model refuses it: ${no.map((n) => n.why).join(", ")} ${detail}`);
      if (!no.some((n) => n.code === null || n.code === s.code)) fail(`${kind} refused with ${s.code}, the model expects ${no.map((n) => `${n.code} (${n.why})`).join(" or ")} ${detail}\n     ${s.logs.slice(-5).join("\n     ")}`);
      for (const n of no) refusedBy[`${kind}:${n.why}`] = (refusedBy[`${kind}:${n.why}`] ?? 0) + 1;
    } else if (!s.ok) {
      if (!mayCore || !coreCode(s.code)) fail(`${kind} refused with ${s.code}, the model says it lands ${detail}\n     ${s.logs.slice(-6).join("\n     ")}`);
      core_[`${kind}:${s.code}`] = (core_[`${kind}:${s.code}`] ?? 0) + 1; if (process.env.TRACE) console.log(`core ${s.code} ${kind} ${where} ${detail}`);
    }
    return s.ok as boolean;
  };
  const isLive = (x: MSeat, k: PublicKey) => k.equals(x.s.kp.publicKey) || x.keys.some((y) => y && y.kp.publicKey.equals(k) && (LIE === 3 || W.slot <= y.end));
  const bump = (x: MSeat) => { if (x.used.has(x.seq)) fail(`seat ${x.name}: number ${x.seq} used twice`); x.used.add(x.seq); x.seq++; };
  const trade = (x: MSeat, dq: bigint, px: bigint) => {
    const z = x.pos + dq; if (x.pos === 0n || (x.pos > 0n) === (dq > 0n)) x.entry = (x.entry * abs(x.pos) + px * abs(dq)) / abs(z || 1n); else if (abs(dq) > abs(x.pos)) x.entry = px;
    x.pos = z; x.cash -= (dq * px) / U;
  };

  // ---- the loss book of a user's pool: the model's own, from its positions and the marks ----
  const poolPos = (m: number) => -open().filter((y) => y.m === m).reduce((a, y) => a + y.pos, 0n);
  /** the pool's settled money; the caller has refreshed it */
  const poolMoney = (m: number) => { const c = core.parsePortfolio(W.data(mk[m].p.lp)); return (c.capital + c.totalLockedMm) as bigint; };
  /** the loss as a look of now would book it, before a trade changes the pool's position */
  const look = (m: number, E: bigint) => {
    if (LIE === 5) return 0n; const q = mk[m], fade = ((E / 10n) * min(W.slot - q.seenSlot, DAY)) / DAY, was = max0(q.loss - fade), gone = poolPos(m) * (q.seenMark - mark(m));
    return gone > 0n ? was + (gone + U - 1n) / U : max0(was - -gone / U);
  };
  const keep = (m: number, loss: bigint) => { const q = mk[m]; q.loss = loss; q.seenMark = mark(m); q.seenSlot = W.slot; };
  const sameBook = (m: number, detail: string) => {
    if (!mk[m].user || cut.has(m) || LIE === 5) return; const chain = W.data(mk[m].p.rcfg).readBigUInt64LE(392) as bigint; lossChecks++;
    if (abs(chain - mk[m].loss) > 3n) fail(`market ${m}: the pool's book says loss ${chain}, the model ${mk[m].loss} ${detail}`);
  };

  // ---- time and prices ----
  let ticked = 0n;
  const tick = (slots: number, which: Mkt[] = mk) => {
    W.wait(slots); if (which === mk) ticked = W.slot;
    for (const q of which) {
      if (q.user) [0, 1, 2].filter((i) => live[i]).slice(0, 2).forEach((i) => W.send(W.postIx(i, q.p.src.key, q.truth), [W.pushers[i]])); else W.post(q.p.src, q.truth);
      W.send((W as any).priceIxs(q.p.l));
    }
  };
  /** cranks until the marks are at the outside prices, or n times */
  const converge = (n: number) => { for (let i = 0; i < n; i++) { const late = mk.filter((q) => W.markOf(q.p) !== q.truth); if (!late.length) return; tick(16 + rnd(5), i % 8 === 7 ? mk : late); } };
  /** Core's Refresh; false: Core refuses it because the position has lost more than the free money (107) */
  const settled = (k: PublicKey) => { const h = W.held(k); if (!h.length) return true; const s = W.send(W.refreshOf(k)); if (!s.ok && s.code !== 107) fail(`Core Refresh refused with ${s.code}`); return s.ok as boolean; };
  /** a flat place that still holds a gain Core has not paid (the loser has not paid it in) */
  const unpaid = (k: PublicKey): bigint => core.parsePortfolio(W.data(k)).legs.reduce((a: bigint, l: any) => a + (l.side === 0 ? BigInt.asIntN(64, l.posPnl) : 0n), 0n);
  const settleAll_ = () => { for (let i = 0; i < 3; i++) for (const k of W.portfolios) settled(k); };
  const moneyOf = (k: PublicKey): bigint | null => { if (!settled(k)) return null; const c = core.parsePortfolio(W.data(k)); return c.capital + c.totalLockedMm; };
  const move = () => {
    const q = pick(mk), was = q.truth, jump = rnd(14) === 0, bps = BigInt(jump ? 100 + rnd(1401) : rnd(4) ? rnd(15) : rnd(60));
    q.truth = rnd(2) ? q.truth + (q.truth * bps) / 10_000n : q.truth - (q.truth * bps) / 10_000n; q.truth = max(min(50n * U, was), min(max(200n * U, was), q.truth));
    note(jump ? "jumps" : "moves"); if (rnd(3)) converge(jump && rnd(3) ? 60 : 8); else tick(1 + rnd(3));
  };

  // ---- the fill ----
  const base = (x: MSeat, buys: boolean, px: bigint[]) => px.reduce((a, b) => (buys ? max(a, b) : min(a, b)), mark(x.m));
  const withSpread = (x: MSeat, buys: boolean, b: bigint) => buys ? (b * (10_000n + M(x).spread) + 9_999n) / 10_000n : (b * (10_000n - M(x).spread)) / 10_000n;
  /** what the order does: the contracts and whether it gives new ones */
  const effect = (x: MSeat, q: Intent) => {
    const n = abs(x.pos), against = x.pos !== 0n && q.buys === x.pos < 0n, goes = q.ro && against && q.qty > n ? n : q.qty;
    return { goes, dq: q.buys ? goes : -goes, opening: !(against && goes <= n), against };
  };
  const fill = (x: MSeat, q: Intent, kind = "fill") => {
    if (q.rest) kind = "restFill";
    where = `${kind} ${x.name}`; const p = M(x).p, m0 = mark(x.m), slot = W.slot as bigint, no: { why: string; code: number | null }[] = [], e = effect(x, q), rule = (b: boolean, why: string, code: number | null) => { if (b) no.push({ why, code }); };
    const known = (i: number) => i >= 0 && i < 3 && live[i] && W.pushers[i].publicKey.equals(q.keys[q.idx.indexOf(i)].publicKey);
    rule(!q.set.equals(W.set_), "wrong-set", ord.OERR.badQuote);
    rule(!q.idx.every(known), "key-not-live-in-set", ord.OERR.badQuote);
    rule(!(q.idx[0] < q.idx[1]), "keys-not-rising", q.idx[0] === q.idx[1] ? null : ord.OERR.badQuote); // one key twice is one account twice
    rule(q.px.some((v) => v === 0n), "zero-price", ord.OERR.badQuote);
    rule(abs(q.px[0] - q.px[1]) * 10_000n > 50n * min(q.px[0], q.px[1]), "apart", ord.OERR.apart);
    rule(q.seen > slot, "seen-in-future", ord.OERR.expired); rule(slot - q.seen > 10n, "seen-old", ord.OERR.expired); rule(q.seen < q.made, "seen-before-order", ord.OERR.expired);
    rule(q.last < slot, "expired", ord.OERR.expired);
    if (q.rest) rule(!isFree(x, q.seq) && !(LIE === 4 && x.cancelled.has(q.seq)), x.cancelled.has(q.seq) ? "cancelled" : q.seq >= x.rbase && q.seq < x.rbase + 64n ? "rest-used" : "rest-outside", ord.OERR.usedUp);
    else rule(LIE === 2 ? q.seq > x.seq : q.seq !== x.seq, "number", ord.OERR.usedUp);
    const trig = q.trigger ?? 0n;
    rule(trig !== 0n && !q.px.every((v) => (q.above ? v >= trig : v <= trig)), "trigger-not-hit", ord.OERR.notHit);
    rule(trig === 0n && !!q.above, "direction-without-trigger", ord.OERR.badOrder); rule(!!q.flag16, "unknown-flag", ord.OERR.badOrder);
    rule(!isLive(x, q.signer.publicKey), "key", ord.OERR.notTrader);
    rule(x.wish !== null, "asked", ord.OERR.busy);
    rule(!q.orderSeat.equals(x.s.seat), "other-seat", ord.OERR.badSeat);
    rule(q.ro && !e.against, "reduce-only-wrong-side", null);
    // the price
    const b = base(x, q.buys, q.px), atLeast = e.opening ? withSpread(x, q.buys, b) : b + (LIE === 1 ? (q.buys ? 1n : -1n) : 0n), past = (v: bigint, w: bigint) => (q.buys ? v > w : v < w);
    const worst = q.worst ?? (q.buys ? 1_000_000_000_000n : 1n);
    rule(past(atLeast, worst), "worst-price", ord.OERR.worstPrice);
    let unsure = e.opening && !past(atLeast, worst) && past(withSpread(x, q.buys, b) + (q.buys ? 1n : -1n) * ((b * 200n) / 10_000n), worst); // the crowd fee is not ours to know
    let nearRoom = false, roomText = "";
    if (e.opening) {
      rule(M(x).stopped !== "", "stopped", 1034);
      const band = 100n; rule(q.px.some((v) => abs(v - m0) * 10_000n > m0 * band), "far", ord.OERR.far);
      let longs = 0n, sum = 0n; for (const y of open().filter((y) => y.m === x.m)) { const z = y === x ? y.pos + e.dq : y.pos; sum += z; if (z > 0n) longs += z; }
      const value = (longs + (sum < 0n ? -sum : 0n)) * m0, limit = min(q.cap, M(x).feedCap) * U; if (value > limit && value - limit < U) unsure = true; else rule(value > limit, "cap", ord.OERR.full);
    }
    const poor = !settled(x.s.pfl) || !settled(p.lp); // Core's Refresh in front of the fill then refuses the transaction
    let loss = 0n;
    if (M(x).user && !poor) {
      const E = poolMoney(x.m); loss = look(x.m, E);
      if (e.opening && !cut.has(x.m)) { // the taker's side without the pool's own, after the trade, against 2 x (a tenth of the pool - loss)
        const side = open().filter((y) => y.m === x.m).reduce((a, y) => { const z = y === x ? y.pos + e.dq : y.pos; return a + max0(q.buys ? z : -z); }, 0n), value = side * m0;
        // what the pool earns by this fill itself may count in E or not
        const more = (e.goes * (abs(b - m0) + (b * (M(x).spread + 200n)) / 10_000n)) / U, lo = 2n * max0(E / 10n - loss) * U, hi = 2n * max0((E + more) / 10n - loss) * U;
        roomText = ` room ${lo / U} side ${value / U} loss ${loss} E ${E}`;
        if (value * 1000n > hi * 1005n) no.push({ why: "room", code: 1024 }); else if (value * 1000n >= lo * 995n) nearRoom = true;
      }
    }
    const before = snap(), signed = q.ixSigned ?? sign(x, q, worst);
    const ix = W.fillIx(x.s, { px: q.px, idx: q.idx, keys: q.keys, set: q.set, cap: q.cap, seen: q.seen });
    const s = W.by(q.keys[0], [signed, ...W.fresh_(p, x.s), ix], q.keys); fills++;
    const detail = `[${q.buys ? "buy" : "sell"} ${q.qty}${q.ro ? " ro" : ""} pos ${x.pos} px ${q.px.join("/")} mark ${m0} spread ${M(x).spread} worst ${q.worst} cap ${q.cap} slot ${slot} seen ${q.seen} made ${q.made} last ${q.last} number ${q.seq}/${x.seq}${q.rest ? ` resting, base ${x.rbase} used ${x.rused.toString(16)}` : ""}${trig || q.above ? ` trigger ${q.above ? ">=" : "<="} ${trig}` : ""}${roomText}${M(x).stopped}]`;
    if (poor) { if (s.ok || s.code !== 107) fail(`a fill of a broke portfolio: ${s.ok ? "landed" : `refused ${s.code}`} ${detail}`); undecided++; count(kind, false); core_[`${kind}:107:broke`] = (core_[`${kind}:107:broke`] ?? 0) + 1; }
    // a Pyth pool has no book, but its own limits of size, leverage and lock answer 1024 or 1035 too: margin's matter, not predicted
    else if (!M(x).user && e.opening && !no.length && !s.ok && (s.code === 1024 || s.code === 1035)) { undecided++; count(kind, false); core_[`${kind}:${s.code}:pool-limit`] = (core_[`${kind}:${s.code}:pool-limit`] ?? 0) + 1; }
    else if (nearRoom && !no.length && !s.ok && s.code === 1024) { undecided++; noRoom++; count(kind, false); }
    // an order that also breaks the room may hear of its worst price first: the crowd fee that decides it is not ours to know
    else if (unsure && !s.ok && (no.every((n) => n.why === "room" || n.why === "cap") && s.code === ord.OERR.worstPrice || !no.length && s.code === ord.OERR.full)) { undecided++; count(kind, false); }
    else if (judge(kind, s, no, true, detail)) {
      const ev = events(s.logs).filter((v: bigint[]) => v[0] === 170n); if (ev.length !== 1) fail(`${ev.length} fill events ${detail}`);
      const [, num, px, qty, exit] = ev[0]; landedFills++;
      if (num !== q.seq) fail(`the fill says number ${num} ${detail}`); if (qty !== e.goes) fail(`the fill says quantity ${qty}, the model ${e.goes} ${detail}`);
      if (past(b, px)) fail(`the fill at ${px} is better for the trader than the mark or a signed price (${b}) ${detail}`);
      if (past(px, worst)) fail(`the fill at ${px} is past the worst price ${detail}`);
      if (e.opening ? past(atLeast, px) : px !== atLeast) fail(`${e.opening ? "an opening" : "a close"} at ${px}, the model ${e.opening ? "at least" : ""} ${atLeast} ${detail}`);
      if (exit !== (e.opening ? 0n : 1n)) fail(`the fill says exit ${exit} of ${e.opening ? "an opening" : "a close"} ${detail}`);
      if (q.rest) { if (x.gone.has(q.seq)) fail(`seat ${x.name}: resting number ${q.seq} was filled or cancelled before and filled again ${detail}`); x.gone.add(q.seq); x.rused |= 1n << (q.seq - x.rbase); } else bump(x);
      if (M(x).user) { keep(x.m, loss); sameBook(x.m, detail); }
      trade(x, e.dq, px); replays.push({ x, q: { ...q, ixSigned: signed } }); if (replays.length > 30) replays.shift();
    } else if (!no.length) undecided++;
    if (!s.ok && s.code === 1024 && no.some((n) => n.why === "room")) noRoom++;
    after(before, s.ok, [x]); return s.ok as boolean;
  };
  /** not the client's `orderMessage` alone: it refuses some of what has to be tried */
  const sign = (x: MSeat, q: Intent, worst: bigint) => {
    const a = { rest: q.rest, trigger: q.trigger, above: q.above, buys: q.buys, qty: q.qty, worst, ro: q.ro, seq: q.seq, made: q.made, last: q.last, signer: q.signer, seat: q.orderSeat };
    if (!q.flag16) return W.signed(x.s, a);
    const msg = ord.orderMessage({ ...W.order(x.s, a), resting: q.rest, trigger: undefined, above: false }); msg[64] |= 16; return Ed25519Program.createInstructionWithPrivateKey({ privateKey: q.signer.secretKey, message: msg });
  };
  const near = (v: bigint, bps: number) => v + (v * BigInt(rnd(2 * bps + 1) - bps)) / 10_000n;
  const goodIntent = (x: MSeat, o: Partial<Intent> = {}): Intent => {
    const t = M(x).truth, p1 = rnd(3) ? t : near(t, 8), p2 = rnd(3) ? p1 : near(p1, 10), two = [0, 1, 2].filter((i) => live[i]); while (two.length > 2) two.splice(rnd(two.length), 1);
    const usable = x.keys.filter((k) => k && W.slot <= k.end).map((k) => k!.kp), signer = usable.length && rnd(6) ? pick(usable) : x.s.kp;
    const close = x.pos !== 0n && rnd(2) === 0, buys = close ? x.pos < 0n : rnd(2) === 0, ro = close && rnd(3) !== 0, n = abs(x.pos);
    // an opening is mostly of a size that the seat's money carries, else nearly everything is Core's to refuse
    const carries = max(U / 10n, (core.parsePortfolio(W.data(x.s.pfl)).capital as bigint) * 2n * U / t), wanted = BigInt(pick([1, 2, 5, 10, 20, 50])) * U / BigInt(pick([1, 1, 3, 10]));
    const qty = ro ? (rnd(3) ? MAX : max(1n, n / BigInt(1 + rnd(3)))) : close ? (rnd(2) ? n : max(1n, n / 2n)) : rnd(6) ? min(wanted, carries) : wanted;
    return { seq: x.seq, signer, qty, worst: null, buys, ro, made: W.slot, last: W.slot + 15n, seen: W.slot, px: [p1, p2], idx: two, keys: two.map((i) => W.pushers[i]), set: W.set_, cap: NO_CAP, orderSeat: x.s.seat, ...o };
  };
  const anySeat = () => pick(open()), usual = () => { const free = open().filter((x) => !x.wish && (rnd(8) === 0 || settled(x.s.pfl))); return free.length && rnd(12) ? pick(free) : anySeat(); };
  /** a trigger that the two prices reach (mostly at its edge) or that one of them misses by one */
  const triggered = (q: Intent, hit: boolean): Intent => {
    const above = rnd(2) === 0, lo = min(q.px[0], q.px[1]), hi = max(q.px[0], q.px[1]), slack = rnd(2) ? 0n : BigInt(1 + rnd(100_000));
    return { ...q, above, trigger: hit ? (above ? lo - slack : hi + slack) : above ? lo + 1n + slack : hi - 1n - slack };
  };
  const fillStep = () => {
    const x = usual(); if (!x) return; if (rnd(3) === 0) converge(30); if (W.slot - ticked > 20n) tick(1);
    if (rnd(2)) { if (rnd(3) === 0) { const q = goodIntent(x); if (rnd(3) === 0) { q.made = W.slot; W.wait(1 + rnd(10)); q.last = W.slot + BigInt(rnd(3)); q.seen = max(q.made, W.slot - BigInt(rnd(11))); }
        const e = effect(x, q), b = base(x, q.buys, q.px); if (rnd(2)) q.worst = e.opening ? withSpread(x, q.buys, b) + (q.buys ? 1n : -1n) * (b / 40n) : b;
        if (rnd(3) === 0) { let longs = 0n, sum = 0n; for (const y of open().filter((y) => y.m === x.m)) { const z = y === x ? y.pos + e.dq : y.pos; sum += z; if (z > 0n) longs += z; } q.cap = ((longs + (sum < 0n ? -sum : 0n)) * mark(x.m)) / U + BigInt(1 + rnd(1000)); }
        fill(x, q); } else fill(x, rnd(4) ? goodIntent(x) : triggered(goodIntent(x), true)); return; }
    const q = goodIntent(x), how = pick(["number", "stranger", "otherkey", "oldkey", "expired", "future", "oldseen", "beforeorder", "apart", "twice", "swapped", "set", "worst", "cap", "money", "otherseat", "replay", "pusher", "zero", "rokind", "far", "trigger", "dirless", "flag", "restnumber", "replay"]);
    if (how === "number") q.seq = x.seq + (rnd(2) && x.seq > 0n ? -1n : 1n);
    else if (how === "stranger") q.signer = stranger;
    else if (how === "otherkey") q.signer = pick(open().filter((y) => y !== x)).s.key;
    else if (how === "oldkey") { const dead = [...x.old, ...x.keys.filter((k) => k && W.slot > k.end).map((k) => k!.kp)]; if (!dead.length) return; q.signer = pick(dead); }
    else if (how === "expired") { q.made = W.slot - 2n; q.last = W.slot - 1n; }
    else if (how === "future") q.seen = W.slot + 1n;
    else if (how === "oldseen") { q.made = W.slot - 14n; q.seen = W.slot - 11n - BigInt(rnd(3)); }
    else if (how === "beforeorder") q.seen = W.slot - 1n;
    else if (how === "apart") { const lo = q.px[0]; q.px = [lo, lo + (lo * 50n) / 10_000n + BigInt(rnd(2)) * (1n + lo / 1000n) + 1n]; if (rnd(2)) q.px.reverse(); }
    else if (how === "twice") { q.idx = [q.idx[0], q.idx[0]]; q.keys = [q.keys[0], q.keys[0]]; }
    else if (how === "swapped") { q.idx.reverse(); q.keys.reverse(); }
    else if (how === "set") q.set = otherSet;
    else if (how === "worst") { const e = effect(x, q), b = base(x, q.buys, q.px); q.worst = (e.opening ? withSpread(x, q.buys, b) : b) + (q.buys ? -1n : 1n); }
    else if (how === "cap") q.cap = BigInt(rnd(3)) * U;
    else if (how === "money") { q.ro = false; q.buys = x.pos >= 0n; q.qty = BigInt(2_000 + rnd(8_000)) * U; }
    else if (how === "otherseat") { const other = open().filter((y) => y.w === x.w && y.m !== x.m); if (!other.length) return; const y = pick(other); q.orderSeat = y.s.seat; q.signer = y.s.kp; q.seq = y.seq; }
    else if (how === "replay") { const list = replays.filter((r) => r.x.open); if (!list.length) return; const r = pick(list), n = goodIntent(r.x); note("replays"); fill(r.x, { ...r.q, px: n.px, idx: n.idx, keys: n.keys, seen: W.slot }, "fill"); return; }
    else if (how === "pusher") { const dead = [0, 1, 2].filter((i) => !live[i]); if (dead.length && rnd(2)) { q.idx = [dead[0], q.idx[0]].sort(); q.keys = q.idx.map((i) => W.pushers[i]); } else q.keys = [q.keys[0], stranger]; }
    else if (how === "zero") q.px = [0n, 0n];
    else if (how === "rokind") { q.ro = true; q.buys = x.pos > 0n; q.qty = MAX; }
    else if (how === "far") { const t = mark(x.m), v = t + (rnd(2) ? 1n : -1n) * ((t * 100n) / 10_000n + BigInt(rnd(2))); q.px = [v, v]; }
    else if (how === "trigger") Object.assign(q, triggered(q, false));
    else if (how === "dirless") q.above = true;
    else if (how === "flag") q.flag16 = true;
    else if (how === "restnumber") q.seq = x.rbase + BigInt(rnd(64));
    fill(x, q);
  };

  // ---- resting orders ----
  type Rest = { x: MSeat; q: Intent }; const list: Rest[] = [];
  const liveKeys = (x: MSeat) => x.keys.filter((k) => k && W.slot <= k.end).map((k) => k!.kp);
  const signRest = (x = usual()): Rest | null => {
    if (!x) return null; const t = M(x).truth, close = x.pos !== 0n && rnd(3) !== 0, buys = close ? x.pos < 0n : rnd(2) === 0, ro = close && rnd(5) !== 0;
    const keys = liveKeys(x), signer = keys.length && rnd(3) ? pick(keys) : x.s.kp, held = new Set(list.filter((r) => r.x === x).map((r) => r.q.seq));
    const all = Array.from({ length: 64 }, (_, i) => x.rbase + BigInt(i)).filter((n) => isFree(x, n)), mine = all.filter((n) => !held.has(n)), from = mine.length && rnd(8) ? mine : all; if (!from.length) return null; // the same number twice: one of the two ends the other
    const seq = rnd(4) ? pick(from) : rnd(2) ? from[0] : from[from.length - 1];
    const carries = max(U / 10n, (core.parsePortfolio(W.data(x.s.pfl)).capital as bigint) / t), qty = ro ? (rnd(3) ? MAX : max(1n, abs(x.pos) / BigInt(1 + rnd(3)))) : min(BigInt(pick([1, 2, 5, 10])) * U / BigInt(pick([1, 3, 10])), carries);
    const trigger = rnd(3) ? near(t, 60) : undefined, above = trigger !== undefined && rnd(2) === 0, worst = rnd(4) ? null : buys ? (t * (10_100n + M(x).spread)) / 10_000n : (t * (9_900n - M(x).spread)) / 10_000n;
    const q: Intent = { rest: true, seq, signer, qty, worst, buys, ro, trigger, above, made: W.slot, last: pick([W.slot + 1_000_000n, W.slot + 1_000_000n, FULL, W.slot + 2_000n, W.slot + BigInt(rnd(60))]), seen: W.slot, px: [t, t], idx: [0, 1], keys: [], set: W.set_, cap: NO_CAP, orderSeat: x.s.seat };
    const r = { x, q }; list.push(r); if (list.length > 60) list.shift(); note("resting-signed"); return r;
  };
  /** the order of the list with prices of now that reach its trigger, mostly just */
  const nowFor = (r: Rest): Intent => {
    const { q } = r, t = q.trigger ?? 0n, two = [0, 1, 2].filter((i) => live[i]); while (two.length > 2) two.splice(rnd(two.length), 1);
    let p = M(r.x).truth; if (t && ((q.above ? p < t : p > t) || rnd(4) === 0)) p = t;
    const p2 = rnd(3) ? p : p + (q.above ? 1n : -1n) * BigInt(rnd(1000));
    return { ...q, px: rnd(2) ? [p, p2] : [p2, p], idx: two, keys: two.map((i) => W.pushers[i]), seen: W.slot };
  };
  const ready = (r: Rest) => r.x.open && isFree(r.x, r.q.seq) && isLive(r.x, r.q.signer.publicKey) && !r.x.wish && r.q.last >= W.slot && (!r.q.ro || (r.x.pos !== 0n && r.q.buys === r.x.pos < 0n));
  const cancel = (x: MSeat, which: "all" | bigint[], who: Keypair) => {
    where = `cancelResting ${x.name}`; const no: { why: string; code: number | null }[] = []; if (!isLive(x, who.publicKey)) no.push({ why: "key", code: ord.OERR.notTrader });
    const ix = ord.cancelResting(W.at(M(x).p), { seat: x.s.seat, signer: who.publicKey, restBase: x.rbase, which }), before = snap(), s = W.send(ix, [who]);
    if (judge("cancelResting", s, no, false, `[${which === "all" ? "all" : which.map((n) => n - x.rbase).join(",")} base ${x.rbase} used ${x.rused.toString(16)}]`)) {
      for (const n of which === "all" ? Array.from({ length: 64 }, (_, i) => x.rbase + BigInt(i)) : which) if (isFree(x, n)) { x.cancelled.add(n); x.gone.add(n); }
      if (which === "all") { x.rbase += 64n; x.rused = 0n; } else for (const n of which) x.rused |= 1n << (n - x.rbase);
    }
    after(before, s.ok, [x]); return s.ok as boolean;
  };
  const cancelStep = () => {
    const x = usual(); if (!x) return; const theirs = list.filter((r) => r.x === x && r.q.seq >= x.rbase && r.q.seq < x.rbase + 64n).map((r) => r.q.seq);
    const some = [...new Set(Array.from({ length: 1 + rnd(4) }, () => (theirs.length && rnd(3) ? pick(theirs) : x.rbase + BigInt(pick([0, 63, rnd(64), rnd(64)])))))];
    cancel(x, rnd(6) ? some : "all", rnd(8) ? (rnd(2) ? liveKeys(x)[0] ?? x.s.kp : x.s.kp) : pick([...x.old, stranger, ...x.keys.filter((k) => k && W.slot > k.end).map((k) => k!.kp)]));
  };
  const restStep = () => {
    if (rnd(3) === 0) converge(30); if (rnd(12) === 0) { note("long-waits"); W.wait(100 + rnd(2_000)); tick(1); } /* a price again at once: Core takes no withdrawal against an old one */ if (W.slot - ticked > 20n) tick(1);
    const good = list.filter(ready), mine = list.filter((r) => r.x.open);
    const how = pick(["land", "land", "land", "land", "land", "land", "land", "any", "any", "miss", "one", "again", "cancelled", "key", "outside", "inordinary", "ordinarynumber", "stranger", "worst", "older"]);
    if (how === "any") { if (mine.length) { const r = pick(mine); fill(r.x, nowFor(r)); } return; } // used, cancelled, dead, during a wish or past its end: as it comes
    const r = good.length ? pick(good) : signRest(); if (!r || !ready(r)) return; const x = r.x, q = nowFor(r);
    if (how === "miss" || how === "one") { // both prices, or one of the two, short of the trigger by one or by more
      const t = q.trigger ?? M(x).truth, above = q.trigger ? !!q.above : rnd(2) === 0, off = (above ? -1n : 1n) * BigInt(1 + (rnd(2) ? 0 : rnd(100_000))), px = [t + off, how === "one" ? t : t + off]; if (rnd(2)) px.reverse();
      fill(x, { ...q, trigger: t, above, px });
    } else if (how === "again") { if (fill(x, q) && x.open) fill(x, nowFor(r)); }
    else if (how === "cancelled") { if (cancel(x, rnd(4) ? [q.seq] : "all", x.s.kp)) fill(x, nowFor(r)); }
    else if (how === "key") {
      const place = x.keys.findIndex((k) => k && k.kp.publicKey.equals(q.signer.publicKey)); if (place < 0) { fill(x, q); return; }
      setKey(x, place, true); fill(x, nowFor(r));
    } else if (how === "outside") fill(x, { ...q, seq: rnd(2) ? x.rbase - 1n - BigInt(rnd(2) * rnd(64)) : x.rbase + 64n + BigInt(rnd(2) * rnd(64)) });
    else if (how === "inordinary") fill(x, { ...q, rest: false, made: W.slot, last: W.slot + 15n });
    else if (how === "ordinarynumber") fill(x, { ...q, seq: x.seq });
    else if (how === "stranger") fill(x, { ...q, signer: stranger });
    else if (how === "worst") { const e = effect(x, q), b = base(x, q.buys, q.px); fill(x, { ...q, worst: (e.opening ? withSpread(x, q.buys, b) : b) + (q.buys ? -1n : 1n) }); }
    else if (how === "older") { W.wait(1); fill(x, { ...q, made: W.slot, seen: W.slot - 1n }); }
    else fill(x, q);
  };

  // ---- keys, money, wishes ----
  const setKey = (x = anySeat(), place = rnd(4), removes = rnd(3) === 0) => {
    if (!x) return; where = `setKey ${x.name}`; const k = removes ? undefined : Keypair.generate(), end = k ? pick([MAX, MAX, W.slot + BigInt(rnd(4)), W.slot + BigInt(5 + rnd(60)), W.slot - 1n]) : 0n;
    const who = rnd(8) ? x.s.kp : rnd(2) ? stranger : x.keys.find((y) => y)?.kp ?? stranger, ix = ord.setKey(W.at(M(x).p), { wallet: x.s.kp.publicKey, place, key: k?.publicKey, keyEnd: end });
    if (who !== x.s.kp) ix.keys[2] = { ...ix.keys[2], pubkey: who.publicKey };
    const before = snap(), s = W.send(ix, [who]);
    if (judge("setKey", s, who === x.s.kp ? [] : [{ why: "not-the-wallet", code: ord.OERR.notTrader }], false)) { const was = x.keys[place]; if (was) x.old.push(was.kp); x.keys[place] = k ? { kp: k, end } : null; bump(x); }
    after(before, s.ok, [x]);
  };
  const deposit = () => {
    const x = anySeat(); if (!x) return; where = `deposit ${x.name}`; const amount = BigInt(pick([1, 50, 500, 5_000, 100_000])) * U, has = W.balance(x.s.tok) as bigint;
    const before = snap(), s = W.send(W.payIx(6, x.s.pfl, x.s.kp.publicKey, x.s.tok, amount), [x.s.kp]); count("deposit", s.ok);
    if (s.ok !== amount <= has) fail(`deposit ${amount} of ${has}: ${s.ok ? "landed" : `refused ${s.code}`}`); if (s.ok) x.dep += amount; after(before, s.ok, [x]);
  };
  const withdraw = (x: MSeat, amount?: bigint, by?: Keypair) => {
    where = `withdraw ${x.name}`; if (x.pos !== 0n && W.slot - ticked > 20n) tick(1); /* against an old mark Core takes nothing out of a position (122) */ if (!settled(x.s.pfl)) { note("withdraw-of-a-broke-seat-skipped"); return false; } const cap = core.parsePortfolio(W.data(x.s.pfl)).capital as bigint;
    const a = amount ?? pick([cap, cap > 1n ? cap / 3n : 1n, cap + 1n, cap + 100n * U, 1n * U, cap]), who = by ?? (rnd(8) ? x.s.kp : rnd(2) ? stranger : x.keys.find((y) => y)?.kp ?? stranger);
    if (a === 0n) return false;
    const no: { why: string; code: number | null }[] = []; if (who !== x.s.kp) no.push({ why: "not-the-wallet", code: ord.OERR.notTrader }); if (x.wish) no.push({ why: "asked", code: ord.OERR.busy }); if (a > cap && x.pos === 0n) no.push({ why: "too-much", code: null });
    const before = snap(), s = W.takeOut(x.s, a, who);
    if (judge("withdraw", s, no, x.pos !== 0n, `[${a} of ${cap}, pos ${x.pos}]`)) x.out += a;
    after(before, s.ok, [x]); return s.ok as boolean;
  };
  const ask = (x: MSeat, o: { qty?: bigint; worst?: bigint; signer?: Keypair } = {}) => {
    where = `ask ${x.name}`; const dead = [...x.old, stranger], signer = o.signer ?? (rnd(8) ? (rnd(3) ? x.keys.find((y) => y)?.kp ?? x.s.kp : x.s.kp) : pick(dead));
    const qty = o.qty ?? (rnd(3) ? MAX : BigInt(1 + rnd(5)) * U), t = M(x).truth, worst = o.worst ?? (rnd(4) ? 0n : near(t, 100)), no: { why: string; code: number | null }[] = [];
    if (!isLive(x, signer.publicKey)) no.push({ why: "key", code: ord.OERR.notTrader }); if (x.wish) no.push({ why: "asked", code: ord.OERR.busy });
    const before = snap(), s = W.ask(x.s, { qty, worst: worst || undefined, signer });
    if (judge("ask", s, no, false)) { x.wish = { qty, worst, slot: W.slot, time: W.ts }; bump(x); }
    after(before, s.ok, [x]);
  };
  const drop = (x: MSeat, signer?: Keypair) => {
    where = `drop ${x.name}`; const k = signer ?? (rnd(8) ? (rnd(2) ? x.keys.find((y) => y)?.kp ?? x.s.kp : x.s.kp) : pick([...x.old, stranger])), no: { why: string; code: number | null }[] = [];
    if (!isLive(x, k.publicKey)) no.push({ why: "key", code: ord.OERR.notTrader }); if (!x.wish) no.push({ why: "no-wish", code: null }); else if (W.ts - x.wish.time <= 10n) no.push({ why: "too-early", code: ord.OERR.notYet });
    const before = snap(), s = W.drop(x.s, k);
    if (judge("drop", s, no, false, x.wish ? `[${W.ts - x.wish.time} s since]` : "")) x.wish = null;
    after(before, s.ok, [x]);
  };
  const settle = (x: MSeat, how?: string) => {
    const q = M(x), p = q.p, w = x.wish, no: { why: string; code: number | null }[] = []; let price = 0n, account: PublicKey = p.src.key, conf = 0n;
    how ??= pick(["right", "right", "right", "right", "early", "second", "foreign", "late", "asis"]); if (!w) no.push({ why: "no-wish", code: null });
    if (q.user) {
      if (w && (how === "right" || how === "early")) { const due = w.slot + 15n; if (how === "right" && W.slot < due) tick(Number(due - W.slot)); if (how === "right") { tick(1); if (rnd(3) === 0) W.wait(rnd(10)); } else tick(1); }
      else if (w && how === "late") { tick(W.slot < w.slot + 15n ? Number(w.slot + 16n - W.slot) : 1); W.wait(61 + rnd(5)); }
      if (how === "foreign") { const other = mk.find((y) => y !== q)!; account = other.p.src.key; no.push({ why: "other-feed", code: null }); }
      const f = PF.parseFeed(W.data(p.src.key)); price = f.price; conf = f.conf;
      if (w && !(f.publishSlot >= w.slot + 15n && W.slot - f.publishSlot <= 60n)) no.push({ why: "post-time", code: ord.OERR.notYet });
      if (w && W.slot - w.slot > 150n) no.push({ why: "wish-too-old", code: ord.OERR.notYet });
    } else {
      price = near(q.truth, rnd(3) ? 5 : 60);
      if (w) {
        const due = w.time + 3n;
        if (how === "late") { while (W.ts <= w.time + 10n) W.wait(5); } else if (W.ts < due) { while (W.ts < due) W.wait(1 + rnd(4)); }
        let ts = due, prev = due - 1n; if (how === "early") { ts = due - 1n - BigInt(rnd(2)); prev = ts - 1n; } else if (how === "second") { prev = due + BigInt(rnd(2)); ts = prev + 1n; if (ts > W.ts) W.wait(5); } else if (how !== "asis") { ts = due + BigInt(rnd(2)); if (ts > W.ts) ts = due; prev = due - 1n - BigInt(rnd(2)); }
        account = W.pythAt(p, price, ts, prev);
        if (!(prev < w.time + 3n && w.time + 3n <= ts)) no.push({ why: "not-the-first-price", code: ord.OERR.notYet }); if (W.ts > w.time + 10n) no.push({ why: "too-late", code: ord.OERR.notYet });
      } else account = W.pythAt(p, price, W.ts);
      if (how === "foreign") { W.patch(account, (b: Buffer) => b.fill(9, 41, 73)); no.push({ why: "other-feed", code: null }); }
    }
    where = `settle(${how}) ${x.name}`; const m0 = mark(x.m), sells = x.pos > 0n, bpx = sells ? min(price, m0) : max(price, m0), qty = w ? min(w.qty, abs(x.pos)) : 0n;
    const missed = !!w && w.worst !== 0n && (sells ? bpx < w.worst : bpx > w.worst), poor = !settled(x.s.pfl) || !settled(p.lp), loss = q.user && !poor ? look(x.m, poolMoney(x.m)) : 0n, before = snap(), s = W.settleAsk(x.s, account);
    const detail = `[pos ${x.pos} price ${price} mark ${m0} wish ${w?.qty}/${w?.worst} ${w ? `asked slot ${w.slot} time ${w.time}` : ""} now ${W.slot}/${W.ts}]`;
    if (poor) { if (s.ok || s.code !== 107) fail(`a settle of a broke portfolio: ${s.ok ? "landed" : `refused ${s.code}`} ${detail}`); count("settle", false); core_["settle:107:broke"] = (core_["settle:107:broke"] ?? 0) + 1; }
    else if (judge("settle", s, no, true, detail)) {
      const ev = events(s.logs).filter((v: bigint[]) => v[0] === 171n), moved = (W.size(p, x.s) as bigint) - x.pos;
      // a wish that ends without a fill attempt books nothing: the next look then fades over the whole time
      if (q.user) { if (moved !== 0n) keep(x.m, loss); sameBook(x.m, detail); }
      if (moved === 0n) {
        // it may end without a fill: nothing to close, the worst price missed, or Core will not trade so far from its mark
        if (qty > 0n && !missed) { if (abs(price - m0) * 10_000n <= m0 * 40n) fail(`the wish ended without a fill ${detail}\n     ${s.logs.slice(-6).join("\n     ")}`); note("settle-ended-far-from-mark"); undecided++; }
        else note(missed && qty > 0n ? "settle-ended-worst-price" : "settle-ended-empty");
      } else {
        if (missed) fail(`filled past the worst price ${detail}`); if (ev.length !== 1) fail(`${ev.length} events 171 ${detail}`);
        const [, , px, got] = ev[0], dq = sells ? -qty : qty, want = bpx + (LIE === 1 ? (sells ? -1n : 1n) : 0n);
        if (moved !== dq || got !== qty) fail(`settled ${moved} (event ${got}), the model ${dq} ${detail}`);
        if (sells ? px > bpx : px < bpx) fail(`settled at ${px}, better than price or mark ${bpx} ${detail}`); if (conf === 0n && px !== want) fail(`settled at ${px}, the model ${want} ${detail}`);
        trade(x, dq, px); note("settle-filled");
      }
      x.wish = null;
    }
    after(before, s.ok, [x]);
  };
  const takeover = (target?: MSeat): boolean => {
    const held = open().filter((l) => l.pos !== 0n); if (!held.length) return false; const weak = held.filter((l) => l.dep <= 200n * U), l = target ?? (weak.length && rnd(3) ? pick(weak) : pick(held));
    const takers = open().filter((y) => y.m === l.m && y !== l && (y.pos === 0n || (y.pos > 0n) === (l.pos > 0n))); if (!takers.length) return false; const rich = takers.filter((y) => y.dep - y.out >= 1_000n * U && !y.wish), x = rich.length && rnd(5) ? pick(rich) : pick(takers), p = M(x).p;
    where = `takeover ${x.name} of ${l.name}`; if (!settled(l.s.pfl) || !settled(x.s.pfl)) { note("takeover-of-a-broke-position-skipped"); return false; } const k = rnd(8) ? (rnd(2) ? x.keys.find((y) => y)?.kp ?? x.s.kp : x.s.kp) : pick([...x.old, stranger]), qty = rnd(2) ? abs(l.pos) : max(1n, abs(l.pos) / 2n), no: { why: string; code: number | null }[] = [];
    if (!isLive(x, k.publicKey)) no.push({ why: "key", code: ord.OERR.notTrader }); if (x.wish) no.push({ why: "asked", code: ord.OERR.busy });
    const before = snap(), m0 = mark(x.m), s = W.takeOver(x.s, l.s.pfl, qty, k);
    if (judge("takeover", s, no, true, `[${qty} of ${l.pos}]`)) {
      const got = (W.size(p, x.s) as bigint) - x.pos, gave = (W.size(p, l.s) as bigint) - l.pos, side = l.pos > 0n ? 1n : -1n;
      if (got !== -gave || got * side <= 0n || abs(got) > qty) fail(`takeover of ${qty}: taker ${got}, loser ${gave}`);
      trade(x, got, m0); trade(l, gave, m0); x.taken = l.taken = true; bump(x); takeovers++;
    } else if (!no.length) undecided++;
    after(before, s.ok, [x, l]); return s.ok as boolean;
  };
  /** a small seat takes a position as large as its money carries, and the price runs against it: something to take over */
  const squeeze = () => {
    const small = open().filter((x) => x.pos === 0n && !x.wish && x.dep - x.out <= 1_000n * U); if (!small.length) return; const x = pick(small), q = M(x); converge(40);
    where = `squeeze ${x.name}`; const money = moneyOf(x.s.pfl) ?? 0n, buys = rnd(2) === 0, size = (tenths: bigint) => (money * tenths * U) / (10n * q.truth);
    const go = (tenths: bigint) => size(tenths) >= U / 10n && fill(x, goodIntent(x, { buys, ro: false, qty: size(tenths), signer: x.s.kp, px: [q.truth, q.truth] }));
    if (!go(BigInt(40 + rnd(8))) && !go(28n)) return;
    for (let i = 0; i < 12 && x.pos !== 0n; i++) { q.truth = max(min(50n * U, q.truth), min(max(200n * U, q.truth), buys ? (q.truth * 97n) / 100n : (q.truth * 103n) / 100n)); converge(30); note("jumps"); where = `squeeze ${x.name}`; if (takeover(x) || !settled(x.s.pfl)) return; }
  };
  const leave = (x: MSeat, by?: Keypair): boolean => {
    where = `close-seat ${x.name}`; if (!settled(x.s.pfl)) { note("close-of-a-broke-seat-skipped"); return false; } const c = core.parsePortfolio(W.data(x.s.pfl)), money = c.capital + c.totalLockedMm, who = by ?? (rnd(10) ? x.s.kp : x.keys.find((y) => y)?.kp ?? stranger), no: { why: string; code: number | null }[] = [];
    const ix = ord.closeSeat(W.at(M(x).p), { wallet: x.s.kp.publicKey, portfolio: x.s.pfl }); if (who !== x.s.kp) { ix.keys[2] = { ...ix.keys[2], pubkey: who.publicKey }; no.push({ why: "not-the-wallet", code: ord.OERR.notTrader }); }
    if (x.wish) no.push({ why: "asked", code: ord.OERR.busy }); if (x.pos !== 0n) no.push({ why: "position", code: null }); if (money !== 0n) no.push({ why: "money", code: null }); if (unpaid(x.s.pfl) !== 0n) no.push({ why: "gain-not-paid-yet", code: null });
    const before = snap(), s = W.send(ix, [who]);
    if (judge("closeSeat", s, no, false, `[money ${money}]`)) {
      // model check of the money: what came out is no more than what went in plus the trades at their real prices (no funding here)
      if (!x.taken && x.out > max(0n, x.dep + x.cash) + 100n) fail(`seat ${x.name} took out ${x.out}, put in ${x.dep}, its fills make ${x.cash} (entry ${x.entry})`);
      x.open = false; if (W.get(x.s.seat) || W.get(x.s.pfl)) fail("closed, but the accounts are there");
      W.portfolios.splice(W.portfolios.findIndex((k: PublicKey) => k.equals(x.s.pfl)), 1);
    }
    after(before, s.ok, s.ok ? [] : [x]); return s.ok as boolean;
  };
  const exitSeat = (x: MSeat) => fill(x, goodIntent(x, { buys: x.pos < 0n, ro: true, qty: MAX, signer: x.s.kp, px: [M(x).truth, M(x).truth] }), "exit");
  const leaveAndBack = () => {
    const x = anySeat(); if (!x) return; if (x.wish) return void leave(x);
    if (x.pos !== 0n) { if (rnd(2)) { leave(x, x.s.kp); return; } converge(60); exitSeat(x); if (x.pos !== 0n) return; }
    settleAll_(); where = `leave ${x.name}`; const cap = core.parsePortfolio(W.data(x.s.pfl)).capital; if (cap > 0n && !withdraw(x, cap, x.s.kp)) return; if (!leave(x, x.s.kp)) return;
    W.wait(1); const y = sit(x.w, x.m); where = `come-back ${x.name}`; if (y.seq < x.seq) fail(`the new seat starts at ${y.seq}, the old one was at ${x.seq}`);
    y.used = x.used; y.old = [...x.old, ...x.keys.filter((k) => k).map((k) => k!.kp)]; seats[seats.indexOf(x)] = y; count("comeBack", true);
    y.gone = x.gone; for (const r of [...replays, ...list]) if (r.x === x) r.x = y;
    // what the wallet signed for the seat that is gone must not fill the new one
    const old = list.filter((r) => r.x === y && r.q.signer === y.s.kp); if (old.length) { note("resting-of-the-old-seat"); tick(1); fill(y, nowFor(pick(old))); }
  };
  /** anybody asks to have a winner closed (op 21) */
  const closeWinner = (x: MSeat) => {
    where = `closeWinner ${x.name}`; const q = M(x), no: { why: string; code: number | null }[] = [], poor = !settled(x.s.pfl) || !settled(q.p.lp), pool = poolPos(x.m);
    let loss = 0n, E = 0n, unsure = false;
    if (!q.user) no.push({ why: "no-book", code: ord.OERR.calm });
    else if (!poor) { E = poolMoney(x.m); loss = look(x.m, E); const edge = E / 5n; if (LIE !== 5 && abs(loss - edge) * 1000n <= edge * 5n) unsure = true; else if (loss <= edge) no.push({ why: "calm", code: ord.OERR.calm }); }
    if (!(x.pos !== 0n && pool !== 0n && x.pos > 0n !== pool > 0n)) no.push({ why: "not-against", code: ord.OERR.calm });
    if (x.wish && !(q.user && W.slot - x.wish.slot > 150n)) no.push({ why: "asked", code: ord.OERR.busy });
    const replaced = !!x.wish, before = snap(), s = W.closeWinner(x.s), detail = `[pos ${x.pos} pool ${pool} loss ${loss} E ${E} mark ${mark(x.m)} wish ${x.wish ? W.slot - x.wish.slot : "none"}]`;
    if (poor) { if (s.ok || s.code !== 107) fail(`CloseWinner with a broke portfolio: ${s.ok ? "landed" : `refused ${s.code}`} ${detail}`); count("closeWinner", false); }
    else if (unsure && !no.length && !s.ok && s.code === ord.OERR.calm) { undecided++; count("closeWinner", false); }
    else if (judge("closeWinner", s, no, false, detail)) {
      // "the whole position": the rules do not say which number stands for it, so any that can never be less than a position will do
      const qty = W.seatOf(x.s).askQty as bigint; if (qty < (1n << 63n) - 1n) fail(`CloseWinner's wish is for ${qty}, not for the whole position ${detail}`);
      x.wish = { qty, worst: 0n, slot: W.slot, time: W.ts }; bump(x); keep(x.m, loss); winnersClosed++; if (replaced) note("winner-wish-replaced"); }
    after(before, s.ok, [x]);
  };
  const winnerStep = () => {
    const against = open().filter((x) => x.pos !== 0n && x.pos > 0n !== poolPos(x.m) > 0n), heavy = against.filter((x) => M(x).user && mk[x.m].loss * 10n > 0n), x = heavy.length && rnd(5) ? pick(heavy) : against.length && rnd(4) ? pick(against) : anySeat(); if (!x) return;
    closeWinner(x); if (x.wish && rnd(3) === 0) { if (rnd(5) === 0) { W.wait(140 + rnd(30)); tick(1); closeWinner(x); } else settle(x, "right"); }
  };
  /** a seat with money takes about all the room that the pool of a user's market has, or more */
  const whale = (m = rnd(nm), buys = rnd(2) === 0) => {
    const q = mk[m]; if (!q.user) return; const there = open().filter((x) => x.m === m && !x.wish), rich = there.filter((x) => x.dep - x.out >= 3_000n * U), x = rich.length ? pick(rich) : there.length ? pick(there) : null; if (!x) return;
    converge(40); if (W.slot - ticked > 20n) tick(1); if (!settled(x.s.pfl) || !settled(q.p.lp)) return;
    if (x.dep - x.out < 3_000n * U && (W.balance(x.s.tok) as bigint) >= 5_000n * U) { where = `deposit ${x.name}`; const before = snap(), s = W.send(W.payIx(6, x.s.pfl, x.s.kp.publicKey, x.s.tok, 5_000n * U), [x.s.kp]); if (!s.ok) fail(`deposit refused ${s.code}`); x.dep += 5_000n * U; after(before, true, [x]); }
    const E = poolMoney(m), room = 2n * max0(E / 10n - look(m, E)), side = open().filter((y) => y.m === m).reduce((a, y) => a + max0(buys ? y.pos : -y.pos), 0n);
    const want = (room * U * BigInt(pick([60, 80, 90, 97, 103, 120]))) / 100n / mark(m) - side + (x.pos !== 0n && x.pos > 0n !== buys ? abs(x.pos) : 0n); if (want < U / 10n) { fill(x, goodIntent(x, { buys, ro: false, qty: U, signer: x.s.kp, px: [q.truth, q.truth] })); return; }
    note("whales"); fill(x, goodIntent(x, { buys, ro: false, qty: want, signer: x.s.kp, px: [q.truth, q.truth] }));
  };
  /** halt, pause or retire: openings are refused at once, closing goes on. A retired source stays retired, so only near the end. */
  const shut = () => {
    const m = rnd(nm), q = mk[m], p = q.p, relay = p.l.oracleCfg.publicKey, g = q.user ? W.registrar : W.owner_; if (q.stopped) return;
    const how = q.user ? pick(["halted", "paused"]) : step > STEPS - 30 ? pick(["halted", "retired"]) : "halted"; if (W.slot - ticked > 20n) tick(1); where = `shut(${how}) market ${m}`;
    const set = (on: boolean) => { if (how === "halted") W.must(fr.setHalt(W.relay, { cfg: relay, guardian: g.publicKey, halt: on }), [g]); else if (how === "paused") W.must(PF.setPause(W.pf, { signer: W.pfGuardian.publicKey, feeds: [p.src.key], on }), [W.pfGuardian]); else W.must(fr.retireSource(W.relay, { registrar: W.registrar.publicKey, idx: W.data(relay)[346] }), [W.registrar]); };
    set(true); q.stopped = ` ${how}`; note(how);
    for (let i = 2 + rnd(4); i > 0; i--) { const there = open().filter((x) => x.m === m); if (!there.length) break; const x = pick(there);
      if (rnd(6) === 0) closeWinner(x); else if (x.pos !== 0n && rnd(2)) fill(x, goodIntent(x, { buys: x.pos < 0n, ro: true, qty: MAX })); else fill(x, goodIntent(x)); }
    if (how !== "retired") { set(false); q.stopped = ""; tick(1); }
  };
  const lowerCap = () => {
    const m = rnd(nm), q = mk[m]; if (!q.user || rnd(3)) return; const side = open().filter((y) => y.m === m).reduce((a, y) => a + max0(y.pos), 0n) + max0(poolPos(m));
    const to = min(q.feedCap, max(500n * U, (side * mark(m) * BigInt(pick([8, 12, 20, 40]))) / 10n / U));
    where = `lowerCap market ${m}`; W.must(PF.lowerCap(W.pf, { feed: q.p.src.key, set: W.set_, signer: W.pfGuardian.publicKey, capUsd: to }), [W.pfGuardian]); q.feedCap = to; note("cap-lowered");
  };
  /** a stretch in which the outside price of a user's market runs one way, a few percent at a step */
  let drift: null | { m: number; up: boolean; left: number } = null, drifted = false;
  const driftStep = () => {
    if (!drift) {
      const users = mk.map((q, m) => (q.user ? m : -1)).filter((m) => m >= 0); if (drifted || !users.length || step > STEPS - 60 || rnd(50)) return;
      drifted = true; drift = { m: pick(users), up: mk[users[0]].truth < 250n * U && rnd(3) !== 0, left: 25 + rnd(30) }; note("drifts"); where = "drift-start"; whale(drift.m, drift.up); return;
    }
    const q = mk[drift.m], bps = BigInt(150 + rnd(350)); q.truth = max(8n * U, min(600n * U, (q.truth * (drift.up ? 10_000n + bps : 10_000n - bps)) / 10_000n)); where = "drift"; converge(12);
    if (rnd(6) === 0) whale(drift.m, drift.up); if (rnd(3) === 0) winnerStep(); if (--drift.left <= 0) drift = null;
  };
  const removePusher = () => {
    if (live.filter(Boolean).length < 3 || rnd(3)) return; const i = rnd(3); where = `remove pusher ${i}`;
    W.must(PF.removeKey(W.pf, { set: W.set_, signer: W.pfGuardian.publicKey, idx: i }), [W.pfGuardian]); live[i] = false; note("pusher-removed");
  };

  try {
    const stuck: MSeat[] = []; tick(2);
    for (step = 0; step < STEPS; step++) {
      driftStep(); const k = rnd(152); where = `op ${k}`; totalSteps++;
      if (k < 14) move(); else if (k < 18) { note("waits"); W.wait(1 + rnd(k === 14 ? 60 : 8)); }
      else if (k < 58) fillStep(); else if (k < 65) setKey(); else if (k < 68) deposit(); else if (k < 73) { const x = anySeat(); if (x) withdraw(x); }
      else if (k < 80) { const x = usual(); if (x) ask(x); }
      else if (k < 90) { const asked = open().filter((x) => x.wish), x = asked.length && rnd(10) ? pick(asked) : anySeat(); if (x) settle(x); }
      else if (k < 93) { const asked = open().filter((x) => x.wish), x = asked.length && rnd(8) ? pick(asked) : anySeat(); if (x) drop(x); }
      else if (k < 97) { if (rnd(3) === 0) squeeze(); else takeover(); }
      else if (k < 99) leaveAndBack(); else if (k < 100) removePusher();
      else if (k < 112) signRest(); else if (k < 130) restStep(); else if (k < 136) cancelStep();
      else if (k < 144) winnerStep(); else if (k < 148) whale(); else if (k < 151) shut(); else lowerCap();
      for (const x of open()) { const c = W.seatOf(x.s); if (c.seq !== x.seq || c.restBase !== x.rbase || c.restUsed !== x.rused) fail(`seat ${x.name}: number ${c.seq}, resting ${c.restBase} used ${c.restUsed.toString(16)}; the model ${x.seq}, ${x.rbase} used ${x.rused.toString(16)}`); }
      if (step % 25 === 0 && !W.conserved()) fail("money: the vault is not what portfolios and markets say");
    }
    // ---- everybody gets out ----
    for (const x of [...open()]) if (x.wish) { if (rnd(2)) settle(x, "right"); if (x.wish) { while (W.ts - x.wish.time <= 10n) W.wait(5); drop(x, x.s.kp); } }
    for (const x of [...open()]) if (x.pos !== 0n) {
      converge(60); if (rnd(4) === 0) { ask(x, { qty: MAX, worst: 0n, signer: x.s.kp }); settle(x, "right"); if (x.wish) { while (W.ts - x.wish.time <= 10n) W.wait(5); drop(x, x.s.kp); } }
      for (let i = 0; i < 4 && x.pos !== 0n; i++) if (!exitSeat(x)) { settleAll_(); converge(60); }
      where = `final ${x.name}`; if (x.pos !== 0n) { if (settled(x.s.pfl)) fail(`seat ${x.name} is left with position ${x.pos}, not broke, money ${moneyOf(x.s.pfl)}: it cannot get out`); stuck.push(x); }
    }
    settleAll_();
    // a portfolio that lost all its money: anybody may let Core close it (Core's op 12), which is what pays the others as far as it can
    const short = new Set<number>();
    for (let i = 0; i < 2; i++) for (const k of W.portfolios) if (!settled(k)) {
      const ix = W.refreshOf(k); ix.data = Buffer.from([12]); const s = W.send(ix); count("coreCloseBroke", s.ok); where = "close-broke";
      const x = open().find((y) => y.s.pfl.equals(k)); const m = x ? x.m : mk.findIndex((q) => q.p.lp.equals(k)); short.add(m);
      if (s.ok) { cut.add(m); if (x) { x.pos = W.size(M(x).p, x.s) as bigint; x.taken = true; } } if (!s.ok) note(`close-broke-refused-${s.code}`);
      settleAll_();
    }
    for (const x of [...open()]) {
      if (x.pos !== 0n) continue; where = `final ${x.name}`;
      if (!settled(x.s.pfl)) fail(`seat ${x.name} has no position and Core refuses to refresh it`);
      const cap = core.parsePortfolio(W.data(x.s.pfl)).capital as bigint;
      if (cap > 0n && !withdraw(x, cap, x.s.kp)) fail(`seat ${x.name} cannot take out its ${cap}`); const owed = unpaid(x.s.pfl);
      if (owed !== 0n) { // allowed only where somebody in this market could not pay
        if (!short.has(x.m) && !stuck.some((y) => y.m === x.m)) fail(`seat ${x.name} is owed ${owed} and nobody in its market is broke: it cannot close`); waiting++; note("seat-kept-open-by-an-unpaid-gain"); if (process.env.TRACE) console.log(`unpaid seed ${SEED} run ${run} seat ${x.name}: owed ${owed}, money ${cap}, CloseSeat ${W.send(ord.closeSeat(W.at(M(x).p), { wallet: x.s.kp.publicKey, portfolio: x.s.pfl }), [x.s.kp]).code}`); continue; }
      if (leave(x, x.s.kp)) outSeats++; else fail(`seat ${x.name} is left open`);
    }
    lost += stuck.length;
    where = "end"; if (!W.conserved()) fail("money at the end");
    mk.forEach((q, m) => { const oi = W.of(q.p.l.market.publicKey, "oiLong"), rest = open().filter((x) => x.m === m && x.pos !== 0n).length; if (!rest && oi !== 0n && !cut.has(m)) fail(`market ${m}: open interest ${oi} with every seat out`); });
    cuts += cut.size; runsDone++;
  } catch (e: any) {
    broke++; bad.push(e instanceof Disagree ? e.message : `seed ${SEED} run ${run} step ${step} ${where}: CRASH ${String(e?.stack ?? e).slice(0, 900)}`);
  }
}

const t0 = Date.now();
for (let run = 0; run < RUNS && bad.length < 5; run++) if (ONLYRUN === undefined || Number(ONLYRUN) === run) world(run);

const table = Object.entries(counts).map(([k, [a, b]]) => `${k} ${a}/${b}`).join(", "), share = fills ? undecided / fills : 0;
console.log(`counts (landed/refused): ${table}`);
const [rl, rr] = counts.restFill ?? [0, 0], [cl, cr] = counts.cancelResting ?? [0, 0];
console.log(`RESTING: ${seen["resting-signed"] ?? 0} orders signed, fills ${rl} landed / ${rr} refused, cancels ${cl} landed / ${cr} refused`);
console.log(`refused as predicted: ${JSON.stringify(refusedBy)}`);
console.log(`Core decided (not predicted): ${JSON.stringify(core_)}; ${undecided} undecided of ${fills} fills (${(100 * share).toFixed(1)} %)`);
console.log(`other: ${JSON.stringify(seen)}; takeovers ${takeovers}, seats out at the end ${outSeats}, left broke in a position (lost all its money) ${lost}, not closable for an unpaid gain ${waiting}, markets where Core closed a broke position ${cuts}; ${((Date.now() - t0) / 1000).toFixed(1)} s`);
check("ORDERSFUZZ.the-program-does-what-the-model-says", bad.length === 0, bad.length ? bad.join("\n     ") : `${runsDone} runs`);
check("ORDERSFUZZ.the-test-says-something", bad.length > 0 || ONLYRUN !== undefined || (share < 1 / 3 && (RUNS < 4 || (landedFills > 80 && (seen["settle-filled"] ?? 0) > 4 && (seen.replays ?? 0) > 2 && rl > 20 && rr > 40 && cl > 10 && cr > 0))), `share ${share}, fills landed ${landedFills}`);
console.log(`NUM seed ${SEED}, ${runsDone} runs of ${STEPS} steps (${totalSteps} steps, ${broke} stopped): ${fills} fills sent, ${landedFills} landed, ${seen["settle-filled"] ?? 0} wishes filled, ${takeovers} takeovers, ${bad.length} disagreements; CloseWinner landed ${winnersClosed}, openings refused by 1024 ${noRoom}, loss book compared ${lossChecks} times`);
finish("orders-fuzz");
void TOKEN;
