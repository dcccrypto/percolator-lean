/**
 * Random life of 2 or 3 pools that open only by priced orders, against a second model written from IFACE.md and the rules of the task, not from the program.
 * The model keeps for every seat: the next order number, the keys with their ends, state, wish, position and the average entry price (and the cash of all
 * fills). For every call it says "must land" or "must be refused" (with the codes IFACE.md names). Where Core's margin rules decide, it does not predict.
 * After Core's op 12 has closed a portfolio that lost all its money, the pool-holds-the-other-side check is off for that market, and a seat that is
 * still owed an unpaid gain there may stay open (Core refuses its CloseSeat, 119).
 * Resting orders (limit, stop loss, take profit) have a number of their own out of 64 (restBase, one bit each in restUsed), may wait long, and any order may
 * carry a trigger that every signed price has to reach. They are signed into a list, tried later (some must land, some must not) and cancelled at random.
 * Pools of a user's market keep a loss book (the model keeps its own, from its own positions and marks) that limits openings (1024) and lets anybody close
 * winners (op 21). Besides at a fill, a CloseWinner and a CloseUnder that closes, the book is looked at (and kept) by every SettleClose that has contracts to
 * close, also one that then ends without a trade at its worst price; a SettleClose with nothing to close leaves it alone. Openings stop while the relay is halted, the feed paused or the Pyth source retired (1034); the feed's own cap counts too (1051), and so does a feed without a price of the last 150 slots and 150 s (1034, orders that only close go on).
 * In phases the outside price of a user's market runs far one way while a rich seat fills the room.
 * Seats under their line are closed by lists (op 22, IFACE.md): the model says for each seat of the list, in order, whether it is left out,
 * closed against the pool (and at what price) or broke (Core's op 12). In the life of a run no broke seat is put in a list, because Core then scales a side of
 * the market; broke ones are closed in a stretch of their own after everybody is out, on new seats, with a buffer in the market.
 * A close on chain: on a Pyth feed the first price at least 12 s after the ask, settled until 20 s after it; an owner's own wish is dropped after more than 20 s. On a feed of our
 * pushers a post at least 130 slots after the ask, settled until 320 slots after it, and dropped only when they are over. A drop that does not name the relay of a Pyth market waits for both.
 * Op 21 lands when the pool has lost more than a fifth of its money or its own position is worth (rounded up) more than half of it, for a seat against the pool
 * with a record. For 150 slots only orders to close are filled for the seat, and the settle closes what the pool holds of the other side and the record covers: at the
 * worse of price and mark, no further than a tenth from the mark and no further than the seat can pay. It is never refused for the money of seat or pool.
 * The owner's wish is his own beside that, with a clock of its own: any size, any worst price, one at a time, dropped after more than 20 s and 320 slots. A SetKey ends it
 * only when both are over. Op 21 on a seat with a wish leaves the wish its own clock, exactly. A price late enough for the wish and
 * not yet for the pool's close fills the wish alone, near the mark, and the pool's close goes on. More than the
 * pool's part is closed only at a price for his own clock too, that holds his worst price, within a tenth of the mark, on a young mark, and as far as the seat's and the
 * pool's money carries it. What is left of his wish stays asked for; it stands alone when the pool's part is done or the pool's time is over, and then (as after a SetKey) is
 * filled only within a tenth of the mark: 1052 further away, and it stays. No money goes out and no order is filled then. `[16, 1]` closes the pool's part only.
 * A wish alone is filled as far as the pool's money goes, the rest stays asked for. Op 18 is gone: always refused. CloseSeat not in the slot of the opening.
 * Op 22 judges at the mark plus the gain up to a better source price, against a line above Core's on user markets, where the pool also takes contracts over. It takes a user market's price up to 150 slots
 * old, ops 16 and 23 one of 60. The pool's money is asked for the margin of what it holds after the close, on whichever side.
 * A pool that takes contracts over pays Core's trade fee (at the mark) on what it opens by that; the seats pay none.
 * Not covered: Core's own takeover of a seat by an ordinary wallet (the outsider's position would enter every sum of the model).
 * Changes of 25 Dec (c26, c26b): a close by force is never further than a tenth from the mark; a closing by list and a SetKey end all resting orders; a pool
 * that takes contracts over needs the margin and Core's fee at the highest price of the band; ops 21 and 23 count the gains still owed to the pool as its money;
 * a seat that owes more than it has goes whatever the source says; op 21 answers 1055 in a wind-down. Op 23 (CloseTwo) closes a long seat against a short one,
 * down to where the larger side is worth half of the pool's money, at the source's price held within 1 % of the mark, and no further than the money of the seat that pays goes, without a fee; a gain that nobody has paid yet does not count there and is no reason to refuse.
 * A fill carries its signers' time and is refused 20 s after it, however few slots have passed.
 * In `edgePhase` money and the booked loss are set by hand to about where these rules change, so that every seed meets each of them.
 * Env: SEED (1), RUNS (4), STEPS (260); LIE=1 (price rule off by one), 2 (numbers may repeat), 3 (key ends ignored), 4 (cancelled orders may still fill),
 * 5 (loss book ignored), 6 (CloseUnder fills at the mark less the fee, whatever the source says), 7 (a forced close can be dropped after 20 s, like an owner's wish), 8 (no order at all while the pool closes a seat), 9 (a look forgets a day at most), 10 (op 23 closes the whole smaller seat), 11 (a forced close has no limit), 12 (the source saves a seat under the maintenance margin too), 13 (a forced close takes only the pool's part, whatever the owner asked for), 14 (their worst price does not count in it),
 * 15 (the owner's wish has no clock of its own beside the pool's), 16 (nothing stays asked for after a close in part), 17 (op 22 asks the pool for the margin of its contracts and the seat's together),
 * 18 (op 23's price is not brought nearer for a seat that can hardly pay), 19 (a SetKey always ends a wish), 20 (a wish that stood beside a close by the pool is filled at any price), 21 (op 21 keeps the wish's older clock),
 * 22 (op 23 counts a gain that is not paid yet), 23 (op 21 starts the clock of the wish anew), 24 (the older wish waits for a price that is 130 slots younger than the pool's close),
 * 25 (the pool's close waits 130 slots, as an owner's wish), 26 (it takes no price over 60 slots), 27 (nor does op 23), 28 (op 21 passes again while the close still stands), 29 (the mark waits earlier),
 * 41 (op 23 goes down to half of the pool's money also while the mark is behind), 42 (op 22 closes a seat above Core's margin at any price),
 * 43 (a wish is dropped after 20 s on every market), 44 (a silent feed stops no opening), 45 (a wish is filled at a post 129 slots after it) must fail; TRACE=1 prints the Core decisions.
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
import { LegOff, PflOff } from "../../core2/constants.js";

const SEED = Number(process.env.SEED ?? 1), RUNS = Number(process.env.RUNS ?? 4), STEPS = Number(process.env.STEPS ?? 260), LIE = Number(process.env.LIE ?? 0), ONLYRUN = process.env.ONLYRUN;
/** an owner's wish on a feed of our pushers: slots until the first post that fills it, and to the last slot in which it is filled */
const DELAY = 130n, LIFE = 320n; let seed = 0n; const rnd = (n: number) => { seed = (seed * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n); return Number((seed >> 33n) % BigInt(n)); };
const pick = <T>(x: T[]): T => x[rnd(x.length)], abs = (x: bigint) => (x < 0n ? -x : x), min = (a: bigint, b: bigint) => (a < b ? a : b), max = (a: bigint, b: bigint) => (a > b ? a : b);

// Core's own refusals (margin, leverage, money, its band around the mark): the codes are Core's, below our programs' 1000, plus 1025 ("as today").
// 103 bad params (a takeover against a position of the other side), 106 no young mark, 107 margin, 108 money, 114 market's OI limit, 116 position healthy, 130 price too far from the mark.
const coreCode = (c: any) => [103, 106, 107, 108, 114, 116, 130, 1025].includes(c);
const counts: Record<string, [number, number]> = {}, core_: Record<string, number> = {}, refusedBy: Record<string, number> = {};
const bad: string[] = []; const seen: Record<string, number> = {};
let fills = 0, landedFills = 0, undecided = 0, winnersClosed = 0, noRoom = 0, lossChecks = 0, lost = 0, waiting = 0, cuts = 0, outSeats = 0, totalSteps = 0, runsDone = 0, broke = 0;
let uClosed = 0, uBroke = 0, uOut = 0, uUndecided = 0, uCapped = 0, uAtSource = 0, uOldOrders = 0, uTaken = 0, uBand = 0, uSpared = 0; const uWhy: Record<string, number> = {};
/** closings where the floor of the price left an unbooked gain with the seat */
let uBookedOnly = 0;
let twoLanded = 0, twoRefused = 0;
const note = (k: string) => { seen[k] = (seen[k] ?? 0) + 1; };
class Disagree extends Error {}

type MSeat = { s: Seat; w: number; m: number; name: string; seq: bigint; used: Set<bigint>; keys: ({ kp: Keypair; end: bigint } | null)[]; wish: null | { qty: bigint; worst: bigint; slot: bigint; time: bigint; /** the slot of the owner's own wish; while `forced`, `slot` is the one of the pool's close */ own: bigint; /** it stood beside a close by the pool, or a key was changed since: only within a tenth of the mark */ near: boolean; /** state 2: the pool closes this seat (op 21); qty 0: the owner asked for nothing */ forced: boolean };
  pos: bigint; entry: bigint; cash: bigint; dep: bigint; out: bigint; taken: boolean; old: Keypair[]; open: boolean;
  /** resting numbers: where the 64 begin, the bits of those that are over; cancelled: those that a cancel ended; gone: every one ever filled or cancelled */ rbase: bigint; rused: bigint; cancelled: Set<bigint>; gone: Set<bigint> };
type Mkt = { p: GPool; user: boolean; spread: bigint; truth: bigint; /** the loss book as of the last look */ loss: bigint; seenMark: bigint; seenSlot: bigint; /** openings are stopped */ stopped: string; feedCap: bigint };
const DAY = 216_000n, max0 = (v: bigint) => (v > 0n ? v : 0n);
type Intent = { seq: bigint; signer: Keypair; qty: bigint; worst: bigint | null; buys: boolean; ro: boolean; made: bigint; last: bigint; seen: bigint; px: bigint[]; idx: number[]; keys: Keypair[]; set: PublicKey; cap: bigint; orderSeat: PublicKey; ixSigned?: any; rest?: boolean; trigger?: bigint; above?: boolean; /** a flag that does not exist is set in the signed bytes */ flag16?: boolean; /** the signers' clock, else now */ time?: bigint };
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
    const now = W.data(x.s.seat), want = Buffer.from(old); want.writeBigUInt64LE(x.seq, 8); want[6] = x.wish ? (x.wish.forced ? 2 : 1) : 0; want.writeBigUInt64LE(x.rbase, 304); want.writeBigUInt64LE(x.rused, 312);
    if (x.wish) { want.writeBigUInt64LE(x.wish.qty, 112); want.writeBigUInt64LE(x.wish.worst, 120); want.writeBigUInt64LE(x.wish.slot, 128); want.writeUInt32LE(Number(x.wish.time), 136); want.writeUInt32LE(Number(x.wish.own), 140) /* the wish's own slot */; if (x.wish.qty === 0n) now.copy(want, 140, 140, 144); /* of a wish that ended beside the pool's close it says nothing */ want[7] = !x.wish.forced && x.wish.near ? 1 : 0; }
    else { now.copy(want, 112, 112, 144); want[7] = 0; } // what stays of an ended wish says nothing, but its clock is gone
    x.keys.forEach((k, i) => { const at = 144 + 40 * i; if (k) { k.kp.publicKey.toBuffer().copy(want, at); want.writeBigUInt64LE(k.end, at + 32); } else { want.fill(0, at, at + 32); now.copy(want, at + 32, at + 32, at + 40); } });
    if (!now.equals(want)) { const d = [...now.keys()].filter((i) => now[i] !== want[i]); fail(`seat ${x.name}: bytes ${d[0]}..${d[d.length - 1]} differ from the model (chain number ${now.readBigUInt64LE(8)}, model ${x.seq}, state ${now[6]})`); }
    if (x.seq < old.readBigUInt64LE(8)) fail(`seat ${x.name}: its number went back`);
  };
  /** checks 2, 3, 4, 7 and the positions; `inv` are the seats of the call */
  let refreshed = false; // the call was left out, but Core's Refresh of the two portfolios stood before it in the transaction
  const after = (before: ReturnType<typeof snap>, ok: boolean, inv: MSeat[]) => {
    const skip = refreshed; refreshed = false;
    for (const t of before) {
      if (skip && /^(market|pool)\d|portfolio$/.test(t.id)) continue;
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
      // the book of a user's market has written down what the pool holds, contracts and side, after every fill and every close by op 22 (one contract of rounding where Core has cut a side and op 23 closed two seats)
      if (q.user && W.of(q.p.l.market.publicKey, "status") === 0n) { const word = W.data(q.p.rcfg).readBigUInt64LE(416) as bigint, has = W.has(q.p) as bigint, then = (word >> 63n ? 1n : -1n) * (word & ((1n << 62n) - 1n)); if (word === 0n ? has !== 0n : abs(then - has) > (cut.has(m) ? 1n : 0n)) fail(`market ${m}: the pool holds ${has}, its book has ${word === 0n ? "nothing" : then}`); }
      if (cut.has(m)) return;
      if (lp !== -sum) fail(`market ${m}: the pool holds ${lp}, the seats ${sum}`);
      if (W.of(q.p.l.market.publicKey, "oiLong") !== longs || longs !== shorts) fail(`market ${m}: open interest ${W.of(q.p.l.market.publicKey, "oiLong")}, longs ${longs}, shorts ${shorts}`);
      if (recL > posL || recS > posS) fail(`market ${m}: records ${recL}/${recS} above the positions ${posL}/${posS}`);
    });
  };
  const count = (kind: string, ok: boolean) => { (counts[kind] ??= [0, 0])[ok ? 0 : 1]++; };
  /** `no`: the rules that the call breaks, each with the codes allowed for it (null = any). Returns whether it landed. */
  const judge = (kind: string, s: any, no: { why: string; code: number | string | null }[], mayCore: boolean, detail = "") => {
    // "idle": the program leaves the call out: it lands and changes nothing at all (`after` compares every account of a call that did not count). For op 23 the errors come first
    const idle = no.filter((n) => n.code === "idle"); if (idle.length && (kind !== "closeTwo" || idle.length === no.length)) {
      if (!s.ok) fail(`${kind} refused with ${s.code}, the model says there is nothing to do: ${idle.map((n) => n.why).join(", ")} ${detail}`); s.ok = false; refreshed = kind !== "closeTwo"; count(kind, false); for (const n of idle) refusedBy[`${kind}:${n.why}`] = (refusedBy[`${kind}:${n.why}`] ?? 0) + 1; return false; }
    no = no.filter((n) => n.code !== "idle"); count(kind, s.ok);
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
  /** the pool's contracts and a seat's record as far as it stands for its position, as the chain has them */
  const lpSize = (m: number) => W.size(mk[m].p, { pfl: mk[m].p.lp }) as bigint;
  const recFor = (x: MSeat): bigint => { const r = W.get(recKey(x)) ? (W.recOf(M(x).p, x.s.pfl) as bigint) : 0n; return (x.pos > 0n ? r > 0n : r < 0n) ? r : 0n; };
  const poolPos = (m: number) => -open().filter((y) => y.m === m).reduce((a, y) => a + y.pos, 0n);
  /** the pool's settled money; the caller has refreshed it */
  const poolMoney = (m: number) => { const c = core.parsePortfolio(W.data(mk[m].p.lp)); return (c.capital + c.totalLockedMm) as bigint; };
  /** the loss as a look of now would book it, before a trade changes the pool's position */
  const look = (m: number, E: bigint) => {
    if (LIE === 5) return 0n; const q = mk[m], fade = ((E / 10n) * min(W.slot - q.seenSlot, LIE === 9 ? DAY : 365n * DAY)) / DAY, was = max0(q.loss - fade), gone = poolPos(m) * (q.seenMark - mark(m));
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
      waits(q, () => W.send((W as any).priceIxs(q.p.l)));
    }
  };
  /** the mark of a user's market never goes further against a pool that is past its stop, however little it holds, and never by more than a tenth or a 1500th a slot */
  const waits = (q: Mkt, crank: () => any) => {
    const m = mk.indexOf(q); if (!q.user || cut.has(m) || !settled(q.p.lp)) { crank(); return; }
    const was = mark(m), pos = lpSize(m), E = poolMoney(m) + (W.owed(q.p) as bigint), loss = look(m, poolMoney(m)), held = (abs(pos) * was + U - 1n) / U, far = (a: bigint, b: bigint) => abs(a - b) * 1000n > b * 5n;
    const line = LIE === 29 ? E / 7n : E / 5n, past = (loss > line && far(loss, line)) || (held > E / 2n && far(held, E / 2n)), r = crank(), now = mark(m);
    if (now === was) { if (past && pos !== 0n && (q.truth > was) === (pos < 0n) && q.truth !== was && r.ok) note("the-mark-waits"); return; }
    if (pos === 0n) return; // an empty pool: also an empty market, which goes where the feed is
    if (past && (now > was) === (pos < 0n)) fail(`market ${m}: the mark went from ${was} to ${now} against a pool past its stop [holds ${pos}, loss ${loss} of ${E}]`);
    if (abs(now - was) * 1500n > was * 150n + 1500n) fail(`market ${m}: the mark went from ${was} to ${now} at once`); note(past ? "the-mark-comes-back" : "the-mark-moves");
  };
  /** cranks until the marks are at the outside prices, or n times */
  const converge = (n: number) => { for (let i = 0; i < n; i++) { const late = mk.filter((q) => q.stopped !== " retired" && W.markOf(q.p) !== q.truth); /* a retired source's mark follows nothing: waiting for it only makes it too old to get out */ if (!late.length) return; tick(16 + rnd(5), i % 8 === 7 ? mk : late); } };
  /** Core's Refresh; false: Core refuses it because the position has lost more than the free money (107) */
  const settled = (k: PublicKey) => { const h = W.held(k); if (!h.length) return true; const s = W.send(W.refreshOf(k)); if (!s.ok && s.code !== 107) fail(`Core Refresh refused with ${s.code}`); return s.ok as boolean; };
  /** a flat place that still holds a gain Core has not paid (the loser has not paid it in) */
  const unpaid = (k: PublicKey): bigint => core.parsePortfolio(W.data(k)).legs.reduce((a: bigint, l: any) => a + (l.side === 0 ? BigInt.asIntN(64, l.posPnl) : 0n), 0n);
  const settleAll_ = () => { for (let i = 0; i < 3; i++) for (const k of W.portfolios) settled(k); };
  /** the gains that the market owes a portfolio, with a position or without one */
  const owedTo = (k: PublicKey): bigint => core.parsePortfolio(W.data(k)).legs.reduce((a: bigint, l: any) => a + BigInt.asIntN(64, l.posPnl), 0n);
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
    { const w = nowWish(x); rule(w !== null && !(w.forced && q.ro && LIE !== 8), "asked", ord.OERR.busy); }
    rule(W.ts > (q.time ?? W.ts) + 20n, "signed-before-a-halt", ord.OERR.expired);
    rule(!q.orderSeat.equals(x.s.seat), "other-seat", ord.OERR.badSeat);
    rule(q.ro && !e.against, "reduce-only-wrong-side", null);
    // the price
    const b = base(x, q.buys, q.px), atLeast = e.opening ? withSpread(x, q.buys, b) : b + (LIE === 1 ? (q.buys ? 1n : -1n) : 0n), past = (v: bigint, w: bigint) => (q.buys ? v > w : v < w);
    const worst = q.worst ?? (q.buys ? 1_000_000_000_000n : 1n);
    rule(past(atLeast, worst), "worst-price", ord.OERR.worstPrice);
    let unsure = e.opening && !past(atLeast, worst) && past(withSpread(x, q.buys, b) + (q.buys ? 1n : -1n) * ((b * 200n) / 10_000n), worst); // the crowd fee is not ours to know
    let nearRoom = false, roomText = "";
    if (e.opening) {
      rule(M(x).stopped !== "", "stopped", 1034); if (M(x).user && !q.ro && LIE !== 44) { const g = PF.parseFeed(W.data(p.src.key)); rule(g.price === 0n || W.slot - g.publishSlot > 150n || W.ts > g.aggTime + 150n, "silent-feed", 1034); }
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
    const ix = W.fillIx(x.s, { px: q.px, idx: q.idx, keys: q.keys, set: q.set, cap: q.cap, seen: q.seen, time: q.time === undefined ? undefined : Number(q.time) });
    const s = W.by(q.keys[0], [signed, ...W.fresh_(p, x.s), ix], q.keys); fills++;
    const detail = `[${q.buys ? "buy" : "sell"} ${q.qty}${q.ro ? " ro" : ""} pos ${x.pos} px ${q.px.join("/")} mark ${m0} spread ${M(x).spread} worst ${q.worst} cap ${q.cap} slot ${slot} seen ${q.seen} made ${q.made} last ${q.last} number ${q.seq}/${x.seq}${q.rest ? ` resting, base ${x.rbase} used ${x.rused.toString(16)}` : ""}${trig || q.above ? ` trigger ${q.above ? ">=" : "<="} ${trig}` : ""}${roomText}${M(x).stopped}]`;
    if (poor) { if (s.ok || s.code !== 107) fail(`a fill of a broke portfolio: ${s.ok ? "landed" : `refused ${s.code}`} ${detail}`); undecided++; count(kind, false); core_[`${kind}:107:broke`] = (core_[`${kind}:107:broke`] ?? 0) + 1; }
    // a Pyth pool has no book, but its own limits of size, leverage and lock answer 1024 or 1035 too: margin's matter, not predicted
    else if (!M(x).user && e.opening && !no.length && !s.ok && (s.code === 1024 || s.code === 1035)) { undecided++; count(kind, false); core_[`${kind}:${s.code}:pool-limit`] = (core_[`${kind}:${s.code}:pool-limit`] ?? 0) + 1; }
    else if (nearRoom && no.every((n) => n.why === "cap") && !s.ok && s.code === 1024) { undecided++; noRoom++; count(kind, false); }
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
      trade(x, e.dq, px); if (x.wish) { note("own-close-while-the-pool-closes"); if (x.pos === 0n) { note("free-by-an-own-close"); x.wish = null; } } replays.push({ x, q: { ...q, ixSigned: signed } }); if (replays.length > 30) replays.shift();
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
    const x = usual(); if (!x) return; if (M(x).user && rnd(12) === 0) { note("silent-feed"); tick(1); W.wait(pick([100, 149, 150, 151, 160, 400])); fill(x, goodIntent(x)); return; } if (rnd(3) === 0) converge(30); if (W.slot - ticked > 20n) tick(1);
    if (rnd(2)) { if (rnd(3) === 0) { const q = goodIntent(x); if (rnd(3) === 0) { q.made = W.slot; W.wait(1 + rnd(10)); q.last = W.slot + BigInt(rnd(3)); q.seen = max(q.made, W.slot - BigInt(rnd(11))); }
        const e = effect(x, q), b = base(x, q.buys, q.px); if (rnd(2)) q.worst = e.opening ? withSpread(x, q.buys, b) + (q.buys ? 1n : -1n) * (b / 40n) : b;
        if (rnd(3) === 0) { let longs = 0n, sum = 0n; for (const y of open().filter((y) => y.m === x.m)) { const z = y === x ? y.pos + e.dq : y.pos; sum += z; if (z > 0n) longs += z; } q.cap = ((longs + (sum < 0n ? -sum : 0n)) * mark(x.m)) / U + BigInt(1 + rnd(1000)); }
        fill(x, q); } else fill(x, rnd(4) ? goodIntent(x) : triggered(goodIntent(x), true)); return; }
    const q = goodIntent(x), how = pick(["number", "stranger", "otherkey", "oldkey", "expired", "future", "oldseen", "beforeorder", "apart", "twice", "swapped", "set", "worst", "cap", "money", "otherseat", "replay", "pusher", "zero", "rokind", "far", "halt", "halt", "trigger", "dirless", "flag", "restnumber", "replay"]);
    if (how === "number") q.seq = x.seq + (rnd(2) && x.seq > 0n ? -1n : 1n);
    else if (how === "stranger") q.signer = stranger;
    else if (how === "otherkey") q.signer = pick(open().filter((y) => y !== x)).s.key;
    else if (how === "oldkey") { const dead = [...x.old, ...x.keys.filter((k) => k && W.slot > k.end).map((k) => k!.kp)]; if (!dead.length) return; q.signer = pick(dead); }
    else if (how === "expired") { q.made = W.slot - 2n; q.last = W.slot - 1n; }
    else if (how === "future") q.seen = W.slot + 1n;
    else if (how === "oldseen") { q.made = W.slot - 14n; q.seen = W.slot - 11n - BigInt(rnd(3)); }
    else if (how === "beforeorder") q.seen = W.slot - 1n;
    else if (how === "halt") { q.time = W.ts - BigInt(pick([0, 20, 21, 25, 18_000])); note("signed-a-while-ago"); }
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
  const ready = (r: Rest) => r.x.open && isFree(r.x, r.q.seq) && isLive(r.x, r.q.signer.publicKey) && (!nowWish(r.x) || nowWish(r.x)!.forced && r.q.ro) && r.q.last >= W.slot && (!r.q.ro || (r.x.pos !== 0n && r.q.buys === r.x.pos < 0n));
  /** all resting orders of the seat end: the window of 64 goes on */
  const endResting = (x: MSeat) => { for (let i = 0n; i < 64n; i++) if (isFree(x, x.rbase + i)) { x.cancelled.add(x.rbase + i); x.gone.add(x.rbase + i); } x.rbase += 64n; x.rused = 0n; };
  const cancel = (x: MSeat, which: "all" | bigint[], who: Keypair) => {
    where = `cancelResting ${x.name}`; const no: { why: string; code: number | null }[] = []; if (!isLive(x, who.publicKey)) no.push({ why: "key", code: ord.OERR.notTrader });
    const ix = ord.cancelResting(W.at(M(x).p), { seat: x.s.seat, signer: who.publicKey, restBase: x.rbase, which }), before = snap(), s = W.send(ix, [who]);
    if (judge("cancelResting", s, no, false, `[${which === "all" ? "all" : which.map((n) => n - x.rbase).join(",")} base ${x.rbase} used ${x.rused.toString(16)}]`)) {
      if (which === "all") endResting(x); else for (const n of which) { if (isFree(x, n)) { x.cancelled.add(n); x.gone.add(n); } x.rused |= 1n << (n - x.rbase); }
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
  /** the pool's close without the owner's wish beside it */
  const noOwn = (w: NonNullable<MSeat["wish"]>) => ({ ...w, qty: 0n, worst: 0n, own: w.slot });
  /** what counts now: when the time of the pool's close is over and the owner's wish came later and still has some, that one stands alone */
  const nowWish = (x: MSeat): MSeat["wish"] => { const w = x.wish; if (!w || !w.forced || W.slot - w.slot <= 150n || w.qty === 0n || W.slot - w.own > LIFE) return w; note("own-wish-outlives-the-pools-close"); return { ...w, slot: w.own, forced: false, near: true }; };
  const setKey = (x = anySeat(), place = rnd(4), removes = rnd(3) === 0) => {
    if (!x) return; where = `setKey ${x.name}`; const k = removes ? undefined : Keypair.generate(), end = k ? pick([MAX, MAX, W.slot + BigInt(rnd(4)), W.slot + BigInt(5 + rnd(60)), W.slot - 1n]) : 0n;
    const who = rnd(8) ? x.s.kp : rnd(2) ? stranger : x.keys.find((y) => y)?.kp ?? stranger, ix = ord.setKey(W.at(M(x).p), { wallet: x.s.kp.publicKey, place, key: k?.publicKey, keyEnd: end });
    if (who !== x.s.kp) ix.keys[2] = { ...ix.keys[2], pubkey: who.publicKey };
    const before = snap(), s = W.send(ix, [who]);
    if (judge("setKey", s, who === x.s.kp ? [] : [{ why: "not-the-wallet", code: ord.OERR.notTrader }], false)) { const was = x.keys[place]; if (was) x.old.push(was.kp); x.keys[place] = k ? { kp: k, end } : null; bump(x); endResting(x); const w = nowWish(x); if (w && w.qty > 0n) { /* it ends when no price can fill it any more; before that it would be a look at the price first */ const ends = LIE === 19 || (W.slot > w.own + LIFE && W.ts > w.time + 20n); note(ends ? (w.forced ? "a-key-ends-the-wish-beside-the-pools" : "a-key-ends-a-wish") : "a-key-leaves-the-wish"); x.wish = ends ? (w.forced ? noOwn(w) : null) : w.forced ? w : { ...w, near: true }; } }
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
    const no: { why: string; code: number | null }[] = []; if (who !== x.s.kp) no.push({ why: "not-the-wallet", code: ord.OERR.notTrader }); const w = nowWish(x); if (w && !w.forced) no.push({ why: "asked", code: ord.OERR.busy }); if (w?.forced) note("money-out-while-the-pool-closes"); if (w && !w.forced && x.wish!.forced) note("no-money-out-when-the-pools-time-is-over"); if (a > cap && x.pos === 0n) no.push({ why: "too-much", code: null });
    const before = snap(), s = W.takeOut(x.s, a, who);
    if (judge("withdraw", s, no, x.pos !== 0n, `[${a} of ${cap}, pos ${x.pos}]`)) x.out += a;
    after(before, s.ok, [x]); return s.ok as boolean;
  };
  const ask = (x: MSeat, o: { qty?: bigint; worst?: bigint; signer?: Keypair } = {}) => {
    where = `ask ${x.name}`; const dead = [...x.old, stranger], signer = o.signer ?? (rnd(8) ? (rnd(3) ? x.keys.find((y) => y)?.kp ?? x.s.kp : x.s.kp) : pick(dead));
    const qty = o.qty ?? (rnd(3) ? MAX : BigInt(1 + rnd(5)) * U), t = M(x).truth, worst = o.worst ?? (rnd(4) ? 0n : near(t, 100)), no: { why: string; code: number | null }[] = [];
    if (!isLive(x, signer.publicKey)) no.push({ why: "key", code: ord.OERR.notTrader }); const beside = !!x.wish?.forced && x.wish.qty === 0n; if (x.wish && !beside) no.push({ why: "asked", code: ord.OERR.busy });
    const before = snap(), s = W.ask(x.s, { qty, worst: worst || undefined, signer });
    if (judge("ask", s, no, false)) { if (beside && liveForced(x)) { note("asked-beside-the-pools-close"); x.wish = { ...x.wish!, qty, worst, own: W.slot, time: W.ts }; } else x.wish = { qty, worst, slot: W.slot, own: W.slot, time: W.ts, near: false, forced: false }; bump(x); }
    after(before, s.ok, [x]);
  };
  /** a close by the pool that can still be filled */
  const liveForced = (x: MSeat) => !!x.wish?.forced && W.slot - x.wish.slot <= 150n;
  /** lets the chain's clock come to `s` seconds after the wish: exactly there, or a little past */
  const until = (w: { time: bigint }, s: bigint) => { while (W.ts < w.time + s) W.wait(3); };
  const drop = (x: MSeat, signer?: Keypair) => {
    where = `drop ${x.name}`; const names = rnd(2) === 0, pyth = names && !M(x).user, k = signer ?? (rnd(8) ? (rnd(2) ? x.keys.find((y) => y)?.kp ?? x.s.kp : x.s.kp) : pick([...x.old, stranger])), no: { why: string; code: number | null }[] = [];
    if (!isLive(x, k.publicKey)) no.push({ why: "key", code: ord.OERR.notTrader }); const w = nowWish(x), part = !!w?.forced && liveForced(x) && LIE !== 7; if (!w) no.push({ why: "no-wish", code: null }); else if (part && w.qty === 0n) no.push({ why: "forced", code: ord.OERR.notYet }); else if (!(w.forced && !liveForced(x)) && (W.ts - w.time <= 20n || (!pyth && LIE !== 43 && W.slot - w.own <= LIFE))) no.push({ why: "too-early", code: ord.OERR.notYet });
    const before = snap(), s = W.drop(x.s, k, names ? M(x).p.l.oracleCfg.publicKey : undefined); if (pyth && s.ok && W.slot - w!.own <= LIFE) note("pyth-drop-by-its-relay");
    if (judge("drop", s, no, false, x.wish ? `[${x.wish.forced ? "forced, " : ""}${W.ts - x.wish.time} s, ${W.slot - x.wish.slot} slots since]` : "")) { if (w!.forced) note(part ? "drop-of-the-own-part" : "drop-of-a-forced-wish"); x.wish = part ? noOwn(w!) : null; }
    after(before, s.ok, [x]);
  };
  const settle = (x: MSeat, how?: string) => {
    const q = M(x), p = q.p, no: { why: string; code: number | string | null }[] = []; let price = 0n, account: PublicKey = p.src.key, conf = 0n, w = x.wish, ownTime = true;
    how ??= pick(["right", "right", "right", "right", "early", "second", "foreign", "late", "asis"]); if (!w) no.push({ why: "no-wish", code: "idle" });
    if (q.user) {
      if (w && (how === "right" || how === "early")) { const due = w.forced && (w.qty === 0n || rnd(4) === 0) ? W.slot : w.own + DELAY; /* the pool's close waits for nothing */ if (how === "right" && W.slot < due) tick(Number(due - W.slot)); if (how === "right") { tick(1); if (rnd(3) === 0) W.wait(rnd(10)); } else tick(1); }
      else if (w && how === "late") { tick(W.slot < w.slot + DELAY && !w.forced ? Number(w.slot + DELAY + 1n - W.slot) : 1); W.wait(w.forced && rnd(2) ? 148 + rnd(5) : 61 + rnd(5)); if (!w.forced && rnd(4) === 0 && W.slot < w.own + LIFE) { tick(Number(w.own + LIFE - W.slot) + rnd(2)); } }
      if (how === "foreign") { const other = mk.find((y) => y !== q)!; account = other.p.src.key; no.push({ why: "other-feed", code: null }); }
      const f = PF.parseFeed(W.data(p.src.key)); price = f.price; conf = f.conf; w = nowWish(x); ownTime = !w || LIE === 15 || (f.publishSlot >= (LIE === 24 && w.forced ? max(w.own, w.slot) : w.own) + DELAY - (LIE === 45 ? 1n : 0n) && (!w.forced || (W.slot - f.publishSlot <= 60n && W.slot - w.own <= LIFE))); if (w?.forced && !ownTime) note(W.slot - w.own > LIFE ? "own-wish-is-over-beside-the-pools" : f.publishSlot >= w.own + DELAY ? "price-too-old-for-the-own-wish" : "price-before-the-own-wish");
      if (w?.forced && W.slot - f.publishSlot > 60n && W.slot - f.publishSlot <= 150n) note("pools-close-at-an-old-price"); if (w?.forced && f.publishSlot <= w.slot) note("pools-close-at-a-known-price");
      if (w && !((w.forced && LIE !== 25 || f.publishSlot >= w.slot + DELAY - (LIE === 45 ? 1n : 0n)) && W.slot - f.publishSlot <= (w.forced && LIE !== 26 ? 150n : 60n))) no.push({ why: "post-time", code: ord.OERR.notYet });
      if (w && W.slot - w.slot > (w.forced ? 150n : LIFE)) no.push({ why: "wish-too-old", code: w.forced ? "idle" : ord.OERR.notYet });
    } else {
      price = near(q.truth, rnd(3) ? 5 : 60);
      if (w) {
        const due = w.time + 12n;
        if (how === "late") until(w, 21n); else { until(w, 12n); if (rnd(6) === 0) until(w, 20n + BigInt(rnd(2))); }
        let ts = due, prev = due - 1n; if (how === "early") { ts = due - 1n - BigInt(rnd(2)); prev = ts - 1n; } else if (how === "second") { prev = due + BigInt(rnd(2)); ts = prev + 1n; if (ts > W.ts) W.wait(5); } else if (how !== "asis") { ts = due + BigInt(rnd(2)); if (ts > W.ts) ts = due; prev = due - 1n - BigInt(rnd(2)); }
        if (W.slot - ticked > 20n) tick(1); // the wait was long: a young mark again (the clock of seconds stays)
        account = W.pythAt(p, price, ts, prev);
        if (!(prev < due && due <= ts)) no.push({ why: "not-the-first-price", code: ord.OERR.notYet }); if (W.ts > w.time + 20n) no.push({ why: "too-late", code: ord.OERR.notYet });
      } else account = W.pythAt(p, price, W.ts);
      if (how === "foreign") { W.patch(account, (b: Buffer) => b.fill(9, 41, 73)); no.push({ why: "other-feed", code: null }); }
    }
    where = `settle(${how}) ${x.name}`; const m0 = mark(x.m), sells = x.pos > 0n, worseOf = sells ? min(price, m0) : max(price, m0), poor = !settled(x.s.pfl) || !settled(p.lp), t = core.parseMarket(W.data(p.l.market.publicKey));
    const has = poor ? 0n : moneyOf(x.s.pfl), gain = poor ? 0n : owedTo(x.s.pfl), all = abs(x.pos), band = (m0 * (t.imBps - t.mmBps)) / 10_000n, tenth = min(band, m0 / 10n), far = abs(worseOf - m0), odd = cut.has(x.m);
    /** the margin of what is left of the position, and how far from the mark the seat can pay for a close of `n` with `money`. Who pays a price outside the band needs the opening margin of the rest (Core's rule); a close by the pool never has such a price */
    const keeps = (n: bigint) => { const y = all - n; return y <= 0n ? 0n : max(t.minMm, (y * m0 * (far > band && !w?.forced ? t.imBps : t.mmBps)) / (U * 10_000n) + 1n); }, reach = (n: bigint, money: bigint) => (n === 0n ? 0n : (max0(money - keeps(n)) * U) / n);
    // what the pool can take: what it holds of the other side always; more as far as its money has the opening margin of what it then holds, and Core's fee at the band's end
    const pool = lpSize(x.m), ours = max0(sells ? -pool : pool), poolHas = poor ? 0n : poolMoney(x.m), needs = (n: bigint) => { const y = ours > 0n ? max0(n - ours) : abs(pool) + n; return (y === 0n ? 0n : max(t.minMm, (y * m0 * t.imBps) / (U * 10_000n))) + (n * (m0 + band) * t.tradeFeeBps) / (U * 10_000n); };
    /** least and most that the pool takes of `n`: the least for a program that keeps a thousandth back */
    const takes = (n: bigint): [bigint, bigint] => { const sure = min(n, ours); if (n <= ours) return [n, n]; if (needs(n) + 10n <= poolHas) return [n, n]; let lo = sure, hi = n; while (hi - lo > 1n) { const c = (lo + hi) / 2n; if (needs(c) <= poolHas + 10n) lo = c; else hi = c; } const most = needs(hi) <= poolHas + 10n ? hi : lo, /* Core's fee for what goes, not for what was asked for */ each = t.imBps + (t.tradeFeeBps * (10_000n + t.imBps - t.mmBps) + 9_999n) / 10_000n, free = max0(poolHas - needs(ours) - (ours > 0n || pool === 0n ? 0n : needs(0n)) - 10n), y = max0(((free * 998n) / 1_000n) * U * 10_000n / (m0 * each) - 10n), least = y * m0 * t.imBps < t.minMm * U * 10_000n || odd ? sure : min(n, ours + y); return [least, most]; };
    const part = w?.forced ? min(min(ours, abs(recFor(x))), all) : 0n, wants = w ? min(w.qty, all) : 0n, holds = !w || w.worst === 0n || LIE === 14 || !(sells ? worseOf < w.worst : worseOf > w.worst), young = W.slot - W.of(p.l.market.publicKey, "lastOracleSlot") <= W.of(p.l.market.publicKey, "maxStaleness");
    let least = 0n, most = 0n, why = "";
    if (w && !w.forced) { if (far <= band) [least, most] = takes(wants); else least = most = min(wants, ours); }
    else if (w) { least = most = part; if (wants > part && LIE !== 13) { const [a, b] = takes(wants); why = how === "part" ? "not-asked-for" : !ownTime ? "too-early" : far > tenth ? "too-far-from-the-mark" : !holds ? "worst-price-missed" : !young ? "old-mark" : b <= part ? "too-much-for-the-pool" : reach(b, has) + 2n < far ? "too-much-for-the-seat" : "";
      if (!why) { most = b; if (a > part && reach(a, has) >= far + 2n && reach(b, has) >= far + 2n) least = a; } note(why ? `forced-own-${why}` : w.worst ? "forced-with-the-owners-own-at-a-worst-price" : "forced-with-the-owners-own"); } }
    const missed = !!w && !w.forced && w.worst !== 0n && !holds; if (w && !w.forced && w.near && all > 0n && !missed && far > tenth && LIE !== 20) { no.push({ why: "only-near-the-mark", code: ord.OERR.notYet }); note("near-only"); }
    const asks = w ? (w.forced ? most > 0n : all > 0n) : false, sure = least === most, loss = q.user && !poor ? look(x.m, poolMoney(x.m)) : 0n, before = snap(), s = how === "part" ? W.send([...W.fresh_(p, x.s), ord.settleClose(W.at(p), { seat: x.s.seat, portfolio: x.s.pfl, relayCfg: p.l.oracleCfg.publicKey, price: account, poolPart: true })]) : W.settleAsk(x.s, account);
    const detail = `[pos ${x.pos} money ${has}+${gain} pool ${pool} money ${poolHas} rec ${recFor(x)} price ${price} mark ${m0} wish ${w?.qty}/${w?.worst}${w?.forced ? ` forced, the pool's part ${part}` : ""} takes ${least}..${most} ${why} ${w ? `asked slot ${w.slot} own ${w.own} time ${w.time}` : ""} now ${W.slot}/${W.ts}]`;
    if (poor) { if (s.ok || s.code !== 107) fail(`a settle of a broke portfolio: ${s.ok ? "landed" : `refused ${s.code}`} ${detail}`); count("settle", false); core_["settle:107:broke"] = (core_["settle:107:broke"] ?? 0) + 1; }
    else if (!s.ok && !no.length && !odd && young && least > 0n && !missed && gain === 0n && (w!.forced || reach(least, has) >= far + 2n && reach(most, has) >= far + 2n)) fail(`a settle is refused (${s.code}) that Core could take ${detail}\n     ${s.logs.slice(-6).join("\n     ")}`);
    else if (judge("settle", s, no, true, detail)) {
      const ev = events(s.logs).filter((v: bigint[]) => v[0] === 171n), moved = (W.size(p, x.s) as bigint) - x.pos;
      // a wish with something to close looks at the book even when no trade comes of it (worst price missed, too far from the mark); an empty one does not
      if (q.user) { if (asks) keep(x.m, loss); sameBook(x.m, detail); }
      /** what stays asked for: the rest of the wish, on its own; if it stood beside a close by the pool, only near the mark */
      const rest = (n: bigint): MSeat["wish"] => (LIE === 16 || n >= wants ? null : { ...w!, qty: w!.qty === MAX ? MAX : w!.qty - n, slot: w!.own, own: w!.own, forced: false, near: w!.near || w!.forced });
      if (moved === 0n) {
        // without a fill: nothing to close, the worst price missed, or the pool holds none of the other side and Core will not trade so far from its mark
        if (least > 0n && !missed) fail(`the wish ended without a fill ${detail}\n     ${s.logs.slice(-6).join("\n     ")}`);
        if (w!.forced) { note(wants > 0n ? "settle-forced-nothing-the-own-wish-stays" : "settle-forced-nothing"); x.wish = rest(0n); } else { if (!missed && all > 0n && far <= band) fail(`the wish ended ${detail}`); note(missed && all > 0n ? "settle-ended-worst-price" : all > 0n ? "settle-ended-far-from-mark" : "settle-ended-empty"); x.wish = null; }
      } else {
        if (missed) fail(`filled past the worst price ${detail}`); if (ev.length !== 1) fail(`${ev.length} events 171 ${detail}`);
        const [, , px, got] = ev[0], end = min(tenth, reach(got, has + gain)), limited = !!w!.forced && LIE !== 11 && far > end, bpx = limited ? (sells ? m0 - end : m0 + end) : worseOf, slack = limited ? 2n + (end < tenth ? (5n * U) / got : 0n) : 0n, want = bpx + (LIE === 1 ? (sells ? -1n : 1n) : 0n), dq = sells ? -got : got;
        if (!sure) { undecided++; note("settle-as-far-as-the-pool-goes"); } if (moved !== dq || !(got >= least && got <= most || w!.forced && got === part && !sure)) fail(`settled ${moved} (event ${got}), the model ${least} to ${most} ${detail}`);
        if (sells ? px > bpx + slack : px < bpx - slack) fail(`settled at ${px}, better than price or mark${limited ? " (held near the mark)" : ""} ${bpx} ${detail}`); if (w!.forced && LIE !== 11 && abs(px - m0) > tenth + 1n) fail(`a forced close at ${px}, further than a tenth from the mark ${m0} ${detail}`); if (limited) note(end < tenth ? "forced-as-near-as-the-seat-can-pay" : "forced-at-the-limit"); if ((conf === 0n || limited) && abs(px - want) > slack) fail(`settled at ${px}, the model ${want} ${detail}`);
        const was = x.pos; trade(x, dq, px); note("settle-filled"); if (w!.forced) note(x.pos !== 0n ? "settle-forced-part" : "settle-forced-all"); if (!w!.forced && got < min(wants, abs(was))) note("own-wish-in-part"); x.wish = rest(got); if (x.wish && w!.forced) note("own-wish-stays-after-the-pools-part");
      }
    }
    after(before, s.ok, [x]);
  };
  /** op 18 is gone: whoever asks, the program knows no such instruction and nothing changes */
  const op18 = () => {
    const held = open().filter((l) => l.pos !== 0n); if (!held.length) return; const l = pick(held), takers = open().filter((y) => y.m === l.m && y !== l); if (!takers.length) return; const x = pick(takers);
    where = `op18 ${x.name} of ${l.name}`; if (!settled(l.s.pfl) || !settled(x.s.pfl)) { note("op18-of-a-broke-position-skipped"); return; } const qty = rnd(2) ? abs(l.pos) : max(1n, abs(l.pos) / 2n);
    const before = snap(), s = W.op18(x.s, l.s.pfl, qty);
    judge("op18", s, [{ why: "gone", code: 123 /* "invalid instruction", as for any op the program has not */ }], false, `[${qty} of ${l.pos}]`); after(before, s.ok, [x, l]);
  };
  const leave = (x: MSeat, by?: Keypair): boolean => {
    where = `close-seat ${x.name}`; if (!settled(x.s.pfl)) { note("close-of-a-broke-seat-skipped"); return false; } const c = core.parsePortfolio(W.data(x.s.pfl)), money = c.capital + c.totalLockedMm, who = by ?? (rnd(10) ? x.s.kp : x.keys.find((y) => y)?.kp ?? stranger), no: { why: string; code: number | string | null }[] = [];
    const ix = ord.closeSeat(W.at(M(x).p), { wallet: x.s.kp.publicKey, portfolio: x.s.pfl }); if (who !== x.s.kp) { ix.keys[2] = { ...ix.keys[2], pubkey: who.publicKey }; no.push({ why: "not-the-wallet", code: ord.OERR.notTrader }); }
    if (x.wish) no.push({ why: "asked", code: ord.OERR.busy }); if (x.pos !== 0n) no.push({ why: "position", code: null });
    const now = W.slot * 65_536n; if (x.seq >= now || x.rbase + 64n > (now | REST0)) no.push({ why: "slot-of-the-opening", code: ord.OERR.notYet }); if (money !== 0n) no.push({ why: "money", code: null }); if (unpaid(x.s.pfl) !== 0n) no.push({ why: "gain-not-paid-yet", code: null });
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
  /** what whoever is shut in by a mark that waits does, or anybody else: op 22 for the seats that are broke (op 21 answers 107 there), then ops 21 and 16 for those that win against the pool */
  const endWait = (m: number) => {
    if (!mk[m].user || mk[m].stopped) return; tick(1);
    if (mark(m) !== W.feedOf(mk[m].p.src.key).price) for (const y of open()) if (y.m === m && broken(y)) { closeUnder(m, [y]); if (y.pos === 0n) note("a-wait-ended-by-op-22"); }
    for (const y of open()) if (y.m === m && y.pos !== 0n && y.pos > 0n !== poolPos(m) > 0n) { closeWinner(y); if (y.wish?.forced) { settle(y, "right"); note("a-wait-ended-by-hand"); } }
  };
  const comeBack = (x: MSeat) => {
    W.wait(1); const y = sit(x.w, x.m); where = `come-back ${x.name}`; if (y.seq < x.seq) fail(`the new seat starts at ${y.seq}, the old one was at ${x.seq}`);
    y.used = x.used; y.old = [...x.old, ...x.keys.filter((k) => k).map((k) => k!.kp)]; seats[seats.indexOf(x)] = y; count("comeBack", true);
    y.gone = x.gone; for (const r of [...replays, ...list]) if (r.x === x) r.x = y; return y;
  };
  const leaveAndBack = () => {
    const x = anySeat(); if (!x) return; if (x.wish) return void leave(x);
    if (x.pos !== 0n) { if (rnd(2)) { leave(x, x.s.kp); return; } converge(60); exitSeat(x); if (x.pos !== 0n) return; }
    settleAll_(); where = `leave ${x.name}`; const cap = core.parsePortfolio(W.data(x.s.pfl)).capital; if (cap > 0n && !withdraw(x, cap, x.s.kp)) return; if (!leave(x, x.s.kp)) return;
    let y = comeBack(x);
    // empty again and gone again in the slot of the opening: refused until the next slot
    if (rnd(3) === 0) { where = `empty ${y.name}`; const all = core.parsePortfolio(W.data(y.s.pfl)).capital as bigint; if (!withdraw(y, all, y.s.kp)) fail(`a new seat cannot take out its ${all}`); if (leave(y, y.s.kp)) fail("closed in the slot of its opening"); W.wait(1); if (!leave(y, y.s.kp)) return; y = comeBack(y); }
    // what the wallet signed for the seat that is gone must not fill the new one
    const old = list.filter((r) => r.x === y && r.q.signer === y.s.kp); if (old.length) { note("resting-of-the-old-seat"); tick(1); fill(y, nowFor(pick(old))); }
  };
  /** anybody asks to have a winner closed (op 21) */
  const closeWinner = (x: MSeat) => {
    where = `closeWinner ${x.name}`; const q = M(x), no: { why: string; code: number | string | null }[] = [], poor = !settled(x.s.pfl) || !settled(q.p.lp), pool = lpSize(x.m);
    let loss = 0n, E = 0n, unsure = false, bySize = false;
    const down = core.parseMarket(W.data(q.p.l.market.publicKey)).status !== 0; if (down) { no.push({ why: "wind-down", code: "idle" }); note("op21-in-a-wind-down"); }
    if (!q.user) no.push({ why: "no-book", code: "idle" });
    else if (!poor && !down) {
      const owed = W.owed(q.p) as bigint; E = poolMoney(x.m) + owed; if (owed > 0n) note("op21-with-a-gain-owed"); loss = look(x.m, poolMoney(x.m)) /* it forgets a tenth of the money that is there, not of what is owed */; const edge = E / 5n;
      // the client's `lossBook(..).closeWinners`, the model's own copy: more than a fifth of the money lost, or the pool's position worth more than half of it
      const heavy = (abs(pool) * mark(x.m) + U - 1n) / U > E / 2n; bySize = heavy && loss <= edge;
      if (owed > 0n && loss <= edge && !heavy && (abs(pool) * mark(x.m) + U - 1n) / U > (E - owed) / 2n) note("op21-calm-only-by-the-gain-owed");
      if (LIE !== 5 && !heavy) { if (abs(loss - edge) * 1000n <= edge * 5n) unsure = true; else if (loss <= edge) no.push({ why: "calm", code: "idle" }); }
    }
    if (!(x.pos !== 0n && pool !== 0n && x.pos > 0n !== pool > 0n)) no.push({ why: "not-against", code: "idle" }); else if (recFor(x) === 0n) no.push({ why: "no-record", code: "idle" });
    const since = x.wish?.forced ? W.slot - x.wish.slot : 0n; if (x.wish?.forced && since <= (LIE === 28 ? 120n : 150n)) no.push({ why: "asked", code: "idle" });
    const was = nowWish(x), before = snap(), s = W.closeWinner(x.s), detail = `[pos ${x.pos} pool ${pool} rec ${recFor(x)} loss ${loss} E ${E} mark ${mark(x.m)} wish ${x.wish ? `${x.wish.forced ? "forced " : ""}${W.slot - x.wish.slot}` : "none"}]`;
    if (poor) { if (s.ok || s.code !== 107) fail(`CloseWinner with a broke portfolio: ${s.ok ? "landed" : `refused ${s.code}`} ${detail}`); count("closeWinner", false); }
    else if (unsure && !no.length && s.ok && image(x.s.seat) === before.find((t) => t.k.equals(x.s.seat))!.was) { undecided++; count("closeWinner", false); s.ok = false; refreshed = true; }
    else if (judge("closeWinner", s, no, false, detail)) {
      const lives = !!was && !was.forced && W.slot - was.slot <= LIFE, own = lives ? was!.qty : 0n, qty = W.seatOf(x.s).askQty as bigint; if (qty !== own) fail(`a forced close keeps ${qty} of the owner's wish, the model ${own} ${detail}`);
      if (lives) { const age = W.slot - was!.slot, back = age; if (age > 150n) note("old-wish-kept"); x.wish = { ...was!, slot: LIE === 21 ? was!.slot : W.slot, own: LIE === 23 ? W.slot : W.slot - back, near: false, forced: true }; note("winner-wish-kept"); } else x.wish = { qty: 0n, worst: 0n, slot: W.slot, own: W.slot, time: W.ts, near: false, forced: true }; keep(x.m, loss); sameBook(x.m, detail); winnersClosed++;
      if (bySize) note("winner-by-size-alone"); if (was) note(was.forced ? "winner-again" : "winner-wish-replaced"); }
    after(before, s.ok, [x]);
  };
  const poolHeavy = (m: number) => { const c = core.parsePortfolio(W.data(mk[m].p.lp)); return (abs(lpSize(m)) * mark(m)) / U > (c.capital + c.totalLockedMm + (W.owed(mk[m].p) as bigint)) / 2n; };
  /** a worst price round the outside price for this position: it holds, it just holds, it is missed */
  const someWorst = (x: MSeat): bigint => { const t = M(x).truth, by = (t * BigInt(rnd(140))) / 1_000n; return rnd(3) === 0 ? (x.pos > 0n ? t + by / 4n : t - by / 4n) : x.pos > 0n ? t - by : t + by; };
  const winnerStep = () => {
    const against = open().filter((x) => x.pos !== 0n && x.pos > 0n !== poolPos(x.m) > 0n), heavy = against.filter((x) => M(x).user && (mk[x.m].loss > 0n || poolHeavy(x.m))), x = heavy.length && rnd(5) ? pick(heavy) : against.length && rnd(4) ? pick(against) : anySeat(); if (!x) return;
    if (!x.wish && rnd(4) === 0) { ask(x, { signer: x.s.kp, worst: rnd(2) ? 0n : someWorst(x) }); if (rnd(2)) W.wait(rnd(160)); } closeWinner(x); if (!x.wish?.forced || rnd(2)) return;
    const what = rnd(10); if (rnd(4) === 0) fill(x, goodIntent(x)); // while the pool closes a seat, only an order to close is filled for it
    if (what > 7) { fill(x, goodIntent(x, { buys: x.pos < 0n, ro: true, qty: rnd(2) ? MAX : max(1n, abs(x.pos) / 3n) })); if (x.wish && rnd(2)) settle(x, "right"); }
    else if (what === 0) { W.wait(rnd(2) ? 115 + rnd(40) : 151 + rnd(30)); tick(1); if (rnd(2)) closeWinner(x); else drop(x, x.s.kp); } // over: both are possible again
    else if (what === 1) { closeWinner(x); ask(x, { signer: x.s.kp }); if (rnd(3)) { ask(x, { signer: x.s.kp, qty: MAX, worst: 0n }); if (rnd(2)) closeWinner(x); if (rnd(3) === 0) jumpAgainst(x); settle(x, "right"); } }
    else if (what === 2) { if (rnd(2)) { W.wait(rnd(100)); ask(x, { signer: x.s.kp }); } W.wait(53 + rnd(150)); tick(1); if (rnd(2)) settle(x, "right"); else drop(x, x.s.kp); } // more than 20 s: the pool's close stays, the own wish can go; or the pool's time is over and the own wish is not
    else if (what === 3) { const other = open().filter((y) => y !== x && y.m === x.m && y.pos !== 0n); if (other.length) { const y = pick(other); closeWinner(y); if (y.wish?.forced) settle(y, "right"); } settle(x, "right"); }
    else { if (rnd(2)) jumpAgainst(x); settle(x, "right"); }
  };
  /** the outside price leaves the mark far behind, against a seat that is to be closed */
  const jumpAgainst = (x: MSeat) => { const q = M(x); if (process.env.TRACE) console.log(`JUMP ${x.name} ${q.user} ${x.pos} ${q.stopped} held ${max0(x.pos > 0n ? -lpSize(x.m) : lpSize(x.m))} rec ${recFor(x)} at ${where}`); if (!q.user || x.pos === 0n || q.stopped) return; q.truth = max(8n * U, min(600n * U, (q.truth * BigInt(x.pos > 0n ? 60 + rnd(22) : 118 + rnd(30))) / 100n)); note("jumps-against-a-forced-seat"); };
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
    if (how === "retired") converge(200); // else the mark stands far from every price for good, and nobody gets out
    set(true); q.stopped = ` ${how}`; note(how);
    for (let i = 2 + rnd(4); i > 0; i--) { const there = open().filter((x) => x.m === m); if (!there.length) break; const x = pick(there);
      if (rnd(6) === 0) closeWinner(x); else if (rnd(4) === 0) closeUnder(m, shuffled(there.filter((y) => !broken(y))).slice(0, 1 + rnd(6)).concat(broken(x) ? [] : [x]).filter((y, i, a) => a.indexOf(y) === i)); else if (x.pos !== 0n && rnd(2)) fill(x, goodIntent(x, { buys: x.pos < 0n, ro: true, qty: MAX })); else fill(x, goodIntent(x)); }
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
      drifted = true; drift = { m: pick(users), up: mk[users[0]].truth < 250n * U && rnd(3) !== 0, left: 25 + rnd(30) }; note("drifts"); where = "drift-start"; whale(drift.m, drift.up); whale(drift.m, !drift.up); return;
    }
    const q = mk[drift.m], bps = BigInt(150 + rnd(350)); q.truth = max(8n * U, min(600n * U, (q.truth * (drift.up ? 10_000n + bps : 10_000n - bps)) / 10_000n)); where = "drift"; converge(12);
    if (rnd(6) === 0) whale(drift.m, rnd(2) ? drift.up : !drift.up); if (rnd(3) === 0) winnerStep(); if (rnd(3) === 0) twoStep(drift.m); if (--drift.left <= 0) drift = null;
  };
  const removePusher = () => {
    if (live.filter(Boolean).length < 3 || rnd(3)) return; const i = rnd(3); where = `remove pusher ${i}`;
    W.must(PF.removeKey(W.pf, { set: W.set_, signer: W.pfGuardian.publicKey, idx: i }), [W.pfGuardian]); live[i] = false; note("pusher-removed");
  };

  // ---- seats under their maintenance margin, by a list (op 22) ----
  /** the margin that op 22 wants of a position: Core's maintenance margin, on a user's market a quarter of the way from there to the opening margin */
  const lineNeed = (q: Mkt, n: bigint, core_mm: bigint) => { if (!q.user) return core_mm; const t = core.parseMarket(W.data(q.p.l.market.publicKey)), line = t.mmBps + (t.imBps - t.mmBps) / 4n; return max(core_mm, (abs(n) * mark(mk.indexOf(q)) * line + U * 10_000n - 1n) / (U * 10_000n)); };
  const weakNow = (q: Mkt, x: MSeat) => { const h = health(q.p, x.s.pfl); return h.equity < lineNeed(q, contractsOf(q.p, x.s.pfl), h.maintenanceMargin); };
  /** money, gains and losses of a portfolio whether booked or not, by the client's own reading of Core; nothing is refreshed */
  const health = (p: GPool, k: PublicKey) => core.portfolioHealth(core.parsePortfolio(W.data(k)), new Map([[p.l.market.publicKey.toBase58(), core.parseMarket(W.data(p.l.market.publicKey))]]), W.slot);
  /** the contracts that a portfolio's position stands for, long above 0 */
  const contractsOf = (p: GPool, k: PublicKey): bigint => { const l = health(p, k).legs.find((y: any) => y.market.equals(p.l.market.publicKey) && y.side !== "flat"); return l ? (l.side === "long" ? l.size : -l.size) : 0n; };
  /** what the market's relay reads now: price, and whether it is older than the rules allow */
  const sourceNow = (q: Mkt, k: PublicKey, most = 60n) => {
    if (q.user) { const f = PF.parseFeed(W.data(k)); return { price: f.price as bigint, old: W.slot - f.publishSlot > most }; }
    const b = W.data(k); return { price: b.readBigInt64LE(73) as bigint, old: W.ts - b.readBigInt64LE(93) > 60n };
  };
  /** the outside price moves and is posted, but nobody cranks: the mark does not show it */
  const postOnly = (q: Mkt, px: bigint) => { q.truth = px; W.wait(1); if (q.user) [0, 1, 2].filter((i) => live[i]).slice(0, 2).forEach((i) => W.send(W.postIx(i, q.p.src.key, px), [W.pushers[i]])); else W.post(q.p.src, px); };
  const id8 = (x: MSeat) => x.s.pfl.toBuffer().readBigUInt64LE(0);
  /** markets whose buffer could not pay for a broke seat: somebody there waits for a gain that nobody pays */ const unpaidIn = new Set<number>();
  const closeUnder = (m: number, list: MSeat[], o: { source?: PublicKey; oldMarkOk?: boolean } = {}) => {
    if (!list.length) return; const q = mk[m], p = q.p, market = p.l.market.publicKey, source = o.source ?? p.src.key, no: { why: string; code: number | null }[] = [];
    where = `closeUnder market ${m} [${list.map((x) => x.name).join(" ")}]`;
    const m0 = mark(m), age = W.slot - W.of(market, "lastOracleSlot"), oldMark = age > W.of(market, "maxStaleness"), src = sourceNow(q, p.src.key, 150n), active = core.parseMarket(W.data(market)).status === 0;
    if (oldMark) no.push({ why: "old-mark", code: 106 });
    if (!source.equals(p.src.key)) no.push({ why: "other-source", code: null }); else if (src.old) no.push({ why: "old-source", code: q.user ? 1052 : null });
    if (list.some((x) => x.m !== m)) no.push({ why: "seat-of-another-pool", code: ord.OERR.badSeat });
    if (new Set(list).size !== list.length) no.push({ why: "twice", code: null });
    const uniq = [...new Set(list)], pre = no.length ? [] : uniq.map((x) => { const h = health(p, x.s.pfl); const n = contractsOf(p, x.s.pfl), better = n > 0n ? src.price - m0 : m0 - src.price; return { x, E: h.equity as bigint, gain: max0(h.legs.reduce((a: bigint, l: any) => a + l.unsettledPnl, 0n)), need: lineNeed(q, n, h.maintenanceMargin), n, /** the gain on the way from the mark to the source's price, when that is better for the position */ up: better > 0n ? (abs(n) * better + U - 1n) / U : 0n, rec: recFor(x) }; });
    let pool = no.length ? 0n : contractsOf(p, p.lp);
    const h0 = no.length ? null : health(p, p.lp), /* what the pool has, less a loss that nobody has booked; a gain that nobody has booked does not count */ loss = h0 && q.user ? look(m, min(poolMoney(m), h0.free + h0.locked)) : 0n, buffer0 = W.of(market, "buffer") as bigint;
    const before = snap(), s = W.under(p, list.map((x) => x.s), source);
    const facts = () => `[mark ${m0} source ${src.price} liqFee ${W.of(market, "liqFeeBps")} pool ${no.length ? "?" : pool} seats ${pre.map((y) => `${y.x.name}: pos ${y.x.pos} money+gains ${y.E}${y.up ? ` up to the source ${y.up}` : ""} margin ${y.need}`).join("; ")} slot ${W.slot}]`;
    if (!judge("closeUnder", s, no, false, facts())) { after(before, false, list); return false; }
    const ev = events(s.logs).filter((v: bigint[]) => v[0] === 172n), done: MSeat[] = []; let at = 0, coreFee = 0n, paid = 0n, owed = 0n, k1 = 0;
    for (const { x, E, gain, need, n, up, rec } of pre) {
      const e = at < ev.length && ev[at][4] === id8(x) ? ev[at] : null, pos = x.pos === 0n ? 0n : n, fail_ = (what: string) => fail(`${what}: seat ${x.name}, position ${pos}, money+gains ${E}, margin ${need}, pool ${pool}, event ${e ? e.slice(1, 4).join("/") : "none"} ${facts()}`);
      let want: "out" | "closed" | "broke", why = "", unsure = "";
      // under Core's maintenance margin at the mark the source saves no seat of a user's market (LIE 12: it does)
      const floor = q.user && pos !== 0n && LIE !== 12 ? (abs(n) * m0 * core.parseMarket(W.data(market)).mmBps + U * 10_000n - 1n) / (U * 10_000n) : 0n, low = floor > 0n && E < floor, behind = LIE !== 42 && abs(src.price - m0) > m0 / 100n;
      // the pool does not hold the other side of all of it: on a user's market it takes contracts over, if its money reaches the opening margin of all that it holds after that
      const takes = !(pool * pos < 0n && abs(pool) >= abs(pos)), t = core.parseMarket(W.data(market)), poolMoneyNow = h0!.equity + paid - coreFee, then = LIE === 17 ? abs(pool) + abs(pos) : pool * pos < 0n ? max0(abs(pos) - abs(pool)) : abs(pool) + abs(pos), poolMargin = then === 0n ? 0n : max(t.minMm, (then * m0 * t.imBps) / (U * 10_000n));
      // the margin, and Core's fee on what the pool opens by this, at the highest price of the band
      const sum = pool + pos, opens = pool * sum < 0n ? abs(sum) : max0(abs(sum) - abs(pool)), top = m0 + (m0 * (t.imBps - t.mmBps)) / 10_000n, poolNeeds = poolMargin + (opens * top * t.tradeFeeBps + U * 10_000n - 1n) / (U * 10_000n), feeOfAll = (abs(pos) * top * t.tradeFeeBps) / (U * 10_000n) + 2n; // the program may want the fee of all of it
      if (takes && pool * pos < 0n) note("under-more-than-the-pool-holds");
      const poor = takes && q.user && poolMoneyNow < poolNeeds, close = takes && q.user && (cut.has(m) || abs(poolMoneyNow - poolNeeds) <= poolNeeds / 2000n + 10n + feeOfAll), owesMore = E < -5n;
      if (poor && !close && poolMoneyNow >= poolMargin && E + up < need && pos !== 0n) note("under-pool-has-the-margin-but-not-the-fee");
      if (!active) { want = "out"; why = "market-ended"; }
      else if (pos === 0n) { want = "out"; why = "no-position"; }
      else if (abs(rec) < abs(pos)) { want = "out"; why = "record-covers-less"; if (cut.has(m) && abs(pos) - abs(rec) <= 2n) unsure = "record"; }
      // it has Core's margin at the mark and the mark has not followed the price: left alone (LIE 42: not so)
      else if (!owesMore && floor > 0n && behind && abs(E - floor) <= 5n) { want = low ? "closed" : "out"; why = "floor"; unsure = "floor"; }
      else if (!owesMore && floor > 0n && behind && !low && E < need) { want = "out"; why = "mark-behind"; }
      else if (!owesMore && floor > 0n && abs(E - floor) <= 5n && E + up >= need - 5n) { want = low ? "closed" : "out"; why = "floor"; unsure = "floor"; }
      else if (!owesMore && !low && abs(E + up - need) <= 5n) { want = E + up >= need ? "out" : "closed"; why = "margin"; unsure = "margin"; }
      else if (!owesMore && !low && E + up >= need) { want = "out"; why = E < need ? "healthy-at-the-source" : "healthy"; if (E < need) uSpared++; }
      else if (takes && !q.user) { want = "out"; why = "pool-holds-less"; if (cut.has(m) && pool * pos < 0n && abs(pos) - abs(pool) <= 2n) unsure = "pool"; }
      else if (poor) { want = "out"; why = "pool-too-poor"; if (close || (E < 0n && poolMoneyNow >= poolMargin)) unsure = "pool-money"; /* Core's op 12 asks no fee of the pool: the text does not say whether it counts for a broke seat */ }
      else if (abs(E) <= 5n) { want = E < 0n ? "broke" : "closed"; unsure = "broke"; }
      else want = E < 0n ? "broke" : "closed";
      if (close && !unsure && want !== "out") unsure = "pool-money";
      const got: "out" | "closed" | "broke" = !e ? "out" : e[1] === 2n ? "broke" : "closed";
      if (got === "broke" && E < 0n && E + up >= need) note("broke-though-the-source-would-save-it");
      if (unsure) uUndecided++; else if (got !== want) fail_(`the model says ${want}${why ? ` (${why})` : ""}, the program ${got}`);
      if (got === "out") { uOut++; uWhy[why || "undecided"] = (uWhy[why || "undecided"] ?? 0) + 1; continue; }
      at++; done.push(x); const [, how, px, qty] = e!, sells = pos > 0n;
      if (qty !== abs(pos)) fail_(`the event says ${qty} contracts`);
      if (got === "closed") {
        if (how !== 1n) fail_(`kind ${how}`);
        // the text says nothing on the last unit: rounded against the trader, as it says for the price of an opening
        const fee = (m0 * (W.of(market, "liqFeeBps") as bigint) + 9_999n) / 10_000n, less = sells ? m0 - fee : m0 + fee, worse = LIE === 6 ? less : sells ? min(less, src.price) : max(less, src.price);
        // never past the price that takes all the seat's money; a gain that nobody has booked counts for the margin, not here, and stays with the seat
        const reach = (max0(E - gain) * U) / abs(pos), last = sells ? m0 - reach : m0 + reach, held = sells ? max(worse, last) : min(worse, last), capped = held !== worse;
        // contracts that the pool takes over: never further from the mark than opening margin less maintenance margin
        const band = (m0 * (t.imBps - t.mmBps)) / 10_000n, edge = sells ? m0 - band : m0 + band, banded = takes && (sells ? held < edge : held > edge), price = banded ? edge : held;
        if (banded ? abs(px - price) > 1n : capped ? abs(px - price) > (3n * U) / abs(pos) + 1n : px !== price) fail_(`closed at ${px}, the model ${price}${banded ? " (the band of a takeover)" : capped ? " (all the seat's money)" : ""}${takes ? ", the pool takes contracts over" : ""}, unbooked gain ${gain}`);
        if (takes) uTaken++; if (banded) uBand++; else if (capped) { uCapped++; if (gain > 0n) uBookedOnly++; } else if (price !== less) uAtSource++;
        const h = health(p, x.s.pfl), cost = E - h.equity, fair = (abs(pos) * (sells ? m0 - px : px - m0)) / U;
        if (h.equity < 0n) fail_(`the seat is left with ${h.equity}`); if (abs(cost - fair) > 3n) fail_(`it cost the seat ${cost}, the price says ${fair}`);
        paid += cost; k1++; uClosed++;
      } else {
        if (how !== 2n || px !== 0n) fail_(`kind ${how} at ${px}`); const h = health(p, x.s.pfl); if (h.equity !== 0n || h.free !== 0n) fail_(`a broke seat keeps ${h.equity}`);
        owed += max0(-E); uBroke++;
      }
      // contracts that the pool did not have to give back but takes on are an opening of its own: Core's trade fee on them, at the mark
      const after_ = pool + pos, opened = pool * after_ < 0n ? abs(after_) : max0(abs(after_) - abs(pool));
      if (got === "closed") coreFee += (opened * m0 * t.tradeFeeBps + U * 10_000n - 1n) / (U * 10_000n);
      pool = after_;
    }
    if (at !== ev.length) fail(`${ev.length} events 172, ${at} of them are of the list's seats in their order ${facts()}`);
    for (const x of done) {
      const e = ev.find((v: bigint[]) => v[4] === id8(x))!;
      if ((W.size(p, x.s) as bigint) !== 0n) fail(`seat ${x.name} keeps a position ${facts()}`); if (W.get(recKey(x)) && (W.recOf(p, x.s.pfl) as bigint) !== 0n) fail(`seat ${x.name} keeps its record ${facts()}`);
      if (e[1] === 2n) { cut.add(m); x.pos = 0n; x.taken = true; } else trade(x, -x.pos, e[2]);
      x.entry = 0n; x.wish = null; bump(x); endResting(x);
    }
    if (done.length) {
      const got = health(p, p.lp).equity - h0!.equity;
      if (abs(got - (paid - coreFee)) > 3n * BigInt(done.length)) fail(`the pool got ${got}, the closed seats paid ${paid} and Core's fee of the pool is ${coreFee} ${facts()}`);
      const used = buffer0 - (W.of(market, "buffer") as bigint); if (owed > buffer0) { note("the-buffer-was-too-small"); unpaidIn.add(m); } if (abs(used - min(owed, buffer0)) > 5n) fail(`the buffer had ${buffer0} and paid ${used}, the broke seats owed ${owed} ${facts()}`);
      if (q.user && k1) { keep(m, loss); sameBook(m, facts()); }
    } else for (const t of before) if (t.mkt === m && image(t.k) !== t.was) fail(`nothing was closed, but ${t.id} changed ${facts()}`);
    if (!W.conserved()) fail(`money after CloseUnder ${facts()}`);
    after(before, true, done.length ? done : list); return done.length > 0;
  };
  /** an order signed before the closing has to be told that its number is used */
  const oldOrder = (x: MSeat) => { const q = goodIntent(x, { buys: true, ro: false, qty: U / 10n, signer: x.s.kp, px: [M(x).truth, M(x).truth] }); return { x, q, ix: sign(x, q, 1_000_000_000_000n) }; };
  const tryOld = (o: ReturnType<typeof oldOrder>) => {
    const { x, q, ix } = o; if (x.seq === q.seq) return; where = `old order ${x.name}`; const before = snap(), px = mark(x.m);
    const s = W.by(q.keys[0], [ix, ...W.fresh_(M(x).p, x.s), W.fillIx(x.s, { px: [px, px], idx: q.idx, keys: q.keys, seen: W.slot })], q.keys);
    if (s.ok || s.code !== ord.OERR.usedUp) fail(`an order signed before the seat was closed: ${s.ok ? "landed" : `refused ${s.code}`}, want 1045`); uOldOrders++; after(before, false, [x]);
  };
  /** money of a flat seat set to `to` */
  const trim = (x: MSeat, to: bigint) => {
    const cap = core.parsePortfolio(W.data(x.s.pfl)).capital as bigint;
    if (cap > to) withdraw(x, cap - to, x.s.kp);
    else if (cap < to && (W.balance(x.s.tok) as bigint) >= to - cap) { where = `deposit ${x.name}`; const before = snap(), s = W.send(W.payIx(6, x.s.pfl, x.s.kp.publicKey, x.s.tok, to - cap), [x.s.kp]); if (!s.ok) fail(`deposit refused ${s.code}`); x.dep += to - cap; after(before, true, [x]); }
  };
  /** an opening of much of what the money carries, then out with all that is not the initial margin */
  const thin = (x: MSeat, buys: boolean) => {
    const q = M(x); if (W.slot - ticked > 20n) tick(1); const money = moneyOf(x.s.pfl) ?? 0n, size = (tenths: bigint) => (money * tenths * U) / (10n * q.truth);
    const go = (tenths: bigint) => size(tenths) >= U / 10n && fill(x, goodIntent(x, { buys, ro: false, qty: size(tenths), signer: x.s.kp, px: [q.truth, q.truth] }));
    if (x.pos === 0n && !go(BigInt(q.user ? 40 : 90)) && !go(28n) && !go(18n)) return;
    if (W.slot - ticked > 20n) tick(1); if (!settled(x.s.pfl)) return;
    const c = core.parsePortfolio(W.data(x.s.pfl)), spare = min(c.capital, c.capital + c.totalLockedMm - c.totalIm) as bigint;
    if (spare > 10n) withdraw(x, spare - BigInt(rnd(10)), x.s.kp);
  };
  /** the outside price goes to about where the margin of this position ends, or past it by `past` bps of the price */
  const pressure = (x: MSeat, past: bigint) => {
    const q = M(x), h = health(q.p, x.s.pfl), n = contractsOf(q.p, x.s.pfl); if (n === 0n) return;
    const room = ((h.equity - lineNeed(q, n, h.maintenanceMargin)) * U) / abs(n), m0 = mark(x.m), edge = n > 0n ? m0 - room : m0 + room, more = (m0 * past) / 10_000n;
    // never so far that the mark needs long to get there, and on a public feed never out of the range that `move` keeps
    const to = max((m0 * 3n) / 4n, min((m0 * 5n) / 4n, n > 0n ? edge - more : edge + more));
    q.truth = q.user ? max(8n * U, min(600n * U, to)) : max(50n * U, min(200n * U, to));
  };
  const shuffled = <T>(a: T[]) => { const b = [...a]; for (let i = b.length - 1; i > 0; i--) { const j = rnd(i + 1); [b[i], b[j]] = [b[j], b[i]]; } return b; };
  const broken = (x: MSeat) => x.pos !== 0n && health(M(x).p, x.s.pfl).equity <= 5n;
  /** the source gets a price that the mark does not show, mostly worse by more than the fee for a seat of the list that is under its margin */
  const worseSource = (q: Mkt, list: MSeat[]) => {
    const weak = list.filter((x) => x.pos !== 0n && weakNow(q, x)), t = W.markOf(q.p) as bigint; if (!weak.length) return;
    // or somebody lifts the source far in favour of a seat to save it (LIE 12 says that this always works)
    if (q.user && rnd(4) === 0) { const lift = BigInt(500 + rnd(2_500)); note("source-lifted-for-a-seat"); return void postOnly(q, pick(weak).pos > 0n ? t + (t * lift) / 10_000n : t - (t * lift) / 10_000n); }
    const bps = BigInt(rnd(5) ? 60 + rnd(rnd(3) ? 150 : 900) : rnd(50)), up = (pick(weak).pos < 0n) !== (rnd(8) === 0);
    postOnly(q, up ? t + (t * bps) / 10_000n : t - (t * bps) / 10_000n);
  };
  const underStep = () => {
    const m = rnd(nm), q = mk[m], there = () => open().filter((x) => x.m === m); if (!there().length) return;
    // once a source is retired its mark can not be made young again: no time may pass that this test does not have to let pass
    const gone = mk.some((y) => y.stopped === " retired");
    if (!gone && rnd(5) !== 0) { // thinly margined positions on one side, then the price goes against them
      converge(40); const buys = rnd(2) === 0, flat = shuffled(there().filter((x) => x.pos === 0n && !x.wish)).slice(0, 1 + rnd(4));
      for (const x of flat) { trim(x, BigInt(pick([60, 105, 200, 500])) * U); thin(x, buys); }
      // a rich seat on the other side, larger than what the pool holds against these: then the pool cannot cover them and has to take over
      if (q.user && !q.stopped && rnd(2)) { const rich = there().filter((x) => x.pos === 0n && !x.wish && !flat.includes(x)); if (rich.length) { const x = pick(rich), net = max0(buys ? -poolPos(m) : poolPos(m)); trim(x, BigInt(pick([3_000, 20_000])) * U); if (W.slot - ticked > 20n) tick(1); if (settled(x.s.pfl) && settled(q.p.lp)) fill(x, goodIntent(x, { buys: !buys, ro: false, qty: net + BigInt(1 + rnd(8)) * U, signer: x.s.kp, px: [q.truth, q.truth] })); } }
      const held = there().filter((x) => x.pos !== 0n), thinned = flat.filter((x) => x.pos !== 0n); if (held.length && !q.stopped) { // behind a retired source the mark stands: a price far from it would keep everybody in
        pressure(pick(thinned.length ? thinned : held), BigInt(20 + rnd(q.user ? 700 : 350))); converge(60); note("under-moves"); }
    }
    for (let call = 0; call < 1 + rnd(2) + 1; call++) {
      if (W.slot - ticked > 20n || (!gone && sourceNow(q, q.p.src.key).old)) tick(1);
      const all = shuffled(there().filter((x) => !broken(x))); if (!all.length) return;
      const weak = all.filter((x) => x.pos !== 0n && weakNow(q, x)), rest = all.filter((x) => !weak.includes(x)), n = 1 + rnd(6);
      let list = shuffled([...weak.slice(0, n), ...rest.slice(0, rnd(3))]).slice(0, n); if (!list.length) list = all.slice(0, n);
      if (rnd(6) === 0) { const x = pick(list); if (!x.wish) ask(x, { qty: MAX, worst: 0n, signer: x.s.kp }); }
      if (!gone && !q.stopped && rnd(3)) worseSource(q, list);
      const how = rnd(14);
      if (how === 0) { const other = open().filter((x) => x.m !== m); if (other.length) list.splice(rnd(list.length + 1), 0, pick(other)); closeUnder(m, list.slice(0, 7)); }
      else if (how === 1) closeUnder(m, [...list, pick(list)]);
      else if (how === 2) closeUnder(m, list, { source: mk[(m + 1) % nm].p.src.key });
      else if (how === 3 && !gone) { // nobody posts for a while
        W.wait(q.user ? pick([62, 100, 140, 152, 160]) + rnd(10) : 160 + rnd(60)); note("under-old-source"); closeUnder(m, list); tick(1);
      } else if (how === 4 && !gone && rnd(2)) { // nobody cranks for longer than the market allows
        W.wait(Number(W.of(q.p.l.market.publicKey, "maxStaleness")) + 1 + rnd(20)); postOnly(q, q.truth); note("under-old-mark"); closeUnder(m, list); tick(1);
      } else { const due = list.filter((x) => x.pos !== 0n), old = due.length ? oldOrder(pick(due)) : null; if (rnd(3)) worseSource(q, list); closeUnder(m, list); if (old) tryOld(old); }
    }
    if (!gone && q.user && poolHeavy(m) && rnd(2)) winnerStep();
  };
  /** after everybody is out: new seats, a buffer, and a fall or a rise that leaves some of them owing more than they have */
  const crash = () => {
    for (let m = 0; m < nm; m++) {
      const q = mk[m]; if (cut.has(m) || q.stopped || core.parseMarket(W.data(q.p.l.market.publicKey)).status !== 0 || open().some((x) => x.m === m && x.pos !== 0n)) continue;
      where = `crash market ${m}`; tick(1); converge(60); W.donate(24, q.p.l.market.publicKey, 20_000n * U); const buys = rnd(2) === 0, mine: MSeat[] = [];
      for (let i = 0; i < 6; i++) {
        const w = wallets.push(Keypair.generate()) - 1; W.lamports(wallets[w].publicKey, 1_000_000_000); const x = sit(w, m); x.name = `c${w}m${m}`; seats.push(x); mine.push(x);
        trim(x, BigInt(i === 0 ? 500 : pick([60, 105, 200])) * U); if (i === 1) continue;
        if (i === 0) { if (W.slot - ticked > 20n) tick(1); fill(x, goodIntent(x, { buys, ro: false, qty: U, signer: x.s.kp, px: [q.truth, q.truth] })); } else thin(x, buys);
      }
      const held = mine.slice(1).filter((x) => x.pos !== 0n); if (held.length) pressure(pick(held), BigInt((q.user ? 600 : 300) + rnd(1_200))); converge(200); tick(1);
      for (let call = 0; call < 3; call++) { if (W.slot - ticked > 20n || sourceNow(q, q.p.src.key).old) tick(1); const list = shuffled(mine).slice(0, call === 2 ? 6 : 1 + rnd(6)), due = list.filter((x) => x.pos !== 0n), old = due.length ? oldOrder(pick(due)) : null; if (rnd(3)) worseSource(q, list); const bust = list.filter(broken); if (bust.length && rnd(2)) postOnly(q, (mark(m) * (contractsOf(q.p, bust[0].s.pfl) > 0n ? 150n : 60n)) / 100n); closeUnder(m, list); if (old) tryOld(old); }
    }
  };

  // ---- a long seat against a short one (op 23) ----
  const recSum = (m: number, long: boolean) => W.data(mk[m].p.rcfg).readBigUInt64LE(long ? 440 : 448) as bigint;
  const closeTwo = (m: number, a: MSeat, b: MSeat, o: { source?: PublicKey } = {}) => {
    if (cut.has(m)) return false;
    const q = mk[m], p = q.p, market = p.l.market.publicKey, source = o.source ?? p.src.key, no: { why: string; code: number | string | null }[] = [];
    where = `closeTwo market ${m} [${a.name} ${b.name}]`;
    // mostly all three are settled first, so that the model reads exact numbers; else nobody has and the client's reading of Core says what there is
    const exact = rnd(3) !== 0 && [p.lp, a.s.pfl, b.s.pfl].every((k) => settled(k));
    const m0 = mark(m), age = W.slot - W.of(market, "lastOracleSlot"), src = sourceNow(q, p.src.key, LIE === 27 ? 60n : 150n), status = core.parseMarket(W.data(market)).status;
    if (age > W.of(market, "maxStaleness")) no.push({ why: "old-mark", code: 106 });
    if (!source.equals(p.src.key)) no.push({ why: "other-source", code: null }); else if (src.old) no.push({ why: "old-source", code: q.user ? 1052 : null });
    if (a.m !== m || b.m !== m) no.push({ why: "seat-of-another-pool", code: ord.OERR.badSeat });
    if (a === b) no.push({ why: "twice", code: null });
    if (!q.user) no.push({ why: "not-a-user-market", code: "idle" });
    if (status !== 0) no.push({ why: "wind-down", code: "idle" });
    const behind = !src.old && abs(src.price - m0) > m0 / 100n, part = behind && LIE !== 41 ? 1n : 2n; // the mark has not followed: only what is above all of the pool's money, else what is above half
    if (!(a.pos > 0n && b.pos < 0n)) no.push({ why: "wrong-side", code: "idle" });
    const recA = a.m === m ? abs(recFor(a)) : 0n, recB = b.m === m ? abs(recFor(b)) : 0n;
    if (a.pos > 0n && b.pos < 0n && (recA === 0n || recB === 0n)) no.push({ why: "no-record", code: "idle" });
    const held = open().filter((y) => y.m === m), longs = held.reduce((v, y) => v + max0(y.pos), 0n), shorts = held.reduce((v, y) => v + max0(-y.pos), 0n);
    const h0 = health(p, p.lp), money = exact ? poolMoney(m) + (W.owed(p) as bigint) : (h0.equity as bigint), half = (max0(money) * U) / (part * m0), over = max(longs, shorts) - half;
    const tol = exact ? 3n : half / 1_000n + 3n;
    let unsure = false;
    if (over <= -tol) no.push({ why: behind ? "nothing-over-while-behind" : "nothing-over", code: "idle" }); else if (over <= tol) unsure = true;
    const small = min(abs(a.pos), abs(b.pos)), qty = LIE === 10 ? small : min(min(small, max0(over)), min(recA, recB));
    const lo = m0 - m0 / 100n, hi = m0 + m0 / 100n, wide = max(lo, min(hi, src.price));
    const E0 = [a, b].map((y) => health(M(y).p, y.s.pfl).equity as bigint), unpaid = [a, b].map((y) => max0(owedTo(y.s.pfl) + (health(M(y).p, y.s.pfl).legs.reduce((v: bigint, l: any) => v + l.unsettledPnl, 0n) as bigint))), payer = wide < m0 ? a : b, tm = core.parseMarket(W.data(market)), /* its money; what the market owes it does not count, settled or not, until it is paid */ owes = E0[payer === a ? 0 : 1] - (LIE === 22 ? 0n : unpaid[payer === a ? 0 : 1]), left_ = max0(abs(payer.pos) - qty), stays = left_ === 0n ? 0n : max(tm.minMm, (left_ * m0 * tm.mmBps) / (U * 10_000n)), can = qty > 0n ? (max0(owes - stays) * U) / qty : 0n, tight = wide !== m0 && can < abs(wide - m0) && LIE !== 18, price = tight ? (wide < m0 ? m0 - can : m0 + can) : wide, near2 = tight ? (6n * U + tol * m0) / max(qty, 1n) + 2n : 1n;
    // refused only for a seat that owes more than it has. A gain that is not paid yet is no reason
    const weak = a.m === m && b.m === m && (E0.some((y) => y < 5n) || cut.has(m) || LIE === 18 || LIE === 22); if (unpaid.some((y) => y > 5n) && !no.length) note("two-with-a-gain-not-paid-yet");
    const size0 = lpSize(m), sum0 = [recSum(m, true), recSum(m, false)], book0 = W.data(p.rcfg).readBigUInt64LE(408) as bigint;
    const wishes = !!a.wish || !!b.wish, before = snap(), s = W.two(p, a.s, b.s, source);
    const facts = `[mark ${m0} source ${src.price} money ${money}${exact ? "" : " (unsettled)"} half ${half} contracts, longs ${longs} shorts ${shorts} pool ${size0} long ${a.pos} rec ${recA} short ${b.pos} rec ${recB} slot ${W.slot}]`;
    if (unsure && !no.length && s.ok && W.size(p, a.s) === a.pos) { undecided++; count("closeTwo", false); after(before, false, [a, b]); return false; }
    if (!judge("closeTwo", s, no, weak, facts)) { twoRefused++; after(before, false, [a, b]); return false; }
    twoLanded++;
    const ev = events(s.logs).filter((v: bigint[]) => v[0] === 172n); if (ev.length !== 2) fail(`${ev.length} events 172 ${facts}`);
    const got = ev[0][3] as bigint, px = ev[0][2] as bigint;
    if (unsure ? got > 2n * tol : abs(got - qty) > tol) fail(`closeTwo closed ${got} contracts, the model ${qty} ${facts}`);
    if (tight) note("two-as-near-as-the-seat-can-pay"); if (abs(px - price) > near2) fail(`closeTwo at ${px}, the model ${price} ${facts}`);
    [a, b].forEach((y, i) => {
      const e = ev.find((v: bigint[]) => v[4] === id8(y)); if (!e || e[1] !== 3n || e[2] !== px || e[3] !== got) fail(`seat ${y.name}: event ${e ? e.join("/") : "none"} ${facts}`);
      const rec = [recA, recB][i], now = abs(W.recOf(p, y.s.pfl) as bigint); if (now !== max0(rec - got)) fail(`seat ${y.name}: record ${now}, the model ${rec - got} ${facts}`);
      const sum = recSum(m, i === 0); if (sum !== sum0[i] - (rec - now)) fail(`the sum of records went from ${sum0[i]} to ${sum}, seat ${y.name}'s record from ${rec} to ${now} ${facts}`);
      const cost = E0[i] - (health(p, y.s.pfl).equity as bigint), fair = (got * (i === 0 ? m0 - px : px - m0)) / U; if (abs(cost - fair) > 3n) fail(`it cost seat ${y.name} ${cost}, the price without a fee says ${fair} ${facts}`);
    });
    trade(a, -got, px); trade(b, got, px);
    for (const y of [a, b]) if (y.pos === 0n) { y.entry = 0n; if (y.wish) { note("two-ends-a-wish"); y.wish = null; } note("two-takes-a-whole-seat"); }
    if (wishes && (a.wish || b.wish)) note("two-leaves-a-wish-open");
    if (got < small) note(behind ? "two-closes-only-the-part-over-all" : "two-closes-only-the-part-over-half"); if (behind) note("two-while-the-mark-is-behind");
    if (lpSize(m) !== size0) fail(`closeTwo moved the pool's position from ${size0} to ${lpSize(m)} ${facts}`);
    if (abs((health(p, p.lp).equity as bigint) - (h0.equity as bigint)) > 2n) fail(`closeTwo moved the pool's money from ${h0.equity} to ${health(p, p.lp).equity} ${facts}`);
    // the rules do not say whether this looks at the book: where it did, the figure has to be the model's
    if ((W.data(p.rcfg).readBigUInt64LE(408) as bigint) === W.slot && book0 !== W.slot) { keep(m, look(m, money)); sameBook(m, facts); note("two-looks-at-the-book"); }
    if (!W.conserved()) fail(`money after CloseTwo ${facts}`);
    after(before, true, [a, b]); return true;
  };
  /** as a keeper would send it, or wrong in one way */
  const twoStep = (at?: number) => {
    const users = mk.map((y, i) => (y.user ? i : -1)).filter((i) => i >= 0), m = at ?? (users.length && rnd(10) ? pick(users) : rnd(nm)), there = open().filter((x) => x.m === m); if (!there.length || cut.has(m)) return;
    const q = mk[m], longs = there.filter((x) => x.pos > 0n), shorts = there.filter((x) => x.pos < 0n), largest = (v: MSeat[]) => v.reduce((a, b) => (abs(b.pos) > abs(a.pos) ? b : a));
    let a = longs.length ? (rnd(2) ? largest(longs) : pick(longs)) : pick(there), b = shorts.length ? (rnd(2) ? largest(shorts) : pick(shorts)) : pick(there);
    if (W.slot - ticked > 20n && q.stopped !== " retired") tick(1);
    const how = rnd(16), late = q.user && !q.stopped && rnd(8) === 0; if (late) { W.wait(pick([55, 62, 80, 140, 150, 152, 160])); note("two-at-an-old-price"); }
    if (how === 0) closeTwo(m, b, a);
    else if (how === 1) closeTwo(m, a, a);
    else if (how === 2) closeTwo(m, a, b, { source: mk[(m + 1) % nm].p.src.key });
    else if (how === 3) { const other = open().filter((x) => x.m !== m); if (other.length) closeTwo(m, a, pick(other)); }
    else if (how === 4) closeTwo(m, pick(there), pick(there));
    else if (how === 5 && !mk.some((y) => y.stopped === " retired")) { W.wait(q.user ? 62 + rnd(20) : 160 + rnd(60)); closeTwo(m, a, b); tick(1); }
    else { if (how < 9 && !q.stopped) { const t = mark(m); postOnly(q, (t * BigInt(pick([94, 99, 100, 100, 101, 106]))) / 100n); } if (rnd(8) === 0 && !a.wish) ask(a, { qty: MAX, worst: 0n, signer: a.s.kp }); closeTwo(m, a, b); }
  };
  /**
   * after everybody is out: both sides of a user's market filled, the price far up, so that a side is worth more than half of the pool's money. Then op 23 in all
   * its ways, down to nothing over; a winner closed by force with the outside price far from the mark; with `windDown`: op 21 and 23 while Core winds the market down.
   */
  let twoSeen = 0;
  const twoPhase = (windDown = false) => {
    for (let m = 0; m < nm; m++) {
      const q = mk[m]; if (!q.user || cut.has(m) || q.stopped || q.feedCap < 100_000n * U || core.parseMarket(W.data(q.p.l.market.publicKey)).status !== 0 || open().some((x) => x.m === m && x.pos !== 0n)) continue;
      where = `two ${m}`; W.wait(Number(11n * DAY)); tick(1); q.truth = BigInt(70 + rnd(50)) * U; converge(600);
      const mine: MSeat[] = []; for (let i = 0; i < 4; i++) { const w = wallets.push(Keypair.generate()) - 1; W.lamports(wallets[w].publicKey, 1_000_000_000); const x = sit(w, m); x.name = `t${w}m${m}`; seats.push(x); mine.push(x); trim(x, 30_000n * U); }
      const [a, a2, b, b2] = mine; if (!settled(q.p.lp)) continue; const E = poolMoney(m);
      const open_ = (x: MSeat, buys: boolean, thousandths: bigint) => { if (W.slot - ticked > 20n) tick(1); where = `two ${m} ${x.name}`; const ok = fill(x, goodIntent(x, { buys, ro: false, qty: (E * thousandths * U) / (1_000n * mark(m)), signer: x.s.kp, px: [q.truth, q.truth] })); };
      // a, a2 buy and b, b2 sell; one side may hold much less than the other
      // balanced sides leave a part over half (less than a seat); a lopsided one makes the pool heavy, so that a winner can be closed by force afterwards: the first
      // of an even run is balanced, the first of an odd run lopsided
      const tilt = windDown ? 2 : (twoSeen++ === 0 ? run % 2 === 1 : rnd(5) === 0) ? rnd(2) : 2, size = (side: number, big: bigint) => (tilt === side ? big / 4n : big);
      open_(a, true, size(0, 130n)); open_(a2, true, size(0, 40n)); open_(b, false, size(1, 150n)); open_(b2, false, size(1, 25n));
      q.truth = min(600n * U, (q.truth * BigInt(33 + rnd(20))) / 10n); converge(900); tick(1); note("two-phase");
      if (windDown) {
        const mkt = q.p.l.market.publicKey; W.wait(Number(W.of(mkt, "maxStaleness")) + 1); where = `two ${m} wind-down`;
        const w = W.send(core.startWindDown(W.core, { market: mkt, portfolio: a.s.pfl })); if (!w.ok) { note(`wind-down-refused-${w.code}`); continue; }
        cut.add(m); for (const x of [a, b]) if (x.pos !== 0n) closeWinner(x); where = `two ${m} wind-down two`; const before = snap(), s = W.two(q.p, a.s, b.s); if (s.ok) fail("closeTwo landed in a wind-down"); after(before, false, [a, b]); note("two-in-a-wind-down"); return;
      }
      const bySize = (v: MSeat[]) => v.sort((x, y) => (abs(y.pos) > abs(x.pos) ? 1 : -1)), long_ = () => bySize([a, a2].filter((x) => x.pos > 0n)), short_ = () => bySize([b, b2].filter((x) => x.pos < 0n));
      // mostly the largest first, so that only the part above half goes; else the smallest, which goes whole
      const smallFirst = rnd(3) === 0;
      const fresh = () => { if (W.slot - ticked > 20n) tick(1); };
      // refusals, then the lands
      if (long_().length && short_().length) { fresh(); closeTwo(m, short_()[0], long_()[0]); closeTwo(m, long_()[0], long_()[0]);
        const x = long_()[0], was = abs(W.recOf(q.p, x.s.pfl) as bigint); W.setRec(q.p, x.s.pfl, 0n); closeTwo(m, x, short_()[0]); W.setRec(q.p, x.s.pfl, was);
        if (!x.wish) ask(x, { qty: MAX, worst: 0n, signer: x.s.kp }); }
      const moved = rnd(2) === 0; for (let i = 0; i < 6 && long_().length && short_().length; i++) {
        fresh(); if (moved || i === 1) postOnly(q, (mark(m) * BigInt(pick([94, 99, 99, 101, 101, 106]))) / 100n);
        const x = i === 0 && smallFirst ? long_()[long_().length - 1] : long_()[0], y = i === 0 && smallFirst ? short_()[short_().length - 1] : short_()[0];
        if (!closeTwo(m, x, y)) break; q.truth = mark(m); tick(1);
      }
      // nothing over any more, or a side has nobody left
      fresh(); closeTwo(m, long_()[0] ?? a, short_()[0] ?? b);
      // a winner closed by force while the outside price is far from the mark
      for (const x of [...long_(), ...short_()]) { if (x.wish) { overWish(x); drop(x, x.s.kp); } fresh(); closeWinner(x); if (x.wish?.forced) { const t = q.truth; jumpAgainst(x); settle(x, "right"); q.truth = t; converge(60); break; } }
      tick(1); for (const x of mine) { if (x.wish) { overWish(x); drop(x, x.s.kp); } if (x.pos !== 0n) { converge(60); exitSeat(x); } }
      q.truth = 100n * U; converge(900);
    }
  };

  /** to the time when the wish can be dropped */
  const overWish = (x: MSeat) => { if (x.wish!.forced) while (liveForced(x)) W.wait(20); until(x.wish!, 21n); const left = x.wish!.own + LIFE + 1n - W.slot; if (left > 0n) W.wait(Number(left)); };

  /** a wish whose worst price the next price misses */
  const missStep = () => {
    const held = open().filter((x) => x.pos !== 0n && !x.wish); if (!held.length) return; const x = pick(held), q = M(x); converge(30);
    ask(x, { qty: MAX, worst: x.pos > 0n ? (q.truth * 103n) / 100n : (q.truth * 97n) / 100n, signer: x.s.kp }); settle(x, "right");
  };
  /** one side only, and the token runs away from the pool, with ways back, past the stop: `waits` looks at every step of the mark. Closes come late, or not at all for a long time */
  const waitPhase = () => {
    for (let m = 0; m < nm; m++) {
      const q = mk[m]; if (!q.user || cut.has(m) || q.stopped || q.feedCap < 100_000n * U || core.parseMarket(W.data(q.p.l.market.publicKey)).status !== 0 || open().some((x) => x.m === m && x.pos !== 0n)) continue;
      where = `wait ${m}`; W.wait(Number(11n * DAY)); tick(1); q.truth = 100n * U; converge(600); const buys = rnd(2) === 0, mine: MSeat[] = [];
      for (let i = 0; i < 1 + rnd(3); i++) { const w = wallets.push(Keypair.generate()) - 1; W.lamports(wallets[w].publicKey, 1_000_000_000); const x = sit(w, m); x.name = `r${w}m${m}`; seats.push(x); mine.push(x); trim(x, 40_000n * U); }
      if (!settled(q.p.lp)) continue; const E = poolMoney(m); for (const x of mine) { if (W.slot - ticked > 20n) tick(1); where = `wait ${m} ${x.name}`; fill(x, goodIntent(x, { buys, ro: false, qty: (E * 180n * U) / (1_000n * BigInt(mine.length) * mark(m)), signer: x.s.kp, px: [q.truth, q.truth] })); }
      const late = rnd(3), there = () => mine.filter((x) => x.pos !== 0n);
      for (let i = 0; i < 160 && there().length; i++) {
        const away = rnd(6) !== 0; q.truth = away === buys ? (q.truth * BigInt(1010 + rnd(20))) / 1000n : (q.truth * BigInt(975 + rnd(15))) / 1000n; tick(5 + rnd(25), [q]); where = `wait ${m} step ${i}`;
        if (rnd(late === 2 ? 40 : 8) === 0) { const x = pick(there()); if (rnd(4)) { closeWinner(x); if (x.wish?.forced && rnd(3)) settle(x, "right"); } else if (!x.wish) exitSeat(x); }
      }
      q.truth = mark(m); converge(60); for (const x of mine) { if (x.wish) { overWish(x); drop(x, x.s.kp); } if (x.pos !== 0n) { converge(60); exitSeat(x); } } note("wait-phase"); q.truth = 100n * U; converge(900);
    }
  };
  /**
   * after everybody is out: the pool of a user's market with much on one side, the price far against it, then days in which the book forgets (a look a day).
   * Its position is then worth more than half of its money and nothing else is left of the loss. Two winners, and the pool holds less than the first one has.
   */
  const bigPool = () => {
    for (let m = 0; m < nm; m++) {
      const q = mk[m]; if (!q.user || cut.has(m) || q.stopped || q.feedCap < 100_000n * U || core.parseMarket(W.data(q.p.l.market.publicKey)).status !== 0 || open().some((x) => x.m === m && x.pos !== 0n)) continue;
      where = `big pool ${m}`; tick(1); converge(60); const buys = q.truth > 200n * U ? false : true, mine: MSeat[] = [];
      for (let i = 0; i < 3; i++) { const w = wallets.push(Keypair.generate()) - 1; W.lamports(wallets[w].publicKey, 1_000_000_000); const x = sit(w, m); x.name = `b${w}m${m}`; seats.push(x); mine.push(x); trim(x, 30_000n * U); }
      const [a, b, against] = mine; if (!settled(q.p.lp)) continue; const E = poolMoney(m);
      const open_ = (x: MSeat, side: boolean, thousandths: bigint) => { if (W.slot - ticked > 20n) tick(1); where = `big pool ${m} ${x.name}`; return fill(x, goodIntent(x, { buys: side, ro: false, qty: (E * thousandths * U) / (1_000n * mark(m)), signer: x.s.kp, px: [q.truth, q.truth] })); };
      // the days first: what the run has booked is forgotten
      const days = () => { for (let d = 0; d < 6; d++) { for (let i = 0; i < 50; i++) tick(4_000); converge(30); where = `big pool ${m} look`; if (against.pos === 0n) open_(against, !buys, 2n); else fill(against, goodIntent(against, { buys: against.pos < 0n, ro: true, qty: U / 100n, signer: against.s.kp, px: [q.truth, q.truth] })); } }; // a close is always let through, and is a look
      const more = rnd(4), short_ = rnd(2) ? 18n : 120n; // what the owner asks for himself, before or after the pool marks him: more than the pool holds of the other side
      days(); if (!open_(against, !buys, short_) || !open_(a, buys, 180n) || !open_(b, buys, 12n)) continue;
      q.truth = buys ? (q.truth * 27n) / 10n : (q.truth * 3n) / 10n; converge(600); note("big-pool"); days();
      if (more === 1 || more === 2) { ask(a, { qty: more === 1 ? MAX : (abs(a.pos) * 9n) / 10n, worst: rnd(2) ? 0n : someWorst(a), signer: a.s.kp }); if (rnd(2)) tick(1 + rnd(12)); }
      closeWinner(a); closeWinner(b); if ((more === 3 || (a.wish?.worst && rnd(3) === 0)) && a.wish?.forced) { if (rnd(2)) tick(1 + rnd(20)); ask(a, { qty: MAX, worst: 0n, signer: a.s.kp }); }
      if (a.wish?.forced && !more) fill(a, goodIntent(a, { buys: a.pos < 0n, ro: true, qty: abs(a.pos) / 5n, signer: a.s.kp, px: [q.truth, q.truth] })); // his own close, beside the pool's
      if (b.wish) { W.wait(55 + rnd(60)); tick(1); where = `big pool ${m} drop`; drop(b, b.s.kp); } // over 20 s and under 150 slots: a forced wish stays
      if (a.wish) { const t = q.truth; if (more && rnd(4) === 0) jumpAgainst(a); settle(a, "right"); q.truth = t; converge(60); if (a.wish === null && a.pos !== 0n && more) note("big-pool-own-close-left-a-part"); } if (b.wish) { const t = q.truth; if (b.wish.forced) jumpAgainst(b); settle(b, "right"); q.truth = t; converge(60); } tick(1);
      for (const x of mine) { if (x.wish) { overWish(x); drop(x, x.s.kp); } if (x.pos !== 0n) { converge(60); exitSeat(x); } }
    }
  };

  /** by hand: a portfolio's money becomes `to`, the vault has as much more or less */
  /** money for a place, whatever it owes: a pool that a scene has left nearly empty is broke after the next move, and then nobody gets out */
  const saved = (k: PublicKey, to: bigint, x?: MSeat) => {
    if (!settled(k)) { W.patch(W.vault, (b: Buffer) => b.writeBigUInt64LE(b.readBigUInt64LE(64) + to, 64)); W.patch(k, (b: Buffer) => b.writeBigUInt64LE(b.readBigUInt64LE(PflOff.capital) + to, PflOff.capital)); if (x) x.dep += to; note("scene-saved-a-broke-place"); }
    return setMoney(k, to, x);
  };
  const setMoney = (k: PublicKey, to: bigint, x?: MSeat): boolean => {
    if (!settled(k)) return false; const d = to - moneyOf(k)!; W.patch(W.vault, (b: Buffer) => b.writeBigUInt64LE(b.readBigUInt64LE(64) + d, 64));
    W.patch(k, (b: Buffer) => { const add = (at: number, v: bigint) => b.writeBigUInt64LE(b.readBigUInt64LE(at) + v, at), free = b.readBigUInt64LE(PflOff.capital), a = max(d, -free); add(PflOff.capital, a); if (a !== d) { add(PflOff.totalLockedMm, d - a); add(PflOff.headerSize + LegOff.lockedMm, d - a); } });
    if (x) x.dep += d; return true;
  };
  /**
   * after everybody is out: one seat, another that holds a part of its other side or all of it, and the pool the rest. Money and the pool's booked loss are set by
   * hand to about where a rule changes: closes by the pool with and without the owner's wish, wishes alone, op 22 with a pool that can hardly pay, op 23 with a seat that can hardly pay.
   */
  const edgePhase = () => {
    for (let m = 0; m < nm; m++) {
      const q = mk[m], p = q.p; if (!q.user || cut.has(m) || q.stopped || q.feedCap < 100_000n * U || core.parseMarket(W.data(p.l.market.publicKey)).status !== 0 || open().some((x) => x.m === m && x.pos !== 0n)) continue;
      const E0 = 50_000n * U, sit_ = () => { const w = wallets.push(Keypair.generate()) - 1; W.lamports(wallets[w].publicKey, 1_000_000_000); const x = sit(w, m); x.name = `g${w}m${m}`; seats.push(x); return x; }, x = sit_(), y = sit_();
      for (const kind of shuffled(["forced", "forced", "forced", "forced", "late", "late", "first", "first", "first", "again", "again", "again", "again", "alone", "alone", "alone", "alone", "under", "under", "under", "two", "two"])) {
        where = `edge ${m} ${kind}`; W.wait(Number(11n * DAY)); tick(1); q.truth = 100n * U; converge(900); if (![p.lp, x.s.pfl, y.s.pfl].every((k) => settled(k))) break;
        setMoney(p.lp, E0); setMoney(x.s.pfl, 30_000n * U, x); setMoney(y.s.pfl, 30_000n * U, y);
        const buys = rnd(2) === 0, Q = BigInt(20 + rnd(50)) * U + BigInt(rnd(1_000_000)), ours = kind === "two" ? BigInt(rnd(3)) * U : (Q * BigInt(pick(kind === "forced" || kind === "late" || kind === "first" || kind === "again" ? [100, 62, 40, 25, 10] : [90, 62, 40, 25, 0]))) / 100n;
        const enter = (z: MSeat, b: boolean, n: bigint) => fill(z, goodIntent(z, { buys: b, ro: false, qty: n, signer: z.s.kp, px: [q.truth, q.truth] }));
        if (!enter(x, buys, Q) || (Q > ours && !enter(y, !buys, Q - ours))) { note("edge-not-filled"); if (x.pos !== 0n) exitSeat(x); continue; } settleAll_(); note(`edge-${kind}`);
        const t = core.parseMarket(W.data(p.l.market.publicKey)), m0 = mark(m), off = (bps: number) => m0 + ((buys ? -1n : 1n) * m0 * BigInt(bps)) / 10_000n, worth = (n: bigint, tenthsOfPercent: number) => (n * m0 * BigInt(tenthsOfPercent)) / (1_000n * U);
        /** money for the opening margin of `n` contracts and Core's fee for taking `f`, give or take a little or a third */
        const about = (n: bigint, f: bigint) => { const v = max(t.minMm, (n * m0 * t.imBps) / (U * 10_000n)) + (f * (m0 + m0 / 10n) * t.tradeFeeBps) / (U * 10_000n) + 2n; return (v * BigInt(pick([70, 97, 103, 130]))) / 100n; };
        const wish = () => ({ signer: x.s.kp, qty: rnd(3) ? MAX : (Q * BigInt(30 + rnd(71))) / 100n, worst: rnd(2) ? 0n : off(pick([-300, 100, 500, 900, 1_100])) });
        const marked = () => { q.loss = E0 / 2n; q.seenMark = m0; q.seenSlot = W.slot; W.patch(p.rcfg, (b: Buffer) => { b.writeBigUInt64LE(q.loss, 392); b.writeBigUInt64LE(m0, 400); b.writeBigUInt64LE(W.slot, 408); }); closeWinner(x); };
        const post = (far = false) => postOnly(q, off(!far && rnd(3) ? pick([0, 0, 200, 600, 990]) : pick([-800, 1_050, 1_900, 2_500, 3_500])));
        /** until nothing of the wish is left, a few times: each at a price of its own */
        const rest = () => { for (let i = 0; i < 3 && x.wish && x.pos !== 0n; i++) { const due = x.wish.own + DELAY; if (W.slot < due) W.wait(Number(due - W.slot)); post(); settle(x, rnd(4) ? "asis" : "part"); if (rnd(2)) setMoney(p.lp, E0); } };
        if (kind === "forced" || kind === "late") {
          const before = kind === "forced" && rnd(3) === 0; if (before) { ask(x, wish()); if (rnd(2)) W.wait(1 + rnd(rnd(2) ? 12 : 320)); } marked(); if (!x.wish?.forced) fail("a seat that the pool may close is not marked");
          const later = 1 + rnd(kind === "late" ? 60 : 30); if (!before && (kind === "late" || rnd(5))) { W.wait(later); ask(x, kind === "late" && rnd(3) ? { signer: x.s.kp, qty: MAX, worst: 0n } : wish()); }
          if (rnd(3) === 0) setMoney(p.lp, about(Q - ours, Q)); const poor = rnd(3) === 0; if (poor) setMoney(x.s.pfl, worth(Q, 30 + rnd(90)), x);
          const w = x.wish!; if (kind === "late") { W.wait(Number(w.slot - W.slot) + 151 + rnd(later)); note("edge-the-pools-time-is-over"); withdraw(x, U, x.s.kp); if (W.slot < w.own + LIFE - 5n) { post(true); settle(x, "asis"); W.wait(2); } const how = rnd(8); if (how === 0) { marked(); W.wait(131); } else if (how === 1) drop(x, x.s.kp); else if (how === 2) setKey(x, rnd(4), rnd(2) === 0); else if (how === 3) withdraw(x, U, x.s.kp); else if (how === 4) fill(x, goodIntent(x, { buys: x.pos < 0n, ro: true, qty: MAX })); if (x.wish) { if (rnd(4) && W.slot < x.wish.own + DELAY) W.wait(Number(x.wish.own + DELAY - W.slot)); W.wait(1); post(); settle(x, "asis"); } }
          else { const first = w.slot + DELAY, own = w.own + DELAY, at = w.own > w.slot && rnd(2) ? first + BigInt(rnd(Number(own - first))) : own + BigInt(rnd(3)); if (W.slot + 1n < at) W.wait(Number(at - W.slot) - 1); post(poor && rnd(4) !== 0); settle(x, rnd(6) ? "asis" : "part"); }
          rest();
        } else if (kind === "first") { // the wish is older than the pool's close: a price that is late enough for it and not for the close, one slot more or less
          ask(x, { ...wish(), worst: rnd(2) ? 0n : off(pick([-300, 100, 100, 500, 1_100])) }); W.wait(pick([1, 5, 14, 15, 20, 40, 59, 62, 100, 129, 130, 131, 150, 200, 319, 320, 321])); marked(); const w = x.wish!; if (!w.forced) fail("a seat that the pool may close is not marked"); if (rnd(4) === 0) setMoney(p.lp, about(Q - ours, Q)); const lo = max(w.own + (rnd(4) ? DELAY : DELAY - 1n), W.slot), hi = w.slot + 140n;
          if (w.slot - w.own >= 170n && rnd(3)) { W.wait(Number(w.own + LIFE - W.slot) + pick([0, 1, 1, 2, 30])); post(); const how = rnd(6); if (how === 0) ask(x, wish()); else if (how === 1) fill(x, goodIntent(x, { buys: x.pos < 0n, ro: true, qty: MAX })); else if (how === 2) setKey(x, rnd(4), rnd(2) === 0); if (x.wish) settle(x, rnd(3) ? "asis" : "part"); withdraw(x, U, x.s.kp); }
          for (let i = 0; i < 2 && x.wish?.forced; i++) { const at = lo + BigInt(rnd(Number(max0(hi - lo)) + 1)); if (W.slot < at) W.wait(Number(at - W.slot)); post(rnd(4) === 0); settle(x, rnd(6) ? "asis" : "part"); W.wait(1); if (rnd(4) === 0) rnd(2) ? setKey(x, rnd(4), rnd(2) === 0) : withdraw(x, U, x.s.kp); }
          rest();
        } else if (kind === "again") { // the pool's close at a price from before it or after it, round 60 and 150 slots old, a wish beside it, and op 21 again round the last slot of the close
          if (rnd(3) === 0) { ask(x, { ...wish(), worst: rnd(2) ? 0n : off(pick([-300, 100, 500])) }); W.wait(1 + rnd(300)); } if (rnd(2)) { post(rnd(4) === 0); W.wait(pick([0, 1, 14, 15, 59, 60, 61, 149, 150, 151])); } marked(); if (!x.wish?.forced) fail("a seat that the pool may close is not marked"); if (rnd(2)) settle(x, rnd(5) ? "asis" : "part");
          for (let i = 0; i < 2 && x.wish?.forced; i++) { const w = x.wish!, to = (n: bigint) => { if (W.slot < w.slot + n) W.wait(Number(w.slot + n - W.slot)); }, turn = BigInt(pick([1, 60, 120, 121, 140, 149, 150, 150, 151, 151, 152, 160, 176])), old = BigInt(pick([3, 30, 59, 60, 61, 80, 105, 149, 150, 150, 151]));
            if (w.qty === 0n && rnd(2)) { to(BigInt(rnd(Number(turn)))); ask(x, wish()); } const at = turn + BigInt(rnd(4)) - old; if (at > 0n) to(at); post(rnd(4) === 0); if (rnd(4) === 0) settle(x, "asis"); to(turn); marked(); const f = PF.parseFeed(W.data(p.src.key)); if (W.slot < f.publishSlot + old) W.wait(Number(f.publishSlot + old - W.slot)); if (rnd(5) === 0) drop(x, x.s.kp); if (rnd(4)) settle(x, rnd(5) ? "asis" : "part"); }
          rest();
        } else if (kind === "alone") { ask(x, wish()); if (rnd(4)) setMoney(p.lp, about(ours + (Q - ours) / BigInt(1 + rnd(3)), Q)); if (rnd(4) === 0) setMoney(x.s.pfl, worth(Q, 80 + rnd(150)), x); W.wait(rnd(6) ? 130 : 129); if (rnd(3) === 0) setKey(x, rnd(4), rnd(2) === 0); if (x.wish && W.slot < x.wish.slot + DELAY) W.wait(1); post(); settle(x, "asis"); rest(); }
        else if (kind === "under") { setMoney(x.s.pfl, worth(Q, 20 + rnd(105)), x); setMoney(p.lp, rnd(3) ? about(Q - ours, Q) : about(Q + ours, Q)); postOnly(q, off(pick([0, 100, 400, 1_500]))); closeUnder(m, rnd(3) ? [x] : [x, y]); }
        else { const half = (Q * BigInt(50 + rnd(48))) / 100n, thinOne = rnd(2) ? x : y, over = Q - half, left = abs(thinOne.pos) - over, far = rnd(3) === 0 /* the mark is behind, and the pool has only half as much money */; setMoney(p.lp, (half * (far ? 1n : 2n) * m0) / U); setMoney(thinOne.s.pfl, worth(left, 100) + worth(over, 1 + rnd(12)), thinOne); const up = thinOne.pos < 0n;
          if (rnd(2)) { /* the price goes a little its way and nobody settles: it is owed a gain, and its own money alone does not cover the margin of what is left */ setMoney(thinOne.s.pfl, worth(left, 50 + rnd(50)), thinOne); q.truth = (m0 * BigInt(up ? 95 : 105)) / 100n; converge(300); }
          const m1 = mark(m), off_ = far ? 3 : 1; postOnly(q, (m1 * BigInt(100 + (up === rnd(4) > 0 ? off_ : -off_))) / 100n); closeTwo(m, x.pos > 0n ? x : y, x.pos > 0n ? y : x); }
        q.truth = mark(m); tick(1); for (const [k, z] of [[p.lp, undefined], [x.s.pfl, x], [y.s.pfl, y]] as const) if (!saved(k, 60_000n * U, z)) fail("a place in a scene stays broke with 60,000");
        for (const z of [x, y]) { if (z.wish) { overWish(z); drop(z, z.s.kp); } if (z.pos !== 0n) { tick(1); exitSeat(z); } if (z.pos !== 0n) fail(`${z.name} cannot get out`); }
      }
    }
  };

  /** after everybody is out: a takeover by the pool at a source far past the mark, while the seat still has more than the band: the band sets the price */
  const bandCase = () => {
    for (let m = 0; m < nm; m++) {
      const q = mk[m]; if (!q.user || cut.has(m) || q.stopped || core.parseMarket(W.data(q.p.l.market.publicKey)).status !== 0 || open().some((x) => x.m === m && x.pos !== 0n)) continue;
      where = `band ${m}`; tick(1); converge(60); const buys = rnd(2) === 0, [a, other] = [0, 1].map(() => { const w = wallets.push(Keypair.generate()) - 1; W.lamports(wallets[w].publicKey, 1_000_000_000); const x = sit(w, m); x.name = `e${w}m${m}`; seats.push(x); return x; });
      trim(a, 500n * U); trim(other, 20_000n * U); thin(a, buys); if (a.pos === 0n || W.slot - ticked > 20n) tick(1); if (a.pos === 0n || !settled(q.p.lp)) continue;
      where = `band ${m}`; if (fill(other, goodIntent(other, { buys: !buys, ro: false, qty: abs(a.pos) * 2n, signer: other.s.kp, px: [q.truth, q.truth] }))) {
        pressure(a, 10n); converge(200); tick(1); const t = q.truth; postOnly(q, a.pos > 0n ? (mark(m) * 85n) / 100n : (mark(m) * 115n) / 100n); closeUnder(m, [a]); q.truth = t; tick(1);
      }
      for (const x of [a, other]) if (x.pos !== 0n) { converge(60); exitSeat(x); }
    }
  };

  try {
    const stuck: MSeat[] = []; tick(2);
    for (step = 0; step < STEPS; step++) {
      driftStep(); const k = rnd(165); where = `op ${k}`; totalSteps++;
      if (k < 14) move(); else if (k < 18) { note("waits"); W.wait(1 + rnd(k === 14 ? 60 : 8)); }
      else if (k < 58) fillStep(); else if (k < 65) setKey(); else if (k < 68) deposit(); else if (k < 73) { const x = anySeat(); if (x) withdraw(x); }
      else if (k < 80) { const x = usual(); if (x) ask(x); }
      else if (k < 90) { const asked = open().filter((x) => x.wish), x = asked.length && rnd(10) ? pick(asked) : anySeat(); if (rnd(8) === 0) missStep(); else if (x) settle(x); }
      else if (k < 96) { const asked = open().filter((x) => x.wish), x = asked.length && rnd(8) ? pick(asked) : anySeat(); if (x) { const w = x.wish; if (w && !w.forced && rnd(2)) { until(w, 20n + BigInt(rnd(2))); if (rnd(2) && W.slot < w.own + LIFE) W.wait(Number(w.own + LIFE - W.slot) + rnd(2)); tick(1); } drop(x); } }
      else if (k < 97) op18();
      else if (k < 99) leaveAndBack(); else if (k < 100) removePusher();
      else if (k < 112) signRest(); else if (k < 130) restStep(); else if (k < 136) cancelStep();
      else if (k < 144) winnerStep(); else if (k < 148) whale(); else if (k < 151) shut(); else if (k < 152) lowerCap(); else if (k < 155) underStep(); else twoStep();
      for (const x of open()) { const c = W.seatOf(x.s); if (c.seq !== x.seq || c.restBase !== x.rbase || c.restUsed !== x.rused) fail(`seat ${x.name}: number ${c.seq}, resting ${c.restBase} used ${c.restUsed.toString(16)}; the model ${x.seq}, ${x.rbase} used ${x.rused.toString(16)}`); }
      if (step % 25 === 0 && !W.conserved()) fail("money: the vault is not what portfolios and markets say");
    }
    // ---- everybody gets out ----
    for (const x of [...open()]) if (x.wish) { if (rnd(2)) settle(x, "right"); if (x.wish) { overWish(x); drop(x, x.s.kp); } }
    for (const x of [...open()]) if (x.pos !== 0n) {
      converge(60); if (rnd(4) === 0) { ask(x, { qty: MAX, worst: 0n, signer: x.s.kp }); settle(x, "right"); if (x.wish) { overWish(x); drop(x, x.s.kp); } }
      for (let i = 0; i < 4 && x.pos !== 0n; i++) if (!exitSeat(x)) { endWait(x.m); settleAll_(); converge(60); }
      if (x.pos !== 0n && (M(x).stopped === " retired" || W.of(M(x).p.l.market.publicKey, "status") !== 0n) && settled(x.s.pfl)) { // no price comes any more, and Core refuses (106) a close that makes the pool's position bigger. Then anybody ends the market, and the leg is paid at the last mark
        const mkt = M(x).p.l.market.publicKey, at = { market: mkt, portfolio: x.s.pfl }, had = moneyOf(x.s.pfl)!; W.wait(Number(W.of(mkt, "maxStaleness")) + 1); where = `wind-down ${x.name}`;
        const w = W.send([...(core.parseMarket(W.data(mkt)).status === 0 ? [core.startWindDown(W.core, at)] : []), W.refreshOf(x.s.pfl), core.clearDeadLeg(W.core, at)]); if (!w.ok) fail(`the wind-down does not let ${x.name} out: ${w.code}`); else { x.pos = W.size(M(x).p, x.s) as bigint; x.taken = true; cut.add(x.m); note("out-by-the-wind-down"); tick(1); /* the other markets need a young price again */ if (moneyOf(x.s.pfl)! < had - 3n) fail(`${x.name} had ${had} and got ${moneyOf(x.s.pfl)}`); }
      }
      where = `final ${x.name}`; if (x.pos !== 0n) { if (settled(x.s.pfl)) fail(`seat ${x.name} is left with position ${x.pos}, not broke, money ${moneyOf(x.s.pfl)}: it cannot get out`); stuck.push(x); }
    }
    settleAll_();
    // a portfolio that lost all its money: anybody may let Core close it (Core's op 12), which is what pays the others as far as it can
    const short = new Set<number>(unpaidIn);
    for (let i = 0; i < 2; i++) for (const k of W.portfolios) if (!settled(k)) {
      const ix = W.refreshOf(k); ix.data = Buffer.from([12]); const s = W.send(ix); count("coreCloseBroke", s.ok); where = "close-broke";
      const x = open().find((y) => y.s.pfl.equals(k)); const m = x ? x.m : mk.findIndex((q) => q.p.lp.equals(k)); short.add(m);
      if (s.ok) { cut.add(m); if (x) { x.pos = W.size(M(x).p, x.s) as bigint; x.taken = true; } } if (!s.ok) note(`close-broke-refused-${s.code}`);
      settleAll_();
    }
    tick(1); // a seat that was opened in this slot cannot be closed in it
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
    cuts += cut.size; twoPhase(); waitPhase(); bigPool(); edgePhase(); bandCase(); crash(); twoPhase(true); runsDone++;
  } catch (e: any) {
    broke++; bad.push(e instanceof Disagree ? e.message : `seed ${SEED} run ${run} step ${step} ${where}: CRASH ${String(e?.stack ?? e).slice(0, 900)}`);
  }
}

const t0 = Date.now();
/** has the test tried enough of each thing to say something about it? */
const enough = () => { const [rl, rr] = counts.restFill ?? [0, 0], [cl, cr] = counts.cancelResting ?? [0, 0]; return twoLanded > 0 && twoRefused > 0 && landedFills > 80 && (seen["settle-filled"] ?? 0) > 1 && (seen.replays ?? 0) > 2 && rl > 8 && rr > 40 && cl > 10 && cr > 0
  && ["forced-with-the-owners-own", "own-wish-stays-after-the-pools-part", "price-before-the-own-wish", "own-wish-in-part", "forced-at-the-limit", "forced-as-near-as-the-seat-can-pay", "two-as-near-as-the-seat-can-pay", "two-while-the-mark-is-behind", "near-only", "pools-close-at-an-old-price", "pools-close-at-a-known-price", "old-wish-kept", "a-key-leaves-the-wish", "a-key-ends-a-wish", "no-money-out-when-the-pools-time-is-over", "signed-a-while-ago", "silent-feed", "own-wish-is-over-beside-the-pools", "pyth-drop-by-its-relay"].every((k) => (seen[k] ?? 0) > 0) && (uWhy["pool-too-poor"] ?? 0) > 0 && (uWhy["mark-behind"] ?? 0) > 0; };
// a seed that has not gets up to fourteen more lives
for (let run = 0; (run < RUNS || (RUNS >= 4 && ONLYRUN === undefined && !enough() && run < RUNS + 14)) && bad.length < 5; run++) if (ONLYRUN === undefined || Number(ONLYRUN) === run) world(run);

const table = Object.entries(counts).map(([k, [a, b]]) => `${k} ${a}/${b}`).join(", "), share = fills ? undecided / fills : 0;
console.log(`counts (landed/refused): ${table}`);
const [rl, rr] = counts.restFill ?? [0, 0], [cl, cr] = counts.cancelResting ?? [0, 0];
console.log(`CLOSETWO: ${twoLanded} landed, ${twoRefused} refused`);
console.log(`RESTING: ${seen["resting-signed"] ?? 0} orders signed, fills ${rl} landed / ${rr} refused, cancels ${cl} landed / ${cr} refused`);
console.log(`CloseUnder left out because: ${JSON.stringify(uWhy)}`);
console.log(`refused as predicted: ${JSON.stringify(refusedBy)}`);
console.log(`Core decided (not predicted): ${JSON.stringify(core_)}; ${undecided} undecided of ${fills} fills (${(100 * share).toFixed(1)} %)`);
console.log(`other: ${JSON.stringify(seen)}; seats out at the end ${outSeats}, left broke in a position (lost all its money) ${lost}, not closable for an unpaid gain ${waiting}, markets where Core closed a broke position ${cuts}; ${((Date.now() - t0) / 1000).toFixed(1)} s`);
check("ORDERSFUZZ.the-program-does-what-the-model-says", bad.length === 0, bad.length ? bad.join("\n     ") : `${runsDone} runs`);
check("ORDERSFUZZ.the-test-says-something", bad.length > 0 || ONLYRUN !== undefined || (share < 1 / 3 && (RUNS < 4 || enough())), `share ${share}, fills landed ${landedFills}, closeTwo ${twoLanded}/${twoRefused}`);
console.log(`NUM seed ${SEED}, ${runsDone} runs of ${STEPS} steps (${totalSteps} steps, ${broke} stopped): ${fills} fills sent, ${landedFills} landed, ${seen["settle-filled"] ?? 0} wishes filled, ${bad.length} disagreements; CloseWinner landed ${winnersClosed}, openings refused by 1024 ${noRoom}, loss book compared ${lossChecks} times; CloseUnder closed ${uClosed} (at the source's price ${uAtSource}, at all the seat's money ${uCapped}), (with an unbooked gain left to the seat ${uBookedOnly}), broke ${uBroke}, left out ${uOut} (saved by the source's price ${uSpared}), pool took over ${uTaken} (at the band ${uBand}), undecided ${uUndecided}, old orders 1045 ${uOldOrders}`);
finish("orders-fuzz");
void TOKEN;
