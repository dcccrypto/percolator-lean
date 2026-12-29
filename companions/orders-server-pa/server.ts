/**
 * One of three price servers for pool orders (docs/pool-orders.md). CFG: a JSON file { idx, host, port, peers: [url x3], rpc, wss, wssMore?: further lines [address | { url, keyFile }], via?, address?: { connections, burst, rate }, send?: [url], feed, burst?: messages at once from one connection (20), keys,
 * keyFile, markets: file }. The servers know each other by their price keys. The markets file is read again when it changes: [{ pool, relayCfg, relayRoot, pusherSet, capUsd, minUsd }].
 * An app sends its signed order to all three. Each waits for the first price made after the order arrived and tells the others; the first that is up builds
 * the transaction, gets one more signature and sends it. If it is silent, the next one does the same. Only one can land: the order number. Each passes the
 * order on as well, so all three have it even if the app wrote to one or two only.
 */
import fs from "node:fs";
import http from "node:http";
import { createHash, randomBytes } from "node:crypto";
import WebSocket from "ws";
import bs58 from "bs58";
import { Connection, Keypair, PublicKey, SYSVAR_CLOCK_PUBKEY, type VersionedTransaction } from "@solana/web3.js";
import * as ord from "../client/orders.js";
import * as core from "../core2/index.js";
import { ed25519 } from "@noble/curves/ed25519";
import { accept, Addresses, AHEAD, Answers, big, capOf, check, coSign, fillTx, greeting, idle, idOf, jobId, LEFT, logId, saidId, saidOf, gone, LEADERS_DOING, Leaning, MONEY, moneyIn, No, off, opens, Partners, Places, REFUSED, same, sigOf, Slots, Spoilt, Waits, signedBy, STALE, terms, tickOf, TIME_OFF, UNLIKE, WRONG, type Code, type Fill, type Market, type Signed, type Words } from "./rules.js";
import { dear, holding, short, type PoolNow } from "./pays.js";

const cfg = JSON.parse(fs.readFileSync(process.env.CFG!, "utf8")), pk = (s: string) => new PublicKey(s), me: number = cfg.idx;
const key = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(cfg.keyFile, "utf8")))), keys: PublicKey[] = cfg.keys.map(pk);
if (!keys[me]?.equals(key.publicKey)) throw new Error("the key file is not the key at `idx`");
const LEAD_MS = 150, SIGN_MS = 120, SEND_MS = 150, /** a signature that comes later than this was kept back */ LATE_MS = 500, /** how long a leader waits for the third server's word on an order */ WORD_MS = 250, /** a market whose last price is older than this has no live price; a waiting order gives up after WAIT_MS: the feed asks three nodes and takes a state at least 6 slots after the order (2.1 s in the middle, 4.2 s at most on 28 markets) */ PRICE_AGE_MS = 12_000, WAIT_MS = 6000, IDLE_MS = cfg.idleMs ?? 600_000, /** another server says that it sent the fill; if nothing has landed by then, this one does it too */ LAND_MS = 900, /** `FRESH_SLOTS` of a slow chain (0.6 s): after that the program refuses it, and that costs the servers a fee */ SEND_FOR_MS = 6000, now = Date.now, log = (...a: any[]) => console.log(new Date().toISOString(), ...a);
/** tests only: a one-way delay on every message between machines */
const D = { peer: cfg.delay?.peer ?? 0, rpc: cfg.delay?.rpc ?? 0 }, later = (ms: number, f: () => void) => { if (ms) setTimeout(f, ms); else f(); };

// ---- the chain ----
/** `wssKeyFile`: a file with the key of a paid node (its address up to the key: `wssPaid`). That one is asked first, then those of `wssMore` in their order, `wss` is the last; an address is never logged */
const addrOf = (x: string | { url: string; keyFile?: string }) => (typeof x === "string" ? x : x.url + (x.keyFile ? fs.readFileSync(x.keyFile, "utf8").trim() : ""));
const wsAddr: string[] = [...(cfg.wssKeyFile ? [addrOf({ url: cfg.wssPaid ?? "wss://devnet.helius-rpc.com/?api-key=", keyFile: cfg.wssKeyFile })] : []), ...(cfg.wssMore ?? []).map(addrOf), cfg.wss]; let wsAt = 0, wsUp = 0, wsDrops = 0; const wsName = () => (wsAt === wsAddr.length - 1 ? "free" : wsAt ? `paid ${wsAt + 1}` : "paid");
const conn = new Connection(cfg.rpc, { wsEndpoint: wsAddr[0], commitment: "processed", /* no question waits longer: without this one that hangs is waited for five minutes */ fetch: ((u: any, o: any) => fetch(u, { ...o, signal: AbortSignal.timeout(13_000) })) as any }); // (which node answers a question is the gateway's matter, one place and one rule)
/** A line is good only while it brings slots and takes subscriptions. One that is open, answers pings and does neither is no line (28 Dec: a paid node was so for hours, and the free one, which worked, was never asked).
 *  The next address when it says no slot for QUIET_MS (half of it for a new line), says slots that are not those of the others (`Slots`), or refuses three subscriptions of one kind in a row. */
const QUIET_MS = 10_000, slots = new Slots(); let line: any = null, /** its last word of a slot, and its address */ said = 0, saysIt = "", /** accounts are being read again, and since then no answer came that was newer than the one before; 0: none are */ stuckAt = 0, /** the slot of the newest such answer */ readTo = 0, /** the second line goes to another address than this one at once */ aside = () => {}, /** counts them */ lines = 0, lineAt = 0, /** its last word of a slot, also of an old one */ newsAt = 0, /** the last line that brought a new slot */ goodLine = 0, /** a line has ended, and what was written since is not known here yet */ missed = false, drop = (_: string) => {}, /** makes a new line, whatever stands in its way */ afresh = () => {};
{ /* web3.js reconnects to its first address for ever, so the address is put in where the socket is made. Each socket carries its own end: what is said here never depends on which one web3.js holds by then, or on whose listener is asked first (council of 28 Dec).
  After a line that was good for 10 s we start at the first address again, after any other at the next one */
  const w = (conn as any)._rpcWebSocket, make = w.webSocketFactory, call = w.call.bind(w); if (typeof make !== "function") throw new Error("this web3.js makes its sockets in another way"); let /** the newest socket, until it has ended */ held: any = null; /** refused in a row on this line, by kind */ const refused = new Map<string, number>();
  drop = (why) => { const l = line; if (!l) return; line = null; missed = true; log(`websocket ${wsName()}: ${why}`); goodLine = 0; if (typeof l.terminate === "function") l.terminate(); else l.close(4000); };
  w.webSocketFactory = (_: string, o: any) => { const from = wsAddr[wsAt], l = make(from, o), add = l.addEventListener.bind(l), n = ++lines; held = line = l; lineAt = now(); wsUp = newsAt = said = 0; stuckAt = readTo = 0; saysIt = from; aside(); slots.another(from); missed = missed || n > 1; refused.clear();
    add("open", () => { if (held === l) { wsUp = now(); log("websocket open:", wsName()); } });
    add("close", ({ code }: any) => { if (held !== l) return; const good = goodLine === n && newsAt - wsUp > 10_000; held = line = null; missed = true; slots.forget(from); wsAt = good ? 0 : (wsAt + 1) % wsAddr.length; wsUp = 0; wsDrops++; log(`websocket closed (${code}), next:`, wsName()); });
    // Code 1000 is for web3.js the end that it asked for itself: it opens the next line at once and takes the subscriptions for granted. We never ask for one, so it hears of any end as of a lost line
    l.addEventListener = (t: string, f: any, ...x: any[]) => add(t, t === "close" ? (e: any) => f({ code: e.code === 1000 ? 1006 : e.code, reason: e.reason }) : f, ...x); return l; };
  w.on("error", () => {}); // (an end always follows)
  afresh = () => { if (w.socket) w.socket.terminate(); else w.connect(); };
  /** web3.js repeats a refused subscription at once and for ever, thousands of times a second. Here each repeat waits a second */
  w.call = async (m: string, ...x: any[]) => { const l = line, sub = m.endsWith("Subscribe"); try { const y = await call(m, ...x); if (l === line) refused.delete(m); return y; } catch (e) { if (sub) { if (l && l === line) { const n = (refused.get(m) ?? 0) + 1; refused.set(m, n); if (n >= 3) drop(`it refuses ${m}`); } await sleep(1000); } throw e; } };
}
const BORN = now(); let slot = 0n, slotAt = now(), blockhash = ""; /** no new slot for so long, or not yet read again since a line ended: what is kept here may be old. Then nothing is signed, no opening and no close */ const blind = () => missed || now() - slotAt > QUIET_MS; const sleep = (ms: number) => new Promise<void>((r) => setTimeout(r, ms));
type Acc = { a: { owner: PublicKey; data: Buffer }; /** slot of the last change that we heard of */ at: number; /** since when a node says over http that there is none; 0: none says so */ gone: number; /** the states before this one, the last 16 */ was: Set<string>; kind: Kind; used: number; keep: boolean; wake: Set<() => void>; /** read from these bytes: something is open (`inUse`) */ open?: { of: Buffer; is: boolean } }; const acc = new Map<string, Acc>(), loading = new Map<string, Promise<void>>(); const MOST_ACC = 20_000, /** accounts that are read for the first time, at once: who only says hello gets a third, and orders of strangers leave some for the others */ MOST_LOADING = 300, HELLO_LOADING = 100, STRANGE_LOADING = 250;
const NO_NEWS = () => new No("busy", "no news from the chain: try again");
/** What the line tells: every change of an account of these sizes in the program of the pools and in Core, and what the first one logs. So it is the same few subscriptions for any number of markets and seats. One for each account would be
 *  hundreds, and a free node takes 250 on a line. Nothing that is not of these programs and sizes comes in, however many accounts somebody makes there. */
type Kind = { size: number; by: (owner: PublicKey) => boolean }; const listening = new Set<string>(), cores = new Set<string>(), fits = (k: Kind, a: { owner: PublicKey; data: Buffer } | null): boolean => !!a && a.data.length === k.size && k.by(a.owner);
const SEAT: Kind = { size: ord.SEAT_SIZE, by: (o) => !!rc && rc.equals(o) }, FOLIO: Kind = { size: core.PORTFOLIO_SIZE, by: (o) => cores.has(o.toBase58()) }, isSeat = (a: { owner: PublicKey; data: Buffer }) => fits(SEAT, a);
/** The last news of accounts that are not kept: an answer over http may be some slots behind the line, and what was told just before somebody named the account is not in it. `toldFrom`: from this slot on nothing is missing here; so an older answer is none */
const early = new Map<string, { a: any; at: number }>(), MOST_EARLY = 5_000, SALT = randomBytes(16);
/** The slot of the newest news that is not kept any more (it made way for others, or is 100 slots old), by a million places in which an account has one that nobody outside can work out. An answer over http has to be newer than that, and then nothing is missing in it, however late the node is. So a stranger who changes thousands of accounts takes no room from an account that has no news (28 Dec, second look: one limit for all kept every new seat out as long as he went on) */
const LOST = new Uint32Array(1 << 20), place = (id: string) => createHash("sha1").update(SALT).update(id).digest().readUInt32LE(0) & (LOST.length - 1), setAside = (k: string, e: { at: number }) => { early.delete(k); const p = place(k); if (!older(e.at, LOST[p])) LOST[p] = e.at; };
let toldFrom = 0, /** the line that it is of */ toldOf = -1;
/** A slot that one source alone has said and that is too far beyond ours, which two have said: it is not waited for, an answer or news that bears it is none, and what is kept with it keeps no later news out. 20 (http is asked each 2 s at least, and may take as long to
 *  answer, so a good line may be some ten before ours), and 10 for each second in which ours stands; the chain makes 2.5 */
const wild = (s: number) => s > Number(slot) + 20 + Math.max(0, now() - slotAt) / 100, older = (s: number, than: number) => s < than && !wild(than);
/** The line has taken every subscription: what is read from `toldFrom` on lacks nothing. That is from the slot that the line has said, and 2 more: a slot is announced before its changes are. A line that says one far beyond ours has to say another one first: else one wrong word
 *  would be waited for until the chain is there (gem-attack-lines, 28 Dec) */
const begin = () => { if (toldOf === lines) return true; if (wild(said)) return false; toldOf = lines; toldFrom = Math.max(Number(slot), said) + 2; return true; };
setInterval(() => { for (const [id, e] of early) { if (e.at + 100 >= Number(slot)) break; setAside(id, e); } }, 5000);
/** the account is so from now on, at this slot */ const put_ = (y: Acc, a: any, at: number) => { if (!y.keep) { y.was.add(stateOf(y.a)); y.was.delete(stateOf(a)); if (y.was.size > 16) y.was.delete(y.was.values().next().value!); } y.a = a; y.at = at; y.gone = 0; y.wake.forEach((f) => f()); }, stateOf = (a: { data: Buffer }) => createHash("sha1").update(a.data).digest("latin1");
/** not kept any more; its last state stays with the news, for an answer from a node that is behind (`closed`: there is none) */ const forget = (id: string, closed?: number) => { const y = acc.get(id); if (!y) return; acc.delete(id); const at = closed ?? y.at; if (at + 100 >= Number(slot)) { early.delete(id); early.set(id, { a: closed === undefined ? y.a : null, at }); } else setAside(id, { at }); };
function listen(program: PublicKey, sizes: number[]) {
  for (const n of sizes) { const id = `${program.toBase58()}/${n}`; if (listening.has(id)) continue; listening.add(id); toldOf = -1;
    conn.onProgramAccountChange(program, ({ accountId, accountInfo: a }, c) => {
      if (wild(c.slot)) return; /* (if the change is true, the next read finds it) */ const id = accountId.toBase58(), y = acc.get(id); if (!y) { if (older(c.slot, early.get(id)?.at ?? 0)) return; early.delete(id); early.set(id, { a, at: c.slot }); if (early.size > MOST_EARLY) setAside(...early.entries().next().value!); return; }
      if (older(c.slot, y.at)) return; /* (older than what was read) */ put_(y, a, c.slot);
    }, { commitment: "processed", filters: [{ dataSize: n }] }); }
}
/** has the line taken every subscription? */ const taken = () => { const by = (conn as any)._subscriptionsByHash; for (const h in by) if (by[h].callbacks.size && by[h].state !== "subscribed") return false; return true; };
/** `kind`: what the account must be; anybody can name one */
function watch(k: PublicKey, kind: Kind, keep = false, most = MOST_LOADING): Promise<void> {
  const id = k.toBase58(), x = acc.get(id); if (x) { x.used = now(); return Promise.resolve(); } const going = loading.get(id); if (going) return going;
  if (!keep) {
    if (loading.size >= most) return Promise.reject(new No("busy", "too many new accounts at once"));
    if (acc.size >= MOST_ACC) { const old = [...acc].filter(([, y]) => !y.keep && now() - y.used > 10_000).map((y) => ({ y, open: inUse(y[1]) })).sort((a, b) => Number(a.open) - Number(b.open) || a.y[1].used - b.y[1].used).slice(0, MOST_ACC / 10).map((a) => a.y); if (!old.length) return Promise.reject(new No("busy", "too many accounts")); old.forEach(([i]) => forget(i)); }
  }
  const p = (async () => { for (const t0 = now(); ; ) {
    // what a line did not tell is not noticed here: so nothing is taken in while there is none, nor when it has changed meanwhile
    while (missed || !taken() || !begin()) { if (!keep) throw NO_NEWS(); await sleep(100); } const n = lines;
    // no more is read of it than such an account has, for anybody can name one of 10 MB. What the line has said of it counts if it is not older
    const got = await conn.getAccountInfoAndContext(k, { commitment: "processed", dataSlice: { offset: 0, length: kind.size + 1 } }), e_ = early.get(id), e = e_ && !wild(e_.at) ? e_ : undefined, a: any = e && e.at >= got.context.slot ? e.a : got.value, at = Math.max(got.context.slot, e?.at ?? 0);
    if (n === lines && !missed && !wild(got.context.slot) && got.context.slot >= toldFrom && !older(Math.max(got.context.slot - 1, e?.at ?? 0), LOST[place(id)])) { if (!fits(kind, a)) throw new No("seat", "no such account"); early.delete(id); acc.set(id, { a, at, gone: 0, was: new Set(), kind, used: now(), keep, wake: new Set() }); return; }
    if (!keep && now() - t0 > 1500) throw NO_NEWS(); await sleep(keep ? 500 : 150);
  }
  })().finally(() => loading.delete(id)); loading.set(id, p); return p;
}
/** a seat or a portfolio with something open: it is not forgotten, however long nobody asks for it, so its close needs no question to the node and finds a place that is kept for closes */
const inUse = (x: Acc): boolean => { try { const p = isSeat(x.a) ? acc.get(ord.seatFields(rc, x.a).portfolio.toBase58()) : x; if (!p) return false; if (p.open?.of !== p.a.data) { p.open = { of: p.a.data, is: false }; p.open.is = core.marketsOf(core.parsePortfolio(p.a.data)).length > 0; } return p.open!.is; } catch { return false; } };
setInterval(() => { for (const [id, x] of acc) if (!x.keep && now() - x.used > IDLE_MS && !inUse(x)) forget(id); }, Math.min(60_000, IDLE_MS / 4));
const holds = (k: PublicKey) => core.marketsOf(core.parsePortfolio(acc.get(k.toBase58())!.a.data)).length > 0, seqNow = (seat: PublicKey) => { const x = acc.get(seat.toBase58()); return x ? ord.seatFields(rc, x.a).seq : 0n; };
const parsed = <T>(k: PublicKey, f: (b: Buffer) => T): T => f(acc.get(k.toBase58())!.a.data);
/** does the seat hold anything in this market, by what is kept here? */
const holdsIn = (seat: PublicKey, market: PublicKey) => { try { const f = ord.seatFields(rc, acc.get(seat.toBase58())!.a).portfolio; return acc.has(f.toBase58()) && posOf(f, market) !== 0n; } catch { return false; } };
const folio = (k: PublicKey) => { const x = acc.get(k.toBase58()); return x && core.parsePortfolio(x.a.data); };
/** the pool of a market, as it is now or as it was (`at`) */
const poolNow = (m: Served, at?: Was): PoolNow => ({ cfg: acc.get(m.pool.cfg.toBase58())!.a.data, at: m.pool.market, market: at ? core.parseMarket(at.market) : parsed(m.pool.market, core.parseMarket), lp: at ? core.parsePortfolio(at.lp) : parsed(m.pool.lpPortfolio, core.parsePortfolio), slot: slot + 1n, cap: m.cap });
/** Can `f`, a seat as it is or as it was, pay this opening at these prices? The number that the program would say, if not. An order that only makes the position smaller needs nothing */
function poor(m: Served, o: ord.Order, prices: bigint[], f: core.Portfolio, at?: Was, slack?: (refreshed: core.Portfolio) => bigint): { who: "seat" | "pool"; no: No } | undefined {
  if (o.reduceOnly) return; try { const x = short(o, prices, f, poolNow(m, at), slack); return x && { who: x.who, no: new No(`${x.code}` as Code, x.code === 1025 ? "more leverage than this market allows" : "too little money for this order") }; } catch (e: any) { log("pays:", e.message); return; }
}
/** contracts of the pool's market that the portfolio holds, long > 0, as the program counts them */
const posOf = (portfolio: PublicKey, market: PublicKey) => {
  const l = core.openLegs(parsed(portfolio, core.parsePortfolio)).find((x) => x.market.equals(market)); if (!l) return 0n;
  const k = parsed(market, core.parseMarket), long = l.side === 1, oi = long ? k.oiLong : k.oiShort, all = long ? k.rawBasisLong : k.rawBasisShort, n = all === 0n ? 0n : oi >= all ? l.rawBasis : (l.rawBasis * oi) / all; return long ? n : -n;
};
/** What is kept here is `processed`. When the cluster drops a block, no news says so, and the state after a fill that never was would stay. So it can be read once more, past a
 *  cache that may stand before the node (none answers a dataSlice). False: the node does not answer, or is behind what is known here of the first one.
 *  One node may be wrong about an account while the line is right (28 Dec, fifth look), and it says so to whoever asks. So: that there is none counts when it is said twice, 10 s apart, and never of what has something open, for that can not be closed; after a new line a state that was here before is
 *  no news; and what is only looked through (`round`) changes nothing. Somebody's order that does not fit what is kept here is what puts an answer in its place */
async function fresh(ks: PublicKey[], /** after a new line: the answer must be of this slot or a later one, and that is enough: what the line has told since stays, account by account. (Asked to be newer than the news of the first account as well, it never was while that one changes in every slot and the node is two behind) */ from = 0n, /** hears of each account that is not as it is kept here: then none is changed */ round?: (y: Acc) => void): Promise<boolean> {
  const got = await conn.getMultipleAccountsInfoAndContext(ks, { commitment: "processed", dataSlice: { offset: 0, length: 1_000_000 } }).catch((e) => { log("read again:", e.message); return null; }); if (!got || wild(got.context.slot)) return false; if (stuckAt && got.context.slot > readTo) { readTo = got.context.slot; stuckAt = now(); }
  const ok = from ? BigInt(got.context.slot) >= from : !older(got.context.slot, acc.get(ks[0].toBase58())?.at ?? 0); if (ok || !from) got.value.forEach((a: any, i) => { const id = ks[i].toBase58(), y = acc.get(id); if (!y || older(got.context.slot, y.at)) return;
    if (!fits(y.kind, a)) { if (y.keep || inUse(y)) return; y.gone ||= now(); if (now() - y.gone < GONE_MS) return; forget(id, got.context.slot); y.wake.forEach((f) => f()); /* closed: no line says so */ return; } y.gone = 0;
    if (round) { if (!y.a.data.equals(a.data)) round(y); } else if (!from || !y.was.has(stateOf(a))) put_(y, a, got.context.slot); }); return ok;
}
const GONE_MS = 10_000;
/** The seat, its portfolio and the pool's side: at most once a second for a seat, and `most` for all. `alone`: only the seat, for somebody who names a portfolio that may be anything */
const readAgain = new Map<string, { at: number; p: Promise<boolean> }>();
function seatAgain(m: Served, s: Signed, most: () => boolean, alone = false): Promise<boolean> {
  const id = s.o.seat.toBase58() + (alone ? "?" : ""), was = readAgain.get(id); if (was && now() - was.at < 1000) return was.p; if (!most()) return Promise.resolve(false);
  const p = fresh(alone ? [s.o.seat] : [s.o.seat, s.portfolio, m.pool.lpPortfolio, m.pool.market]); readAgain.set(id, { at: now(), p }); if (readAgain.size > 1000) for (const [k, x] of readAgain) if (now() - x.at >= 1000) readAgain.delete(k); return p;
}
/** news of this account, or `ms` */
const change = (y: Acc, ms: number) => new Promise<void>((ok) => { const f = () => { y.wake.delete(f); clearTimeout(t); ok(); }, t = setTimeout(f, ms); y.wake.add(f); });
/** What the seat, as it is kept here, says against this pool, portfolio and key; undefined: nothing, or the seat is not known here */
const unfit = (m: Served, s: Signed): No | undefined => {
  const e = acc.get(s.o.seat.toBase58()); if (!e) return; let x: ord.Seat; try { x = ord.seatFields(rc, e.a); } catch { return new No("seat", "not a seat"); }
  if (!x.portfolio.equals(s.portfolio) || !x.rcfg.equals(m.pool.cfg)) return new No("seat", "not a seat of this pool, or another portfolio"); if (!ord.mayTrade(x, s.key, slot > s.o.lastSlot ? slot : s.o.lastSlot)) return new No("key", "this key may not trade for the seat, or not until the last slot of this order"); /* (one that runs out on the way would count against the seat) */
};
/**
 * Anybody can sign an order for any seat with a key of their own. As long as the key is not seen to be the seat's, the order takes none of the seat's places and counts for nothing there: it waits in a room for
 * strangers, with a few places for each address. The key may be new, or the seat: so its news is waited for, and it is read once more out of the strangers' share. Refused only by a read that began after the order
 * came and when our node was as far as the trader's.
 */
async function introduce(m: Served, s: Signed, ask: () => boolean) {
  const at = now(), id = s.o.seat.toBase58(), end = at + 1500 + Math.min(Number(ord.FRESH_SLOTS), Math.max(0, Number(s.o.madeSlot - slot))) * 450; await watch(s.o.seat, SEAT, false, STRANGE_LOADING);
  for (let sure = false; ; ) {
    const y = acc.get(id), no = unfit(m, s); if (!y) throw new No("busy", "try again"); if (!no) return; if (sure) throw no; if (now() > end) throw new No("busy", "the state of the seat is not certain: try again");
    if (s.o.madeSlot > slot + AHEAD) { await change(y, 50); continue; }
    const read_ = seatAgain(m, s, ask, true), late = (readAgain.get(`${id}?`)?.at ?? 0) >= at; sure = (await Promise.race([read_, change(y, 700).then(() => false)])) && late; if (!sure) await change(y, late ? 100 : 400); // (no read for this one yet: the share is used up, or the last read is under a second old)
  }
}
/** The seat, as soon as this order is its next one: an order may be signed while the one before it is on its way. */
async function seatReady(m: Served, s: Signed, end: number) {
  await watch(s.o.seat, SEAT); const e = acc.get(s.o.seat.toBase58()); if (!e) throw new No("busy", "try again"); let pf: Acc | undefined;
  for (;;) {
    const no = unfit(m, s); if (no) throw no; const x = ord.seatFields(rc, e.a); if (x.asked && !(x.forced && s.o.reduceOnly)) throw new No("asked", x.forced ? "the pool is closing this position: only closes" : "the seat waits for a close on chain");
    if (!pf) { await watch(s.portfolio, FOLIO); pf = acc.get(s.portfolio.toBase58()); if (!pf) throw new No("busy", "try again"); continue; } // only now: it is the seat's own, and the key is right
    if (x.seq === s.o.seq) break; if (x.seq > s.o.seq || now() > end) throw new No("number", `the next number is ${x.seq}`);
    if (now() > end - 800) void seatAgain(m, s, readsOf(m, s)); // the news of the fill before is late, or lost; whichever comes first ends the wait
    await change(e, 200);
  }
  if (pf!.at < e.at) await change(pf!, 200); // the fill before this one changed the portfolio too, and that news comes on its own
}
/** closes of a position that is known here have reads of their own: whoever sends openings cannot use them up */
const readsOf = (m: Served, s: Signed) => (s.o.reduceOnly && holdsIn(s.o.seat, m.pool.market) && !idle(s.o, posOf(s.portfolio, m.pool.market)) ? mayRead : mayReadToOpen);
/** All that the state kept here has to say against an order. It may be the state of a block that is gone, so nobody is refused for it before it was read again. */
async function stateReady(m: Served, s: Signed) {
  // too small for an opening, whatever the chain says: no question to the node for that
  if (!s.o.reduceOnly) { const e = big(s.o, m.px, 0n, m.min); if (e) throw e; }
  // our node may be behind the one that the trader reads: as far as the door lets an order in, it is waited for, and only then the clock of the seat begins
  for (const come = now() + Number(ord.FRESH_SLOTS) * 450; s.o.madeSlot > slot + AHEAD && now() < come; ) await sleep(50);
  const end = now() + 1500, look = async () => { await seatReady(m, s, end); const pos = posOf(s.portfolio, m.pool.market), ends = parsed(m.pool.market, core.parseMarket).status; /* Core takes no opening in a market that winds down (101), and nothing in one that is over */ if (ends > 1) throw new No("pool", "this market has ended"); if (ends && opens(s.o, pos)) throw new No("pool", "This market is ending: closing works."); if (!m.cap && opens(s.o, pos)) throw new No("pool", "This market takes no openings now: closing works."); const e = idle(s.o, pos) ?? big(s.o, m.px, pos, m.min); if (e) throw e; const f = folio(s.portfolio)!, x = poor(m, s.o, m.px ? [m.px] : [], f); if (x?.who === "seat") throw x.no;
    if (!eaten.mayOpen(s.o.seat.toBase58(), now()) && m.px) { const room = ((s.o.qty + (pos < 0n ? -pos : pos)) * m.px) / 1_000_000n / ROOM; if (poor(m, s.o, [m.px], f, undefined, () => room)?.who === "seat") throw new No("1025", "the price has eaten several orders of this seat: leave 1 % of the position as room"); } };
  try { await look(); } catch (e: any) {
    if (!acc.has(s.o.seat.toBase58())) throw e; // nothing is kept of it: the node has just said so
    // a key that may trade, or anybody at all: strangers share a small part of the reads, so they cannot use up those of the others
    const sure = await Promise.race([seatAgain(m, s, e.code === "key" || e.code === "seat" ? mayReadForAny : readsOf(m, s)), sleep(700).then(() => false)]);
    if (!sure) throw new No("busy", "the state of the seat is not certain: try again"); await look();
  }
}

// ---- markets and prices ----
/** the newest order that this server has answered, kept over a restart: it does not answer it or an older one again. A number far ahead of the chain belongs to another chain */
const MEMORY: string = cfg.memory ?? `${process.env.CFG}.slot`; let answered = 0n, told = false; try { answered = BigInt(fs.readFileSync(MEMORY, "utf8").trim()); } catch {}
/** An order that is taken: its first slot. One that is signed: the last slot in which that fill can land; a server that starts again behind that slot, by a node that is behind, takes no second order of its number until then */ const remember = (made: bigint) => { if (made <= answered) return; answered = made; try { fs.writeFileSync(`${MEMORY}.new`, `${made}`); fs.renameSync(`${MEMORY}.new`, MEMORY); } catch (e: any) { if (!told) log("cannot write", MEMORY, e.message); told = true; } };
{ const x = answered; answered = -1n; remember(x); } // (said at the start, not at the first order, when the file can not be written)
/** What was signed before the start can land until `FRESH_SLOTS` after the slot that it names, and that is two further than ours at most (`coSign`); the node that says the first slot now may be two behind the one before */
const START = ord.FRESH_SLOTS + 4n, /** so far ahead of the node, what is written down is of another chain. Twice as far as the server jumps with one new line (`Slots`, 5,000): else it would forget it on a node that is behind, and be at the tip a moment later while the fill can still land */ OTHER_CHAIN = 10_000n, since = () => { if (answered > slot + OTHER_CHAIN) { log("the newest answer is of another chain:", answered); answered = 0n; } return answered > slot + START ? answered : slot + START; };
/** the pool's two accounts as they were from `t` on */ type Was = { t: number; market: Buffer; lp: Buffer };
type Served = Market & { cap: bigint; /** a price line has named the limit: the file, written again for every new market, does not put it back */ said?: true; min: bigint; answers: Answers; px: bigint; at: number; /** of the last 30 s */ was: Was[] }; const markets = new Map<string, Served>(); /** the one program whose pools this server serves: seats are read by its rules */ let rc!: PublicKey; const strange = new Set<string>();
async function serve(x: any) {
  const id: string = x.pool.cfg, old = markets.get(id); if (old) { if (!old.said) old.cap = BigInt(x.capUsd); old.min = BigInt(x.minUsd); return; }
  const pool = Object.fromEntries(Object.entries(x.pool).map(([k, v]) => [k, pk(v as string)])) as ord.Pool; if (rc && !rc.equals(pool.program)) { if (!strange.has(id)) { strange.add(id); log("market:", id, "belongs to another program than the first one: it is not served here"); } return; }
  const its = { market: { size: core.MARKET_SIZE, by: (o: PublicKey) => o.equals(pool.percolator) }, folio: { size: core.PORTFOLIO_SIZE, by: (o: PublicKey) => o.equals(pool.percolator) }, cfg: { size: core.ADAPTER_CFG_SIZE, by: (o: PublicKey) => o.equals(pool.program) } };
  if (!cores.has(pool.percolator.toBase58()) || !rc) { const got = await conn.getMultipleAccountsInfo([pool.market, pool.cfg], "processed"); if (!fits(its.market, got[0] as any) || !fits(its.cfg, got[1] as any)) throw new Error(`${id}: no such pool`); /* (a line that names nothing real decides nothing) */ }
  listen(pool.percolator, [core.MARKET_SIZE, core.PORTFOLIO_SIZE]); listen(pool.program, [ord.SEAT_SIZE, core.ADAPTER_CFG_SIZE]); if (!listening.has("logs")) { listening.add("logs"); conn.onLogs(pool.program, (l) => { word(l.signature, l.err, l.logs).catch((e) => log("refused:", e.message)); }, "processed"); }
  await Promise.all([watch(pool.lpPortfolio, its.folio, true), watch(pool.market, its.market, true), watch(pool.cfg, its.cfg, true)]);
  const relay = await conn.getAccountInfo(pk(x.relayCfg)); if (!relay) throw new Error(`${x.relayCfg}: no relay account`); const source = new PublicKey(relay.data.subarray(72, 104)); rc = pool.program; cores.add(pool.percolator.toBase58());
  const m: Served = { pool, relayCfg: pk(x.relayCfg), relayRoot: pk(x.relayRoot), pusherSet: pk(x.pusherSet), source, cap: BigInt(x.capUsd), min: BigInt(x.minUsd), answers: new Answers(since()), px: 0n, at: 0, was: [] }; markets.set(id, m);
  { const two = [pool.market, pool.lpPortfolio].map((k) => acc.get(k.toBase58())!), f = () => { m.was = [...m.was.filter((x, i, all) => i === all.length - 1 || now() - all[i + 1].t < 30_000), { t: now(), market: two[0].a.data, lp: two[1].a.data }]; }; two.forEach((x) => x.wake.add(f)); f(); }
  log("serves", id);
}
let readAt = 0; async function readMarkets() { const t = fs.statSync(cfg.markets).mtimeMs; if (t === readAt) return; readAt = t; const all: any[] = JSON.parse(fs.readFileSync(cfg.markets, "utf8")), one = (x: any) => serve(x).catch((e) => { readAt = 0; log("market:", e.message); });
  while (all.length) await Promise.all(all.splice(0, rc ? 8 : 1).map(one)); /* (one by one until the first real one has said which program it is) */ }
const priced = (line: string) => { const t = JSON.parse(line), m = markets.get(t.m); if (!m) return; const x = tickOf(t, now()); if (!x || x.at < m.at /* older than the last one: a price that we have, or none */) return; let cap = m.cap; if (t.capUsd !== undefined && t.capUsd !== null) { cap = capOf(t.capUsd); m.said = true; } m.px = x.px; m.at = x.at; m.cap = cap; m.answers.tick(x, slot); };
/** prices: from a web socket, or (http://) one JSON line each from the feed service next to this server (keeper: lean-orders-feed.ts), which is told what is open */
function feed() {
  if (!cfg.feed.startsWith("http")) { const w = new WebSocket(cfg.feed); w.on("message", (d) => { try { priced(String(d)); } catch (e: any) { log("feed:", e.message); } }); w.on("close", () => setTimeout(feed, 200)); w.on("error", () => {}); return; }
  let rest = "", again = () => { again = () => {}; setTimeout(feed, 200); };
  // (no line is a megabyte long, and a feed that says nothing for 15 s is asked anew: its line may hang)
  http.get(`${cfg.feed}/ticks`, (r) => { r.setEncoding("utf8"); r.setTimeout(15_000, () => r.destroy()); r.on("data", (d: string) => { const l = (rest + d).split("\n"); rest = l.pop()!; if (rest.length > 1_000_000) { rest = ""; r.destroy(); } l.forEach((x) => { try { priced(x); } catch {} }); }); r.on("close", () => again()); r.on("error", () => again()); }).on("error", () => again()).setTimeout(15_000, function (this: http.ClientRequest) { this.destroy(); });
}
/** the feed service reads the token's pools at once for a waiting order */
const wanted = (id: string) => { if (cfg.feed.startsWith("http")) fetch(`${cfg.feed}/order?m=${id}`).catch(() => {}); };
const toldHot = new Map<string, number>(), hot = (id: string) => { if (!cfg.feed.startsWith("http") || now() - (toldHot.get(id) ?? 0) < 60_000) return; toldHot.set(id, now()); fetch(`${cfg.feed}/hot?m=${id}`).catch(() => toldHot.delete(id)); };

// ---- the other servers ----
type Job = { m?: Served; s?: Signed; prices: Map<number, bigint>; /** what the others said with their prices */ words: Map<number, Words>; /** which of the others have answered this server's pass that nothing is in its way there. Only that counts: what they said of it before may be old, they may have taken another one since (e2e/two-orders-late.cpp) */ word: Set<number>; /** who has another one with its number open, and says so */ against: Set<number>; /** which of the others have it, for all that they said last */ by: Set<number>; /** when it was passed on */ passed: number; /** the transaction that is on its way */ sent: string; /** a whole fill of it was on its way once: stays when `sent` is taken back for another try */ ever?: boolean; /** the chain has said what became of a fill of it (`ends`) */ told?: boolean; /** all that were on their way */ sigs: Set<string>; /** those of them with both signatures */ fills: Map<string, Fill>; /** and those of these that the chain has refused */ fell: Set<string>; /** and those of which another server says so, by its line and by its http */ agreed?: Set<string>; /** the first refusal, not said yet: another fill of the order may still land */ hush?: { sig: string; error: number }; /** the seat's portfolio when the order was taken: from then on only this and the price decide whether we sign */ had?: core.Portfolio; /** the trader has heard a no from here */ no?: boolean; /** the last that was said of it */ end?: any; /** its last slot has passed and its fills are looked up */ last?: boolean; /** it was over with that, without news of its fills */ lost?: boolean; /** it has counted against its seat */ struck?: boolean; /** which other ones with its number were brought, by whom, and when it was answered */ met: Map<string, number>; /** and as a refused fill */ cost?: boolean; /** and in the figures for whoever watches */ shown?: boolean; /** why it was refused here, before any whole fill */ why?: Code; /** a fill of it was refused for its number while others were on the way: whose number it is is being looked up */ which?: boolean; /** this server has read both portfolios again for another one's fill */ looked?: boolean; /** whose price has been compared with ours */ compared: Set<number>; /** against whom this order has counted already */ blamed: Set<number>; /** whose fills of it, signed here, had not landed in time */ slow: Set<number>; /** slots that the last fill signed here for another server had to land */ room?: bigint; steps: Record<string, number>; tell: Set<(x: any) => void>; go?: () => void; over: boolean; /** over because its fill landed, in a block that may still be dropped */ filled?: boolean; /** how often it was tried once more */ again: number; /** which refreshes the last try had */ flags?: string; /** what the others said before the order was here */ early: { from: number; f: () => void }[]; /** how often each of the others has asked or told something that costs a signature check */ heard: Map<number, number> };
/** keyed by `jobId`: an order that failed and the next one with the same number have nothing to do with each other */
const /** what became of the fills of the last 10 minutes, for whoever watches the server; null: sent, and nothing was heard of it in 30 s */ ends: { at: number; ok: boolean | null }[] = [], jobs = new Map<string, Job>(), bySig = new Map<string, string>(), fromPeer = keys.map(() => 0);
/** `from`: another server speaks of an order that is not here (yet); each has its own share, so none can fill the table for all */
function jobOf(id: string, from?: number) {
  let j = jobs.get(id); if (j) return j; if (typeof id !== "string" || id.length > 160) throw new Error("no order's name");
  if (from === undefined ? jobs.size > 40_000 : fromPeer[from] >= 10_000) throw new No("busy", "too many orders"); if (from !== undefined) fromPeer[from]++;
  numbers.set(pubOf(id), (numbers.get(pubOf(id)) ?? new Set()).add(id)); jobs.set(id, (j = { prices: new Map(), words: new Map(), word: new Set(), by: new Set(), against: new Set(), passed: 0, sent: "", sigs: new Set(), fills: new Map(), fell: new Set(), compared: new Set(), blamed: new Set(), slow: new Set(), steps: {}, tell: new Set(), over: false, again: 0, early: [], heard: new Map(), met: new Map() })); setTimeout(() => { if (!j!.no) giveUp(id, mayLand(j!) ? UNKNOWN : new No("over", "nothing was heard of it in 30 s"), true); { const k = numbers.get(pubOf(id)); k?.delete(id); if (!k?.size) numbers.delete(pubOf(id)); } if (j!.ever && !j!.told) ends.push({ at: now(), ok: null }); j!.sigs.forEach((x) => bySig.delete(x)); jobs.delete(id); if (from !== undefined) fromPeer[from]--; }, 30_000); return j;
}
const say = (id: string, x: any) => { const j = jobs.get(id); if (x.t !== "sent" && j) j.end = x; j?.tell.forEach((f) => f({ ...x, id: pubOf(id), job: saidOf(id) })); }, /** what became of it, for a copy that comes later */ sofar = (id: string, j: Job, back: (x: any) => void) => { const x = j.end ?? (j.sent ? { t: "sent", sig: j.sent } : undefined); if (x) back({ ...x, id: pubOf(id), job: saidOf(id) }); }, pubOf = (id: string) => id.slice(0, id.lastIndexOf("/")), held = (id: string) => { const j = jobs.get(id), e = j?.m?.answers.get(pubOf(id)); return e && j!.s && same(e.s, j!.s) ? e : undefined; }, /** the jobs of a number: an order that was refused and the next one, or one order that the trader has signed twice */ numbers = new Map<string, Set<string>>(), kin = (id: string) => [...(numbers.get(pubOf(id)) ?? [])].filter((k) => k !== id).map((k) => jobs.get(k)!), /** a fill of this very order is on its way under another signature: one is enough */ twinSent = (id: string) => { const s = jobs.get(id)?.s; return !!s && kin(id).some((y) => y.sent && y.s && same(y.s, s)); }, spoilt = new Waits(), /** openings that the seat could just pay, and that the price ate on the way. Nobody is banned for it; but whoever orders at the edge each time can make a fill fail that he does not like: anybody may bring the mark up to a price that has gone against him. So from the fourth in a day on there has to be room */ eaten = new Spoilt(), ROOM = 100n, /** fills of a seat that the program refused, closing ones too: the servers paid for them */ costly = new Spoilt(20, 3_600_000), partners = new Partners(), leaders = new Partners(), leaning = new Leaning(), /** ms between two tries of a seat with many refused fills: an order costs the servers a fee, and a close on chain takes about as long */ PACE_MS = 10_000;
const peers: (WebSocket | undefined)[] = [], asks = new Map<string, (from: number, s: Uint8Array | null, unlike: boolean) => void>();
/** The two servers know each other by their price keys: the one that is called sends a fresh number, the other one signs it. Nothing that comes back this way
 *  is believed: another server speaks over its own call. */
function dial(i: number) {
  const w = new WebSocket(cfg.peers[i], { headers: { "x-peer": `${me}` } }); w.on("close", () => { if (peers[i] === w) peers[i] = undefined; setTimeout(() => dial(i), 200); }); w.on("error", () => {});
  w.on("message", (d) => { try { const x = JSON.parse(String(d)); if (x.t !== "who" || !/^[0-9a-f]{32}$/.test(x.n)) return; w.send(JSON.stringify({ t: "iam", sig: Buffer.from(ed25519.sign(greeting(me, i, x.n), key.secretKey.subarray(0, 32))).toString("base64") })); peers[i] = w; } catch (e: any) { log("peer:", e.message); } });
}
/** how far the clocks of the others are from ours, in seconds: they say theirs every 10 s */
const clocks: (number | null)[] = keys.map(() => null); setInterval(() => tellAll({ t: "time", at: now() }), 10_000);
const tell = (i: number, x: any) => later(D.peer, () => { const w = peers[i]; if (w?.readyState === WebSocket.OPEN) w.send(JSON.stringify(x)); }), tellAll = (x: any) => keys.forEach((_, i) => i !== me && tell(i, x));
const wire = (f: Fill) => ({ ...f, pa: `${f.pa}`, pb: `${f.pb}`, cap: `${f.cap}`, seen: `${f.seen}` }), unwire = (f: any): Fill => ({ ...f, pa: BigInt(f.pa), pb: BigInt(f.pb), cap: BigInt(f.cap), seen: BigInt(f.seen) });
const pass = (m: Served, s: Signed) => ({ t: "order", pool: m.pool.cfg.toBase58(), key: s.key.toBase58(), sig: Buffer.from(s.sig).toString("base64"), order: ord.orderMessage(s.o).toString("base64"), portfolio: s.portfolio.toBase58() });
const read = (x: any): Signed => { const o = ord.parseOrder(Buffer.from(String(x.order), "base64")); ord.orderMessage(o); /* throws for one that no key could have signed */ return { key: pk(x.key), sig: Buffer.from(String(x.sig), "base64"), o, portfolio: pk(x.portfolio) }; }, up = () => keys.map((_, i) => i).filter((i) => i !== me && peers[i]?.readyState === WebSocket.OPEN);
/** Another server has taken this order (`no`: and says so because it stands in the way of one that this server has passed on). If another one with its number is open here, the trader has signed two: ours stays, and the other server hears of it.
 *  **The one that stands at two servers stays:** when both others have the same one, ours ends and they get their word. So nobody ends an order with a second one when he has seen its price (council rw-final-doors-1227-r4), and yet never two are signed:
 *  a server signs only what the third one has given its word on, and it gives none while its own rival is open. All ways in which these words can cross: e2e/two-orders-late.cpp. Else it is an order like any other. */
function passed(from: number, x: any, again = false) {
  const m = markets.get(String(x.pool)), s = read(x), id = jobId(s), r = m?.answers.rival(s, slot, now()), take = () => { order(x, () => {}, mayMeetFrom[from], `server ${from} ${s.o.seat.toBase58()}`, mayMeetFrom[from], `/${from}`).catch((e) => log("order:", e.message)); };
  // This first, and under no limit: the other honest server's word that it has a rival is all that keeps the two from signing one each, so whoever could use up a limit here could have both. Also when this one was heard of before: ours may have come since
  if (r) { const y = jobs.get(jobId(r)), one = `${from}/${id}`; if (!x.no) { if (now() - (y?.met.get(one) ?? 0) < 1000) return; /* said a moment ago: a hacked server that brings it again for every answer would never end */ if (y && y.met.size < 1000) y.met.set(one, now()); }
    let j: Job | undefined; try { j = heardOf(from, x, id); } catch { /* no room to note it */ } if (y && j && stands(m!, r, y) && keys.every((_, i) => i === me || j.by.has(i)) && valid(from, s)) { yields(m!, r, y, s); j.by.forEach((i) => tell(i, { t: "word", id })); return take(); }
    if (!x.no) { tell(from, objection(m!, r)); /* and its word as soon as ours is known to be refused */ if (!again && y && y.met.size < 1000 && doubt(jobId(r))) settled(pubOf(id)).then(() => { if (!m!.answers.rival(s, slot, now())) passed(from, x, true); }).catch((e) => log("peer:", e.message)); } else if (y && stands(m!, r, y)) against(m!, s, r, y, from); return; }
  if (!x.no) tell(from, { t: "word", id }); // at once, whatever comes of it here: if another one is opened here from now on, the server that asks hears of that one and says what stands there
  if (!m || !mayPass[from]()) return; const known = jobs.get(id)?.by.has(from), j = heardOf(from, x, id); if (j.s || (known && !again)) return; // it has been passed on from here, or it is on its way through the checks
  take();
}
/** `r` is open here and in the way of the order that came. It is not answered with one again, or two servers would tell each other for ever */
const objection = (m: Served, r: Signed) => ({ ...pass(m, r), no: true });
/** Who has this one has no other one with its number any more */
const heardOf = (from: number, x: any, id: string) => { const j = jobOf(id, from); numbers.get(pubOf(id))?.forEach((k) => { if (k !== id) jobs.get(k)?.by.delete(from); }); j.by.add(from); return j; };
/** open here, and no fill of it can land yet */ const stands = (m: Served, r: Signed, y: Job) => { const e = m.answers.get(idOf(r.o)); return !!e && same(e.s, r) && !e.gave && !y.sent && !mayLand(y); };
/** A signature costs a millisecond to check. One that is wrong costs its sender: no honest server passes on what it has not checked, so this never keeps out the word of one. (A good one ends our order or stands in its way, each once) */
const deaf = keys.map(() => 0), DEAF_MS = 1000;
/** the trader of the seat has signed it */
function valid(from: number, s: Signed) {
  if (s.o.lastSlot < slot || now() < deaf[from]) return false; const seat = acc.get(s.o.seat.toBase58()); if (!seat || !ord.mayTrade(ord.seatFields(rc, seat.a), s.key, slot)) return false;
  if (signedBy(s.sig, ord.orderMessage(s.o), s.key.toBytes())) return true; if (!mayLie[from]()) deaf[from] = now() + DEAF_MS; return false;
}
/** our order `r` ends for another one with its number. One line in the log for each order that this can happen to, here or when the other one was heard of (`against`): whoever watches counts them */
const yields = (m: Served, r: Signed, y: Job, s?: Signed) => { m.answers.refuse(r, TWICE); if (y.over) return; if (s && !y.against.size) log(ONE_NUMBER, logId(r), logId(s)); y.over = true; y.why ??= TWICE.code; say(jobId(r), { t: "no", code: TWICE.code, why: TWICE.message, never: false, by: me }); };
/** The server that was asked has `s`, which is in the way of ours: ours waits for its word (`lead`). When none comes it ends, and that counts against the seat, like money taken out; not when `s` was refused here before, for a hacked server can bring that one
 *  back. (Two that cross on their way: mostly the third server has one of them, and then the other one ends at once) */
function against(m: Served, s: Signed, r: Signed, y: Job, from: number) {
  if (y.word.has(from) || y.against.has(from) || !valid(from, s)) return; y.against.add(from); const old = m.answers.refusedBefore(s); log(ONE_NUMBER, logId(r), logId(s));
  setTimeout(() => { if (y.word.has(from) || !stands(m, r, y)) return; yields(m, r, y); if (!old) strike(jobId(r), y, "two orders with one number"); }, AGAINST_MS);
}
/** Never said as a "never": the trader would sign the next one at once, for slots of this one, and a hacked server could bring this one back to end that too, and so on */
const TWICE = new No("twice", "another order with this number may still fill: wait until its last slot has passed");
/** ms that an order waits for the word of a server that has another one with its number */ const AGAINST_MS = 1000, ONE_NUMBER = "two orders with one number:";
/** a few for each order: every one costs a millisecond */
const often = (j: Job, from: number) => { const n = (j.heard.get(from) ?? 0) + 1; j.heard.set(from, n); return n > 12; };
/** Another server's fill with both signatures, rebuilt here and checked: only then this one waits for it, and only so long. */
function theirs(id: string, f: Fill, sigs: string[]) {
  const j = jobs.get(id); if (!j?.s || !j.m || !keys[f.a] || !keys[f.b] || f.a === f.b || j.sigs.has(sigs[0])) return;
  const msg = fillTx(j.m, keys, j.s, f).message.serialize(); [f.a, f.b].forEach((i, n) => { if (!signedBy(bs58.decode(sigs[n]), msg, keys[i].toBytes())) throw new Error("not the signatures of this fill"); }); j.fills.set(sigs[0], f); onWay(id, sigs[0]);
}
/** what became of a fill that another server has led */
const led = (j: Job, a: number | undefined, bad: boolean) => { if (a === undefined || a === me || (bad && j.blamed.has(a))) return; if (bad) j.blamed.add(a); leaders.note(a, bad, now()); }; // one order, one failure: it is tried again and again, and six of its fills would be enough to strike a good server off
/** a whole fill is on its way: if nothing has landed after a while, this server tries once more */
function onWay(id: string, name: string, more = {}) {
  const j = jobs.get(id)!; bySig.set(name, id); j.sigs.add(name); if (j.sent || j.over) return; j.sent = name; j.ever = true; say(id, { t: "sent", sig: name, ...more });
  const waits = () => !j.over && j.sent === name && !doubt(id) && held(id);
  // no news of it: the node is asked, for it may be the news that are missing
  setTimeout(async () => { while (waits() && now() - slotAt > 2000) await sleep(50); /* no slot is heard: a fill signed for the last one would be refused, if any lands at all */ if (!waits()) return; const s = j.s!, sure = await Promise.race([seatAgain(j.m!, s, readsOf(j.m!, s)), sleep(300).then(() => false)]); if (!waits()) return; if (sure && seqNow(s.o.seat) > s.o.seq) return log("landed without news:", id); log("nothing landed, once more:", id);
    { const f = j.fills.get(name); if (sure && f?.b === me) j.slow.add(f.a); } /* signed here, so it was sent; else one of the two others may have kept it, and nobody knows which. It counts when the order lands with somebody else's fill: nobody can do anything about a chain that takes none */ j.sent = ""; lead(id).catch(stuck(id)); }, LAND_MS);
}
/** Both signers send it, again and again, as long as it can land; after the news of its fill about once a second: the block may be dropped, and a transaction lands only once. */
function launch(id: string, tx: VersionedTransaction, f: Fill) {
  const j = jobs.get(id)!, s = j.s!, raw = Buffer.from(tx.serialize()).toString("base64"), name = bs58.encode(tx.signatures[0]); j.fills.set(name, f); const body = JSON.stringify({ jsonrpc: "2.0", id: 1, method: "sendTransaction", params: [raw, { encoding: "base64", skipPreflight: true, maxRetries: 0, preflightCommitment: "processed" }] });
  const send = () => later(D.rpc, () => { for (const u of cfg.send ?? [cfg.rpc]) fetch(u, { method: "POST", headers: { "content-type": "application/json" }, body }).then(async (x) => { const y: any = await x.json(); if (y.error) log("send:", y.error.message); }).catch((e) => log("send:", e.message)); });
  send(); const at = (j.steps.sent = now()); let n = 0; const t = setInterval(() => { if ((j.over && !j.filled) || now() - at > SEND_FOR_MS /* our slot may stand while the chain goes on */ || slot > s.o.lastSlot || slot > f.seen + ord.FRESH_SLOTS) clearInterval(t); else if ((!j.filled && seqNow(s.o.seat) <= s.o.seq) || ++n % 6 === 0) send(); }, SEND_MS);
  keys.forEach((_, i) => i !== f.a && i !== f.b && tell(i, { t: "sent", id, sigs: [name, bs58.encode(sigOf(tx, keys[f.b]))], f: wire(f) })); onWay(id, name, { by: me, steps: j.steps }); // no price before the fill is on its way
}
function hear(from: number, x: any) {
  if (x.t === "price") { const j = jobOf(x.id, from), px = BigInt(x.px), w = { seen: BigInt(x.seen), cap: BigInt(x.cap) }; if (px <= 0n) return; if (!j.prices.has(from)) { j.prices.set(from, px); j.words.set(from, w); compare(j); } j.go?.(); }
  else if (x.t === "order") passed(from, x);
  else if (x.t === "word") jobOf(x.id, from).word.add(from);
  else if (x.t === "fell") { const j = jobs.get(String(x.id)), sig = String(x.sig); if (j?.sigs.has(sig)) (j.agreed ??= new Set()).add(sig); } // (counts only beside our own line's word: `word`)
  else if (x.t === "time" && Number.isFinite(x.at)) { const off = Math.round((x.at - now()) / 100) / 10, bad = Math.abs(off) > TIME_OFF - 2; if (bad && !(Math.abs(clocks[from] ?? 0) > TIME_OFF - 2)) log(`the clock of server ${from} is ${off} s from ours; from ${TIME_OFF} s on neither signs with the other: set both (chrony, timesyncd)`); clocks[from] = off; }
  else if (x.t === "sent") { const j = jobOf(x.id, from), f = unwire(x.f), go = () => { if (!often(j, from)) theirs(x.id, f, x.sigs.slice(0, 2).map(String)); }; if (j.s) go(); else if (j.early.filter((y) => y.from === from).length < 2) j.early.push({ from, f: go }); }
  else if (x.t === "sig") asks.get(x.ask)?.(from, x.sig ? Buffer.from(x.sig, "base64") : null, x.unlike === true);
  else if (x.t === "sign") second(from, x).catch((e) => log("sign:", e.message));
}
/** how much worse for the trader the others' prices for this order are than ours. Only what was filled counts: an order that can not fill costs nothing, and with many of them anybody could blame a good server */
function compare(j: Job) {
  const mine = j.prices.get(me); if (mine === undefined || !j.s || !j.filled) return;
  for (const [i, px] of j.prices) if (i !== me && !j.compared.has(i)) { j.compared.add(i); leaning.note(i, (Number(((px - mine) * 1_000_000n) / mine) / 100) * (j.s.o.buys ? 1 : -1), now()); }
}
/** Does this server deal well for the trader of this order? undefined: it has not told a price yet */
function deals(j: Job, i: number): boolean | undefined {
  const px = j.prices.get(i), mine = j.prices.get(me); if (px === undefined || mine === undefined) return; return !off({ px: mine, cap: j.m!.cap }, px, j.words.get(i)!.cap, !j.s!.o.reduceOnly) && !leaning.is(i, now());
}
/** Is there a server that deals well, another one than `not`? One that is connected has a moment to say its price, counted from ours. */
async function better(j: Job, not = -1): Promise<boolean> {
  for (;;) { const k = up().filter((i) => i !== not && partners.may(i, now()) && leaders.may(i, now())); if (k.some((i) => deals(j, i))) return true; if (j.over || now() >= (j.steps.priced ?? 0) + WORD_MS || k.every((i) => deals(j, i) !== undefined)) return false; await sleep(5); }
}
/** a server that has another order with its number open has not given its word on this one yet */ const inWay = (j: Job, but = -1) => [j, ...twins(j)].some((y) => [...y.against].some((i) => i !== but && !y.word.has(i)));
/** The same order under another signature of its key (anybody can make as many as they like of their own): what is in the way of one is in the way of all (gem-attack-lines, 29 Dec: it was noted for the first one only, and the hacked server asked with the second) */
const twins = (j: Job) => (j.s ? kin(jobId(j.s)).filter((y) => y.s && same(y.s, j.s!)) : []);
/** Another server leads and asks for the second signature. */
async function second(from: number, x: any) {
  const f = unwire(x.f), j = jobs.get(x.id), m = j?.m; let tx: VersionedTransaction | null = null, unlike = false;
  try {
    if (blind()) throw new Error("sign: no news from the chain"); if (!m || !held(x.id) || f.a !== from || often(j!, from)) throw new Error("sign: no such order here"); 
    // Its price must be the one that it has told: else it reads ours first. And whoever takes more from the trader than others do is signed for only if nobody better is there
    if (j!.prices.get(from) !== f.pa) throw new Error("sign: not the price that it has told"); const e = held(x.id)!; if (e.px === undefined) throw new Error("sign: no price for this order here");
    const bad = !leaders.may(from, now()) ? "fails less than" : off({ px: e.px, cap: m.cap }, f.pa, f.cap, !e.s.o.reduceOnly) || leaning.is(from, now()) ? "deals better than" : ""; if (bad && (await better(j!, from))) throw new Error(`sign: another server ${bad} ${from}`);
    const pf = j!.s!.portfolio; if (!acc.has(pf.toBase58())) await watch(pf, FOLIO); if (twinSent(x.id)) throw new Error("sign: a fill of this order is on its way"); { const y = poorNow(j!, f.pa, f.pb); if (y) throw new Error(`sign: ${y.message}`); } const lp = m.pool.lpPortfolio, sign = () => { if (blind()) throw new Error("sign: no news from the chain"); /* (the line may have ended while it waited) */ if (!held(x.id) || doubt(x.id)) throw new Error("sign: no such order here"); if (twinSent(x.id)) throw new Error("sign: a fill of this order is on its way"); if (inWay(j!, from)) throw new Error("sign: another order with its number is open elsewhere"); return coSign({ s: j!.s, idx: me, now: now(), key, keys, m, cap: m.cap, slot, mark: markOf(m), pos: posOf(pf, m.pool.market), holds: { trader: holds(pf), pool: holds(lp) } }, m.answers, pubOf(x.id), f, Buffer.from(String(x.sig), "base64")); };
    // the third one's word first, as in `lead`: this one may have given its own word on another order with the number a moment before it took this one, and then only the third one knows that (gem-attack-lines, 29 Dec)
    while (up().some((i) => i !== from && !j!.word.has(i)) && now() < j!.passed + WORD_MS && !j!.over) await sleep(5);
    // one of the two is behind: this one looks again, once for an order; if that was not it, the leader does
    try { tx = sign(); } catch (e: any) { if (e.message !== UNLIKE) throw e; unlike = true; if (j!.looked || !mayRead()) throw e; j!.looked = true; await fresh([pf, lp]); tx = sign(); unlike = false; }
  } catch (e: any) { log("no signature:", e.message); }
  if (tx) remember(f.seen + ord.FRESH_SLOTS); tell(from, { t: "sig", ask: x.ask, sig: tx && Buffer.from(sigOf(tx, key.publicKey)).toString("base64"), unlike }); if (tx) { j!.room ??= f.seen + ord.FRESH_SLOTS - slot; launch(x.id, tx, f); }
}
/** The seat as it was when the order was taken can not pay at these prices. So nobody who has seen the price can make it fill, or not: it was settled before. (Not asked when the pool has closed some of the position since) */
function poorNow(j: Job, ...px: bigint[]): No | undefined { const f = folio(j.s!.portfolio); if (!j.had || (f && moneyIn(f).held !== moneyIn(j.had).held)) return; const o = j.s!.o; if (!o.reduceOnly) try { if (dear(o, px, j.had, poolNow(j.m!))) return new No("worst", "the price with the pool's fee has passed the worst price of the order"); } catch (e: any) { log("pays:", e.message); } const x = poor(j.m!, o, px, j.had); return x?.who === "seat" ? x.no : undefined; }
const markOf = (m: Served) => parsed(m.pool.market, core.parseMarket).markPrice;

// ---- an order ----
/** May a fill of this order with both signatures still land, for all that is known here (also one that another server was asked to sign and has not refused)? Then nobody hears a no, whatever else has gone wrong: his next order would double the position. `lastWord` asks the chain */
const mayLand = (j: Job) => [...j.fills.keys()].some((x) => !j.fell.has(x));
/** this order gets no signature here from now on, and the trader hears it, unless a fill may still land. `last`: the chain has been asked */
const giveUp = (id: string, e: No, last = false) => { const j = jobs.get(id); if (!j?.m || !j.s || j.over) return; j.m.answers.refuse(j.s, e); if (!last && mayLand(j)) return log("no word before its last slot:", id, e.code); j.over = true; j.why ??= e.code; say(id, { t: "no", code: e.code, why: e.message, never: j.m.answers.never(j.s), by: me }); };
/** nobody waits for an order whose way has broken off here */
const stuck = (id: string) => (e: Error) => { log("lead:", e.message); if (!jobs.get(id)?.sent) giveUp(id, new No("busy", "try again")); };
/** Slots that must be left for one more fill while an earlier one can still land. That one is sent until its last slot in any case, so another one at the very end gains nothing; and when the second server, a slot or two further, does not sign it any more, this server's signature keeps the number from the trader's next order for `LIVE_MS` */
const AGAIN_LEFT = 4n;
async function lead(id: string) {
  const j = jobs.get(id)!, m = j.m!, s = j.s!, mine = held(id); if (!mine || j.over || j.sent) return; if (Buffer.compare(mine.s.sig, s.sig) || twinSent(id)) return; /* (the signature that came first leads) */ const pa = j.prices.get(me); if (pa === undefined) return; // (another server's fill was heard of first, and has not landed: `go` leads when the price is here)
  // what is kept of the seat may be gone meanwhile: the place was needed, or the account is closed
  const known = () => acc.has(s.o.seat.toBase58()) && acc.has(s.portfolio.toBase58()); if (!known()) { await Promise.race([Promise.all([watch(s.o.seat, SEAT), watch(s.portfolio, FOLIO)]).catch((e) => { if (e.code === "seat" && !j.over) strike(id, j, "the seat is closed"); }), sleep(700)]); if (j.over || j.sent || !held(id)) return; if (!known()) return giveUp(id, new No("busy", "the state of the seat is not certain: try again")); }
  const own = mine.pxSlot > s.o.madeSlot ? mine.pxSlot : s.o.madeSlot;
  const look = (...px: bigint[]) => check(s.o, markOf(m), px, posOf(s.portfolio, m.pool.market)) ?? poorNow(j, ...px), no = (e: No) => giveUp(id, e);
  { const e = look(pa); if (e) return no(e); } let apart: No | undefined, asked = false, looked = false, unlike = false;
  // the other two in turn, then again with more patience. A price of another server that does not fit is that server's affair: the third one may agree
  await better(j); // whose price is far from ours, or always worse for the trader, is asked only when nobody else signs
  for (const wait of [SIGN_MS, 3 * SIGN_MS, 6 * SIGN_MS]) { let any_ = false, odd = false; const all = [...j.prices.keys()].filter((i) => i !== me), told = /* a close is asked of anybody at last: the better one may never say a price, and one that was late in a rush is no enemy */ wait === 6 * SIGN_MS && !opens(s.o, posOf(s.portfolio, m.pool.market)) ? all : partners.of(all, up(), now()), well = told.filter((i) => deals(j, i)); for (const b of wait === SIGN_MS && well.length ? well : [...well, ...told.filter((i) => !well.includes(i))]) {
    // the third one may have another order with this number: then none is signed. Its word is mostly here already
    while (((up().some((i) => i !== b && !j.word.has(i)) && now() < j.passed + WORD_MS) || inWay(j, b)) && !j.over && !j.sent) await sleep(5);
    const pb = j.prices.get(b)!; if (j.sent || j.over || !held(id) || doubt(id)) return; if (blind() || slot + (mayLand(j) ? AGAIN_LEFT : LEFT) > own + ord.FRESH_SLOTS || slot > s.o.lastSlot) break; const e = look(pa, pb); if (e) { apart = e; continue; } const both = terms(s.o, { seen: own, cap: m.cap }, j.words.get(b)!, slot); if (!both) continue; any_ = asked = true; const { seen, cap } = both;
    const f: Fill = { a: me, b, pa, pb, cap, seen, time: Math.floor(now() / 1000), blockhash, refreshTrader: holds(s.portfolio), refreshPool: holds(m.pool.lpPortfolio) }, ask = randomBytes(8).toString("hex"), tx = fillTx(m, keys, s, f), msg = tx.message.serialize(); j.flags = `${f.refreshTrader},${f.refreshPool}`;
    m.answers.sign(pubOf(id), { msg, lead: keys[me], seen, at: now() }); tx.sign([key]); const mineSig = sigOf(tx, key.publicKey), name = bs58.encode(mineSig); remember(seen + ord.FRESH_SLOTS); j.sigs.add(name); bySig.set(name, id); j.fills.set(name, f); /* from here on it may land: the other one sends it as soon as it has signed, and its answer may be late or lost */
    // the news of a good signature may be late, one that is kept back never comes: it is asked for until LATE_MS
    const good = (x: Uint8Array | null) => !!x && signedBy(x, msg, keys[b].toBytes()), sig = await new Promise<Uint8Array | null>((ok) => { let open = true; const t = setTimeout(() => { open = false; ok(null); }, wait), end = setTimeout(() => { asks.delete(ask); partners.note(b, true, now()); }, LATE_MS); asks.set(ask, (from, x, y) => { if (from !== b) return; unlike ||= y; clearTimeout(t); clearTimeout(end); asks.delete(ask); if (!x) j.fills.delete(name); /* (not signed) */ const g = good(x); if (y && !g && open) odd = true; else partners.note(b, !g, now()); ok(g ? x : null); }); tell(b, { t: "sign", ask, id, f: wire(f), sig: Buffer.from(mineSig).toString("base64") }); });
    // it sees another position than this server: who was right shows when this one has looked again. It counts against the other one only if nothing has changed
    if (!sig) { if (unlike && !looked) { looked = true; const ks = [s.portfolio, m.pool.lpPortfolio], read = await Promise.race([fresh(ks), sleep(400).then(() => false)]); if (odd && read && ks.map(holds).join() === j.flags) partners.note(b, true, now()); } else if (odd) partners.note(b, true, now()); odd = false; continue; } if (j.sent) return;
    tx.addSignature(keys[b], sig); j.steps.signed = now(); launch(id, tx, f); return;
  } if (!any_ || up().some((i) => !j.prices.has(i))) { /* also when somebody has said no at once: the third one's price is on its way */ const n = j.prices.size, end = now() + wait; while (now() < end && j.prices.size === n && !j.over && !j.sent) await sleep(5); } }
  if (j.sent || j.over || !held(id)) return; if (apart && !asked) return no(apart);
  // a server that does not sign for this one may still lead itself, and it needs this one then: the order stays until all have had their turn
  for (const end = now() + keys.length * LEAD_MS + SIGN_MS; now() < end && up().length; ) { await sleep(10); if (j.sent || j.over || !held(id)) return; } log("no second signature:", id); no(new No("busy", "the other servers do not answer"));
}
/** the first server that is up leads; the next one only if it stays silent */
const first = (id: string) => later(keys.filter((_, i) => i < me && peers[i]).length * LEAD_MS, () => { const j = jobs.get(id); if (j && !j.sent) lead(id).catch(stuck(id)); });
/** the same order at the same price once more, after a new look at both portfolios */
async function again(id: string) {
  const j = jobs.get(id)!, ks = [j.s!.portfolio, j.m!.pool.lpPortfolio], sig = j.sent; j.again++;
  j.over = false; j.sent = ""; // at once: another server may be faster, and its news of a new try must stay
  await fresh(ks);
  // this server led and nothing has changed since: the news is late, or it was not that
  if (ks.map(holds).join() === j.flags) await sleep(200);
  if (j.sent || j.over) return;
  if (ks.map(holds).join() === j.flags) { refusal(id, j, sig, STALE); return; }
  first(id);
}
const FAILED = new No("failed", "the program refused the fill");
/** this fill was refused, and none is signed here any more. The trader hears it when no other fill of the order can land */
const refusal = (id: string, j: Job, sig: string, error: number) => { if (j.s) j.m!.answers.refuse(j.s, FAILED); if (mayLand(j)) { j.hush ??= { sig, error }; return; } j.over = true; say(id, { t: "failed", sig, error }); };
/** has a fill of this number landed, in whatever signature or try? undefined: the node does not say */
async function filledBy(id: string): Promise<boolean | undefined> {
  const all = [jobs.get(id)!, ...kin(id)]; if (all.some((j) => j?.filled)) return true; const st = await conn.getSignatureStatuses(all.flatMap((j) => [...(j?.sigs ?? [])]).slice(-200)).catch(() => null); return st ? st.value.some((x) => !!x && !x.err) : undefined;
}
/**
 * The rows of `REFUSED` that say `look`: was it the trader? Not asked is how the seat looks in between, for a node tells of an account once a slot; asked is whether the fill had to land if the trader had done nothing.
 * Money: could the seat as it was when we took the order, and the pool, have paid this fill at every state of the market since? Then the trader has changed something, also if it is back by now. If not, the price has eaten it, or it was the pool.
 * (Somebody whose money has gone has done it in any case, whatever the pool had.) Number: it is used, and by no fill of ours. While the pool closes the seat (op 21, anybody can bring that about) neither is the trader's doing.
 */
async function byTrader(id: string, code: number, sig: string): Promise<boolean> {
  const row = REFUSED[code]; if (row && row.whose !== "look") return row.whose === "seat"; /* (a number without a row: what has the owner done meanwhile?) */ const j = jobs.get(id)!, m = j.m!, s = j.s!, f = j.fills.get(sig), from = j.steps.checked, money = MONEY.has(code); if (money && (!j.had || !opens(s.o, holding(j.had, poolNow(m))))) return false; /* (what only makes the position smaller can fail for money although nobody took any: the part that stays needs its margin) */ if (!row) log("a refusal that is not in the table:", id, code);
  for (let n = 0; ; n++) {
    const sure = await seatAgain(m, s, mayRead); let x = acc.get(s.o.seat.toBase58()); if (!x) { const shut = await watch(s.o.seat, SEAT).then(() => false, (e) => e.code === "seat"); if (shut) return true; x = acc.get(s.o.seat.toBase58()); } if (n === 3 && !x) return false;
    if (x) { const y = ord.seatFields(rc, x.a); if (y.asked && y.forced) return false;
      if (money) { const g = folio(s.portfolio); if (sure || n === 3) { const had = moneyIn(j.had!), is = g && moneyIn(g); if (gone(had, is)) return true; if (is && is.held !== had.held) return false;
        const less = (x: core.Portfolio) => (x.capital + x.totalLockedMm) / 1000n /* a state between two that we heard of */, px = f ? [f.pa, f.pb] : [...j.prices.values()], was = m.was.filter((_, i, all) => i === all.length - 1 || all[i + 1].t >= from); /* the same seat as it is by now, less what has come in since: when a gain of it was booked meanwhile, the market has paid that out and can not pay it to the seat of the door once more */ const since = g && is ? { ...g, capital: g.capital - (is.cash > had.cash ? is.cash - had.cash : 0n) } : undefined;
        const short_ = was.map((w) => { const y = poor(m, s.o, px, j.had!, w, less); return y && since && since.capital >= 0n && !poor(m, s.o, px, since, w, less) ? undefined : y; }).filter((y) => !!y); if (short_.some((y) => y!.who === "seat")) eaten.note(s.o.seat.toBase58(), now()); return !short_.length; } }
      else if (sure || n === 3) { if (!row && j.had && gone(moneyIn(j.had), folio(s.portfolio) && moneyIn(folio(s.portfolio)!))) return true; if ((!row || code === ord.OERR.busy) && y.asked) return true; if (y.seq > s.o.seq) { const ours = await filledBy(id); if (ours) return false; if (n > 0 && (ours === false || n === 3)) return true; } } }
    if (n === 3) return false; await sleep(1100);
  }
}
/** The last slot of an order has passed: whoever waits hears yes or no now, within `LAST_MS`, however slow the node is and however many fills were sent. The news of its fill may be missing, so all its transactions are asked for at once */
const LAST_MS = 1200, UNKNOWN = new No("over", "its last slot has passed, and the chain has not said yet what became of it: look at the position");
/** the seat, read after the last slot of this order, has not used its number */
const unused = (s: Signed) => { const at = acc.get(s.o.seat.toBase58())?.at ?? 0; return BigInt(at) > s.o.lastSlot && !wild(at) && seqNow(s.o.seat) <= s.o.seq; };
async function lastWord(id: string) {
  const j = jobs.get(id)!, end = now() + LAST_MS, by = <T>(p: Promise<T>) => Promise.race([p.catch(() => undefined), sleep(Math.max(0, end - now())).then(() => undefined)]); j.last = true; const s = j.s!, sigs = [...j.sigs].slice(-200), whole = [...j.fills.keys()].slice(-8);
  // Nothing was filled: only the seat says so, as it was after the last slot, with the number unused. What a node does not know is no answer: it may be behind the one that tells the slots here
  const known = new Map<string, any>(), free = () => unused(s), more = () => !j.over && now() < end;
  const seat = (async () => { while (more() && !free()) { await by(seatAgain(j.m!, s, mayEnd)); if (!free()) await sleep(100); } })(), asked = (async () => { while (sigs.length && more()) {
    const said = new Map(whole.map((sig) => [sig, by(conn.getTransaction(sig, { commitment: "confirmed", maxSupportedTransactionVersion: 0 }))])), st = await by(conn.getSignatureStatuses(sigs));
    for (const [i, x] of (st?.value ?? []).entries()) if (x && !j.over && !j.fell.has(sigs[i])) { const t = await said.get(sigs[i]); if (t?.meta && !j.over) landed(sigs[i], t.meta.err, t.meta.logMessages ?? []); else known.set(sigs[i], x.err); }
    if (!j.over) await sleep(200); } })();
  await Promise.all([seat, asked]); for (const [sig, err] of known) if (!j.over && !j.fell.has(sig)) landed(sig, err, []); /* (yes or no, and the node says no more) */ if (j.over) return; j.lost = true; if (seqNow(s.o.seat) > s.o.seq) return giveUp(id, new No("number", "this number is used: look at the position"), true);
  if (!free()) return giveUp(id, UNKNOWN, true); if (!j.hush) return giveUp(id, new No("over", "its last slot has passed and nothing was filled"), true); j.over = true; say(id, { t: "failed", ...j.hush });
}
setInterval(() => { for (const [id, j] of jobs) if (j.s && !j.over && !j.no && !j.last && slot > j.s.o.lastSlot) lastWord(id).catch((e) => log("last word:", e.message)); }, 200);
/** orders of the last hour whose fill was refused, or that their owner has let fail, by wallet: only for whoever watches the server (a free look at the price: docs/pool-orders.md). Nobody waits for this */
const lost: { at: number; who: string }[] = [], lose = (j: Job) => { if (j.shown || !j.s) return; j.shown = true; const x = acc.get(j.s.o.seat.toBase58()); let who = j.s.o.seat.toBase58(); try { if (x) who = ord.seatFields(rc, x.a).wallet.toBase58(); } catch {} lost.push({ at: now(), who }); if (lost.length > 10_000) lost.shift(); },
  broken = () => { while (lost.length && now() - lost[0].at > 3_600_000) lost.shift(); const n = new Map<string, number>(); for (const x of lost) n.set(x.who, (n.get(x.who) ?? 0) + 1); return { hour: lost.length, wallets: n.size, most: Math.max(0, ...n.values()) }; };
/** one order counts once against its seat, however many fills of it were refused */
const strike = (id: string, j: Job, why: string | number) => { if (j.struck || !j.s) return false; j.struck = true; lose(j); log("counts against the seat:", logId(j.s), why); spoilt.note(j.s.o.seat.toBase58(), now()); return true; };
/** What counts against the seat, and what not, is in `REFUSED`. Whether the order is over does not matter: the trader may have had his last word (`lastWord`) while this was looked up, or before the news came */
function judge(id: string, j: Job, code: number, sig: string, own?: boolean) {
  const f = j.fills.get(sig), low = code === ord.OERR.full && !!f && f.cap < j.m!.cap /* (a limit below ours: the servers' own affair) */, seat = j.s!.o.seat.toBase58(), paid = !REFUSED[code]?.free && !low; if (paid && !j.cost) { j.cost = true; lose(j); costly.note(seat, now()); }
  Promise.resolve(own ?? byTrader(id, code, sig)).then((yes) => { if (yes && strike(id, j, code) && !paid) costly.note(seat, now()); }).catch((e) => log("seat:", e.message));
}
/** the chain has refused this fill, and the order is over */
function refusedFill(id: string, code: number, sig: string, own?: boolean) {
  const j = jobs.get(id)!; refusal(id, j, sig, code); if (j.s) judge(id, j, code, sig, own);
}
/** what the chain says about a fill that we know: its own log line, or the program's refusal */
function landed(sig: string, err: any, logs: string[]) {
  const id = bySig.get(sig), j = id ? jobs.get(id) : undefined; if (!id || !j) return; if (err) { j.m?.answers.fell(pubOf(id), bs58.decode(sig)); j.fell.add(sig); } j.told = true; const num = Number(err?.InstructionError?.[1]?.Custom ?? -1);
  if (j.over || (err && j.hush)) /* (its first refusal is told and judged once, however many tries were on their way) */ { if (err && j.lost && !j.filled && j.s) judge(id, j, num, sig); if (!j.over && !mayLand(j)) { j.over = true; say(id, { t: "failed", ...j.hush }); } return; } ends.push({ at: now(), ok: !err }); const f = j.fills.get(sig); if (!err) { led(j, f?.a, false); for (const a of j.slow) if (a !== f?.a) led(j, a, true); } // (no fill to it: this server led, and the other one was faster to send)
  if (err) {
    const code = num, s = j.s; log("refused:", id, code, j.flags ?? ""); if (LEADERS_DOING.has(code) && (code !== ord.OERR.full || (!!f && f.cap < j.m!.cap)) && (code !== ord.OERR.expired || (s && slot < s.o.lastSlot && f?.b === me && (j.room ?? 0n) < 5n))) led(j, f?.a, true);
    // too late: the leader's doing only if it left little time, which only the server knows that signed with it. Else it was the order's own last slot, or the chain was slow
    // two servers sent it, or one twice: the other fill has landed and that news is on its way, or the trader has used the number. Only the chain knows
    if (code === ord.OERR.usedUp && j.sigs.size > 1) { if (!j.which) { j.which = true; byTrader(id, code, sig).then((yes) => { if (!yes) return; if (j.over) strike(id, j, code); else refusedFill(id, code, sig, true); }).catch((e) => log("seat:", e.message)); } return; }
    // somebody else's fill gave the pool its first position (or took its last) meanwhile, so the refresh was wrong: the same order at the same price once more
    if (code === STALE && j.again < 2 && s && j.prices.size > 1) { again(id); return; }
    refusedFill(id, code, sig); return; }
  j.over = j.filled = true; compare(j);
  const e = ord.fillEvent(logs); say(id, { t: "done", sig, slot: `${slot}`, ...(e ? { px: `${e.px}`, qty: `${e.qty}`, exit: e.exit } : {}) }); // (without a price: it is filled, and the node has not said more)
}
/** What the line says about a fill. That it was refused frees its number, and the trader may sign the next order at once: so the line alone does not say that while the fill can still land (gem-attack-lines, 28 Dec: one false word, and two orders with one number were signed). http is
 *  asked as well, and the server that has both tells the others: so no order waits for the server whose http is the last. When nobody knows, the refusal counts as soon as the fill can not land any more */
const asking_ = new Map<string, string>(), asideSaid = new Set<string>();
/** a fill of this order was refused, says the line, and http has not said so yet. The trader may have heard it from another server whose http was sooner: so nobody signs or sends this order once more, and nobody leads it */
const doubt = (id: string) => { const j = jobs.get(id), all = j ? [j, ...twins(j)] : []; for (const x of asking_.values()) if (x === id || all.includes(jobs.get(x)!)) return true; return false; };
/** and he may have signed the next order with its number: that one waits here for http, and is not turned away. Not as long as another server waits for our word (`AGAINST_MS`): then that one has ended the order, and it must not be taken here */
const settled = async (number: string) => { for (const end = now() + AGAINST_MS - 150; now() < end && [...asking_.values()].some((x) => pubOf(x) === number); ) await sleep(10); };
async function word(sig: string, err: any, logs: string[]) {
  const id = bySig.get(sig), j = id ? jobs.get(id) : undefined; if (!j) return; if (!err || j.fell.has(sig)) return landed(sig, err, logs); if (asking_.has(sig)) return; asking_.set(sig, id!);
  try { const f = j.fills.get(sig), can = () => { const at = slot - slots.lead(); /* (a line up to 6 slots ahead is believed) */ return at <= (j.s?.o.lastSlot ?? 0n) && (!f || at <= f.seen + ord.FRESH_SLOTS); }; let x: any; const known = () => x || asideSaid.has(sig) || j.agreed?.has(sig), heard = (async () => { while (asking_.has(sig) && !known()) await sleep(20); })();
    /* asked again and again, and whichever answer is the first counts: a node may take more than a second for each (gem-diff-servers, 29 Dec), or never answer one */ for (let ms = 100; can() && !known(); ms = Math.min(1000, ms * 2)) { conn.getSignatureStatuses([sig]).then((y) => { x ??= y.value[0]; }).catch(() => {}); await Promise.race([sleep(ms), heard]); }
    if (x?.err) { err = x.err; /* why, by http: it may count against the seat */ tellAll({ t: "fell", id, sig }); }
    else if (x) { /* who is right? The seat says it: is its number used? As http itself has it at that slot, or when the fill can not land any more. (Not as it is kept here: that is the word of the line, which may be the one that is wrong; only when http does not give the seat by then, it has to do. And a slot that http names may be one that has not come. gem-attack-lines, 29 Dec) */
      const o = j.s?.o, end = o ? Math.min(x.slot, Number(f ? f.seen + ord.FRESH_SLOTS : o.lastSlot) + 1) : 0; let next: bigint | undefined;
      while (o && next === undefined) { fresh([o.seat]).catch(() => {}); const got = await Promise.race([conn.getAccountInfoAndContext(o.seat, { commitment: "processed", dataSlice: { offset: 0, length: SEAT.size + 1 } }).catch(() => null), sleep(2000).then(() => null)]); if (got && got.context.slot >= end && fits(SEAT, got.value)) next = ord.seatFields(rc, got.value as any).seq; else if (slot > (f ? f.seen + ord.FRESH_SLOTS : o.lastSlot)) next = seqNow(o.seat); else await sleep(200); }
      if (!o || next! > o.seq) return log("the line says refused, http says filled:", sig); }
  } finally { asking_.delete(sig); } landed(sig, err, logs);
}
/** true: its signature was wrong */
async function order(x: any, back: (x: any) => void, meet: () => boolean, /** the address or connection that it comes from */ who: string, /** may a seat be read once more for a key that it does not have here? */ ask = () => ownRead.may(who, now()) && mayReadForAny(), /** whose places of the seat it takes: what another server passes on finds its own, or a trader could keep it out */ from = ""): Promise<boolean | void> {
  const at = now(); let s: Signed, id = "", job = ""; const m = markets.get(String(x.pool)); try { s = read(x); id = idOf(s.o); job = jobId(s); } catch (e: any) { return back({ t: "no", id, code: "form", why: "not an order" }); }
  try {
    if (!m) throw new No("pool", "this server does not serve the pool"); const seat = s.o.seat.toBase58();
    { const j = jobs.get(job); if (j?.s && same(j.s, s)) { j.tell.add(back); return sofar(job, j, back); } }
    if (blind()) throw NO_NEWS();
    if (now() - m.at > PRICE_AGE_MS) { const e = new No("price", "no live price"); if (mayBury()) { m.answers.door(s, slot, ord.FRESH_SLOTS); m.answers.bury(s, e, at, false, !acc.has(seat) || !!unfit(m, s)); } throw e; } // never signed here from now on, and the trader hears that; not for thousands at once, a signature costs time
    // the room first, then what the order says, then its signature: an order costs next to nothing before it is sure that there is a place for it. Then the key: the seat's places are only for keys that may trade for it
    const known = acc.has(seat), closes = () => !!s.o.reduceOnly && holdsIn(s.o.seat, m.pool.market), ours = known && !unfit(m, s); if (ours) places.may(seat + from, closes()); else strangers.may(who, false);
    if (!known && !meet()) throw new No("busy", "too many new seats at once"); m.answers.door(s, slot, ord.FRESH_SLOTS); if (!ours) { const out = strangers.take(who, false); try { await introduce(m, s, ask); } catch (e: any) { if (e instanceof No) m.answers.bury(s, e, at, false, true); throw e; } finally { out(); } }
    hot(String(x.pool)); const leave = places.take(seat + from, closes()); let got: Promise<bigint>, arrived: number;
    try { ({ got, arrived } = await accept(m.answers, s, async () => {
      await settled(id); await stateReady(m, s);
      const wait = opens(s.o, posOf(s.portfolio, m.pool.market)) ? spoilt.left(seat, now()) : 0; /* (also a close that is not marked as one) */ if (wait) throw new No("spoil", `a fill of this seat failed because of what was done in the seat meanwhile: it can open again in ${Math.ceil(wait / 1000)} s. Closing works.`); if (!costly.mayTry(seat, now(), PACE_MS)) throw new No("busy", "many fills of this seat were refused in the last hour: one try every ten seconds");
    }, now, () => slot)); } finally { leave(); } remember(s.o.madeSlot);
    wanted(String(x.pool)); const j = jobOf(job); j.tell.add(back); if (j.s) return sofar(job, j, back); j.m = m; j.s = s; j.no = false; j.why = undefined; /* (of a copy before it) */ j.had = folio(s.portfolio); j.steps.arrived = at; j.steps.checked = arrived; j.passed = now(); tellAll(pass(m, s)); setTimeout(() => { if (!j.over) log("open after 9 s:", id, JSON.stringify(j.steps), j.prices.size, j.sent, !!held(job)); }, 9000);
    j.early.splice(0).forEach((y) => { try { y.f(); } catch (e: any) { log("peer:", e.message); } });
    try { const px = await Promise.race([got, new Promise<never>((_, no) => setTimeout(() => no(new No("price", "no live price")), Math.max(1, arrived + WAIT_MS - now())))]); j.steps.priced = now(); j.prices.set(me, px); compare(j); tellAll({ t: "price", id: job, px: `${px}`, seen: `${m.answers.pxSlotOf(s)}`, cap: `${m.cap}` }); }
    catch (e: any) { const no = e instanceof No ? e : new No("busy", "try again"); if (no !== e) log("order:", e.message); m.answers.refuse(s, no); if (mayLand(j)) return; /* the other two have filled it, or are about to */ throw no; }
    let on = false; j.go = () => { if (on || j.prices.size < 2) return; on = true; first(job); }; j.go(); setTimeout(() => { if (!on && !j.sent) giveUp(job, new No("busy", "the other servers do not answer")); }, Math.max(1, arrived + WAIT_MS - now()));
  } catch (e: any) { if (!(e instanceof No)) log("order:", id, e.message); const no = { t: "no", code: e.code ?? "busy", why: e.message, never: !m || (e !== TWICE && m.answers.never(s)), by: me }; { const j = jobs.get(job); if (j?.s === s) { j.no = true; j.why ??= no.code; say(job, no); } /* (an order that is at work here hears nothing of what was refused to a copy; one with something else changed bears its name too, and the hacked server can make one) */ else if (j?.s && same(j.s, s)) { j.tell.add(back); sofar(job, j, back); } else { if (j && !j.s) { j.no = true; j.why ??= no.code; } back({ ...no, id, job: saidOf(job) }); } } return e.message === WRONG; }
}
/** orders whose seat is being looked at; and those whose key is not known to be the seat's */
const places = new Places(), strangers = new Places(5_000, 0, 8), /** each address has a small share of the reads for strangers: five at once, one in two seconds */ ownRead = new Addresses(0, 5, 0.5); setInterval(() => ownRead.clean(now()), 60_000);

// ---- the door ----
const matching = () => { while (ends.length && now() - ends[0].at > 600_000) ends.shift(); const n = (ok: boolean | null) => ends.filter((x) => x.ok === ok).length; return { filled: n(true), failed: n(false), unheard: n(null) }; };
/** the markets are being read: this server says so, and takes nobody in yet */ let ready = false; const web = http.createServer({ headersTimeout: 5_000, requestTimeout: 5_000, connectionsCheckingInterval: 2_000 }, (q, r) => { const ip = callerOf(q); if (ip !== undefined && !addresses.may(ip, now())) { r.statusCode = 429; r.end(); return; } r.setHeader("content-type", "application/json"); r.end(JSON.stringify({ idx: me, ...(!ready && { loading: true }), upMs: now() - BORN, slot: `${slot}`, /** to compare the machines */ time: Math.floor(now() / 1000), peers: keys.filter((_, i) => peers[i]).length, clocks, ws: wsUp ? wsName() : "down", wsDrops, /** since the last slot */ quietMs: now() - slotAt, blind: blind(), /** accounts kept, and changes of them that only the reading told */ kept: acc.size, untold, matching: matching(), broken: broken(), markets: [...markets].map(([id, m]) => ({ id, priceAgeMs: m.at ? Math.round(now() - m.at) : null })) })); });
const wss = new ((WebSocket as any).WebSocketServer ?? (WebSocket as any).Server)({ server: web, maxPayload: 4096, /** whose address has used up its messages is refused before there is a line: a line that is opened again and again costs more than what it says */ verifyClient: (x: { req: http.IncomingMessage }, say: (yes: boolean, code?: number) => void) => { const ip = callerOf(x.req); if (!ready) say(false, 503); else if (ip === undefined || addresses.may(ip, now())) say(true); else say(false, 429); } }), apps = new Set<WebSocket>();
/** what does not read what it gets is cut off */
const put = (w: WebSocket, y: any) => { if (w.readyState !== WebSocket.OPEN) return; if (w.bufferedAmount > 1_000_000) return w.terminate(); w.send(typeof y === "string" ? y : JSON.stringify(y)); };
/** messages a second, `most` at once */
const meter = (most: number, rate: number) => { let left = most, t = now(); return () => { const n = now(); left = Math.min(most, left + ((n - t) * rate) / 1000); t = n; if (left < 1) return false; left--; return true; }; };
/** orders that another server passes on: each costs as much as one from an app */
const /** orders that another server passes on, a second; what it says against an order here is not counted (`passed`) */ mayPass = keys.map(() => meter(400, 200)), /** wrong signatures of another server */ mayLie = keys.map(() => meter(50, 10)), /** seats that are read once more, a second */ mayRead = meter(100, 50), mayReadToOpen = meter(60, 30), /** seats that are read for the last word of an order: their own share, or a stranger's many orders that end at once would keep a close waiting */ mayEnd = meter(100, 50), mayReadForAny = meter(20, 10), /** seats that nobody has named here before: each is a question to the node */ mayMeet = meter(200, 100), /** the same for who only says hello, which needs no key: orders do not wait behind that */ mayGreet = meter(100, 50), /** orders without a price whose signature is checked, a second */ mayBury = meter(200, 100), /** lines about what others send that is nothing */ mayLog = meter(20, 0.2), /** the same as `mayMeet` for what another server passes on: its own share, so a bad one uses up nobody else's */ mayMeetFrom = keys.map(() => meter(100, 50));
/** `via`: the header in which the proxy before this server says who calls ("cf-connecting-ip"). It counts only from this machine; without it whoever comes from here has no address, and only the limits for a connection and a seat hold */
const addresses = new Addresses(cfg.address?.connections, cfg.address?.burst, cfg.address?.rate), MOST_APPS = 20_000, home = (ip: string) => ip === "::1" || /^(::ffff:)?127\./.test(ip); setInterval(() => addresses.clean(now()), 60_000);
const callerOf = (q: http.IncomingMessage) => { const ip = q.socket.remoteAddress ?? "", v = cfg.via ? q.headers[String(cfg.via).toLowerCase()] : undefined; return home(ip) ? (typeof v === "string" && v ? Addresses.said(v) : undefined) : Addresses.of(ip); };
web.maxConnections = MOST_APPS + 1_000; let callers = 0; wss.on("connection", (w: WebSocket, req: http.IncomingMessage) => {
  const back = (y: any) => put(w, y), most: number = cfg.burst ?? 20, may = meter(most, most / 2); w.on("error", () => {});
  const ip = callerOf(req), who = ip ?? `one ${++callers}`, leave = ip === undefined ? undefined : addresses.enter(ip, now()), meet = (all = mayMeet) => (ip === undefined || addresses.may(ip, now(), 7)) && all(); if (ip !== undefined && !leave) return w.close(1013, "too many connections"); if (leave) w.on("close", leave);
  /** what comes past the limits: a little is answered, then the line is cut, and its address pays for thirty messages, whether it has them or not. Reading a message costs more than all that is said about it, so the limits stand before that */
  const past = meter(2 * most, 1), open = () => w.readyState === WebSocket.OPEN, cut = () => { if (ip !== undefined) addresses.fine(ip, now(), 30); w.terminate(); }, ping = meter(20, 1); w.on("ping", () => { if (open() && !ping()) cut(); });
  const from = req.headers["x-peer"] === undefined ? -1 : Number(req.headers["x-peer"]);
  if (from !== -1) {
    // another server: it proves that it holds the price key of its place, and may then say 2,000 things a second
    if (!Number.isInteger(from) || !keys[from] || from === me) return w.close(); const n = randomBytes(16).toString("hex"), mayPeer = meter(4000, 2000); let known = false; back({ t: "who", n }); setTimeout(() => { if (!known) w.terminate(); }, 5000);
    w.on("message", (d) => { if (!open()) return;
      if (known) { try { if (mayPeer()) hear(from, JSON.parse(String(d))); } catch (e: any) { if (mayLog()) log("peer:", from, e.message); } return; }
      // its first word is the proof, or it is nobody; a wrong one costs its address as much as ten messages
      try { const x = JSON.parse(String(d)); known = x?.t === "iam" && (ip === undefined || addresses.may(ip, now(), 10)) && signedBy(Buffer.from(String(x.sig), "base64"), greeting(from, me, n), keys[from].toBytes()); } catch {} if (!known) { if (mayLog()) log("not server", from); cut(); } }); return;
  }
  if (apps.size >= MOST_APPS) return w.close(1013, "too many connections"); apps.add(w); w.on("close", () => apps.delete(w));
  w.on("message", (d) => { if (!open()) return; const busy = !may() || (ip !== undefined && !addresses.may(ip, now())); if (busy && !past()) return cut();
    let x: any; try { x = JSON.parse(String(d)); } catch { return cut(); } if (x?.t !== "order" && x?.t !== "hello") return;
    if (busy) { let id = "", job = ""; try { const o = ord.parseOrder(Buffer.from(String(x.order), "base64")); id = idOf(o); job = saidId({ o, sig: Buffer.from(String(x.sig), "base64") }); } catch {} return back({ t: "no", id, job, code: "busy", why: "too many messages", by: me }); }
    if (x.t === "order") { order(x, back, meet, who).then((wrong) => { if (!wrong) return; if (ip !== undefined) addresses.may(ip, now(), 20); w.close(1008, WRONG); }).catch((e) => log("order:", e.message)); return; }
    const m = markets.get(String(x.pool)); if (!m) return back({ t: "no", id: "", code: "pool", why: "this server does not serve the pool" }); hot(String(x.pool));
    (async () => { if (x.seat) { const seat = pk(x.seat); if (!acc.has(seat.toBase58()) && !meet(mayGreet)) throw new No("busy", "too many new seats at once"); await watch(seat, SEAT, false, HELLO_LOADING); await watch(ord.seatFields(rc, acc.get(seat.toBase58())!.a).portfolio, FOLIO); } back({ t: "ready", pool: x.pool, slot: `${slot}`, price: `${m.px}`, ageMs: m.at ? Math.max(0, now() - m.at) : PRICE_AGE_MS + 1, capUsd: `${m.cap}`, minUsd: `${m.min}` }); })().catch((e) => back({ t: "no", id: "", code: e.code ?? "seat", why: e.message })); });
});
// one less than the node says: it announces a slot while the one before may still take transactions, and a price "from the future" is refused (1046)
let last = 0; /** one of the three sources says a slot (`Slots`) */ const heard = (who: string, s: number) => { const x = BigInt(s) - 1n; if (!slots.told(who, x, now())) return; slot = slots.slot; slotAt = now(); for (const m of markets.values()) m.answers.clean(slot, now()); if (now() - last > 900) { last = now(); const y = JSON.stringify({ t: "slot", slot: `${slot}` }); apps.forEach((w) => put(w, y)); } };
/** http is asked every 2 s, and every second while a line is further than two sources bear out; an answer after 2 s is none. On the whole second: so the three servers ask at the same moment, and the gateway, which joins equal questions, asks a node once. (More often it would eat what the free node gives us when the paid one is away: 1.9 calls a second for everything.)
 *  It asks for a newer slot than the last one, else the gateway says again what it heard up to a second ago. (Not newer than this server needs: one wrong high word would shut http out.) "Not there yet" (-32016) is a word as well, that it is before the slot asked for: so one that was too high once does not stand. That slot is this server's own + 1 at most, so such a word moves nothing on.
 *  A question without an answer is not asked again in the same words: the gateway would join it to the one that hangs */
let asking = false, tip = 0, silent = 0; const askTip = () => { if (asking) return; asking = true; slots.asks(now()); const min = slot && tip ? Math.max(1, Math.min(tip + 1, Number(slot) + 2) - (silent % 8)) : silent % 8; Promise.race([conn.getSlot(min ? { commitment: "processed", minContextSlot: min } : "processed").catch((e) => (slot && min && e?.code === -32016 ? min - 1 : 0)), sleep(2000).then(() => 0)]).then((x) => { asking = false; if (x) { silent = 0; heard("http", tip = x); } else { silent++; slots.forget("http"); } }); };
const ticks = () => setTimeout(() => { if (Math.round(Date.now() / 1000) % 2 === 0 || slots.waits()) askTip(); ticks(); }, 1005 - (Date.now() % 1000)); ticks();
/** The second line, to the address that would be next, or the one after it when that is silent: only its slots are heard. Never to the one in use, that would be one source twice */
{ let l: any = null, to = "", at = 0, skip = 0; aside = () => { const all = [...new Set([...wsAddr.slice(wsAt + 1), ...wsAddr.slice(0, wsAt + 1)])].filter((x) => x !== saysIt); if (to && to !== saysIt && now() - at < (l ? QUIET_MS / 2 : 1000)) return; if (to && to !== saysIt) skip++; const next = all[skip % (all.length || 1)]; const was = l; l = null; if (to !== saysIt) slots.forget(to); was?.terminate(); to = ""; if (!next) return; to = next; at = now(); const w = (l = new WebSocket(next));
  w.on("open", () => { w.send('{"jsonrpc":"2.0","id":1,"method":"slotSubscribe"}'); const t = setInterval(() => { const p = markets.values().next().value?.pool.program.toBase58(); if (l !== w || w.readyState !== 1) return clearInterval(t); if (!p) return; clearInterval(t); w.send(JSON.stringify({ jsonrpc: "2.0", id: 2, method: "logsSubscribe", params: [{ mentions: [p] }, { commitment: "processed" }] })); }, 300); }); w.on("message", (d: any) => { if (l !== w) return; try { const y = JSON.parse(String(d)).params?.result, v = y?.value; if (v?.signature && v.err && bySig.has(v.signature)) { asideSaid.add(v.signature); if (asideSaid.size > 5000) asideSaid.delete(asideSaid.values().next().value!); return; } const x = y?.slot; if (Number.isSafeInteger(x)) { at = now(); heard(next, x); } } catch {} }); w.on("error", () => {}); w.on("close", () => { if (l === w) { l = null; slots.forget(next); } }); }; aside(); setInterval(() => aside(), 500); }
/** What was written while there was no line is not told afterwards. So when a new one brings slots and has taken every subscription, everything that is kept here is read once more, not older than that; until then this server is `blind`. When no answer comes for 15 s, or none that is newer than the last, the line is left: whatever holds this up, it begins anew. (One that is only late gets there: 50 slots behind takes 21 s) */
async function catchUp() {
  stuckAt = 0; const n = lines, t = now(), ms = () => now() - t; while (!taken() || !begin()) { await sleep(50); if (n !== lines) return; }
  const from = BigInt(toldFrom), ks = [...acc.keys()]; for (let i = 0; i < ks.length; i += 100) for (stuckAt ||= now(); ; ) { const k = ks.slice(i, i + 100).filter((x) => acc.has(x)).map(pk); const done = !k.length || (await fresh(k, from)); if (n !== lines) return; if (done) break; await sleep(500); if (n !== lines) return; }
  if (n !== lines || !line) return; stuckAt = 0; missed = false; log(`read again after a new line: ${ks.length} accounts, ${Math.round(ms())} ms`);
}
conn.onSlotChange((s) => { if (!line) return; newsAt = now(); said = s.slot; heard(saysIt, s.slot); if (slots.with(BigInt(s.slot) - 1n, now()) && goodLine !== lines) { goodLine = lines; if (missed) catchUp().catch((e) => { log("read again:", e.message); drop("it could not be read again"); }); } });
/** (each address gets 5 s, for the next one may be well; when none does, 10 each) */ let openAt = 0, mute = 0; setInterval(() => { if (!line || !wsUp || taken()) { openAt = 0; if (line && wsUp) mute = 0; return; } openAt ||= now(); if (now() - openAt > (mute < wsAddr.length ? QUIET_MS / 2 : QUIET_MS)) { openAt = 0; mute++; drop("it does not answer our subscriptions"); } }, 1000);
/** The line tells of changes, never that an account is closed, and a node may leave one out: so everything that is kept is looked through once a minute, 100 every 5 s, and what is said to be gone once more after `GONE_MS`. `untold`: changes that were found only so; the next order that needs the account reads it */
const ROUND_MS: number = cfg.roundMs ?? 60_000; let untold = 0; { let left: string[] = [], at = now(); setInterval(async () => {
  if (blind()) return; let ks = [...acc].filter(([, y]) => y.gone && now() - y.gone >= GONE_MS && !inUse(y)).map(([k]) => k).slice(0, 100); if (!ks.length) { if (!left.length) { if (now() - at < ROUND_MS) return; at = now(); left = [...acc.keys()]; } ks = left.splice(0, 100).filter((k) => acc.has(k)); } if (!ks.length) return;
  const odd: { y: Acc; d: Buffer; at: number }[] = []; await fresh(ks.map(pk), 1n, (y) => odd.push({ y, d: y.a.data, at: y.at })); if (!odd.length) return; const n = lines; await sleep(3000); if (n !== lines) return; for (const x of odd) if (x.y.at === x.at && x.y.a.data === x.d) { untold++; log("the line does not tell of a change, or http is wrong:", [...acc].find(([, y]) => y === x.y)?.[0] ?? ""); }
}, Math.min(5000, ROUND_MS / 4)); }
/** when there was no line any more */ let goneAt = 0; setInterval(() => { if (!line) { /* (web3.js makes a new one after a second) */ goneAt ||= now(); if (now() - goneAt > QUIET_MS) { goneAt = 0; log("no line for 10 s: a new one"); afresh(); } return; } goneAt = 0; const ms = newsAt ? QUIET_MS : QUIET_MS / 2; if (now() - Math.max(wsUp || lineAt, newsAt) > ms) drop(`no slot for ${ms / 1000} s`); else if (stuckAt && missed && now() - stuckAt > 15_000) { stuckAt = 0; drop("nothing newer could be read for 15 s"); } else { const how = slots.wrong(); if (how) drop(`it is ${how === "ahead" ? "ahead of" : "behind"} the others`); } }, 1000);
setInterval(() => { if (blind()) log(`no news from the chain for ${Math.round((now() - slotAt) / 1000)} s: nothing is signed`); }, 30_000); // (this never ends the process: a new one would ask the same nodes, and load for minutes)
const hash = async () => { try { blockhash = (await Promise.race([conn.getLatestBlockhash("processed"), sleep(2000).then(() => null)]))?.blockhash ?? blockhash; } catch {} setTimeout(hash, 400); };
web.listen(cfg.port, cfg.host ?? "127.0.0.1"); process.on("unhandledRejection", (e: any) => log("unhandled:", e?.message ?? e));
await hash(); askTip(); for (let t = now(); !slot; ) { await sleep(50); if (now() - t > 10_000) { t = now(); log("start: no two of the nodes say the slot"); } } await readMarkets(); setInterval(() => readMarkets().catch((e) => log("markets:", e.message)), 5000); feed(); keys.forEach((_, i) => i !== me && dial(i));
// the program refuses a fill whose time is more than 20 s behind the chain's, and the other servers one that is more than `TIME_OFF` from their own
{ const c = await conn.getAccountInfo(SYSVAR_CLOCK_PUBKEY).catch(() => null), behind = c ? Number(c.data.readBigInt64LE(32)) - now() / 1000 : 0; if (behind > 10) { log(`the clock of this machine is ${Math.round(behind)} s behind the chain's: set it (chrony, timesyncd)`); process.exit(1); } if (!c) log("the chain's clock could not be read"); }
// the first signature check of a fresh process takes 50 times as long as the later ones
{ const k = Keypair.generate(); for (let i = 0; i < 20; i++) { const o: ord.Order = { seat: k.publicKey, seq: BigInt(i), qty: 1n, worst: 1n, buys: true, madeSlot: 1n, lastSlot: 9n }, ix = ord.signOrderIx(k, o); try { new Answers(0n).take({ key: k.publicKey, sig: ix.data.subarray(48, 112), o, portfolio: k.publicKey }, 0, 1n).catch(() => {}); } catch {} } }
if (!cfg.via && home(cfg.host ?? "127.0.0.1")) log("no `via`: whoever comes through a proxy on this machine has no limit for an address");
ready = true; log(`server ${me} on ${cfg.port}, slot ${slot}`);
