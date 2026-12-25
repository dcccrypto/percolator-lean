/**
 * One market from launch to end on the real program files, every flow connected (economics-1225, F15). It writes a journal of plain facts (who traded what at which price, what
 * the mark was, what every account holds) that model2.py, which shares no code with this, works out again.
 * PX=file with one price a minute (JSON array, any unit), or SYN=calm|pump|crash|dead|flat|three. SEED, POOL, BUF, SPREAD, NT (traders), RATE (orders a trader a day), BIAS (0 = balanced,
 * ATTACK="pair|drop|own|quiet:times:day": somebody with all the money moves the price to `times` in 30 minutes (then half as much again), holding a long (pair: and a short of the same size that leaves at the
 * top); drop: calls off each forced close; own: keeps a wish of its own open; quiet: does nothing.
 * RULE=1: the price of a token with one DEX pool as the pushers make it since a97dc044: the pool's average over 20 s; no post while it is more than 1.5 % from Jupiter's last trade, which flips by JUP (share, 0.0095) to
 * either side. Then nobody trades either. STYLE=seer: each knows the price an hour ahead and opens only what will pay (a bound, nobody is that good).
 * PUSH="share:gap": somebody with money moves the DEX pool up by `share` and back, again and again, `gap` minutes apart, holding 9/10 of the free room each way. LEVS="300,500,500": the leverage steps.
 * LAZY="from-to,...": days in which nobody closes seats (a keeper outage), so that traders fall below zero.
 * 1 = all long, -1 = all short), STYLE=trend|random|contra|mix, GROW="day:amount,..." (creator's deposits, minus = takes out), STAKE="dayIn:amount:dayOut,...", CAP (feed cap USD), LEAVE=fwd|rev, OUT=journal.
 */
import fs from "node:fs";
import { Keypair, PublicKey, Transaction } from "@solana/web3.js";
// @ts-ignore
import { OrderWorld, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { U, TOKEN } from "@litesvm/world.js";
import { FailedTransactionMetadata } from "litesvm";
import * as core from "../../core2/index.js";
import * as rc from "../../client/risk.js";
import * as ord from "../../client/orders.js";
import { parseFeed } from "../../client/pushfeed.js";
const env = (k: string, d: string) => process.env[k] ?? d, N = (k: string, d: number) => Number(env(k, String(d))), KS = 10_000n;
let S = BigInt(N("SEED", 1)) * 7919n + 13n; const rnd = () => { S = (S * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n); return Number(S >> 11n) / 2 ** 53; }, pick = <T,>(a: T[]) => a[Math.floor(rnd() * a.length)];
const usd = (x: number) => BigInt(Math.round(x * 1e6));

// Speed only: the same address or text is not worked out twice.
{ const memo = new Map<string, any>(), find = PublicKey.findProgramAddressSync; (PublicKey as any).findProgramAddressSync = (seeds: any[], prog: PublicKey) => { const k = seeds.map((x) => Buffer.from(x).toString("hex")).join("/") + prog.toBuffer().toString("hex"); let r = memo.get(k); if (!r) memo.set(k, (r = find.call(PublicKey, seeds, prog))); return r; };
  const names = new WeakMap<any, string>(), b58 = PublicKey.prototype.toBase58; PublicKey.prototype.toBase58 = function () { let r = names.get(this); if (r === undefined) names.set(this, (r = b58.call(this))); return r; }; }

/** the launch's settings (launch/deploy/src/lib LAUNCHER2; the app's token-launch/terms.ts and views/enable.ts) */
class Eco extends OrderWorld {
  initIx(o: any = {}, cfg?: any, reg?: any) { const t = this as any; t.bps.protocol = 2000n; t.bps.buffer = 1200n; t.pool.cooldown = 150n; t.pool.delay = 4500n; return super.initIx({ minTradeFeeBps: 5n, ...o }, cfg ?? t.lcfg.publicKey, reg ?? t.registry.publicKey); }
  constructor() { super(); this.svm = (this.svm as any).withSigverify(false).withBlockhashCheck(false).withTransactionHistory(0n); }
  /** every settlement of an account that went through, in its order: the second model settles the same accounts at the same moments */ onSet: (k: string) => void = () => {}; settled = new Map<string, number>();
  /** every price post that went through */ onPost: any; info: any;
  postIx(i: number, feed: PublicKey, price: bigint, o: any = {}) { const x = super.postIx(i, feed, price, o); (this.info ??= new WeakMap()).set(x, [i, price, o.ts ?? this.ts]); return x; }
  send(ixs: any, signers: any = []): any { const s = super.send(ixs, signers); if (s.ok) for (const x of Array.isArray(ixs) ? ixs : [ixs]) { const y = this.info?.get(x); if (y) this.onPost?.(y[2], [[y[0], y[1]]]); } if (s.ok) for (const x of Array.isArray(ixs) ? ixs : [ixs]) if (x.programId?.equals?.((this as any).core) && x.data[0] === 10) for (const k of x.keys.slice(1)) { const a = k.pubkey.toBase58(); if (k.isWritable) { this.settled.set(a, (this.settled.get(a) ?? 0) + 1); this.onSet(a); } } return s; }
  market(k: PublicKey): any { return core.parseMarket(this.data(k) as any); }
  /** without deriving the address again */ seatOf(s: Seat) { return ord.seatFields((this as any).rc, (this as any).get(s.seat)!) as any; }
}
export const TERMS = { imBps: 2000n, mmBps: 1000n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 90n, maxStaleness: 4500n, minMm: 1000n, fundingCfg: 5n << 32n };
export const DIALS = (spread: bigint) => ({ lambdaBps: 10_000n, kinkBps: BigInt(env("KINK", "5000")), utilMaxBps: BigInt(env("UTIL", "200")), spreadBps: spread, lLaunch: 200n, thr: [5000n * U, 20_000n * U, 100_000n * U], lev: env("LEVS", "300,500,500").split(",").map(BigInt), epochSlots: 12n, minAgeSlots: 0n, reportTtl: 216_000n, nFloorAtoms: 200n * U, venueMode: 0, attMaxTier: 1 });

// ---- prices, one a minute
const DAYS = N("DAYS", 7), MIN = Math.round(DAYS * 1440), syn = process.env.SYN;
let px: number[];
if (process.env.PX) { const a = JSON.parse(fs.readFileSync(process.env.PX, "utf8")) as number[]; px = Array.from({ length: MIN + 1 }, (_, i) => a[Math.min(i, a.length - 1)] / a[0]); }
else { px = [1]; for (let i = 1; i <= MIN; i++) { const g = (rnd() + rnd() + rnd() + rnd() - 2) * 1.73, h = i / 1440; let v = 0.0015, m = 0;
  if (syn === "dead") { v = i % 240 === 0 ? 0.004 : 0; } if (syn === "flat") v = 0; if (syn === "pump") { v = 0.006; m = h > 2 && h < 3 ? Math.log(8) / 1440 : 0; } if (syn === "crash") { v = 0.004; m = h > 3 && h < 3.05 ? Math.log(0.12) / 72 : 0; }
  if (syn === "whip") { px.push(i % 240 > 200 && i % 240 < 210 ? 0.5 : i % 480 > 440 && i % 480 < 450 ? 1.7 : 1); continue; }
  if (syn === "three") { px.push(i % 2 ? 772 / 764 : 1); continue; } px.push(Math.max(1e-3, px[i - 1] * Math.exp(m + v * g))); } }
const [atkHow, atkX, atkDay] = env("ATTACK", "").split(":"), atkAt = atkHow ? Math.round(Number(atkDay) * 1440) : -1, atkIn = (i: number) => atkAt >= 0 && i >= atkAt && i <= atkAt + 90;
if (atkHow) px = px.map((x, i) => x * Math.exp(Math.log(Number(atkX)) * Math.min(1, Math.max(0, (i - atkAt - 2) / 30)) + Math.log(1.5) * Math.min(1, Math.max(0, (i - atkAt - 40) / 15))));
const P0 = N("P0", 1), price = (i: number) => { const x = BigInt(Math.round(px[Math.min(i, MIN)] * P0 * 1e6)); return x < 50n ? 50n : x; };

// ---- the price as the pushers make it (RULE=1), and the pusher of the DEX pool
const RULE = N("RULE", 0) === 1, JUP = N("JUP", 0.0095), [pushX, pushGap] = env("PUSH", "0:0").split(":").map(Number); let mul: number[] = [1, 1], noPrice = 0, pub = 0n;
/** the DEX pool at `m` minutes after the start of minute i (from -1 on); a push takes one trade, everything else is a line between two closing prices */
const dex = (i: number, m: number) => { const at = (j: number) => px[Math.min(Math.max(j, 0), MIN)], j = m < 0 ? i - 1 : i, f_ = m < 0 ? m + 1 : m; return (at(j - 1) + (at(j) - at(j - 1)) * f_) * (m <= 0 ? mul[0] : mul[1]); };
const units = (x: number) => { const y = BigInt(Math.round(x * P0 * 1e6)); return y < 50n ? 50n : y; };
/** what a pusher would post now; 0 = nothing */
const AVG = N("AVG", 20), hm: number[] = [1], dexAt = (t: number) => { const j = Math.max(0, Math.ceil(t)), at = (z: number) => px[Math.min(Math.max(z, 0), MIN)]; return (at(j - 1) + (at(j) - at(j - 1)) * (t - (j - 1))) * (hm[Math.min(j, hm.length - 1)] ?? 1); };
const made = (i: number, m: number) => { let a = 0; for (let k = 0; k < 10; k++) a += (AVG === 20 ? dex(i, m - (k + 0.5) / 30) : dexAt(i - 1 + m - ((k + 0.5) * AVG) / 600)) / 10; const j = dex(i, m) * (rnd() < 0.5 ? 1 + JUP : 1 - JUP); return Math.abs(a - j) > 0.015 * a ? 0n : units(a); };
const W = new Eco(), out = fs.openSync(env("OUT", "/dev/null"), "w"), ev = (o: any) => fs.writeSync(out, JSON.stringify(o.k === "wish" || o.k === "drop" ? { ...o, ts: W.ts } : o, (_, v) => (typeof v === "bigint" ? v.toString() : v)) + "\n");
const early: any[] = []; let begun = false; W.onPost = (ts: bigint, p: any) => { const r = { k: "post", t: W.slot, ts, p }; if (begun) ev(r); else early.push(r); };
const CAP = usd(N("CAP", 10_000)), f = W.newFeed(CAP); W.all(f, price(0));
const maxOi = (CAP * 9000n / 10_000n) * U / price(0), pool0 = usd(N("POOL", 1000)), SPREAD = BigInt(N("SPREAD", 300));
W.oldPools = false; const u = W.userMarket(f, pool0, { ...TERMS, maxOi }, DIALS(SPREAD)), p: GPool = { ...u, src: W.src(f) }, M = u.l.market.publicKey, C = u.l.creator, pay = W.payees(u.l);
const L0 = W.data(W.lcfg.publicKey);
const mk = (k: string) => W.of(M, k), status = () => Number(mk("status")), now = () => W.slot;
const names: string[] = ["pool"], pfls: any[] = [u.lp], wallets = new Map<string, any>(), refusals: Record<string, number> = {}, tot: Record<string, number> = {}, hit = (k: string, n = 1) => { tot[k] = (tot[k] ?? 0) + n; };
const no = (k: string, c: any) => { const s = `${k}:${c}`; refusals[s] = (refusals[s] ?? 0) + 1; };
/** what an account has now: free, locked, unpaid gains, contracts (+ long), and what the market's counters add since it was last settled */
const state = (k: any) => { const x = core.parsePortfolio(W.data(k)), l: any = x.legs.find((y: any) => y.market.equals(M) && y.side !== 0); if (!l) return { cap: x.capital + x.totalLockedMm, unp: x.legs.reduce((a: bigint, y: any) => a + BigInt(y.posPnl ?? 0n), 0n), raw: 0n, pend: 0n };
  const long = l.sideName === "long", K = mk(long ? "kLong" : "kShort"), d = l.rawBasis * (K - l.entryK), D = U * KS; return { cap: x.capital + x.totalLockedMm, unp: l.posPnl as bigint, raw: long ? l.rawBasis : -l.rawBasis, pend: d >= 0n ? d / D : -((-d + D - 1n) / D) }; };
const worth = (k: any) => { const s = state(k); return s.cap + s.unp + s.pend; };
const who = new Map<string, number>(); W.onSet = (a) => { if (!who.size) pfls.forEach((k, i) => who.set(k.toBase58(), i)); if (!who.has(a)) pfls.forEach((k, i) => who.set(k.toBase58(), i)); if (who.has(a)) ev({ k: "set", who: who.get(a) }); };
const src = () => parseFeed(W.data(f) as any).price as bigint;
/** a crank: the source's price goes in; what the chain made of it stands beside it, for the comparison only */
const crankEv = () => { const m = W.market(M); ev({ k: "crank", t: now(), src: src(), lim: (parseFeed(W.data(f) as any) as any).limPrice, moved: m.lastOracleSlot === now(), m: m.markPrice, kl: m.kLong, ks: m.kShort }); };
let lastMark = "";
const mark = (why = "") => { const m = mk("markPrice"), kl = mk("kLong"), ks = mk("kShort"); const id = `${m} ${kl} ${ks}`; if (id !== lastMark || why) { ev({ k: "mark", t: now(), m, kl, ks, ol: mk("oiLong"), os: mk("oiShort"), rl: mk("rawBasisLong"), rs: mk("rawBasisShort") }); lastMark = id; } return m; };
const bal = (why: string) => { const a = pfls.map((k) => { const s = state(k); return [s.cap, s.unp, s.raw, s.pend, W.settled.get(k.toBase58()) ?? 0]; }); mark("bal");
  ev({ k: "bal", t: now(), why, a, pot: mk("realizedPool"), ins: mk("insurance"), buf: mk("buffer"), fee: mk("rewardAccrued"), vault: W.balance(W.vault), prot: W.balance(pay.protocol), cre: W.balance(pay.creator), transit: W.balance(pay.transit), owed: mk("totalPosPnl"), prem: mk("premiumEwma"), oi: [mk("oiLong"), mk("oiShort"), mk("rawBasisLong"), mk("rawBasisShort")], book: Buffer.from(W.data(u.rcfg)).readBigUInt64LE(392), status: status(), ceil: rc.parseRiskCfg(W.data(u.rcfg)).ceilX100, ok: W.conserved() }); if (!W.conserved()) { hit("NOT CONSERVED"); } };
/** three posts and a crank in one transaction. The message is built once and only price and time change in it (signatures of the pushers are not checked here; those of traders' orders are, by the precompile). */
let tpl: { m: Buffer; at: number[]; n: number; keys: string[] } | null = null, stamp = 0;
/** one post in 25: a pusher is silent, or names three times the price */
const oddPost = (q: bigint) => { const i = Math.floor(rnd() * 3), lie = rnd() < 0.5; for (const j of [0, 1, 2]) { if (j === i && !lie) continue; const s = W.send(W.postIx(j, f, j === i ? q * 3n : q), [W.pushers[j]]); if (!s.ok) no("oddPost", s.code); } hit(lie ? "pusherLies" : "pusherSilent"); const s = W.send(W.crankIx(W.relayOf(u.l))); if (s.ok) { hit("crank"); crankEv(); } else no("crank", s.code); };
const post = (q: bigint) => { if (status() !== 0) return; if (rnd() < 0.04) return oddPost(q); if (!tpl) { const A = 0x1122334455667788n, B = 0x0102030405060708n, ixs = [...[0, 1, 2].map((i) => W.postIx(i, f, A, { ts: B })), W.crankIx(W.relayOf(u.l))], t = new Transaction({ feePayer: W.payer.publicKey, recentBlockhash: W.svm.latestBlockhash() as string }); t.add(...ixs); const c = t.compileMessage(), m = Buffer.from(c.serialize()), find = (v: bigint) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(v); const r: number[] = []; for (let i = m.indexOf(b); i >= 0; i = m.indexOf(b, i + 1)) r.push(i); return r; }; const P = find(A), TT = find(B); if (P.length !== 3 || TT.length !== 3) throw new Error("template"); tpl = { m, at: [...P, ...TT], n: 3, keys: c.accountKeys.slice(0, c.header.numRequiredSignatures).map((k) => k.toBase58()) }; }
  const m = Buffer.from(tpl.m); tpl.at.forEach((o, i) => (i < 3 ? m.writeBigUInt64LE(q, o) : m.writeBigUInt64LE(W.ts, o))); const signatures: any = {}; tpl.keys.forEach((k, i) => { const b = new Uint8Array(64); b[0] = i; b[1] = ++stamp & 255; b[2] = (stamp >> 8) & 255; b[3] = (stamp >> 16) & 255; signatures[k] = b; });
  const r: any = W.svm.sendTransaction({ messageBytes: new Uint8Array(m), signatures } as any); if (r instanceof FailedTransactionMetadata) { const c = /Custom\((\d+)\)/.exec(String(r.toString()))?.[1] ?? String(r.toString()).slice(0, 120); no("crank", c); W.send([0, 1, 2].map((i) => W.postIx(i, f, q)), W.pushers); } else { hit("crank"); W.onPost(W.ts, [[0, q], [1, q], [2, q]]); crankEv(); } };
ev({ k: "start", terms: { ...TERMS, maxOi }, spread: SPREAD, kink: Number(env("KINK", "5000")), util: Number(env("UTIL", "200")), cap: CAP, prot: L0.length, pool: pool0, slot: now(), px0: price(0), split: { protocol: core && (W as any).bps.protocol, buffer: (W as any).bps.buffer }, v: 3, head: process.env.HEAD ?? (process.env.RISK_SO ?? "").split("/").at(-2), lastCrank: mk("lastOracleSlot"), minFundDt: 25, thr: DIALS(SPREAD).thr, lev: DIALS(SPREAD).lev, scenario: process.env.NAME ?? syn ?? process.env.PX });
begun = true; for (const r of early) ev({ ...r, was: r.t, t: now() }); ev({ k: "dep", who: 0, amt: pool0 }); mark("start");

// ---- the loss buffer: the creator's $BUF and outsiders who come and go
type St = { x: any; who: string; put: bigint; out?: number; asked?: number; done?: boolean }; const stakers: St[] = [], sw: any[] = [];
const stake = (who: string, amt: bigint, outAt?: number) => { W.wait(5); const x = W.staker(u.l, amt), b0 = mk("buffer"), s = W.send([x.new_, x.put()], [x.receipt, x.k]); if (!s.ok) { no("stake", s.code); return; } stakers.push({ x, who, put: amt, out: outAt }); ev({ k: "stake", who, amt, shares: x.shares(), buf0: b0, buf: mk("buffer"), t: now() }); hit("stake"); };
const unstake = (y: St, i: number) => { if (y.done) return; if (y.asked === undefined) { const s = W.send(y.x.ask(y.x.shares()), [y.x.k]); if (s.ok) { y.asked = i; ev({ k: "ask", who: y.who, t: now(), buf: mk("buffer") }); } else no("ask", s.code); return; }
  const sh = y.x.shares(), b0 = mk("buffer"), t0 = W.balance(y.x.tok), s = W.send(y.x.take(sh), [y.x.k]); if (s.ok) { y.done = true; ev({ k: "unstake", who: y.who, shares: sh, got: W.balance(y.x.tok) - t0, buf0: b0, buf: mk("buffer"), t: now(), put: y.put }); hit("unstake"); } else no("unstake", s.code); };
W.wait(5); post(price(0)); stake("seed", U); if (N("BUF", 200) > 0) stake("creator", usd(N("BUF", 200)));
const plan = env("STAKE", "0.5:300:3.5,2:300:9").split(",").filter(Boolean).map((s, i) => { const [a, b, c] = s.split(":").map(Number); return { at: Math.round(a * 1440), amt: usd(b), out: Math.round(c * 1440), who: `outsider${i + 1}` }; });
const grow = env("GROW", "").split(",").filter(Boolean).map((s) => { const [a, b] = s.split(":").map(Number); return { at: Math.round(a * 1440), amt: usd(b) }; });

// ---- traders
const NT = N("NT", 12), RATE = N("RATE", 6), BIAS = N("BIAS", 0), STYLE = env("STYLE", "mix"); type T = { asked?: boolean; open: boolean; s: Seat; style: string; put: bigint; until: number; id: number }; const T: T[] = [];
for (let i = 0; i < NT; i++) { const m = usd(pick([20, 50, 100, 300])), s: Seat = W.sit(p, m, m); names.push(`t${i + 1}`); pfls.push(s.pfl); T.push({ open: false, s, style: STYLE === "mix" ? pick(["trend", "random", "contra"]) : STYLE, put: m, until: 0, id: i + 1 }); ev({ k: "dep", who: i + 1, amt: m }); }
if (atkHow) for (let i = NT; i < NT + 2; i++) { const m = pool0 * 3n, s: Seat = W.sit(p, m, m); names.push(`t${i + 1}`); pfls.push(s.pfl); T.push({ open: false, s, style: "atk", put: m, until: 1e9, id: i + 1 }); ev({ k: "dep", who: i + 1, amt: m }); }
if (pushX > 0) { const m = pool0 * 3n, s: Seat = W.sit(p, m, m); names.push(`t${NT + 1}`); pfls.push(s.pfl); T.push({ open: false, s, style: "atk", put: m, until: 1e9, id: NT + 1 }); ev({ k: "dep", who: NT + 1, amt: m }); }
/** BOTH="run:lift": one person holds the full long and the full short, waits until the price has gone `run` times up or down (or two days), then leaves with the losing side in parts, the winner at the end. lift > 0: they push the DEX pool there themselves, 8 % more at each part, and back at the end */
const [bothRun, bothLift] = env("BOTH", "0:0").split(":").map(Number), BI = T.length; if (bothRun > 0) for (const z of [0, 1]) { const m = pool0 * BigInt(z ? Math.ceil(Math.max(bothRun, 3) * 0.4) + 2 : 3), s: Seat = W.sit(p, m, m); names.push(`t${BI + z + 1}`); pfls.push(s.pfl); T.push({ open: false, s, style: "atk", put: m, until: 1e9, id: BI + z + 1 }); ev({ k: "dep", who: BI + z + 1, amt: m }); }
ev({ k: "names", names, styles: T.map((x) => x.style), spare: T.map((x) => W.balance(x.s.tok)) }); bal("start");
const logf = (s: any, tag: string) => { const rows: bigint[][] = s.logs.filter((l: string) => /^Program log: 0x/.test(l)).map((l: string) => l.slice(13).split(", ").map((h: string) => BigInt(h))); return rows.filter((r) => String(r[0]) === tag); };
const fillEv = (who: number, buys: boolean, qty: bigint, px_: bigint, how: string, raw: bigint, exit: boolean, x: any = {}) => { mark(); ev({ k: "fill", t: now(), who, buys, qty, px: px_, how, raw, exit, ...x }); hit(how); if (who) T[who - 1].open = W.size(p, T[who - 1].s) !== 0n; };
const quote = (q: bigint) => { const j = () => (q * BigInt(9998 + Math.floor(rnd() * 5))) / 10_000n; return [j(), j()]; };
const book = () => { const l = state(u.lp); return ord.lossBook(W.data(u.rcfg), { maxMoveBps: 90n, mark: mk("markPrice"), slot: now(), equity: l.cap + (l.pend < 0n ? l.pend : 0n), position: l.raw }); };
const pre = () => { const b = book(), l = state(u.lp); return { eq: l.cap + l.unp * 0n + (l.pend < 0n ? l.pend : 0n), room: b?.room, loss: b?.loss, lp: l.raw, ol: mk("oiLong"), os: mk("oiShort"), m: mk("markPrice") }; };
const nSet = (k: PublicKey) => W.settled.get(k.toBase58()) ?? 0, before = (xs: T[]) => { for (const x of xs) { const fr = W.fresh_(p, x.s); if (fr.length) W.send(fr); } mark(); return pre(); };
const STOP = N("STOP", 0), tops: bigint[] = []; let stopped = -1; const openPos = (x: T, buys: boolean, notional: bigint, q: bigint) => { if (stopped >= 0 && W.size(p, x.s) === 0n) { hit("stoppedOpening"); return false; } let qty = (notional * U) / q; for (let i = 0; i < 4 && qty > 0n; i++) { const fr = W.fresh_(p, x.s); if (fr.length) W.send(fr); /* as the fill's own transaction does, so that the journal says what the fill will see */ const z = pre(), qs = quote(q), s = W.fast(x.s, { buys, qty }, { px: qs, cap: CAP }); if (s.ok) { const e = ord.fillEvent(s.logs)!; ev({ k: "order", t: now(), who: x.id, buys, ask: qty, ro: false, qs, cap: CAP, px: e.px, qty: e.qty, exit: e.exit }); fillEv(x.id, buys, e.qty, e.px, "open", q, e.exit, { qs, z }); mark("fill"); return true; } no("open", s.code); ev({ k: "orderno", t: now(), who: x.id, buys, ask: qty, ro: false, qs, cap: CAP, code: s.code }); if (s.code === 1050 || s.code === 1034 || s.code === 1048) return false; qty = qty * 45n / 100n; } return false; };
const closePos = (x: T, q: bigint, part = false) => { const sz = W.size(p, x.s); if (sz === 0n) return true; const z = before([x]), qs = quote(q), n = sz < 0n ? -sz : sz, s = part ? W.fast(x.s, { buys: sz < 0n, qty: n / 2n + 1n, ro: true }, { px: qs }) : W.exit(x.s, qs); if (s.ok) { const e = ord.fillEvent(s.logs)!; ev({ k: "order", t: now(), who: x.id, buys: sz < 0n, ask: part ? n / 2n + 1n : 1n << 63n, ro: true, qs, cap: CAP, px: e.px, qty: e.qty, exit: e.exit }); fillEv(x.id, sz < 0n, e.qty, e.px, "close", q, e.exit, { qs, z }); mark("fill"); return true; } no("close", s.code); ev({ k: "orderno", t: now(), who: x.id, buys: sz < 0n, ask: part ? n / 2n + 1n : 1n << 63n, ro: true, qs, cap: CAP, code: s.code }); return false; };
const settleAsk = (x: T, q: bigint) => { x.asked = W.seatOf(x.s).asked; if (!x.asked) return; const z = before([x]), sz = W.size(p, x.s), s = W.settleAsk(x.s); if (!s.ok) { no("settle", s.code); /* nobody filled it in time: the owner takes it back */ if (now() > W.seatOf(x.s).askSlot + 150n) { const d = W.drop(x.s); if (d.ok) { hit("lateDrop"); x.asked = false; ev({ k: "drop", t: now(), who: x.id }); } else no("lateDrop", d.code); } return; } const r = logf(s, "171").at(-1); ev({ k: "settle", t: now(), who: x.id, src: src(), done: !!(r && r[1] === 2n), px: r?.[2] ?? 0n, qty: r?.[3] ?? 0n }); if (r && r[1] === 2n) { fillEv(x.id, sz < 0n, r[3], r[2], "wish", q, true, { z }); mark("fill"); } else hit("wishEnded"); x.asked = false; };
/** whoever leaves takes back a wish that is still open */
const takeBack = (x: T) => { if (!W.seatOf(x.s).asked) return; const d = W.drop(x.s); if (d.ok) { hit("tookBack"); x.asked = false; ev({ k: "drop", t: now(), who: x.id }); } else no("takeBack", d.code); };
/** the keeper's round: seats under the line, then winners against a pool that lost too much, then wishes */
const lazy = env("LAZY", "").split(",").filter(Boolean).map((z) => z.split("-").map((d) => Number(d) * 1440)); let minute = 0;
const keeper = (q: bigint) => { if (lazy.some(([a, b]) => minute >= a && minute < b)) return; mark(); const m = mk("markPrice"), thin = T.filter((x) => { if (!x.open) return false; const s = state(x.s.pfl), n = s.raw < 0n ? -s.raw : s.raw; return n > 0n && (s.cap + s.unp + s.pend) * 10_000n < ((n * m) / U) * 1300n; });
  for (let i = 0; i < thin.length; i += 4) { const g = thin.slice(i, i + 4), z = before(g), was = g.map((x) => state(x.s.pfl)), b0 = mk("buffer"), s = W.under(p, g.map((x) => x.s)); if (!s.ok) { no("under", s.code); continue; }
    const logs172 = logf(s, "172"); ev({ k: "under", t: now(), src: src(), seats: g.map((y) => y.id), res: logs172.map((r: bigint[]) => [g[g.findIndex((y) => y.s.pfl.toBuffer().readBigUInt64LE(0) === r[4])]?.id, r[1], r[2], r[3]]), buf: mk("buffer"), status: status() }); for (const r of logs172) { const j = g.findIndex((x) => x.s.pfl.toBuffer().readBigUInt64LE(0) === r[4]); if (j < 0) { hit("UNKNOWN172"); continue; } if (r[1] === 1n) fillEv(g[j].id, was[j].raw < 0n, r[3], r[2], "under", q, true, r === logs172[0] ? { z } : {}); else { mark(); ev({ k: "broke", settled: nSet(g[j].s.pfl), t: now(), who: g[j].id, raw: was[j].raw, had: was[j].cap + was[j].unp, pend: was[j].pend, buf0: b0, buf: mk("buffer"), ...(r === logs172[0] ? { z } : {}) }); hit("broke"); g[j].open = W.size(p, g[j].s) !== 0n; } mark("fill"); bal("under"); } if (status() !== 0) return; }
  const V = W as any; if (V.over) for (let r = 0; r < 6 && status() === 0; r++) { if (V.over(p) === 0n) { if (r === 0 && T.some((x) => x.style === "atk" && x.open)) ev({ k: "calm", t: now() }); break; } mark();
    const by = (sg: bigint) => T.filter((x) => W.size(p, x.s) * sg > 0n).sort((a, b) => { const d = (W.size(p, b.s) - W.size(p, a.s)) * sg; return d > 0n ? 1 : d < 0n ? -1 : 0; })[0], l = by(1n), h = by(-1n); if (!l || !h) { hit("overAlone"); break; }
    const z = before([l, h]), s = V.two(p, l.s, h.s); if (!s.ok) { no("two", s.code); break; } const g = logf(s, "172"); ev({ k: "two", t: now(), src: src(), long: l.id, short: h.id, px: g[0][2], qty: g[0][3] }); hit("two"); for (const x of [l, h]) x.open = W.size(p, x.s) !== 0n; mark("fill"); bal("two"); void z; }
  const bk = book(); if (bk?.closeWinners) for (const x of T) { if (!x.open || x.asked) continue; const sz = W.size(p, x.s), l = W.size(p, { pfl: u.lp }); if (sz === 0n || l === 0n || (sz > 0n) === (l > 0n)) continue; const z = before([x]), s = W.closeWinner(x.s); if (s.ok) { x.asked = true; hit("forced"); ev({ k: "force", t: now(), who: x.id }); ev({ k: "forced", t: now(), who: x.id, z }); } else no("force", s.code); }
  for (const x of T) if (x.asked) settleAsk(x, q); };
const distribute = () => { const a = mk("rewardAccrued"); if (a === 0n) return; const pr = W.balance(pay.protocol), cr = W.balance(pay.creator), b = mk("buffer"), s = W.send(W.distributeIx(u.l, pay)); if (!s.ok) { no("distribute", s.code); return; } ev({ k: "dist", t: now(), a, prot: W.balance(pay.protocol) - pr, cre: W.balance(pay.creator) - cr, buf: mk("buffer") - b }); hit("distribute"); if (W.send(W.distributeIx(u.l, pay)).ok && (W.balance(pay.protocol) - pr) + (W.balance(pay.creator) - cr) + (mk("buffer") - b) !== a) { hit("PAID TWICE"); } };
const lpOut = (a: bigint) => { const t = W.token(C.publicKey, 0n), hold = W.held(u.lp).length > 0, ix = rc.lpWithdraw(W.rc, { cfg: u.rcfg, percolator: W.core, dex: W.dex, market: M, lpPortfolio: u.lp, rcPda: u.rcPda, lpAuth: C.publicKey, destTok: t, mint: W.mint, vault: W.vault, tokenProgram: TOKEN, amount: a } as any), s = W.send([...(hold ? [W.refreshOf(u.lp)] : []), ix], [C]); if (s.ok) { ev({ k: "wd", who: 0, amt: a, t: now() }); hit("lpOut"); } else { no("lpOut", s.code); if (status() === 0) ev({ k: "wdno", who: 0, amt: a, t: now(), code: s.code }); } return s; };

// ---- the attacker. Here the pushers post one after the other, 10 slots apart, each every 30 (live: every 26), not all at once.
const postOne = (n: number, q: bigint) => { const s = W.send([W.postIx(n, f, q), W.crankIx(W.relayOf(u.l))], [W.pushers[n]]); if (!s.ok) no("post1", s.code); else { hit("post1"); crankEv(); } };
const atkSeen = { pool: 0n, low: 0n, dropTry: 0, dropped: 0 }, atkMove = () => { const x = T[NT]; if (atkHow === "drop" || atkHow === "own") { const st = W.seatOf(x.s); if (!st.asked) { if (atkHow === "own" && x.open) { if (W.ask(x.s, { qty: 1n, worst: 1_000_000_000_000n }).ok) { hit("atkWish"); ev({ k: "wish", t: now(), who: x.id, qty: 1n, worst: 1_000_000_000_000n }); }; } return; }
    atkSeen.dropTry++; const s = W.drop(x.s); if (s.ok) { atkSeen.dropped++; ev({ k: "drop", t: now(), who: x.id }); if (st.forced) hit("atkDroppedForced"); x.asked = false; if (atkHow === "own" && x.open && W.ask(x.s, { qty: 1n, worst: 1_000_000_000_000n }).ok) { hit("atkWish"); ev({ k: "wish", t: now(), who: x.id, qty: 1n, worst: 1_000_000_000_000n }); }; } else no("atkDrop", s.code); } };
const atkMinute = (i: number, q: bigint) => { const [a, b] = [T[NT], T[NT + 1]]; if (i === atkAt) { atkSeen.pool = worth(u.lp); atkSeen.low = atkSeen.pool; const r = (book()?.room ?? 0n) * BigInt(env("ATKPART", "9")) / 10n; const l = openPos(a, true, r, q), s = atkHow !== "pair" || openPos(b, false, r, q); hit(l && s ? "atkOpened" : "atkFAILED"); }
  if (atkHow === "pair" && i >= atkAt + 34 && b.open && !b.asked) closePos(b, q); const w = worth(u.lp); if (w < atkSeen.low) atkSeen.low = w; bal("attack"); if (i === atkAt + 90) { const l = state(u.lp); ev({ k: "attack", t: now(), ...atkSeen, end: w, lp: l.raw, m: mk("markPrice"), aOpen: a.open }); console.log(`attack ${atkHow} x${atkX}: pool ${Number(atkSeen.pool) / 1e6} lowest ${Number(atkSeen.low) / 1e6} (${(100 - Number(atkSeen.low * 10000n / atkSeen.pool) / 100).toFixed(1)} % lost), after it ${Number(w) / 1e6}; attacker still in: ${a.open}, called off ${atkSeen.dropped} of ${atkSeen.dropTry}`); } };
/** the pusher of the DEX pool: long, push up, wait for the mark, close, short, sell it back, wait, close. The DEX's price for it is worked out afterwards (crowds.py). */
let step = 0, since = 0, pushes = 0; const hold = AVG > 60 ? 1 + Math.ceil(AVG / 60) : 1; const pushMinute = (i: number, q: bigint) => { const x = T[NT], there = () => { const m = mk("markPrice"), d = m > q ? m - q : q - m; return d * 1000n <= m * 4n; }, sz = W.size(p, x.s), room = () => { const a = ((book()?.room ?? 0n) * BigInt(env("PUSHPART", "90"))) / 100n, c = (CAP * 95n) / 100n; return a < c ? a : c; }; if (x.asked) return;
  if (step === 0 && i - since >= pushGap && there()) { const n = room(); if (n > U && openPos(x, true, n, q)) { mul = [1, 1 + pushX]; step = 1; since = i; pushes++; hit("push"); } else since = i - pushGap + 10; }
  else if (step === 1 && i > since + hold && (there() || i > since + 30)) { if (sz === 0n || closePos(x, q)) { const n = room(); if (n > U) openPos(x, false, n, q); mul = [1 + pushX, 1]; step = 2; since = i; } }
  else if (step === 2 && i > since + hold && (there() || i > since + 30)) { if (sz === 0n || closePos(x, q)) { step = 0; since = i; } } };
let bs = 0, bt = 0, bq = 0n, bothRounds = 0, bothParts = 0, path = 0; const lift = (x: number) => { path += Math.abs(Math.sqrt(x) - Math.sqrt(mul[1])); mul = [mul[1], x]; };
const bothMinute = (i: number, q: bigint) => { const [a, b] = [T[BI], T[BI + 1]], za = W.size(p, a.s), zb = W.size(p, b.s), near = () => { const m = mk("markPrice"), d = m > q ? m - q : q - m; return d * 100n <= m; }; if (a.asked || b.asked) return;
  if (bs === 0 && i - bt >= 240 && near() && za === 0n && zb === 0n) { const n = ((book()?.room ?? 0n) * BigInt(env("BOTHPART", "95"))) / 100n, c = (CAP * 95n) / 100n, x = n < c ? n : c; if (x > 5n * U && openPos(a, true, x, q)) { openPos(b, false, x, q); bs = 1; bt = i; bq = q; bothRounds++; hit("both"); if (bothLift > 0) lift(bothLift); } else bt = i - 230; }
  else if (bs === 1) { const g = Number(q) / Number(bq); if (near() && ((bothLift > 0 && i > bt + 1) || g >= bothRun || g <= 1 / bothRun || i - bt > 2880)) { bs = g >= 1 ? 2 : 3; bt = i; } }
  else if (bs === 2 || bs === 3) { const [lose, win] = bs === 2 ? [b, a] : [a, b]; if (W.size(p, lose.s) !== 0n) { const eq = worth(u.lp), sz = W.size(p, lose.s), n = sz < 0n ? -sz : sz, big = (n * q) / U > eq * 5n; if (closePos(lose, q, big)) { bothParts++; hit("bothPart"); if (bothLift > 0) lift(mul[1] * 1.08); } } else if (W.size(p, win.s) === 0n || i - bt > 60) { if (W.size(p, win.s) === 0n || closePos(win, q)) { bs = 0; bt = i; if (bothLift > 0) lift(1); } } } };
// ---- the weeks
let mret = 0, ended = -1, lpBlocked = 0;
for (let i = 1; i <= MIN; i++) {
  minute = i; hm[i] = mul[1]; let q = price(i); const base = Number(price(i - 1)), far = () => { const m = mk("markPrice"), d = m > q ? m - q : q - m; return d * 10_000n > m * 85n; };
  const A = atkIn(i), moves = RULE && (AVG > 60 || mul[0] !== mul[1] || Math.abs(px[i] / px[i - 1] - 1) > 0.003), subs = A ? 15 : moves || far() ? 10 : 2; let priced = true; if (RULE && !moves) q = units(px[i] * mul[1]);
  for (let k = 0; k < subs; k++) { W.wait(150 / subs); if (moves) { const y = made(i, (k + 1) / subs); priced = y !== 0n; if (priced) { pub = y; q = y; } else { q = pub || q; noPrice++; keeper(q); continue; } } else pub = q; if (A) postOne(k % 3, q); else post(q); if (A) atkMove(); if (A || k % 5 === 4 || subs === 2) keeper(q); if (status() !== 0) break; } void base;
  mark(); if (status() !== 0) { ended = i; break; }
  if (A) atkMinute(i, q);
  mul = [mul[1], mul[1]]; if (pushX > 0 && priced) pushMinute(i, q); if (bothRun > 0 && priced) bothMinute(i, q);
  if (!priced) { hit("minuteWithoutPrice"); }
  mret = i > 60 ? Number(q) / Number(price(i - 60)) - 1 : 0;
  if (priced) for (const x of T) { if (x.style === "atk") continue; const sz = x.open ? W.size(p, x.s) : 0n;
    if (sz !== 0n && !x.asked && rnd() < 0.002) { W.money(x.s.pfl); const c = core.parsePortfolio(W.data(x.s.pfl)).capital, a = (c * BigInt(1 + Math.floor(rnd() * 1050))) / 1000n; if (a > 0n) { const s = W.takeOut(x.s, a); if (s.ok) { ev({ k: "wd", who: x.id, amt: a, t: now() }); hit("tookWhileOpen"); } else { ev({ k: "wdno", who: x.id, amt: a, t: now(), code: s.code }); hit("refusedWhileOpen"); } } }
    if (sz !== 0n && !x.asked) { if (i >= x.until || (x.style === "trend" && ((sz > 0n && mret < -0.01) || (sz < 0n && mret > 0.01)))) { if (rnd() < 0.04) { if (W.ask(x.s).ok) { x.asked = true; hit("ask"); ev({ k: "wish", t: now(), who: x.id, qty: 1n << 63n, worst: 0n }); } } else if (rnd() < 0.08 && openPos(x, sz < 0n, ((sz < 0n ? -sz : sz) * q * BigInt(110 + Math.floor(rnd() * 60))) / (100n * U), q)) { hit("turnedRound"); x.until = i + 10 + Math.round(rnd() * 120); } else if (closePos(x, q, rnd() < 0.2)) x.until = i + Math.round(rnd() * 60); } }
    else if (sz === 0n && rnd() < RATE / 1440) { let buys = rnd() < 0.5 + BIAS / 2; if (x.style === "seer") { const g = px[Math.min(i + 60, MIN)] / px[i] - 1; if (Math.abs(g) < Number(SPREAD) / 10_000 + 0.02) continue; buys = g > 0; } else if (BIAS === 0) { if (x.style === "trend") { if (Math.abs(mret) < 0.003) continue; buys = mret > 0; } if (x.style === "contra") { if (Math.abs(mret) < 0.003) continue; buys = mret < 0; } }
      let have = worth(x.s.pfl); if (have < x.put / 3n) { const w = W.balance(x.s.tok), a = w < x.put ? w : x.put; if (a > 0n) { W.must(W.payIx(6, x.s.pfl, x.s.kp.publicKey, x.s.tok, a), [x.s.kp]); ev({ k: "dep", who: x.id, amt: a, t: now() }); have += a; } } if (have < U) continue;
      const lev = Number(rc.parseRiskCfg(W.data(u.rcfg)).ceilX100) / 100; if (openPos(x, buys, BigInt(Math.floor(Number(have) * lev * (0.2 + 0.6 * rnd()))), q)) x.until = x.style === "seer" ? i + 60 : i + 10 + Math.round(-Math.log(1 - rnd()) * N("HOLD", 180)); } }
  for (const g of plan) if (g.at === i) stake(g.who, g.amt, g.out); for (const y of stakers) if (y.out !== undefined && (i === y.out || (y.asked !== undefined && !y.done && i === y.asked + 31))) unstake(y, i);
  for (const g of grow) if (i === g.at) { if (g.amt > 0n) { W.must(W.payIx(6, u.lp, C.publicKey, W.token(C.publicKey, g.amt), g.amt), [C]); ev({ k: "dep", who: 0, amt: g.amt, t: now() }); hit("lpIn"); } else { const s = lpOut(-g.amt); if (!s.ok) { g.at = i + 60; lpBlocked++; } } }
  if (i % 1440 === 0) distribute();
  if (i % 60 === 0) bal("hour");
  if (STOP > 0 && stopped < 0 && i % 5 === 0) { const v = worth(u.lp); tops.push(v); if (Number(v) < (1 - STOP) * Number(tops.slice(-2016).reduce((a, b) => (a > b ? a : b)))) { stopped = i; ev({ k: "stopped", min: i }); } }
}
if (ended >= 0) { console.log(`market ended by itself in minute ${ended}, status ${status()}`); ev({ k: "ended", t: now(), min: ended }); }
bal("weeks");
// ---- everybody leaves. The order is a choice, so that two runs can be compared.
const q = units(px[Math.min(ended >= 0 ? ended : MIN, MIN)]); if (status() === 0) for (let i = 0; i < 3000 && mk("markPrice") !== q && status() === 0; i++) { W.wait(15); post(q); if (i % 5 === 0) keeper(q); } mark(); bal("settled price");
const order = env("LEAVE", "fwd") === "rev" ? [...T].reverse() : T; for (let r = 0; r < 4 && status() === 0; r++) { for (const x of order) { if (x.asked) continue; takeBack(x); closePos(x, q); } W.wait(20); post(q); keeper(q); }
distribute(); const open_ = T.filter((x) => W.size(p, x.s) !== 0n).length;
if (status() === 0 && open_ === 0) { W.settle(); bal("all closed"); const m = state(u.lp).cap; if (m > 0n && !lpOut(m).ok) hit("POOL LOCKED"); }
const takeAll = (x: T) => { takeBack(x); for (let r = 0; r < 3; r++) { const a = core.parsePortfolio(W.data(x.s.pfl)).capital; if (a > 0n) { const s = W.takeOut(x.s, a); if (s.ok) ev({ k: "wd", who: x.id, amt: a, t: now() }); else no("take", s.code); } } }; for (const x of order) takeAll(x);
for (const y of stakers) if (!y.done && y.asked === undefined) unstake(y, 0); W.wait(4600); for (const y of stakers) if (!y.done) unstake(y, 0); bal("out");
// ---- the market ends: wind-down, what is still open is closed at the last mark, everybody claims
if (status() === 0) { W.wait(4600); const s = W.send(W.windDownIx(M)); if (s.ok) ev({ k: "wind", t: now() }); if (!s.ok) { hit("NO WIND-DOWN"); no("windDown", s.code); } }
const all = [u.lp, ...order.map((x) => x.s.pfl)]; for (let r = 0; r < 3; r++) for (const k of all) if (W.held(k).length && status() === 1) { W.send(W.refreshOf(k)); if (state(k).raw !== 0n) { const s = W.send(W.clearIx(M, k)); if (s.ok) ev({ k: "clear", who: who.get(k.toBase58()), t: now() }); if (!s.ok) { const l = W.send(core.liquidatePortfolio(W.core, { dex: W.dex, portfolio: k, markets: [M] } as any)); if (l.ok) ev({ k: "dead", who: who.get(k.toBase58()), t: now() }); if (!l.ok) no("clear", s.code); } } }
for (const x of T) { const k = rc.deriveTakerRec(W.rc, u.rcfg, x.s.pfl)[0]; if (W.get(k)) W.send(rc.syncRec(W.rc, { cfg: u.rcfg, takerPortfolio: x.s.pfl, market: M })); }
if (status() === 1) { const s = W.send(W.resolveIx(M)); if (s.ok) ev({ k: "resolve", t: now() }); if (!s.ok) no("resolve", s.code); } const cut = [mk("resolvedNum"), mk("resolvedDen")]; for (const k of all) for (let r = 0; r < 3; r++) { if (W.leg(k, M) < 0) break; const s = W.send(W.claimIx(M, k)); if (s.ok) ev({ k: "claim", who: who.get(k.toBase58()), t: now() }); if (!s.ok) { no("claim", s.code); break; } }
for (const x of order) takeAll(x); { const a = state(u.lp).cap; if (a > 0n) lpOut(a); } for (const y of stakers) if (!y.done) { if (y.asked === undefined) { unstake(y, 0); W.wait(4600); } unstake(y, 0); } distribute(); bal("end");
const stuck = T.filter((x) => worth(x.s.pfl) !== 0n).length; for (const x of T) { const s = W.leave(x.s); if (!s.ok) no("closeSeat", s.code); else hit("seatClosed"); }
const cl = W.get(M) ? W.send(W.closeMarketIx(M, C.publicKey)) : null; if (cl && !cl.ok) no("closeMarket", cl.code);
ev({ k: "end", noPrice, bothRounds, bothParts, path, pushes, pushX, t: now(), cut, vault: W.balance(W.vault), prot: W.balance(pay.protocol), cre: W.balance(pay.creator), wallets: T.map((x) => W.balance(x.s.tok)), stuck, closed: cl?.ok ?? false, lpBlocked, tot, refusals, stakers: stakers.map((y) => ({ who: y.who, put: y.put, done: !!y.done, left: y.done ? 0n : y.x.shares() })) });
console.log(JSON.stringify({ name: process.env.NAME ?? syn, tot, refusals, vaultLeft: W.balance(W.vault).toString(), stuck, closed: cl?.ok, code: cl?.code, open: open_, lpBlocked }));
process.exit(0);
