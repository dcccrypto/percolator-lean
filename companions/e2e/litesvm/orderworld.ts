/** The UserWorld with pools that open only by priced orders, on Pyth feeds and on feeds of our pushers, for orders.ts and orders-fuzz.ts. */
import { Ed25519Program, Keypair, PublicKey, TransactionInstruction } from "@solana/web3.js";
import { UserWorld, type User } from "./userworld.js";
import { GateWorld, MAX, type GPool } from "./gateworld.js";
import { DEX_MODE, packFunding, PORTFOLIO_SIZE, TOKEN, U, type Sent } from "./world.js";
import * as ord from "../../client/orders.js";
import * as rc from "../../client/risk.js";
import * as core from "../../core2/index.js";

export { MAX, type GPool };
export type Seat = { kp: Keypair; key: Keypair; tok: PublicKey; pfl: PublicKey; seat: PublicKey; pool: GPool; /** its first order number */ first: bigint };
export type Ask = { rest?: boolean; trigger?: bigint; above?: boolean; buys: boolean; qty: bigint; worst?: bigint; ro?: boolean; seq?: bigint; made?: bigint; last?: bigint; signer?: Keypair; seat?: PublicKey };
export type Prices = { px: bigint | bigint[]; idx?: number[]; cap?: bigint; seen?: bigint; time?: number; keys?: Keypair[]; set?: PublicKey; root?: PublicKey; relayCfg?: PublicKey; source?: PublicKey };
export const NO_CAP = 100_000_000_000_000n;

/** `fastFill` with prices and keys that the client refuses to put together */
const rawFill = (p: ord.Pool, a: Parameters<typeof ord.fastFill>[1]) => { const ix = ord.fastFill(p, { ...a, quotes: a.quotes.slice(0, 3).map((q, i) => ({ ...q, keyIdx: i })) }); a.quotes.forEach((q, i) => { ix.data[1 + i] = q.keyIdx; }); return ix; };
const rawOrder = (k: Keypair, o: ord.Order) => { const w = (v: bigint) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(v); return b; }; return Ed25519Program.createInstructionWithPrivateKey({ privateKey: k.secretKey, message: Buffer.concat([ord.ORDER_TAG, o.seat.toBuffer(), w(o.seq), w(o.qty), w(o.worst), w((o.buys ? 1n : 0n) | (o.reduceOnly ? 2n : 0n) | (o.resting ? 4n : 0n) | (o.above ? 8n : 0n)), w(o.madeSlot), w(o.lastSlot), w(o.trigger ?? 0n)]) }); };

export class OrderWorld extends UserWorld {
  /** `open`: an open dex, where ordinary wallets are too. A pool of a user's market is refused there, but for one of the older program (`oldPools`). */
  constructor(o: { open?: boolean } = {}) { super((DEX_MODE.closed = !o.open, {})); (this as any).tag = 0x20; this.oldPools = false; }
  /** a pool on a Pyth feed, as GateWorld makes it, with its terms */
  pyth(money = 20_000n * U, terms: any = {}, dials: any = {}, px = 100n * U, old = false): GPool {
    this.oldPools = old; const p: GPool = GateWorld.prototype.pool_.call(this as any, money, terms, { spreadBps: 20n, lLaunch: 300n, lev: [500n, 700n, 1000n], ...dials }, px); this.oldPools = false; return p;
  }
  /** a pool of a user token on a feed of our pushers */
  user(money = 20_000n * U, terms: any = {}, dials: any = {}, px = 100n * U, cap = 1_000_000n * U): GPool {
    // FUND=n: a funding rate of n hundredths of a percent in eight hours at most, for any script (the app's markets have 5; without it none)
    if (process.env.FUND) terms = { fundingCfg: packFunding({ max: BigInt(process.env.FUND), decay: BigInt(process.env.DECAY ?? 0) }), ...terms };
    const f = this.newFeed(cap); this.all(f, px); const u: User = this.userMarket(f, money, terms, { spreadBps: 100n, ...dials }), p: GPool = { ...u, src: this.src(f) }; return p;
  }
  at(p: GPool): ord.Pool { return { program: this.rc, cfg: p.rcfg, percolator: this.core, dex: this.dex, market: p.l.market.publicKey, lpPortfolio: p.lp, rcPda: p.rcPda }; }
  markOf(p: GPool) { return this.of(p.l.market.publicKey, "markPrice"); }
  held(k: PublicKey) { return core.marketsOf(core.parsePortfolio(this.data(k))); }
  size(p: GPool, s: { pfl: PublicKey }) { const l = core.parsePortfolio(this.data(s.pfl)).legs.find((x: any) => x.market.equals(p.l.market.publicKey) && x.side !== 0); return l ? (l.sideName === "long" ? l.rawBasis : -l.rawBasis) : 0n; }
  refreshOf(k: PublicKey) { return core.refreshPortfolio(this.core, { dex: this.dex, portfolio: k, markets: this.held(k).map((m) => m.market) }); }
  fresh_(p: GPool, s: Seat) { return [s.pfl, p.lp].filter((k) => this.held(k).length).map((k) => this.refreshOf(k)); }
  /** settled money of a portfolio */
  money(k: PublicKey) { if (this.held(k).length) this.must(this.refreshOf(k)); const x = core.parsePortfolio(this.data(k)); return x.capital + x.totalLockedMm; }
  settle() { for (let i = 0; i < 3; i++) for (const k of this.portfolios) this.money(k); }
  seatIxs(p: GPool, kp: Keypair, pfl: Keypair, key?: Keypair, keyEnd = MAX) {
    const a = this.at(p); return [...ord.prepareSeatIxs(a, { wallet: kp.publicKey, payer: kp.publicKey, lamports: this.rent(ord.SEAT_SIZE) }),
      core.createProgramAccount({ payer: kp.publicKey, account: pfl.publicKey, programId: this.core, space: PORTFOLIO_SIZE, lamports: this.rent(PORTFOLIO_SIZE) }),
      ord.openSeat(a, { wallet: kp.publicKey, portfolio: pfl.publicKey, key: key?.publicKey, keyEnd: key ? keyEnd : 0n }), ord.seatRecord(a, { payer: kp.publicKey, portfolio: pfl.publicKey })];
  }
  sit(p: GPool, money: bigint, wallet = 0n, kp = Keypair.generate(), keyEnd = MAX): Seat {
    this.lamports(kp.publicKey, 1_000_000_000); const pfl = Keypair.generate(), key = Keypair.generate(), tok = this.token(kp.publicKey, money + wallet);
    this.must(this.seatIxs(p, kp, pfl, key, keyEnd), [kp, pfl]); this.portfolios.push(pfl.publicKey);
    if (money) this.must(this.payIx(6, pfl.publicKey, kp.publicKey, tok, money), [kp]);
    return { kp, key, tok, pfl: pfl.publicKey, seat: ord.deriveSeat(this.rc, p.rcfg, kp.publicKey)[0], pool: p, first: this.data(ord.deriveSeat(this.rc, p.rcfg, kp.publicKey)[0]).readBigUInt64LE(8) };
  }
  /** how many order numbers are used up */ used(s: Seat) { return this.seatOf(s).seq - s.first; }
  seatOf(s: Seat) { return ord.parseSeat(this.at(s.pool), s.kp.publicKey, s.seat, this.get(s.seat)!); }
  order(s: Seat, a: Ask): ord.Order { return { seat: a.seat ?? s.seat, seq: a.seq ?? this.seatOf(s).seq, qty: a.qty, worst: a.worst ?? (a.buys ? 1_000_000_000_000n : 1n), buys: a.buys, reduceOnly: a.ro, madeSlot: a.made ?? this.slot, lastSlot: a.last ?? this.slot + 15n, resting: a.rest, trigger: a.trigger, above: a.above }; }
  /** not `orderMessage`: tests sign what the client refuses, too */ signed(s: Seat, a: Ask) { return rawOrder(a.signer ?? s.key, this.order(s, a)); }
  fillIx(s: Seat, q: Prices) {
    const p = s.pool, idx = q.idx ?? [0, 1], keys = q.keys ?? idx.map((i) => this.pushers[i] ?? this.pushers[0]), px = Array.isArray(q.px) ? q.px : idx.map(() => q.px as bigint);
    return rawFill(this.at(p), { seat: s.seat, portfolio: s.pfl, relayCfg: q.relayCfg ?? p.l.oracleCfg.publicKey, relayRoot: q.root ?? this.root, pusherSet: q.set ?? this.set_, source: q.source ?? p.src.key, quotes: idx.map((k, i) => ({ keyIdx: k, key: keys[i].publicKey, price: px[i] })), capUsd: q.cap ?? NO_CAP, seenSlot: q.seen ?? this.slot, time: q.time ?? Number(this.ts) });
  }
  /** as the price servers send it: the first of them pays */
  by(payer: Keypair, ixs: TransactionInstruction[], signers: Keypair[]): Sent { const was = this.payer; this.payer = payer; try { return this.send(ixs, signers); } finally { this.payer = was; } }
  fast(s: Seat, a: Ask, q: Prices): Sent { const keys = q.keys ?? (q.idx ?? [0, 1]).map((i) => this.pushers[i]); return this.by(keys[0], [this.signed(s, a), ...this.fresh_(s.pool, s), this.fillIx(s, q)], keys); }
  exit(s: Seat, px: bigint | bigint[]): Sent { return this.fast(s, { buys: this.size(s.pool, s) < 0n, qty: MAX, ro: true }, { px }); }
  ask(s: Seat, o: { qty?: bigint; worst?: bigint; signer?: Keypair } = {}): Sent { const k = o.signer ?? s.key; return this.send(ord.askClose(this.at(s.pool), { seat: s.seat, signer: k.publicKey, qty: o.qty ?? MAX, worst: o.worst }), [k]); }
  settleAsk(s: Seat, price = s.pool.src.key): Sent { return this.send([...this.fresh_(s.pool, s), ord.settleClose(this.at(s.pool), { seat: s.seat, portfolio: s.pfl, relayCfg: s.pool.l.oracleCfg.publicKey, price })]); }
  closeWinner(s: Seat): Sent { return this.send([...this.fresh_(s.pool, s), ord.closeWinner(this.at(s.pool), { seat: s.seat, portfolio: s.pfl })]); }
  /** closes those of the seats that are under their margin, without a Refresh */
  under(p: GPool, seats: Seat[], source = p.src.key): Sent { return this.send(ord.closeUnder(this.at(p), { relayCfg: p.l.oracleCfg.publicKey, source, seats: seats.map((s) => ({ seat: s.seat, portfolio: s.pfl })) })); }
  /** closes a long seat against a short one (op 23), without a Refresh */
  two(p: GPool, long: Seat, short: Seat, source = p.src.key): Sent { const k = (s: Seat) => ({ seat: s.seat, portfolio: s.pfl }); return this.send(ord.closeTwo(this.at(p), { relayCfg: p.l.oracleCfg.publicKey, source, long: k(long), short: k(short) })); }
  /** the gains that the market still owes the pool, after a settlement */
  owed(p: GPool): bigint { return core.parsePortfolio(this.data(p.lp)).legs.filter((x: any) => x.market.equals(p.l.market.publicKey) && x.side !== 0).reduce((a: bigint, x: any) => a + x.posPnl, 0n); }
  /** what op 23 may close now, as the client reads it */
  over(p: GPool): bigint { return ord.sideOver(this.data(p.rcfg), { ...core.parseMarket(this.data(p.l.market.publicKey)), equity: this.money(p.lp), owed: this.owed(p), position: this.size(p, { pfl: p.lp }) }); }
  /** the contracts of a position, rounded down, long above 0 */
  has(p: GPool, k = p.lp): bigint { const m = core.parseMarket(this.data(p.l.market.publicKey)), u = this.size(p, { pfl: k }); return u < 0n ? -ord.contractsOf(-u, m.oiShort, m.rawBasisShort) : ord.contractsOf(u, m.oiLong, m.rawBasisLong); }
  /** what the client asks for the pool's loss book */
  bookArgs(p: GPool) { return { maxMoveBps: core.parseMarket(this.data(p.l.market.publicKey)).maxMoveBps, mark: this.markOf(p), slot: this.slot, equity: this.money(p.lp), owed: this.owed(p), position: this.has(p) }; }
  /** the pool's loss book as the client reads it */
  book(p: GPool) { const b = ord.lossBook(this.data(p.rcfg), this.bookArgs(p)); return { ...b, closeWinners: b.closeWinners || this.lent(p) > 0n }; }
  /** EXPERIMENT: what is called back (the word at 432); a keeper that does not look at it leaves the mark waiting */
  lent(p: GPool): bigint { const w = this.data(p.rcfg).readBigUInt64LE(432), seen = 1n << 62n; if (!/^(back|four)$/.test(process.env.FILE ?? "") || w < seen) return 0n; const h = this.has(p), m = w - seen, a = h < 0n ? -h : h; return m < a ? m : a; }
  /** op 21 with the pool's accounts alone */
  look(p: GPool): Sent { return this.send(ord.look(this.at(p))); }
  drop(s: Seat, k = s.key): Sent { return this.send(ord.dropClose(this.at(s.pool), { seat: s.seat, signer: k.publicKey }), [k]); }
  /** op 18, which this program does not have any more: a seat takes over the position of `loser` */
  op18(s: Seat, loser: PublicKey, qty: bigint): Sent { const p = s.pool, d = Buffer.alloc(16), rec = (x: PublicKey) => rc.deriveTakerRec(this.rc, p.rcfg, x)[0], k = (pubkey: PublicKey, isWritable = true, isSigner = false) => ({ pubkey, isWritable, isSigner }); d[0] = 18; d.writeBigUInt64LE(qty, 8);
    return this.send([...[loser, s.pfl].filter((x) => this.held(x).length).map((x) => this.refreshOf(x)), new TransactionInstruction({ programId: this.rc, data: d, keys: [k(p.rcfg), k(this.core, false), k(this.dex, false), k(p.l.market.publicKey), k(loser), k(rec(loser)), k(s.pfl), k(s.seat), k(rec(s.pfl)), k(s.kp.publicKey, false, true)] })], [s.kp]); }
  /** Core Op 15: an ordinary wallet takes over the position of a seat */
  coreTake(p: GPool, loser: PublicKey, taker: { kp: Keypair; pfl: PublicKey }, qty: bigint): Sent { const m = p.l.market.publicKey; return this.send([...[loser, taker.pfl].filter((x) => this.held(x).length).map((x) => this.refreshOf(x)), core.takeover(this.core, { dex: this.dex, loserPortfolio: loser, takerPortfolio: taker.pfl, taker: taker.kp.publicKey, markets: [m], market: m, contracts: qty })], [taker.kp]); }
  leave(s: Seat, k = s.kp): Sent { return this.send(ord.closeSeat(this.at(s.pool), { wallet: s.kp.publicKey, portfolio: s.pfl }), [k]); }
  /** writes a record by hand, and the sum of all records with it */
  setRec(p: GPool, pfl: PublicKey, mag: bigint) { const k = rc.deriveTakerRec(this.rc, p.rcfg, pfl)[0], b = this.data(k), at = b[5] === 1 ? 440 : 448, was = b.readBigUInt64LE(8); this.patch(k, (x) => x.writeBigUInt64LE(mag, 8)); this.patch(p.rcfg, (x) => x.writeBigUInt64LE(x.readBigUInt64LE(at) - was + mag, at)); }
  recOf(p: GPool, pfl: PublicKey) { const b = this.data(rc.deriveTakerRec(this.rc, p.rcfg, pfl)[0]); return (b[5] === 1 ? 1n : -1n) * b.readBigUInt64LE(8); }
  cancel(s: Seat, which: "all" | bigint[], k = s.key): Sent { return this.send(ord.cancelResting(this.at(s.pool), { seat: s.seat, signer: k.publicKey, restBase: this.seatOf(s).restBase, which }), [k]); }
  takeOut(s: Seat, amount: bigint, by = s.kp): Sent {
    const ixs = ord.seatWithdraw(this.at(s.pool), { wallet: s.kp.publicKey, portfolio: s.pfl, holds: this.held(s.pfl).length > 0, dest: s.tok, mint: this.mint, vault: this.vault, tokenProgram: TOKEN, amount }), ix = ixs[ixs.length - 1]; if (!by.publicKey.equals(s.kp.publicKey)) ix.keys[2] = { ...ix.keys[2], pubkey: by.publicKey };
    return this.send(ixs, [by]);
  }
  /** a Pyth price account of the right feed that is not the push account, with chosen times */
  pythAt(p: GPool, price: bigint, ts: bigint, prev = ts - 1n, conf = 0n): PublicKey {
    const k = Keypair.generate().publicKey; this.set(k, this.data(p.src.key), this.pythOwner); this.patch(k, (b) => { b.writeBigInt64LE(price, 73); b.writeBigUInt64LE(conf, 81); b.writeBigInt64LE(ts, 93); b.writeBigInt64LE(prev, 101); b.writeBigUInt64LE(this.slot, 125); }); return k;
  }
  step(p: GPool, px: bigint, slots = 2): Sent { this.wait(slots); if (p.src.feedId.equals(this.set_.toBuffer())) this.all(p.src.key, px); else this.post(p.src, px); return this.send(this.priceIxs(p.l)); }
}
