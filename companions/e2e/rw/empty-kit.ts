/** One market of a user's token with money in every place that can hold some, for the creator-lock suites (creator-lock*.ts): how it is filled, how it ends, and how everybody takes their money out, in any order. */
import { Keypair, PublicKey } from "@solana/web3.js";
// @ts-ignore a directory chosen by run.sh
import { OrderWorld, MAX, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { TOKEN, U, type Sent } from "@litesvm/world.js";
import * as rc from "../../client/risk.js";
import * as core from "../../core2/index.js";

export { MAX, TOKEN, U, core, rc, type GPool, type Seat };
export const usd = (x: bigint) => `$${(Number(x) / 1e6).toFixed(6)}`;
export const rng = (s: number) => () => { s = (s + 0x6d2b79f5) | 0; let t = Math.imul(s ^ (s >>> 15), 1 | s); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
export type Staker = ReturnType<OrderWorld["stake"]> & { put_: bigint; asked: boolean };
export type Opt = { pool?: bigint; stakes?: bigint[]; giftIns?: bigint; giftBuf?: bigint; three?: boolean; dials?: any; terms?: any };
const P0 = 100n * U;

export class Case {
  /** stakers ask only when the market is resolved: then the limit of a request no longer counts */ lateStakes = false; /** how many had asked when the market ended */ early = 0; /** money that went into or out of the buffer after the end, while a position was still open: a debt that is closed later finds that much more or less */ bufferMoved = 0n;
  W: any; p: GPool; m: PublicKey; C: Keypair; seats = new Map<string, Seat>(); stakers: Staker[] = []; paid = new Map<string, bigint>(); put = new Map<string, bigint>(); gone = new Set<string>(); refusals = new Map<string, number>(); lpTok: PublicKey; tokens: { who: string; tok: PublicKey }[] = [];
  constructor(public o: Opt = {}) {
    const W: any = (this.W = new OrderWorld()); if (!o.three) W.fourParts(W.rc);
    this.p = W.user(o.pool ?? 20_000n * U, o.terms ?? {}, o.dials ?? { lLaunch: 400n, lev: [400n, 400n, 400n] }, P0); this.m = this.p.l.market.publicKey; this.C = this.p.l.creator; this.lpTok = W.token(this.C.publicKey, 0n); this.put.set("pool", o.pool ?? 20_000n * U);
    (o.stakes ?? [U, 300n * U, 200n * U]).forEach((a) => this.stake(a));
    if (o.giftIns) { W.donate(8, this.m, o.giftIns); this.put.set("gift to the insurance", o.giftIns); } if (o.giftBuf) { W.donate(24, this.m, o.giftBuf); this.put.set("gift to the buffer", o.giftBuf); }
  }
  stake(a: bigint) { const s = Object.assign(this.W.stake(this.p.l, a), { put_: a, asked: false }) as Staker; this.stakers.push(s); this.put.set(`stake ${this.stakers.length - 1}`, a); return s; }
  M() { return core.parseMarket(this.W.data(this.m)); }
  alive() { const a = this.W.get(this.m); return !!a && a.data.length > 0; }
  F(k: PublicKey) { const a = this.W.get(k); return a && a.data.length ? core.parsePortfolio(a.data) : null; }
  sit(name: string, money: bigint, qty = 0n) { const s: Seat = this.W.sit(this.p, money); this.seats.set(name, s); this.put.set(name, money); if (qty) this.trade(name, qty); return s; }
  /** qty above 0 buys */
  trade(name: string, qty: bigint, ro = false) { const r = this.W.fast(this.seats.get(name)!, { buys: qty > 0n, qty: qty > 0n ? qty : -qty, ro }, { px: this.W.markOf(this.p) }); if (!r.ok) throw new Error(`${name} trades ${qty}: ${r.code}\n${r.logs.slice(-6).join("\n")}`); return r; }
  /** the price servers post `px` until the mark is there (or n looks are over) */
  walk(px: bigint, n = 200, look = false) { for (let i = 0; i < n && this.W.markOf(this.p) !== px && this.M().status === 0; i++) { this.W.step(this.p, px, 12); if (look) this.W.look(this.p); } return this.W.markOf(this.p) as bigint; }
  /** nobody posts any more; somebody starts the wind-down */
  dead(): Sent { this.W.wait(this.M().maxStaleness + 1n); return this.W.send(core.startWindDown(this.W.core, { market: this.m })); }

  // ---- what anybody can send, and what only the owner can ----
  portfolios(): [string, PublicKey][] { return [["pool", this.p.lp], ...[...this.seats].map(([n, s]) => [n, s.pfl] as [string, PublicKey])]; }
  note(what: string, r: Sent) { if (!r.ok) { const k = `${what}: ${r.code}`; this.refusals.set(k, (this.refusals.get(k) ?? 0) + 1); } return r.ok; }
  leg(k: PublicKey) { return this.F(k)?.legs.find((l) => l.market.equals(this.m)); }
  anybody(): [string, () => boolean][] {
    const W = this.W, out: [string, () => boolean][] = [];
    for (const [n, k] of this.portfolios()) {
      out.push([`flatten ${n}`, () => { const l = this.leg(k); if (!l || l.side === 0 || !this.alive() || this.M().status !== 1) return false;
        W.send(core.liquidatePortfolio(W.core, { dex: W.dex, portfolio: k, markets: [this.m] })); W.send(W.refreshOf(k)); const g = this.leg(k); if (!g || g.side === 0) return true; return this.note(`op 13 ${n}`, W.send([W.refreshOf(k), core.clearDeadLeg(W.core, { market: this.m, portfolio: k })])); }]);
      out.push([`claim ${n}`, () => { if (!this.alive() || this.M().status !== 2) return false; const f = this.F(k); if (!f) return false; const at = f.legs.find((l) => l.market.equals(this.m)); return at ? this.note(`op 17 ${n}`, W.send(core.claimResolved(W.core, { market: this.m, portfolio: k, place: at.index }))) : false; }]);
    }
    for (const [n, s] of this.seats) out.push([`record ${n}`, () => { const r = rc.deriveTakerRec(W.rc, this.p.rcfg, s.pfl)[0], b = W.data(r).readBigUInt64LE(8); if (b === 0n || !this.alive()) return false; W.send(rc.syncRec(W.rc, { cfg: this.p.rcfg, takerPortfolio: s.pfl, market: this.m })); return W.data(r).readBigUInt64LE(8) !== b; }]);
    out.push(["resolve", () => this.alive() && this.M().status === 1 && this.M().activeLegs === 0n && this.note("op 16", W.send(core.resolveMarket(W.core, { market: this.m })))]);
    out.push(["distribute", () => this.distribute()]);
    out.push(["delete", () => this.alive() && this.M().status === 2 && this.note("op 26", W.send(core.closeMarket(W.core, { market: this.m, rentTo: this.M().rentTo })))]);
    return out;
  }
  private open(): bigint | null { if (!this.alive()) return null; const m = this.M(); return m.status === 1 && m.activeLegs > 0n ? m.buffer : null; }
  distribute() { const was = this.open(), r = this.payFees(); if (r && was !== null) this.bufferMoved += this.M().buffer - was; return r; }
  private payFees() {
    if (!this.alive() || (this.M().rewardAccrued ?? 0n) === 0n) return false; const W = this.W, t = W.payees(this.p.l), r = W.send(W.distributeIx(this.p.l, t)); if (!this.note("Distribute", r)) return false;
    this.add("creator's fees", W.balance(t.creator)); this.add("protocol's fees", W.balance(t.protocol)); this.add("left in the transit account", W.balance(t.transit)); return true;
  }
  add(who: string, x: bigint) { if (x) this.paid.set(who, (this.paid.get(who) ?? 0n) + x); return x > 0n; }
  lpOut(amount?: bigint): Sent | null { const W = this.W, f = this.F(this.p.lp)!, a = amount ?? f.capital; if (a === 0n) return null;
    return W.send([...(W.held(this.p.lp).length ? [W.refreshOf(this.p.lp)] : []), rc.lpWithdraw(W.rc, { cfg: this.p.rcfg, percolator: W.core, dex: W.dex, lpPortfolio: this.p.lp, rcPda: this.p.rcPda, lpAuth: this.C.publicKey, destTok: this.lpTok, mint: W.mint, vault: W.vault, tokenProgram: TOKEN, market: this.m, amount: a })], [this.C]); }
  seatOut(n: string): boolean { const W = this.W, s = this.seats.get(n)!, f = this.F(s.pfl); if (!f || f.capital === 0n) return false; const b = W.balance(s.tok); if (!this.note(`op 13 out ${n}`, W.takeOut(s, f.capital))) return false; return this.add(n, BigInt(W.balance(s.tok)) - b); }
  staker(i: number): boolean { const was = this.open(), r = this.stakerActs(i); if (r && was !== null) this.bufferMoved += was - this.M().buffer; return r; }
  private stakerActs(i: number): boolean {
    const W = this.W, s = this.stakers[i]; if (!W.get(s.receipt.publicKey)) return false; const n = s.shares() as bigint;
    if (n === 0n) return this.note(`receipt ${i}`, W.send(core.insCloseReceipt(W.insurance, { receipt: s.receipt.publicKey, owner: s.k.publicKey }), [s.k]));
    if (!this.alive()) return this.note(`stake ${i} gives up`, W.send(core.insForfeit(W.insurance, { pool: this.p.l.pool, receipt: s.receipt.publicKey, owner: s.k.publicKey, market: this.m }), [s.k]));
    if (this.lateStakes && this.M().status !== 2) return false;
    if (!s.asked) { if (!this.note(`stake ${i} asks`, W.send(s.ask(n), [s.k]))) return false; s.asked = true; return true; }
    const b = W.balance(s.tok); if (!this.note(`stake ${i} leaves`, W.send(s.take(n), [s.k]))) return false; return this.add(`stake ${i}`, W.balance(s.tok) - b);
  }
  /** takes the request back, to ask again at what the shares are worth now */
  askAgain(i: number) { const W = this.W, s = this.stakers[i]; if (!this.note(`stake ${i} cancels`, W.send(core.insCancelWithdraw(W.insurance, { receipt: s.receipt.publicKey, owner: s.k.publicKey }), [s.k]))) return false; s.asked = false; return true; }
  owners(): [string, () => boolean][] {
    const out: [string, () => boolean][] = [["pool", () => { const b = this.W.balance(this.lpTok), r = this.lpOut(); if (!r || !this.note("op 5", r)) return false; return this.add("pool", this.W.balance(this.lpTok) - b); }]];
    for (const [n, s] of this.seats) { out.push([n, () => this.seatOut(n)]);
      out.push([n, () => { if (!this.W.get(s.seat) || !this.W.seatOf(s).asked) return false; return this.note(`op 17 drop ${n}`, this.W.drop(s, s.kp)); }]);
      out.push([n, () => { const f = this.F(s.pfl); if (!f || f.capital !== 0n || f.legs.length || !this.W.get(s.seat)) return false; return this.note(`op 19 ${n}`, this.W.leave(s)); }]); }
    this.stakers.forEach((_, i) => out.push([`stake ${i}`, () => this.staker(i)])); return out;
  }
  /** everybody (but `away`) does what they can, in a random order, until nothing moves for a long time; `noDelete`: nobody sends op 26 */
  drain(rand: () => number, away: string[] = [], o: { skip?: number; noDelete?: boolean } = {}) {
    let quiet = 0, rounds = 0; while (quiet < 14 && rounds < 300) { rounds++;
      const acts = [...this.anybody().filter(([n]) => !(o.noDelete && n === "delete") && !(process.env.BREAK && n.startsWith(process.env.BREAK))), ...this.owners().filter(([n]) => !away.includes(n))]; for (let i = acts.length - 1; i > 0; i--) { const j = Math.floor(rand() * (i + 1)); [acts[i], acts[j]] = [acts[j], acts[i]]; }
      let moved = false; for (const [n, f] of acts) if (rand() >= (o.skip ?? 0)) { const r = f(); moved = r || moved; if (r && process.env.TRACE) this.show(n); } if (moved) quiet = 0; else quiet++; this.W.wait(1 + Math.floor(rand() * 700)); }
    return rounds;
  }
  /** TRACE=1: every step that changed something, with the market and the accounts after it */
  show(what: string) {
    const m: any = this.alive() ? this.M() : null, x = (v: any) => (typeof v === "bigint" ? String(v) : v);
    console.log(`TRACE ${what} | ${m ? ["status", "markPrice", "oiLong", "oiShort", "rawBasisLong", "rawBasisShort", "activeLegs", "realizedPool", "totalPosPnl", "insurance", "buffer", "rewardAccrued", "resolvedNum", "resolvedDen"].map((k) => `${k} ${x(m[k])}`).join(" ") : "deleted"} | ${this.portfolios().map(([n, k]) => { const f = this.F(k), l: any = f?.legs.find((y) => y.market.equals(this.m)); return f ? `${n} cap ${f.capital}${l ? ` side ${l.side} basis ${l.rawBasis} pnl ${l.posPnl}` : ""}` : `${n} -`; }).join("; ")}`);
  }
  /** what is still in the vault, by place */
  left(): Map<string, bigint> {
    const out = new Map<string, bigint>(), add = (k: string, x: bigint) => { if (x) out.set(k, x); }; for (const [n, k] of this.portfolios()) { const f = this.F(k); if (f) add(n, f.capital + f.totalLockedMm); }
    if (this.alive()) { const m = this.M(); add("market: pool of gains", m.realizedPool); add("market: insurance", m.insurance); add("market: buffer", m.buffer); add("market: fees", m.rewardAccrued ?? 0n); } return out;
  }
  sum(x: Map<string, bigint>) { return [...x.values()].reduce((a, b) => a + b, 0n); }
  say(x: Map<string, bigint>) { return [...x].map(([k, v]) => `${k} ${usd(v)}`).join(", ") || "nothing"; }
  vault() { return this.W.balance(this.W.vault) as bigint; }
}
/** the standard crowd: long 28, short 24; a winner, a loser, one that goes broke, one that never comes back, one that never traded, one without money, one that has closed */
export function crowd(c: Case) {
  c.sit("done", 500n * U, 5n * U); c.trade("done", -5n * U, true); c.distribute();
  c.sit("winner", 900n * U, -20n * U); c.sit("loser", 900n * U, 10n * U); c.sit("broke", 430n * U, 15n * U); c.sit("ghost", 200n * U, 3n * U); c.sit("asker", 250n * U, -4n * U); c.sit("idle", 200n * U); c.sit("empty", 0n);
  return c;
}
