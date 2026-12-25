/** When the servers stop openings (orders-server/loss.ts), no chain and no network. Random life against a second way to work it out: exact money, one party after the other. */
import { Keypair, PublicKey } from "@solana/web3.js";
import { ed25519 } from "@noble/curves/ed25519";
import { goOnText, hearGoOn, Loss, RULE, SAY_SLOTS, type GoOn, type Look } from "../orders-server/loss.js";

let good = 0, bad = 0; const ok = (n: string, x: boolean, why = "") => { x ? good++ : (bad++, console.log(`FAIL ${n} ${why}`)); };
const U = 1_000_000n, H = 3_600_000, near = (a: number, b: number, e = 1e-5) => Math.abs(a - b) <= e;
/** a pool in whole dollars and contracts, as Core keeps it: money without the open position, contracts, the price at which they were last settled */
class Pool {
  cash: bigint; raw = 0n; entry = 0n; px = U; others = 0n; slot = 1000n; at = 0; constructor(usd: number) { this.cash = BigInt(Math.round(usd * 1e6)); }
  k(long: boolean) { return long ? this.px * 10_000n : (1n << 40n) - this.px * 10_000n; }
  get worth() { const a = this.raw < 0n ? -this.raw : this.raw; return this.cash + (this.raw === 0n ? 0n : (a * (this.k(this.raw > 0n) - this.entry)) / 10_000_000_000n); }
  look(): Look { return { money: this.worth, raw: this.raw, entry: this.entry, kLong: this.k(true), kShort: this.k(false), mark: this.px, open: (this.raw < 0n ? -this.raw : this.raw) * 2n + this.others * 2n, slot: this.slot, at: this.at }; }
  wait(ms: number) { this.at += ms; this.slot += BigInt(Math.round(ms / 400)); return this; }
  /** somebody trades `qty` with the pool (they buy: qty > 0) and pays `bps` */
  fill(qty: number, bps = 0) { const q = BigInt(Math.round(qty * 1e6)), n = q < 0n ? -q : q; this.cash = this.worth + (n * this.px * BigInt(bps)) / 10_000n / U; this.raw -= q; this.entry = this.raw === 0n ? 0n : this.k(this.raw > 0n); return this; }
  pay(usd: number) { this.cash += BigInt(Math.round(usd * 1e6)); return this; }
  to(px: number) { this.px = BigInt(Math.round(px * 1e6)); return this; }
}
const start = (usd = 1000, rule = RULE) => { const p = new Pool(usd), l = new Loss(rule), s = () => { l.see(p.look()); return l; }; s(); return { p, l, s }; };

// a push: long 200, +60 %, out. It costs the pool 12 %: stopped, and it stays stopped
{ const { p, l, s } = start(); p.fill(200, 100); s(); ok("a-fill-pays", near(l.down, 0) && l.room! > 200n * U); for (const x of [1.2, 1.4]) { p.wait(4000).to(x); s(); } ok("not-yet", !l.stopped && near(l.down, 80 / 1002), `${l.down}`); p.wait(4000).to(1.6); s(); ok("stopped-at-the-mark", !!l.stopped && l.room === 0n);
  p.wait(4000).fill(-200); s(); p.wait(4000).to(1); s(); ok("it-stays", !!l.stopped && near(l.down, 0.12, 2e-3), `${l.down}`); p.wait(9 * 24 * H); s(); ok("no-best-gets-old-while-it-is-stopped", !!l.stopped && near(l.down, 0.12, 2e-3)); }
// the price only came and went: open again by itself, nobody has to say anything. Not before 8 %
{ const { p, l, s } = start(); p.fill(200); s(); p.wait(4000).to(1.55); s(); ok("a-high-price-stops", !!l.stopped); p.wait(4000).to(1.45); s(); ok("not-at-the-line", !!l.stopped, `${l.down}`); p.wait(4000).to(1.3); s(); ok("back-by-itself", !l.stopped); }
// a push and back while others hold leaves no high: the same market would stop for nothing
{ const { p, l, s } = start(); p.fill(-200); s(); p.wait(4000).to(1.9); s(); ok("a-gain-on-paper-is-no-best", near(l.best, 1), `${l.best}`); p.wait(4000).to(1); s(); ok("so-the-way-back-is-no-loss", !l.stopped && near(l.down, 0)); p.to(1.9); s(); p.fill(200); s(); ok("a-gain-in-the-hand-is", near(l.best, 1.18, 1e-4), `${l.best}`); }
{ const { p, l, s } = start(); p.fill(-200); s(); p.wait(4000).to(1.5); s(); p.fill(100); s(); ok("half-closed-half-counts", near(l.best, 1.05, 1e-4), `${l.best}`); }
// money that is paid in or out is neither gain nor loss
{ const { p, l, s } = start(); p.fill(200); s(); p.wait(4000).to(1.4); s(); const d = l.down; p.pay(3000); s(); ok("a-gift-hides-nothing", near(l.down, d) && near(d, 0.08)); p.wait(4000).to(1.41); s(); ok("and-the-next-loss-counts-against-more", near(l.down, 1 - 0.92 * (1 - 2 / 3918), 1e-4), `${l.down}`); }
{ const { p, l, s } = start(); p.wait(4000).pay(-900); s(); ok("the-owner-takes-money-out", near(l.down, 0) && !l.stopped); p.fill(20); s(); p.wait(4000).to(1.6); s(); ok("then-a-loss-is-a-share-of-the-rest", near(l.down, 0.12, 1e-4) && !!l.stopped, `${l.down}`); }
{ const { p, l, s } = start(); p.fill(50); s(); p.wait(4000).pay(-150); s(); ok("less-money-while-somebody-holds-is-a-loss", !!l.stopped && near(l.down, 0.15)); }
{ const { p, l, s } = start(); p.wait(200_000).pay(-150); s(); ok("and-after-we-heard-nothing-for-minutes", !!l.stopped); }
{ const { p, l, s } = start(); p.others = 5n * U; s(); p.wait(4000).pay(-150); s(); ok("also-when-only-others-hold", !!l.stopped); }
{ const { p, l, s } = start(); p.wait(4000).fill(100, 300).pay(500); s(); ok("a-deposit-with-a-fill-counts-as-its-fee-at-most", l.best < 1.0101 / 1 && l.best > 1.002, `${l.best}`); }
// room: what is left to the line, twice
{ const { p, l, s } = start(); ok("room-at-first", near(Number(l.room) / 1e6, 200, 1e-3)); p.fill(200); s(); p.wait(4000).to(1.25); s(); ok("room-half", near(Number(l.room) / 1e6, 100, 1e-3), `${l.room}`); const m = new Loss({ ...RULE, room: 0 }); m.see(p.look()); ok("no-room-rule", m.room === undefined && new Loss().room === undefined); }
// seven days: a loss from before does not count for ever, one of nine percent does not stop
{ const { p, l, s } = start(); p.fill(200); s(); p.wait(4000).to(1.45); s(); p.fill(-200); s(); ok("nine-percent", !l.stopped && near(l.down, 0.09)); for (let i = 0; i < 166; i++) { p.wait(H); s(); } ok("still-remembered", near(l.down, 0.09)); for (let i = 0; i < 3; i++) { p.wait(H); s(); } ok("forgotten-after-seven-days", near(l.down, 0), `${l.down}`); }
// a new server knows what the program's book still knows
{ const p = new Pool(900), l = new Loss(); l.begin(p.look(), 100n * U); ok("the-book-is-the-last-memory", !!l.stopped || near(l.down, 0.1)); const m = new Loss(); m.begin(new Pool(900).look(), 120n * U); ok("and-it-stops", !!m.stopped); }
// over a restart
{ const { p, l, s } = start(); p.fill(200, 100); s(); p.wait(4000).to(1.6); s(); const m = new Loss(); ok("loads", m.load(l.save()) && m.save() === l.save() && !!m.stopped); p.wait(60_000).to(1.7); l.see(p.look()); m.see(p.look()); ok("and-goes-on-alike", m.save() === l.save());
  const e = new Loss(), was = e.save(); ok("refuses-what-is-not-ours", ![ "", "{}", "null", l.save().replace('"v":1', '"v":2'), l.save().replace(/"idx":[^,]+/, '"idx":null'), l.save().replace(/"idx":[^,]+/, '"idx":-1'), l.save().replace(/"tops":\[\[.*?\]\]/, '"tops":[]'), l.save().slice(0, -9)].some((t) => e.load(t)) && e.save() === was); }
{ const { p, l, s } = start(); p.at = 9e12; s(); p.at = 1000; p.fill(200); s(); p.to(1.8); s(); ok("a-clock-set-back-does-not-blind-it", !!l.stopped); }
// a block that the cluster drops: the state goes back to an older one and forward again
{ const { p, l, s } = start(); p.fill(200); s(); p.wait(4000).to(1.3); s(); const o = p.look(), cash = p.cash, entry = p.entry, raw = p.raw, d = l.down; p.fill(-100); s(); p.cash = cash; p.entry = entry; p.raw = raw; s(); ok("a-dropped-block-is-no-loss", near(l.down, d, 1e-4), `${l.down} ${d}`); void o; }

// the owner's word
{ const own = Keypair.generate(), pool = Keypair.generate().publicKey, say = (g: Partial<GoOn>, k = own) => { const x = { pool, shown: 120, slot: 0n, ...g }; return { x, sig: ed25519.sign(goOnText(x), k.secretKey.subarray(0, 32)) }; };
  const down = () => { const z = start(); z.p.fill(200); z.s(); z.p.wait(4000).to(1.6); z.s(); return z; }, { p, l, s } = down(), at = () => p.at, hear = (o: ReturnType<typeof say>, slot = p.slot) => hearGoOn(l, o.x, o.sig, own.publicKey, slot, at());
  const g = say({ slot: p.slot }); ok("a-stranger", !!hear(say({ slot: p.slot }, Keypair.generate())) && !!l.stopped); ok("another-pool", !!hearGoOn(l, { ...g.x, pool: own.publicKey }, g.sig, own.publicKey, p.slot, at())); ok("another-loss", !!hearGoOn(l, { ...g.x, shown: 121 }, g.sig, own.publicKey, p.slot, at()));
  ok("a-smaller-loss-shown", !!hear(say({ slot: p.slot, shown: 100 })) && !!l.stopped); ok("from-before-the-stop", !!hear(say({ slot: p.slot - 1n })) && !!l.stopped); ok("from-the-future", !!hear(say({ slot: p.slot + 51n }))); ok("not-a-number", [-1, 1.5, NaN, 1001].every((v) => !!hearGoOn(l, { pool, shown: v, slot: p.slot }, g.sig, own.publicKey, p.slot, at())));
  ok("the-owner", hear(g) === undefined && !l.stopped && near(l.down, 0) && l.room! > 0n); ok("said-twice-is-once", hear(g) === undefined); p.wait(4000).to(2.2); s(); ok("it-stops-again", !!l.stopped, `${l.down}`); ok("an-old-word-opens-nothing", !!hear(g) && !!l.stopped);
  // the word was signed a little ahead of the slot, and the pool stops again before that slot has come: the word is used up, also for a server that started again in between
  { const { p, l, s } = down(), w = say({ slot: p.slot + 40n }), take = (x: Loss) => hearGoOn(x, w.x, w.sig, own.publicKey, p.slot, p.at); ok("ahead-of-the-slot", take(l) === undefined && !l.stopped); p.wait(400).to(2.1); s(); const m = new Loss(); ok("a-word-counts-once", !!l.stopped && l.stopped.slot < Number(w.x.slot) && !!take(l) && !!l.stopped); ok("also-after-a-restart", m.load(l.save()) && m.lastSaid === w.x.slot && !!take(m) && !!m.stopped); }
  const z = start(), w = say({ slot: 1000n, shown: 0 }); ok("open-and-fresh", hearGoOn(z.l, w.x, w.sig, own.publicKey, 1000n + SAY_SLOTS, 1) === undefined); const y = start(); ok("open-and-old", !!hearGoOn(y.l, w.x, w.sig, own.publicKey, 1001n + SAY_SLOTS, 1));
  ok("text", goOnText(g.x).toString().includes("12.0 %") && goOnText(g.x).toString().includes(pool.toBase58())); }

// random life: fills, prices, money in and out. The second way: the same dollar in a fund, its shares priced before each payment
let S = 7n; const rnd = () => { S = (S * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n); return Number(S >> 11n) / 2 ** 53; };
for (let life = 0; life < 300; life++) {
  const { p, l, s } = start(1000, { ...RULE, line: 0.99 }); let shares = 1000, price = 1; const value = () => Number(p.worth) / 1e6;
  for (let i = 0; i < 200; i++) { p.wait(Math.floor(rnd() * 60_000)); const z = rnd(), v = value();
    if (z < 0.45) { p.to(Math.max(0.05, (Number(p.px) / 1e6) * (1 + (rnd() - 0.5) * 0.05))); } else if (z < 0.85) p.fill((rnd() - 0.5) * 0.1 * v, Math.floor(rnd() * 300)); else if (z < 0.92) { p.fill(Number(p.raw) / 1e6, 0); }
    else { const f = p.raw === 0n ? (rnd() - 0.4) * 0.3 * v : rnd() * 0.3 * v; price = value() / shares; p.pay(f); shares += f / price; }
    s(); if (p.worth < 50n * U) break; }
  price = value() / shares; const idx = JSON.parse(l.save()).idx; ok(`life-${life}`, Math.abs(idx / price - 1) < 1e-4, `${idx} ${price}`);
}
void PublicKey; console.log(`orders-loss-unit: ${good} ok / ${bad} bad`); process.exit(bad ? 1 : 0);
