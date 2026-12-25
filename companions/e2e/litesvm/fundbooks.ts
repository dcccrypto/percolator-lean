/**
 * The books of the relay's funding, crank by crank: what was due plus the carry before = what Core took from the payers plus the carry after. Also on sides that a
 * bankruptcy cut (more raw units than open contracts), also when the price moves in the same crank, where Core rounds price move and funding once, together.
 * PRICES (micro dollars, comma separated) replaces the default prices. `LOSS=1` also prints what the payers pay of what is due (docs/funding-known-limits.md, 9); SLOTS, STALE, MOVE (a tenth of a basis point).
 * From fix406-1223 (percolator-lean#66, #83).
 */
import { Relay, RelayWorld, Source } from "./relayworld.js";
import { check, finish, le, Owner, PREM_ZERO, U } from "./world.js";
import { FUND_DEN as DEN } from "../feedrelay-crankmath-mirror.js";

const K = 10_000n, abs = (x: bigint) => (x < 0n ? -x : x), s64 = (x: bigint) => BigInt.asIntN(64, x);
const packed = (base: bigint, capBps = 5n) => base | (capBps << 32n);

class Bench extends RelayWorld {
  src: Source = this.source(0xb7);
  /** a crank that is built and signed once: thousands of slots */
  private built = new Map<string, any>();
  constructor() { super(); this.svm.withSigverify(false).withBlockhashCheck(false).withTransactionHistory(0n); }
  tick(x: Relay, price: bigint, conf = 0n) {
    this.post(x.src, price, { conf }); const k = x.cfg.toBase58();
    if (!this.built.has(k)) this.built.set(k, this.tx([this.crankIx(x)]).tx);
    const res: any = this.svm.sendTransaction(this.built.get(k)); if (typeof res.meta === "function") throw new Error(`crank refused: ${res.toString()}\n${res.meta().logs().join("\n")}`);
  }
  /** a market at `price` with $1,000 on each side */
  relayAt(price: bigint, maxMove = 100n, stale = 1_500n, terms: any = {}, mult = 0n, size?: bigint): { x: Relay; a: Owner; b: Owner } {
    const x = this.relayMarket(this.src, { fundingCfg: packed(500n), maxOi: 10_000_000n * U, im: 1_000n, mm: 600n, maxMove, maxStaleness: stale, minMm: 1n, ...terms }, { multBps: mult, minFundDt: 10n });
    this.wait(1); this.tick(x, price < 10_000n ? 10_000n : price); if (price < 10_000n) this.setMarket(x.market, { markPrice: price });
    const a = this.owner(5_000n * U), b = this.owner(5_000n * U); if (size !== 0n) this.trade(x.market, a, b, size ?? (1_000n * U * U) / price); return { x, a, b };
  }
  k(x: Relay): [bigint, bigint] { return [s64(this.of(x.market, "kLong")), s64(this.of(x.market, "kShort"))]; }
  mark(x: Relay) { return this.of(x.market, "markPrice"); }
  carry(x: Relay, v: bigint) { this.patch(x.cfg, (b) => le(v).copy(b, 336)); }
  /** open contracts and raw units of both sides, as a bankruptcy leaves them, per 10 contracts */
  reduce(x: Relay, rl: bigint, rs: bigint) { this.setMarket(x.market, { oiLong: 10n * U, oiShort: 10n * U, rawBasisLong: rl * U, rawBasisShort: rs * U }); }
  /** above 0 the longs pay (base rate), below 0 the shorts (stored premium) */
  rate(x: Relay, rate: bigint) { this.setMarket(x.market, { fundingCfg: packed(rate > 0n ? rate : 0n), premiumEwma: PREM_ZERO + (rate < 0n ? rate : 0n) }); this.patch(x.cfg, (b) => le(10_000n).copy(b, 304)); }
}

const usd = (p: bigint) => `$${Number(p) / 1e6}`;
/** Core's move of one side for an exact move v: a win rounded down, a loss rounded up, per raw unit */
function side(v: bigint, oi: bigint, raw: bigint) { return raw <= oi ? v : v >= 0n ? (v * oi) / raw : -((-v * oi + raw - 1n) / raw); }
/** One crank. fee: what the payer paid beyond the price move, over its whole side, for 1000 contracts; owed: what is due for the slots; d: change of the carry. */
function step(W: Bench, x: Relay, sg: bigint, raw: bigint, r: bigint, every: bigint, p: bigint) {
  const lk = sg > 0n ? 0 : 1, p0 = W.mark(x), k0 = W.k(x)[lk], l0 = W.of(x.market, "lastOracleSlot"), c0 = W.cfg(x);
  W.wait(every); W.tick(x, p);
  const c1 = W.cfg(x);
  if (c1.crankCount === c0.crankCount) return null;
  const mv = sg * (W.mark(x) - p0) * K, paper = raw < 1000n ? 1000n : raw;
  return { mv, fee: (side(mv, 1000n, raw) - (W.k(x)[lk] - k0)) * paper, owed: p0 * abs(r) * (W.of(x.market, "lastOracleSlot") - l0),
    d: BigInt(c1.fundCarry) - BigInt(c0.fundCarry), full: BigInt(c1.fundCarry) / DEN >= (p0 * 75_000n) / DEN };
}
const put = (W: Bench, x: Relay, l: bigint, s: bigint) => W.setMarket(x.market, { oiLong: U, oiShort: U, rawBasisLong: (l * U) / 1000n, rawBasisShort: (s * U) / 1000n });
const maxOi = (p: bigint) => { const a = 10_000_000n * U, b = 1_000_000_000_000_000_000n / p; return a < b ? a : b; };
const PRICES = (process.env.PRICES ?? "10000,50000,1000000,58000000,87000000000").split(",").map(BigInt);

for (const price of PRICES) {
  let cranks = 0, moved = 0, wrong = 0, worst = "", dropped = 0;
  // [raw units of the payer, of the other side] per 1,000 open contracts
  const ratios = [[1889n, 1000n], [1800n, 1000n], [1091n, 1000n], [3300n, 1900n], [10300n, 9700n], [101000n, 1001n], [1000n, 1889n], [999000n, 990000n]];
  for (const rate of [150n, -300n, 500n]) for (const [rp, rr] of ratios) {
    const W = new Bench(), { x } = W.relayAt(price, 100n, 300n, { maxOi: maxOi(price) }), sg = rate > 0n ? 1n : -1n;
    W.rate(x, rate); put(W, x, rate > 0n ? rp : rr, rate > 0n ? rr : rp);
    for (const every of [1n, 2n, 5n, 30n, 100n]) for (const bp10 of [0n, 10n, 60n, 200n]) for (let i = 0; i < 12; i++) {
      const o = step(W, x, sg, rp, rate, every, i % 2 === 0 ? price + (price * bp10) / 100_000n : price); if (!o) continue;
      const left = (o.owed - o.d) * 1000n - o.fee * DEN; cranks++; if (o.mv !== 0n) moved++; if (left > 1000n && o.full) dropped++;
      if (left < 0n || (left > 1000n && !o.full)) { wrong++; if (!worst) worst = `rate ${rate}, payer ${rp}, other ${rr}, every ${every} slots, ${Number(bp10) / 10} bp: ${left / DEN / 1000n}`; }
    }
  }
  check(`BOOKS.${usd(price)}`, wrong === 0 && cranks > 1_000 && moved > 1_000, `${cranks} cranks, ${moved} with a moving price, ${dropped} with a full carry, ${wrong} wrong${worst ? `, first: ${worst}` : ""}`);
}
if (process.env.LOSS) {
  // what the payers pay of what is due, in the second half of the run, when the carry has filled up as far as it goes
  let seed = 77n; const rnd = (n: bigint) => { seed = (seed * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n); return ((seed >> 20n) * n) >> 44n; };
  const SLOTS = Number(process.env.SLOTS ?? 18_000), STALE = BigInt(process.env.STALE ?? 4_500), MOVE = BigInt(process.env.MOVE ?? 30);
  for (const price of PRICES) for (const [rp, rr] of [[1000n, 1000n], [1889n, 1000n], [10300n, 9700n], [101000n, 103000n], [990000n, 999000n]]) for (const rate of [500n, 50n]) {
    const W = new Bench(), { x } = W.relayAt(price, 89n, STALE, { maxOi: maxOi(price), im: 2_000n, mm: 1_000n }); W.rate(x, rate); put(W, x, rp, rr);
    let fee = 0n, owed = 0n; for (let i = 0; i < SLOTS; i++) { const o = step(W, x, 1n, rp, rate, 1n, price + ((rnd(2n * MOVE + 1n) - MOVE) * price) / 100_000n); if (o && 2 * i >= SLOTS) { fee += o.fee; owed += o.owed; } }
    console.log(`LOSS ${usd(price)}\t${Number(rp) / 1000}:${Number(rr) / 1000}\trate ${rate}/500\tpaid ${(Number((fee * DEN * 10_000n) / (owed * 1000n)) / 100).toFixed(2)} % of what was due in slots ${SLOTS / 2} to ${SLOTS}`);
  }
}
finish("fundbooks");
