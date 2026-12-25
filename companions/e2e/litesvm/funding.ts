/**
 * How much funding a FeedRelay market really pays, at any crank spacing, at the cap, and on sides cut by a bankruptcy. The rows of
 * relay_funding_units.rs (fix406-1223, council rounds of #66) on the rewritten Core: same prices, rates, spacings and expected numbers. Differences:
 * the premium and funding words are set by name, the first price comes from a crank, and a price under one cent (refused as a first price now) is
 * written into the market.
 * Arguments: names of blocks (default all).
 */
import { TransactionInstruction } from "@solana/web3.js";
import { Relay, RelayWorld, Source } from "./relayworld.js";
import { check, finish, le, MKT, num, Owner, PREM_ZERO, U, w } from "./world.js";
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

type Paid = { k: bigint; landed: bigint; carry: bigint; due: bigint };
/** Longs owe 5 bps per 8 h. The source alternates between `price` and `price + jump`; a crank every `every` slots. `due` is over DEN. */
function paid(W: Bench, x: Relay, name: string, jumpBp: bigint, slots: bigint, every: bigint): Paid {
  const price = W.mark(x), c0 = W.cfg(x), [l0, s0] = W.k(x); let due = c0.fundCarry, n = c0.crankCount, mark = price, last = W.of(x.market, "lastOracleSlot");
  for (let i = 1n; i <= slots / every; i++) {
    W.wait(every); const p = i % 2n === 1n ? price + (price * jumpBp) / 10_000n : price; W.tick(x, p, p / 2_500n);
    const cnt = W.data(x.cfg).readBigUInt64LE(320); if (cnt > n) { due += mark * 500n * (W.slot - last); n = cnt; mark = W.mark(x); last = W.slot; }
  }
  const moved = (W.mark(x) - price) * K, [l1, s1] = W.k(x), k = moved - (l1 - l0), c = W.cfg(x);
  check(`${name}: the shorts receive what the longs pay, and the relay counts the same`, s1 - s0 + moved === k && c.cumFundK - c0.cumFundK === k, `${s1 - s0 + moved} ${k} ${c.cumFundK - c0.cumFundK}`);
  return { k, landed: c.crankCount - c0.crankCount, carry: c.fundCarry, due };
}
/** paid + carried = price x rate x time to the last unit, and at most one index unit per crank waits */
function exact(name: string, p: Paid) {
  check(`${name}: paid + carry = owed`, p.k * DEN + p.carry === p.due, `paid ${p.k} of ${p.due / DEN}, ${p.landed} landed, carry ${p.carry / DEN}`);
  check(`${name}: at most 1 unit per crank open`, p.carry <= (p.landed + 1n) * DEN, `carry ${p.carry / DEN}, ${p.landed} landed`);
}
/** A quiet source, cranked every slot: what the payers pay, what the others get, what is due up to the last landing (index units, times the open contracts), the open contracts. */
function quiet(W: Bench, x: Relay, slots: number, rate: bigint): [bigint, bigint, bigint, bigint] {
  const m = x.market, price = W.mark(x), [l0, s0] = W.k(x), last = W.of(m, "lastOracleSlot");
  for (let i = 0; i < slots; i++) { W.wait(1); W.tick(x, price); }
  const [l1, s1] = W.k(x), longs = ((l0 - l1) * W.of(m, "rawBasisLong")) / U, shorts = ((s1 - s0) * W.of(m, "rawBasisShort")) / U, oi = W.of(m, "oiLong");
  const due = (price * abs(rate) * (W.of(m, "lastOracleSlot") - last)) / DEN; return [rate > 0n ? longs : -shorts, rate > 0n ? shorts : -longs, (due * oi) / U, oi / U];
}
const usd = (p: bigint) => `$${Number(p) / 1e6}`;

const BLOCKS: Record<string, () => void> = {
  flat_price_pays_the_same_at_any_crank_spacing() {
    const W = new Bench(); for (const price of [1_000n, 100_000n, 5_000_000n, 58_000_000n]) for (const every of [1n, 30n, 100n, 1_450n]) { const n = `flat ${usd(price)} every ${every}`; exact(n, paid(W, W.relayAt(price).x, n, 0n, 7_200n, every)); }
  },
  a_moving_price_pays_the_same_at_any_crank_spacing() {
    const W = new Bench(); for (const price of [1_000_000n, 58_000_000n]) for (const every of [1n, 100n, 200n]) { const n = `moving ${usd(price)} every ${every}`; exact(n, paid(W, W.relayAt(price).x, n, 6n, 18_000n, every)); }
  },
  carry_of_the_old_relay_survives_an_upgrade() {
    const W = new Bench(), { x } = W.relayAt(58_000_000n); W.carry(x, 64_800_000_000n); const p = paid(W, x, "upgrade", 0n, 300n, 10n); check("upgrade: paid + carry = owed, the old carry included", p.k * DEN + p.carry === p.due && p.k > 0n && p.landed > 0n, `${p.k} ${p.carry}`);
  },
  limit_7_rate_at_the_cap() {
    const W = new Bench();
    for (const [price, move, jump, every, want] of [[10_000n, 100n, 6n, 1n, 0n], [28_000n, 100n, 6n, 1n, 9_000n], [100_000n, 100n, 6n, 1n, 54_000n], [1_000_000n, 100n, 6n, 1n, 621_000n], [9_900n, 2n, 0n, 2n, 5_400n], [10_000n, 2n, 0n, 2n, 6_231n]]) {
      const n = `limit 7 ${usd(price)} move ${move} jump ${jump} bp every ${every}`, p = paid(W, W.relayAt(price, move, 300n).x, n, jump, 9_000n, every), lost = (p.due - p.carry) / DEN - p.k;
      check(`${n}: paid`, p.k === want, `${p.k}, wanted ${want}, due ${p.due / DEN}`); check(`${n}: at most 1 unit lost per crank`, lost <= p.landed, `${lost} lost, ${p.landed} landed`);
    }
  },
  upgrade_cuts_at_most_one_price_unit() {
    const W = new Bench();
    for (const [price, want] of [[10_000n, 9_827n], [100_000n, 8_895n]]) { const { x } = W.relayAt(price, 100n, 300n); W.carry(x, 9_930n * DEN); const n = `upgrade at ${usd(price)}`, p = paid(W, x, n, 0n, 300n, 10n), lost = (p.due - p.carry) / DEN - p.k; check(`${n}: lost of the old carry`, lost === want && lost < K, `${lost}, wanted ${want}`); }
  },
  the_reserve_is_the_funding_rounded_up() {
    const W = new Bench();
    for (const [price, carry, kept] of [[144_000_000n, 0n, 2n], [144_000_000n, 30_000n, 2n], [144_010_000n, 0n, 3n], [143_999_999n, 0n, 2n]]) {
      const { x } = W.relayAt(price); W.carry(x, carry * DEN); W.wait(2); const step = (price * 100n) / 10_000n; W.tick(x, price + step);
      check(`reserve ${price} carry ${carry}`, price + step - W.mark(x) === kept && W.cfg(x).cumFundK === (price * 1_000n) / DEN, `kept ${price + step - W.mark(x)}, paid ${W.cfg(x).cumFundK}`);
    }
  },
  the_carry_stops_at_its_limit() {
    const W = new Bench(), x = W.relayAt(600_000_000_000n, 100n, 1_500n, { maxOi: 10_000n * U, fundingCfg: 1_000n << 32n }, 0n, 0n).x, a = W.owner(50_000n * U), b = W.owner(50_000n * U); W.trade(x.market, a, b, U / 100n);
    const limit = (1n << 27n) * K * DEN;
    for (const [carry, want] of [[limit, limit], [limit + 7n, limit + 7n], [limit + DEN, limit], [limit + 9_999n * DEN, limit]]) { W.carry(x, carry); W.wait(10); W.tick(x, (W.mark(x) * 3n) / 2n); check(`carry limit ${carry}`, W.cfg(x).fundCarry === want, `${W.cfg(x).fundCarry}, wanted ${want}`); }
  },
  shorts_pay_a_negative_premium() {
    const W = new Bench(), { x, a, b } = W.relayAt(58_000_000n, 100n, 1_500n, { fundingCfg: packed(0n), maxOi: 10_000n * U }, 10_000n, U), [l0, s0] = (W.setMarket(x.market, { premiumEwma: PREM_ZERO - 800n }), W.k(x));
    for (let i = 0; i < 3; i++) { W.wait(30); W.tick(x, 58_000_000n); } const [l1, s1] = W.k(x); check("negative premium: 90 slots, (longs, shorts)", l1 - l0 === 362_499n && s1 - s0 === -362_499n, `${l1 - l0} ${s1 - s0}`);
    W.trade(x.market, b, a, U, 0n, true); for (const p of [58_000_000n, 60_000_000n]) { W.wait(30); W.tick(x, p); check(`negative premium: the empty market takes ${usd(p)}`, W.mark(x) === p); }
  },
  limit_9_a_reduced_side_on_a_relay_market() {
    const W = new Bench();
    for (const [price, r, jump, rate, wl] of [[30_000n, 10n, 6n, 500n, 0n], [30_000n, 10n, 0n, 500n, 1_500n], [30_000n, 100n, 6n, 500n, 0n], [30_000n, 100n, 0n, 500n, 1_800n], [17_742n, 10n, 0n, 500n, 890n], [1_000_000n, 10n, 6n, 500n, 54_000n], [1_000_000n, 10n, 0n, 500n, 62_100n],
      [58_000_000n, 10n, 6n, 500n, 3_622_500n], [58_000_000n, 1_000n, 6n, 500n, 3_600_000n], [58_000_000n, 1_000n, 0n, 500n, 3_600_000n], [58_000_000n, 1_000n, 6n, 300n, 2_175_000n], [1_000_000n, 100n, 0n, 300n, 37_500n]]) {
      const n = `limit 9 ${usd(price)} 1/${r} jump ${jump} bp rate ${rate}`, { x } = W.relayAt(price, 100n, 300n); W.setMarket(x.market, { oiLong: U, oiShort: U, rawBasisLong: r * U, rawBasisShort: U, fundingCfg: packed(rate) });
      const [l0, s0] = W.k(x); for (let i = 1; i <= 900; i++) { W.wait(1); W.tick(x, i % 2 === 1 ? price + (price * jump) / 10_000n : price, price / 2_500n); }
      const [l1, s1] = W.k(x), pay = (l0 - l1) * r, get = s1 - s0, due = (price * rate * 900n) / DEN;
      check(`${n}: at most what is due`, pay <= due, `${pay} of ${due}`); check(`${n}: (longs, shorts)`, pay === wl && get === wl, `${pay} ${get}, wanted ${wl}`);
    }
  },
  limit_9_uneven_sides_pay_what_is_due() {
    const W = new Bench();
    for (const [price, rate, rl, rs, ...want] of [[10_000n, 100n, 19n, 10n, 9_975n, 9_450n, 4_000_000n], [10_000n, -100n, 10n, 19n, 9_975n, 9_450n, 4_000_000n], [10_000n, 300n, 19n, 10n, 29_925n, 28_350n, 6_000_000n], [30_000n, 100n, 19n, 10n, 29_925n, 28_350n, 6_000_000n],
      [100_000n, 100n, 19n, 10n, 99_978n, 98_040n, 15_840_000n], [1_000_000n, 100n, 19n, 10n, 999_989n, 995_020n, 7_920_000n], [10_000n, 100n, 10n, 11n, 9_860n, 9_570n, 800_000n], [10_000n, -100n, 11n, 10n, 9_860n, 9_570n, 800_000n], [100_000n, 300n, 100n, 190n, 300_000n, 285_000n, 0n],
      [100_000n, 100n, 100n, 190n, 99_600n, 94_620n, 8_000_000n], [100_000n, -100n, 100n, 190n, 99_180n, 95_700n, 400_000n], [1_000_000n, 300n, 1_000n, 1_010n, 3_000_000n, 2_828_000n, 0n], [58_000_000n, 300n, 9_900n, 9_990n, 173_992_500n, 168_381_450n, 5_400_000_000n],
      [58_000_000n, 300n, 10n, 9_990n, 173_995_830n, 173_995_830n, 3_002_400_000n]]) {
      const n = `limit 9 uneven ${usd(price)} rate ${rate}, ${rl}:${rs} on 10`, { x } = W.relayAt(price, 100n, 300n); W.rate(x, rate); W.reduce(x, rl, rs);
      const [pay, get, due, oi] = quiet(W, x, 7_200, rate), carry = W.cfg(x).fundCarry;
      check(`${n}: paid + carry = due`, abs(pay + oi * (carry / DEN) - due) <= oi, `${pay} + ${carry / DEN} of ${due}`);
      check(`${n}: the other side gets at least 15/16`, get <= pay && get * 16n >= pay * 15n, `${get} of ${pay}`);
      check(`${n}: (paid, received, carry)`, pay === want[0] && get === want[1] && carry === want[2], `${[pay, get, carry]}, wanted ${want}`);
    }
  },
  /** The same after a bankruptcy made with ordinary instructions: the longs are left with 53 of 100. */
  limit_9_a_real_bankruptcy() {
    const W = new Bench(), x = W.relayAt(10_000n, 100n, 300n, { fundingCfg: packed(100n) }, 0n, 0n).x, m = x.market, [short, long, other] = [60n, 5_000n, 5_000n].map((v) => W.owner(v * U)); W.donate(24, m, 1_000n * U);
    W.trade(m, long, short, 47_000n * U); W.trade(m, long, other, 53_000n * U);
    for (let i = 0; i < 60; i++) { W.wait(2); W.tick(x, 12_000n); }
    W.must(new TransactionInstruction({ ...W.refreshIx(short), data: Buffer.from([12]) }));
    check("real bankruptcy: (long raw units, open contracts)", W.of(m, "rawBasisLong") === 100_000n * U && W.of(m, "oiLong") === 53_000n * U, `${W.of(m, "rawBasisLong")} ${W.of(m, "oiLong")}`);
    for (const u of [long, other]) W.refresh(u); const e0 = [long, other].map((u) => W.equity(u)), [pay, get, due, oi] = quiet(W, x, 7_200, 100n);
    for (const u of [long, other]) W.refresh(u); const e1 = [long, other].map((u) => W.equity(u));
    check("real bankruptcy: the longs pay what is due", pay <= due + oi && pay + 2n * oi >= due, `${pay / oi} of ${due / oi} a contract`); check("real bankruptcy: the shorts get at least 15/16 of it", get * 16n >= pay * 15n && get <= pay, `${get / oi} of ${pay / oi}`);
    const lost = e0[0] - e1[0], got = e1[1] - e0[1]; check("real bankruptcy: in money", lost > 0n && got > 0n && got <= lost && lost * K <= (due + oi) * 1n + 2n * K && W.conserved(), `long -${lost}, short +${got}, due ${due / K}`);
  },
  a_rate_below_the_cap_can_still_lose() {
    const W = new Bench();
    for (const [price, base, rl, all] of [[10_000n, 250n, 10n, 0n], [28_000n, 300n, 10n, 0n], [28_000n, 250n, 10n, 1n], [100_000n, 400n, 10n, 1n], [1_000_000n, 450n, 10n, 1n], [1_000_000n, 250n, 1_000n, 0n], [1_000_000n, 250n, 100n, 1n], [58_000_000n, 450n, 10_000n, 1n]]) {
      const n = `below the cap ${usd(price)} rate ${base}, ${rl} on 10`, { x } = W.relayAt(price, 100n, 300n); W.rate(x, base); W.reduce(x, rl, 10n); const [, s0] = W.k(x);
      for (let i = 1; i <= 3_000; i++) { W.wait(1); W.tick(x, i % 2 === 1 ? price + (price * 6n) / 10_000n : price, price / 2_500n); }
      const got = W.k(x)[1] - s0 + (W.mark(x) - price) * K, due = (price * base * 3_000n) / DEN, carry = W.cfg(x).fundCarry / DEN; check(`${n}: nothing lost = ${all === 1n}`, (got + carry + due / 1_000n + 2n >= due) === (all === 1n), `${got} + ${carry} of ${due}`);
    }
  },
  limit_7_small_steps() {
    const W = new Bench();
    for (const [price, move, jump, want] of [[14_300n, 2n, 2n, 503n], [28_000n, 2n, 5n, 771n], [100_000n, 2n, 20n, 936n], [28_000n, 2n, 1n, 999n], [14_300n, 5n, 4n, 1_000n], [100_000n, 5n, 40n, 997n]]) {
      const n = `small steps ${usd(price)} move ${move} bp jump ${jump} units`, { x } = W.relayAt(price, move, 300n), [, s0] = W.k(x), last = W.of(x.market, "lastOracleSlot"); for (let i = 0; i < 7_200; i++) { W.wait(1); W.tick(x, i % 4 < 2 ? price + jump : price); }
      const got = W.k(x)[1] - s0 + (W.mark(x) - price) * K, due = (price * 500n * (W.of(x.market, "lastOracleSlot") - last)) / DEN; check(`${n}: paid, per mille`, (got * 1_000n) / due === want, `${(got * 1_000n) / due}, wanted ${want}`);
    }
  },
};
for (const n of process.argv.slice(2).length ? process.argv.slice(2) : Object.keys(BLOCKS)) { const t = Date.now(); BLOCKS[n](); console.log(`${n}: ${((Date.now() - t) / 1000).toFixed(0)} s`); }
finish("funding");
