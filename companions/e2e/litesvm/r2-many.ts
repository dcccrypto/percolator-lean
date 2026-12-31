/** Round 2, Risk seat: P5 "about half as much as many stakes of one share each". MANY of buffer-model.ts lets the one who gives hold ONE share. Here he holds more: the later stakers' rounding falls to him.
 *  First a model in whole numbers over his shares and the number of stakes, then the real files at a few points. */
import { OrderWorld } from "./orderworld.js";
import { U, check, finish } from "./world.js";
const usd = (x: bigint) => `$${(Number(x) / 1e6).toFixed(6)}`, pc = (a: bigint, b: bigint) => `${(Number((a * 10_000n) / b) / 100).toFixed(2)} %`;
const model = (first: bigint, gift: bigint, m: number, k: bigint) => {
  let tot = first, nav = first + gift, put = 0n; const sh = first - 1000n;
  for (let i = 0; i < m; i++) { const x = ((k + 1n) * nav - 1n) / tot, s = (x * tot) / nav; put += x; nav += x; tot += s; }
  const back = (sh * nav) / tot, left = nav - back, T = tot - sh; return { cost: first + gift - back, put, T, worth: ((T - 1000n) * left) / T };
};
for (const first of [1_001n, 2_000n, 11_000n, 101_000n, 1_001_000n]) for (const [m, k] of [[999, 1n], [900, 1n], [499, 2n], [100, 9n], [10, 99n], [1, 999n]] as [number, bigint][]) {
  const gift = first * 99_999n /* a share is worth $0.10 */, r = model(first, gift, m, k);
  console.log(`MODEL first ${usd(first)} gift ${usd(gift)} | ${m} stakes of ${k}: put ${usd(r.put)}, worth ${usd(r.worth)}, ${r.T} shares; cost ${usd(r.cost)} = ${pc(r.cost, r.worth)} of their worth, ${pc(r.cost, r.put)} of what they put in`);
}
const fees = (W: any, M: any, f: bigint) => { const was = W.of(M, "rewardAccrued"); W.patch(W.vault, (x: Buffer) => x.writeBigUInt64LE(x.readBigUInt64LE(64) + f, 64)); W.setMarket(M, { rewardAccrued: was + f }); };
for (const first of [1_001n, 11_000n, 101_000n]) {
  const W: any = new OrderWorld(); W.fourParts(W.rc); const p = W.user(1_000n * U, { tradeFeeBps: 50n }), l = p.l, M = l.market.publicKey, gift = first * 99_999n;
  const e = W.stake(l, first); W.donate(24, M, gift); let put = 0n; const V: any[] = [];
  for (let i = 0; i < 999; i++) { const x = (2n * W.of(M, "buffer") - 1n) / (first + BigInt(V.length)), v = W.staker(l, x); W.must([v.new_, v.put()], [v.receipt, v.k]); if (v.shares() !== 1n) throw new Error(`stake ${i}: ${v.shares()} shares`); V.push(v); put += x; }
  W.wait(151); W.must(e.ask(e.shares()), [e.k]); W.wait(1501); const b0 = W.balance(e.tok); W.must(e.take(e.shares()), [e.k]);
  const cost = first + gift - (W.balance(e.tok) - b0), had = W.of(M, "buffer"), worth = (999n * had) / 1999n;
  fees(W, M, 100n * U); W.must(W.distributeIx(l, W.payees(l))); const shut = W.of(M, "buffer") === had;
  const a = V[0], b1 = W.balance(a.tok); W.must(a.ask(1n), [a.k]); W.wait(1501); W.must(a.take(1n), [a.k]); const one = W.balance(a.tok) - b1;
  console.log(`NUM first ${usd(first)}, gift ${usd(gift)}: he gets ${usd(first + gift - cost)} back, cost ${usd(cost)}; 999 stakes put in ${usd(put)}, worth ${usd(worth)} (one leaves with ${usd(one)}); the fees went past them: ${shut}; cost ${pc(cost, worth)} of their worth; conserved ${W.conserved()}`);
  check(`MANY.first-${first}.costs-about-half-of-their-worth (P5)`, !shut || cost * 100n >= worth * 45n, pc(cost, worth));
}
finish("r2-many");
