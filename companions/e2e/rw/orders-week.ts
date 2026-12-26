/**
 * The measured losses of a pool of priced orders on the real programs, against the two council scripts that emptied or bled the pool behind the open gate
 * (review rw-programs-1224-r3): MODE=week is rk-gateweek.ts (Binance 1 s closes, a public price every POST s, two wallets with half of the pool each, they open when
 * the exchange is KO bps from the mark and close when it is back), MODE=push is rk-push.ts (the token's price is lifted and dropped again and again).
 * MODEL=dir with SYMBOL.f64 (closes, one double a second). Not in CI: a day takes minutes and the prices are not in the repository.
 */
import fs from "node:fs";
// @ts-ignore a directory chosen by run.sh
import { OrderWorld, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { U } from "@litesvm/world.js";
import * as core from "../../core2/index.js";
const n = (k: string, d: number) => Number(process.env[k] ?? d), pc = (a: bigint, b: bigint) => ((Number(a) / Number(b)) * 100).toFixed(2);
if ((process.env.MODE ?? "push") === "week") {
  const sym = process.env.SYM ?? "ETHUSDT", DAY = n("DAY", 0), POST = n("POST", 20), HOURS = n("HOURS", 24), KO = n("KO", 20), KC = n("KC", 20), LATE = n("LATE", 1), b = fs.readFileSync(`${process.env.MODEL}/${sym}.f64`);
  const x = (i: number) => b.readDoubleLE(8 * Math.min(DAY * 86400 + i, b.length / 8 - 1)), px = (i: number) => BigInt(Math.round(x(i) * 1e6)), W = new OrderWorld(), p: GPool = W.pyth(20_000n * U, { fundingCfg: 0n }, {}, px(0));
  const A = [W.sit(p, 40_000n * U), W.sit(p, 40_000n * U)], s0 = W.slot, t0 = W.ts, open = [false, false], codes: any = {}; W.settle(); const l0 = W.money(p.lp), a0 = A.map((s: Seat) => W.money(s.pfl)); let orders = 0, cref = 0;
  const no = (c: any) => { codes[String(c)] = (codes[String(c)] ?? 0) + 1; };
  for (let i = 1; i < HOURS * 3600; i++) {
    W.clock(s0 + BigInt(Math.floor(i * 2.5)), t0 + BigInt(i)); if (i % POST === 0) W.post(p.src, px(i - 1)); if (i % 5 === 0) W.send(W.priceIxs(p.l));
    const m = Number(W.markOf(p)) / 1e6, X = x(i);
    for (const k of [0, 1]) {
      const e = ((X - m) / X) * 1e4 * (k ? -1 : 1), q = { px: px(i + LATE) }; // he knows the price of second i; the servers measure theirs LATE s after they have his order
      if (!open[k] && e > KO) { const f = core.parsePortfolio(W.data(p.lp)), qty = BigInt(Math.floor((Number(f.capital + f.totalLockedMm) / 1e6 / m) * 0.49 * 1e6)), r = W.fast(A[k], { buys: k === 0, qty }, q); if (r.ok) { open[k] = true; orders++; } else no(r.code); }
      else if (open[k] && -e > KC) { const r = W.exit(A[k], q.px); if (r.ok) open[k] = false; else { cref++; no(`close ${r.code}`); } }
    }
  }
  for (let i = 0; i < 3000 && W.markOf(p) !== px(HOURS * 3600 - 1); i++) W.step(p, px(HOURS * 3600 - 1), 5); for (const k of [0, 1]) if (open[k] && !W.exit(A[k], W.markOf(p)).ok) cref++; W.settle();
  const a = A.reduce((s: bigint, o: Seat, k: number) => s + W.money(o.pfl) - a0[k], 0n);
  console.log(`week ${sym} day ${DAY}, ${HOURS} h, public price every ${POST} s, order price ${LATE} s later: ${orders} openings, bot ${pc(a, l0)} %, pool ${pc(W.money(p.lp) - l0, l0)} %, closes refused ${cref}, money ${W.conserved()} ${JSON.stringify(codes)}`);
} else {
  console.log("| pool | cap | price moved by | wait between | pool at the end | lost at most | hours | the pusher's wallets |\n|---|---|---|---|---|---|---|---|");
  for (const [pool, cap, move, gap] of [[50_000n, 20_000n, 25n, 0], [50_000n, 20_000n, 50n, 0], [20_000n, 20_000n, 25n, 0], [50_000n, 20_000n, 100n, 0], [50_000n, 20_000n, 10n, 0], [50_000n, 20_000n, 25n, 9_000]] as [bigint, bigint, bigint, number][]) {
    const W = new OrderWorld(), p: GPool = W.user(pool * U, { maxOi: cap * U }, {}, U), a = W.sit(p, 100_000n * U), b = W.sit(p, 100_000n * U), hi = (U * (100n + move)) / 100n, l0 = W.money(p.lp), a0 = W.money(a.pfl) + W.money(b.pfl), t0 = W.slot; let low = l0;
    const go = (t: bigint) => { let i = 0; while (W.markOf(p) !== t && i++ < 4000) W.step(p, t, 5); }, max = (s: Seat, buys: boolean, px: bigint) => { const e = W.money(p.lp), most = (cap * U * 97n) / 100n, room = (e * 95n) / 100n < most ? (e * 95n) / 100n : most; let q = (room * U) / px; for (let i = 0; i < 60; i++) { if (W.fast(s, { buys, qty: q }, { px, cap: cap * U }).ok) return true; q = (q * 9n) / 10n; } return false; };
    for (let c = 0; c < 12; c++) { max(a, true, U); go(hi); W.exit(a, hi); max(b, false, hi); go(U); W.exit(b, U); const m = W.money(p.lp); if (m < low) low = m; if (gap) { W.wait(gap); W.step(p, U); } }
    W.settle(); console.log(`| ${pool} | ${cap} | ${move} % and back, 12 times | ${gap ? `${(gap * 0.4) / 3600} h` : "none"} | ${(Number(W.money(p.lp)) / 1e6).toFixed(0)} | ${(100 - Number(pc(low, l0))).toFixed(1)} % | ${((Number(W.slot - t0) * 0.4) / 3600).toFixed(1)} | ${(Number(W.money(a.pfl) + W.money(b.pfl) - a0) / 1e6).toFixed(0)} | money ${W.conserved()}`);
  }
}
