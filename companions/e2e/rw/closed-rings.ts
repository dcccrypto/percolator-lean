// docs/closed-dex.md, 4 and 5. CLOSED=1.
/** The strongest form of the buffer and market-end attacks that is left in a closed dex: the ring sits in seats. One line per case. */
// @ts-ignore
import { OrderWorld, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { U } from "@litesvm/world.js";
import * as core from "../../core2/index.js";

const f = (x: bigint) => `$${(Number(x) / 1e6).toFixed(2)}`;
type Case = { name: string; q: bigint; dust?: bigint; others?: bigint; keeper: boolean; to: bigint; buf?: bigint; op13?: boolean; late?: number };
const STATUS = ["ACTIVE", "WIND-DOWN", "RESOLVED"];

function run(c: Case) {
  const W = new OrderWorld(), P0 = 100n * U, buf = (c.buf ?? 5_000n) * U, p = W.user(10_000n * U, {}, {}, P0), m = p.l.market.publicKey;
  W.donate(24, m, buf);
  const need = (c.q * 100n * 54n) / 100n + U, mine: Seat[] = [], honest: Seat[] = [];
  let paidIn = 0n;
  const open = (money: bigint, buys: boolean, q: bigint, ring: boolean) => {
    const s = W.sit(p, money), r = W.fast(s, { buys, qty: q }, { px: P0 });
    if (!r.ok) console.log(`  ${c.name}: opening ${buys ? "long" : "short"} ${q} refused ${r.code}`);
    if (ring) { mine.push(s); paidIn += money; } else honest.push(s);
    return s;
  };
  const L = open(need, true, c.q, true);
  open(need * 2n, false, c.q, true);
  if (c.dust) open(10n * U, true, c.dust, true);
  if (c.others) { open(c.others * 100n, true, c.others, false); open(c.others * 100n, false, c.others, false); }
  const lp0 = W.money(p.lp), h0 = honest.map((s) => W.money(s.pfl)), all = [...mine, ...honest];
  let ended = "", k22 = 0, n13 = 0;
  for (let i = 0; i < 260 && W.markOf(p) > c.to; i++) {
    W.wait(12); W.all(p.src.key, c.to - U); W.send(W.priceIxs(p.l));
    if (c.keeper && i % (c.late ?? 1) === 0) {
      const was = W.size(p, L); W.under(p, all); if (W.size(p, L) !== was) k22++;
      for (const s of all) { if (W.book(p)?.closeWinners && W.size(p, s) !== 0n && !W.seatOf(s).asked) W.closeWinner(s); if (W.seatOf(s).asked) W.settleAsk(s); }
    }
    if (c.op13) { const r = W.send([W.refreshOf(L.pfl), core.clearDeadLeg(W.core, { market: m, portfolio: L.pfl })]); if (r.ok) n13++; }
    if (W.size(p, L) !== 0n) {
      const r = W.send([core.liquidatePortfolio(W.core, { dex: W.dex, portfolio: L.pfl, markets: [m] })]);
      if (r.ok) { ended = `op 12 at ${f(W.markOf(p))}`; break; }
    }
  }
  const a = core.parseMarket(W.data(m)), every = [...all.map((s) => s.pfl), p.lp];
  if (a.status !== 0) {
    for (const k of every) { W.send([W.refreshOf(k)]); W.send([core.clearDeadLeg(W.core, { market: m, portfolio: k })]); }
    W.send([core.resolveMarket(W.core, { market: m })]);
    for (const k of every) core.parsePortfolio(W.data(k)).legs.forEach((l: any, i: number) => { if (l.market.equals(m)) W.send([core.claimResolved(W.core, { market: m, portfolio: k, place: i })]); });
  } else W.settle();
  const out = mine.reduce((x, s) => x + W.money(s.pfl), 0n), b = core.parseMarket(W.data(m));
  console.log(`${c.name}: ${ended || "nobody went broke"}; op22 ${k22}${c.op13 ? ` op13 ${n13}` : ""}; market ${STATUS[b.status]}; buffer ${f(buf)} -> ${f(a.status ? a.buffer : b.buffer)}; pool ${f(lp0)} -> ${f(W.money(p.lp))}; ring in ${f(paidIn)} out ${f(out)}${honest.length ? `; others ${h0.map(f)} -> ${honest.map((s) => f(W.money(s.pfl)))}` : ""}; conserved ${W.conserved()}`);
}

const q = 5n * U, to = 25n * U, only = process.env.CASE;
const cases: Case[] = [
  { name: "1 ring only, no keeper", q, keeper: false, to },
  { name: "2 ring only, keeper each price", q, keeper: true, to },
  { name: "3 ring only, keeper every 8th price", q, keeper: true, late: 8, to },
  { name: "4 ring only and dust, no keeper", q, dust: U / 1000n, keeper: false, to },
  { name: "4b ring only and dust, keeper each price", q, dust: U / 1000n, keeper: true, to },
  { name: "4c ring only and dust, keeper every 8th price", q, dust: U / 1000n, keeper: true, late: 8, to },
  { name: "4d small ring and dust, no keeper", q: U / 2n, dust: U / 5000n, keeper: false, to },
  { name: "4e ring, dust and others, no keeper", q, dust: U / 1000n, others: U / 10n, keeper: false, to },
  { name: "5 ring and others, no keeper", q, others: 2n * U, keeper: false, to },
  { name: "6 ring and others, keeper", q, others: 2n * U, keeper: true, to },
  { name: "7 smallest ring, no keeper", q: U / 20n, keeper: false, to },
  { name: "8 smallest ring, keeper", q: U / 20n, keeper: true, to },
  { name: "9 op 13 by a stranger, no keeper", q, op13: true, keeper: false, to },
];
for (const c of cases) {
  if (only && !c.name.startsWith(only)) continue;
  try { run(c); } catch (e: any) { console.log(`${c.name}: CRASH ${String(e.message).slice(0, 200)}`); }
}
