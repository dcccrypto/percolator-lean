// docs/closed-dex.md, "Lifting the token's price".
// The buffer drain with two seats of one person, by size. "net" = everything the person has at the end less what they put in (test dollars).
// QS=80,200 contracts at 100; POOL, BUF dollars; the source is lifted just before every op 22. DUST=1: nobody else holds more than 0.001 contracts.
// @ts-ignore
import { OrderWorld, MAX, type GPool } from "@litesvm/orderworld.js";
// @ts-ignore
import { U } from "@litesvm/world.js";
import * as core from "../../core2/index.js";
const f = (x: bigint) => (Number(x) / 1e6).toFixed(2), env = (k: string, d: string) => process.env[k] ?? d;
const lev = 205n, drop = 60n, px = 100n * U;
for (const pool of env("POOL", "50000").split(",").map(BigInt)) for (const b0 of env("BUF", "1000").split(",").map(BigInt)) for (const qs of env("QS", "80,200,400").split(",").map(BigInt)) for (const bounce of [true, false]) {
  const W: any = new OrderWorld(), p: GPool = W.user(pool * U, {}, { lLaunch: 500n, lev: [500n, 500n, 500n] }, 100n * U), mkt = p.l.market.publicKey; W.donate(24, mkt, b0 * U);
  const put = qs * 250n * U, cash = (k: any) => { try { return W.money(k) as bigint; } catch { return 0n; } }, buf = () => core.parseMarket(W.data(mkt)).buffer;
  if (process.env.DUST) { const d = W.sit(p, 100n * U), r = W.fast(d, { buys: false, qty: 1_000n }, { px }); if (!r.ok) throw new Error(`dust ${r.code}`); } // 0.001 contracts: all that others hold
  const l = W.sit(p, put), s = W.sit(p, put), q = qs * U; let a = W.fast(s, { buys: false, qty: q }, { px }), b = W.fast(l, { buys: true, qty: q }, { px });
  if (!a.ok || !b.ok) { console.log(`pool ${pool}, buffer ${b0}, ${qs} contracts: opening refused ${a.code} ${b.code}`); break; }
  const out = W.money(l.pfl) - (q * px * lev) / U / 1000n; W.takeOut(l, out); const open = 2n * put - out - cash(l.pfl) - cash(s.pfl), bb = buf(), pp = W.money(p.lp); let n = 0, at = 0n;
  for (let i = 0; i < 260 && W.size(p, l) !== 0n; i++) { W.step(p, drop * U, 12); W.wait(2);
    const m = W.markOf(p), v = (q * m) / U, x = cash(l.pfl); if (bounce && x * 1000n < v * 126n && x > 0n) { n++; W.all(p.src.key, m + ((v * 126n) / 1000n - x) * U / q + 5n * U); }
    at = W.markOf(p); const r = W.under(p, [l]); if (bounce) { W.wait(1); W.all(p.src.key, drop * U); } if (W.size(p, l) !== 0n && !r.ok) break; }
  const live = core.parseMarket(W.data(mkt)).status === 0; if (live && W.size(p, s) !== 0n) W.fast(s, { buys: true, qty: MAX, ro: true }, { px: at }); try { W.settle(); } catch { /* broke */ }
  const end = cash(l.pfl) + cash(s.pfl) + out;
  console.log(`pool ${pool}, buffer ${b0}, ${qs} contracts, bounced ${n}: opening cost ${f(open)}, buffer paid ${f(bb - buf())}, pool ${f(W.money(p.lp) - pp)}, net of the person ${f(end - 2n * put)}, closed at ${f(at)}, position left ${W.size(p, l) !== 0n}, active ${live}, conserved ${W.conserved()}`);
}
