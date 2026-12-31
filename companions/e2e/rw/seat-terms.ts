/** RISK seat: what a second wallet wins at a standing price with the terms at their limits, and closing with or without a settlement first. PARTS */
// @ts-ignore
import { check, finish, packFunding } from "@litesvm/world.js";
import { Case, U, core, rc, rng, usd, type Seat } from "./empty-kit.js";
const P0 = 100n * U, abs = (x: bigint) => (x < 0n ? -x : x), APP = packFunding({ max: 5n, decay: 3600n }), ONLY = process.env.PARTS?.split(",");
const part = (n: string, f: () => void) => { if (ONLY && !ONLY.includes(n)) return; const t = Date.now(); try { f(); } catch (e: any) { check(`${n}.runs`, false, String(e?.stack ?? e).slice(0, 500)); } console.log(`TIME ${n} ${(Date.now() - t) / 1000}`); };
const recs = (c: Case) => { const b = c.W.data(c.p.rcfg); return b.readBigUInt64LE(440) + b.readBigUInt64LE(448); };
const size = (c: Case, s: any) => c.W.size(c.p, s) as bigint;
const go = (c: Case, s: Seat, qty: bigint, ro = false) => c.W.fast(s, { buys: qty > 0n, qty: abs(qty), ro }, { px: c.W.markOf(c.p) });
const mult = (c: () => Case) => { const P: any = Object.getPrototypeOf(Object.getPrototypeOf(new Case({ pool: 20n * U, stakes: [] }).W)), was = P.relayOpts; P.relayOpts = function (o: any = {}) { return { ...was.call(this, o), multBps: 20_000n, ...o }; }; try { return c(); } finally { P.relayOpts = was; } };

part("PUMP", () => { // one wallet holds the side that is paid, a second one turns the premium; funding strength twice the usual; the mark stands
  let best = -(10n ** 18n);
  for (const [every, pump, gap] of [[0, 0n, 3_600], [3_600, 5n, 3_600], [3_600, 25n, 1_800], [1_800, 10n, 900], [9_000, 100n, 8_900], [7_200, 50n, 7_000]] as [number, bigint, number][]) {
    const c = mult(() => new Case({ pool: 10_000n * U, stakes: [500n * U], terms: { fundingCfg: APP, tradeFeeBps: 10n, maxStaleness: 9_000n }, dials: { lLaunch: 400n, lev: [400n, 400n, 400n] } })), W = c.W, a = c.sit("a", 3_000n * U), b = c.sit("b", 3_000n * U);
    const start = 6_000n * U, o = go(c, a, -(18n * U)); if (!o.ok) throw new Error(`open ${o.code}`); const after = (W.money(a.pfl) as bigint) + (W.money(b.pfl) as bigint), q = (18n * U * pump) / 100n; let t = 0, last = 0, bad = 0;
    while (t < 216_000) { // a day of the chain
      if (every && t - last >= every - gap) { W.wait(2); W.all(c.p.src.key, P0); W.must(W.crankIx(W.relayOf(c.p.l))); if (q) { if (!go(c, b, q).ok) bad++; if (!go(c, b, -q, true).ok) bad++; } last = t; }
      W.wait(gap); t += gap; W.all(c.p.src.key, P0); W.must(W.crankIx(W.relayOf(c.p.l)));
    }
    const end = (W.money(a.pfl) as bigint) + (W.money(b.pfl) as bigint), win = end - after; if (win > best) best = win; console.log(`  pump ${pump} % every ${every}, crank every ${gap}: opening cost ${usd(start - after)}, the day after it ${usd(win)}, refused ${bad}; pool ${usd(W.money(c.p.lp))}`);
  }
  check("PUMP.no-gain-at-a-standing-price", best <= 0n, `the best day ${usd(best)}`);
});

part("CHURN", () => { // the creator trades with his own pool, is the only one in the buffer, and gets the creator's fees: does money leave the locked pool for him?
  for (const [im, mm, fee, spread] of [[2_000n, 1_000n, 50n, 100n], [2_000n, 1_000n, 300n, 600n], [10_000n, 1_000n, 1_000n, 2_000n]] as bigint[][]) {
    const t = 1_000_000n / im, c = new Case({ pool: 10_000n * U, stakes: [100n * U], terms: { imBps: im, mmBps: mm, tradeFeeBps: fee }, dials: { spreadBps: spread, lLaunch: t, lev: [t, t, t], lambdaBps: 100_000_000n / (im + fee) < 10_000n ? 100_000_000n / (im + fee) : 10_000n } }), W = c.W, a = c.sit("a", 9_000n * U), b = c.sit("b", 9_000n * U); let n = 0; const codes: any[] = [];
    const in0 = 18_000n * U + 100n * U; for (let i = 0; i < 6; i++) for (const [s, q, ro] of [[a, 8n * U, false], [b, -8n * U, false], [a, -8n * U, true], [b, 8n * U, true]] as [Seat, bigint, boolean][]) { const r = go(c, s, q, ro); if (r.ok) n++; else codes.push(r.code); }
    const f = c.M().rewardAccrued as bigint; c.distribute(); const mine = (W.money(a.pfl) as bigint) + (W.money(b.pfl) as bigint) + (c.M().buffer as bigint) + (c.paid.get("creator's fees") ?? 0n), pool = W.money(c.p.lp) as bigint;
    check(`CHURN.fee-${fee}.nothing-for-the-creator`, mine < in0, `${n} orders (${codes}); fees ${usd(f)}; his other money ${usd(mine - in0)}, the pool ${usd(pool - 10_000n * U)}`);
  }
});

part("SETTLE", () => { // the same market closed twice: once everybody is settled first, once nobody is. Everybody must get the same, whatever the order
  const FROM = Number(process.env.FROM ?? 1), TO = Number(process.env.TO ?? 40); let bad = 0, n = 0, debts = 0, two = 0, far = 0n, roundsMax = 0, paidBuf = 0;
  const run = (seed: number, settle: boolean) => {
    const r = rng(seed * 6007), trend = r() < 0.5 ? 1 : -1, amp = 0.2 + r() * 7, c = new Case({ pool: 10_000n * U, stakes: [500n * U], terms: { tradeFeeBps: 10n, fundingCfg: r() < 0.5 ? APP : 0n, imBps: r() < 0.6 ? 9_900n : 2_000n }, dials: { lLaunch: 100n, lev: [100n, 100n, 100n] } }), W = c.W;
    const k = 1 + Math.floor(r() * 3), px = trend > 0 ? 100 * (1 + amp) : 100 / (1 + amp); // `k` pairs, both sides alike, so that the pool holds little and the price can run
    for (let i = 0; i < k; i++) { const q = BigInt(Math.floor((19e6 / k) * (0.6 + r() * 0.4))), m = (q * P0 * 10n) / U; const s = c.sit(`l${i}`, m), t = c.sit(`s${i}`, m); if (!go(c, s, q).ok || !go(c, t, -(q * BigInt(80 + Math.floor(r() * 20))) / 100n).ok) far += 0n; }
    for (let i = 0; i < 900 && c.M().status === 0 && W.markOf(c.p) !== BigInt(Math.floor(px * 1e6)); i++) W.step(c.p, BigInt(Math.floor(px * 1e6)), 12);
    W.must(rc.notice(W.rc, { cfg: c.p.rcfg, creator: c.C.publicKey }), [c.C]); W.days(7); const m = W.markOf(c.p) as bigint; W.step(c.p, m, 2); if (c.M().status !== 0) return null;
    const all = () => [c.p.lp, ...[...c.seats.values()].map((s) => s.pfl)], ref = () => { for (let i = 0; i < 3; i++) for (const x of all()) if (W.held(x).length) W.send(W.refreshOf(x)); }; if (settle) ref();
    const q0 = recs(c); let i = 0, t2 = 0; for (; i < 20 && c.M().status === 0 && recs(c) > 0n; i++) { const o = [...c.seats.values()].filter((s) => size(c, s) !== 0n); for (const x of o) W.under(c.p, [x]); for (const x of o) for (const y of o) if (size(c, x) > 0n && size(c, y) < 0n) { const was = size(c, x); W.two(c.p, x, y); if (size(c, x) !== was) t2++; } W.step(c.p, m, 2); }
    if (c.M().status !== 0) return null; const left = recs(c), o = c.lpOut(), pool = W.balance(c.lpTok) as bigint; ref(); const pay = new Map<string, bigint>(); for (const [nm, s] of c.seats) { const f = c.F(s.pfl)!; pay.set(nm, f.capital + f.totalLockedMm + f.legs.reduce((z: bigint, l: any) => z + l.posPnl, 0n)); }
    return { left, open: q0, ok: !!o?.ok, code: o?.code, pool, pay, i, t2, buf: c.M().buffer as bigint, cons: W.conserved(), m };
  };
  for (let s = FROM; s <= TO; s++) { const a = run(s, true), b = run(s, false); if (!a || !b) { debts++; continue; } n++; if (process.env.SAY) console.log(`  seed ${s}: mark ${usd(a.m)}, records ${a.open}, rounds ${a.i}/${b.i}, op 23 ${a.t2}/${b.t2}, pool ${usd(a.pool)}`); if (a.t2 || b.t2) two++; roundsMax = Math.max(roundsMax, a.i, b.i); if (a.buf < 500n * U || b.buf < 500n * U) paidBuf++;
    const dif = [...a.pay].map(([k, v]) => abs(v - b.pay.get(k)!)), top = dif.reduce((x, y) => (x > y ? x : y), abs(a.pool - b.pool)); if (top > far) far = top;
    if (a.left || b.left || !a.ok || !b.ok || !a.cons || !b.cons || top > 20n) { bad++; console.log(`seed ${s} at ${usd(a.m)}: records ${a.left}/${b.left}, op 5 ${a.code ?? "ok"}/${b.code ?? "ok"}, pool ${usd(a.pool)}/${usd(b.pool)}, seats ${[...a.pay].map(([k, v]) => `${k} ${usd(v)}/${usd(b.pay.get(k)!)}`)}`); } }
  check("SETTLE.everybody-gets-the-same-and-the-pool-empties", bad === 0 && n > 0, `${n} markets twice, ${debts} ended by a debt, ${two} needed op 23, the buffer paid in ${paidBuf}, rounds at most ${roundsMax}, the largest difference ${far} atoms`);
});
void core; finish("seat-terms");
