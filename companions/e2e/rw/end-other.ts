/** Throwaway scene: a pool made and ended under one controller file, then the same accounts under another one (NEW_RC: a folder with its risk_controller.so). */
import { PublicKey } from "@solana/web3.js";
// @ts-ignore
import { check, finish } from "@litesvm/world.js";
import { Case, U, core, rc, usd, type Seat } from "./empty-kit.js";
const NEW = process.env.NEW_RC!, P0 = 100n * U, abs = (x: bigint) => (x < 0n ? -x : x), ONLY = process.env.PARTS?.split(",");
const part = (n: string, f: () => void) => { if (ONLY && !ONLY.includes(n)) return; const t = Date.now(); try { f(); } catch (e: any) { check(`${n}.runs-to-the-end`, false, String(e?.stack ?? e).slice(0, 900)); } console.log(`TIME ${n} ${((Date.now() - t) / 1000).toFixed(1)} s`); };
const code = (r: any) => (!r ? "none" : r.ok ? "ok" : String(r.code)), size = (c: Case, s: Seat) => c.W.size(c.p, s) as bigint;
const recs = (c: Case) => { const b = c.W.data(c.p.rcfg); return b.readBigUInt64LE(440) + b.readBigUInt64LE(448); };
const eq = (c: Case, k: PublicKey) => { if (c.W.held(k).length) c.W.send(c.W.refreshOf(k)); const f = c.F(k)!; return f.capital + f.totalLockedMm + f.legs.reduce((x: bigint, l: any) => x + l.posPnl, 0n); };
const start = () => { const c = new Case({ pool: 10_000n * U, stakes: [500n * U] }), a = c.sit("a", U, 5_000n), b = c.sit("b", 2_000n * U, 5n * U), d = c.sit("d", 2_000n * U, -3n * U); const r = c.W.send(rc.notice(c.W.rc, { cfg: c.p.rcfg, creator: c.C.publicKey }), [c.C]); if (!r.ok) throw new Error(`notice ${r.code}`); c.W.step(c.p, P0, 2); return { c, W: c.W, l: [a, b, d] }; };
const turns = (c: Case, l: Seat[], n: number, far = 150n) => { const W = c.W; let i = 0; const s0 = W.slot; for (; i < n && recs(c) !== 0n && c.M().status === 0; i++) { const m = W.markOf(c.p) as bigint; W.wait(5); W.all(c.p.src.key, (m * (10_000n + (i % 2 ? far : -far))) / 10_000n); W.under(c.p, l); W.send(W.priceIxs(c.p.l)); W.under(c.p, l); } return { i, slots: W.slot - s0 }; };
const swap = (c: Case) => c.W.program(c.W.rc, NEW, "risk_controller.so");

part("OTHER", () => {
  const { c, W, l } = start(); W.days(7); const t = turns(c, l, 300); check("OTHER.open-after-the-end", l.every((s) => size(c, s) !== 0n) && c.lpOut()?.code === 1036, `${t.i} turns, ${t.slots} slots, op 5 ${code(c.lpOut())}`);
  W.days(3); const t2 = turns(c, l, 300), no = c.lpOut(); check("OTHER.open-three-days-later", l.every((s) => size(c, s) !== 0n) && no?.code === 1036, `${t2.i} turns, op 5 ${code(no)}`);
  const keys: PublicKey[] = [c.p.rcfg, c.p.lp, c.m, ...l.flatMap((s) => [s.pfl, s.seat, rc.deriveTakerRec(W.rc, c.p.rcfg, s.pfl)[0]])], was = keys.map((k) => Buffer.from(W.data(k))), h0 = W.hashes["risk_controller.so"]; swap(c);
  check("OTHER.another-file-the-same-accounts", W.hashes["risk_controller.so"] !== h0 && keys.every((k, i) => was[i].equals(W.data(k))) && rc.lockEnded(W.data(c.p.rcfg), W.ts) === true, `${h0.slice(0, 8)} -> ${W.hashes["risk_controller.so"].slice(0, 8)}`);
  W.wait(5); const m = W.markOf(c.p) as bigint; W.all(c.p.src.key, (m * 9_850n) / 10_000n); const e = l.map((s) => eq(c, s.pfl)), r = W.under(c.p, l), lost = l.map((s, i) => e[i] - eq(c, s.pfl));
  check("OTHER.all-closed-at-the-first-op-22", r.ok && recs(c) === 0n && l.every((s) => size(c, s) === 0n), code(r)); check("OTHER.at-most-one-percent-and-the-fee", lost[1] <= (5n * m * 112n) / 10_000n && lost[2] <= (3n * m * 12n) / 10_000n, `mark ${usd(m)}, source 1.5 % below: long of 5 pays ${usd(lost[1])}, short of 3 ${usd(lost[2])}, seat of 0.005 ${usd(lost[0])}`);
  const b = W.balance(c.lpTok) as bigint, o = c.lpOut(); check("OTHER.the-pool-is-paid-out", !!o?.ok && c.F(c.p.lp)!.capital === 0n && W.conserved(), `${code(o)}, ${usd((W.balance(c.lpTok) as bigint) - b)}`); for (const s of l) check(`OTHER.seat-${l.indexOf(s)}-leaves-with-its-money`, W.takeOut(s, c.F(s.pfl)!.capital).ok);
});
part("EARLY", () => {
  const { c, W, l } = start(); swap(c); W.days(6.9); turns(c, l, 40); W.step(c.p, W.markOf(c.p), 5); W.under(c.p, l); check("EARLY.before-the-end-nobody", l.every((s) => size(c, s) !== 0n)); W.days(0.2); turns(c, l, 100); check("EARLY.after-it-as-today-while-apart", l.every((s) => size(c, s) !== 0n));
  W.days(2.8); turns(c, l, 40); check("EARLY.still-before-three-days", l.every((s) => size(c, s) !== 0n)); W.days(0.2); const t = turns(c, l, 40); check("EARLY.then-at-once", recs(c) === 0n && t.i <= 1, `after ${t.i} turns`); check("EARLY.paid", !!c.lpOut()?.ok);
});
part("BENT", () => {
  for (const far of [-1_000n, 1_000n, -4_000n, 4_000n]) { const { c, W, l } = start(); swap(c); W.days(10.1); W.step(c.p, P0, 2); W.wait(5); const m = W.markOf(c.p) as bigint; W.all(c.p.src.key, (m * (10_000n + far)) / 10_000n); const e = l.map((s) => eq(c, s.pfl)), p0 = eq(c, c.p.lp), r = W.under(c.p, l), lost = l.map((s, i) => e[i] - eq(c, s.pfl));
    const p1 = eq(c, c.p.lp); check(`BENT.${far}`, r.ok && recs(c) === 0n && lost[1] <= (5n * m * 112n) / 10_000n && lost[2] <= (3n * m * 112n) / 10_000n, `long of ${usd(5n * m)} pays ${usd(lost[1])}, short of ${usd(3n * m)} ${usd(lost[2])}, the pool ${usd(p1 - p0)} more`); }
});
part("STOP", () => {
  const { c, W, l } = start(); W.days(7); turns(c, l, 40); check("STOP.open", recs(c) !== 0n); const s0 = W.slot as bigint, cfg = c.p.l.oracleCfg.publicKey, h = W.send(W.haltIx(cfg, true, W.registrar.publicKey), [W.registrar]); let n = 0, wd: any; W.wait(5); W.all(c.p.src.key, P0); const cr = W.send(W.priceIxs(c.p.l));
  for (; n < 2_000; n++) { W.wait(5); W.all(c.p.src.key, (P0 * (n % 2 ? 10_150n : 9_850n)) / 10_000n); if (n % 25 === 0) { wd = W.send(core.startWindDown(W.core, { market: c.m })); if (wd.ok) break; } } check("STOP.the-market-ends", h.ok && !cr.ok && wd?.ok, `stop ${code(h)}, crank ${code(cr)}, wind-down ${code(wd)} after ${W.slot - s0} slots`);
  for (let i = 0; i < 4; i++) for (const k of [...l.map((s) => s.pfl), c.p.lp]) W.send([W.refreshOf(k), core.clearDeadLeg(W.core, { market: c.m, portfolio: k })]); for (const s of l) W.send(rc.syncRec(W.rc, { cfg: c.p.rcfg, takerPortfolio: s.pfl, market: c.m }));
  const o = c.lpOut(); check("STOP.the-pool-is-paid-out", !!o?.ok, `${code(o)}, left ${usd(c.F(c.p.lp)!.capital)}`);
});
/** The price runs by `x` bps while nobody posts; then the robots come back (`honest`: with their own limit of 10 % in 150 slots, 3 % after a pause; else the whole way at once). `how`: what happens at the first post. */
const run = (x: bigint, honest: boolean, how: "waits" | "loser" | "all" | "own" | "own-real") => {
  const c = new Case({ pool: 10_000n * U, stakes: [500n * U] }), W = c.W, up = x > 0n, q = 20n * U, lose = c.sit("lose", 8_000n * U, up ? -q : q), win = c.sit("win", 8_000n * U, up ? q : -q);
  const r0 = W.send(rc.notice(W.rc, { cfg: c.p.rcfg, creator: c.C.publicKey }), [c.C]); if (!r0.ok) throw new Error(`notice ${r0.code}`); W.step(c.p, P0, 2); swap(c); W.days(10.1); W.step(c.p, P0, 2);
  const pool0 = eq(c, c.p.lp), e0 = eq(c, lose.pfl), w0 = eq(c, win.pfl), real = (P0 * (10_000n + x)) / 10_000n; let src = P0, at = W.slot as bigint, first = "", s1 = 0n, m1 = 0n;
  const post = (n: bigint) => { W.wait(n); const age = W.slot - at, room = honest ? (src * (age < 45n ? age : 45n)) / 1_500n : P0 * 10n; src = abs(real - src) <= room ? real : src + (real > src ? room : -room); W.all(c.p.src.key, src); at = W.slot; };
  post(4_400n); m1 = W.markOf(c.p) as bigint; s1 = src;
  const did = how === "loser" ? W.under(c.p, [lose]) : how === "all" ? W.under(c.p, [lose, win]) : how === "own" ? W.exit(lose, src) : how === "own-real" ? W.exit(lose, real) : null; if (did) first = `${code(did)}, loser ${size(c, lose) === 0n ? "out" : "still in"}`;
  const c1 = W.send(W.priceIxs(c.p.l)); let n = 0; for (; n < 400 && abs((W.markOf(c.p) as bigint) - real) * 1_000n > real; n++) { post(8n); W.send(W.priceIxs(c.p.l)); }
  for (let i = 0; i < 6 && recs(c) !== 0n; i++) { post(8n); W.send([W.refreshOf(c.p.lp)]); for (const s of [lose, win]) if (size(c, s) !== 0n) { W.send(W.refreshOf(s.pfl)); W.under(c.p, [s]); } }
  for (let i = 0; i < 3; i++) for (const k of [lose.pfl, win.pfl, c.p.lp]) eq(c, k);
  return { pool: eq(c, c.p.lp) - pool0, lose: eq(c, lose.pfl) - e0, win: eq(c, win.pfl) - w0, open: recs(c), first, d: Number(((s1 - m1) * 10_000n) / m1) / 100, n, crank: code(c1), mark: W.markOf(c.p) as bigint, kept: W.conserved() };
};
for (const x of [500n, 1_000n, 2_500n, 5_000n]) part(`RUN${x}`, () => {
  for (const s of [-1n, 1n]) for (const honest of [true, false]) { const b = run(s * x, honest, "waits"), way = honest ? "robots' own limit" : "the whole way at once"; check(`RUN.${s * x}.${honest ? "limit" : "jump"}.waits`, b.open === 0n && b.kept, `${way}: source ${b.d} % from the mark at the first post; pool ${usd(b.pool)}, loser ${usd(b.lose)}, winner ${usd(b.win)}, mark there after ${b.n} posts`);
    for (const how of ["loser", "all", "own", "own-real"] as const) { const r = run(s * x, honest, how), l = b.pool - r.pool; check(`RUN.${s * x}.${honest ? "limit" : "jump"}.${how}`, r.kept, `${r.first}; pool ${usd(r.pool)}, that is ${usd(l)} less (${(Number(l) / 2e7).toFixed(2)} % of $2,000), loser ${usd(r.lose)}, winner ${usd(r.win)}${r.open ? `, ${r.open} still open` : ""}`); } }
});
finish("end-other");
