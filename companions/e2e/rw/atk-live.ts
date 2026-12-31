/** Attacker seat: a market that is made and traded on the launch's files; the five programs are replaced one by one, in the order of update-1.md, with positions, a wish, a request and fees open. */
import { Keypair } from "@solana/web3.js";
// @ts-ignore
import { check, finish, packFunding, TOKEN } from "@litesvm/world.js";
import { Case, U, core, rc, usd } from "./empty-kit.js";
const NC = process.env.NEW_CORE!, NO = process.env.NEW_OURS!, P0 = 100n * U, abs = (x: bigint) => (x < 0n ? -x : x);
const go = (id: string, f: () => void) => { try { f(); } catch (e: any) { check(id + ".runs", false, String(e?.message ?? e).slice(0, 500)); } };
const steps = (W: any): [string, () => void][] => [["1 Core", () => W.program(W.core, NC, "percolator.so")], ["2 InsuranceModule", () => W.program(W.insurance, NC, "insurance_module.so")], ["3 Launcher", () => W.program(W.launcher, NO, "launcher.so")], ["4 FeedRelay", () => W.program(W.relay, NO, "feed_relay.so")], ["5 RiskController", () => W.program(W.rc, NO, "risk_controller.so")]];
const T = (c: Case, s: any, q: bigint, ro = false) => c.W.fast(s, { buys: q > 0n, qty: abs(q), ro }, { px: c.W.markOf(c.p) });
go("LIVE", () => {
  const c = new Case({ pool: 20_000n * U, stakes: [500n * U, 300n * U, 5_000n], terms: { tradeFeeBps: 50n, fundingCfg: packFunding({ base: 100n, max: 100n }) } }), W = c.W; console.log("  made on", Object.entries(W.hashes).map(([a, b]) => `${a} ${String(b).slice(0, 8)}`).join(", "));
  const a = c.sit("a", 1_500n * U, 10n * U), b = c.sit("b", 1_500n * U, -8n * U), x = c.sit("x", 1_500n * U, 5n * U); W.wait(151);
  const s0 = c.stakers[0], n0 = s0.shares() as bigint; W.must(s0.ask(n0), [s0.k]); s0.asked = true; const req = W.data(s0.receipt.publicKey).toString("hex"), rec = [a, b, x].map((s) => W.data(rc.deriveTakerRec(W.rc, c.p.rcfg, s.pfl)[0]).toString("hex")), cfg = W.data(c.p.rcfg).toString("hex");
  let bad: string[] = [];
  for (const [n, up] of steps(W)) { up(); W.wait(2); W.step(c.p, P0, 2); const r = [T(c, a, U), T(c, b, -U), T(c, a, -U, true), T(c, b, U, true)]; r.forEach((q, i) => { if (!q.ok) bad.push(`${n}: order ${i} ${q.code}`); }); const f = c.M().rewardAccrued as bigint; if (f > 0n && !c.distribute()) bad.push(`${n}: Distribute`); if (!W.conserved()) bad.push(`${n}: vault`); if (!W.under(c.p, [a, b, x]).ok || W.size(c.p, x) !== 5n * U) bad.push(`${n}: op 22`); }
  check("LIVE.trades-closes-and-payouts-after-each-step", bad.length === 0, bad.join("; ")); void cfg;
  check("LIVE.request-as-it-was", W.data(s0.receipt.publicKey).toString("hex") === req); check("LIVE.idle-record-as-it-was", W.data(rc.deriveTakerRec(W.rc, c.p.rcfg, x.pfl)[0]).toString("hex") === rec[2]);
  check("LIVE.old-pool-has-no-lock", rc.lockOf(W.data(c.p.rcfg)) === null); W.wait(1_501); const was = W.balance(s0.tok); const t = W.send(s0.take(n0), [s0.k]); check("LIVE.old-request-pays", t.ok, `${t.code} ${usd(W.balance(s0.tok) - was)}`);
  W.step(c.p, P0, 2); const o = [T(c, a, -10n * U, true), T(c, b, 8n * U, true), T(c, x, -5n * U, true)]; check("LIVE.everybody-closes", o.every((r) => r.ok), o.map((r) => r.code).join()); for (const n of ["a", "b", "x"]) c.seatOut(n); c.distribute(); const r = c.lpOut(); check("LIVE.creator-takes-out-as-before", !!r?.ok && c.F(c.p.lp)!.capital === 0n, `${r?.code}`); check("LIVE.conserved", W.conserved());
});
go("RESOLVED", () => { // resolved with fees before step 1; nobody pays out until step 3
  const c = new Case({ pool: 20_000n * U, stakes: [500n * U], terms: { tradeFeeBps: 50n } }), W = c.W; c.sit("a", 1_500n * U, 10n * U); c.trade("a", -10n * U, true); W.wait(151); c.dead(); W.must(core.resolveMarket(W.core, { market: c.m })); const f = c.M().rewardAccrued as bigint, had = c.M().buffer as bigint; const out: string[] = [];
  for (const [n, up] of steps(W).slice(0, 3)) { up(); out.push(n); } check("RESOLVED.after-step-3-the-stakers-get-it", c.distribute() && (c.M().buffer as bigint) - had === (f * 1600n) / 10_000n, usd((c.M().buffer as bigint) - had));
});
go("FEES", () => { // a high trade fee, the least spread that the dials allow, the price stands still: does the pool pay the creator through the fees?
  for (const [fee, spread, q] of [[300n, 600n, 5n * U], [300n, 600n, 1n], [50n, 100n, 37n]] as bigint[][]) { const c = new Case({ pool: 10_000n * U, stakes: [], terms: { tradeFeeBps: fee, imBps: 5_000n, mmBps: 1_000n }, dials: { spreadBps: spread, lLaunch: 200n, lev: [200n, 200n, 200n] } }), W = c.W, a = c.sit("a", 3_000n * U), b = c.sit("b", 3_000n * U), was = W.money(c.p.lp) as bigint; let n = 0, no: any[] = [];
    for (let i = 0; i < 6; i++) for (const [s, k, ro] of [[a, q, false], [b, -q, false], [a, -q, true], [b, q, true]] as any[]) { const r = T(c, s, k, ro); if (r.ok) n++; else no.push(r.code); } const now = W.money(c.p.lp) as bigint; check(`FEES.fee ${fee} spread ${spread} qty ${q}: the pool does not lose`, n === 24 && now >= was - (q < 1000n ? 24n : 0n), `${n} fills ${no.slice(0, 3)}, the pool ${now - was} atoms, fees ${c.M().rewardAccrued}`); }
});
finish("atk-live");
