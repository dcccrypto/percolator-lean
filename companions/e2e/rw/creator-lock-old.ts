/** Pools and markets that are really made on the launch's files, by ordinary instructions, and then meet the first program update, its five steps in the order of docs/update-1.md (creator-lock-old.sh).
 *  Rows with [R1] failed on the update as the council of 30 Dec saw it (#132 at 0b1033201): there whoever made a pool on a public feed before step 5 could write the lock himself, with an end of his choice.
 *  From the scripts of its seats atk-premark.ts, atk-live.ts and vc-premark.ts. PARTS as in creator-lock.ts. */
import { Keypair, PublicKey } from "@solana/web3.js";
// @ts-ignore a directory chosen by run.sh
import { check, finish, OURS_DIR, packFunding, TOKEN } from "@litesvm/world.js";
// @ts-ignore
import { OrderWorld } from "@litesvm/orderworld.js";
import { Case, U, core, rc, usd } from "./empty-kit.js";

const NC = process.env.NEW_CORE!, NO = process.env.NEW_OURS!, P0 = 100n * U, NEVER = 0xffffffffffffffffn, abs = (x: bigint) => (x < 0n ? -x : x), ONLY = process.env.PARTS?.split(",");
const part = (n: string, f: () => void) => { if (ONLY && !ONLY.includes(n)) return; try { f(); } catch (e: any) { check(`${n}.runs-to-the-end`, false, String(e?.message ?? e).slice(0, 500)); } };
const steps = (W: any): [string, () => void][] => [["1 Core", () => W.program(W.core, NC, "percolator.so")], ["2 InsuranceModule", () => W.program(W.insurance, NC, "insurance_module.so")], ["3 Launcher", () => W.program(W.launcher, NO, "launcher.so")], ["4 FeedRelay", () => W.program(W.relay, NO, "feed_relay.so")], ["5 RiskController", () => W.program(W.rc, NO, "risk_controller.so")]];
const files = (W: any) => Object.entries(W.hashes).map(([k, v]: any) => `${k.replace(".so", "")} ${v.slice(0, 8)}`).join(", ");
/** a report key that is the lock, with this end */
const mark = (end: bigint) => { const b = Buffer.alloc(32); b.writeBigUInt64LE(end, 0); b.writeBigUInt64LE(rc.LOCK_MARK[0], 16); b.writeBigUInt64LE(rc.LOCK_MARK[1], 24); return new PublicKey(b); };
const at200 = (W: any, k: PublicKey) => Buffer.from(W.data(k).subarray(200, 232));
const out = (W: any, p: any, by: Keypair, tok: PublicKey, amount: bigint) => W.send([rc.lpWithdraw(W.rc, { cfg: p.rcfg, percolator: W.core, dex: W.dex, lpPortfolio: p.lp, rcPda: p.rcPda, lpAuth: by.publicKey, destTok: tok, mint: W.mint, vault: W.vault, tokenProgram: TOKEN, market: p.l.market.publicKey, amount })], [by]);
const wallet = (W: any) => { const k = Keypair.generate(); W.lamports(k.publicKey, 1_000_000_000); return k; };
const world = () => new Case({ pool: 1_000n * U, stakes: [] }).W;
const notice = (W: any, p: any, by: Keypair) => W.send(rc.notice(W.rc, { cfg: p.rcfg, creator: by.publicKey }), [by]);
const code = (r: any) => (r.ok ? "ok" : String(r.code));

// ================================================================ a pool on a public feed whose maker wrote the lock into the report key, before the update
part("MARK", () => { // the end never comes, and the money belongs to somebody else: on the council's files $19,000 stayed in for good
  const W = world(), other = wallet(W), tok = W.token(other.publicKey, 0n), sent: string[] = [], patched: string[] = [], send0 = W.send, patch0 = W.patch; console.log(`  made on: ${files(W)}`);
  W.send = (ixs: any, s: any) => { for (const i of [ixs].flat()) sent.push(`${i.programId.toBase58().slice(0, 4)}:${i.data[0]}`); return send0.call(W, ixs, s); }; W.patch = (k: PublicKey, f: any) => { patched.push(k.toBase58()); return patch0.call(W, k, f); };
  const p = W.pyth(20_000n * U, {}, { riskKey: mark(NEVER - 1n), lpAuth: other.publicKey }), C: Keypair = p.l.creator, m: PublicKey = p.l.market.publicKey; W.send = send0; W.patch = patch0;
  check("MARK.instructions-only", !patched.includes(p.rcfg.toBase58()) && !patched.includes(p.lp.toBase58()), sent.join(" ")); check("MARK.the-launch-stores-the-key", at200(W, p.rcfg).equals(mark(NEVER - 1n).toBuffer()) && W.of(m, "maxMoveBps") !== 90n && W.data(p.rcfg)[6] <= 3);
  const s = W.sit(p, 5_000n * U); let bad: string[] = []; const go = (n: string) => { const r = out(W, p, other, tok, 100n * U); if (!r.ok) bad.push(`${n}: ${r.code}`); }; go("before"); for (const [n, up] of steps(W)) { up(); W.wait(1); go(n); }
  check("MARK.its-owner-takes-money-out-after-every-step [R1]", bad.length === 0, bad.join(", ")); console.log(`  now on: ${files(W)}`); check("MARK.no-lock-is-shown", rc.lockOf(W.data(p.rcfg)) === null);
  const a = notice(W, p, C), b = notice(W, p, other); check("MARK.no-notice", a.code === 1058 && !b.ok, `${code(a)}, ${code(b)}`); check("MARK.the-key-is-as-it-was", at200(W, p.rcfg).equals(mark(NEVER - 1n).toBuffer()));
  const o = W.fast(s, { buys: true, qty: 5n * U, ro: false }, { px: P0 }); W.wait(1); W.price(p.l, P0); const c = W.fast(s, { buys: false, qty: 5n * U, ro: true }, { px: P0 }), cap = core.parsePortfolio(W.data(s.pfl)).capital; check("MARK.a-trader-opens-closes-and-leaves", o.ok && c.ok && W.takeOut(s, cap).ok && W.size(p, s) === 0n, `${code(o)}, ${code(c)}`);
  W.wait(Number(W.of(m, "maxStaleness")) + 1); W.must(core.startWindDown(W.core, { market: m })); for (let i = 0; i < 4; i++) { for (const k of [s.pfl, p.lp]) W.send([W.refreshOf(k), core.clearDeadLeg(W.core, { market: m, portfolio: k })]); W.send(core.resolveMarket(W.core, { market: m })); }
  const rest = W.money(p.lp) as bigint, was = W.balance(tok) as bigint, r = out(W, p, other, tok, rest); check("MARK.resolved-and-its-owner-has-everything [R1]", W.of(m, "status") === 2n && r.ok && (W.balance(tok) as bigint) - was === rest && rest > 19_000n * U && W.money(p.lp) === 0n, `${code(r)}, ${usd(rest)}`);
});
part("PLANTED", () => { // an end one hour ahead: on the council's files a stranger closed a healthy seat then, and nobody had given notice
  const W = world(), p = W.pyth(20_000n * U, {}, { riskKey: mark((W.ts as bigint) + 3_600n) }), s = W.sit(p, 5_000n * U), o = W.fast(s, { buys: true, qty: 5n * U, ro: false }, { px: P0 }); if (!o.ok) throw new Error(`opens ${o.code}`); for (const [, up] of steps(W)) up();
  W.wait(1); W.days(1 / 24); W.wait(1); W.price(p.l, P0); const t = W.fast(s, { buys: true, qty: U, ro: false }, { px: P0 }); check("PLANTED.trading-goes-on-after-it [R1]", t.ok, code(t)); const u = W.under(p, [s]); check("PLANTED.nobody-closes-a-healthy-seat [R1]", u.ok && W.size(p, s) === (t.ok ? 6n : 5n) * U, `${code(u)}, size ${W.size(p, s)}`);
  check("PLANTED.no-end", rc.lockEnded(W.data(p.rcfg), W.ts) === false);
});
part("SHOWN", () => { // "never", on terms that drain: on the council's files this pool showed a lock and lost $620.55 in 7 days at a standing price
  const W = world(), p = W.pyth(20_000n * U, { fundingCfg: packFunding({ base: 10_000n, max: 100n }) }, { riskKey: mark(NEVER) }), tok = W.token(p.l.creator.publicKey, 0n); for (const [, up] of steps(W)) up();
  check("SHOWN.no-promise-on-a-pool-that-its-terms-drain", rc.lockOf(W.data(p.rcfg)) === null && rc.parseRiskCfg(W.data(p.rcfg)).riskKey.equals(mark(NEVER))); const r = out(W, p, p.l.creator, tok, 1_000n * U); check("SHOWN.and-none-in-the-program [R1]", r.ok, code(r));
});
part("DIAL", () => { // the byte of LOCK_BIT: nobody but the new InitRisk can write it
  for (const when of ["launch", "new"]) { const W = world(); if (when === "new") for (const [, up] of steps(W)) up(); const got: string[] = [];
    for (const v of [0, 3, 4, 127, 128, 129, 131, 255]) { let c = "ok"; try { const p = W.pyth(20_000n * U, {}, { attMaxTier: v }); if (W.data(p.rcfg)[6] !== v) c = `stores ${W.data(p.rcfg)[6]}`; } catch (e: any) { c = /refused with (\d+)/.exec(String(e.message))?.[1] ?? "?"; } got.push(`${v} ${c}`); }
    check(`DIAL.${when}.a-cap-over-3-is-refused`, got.join() === "0 ok,3 ok,4 1023,127 1023,128 1023,129 1023,131 1023,255 1023", got.join()); }
});

// ================================================================ the pool of a user's market from before
part("USER", () => {
  const c = new Case({ pool: 20_000n * U, stakes: [500n * U], dials: { riskKey: mark(NEVER - 1n), lLaunch: 400n, lev: [400n, 400n, 400n] } }), W = c.W; check("USER.the-launch-stores-no-key", at200(W, c.p.rcfg).equals(Buffer.alloc(32)) && W.data(c.p.rcfg)[6] <= 3);
  for (const [, up] of steps(W)) up(); W.wait(1); const a = c.sit("a", 900n * U, 5n * U); check("USER.no-lock", rc.lockOf(W.data(c.p.rcfg)) === null); const n = notice(W, c.p, c.C); check("USER.no-notice", n.code === 1058, code(n)); W.days(30); W.step(c.p, P0, 2); const o = c.trade("a", U); check("USER.opens-as-ever", o.ok);
  check("USER.op-22-leaves-it", W.under(c.p, [a]).ok && W.size(c.p, a) === 6n * U); c.trade("a", -6n * U, true); const r = c.lpOut(); check("USER.the-creator-takes-it-out-as-ever", !!r?.ok && c.F(c.p.lp)!.capital === 0n, `${r?.code}`);
});
part("CAP", () => { // the bit shares a byte with the cap of the attested tier: the leverage that such a pool offers is the one of before, and the client reads the same cap.
  // The cap counts only while the report is fresh. A locked pool cannot get one (1028), but its loss book stands in the same words: the contracts that the pool is short, in
  // millionths, where the slot of the report was. So the cap counts by chance when that is just under the number of the slot; here the clock is set so.
  const run = (now: boolean, cap: number) => { const W: any = new OrderWorld(); W.fourParts(W.rc); if (now) for (const [, up] of steps(W)) up(); W.clock(5n * U + 50_000n, W.ts); const p = W.user(20_000n * U, {}, { venueMode: 1, attMaxTier: cap, lLaunch: 200n, thr: [1n, 2n, 3n], lev: [300n, 400n, 500n] }), s = W.sit(p, 5_000n * U), T: string[] = [];
    for (let i = 0; i < 5; i++) { const r = W.fast(s, { buys: true, qty: i ? 20n : 5n * U, ro: false }, { px: P0 }); W.wait(3); const d = rc.parseRiskCfg(W.data(p.rcfg)); T.push(`${code(r)}:${d.lastTarget}:${d.ceilX100}`); } return { T: T.join(" "), cap: rc.parseRiskCfg(W.data(p.rcfg)).attMaxTier, bit: W.data(p.rcfg)[6] >> 7 }; };
  const old = [0, 1, 3].map((k) => run(false, k)), now = [0, 1, 3].map((k) => run(true, k)); check("CAP.the-same-leverage-as-before", old.every((x, i) => x.T === now[i].T && x.cap === now[i].cap), `${old.map((x) => x.T).join(" | ")} // ${now.map((x) => x.T).join(" | ")}`);
  check("CAP.the-row-sees-the-cap", new Set(old.map((x) => x.T)).size > 1, old.map((x) => x.T).join(" | ")); check("CAP.only-the-new-pools-have-the-bit", old.every((x) => x.bit === 0) && now.every((x) => x.bit === 1));
});

// ================================================================ a market that lives through the update: positions, a request and fees open at every step
const T = (c: Case, s: any, q: bigint, ro = false) => c.W.fast(s, { buys: q > 0n, qty: abs(q), ro }, { px: c.W.markOf(c.p) });
part("LIVE", () => {
  const c = new Case({ pool: 20_000n * U, stakes: [500n * U, 300n * U, 5_000n], terms: { tradeFeeBps: 50n, fundingCfg: packFunding({ base: 100n, max: 100n }) } }), W = c.W, a = c.sit("a", 1_500n * U, 10n * U), b = c.sit("b", 1_500n * U, -8n * U), x = c.sit("x", 1_500n * U, 5n * U); W.wait(151);
  const s0 = c.stakers[0], n0 = s0.shares() as bigint, recOf = (s: any) => W.data(rc.deriveTakerRec(W.rc, c.p.rcfg, s.pfl)[0]).toString("hex"); W.must(s0.ask(n0), [s0.k]); s0.asked = true; const req = W.data(s0.receipt.publicKey).toString("hex"), rec = recOf(x), bad: string[] = [];
  for (const [n, up] of steps(W)) { up(); W.wait(2); W.step(c.p, P0, 2); [T(c, a, U), T(c, b, -U), T(c, a, -U, true), T(c, b, U, true)].forEach((q, i) => { if (!q.ok) bad.push(`${n}: order ${i} ${q.code}`); }); if ((c.M().rewardAccrued as bigint) > 0n && !c.distribute()) bad.push(`${n}: Distribute`); if (!W.conserved()) bad.push(`${n}: vault`); if (!W.under(c.p, [a, b, x]).ok || W.size(c.p, x) !== 5n * U) bad.push(`${n}: op 22`); }
  check("LIVE.trades-closes-and-payouts-after-each-step", bad.length === 0, bad.join("; ")); check("LIVE.request-and-record-as-they-were", W.data(s0.receipt.publicKey).toString("hex") === req && recOf(x) === rec); check("LIVE.no-lock", rc.lockOf(W.data(c.p.rcfg)) === null);
  W.wait(1_501); const was = W.balance(s0.tok), t = W.send(s0.take(n0), [s0.k]); check("LIVE.the-old-request-pays", t.ok, `${code(t)} ${usd(W.balance(s0.tok) - was)}`); W.step(c.p, P0, 2); const o = [T(c, a, -10n * U, true), T(c, b, 8n * U, true), T(c, x, -5n * U, true)]; check("LIVE.everybody-closes", o.every((r) => r.ok), o.map(code).join());
  for (const n of ["a", "b", "x"]) c.seatOut(n); c.distribute(); const r = c.lpOut(); check("LIVE.the-creator-takes-out-as-before", !!r?.ok && c.F(c.p.lp)!.capital === 0n && W.conserved(), `${r?.code}`);
});
part("BACK", () => { // step 5 is taken back over a locked pool, and comes again: what docs/update-1.md says about it
  const W = world(), rcOf = (dir: string) => { W.program(W.rc, dir, "risk_controller.so"); W.wait(1); }; for (const [, up] of steps(W)) up();
  const p = W.user(20_000n * U), C: Keypair = p.l.creator, tok = W.token(C.publicKey, 0n), was = at200(W, p.rcfg), b6 = W.data(p.rcfg)[6]; check("BACK.locked", out(W, p, C, tok, U).code === 1056 && rc.lockOf(W.data(p.rcfg)) !== null);
  rcOf(OURS_DIR); const a = out(W, p, C, tok, 1_000n * U); check("BACK.the-old-file-opens-it", a.ok, code(a)); const s = W.sit(p, 5_000n * U), o = W.fast(s, { buys: true, qty: 5n * U, ro: false }, { px: P0 }); check("BACK.and-trades", o.ok, code(o)); check("BACK.the-lock-is-still-written-there", at200(W, p.rcfg).equals(was) && W.data(p.rcfg)[6] === b6);
  rcOf(NO); const c = W.fast(s, { buys: false, qty: 5n * U, ro: true }, { px: P0 }), d = out(W, p, C, tok, U); check("BACK.locked-again", c.ok && d.code === 1056, `${code(c)}, ${code(d)}`); const n = notice(W, p, C); W.days(7.01); W.wait(1); const e = out(W, p, C, tok, 18_000n * U); check("BACK.notice-and-the-end-as-ever", n.ok && e.ok, `${code(n)}, ${code(e)}`);
});
part("RESOLVED", () => { // resolved with fees before step 1: nobody pays out until step 3, and then the stakers have their part
  const c = new Case({ pool: 20_000n * U, stakes: [500n * U], terms: { tradeFeeBps: 50n } }), W = c.W; c.sit("a", 1_500n * U, 10n * U); c.trade("a", -10n * U, true); W.wait(151); c.dead(); W.must(core.resolveMarket(W.core, { market: c.m })); const f = c.M().rewardAccrued as bigint, had = c.M().buffer as bigint;
  for (const [, up] of steps(W).slice(0, 3)) up(); check("RESOLVED.after-step-3-the-stakers-get-it", f > 0n && c.distribute() && (c.M().buffer as bigint) - had === (f * 1600n) / 10_000n, usd((c.M().buffer as bigint) - had));
});
finish("creator-lock-old");
