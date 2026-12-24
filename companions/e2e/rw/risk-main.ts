/**
 * RiskController on the rewritten Core: the pool's rules. Ported from e2e/v8/risk-main-v8.ts (same row names) and the RC / LM / NC / TL /
 * A5 / N / M books of e2e/risk-exits-e2e.ts. Every section has its own market and pool.
 */
import { Keypair, SystemProgram } from "@solana/web3.js";
import { buildTrade } from "../../client/risk-exit.js";
import { World, U, check, equal, lands, refused, report, type Mkt, type Pool, type User } from "./world.js";
import { E, fx, go, closeAll, sync, crank, lpWithdraw, state, sumsMatch, books, section, core, rc } from "./risk-kit.js";

const D: Partial<rc.Dials> = { utilMaxBps: 200n, lLaunch: 200n, lev: [500n, 1000n, 2000n], epochSlots: 12n };
const T = { maxMoveBps: 20n };
const w = new World();
const users: User[] = []; const user = (m: bigint, x = 0n) => { const u = w.user(m, x); users.push(u); return u; };
const inForce = (c: rc.RiskCfg) => (c.ceilX100 < c.lastTarget ? c.ceilX100 : c.lastTarget);
const climb = (p: Pool) => { for (let i = 0; i < 40; i++) { const c = w.cfg(p); if (i && c.ceilX100 >= c.lastTarget) return; w.wait(c.epochSlots + 1n); crank(w, p); } };

await section("I0", () => {
  const m = w.market(T); const bad = (id: string, o: Partial<rc.Dials>, x: Parameters<World["initPool"]>[2] = {}, code: number = E.badParams) => { const t = w.initPool(m, { ...D, ...o }, x); refused(`I0.${id}`, w.send(t.ixs, t.signers), code); };
  bad("launch-above-core-ceiling", { lLaunch: 2500n }); bad("fee-exceeds-exec-clamp", { spreadBps: 60n, utilMaxBps: 200n }); bad("tier-table-not-monotone", { lev: [500n, 400n, 2000n] });
  bad("pda-of-another-cfg", {}, { pda: rc.deriveRcPda(w.rc, Keypair.generate().publicKey)[0] }, E.badPda);
  bad("pad-below-20pct", { padBps: 1999n }); bad("pad-above-max", { padBps: 5001n }); bad("lp-auth-zero", { lpAuth: SystemProgram.programId });
  bad("spread-below-two-fees", { spreadBps: 19n }); bad("lambda-not-tied-to-im", { lambdaBps: 100_001n });
  const m5 = w.market({ ...T, imBps: 2000n, mmBps: 1000n }); { const t = w.initPool(m5, { ...D, lambdaBps: 100_000n, lLaunch: 200n, lev: [300n, 400n, 500n] }); refused("TL1.init-lambda-tied-to-im", w.send(t.ixs, t.signers), E.badParams); }
  { const t = w.initPool(m, D); w.must([t.ixs[3]], [t.signers[0]]); t.ixs[4].keys[5].isSigner = false; const r = w.send([...t.ixs.slice(0, 3), t.ixs[4]], [t.signers[1]]); check("I0.lp-must-sign", !r.ok && !w.has(t.pool.cfg), r.ok ? "LANDED" : `refused ${r.code ?? r.err.slice(0, 80)}`); } // the account stands already, somebody else binds it
  { const t = w.initPool(m, D); refused("I0.stranger", w.send((() => { const k = Keypair.generate(); w.sol(k.publicKey); const s = w.initPool(m, D, { payer: k }); t.signers = s.signers; return s.ixs; })(), t.signers), E.notAuthority); }
  const p = w.pool(m, 0n, D), c = w.cfg(p), f = w.P(p.lpPortfolio);
  check("I1.init-birth", f.owner.equals(p.rcPda) && c.lpPortfolio.equals(p.lpPortfolio) && c.market.equals(m.key) && c.lTier === 2000n && c.ceilX100 === 200n && c.padBps === rc.PAD_DEFAULT && c.version === rc.RC_CFG_VERSION && c.bufferSeen === 0n && c.marketId === m.id);
  refused("I1.no-second-init", (() => { const t = w.initPool(m, D); return w.send(t.ixs, t.signers); })(), "AlreadyInitialized");
  let foreign = false; try { rc.assertCfgBound(c, { percolator: w.rc, dex: w.dex, market: m.key, marketId: m.id }); } catch { foreign = true; }
  rc.assertCfgBound(c, { percolator: w.core, dex: w.dex, market: m.key, marketId: m.id }); check("I1.client-checks-core-binding", foreign);
});

await section("LIMIT", async () => { // the client never leaves an opening order without a limit unless the caller says so
  const m = w.market(T), p = w.pool(m, 10_000n * U, D), u = user(1000n * U), a = { ...p, takerPortfolio: u.pfl, takerOwner: u.key, buys: true, qty: U };
  const built = async (o: object) => { try { return w.send(await buildTrade(w.conn, { ...a, ...o }), [u.kp], u.kp); } catch (e) { return String((e as Error).message); } };
  for (const [id, o] of [["omitted", {}], ["zero", { limitPx: 0n }]] as const) { const r = await built(o); check(`L1.open-${id}-is-not-built`, typeof r === "string" && /limitPx/.test(r), typeof r === "string" ? r : r.ok ? "LANDED" : `sent, ${r.code}`); }
  const r2 = await built({ limitPx: rc.NO_LIMIT }); check("L2.no-limit-said", typeof r2 !== "string" && r2.ok, typeof r2 === "string" ? r2 : `${r2.code}`);
  const r3 = await built({ buys: false, reduceOnly: true }); check("L3.reduce-only-needs-none", typeof r3 !== "string" && r3.ok && !w.leg(u.pfl, m), typeof r3 === "string" ? r3 : `${r3.code}`);
});

await section("MAIN", () => {
  const m = w.market(T), p = w.pool(m, 10_000n * U, D), st = () => state(w, p, m), mine: User[] = []; const mk = (x: bigint) => { const u = user(x); mine.push(u); return u; };
  equal("D1.lp-deposit-permissionless", w.eq(p.lpPortfolio), 10_000n * U);
  const alice = mk(1000n * U), bob = mk(1000n * U);
  lands("A1.small-open", go(w, p, m, alice, true, 5n * U));
  refused("A1.limit-price", go(w, p, m, alice, true, U, { limitPx: 100n * U }), E.limitPrice);
  const L0 = inForce(w.cfg(p)), qA = (1000n * U * L0 * 115n) / 10_000n / 100n;
  refused("A2.leverage-cap-refuses", go(w, p, m, bob, true, qA), E.leverage);
  { const a = user(1000n * U), b = user(1000n * U); lands("A2b.core-envelope-same-order-p2p", w.p2p(m, a, b, qA)); }
  crank(w, p); const k1 = w.cfg(p); crank(w, p); const k2 = w.cfg(p);
  check("K0.no-rise-within-epoch", k2.ceilX100 === k1.ceilX100 && k1.ceilX100 < k1.lastTarget, `ceiling ${k2.ceilX100}, target ${k2.lastTarget}`);
  w.wait(k2.epochSlots + 1n); crank(w, p); const k3 = w.cfg(p);
  check("K1.rise-one-step-per-epoch", k2.ceilX100 + 100n <= k3.lastTarget && k3.ceilX100 === k2.ceilX100 + 100n, `${k2.ceilX100} -> ${k3.ceilX100}`);
  lands("A3.same-order-lands-after-update", go(w, p, m, bob, true, qA));
  climb(p); { const c = w.cfg(p); w.wait(c.epochSlots + 1n); crank(w, p); check("K2.never-past-target", c.ceilX100 === 500n && w.cfg(p).ceilX100 === 500n && c.lastTarget === 500n, `ceiling ${c.ceilX100}`); }
  const whale = mk(200_000n * U), erin = mk(1000n * U);
  let s = st(); refused("B1.capacity-full", go(w, p, m, whale, true, s.N - s.uL + 5n * U), E.capacityFull);
  const qB = (s.N * 85n) / 100n - s.uL, eq0 = s.C, uf = rc.utilFee(s.uL + qB, s.N, s.c.kinkBps, s.c.utilMaxBps), px = (s.mark * (10_000n + s.c.spreadBps + uf) + 9_999n) / 10_000n;
  lands("B2.crowd-open-at-85pct", go(w, p, m, whale, true, qB));
  { const got = (qB * (px - s.mark)) / U, fee = (((qB * s.mark + U - 1n) / U) * 10n + 9_999n) / 10_000n, d = st().C - eq0;
    check("U1.util-fee-paid-to-lp", uf > 0n && d >= got - fee - 1n && d <= got - fee + 1n, `LP +${d}, spread and crowd fee ${got} - its Core fee ${fee} (crowd ${uf} bps)`); }
  s = st(); const qE = s.N - s.uL;
  refused("B3.kinked-imr-refuses", go(w, p, m, erin, true, qE), E.leverage); lands("B4.thin-side-open-pays-base", go(w, p, m, erin, false, qE));
  s = st(); const qN = s.N - s.uL + 5n * U; refused("N0.over-capacity", go(w, p, m, whale, true, qN), E.capacityFull);
  w.deposit(p.lpPortfolio, 20_000n * U); lands("N1.lp-deposit-raises-capacity", go(w, p, m, whale, true, qN));
  const rep = (l: bigint, n: bigint, k = p.riskKey) => w.send([rc.report(w.rc, { cfg: p.cfg, riskKey: k.publicKey, lCapX100: l, nMultBps: n, attestedDepth: 0n })], [k]);
  refused("L0.report-needs-risk-key", rep(0n, 5000n, Keypair.generate()), E.unauthorized); refused("L0.report-range", rep(0n, 10_001n), E.badParams);
  lands("L0.report", rep(0n, 1000n)); refused("L1.report-cuts-capacity", go(w, p, m, whale, true, 5n * U), E.capacityFull);
  lands("G1.reduce-never-gated", go(w, p, m, alice, false, 5n * U));
  rep(250n, 10_000n); const e2 = mk(1000n * U); refused("L2.report-caps-leverage", go(w, p, m, e2, false, 30n * U), E.leverage);
  rep(0n, 10_000n); lands("L3.cleared-report-same-order-lands", go(w, p, m, e2, false, 30n * U));
  const sd = (lev: [bigint, bigint, bigint], k = p.riskAuth, pad?: bigint, lp = false) => w.send([rc.setDials(w.rc, { cfg: p.cfg, riskAuth: k.publicKey, market: m.key, lambdaBps: 10_000n, kinkBps: 5000n, utilMaxBps: 200n, thr: [5000n * U, 20_000n * U, 100_000n * U], lev, padBps: pad, lpPortfolio: lp ? p.lpPortfolio : undefined })], [k]);
  refused("D2.dials-need-risk-authority", sd([300n, 300n, 300n], Keypair.generate()), E.unauthorized); refused("D2.dials-validated", sd([300n, 3000n, 3000n]), E.badParams); refused("D2.pad-below-20pct", sd([500n, 1000n, 2000n], p.riskAuth, 1999n), E.badParams);
  lands("D3.lower-table", sd([300n, 300n, 300n])); crank(w, p); check("D3.lower-table-falls-at-once", w.cfg(p).ceilX100 === 300n && w.cfg(p).lastTarget === 300n);
  rep(200n, 10_000n); lands("G2.reduce-under-tightened-leverage", go(w, p, m, bob, false, 5n * U)); refused("G3.flip-under-tightened-leverage", go(w, p, m, bob, false, 60n * U), E.leverage); rep(0n, 10_000n);
  refused("W0.withdraw-needs-lp-authority", lpWithdraw(w, p, U, { auth: Keypair.generate() }), E.unauthorized); refused("W1.records-open", lpWithdraw(w, p, 100n * U), E.recordsOpen); equal("W2.withdraw-arrived", w.tokens(p.lpTok), 0n);
  { const eve = user(1000n * U); refused("S1.lp-only-through-rc", w.send([core.trade(w.core, { dex: w.dex, buyerPortfolio: eve.pfl, sellerPortfolio: p.lpPortfolio, buyer: eve.key, seller: w.admin.publicKey, orders: [{ market: m.key, qty: U }] })], [eve.kp, w.admin]), "IllegalOwner"); }
  refused("P1.raise-pad-without-lp", sd([300n, 300n, 300n], p.riskAuth, 5000n), E.lpLock);
  lands("P2.raise-pad-covered", sd([300n, 300n, 300n], p.riskAuth, 2100n, true)); refused("P3.lower-pad-while-records-open", sd([300n, 300n, 300n], p.riskAuth, 2000n), E.recordsOpen);
  { const m4 = w.market(T), p4 = w.pool(m4, 1000n * U, { ...D, lambdaBps: 100_000n }), t4 = user(5000n * U), pad = (padBps: bigint) => w.send([rc.setDials(w.rc, { cfg: p4.cfg, riskAuth: p4.riskAuth.publicKey, market: m4.key, lambdaBps: 100_000n, kinkBps: 5000n, utilMaxBps: 200n, thr: [5000n * U, 20_000n * U, 100_000n * U], lev: [300n, 300n, 300n], padBps, lpPortfolio: p4.lpPortfolio })], [p4.riskAuth]);
    lands("P4.open-2.5x-of-the-LP", go(w, p4, m4, t4, true, 25n * U)); refused("P4.raise-pad-uncovered", pad(5000n), E.lpLock); lands("P4.raise-pad-that-is-covered", pad(2500n)); }
  s = st(); check("I2.capacity-invariant", s.lp.eff <= s.N && s.uL <= s.N && s.uS <= s.N && s.W <= s.N, `LP ${fx(s.lp.eff)}, W ${fx(s.W)}, N ${fx(s.N)}`);
  const sm = sumsMatch(w, p, mine); check("I3.rc-aggregates-match-records", sm === null, sm ?? "");
  for (const u of mine) if (w.leg(u.pfl, m)) lands(`Z.close-all`, closeAll(w, p, m, u)); lands("Z.lp-takes-out", lpWithdraw(w, p, 1000n * U)); books("MAIN", w);
});

await section("Y", () => {
  const m = w.market(T), m2 = w.market(T), p = w.pool(m, 10_000n * U, { ...D, minAgeSlots: 1_000_000_000n }), q = w.pool(m2, 10_000n * U, D), y = user(1000n * U);
  refused("Y1.age-gate", go(w, p, m, y, true, U), E.tooYoung); refused("Y2.cfg-market-binding", go(w, { ...q, market: m.key }, m, y, true, U), E.bindMismatch);
});

await section("X", () => {
  const book = () => { const m = w.market(T); return { m, p: w.pool(m, 10_000n * U, D) }; };
  { const { m, p } = book(), N = state(w, p, m).N, q = 3n * N, a = user(2000n * U), b = user(2000n * U);
    refused("X1.rc-open-3N-refused", go(w, p, m, a, true, q), 107); lands("X2.p2p-open", w.p2p(m, a, b, q)); lands("X3.lp-withdraw-not-locked-by-p2p", lpWithdraw(w, p, U));
    refused("X4.close-into-lp-past-N-refused", go(w, p, m, b, true, q), E.lpCapacity); check("X5.lp-within-N-after-attack", state(w, p, m).lp.eff === 0n); }
  { const { m, p } = book(), N = state(w, p, m).N, q = 3n * N, qIn = (N * 60n) / 100n, a = user(2000n * U), b = user(2000n * U), al = user(5000n * U);
    lands("X6a.rc-open", go(w, p, m, al, true, qIn)); lands("X2b.p2p-open", w.p2p(m, a, b, q));
    refused("X4b.handoff-growing-W-refused-within-N", go(w, p, m, b, true, qIn / 2n), E.lpCapacity); refused("X6b.p2p-leveraged-taker-add-gated", go(w, p, m, a, true, U), E.capacityFull);
    lands("X6.handoff-not-growing-W-lands", go(w, p, m, a, false, qIn)); refused("X6c.handoff-beyond-refused", go(w, p, m, a, false, U), E.lpCapacity);
    lands("X7.rc-user-exit-after-handoff", go(w, p, m, al, false, qIn)); const x = state(w, p, m);
    refused("X7b.lp-withdraw-locked-by-own-exposure", lpWithdraw(w, p, x.C - (x.lp.eff * x.mark) / U + 10n * U), E.oiLock); lands("X7c.lp-withdraw-within-own-exposure", lpWithdraw(w, p, 100n * U)); }
  books("X", w);
});

await section("LOW", () => { // tiny price, huge capacity: no overflow, and the price stays inside Core's band
  const m = w.market(T, 270n), p = w.pool(m, 200_000n * U, { ...D, lambdaBps: 100_000n }), s = state(w, p, m), a = user(100n * U), b = user(100n * U), c = user(100n * U), q = 1_000_000n * U;
  check("Z0.pre", s.N * 5000n > 1n << 64n); lands("Z1.p2p-open-low-mark", w.p2p(m, a, b, q)); lands("Z3.open-at-low-mark-lands", go(w, p, m, c, true, q / 10n)); lands("Z2.handoff-at-low-mark-lands", go(w, p, m, a, false, q / 10n));
  refused("Z2b.handoff-growing-W-refused", go(w, p, m, b, true, q), E.lpCapacity); lands("Z5.close-at-low-mark-lands", go(w, p, m, c, false, q / 10n)); check("Z4.lp-within-N", state(w, p, m).lp.eff <= state(w, p, m).N);
  const m27 = w.market({ ...T, mmBps: 128n }, 27n), p27 = w.pool(m27, 10_000n * U, { ...D, utilMaxBps: 100n }), t1 = user(1000n * U), t2 = user(1000n * U);
  lands("LM1.open-long-at-mark-27", go(w, p27, m27, t1, true, 1000n * U)); lands("LM2.open-short-at-mark-27", go(w, p27, m27, t2, false, 1000n * U));
  const mb = w.market(T), pb = w.pool(mb, 2_000_000_000_000n * U, { ...D, lambdaBps: 100_000n }), t = user(1000n * U); lands("NC1.fill-with-huge-capital", go(w, pb, mb, t, true, U)); books("LOW", w);
});

await section("RC", () => { // records
  const m = w.market(T), p = w.pool(m, 10_000n * U, D), [al, bo, ca, da, ev, fr, kA, kB] = Array.from({ length: 8 }, () => user(20_000n * U)), all = [al, bo, ca, da, ev, fr];
  const units = (u: User) => w.rec(p, u)?.mag ?? 0n;
  lands("RC1.first-fill-creates-record", go(w, p, m, al, true, 10n * U)); check("RC1b.record", units(al) === 10n * U && w.rec(p, al)!.isLong && w.cfg(p).rcLong === 10n * U);
  refused("RC2.foreign-record-refused", go(w, p, m, bo, false, U, { edit: (ix) => { ix.keys[8].pubkey = w.recKey(p, al); } }), E.recMismatch);
  lands("RC3.p2p-transfer", w.p2p(m, bo, al, 10n * U)); lands("RC4.sync-by-anyone", sync(w, p, al)); check("RC4b.stale-record-cleared", units(al) === 0n && w.cfg(p).rcLong === 0n);
  lands("RC5.transferee-handoff-shrinking-W", go(w, p, m, bo, false, 10n * U)); check("RC5a", w.units(p.lpPortfolio, m) === 0n);
  lands("RC5b.transferee-rc-open", go(w, p, m, bo, false, U)); lands("RC5c.transferee-covered-exit", go(w, p, m, bo, true, U)); equal("RC5d.record", units(bo), 0n);
  lands("RC6a.p2p-pair", w.p2p(m, kA, kB, U)); const qc = (state(w, p, m).N * 60n) / 100n; lands("RC6.carol-opens-60pct", go(w, p, m, ca, true, qc)); lands("RC6b.carol-p2p-to-dave", w.p2p(m, da, ca, qc)); lands("RC6c.dave-handoff", go(w, p, m, da, false, qc));
  refused("RC7.stale-record-locks-withdraw", lpWithdraw(w, p, 100n * U), E.recordsOpen); lands("RC7b.sync-carol", sync(w, p, ca)); lands("RC7c.withdraw-after-sync", lpWithdraw(w, p, 100n * U));
  const k = w.recKey(p, ev); w.must([SystemProgram.transfer({ fromPubkey: w.payer.publicKey, toPubkey: k, lamports: 1_000_000 })]);
  refused("RC8.prefunded-record-trade", go(w, p, m, ev, true, U, { noRecord: true }), E.recMismatch); const init = (u: User) => rc.initRec(w.rc, { cfg: p.cfg, payer: w.payer.publicKey, takerPortfolio: u.pfl });
  lands("RC8b.initrec-allocate", w.send([SystemProgram.transfer({ fromPubkey: w.payer.publicKey, toPubkey: k, lamports: Number(rc.REC_RENT) }), init(ev)])); lands("RC8c.initrec-assign", w.send([init(ev)])); lands("RC8d.trade-after-initrec", go(w, p, m, ev, true, U)); equal("RC8e.record", units(ev), U);
  lands("RC9.initrec-fresh", w.send([init(fr)])); lands("RC9b.trade", go(w, p, m, fr, false, U)); const sm = sumsMatch(w, p, all); check("RC10.aggregates-match-records", sm === null, sm ?? ""); books("RC", w);
});

await section("STRESS", () => { // the leverage ratchet's bad-debt signal, now the market's buffer
  const m = w.market(T), p = w.pool(m, 200_000n * U, D); w.fundPot(m, "buffer", 1000n * U); climb(p); const c0 = w.cfg(p); check("ST0.top-tier", c0.ceilX100 === 2000n && c0.bufferSeen === 1000n * U, `ceiling ${c0.ceilX100}, buffer seen ${c0.bufferSeen}`);
  const a = user(560n * U), b = user(100_000n * U); w.must([]); lands("ST1.p2p-at-20x", w.p2p(m, a, b, 100n * U)); w.price(m, 94n * U); w.refresh(b.pfl);
  lands("ST2.core-closes-the-broke-one", w.liquidate(a.pfl)); const fell = 1000n * U - w.M(m).buffer; check("ST3.buffer-paid", fell > 0n && w.M(m).status === 0, `buffer fell by ${fell}`);
  w.wait(1n); lands("ST4.crank", crank(w, p)); const c1 = w.cfg(p); check("ST5.target-falls-at-once", c1.lastTarget < c0.lastTarget && c1.ceilX100 === c1.lastTarget && c1.badDebtSlot > 0n, `target ${c0.lastTarget} -> ${c1.lastTarget}`);
  climb(p); equal("ST6.a-cut-side-keeps-the-ceiling-down", w.cfg(p).ceilX100, c1.ceilX100); lands("ST7.the-worthless-short-is-cleared", w.send([w.refreshIx(b.pfl), core.clearDeadLeg(w.core, { market: m.key, portfolio: b.pfl })]));
  climb(p); equal("ST8.recovers", w.cfg(p).ceilX100, 2000n); books("STRESS", w);
});
report();
