/**
 * LongTailVault on the rewritten Core and RiskController v9. Ported by meaning from e2e/ltv-e2e.ts, ltv-findings{,2,3,4}-e2e.ts,
 * ltv-selfattack*-e2e.ts and e2e/v8/ltv-rcv8{,-close,-edge}-e2e.ts (row families named at each section). Gone with their subject: the exit
 * lane, the RC's extra accounts, vaults written by older programs.
 */
import fs from "node:fs";
import path from "node:path";
import { Keypair, SystemProgram } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID } from "@solana/spl-token";
import { World, U, check, equal, lands, refused, report, type Sent } from "./world.js";
import { E, fx, go, closeAll, sync, sumsMatch, books, section, core, rc } from "./risk-kit.js";
import { Ltv, LE, ltv, type VaultOpt, type Vault } from "./ltv-kit.js";

const w = new World(), L = new Ltv(w), D: Partial<rc.Dials> = { utilMaxBps: 100n, lLaunch: 2000n, lev: [2000n, 2000n, 2000n] };
const no = (id: string, r: Sent) => check(id, !r.ok, r.ok ? "LANDED" : `refused ${r.code ?? r.err.slice(0, 90)}`);
const user = (m: bigint) => w.user(m);

await section("PINS", () => { // P2-P4, O1, O2, S0-S5, V1, V2, D1, K7-K9, RL1, RL2, L1, L2
  lands("PI0.vault", L.init(L.prepare()));
  const bad = (id: string, code: number | string, o: VaultOpt, f?: (t: ReturnType<Ltv["prepare"]>) => void) => { const t = L.prepare(o); f?.(t); refused(id, L.init(t), code); };
  const rel = (id: string, code: number, relay: NonNullable<VaultOpt["relay"]>) => bad(`PI1.${id}`, code, { relay });
  const other = Keypair.generate().publicKey;
  rel("self-owned-source", LE.badSource, { owner: other }); rel("zero-source-owner", LE.badSource, { owner: SystemProgram.programId }); rel("switchboard", LE.badSource, { type: 3 }); rel("chainlink", LE.badSource, { type: 2 }); rel("old-relay-version", LE.badRelayVer, { version: 2 });
  rel("foreign-guardian", LE.badGuardian, { guardian: other }); rel("source-age-61s", LE.badTerms, { age: 61n }); rel("source-age-0", LE.badTerms, { age: 0n }); rel("confidence-201", LE.badTerms, { conf: 201n }); rel("no-smoothing", LE.badOracle, { alpha: 0n }); rel("too-little-smoothing", LE.badOracle, { alpha: 5001n });
  rel("mode-0", LE.badOracle, { mode: 0 }); rel("another-market", LE.badOracle, { market: other }); rel("another-market-number", LE.badOracle, { marketId: 77n }); rel("another-core", LE.badOracle, { core: other }); rel("another-relay-program", LE.badOracle, { prog: w.rc }); rel("wrong-size", LE.badOracle, { size: 360 }); rel("wrong-magic", LE.badOracle, { magic: 1 });
  { const t = L.prepare(); refused("PI2.market-priced-by-a-key", w.send(t.ixs, [t.v.creator], t.v.creator), LE.badOracle); }
  bad("PI3.foreign-dial-authority", LE.badDialAuth, { dials: { riskAuth: other } }); bad("PI4.allow-outside", LE.noExitLane, { allowOutside: true });
  bad("PI5.cooldown-short", LE.badParams, { cooldown: 149n }); bad("PI5.floor-low", LE.badParams, { floorBps: 999n }); bad("PI5.floor-high", LE.badParams, { floorBps: 10_001n }); bad("PI5.min-junior-0", LE.badParams, { minJunior: 0n });
  bad("PI12.rc-pays-somebody-else", LE.bindMismatch, { lpAuth: other });
  for (const ver of [6, 8]) { const t = L.prepare(), d = w.data(t.v.p.cfg); d[7] = ver; w.put(t.v.p.cfg, w.rc, d); refused(`PI6.rc-version-${ver}`, L.init(t), LE.rcVersion); }
  { const t = L.prepare(); w.put(t.v.p.cfg, w.rc, w.data(t.v.p.cfg).subarray(0, 448)); no("PI6.rc-cfg-short", L.init(t)); }
  // every account swapped for one of another vault
  const a = L.prepare(), b = L.prepare(), names = ["cfg", "juniorOwner", "core", "dex", "market", "lp", "rcProgram", "rcCfg", "ltvPda", "root", "relayCfg"], subs = [b.v.cfg, b.v.creator.publicKey, w.rc, b.v.m.key, b.v.m.key, b.v.p.lpPortfolio, w.core, b.v.p.cfg, b.v.pda, b.v.cfg, b.v.relayCfg];
  for (let i = 0; i < 11; i++) { const ixs = L.initIxs(a.v); ixs[3].keys[i].pubkey = subs[i]; no(`PI7.${names[i]}-of-another`, L.as(a.v.m, a.auth, () => w.send(ixs, [a.v.creator, b.v.creator], a.v.creator))); }
  lands("PI8.right", L.init(a));
  // the root
  { const t = L.rootIxs({ lane: 1 }); refused("PI9.root-exit-lane", w.send(t.ixs, [t.root, w.admin]), LE.laneOff); } { const s = Keypair.generate(), t = L.rootIxs({ authority: s.publicKey }); refused("PI9.root-stranger", w.send(t.ixs, [t.root, s]), LE.notAuthorized); }
  { const d = w.data(L.root); refused("PI9.root-again", w.send([ltv.initRoot(L.ltv, { root: L.root, authority: w.admin.publicKey, programData: ltv.programDataOf(L.ltv), percolator: w.core, riskProgram: w.rc, feedRelay: L.relay, oracleGuardian: L.guardian, dialAuth: L.dial.publicKey, feedOwners: [L.pyth] })].map((ix) => { ix.keys[0].isSigner = false; return ix; }), [w.admin]), "MissingRequiredSignature"); check("PI9b", w.data(L.root).equals(d)); }
  { const d = w.data(L.root); d[304] = 1; w.put(L.root, L.ltv, d); const t = L.prepare(); refused("PI10.root-carrying-a-lane", L.init(t), LE.laneOff); d[304] = 0; w.put(L.root, L.ltv, d); }
  const root = ltv.parseRoot(w.data(L.root)); let e = ""; try { ltv.assertVaultBound(L.C(a.v), { percolator: w.core, riskProgram: w.rc }); ltv.assertRelayPinned(w.data(a.v.relayCfg), root); ltv.assertDialAuthority(w.data(a.v.p.cfg), root); } catch (x: any) { e = x.message; } check("PI11.client-accepts-it", e === "", e);
});

await section("ONCE", () => { // one vault per RC and junior owner; nobody else can make it
  const t = L.prepare(), thief = Keypair.generate(); w.sol(thief.publicKey);
  { const ixs = L.initIxs(t.v); ixs[3].keys[1].pubkey = thief.publicKey; thief.publicKey.toBuffer().copy(ixs[3].data, 32); no("VO1.thief-as-junior", L.as(t.v.m, t.auth, () => w.send([SystemProgram.transfer({ fromPubkey: thief.publicKey, toPubkey: t.v.cfg, lamports: w.rent(320) }), ixs[1], ixs[2], ixs[3]], [thief], thief))); }
  { const ixs = L.initIxs(t.v); ixs[3].keys[1].pubkey = thief.publicKey; refused("VO2.thief-signs-for-the-creator", L.as(t.v.m, t.auth, () => w.send([SystemProgram.transfer({ fromPubkey: thief.publicKey, toPubkey: t.v.cfg, lamports: w.rent(320) }), ...ixs.slice(1)], [thief], thief)), LE.unauthorized); }
  { const ixs = L.initIxs(t.v); ixs[3].keys[1].isSigner = false; refused("VO3.creator-does-not-sign", L.as(t.v.m, t.auth, () => w.send([SystemProgram.transfer({ fromPubkey: thief.publicKey, toPubkey: t.v.cfg, lamports: w.rent(320) }), ...ixs.slice(1)], [thief], thief)), "MissingRequiredSignature"); }
  lands("VO4.stranger-prepares-first", w.send([SystemProgram.transfer({ fromPubkey: thief.publicKey, toPubkey: t.v.cfg, lamports: w.rent(320) }), ltv.prepareCfg(L.ltv, { riskCfg: t.v.p.cfg, juniorOwner: t.v.creator.publicKey })], [thief], thief));
  lands("VO5.creator-still-lands", L.init(t)); refused("VO6.second-init", L.init(t), "AlreadyInitialized"); equal("VO7.version", L.C(t.v).version, ltv.CFG_VERSION);
  { const t2 = L.prepare(); refused("VO8.no-rent", L.as(t2.v.m, t2.auth, () => w.send(t2.ixs.slice(1), [t2.v.creator], t2.v.creator)), "NotRentExempt"); }
});

await section("FLOW", () => { // the waterfall, to the atom (P1-P4, A, B, SA5, X9)
  const v = L.vault({ dials: D, minJunior: 300n * U }), c = () => L.C(v), out = () => w.tokens(v.tok);
  refused("FL1.junior-below-minimum", L.junior(v, 299n * U), LE.minJunior); refused("FL2.senior-before-junior", L.senior(v, 100n * U), LE.juniorCover); lands("FL3.junior", L.junior(v, 1000n * U)); equal("FL3b", L.V(v), 1000n * U);
  refused("FL4.genesis-1000", L.senior(v, 1000n), LE.genesis); lands("FL5.senior", L.senior(v, 2000n * U)); equal("FL5b.claim", c().seniorClaim, 2000n * U); equal("FL5c.shares", c().shares, 2000n * U); equal("FL5d.held", L.H(v).shares, 2000n * U - 1000n); lands("FL6.one-atom", L.senior(v, 1n)); equal("FL6b", L.H(v).shares, 2000n * U - 999n);
  refused("FL7.senior-past-the-floor", L.senior(v, 3001n * U), LE.juniorCover); { const f = L.free(v); refused("FL8.junior-one-atom-too-much", L.take(v, f + 1n), LE.juniorCover); const o = out(); lands("FL9.junior-exact", L.take(v, f)); equal("FL9b.paid", out() - o, f); }
  { const o = user(1000n * U), k = Keypair.generate(); w.must([SystemProgram.transfer({ fromPubkey: w.payer.publicKey, toPubkey: o.key, lamports: 1 })]); refused("FL10.outsider-senior", L.senior(v, 10n * U, o.kp, w.tokenAccount(o.key, 100n * U), k), LE.outsideClosed); refused("FL11.outsider-junior", L.junior(v, 10n * U, o.kp, w.tokenAccount(o.key, 100n * U)), LE.unauthorized); }
  refused("FL12.request-more-than-held", L.request(v, 2000n * U), LE.noShares); refused("FL13.exec-without-request", L.exec(v), LE.noRequest); lands("FL14.request", L.request(v, 500n * U)); refused("FL15.second-request", L.request(v, 1n), LE.pendingRequest); refused("FL16.cooldown", L.exec(v), LE.cooldown);
  lands("FL17.cancel", L.cancel(v)); lands("FL18.request-again", L.request(v, 500n * U)); w.wait(150n); { const o = out(), v0 = L.V(v); lands("FL19.exec", L.exec(v)); equal("FL19b.exact", out() - o, 500n * U); equal("FL19c.vault", v0 - L.V(v), 500n * U); equal("FL19d.claim", c().seniorClaim, 1500n * U + 1n); }
  { const all = L.H(v).shares; lands("FL20.request-all", L.request(v, all)); w.wait(150n); const o = out(); lands("FL21.exec-all", L.exec(v)); equal("FL21b", out() - o, all); }
  { const f = ltv.juniorVal(L.V(v), c().seniorClaim); refused("FL22.junior-leaves-too-little", L.take(v, f - 1n), LE.minJunior); lands("FL23.junior-takes-all", L.take(v, f)); equal("FL23b.only-dead-shares-stay", L.V(v), 1000n); } books("FLOW", w);
});

await section("LOSS", () => { // the junior loses first, gains go to the junior, an open LP keeps its margin (S, K5, SB)
  const v = L.vault({ dials: { ...D, lambdaBps: 50_000n }, terms: { maxStaleness: 60n } }, 5000n * U), { m, p } = v, a = user(5000n * U); lands("LO0.senior", L.senior(v, 10_000n * U)); const c = () => L.C(v);
  lands("LO1.alice-long", go(w, p, m, a, true, 200n * U)); w.price(m, 110n * U); { const r = L.senior(v, U, undefined, undefined, undefined, true); refused("LO2.unsettled-lp-is-not-priced", r, 122); } w.refresh(p.lpPortfolio);
  const V = L.V(v); check("LO3.loss-hits-the-junior", V < 15_000n * U && V > 12_900n * U && ltv.seniorVal(V, c().seniorClaim) === 10_000n * U, `V ${fx(V)}`);
  refused("LO4.locked-while-records-open", L.take(v, U), LE.rcRecordsOpen); lands("LO5.request", L.request(v, 4000n * U)); w.wait(150n); w.tick(m); refused("LO6.senior-locked-too", L.exec(v), LE.rcRecordsOpen);
  w.price(m, 128n * U); w.refresh(p.lpPortfolio); check("LO7.impaired", L.V(v) < c().seniorClaim, `V ${fx(L.V(v))}, C ${fx(c().seniorClaim)}`); refused("LO8.no-deposit-while-impaired", L.senior(v, U), LE.impaired);
  lands("LO9.alice-leaves", closeAll(w, p, m, a)); { const o = w.tokens(v.tok), V1 = L.V(v), want = ltv.payoutOf(4000n * U, V1, c().seniorClaim, c().shares); check("LO9b", want < 4000n * U); lands("LO10.exec-at-the-worse-value", L.exec(v)); equal("LO10b", w.tokens(v.tok) - o, want); }
  no("LO11.junior-gets-nothing", L.take(v, 1n)); lands("LO12.junior-top-up", L.junior(v, 5000n * U)); lands("LO13.junior-out-again", L.take(v, L.free(v))); books("LOSS", w);
});

await section("OPEN", () => { // an LP position without records (moved away between users): the junior leaves the LP's margin
  const v = L.vault({ dials: { ...D, lambdaBps: 50_000n }, terms: { maxStaleness: 60n } }, 5000n * U), { m, p } = v, a = user(50_000n * U), b = user(50_000n * U); lands("OP0.senior", L.senior(v, 1000n * U));
  lands("OP1.alice-long", go(w, p, m, a, true, 200n * U)); lands("OP2.to-bob", w.p2p(m, b, a, 200n * U)); refused("OP3.stale-record-locks", L.take(v, U), LE.rcRecordsOpen); lands("OP4.sync", sync(w, p, a));
  w.refresh(p.lpPortfolio); const f = L.free(v); check("OP5.margin-stays", w.P(p.lpPortfolio).totalIm > 0n && f < 4000n * U, `free ${fx(f)}, IM ${fx(w.P(p.lpPortfolio).totalIm)}`); refused("OP6.one-atom-too-much", L.take(v, f + 1n), LE.juniorCover);
  { const r = L.take(v, f); check("OP7.exact-or-the-RC-lock", r.ok || r.code === E.oiLock, `${r.ok ? "landed" : r.code}`); if (!r.ok) lands("OP7b.small", L.take(v, U)); }
  w.price(m, 101n * U); refused("OP8.unsettled", L.take(v, U, true), 122); w.wait(61n); refused("OP9.old-price-junior", L.take(v, U), 106); refused("OP10.old-price-senior-deposit", L.senior(v, U), 106); lands("OP11.old-price-junior-deposit", L.junior(v, U));
  lands("OP12.request", L.request(v, 100n * U)); w.wait(150n); no("OP13.old-price-exec", L.exec(v));
  w.must([core.startWindDown(w.core, { market: m.key })]); { const r = L.exec(v); check("OP14.winddown-exec", r.ok || r.code === LE.staleHold, `${r.ok ? "landed, the junior covers the LP's margin" : r.code}`); }
  lands("OP15.lp-position-cleared-by-anybody", w.send([w.refreshIx(p.lpPortfolio), core.clearDeadLeg(w.core, { market: m.key, portfolio: p.lpPortfolio })])); lands("OP16.junior-out-in-winddown", L.take(v, 100n * U)); books("OPEN", w);
});

const room = (v: Vault) => ltv.lpExitHeadroom({ vault: L.C(v), rcfg: w.cfg(v.p), market: w.M(v.m), lp: w.P(v.p.lpPortfolio), slot: w.now() });
await section("ROOM", () => { // the client's quote of the way out against the program: the quote lands, one atom more does not
  /** a vault whose LP holds 200 contracts with no holder record (the position moved on between users), so only the size rules bind */
  const held = (lambda: bigint, long: boolean, junior: bigint, senior = 0n) => {
    const v = L.vault({ dials: { ...D, lambdaBps: lambda }, terms: { maxStaleness: 60n } }, junior), { m, p } = v, a = user(50_000n * U), b = user(50_000n * U);
    if (senior) lands("RM.senior", L.senior(v, senior));
    lands("RM.open", go(w, p, m, a, long, 200n * U)); lands("RM.move-on", long ? w.p2p(m, b, a, 200n * U) : w.p2p(m, a, b, 200n * U)); lands("RM.sync", sync(w, p, a)); equal("RM.lp-holds", w.units(p.lpPortfolio, m), long ? -200n * U : 200n * U); return v;
  };
  const junior = (id: string, v: Vault, code: number) => { const q = room(v).junior; check(`${id}.something-may-leave`, q > 0n, fx(q)); refused(`${id}.one-atom-more`, L.take(v, q + 1n), code); lands(`${id}.the-quote`, L.take(v, q)); };
  for (const lambda of [10_000n, 30_000n, 100_000n]) for (const long of [true, false]) junior(`RM1.lock-${lambda}-${long ? "long" : "short"}`, held(lambda, long, 20_000n * U), E.oiLock);
  { const v = held(100_000n, true, 20_000n * U); w.price(v.m, 108n * U); junior("RM2.lock-after-a-loss-not-yet-booked", v, E.oiLock); } // the LP is short: a rise is its loss
  junior("RM3.floor-and-margin", held(30_000n, true, 5000n * U, 10_000n * U), LE.juniorCover);
  { const v = L.vault({ dials: D }, 5000n * U); lands("RM4.senior", L.senior(v, 1000n * U)); junior("RM4.smallest-junior", v, LE.minJunior); }
  { const v = L.vault({ dials: D }, 5000n * U), r = room(v); check("RM5.flat-all-of-it", r.junior === L.V(v) && r.redeem === L.V(v), `${fx(r.junior)} ${fx(r.redeem)}`); lands("RM5.the-quote", L.take(v, r.junior)); }
  { // a redemption: the lock, not the floor, is what stops it
    const v = held(100_000n, true, 5000n * U, 10_000n * U), q = room(v).redeem; check("RM6.lock-binds", q > 0n && q < 10_000n * U - 1000n, fx(q));
    lands("RM6.request-one-more", L.request(v, q + 1n)); w.wait(150n); w.tick(v.m); refused("RM6.one-atom-more", L.exec(v), E.oiLock); lands("RM6.cancel", L.cancel(v));
    lands("RM6.request-the-quote", L.request(v, q)); w.wait(150n); w.tick(v.m); equal("RM6.same-quote", room(v).redeem, q); lands("RM6.the-quote", L.exec(v)); }
  { const v = held(10_000n, true, 20_000n * U); w.wait(61n); const r = room(v); check("RM7.old-price", r.junior === 0n && r.redeem === 0n, `${fx(r.junior)} ${fx(r.redeem)}`); refused("RM7.junior", L.take(v, U), 106); }
  { const v = L.vault({ dials: D }, 5000n * U), h = user(1000n * U); lands("RM8.open", go(w, v.p, v.m, h, true, U)); const r = room(v); check("RM8.record-open", r.junior === 0n && r.redeem === 0n); refused("RM8.junior", L.take(v, 1n), LE.rcRecordsOpen); }
  books("ROOM", w);
});

await section("LOCK", () => { // records: one atom is enough; final or closed markets release it (RL, DUST, RX, RS, RR, RF)
  const mk = () => L.vault({ dials: D, terms: { maxStaleness: 60n } }, 20_000n * U);
  { const v = mk(), { m, p } = v, h = user(1000n * U), o = user(1000n * U); lands("LK0.senior", L.senior(v, 100n * U)); lands("LK1.one-atom", go(w, p, m, h, true, 1n)); for (const q of [1n, U]) refused(`LK2.junior-${q}`, L.take(v, q), LE.rcRecordsOpen); lands("LK3.request", L.request(v, U)); w.wait(150n); w.tick(m); refused("LK4.senior", L.exec(v), LE.rcRecordsOpen);
    lands("LK5.hedge", go(w, p, m, o, false, 50n * U)); lands("LK5.close", closeAll(w, p, m, h)); refused("LK6.short-record-alone", L.take(v, 1n), LE.rcRecordsOpen); lands("LK7.close", closeAll(w, p, m, o)); lands("LK8.junior", L.take(v, U)); lands("LK9.senior", L.exec(v)); const s = sumsMatch(w, p, [h, o]); check("LK10", s === null, s ?? ""); }
  { const v = mk(), { m, p } = v, h = user(1000n * U), o = user(1000n * U), out = w.tokens(v.tok); lands("LK11.pair", go(w, p, m, h, true, 5n * U)); lands("LK11b.pair", go(w, p, m, o, false, 5n * U)); w.wait(100n); w.must([core.startWindDown(w.core, { market: m.key })]); refused("LK12.winddown-is-not-final", L.take(v, U), LE.rcRecordsOpen);
    for (const u of [h, o]) lands("LK13.holder-leaves", w.send([w.refreshIx(u.pfl), core.clearDeadLeg(w.core, { market: m.key, portfolio: u.pfl }), rc.syncRec(w.rc, { cfg: p.cfg, takerPortfolio: u.pfl, market: m.key })])); lands("LK14.junior-in-winddown", L.take(v, U));
    w.must([core.resolveMarket(w.core, { market: m.key })]); lands("LK15.junior-when-resolved", L.take(v, U)); const x = w.M(m); if (x.rewardAccrued) w.must([core.claimReward(w.core, { ...w.V(), market: m.key, auth: v.creator.publicKey, destToken: v.tok })], [v.creator]);
    const rest = L.V(v), reward = x.rewardAccrued; // close and take out in one transaction, by a stranger and the creator
    const t = w.send([core.closeMarket(w.core, { market: m.key, rentTo: w.admin.publicKey }), L.outIx(v, rest)], [v.creator], v.creator); lands("LK16.close-and-out-in-one", t); equal("LK16b.everything", w.tokens(v.tok) - out, 2n * U + rest + reward); check("LK16d.the-pool-earned-its-spread", rest + 2n * U > 20_000n * U, `${fx(rest + 2n * U)}`); equal("LK16c.empty", L.V(v), 0n); }
  { const v = mk(), { m, p } = v; w.wait(100n); w.must([core.startWindDown(w.core, { market: m.key })]); w.must([core.resolveMarket(w.core, { market: m.key })]); lands("LK17.closed-by-a-stranger", w.send([core.closeMarket(w.core, { market: m.key, rentTo: w.admin.publicKey })])); refused("LK18.substitute-market", w.send([(() => { const ix = L.outIx(v, U); ix.keys[13].pubkey = w.markets[0].key; return ix; })()], [v.creator], v.creator), LE.bindMismatch); lands("LK19.out-after-close", L.take(v, 20_000n * U)); void p; }
  { const v = mk(), d = w.data(v.p.cfg), put = (ver: number, l: bigint) => { d[7] = ver; d.writeBigUInt64LE(l, 440); w.put(v.p.cfg, w.rc, d); }; put(6, 0n); refused("LK20.other-rc-version", L.take(v, U), LE.rcVersion); put(7, 1n); refused("LK21.forced-record", L.take(v, U), LE.rcRecordsOpen); put(7, 0n); lands("LK22.restored", L.take(v, U)); }
  books("LOCK", w);
});

await section("SUB", () => { // every account of the two ways out replaced; the LP's money leaves only through the vault
  const v = L.vault({ dials: D }, 5000n * U), z = L.vault({ dials: D }, 5000n * U); lands("SB0", L.senior(v, 1000n * U)); lands("SB0b", L.senior(z, 1000n * U)); lands("SB0c", L.request(v, 10n * U)); lands("SB0d", L.request(z, 10n * U)); w.wait(150n);
  const S = [v.creator, z.creator], tail = ["ltvPda", "rcProgram", "rcCfg", "rcPda", "core", "dex", "lp", "dest", "mint", "vault", "tokenProgram", "market"], subs = [z.pda, w.core, z.p.cfg, z.p.rcPda, w.rc, z.m.key, z.p.lpPortfolio, z.tok, z.m.key, z.tok, w.rc, z.m.key];
  for (let i = 0; i < 12; i++) { const a = L.outIx(v, U), b = L.execIx(v); a.keys[2 + i].pubkey = subs[i]; b.keys[3 + i].pubkey = subs[i]; no(`SB1.junior-${tail[i]}`, w.send([a], S, S[0])); no(`SB2.senior-${tail[i]}`, w.send([b], S, S[0])); }
  { // a program of the caller's choice in the RC's place would get the vault's signature; noop.so takes any call
    const fake = Keypair.generate().publicKey; w.svm.addProgram(fake.toBase58() as any, fs.readFileSync(path.join(path.dirname(process.env.CORE_SO!), "noop.so")));
    const a = L.outIx(v, U); a.keys[3].pubkey = fake; refused("SB1.fake-rc-junior", w.send([a], S, S[0]), LE.progMismatch); const b = L.execIx(v); b.keys[4].pubkey = fake; refused("SB1.fake-rc-senior", w.send([b], S, S[0]), LE.progMismatch); }
  { // another mint with a matching token account: the vault itself must refuse, before Core does
    const other = Keypair.generate().publicKey; w.put(other, TOKEN_PROGRAM_ID, w.data(w.mint)); const a = L.outIx(v, U); a.keys[9].pubkey = w.tokenAccount(v.creator.publicKey, 0n, other); a.keys[10].pubkey = other; refused("SB1b.another-mint", w.send([a], S, S[0]), LE.bindMismatch); }
  { const a = L.outIx(v, U); a.keys[0].pubkey = z.cfg; no("SB3.junior-cfg", w.send([a], S, S[0])); a.keys[0].pubkey = v.cfg; a.keys[1].pubkey = z.creator.publicKey; refused("SB3.junior-owner", w.send([a], S, S[0]), LE.badToken); a.keys[7 + 2].pubkey = z.tok; refused("SB3.junior-owner-own-token", w.send([a], S, S[0]), LE.unauthorized); }
  { const b = L.execIx(v); b.keys[1].pubkey = z.holder.publicKey; no("SB4.holder-of-another-vault", w.send([b], S, S[0])); const c = L.execIx(v); c.keys[2].pubkey = z.creator.publicKey; no("SB4.owner", w.send([c], S, S[0])); }
  { // a stranger's own signature and token account, on the vault's receipt and then on his own receipt of another vault
    const b = L.execIx(v); b.keys[2].pubkey = z.creator.publicKey; b.keys[10].pubkey = z.tok; refused("SB4b.stranger-redeems-the-creators-receipt", w.send([b], S, z.creator), LE.unauthorized);
    const c = L.execIx(v); c.keys[1].pubkey = z.holder.publicKey; c.keys[2].pubkey = z.creator.publicKey; c.keys[10].pubkey = z.tok; refused("SB4c.receipt-of-another-vault", w.send([c], S, z.creator), LE.bindMismatch); }
  { const a = L.outIx(v, U); a.keys.push({ pubkey: z.cfg, isSigner: false, isWritable: false }); no("SB5.extra-account", w.send([a], S, S[0])); const u = L.outIx(v, U); u.keys[1].isSigner = false; refused("SB6.unsigned", w.send([u], [], z.creator), "MissingRequiredSignature"); }
  refused("SB7.straight-through-the-rc", w.send([rc.lpWithdraw(w.rc, { ...v.p, lpAuth: v.creator.publicKey, destTok: v.tok, mint: w.mint, vault: w.vault, tokenProgram: L.acc(v).tokenProgram, amount: U })], [v.creator], v.creator), E.unauthorized);
  { const a = L.seniorIxs(v, U), d = a.ixs[0]; d.keys[1].pubkey = z.holder.publicKey; no("SB8.deposit-into-another-receipt", w.send([d], S, S[0])); const e = L.seniorIxs(v, U).ixs[0]; e.keys[6].pubkey = z.p.lpPortfolio; no("SB9.deposit-into-another-lp", w.send([e], S, S[0])); const f = L.seniorIxs(v, U).ixs[0]; f.keys[10].pubkey = z.m.key; no("SB10.deposit-other-market", w.send([f], S, S[0])); }
  lands("SB12.right-junior", L.take(v, U)); lands("SB12.right-senior", L.exec(v)); for (const op of [9, 10, 255]) { const ix = L.outIx(v, U); ix.data[0] = op; refused(`SB13.op-${op}`, w.send([ix], [v.creator], v.creator), 123); } books("SUB", w);
});

await section("HOLD", () => { // the r6 question: can the creator's withdrawals stop the holders? No: nothing leaves while they are in (S, T, RW, RD)
  for (const long of [true, false]) for (const move of [19n, 0n]) { const id = `HO.${long ? "long" : "short"}-${move}`, v: Vault = L.vault({ dials: { ...D, lambdaBps: 30_000n } }, 2000n * U), { m, p } = v, a = user(5000n * U), b = user(5000n * U);
    lands(`${id}.alice`, go(w, p, m, a, long, 15n * U)); lands(`${id}.bob`, go(w, p, m, b, !long, 15n * U)); refused(`${id}.creator-stays`, L.take(v, 1n), LE.rcRecordsOpen); if (move) w.price(m, long ? 119n * U : 81n * U);
    lands(`${id}.alice-leaves`, closeAll(w, p, m, a)); refused(`${id}.creator-still-stays`, L.take(v, 1n), LE.rcRecordsOpen); lands(`${id}.bob-leaves`, closeAll(w, p, m, b)); w.refresh(p.lpPortfolio); lands(`${id}.creator-out`, L.take(v, L.V(v))); }
  books("HOLD", w);
});
report();
