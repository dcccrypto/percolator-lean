/**
 * FeedRelay beside the real Core, OracleAdapter: identity of the source, both modes, halt, wind-down, and real trades whose money is counted.
 * It takes over the behaviour rows of ../feedrelay-e2e.ts, -guards-, -identity-, -longrun- and the #392 rows. Names of rows follow those files.
 */
import { Keypair, PublicKey, SystemProgram, TransactionInstruction } from "@solana/web3.js";
import { RelayWorld, Source, ADAPTER_SIZE } from "./relayworld.js";
import { WINDDOWN, PREM_ZERO, U, alias, check, events, finish, le, packFunding, r, w, withKey } from "./world.js";
import { RERR, OERR, RELAY_CFG_SIZE, FEED_SIZE, ROOT_SIZE, deriveRelayPda, parseFeed, parseRelayRoot, registerSource, retireSource, initRelay } from "../../client/feedrelay.js";
import { crank as mirror, FUND_DEN } from "../feedrelay-crankmath-mirror.js";

const ALIASED = Number(process.env.ALIASED ?? 0) || null;   // any refusal by a program unless given
const P100 = 100_000_000n, FUNDING = packFunding({ max: 100n });
const uniq = (n: number) => new PublicKey(Buffer.alloc(32, n));

// ================================================================ root
{
  const W = new RelayWorld({ root: false }), root = W.root;
  W.refused("ID0.init-root-not-upgrade-authority", W.rootIx(W.stranger.publicKey, W.stranger.publicKey), [W.stranger], RERR.notUpgradeAuth);
  for (let i = 1; i < 5; i++) W.refused(`GD.dup-root-${i}`, alias(W.rootIx(), i, i - 1), [W.admin], ALIASED);
  // somebody sends lamports to the address first: Allocate, then Assign, and the root is the same
  W.lamports(root, 100_000_000); W.must(W.rootIx(), [W.admin]); W.must(W.rootIx(), [W.admin]);
  const p = parseRelayRoot(W.data(root));
  check("ID0.init-root-prefunded", W.get(root)!.owner.equals(W.relay) && p.count === 0 && p.registrar.equals(W.registrar.publicKey) && p.pythPushProg.equals(W.pushProg));
  W.refused("ID0.init-root-twice", W.rootIx(), [W.admin], null);
  const Z = new RelayWorld(); check("ID0.init-root", parseRelayRoot(Z.data(Z.root)).ownerPyth.equals(Z.pythOwner) && Z.get(Z.root)!.data.length === ROOT_SIZE);
}

// ================================================================ registration, InitRelay, Push, SetHalt
{
  const W = new RelayWorld(), A = W.source(0xb7), B = W.source(0xc8, P100, 1), un = W.unregistered(0xd9);
  W.refused("ID1.register-not-registrar", W.registerIx(un, W.stranger.publicKey), [W.stranger], RERR.notRegistrar);
  W.refused("GD.reg-registrar-does-not-sign", new TransactionInstruction({ ...W.registerIx(un), keys: W.registerIx(un).keys.map((k, i) => (i === 1 ? { ...k, isSigner: false } : k)) }), [], RERR.notRegistrar);
  const kp = { ...un, key: Keypair.generate().publicKey }; W.post(kp, P100); W.refused("ID2.pyth-keypair-not-registrable", W.registerIx(kp), [W.registrar], RERR.notPushFeed);
  for (const t of [2, 3]) W.refused(`ID4.type-${t}-not-registrable`, registerSource(W.relay, { registrar: W.registrar.publicKey, source: un.key, sourceType: t }), [W.registrar], RERR.notPinnable);
  W.refused("ID4.unknown-type-refused", registerSource(W.relay, { registrar: W.registrar.publicKey, source: un.key, sourceType: 9 }), [W.registrar], RERR.badParams);
  W.post(un, P100, { owner: uniq(7) }); W.refused("ID3.pyth-wrong-owner-refused", W.registerIx(un), [W.registrar], RERR.badRoot); W.post(un, P100);
  W.refused("ID5.re-register-refused", W.registerIx(A), [W.registrar], RERR.badRoot);
  for (let i = 1; i < 3; i++) W.refused(`GD.dup-reg-${i}`, alias(W.registerIx(un), i, i - 1), [W.registrar], ALIASED);

  const c = W.fresh(W.relay, RELAY_CFG_SIZE), f = W.fresh(W.relay, FEED_SIZE), good = () => W.relayIx(c.publicKey, f.publicKey, A, { mode: 0 });
  const init = (o: any, s: Source = A) => W.relayIx(c.publicKey, f.publicKey, s, { mode: 0, ...o });
  W.refused("F1.bad-source-type", init({ sourceType: 0 }), [c, f], RERR.badParams);
  W.refused("ID4.switchboard-relay-refused", init({ sourceType: 3, feedId: undefined }), [c, f], RERR.notPinnable);
  W.refused("F1.pyth-needs-feed-id", init({ feedId: undefined }), [c, f], RERR.badParams);
  W.refused("F1.confidence-above-100-percent", init({ maxConfBps: 10_001n }), [c, f], RERR.badParams);
  W.refused("F1.age-zero", init({ maxSourceAge: 0n }), [c, f], RERR.badParams);
  W.refused("F1.mode-2", init({ mode: 2 as any }), [c, f], RERR.badParams);
  W.refused("F1.zero-guardian", initRelay(W.relay, { cfg: c.publicKey, percolator: W.core, source: A.key, guardian: PublicKey.default, feedOrMarket: f.publicKey, params: W.params(A, { mode: 0 }) }), [c, f], null);
  { const own = W.fresh(W.core, FEED_SIZE); W.refused("F1.feed-not-ours", W.relayIx(c.publicKey, own.publicKey, A, { mode: 0 }), [c, own], null); }
  W.refused("GD.init-other-entry", init({ rootIdx: B.idx }), [c, f], RERR.notRegistered);
  W.refused("GD.init-entry-past-the-end", init({ rootIdx: 55 }), [c, f], RERR.notRegistered);
  W.refused("P3.init-wrong-feed-id", init({ feedId: B.feedId }), [c, f], OERR.badFeedId);
  W.refused("ID6.unregistered-source-refused", init({ rootIdx: 0 }, un), [c, f], RERR.notRegistered);
  { // a copy of the root at another address, and one that another program owns
    const fake = Keypair.generate().publicKey; W.set(fake, W.data(W.root), W.core); W.refused("ID6.fake-root-refused", withKey(good(), 5, fake), [c, f], RERR.badRoot); }
  for (let i = 1; i < 6; i++) W.refused(`GD.dup-init-${i}`, alias(good(), i, i - 1), [c, f], ALIASED);
  // #392: a record without lamports is gone after the transaction
  { const g = Keypair.generate(), zero = (k: Keypair, size: number) => [SystemProgram.allocate({ accountPubkey: k.publicKey, space: size }), SystemProgram.assign({ accountPubkey: k.publicKey, programId: W.relay })];
    W.refused("392.cfg-without-lamports", [...zero(g, RELAY_CFG_SIZE), W.relayIx(g.publicKey, f.publicKey, A, { mode: 0 })], [g, f], null, "a cfg with 0 lamports");
    W.refused("392.feed-without-lamports", [...zero(g, FEED_SIZE), W.relayIx(c.publicKey, g.publicKey, A, { mode: 0 })], [c, g], null, "a FEED with 0 lamports"); }
  W.must(good(), [c, f]); const x = { cfg: c.publicKey, feed: f.publicKey, src: A }, cfg = W.cfg(x);
  check("F2.init", cfg.version === 3 && cfg.mode === 0 && cfg.feed.equals(f.publicKey) && cfg.sourceAccount.equals(A.key) && cfg.sourceOwner.equals(W.pythOwner) && cfg.guardian.equals(W.guardian.publicKey) && cfg.rootIdx === A.idx);
  W.refused("F2.reinit-refused", good(), [c, f], null);

  // ---- mode 0 through the adapter into Core ----
  const adp = W.fresh(W.adapter, ADAPTER_SIZE), M = W.market(W.oracleAuth(adp.publicKey), { maxStaleness: 300n });
  W.must(W.adapterInitIx(adp.publicKey, M, { key: x.feed, type: 0 }, { maxAge: 150n }), [adp]);
  const go = (ix = W.pushIx(x)) => [ix, W.recordIx(adp.publicKey, x.feed, 0), W.adapterCrankIx(adp.publicKey, M)];
  W.wait(1); W.refused("F3.crank-before-push", go().slice(1), [], null);
  W.post(A, 101_234_567n); W.must(go()); const feed = parseFeed(W.data(x.feed));
  check("P1.push-writes-source-exactly", feed.price === 101_234_567n && feed.conf === (101_234_567n * 4n) / 10_000n && feed.publishSlot === W.slot && W.cfg(x).pushCount === 1n);
  check("P2.adapter-crank-reads-our-feed", W.of(M, "markPrice") === 101_234_567n && W.of(M, "lastOracleSlot") === W.slot);
  const y = W.feedRelay(B);
  W.refused("P3.wrong-source-account", withKey(W.pushIx(x), 2, B.key), [], null);
  W.refused("P3.push-other-relays-feed", withKey(W.pushIx(x), 1, y.feed), [], RERR.feedMismatch);
  W.post(A, P100, { feedId: B.feedId }); W.refused("P3.push-wrong-feed-id", W.pushIx(x), [], null);
  W.post(A, P100, { conf: 2_000_001n }); W.refused("P3.wide-confidence", W.pushIx(x), [], RERR.wideConf);
  W.post(A, P100, { ts: W.ts - 61n }); W.refused("P3.stale-source", W.pushIx(x), [], OERR.feedStale);
  W.post(A, P100, { ts: W.ts + 31n }); W.refused("P3.source-from-the-future", W.pushIx(x), [], OERR.feedStale);
  W.post(A, P100, { full: false }); W.refused("P3.partial-verification", W.pushIx(x), [], null);
  W.post(A, 0n); W.refused("P3.price-zero", W.pushIx(x), [], null); W.post(A, -5n, { conf: 0n }); W.refused("P3.price-negative", W.pushIx(x), [], null);
  W.post(A, P100, { owner: uniq(9) }); W.refused("ID3.pyth-reowned-never-publishes", W.pushIx(x), [], null); W.post(A, P100);
  for (let i = 1; i < 4; i++) W.refused(`GD.dup-push-${i}`, alias(W.pushIx(x), i, i - 1), [], ALIASED);
  W.refused("FR-R2.crank-on-mode0", W.crankIx({ cfg: x.cfg, pda: deriveRelayPda(W.relay, x.cfg)[0], market: M, src: A }), [], RERR.wrongMode);

  // ---- halt: only the guardian; while halted the open is refused, the close goes through, and the market can end ----
  const a = W.owner(1_000n * U), b = W.owner(1_000n * U); W.trade(M, a, b, U);
  check("T1.open-through-relay", W.leg(a.pfl, M) >= 0 && W.conserved());
  W.refused("H1.non-guardian-sethalt", W.haltIx(x.cfg, true, W.stranger.publicKey), [W.stranger], RERR.notGuardian);
  W.refused("H1.guardian-must-sign", new TransactionInstruction({ programId: W.relay, data: Buffer.from([2, 1]), keys: [w(x.cfg), r(W.guardian.publicKey)] }), [], null);
  W.refused("H1.halt-2-refused", new TransactionInstruction({ programId: W.relay, data: Buffer.from([2, 2]), keys: [w(x.cfg), r(W.guardian.publicKey, true)] }), [W.guardian], RERR.badParams);
  W.must(W.haltIx(x.cfg, true), [W.guardian]); check("H2.sethalt-by-guardian", W.cfg(x).halt === 1);
  W.refused("H3.push-while-halted", W.pushIx(x), [], RERR.halted);
  W.wait(301); W.post(A, P100);
  W.refused("H4.crank-fails-stale", go().slice(1), [], null);
  W.refused("H5.open-refused-stale", W.tradeIx(M, a, b, U), [a.kp, b.kp], null);
  W.must(W.haltIx(x.cfg, false), [W.guardian]); W.must(go()); W.trade(M, b, a, U, 0n, true);
  check("U2.unhalt-resumes-oracle", W.of(M, "lastOracleSlot") === W.slot && W.leg(a.pfl, M) < 0 && W.conserved());

  W.refused("ID5.retire-not-registrar", retireSource(W.relay, { registrar: W.stranger.publicKey, idx: A.idx }), [W.stranger], RERR.notRegistrar);
  W.must(retireSource(W.relay, { registrar: W.registrar.publicKey, idx: A.idx }), [W.registrar]);
  W.refused("ID5.push-after-retire", W.pushIx(x), [], RERR.sourceRetired);
  W.refused("ID5.retire-twice", retireSource(W.relay, { registrar: W.registrar.publicKey, idx: A.idx }), [W.registrar], RERR.badRoot);
  W.refused("ID5.retired-not-registrable-again", W.registerIx(A), [W.registrar], RERR.badRoot);
  W.patch(x.cfg, (d) => { d[4] = 2; }); W.refused("VER1.v2-cfg-refused", W.pushIx(x), [], RERR.cfgMismatch);
}

// ================================================================ mode 1: accounts and first price
{
  const W = new RelayWorld(), S = W.source(0xb7), S2 = W.source(0xc8);
  { const c = W.fresh(W.relay, RELAY_CFG_SIZE), other = W.relayMarket(S);
    W.refused("FR-I1.market-not-bound-to-pda", W.relayIx(c.publicKey, other.market, S), [c], RERR.badPda);
    const [pda, bump] = deriveRelayPda(W.relay, c.publicKey), mk = (t: any) => W.market(pda, t);
    const m1 = mk({ maxMove: 1n }); W.refused("MM1.maxmove-1-refused", W.relayIx(c.publicKey, m1, S), [c], RERR.badParams);
    const m = mk({ maxMove: 2n });
    W.refused("FR-I0.min-fund-dt-zero-refused", W.relayIx(c.publicKey, m, S, { minFundDt: 0n }), [c], RERR.badParams);
    W.refused("FR-I2.min-fund-dt-above-half-refused", W.relayIx(c.publicKey, m, S, { minFundDt: 301n }), [c], RERR.badParams);
    W.refused("GD.init-wrong-bump", W.relayIx(c.publicKey, m, S, { pdaBump: bump - 1 }), [c], RERR.badPda);
    W.refused("GD.init-other-core", withKey(W.relayIx(c.publicKey, m, S), 1, W.insurance), [c], null);
    const short = Keypair.generate().publicKey; W.set(short, Buffer.concat([W.data(m), Buffer.alloc(8)]), W.core); W.refused("GD.init-market-of-another-size", withKey(W.relayIx(c.publicKey, m, S), 4, short), [c], null);
    W.must(W.relayIx(c.publicKey, m, S, { minFundDt: 300n }), [c]); check("FR-I2.boundary-accepted", W.cfg({ cfg: c.publicKey }).minFundDt === 300n && W.cfg({ cfg: c.publicKey }).marketId === W.of(m, "marketId")); }
  const x = W.relayMarket(S, { fundingCfg: FUNDING }), y = W.relayMarket(S2);
  // no price before the next slot: Core takes one price per slot, and the slot of the market counts
  W.post(S, P100); W.must(W.crankIx(x)); check("FP.same-slot-held", W.of(x.market, "markPrice") === 0n && W.cfg(x).crankCount === 0n);
  { const a = W.owner(100n * U), b = W.owner(100n * U); W.refused("FP.no-trade-without-a-price", W.tradeIx(x.market, a, b, U), [a.kp, b.kp], null); }
  W.wait(1); W.post(S, 9_999n); W.refused("FP.first-price-below-one-cent-refused", W.crankIx(x), [], RERR.badSource);
  const s = W.crankAt(x, 123_456_789n);
  check("FP.first-price-lands-whole", W.of(x.market, "markPrice") === 123_456_789n && W.cfg(x).crankCount === 1n && events(s.logs).some((e) => e[0] === 123n && e[1] === 123_456_789n && e[3] === 0n));
  W.wait(2); W.post(S, P100); W.post(S2, P100);
  W.refused("FR-R1.push-on-mode1", W.pushIx({ cfg: x.cfg, feed: x.market, src: S }), [], RERR.wrongMode);
  W.refused("FR-R3.wrong-relay-pda", withKey(W.crankIx(x), 3, y.pda), [], RERR.badPda);
  W.refused("FR-R4.wrong-market", withKey(W.crankIx(x), 1, y.market), [], RERR.marketMismatch);
  W.refused("GD.crank-other-program", withKey(W.crankIx(x), 4, W.adapter), [], RERR.progMismatch);
  W.refused("GD.crank-other-source", withKey(W.crankIx(x), 2, S2.key), [], null);
  { const fake = Keypair.generate().publicKey; W.set(fake, W.data(W.root), W.core); W.refused("ID7.mode1-fake-root", withKey(W.crankIx(x), 5, fake), [], RERR.badRoot); }
  for (let i = 1; i < 6; i++) W.refused(`GD.dup-crank-${i}`, alias(W.crankIx(x), i, i - 1), [], ALIASED);
  W.refused("GD.crank-market-read-only", new TransactionInstruction({ ...W.crankIx(x), keys: W.crankIx(x).keys.map((k, i) => (i === 1 ? { ...k, isWritable: false } : k)) }), [], null);
  // the relay PDA is the oracle of its market only through the relay
  W.refused("CORE.stranger-cannot-price", W.ix(Buffer.concat([Buffer.from([4]), le(P100), Buffer.from([0]), le(0n)]), [w(x.market), r(W.stranger.publicKey, true)]), [W.stranger], null);
  // a new market at the same address has another number
  { const old = W.data(x.market); W.setMarket(x.market, { marketId: 77n }); W.refused("GD.crank-re-created-market", W.crankIx(x), [], RERR.marketMismatch); W.set(x.market, old, W.core); }
  W.refused("FR-R5.non-guardian-halt-mode1", W.haltIx(x.cfg, true, W.stranger.publicKey), [W.stranger], RERR.notGuardian);
  W.must(W.haltIx(x.cfg, true), [W.guardian]); W.refused("FR-H1.crank-halted", W.crankIx(x), [], RERR.halted);
  W.must(W.haltIx(x.cfg, false), [W.guardian]); W.must(W.crankIx(x)); check("FR-H1.unhalt-resumes", W.of(x.market, "markPrice") === P100);
  W.must(retireSource(W.relay, { registrar: W.registrar.publicKey, idx: S2.idx }), [W.registrar]); W.refused("ID7.mode1-crank-after-retire", W.crankIx(y), [], RERR.sourceRetired);
}

// ================================================================ mode 1 with money: every landing against the mirror, the funding against the formula
type Run = { id: string; price: (i: number, last: bigint) => bigint; gap: (i: number) => bigint; terms: any; relay?: any; slots: number; lean?: bigint };
const seedOf = (n: bigint) => { let s = n; return (m: bigint) => { s = (s * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n); return ((s >> 20n) * m) >> 44n; }; };
const kRow = (k: Run) => {
  const W = new RelayWorld(), S = W.source(0xb7), x = W.relayMarket(S, { tradeFee: k.lean ? 10n : 0n, ...k.terms }, k.relay), M = x.market; // Core moves the premium average only in a market with a trade fee
  W.wait(1); let last = P100; W.crankAt(x, last);
  const L = W.owner(10_000n * U), H = W.owner(10_000n * U); W.trade(M, L, H, 10n * U, k.lean ? (P100 * (10_000n + k.lean)) / 10_000n : 0n);
  const eq0 = W.equity(L) + W.equity(H), mk = () => { const o: any = {}; for (const [a, b] of [["markPrice", "markPrice"], ["lastSlot", "lastOracleSlot"], ["maxStal", "maxStaleness"], ["maxMove", "maxMoveBps"], ["oiL", "oiLong"], ["oiS", "oiShort"], ["rL", "rawBasisLong"], ["rS", "rawBasisShort"], ["fundingCfg", "fundingCfg"], ["prem", "premiumEwma"]]) o[a] = W.of(M, b); return o; };
  let bad = 0, landed = 0, held = 0, paidK = 0n; const k0 = W.of(M, "kLong"), m0 = W.of(M, "markPrice");
  for (let i = 0; i < k.slots; i++) {
    W.wait(k.gap(i)); last = k.price(i, last); W.post(S, last);
    const c = W.cfg(x), h = mirror({ alpha: c.ewmaAlphaBps, maxDev: c.ewmaMaxDevBps, ewma: c.ewmaPrice, tag: BigInt(c.ewmaTag), mult: c.multBps, minFundDt: c.minFundDt, crankCount: c.crankCount, cumFund: c.cumFundK, carry: c.fundCarry, carrySign: c.carrySign }, mk(), last, W.slot);
    const s = W.send(W.crankIx(x)), e = events(s.logs).find((v) => v[0] === 123n || v[0] === 127n);
    if (!s.ok || !e || (h.kind === "crank" ? e[0] !== 123n || e[1] !== h.np || e[3] !== h.fundK : e[0] !== 127n)) { if (++bad < 3) console.log(k.id, i, s.code, e, h); }
    if (h.kind === "crank") { landed++; paidK += h.fundSign === 0 ? h.fundK : -h.fundK; } else held++;
    if (i % 50 === 49) { W.refresh(L); W.refresh(H); }
  }
  W.refresh(L); W.refresh(H);
  check(`${k.id}.every-crank-as-the-mirror-says`, bad === 0 && landed > 0, `${bad} differ, ${landed} landed, ${held} held`);
  // the index of the longs moved by the price and minus the funding the relay sent, in index units
  check(`${k.id}.index-is-price-and-funding`, W.of(M, "kLong") - k0 === (W.of(M, "markPrice") - m0) * 10_000n - paidK, `${W.of(M, "kLong") - k0} / ${paidK}`);
  const eq1 = W.equity(L) + W.equity(H); check(`${k.id}.money-kept`, W.conserved() && eq1 <= eq0 && eq0 - eq1 <= BigInt(k.slots), `sum ${eq0} -> ${eq1}`);
  return { W, x, L, H, paidK, landed, held };
};
{ // a steady lean of the trades: the longs pay the formula's amount, slot by slot, although one slot is less than one price unit (#406)
  const o = kRow({ id: "FR-K1", slots: 900, gap: () => 1n, price: () => P100, lean: 40n, terms: { fundingCfg: packFunding({ max: 100n }) } });
  const c = o.W.cfg(o.x), owedK = o.paidK + c.fundCarry / FUND_DEN; const premium = o.W.of(o.x.market, "premiumEwma") - PREM_ZERO;
  const rate = premium < 10_000n ? premium : 10_000n, formula = (P100 * rate * 900n) / FUND_DEN;
  check("FR-K1.collects-formula", premium > 0n && owedK <= formula && formula - owedK <= 1n, `premium ${premium}: owed ${owedK}, formula ${formula}`);
}
{ const rnd = seedOf(11n); kRow({ id: "FR-WALK", slots: 1500, gap: () => 1n + rnd(3n), price: (_, p) => p + rnd(400_001n) - 200_000n, lean: 30n, terms: { fundingCfg: packFunding({ max: 100n, decay: 300n }) } }); }
{ const rnd = seedOf(12n); kRow({ id: "FR-DOWN", slots: 600, gap: () => 1n + rnd(2n), price: (_, p) => p - rnd(100_001n), lean: -30n, terms: { fundingCfg: packFunding({ max: 100n, base: 20n }) } }); }
{ const rnd = seedOf(13n); kRow({ id: "FR-EWMA", slots: 600, gap: () => 1n, price: (_, p) => p + rnd(200_001n) - 100_000n, terms: { fundingCfg: packFunding({ max: 100n }) }, relay: { ewmaAlphaBps: 5_000n, ewmaMaxDevBps: 100n } }); }
{ // T3: a jump of 3% is followed inside Core's step, never faster
  const W = new RelayWorld(), S = W.source(0xb7), x = W.relayMarket(S), M = x.market; W.wait(1); W.crankAt(x, P100);
  const a = W.owner(1_000n * U), b = W.owner(1_000n * U); W.trade(M, a, b, U);
  W.wait(5); const m0 = W.of(M, "markPrice"); W.crankAt(x, 103_000_000n); const m1 = W.of(M, "markPrice"); W.wait(1); W.crankAt(x, 103_000_000n); const m2 = W.of(M, "markPrice");
  check("T3.mark-follows-source-within-clamp", m1 - m0 === (m0 * 50n) / 10_000n && (m2 === m1 || m2 - m1 === (m1 * 25n) / 10_000n), `${m0} ${m1} ${m2}`);
  for (let i = 0; i < 12; i++) { W.wait(2); W.crankAt(x, 103_000_000n); } check("T3.mark-arrives", W.of(M, "markPrice") === 103_000_000n);
  // a crank in the same slot never moves it again, and never fails (so it can be bundled)
  const again = W.must([W.crankIx(x), W.crankIx(x)]); check("FR-HOLD1.held-crank-bundled", again.ok && W.cfg(x).crankCount > 0n);
  // ---- halt, silence, wind-down: the crank is a hold, the close works, the market ends and pays ----
  W.must(W.haltIx(x.cfg, true), [W.guardian]); const old = W.of(M, "lastOracleSlot"); W.wait(old + 600n - W.slot); W.post(S, P100);
  W.refused("FR-H2.crank-refused-while-halted", W.crankIx(x), [], RERR.halted);
  W.refused("FR-H2.wind-down-not-yet", W.windDownIx(M), [], null);
  W.wait(1); W.refused("FR-H2.open-refused-stale", W.tradeIx(M, a, b, U), [a.kp, b.kp], null); W.must(W.windDownIx(M)); check("FR-H2.wind-down-permissionless", W.of(M, "status") === BigInt(WINDDOWN));
  W.must(W.haltIx(x.cfg, false), [W.guardian]); W.post(S, P100); const before = W.data(M);
  const e = events(W.must(W.crankIx(x)).logs).find((v) => v[0] === 127n); check("FR-NA1.winddown-crank-holds", !!e && e[1] === 0n && e[4] === 1n && W.data(M).equals(before));
  W.trade(M, b, a, U, 0n, true); check("FR-NA1.winddown-close-works", W.of(M, "oiLong") === 0n && W.of(M, "oiShort") === 0n && W.leg(b.pfl, M) < 0 && W.conserved());
  // the winner's place stays until the profit is claimed: 3% of 100 USDC, paid by the other side and no more
  check("FR-NA1.winddown-profit-exact", W.equity(a) === 1_000n * U + 3n * U && W.equity(b) === 1_000n * U - 3n * U, `${W.equity(a)} ${W.equity(b)}`);
  W.must(W.resolveIx(M)); W.must(W.claimIx(M, a.pfl)); check("FR-NA1.winddown-claim-pays", W.leg(a.pfl, M) < 0 && W.of(M, "realizedPool") === 0n && W.equity(a) === 1_003n * U && W.conserved(), `leg ${W.leg(a.pfl, M)}, pool ${W.of(M, "realizedPool")}, ${W.equity(a)}`);
}
{ // C1: two callers in two slots cannot take more than one relay's step; the oracle cannot go faster by calling often
  const W = new RelayWorld(), S = W.source(0xb7), x = W.relayMarket(S), M = x.market; W.wait(1); W.crankAt(x, P100);
  const a = W.owner(5_000n * U), b = W.owner(5_000n * U); W.trade(M, a, b, U);
  for (let i = 0; i < 40; i++) { W.wait(1); W.post(S, 200_000_000n); W.send([W.crankIx(x), W.crankIx(x)]); }
  const m = W.of(M, "markPrice"); let cap = P100; for (let i = 0; i < 40; i++) cap += (cap * 50n) / 10_000n;
  check("T1.mark-below-one-full-step-per-slot", m > P100 && m <= cap, `${m} <= ${cap}`);
  W.refresh(a); W.refresh(b); check("T1.money-kept", W.conserved());
}
finish("feedrelay");
