/**
 * Launcher beside the real Core, OracleAdapter, InsuranceModule and FeedRelay: launch, first price, activation, fees, the ways a label is lost,
 * and the end of a market. It takes over the money and authority rows of ../launcher-e2e.ts, -findings3..12-, -alias-, -rc-init- and
 * -relay-e2e.fr6; names of rows follow those files. Rows of the LP share are gone with the vault program.
 */
import { Keypair, PublicKey, SystemProgram, TransactionInstruction } from "@solana/web3.js";
import { LauncherWorld, Launch } from "./launcherworld.js";
import { ACTIVE, CORE_DIR, DEX_SIZE, MKT, key, TOKEN, MARKET_SIZE, RESOLVED, TOKEN_2022, U, WINDDOWN, alias, check, finish, le, packFunding, r, w, withKey } from "./world.js";
import * as LC from "../../client/launcher.js";
import { ADAPTER_SIZE } from "./relayworld.js";
import { RELAY_CFG_SIZE } from "../../client/feedrelay.js";

const E = LC.LERR, P = 100_000_000n, uniq = (n: number) => new PublicKey(Buffer.alloc(32, n));
const flags = (ix: TransactionInstruction, i: number, o: { isSigner?: boolean; isWritable?: boolean }) => new TransactionInstruction({ programId: ix.programId, data: ix.data, keys: ix.keys.map((k, j) => (j === i ? { ...k, ...o } : k)) });
const poke = (ix: TransactionInstruction, at: number, v: number) => { const data = Buffer.from(ix.data); data[at] = v; return new TransactionInstruction({ programId: ix.programId, keys: ix.keys, data }); };
/** an account of a program that holds no lamports */
const ghost = (k: Keypair, program: PublicKey, size: number) => [SystemProgram.allocate({ accountPubkey: k.publicKey, space: size }), SystemProgram.assign({ accountPubkey: k.publicKey, programId: program })];

// ================================================================ InitLauncher
{
  const W = new LauncherWorld({ init: false }), S = [W.lcfg, W.registry, W.admin];
  const fresh = () => { W.set(W.lcfg.publicKey, Buffer.alloc(LC.LAUNCHER_CFG_SIZE), W.launcher); W.set(W.registry.publicKey, Buffer.alloc(LC.FEED_REGISTRY_SIZE), W.launcher); }; fresh();
  W.refused("L0.bps-sum-over-100pct", W.initIx({ protocolBps: 6000n, bufferBps: 4001n }), S, E.badParams);
  W.refused("L0.bps-wraps", W.initIx({ protocolBps: 1n, bufferBps: (1n << 64n) - 1n }), S, E.badParams);
  W.refused("L0.min-fee-zero", W.initIx({ minTradeFeeBps: 0n }), S, E.badParams);
  W.refused("L0.min-fee-above-cores-limit", W.initIx({ minTradeFeeBps: 1001n }), S, E.badParams);
  W.refused("L0.init-by-stranger", W.initIx({ authority: W.stranger.publicKey }), [W.lcfg, W.registry, W.stranger], E.notAuthorized);
  W.refused("L0.fake-insurance-module", W.initIx({ insuranceModule: uniq(5) }), S, null);
  W.refused("L0.data-one-byte-longer", new TransactionInstruction({ ...W.initIx(), data: Buffer.concat([W.initIx().data, Buffer.alloc(1)]) }), S, null);
  W.refused("L0.old-264-byte-data", new TransactionInstruction({ ...W.initIx(), data: Buffer.concat([W.initIx().data, Buffer.alloc(24)]) }), S, null);
  for (let i = 1; i < 10; i++) W.refused(`AL.init-${i}`, alias(W.initIx(), i, i - 1), S, null);
  const g = Keypair.generate();
  W.refused("392.init-cfg-without-lamports", [...ghost(g, W.launcher, LC.LAUNCHER_CFG_SIZE), W.initIx({}, g.publicKey)], [g, W.registry, W.admin], null);
  W.refused("392.init-registry-without-lamports", [...ghost(g, W.launcher, LC.FEED_REGISTRY_SIZE), W.initIx({}, W.lcfg.publicKey, g.publicKey)], [W.lcfg, g, W.admin], null);
  W.must(W.initIx(), S); const c = LC.parseLauncherCfg(W.data(W.lcfg.publicKey)), reg = LC.parseFeedRegistry(W.data(W.registry.publicKey));
  check("L0.init", c.version === 11 && c.dex.equals(W.dex) && c.quoteMint.equals(W.mint) && c.protocolOwner.equals(W.owner_.publicKey) && c.insuranceModule.equals(W.insurance) && c.oracleAdapter.equals(W.adapter) && c.feedRelay.equals(W.relay)
    && c.protocolBps === 3000n && c.bufferBps === 2000n && c.bufCooldown === 150n && c.bufDelay === 1500n && c.feedRegistry.equals(W.registry.publicKey) && W.data(W.lcfg.publicKey).subarray(408, 448).every((b) => b === 0) && W.data(W.lcfg.publicKey)[448] === 1 && W.data(W.lcfg.publicKey).subarray(449, 472).every((b) => b === 0));
  check("FR0.registry-initialized", reg.count === 0 && reg.cfg.equals(W.lcfg.publicKey) && reg.version === 11);
  W.refused("L0.reinit-refused", W.initIx(), S, null);
}

// ================================================================ registry
const W = new LauncherWorld(), A = W.feed(0xb7), B = W.feed(0xc8);
{
  const un = W.source(0xd9), stranger = W.stranger;
  W.refused("FR1.register-by-stranger", W.registerFeedIx(un, stranger.publicKey), [stranger], E.notAuthorized);
  { const kp = { ...un, key: Keypair.generate().publicKey }; W.post(kp, P); W.refused("FR2.pyth-keypair-account", W.registerFeedIx(kp), [W.owner_], E.notPushFeed); }
  W.refused("FR4.duplicate", W.registerFeedIx(A), [W.owner_], E.badRegistry);
  W.post(un, P, { owner: uniq(8) }); W.refused("FR5.owner-not-allowlisted", W.registerFeedIx(un), [W.owner_], E.feedNotAllowed); W.post(un, P);
  for (const t of [2, 3]) W.refused(`FR6.type-${t}-not-pinnable`, W.registerFeedIx(un, W.owner_.publicKey, t), [W.owner_], E.notPinnable);
  W.refused("FR7.retire-by-stranger", LC.retireFeed(W.launcher, { cfg: W.lcfg.publicKey, registry: W.registry.publicKey, protocolOwner: stranger.publicKey, idx: 0 }), [stranger], E.notAuthorized);
  W.refused("U8.refresh-by-stranger", LC.refreshFeed(W.launcher, { cfg: W.lcfg.publicKey, registry: W.registry.publicKey, protocolOwner: stranger.publicKey, feed: A.key, idx: 0, bump: A.bump }), [stranger], E.notAuthorized);
  W.refused("U9.refresh-other-account", LC.refreshFeed(W.launcher, { cfg: W.lcfg.publicKey, registry: W.registry.publicKey, protocolOwner: W.owner_.publicKey, feed: B.key, idx: 0, bump: B.bump }), [W.owner_], E.badRegistry);
}

// ================================================================ LaunchMarket
{
  const l = W.prepare(W.plan(A, 1)), S = W.signers(l), other = W.plan(A, 1), ok = () => W.launchIx(l);
  W.refused("L1.fee-below-floor", W.launchIx(l, { terms: { tradeFeeBps: 9n } }), S, E.feeTooLow);
  W.refused("L1.foreign-split-pda", W.launchIx(l, { splitPda: other.split }), S, E.badSplitPda);
  { // the right hash with a bump that is not the canonical one
    let b = LC.deriveSplitPda(W.launcher, l.record.publicKey)[1] - 1, k: PublicKey | null = null;
    for (; b >= 0 && !k; b--) try { k = PublicKey.createProgramAddressSync([LC.SPLIT_SEED, l.record.publicKey.toBuffer(), Buffer.from([b])], W.launcher); } catch { /* on the curve */ }
    W.refused("L1.split-pda-noncanonical", W.launchIx(l, { splitPda: k!, bump: b + 1 }), S, E.badSplitPda); }
  W.refused("L1.split-bump-byte-mismatch", poke(ok(), 1, ok().data[1] - 1), S, E.badSplitPda);
  W.refused("L1.buffer-bump-byte-mismatch", poke(ok(), 2, ok().data[2] - 1), S, E.badBufferAuth);
  W.refused("L1.oracle-bump-byte-mismatch", poke(ok(), 4, ok().data[4] - 1), S, E.badAdapter);
  W.refused("L1.foreign-buffer-auth", W.launchIx(l, { terms: { bufferAuth: l.creator.publicKey } }), S, E.badBufferAuth);
  W.refused("L1.buffer-pool-wrong-delay", W.launchIx(l, { terms: { bufferAuth: LC.deriveBufferPool(W.insurance, l.market.publicKey, 150n, 1501n)[0] } }), S, E.badBufferAuth);
  W.refused("L1.no-buffer-auth", W.launchIx(l, { terms: { bufferAuth: PublicKey.default } }), S, E.badBufferAuth);
  W.refused("L1.insurance-auth-set", W.launchIx(l, { terms: { insuranceAuth: l.creator.publicKey } }), S, E.badInsuranceAuth);
  W.refused("L1.oracle-auth-wallet", W.launchIx(l, { oracleAuth: W.stranger.publicKey }), S, E.badAdapter);
  W.refused("L1.oracle-auth-other-cfg", W.launchIx(l, { oracleAuth: other.auth }), S, E.badAdapter);
  W.refused("L1.oracle-class-2", W.launchIx(l, { oracleClass: 2 as any }), S, E.badAdapter);
  W.refused("L1.oracle-of-the-other-class", W.launchIx(l, { oracleClass: 0 }), S, E.badAdapter);
  W.refused("L1.core-validates-params", W.launchIx(l, { terms: { mmBps: 300n } }), S, null, "five steps of 50 bps and the fee need 305");
  W.refused("L1.market-does-not-sign", flags(ok(), 5, { isSigner: false }), [l.record, l.creator], null);
  W.refused("L1.record-does-not-sign", flags(ok(), 1, { isSigner: false }), [l.market, l.creator], null);
  W.refused("L1.creator-does-not-sign", flags(ok(), 2, { isSigner: false }), [l.market, l.record], null);
  W.refused("L1.other-core", W.launchIx(l, { percolator: W.insurance }), S, E.progMismatch);
  W.refused("L1.other-mint", W.launchIx(l, { mint: uniq(4) }), S, E.mintMismatch);
  { const d2 = W.fresh(W.core, DEX_SIZE); const v = PublicKey.findProgramAddressSync([Buffer.from("dvlt"), d2.publicKey.toBuffer()], W.core)[0];
    W.must(W.ix([0, 0], [w(d2.publicKey, true), w(W.payer.publicKey, true), r(W.mint), w(v), r(TOKEN), r(SystemProgram.programId)]), [d2]);
    W.refused("L1.other-dex", W.launchIx(l, { dex: d2.publicKey }), S, E.dexMismatch); }
  for (const n of [175, 177, 184]) W.refused(`L1.data-of-${n}-bytes`, new TransactionInstruction({ ...ok(), data: Buffer.concat([ok().data, Buffer.alloc(8)]).subarray(0, n) }), S, null);
  for (let i = 1; i < 9; i++) W.refused(`AL.launch-${i}`, alias(ok(), i, i - 1), S, null);
  { const g = Keypair.generate(), q = W.prepare(W.plan(A, 1));
    W.refused("392.launch-record-without-lamports", [...ghost(g, W.launcher, LC.MARKET_RECORD_SIZE), W.launchIx({ ...q, record: g, split: LC.deriveSplitPda(W.launcher, g.publicKey)[0] })], [q.market, g, q.creator], null);
    W.refused("392.launch-market-without-lamports", [...ghost(g, W.core, MARKET_SIZE), W.launchIx({ ...q, market: g, pool: LC.deriveBufferPool(W.insurance, g.publicKey, 150n, 1500n)[0] })], [g, q.record, q.creator], null); }
  const n = LC.parseLauncherCfg(W.data(W.lcfg.publicKey)).marketCount, real = W.plan(A, 1), sent = W.must([...W.accountIxs(real), W.launchIx(real)], W.signers(real)); W.markets.push(real.market.publicKey);
  const m = W.data(real.market.publicKey), rec = W.rec(real);
  check("L1.launch-birth", W.of(real.market.publicKey, "markPrice") === 0n && W.of(real.market.publicKey, "tradeFeeBps") === 100n && W.of(real.market.publicKey, "maxFrontBps") === 0n && key(m, MKT.oracleAuth).equals(real.auth), "no price at launch, the oracle is the relay PDA");
  const keyOf = (f: string) => key(m, MKT[f]);
  check("L1.who-gets-what", keyOf("rewardRecipient").equals(real.split) && keyOf("bufferAuth").equals(real.pool) && keyOf("insuranceAuth").equals(PublicKey.default) && keyOf("rentTo").equals(real.creator.publicKey), "fees: split PDA, buffer: pool, insurance key: nobody, rent: creator");
  check("L1.record", rec.verified === 0 && rec.creator.equals(real.creator.publicKey) && rec.market.equals(real.market.publicKey) && rec.marketId === W.of(real.market.publicKey, "marketId") && rec.protocolBps === 3000n && rec.bufferBps === 2000n && rec.adapterCfg.equals(real.oracleCfg.publicKey) && rec.oracleClass === 1);
  check("L1.cfg-count", LC.parseLauncherCfg(W.data(W.lcfg.publicKey)).marketCount === n + 1n);
  check("L1.fits-one-transaction", sent.bytes <= 1232, `${sent.bytes} bytes, ${sent.cu} CU`); console.log(`LaunchMarket with both accounts: ${sent.bytes} bytes, ${sent.cu} CU`);
  W.refused("L1.launch-twice", W.launchIx(real), W.signers(real), null);
  W.refused("L1.op4-is-gone", new TransactionInstruction({ programId: W.launcher, keys: W.launchIx(real).keys, data: Buffer.from([4]) }), W.signers(real), null);
  check("L1.client-unverified-not-ours", (() => { W.set(real.oracleCfg.publicKey, Buffer.alloc(RELAY_CFG_SIZE), W.relay); W.must([W.oracleIx(real), W.poolIx(real)], [real.oracleCfg]); return !W.ours(real).ours; })());
  const s300 = W.prepare(W.plan(A, 0, { maxStaleness: 315n })); W.refused("L1.adapter-ms315-launch-refused", W.launchIx(s300), W.signers(s300), E.markTerms);
  const s316 = W.prepare(W.plan(A, 0, { maxStaleness: 316n })); W.must(W.launchIx(s316), W.signers(s316)); W.markets.push(s316.market.publicKey); check("L2.adapter-ms316-launch-ok", true);
}

// ================================================================ Activate, relay class
let relayed: Launch;
{
  W.post(A, P); const l = relayed = W.launch(A, 1), M = l.market.publicKey;
  W.refused("A0.no-price-yet", W.activateIx(l), [], null);
  W.wait(1); W.price(l, P);
  W.refused("A1.other-oracle-cfg", withKey(W.activateIx(l), 3, uniq(3)), [], E.badAdapter);
  W.refused("A6.other-registry-entry", W.activateIx(l, { legs: [{ feed: A.key, idx: W.idx(B) }] }), [], E.feedNotRegistered);
  W.refused("A6.other-feed-account", W.activateIx(l, { legs: [{ feed: B.key, idx: l.idx }] }), [], E.feedNotRegistered);
  W.refused("A0.other-pool", W.activateIx(l, { bufPool: uniq(2) }), [], E.badBufferAuth);
  for (let i = 1; i < 7; i++) W.refused(`AL.activate-${i}`, alias(W.activateIx(l), i, i - 1), [], null);
  W.post(A, 103_000_000n); W.refused("MR1.relay-mark-off-source", W.activateIx(l), [], E.markOffFeed);
  W.post(A, P, { conf: 2_000_001n }); W.refused("W1.wide-confidence-refused", W.activateIx(l), [], E.markOffFeed);
  W.post(A, P, { ts: W.ts - 61n }); W.refused("A2.stale-source", W.activateIx(l), [], null); W.post(A, P);
  { const age = W.of(M, "lastOracleSlot"); W.setMarket(M, { lastOracleSlot: W.slot - 564n }); W.refused("S1.mark-too-old", W.activateIx(l), [], E.markStale); W.setMarket(M, { lastOracleSlot: age }); }
  W.must(W.activateIx(l)); check("A4.activated-relay-class", W.rec(l).verified === 2 && W.ours(l).ours, W.ours(l).why); W.refused("A4.activate-twice", W.activateIx(l), [], E.alreadyActive);

  const bad = (id: string, o: any, code: number | null, terms: Partial<LC.LaunchParams> = {}) => { W.post(A, P); const q = W.launch(A, 1, terms, o); W.wait(1); W.price(q, P); W.refused(id, W.activateIx(q), [], code); };
  bad("A1.guardian-is-not-protocol", { guardian: W.stranger.publicKey }, E.badRelay);
  bad("H1.relay-conf-49bps", { maxConfBps: 49n }, E.oracleTerms); bad("H1.relay-conf-201bps", { maxConfBps: 201n }, E.oracleTerms); bad("H2.relay-age-59s", { maxSourceAge: 59n }, E.oracleTerms);
  bad("RT.relay-mult-too-small", { multBps: 4_999n }, E.oracleTerms); bad("RT.relay-mult-too-large", { multBps: 20_001n }, E.oracleTerms); bad("RT.relay-slow-average", { ewmaAlphaBps: 4_999n }, E.oracleTerms);
  bad("MT.staleness-299", {}, E.markTerms, { maxStaleness: 299n }); bad("MT.staleness-1501", {}, E.markTerms, { maxStaleness: 1501n }); bad("MT.max-move-101", {}, E.markTerms, { maxMoveBps: 101n, mmBps: 700n, imBps: 1000n });
  bad("MT.funding-cap-101", {}, E.markTerms, { fundingCfg: packFunding({ max: 101n }) });
  { W.post(B, 15_000n); const q = W.launch(B, 1, { maxMoveBps: 2n }); W.wait(1); W.price(q, 15_000n); W.refused("R1.no-room-for-a-step", W.activateIx(q), [], E.markResolution); W.post(B, P); }
  { // a relay cfg for another market
    W.post(A, P); const x = W.launch(A, 1), y = W.launch(A, 1); W.wait(1); W.price(x, P); W.price(y, P); W.patch(x.oracleCfg.publicKey, (b) => W.data(y.oracleCfg.publicKey).copy(b, 232, 232, 272)); W.refused("A1.relay-bound-to-other-market", W.activateIx(x), [], E.badRelay); }
  { // the pool must exist
    W.post(A, P); const q = W.plan(A, 1); W.must([...W.accountIxs(q), W.launchIx(q)], W.signers(q)); W.markets.push(q.market.publicKey); W.set(q.oracleCfg.publicKey, Buffer.alloc(RELAY_CFG_SIZE), W.relay); W.must(W.oracleIx(q), [q.oracleCfg]); W.wait(1); W.price(q, P);
    W.refused("A0.pool-not-created", W.activateIx(q), [], E.badBufferAuth); W.must(W.poolIx(q)); W.must(W.activateIx(q)); check("A0.pool-created", W.rec(q).verified === 2); }
}

// ================================================================ Activate, adapter class; and a pair
let adapted: Launch;
{
  W.post(A, P); const l = adapted = W.live(A, 0, { maxStaleness: 600n }); check("A2.activated", W.rec(l).verified === 1 && W.ours(l).ours, W.ours(l).why);
  const bad = (id: string, o: any, code: number | null) => { W.post(A, P); const q = W.launch(A, 0, {}, o); W.wait(1); W.price(q, P); W.refused(id, W.activateIx(q), [], code); };
  bad("H1.adapter-conf-3bps-refused", { maxConf: 49n }, E.oracleTerms); bad("H2.adapter-age-5s-refused", { maxAge: 5n }, E.oracleTerms); bad("HY.after-hours-refused", { hybrid: true, alpha: 10_000n }, E.oracleTerms); bad("FB.funding-6bps-a-step", { fundingBps: 6n }, E.markTerms);
  { const q = W.launch(A, 0), other = W.launch(A, 0); W.wait(1); W.price(q, P); W.price(other, P); W.refused("A1.foreign-adapter", withKey(W.activateIx(q), 3, other.oracleCfg.publicKey), [], E.badAdapter);
    W.wait(151); W.post(A, P); W.refused("S1.activate-stale-mark-refused", W.activateIx(q), [], E.markStale); W.must([...W.priceIxs(q), W.activateIx(q)]); check("S2.crank-then-activate-ok", W.rec(q).verified === 1); }
  // base over quote
  W.post(A, 300_000_000n); W.post(B, 200_000_000n); const q = W.launch(A, 0, {}, {}, B); W.wait(1); W.post(A, 300_000_000n); W.post(B, 200_000_000n); W.must(W.priceIxs(q));
  check("V1.ratio", W.of(q.market.publicKey, "markPrice") === 1_500_000n); W.refused("V1.quote-leg-missing", W.activateIx(q, { legs: [{ feed: A.key, idx: q.idx }] }), [], null); W.must(W.activateIx(q)); check("V1.pair-is-ours", W.ours(q).ours, W.ours(q).why);
  W.post(B, 210_000_000n); W.must(W.markIx(q)); check("D6.ratio-quote-leg-deviation", W.rec(q).verified === 0);
  { const g = Keypair.generate(), z = W.prepare(W.plan(A, 0)); W.post(A, P); const z2 = { ...z, oracleCfg: g, auth: W.oracleAuth(g.publicKey) };
    W.refused("392.adapter-without-lamports", [W.launchIx(z2), ...ghost(g, W.adapter, ADAPTER_SIZE), W.oracleIx(z2)], [...W.signers(z), g], null); }
}

// ================================================================ how a label is lost, and how not
{
  const strip = (l: Launch) => W.rec(l).verified === 0, again = (l: Launch) => { W.wait(1); W.price(l, P); W.must(W.activateIx(l)); };
  for (const [nm, l] of [["relay", relayed], ["adapter", adapted]] as const) {
    W.wait(1); W.price(l, P); if (strip(l)) W.must(W.activateIx(l));
    W.refused(`C2.${nm}-fresh-label-kept`, W.markIx(l), [], E.stillValid); W.refused(`C2.${nm}-fresh-label-kept-short`, W.markShortIx(l), [], E.stillValid); W.refused(`U3.${nm}-unverify-still-valid`, W.unverifyIx(l), [], E.stillValid);
    W.post(A, 102_000_000n); W.refused(`E1.${nm}-band-edge-kept`, W.markIx(l), [], E.stillValid);
    W.post(A, 102_100_000n); check(`C-D1.${nm}-client-drops-far-mark`, !W.ours(l).ours); W.must(W.markIx(l)); check(`D1.${nm}-far-mark-stripped`, strip(l)); again(l);
    { const forged = { key: Keypair.generate().publicKey, feedId: A.feedId }; W.post(forged, 200_000_000n); W.refused(`D2.${nm}-forged-feed-cannot-strip`, withKey(W.markIx(l), 4, forged.key), [], null); }
    W.post(A, 200_000_000n, { conf: 100_000_000n }); W.refused(`W1.${nm}-one-wide-print-kept`, W.markIx(l), [], E.stillValid);
    W.post(A, P, { ts: W.ts - 120n }); W.refused(`U2.${nm}-gap-under-grace-kept`, W.markIx(l), [], E.stillValid);
    W.post(A, P, { ts: W.ts - 181n }); W.must(W.markIx(l)); check(`RG1.${nm}-source-181s-stripped`, strip(l)); again(l);
    { const M = l.market.publicKey, lim = LC.unverifyAgeLimit(l.cls, 600n); const old = W.data(M);
      W.setMarket(M, { lastOracleSlot: W.slot - lim }); W.refused(`S1b.${nm}-mark-age-at-the-limit-kept`, W.markShortIx(l), [], E.stillValid);
      W.setMarket(M, { lastOracleSlot: W.slot - lim - 1n }); W.must(W.markShortIx(l)); check(`S2.${nm}-mark-age-past-the-limit-stripped`, strip(l)); W.set(M, old, W.core); again(l);
      // identity: the market of the record is no longer the one at that address
      W.setMarket(M, { marketId: 999n }); check(`I2.${nm}-client-sees-another-market`, !W.ours(l).ours); W.refused(`I2.${nm}-no-fee-from-a-new-market`, W.distributeIx(l, W.payees(l)), [], E.mktMismatch); W.must(W.markShortIx(l)); check(`I2.${nm}-re-created-market-stripped`, strip(l));
      W.wait(1); W.set(M, old, W.core); again(l);
      const a = W.get(M)!; W.set(M, a.data, uniq(6)); W.must(W.markShortIx(l)); check(`X5.${nm}-foreign-owner-stripped`, strip(l)); W.set(M, a.data, W.core); W.wait(1); again(l); }
  }
  // the protocol retires the feed: anybody drops the labels; a refresh revives it
  W.must(LC.retireFeed(W.launcher, { cfg: W.lcfg.publicKey, registry: W.registry.publicKey, protocolOwner: W.owner_.publicKey, idx: W.idx(A) }), [W.owner_]);
  check("U4.label-drops-at-retire", !W.ours(relayed).ours); W.must(W.unverifyIx(relayed)); W.must(W.unverifyIx(adapted)); check("U5.unverify-after-retire", strip(relayed) && strip(adapted));
  W.wait(1); W.price(relayed, P); W.refused("U6.activate-retired", W.activateIx(relayed), [], E.feedNotRegistered); W.refused("U7.reregister-retired", W.registerFeedIx(A), [W.owner_], E.badRegistry);
  W.must(LC.refreshFeed(W.launcher, { cfg: W.lcfg.publicKey, registry: W.registry.publicKey, protocolOwner: W.owner_.publicKey, feed: A.key, idx: W.idx(A), bump: A.bump }), [W.owner_]); again(relayed); again(adapted); check("U11.reactivate-after-refresh", W.ours(relayed).ours && W.ours(adapted).ours);
  // halt: the creator cannot, the protocol can, and a halted relay is not a verified one
  const x = W.relayOf(relayed); W.refused("H0.creator-cannot-halt", W.haltIx(x.cfg, true, relayed.creator.publicKey), [relayed.creator], null);
  W.must(W.haltIx(x.cfg, true, W.owner_.publicKey), [W.owner_]); W.wait(1); W.post(A, P); W.refused("H1.crank-refused-while-halted", W.priceIxs(relayed), [], null); check("H1.client-drops-halted", !W.ours(relayed).ours);
  W.must(W.markIx(relayed)); check("RH1.unverify-halted-relay", strip(relayed));
  W.refused("RH1.nobody-activates-it-while-halted", W.activateIx(relayed), [], E.badRelay);
  { const y = W.launch(A, 1); W.wait(1); W.price(y, P); const c = W.relayOf(y).cfg; W.must(W.haltIx(c, true, W.owner_.publicKey), [W.owner_]); W.refused("RH1.nor-for-the-first-time", W.activateIx(y), [], E.badRelay);
    W.must(W.haltIx(c, false, W.owner_.publicKey), [W.owner_]); W.send(W.activateIx(y)); check("RH1.the-same-one-after-the-halt", W.rec(y).verified === 2); }
  W.wait(1); W.must(W.haltIx(x.cfg, false, W.owner_.publicKey), [W.owner_]); W.wait(1); W.price(relayed, P); W.send(W.activateIx(relayed)); check("RH2.reactivate-after-unhalt", W.rec(relayed).verified === 2);
  { // the oracle of the record's bump byte: an all-zero byte is not proof
    const o = W.data(relayed.record.publicKey); W.patch(relayed.record.publicKey, (b) => { b[7] = 0; }); W.must(W.markShortIx(relayed)); check("X1.bump0-fails-closed", strip(relayed)); again(relayed); check("X1.then-reactivates", W.data(relayed.record.publicKey)[7] === o[7]); }
}

// ================================================================ fees: who gets how much, to the last unit
for (const cls of [1, 0] as const) {
  const nm = cls ? "relay" : "adapter"; W.post(A, P); const l = W.live(A, cls), M = l.market.publicKey, t = W.payees(l), a = W.owner(10_000n * U), b = W.owner(10_000n * U);
  W.refused(`D0.${nm}-nothing-accrued`, W.distributeIx(l, t), [], E.nothingAccrued);
  // relay market: somebody holds a share of the pool; adapter market: nobody does, and the protocol gets the buffer's part
  const held = cls === 1, stake = held ? 100n * U : 0n; if (held) W.stake(l, stake);
  let sumP = 0n, sumB = 0n, sumC = 0n;
  for (const units of [10n * U, 1n, 3n * U + 7n, 123_457n]) {
    W.trade(M, a, b, units); const fee = W.of(M, "rewardAccrued"); if (fee === 0n) { check(`T1.${nm}-fee-${units}`, false, "no fee"); continue; }
    const buf = W.of(M, "buffer"), vault = W.balance(W.vault), s = W.must(W.distributeIx(l, t)), p0 = (fee * 3000n) / 10_000n, q0 = (fee * 2000n) / 10_000n, c = fee - p0 - q0, p = held ? p0 : p0 + q0, q = held ? q0 : 0n; sumP += p; sumB += q; sumC += c;
    check(`D2.${nm}-split-exact-${units}`, W.balance(t.protocol) === sumP && W.balance(t.creator) === sumC && W.of(M, "buffer") === buf + q && W.balance(t.transit) === 0n && W.of(M, "rewardAccrued") === 0n && vault - W.balance(W.vault) === p + c && W.conserved(), `fee ${fee}: ${p}/${q}/${c}, ${s.cu} CU`);
  }
  const rec = W.rec(l); check(`D2.${nm}-record-adds-up`, rec.cumProtocol === sumP && rec.cumBuffer === sumB && rec.cumCreator === sumC && rec.distributions === 4n);
  W.trade(M, a, b, U); const u = W.payees(l), swap = (o: Partial<typeof u>) => W.distributeIx(l, { ...u, ...o }), theirs = W.token(W.stranger.publicKey, 0n);
  W.refused(`D1.${nm}-protocol-slot-wrong-owner`, swap({ protocol: theirs }), [], E.badDestination); W.refused(`D1.${nm}-creator-slot-wrong-owner`, swap({ creator: theirs }), [], E.badDestination); W.refused(`D1.${nm}-swapped-destinations`, swap({ protocol: u.creator, creator: u.protocol }), [], E.badDestination);
  W.refused(`D1.${nm}-buffer-transit-wrong-owner`, swap({ transit: theirs }), [], E.badDestination); W.refused(`D1.${nm}-other-mint`, swap({ creator: W.token(l.creator.publicKey, 0n, uniq(1)) }), [], E.badDestination);
  { const frozen = W.token(l.creator.publicKey, 0n); W.patch(frozen, (d) => { d[108] = 2; }); W.refused(`D1.${nm}-frozen-destination`, swap({ creator: frozen }), [], E.badDestination); }
  W.refused(`D1.${nm}-token-2022`, withKey(W.distributeIx(l, u), 10, TOKEN_2022), [], null);
  W.refused(`T2.${nm}-direct-claim-refused`, W.ix(Buffer.concat([Buffer.from([21]), le(0n)]), [r(W.dex), w(M), r(l.creator.publicKey, true), r(W.mint), w(W.vault), w(u.creator), r(TOKEN)]), [l.creator], null);
  W.refused(`D1.${nm}-record-of-another-market`, withKey(W.distributeIx(l, u), 1, (cls ? adapted : relayed).record.publicKey), [], null);
  for (let i = 1; i < 13; i++) W.refused(`AL.${nm}-distribute-${i}`, alias(W.distributeIx(l, u), i, i - 1), [], null);

  // ---- the end: silence, wind-down, everybody closes, what is left has an owner, and the rent goes back to the creator ----
  W.wait(601); W.must(W.windDownIx(M)); check(`E.${nm}-winds-down`, W.of(M, "status") === BigInt(WINDDOWN)); W.must(W.markShortIx(l)); check(`W1.${nm}-unverify-winddown`, W.rec(l).verified === 0); W.refused(`ST1.${nm}-activate-winddown-refused`, W.activateIx(l), [], E.mktNotActive);
  const size = 10n * U + 1n + 3n * U + 7n + 123_457n + U; W.trade(M, b, a, size, 0n, true); check(`E.${nm}-flat`, W.leg(a.pfl, M) < 0 && W.leg(b.pfl, M) < 0);
  const p0 = W.balance(t.protocol), c0 = W.balance(t.creator); W.must(W.resolveIx(M)); check(`R0.${nm}-resolved`, W.of(M, "status") === BigInt(RESOLVED));
  const left = W.of(M, "rewardAccrued"), kept = W.of(M, "buffer"); W.refused(`E.${nm}-close-waits-for-the-fees`, W.closeMarketIx(M, l.creator.publicKey), [], null);
  W.must(W.distributeIx(l, t)); const pc = (left * 3000n) / 10_000n + (held ? 0n : (left * 2000n) / 10_000n), bc = held ? (left * 2000n) / 10_000n : 0n;
  // With stakers the part is kept for them (`record.kept`, one unit of it in the market) instead of paid into the buffer.
  check(`R1.${nm}-resolved-buffer-share-${held ? "to-the-stakers" : "to-protocol"}`, W.balance(t.protocol) - p0 === pc && W.balance(t.creator) - c0 === left - pc - bc && W.of(M, "buffer") === kept && W.of(M, "rewardAccrued") === (held ? 1n : 0n) && W.rec(l).kept === (held ? bc - 1n : 0n) && W.conserved(), `${left}`);
  check(`R1.${nm}-the-buffer-holds-the-stake-and-its-part`, kept === stake + sumB, `${kept} in the buffer`);
  if (held) W.refused(`E.${nm}-close-with-money-in-the-buffer`, W.closeMarketIx(M, l.creator.publicKey), [], null, "the stakers' money is still in it");
  else { W.must(W.closeMarketIx(M, l.creator.publicKey)); check(`E.${nm}-closes-without-stakers`, W.get(M) === null); W.markets = W.markets.filter((k) => !k.equals(M)); }
}
{ // a market whose fees never came: it closes, the rent goes to the creator and to nobody else
  W.post(A, P); const l = W.live(A, 1), M = l.market.publicKey; W.wait(601); W.must(W.windDownIx(M)); W.must(W.resolveIx(M)); W.refused("E.rent-only-to-the-creator", W.closeMarketIx(M, W.stranger.publicKey), [], null);
  const rent = W.get(M)!.lamports, had = W.get(l.creator.publicKey)!.lamports; W.must(W.closeMarketIx(M, l.creator.publicKey)); check("E.rent-back-to-the-creator", W.get(M) === null && W.get(l.creator.publicKey)!.lamports === had + rent);
  W.must(W.markShortIx(l)); check("X3.closed-market-stripped", W.rec(l).verified === 0); W.markets = W.markets.filter((k) => !k.equals(M));
}
{ // a launcher with a gate: Core's noop.so stands in for the gate program, so only the launcher's side is tested here
  const gateProg = Keypair.generate().publicKey, gateCfg = Keypair.generate().publicKey, V = new LauncherWorld({ gateCfg }); V.program(gateProg, CORE_DIR, "noop.so"); V.set(gateCfg, Buffer.alloc(8), gateProg);
  const F = V.feed(0xb7), l = V.prepare(V.plan(F, 1)), S = V.signers(l), permit = Keypair.generate().publicKey; V.set(permit, Buffer.alloc(8), gateProg);
  const fake = Keypair.generate().publicKey; V.set(fake, Buffer.alloc(8), gateProg);
  V.refused("GT.no-gate-accounts", V.launchIx(l), S, "NotEnoughAccountKeys"); V.refused("GT.other-gate-cfg", V.launchIx(l, { gate: { gateProg, gateCfg: fake, permit } }), S, E.gateMismatch);
  V.refused("GT.other-gate-program", V.launchIx(l, { gate: { gateProg: V.relay, gateCfg, permit } }), S, E.gateMismatch);
  const ix = V.launchIx(l, { gate: { gateProg, gateCfg, permit } }), sent = V.must(ix, S), msg = V.tx([ix], S).keys, call = sent.inner().find((x) => msg[x.programIdIndex()].equals(gateProg));
  check("GT.gate-called-with-its-list", !!call && Buffer.from(call.data()).equals(Buffer.from([6])) && [...call.accounts()].map((i: number) => msg[i].toBase58()).join() === [gateCfg, permit, l.split, l.record.publicKey, l.market.publicKey].map((k) => k.toBase58()).join(), "op 6: cfg, permit, split PDA (signs), record, market");
}
{ // the settings of the public launch: largest step 6 bps, funding at most 5 bps per 8 h, trading fee 10 bps (the minimum of this cfg; 5 or more is the plan), no premium decay, a relay market
  const V = new LauncherWorld(), F = V.feed(0xb7), T = { maxMoveBps: 6n, tradeFeeBps: 10n, fundingCfg: packFunding({ base: 100n, max: 5n }) };
  { const q = V.prepare(V.plan(F, 1, { ...T, tradeFeeBps: 9n })); V.refused("PL.fee-below-the-launcher-minimum", V.launchIx(q), V.signers(q), null, "this launcher cfg asks for 10 bps"); }
  const l = V.live(F, 1, T, P, { minFundDt: 10n, maxConfBps: 100n }), M = l.market.publicKey, a = V.owner(10_000n * U), b = V.owner(10_000n * U); check("PL.launch-and-verify", V.rec(l).verified === 2 && V.ours(l).ours, V.ours(l).why ?? "");
  V.trade(M, a, b, 10n * U); V.wait(1); V.price(l, 101_000_000n); check("PL.next-slot-step-is-3-bps", V.of(M, "markPrice") === 100_030_000n, `${V.of(M, "markPrice")}`);
  V.wait(2); V.price(l, 101_000_000n); check("PL.full-step-is-6-bps", V.of(M, "markPrice") === 100_090_018n, `${V.of(M, "markPrice")}`);
  const mark = V.of(M, "markPrice"), paid0 = V.cfg({ cfg: l.oracleCfg.publicKey }).cumFundK, k0 = V.of(M, "kLong"); for (let i = 0; i < 120; i++) { V.wait(60); V.price(l, mark); }
  const c = V.cfg({ cfg: l.oracleCfg.publicKey }), sent = c.cumFundK - paid0; check("PL.longs-pay-what-the-relay-counts", sent > 0n && V.of(M, "markPrice") === mark && BigInt.asIntN(64, V.of(M, "kLong") - k0) === -sent, `sent ${sent} index units in 7,200 slots`);
  check("PL.funding-rate-is-the-base-and-the-lean", sent <= (mark * 500n * 7_200n) / 7_200_000n + 60n * 500n * mark / 7_200_000n && sent >= (mark * 100n * 7_000n) / 7_200_000n, `${sent}`);
  V.refresh(a); V.refresh(b); V.trade(M, b, a, 10n * U, 0n, true); V.must(V.distributeIx(l, V.payees(l))); check("PL.closed-and-paid-out", V.of(M, "oiLong") === 0n && V.of(M, "rewardAccrued") === 0n && V.conserved());
}
check("Z.vault-holds-what-the-records-say", W.conserved()); check("Z.markets-stay-active", W.of(relayed!.market.publicKey, "status") === BigInt(ACTIVE));
finish("launcher");
