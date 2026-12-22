/**
 * PushFeed soak markets (Phase A, "Plan B"), idempotent, DEVNET ONLY (refuses any RPC whose genesis is not devnet's).
 * For each PushFeed feed of the setup manifest (e2e/pushfeed-devnet-setup.ts OUT): one Core market on the stack's Dex, launched through the
 * Launcher (LaunchMarket, oracle class 0 = Toly OracleAdapter), Toly InitAdapter on the feed (feed type 0 = Custom FEED record, no feed-id pin),
 * an InsuranceModule buffer pool, then one adapter Crank; shows Core's mark and lastOracleSlot before and after, next to the feed price.
 * The current Launcher refuses Custom feeds at Activate, so the markets stay un-activated (record.verified 0, "unverified"): expected for Phase A.
 * Adapter terms follow the feed's set on chain: maxFeedAge (slots) = set.maxAgeSlots + MARGIN_SLOTS, maxConfBps = ceil(confCapBps * (1e4 + bandBps) / 1e4) (PF13: a written record can carry conf = confCap*(1+band) of its price; tests/pushfeed_adapter.rs Q13: 101 lands, 100 does not at confCap 100 / band 100).
 * The Core price units are the feed's own units (feed unitExp: SOL -6, JUP -9, BONK -12 = one market base unit is 1e0 / 1e3 / 1e6 tokens); no rescaling.
 *
 * Usage: tsx e2e/pushfeed-soak-markets.ts PUSHFEED_MANIFEST OUT [FEED ...]          create what is missing, crank once, write OUT
 *        MODE=crank tsx e2e/pushfeed-soak-markets.ts PUSHFEED_MANIFEST OUT [FEED ...]  one crank pass over the markets in OUT (for a cranker job)
 * Env: RPC_FILE (file whose first url is used; never printed) or SOLANA_RPC_URL, STACK_MANIFEST (public stack manifest, default the soak's),
 *      FUNDER (key file, devnet test key; pays rent, mints test USDC), KEYS_DIR (creator + per-market keys, created 0600, never printed),
 *      SDK_SRC (percolator-sdk-lean entry, read only), MARGIN_SLOTS (75), FUND_USDC (10: test USDC deposited once into the creator portfolio, 0 = skip),
 *      MAX_MOVE_BPS (50), MAX_STALENESS (600), MAX_OI_USD (100000).
 * OUT: {network, creator, creatorPortfolio, markets: {feed: {market, record, adapterCfg, bufPool, marketId, setAddress, feedAddress, terms, sigs, crank}}}.
 */
import fs from "node:fs";
import path from "node:path";
import { Connection, Keypair, PublicKey, SystemProgram, SYSVAR_CLOCK_PUBKEY, TransactionInstruction } from "@solana/web3.js";
import { createAssociatedTokenAccountInstruction, createMintToInstruction, getAssociatedTokenAddressSync } from "@solana/spl-token";
import * as pf from "../client/pushfeed.js";

const HOME = process.env.HOME!;
const DEVNET_GENESIS = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";
const MODE = process.env.MODE ?? "create";
const [PF_MANIFEST, OUT, ...ONLY] = process.argv.slice(2);
if (!PF_MANIFEST || !OUT || !["create", "crank"].includes(MODE)) { console.error("usage: [MODE=create|crank] tsx e2e/pushfeed-soak-markets.ts PUSHFEED_MANIFEST OUT [FEED ...]"); process.exit(2); }
const STACK = process.env.STACK_MANIFEST ?? `${HOME}/leanmig/svc/lean-devnet/stack-manifest.public.json`;
const SDK_SRC = process.env.SDK_SRC ?? `${HOME}/leanmig/work/percolator-sdk-lean/lean/src/index.ts`;
const KEYS = process.env.KEYS_DIR ?? `${HOME}/leanmig/keys/devnet-companions/pushfeed-soak`;
const FUNDER_FILE = process.env.FUNDER ?? `${HOME}/leanmig/keys/devnet-funder.json`;
const MARGIN = BigInt(process.env.MARGIN_SLOTS ?? "75");
const FUND_USDC = BigInt(process.env.FUND_USDC ?? "10");
const MAX_MOVE = BigInt(process.env.MAX_MOVE_BPS ?? "50"), MAX_STALE = BigInt(process.env.MAX_STALENESS ?? "600"), MAX_OI_USD = BigInt(process.env.MAX_OI_USD ?? "100000");
const U = 1_000_000n;
const ADAPTER_CFG_SIZE = 312, FEED_TYPE_CUSTOM = 0;

const sleep = (ms: number) => new Promise<void>((r) => setTimeout(r, ms));
const readKp = (f: string) => Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(f, "utf8"))));
function keyFile(name: string): Keypair {
  const f = path.join(KEYS, `${name}.json`);
  if (!fs.existsSync(f)) { fs.mkdirSync(KEYS, { recursive: true, mode: 0o700 }); fs.writeFileSync(f, JSON.stringify(Array.from(Keypair.generate().secretKey)), { mode: 0o600 }); }
  return readKp(f);
}
// urls: RPC_FILE (first = keyed, rest public; never printed) or SOLANA_RPC_URL; each attempt rotates to the next url, 429s back off
const URLS = process.env.RPC_FILE ? fs.readFileSync(process.env.RPC_FILE, "utf8").trim().split(/[\s,]+/).filter(Boolean) : [process.env.SOLANA_RPC_URL ?? "https://api.devnet.solana.com"];
if (URLS.some((u) => /mainnet/i.test(u))) throw new Error("refusing: mainnet url");
let urlIdx = 0;
const rpcFetch = async (_input: any, init: any): Promise<Response> => {
  let last: any;
  for (let i = 0; i < 24; i++) {
    try { const res = await fetch(URLS[(urlIdx + i) % URLS.length], init); if (res.status === 429 || res.status >= 500) { last = new Error(`rpc http ${res.status}`); await sleep(Math.min(10_000, 500 * 2 ** (i >> 1))); continue; } urlIdx = (urlIdx + i) % URLS.length; return res; } catch (e) { last = e; await sleep(500 * (i + 1)); }
  }
  throw last ?? new Error("rpc failed");
};
const conn = new Connection(URLS[0], { commitment: "confirmed", fetch: rpcFetch as any, disableRetryOnRateLimit: true });

const stack = JSON.parse(fs.readFileSync(STACK, "utf8"));
if (stack.genesisHash !== DEVNET_GENESIS) throw new Error("refusing: stack manifest is not devnet");
const pfm = JSON.parse(fs.readFileSync(PF_MANIFEST, "utf8"));
const pid = (n: string) => new PublicKey(stack.programs[n].id);
const P = pid("percolator"), OA = pid("oracle_adapter"), IM = pid("insurance_module"), LP = pid("launcher"), RP = pid("feed_relay"), RC = pid("risk_controller");
const DEX = new PublicKey(stack.singletons.dex), MINT = new PublicKey(stack.mint), LCFG = new PublicKey(stack.singletons.launcherCfg);
const PF_PROG = new PublicKey(pfm.program);

// the SDK is loaded in init() (this file is CommonJS under tsx: no top-level await)
let sdk: any, buildLegacyTx: any, customErrorCode: any, describeTxFailure: any, cdep: any, lean: any, cc: any;
async function init() {
  sdk = await import(SDK_SRC);
  ({ buildLegacyTx, customErrorCode, describeTxFailure } = sdk);
  cdep = sdk.companionDeploymentFromJson({ launcher: LP.toBase58(), feedRelay: RP.toBase58(), riskController: RC.toBase58(), launcherCfgs: [LCFG.toBase58()] });
  lean = new sdk.LeanClient(conn, sdk.deploymentFromManifest({ abi: "v2", ...stack.legacy }));
  cc = new sdk.CompanionClient(conn, cdep);
}

const acctOrNull = async (k: PublicKey) => { const i = await conn.getAccountInfo(k, "confirmed"); return i ? i : null; };
const clock = async () => { const c = (await conn.getAccountInfo(SYSVAR_CLOCK_PUBKEY, "confirmed"))!.data; return { slot: c.readBigUInt64LE(0), ts: c.readBigInt64LE(32) }; };
const oracleAuthOf = (cfg: PublicKey) => PublicKey.findProgramAddressSync([Buffer.from("orac"), cfg.toBuffer()], OA);
const w = (pubkey: PublicKey, isSigner = false) => ({ pubkey, isSigner, isWritable: true });
const r = (pubkey: PublicKey, isSigner = false) => ({ pubkey, isSigner, isWritable: false });

/** Toly OracleAdapter op 0 InitAdapter (60 B; layout as scenario-harness ix_adapter_init): cfg (signer, 312 B, owner OA), payer, percolator, market, feed. */
function adapterInit(cfg: PublicKey, payer: PublicKey, market: PublicKey, feed: PublicKey, maxFeedAge: bigint, maxConfBps: bigint) {
  const d = Buffer.alloc(60);
  d[0] = 0; d[1] = oracleAuthOf(cfg)[1]; d[2] = FEED_TYPE_CUSTOM; d[3] = 0;
  d.writeBigUInt64LE(maxFeedAge, 4); d.writeBigUInt64LE(maxConfBps, 12); d.writeBigUInt64LE(0n, 20); // feed id pin (28..60) stays zero: Custom has none
  return new TransactionInstruction({ programId: OA, keys: [w(cfg, true), r(payer), r(P), r(market), r(feed)], data: d });
}
/** Toly OracleAdapter op 1 Crank (permissionless). */
const adapterCrank = (cfg: PublicKey, market: PublicKey, feed: PublicKey) =>
  new TransactionInstruction({ programId: OA, keys: [w(cfg), w(market), r(feed), r(oracleAuthOf(cfg)[0]), r(P)], data: Buffer.from([1]) });

/** confirm by polling getSignatureStatuses (the websocket confirmTransaction path gets 429s on the free RPC) */
async function confirmHttp(sig: string, lastValid: number) {
  for (let i = 0; i < 90; i++) {
    const st = (await conn.getSignatureStatuses([sig])).value[0];
    if (st && (st.confirmationStatus === "confirmed" || st.confirmationStatus === "finalized")) return;
    if (st?.err) return; // landed with an error: the caller reads it from getTransaction
    if (i % 5 === 4 && (await conn.getBlockHeight("confirmed")) > lastValid) throw new Error(`Signature ${sig} has expired: block height exceeded`);
    await sleep(1000);
  }
  throw new Error(`timed out confirming ${sig}`);
}
const txs: any[] = [];
async function send(label: string, ixs: TransactionInstruction[], payer: Keypair, extra: Keypair[] = [], retries = 4) {
  for (let attempt = 1; ; attempt++) {
    let sig = "", err: any = null, logs: string[] = [];
    try {
      const { blockhash, lastValidBlockHeight } = await conn.getLatestBlockhash("confirmed");
      const tx = buildLegacyTx(ixs, { payer: payer.publicKey, blockhash, computeUnits: 1_400_000 });
      const need = new Set(tx.compileMessage().accountKeys.slice(0, tx.compileMessage().header.numRequiredSignatures).map((k: PublicKey) => k.toBase58()));
      tx.sign(...[payer, ...extra].filter((k, i, a) => need.has(k.publicKey.toBase58()) && a.findIndex((x) => x.publicKey.equals(k.publicKey)) === i));
      sig = await conn.sendRawTransaction(tx.serialize(), { skipPreflight: false, preflightCommitment: "confirmed" });
      await confirmHttp(sig, lastValidBlockHeight);
      for (let i = 0; i < 25; i++) { const t = await conn.getTransaction(sig, { commitment: "confirmed", maxSupportedTransactionVersion: 0 }); if (t) { err = t.meta?.err ?? null; logs = t.meta?.logMessages ?? []; break; } await sleep(300); }
    } catch (e: any) { err = String(e?.message ?? e).split("\n")[0].slice(0, 300); logs = (e?.logs ?? e?.transactionLogs ?? []).map(String); }
    if (!err) { txs.push({ label, sig }); console.log(`  ${label}: ${sig}`); return sig; }
    const e2 = { message: typeof err === "string" ? err : JSON.stringify(err), logs };
    let code: any = null, name: any = null;
    try { code = customErrorCode(e2) ?? err?.InstructionError?.[1]?.Custom ?? null; name = describeTxFailure(e2, cdep); } catch { /* ignore */ }
    const transient = /expired|blockhash|429|too many|timed out|timeout|fetch failed|ECONN|socket|rate limit|expired/i.test(e2.message);
    if (attempt >= retries || !transient) throw new Error(`${label} failed: ${e2.message.slice(0, 200)} code=${code} ${name ?? ""} ${logs.slice(-3).join(" | ").slice(0, 300)}`);
    await sleep(2000 * attempt);
  }
}

const loadOut = (): any => fs.existsSync(OUT) ? JSON.parse(fs.readFileSync(OUT, "utf8")) : { network: "devnet", markets: {} };
const saveOut = (o: any) => fs.writeFileSync(OUT, JSON.stringify(o, null, 2));

/** the feed's current record and the terms its set implies */
async function feedAndTerms(name: string) {
  const f = pfm.feeds[name];
  const fi = await acctOrNull(new PublicKey(f.address));
  if (!fi || !fi.owner.equals(PF_PROG)) throw new Error(`feed ${name}: not a PushFeed account`);
  const feed = pf.parseFeed(Buffer.from(fi.data));
  const si = await acctOrNull(new PublicKey(pfm.sets[f.set].address));
  const set = pf.parseSet(Buffer.from(si!.data));
  const slot = BigInt(await conn.getSlot("confirmed"));
  const age = slot - feed.publishSlot;
  const terms = { maxFeedAgeSlots: set.params.maxAgeSlots + MARGIN, maxConfBps: (set.params.confCapBps * (10_000n + set.params.bandBps) + 9_999n) / 10_000n, setBandBps: set.params.bandBps, setMaxAgeSlots: set.params.maxAgeSlots, setConfCapBps: set.params.confCapBps };
  return { feed, terms, slot, age, address: new PublicKey(f.address) };
}
async function freshFeed(name: string) {
  const tries = Math.max(1, Math.ceil(Number(process.env.FEED_WAIT_SECS ?? "120") / 10)); // one read per 10 s: the free RPC is shared with the soak
  for (let i = 0; i < tries; i++) {
    const x = await feedAndTerms(name);
    if (x.feed.price > 0n && x.age <= x.terms.setMaxAgeSlots) return x;
    if (i + 1 < tries) await sleep(10_000);
  }
  throw new Error(`feed ${name}: no fresh record (age > the set's maxAgeSlots) within FEED_WAIT_SECS (is the pusher running?)`);
}
const snap = async (market: PublicKey) => { const m = sdk.parseMarket(Buffer.from((await acctOrNull(market))!.data)); return { markPrice: m.markPrice.toString(), lastOracleSlot: m.lastOracleSlot.toString(), status: m.statusName, marketId: m.marketId.toString() }; };

async function ensureCreator(out: any, funder: Keypair, n: number) {
  const creator = keyFile("creator");
  out.creator = creator.publicKey.toBase58();
  const want = BigInt(Math.max(1, n)) * 20_000_000n + 30_000_000n; // record + market + adapter cfg + pool rent per market, plus fees
  const have = BigInt(await conn.getBalance(creator.publicKey, "confirmed"));
  if (have < want) { const s = await send("creator SOL top-up", [SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: creator.publicKey, lamports: want - have })], funder); out.sigs = { ...(out.sigs ?? {}), creatorTopUp: s }; }
  return creator;
}
/** minimal funding: the creator's Core portfolio holds FUND_USDC test USDC (portfolios are Dex-wide, one for all the markets) */
async function ensureFunds(out: any, funder: Keypair, creator: Keypair) {
  if (FUND_USDC === 0n) return;
  const pk = keyFile("creator-portfolio");
  const ata = getAssociatedTokenAddressSync(MINT, creator.publicKey);
  const want = FUND_USDC * U;
  out.creatorPortfolio = pk.publicKey.toBase58();
  if (!(await acctOrNull(pk.publicKey))) {
    const ixs: TransactionInstruction[] = [];
    if (!(await acctOrNull(ata))) ixs.push(createAssociatedTokenAccountInstruction(funder.publicKey, ata, creator.publicKey, MINT));
    ixs.push(createMintToInstruction(MINT, ata, funder.publicKey, want));
    ixs.push(...(await lean.createPortfolio({ owner: creator.publicKey, portfolio: pk.publicKey, payer: creator.publicKey })));
    ixs.push(...(await lean.deposit({ portfolio: pk.publicKey, depositor: creator.publicKey, sourceToken: ata, amount: want })));
    out.sigs = { ...(out.sigs ?? {}), fund: await send(`fund creator portfolio ${FUND_USDC} test USDC`, ixs, funder, [creator, pk]) };
  }
  const p = sdk.parsePortfolio(Buffer.from((await acctOrNull(pk.publicKey))!.data));
  out.creatorPortfolioCapital = p.capital.toString();
}

async function ensureMarket(name: string, out: any, creator: Keypair) {
  const e = (out.markets[name] ??= { sigs: {} });
  const mk = keyFile(`mk-${name}-market`), rec = keyFile(`mk-${name}-record`), cfg = keyFile(`mk-${name}-adapter`);
  const MKT = mk.publicKey, REC = rec.publicKey, CFG = cfg.publicKey;
  const lcfg = await cc.getLauncherCfg(LCFG);
  const [split, splitBump] = cc.launcher.deriveSplitPda(REC);
  const [bufPool, bufBump] = sdk.deriveInsPool(IM, MKT, lcfg.bufCooldown, lcfg.bufDelay, 1);
  const [, oracleBump] = oracleAuthOf(CFG);
  const x = await freshFeed(name);
  Object.assign(e, { feedAddress: x.address.toBase58(), setAddress: pfm.sets[pfm.feeds[name].set].address, market: MKT.toBase58(), record: REC.toBase58(), adapterCfg: CFG.toBase58(), bufPool: bufPool.toBase58(),
    terms: Object.fromEntries(Object.entries(x.terms).map(([k, v]) => [k, v.toString()])), unitExp: x.feed.unitExp });
  saveOut(out);
  // 1/3 create record + market, Launcher LaunchMarket (oracle class 0)
  if (!(await acctOrNull(MKT))) {
    const maxOi = (MAX_OI_USD * U * U) / x.feed.price;
    const params = { initPrice: x.feed.price, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: MAX_MOVE, maxOi, maxStaleness: MAX_STALE, minMm: 1000n, fundingCfg: 0n, bufferAuth: bufPool };
    const rentRec = await conn.getMinimumBalanceForRentExemption(sdk.launcher.MARKET_RECORD_SIZE ?? 272), rentMkt = await conn.getMinimumBalanceForRentExemption(sdk.MARKET_SIZE);
    const mkRec = SystemProgram.createAccount({ fromPubkey: creator.publicKey, newAccountPubkey: REC, lamports: rentRec, space: sdk.launcher.MARKET_RECORD_SIZE ?? 272, programId: LP });
    const mkMkt = SystemProgram.createAccount({ fromPubkey: creator.publicKey, newAccountPubkey: MKT, lamports: rentMkt, space: sdk.MARKET_SIZE, programId: P });
    const launch = cc.launcher.launchMarket({ cfg: LCFG, record: REC, creator: creator.publicKey, percolator: P, dex: DEX, market: MKT, mint: MINT, oracleAuth: oracleAuthOf(CFG)[0], splitPda: split, bump: splitBump, bufBump, params, oracleCfg: CFG, oracleBump, oracleClass: 0 });
    e.sigs.launch = await send(`${name} 1/3 create + LaunchMarket (class 0, initPrice ${x.feed.price})`, [mkRec, mkMkt, launch], creator, [rec, mk]);
    e.initPrice = x.feed.price.toString();
  }
  // 2/3 adapter cfg + Toly InitAdapter on the feed (Custom, type 0) + buffer pool
  if (!(await acctOrNull(CFG))) {
    const rent = await conn.getMinimumBalanceForRentExemption(ADAPTER_CFG_SIZE);
    const create = SystemProgram.createAccount({ fromPubkey: creator.publicKey, newAccountPubkey: CFG, lamports: rent, space: ADAPTER_CFG_SIZE, programId: OA });
    const init = adapterInit(CFG, creator.publicKey, MKT, x.address, x.terms.maxFeedAgeSlots, x.terms.maxConfBps);
    const pool = sdk.insInitPool(IM, { payer: creator.publicKey, market: MKT, dex: DEX, quoteMint: MINT, percolatorProgram: P, cooldownSlots: lcfg.bufCooldown, withdrawDelaySlots: lcfg.bufDelay, poolKind: 1 });
    e.sigs.initAdapter = await send(`${name} 2/3 InitAdapter (feed type 0, maxAge ${x.terms.maxFeedAgeSlots} slots, maxConf ${x.terms.maxConfBps} bps) + InitPool`, [create, init, pool], creator, [cfg]);
  } else if (!(await acctOrNull(bufPool))) {
    const pool = sdk.insInitPool(IM, { payer: creator.publicKey, market: MKT, dex: DEX, quoteMint: MINT, percolatorProgram: P, cooldownSlots: lcfg.bufCooldown, withdrawDelaySlots: lcfg.bufDelay, poolKind: 1 });
    e.sigs.initPool = await send(`${name} 2/3 InitPool`, [pool], creator);
  }
  e.marketId = (await snap(MKT)).marketId;
  saveOut(out);
}

/** one adapter crank on a fresh record; evidence = Core mark / lastOracleSlot before and after, the feed price read right before and right after */
async function crankOnce(name: string, out: any, payer: Keypair) {
  const e = out.markets[name];
  const MKT = new PublicKey(e.market), CFG = new PublicKey(e.adapterCfg);
  const x = await freshFeed(name);
  const before = await snap(MKT);
  const sig = await send(`${name} crank`, [adapterCrank(CFG, MKT, x.address)], payer);
  const after = await snap(MKT), x2 = await feedAndTerms(name);
  const tx = await conn.getTransaction(sig, { commitment: "confirmed", maxSupportedTransactionVersion: 0 });
  e.crank = { sig, slot: tx?.slot ?? null, before, after, feedPriceBefore: x.feed.price.toString(), feedPriceAfter: x2.feed.price.toString(), feedPublishSlotBefore: x.feed.publishSlot.toString(), feedPublishSlotAfter: x2.feed.publishSlot.toString(),
    markEqualsFeedBefore: after.markPrice === x.feed.price.toString(), markEqualsFeedAfter: after.markPrice === x2.feed.price.toString() };
  console.log(`  ${name}: mark ${before.markPrice} -> ${after.markPrice} (lastOracleSlot ${before.lastOracleSlot} -> ${after.lastOracleSlot}), feed ${x.feed.price} / ${x2.feed.price}`);
  saveOut(out);
}

async function main() {
  await init();
  if ((await conn.getGenesisHash()) !== DEVNET_GENESIS) throw new Error("refusing: RPC is not devnet");
  const funder = readKp(FUNDER_FILE);
  const names = Object.keys(pfm.feeds).filter((n) => !ONLY.length || ONLY.includes(n));
  if (!names.length) throw new Error("no feed selected");
  const out = loadOut();
  out.network = "devnet"; out.pushfeedProgram = PF_PROG.toBase58(); out.dex = DEX.toBase58(); out.oracleAdapter = OA.toBase58(); out.core = P.toBase58(); out.launcherCfg = LCFG.toBase58();
  console.log(`rpc hosts ${URLS.map((u) => { try { return new URL(u).host; } catch { return "?"; } }).join(",")} mode ${MODE} feeds ${names.join(",")}`);
  // stale feeds first: no market is created on a feed whose record is older than its set's maxAgeSlots (3 reads per feed, nothing spent)
  if (MODE === "create") {
    for (const n of [...names]) {
      try { await freshFeed(n); } catch (e: any) { console.error(`SKIP ${n}: ${String(e?.message ?? e).slice(0, 200)}`); names.splice(names.indexOf(n), 1); process.exitCode = 1; }
    }
    if (!names.length) { console.error("no fresh feed: nothing created"); return; }
  }
  const creator = MODE === "create" ? await ensureCreator(out, funder, names.length) : funder;
  if (MODE === "create") await ensureFunds(out, funder, creator);
  for (const n of names) {
    try {
      if (MODE === "create") await ensureMarket(n, out, creator);
      else if (!out.markets[n]) throw new Error(`${n}: not in ${OUT}; run create first`);
      await crankOnce(n, out, MODE === "create" ? creator : funder);
    } catch (e: any) { console.error(`ERROR ${n}: ${String(e?.message ?? e).slice(0, 500)}`); process.exitCode = 1; }
  }
  saveOut(out);
  for (const n of names) { const m = out.markets[n]; if (m) console.log(`${n.padEnd(10)} market ${m.market} id ${m.marketId} adapterCfg ${m.adapterCfg} crank ${m.crank?.sig ?? "-"}`); }
}
main().catch((e) => { console.error(String(e?.stack ?? e).slice(0, 1500)); process.exit(1); });
