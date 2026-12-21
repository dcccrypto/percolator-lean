/**
 * Halt + wind-down drill driver. Run by drill-halt-winddown.sh through tsx; local validator (surfpool) or DEVNET only, never mainnet.
 *
 * Adapted from the e2e journey (~/leanmig/e2e/journey/journey.ts + lib.ts, not a git repo; market launch, Pyth writer and tx plumbing follow
 * that file, attribution: percolator-lean e2e journey). The SDK is @percolator/lean from ~/leanmig/work/percolator-sdk-lean (read only).
 *
 *   1 market through the Launcher in FeedRelay mode      2 two traders: portfolios + deposits       3 crank, open a bilateral position
 *   4 monitor: everything OK                              5 HALT through ops/tools/halt-relay.mjs (dry run, then --send)
 *   6 crank refused 961; monitor: RELAY_HALTED            7 let maxStaleness lapse: monitor WARN -> CRIT -> STALE; open refused 106; close works
 *   8 Op 14 StartWindDown (permissionless stranger)       9 Op 13 ClearDeadLeg, Op 16 Resolve, Op 17 Claim, withdraw: users get their money
 *  10 fault injection (LOCAL only): corrupt conservation / vault / market / portfolio / program bytes / keeper file; monitor must go CRIT
 * Conservation is checked by the monitor (ops/monitor, full CLI) after every phase. Nothing here prints key material.
 *
 * Env: NET=local|devnet, STACK_MANIFEST, EVIDENCE_DIR, OPS_DIR, RPC_FILE (file holding the rpc url, never printed), WORK (scratch, temp),
 *      MAX_STALENESS (300), SDK_SRC, MOCK_PYTH, DEVNET_FUNDER (devnet funder keypair path), DEVNET_PROTOCOL_OWNER (guardian keypair path)
 */
import fs from "node:fs";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { Connection, Keypair, PublicKey, SystemProgram, SYSVAR_CLOCK_PUBKEY, TransactionInstruction } from "@solana/web3.js";
import { createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";

const HOME = process.env.HOME!;
const NET = (process.env.NET ?? "local") as "local" | "devnet";
if (NET !== "local" && NET !== "devnet") throw new Error("NET must be local or devnet (mainnet is never allowed)");
const OPS = process.env.OPS_DIR!, EVID = process.env.EVIDENCE_DIR!, RPC_FILE = process.env.RPC_FILE!;
const SDK_SRC = process.env.SDK_SRC ?? `${HOME}/leanmig/work/percolator-sdk-lean/lean/src/index.ts`;
const MOCK = process.env.MOCK_PYTH ?? `${HOME}/leanmig/work/percolator-cli-local/scripts/_r9-liq9-mock.ts`;
const MAX_STALE = BigInt(process.env.MAX_STALENESS ?? "300");
const manifest = JSON.parse(fs.readFileSync(process.env.STACK_MANIFEST!, "utf8"));
const RPC = fs.readFileSync(RPC_FILE, "utf8").trim().split(/[\s,]+/)[0];
if (/mainnet/i.test(RPC) || (NET === "local" && !/127\.0\.0\.1|localhost/.test(RPC))) throw new Error("refusing: rpc url is not a local validator / not devnet");
if (NET === "devnet" && manifest.genesisHash !== "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG") throw new Error("devnet manifest genesis mismatch");
const sdk: any = await import(SDK_SRC);
const { mockPythBytes } = NET === "local" ? await import(MOCK) : ({} as any);
const { LeanClient, CompanionClient, deploymentFromManifest, companionDeploymentFromJson, parseMarket, parseDex, parsePortfolio, deriveInsPool, insInitPool, launcher, feedRelay, buildLegacyTx, customErrorCode, describeTxFailure, failingProgramOf, companionForProgram } = sdk;

fs.mkdirSync(EVID, { recursive: true });
const logFd = fs.openSync(path.join(EVID, "drill.log"), "a");
const log = (s: string) => { const l = `[${new Date().toISOString().slice(11, 19)}] ${s}`; console.log(l); fs.writeSync(logFd, l + "\n"); };
const sleep = (ms: number) => new Promise((r) => setTimeout(r, ms));
const readKp = (p: string) => Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(p, "utf8"))));
const hostOnly = (u: string) => { try { return new URL(u).host; } catch { return "?"; } };
const conn = new Connection(RPC, "confirmed");

const funder = NET === "local" ? readKp(manifest.keyFiles.funder) : readKp(process.env.DEVNET_FUNDER!);
const guardianFile = NET === "local" ? manifest.keyFiles.protocolOwner : process.env.DEVNET_PROTOCOL_OWNER!;
const pid = (n: string) => new PublicKey(manifest.programs[n].id);
const P = pid("percolator"), IM = pid("insurance_module"), LP_ID = pid("launcher"), RP_ID = pid("feed_relay"), RC_ID = pid("risk_controller");
const DEX = new PublicKey(manifest.singletons.dex), MINT = new PublicKey(manifest.mint), LCFG = new PublicKey(manifest.singletons.launcherCfg), VAULT = new PublicKey(manifest.singletons.dexVault);
const cdep = companionDeploymentFromJson({ launcher: LP_ID.toBase58(), feedRelay: RP_ID.toBase58(), riskController: RC_ID.toBase58(), launcherCfgs: [LCFG.toBase58()] });
const lean = new LeanClient(conn, deploymentFromManifest({ abi: "v2", ...manifest.legacy }));
const cc = new CompanionClient(conn, cdep);
const FEED = (manifest.pythFeeds[NET === "local" ? "SOL" : "BTC"]) as { pda: string; feedId: string; bump: number; shard: number };
const SRC = new PublicKey(FEED.pda), FEED_ID = Buffer.from(FEED.feedId, "hex");
const ROOT = feedRelay.deriveRelayRoot(RP_ID)[0];
log(`drill start: NET=${NET} rpc ${hostOnly(RPC)} core ${P.toBase58().slice(0, 8)} launcher ${LP_ID.toBase58().slice(0, 8)} relay ${RP_ID.toBase58().slice(0, 8)} feed ${NET === "local" ? "SOL" : "BTC"} maxStaleness ${MAX_STALE}`);

// ---------------------------------------------------------------- plumbing
const acct = async (k: PublicKey) => { const i = await conn.getAccountInfo(k, "confirmed"); if (!i) throw new Error(`missing ${k.toBase58()}`); return Buffer.from(i.data); };
const clock = async () => { const c = await acct(SYSVAR_CLOCK_PUBKEY); return { slot: c.readBigUInt64LE(0), ts: c.readBigInt64LE(32) }; };
const newAcct = async (owner: PublicKey, size: number) => { const kp = Keypair.generate(); return { kp, key: kp.publicKey, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await conn.getMinimumBalanceForRentExemption(size), space: size, programId: owner }) }; };
const txs: any[] = [];
async function send(label: string, ixs: TransactionInstruction[], signers: Keypair[] = [], o: { expectFail?: boolean } = {}) {
  const { blockhash, lastValidBlockHeight } = await conn.getLatestBlockhash("confirmed");
  const tx = buildLegacyTx(ixs, { payer: funder.publicKey, blockhash, computeUnits: 1_400_000 });
  const all = [funder, ...signers.filter((k) => !k.publicKey.equals(funder.publicKey))];
  const need = new Set(tx.compileMessage().accountKeys.slice(0, tx.compileMessage().header.numRequiredSignatures).map((k: PublicKey) => k.toBase58()));
  tx.sign(...all.filter((k) => need.has(k.publicKey.toBase58())));
  const raw = tx.serialize(); let sig = "", thrown: any = null;
  try { sig = await conn.sendRawTransaction(raw, { skipPreflight: !!o.expectFail, preflightCommitment: "confirmed" }); await conn.confirmTransaction({ signature: sig, blockhash, lastValidBlockHeight }, "confirmed"); } catch (e) { thrown = e; }
  let err: any = null, logs: string[] = [], slot: number | null = null;
  if (sig) for (let i = 0; i < 25; i++) { const t = await conn.getTransaction(sig, { commitment: "confirmed", maxSupportedTransactionVersion: 0 }); if (t) { err = t.meta?.err ?? null; logs = t.meta?.logMessages ?? []; slot = t.slot; break; } await sleep(250); }
  else if (thrown) { err = String(thrown.message ?? thrown).split("\n")[0].slice(0, 300); logs = (thrown.logs ?? thrown.transactionLogs ?? []).map(String); }
  const e2 = { message: typeof err === "string" ? err : JSON.stringify(err), logs };
  const code = customErrorCode(e2) ?? (err?.InstructionError?.[1]?.Custom ?? null);
  const name = err ? (() => { try { return describeTxFailure(e2, cdep); } catch { return String(err).slice(0, 80); } })() : null;
  const rec = { label, signature: sig || null, err: err ? JSON.stringify(err).slice(0, 200) : null, customCode: code, name, slot, logsTail: logs.slice(-5) };
  txs.push(rec); fs.appendFileSync(path.join(EVID, "txs.jsonl"), JSON.stringify(rec) + "\n");
  if (err && !o.expectFail) throw Object.assign(new Error(`tx "${label}" failed: ${rec.err} ${name ?? ""}`), { rec });
  if (!err && o.expectFail) throw Object.assign(new Error(`tx "${label}" LANDED but was expected to fail`), { rec });
  return { sig, err, code, name, logs, slot };
}
const results: { id: string; ok: boolean; detail: string }[] = [];
const check = (id: string, ok: boolean, detail: string) => { results.push({ id, ok, detail }); log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); return ok; };
const U = 1_000_000n;

// ---------------------------------------------------------------- monitor (the real CLI, as an operator would run it)
let monN = 0;
function monitor(label: string, extra: string[] = [], checks = "conservation,freshness,state,integrity") {
  const base = `${String(++monN).padStart(2, "0")}-${label}`;
  const r = spawnSync(process.execPath, [path.join(OPS, "monitor/check.mjs"), "--manifest", process.env.MON_MANIFEST ?? process.env.STACK_MANIFEST!, "--rpc-file", RPC_FILE, "--once", "--format", "json", "--checks", checks, ...extra], { encoding: "utf8", maxBuffer: 64 * 1024 * 1024, env: { ...process.env, ALERT_STDOUT: "" } });
  let rep: any = null; try { rep = JSON.parse(r.stdout); } catch { /* keep null */ }
  fs.writeFileSync(path.join(EVID, `monitor-${base}.json`), r.stdout || JSON.stringify({ error: r.stderr }));
  const lines: string[] = [];
  if (rep) { lines.push(`worst=${rep.worst} OK ${rep.counts.OK} WARN ${rep.counts.WARN} CRIT ${rep.counts.CRIT} slot ${rep.slot} exit ${r.status}`);
    for (const x of rep.results) if (x.severity !== "OK" || /SUMMARY|CONS_OK|PRICE_OK/.test(x.code)) lines.push(`${x.severity.padEnd(4)} ${x.code.padEnd(24)} ${x.subject}  ${x.reason}`); }
  fs.writeFileSync(path.join(EVID, `monitor-${base}.txt`), lines.join("\n") + "\n");
  log(`monitor[${label}] exit ${r.status}: ${lines[0] ?? r.stderr.slice(0, 200)}`);
  return { code: r.status as number, rep, find: (code: string, subjectPart = "") => rep?.results.find((x: any) => x.code === code && x.subject.includes(subjectPart)) };
}
/** every result about OUR market (subject contains its id) and every conservation / integrity result must be OK */
const clean = (m: ReturnType<typeof monitor>, subjectPart: string) => !(m.rep?.results ?? []).some((x: any) => x.severity !== "OK" && (x.subject.includes(subjectPart) || /^(conservation|integrity)$/.test(x.check)));

// ---------------------------------------------------------------- Pyth (local: surfnet_setAccount writer; devnet: sponsored feed, read only)
async function setPythLocal(_priceE6: bigint) { // same writer as e2e/stack/refresh-pyth.ts: each feed at its manifest localPriceE6, publishTime = chain clock
  for (const f of Object.values<any>(manifest.pythFeeds)) {
    const k = new PublicKey(f.pda), { slot, ts } = await clock(), px = BigInt(f.localPriceE6);
    const d = Buffer.concat([mockPythBytes({ authority: k, feedId: f.feedId, priceE6: px, confE6: (px * 4n) / 10_000n, publishTime: ts, postedSlot: slot - 1n }), Buffer.alloc(1)]);
    await setAccountRaw(k, { lamports: 10_000_000, data: d, owner: manifest.pythReceiver, executable: false });
  }
}
async function setAccountRaw(k: PublicKey, a: { lamports: number | bigint; data: Buffer; owner: string; executable: boolean }) {
  if (NET !== "local") throw new Error("account override is local only");
  const r: any = await (await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount", params: [k.toBase58(), { lamports: Number(a.lamports), data: a.data.toString("hex"), owner: a.owner, executable: a.executable }] }) })).json();
  if (r.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(r.error)}`);
}
const feedPriceE6 = async () => { const b = await acct(SRC); const raw = b.readBigInt64LE(73), expo = b.readInt32LE(89); return { price: expo <= -6 ? BigInt(raw) / 10n ** BigInt(-expo - 6) : BigInt(raw) * 10n ** BigInt(6 + expo), publishTime: b.readBigInt64LE(93) }; };
/** devnet: the sponsored feed lands ~65 s apart and its publish_time is already ~54 s old when it lands, while the relay accepts <= maxSourceAge (60 s):
 *  a crank can only land in a window of a few seconds per cycle. Wait for the window, then send at once. */
async function waitFeedFresh(maxAge = 57n) {
  for (let i = 0; i < 600; i++) { const f = await feedPriceE6(), c = await clock(); if (c.ts - f.publishTime <= maxAge) return f; await sleep(400); }
  throw new Error("sponsored feed never entered a fresh window within 4 minutes");
}
const prepFeed = async (priceE6: bigint) => (NET === "local" ? (await setPythLocal(priceE6), priceE6) : (await waitFeedFresh()).price);
/** run `fn` (which sends a transaction that needs a fresh source price) inside a fresh window; on devnet retry the next window when the window was missed */
async function live<T>(label: string, fn: () => Promise<T>): Promise<T> {
  const tries = NET === "devnet" ? 6 : 1;
  for (let i = 1; ; i++) { await prepFeed(MP.initPrice); try { return await fn(); } catch (e: any) { if (i >= tries) throw e; log(`   ${label}: window missed (${String(e.rec?.name ?? e.message).slice(0, 80)}), retry ${i}/${tries - 1} in the next window`); } }
}

// ---------------------------------------------------------------- state
const mintAuthKp = funder; let minted = 0n;
const retry = async <T>(label: string, fn: () => Promise<T>, n = 5): Promise<T> => { for (let i = 1; ; i++) { try { return await fn(); } catch (e: any) { if (i >= n) throw e; log(`   ${label}: ${String(e.message).split("\n")[0].slice(0, 80)} (public RPC node lag?), retry ${i}`); await sleep(2000); } } };
const tokFor = async (owner: PublicKey, amt: bigint) => retry("tokFor", async () => { const t = await createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" }); await sleep(NET === "devnet" ? 1500 : 0); await mintTo(conn, funder, MINT, t, mintAuthKp, amt, [], { commitment: "confirmed" }); minted += amt; return t; });
const tokBal = async (t: PublicKey) => (await getAccount(conn, t, "confirmed")).amount;
const creator = Keypair.generate(), alice = Keypair.generate() /* long */, bob = Keypair.generate() /* short */, stranger = Keypair.generate();
let MKT!: PublicKey, REC!: PublicKey, RELAYCFG!: PublicKey, RELAYPDA!: PublicKey, MKT_ID = 0n; const pfl: Record<string, PublicKey> = {}; const tok: Record<string, PublicKey> = {};
const crankIx = () => cc.feedRelay.crank({ cfg: RELAYCFG, market: MKT, source: SRC, relayPda: RELAYPDA, percolator: P, root: ROOT });
const market = async () => parseMarket(await acct(MKT));
const age = async () => { const m = await market(), c = await clock(); return Number(c.slot - m.lastOracleSlot); };
const slotNow = async () => BigInt(await conn.getSlot("confirmed"));
const MP = { initPrice: 150_000_000n, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: MAX_STALE, minMm: 1000n, fundingCfg: 0n | (100n << 16n) | (100n << 32n) } as any; // deadband 1 bp, base 0, cap 100 bps / 8 h (journey packFund(100n,0n,100n))
const RELAY_TERMS = { maxSourceAge: launcher.CANON.maxAgeSecs, maxConfBps: 50n, ewmaAlphaBps: 0n, ewmaMaxDevBps: 500n, multBps: 10_000n, minFundDt: 1n };
let keeperStop = false; let keeperLanded = 0, keeperFailed = 0;
async function keeperLoop() { // stands in for the production keeper: crank every ~8 s (local) / in every fresh window (devnet)
  while (!keeperStop) { try { if (NET === "devnet") await waitFeedFresh(57n); await send("keeper.crank", [crankIx()]); keeperLanded++; } catch { keeperFailed++; } for (let i = 0; i < (NET === "devnet" ? 20 : 8) && !keeperStop; i++) await sleep(1000); }
}

async function main() {
  const pre = await conn.getBalance(funder.publicKey);
  log(`funder ${funder.publicKey.toBase58().slice(0, 8)} balance ${(pre / 1e9).toFixed(3)} SOL`);
  // ============================================================ 1. market through the Launcher (FeedRelay class)
  log("=== 1. market (Launcher, FeedRelay class)");
  const px0 = await prepFeed(MP.initPrice); if (NET === "devnet") MP.initPrice = px0; const price0 = MP.initPrice;
  if (NET === "devnet") { MP.maxOi = 10_000_000_000n; }
  const lcfg = await cc.getLauncherCfg(LCFG);
  const rec = await newAcct(LP_ID, launcher.MARKET_RECORD_SIZE), mkt = await newAcct(P, 464), relay = await newAcct(RP_ID, feedRelay.RELAY_CFG_SIZE);
  MKT = mkt.key; REC = rec.key; RELAYCFG = relay.key;
  const [split, splitBump] = cc.launcher.deriveSplitPda(REC);
  const [bufPool, bufBump] = deriveInsPool(IM, MKT, lcfg.bufCooldown, lcfg.bufDelay, 1);
  const [relayPda, relayBump] = cc.feedRelay.deriveRelayPda(RELAYCFG); RELAYPDA = relayPda;
  const rootData = await cc.getRelayRoot(), rootIdx = rootData.entries.findIndex((e: any) => e.feedAccount.equals(SRC));
  const regData = await acct(lcfg.feedRegistry), regIdx = launcher.registryIndex(regData, SRC);
  check("1.feed-registered", rootIdx >= 0 && regIdx >= 0, `feed ${FEED.pda.slice(0, 8)} is relay-root entry ${rootIdx} and launcher-registry entry ${regIdx}`);
  const launch = cc.launcher.launchMarket({ cfg: LCFG, record: REC, creator: creator.publicKey, percolator: P, dex: DEX, market: MKT, mint: MINT, oracleAuth: relayPda, splitPda: split, bump: splitBump, bufBump, params: { ...MP, bufferAuth: bufPool }, oracleCfg: RELAYCFG, oracleBump: relayBump, oracleClass: 1 });
  const init = cc.feedRelay.initRelay({ cfg: RELAYCFG, percolator: P, source: SRC, guardian: lcfg.protocolOwner, feedOrMarket: MKT, params: { sourceType: feedRelay.SOURCE_PYTH_V2, mode: 1, feedId: FEED_ID, pdaBump: relayBump, rootIdx, ...RELAY_TERMS } });
  const pool = insInitPool(IM, { payer: funder.publicKey, market: MKT, dex: DEX, quoteMint: MINT, percolatorProgram: P, cooldownSlots: lcfg.bufCooldown, withdrawDelaySlots: lcfg.bufDelay, poolKind: 1 });
  await live("1a", () => send("1a.create+launchMarket", [rec.ix, mkt.ix, relay.ix, launch], [rec.kp, mkt.kp, relay.kp, creator]));
  await send("1b.initRelay+bufferPool", [init, pool], [relay.kp]);
  const act = cc.launcher.activate({ cfg: LCFG, record: REC, market: MKT, adapterCfg: RELAYCFG, bufPool, registry: lcfg.feedRegistry, legs: [{ feed: SRC, idx: regIdx }] });
  await live("1c", () => send("1c.crank+activate", [crankIx(), act]));
  const m0 = await market(); MKT_ID = m0.marketId;
  const rc0 = await cc.getRelayCfg(RELAYCFG);
  check("1.market-live", m0.statusName === "Active" && m0.oracleAuth.equals(relayPda) && m0.maxStaleness === MAX_STALE && rc0.guardian.equals(lcfg.protocolOwner) && rc0.halt === 0, `market id ${m0.marketId} ${m0.statusName}, maxStaleness ${m0.maxStaleness}, relay cfg v${rc0.version} halt ${rc0.halt}, guardian = launcher protocolOwner ${rc0.guardian.toBase58().slice(0, 8)}`);
  fs.writeFileSync(path.join(EVID, "ids.json"), JSON.stringify({ net: NET, market: MKT.toBase58(), marketId: String(MKT_ID), relayCfg: RELAYCFG.toBase58(), source: SRC.toBase58(), guardian: lcfg.protocolOwner.toBase58(), dex: DEX.toBase58() }, null, 1));

  // ============================================================ 2. participants
  log("=== 2. participants");
  const DEP = NET === "local" ? 2_000_000_000n : 20_000_000n; // 2,000 USDC local; 20 USDC on devnet
  for (const [nm, kp] of [["alice", alice], ["bob", bob]] as const) {
    tok[nm] = await tokFor(kp.publicKey, DEP); const p = Keypair.generate(); pfl[nm] = p.publicKey;
    await send(`2.${nm}.createPortfolio`, [...(await lean.createPortfolio({ owner: kp.publicKey, portfolio: p.publicKey, payer: funder.publicKey })), SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: kp.publicKey, lamports: 5_000_000 })], [p, kp]);
    await send(`2.${nm}.deposit`, await lean.deposit({ portfolio: p.publicKey, depositor: kp.publicKey, sourceToken: tok[nm], amount: DEP }), [kp]);
  }
  check("2.deposits", (await lean.getPortfolio(pfl.alice)).capital === DEP && (await lean.getPortfolio(pfl.bob)).capital === DEP, `alice and bob each hold ${DEP} atoms of capital`);

  // ============================================================ 3. crank + open
  log("=== 3. crank + open a bilateral position (alice long, bob short)");
  await live("3", () => send("3.crank", [crankIx()]));
  const mk = await market(); const Q = NET === "local" ? 10n * U : 200n; // 10 units local; 0.0002 BTC devnet
  await send("3.open", [sdk.tradeOpen(P, { dex: DEX, market: MKT, longPortfolio: pfl.alice, longOwner: alice.publicKey, shortPortfolio: pfl.bob, shortOwner: bob.publicKey, qty: Q })], [alice, bob]);
  const m1 = await market(); check("3.open", m1.oiLong === Q && m1.oiShort === Q, `market OI long ${m1.oiLong} short ${m1.oiShort} == ${Q} at mark ${mk.markPrice}`);
  void keeperLoop; // keeper crank loop runs in the background until the halt
  const kp = keeperLoop();

  // ============================================================ 4. monitor: all OK
  log("=== 4. monitor baseline");
  await sleep(3000);
  const base = monitor("baseline-all-ok");
  check("4.monitor-clean", clean(base, `market-${MKT_ID}`) && base.find("CONS_OK") !== undefined, NET === "local" ? `exit ${base.code}, worst ${base.rep?.worst}` : `exit ${base.code}, worst ${base.rep?.worst} (devnet has old stale markets: judged on conservation, integrity and our market only)`);
  if (NET === "local") check("4.monitor-exit-0", base.code === 0, `monitor exit code ${base.code} (0 = every check OK)`);
  const before = base.find("CONS_OK");
  check("4.conservation-numbers", !!before && BigInt(before.data.V) > 0n, `CONS_OK: V ${before?.data.V} = C ${before?.data.C} + I ${before?.data.I} + R ${before?.data.R} + F ${before?.data.F} + B ${before?.data.B}, SPL ${before?.data.SPL}`);

  // ============================================================ 5. HALT through the tool
  log("=== 5. HALT via ops/tools/halt-relay.mjs");
  const haltArgs = ["--manifest", process.env.STACK_MANIFEST!, "--rpc-file", RPC_FILE, "--cluster", NET === "local" ? "localnet" : "devnet", "--market", MKT.toBase58()];
  const halt = (extra: string[]) => spawnSync(process.execPath, [path.join(OPS, "tools/halt-relay.mjs"), ...haltArgs, ...extra], { encoding: "utf8" });
  const wrongSigner = halt(["--send", "--keypair", process.env.DRILL_WRONG_KEYPAIR ?? manifest.keyFiles.funder]); // funder is not the guardian: must refuse, send nothing
  fs.writeFileSync(path.join(EVID, "halt-0-wrong-signer.txt"), `exit ${wrongSigner.status}\n${wrongSigner.stdout}${wrongSigner.stderr}`);
  check("5.halt-wrong-signer-refused", wrongSigner.status === 3, `a key that is not the guardian is refused before anything is sent (exit ${wrongSigner.status})`);
  const dry = halt([]); fs.writeFileSync(path.join(EVID, "halt-1-dry-run.txt"), `exit ${dry.status}\n${dry.stdout}${dry.stderr}`);
  check("5.halt-dry-run", dry.status === 0 && /"DRY-RUN/.test(dry.stdout) && !/"event":"sent"/.test(dry.stdout), `default is a dry run: simulation only (exit ${dry.status})`);
  check("5.halt-dry-run-sent-nothing", !(await cc.getRelayCfg(RELAYCFG)).halt, "relay cfg halt is still 0 after the dry run");
  const mainnetTry = spawnSync(process.execPath, [path.join(OPS, "tools/halt-relay.mjs"), "--manifest", process.env.STACK_MANIFEST!, "--rpc-file", RPC_FILE, "--cluster", "mainnet-beta", "--market", MKT.toBase58()], { encoding: "utf8" });
  check("5.halt-cluster-guard", mainnetTry.status === 3, `--cluster mainnet-beta against this RPC is refused (exit ${mainnetTry.status}): ${(mainnetTry.stderr || "").trim().slice(0, 120)}`);
  const tHalt = await slotNow();
  const sent = halt(["--send", "--keypair", guardianFile]); fs.writeFileSync(path.join(EVID, "halt-2-send.txt"), `exit ${sent.status}\n${sent.stdout}${sent.stderr}`);
  check("5.halt-sent", sent.status === 0 && /"event":"verified"[^}]*"halt":1[^}]*"ok":true/.test(sent.stdout), `SetHalt(1) sent by the guardian and verified on chain (exit ${sent.status})`);
  keeperStop = true; await kp;
  const rcH = await cc.getRelayCfg(RELAYCFG); check("5.relay-halted", rcH.halt === 1, `relay cfg halt = ${rcH.halt} at slot ${await slotNow()} (halt sent at ~slot ${tHalt})`);

  // ============================================================ 6. crank refused, monitor sees the halt
  log("=== 6. crank refused; monitor flips");
  await prepFeed(price0);
  const c1 = await send("6.crank-while-halted", [crankIx()], [], { expectFail: true });
  check("6.crank-refused-961", c1.code === feedRelay.RERR.halted, `a crank on the halted relay fails on chain with ${c1.code} (${c1.name}); the relay never lands a price while halted`);
  const mHalt = monitor("after-halt");
  const rh = mHalt.find("RELAY_HALTED", `market-${MKT_ID}`);
  check("6.monitor-relay-halted", !!rh && rh.severity === "CRIT" && mHalt.code === 2, `monitor: ${rh?.code} ${rh?.severity} (exit ${mHalt.code}): ${rh?.reason?.slice(0, 110)}`);
  const mAck = monitor("after-halt-acked", ["--ack-halted", RELAYCFG.toBase58()]);
  const ra = mAck.find("RELAY_HALTED_ACKED", `market-${MKT_ID}`); check("6.monitor-ack", !!ra && ra.severity === "WARN" && !mAck.find("RELAY_HALTED", `market-${MKT_ID}`), `acknowledged halt is ${ra?.severity} (a known, tracked state), not an unexplained CRIT`);
  check("6.conservation-ok-after-halt", !!mHalt.find("CONS_OK") && !(mHalt.rep.results.some((x: any) => x.check === "conservation" && x.severity !== "OK")), "conservation still OK after the halt: halting touches no funds");
  // A halt does NOT make the market reduce-only (Core never reads the halt bit): inside the window (age <= maxStaleness) opens still land at the frozen mark.
  // Open a quarter more, then close it again so the later steps (OI == Q) are unchanged.
  const a0 = await age();
  log(`   oracle age at halt +0: ${a0} slots of ${MAX_STALE}`);
  if (a0 < Number(MAX_STALE) - 60) {
    const qIn = Q / 4n;
    try {
      await send("6.open-in-window", [sdk.refreshLeg(P, { dex: DEX, market: MKT, portfolio: pfl.alice }), sdk.refreshLeg(P, { dex: DEX, market: MKT, portfolio: pfl.bob }), sdk.tradeOpen(P, { dex: DEX, market: MKT, longPortfolio: pfl.alice, longOwner: alice.publicKey, shortPortfolio: pfl.bob, shortOwner: bob.publicKey, qty: qIn })], [alice, bob]);
      const mIn = await market(); check("6.open-lands-in-window-after-halt", mIn.oiLong === Q + qIn && mIn.oiShort === Q + qIn, `halted relay, oracle age ${await age()} <= ${MAX_STALE}: an open of ${qIn} LANDS at the frozen mark (OI ${mIn.oiLong}/${mIn.oiShort}); the halt is not reduce-only`);
      await send("6.close-in-window", [sdk.tradeClose(P, { dex: DEX, market: MKT, longPortfolio: pfl.alice, longOwner: alice.publicKey, shortPortfolio: pfl.bob, shortOwner: bob.publicKey, qty: qIn })], [alice, bob]);
      const mBack = await market(); check("6.close-in-window", mBack.oiLong === Q && mBack.oiShort === Q, `and the same quantity closes again: OI back to ${mBack.oiLong}/${mBack.oiShort}`);
    } catch (e: any) { check("6.open-lands-in-window-after-halt", false, `open inside the window was refused: ${e.rec?.name ?? e.message}`); }
  } else log(`   window too short to rehearse an open (age ${a0} of ${MAX_STALE}): skipped`);

  // ============================================================ 7. let maxStaleness lapse
  log("=== 7. maxStaleness lapses");
  const seen: Record<string, string> = {};
  const target = (frac: number) => Math.ceil(Number(MAX_STALE) * frac);
  for (const [name, fr, want] of [["warn", 0.58, "PRICE_AGE_WARN"], ["crit", 0.93, "PRICE_AGE_CRIT"]] as const) {
    while ((await age()) < target(fr)) await sleep(1500);
    const m = monitor(`stale-${name}`, ["--ack-halted", RELAYCFG.toBase58()]); const f = m.find(want, `market-${MKT_ID}`);
    seen[want] = f ? `${f.severity} age ${f.data.ageSlots}` : "missing"; check(`7.monitor-${want}`, !!f, `at age ${await age()}/${MAX_STALE}: ${f ? f.reason : "NOT RAISED"}`);
  }
  while ((await age()) <= Number(MAX_STALE)) await sleep(1500);
  const mStale = monitor("stale-past-max", ["--ack-halted", RELAYCFG.toBase58()]);
  const sp = mStale.find("PRICE_STALE_PAST_MAX", `market-${MKT_ID}`), ro = mStale.find("STATE_REDUCE_ONLY", `market-${MKT_ID}`);
  check("7.monitor-stale-past-max", !!sp && sp.severity === "CRIT" && !!ro, `PRICE_STALE_PAST_MAX ${sp?.severity} + STATE_REDUCE_ONLY ${ro?.severity}: ${sp?.reason?.slice(0, 120)}`);
  const open106 = await send("7.open-refused", [sdk.refreshLeg(P, { dex: DEX, market: MKT, portfolio: pfl.alice }), sdk.refreshLeg(P, { dex: DEX, market: MKT, portfolio: pfl.bob }), sdk.tradeOpen(P, { dex: DEX, market: MKT, longPortfolio: pfl.alice, longOwner: alice.publicKey, shortPortfolio: pfl.bob, shortOwner: bob.publicKey, qty: Q / 4n })], [alice, bob], { expectFail: true });
  check("7.open-refused-106", open106.code === 106, `a new open on the stale market fails on chain with ${open106.code} (${open106.name}) [oracleStale]`);
  // reduce still works: bob and alice close a quarter at the frozen mark (mode 1, both reduce)
  const qClose = Q / 4n;
  try { await send("7.close-works", [sdk.tradeClose(P, { dex: DEX, market: MKT, longPortfolio: pfl.alice, longOwner: alice.publicKey, shortPortfolio: pfl.bob, shortOwner: bob.publicKey, qty: qClose })], [alice, bob]); const m2 = await market(); check("7.close-works-while-stale", m2.oiLong === Q - qClose && m2.oiShort === Q - qClose, `a mode-1 close of ${qClose} on the stale market lands: OI ${m2.oiLong}/${m2.oiShort} (reduce-only works, protocol guarantee)`); }
  catch (e: any) { check("7.close-works-while-stale", false, `close refused: ${e.rec?.name ?? e.message}`); }
  const mClosed = monitor("stale-after-close", ["--ack-halted", RELAYCFG.toBase58()]);
  check("7.conservation-ok-stale", !mClosed.rep.results.some((x: any) => x.check === "conservation" && x.severity !== "OK"), "conservation OK while reduce-only and after the close");

  // ============================================================ 8. Op 14, permissionless
  log("=== 8. Op 14 StartWindDown by a stranger");
  const early = NET === "local" ? null : null; void early;
  const w = await send("8.startWindDown", [sdk.startWindDown(P, { market: MKT })], []); // fee payer = funder, no authority involved: the instruction reads no signer
  const mw = await market(); check("8.winddown", mw.statusName === "WindDown", `Op 14 landed (${w.sig.slice(0, 12)}): market ${mw.statusName}; the instruction has 1 account and no signer`);
  const mWind = monitor("winddown", ["--ack-halted", RELAYCFG.toBase58()]); const sw = mWind.find("STATE_WINDDOWN", `market-${MKT_ID}`);
  check("8.monitor-winddown", !!sw && sw.severity === "WARN", `monitor: ${sw?.code} ${sw?.severity}: ${sw?.reason?.slice(0, 100)}`);
  check("8.conservation-ok-winddown", !mWind.rep.results.some((x: any) => x.check === "conservation" && x.severity !== "OK"), "conservation OK in wind-down (one-sided OI allowed while legs are cleared)");

  // ============================================================ 9. exits
  log("=== 9. users exit: Op 13 clear legs, Op 16 resolve, Op 17 claim, withdraw");
  const pnl = async () => { const a = await lean.getPortfolio(pfl.alice), b = await lean.getPortfolio(pfl.bob); return { a: a.capital + a.totalLockedMm, b: b.capital + b.totalLockedMm }; };
  const eq0 = await pnl();
  for (const nm of ["alice", "bob"] as const) {
    try { await send(`9.clearDeadLeg.${nm}`, [sdk.clearDeadLeg(P, { dex: DEX, market: MKT, portfolio: pfl[nm] })], []); } catch (e: any) { check(`9.clearDeadLeg.${nm}`, false, e.rec?.name ?? e.message); }
  }
  const mc = await market(); check("9.oi-zero", mc.oiLong === 0n && mc.oiShort === 0n, `after Op 13 on both legs: OI ${mc.oiLong}/${mc.oiShort}, active legs ${mc.activeLegs ?? "?"}`);
  try { await send("9.resolveMarket", [sdk.resolveMarket(P, { dex: DEX, market: MKT })], []); } catch (e: any) { check("9.resolveMarket", false, e.rec?.name ?? e.message); }
  const mr = await market(); check("9.resolved", mr.statusName === "Resolved", `market ${mr.statusName} (resolvedNum ${mr.resolvedNum} / resolvedDen ${mr.resolvedDen})`);
  for (const nm of ["alice", "bob"] as const) {
    const r = await send(`9.claimResolved.${nm}`, [sdk.claimResolved(P, { dex: DEX, market: MKT, portfolio: pfl[nm] })], [], { expectFail: undefined as any }).then((x: any) => `claimed`, (e: any) => `claimResolved: ${e.rec?.name ?? e.message}`);
    log(`   ${nm}: ${r}`);
  }
  const mm = monitor("resolved", ["--ack-halted", RELAYCFG.toBase58()]);
  check("9.conservation-ok-resolved", !mm.rep.results.some((x: any) => x.check === "conservation" && x.severity !== "OK"), "conservation OK after resolve and claims");
  for (const nm of ["alice", "bob"] as const) {
    const cap = (await lean.getPortfolio(pfl[nm])).capital, kpp = nm === "alice" ? alice : bob, t0 = await tokBal(tok[nm]);
    try { await send(`9.withdraw.${nm}`, await lean.withdraw({ portfolio: pfl[nm], owner: kpp.publicKey, destToken: tok[nm] }), [kpp]); const got = (await tokBal(tok[nm])) - t0; check(`9.withdraw.${nm}`, got === cap, `${nm} withdrew ${got} atoms == capital ${cap}; token balance ${await tokBal(tok[nm])} of deposited ${DEP}`); }
    catch (e: any) { check(`9.withdraw.${nm}`, false, e.rec?.name ?? e.message); }
  }
  const eq1 = await pnl(); log(`   equity (capital+locked) before exits ${eq0.a}/${eq0.b}, after ${eq1.a}/${eq1.b}`);
  const fin = monitor("final");
  check("9.final-conservation", !!fin.find("CONS_OK") && !fin.rep.results.some((x: any) => x.check === "conservation" && x.severity !== "OK"), `final: ${fin.find("CONS_OK")?.reason}`);
  // the drill market is resolved and empty: lift the halt with the same tool so the cluster is left without a standing CRIT
  const un = halt(["--unhalt", "--send", "--keypair", guardianFile]); fs.writeFileSync(path.join(EVID, "halt-3-unhalt.txt"), `exit ${un.status}\n${un.stdout}${un.stderr}`);
  check("9.unhalt", un.status === 0 && (await cc.getRelayCfg(RELAYCFG)).halt === 0, `SetHalt(0) through the tool (exit ${un.status}); relay cfg halt = ${(await cc.getRelayCfg(RELAYCFG)).halt}`);
  const fin2 = monitor("after-unhalt"); check("9.monitor-no-halt-after-unhalt", !fin2.find("RELAY_HALTED", `market-${MKT_ID}`) && !fin2.find("RELAY_HALTED_ACKED", `market-${MKT_ID}`), "no RELAY_HALTED result for the drill market after the unhalt");
  const tokTotal = (await tokBal(tok.alice)) + (await tokBal(tok.bob));
  check("9.users-made-whole", tokTotal >= 2n * DEP - 4n * DEP / 1000n, `alice + bob hold ${tokTotal} atoms of the ${2n * DEP} deposited (the difference is trade/close fees: ${2n * DEP - tokTotal})`);

  // ============================================================ 10. fault injection (local only)
  if (NET === "local") await faults();
  else log("=== 10. fault injection skipped: account override exists on the local validator only");

  const failed = results.filter((r) => !r.ok).length;
  fs.writeFileSync(path.join(EVID, "result.json"), JSON.stringify({ net: NET, rpcHost: hostOnly(RPC), checks: results, passed: results.length - failed, failed, txCount: txs.length, keeperCranks: { landed: keeperLanded, failed: keeperFailed } }, null, 1));
  log(`DRILL ${NET}: ${results.length - failed} ok / ${failed} FAILED, ${txs.length} txs`);
  return failed;
}

// ---------------------------------------------------------------- fault injection: each fault is written with surfnet_setAccount, the monitor must go CRIT, then the original bytes are restored and it must go back to OK
async function faults() {
  log("=== 10. fault injection (local validator account overrides)");
  const snap = async (k: PublicKey) => { const i = await conn.getAccountInfo(k, "confirmed"); if (!i) throw new Error(`missing ${k.toBase58()}`); return { lamports: BigInt(i.lamports), data: Buffer.from(i.data), owner: i.owner.toBase58(), executable: i.executable }; };
  const fault = async (id: string, key: PublicKey, mutate: (d: Buffer) => void, want: string, checks = "conservation,integrity") => {
    const orig = await snap(key), d = Buffer.from(orig.data); mutate(d);
    await setAccountRaw(key, { ...orig, data: d });
    const m = monitor(`fault-${id}`, [], checks); const f = m.find(want);
    check(`10.${id}`, !!f && f.severity === "CRIT" && m.code === 2, `${want} ${f?.severity} (monitor exit ${m.code}): ${f?.reason?.slice(0, 150)}`);
    await setAccountRaw(key, orig);
    const r = monitor(`fault-${id}-restored`, [], checks); check(`10.${id}.restored`, !r.rep.results.some((x: any) => x.severity !== "OK" && x.check !== "freshness") && r.code === 0, `after restoring the bytes: monitor exit ${r.code}`);
  };
  // the market is Resolved and drained; re-create a live book so the sums are non-trivial: deposit into a fresh portfolio
  const carol = Keypair.generate(); const ct = await tokFor(carol.publicKey, 1_000_000n); const cp = Keypair.generate();
  await send("10.carol.portfolio", [...(await lean.createPortfolio({ owner: carol.publicKey, portfolio: cp.publicKey, payer: funder.publicKey })), SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: carol.publicKey, lamports: 5_000_000 })], [cp, carol]);
  await send("10.carol.deposit", await lean.deposit({ portfolio: cp.publicKey, depositor: carol.publicKey, sourceToken: ct, amount: 1_000_000n }), [carol]);
  const okNow = monitor("fault-baseline", [], "conservation,integrity"); check("10.baseline", okNow.code === 0 && !!okNow.find("CONS_OK"), `baseline before faults: exit ${okNow.code}`);
  await fault("dex-vaultBalance+7", DEX, (d) => d.writeBigUInt64LE(d.readBigUInt64LE(88) + 7n, 88), "CONS_SUM");
  await fault("dex-totalCapital-1", DEX, (d) => d.writeBigUInt64LE(d.readBigUInt64LE(96) - 1n, 96), "CONS_SUM");
  await fault("vault-token-minus-1", VAULT, (d) => d.writeBigUInt64LE(d.readBigUInt64LE(64) - 1n, 64), "CONS_VAULT_SHORT");
  await fault("market-insurance+5", MKT, (d) => d.writeBigUInt64LE(d.readBigUInt64LE(184) + 5n, 184), "CONS_MARKET_SUM");
  await fault("portfolio-capital+9", cp.publicKey, (d) => d.writeBigUInt64LE(d.readBigUInt64LE(88) + 9n, 88), "CONS_CAPITAL_SUM");
  const lpd = new PublicKey(manifest.programs.launcher.programData);
  await fault("launcher-elf-bitflip", lpd, (d) => { d[45 + 1000] ^= 1; }, "INTEG_HASH_MISMATCH");
  // keeper liveness fault: a health file that stopped being written
  const hf = path.join(process.env.WORK!, "health-relay.json"); fs.writeFileSync(hf, JSON.stringify({ writtenAt: new Date(Date.now() - 400_000).toISOString(), health: { code: 0, uptimeSec: 1, crank: { lastOkMs: Date.now() - 400_000, consecutiveErrors: 0 } } }));
  const mk = monitor("fault-keeper-file-stale", ["--keeper-health-file", hf], "keeper"); const kf = mk.find("KEEPER_FILE_STALE");
  check("10.keeper-file-stale", !!kf && kf.severity === "CRIT" && mk.code === 2, `${kf?.code} ${kf?.severity}: ${kf?.reason?.slice(0, 120)}`);
  fs.rmSync(hf, { force: true });
}

main().then((failed) => { process.exit(failed ? 1 : 0); }).catch((e) => { log(`FATAL ${String(e?.message ?? e).slice(0, 600)}`); fs.writeFileSync(path.join(EVID, "result.json"), JSON.stringify({ net: NET, fatal: String(e?.message ?? e).slice(0, 600), checks: results }, null, 1)); process.exit(2); });
