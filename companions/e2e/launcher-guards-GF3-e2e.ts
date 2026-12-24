/**
 * launcher guard rows GF3 (add-ons #392, bug class "a record bound/written from an account with 0 lamports is deleted by the runtime at tx end"):
 * the `requireFunded` checks of Companions/Launcher.lean (refusal AccountNotRentExempt) at InitLauncher (cfg, registry), LaunchMarket (mrec, mkt)
 * and BindVault (pv, lpPfl, seedRec). Every row is SIMULATE-ONLY (nothing lands except the one real InitLauncher that provides the LaunchMarket cfg).
 *
 * Row pairs. GF3.ctl.* is the CONTROL: the same instruction over the same fixture, every account funded (accounts that a client creates are created in the
 * SAME transaction with System CreateAccount, exactly as launcher-e2e.ts does); it must be accepted, or (pv) reach the next expected non-lamport error.
 * GF3.ghost.* is the GHOST case: the one account is created in the same transaction by System Allocate + Assign (no CreateAccount, never funded, 0 lamports),
 * every other check passes, and the Launcher instruction must fail with AccountNotRentExempt, raised by the Launcher instruction itself (last instruction).
 *
 * Reachability per site (why a ghost is, or is not, an in-tx Allocate + Assign):
 *   cfg, registry, mrec (Launcher-owned, all-zero), mkt (Core-owned, all-zero): an all-zero account is exactly what the handlers expect -> in-tx ghost.
 *   pv (vault-owned): the funded check sits right after the owner/size check and BEFORE the magic check -> in-tx ghost (Allocate size + Assign vault program).
 *   lpPfl: only its key is compared with vault.vaultPortfolio (no owner / data check) -> in-tx ghost (Allocate + Assign Core).
 *   seedRec (vault-owned): checked after owner, size, magic, vault key and share arithmetic, which need the vault program's state. A planted 0-lamport
 *     account is NOT an option (the simnet loads it as absent: refusal deadShares 1098 before the funded check). The vault's own DepositVault initialises a
 *     receipt whose magic is 0 and never looks at its lamports, so the ghost is built in the SAME tx: Allocate + Assign(vault program), DepositVault
 *     (real vault, real deposit), BindVault. The control creates the receipt with CreateAccount instead.
 *   Activate adp (OracleAdapter-owned): same recipe, Allocate + Assign(OracleAdapter), adapterInit, Activate over a real launched market, real pool, real feed.
 *   Activate mkt and bufPool: NOT COVERED (see the report): a Core market / an IM pool PDA with valid state and 0 lamports cannot exist (only the owning program
 *     can debit it, and it creates both funded), and a planted 0-lamport account is dropped by the simnet.
 * Env as launcher-e2e.ts (SOLANA_RPC_URL, V2_MANIFEST, LAUNCHER_ID, HOME, OUT_JSON).
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, VersionedTransaction, sendAndConfirmTransaction, SYSVAR_CLOCK_PUBKEY } from "@solana/web3.js";
import { createAccount as createTokAccount, mintTo } from "@solana/spl-token";
import { deriveOracleAuth, deriveDexVault, adapterInit } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { pvInitVault, pvDeposit, deriveVaultAuthority, PV_VAULT_SIZE, PV_RECEIPT_SIZE, PV_PORTFOLIO_SIZE } from "../../work/percolator-cli-local/src/lean/percolator-vault.js";
import { mockPythBytes } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import { deriveInsPool, insInitPool } from "../../work/percolator-cli-local/src/lean/insurance-module.js";
import { MARKET_SIZE, ADAPTER_CFG_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { LAUNCHER_CFG_SIZE_V7, MARKET_RECORD_SIZE, FEED_REGISTRY_SIZE, LERR, deriveSplitPda, initLauncher, launchMarket, LaunchParams, PYTH_PUSH_PROGRAM, PYTH_RECEIVER, derivePushFeed, registerFeed, activate, bindVault } from "../client/launcher.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const LP = new PublicKey(process.env.LAUNCHER_ID!);
const IM = new PublicKey(mani.insuranceModule), OA = new PublicKey(mani.oracleAdapter), PVP = new PublicKey(mani.percolatorVault), OAM = new PublicKey(mani.oracleAmmMatcher);
const TOLY_BTC_ADP = new PublicKey(mani.markets.BTC.adapterCfg);
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const NOT_RENT_EXEMPT = "AccountNotRentExempt"; // built-in ProgramError (code 0x10 << 32) that requireFunded returns (Err.accountNotRentExempt)
const LAUNCHER_VERSION = 10;
const CFG_SIZE = LAUNCHER_CFG_SIZE_V7, REG_SIZE = FEED_REGISTRY_SIZE, REC_SIZE = MARKET_RECORD_SIZE;
const PV_SIZE = 304, PVREC_SIZE = 152; // pinned Percolator sizes: PvOff.size, PvRecOff.size (src/percolator-lean-a653dcf)
const MAGIC_MARKET = 0x50544b4d, MAGIC_PVAULT = 0x544c5650, MAGIC_PVREC = 0x524c5650;
const MIN_LOCKUP = 150n, MARKET_ID = 7n, TOTAL = 200_000n, DEAD = 1000n;

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const rent = (n: number) => conn.getMinimumBalanceForRentExemption(n);
async function setRaw(key: PublicKey, owner: PublicKey, data: Buffer, lamports?: number) {
  const lam = lamports ?? await rent(data.length);
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
    params: [key.toBase58(), { lamports: lam, data: data.toString("hex"), owner: owner.toBase58(), executable: false }] }) });
  const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`);
}
/** the in-tx creation of `kp`: funded (System CreateAccount) or ghost (System Allocate + Assign, never funded) */
async function mk(kp: Keypair, size: number, owner: PublicKey, funded: boolean): Promise<TransactionInstruction[]> {
  if (funded) return [SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await rent(size), space: size, programId: owner })];
  return [SystemProgram.allocate({ accountPubkey: kp.publicKey, space: size }), SystemProgram.assign({ accountPubkey: kp.publicKey, programId: owner })];
}
/** simulate `ixs` (the Launcher instruction is the LAST one); want = custom code, built-in InstructionError name, or null (accepted). Nothing lands.
 *  A refusal only counts if the Launcher instruction (index ixs.length-1) raised it. */
async function simRow(id: string, ixs: TransactionInstruction[], signers: Keypair[], want: number | string | null, why: string) {
  const tx = new Transaction().add(...ixs); tx.feePayer = funder.publicKey; tx.recentBlockhash = (await conn.getLatestBlockhash("confirmed")).blockhash;
  const vtx = new VersionedTransaction(tx.compileMessage());
  vtx.sign([funder, ...signers.filter((k) => !k.publicKey.equals(funder.publicKey))]);
  const sim = await conn.simulateTransaction(vtx, { sigVerify: false, replaceRecentBlockhash: true, commitment: "confirmed" });
  const err: any = sim.value.err;
  if (process.env.GF3_DEBUG) console.log(id, JSON.stringify(err), sim.value.logs);
  if (want === null) { check(id, err === null, `${why}: ${err === null ? "accepted (simulated)" : "REFUSED " + JSON.stringify(err).slice(0, 160) + " " + (sim.value.logs ?? []).slice(-2).join(" | ").slice(0, 200)} (want accepted)`); return; }
  if (err === null) { check(id, false, `${why}: would LAND (simulated), expected ${want}`); return; }
  const idx = err?.InstructionError?.[0], ie = err?.InstructionError?.[1];
  const got = typeof ie?.Custom === "number" ? ie.Custom : typeof ie === "string" ? ie : null;
  const lastIx = idx === ixs.length - 1;
  check(id, got === want && lastIx, `${why}: refused with ${got ?? "other " + JSON.stringify(err).slice(0, 160)} by instruction #${idx}${lastIx ? " (the Launcher instruction)" : " (NOT the Launcher instruction)"} (want ${want}; simulated)`);
}

// ---------------- InitLauncher: cfg + registry
const fresh = () => Keypair.generate().publicKey;
const ownerKp = Keypair.generate(), creator = Keypair.generate();
function initIx(cfg: PublicKey, registry: PublicKey) {
  return initLauncher(LP, { cfg, registry, pythPushProg: PYTH_PUSH_PROGRAM, percolator: P, dex: DEX, protocolOwner: ownerKp.publicKey, insuranceModule: IM, oracleAdapter: OA, percolatorVault: PVP,
    protocolBps: 2000n, bufferBps: 1200n, lpBps: 3200n, minTradeFeeBps: 5n, bufCooldown: 0n, bufDelay: 300n, feedOwners: [fresh(), fresh(), fresh()], authority: funder.publicKey, minLpLockup: 150n, lpDripSlots: 1200n });
}
/** InitLauncher over a cfg and a registry created in the same tx; `ghost` names the one that is Allocate + Assign only */
async function initRow(id: string, why: string, want: string | null, ghost?: "cfg" | "registry") {
  const c = Keypair.generate(), g = Keypair.generate();
  const ixs = [...await mk(c, CFG_SIZE, LP, ghost !== "cfg"), ...await mk(g, REG_SIZE, LP, ghost !== "registry"), initIx(c.publicKey, g.publicKey)];
  await simRow(id, ixs, [c, g], want, why);
}

// ---------------- LaunchMarket: mrec + mkt
const params: LaunchParams = { initPrice: 100_000_000n, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: 1500n, minMm: 1000n };
const FAKE_STORE = fresh(), FAKE_SB = fresh();
async function realCfg() {
  const c = Keypair.generate(), g = Keypair.generate();
  const ix = initLauncher(LP, { cfg: c.publicKey, registry: g.publicKey, pythPushProg: PYTH_PUSH_PROGRAM, percolator: P, dex: DEX, protocolOwner: ownerKp.publicKey, insuranceModule: IM, oracleAdapter: OA, percolatorVault: PVP,
    protocolBps: 2000n, bufferBps: 1200n, lpBps: 3200n, minTradeFeeBps: 5n, bufCooldown: 0n, bufDelay: 300n, feedOwners: [PYTH_RECEIVER, FAKE_STORE, FAKE_SB], authority: funder.publicKey, minLpLockup: 150n, lpDripSlots: 1200n });
  await sendAndConfirmTransaction(conn, new Transaction().add(...await mk(c, CFG_SIZE, LP, true), ...await mk(g, REG_SIZE, LP, true), ix), [funder, c, g], { commitment: "confirmed" });
  return { cfg: c.publicKey, reg: g.publicKey };
}
async function launchRow(CFG: PublicKey, id: string, why: string, want: string | null, ghost?: "mrec" | "mkt") {
  const rec = Keypair.generate(), mkt = Keypair.generate(), adp = fresh();
  const [split, bump] = deriveSplitPda(LP, rec.publicKey);
  const [bufPool, bufBump] = deriveInsPool(IM, mkt.publicKey, 0n, 300n, 1);
  const [adpAuth, oBump] = deriveOracleAuth(OA, adp);
  const lix = launchMarket(LP, { cfg: CFG, record: rec.publicKey, creator: creator.publicKey, percolator: P, dex: DEX, market: mkt.publicKey, mint: MINT, oracleAuth: adpAuth, splitPda: split, bump, bufBump,
    params: { ...params, bufferAuth: bufPool }, oracleCfg: adp, oracleBump: oBump, oracleClass: 0 });
  const ixs = [...await mk(rec, REC_SIZE, LP, ghost !== "mrec"), ...await mk(mkt, MARKET_SIZE, P, ghost !== "mkt"), lix];
  await simRow(id, ixs, [rec, mkt, creator], want, why);
}

// ---------------- BindVault: pv, lpPfl, seedRec
const r = (pubkey: PublicKey, isSigner = false) => ({ pubkey, isSigner, isWritable: false });
const w = (pubkey: PublicKey, isSigner = false) => ({ pubkey, isSigner, isWritable: true });
type BG = { ghost?: "pv" | "lpPfl"; pflInTx?: boolean };
/** BindVault over planted cfg / record / market (as GE2) and: pv (vault-owned, valid state), lpPfl (Core-owned), seed receipt (vault-owned, valid state).
 *  ghost "pv": pv created in-tx by Allocate + Assign (zero data, 0 lamports); ctl for it = same with CreateAccount (zero data, funded).
 *  ghost "lpPfl": lpPfl created in-tx, Allocate + Assign; ctl (pflInTx) = CreateAccount. ghost "seedRec": planted with lamports 0 (valid content). */
async function bindRow(id: string, why: string, want: number | string | null, o: BG & { pvInTx?: boolean } = {}) {
  const cfgK = fresh(), regK = fresh(), recK = fresh(), mktK = fresh(), seedK = fresh();
  const pvKp = Keypair.generate(), pflKp = Keypair.generate();
  const cb = Buffer.alloc(CFG_SIZE); cb.writeUInt32LE(0x46434c50, 0); cb[4] = LAUNCHER_VERSION; P.toBuffer().copy(cb, 8); DEX.toBuffer().copy(cb, 40);
  ownerKp.publicKey.toBuffer().copy(cb, 104); PVP.toBuffer().copy(cb, 416); cb.writeBigUInt64LE(MIN_LOCKUP, 456); regK.toBuffer().copy(cb, 472);
  await setRaw(cfgK, LP, cb);
  const rb = Buffer.alloc(REC_SIZE); rb.writeUInt32LE(0x524d4c50, 0); cfgK.toBuffer().copy(rb, 8); mktK.toBuffer().copy(rb, 40); rb.writeBigUInt64LE(MARKET_ID, 104);
  await setRaw(recK, LP, rb);
  const mb = Buffer.alloc(MARKET_SIZE); mb.writeUInt32LE(MAGIC_MARKET, 0); mb.writeBigUInt64LE(MARKET_ID, 8);
  await setRaw(mktK, P, mb);
  const pre: TransactionInstruction[] = []; const signers: Keypair[] = [ownerKp];
  if (o.ghost === "pv" || o.pvInTx) { pre.push(...await mk(pvKp, PV_SIZE, PVP, o.ghost !== "pv")); signers.push(pvKp); }
  else {
    const pb = Buffer.alloc(PV_SIZE); pb.writeUInt32LE(MAGIC_PVAULT, 0); pb[5] = 1; P.toBuffer().copy(pb, 8); DEX.toBuffer().copy(pb, 40); pflKp.publicKey.toBuffer().copy(pb, 72);
    pb.writeBigUInt64LE(MIN_LOCKUP, 136); pb.writeBigUInt64LE(0n, 144); pb.writeBigUInt64LE(TOTAL, 152); pb.writeBigUInt64LE(MARKET_ID, 200);
    await setRaw(pvKp.publicKey, PVP, pb);
  }
  if (o.ghost === "lpPfl" || o.pflInTx) { pre.push(...await mk(pflKp, 16, P, o.ghost !== "lpPfl")); signers.push(pflKp); }
  else await setRaw(pflKp.publicKey, SystemProgram.programId, Buffer.alloc(0));   // funded, empty (as GE2)
  const sb = Buffer.alloc(PVREC_SIZE); sb.writeUInt32LE(MAGIC_PVREC, 0); pvKp.publicKey.toBuffer().copy(sb, 8); sb.writeBigUInt64LE(TOTAL - DEAD, 72);
  await setRaw(seedK, PVP, sb);
  const bind = new TransactionInstruction({ programId: LP, keys: [r(cfgK), w(recK), r(mktK), r(pvKp.publicKey), r(pflKp.publicKey), r(ownerKp.publicKey, true), r(seedK)], data: Buffer.from([4]) });
  await simRow(id, [...pre, bind], signers, want, why);
}

async function main() {
  console.log(`launcher GF3 guards e2e: RPC ${RPC} launcher ${LP.toBase58()}`);
  // ---------------- InitLauncher (handleInitLauncher: requireFunded cfg, requireFunded registry)
  await initRow("GF3.ctl.init", "cfg and registry both created funded in the same tx", null);
  await initRow("GF3.ghost.cfg", "cfg created by Allocate + Assign only (0 lamports), registry funded", NOT_RENT_EXEMPT, "cfg");
  await initRow("GF3.ghost.registry", "registry created by Allocate + Assign only (0 lamports), cfg funded", NOT_RENT_EXEMPT, "registry");

  // ---------------- LaunchMarket (handleLaunchMarket: requireFunded mrec, requireFunded mkt)
  const CFG = (await realCfg()).cfg;
  await launchRow(CFG, "GF3.ctl.launch", "record and market both created funded in the same tx", null);
  await launchRow(CFG, "GF3.ghost.mrec", "record created by Allocate + Assign only (0 lamports), market funded", NOT_RENT_EXEMPT, "mrec");
  await launchRow(CFG, "GF3.ghost.mkt", "market (Core-owned) created by Allocate + Assign only (0 lamports), record funded", NOT_RENT_EXEMPT, "mkt");

  // ---------------- BindVault (handleBindVault: requireFunded pv, requireFunded lpPfl, requireFunded seedRec)
  await bindRow("GF3.ctl.bind", "all accounts funded (planted vault, receipt and portfolio)", null);
  await bindRow("GF3.ctl.bind-pfl-in-tx", "lpPortfolio created funded in the same tx (CreateAccount)", null, { pflInTx: true });
  await bindRow("GF3.ctl.pv", "vault created funded in the same tx (zero data): passes owner, size and funded checks, refused at the magic check (badVault)", LERR.badVault, { pvInTx: true });
  await bindRow("GF3.ghost.pv", "vault created by Allocate + Assign(vault program) only (0 lamports, right size): refused before the magic check", NOT_RENT_EXEMPT, { ghost: "pv" });
  await bindRow("GF3.ghost.lpPfl", "lpPortfolio created by Allocate + Assign only (0 lamports); vault, receipt valid", NOT_RENT_EXEMPT, { ghost: "lpPfl" });

  // ---------------- real launched market + real vault + real adapter: seedRec (BindVault) and adp (Activate) ghosts built in the same tx
  const { cfg: CFG2, reg: REG2 } = await realCfg();
  const clockSlot = async () => { const c = (await conn.getAccountInfo(SYSVAR_CLOCK_PUBKEY))!.data; return { slot: c.readBigUInt64LE(0), ts: c.readBigInt64LE(32) }; };
  const tb = (await conn.getAccountInfo(TOLY_BTC_ADP))!.data; const FEED_TYPE = tb[5], FEED_ID = Buffer.from(tb.subarray(160, 192));
  const [PFEED, PBUMP] = derivePushFeed(PYTH_PUSH_PROGRAM, 0, FEED_ID);
  const PX = 100_000_000n;
  const refreshFeed = async () => { const c = await clockSlot();
    await setRaw(PFEED, PYTH_RECEIVER, mockPythBytes({ authority: PFEED, feedId: FEED_ID.toString("hex"), priceE6: PX, confE6: (PX * 4n) / 10_000n, publishTime: c.ts, postedSlot: c.slot - 1n })); };
  await refreshFeed();
  await sendAndConfirmTransaction(conn, new Transaction().add(registerFeed(LP, { cfg: CFG2, registry: REG2, protocolOwner: ownerKp.publicKey, feed: PFEED, feedType: 1, shard: 0, bump: PBUMP })), [funder, ownerKp], { commitment: "confirmed" });
  const rec = Keypair.generate(), mkt = Keypair.generate(), adp = Keypair.generate();
  const [split, sbump] = deriveSplitPda(LP, rec.publicKey);
  const [bufPool, bufBump] = deriveInsPool(IM, mkt.publicKey, 0n, 300n, 1);
  const [adpAuth, oBump] = deriveOracleAuth(OA, adp.publicKey);
  await sendAndConfirmTransaction(conn, new Transaction().add(...await mk(rec, REC_SIZE, LP, true), ...await mk(mkt, MARKET_SIZE, P, true),
    launchMarket(LP, { cfg: CFG2, record: rec.publicKey, creator: creator.publicKey, percolator: P, dex: DEX, market: mkt.publicKey, mint: MINT, oracleAuth: adpAuth, splitPda: split, bump: sbump, bufBump,
      params: { ...params, initPrice: PX, bufferAuth: bufPool }, oracleCfg: adp.publicKey, oracleBump: oBump, oracleClass: 0 })), [funder, rec, mkt, creator], { commitment: "confirmed" });
  await sendAndConfirmTransaction(conn, new Transaction().add(insInitPool(IM, { payer: funder.publicKey, market: mkt.publicKey, dex: DEX, quoteMint: MINT, percolatorProgram: P, cooldownSlots: 0n, withdrawDelaySlots: 300n, poolKind: 1 })), [funder], { commitment: "confirmed" });
  const marketId = (await conn.getAccountInfo(mkt.publicKey))!.data.readBigUInt64LE(8);

  // ---- Activate adp: the adapter cfg is initialised in the same tx by the real adapterInit (control: CreateAccount; ghost: Allocate + Assign(OracleAdapter))
  const actRow = async (id: string, why: string, want: string | null, funded: boolean) => {
    await refreshFeed();
    const ixs = [...await mk(adp, ADAPTER_CFG_SIZE, OA, funded),
      adapterInit(OA, { cfg: adp.publicKey, payer: funder.publicKey, percolator: P, market: mkt.publicKey, feed: PFEED, feedType: FEED_TYPE, maxFeedAge: 60n, maxConfBps: 50n, fundingBpsPerStep: 0n, feedId: FEED_ID }),
      activate(LP, { cfg: CFG2, record: rec.publicKey, market: mkt.publicKey, adapterCfg: adp.publicKey, bufPool, registry: REG2, legs: [{ feed: PFEED, idx: 0 }] })];
    await simRow(id, ixs, [adp], want, why);
  };
  await actRow("GF3.ctl.act", "adapter cfg created funded and initialised in the same tx, real market, pool and feed: Activate accepted", null, true);
  await actRow("GF3.ghost.act.adp", "adapter cfg created by Allocate + Assign(OracleAdapter) only (0 lamports) and initialised by adapterInit; every other Activate check passes", NOT_RENT_EXEMPT, false);

  // ---- BindVault seedRec: real vault (no positions), receipt initialised by the vault's DepositVault in the same tx
  const tokFor = async (owner: PublicKey) => createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" });
  const dep = Keypair.generate(); const depTok = await tokFor(dep.publicKey);
  await mintTo(conn, funder, MINT, depTok, funder, 40_000_000_000n, [], { commitment: "confirmed" });
  const vault = Keypair.generate(), pfl = Keypair.generate(); const [vauth] = deriveVaultAuthority(PVP, vault.publicKey); const feeTok = await tokFor(vauth);
  await sendAndConfirmTransaction(conn, new Transaction().add(
    SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: vault.publicKey, lamports: await rent(PV_VAULT_SIZE), space: PV_VAULT_SIZE, programId: PVP }),
    SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: pfl.publicKey, lamports: await rent(PV_PORTFOLIO_SIZE), space: PV_PORTFOLIO_SIZE, programId: P }),
    pvInitVault(PVP, { vault: vault.publicKey, payer: funder.publicKey, dex: DEX, vaultPortfolio: pfl.publicKey, vaultFeeTok: feeTok, percolatorProgram: P, matcherProgram: OAM, lockupSlots: 150n, depositCap: 0n,
      minDeposit: 1_000_000n, allowedMarketIds: [marketId], withdrawDelaySlots: 0n })), [funder, vault, pfl], { commitment: "confirmed" });
  const [VAULT] = deriveDexVault(P, DEX);
  const seedRow = async (id: string, why: string, want: string | null, funded: boolean) => {
    const rc = Keypair.generate();
    const ixs = [...await mk(rc, PV_RECEIPT_SIZE, PVP, funded),
      pvDeposit(PVP, { dex: DEX, mint: MINT, vault: VAULT }, { vault: vault.publicKey, receipt: rc.publicKey, owner: dep.publicKey, vaultPortfolio: pfl.publicKey, percolatorProgram: P, sourceToken: depTok, amount: 20_000_000n, receiptSigner: true }),
      bindVault(LP, { cfg: CFG2, record: rec.publicKey, market: mkt.publicKey, vault: vault.publicKey, vaultPortfolio: pfl.publicKey, protocolOwner: ownerKp.publicKey, seedReceipt: rc.publicKey })];
    await simRow(id, ixs, [rc, dep, ownerKp], want, why);
  };
  await seedRow("GF3.ctl.seed", "seed receipt created funded in the same tx and initialised by the vault's DepositVault: BindVault accepted", null, true);
  await seedRow("GF3.ghost.seedRec", "seed receipt created by Allocate + Assign(vault program) only (0 lamports) and initialised by the vault's DepositVault: BindVault refused", NOT_RENT_EXEMPT, false);

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(rows, null, 1));
  console.log(`\nLAUNCHER GF3 E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e); console.log(`\nLAUNCHER GF3 E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
