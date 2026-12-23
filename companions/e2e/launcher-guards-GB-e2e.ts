/**
 * launcher guard rows, group GB (lane checklist-launcher, PROD-052 item 4): the guards and branches of LaunchMarket (Launcher.lean handleLaunchMarket),
 * checkCoreMarket (reached through Distribute), allowEntry (reached through RegisterFeed), pda3Eq (reached through UnverifyMark) and verifyBufPoolPda.
 * Every row is simulated (nothing lands except one real launch that provides a record and a market to clone). Each row violates exactly one guard
 * (all earlier guards pass) and asserts that guard's own error: a custom code, or the built-in InstructionError name. A row named "...-ok"
 * must be accepted (simulation succeeds): it discriminates the branch.
 * Accounts that a row needs in a given state (a record owned by the launcher, a market owned by Core, a gate config) are placed with the
 * surfnet_setAccount cheatcode, as launcher-e2e.ts does for its feed fixtures. A signer flag without a signature is legal in simulation
 * (the RPC does not verify signatures), which is how a PDA is made a "signer".
 * Env as launcher-e2e.ts (SOLANA_RPC_URL, V2_MANIFEST, LAUNCHER_ID, HOME, OUT_JSON).
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, VersionedTransaction, sendAndConfirmTransaction } from "@solana/web3.js";
import { deriveOracleAuth } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { deriveInsPool } from "../../work/percolator-cli-local/src/lean/insurance-module.js";
import { MARKET_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import {
  LAUNCHER_CFG_SIZE_V7, MARKET_RECORD_SIZE, LERR, deriveSplitPda, initLauncher, launchMarket, distribute, unverifyMark, registerFeed, activate, bindVault, unverify,
  FEED_REGISTRY_SIZE, LaunchParams, PYTH_PUSH_PROGRAM, PYTH_RECEIVER,
} from "../client/launcher.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const LP = new PublicKey(process.env.LAUNCHER_ID!);
const IM = new PublicKey(mani.insuranceModule), OA = new PublicKey(mani.oracleAdapter), PVP = new PublicKey(mani.percolatorVault);
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const PERR = { invalidMagic: 100, aliasedAccounts: 109, invalidTokenProg: 120 }; // Percolator/Layout.lean PErr
const RO = { rec: 5, oracleClass: 6, oracleBump: 7, cfg: 8, market: 40 }; // RecOff (verified, oracleClass, oracleBump, cfg, market)
const MK = { oracleAuth: 48, lastOracleSlot: 88 }; // MktOff (Percolator/Layout.lean)

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
const rentFor = (n: number) => conn.getMinimumBalanceForRentExemption(n);
async function setRawAccount(key: PublicKey, owner: PublicKey, data: Buffer, lamports = 20_000_000) {
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
    params: [key.toBase58(), { lamports, data: data.toString("hex"), owner: owner.toBase58(), executable: false }] }) });
  const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`);
}
async function newProgAcct(owner: PublicKey, size: number) {
  const kp = Keypair.generate();
  return { kp, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await rentFor(size), space: size, programId: owner }) };
}
/** simulate `ixs`; want = custom code, built-in InstructionError name, or null (must be accepted). Nothing lands. */
async function simRow(id: string, ixs: TransactionInstruction[], signers: Keypair[], want: number | string | null, why: string) {
  const tx = new Transaction().add(...ixs); tx.feePayer = funder.publicKey; tx.recentBlockhash = (await conn.getLatestBlockhash("confirmed")).blockhash;
  const vtx = new VersionedTransaction(tx.compileMessage()); // signatures left zero for keys we do not hold (a PDA flagged as signer): sigVerify off
  vtx.sign([funder, ...signers.filter((k) => !k.publicKey.equals(funder.publicKey))]);
  const sim = await conn.simulateTransaction(vtx, { sigVerify: false, replaceRecentBlockhash: true, commitment: "confirmed" });
  const err: any = sim.value.err;
  if (want === null) { check(id, err === null, `${why}: ${err === null ? "accepted (simulated)" : "REFUSED " + JSON.stringify(err).slice(0, 160) + " " + (sim.value.logs ?? []).slice(-2).join(" | ").slice(0, 200)} (want accepted)`); return; }
  if (err === null) { check(id, false, `${why}: would LAND (simulated), expected ${want}`); return; }
  const ie = err?.InstructionError?.[1];
  const got = typeof ie?.Custom === "number" ? ie.Custom : typeof ie === "string" ? ie : null;
  check(id, got === want, `${why}: refused with ${got ?? "other " + JSON.stringify(err).slice(0, 160)} (want ${want}; simulated)`);
}

const MOCK_PUSH = PYTH_PUSH_PROGRAM;
const FAKE_STORE = Keypair.generate().publicKey, FAKE_SB = Keypair.generate().publicKey;
const protocolOwner = Keypair.generate(), creator = Keypair.generate();
const params: LaunchParams = { initPrice: 100_000_000n, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: 1500n, minMm: 1000n };
const MIN_FEE = 5n;
const RELAY_PROG = Keypair.generate().publicKey, GATE_CFG = Keypair.generate().publicKey, GATE_PROG = Keypair.generate().publicKey;

type CfgI = { kp: Keypair; reg: Keypair; cooldown: bigint; delay: bigint };
async function initCfg(o: { delay?: bigint; feedOwners?: PublicKey[]; feedRelay?: PublicKey; gateCfg?: PublicKey } = {}): Promise<CfgI> {
  const c = await newProgAcct(LP, LAUNCHER_CFG_SIZE_V7), g = await newProgAcct(LP, FEED_REGISTRY_SIZE);
  const delay = o.delay ?? 300n;
  const ix = initLauncher(LP, { cfg: c.kp.publicKey, registry: g.kp.publicKey, pythPushProg: MOCK_PUSH, percolator: P, dex: DEX, protocolOwner: protocolOwner.publicKey, insuranceModule: IM, oracleAdapter: OA, percolatorVault: PVP,
    protocolBps: 2000n, bufferBps: 1200n, lpBps: 3200n, minTradeFeeBps: MIN_FEE, bufCooldown: 0n, bufDelay: delay,
    feedOwners: o.feedOwners ?? [PYTH_RECEIVER, FAKE_STORE, FAKE_SB], authority: funder.publicKey, minLpLockup: 150n, lpDripSlots: 1200n, feedRelay: o.feedRelay, gateCfg: o.gateCfg });
  await sendAndConfirmTransaction(conn, new Transaction().add(c.ix, g.ix, ix), [funder, c.kp, g.kp], { commitment: "confirmed" });
  return { kp: c.kp, reg: g.kp, cooldown: 0n, delay };
}

type T = { rec: Keypair; mkt: Keypair; adp: PublicKey };
/** a fresh record (owned by the launcher, zeroed) and market (owned by Core, zeroed): the accounts a client creates before LaunchMarket */
async function mkT(o: { recOwner?: PublicKey; recLen?: number; recInit?: boolean; mktOwner?: PublicKey } = {}): Promise<T> {
  const rec = Keypair.generate(), mkt = Keypair.generate();
  const rd = Buffer.alloc(o.recLen ?? MARKET_RECORD_SIZE); if (o.recInit) rd.writeUInt32LE(1, 0);
  await setRawAccount(rec.publicKey, o.recOwner ?? LP, rd);
  await setRawAccount(mkt.publicKey, o.mktOwner ?? P, Buffer.alloc(MARKET_SIZE));
  return { rec, mkt, adp: Keypair.generate().publicKey };
}
type LO = { params?: Partial<LaunchParams>; cls?: number; oracleCfg?: PublicKey; oracleAuth?: PublicKey; oracleBump?: number; splitPda?: PublicKey; bump?: number;
  bufferAuth?: PublicKey; insuranceAuth?: PublicKey; percolator?: PublicKey; dex?: PublicKey; mint?: PublicKey; gate?: { gateProg: PublicKey; gateCfg: PublicKey; permit: PublicKey };
  keys?: (k: TransactionInstruction["keys"]) => void };
function lix(cf: CfgI, t: T, o: LO = {}) {
  const [split, bump] = deriveSplitPda(LP, t.rec.publicKey);
  const oc = o.oracleCfg ?? t.adp; const [adpAuth, oBump] = deriveOracleAuth(OA, oc);
  const [bufPool, bufBump] = deriveInsPool(IM, t.mkt.publicKey, cf.cooldown, cf.delay, 1);
  const ix = launchMarket(LP, { cfg: cf.kp.publicKey, record: t.rec.publicKey, creator: creator.publicKey, percolator: o.percolator ?? P, dex: o.dex ?? DEX, market: t.mkt.publicKey, mint: o.mint ?? MINT,
    oracleAuth: o.oracleAuth ?? adpAuth, splitPda: o.splitPda ?? split, bump: o.bump ?? bump, bufBump, params: { ...params, ...o.params, bufferAuth: o.bufferAuth ?? bufPool, insuranceAuth: o.insuranceAuth },
    oracleCfg: oc, oracleBump: o.oracleBump ?? oBump, oracleClass: (o.cls ?? 0) as 0 | 1, gate: o.gate });
  o.keys?.(ix.keys);
  return ix;
}
/** the PDA a FeedRelay program `prog` would give for cfg key `k` (Launcher.lean verifyPda3 FeedRelay.TAG_FRLY = "frly") */
const relayPda = (k: PublicKey, prog: PublicKey) => PublicKey.findProgramAddressSync([Buffer.from("frly"), k.toBuffer()], prog);

async function main() {
  console.log(`launcher guards GB e2e: RPC ${RPC} launcher ${LP.toBase58()}`);
  const A = await initCfg();                                   // plain cfg: delay 300, no gate, no relay, three allowed feed owners
  const D0 = await initCfg({ delay: 0n, feedOwners: [PYTH_RECEIVER] }); // buffer delay 0; only one allowed feed owner (entries 1, 2 are zero)
  const R = await initCfg({ feedRelay: RELAY_PROG });          // FeedRelay program set
  const G = await initCfg({ gateCfg: GATE_CFG });              // BetaGate pinned
  await setRawAccount(GATE_CFG, GATE_PROG, Buffer.alloc(16));
  const base = await mkT();
  const sg = [creator];

  // ---------------- control + record / account guards (handleLaunchMarket :1992-1999)
  await simRow("GB.launch.control-ok", [lix(A, base)], sg, null, "class-0 launch, cfg without gate, all inputs valid (9 accounts)");
  await simRow("GB.launch.delay0-pool-ok", [lix(D0, base)], sg, null, "control on cfg D0 (buffer delay 0): the buffer pool is the 3-seed IM PDA (no delay seed) and the launch passes");
  await simRow("GB.launch.cfg-readonly", [lix(A, base, { keys: (k) => { k[0].isWritable = false; } })], sg, "InvalidAccountData", "cfg passed read-only");
  await simRow("GB.launch.rec-not-signer", [lix(A, base, { keys: (k) => { k[1].isSigner = false; } })], sg, "MissingRequiredSignature", "record account not a signer");
  await simRow("GB.launch.rec-readonly", [lix(A, base, { keys: (k) => { k[1].isWritable = false; } })], sg, "InvalidAccountData", "record account read-only");
  { const t = await mkT({ recOwner: SystemProgram.programId }); await simRow("GB.launch.rec-wrong-owner", [lix(A, t)], sg, "IllegalOwner", "record owned by the System program, not the launcher"); }
  { const t = await mkT({ recLen: MARKET_RECORD_SIZE + 8 }); await simRow("GB.launch.rec-wrong-size", [lix(A, t)], sg, "InvalidAccountData", "record 8 bytes longer than RecOff.size"); }
  { const t = await mkT({ recInit: true }); await simRow("GB.launch.rec-already-initialized", [lix(A, t)], sg, "AccountAlreadyInitialized", "record whose first word is non-zero"); }
  await simRow("GB.launch.creator-not-signer", [lix(A, base, { keys: (k) => { k[2].isSigner = false; } })], [], "MissingRequiredSignature", "creator not a signer");

  // ---------------- identity pins (:2002-2006)
  await simRow("GB.launch.prog-mismatch", [lix(A, base, { percolator: Keypair.generate().publicKey })], sg, LERR.progMismatch, "percolator account is not cfg.percProg");
  await simRow("GB.launch.dex-mismatch", [lix(A, base, { dex: Keypair.generate().publicKey })], sg, LERR.dexMismatch, "dex account is not cfg.dex");
  await simRow("GB.launch.mint-mismatch", [lix(A, base, { mint: Keypair.generate().publicKey })], sg, LERR.mintMismatch, "mint is not cfg.quoteMint");
  { const t = await mkT({ mktOwner: SystemProgram.programId }); await simRow("GB.launch.mkt-wrong-owner", [lix(A, t)], sg, "IllegalOwner", "market account owned by the System program, not Core"); }

  // ---------------- split PDA, fee, insurance, buffer (:2009-2013)
  { const [other, ob] = deriveSplitPda(LP, Keypair.generate().publicKey);
    await simRow("GB.launch.split-pda-foreign", [lix(A, base, { splitPda: other, bump: ob })], sg, LERR.badSplitPda, "splitPda derived from another record"); }
  await simRow("GB.launch.split-pda-signer", [lix(A, base, { keys: (k) => { k[8].isSigner = true; } })], sg, LERR.badSplitPda, "the correct split PDA, flagged as a signer");
  await simRow("GB.launch.fee-below-floor", [lix(A, base, { params: { tradeFeeBps: MIN_FEE - 1n } })], sg, LERR.feeTooLow, "tradeFeeBps 4 < cfg floor 5");
  await simRow("GB.launch.insurance-auth-set", [lix(A, base, { insuranceAuth: Keypair.generate().publicKey })], sg, LERR.badInsuranceAuth, "insuranceAuth non-zero");
  await simRow("GB.launch.buffer-auth-foreign", [lix(A, base, { bufferAuth: Keypair.generate().publicKey })], sg, LERR.badBufferAuth, "bufferAuth is not the IM buffer pool PDA");
  { const t = await mkT();
    await simRow("GB.launch.buffer-delay0-ok", [lix(D0, t)], sg, null, "cfg with bufDelay 0: bufferAuth = the 6-seed IM buffer pool PDA (no delay seed) is accepted");
    await simRow("GB.launch.buffer-delay0-with-delay-seed", [lix(D0, t, { bufferAuth: deriveInsPool(IM, t.mkt.publicKey, 0n, 300n, 1)[0] })], sg, LERR.badBufferAuth, "cfg with bufDelay 0, bufferAuth = pool PDA of delay 300"); }

  // ---------------- oracle class branch (:2018-2028)
  { const t = await mkT();
    await simRow("GB.launch.oracle-cfg-zero", [lix(A, t, { oracleCfg: PublicKey.default })], sg, LERR.badAdapter, "oracleCfg all zero (its OA PDA is supplied, so only the zero check refuses)");
    await simRow("GB.launch.class0-stale-below-grace", [lix(A, t, { params: { maxStaleness: 315n } })], sg, LERR.markTerms, "class 0 with maxStaleness 315 < 316");
    await simRow("GB.launch.class0-oracle-auth-foreign", [lix(A, t, { oracleAuth: Keypair.generate().publicKey })], sg, LERR.badAdapter, "class 0, oracleAuth is not the OA PDA of oracleCfg");
    const rc = Keypair.generate().publicKey; const [rpda, rb] = relayPda(rc, RELAY_PROG);
    await simRow("GB.launch.class1-relay-ok", [lix(R, t, { cls: 1, oracleCfg: rc, oracleAuth: rpda, oracleBump: rb })], sg, null, "class 1 on a cfg with a FeedRelay program, oracleAuth = the relay PDA of oracleCfg");
    await simRow("GB.launch.class1-oracle-auth-foreign", [lix(R, t, { cls: 1, oracleCfg: rc, oracleAuth: Keypair.generate().publicKey, oracleBump: rb })], sg, LERR.badAdapter, "class 1, oracleAuth is not the relay PDA of oracleCfg");
    await simRow("GB.launch.class2-refused", [lix(R, t, { cls: 2, oracleCfg: rc, oracleAuth: rpda, oracleBump: rb })], sg, LERR.badAdapter, "oracle class 2 with a valid relay PDA (only classes 0 and 1 exist)");
    const [zpda, zb] = relayPda(rc, PublicKey.default);
    await simRow("GB.launch.class1-no-relay-prog", [lix(A, t, { cls: 1, oracleCfg: rc, oracleAuth: zpda, oracleBump: zb })], sg, LERR.badAdapter, "class 1 on a cfg whose relay program is zero (oracleAuth = the PDA under the zero program)"); }

  // ---------------- BetaGate branch (:2057-2064)
  { const t = await mkT(); const permit = Keypair.generate().publicKey;
    const gk = (gateProg: PublicKey, gateCfg: PublicKey) => ({ gateProg, gateCfg, permit });
    const other = Keypair.generate().publicKey; await setRawAccount(other, GATE_PROG, Buffer.alloc(16));
    await simRow("GB.launch.gate-cfg-not-pinned", [lix(G, t, { gate: gk(GATE_PROG, other) })], sg, LERR.gateMismatch, "cfg pins a BetaGate; gateCfg is another account (also refuses a launch that skips the gate)");
    await simRow("GB.launch.gate-prog-not-owner", [lix(G, t, { gate: gk(Keypair.generate().publicKey, GATE_CFG) })], sg, LERR.gateMismatch, "gateCfg is the pinned one; gateProg is not its owner");
    await simRow("GB.launch.gate-prog-dup", [lix(G, t, { gate: gk(GATE_PROG, GATE_CFG), keys: (k) => { k[9] = { ...k[9], pubkey: k[8].pubkey }; } })], sg, PERR.aliasedAccounts, "gateProg repeats splitPda");
    await simRow("GB.launch.gate-cfg-dup", [lix(G, t, { gate: gk(GATE_PROG, GATE_CFG), keys: (k) => { k[10] = { ...k[10], pubkey: k[9].pubkey }; } })], sg, PERR.aliasedAccounts, "gateCfg repeats gateProg");
    await simRow("GB.launch.gate-permit-dup", [lix(G, t, { gate: gk(GATE_PROG, GATE_CFG), keys: (k) => { k[11] = { ...k[11], pubkey: k[10].pubkey }; } })], sg, PERR.aliasedAccounts, "permit repeats gateCfg");
    await simRow("GB.launch.gate-accounts-missing", [lix(G, t)], sg, "NotEnoughAccountKeys", "cfg pins a BetaGate but the launch has only 9 accounts"); }

  // ---------------- one real launch (cfg A) gives a record + market to clone for Distribute / UnverifyMark rows
  const real = await mkT(); // zeroed accounts already in place; LaunchMarket fills them
  await sendAndConfirmTransaction(conn, new Transaction().add(lix(A, real)), [funder, real.rec, creator], { commitment: "confirmed" });
  const [SPLIT] = deriveSplitPda(LP, real.rec.publicKey);
  const recD = Buffer.from(await acct(real.rec.publicKey)), mktD = Buffer.from(await acct(real.mkt.publicKey));
  const cloneRec = async (mkt: PublicKey, patch?: (b: Buffer) => void) => { const k = Keypair.generate().publicKey; const b = Buffer.from(recD); mkt.toBuffer().copy(b, RO.market); patch?.(b); await setRawAccount(k, LP, b); return k; };
  const cloneMkt = async (owner: PublicKey, patch?: (b: Buffer) => Buffer) => { const k = Keypair.generate().publicKey; await setRawAccount(k, owner, patch ? patch(Buffer.from(mktD)) : Buffer.from(mktD)); return k; };

  // ---------------- checkCoreMarket (Distribute :2100): owner, size, magic of the market
  { const dist = async (id: string, mkt: PublicKey, want: number | string, why: string) => {
      const rec = await cloneRec(mkt);
      const rk = () => Keypair.generate().publicKey;
      await simRow(id, [distribute(LP, { cfg: A.kp.publicKey, record: rec, percolator: P, dex: DEX, market: mkt, splitPda: SPLIT, mint: MINT, dexVault: rk(), protocolTok: rk(), creatorTok: rk(), tokenProgram: rk(), bufTok: rk(), lpPortfolio: rk(), lpVault: rk() })], [], want, why); };
    await dist("GB.dist.market-ok-reaches-token-prog", await cloneMkt(P), PERR.invalidTokenProg, "control: a genuine market clone passes checkCoreMarket and reaches the token-program check (junk token program: 120)");
    await dist("GB.dist.market-wrong-owner", await cloneMkt(SystemProgram.programId), "IllegalOwner", "market (right size, magic, ids) owned by the System program, not Core");
    await dist("GB.dist.market-wrong-size", await cloneMkt(P, (b) => Buffer.concat([b, Buffer.alloc(8)])), "InvalidAccountData", "market owned by Core, 8 bytes longer than MktOff.size");
    await dist("GB.dist.market-wrong-magic", await cloneMkt(P, (b) => { b.writeUInt32LE(0, 0); return b; }), PERR.invalidMagic, "market owned by Core, right size, magic zero"); }
    // checkRec at Distribute (r1 finding 3 call site): a record bound to another cfg (D0) passed with cfg A is refused 904
    await (async () => { const mkt = await cloneMkt(P); const rec = await cloneRec(mkt, (b) => { D0.kp.publicKey.toBuffer().copy(b, RO.cfg); }); const rk = () => Keypair.generate().publicKey;
      await simRow("GB.dist.record-of-other-cfg", [distribute(LP, { cfg: A.kp.publicKey, record: rec, percolator: P, dex: DEX, market: mkt, splitPda: SPLIT, mint: MINT, dexVault: rk(), protocolTok: rk(), creatorTok: rk(), tokenProgram: rk(), bufTok: rk(), lpPortfolio: rk(), lpVault: rk() })], [],
        LERR.cfgMismatch, "record whose cfg field is D0, distributed under cfg A: refused (904)"); })();
    // checkCfg at Distribute (r1 finding 3 call site): a cfg left by an earlier Launcher version (same size and magic, version byte one lower) with its record is refused 1092
    { const oc = Keypair.generate().publicKey; const cb = Buffer.from(await acct(A.kp.publicKey)); cb[4] = cb[4] - 1; await setRawAccount(oc, LP, cb);
      const mkt = await cloneMkt(P); const rec = await cloneRec(mkt, (b) => { oc.toBuffer().copy(b, RO.cfg); }); const rk = () => Keypair.generate().publicKey;
      await simRow("GB.dist.cfg-old-version", [distribute(LP, { cfg: oc, record: rec, percolator: P, dex: DEX, market: mkt, splitPda: SPLIT, mint: MINT, dexVault: rk(), protocolTok: rk(), creatorTok: rk(), tokenProgram: rk(), bufTok: rk(), lpPortfolio: rk(), lpVault: rk() })], [],
        LERR.badVersion, `cfg clone with version ${cb[4]} (launcher-owned, same size and magic) and a record bound to it: refused (1092), not distributed`); }

  // ---------------- pda3Eq (UnverifyMark, 3-account form: marketBound false strips `verified`; true on a live mark refuses 1097)
  { const [, ob] = deriveOracleAuth(OA, real.adp); const cur = BigInt(await conn.getSlot("confirmed"));
    const um = async (id: string, oracleAuth: PublicKey | null, want: number | null, why: string) => {
      const mkt = await cloneMkt(P, (b) => { if (oracleAuth) oracleAuth.toBuffer().copy(b, MK.oracleAuth); b.writeBigUInt64LE(cur, MK.lastOracleSlot); return b; });
      const rec = await cloneRec(mkt, (b) => { b[RO.rec] = 1; b[RO.oracleBump] = ob; });
      await simRow(id, [unverifyMark(LP, { cfg: A.kp.publicKey, record: rec, market: mkt })], [], want, why); };
    await um("GB.unverifymark.oracle-auth-bound-live", null, LERR.stillValid, "market whose oracleAuth is the OA PDA of the record's adapter cfg, live mark: not strippable (1097)");
    await um("GB.unverifymark.oracle-auth-unbound-strips", Keypair.generate().publicKey, null, "same live market with a foreign oracleAuth: identity broken, `verified` is stripped (accepted)");
    // checkRec at UnverifyMark (r1 finding 3 call site): a record of cfg A passed with another cfg (D0) is refused, even when it would be strippable
    { const mkt = await cloneMkt(P, (b) => { Keypair.generate().publicKey.toBuffer().copy(b, MK.oracleAuth); b.writeBigUInt64LE(cur, MK.lastOracleSlot); return b; });
      const rec = await cloneRec(mkt, (b) => { b[RO.rec] = 1; b[RO.oracleBump] = ob; });
      await simRow("GB.unverifymark.foreign-cfg", [unverifyMark(LP, { cfg: D0.kp.publicKey, record: rec, market: mkt })], [], LERR.cfgMismatch, "strippable record of cfg A passed with cfg D0: refused (904), not stripped"); }
    // checkCfg at UnverifyMark / Activate and checkRec at BindVault (r1 finding 3 call sites): an earlier-version cfg (version byte one lower) with its record is refused 1092;
    // a record of cfg D0 passed with cfg A to BindVault is refused 904
    { const oc = Keypair.generate().publicKey; const cb = Buffer.from(await acct(A.kp.publicKey)); cb[4] = cb[4] - 1; await setRawAccount(oc, LP, cb); const rk = () => Keypair.generate().publicKey;
      const mkt = await cloneMkt(P, (b) => { Keypair.generate().publicKey.toBuffer().copy(b, MK.oracleAuth); b.writeBigUInt64LE(cur, MK.lastOracleSlot); return b; });
      const rec = await cloneRec(mkt, (b) => { b[RO.rec] = 1; b[RO.oracleBump] = ob; oc.toBuffer().copy(b, RO.cfg); });
      await simRow("GB.unverifymark.cfg-old-version", [unverifyMark(LP, { cfg: oc, record: rec, market: mkt })], [], LERR.badVersion, `strippable record bound to a version-${cb[4]} cfg: refused (1092), not stripped`);
      await simRow("GB.activate.cfg-old-version", [activate(LP, { cfg: oc, record: rec, market: mkt, adapterCfg: rk(), bufPool: rk(), registry: rk(), legs: [{ feed: rk(), idx: 0 }] })], [], LERR.badVersion, `Activate with a version-${cb[4]} cfg and its record: refused (1092)`);
      const recD0 = await cloneRec(mkt, (b) => { D0.kp.publicKey.toBuffer().copy(b, RO.cfg); });
      await simRow("GB.bindvault.record-of-other-cfg", [bindVault(LP, { cfg: A.kp.publicKey, record: recD0, market: mkt, vault: rk(), vaultPortfolio: rk(), protocolOwner: protocolOwner.publicKey, seedReceipt: rk() })], [],
        LERR.cfgMismatch, "record bound to cfg D0 passed with cfg A: refused (904)");
      // checkCfg at BindVault (council r2 finding A): an earlier-version cfg with a record bound to it, signed by the protocol owner, is refused 1092
      const recOv = await cloneRec(mkt, (b) => { oc.toBuffer().copy(b, RO.cfg); });
      await simRow("GB.bindvault.cfg-old-version", [bindVault(LP, { cfg: oc, record: recOv, market: mkt, vault: rk(), vaultPortfolio: rk(), protocolOwner: protocolOwner.publicKey, seedReceipt: rk() })], [protocolOwner],
        LERR.badVersion, `BindVault with a version-${cb[4]} cfg and a record bound to it, signed by the protocol owner: refused (1092)`);
      // checkRec / checkRegistry at Activate and checkCfg / checkRegistry at Unverify (r1 finding 3 call sites)
      const recA0 = await cloneRec(mkt, (b) => { D0.kp.publicKey.toBuffer().copy(b, RO.cfg); b[RO.rec] = 0; });
      await simRow("GB.activate.record-of-other-cfg", [activate(LP, { cfg: A.kp.publicKey, record: recA0, market: mkt, adapterCfg: real.adp, bufPool: rk(), registry: rk(), legs: [{ feed: rk(), idx: 0 }] })], [],
        LERR.cfgMismatch, "Activate under cfg A with a record bound to cfg D0: refused (904)");
      const mktOk = await cloneMkt(P); const recOk = await cloneRec(mktOk);
      await simRow("GB.activate.registry-not-cfgs", [activate(LP, { cfg: A.kp.publicKey, record: recOk, market: mktOk, adapterCfg: real.adp, bufPool: rk(), registry: D0.reg.publicKey, legs: [{ feed: rk(), idx: 0 }] })], [],
        LERR.badRegistry, "Activate under cfg A (record, market and adapter consistent) with cfg D0's registry: refused (1096)");
      await simRow("GB.unverify.cfg-old-version", [unverify(LP, { cfg: oc, record: rec, oracleCfg: real.adp, registry: A.reg.publicKey, legs: [{ feed: rk(), idx: 0 }] })], [],
        LERR.badVersion, `Unverify with a version-${cb[4]} cfg and its verified record: refused (1092)`);
      const recV = await cloneRec(mktOk, (b) => { b[RO.rec] = 1; });
      await simRow("GB.unverify.registry-not-cfgs", [unverify(LP, { cfg: A.kp.publicKey, record: recV, oracleCfg: real.adp, registry: D0.reg.publicKey, legs: [{ feed: rk(), idx: 0 }] })], [],
        LERR.badRegistry, "Unverify under cfg A of a verified record with cfg D0's registry: refused (1096)"); } }

  // ---------------- allowEntry (RegisterFeed :2171): a zero allowlist entry must not match a zero (System-owned) feed owner
  await simRow("GB.register.zero-entry-not-allowed", [registerFeed(LP, { cfg: D0.kp.publicKey, registry: D0.reg.publicKey, protocolOwner: protocolOwner.publicKey, feed: funder.publicKey, feedType: 1, shard: 0, bump: 0 })], [protocolOwner],
    LERR.feedNotAllowed, "cfg allows one feed owner (entries 1 and 2 zero); the feed account is owned by the System program (zero key)");

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(rows, null, 1));
  console.log(`\nLAUNCHER GUARDS GB E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e); console.log(`\nLAUNCHER GUARDS GB E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
