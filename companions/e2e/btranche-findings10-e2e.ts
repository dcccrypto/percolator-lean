/**
 * BufferTranche FINDINGS-10 e2e (add-on checklist item 4, lane addon-mutants): fast NEGATIVE identity rows that kill the account-identity /
 * plumbing mutants of ci/btranche-mutants.tsv (owner, data length, magic, key pins, isSigner / isWritable, account count / ix length,
 * requireNonDup aliasing). ONE simnet session: pins, one launched market, one tranche, a few stakers; then every row SIMULATES one
 * instruction (no state change) with one account forged (surfnet_setAccount: a copy of the real bytes at a new address with another owner /
 * length / magic / field) or one flag / key / length changed, and asserts the EXACT refusal the head ELF returns. A mutant that drops the
 * guard returns a different refusal or lands, so the row fails on it. Each family starts with a baseline row (the unforged instruction lands,
 * or is refused with the expected later code), so a negative row differs from a landing instruction by the forged element only.
 *   X0  InitPins (before the pins exist)       X1  InitTranche (fresh cfg / IM receipt / staging per row)   X2 Sync   X3 RequestExit
 *   X4  CancelExit   X5 DepositJunior   X6 DepositSenior   X7 CompleteExit (ticket not matured)   X8 JuniorWithdraw (notice not usable)
 *   X9  JuniorNotice   X10 CloseReceipt   X12 CompleteExit at the matured ticket (time travel)   X13 JuniorWithdraw at the usable notice
 *   X14 InitPins after the program is made immutable (last row: it changes the program)
 * Rows marked [sig-off] simulate with sigVerify false so a PDA can carry the signer flag (no top-level transaction can produce that input on a
 * real cluster); they are kept separate in the kill table.
 * Env: as btranche-findings9-e2e.ts (BT_ABI=7, run by e2e-btranche.sh); F10_ONLY (comma list of families, e.g. X5,X9: debugging only).
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, VersionedTransaction, sendAndConfirmTransaction } from "@solana/web3.js";
import { createAccount as createTokAccount, mintTo } from "@solana/spl-token";
import { deriveDexVault, deriveOracleAuth, adapterInit } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { deriveInsPool, insInitPool, MODULE_INS_RECEIPT_SIZE, InsPoolOff, BUF_POOL_SEED } from "../../work/percolator-cli-local/src/lean/insurance-module.js";
import { MARKET_SIZE, ADAPTER_CFG_SIZE, MktOff } from "../../work/percolator-cli-local/src/lean/constants.js";
import { PYTH_FEED_IDS } from "../../work/percolator-cli-local/src/lean/pyth.js";
import { MOCK_PYTH, mockPythBytes, localSetFeed, clusterClock } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import { MARKET_RECORD_SIZE, deriveSplitPda, launchMarket, LaunchParams } from "../client/launcher.js";
import { pushFeedOf, initLauncherV7, activateV7, V7_MAX_STALENESS, V7_MAX_FEED_AGE, V7_MAX_CONF_BPS } from "./btranche-world.js";
import {
  BERR, BT_PINS_TAG, deriveTranchePda, derivePinsPda, programDataOf, initTranche, trancheVerifyAccounts, depositSenior, depositJunior, sync,
  requestExit, cancelExit, completeExit, juniorWithdraw, juniorNotice, closeReceipt, initPins, type TrEnv,
} from "../client/btranche.js";

const ABI = Number(process.env.BT_ABI ?? "7");
const RPC = process.env.SOLANA_RPC_URL!; const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const LP = new PublicKey(process.env.LAUNCHER_ID!), BT = new PublicKey(process.env.BTRANCHE_ID!);
const IM = new PublicKey(mani.insuranceModule), OA = new PublicKey(mani.oracleAdapter), PVP = new PublicKey(mani.percolatorVault);
const FAKE_IM = new PublicKey(process.env.FAKEIM_ID ?? mani.oracleAdapter);
/** an upgradeable program deployed by the same key as this program (the e2e deploys every extra program with ~/.config/solana/id.json) */
const OTHER_PROG = new PublicKey(process.env.FAKELAUNCHER_ID ?? process.env.FEED_RELAY_ID!);
const TOLY_BTC_ADP = new PublicKey(mani.markets.BTC.adapterCfg);
const TOKEN_PROGRAM = new PublicKey("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"), SYSTEM = SystemProgram.programId;
const [VAULT] = deriveDexVault(P, DEX);
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const FEED_ID = Buffer.from(PYTH_FEED_IDS.BTC, "hex");
/** Core / lean-svm codes the rows expect besides BERR (Percolator/Layout.lean PErr) */
const PERR = { invalidMagic: 100, aliasedAccounts: 109, dexMismatch: 127 } as const;
const C = (n: number) => `Custom:${n}`;
/** builtin refusals as the RPC names them (lean-svm Err.* = ProgramError builtins) */
const E = { owner: "IllegalOwner", data: "InvalidAccountData", sig: "MissingRequiredSignature", keys: "NotEnoughAccountKeys", ixData: "InvalidInstructionData",
  inited: "AccountAlreadyInitialized", progId: "IncorrectProgramId" } as const;
/** an owner with no program behind it (forged accounts "owned by another program") */
const NOWHERE = Keypair.generate().publicKey;

type Row = { id: string; ok: boolean; detail: string }; const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const acct = async (k: PublicKey) => Buffer.from((await conn.getAccountInfo(k, "confirmed"))!.data);
const sendRaw = (ixs: TransactionInstruction[], s: Keypair[]) => sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...s.filter((k) => !k.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
const rentFor = (n: number) => conn.getMinimumBalanceForRentExemption(n);
async function newProgAcct(owner: PublicKey, size: number) {
  const kp = Keypair.generate();
  return { kp, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await rentFor(size), space: size, programId: owner }) };
}
const tokFor = (owner: PublicKey) => createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" });
async function rpc(method: string, params: any[]) {
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) });
  const j: any = await r.json(); if (j.error) throw new Error(`${method}: ${JSON.stringify(j.error)}`); return j.result;
}
/** surfnet cheatcode: write an account (owner, data, lamports) */
const setAcct = (key: PublicKey, owner: PublicKey, data: Buffer, lamports = 50_000_000) =>
  rpc("surfnet_setAccount", [key.toBase58(), { lamports, data: data.toString("hex"), owner: owner.toBase58(), executable: false }]);
/** a new account at a fresh address with `owner` and `data`; returns its key */
async function forge(owner: PublicKey, data: Buffer, kp?: Keypair) { const k = kp ?? Keypair.generate(); await setAcct(k.publicKey, owner, data); return k.publicKey; }
const flip0 = (b: Buffer) => { const c = Buffer.from(b); c[0] ^= 1; return c; };
const ext = (b: Buffer, n = 8) => Buffer.concat([b, Buffer.alloc(n)]);
const withKey = (b: Buffer, off: number, k: PublicKey) => { const c = Buffer.from(b); k.toBuffer().copy(c, off); return c; };
const withU64 = (b: Buffer, off: number, v: bigint) => { const c = Buffer.from(b); c.writeBigUInt64LE(v, off); return c; };
const withU8 = (b: Buffer, off: number, v: number) => { const c = Buffer.from(b); c[off] = v; return c; };
const rnd = () => Keypair.generate().publicKey;
/** SPL token account bytes (165): mint, owner, amount, no delegate, initialized, no close authority */
const tokBytes = (mint: PublicKey, owner: PublicKey, amount = 0n) => { const b = Buffer.alloc(165); mint.toBuffer().copy(b, 0); owner.toBuffer().copy(b, 32); b.writeBigUInt64LE(amount, 64); b[108] = 1; return b; };

// ------------------------------------------------------------------ instruction edits (one change per row)
const cloneIx = (ix: TransactionInstruction) => new TransactionInstruction({ programId: ix.programId, data: Buffer.from(ix.data), keys: ix.keys.map((k) => ({ ...k })) });
const setKey = (ix: TransactionInstruction, i: number, pubkey: PublicKey) => { const c = cloneIx(ix); c.keys[i] = { ...c.keys[i], pubkey }; return c; };
const setFlags = (ix: TransactionInstruction, i: number, f: { s?: boolean; w?: boolean }) => {
  const c = cloneIx(ix); c.keys[i] = { ...c.keys[i], isSigner: f.s ?? c.keys[i].isSigner, isWritable: f.w ?? c.keys[i].isWritable }; return c; };
/** account i := account i-1 (the runtime passes slot i as a duplicate of slot i-1) */
const dupPrev = (ix: TransactionInstruction, i: number) => setKey(ix, i, ix.keys[i - 1].pubkey);
const dropLast = (ix: TransactionInstruction) => { const c = cloneIx(ix); c.keys = c.keys.slice(0, -1); return c; };
const trunc = (ix: TransactionInstruction, n: number) => { const c = cloneIx(ix); c.data = Buffer.from(ix.data.subarray(0, n)); return c; };
const withData = (ix: TransactionInstruction, f: (d: Buffer) => void) => { const c = cloneIx(ix); f(c.data); return c; };

type SimOpt = { payer?: Keypair; sigOff?: boolean };
/** simulate ONE instruction; null = it would land, else the refusal ("Custom:n" or the builtin's name) */
async function sim(ix: TransactionInstruction, signers: Keypair[], o: SimOpt = {}): Promise<string | null> {
  const payer = o.payer ?? funder;
  const tx = new Transaction().add(ix); tx.feePayer = payer.publicKey; tx.recentBlockhash = (await conn.getLatestBlockhash("confirmed")).blockhash;
  const msg = tx.compileMessage(); const need = msg.accountKeys.slice(0, msg.header.numRequiredSignatures);
  const ks = [payer, ...signers].filter((k, i, a) => need.some((n) => n.equals(k.publicKey)) && a.findIndex((x) => x.publicKey.equals(k.publicKey)) === i);
  const vtx = new VersionedTransaction(msg); vtx.sign(ks);
  const r = await conn.simulateTransaction(vtx, o.sigOff ? { sigVerify: false, replaceRecentBlockhash: true, commitment: "confirmed" } : { sigVerify: true, commitment: "confirmed" });
  const e: any = r.value.err; if (!e) return null;
  const ie = e.InstructionError; if (ie) { const x = ie[1]; return typeof x === "string" ? x : x?.Custom !== undefined ? C(x.Custom) : JSON.stringify(x); }
  return JSON.stringify(e);
}
const ONLY = (process.env.F10_ONLY ?? "").split(",").filter(Boolean);
const fam = (id: string) => id.split(".")[0];
/** a row: simulate `ix`, want exactly `want` (null = lands). `mut`: the manifest ids the row is aimed at (documentation only). */
async function row(id: string, mut: string, what: string, ix: TransactionInstruction, signers: Keypair[], want: string | null, o: SimOpt = {}) {
  if (ONLY.length && !ONLY.includes(fam(id))) return;
  let got: string | null; try { got = await sim(ix, signers, o); } catch (e: any) { got = `THROW ${`${e?.message ?? e}`.slice(0, 160)}`; }
  const show = (x: string | null) => (x === null ? "LANDS" : x);
  check(id, got === want, `${what}${o.sigOff ? " [sig-off]" : ""}${mut ? ` {${mut}}` : ""}: ${show(got)} (want ${show(want)})`);
}
async function guard(name: string, fn: () => Promise<void>) { if (ONLY.length && !ONLY.includes(name)) return; try { await fn(); } catch (e: any) { check(`${name}.fatal`, false, `${e?.message ?? e} ${(e?.logs ?? []).slice(-3).join(" | ")}`); } }

// ------------------------------------------------------------------ market builder (as findings9: launcher v7, push-oracle Pyth leg)
const [PFEED, PBUMP] = pushFeedOf(FEED_ID);
const src = { publicKey: PFEED };
async function writeFeed(priceE6: bigint) {
  const { slot, unixTs } = await clusterClock(conn);
  await localSetFeed(conn, src.publicKey, mockPythBytes({ authority: PFEED, feedId: FEED_ID.toString("hex"), priceE6, confE6: (priceE6 * 4n) / 10_000n, publishTime: unixTs, postedSlot: slot - 1n }));
}
const PRICE0 = 100_000_000n;
const LPARAMS: LaunchParams = { initPrice: PRICE0, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: V7_MAX_STALENESS, minMm: 1000n };
let FEED_TYPE = 0;
type LCfg = { cfg: PublicKey; registry: PublicKey };
async function launcherCfg(lp: PublicKey, im: PublicKey): Promise<LCfg> {
  return initLauncherV7({ send: sendRaw, newProgAcct, lp, P, DEX, IM: im, OA, PVP, funder: funder.publicKey, protocolOwner: Keypair.generate(), feedOwner: MOCK_PYTH, pfeed: PFEED, pbump: PBUMP,
    protocolBps: 2000n, bufferBps: 1200n, lpBps: 0n, minTradeFeeBps: 5n, bufCooldown: 0n, bufDelay: 0n });
}
/** `nonCanonical`: the market's bufferAuth is the buffer pool of its address at a LOWER bump (the launcher and IM InitPool take the bump from the instruction) */
async function launch(lp: PublicKey, im: PublicKey, lcfg: LCfg, creator: Keypair, nonCanonical = false) {
  await writeFeed(PRICE0);
  const rec = await newProgAcct(lp, MARKET_RECORD_SIZE), mkt = await newProgAcct(P, MARKET_SIZE), adp = Keypair.generate();
  const [split, bump] = deriveSplitPda(lp, rec.kp.publicKey);
  let [pool, bufBump] = deriveInsPool(im, mkt.kp.publicKey, 0n, 0n, 1); const canonBump = bufBump;
  if (nonCanonical) for (let b = bufBump - 1; b >= 0; b--) { try { pool = PublicKey.createProgramAddressSync([BUF_POOL_SEED, mkt.kp.publicKey.toBuffer(), Buffer.alloc(8), Buffer.from([b])], im); bufBump = b; break; } catch { /* on curve */ } }
  const ip = insInitPool(im, { payer: funder.publicKey, market: mkt.kp.publicKey, dex: DEX, quoteMint: MINT, percolatorProgram: P, cooldownSlots: 0n, withdrawDelaySlots: 0n, poolKind: 1 });
  if (nonCanonical) { ip.keys[0] = { ...ip.keys[0], pubkey: pool }; ip.data[1] = bufBump; }
  const [oracleAuth, oracleBump] = deriveOracleAuth(OA, adp.publicKey);
  await sendRaw([rec.ix, mkt.ix, launchMarket(lp, { cfg: lcfg.cfg, record: rec.kp.publicKey, creator: creator.publicKey, percolator: P, dex: DEX, market: mkt.kp.publicKey, mint: MINT,
    oracleAuth, splitPda: split, bump, bufBump, params: { ...LPARAMS, bufferAuth: pool }, oracleCfg: adp.publicKey, oracleBump, oracleClass: 0 })], [rec.kp, mkt.kp, creator]);
  await sendRaw([ip], []);
  await sendRaw([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: adp.publicKey, lamports: await rentFor(ADAPTER_CFG_SIZE), space: ADAPTER_CFG_SIZE, programId: OA }),
    adapterInit(OA, { cfg: adp.publicKey, payer: funder.publicKey, percolator: P, market: mkt.kp.publicKey, feed: src.publicKey, feedType: FEED_TYPE, maxFeedAge: V7_MAX_FEED_AGE, maxConfBps: V7_MAX_CONF_BPS, fundingBpsPerStep: 0n, feedId: FEED_ID }),
    activateV7(lp, { cfg: lcfg.cfg, registry: lcfg.registry, record: rec.kp.publicKey, market: mkt.kp.publicKey, adapterCfg: adp.publicKey, bufPool: pool, pfeed: PFEED })], [adp]);
  return { rec: rec.kp.publicKey, mkt: mkt.kp.publicKey, pool, adp: adp.publicKey, bufBump, canonBump };
}

const CFG_SIZE = 480, REC_SIZE = 104, IMREC_SIZE = MODULE_INS_RECEIPT_SIZE;
const PARAMS = { seniorGainBps: 8000n, juniorMinBps: 2000n, exitDelay: 100n, exitMode: 0n, minDeposit: 1_000_000n, exitWindow: 25n };
const recBytes = (cfg: PublicKey, owner: PublicKey, shares = 0n, pending = 0n) => {
  const b = Buffer.alloc(REC_SIZE); b.writeUInt32LE(0x52525442, 0); cfg.toBuffer().copy(b, 8); owner.toBuffer().copy(b, 40); b.writeBigUInt64LE(shares, 72); b.writeBigUInt64LE(pending, 80); return b; };

async function main() {
  console.log(`btranche FINDINGS-10 e2e (ABI ${ABI}): RPC ${RPC} tranche ${BT.toBase58()}`);
  FEED_TYPE = (await acct(TOLY_BTC_ADP))[5];
  const creator = Keypair.generate(), alice = Keypair.generate(), bob = Keypair.generate(), zed = Keypair.generate();
  await sendRaw([creator, alice, bob, zed].map((k) => SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: k.publicKey, lamports: 50_000_000 })), []);

  // ================= X0 InitPins, before the pins exist (Op 11 lines 2155-2196): every row is a valid InitPins but for one element
  const [PINS, PINS_BUMP] = derivePinsPda(BT);
  const pinsIx = initPins(BT, { authority: funder.publicKey, percProg: P, imProg: IM, launcherProg: LP });
  // keys: 0 pins(w) 1 authority(w,s) 2 selfProg 3 programData 4 percProg 5 imProg 6 launcherProg 7 sysProg
  await guard("X0", async () => {
    await row("X0.baseline", "", "the valid InitPins", pinsIx, [], null);
    await row("X0.short-data", "M417", "ix data [11] without the bump", trunc(pinsIx, 1), [], E.ixData);
    await row("X0.short-accounts", "M417", "7 accounts (no system program)", dropLast(pinsIx), [], E.ixData);
    await row("X0.dup-progdata", "M466 M418", "programData = selfProg (slot 3 duplicates slot 2)", dupPrev(pinsIx, 3), [], C(PERR.aliasedAccounts));
    await row("X0.dup-improg", "M467 M418", "imProg = percProg (slot 5 duplicates slot 4)", dupPrev(pinsIx, 5), [], C(PERR.aliasedAccounts));
    await row("X0.sysprog-token", "M419", "system program slot = the token program", setKey(pinsIx, 7, TOKEN_PROGRAM), [], E.progId);
    await row("X0.auth-nosign", "M420", "the upgrade authority does not sign (another fee payer)", setFlags(pinsIx, 1, { s: false }), [], E.sig, { payer: zed });
    await row("X0.auth-readonly", "M421", "the upgrade authority signs read-only (another fee payer)", setFlags(pinsIx, 1, { w: false }), [funder], E.data, { payer: zed });
    await row("X0.pins-readonly", "M421", "the pins account read-only", setFlags(pinsIx, 0, { w: false }), [], E.data);
    await row("X0.selfprog-other", "M423", "selfProg/programData = another deployed program's (same upgrade authority)", setKey(setKey(pinsIx, 2, OTHER_PROG), 3, programDataOf(OTHER_PROG)), [], C(BERR.notUpgradeAuth));
    await row("X0.progdata-launcher", "M429", "programData = the launcher's ProgramData (same upgrade authority)", setKey(pinsIx, 3, programDataOf(LP)), [], C(BERR.notUpgradeAuth));
    await row("X0.not-authority", "M437", "a stranger signs as authority", initPins(BT, { authority: zed.publicKey, percProg: P, imProg: IM, launcherProg: LP }), [zed], C(BERR.notUpgradeAuth));
    await row("X0.perc-not-exec", "M441", "percProg = the mint (not executable)", setKey(pinsIx, 4, MINT), [], C(BERR.progMismatch));
    await row("X0.im-not-exec", "M442", "imProg = the mint (not executable)", setKey(pinsIx, 5, MINT), [], C(BERR.progMismatch));
    await row("X0.lp-not-exec", "M443", "launcherProg = the mint (not executable)", setKey(pinsIx, 6, MINT), [], C(BERR.progMismatch));
    let nb = -1; for (let b = PINS_BUMP - 1; b >= 0 && nb < 0; b--) { try { PublicKey.createProgramAddressSync([BT_PINS_TAG, Buffer.from([b])], BT); nb = b; } catch { /* on curve */ } }
    await row("X0.bump-noncanonical", "M448", `bump ${nb} (canonical ${PINS_BUMP})`, withData(pinsIx, (d) => { d[1] = nb; }), [], C(BERR.badPins));
    await row("X0.pins-noncanonical", "M090", "pins = a fresh non-canonical address", setKey(pinsIx, 0, rnd()), [], C(BERR.badPins));
    await row("X0.pins-signer", "M422", "the pins PDA carries the signer flag", setFlags(pinsIx, 0, { s: true }), [], C(BERR.badPins), { sigOff: true });
    await setAcct(PINS, SYSTEM, Buffer.alloc(8), 1_000_000);
    await row("X0.pins-has-data", "M445", "the canonical pins address holds 8 bytes (system-owned)", pinsIx, [], E.inited);
    await setAcct(PINS, NOWHERE, Buffer.alloc(0), 1_000_000);
    await row("X0.pins-foreign", "M446", "the canonical pins address is empty but owned by another program", pinsIx, [], E.inited);
    await setAcct(PINS, SYSTEM, Buffer.alloc(0), 1_000_000);
  });
  await sendRaw([pinsIx], []);
  const pinsB = await acct(PINS);
  check("X0.pins-created", pinsB.length === 104 && pinsB.readUInt32LE(0) === 0x4e495042, `InitPins landed after the rows (pins ${pinsB.length} B)`);

  // ================= world: one launched market, one tranche (exitDelay 100, exitWindow 25), junior 40, alice 100, bob 50
  await writeFeed(PRICE0);
  const lcfg = await launcherCfg(LP, IM);
  const L = await launch(LP, IM, lcfg, creator);
  const trCfg = await newProgAcct(BT, CFG_SIZE); const [PDA] = deriveTranchePda(BT, trCfg.kp.publicKey);
  const staging = await tokFor(PDA);
  const tok: Record<string, PublicKey> = {};
  for (const [n, k] of Object.entries({ creator, alice, bob, zed })) { tok[n] = await tokFor(k.publicKey); await mintTo(conn, funder, MINT, tok[n], funder, 1_000_000_000n, [], { commitment: "confirmed" }); }
  const imRec = await newProgAcct(IM, IMREC_SIZE);
  const verify = await trancheVerifyAccounts(conn, L.rec);
  const initArgs = { prog: BT, percProg: P, imProg: IM, pool: L.pool, market: L.mkt, dex: DEX, mint: MINT, launcherProg: LP, record: L.rec, juniorOwner: creator.publicKey, tokenProgram: TOKEN_PROGRAM, params: PARAMS, verify };
  await sendRaw([trCfg.ix, imRec.ix, initTranche({ ...initArgs, cfg: trCfg.kp.publicKey, staging, imReceipt: imRec.kp.publicKey })], [trCfg.kp, imRec.kp, creator]);
  const env: TrEnv = { prog: BT, cfg: trCfg.kp.publicKey, staging, imReceipt: imRec.kp.publicKey, pool: L.pool, dex: DEX, market: L.mkt, mint: MINT, dexVault: VAULT, tokenProgram: TOKEN_PROGRAM, imProg: IM, percProg: P };
  await sendRaw([depositJunior(env, { owner: creator.publicKey, sourceToken: tok.creator, amount: 40_000_000n, imReceiptSigner: true })], [creator, imRec.kp]);
  const recA = await newProgAcct(BT, REC_SIZE), recB = await newProgAcct(BT, REC_SIZE);
  await sendRaw([recA.ix, depositSenior(env, { minShares: 0n, minJunior: 0n, receipt: recA.kp.publicKey, freshReceipt: true, owner: alice.publicKey, sourceToken: tok.alice, amount: 100_000_000n })], [recA.kp, alice]);
  await sendRaw([recB.ix, depositSenior(env, { minShares: 0n, minJunior: 0n, receipt: recB.kp.publicKey, freshReceipt: true, owner: bob.publicKey, sourceToken: tok.bob, amount: 50_000_000n })], [recB.kp, bob]);
  const RA = recA.kp.publicKey, RB = recB.kp.publicKey;
  // alice's exit ticket (matures after exitDelay: X12) and the creator's junior notice (usable after 2*delay + 2*window: X13)
  await sendRaw([requestExit(env, { receipt: RA, owner: alice.publicKey, shares: 10_000_000n })], [alice]);
  await sendRaw([juniorNotice(BT, env.cfg, { owner: creator.publicKey, amount: 1_000_000n })], [creator]);
  const unlockA = (await acct(RA)).readBigUInt64LE(88), jUnlock = (await acct(env.cfg)).readBigUInt64LE(440);
  console.log(`world: market ${L.mkt.toBase58()} tranche ${env.cfg.toBase58()} alice ticket unlock ${unlockA}, junior notice usable from ${jUnlock}`);

  // byte copies for the forgeries
  const cfgB = await acct(env.cfg), recAB = await acct(RA), recBB = await acct(RB), poolB = await acct(L.pool), mktB = await acct(L.mkt), dexB = await acct(DEX);
  const mintB = await acct(MINT), stgB = await acct(staging), imRecB = await acct(env.imReceipt), mrecB = await acct(L.rec);
  const cfgForeign = await forge(NOWHERE, cfgB), cfgLong = await forge(BT, ext(cfgB)), cfgMagic = await forge(BT, flip0(cfgB));
  const poolCopy = await forge(IM, poolB), mktCopy = await forge(P, mktB), dexCopy = await forge(P, dexB), mintCopy = await forge(TOKEN_PROGRAM, mintB);
  const stgCopy = await forge(TOKEN_PROGRAM, stgB), imRecCopy = await forge(IM, imRecB);
  const recForeign = (b: Buffer) => forge(NOWHERE, b), recLong = (b: Buffer) => forge(BT, ext(b)), recMagic = (b: Buffer) => forge(BT, flip0(b));
  const recWrongCfg = (b: Buffer) => forge(BT, withKey(b, 8, rnd()));

  // ================= X1 InitTranche (Op 0): a fresh cfg / IM receipt / staging per row (cheatcode-created, as a client's createAccount would)
  // keys: 0 cfg 1 percProg 2 imProg 3 pool 4 mkt 5 dex 6 mint 7 lProg 8 mrec 9 jOwner 10 staging 11 imRec 12 tranchePda 13 tokProg 14 pins 15 lcfg 16 oc 17 f0
  await guard("X1", async () => {
    await writeFeed(PRICE0);
    const kit = async (o: { cfgOwner?: PublicKey; cfgData?: Buffer; imOwner?: PublicKey; imData?: Buffer; stgOwner?: PublicKey; stg?: (b: Buffer) => Buffer } = {}) => {
      const cfgK = Keypair.generate(), imK = Keypair.generate(), stg = rnd(); const [pda] = deriveTranchePda(BT, cfgK.publicKey);
      await setAcct(cfgK.publicKey, o.cfgOwner ?? BT, o.cfgData ?? Buffer.alloc(CFG_SIZE));
      await setAcct(imK.publicKey, o.imOwner ?? IM, o.imData ?? Buffer.alloc(IMREC_SIZE));
      await setAcct(stg, o.stgOwner ?? TOKEN_PROGRAM, (o.stg ?? ((b) => b))(tokBytes(MINT, pda)));
      return { ix: initTranche({ ...initArgs, cfg: cfgK.publicKey, staging: stg, imReceipt: imK.publicKey }), s: [cfgK, imK, creator] };
    };
    const k0 = await kit();
    await row("X1.baseline", "", "a valid InitTranche on the launched market (second tranche)", k0.ix, k0.s, null);
    let k = await kit(); await row("X1.short-data", "M149", "55 B ix data", trunc(k.ix, 55), k.s, E.ixData);
    k = await kit(); await row("X1.exit-mode-1", "M150", "exitMode 1", withData(k.ix, (d) => d.writeBigUInt64LE(1n, 32)), k.s, C(BERR.badParams));
    k = await kit(); await row("X1.dup-mkt", "M450 M151", "mkt = pool (slot 4 duplicates slot 3)", dupPrev(k.ix, 4), k.s, C(PERR.aliasedAccounts));
    k = await kit(); await row("X1.dup-mint", "M451 M151", "mint = dex (slot 6 duplicates slot 5)", dupPrev(k.ix, 6), k.s, C(PERR.aliasedAccounts));
    k = await kit(); await row("X1.dup-pins", "M452 M151", "pins = token program (slot 14 duplicates slot 13)", dupPrev(k.ix, 14), k.s, C(PERR.aliasedAccounts));
    k = await kit(); await row("X1.dup-leg", "M453 M151", "leg 0 = oracle cfg (slot 17 duplicates slot 16)", dupPrev(k.ix, 17), k.s, C(PERR.aliasedAccounts));
    k = await kit(); await row("X1.cfg-nosign", "M152", "cfg does not sign", setFlags(k.ix, 0, { s: false }), k.s, E.sig);
    k = await kit(); await row("X1.cfg-readonly", "M153", "cfg read-only", setFlags(k.ix, 0, { w: false }), k.s, E.data);
    k = await kit(); await row("X1.imrec-readonly", "M153", "IM receipt read-only", setFlags(k.ix, 11, { w: false }), k.s, E.data);
    k = await kit({ cfgOwner: NOWHERE }); await row("X1.cfg-foreign", "M154", "cfg owned by another program", k.ix, k.s, E.owner);
    k = await kit({ cfgData: Buffer.alloc(CFG_SIZE + 8) }); await row("X1.cfg-long", "M156", "cfg 488 B", k.ix, k.s, E.data);
    k = await kit({ cfgData: withU8(Buffer.alloc(CFG_SIZE), 0, 1) }); await row("X1.cfg-initialised", "M158", "cfg first word != 0", k.ix, k.s, E.inited);
    const pinsCopy = await forge(BT, pinsB);
    k = await kit(); await row("X1.pins-copy", "M090 M159", "a program-owned copy of the pins at another address", setKey(k.ix, 14, pinsCopy), k.s, C(BERR.badPins));
    // Core dex / market / mint identity (1606-1614)
    k = await kit(); await row("X1.dex-foreign", "M161", "dex copy owned by another program", setKey(k.ix, 5, await forge(NOWHERE, dexB)), k.s, E.owner);
    k = await kit(); await row("X1.dex-long", "M163", "Core-owned dex copy +8 B", setKey(k.ix, 5, await forge(P, ext(dexB))), k.s, E.data);
    k = await kit(); await row("X1.dex-magic", "M165", "Core-owned dex copy, magic changed", setKey(k.ix, 5, await forge(P, flip0(dexB))), k.s, C(PERR.invalidMagic));
    k = await kit(); await row("X1.mkt-foreign", "M166", "market copy owned by another program", setKey(k.ix, 4, await forge(NOWHERE, mktB)), k.s, E.owner);
    k = await kit(); await row("X1.mkt-long", "M168", "Core-owned market copy +8 B", setKey(k.ix, 4, await forge(P, ext(mktB))), k.s, E.data);
    k = await kit(); await row("X1.mkt-magic", "M170", "Core-owned market copy, magic changed", setKey(k.ix, 4, await forge(P, flip0(mktB))), k.s, C(PERR.invalidMagic));
    k = await kit(); await row("X1.dex-copy", "M171", "Core-owned exact dex copy (market names the real dex)", setKey(k.ix, 5, dexCopy), k.s, C(PERR.dexMismatch));
    k = await kit(); await row("X1.mint-copy", "M172", "token-owned exact mint copy (dex names the real mint)", setKey(k.ix, 6, mintCopy), k.s, C(PERR.dexMismatch));
    // the IM pool (1616-1628): a forged market M' (bufferAuth = P') with a forged pool P' (market = M'); a mutant that skips the pool check
    // under test stops at the record-market binding (1639, 1066) instead of 1065
    const poolCase = async (id: string, mut: string, what: string, f: (p: Buffer, m: Buffer) => { p?: Buffer; m?: Buffer; owner?: PublicKey } | void, want: string) => {
      const mk = rnd(), pl = rnd(); const m0 = withKey(mktB, MktOff.bufferAuth, pl), p0 = withKey(poolB, InsPoolOff.market, mk);
      const r = f(p0, m0) || {}; await setAcct(mk, P, r.m ?? m0); await setAcct(pl, r.owner ?? IM, r.p ?? p0);
      const kk = await kit(); await row(id, mut, what, setKey(setKey(kk.ix, 3, pl), 4, mk), kk.s, want);
    };
    await poolCase("X1.pool-forged-reaches-record", "", "forged market M' + its forged pool P' (all pool checks hold)", () => {}, C(BERR.badRecord));
    await poolCase("X1.pool-foreign", "M173", "P' owned by another program", () => ({ owner: NOWHERE }), C(BERR.badPool));
    await poolCase("X1.pool-long", "M175", "P' +8 B", (p) => ({ p: ext(p) }), C(BERR.badPool));
    await poolCase("X1.pool-magic", "M177", "P' magic changed", (p) => ({ p: flip0(p) }), C(BERR.badPool));
    await poolCase("X1.pool-kind0", "M179", "P' poolKind 0", (p) => ({ p: withU8(p, InsPoolOff.poolKind, 0) }), C(BERR.badPool));
    await poolCase("X1.pool-cooldown", "M181", "P' cooldown 5", (p) => ({ p: withU64(p, InsPoolOff.cooldownSlots, 5n) }), C(BERR.badPool));
    await poolCase("X1.pool-delay", "M183", "P' withdraw delay 5", (p) => ({ p: withU64(p, InsPoolOff.withdrawDelaySlots, 5n) }), C(BERR.badPool));
    await poolCase("X1.pool-percprog", "M184", "P' percolatorProg other", (p) => ({ p: withKey(p, InsPoolOff.percolatorProg, rnd()) }), C(BERR.badPool));
    await poolCase("X1.pool-dex", "M185", "P' dex other", (p) => ({ p: withKey(p, InsPoolOff.dex, rnd()) }), C(BERR.badPool));
    await poolCase("X1.pool-market", "M186", "P' market other", (p) => ({ p: withKey(p, InsPoolOff.market, rnd()) }), C(BERR.badPool));
    await poolCase("X1.pool-mint", "M187", "P' quoteMint other", (p) => ({ p: withKey(p, InsPoolOff.quoteMint, rnd()) }), C(BERR.badPool));
    await poolCase("X1.pool-marketid", "M189", "P' marketId + 1", (p) => ({ p: withU64(p, InsPoolOff.marketId, p.readBigUInt64LE(InsPoolOff.marketId) + 1n) }), C(BERR.badPool));
    await poolCase("X1.pool-bufferauth", "M190", "M' bufferAuth other", (_p, m) => ({ m: withKey(m, MktOff.bufferAuth, rnd()) }), C(BERR.badPool));
    // creator and launcher record (1630-1644)
    k = await kit(); await row("X1.jowner-nosign", "M191", "juniorOwner does not sign", setFlags(k.ix, 9, { s: false }), k.s, E.sig);
    k = await kit(); await row("X1.mrec-foreign", "M192", "record copy owned by another program", setKey(k.ix, 8, await forge(NOWHERE, mrecB)), k.s, C(BERR.badRecord));
    k = await kit(); await row("X1.mrec-short", "M195", "launcher-owned record copy cut to 207 B", setKey(k.ix, 8, await forge(LP, mrecB.subarray(0, 207))), k.s, C(BERR.badRecord));
    k = await kit(); await row("X1.mrec-magic", "M197", "launcher-owned record copy, magic changed", setKey(k.ix, 8, await forge(LP, flip0(mrecB))), k.s, C(BERR.badRecord));
    k = await kit(); await row("X1.mrec-unverified", "M199", "launcher-owned record copy, verified 0", setKey(k.ix, 8, await forge(LP, withU8(mrecB, 5, 0))), k.s, C(BERR.badRecord));
    k = await kit(); await row("X1.mrec-market", "M200", "launcher-owned record copy naming another market", setKey(k.ix, 8, await forge(LP, withKey(mrecB, 40, rnd()))), k.s, C(BERR.badRecord));
    k = await kit(); await row("X1.creator-other", "M204", "juniorOwner = a stranger (signs)", setKey(k.ix, 9, alice.publicKey), [...k.s, alice], C(BERR.notJuniorOwner));
    k = await kit({ stgOwner: NOWHERE }); await row("X1.staging-foreign", "M206", "staging owned by another program", k.ix, k.s, C(BERR.badStaging));
    k = await kit({ stg: (b) => b.subarray(0, 164) }); await row("X1.staging-short", "M208", "staging 164 B", k.ix, k.s, C(BERR.badStaging));
    k = await kit({ stg: (b) => withKey(b, 0, rnd()) }); await row("X1.staging-mint", "M209", "staging of another mint", k.ix, k.s, C(BERR.badStaging));
    k = await kit({ stg: (b) => withKey(b, 32, rnd()) }); await row("X1.staging-owner", "M210", "staging owned (token owner) by someone else", k.ix, k.s, C(BERR.badStaging));
    k = await kit({ stg: (b) => withU64(b, 64, 5n) }); await row("X1.staging-amount", "M214", "staging holds 5 atoms", k.ix, k.s, C(BERR.badStaging));
    k = await kit({ stg: (b) => withU8(b, 72, 1) }); await row("X1.staging-delegate", "M218", "staging with a delegate", k.ix, k.s, C(BERR.badStaging));
    k = await kit(); await row("X1.imrec-nosign", "M219", "IM receipt does not sign", setFlags(k.ix, 11, { s: false }), k.s, E.sig);
    k = await kit({ imOwner: NOWHERE }); await row("X1.imrec-foreign", "M220", "IM receipt owned by another program", k.ix, k.s, C(BERR.badImReceipt));
    k = await kit({ imData: Buffer.alloc(IMREC_SIZE + 8) }); await row("X1.imrec-long", "M222", "IM receipt 144 B", k.ix, k.s, C(BERR.badImReceipt));
    k = await kit({ imData: withU8(Buffer.alloc(IMREC_SIZE), 0, 1) }); await row("X1.imrec-used", "M224", "IM receipt first word != 0", k.ix, k.s, C(BERR.badImReceipt));
    k = await kit(); await row("X1.pda-signer", "M205", "tranchePda carries the signer flag", setFlags(k.ix, 12, { s: true }), k.s, C(BERR.badPda), { sigOff: true });
    // checkPins key pins (1283-1285): another executable program in the slot; a mutant without the pin stops at a later identity check
    k = await kit(); await row("X1.percprog-other", "M099", "percProg = the oracle adapter program", setKey(k.ix, 1, OA), k.s, C(BERR.progMismatch));
    k = await kit(); await row("X1.improg-other", "M100", "imProg = another deployed program", setKey(k.ix, 2, FAKE_IM.equals(IM) ? OA : FAKE_IM), k.s, C(BERR.progMismatch));
    k = await kit(); await row("X1.lprog-other", "M101", "launcherProg = another deployed program", setKey(k.ix, 7, OTHER_PROG), k.s, C(BERR.progMismatch));
    // 1643 requireCanonicalBufPool: a second market whose bufferAuth is a non-canonical buffer pool of its address (all earlier checks hold)
    const L2 = await launch(LP, IM, lcfg, creator, true);
    { const cfgK = Keypair.generate(), imK = Keypair.generate(), stg = rnd(); const [pda] = deriveTranchePda(BT, cfgK.publicKey);
      await setAcct(cfgK.publicKey, BT, Buffer.alloc(CFG_SIZE)); await setAcct(imK.publicKey, IM, Buffer.alloc(IMREC_SIZE)); await setAcct(stg, TOKEN_PROGRAM, tokBytes(MINT, pda));
      const ix = initTranche({ ...initArgs, pool: L2.pool, market: L2.mkt, record: L2.rec, verify: await trancheVerifyAccounts(conn, L2.rec), cfg: cfgK.publicKey, staging: stg, imReceipt: imK.publicKey });
      await row("X1.pool-noncanonical", "M093 M203", `a launched market whose buffer pool is at bump ${L2.bufBump} (canonical ${L2.canonBump})`, ix, [cfgK, imK, creator], C(BERR.badPool)); }
    // last: the oracle reads 5% above the mark, so the launcher's verifiedNow is false (1640)
    await writeFeed((PRICE0 * 105n) / 100n);
    k = await kit(); await row("X1.not-verified-now", "M202", "oracle 5% off the mark", k.ix, k.s, C(BERR.badRecord));
    await writeFeed(PRICE0);
  });

  // ================= X9 JuniorNotice (Op 8) + the shared checkCfg guards. keys: 0 cfg(w) 1 owner(s)
  const notIx = juniorNotice(BT, env.cfg, { owner: creator.publicKey, amount: 1_000_000n });
  await guard("X9", async () => {
    await row("X9.baseline", "", "the creator's notice", notIx, [creator], null);
    await row("X9.cfg-foreign", "M007 M394", "cfg copy owned by another program", setKey(notIx, 0, cfgForeign), [creator], E.owner);
    await row("X9.cfg-long", "M009", "program-owned cfg copy +8 B", setKey(notIx, 0, cfgLong), [creator], E.data);
    await row("X9.cfg-magic", "M011", "program-owned cfg copy, magic changed", setKey(notIx, 0, cfgMagic), [creator], C(PERR.invalidMagic));
    await row("X9.short-data", "M392", "8 B ix data", trunc(notIx, 8), [creator], E.ixData);
    await row("X9.dup", "M393", "owner = cfg (slot 1 duplicates slot 0, no signer flag)", setFlags(dupPrev(notIx, 1), 1, { s: false }), [creator], C(PERR.aliasedAccounts));
    await row("X9.cfg-readonly", "M395", "cfg read-only", setFlags(notIx, 0, { w: false }), [creator], E.data);
    await row("X9.owner-nosign", "M396", "the creator does not sign", setFlags(notIx, 1, { s: false }), [], E.sig);
    await row("X9.owner-other", "M397", "a staker signs as owner", setKey(notIx, 1, alice.publicKey), [alice], C(BERR.notJuniorOwner));
  });

  // ================= X3 RequestExit (Op 4), bob (no ticket) + the shared checkRecv guards. keys: 0 cfg(w) 1 rec(w) 2 owner(s) 3 imRec 4 pool 5 mkt
  const reqIx = requestExit(env, { receipt: RB, owner: bob.publicKey, shares: 1_000_000n });
  await guard("X3", async () => {
    await row("X3.baseline", "", "bob's exit request", reqIx, [bob], null);
    await row("X3.rec-foreign", "M013", "bob's receipt copy owned by another program", setKey(reqIx, 1, await recForeign(recBB)), [bob], E.owner);
    await row("X3.rec-long", "M015", "program-owned receipt copy +8 B", setKey(reqIx, 1, await recLong(recBB)), [bob], E.data);
    await row("X3.rec-magic", "M017", "program-owned receipt copy, magic changed", setKey(reqIx, 1, await recMagic(recBB)), [bob], C(PERR.invalidMagic));
    await row("X3.rec-wrong-cfg", "M018 M310", "program-owned receipt copy of another cfg", setKey(reqIx, 1, await recWrongCfg(recBB)), [bob], C(BERR.pinMismatch));
    await row("X3.short-data", "M303", "8 B ix data", trunc(reqIx, 8), [bob], E.ixData);
    await row("X3.dup", "M304", "mkt = pool (slot 5 duplicates slot 4)", dupPrev(reqIx, 5), [bob], C(PERR.aliasedAccounts));
    await row("X3.cfg-foreign", "M305", "cfg copy owned by another program", setKey(reqIx, 0, cfgForeign), [bob], E.owner);
    await row("X3.cfg-readonly", "M306", "cfg read-only", setFlags(reqIx, 0, { w: false }), [bob], E.data);
    await row("X3.rec-readonly", "M306", "receipt read-only", setFlags(reqIx, 1, { w: false }), [bob], E.data);
    await row("X3.imrec-copy", "M307", "IM receipt copy", setKey(reqIx, 3, imRecCopy), [bob], C(BERR.pinMismatch));
    await row("X3.pool-copy", "M308", "pool copy", setKey(reqIx, 4, poolCopy), [bob], C(BERR.pinMismatch));
    await row("X3.mkt-copy", "M309", "market copy", setKey(reqIx, 5, mktCopy), [bob], C(BERR.pinMismatch));
    await row("X3.owner-nosign", "M311", "bob does not sign", setFlags(reqIx, 2, { s: false }), [], E.sig);
    await row("X3.not-owner", "M312", "alice signs for bob's receipt", setKey(reqIx, 2, alice.publicKey), [alice], C(BERR.notOwner));
  });

  // ================= X2 Sync (Op 3). keys: 0 cfg(w) 1 imRec 2 pool 3 mkt
  const syncIx = sync(env);
  await guard("X2", async () => {
    await row("X2.baseline", "", "a sync", syncIx, [], null);
    await row("X2.short-accounts", "M236", "3 accounts", dropLast(syncIx), [], E.keys);
    await row("X2.dup", "M237", "mkt = pool (slot 3 duplicates slot 2)", dupPrev(syncIx, 3), [], C(PERR.aliasedAccounts));
    await row("X2.cfg-readonly", "M238", "cfg read-only", setFlags(syncIx, 0, { w: false }), [], E.data);
    await row("X2.cfg-foreign", "M239", "cfg copy owned by another program", setKey(syncIx, 0, cfgForeign), [], E.owner);
    await row("X2.imrec-copy", "M240", "IM receipt copy", setKey(syncIx, 1, imRecCopy), [], C(BERR.pinMismatch));
    await row("X2.pool-copy", "M241", "pool copy", setKey(syncIx, 2, poolCopy), [], C(BERR.pinMismatch));
    await row("X2.mkt-copy", "M242", "market copy", setKey(syncIx, 3, mktCopy), [], C(BERR.pinMismatch));
  });

  // ================= X4 CancelExit (Op 6), alice (ticket pending). keys: 0 cfg 1 rec(w) 2 owner(s)
  const canIx = cancelExit(BT, env.cfg, { receipt: RA, owner: alice.publicKey });
  await guard("X4", async () => {
    await row("X4.baseline", "", "alice cancels her ticket", canIx, [alice], null);
    await row("X4.short-accounts", "M324", "2 accounts", dropLast(canIx), [alice], E.keys);
    await row("X4.dup", "M325", "owner = receipt (slot 2 duplicates slot 1, no signer flag)", setFlags(dupPrev(canIx, 2), 2, { s: false }), [alice], C(PERR.aliasedAccounts));
    await row("X4.cfg-foreign", "M326", "cfg copy owned by another program", setKey(canIx, 0, cfgForeign), [alice], E.owner);
    await row("X4.rec-wrong-cfg", "M327", "program-owned copy of alice's receipt naming another cfg", setKey(canIx, 1, await recWrongCfg(recAB)), [alice], C(BERR.pinMismatch));
    await row("X4.owner-nosign", "M328", "alice does not sign", setFlags(canIx, 2, { s: false }), [], E.sig);
    await row("X4.rec-readonly", "M329", "receipt read-only", setFlags(canIx, 1, { w: false }), [alice], E.data);
    await row("X4.not-owner", "M330", "bob signs for alice's receipt", setKey(canIx, 2, bob.publicKey), [bob], C(BERR.notOwner));
  });

  // ================= X5 DepositJunior (Op 2) + checkIm. keys: 0 cfg(w) 1 owner(s) 2 srcTok(w) 3 staging(w) 4 pda 5 imRec(w) 6 pool(w) 7 dex(w) 8 mkt(w) 9 mint 10 dexVault(w) 11 tokProg 12 imProg 13 percProg
  const djIx = depositJunior(env, { owner: creator.publicKey, sourceToken: tok.creator, amount: 1_000_000n });
  await guard("X5", async () => {
    await row("X5.baseline", "", "the creator deposits 1 USDC junior", djIx, [creator], null);
    await row("X5.pda-other", "M120", "tranchePda of another cfg", setKey(djIx, 4, deriveTranchePda(BT, cfgForeign)[0]), [creator], C(BERR.badPda));
    await row("X5.short-data", "M295", "8 B ix data", trunc(djIx, 8), [creator], E.ixData);
    await row("X5.dup-src", "M457 M296", "srcTok = owner (slot 2 duplicates slot 1)", dupPrev(djIx, 2), [creator], C(PERR.aliasedAccounts));
    await row("X5.dup-mint", "M458 M296", "mint = mkt (slot 9 duplicates slot 8)", dupPrev(djIx, 9), [creator], C(PERR.aliasedAccounts));
    await row("X5.dup-perc", "M459 M296", "percProg = imProg (slot 13 duplicates slot 12)", dupPrev(djIx, 13), [creator], C(PERR.aliasedAccounts));
    await row("X5.cfg-foreign", "M110 M297", "cfg copy owned by another program", setKey(djIx, 0, cfgForeign), [creator], E.owner);
    await row("X5.cfg-readonly", "M111", "cfg read-only", setFlags(djIx, 0, { w: false }), [creator], E.data);
    await row("X5.percprog-other", "M112", "percProg = the oracle adapter program", setKey(djIx, 13, OA), [creator], C(BERR.progMismatch));
    await row("X5.improg-other", "M113", "imProg = another deployed program", setKey(djIx, 12, FAKE_IM.equals(IM) ? OA : FAKE_IM), [creator], C(BERR.progMismatch));
    await row("X5.pool-copy", "M114", "pool copy", setKey(djIx, 6, poolCopy), [creator], C(BERR.pinMismatch));
    await row("X5.mkt-copy", "M115", "market copy", setKey(djIx, 8, mktCopy), [creator], C(BERR.pinMismatch));
    await row("X5.dex-copy", "M116", "dex copy", setKey(djIx, 7, dexCopy), [creator], C(BERR.pinMismatch));
    await row("X5.mint-copy", "M117", "mint copy", setKey(djIx, 9, mintCopy), [creator], C(BERR.pinMismatch));
    await row("X5.staging-copy", "M118", "staging copy", setKey(djIx, 3, stgCopy), [creator], C(BERR.pinMismatch));
    await row("X5.imrec-copy", "M119", "IM receipt copy", setKey(djIx, 5, imRecCopy), [creator], C(BERR.pinMismatch));
    await row("X5.pool-readonly", "M111", "pool read-only", setFlags(djIx, 6, { w: false }), [creator], E.data);
    await row("X5.src-readonly", "M123", "source token account read-only", setFlags(djIx, 2, { w: false }), [creator], E.data);
    await row("X5.vault-readonly", "M123", "dex vault read-only", setFlags(djIx, 10, { w: false }), [creator], E.data);
    await row("X5.owner-nosign", "M298", "the creator does not sign", setFlags(djIx, 1, { s: false }), [], E.sig);
    await row("X5.owner-other", "M299", "a staker deposits junior (signs, own tokens)", setKey(setKey(djIx, 1, alice.publicKey), 2, tok.alice), [alice], C(BERR.notJuniorOwner));
    await row("X5.pda-signer", "M012", "tranchePda carries the signer flag", setFlags(djIx, 4, { s: true }), [creator], C(BERR.badPda), { sigOff: true });
  });

  // ================= X6 DepositSenior (Op 1), bob's receipt / fresh receipts. keys: 0 cfg 1 rec 2 owner(s) 3 srcTok 4 staging 5 pda 6 imRec 7 pool 8 dex 9 mkt 10 mint 11 dexVault 12 tokProg 13 imProg 14 percProg
  const dsIx = depositSenior(env, { receipt: RB, freshReceipt: false, owner: bob.publicKey, sourceToken: tok.bob, amount: 1_000_000n, minShares: 0n, minJunior: 0n });
  await guard("X6", async () => {
    const fresh = async (owner: PublicKey, data: Buffer) => { const kp = Keypair.generate(); await forge(owner, data, kp); return kp; };
    const zedIx = (rec: PublicKey, signs: boolean) => depositSenior(env, { receipt: rec, freshReceipt: signs, owner: zed.publicKey, sourceToken: tok.zed, amount: 1_000_000n, minShares: 0n, minJunior: 0n });
    await row("X6.baseline", "", "bob adds 1 USDC to his receipt", dsIx, [bob], null);
    let f = await fresh(BT, Buffer.alloc(REC_SIZE)); await row("X6.fresh-baseline", "", "zed deposits 1 USDC into a fresh receipt", zedIx(f.publicKey, true), [zed, f], null);
    await row("X6.rec-wrong-cfg", "M260 M018", "program-owned copy of bob's receipt naming another cfg", setKey(dsIx, 1, await recWrongCfg(recBB)), [bob], C(BERR.pinMismatch));
    await row("X6.rec-magic", "M260 M017", "program-owned copy of bob's receipt, magic changed", setKey(dsIx, 1, await recMagic(recBB)), [bob], C(PERR.invalidMagic));
    await row("X6.short-data", "M250", "24 B ix data (no minJunior)", trunc(dsIx, 24), [bob], E.ixData);
    await row("X6.dup-src", "M454 M251", "srcTok = owner (slot 3 duplicates slot 2)", dupPrev(dsIx, 3), [bob], C(PERR.aliasedAccounts));
    await row("X6.dup-mkt", "M455 M251", "mkt = dex (slot 9 duplicates slot 8)", dupPrev(dsIx, 9), [bob], C(PERR.aliasedAccounts));
    await row("X6.dup-perc", "M456 M251", "percProg = imProg (slot 14 duplicates slot 13)", dupPrev(dsIx, 14), [bob], C(PERR.aliasedAccounts));
    await row("X6.cfg-foreign", "M252", "cfg copy owned by another program", setKey(dsIx, 0, cfgForeign), [bob], E.owner);
    await row("X6.pool-copy", "M252", "pool copy", setKey(dsIx, 7, poolCopy), [bob], C(BERR.pinMismatch));
    await row("X6.owner-nosign", "M253", "bob does not sign", setFlags(dsIx, 2, { s: false }), [], E.sig);
    await row("X6.rec-readonly", "M254", "receipt read-only", setFlags(dsIx, 1, { w: false }), [bob], E.data);
    f = await fresh(NOWHERE, Buffer.alloc(REC_SIZE)); await row("X6.fresh-foreign", "M255", "fresh receipt owned by another program (signs)", zedIx(f.publicKey, true), [zed, f], E.owner);
    f = await fresh(BT, Buffer.alloc(REC_SIZE + 8)); await row("X6.fresh-long", "M257", "fresh program-owned receipt 112 B (signs)", zedIx(f.publicKey, true), [zed, f], E.data);
    f = await fresh(BT, Buffer.alloc(REC_SIZE)); await row("X6.fresh-nosign", "M259", "fresh program-owned receipt that does not sign", zedIx(f.publicKey, false), [zed], E.sig);
    await row("X6.not-owner", "M261", "alice deposits into bob's receipt", setKey(setKey(dsIx, 2, alice.publicKey), 3, tok.alice), [alice], C(BERR.notOwner));
  });

  // ================= X7 CompleteExit (Op 5) before alice's ticket matures (the head refuses the valid call 1071). keys: 0 cfg 1 rec 2 owner(s) 3 destTok 4 staging 5 pda 6 imRec 7 pool 8 dex 9 mkt 10 mint 11 dexVault 12 tokProg 13 imProg 14 percProg
  const ceIx = await completeExit(conn, env, { receipt: RA, owner: alice.publicKey, destToken: tok.alice });
  await guard("X7", async () => {
    await row("X7.not-matured", "", "alice completes before the unlock", ceIx, [alice], C(BERR.timerActive));
    await row("X7.short-accounts", "M337", "14 accounts", dropLast(ceIx), [alice], E.keys);
    await row("X7.dup-dest", "M460 M338", "destTok = owner (slot 3 duplicates slot 2)", dupPrev(ceIx, 3), [alice], C(PERR.aliasedAccounts));
    await row("X7.dup-mkt", "M461 M338", "mkt = dex (slot 9 duplicates slot 8)", dupPrev(ceIx, 9), [alice], C(PERR.aliasedAccounts));
    await row("X7.dup-perc", "M462 M338", "percProg = imProg (slot 14 duplicates slot 13)", dupPrev(ceIx, 14), [alice], C(PERR.aliasedAccounts));
    await row("X7.cfg-foreign", "M339", "cfg copy owned by another program", setKey(ceIx, 0, cfgForeign), [alice], E.owner);
    await row("X7.rec-wrong-cfg", "M340", "program-owned copy of alice's receipt naming another cfg", setKey(ceIx, 1, await recWrongCfg(recAB)), [alice], C(BERR.pinMismatch));
    await row("X7.owner-nosign", "M341", "alice does not sign", setFlags(ceIx, 2, { s: false }), [], E.sig);
    await row("X7.rec-readonly", "M342", "receipt read-only", setFlags(ceIx, 1, { w: false }), [alice], E.data);
    await row("X7.not-owner", "M343", "bob completes alice's ticket", setKey(ceIx, 2, bob.publicKey), [bob], C(BERR.notOwner));
  });

  // ================= X8 JuniorWithdraw (Op 7) while the notice is not yet usable (the head refuses the valid call 1084). keys: 0 cfg 1 owner(s) 2 destTok 3 staging 4 pda 5 imRec 6 pool 7 dex 8 mkt 9 mint 10 dexVault 11 tokProg 12 imProg 13 percProg
  const jwIx = await juniorWithdraw(conn, env, { owner: creator.publicKey, destToken: tok.creator, amount: 1_000_000n });
  await guard("X8", async () => {
    await row("X8.notice-not-usable", "", "the creator withdraws before the notice matures", jwIx, [creator], C(BERR.noticeRequired));
    await row("X8.short-data", "M367", "8 B ix data", trunc(jwIx, 8), [creator], E.ixData);
    await row("X8.dup-dest", "M463 M368", "destTok = owner (slot 2 duplicates slot 1)", dupPrev(jwIx, 2), [creator], C(PERR.aliasedAccounts));
    await row("X8.dup-mint", "M464 M368", "mint = mkt (slot 9 duplicates slot 8)", dupPrev(jwIx, 9), [creator], C(PERR.aliasedAccounts));
    await row("X8.dup-perc", "M465 M368", "percProg = imProg (slot 13 duplicates slot 12)", dupPrev(jwIx, 13), [creator], C(PERR.aliasedAccounts));
    await row("X8.cfg-foreign", "M358", "cfg copy owned by another program", setKey(jwIx, 0, cfgForeign), [creator], E.owner);
    await row("X8.pool-copy", "M359", "pool copy", setKey(jwIx, 6, poolCopy), [creator], C(BERR.pinMismatch));
    await row("X8.mkt-copy", "M360", "market copy", setKey(jwIx, 8, mktCopy), [creator], C(BERR.pinMismatch));
  });

  // ================= X10 CloseReceipt (Op 10) of a forged empty receipt of zed. keys: 0 rec(w) 1 owner(w,s)
  await guard("X10", async () => {
    const empty = recBytes(env.cfg, zed.publicKey);
    const cl = async (owner: PublicKey, data: Buffer) => closeReceipt(BT, { receipt: await forge(owner, data), owner: zed.publicKey });
    await row("X10.baseline", "", "zed closes an empty receipt", await cl(BT, empty), [zed], null);
    await row("X10.rec-readonly", "M401", "receipt read-only", setFlags(await cl(BT, empty), 0, { w: false }), [zed], E.data);
    await row("X10.owner-readonly", "M401", "owner signs read-only", setFlags(await cl(BT, empty), 1, { w: false }), [zed], E.data);
    await row("X10.owner-nosign", "M402", "zed does not sign", setFlags(await cl(BT, empty), 1, { s: false }), [], E.sig);
    await row("X10.rec-foreign", "M403", "receipt owned by another program", await cl(NOWHERE, empty), [zed], E.owner);
    await row("X10.rec-long", "M405", "program-owned receipt 112 B", await cl(BT, ext(empty)), [zed], E.data);
    await row("X10.rec-magic", "M407", "magic changed", await cl(BT, flip0(empty)), [zed], C(PERR.invalidMagic));
    await row("X10.not-owner", "M408", "alice closes zed's receipt", setKey(await cl(BT, empty), 1, alice.publicKey), [alice], C(BERR.notOwner));
    await row("X10.not-empty", "M412", "receipt with 5 shares", await cl(BT, withU64(empty, 72, 5n)), [zed], C(BERR.insufficient));
  });

  // ================= X12 / X13: the clock is paused and moved to the matured ticket, then to the usable notice
  await rpc("surfnet_pauseClock", []);
  try {
    await rpc("surfnet_timeTravel", [{ absoluteSlot: Number(unlockA + 1n) }]);
    await guard("X12", async () => {
      await row("X12.baseline", "", "alice completes her matured ticket", ceIx, [alice], null);
      await row("X12.dest-readonly", "M130", "destination token account read-only", setFlags(ceIx, 3, { w: false }), [alice], E.data);
      await row("X12.vault-readonly", "M130", "dex vault read-only", setFlags(ceIx, 11, { w: false }), [alice], E.data);
    });
    await rpc("surfnet_timeTravel", [{ absoluteSlot: Number(jUnlock + 1n) }]);
    await guard("X13", async () => {
      await row("X13.baseline", "", "the creator withdraws the announced 1 USDC", jwIx, [creator], null);
      await row("X13.dex-copy", "M369", "dex copy (checked by checkIm only)", setKey(jwIx, 7, dexCopy), [creator], C(BERR.pinMismatch));
      await row("X13.owner-nosign", "M370", "the creator does not sign", setFlags(jwIx, 1, { s: false }), [], E.sig);
      await row("X13.owner-other", "M371", "a staker withdraws the junior (signs, own token account)", setKey(setKey(jwIx, 1, alice.publicKey), 2, tok.alice), [alice], C(BERR.notJuniorOwner));
      await row("X13.dest-readonly", "M130", "destination token account read-only", setFlags(jwIx, 2, { w: false }), [creator], E.data);
    });
  } finally { await rpc("surfnet_resumeClock", []); }

  // ================= X14 (last: it makes this program immutable) InitPins signed by the FORMER upgrade authority of an immutable program (2180)
  await guard("X14", async () => {
    const pd = programDataOf(BT);
    await sendRaw([new TransactionInstruction({ programId: new PublicKey("BPFLoaderUpgradeab1e11111111111111111111111"), data: Buffer.from([4, 0, 0, 0]),
      keys: [{ pubkey: pd, isSigner: false, isWritable: true }, { pubkey: funder.publicKey, isSigner: true, isWritable: false }] })], []);
    const d = (await conn.getAccountInfo(pd, "confirmed"))!.data;
    console.log(`program data after SetAuthority(None): option byte ${d[12]}; bytes 13..45 ${Buffer.from(d.subarray(13, 45)).equals(funder.publicKey.toBuffer()) ? "still hold the former authority" : "do not hold the former authority"}`);
    await row("X14.immutable-program", "M436", "InitPins by the former upgrade authority after the program is made immutable", pinsIx, [], C(BERR.notUpgradeAuth));
  });

  const failed = rows.filter((x) => !x.ok).length;
  const famSum = (p: string) => { const rs = rows.filter((x) => fam(x.id) === p); return `${p}: ${rs.filter((x) => x.ok).length}/${rs.length}${rs.some((x) => !x.ok) ? " RED" : " green"}`; };
  const summary = ["X0", "X1", "X2", "X3", "X4", "X5", "X6", "X7", "X8", "X9", "X10", "X12", "X13", "X14"].filter((p) => rows.some((x) => fam(x.id) === p)).map(famSum).join("; ");
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ abi: ABI, tranche: BT.toBase58(), rows, passed: rows.length - failed, failed, summary }, null, 1));
  console.log(`\nfamilies: ${summary}`);
  console.log(`\nBTRANCHE FINDINGS-10 E2E (ABI ${ABI}): ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nBTRANCHE FINDINGS-10 E2E (ABI ${ABI}): fatal`); process.exit(1); });
