/**
 * FeedRelay `gd` suite (checklist item 4, operators DUP KEY PDA): one refusal row per aliasing / key / PDA guard of Companions/FeedRelay.lean,
 * each asserting the EXACT error of the head build, so an ELF with that one guard removed fails the row (it lands, or refuses with another code).
 * Every handler first has a `*-baseline` row: the same instruction with the right accounts succeeds, so the refusal comes from the changed input alone.
 *
 * Rows are simulated (sigVerify off, nothing committed) except the world setup and the last section (GD.recreate.*: committed transactions). A duplicate account is the same account meta repeated in the
 * instruction: the runtime then writes an 8-byte stub [index of the first use, 0 x7] in place of the account record, and `requireNonDup` refuses it
 * with 109. Without the guard the handler reads key / owner / data from the bytes AFTER the stub (the next record, or the instruction data).
 * Row names:
 *   GD.dup-<op>-<account>   that account aliases an earlier one
 *   GD.dup-*-forged-root    the same, with a relay root laid out in the instruction data: the source is RETIRED in the real root (977) and live in the forged one
 *   GD.<what>               wrong account or signer any caller can send
 *   GD.recreate.<what>      spec Known limits "Re-created market (mode 1)": a market closed and re-created at the same key, id and oracleAuth on
 *                           another Dex, and the carry the relay still holds. Real Core, relay and SPL instructions; only the mock Pyth source
 *                           account is written directly
 *   GD.forged.<what>        a market whose oracleAuth is not the relay PDA, set here with surfnet_setAccount. The name is historical: real Core
 *                           instructions reach it (resolve and close the market, create it again at the same key on a second Dex with the
 *                           same id and another oracleAuth; needs the market keypair)
 * [<mutant id>] in a row's text is the mutant the row is for; the kills observed are in e2e/out/gd-kill-table.tsv, the mutants argued equivalent in
 * feedrelay-guards-equivalent.tsv.
 * Env: SOLANA_RPC_URL, V2_MANIFEST, FEED_RELAY_ID, FEED_RELAY_SO (optional: ELF hash row), HOME (funder = upgrade authority), OUT_JSON.
 * Prints `ok   <row>: ...` / `FAIL <row>: ...` and ends with `FEEDRELAY E2E: N ok / M failed` (` (fatal)` when the world could not be built).
 */
import fs from "node:fs";
import crypto from "node:crypto";
import {
  Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, TransactionMessage, VersionedTransaction,
  sendAndConfirmTransaction,
} from "@solana/web3.js";
import { createAccount as createTokAccount, mintTo } from "@solana/spl-token";
import {
  createMarket, initDex, deriveDexVault, initPortfolio, depositCollateral, trade, refreshLeg, startWindDown, resolveMarket, claimResolved, closeAccount,
} from "../../work/percolator-cli-local/src/lean/instructions.js";
import { parseMarket, parsePortfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { DEX_SIZE, MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { PYTH_FEED_IDS } from "../../work/percolator-cli-local/src/lean/pyth.js";
import { MOCK_PYTH, mockPythBytes, clusterClock } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import {
  RELAY_CFG_SIZE, FEED_SIZE, RERR, SOURCE_PYTH_V2, ROOT_SIZE, initRelay, push, setHalt, crank, deriveRelayPda, parseRelayCfg, initRoot,
  registerSource, retireSource, parseRelayRoot, deriveRelayRoot, derivePushFeed, programDataOf,
} from "../client/feedrelay.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const RP = new PublicKey(process.env.FEED_RELAY_ID!);
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const [ROOT] = deriveRelayRoot(RP);
const ALIASED = 109;   // Percolator/Layout.lean PErr.aliasedAccounts

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); return ok; };
const must = (id: string, ok: boolean, detail: string) => { if (!check(id, ok, detail)) throw new Error(`world: ${id}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))!;
const rent = (n: number) => conn.getMinimumBalanceForRentExemption(n);
const fresh = () => Keypair.generate().publicKey;
const errText = (e: any) => String(e?.message ?? e).slice(0, 200);
const withKey = (ix: TransactionInstruction, i: number, pubkey: PublicKey) =>
  new TransactionInstruction({ programId: ix.programId, data: ix.data, keys: ix.keys.map((x, j) => (j === i ? { ...x, pubkey } : x)) });
/** account `i` of the last instruction becomes a repeat of account `of` (same key and flags, `of` < `i`). */
const alias = (ixs: TransactionInstruction[], i: number, of: number, data?: Buffer) => {
  const ix = ixs[ixs.length - 1]; if (of >= i) throw new Error("alias must name an earlier account");
  return [...ixs.slice(0, -1), new TransactionInstruction({ programId: ix.programId, data: data ?? ix.data, keys: ix.keys.map((x, j) => (j === i ? { ...ix.keys[of] } : x)) })];
};

async function send(ixs: TransactionInstruction[], signers: Keypair[] = []) {
  return sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
}
/** `ok`, `<ix>:Custom(n)`, `<ix>:<InstructionError>` or the raw transaction error. */
function norm(err: any): string {
  if (err == null) return "ok";
  if (typeof err === "object" && "InstructionError" in err) {
    const [i, e] = err.InstructionError;
    return `${i}:${typeof e === "string" ? e : "Custom" in e ? `Custom(${e.Custom})` : JSON.stringify(e)}`;
  }
  return JSON.stringify(err);
}
async function sim(ixs: TransactionInstruction[], payer: PublicKey = funder.publicKey) {
  const { blockhash } = await conn.getLatestBlockhash("confirmed");
  const tx = new VersionedTransaction(new TransactionMessage({ payerKey: payer, recentBlockhash: blockhash, instructions: ixs }).compileToLegacyMessage());
  const r = await conn.simulateTransaction(tx, { sigVerify: false, replaceRecentBlockhash: true, commitment: "confirmed" });
  return { err: norm(r.value.err), logs: r.value.logs ?? [] };
}
/** simulate `ixs` and require the exact outcome of the last instruction; `core`: whether that instruction must (true) or must not (false) call Core. */
async function expectSim(id: string, ixs: TransactionInstruction[], want: number | string, why: string, o: { payer?: PublicKey; core?: boolean } = {}) {
  const w = want === "ok" ? "ok" : `${ixs.length - 1}:${typeof want === "number" ? `Custom(${want})` : want}`;
  try {
    const r = await sim(ixs, o.payer);
    const cpi = r.logs.some((l) => l.startsWith(`Program ${P.toBase58()} invoke [2]`)), good = r.err === w && (o.core === undefined || cpi === o.core);
    return check(id, good, `${why}: ${r.err} (want ${w})${o.core === undefined ? "" : `, Core ${cpi ? "INVOKED" : "not invoked"}`}${good ? "" : " | " + r.logs.filter((l) => /failed|error|consumed/i.test(l)).slice(-2).join(" | ")}`);
  } catch (e: any) { return check(id, false, `${why}: simulation threw ${errText(e)}`); }
}
async function setAcct(k: PublicKey, data: Buffer, owner: PublicKey, lamports = 50_000_000) {
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
    params: [k.toBase58(), { lamports, data: data.toString("hex"), owner: owner.toBase58(), executable: false }] }) });
  const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`);
}
/** run `f` with account `k` temporarily patched, then restore its exact owner, lamports and bytes. */
async function withPatched(k: PublicKey, patch: (b: Buffer) => { data: Buffer; owner?: PublicKey }, f: () => Promise<unknown>) {
  const a = await acct(k), orig = Buffer.from(a.data), p = patch(Buffer.from(orig));
  await setAcct(k, p.data, p.owner ?? a.owner, a.lamports);
  try { await f(); } finally { await setAcct(k, orig, a.owner, a.lamports); }
}

// ------------------------------------------------------------------ sources (mock Pyth push-oracle PDAs, written with surfnet_setAccount)
const FEED_ID = Buffer.from(PYTH_FEED_IDS.BTC, "hex"), ETH_ID = Buffer.from(PYTH_FEED_IDS.ETH, "hex");
const MOCK_PUSH = fresh(), OTHER_OWNER = fresh();
const registrar = Keypair.generate(), guardian = Keypair.generate(), stranger = Keypair.generate();
type Src = { publicKey: PublicKey; shard: number; bump: number; idx: number };
let nextShard = 1;
const newSrc = (): Src => { const shard = nextShard++, [k, bump] = derivePushFeed(MOCK_PUSH, shard, FEED_ID); return { publicKey: k, shard, bump, idx: -1 }; };
async function writeSrc(k: PublicKey, o: { priceE6?: bigint; feedId?: Buffer; owner?: PublicKey } = {}) {
  const { slot, unixTs } = await clusterClock(conn), priceE6 = o.priceE6 ?? 100_000_000n;
  const b = mockPythBytes({ authority: funder.publicKey, feedId: (o.feedId ?? FEED_ID).toString("hex"), priceE6, confE6: (priceE6 * 4n) / 10_000n, publishTime: unixTs, postedSlot: slot - 1n });
  await setAcct(k, Buffer.concat([b, Buffer.alloc(Math.max(0, 200 - b.length))]), o.owner ?? MOCK_PYTH);
}
const rootNow = async () => parseRelayRoot(Buffer.from((await acct(ROOT)).data));
const createIx = async (k: PublicKey, owner: PublicKey, size: number) => SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: k, lamports: await rent(size), space: size, programId: owner });

// ------------------------------------------------------------------ relay + market builders
type RelayOpts = { mode?: 0 | 1; feedId?: Buffer; pdaBump?: number; rootIdx?: number };
const relayIx = (cfg: PublicKey, slot4: PublicKey, src: Src, o: RelayOpts = {}) => initRelay(RP, { cfg, percolator: P, source: src.publicKey, guardian: guardian.publicKey, feedOrMarket: slot4,
  params: { sourceType: SOURCE_PYTH_V2, mode: o.mode ?? 0, maxSourceAge: 9_000n, maxConfBps: 50n, feedId: o.feedId ?? FEED_ID, pdaBump: o.pdaBump, multBps: 10_000n, minFundDt: 1n, rootIdx: o.rootIdx ?? src.idx } });
/** mode 0: [create cfg, create FEED, InitRelay] with fresh keys (simulated: the keys need not sign for real). */
const mode0Ixs = async (src: Src, o: RelayOpts = {}) => { const cfg = fresh(), feed = fresh(); return [await createIx(cfg, RP, RELAY_CFG_SIZE), await createIx(feed, RP, FEED_SIZE), relayIx(cfg, feed, src, o)]; };
const MARKET_PARAMS = { initPrice: 100_000_000n, imBps: 500n, mmBps: 250n, liqFeeBps: 50n, tradeFeeBps: 0n, maxMoveBps: 5n, maxOi: 10_000_000_000n, maxStaleness: 600n, minMm: 1000n };
async function newMarket(oracleAuth: PublicKey, dex: PublicKey = DEX) {
  const mkt = Keypair.generate();
  await send([await createIx(mkt.publicKey, P, MARKET_SIZE), createMarket(P, { dex, market: mkt.publicKey, mint: MINT, oracleAuth, params: MARKET_PARAMS })], [mkt]);
  return mkt.publicKey;
}
// Market layout (percolator-cli constants.ts MarketOff)
const MK = { marketId: 8, oracleAuth: 48 };

/** Instruction data for Push / Crank whose root account (the LAST one) is a duplicate stub: the handler's view of the root starts at the stub, so its
 *  owner is ix data 24..56, its length ix data 64..72 and its data ix data 72.. (stub 8 B, ix length 8 B). Root entry 0 names `src` as live. */
function forgedRootData(op: number, src: Src) {
  const d = Buffer.alloc(72 + 192 + 176), g = 72, e = g + 192;
  d[0] = op; RP.toBuffer().copy(d, 24); d.writeBigUInt64LE(BigInt(ROOT_SIZE), 64);
  d.writeUInt32LE(0x54525246, g); d.writeBigUInt64LE(1n, g + 8);
  src.publicKey.toBuffer().copy(d, e); MOCK_PYTH.toBuffer().copy(d, e + 32); FEED_ID.copy(d, e + 64); d[e + 160] = SOURCE_PYTH_V2; d[e + 161] = 1;
  return d;
}

// ------------------------------------------------------------------ re-created market (spec Known limits; §Lean design "re-created market")
const FD = 7_200_000n;   // Core FUND_DEN_K: `fundCarry / FD` is the carry in whole K units (1/10,000 price unit)
const sleep = (ms: number) => new Promise((r) => setTimeout(r, ms));
const minB = (a: bigint, b: bigint) => (a < b ? a : b), maxB = (a: bigint, b: bigint) => (a > b ? a : b);
/** fundingCfg: base rate (E6 per 8 h) in bits 0..15, maxFund8hBps in bits 32..47. */
const funding = (base: bigint, capBps: bigint) => base | (capBps << 32n);
const marketAt = async (k: PublicKey) => parseMarket((await acct(k)).data as Buffer);
const cfgAt = async (k: PublicKey) => parseRelayCfg((await acct(k)).data as Buffer);
/** The documented bound, from the market as it was before the landing and the two slots / marks on chain: Core's funding cap for that landing
 *  (SO:221-229), the relay's carry limit there (pCap at the hold horizon, FeedRelay `carryMaxW`), plus one price unit. */
function carryBound(pre: ReturnType<typeof parseMarket>, post: ReturnType<typeof parseMarket>) {
  const oldP = pre.markPrice, dt = post.lastOracleSlot - pre.lastOracleSlot, mf = BigInt(pre.maxFund8hBps) * 100n, ms = pre.maxStaleness;
  const maxAllowed = (oldP * pre.maxMoveBps) / (dt === 1n && pre.maxMoveBps > 1n ? 20_000n : 10_000n);
  const step = post.markPrice > oldP ? post.markPrice - oldP : oldP - post.markPrice, remBudget = (maxAllowed > step ? maxAllowed - step : 0n) * 10_000n;
  const fundCap = minB((oldP * mf * minB(dt, 720_000n)) / FD, remBudget);
  const hold = ms - maxB(maxB(1n, ms / 8n), minB(ms / 2n, 300n));
  const carryMaxW = minB((oldP * mf * minB(hold, 720_000n)) / FD, 0x8000000n * 10_000n);
  return { dt, fundCap, carryMaxW, bound: fundCap + carryMaxW + 1n };
}

async function main() {
  console.log(`feedrelay gd e2e: RPC ${RPC} core ${P.toBase58()} relay ${RP.toBase58()} root ${ROOT.toBase58()}`);
  await send([[stranger, 200_000_000], [registrar, 50_000_000], [guardian, 50_000_000]].map(([k, n]) => SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: (k as Keypair).publicKey, lamports: n as number })));
  if (process.env.FEED_RELAY_SO) {
    const file = fs.readFileSync(process.env.FEED_RELAY_SO), want = crypto.createHash("sha256").update(file).digest("hex");
    const got = crypto.createHash("sha256").update((await acct(programDataOf(RP))).data.subarray(45, 45 + file.length)).digest("hex");
    check("GD.relay-elf-hash", got === want, `relay ELF under test sha256 ${want.slice(0, 16)}… (${file.length} B); on-chain programdata ${got === want ? "==" : "!= " + got.slice(0, 16)}`);
  }

  // =============================== InitRoot, on the fresh root address. Accounts: 0 root, 1 upgrade authority, 2 system program, 3 this program, 4 programData
  const rootIx = (auth: PublicKey = funder.publicKey, reg: PublicKey = registrar.publicKey) => initRoot(RP, { authority: auth, registrar: reg, pythPushProg: MOCK_PUSH, ownerPyth: MOCK_PYTH });
  await expectSim("GD.root-baseline", [rootIx()], "ok", "InitRoot by the upgrade authority on the fresh root address");
  await expectSim("GD.root-stranger", [rootIx(stranger.publicKey, stranger.publicKey)], RERR.notUpgradeAuth, "[L2645PDA1] InitRoot on the fresh root address, signed and paid by a stranger who names himself registrar", { payer: stranger.publicKey });
  await expectSim("GD.dup-root-authority", alias([rootIx()], 1, 0), ALIASED, "[L2644DUP2] InitRoot with the authority slot repeating the root");
  await expectSim("GD.dup-root-system-program", alias([rootIx()], 2, 1), ALIASED, "[L2644DUP3] InitRoot with the system program slot repeating the authority");
  await expectSim("GD.dup-root-program", alias([rootIx()], 3, 2), ALIASED, "[L2644DUP4] InitRoot with the program slot repeating the system program");
  await expectSim("GD.dup-root-programdata", alias([rootIx()], 4, 3), ALIASED, "[L2644DUP5] InitRoot with the programData slot repeating the program");
  { let e1 = ""; try { await send([rootIx()]); } catch (e) { e1 = errText(e); }
    const a = await conn.getAccountInfo(ROOT, "confirmed");
    must("GD.root-created", !e1 && !!a && a.owner.equals(RP) && a.data.length === ROOT_SIZE && (await rootNow()).registrar.equals(registrar.publicKey), `InitRoot: ${e1 || "root live, registrar pinned"}`); }

  // =============================== RegisterSource. Accounts: 0 root, 1 registrar, 2 source
  const srcA = newSrc(), srcB = newSrc();   // srcA is retired later (section "forged root")
  await writeSrc(srcA.publicKey); await writeSrc(srcB.publicKey);
  const regIx = (s: { publicKey: PublicKey; shard?: number; bump?: number }, by: PublicKey = registrar.publicKey) =>
    registerSource(RP, { registrar: by, source: s.publicKey, sourceType: SOURCE_PYTH_V2, shard: s.shard, bump: s.bump });
  await expectSim("GD.reg-baseline", [regIx(srcA)], "ok", "RegisterSource by the registrar");
  await expectSim("GD.reg-stranger", [regIx(srcA, stranger.publicKey)], RERR.notRegistrar, "[L2682KEY1] RegisterSource signed by a stranger in the registrar slot");
  { const kp = fresh(); await writeSrc(kp);
    await expectSim("GD.reg-keypair-pyth", [regIx({ publicKey: kp, shard: 0, bump: 255 })], RERR.notPushFeed, "[L2711PDA1] RegisterSource of a keypair PriceUpdateV2 (right owner and feed id, not the push-oracle PDA)"); }
  await expectSim("GD.dup-reg-registrar", alias([regIx(srcA)], 1, 0), ALIASED, "[L2678DUP2] RegisterSource with the registrar slot repeating the root");
  await expectSim("GD.dup-reg-source", alias([regIx(srcA)], 2, 1), ALIASED, "[L2678DUP3] RegisterSource with the source slot repeating the registrar");
  for (const [nm, s] of [["A", srcA], ["B", srcB]] as const) {
    s.idx = (await rootNow()).count; let err = ""; try { await send([regIx(s)], [registrar]); } catch (e) { err = errText(e); }
    const r = await rootNow();
    must(`GD.registered-${nm}`, !err && r.count === s.idx + 1 && r.entries[s.idx].feedAccount.equals(s.publicKey) && r.entries[s.idx].status === 1, `RegisterSource commits source ${nm} as entry ${s.idx}: ${err || "live"}`);
  }

  // =============================== RetireSource. Accounts: 0 root, 1 registrar
  const retIx = (idx: number, by: PublicKey = registrar.publicKey) => retireSource(RP, { registrar: by, idx });
  await expectSim("GD.retire-baseline", [retIx(srcA.idx)], "ok", "RetireSource by the registrar");
  await expectSim("GD.retire-stranger", [retIx(srcA.idx, stranger.publicKey)], RERR.notRegistrar, "[L2742KEY1] RetireSource signed by a stranger in the registrar slot");
  await expectSim("GD.dup-retire-registrar", alias([retIx(srcA.idx)], 1, 0), ALIASED, "[L2738DUP2] RetireSource with the registrar slot repeating the root");

  // =============================== InitRelay. Accounts: 0 cfg, 1 percolator, 2 source, 3 guardian, 4 FEED / market, 5 root
  await expectSim("GD.init-baseline", await mode0Ixs(srcA), "ok", "InitRelay mode 0 on source A naming entry A");
  await expectSim("GD.init-other-entry", await mode0Ixs(srcA, { rootIdx: srcB.idx }), RERR.notRegistered, "[L2121KEY1] InitRelay on source A naming the live entry of source B (same owner, type and feed id)");
  await writeSrc(srcA.publicKey, { owner: OTHER_OWNER });
  await expectSim("GD.init-source-owner-changed", await mode0Ixs(srcA), RERR.notRegistered, "[L2122KEY1] InitRelay on source A after the account moved to another owner program (entry A records the registered owner)");
  await writeSrc(srcA.publicKey, { feedId: ETH_ID });
  await expectSim("GD.init-other-feed-id", await mode0Ixs(srcA, { feedId: ETH_ID }), RERR.notRegistered, "[L2128KEY1] InitRelay pinning the ETH feed id on entry A (registered BTC; the account now says ETH)");
  await writeSrc(srcA.publicKey);
  await expectSim("GD.dup-init-percolator", alias(await mode0Ixs(srcA), 1, 0), ALIASED, "[L2264DUP2] InitRelay with the Percolator program slot repeating the cfg");
  await expectSim("GD.dup-init-source", alias(await mode0Ixs(srcA), 2, 1), ALIASED, "[L2264DUP3] InitRelay with the source slot repeating the Percolator program");
  await expectSim("GD.dup-init-guardian", alias(await mode0Ixs(srcA), 3, 2), ALIASED, "[L2264DUP4] InitRelay with the guardian slot repeating the source");
  await expectSim("GD.dup-init-feed", alias(await mode0Ixs(srcA), 4, 3), ALIASED, "[L2265DUP1] InitRelay with the FEED slot repeating the guardian");
  await expectSim("GD.dup-init-root", alias(await mode0Ixs(srcA), 5, 3), ALIASED, "[L2265DUP2] InitRelay with the root slot repeating the guardian");
  // the world: relay A (mode 0, source A), relay B (mode 0, source B), relay C (mode 1, source A, market M1)
  const RA = { cfg: Keypair.generate(), feed: Keypair.generate() }, RB = { cfg: Keypair.generate(), feed: Keypair.generate() };
  for (const [nm, R, s] of [["A", RA, srcA], ["B", RB, srcB]] as const) {
    let err = ""; try { await send([await createIx(R.cfg.publicKey, RP, RELAY_CFG_SIZE), await createIx(R.feed.publicKey, RP, FEED_SIZE), relayIx(R.cfg.publicKey, R.feed.publicKey, s)], [R.cfg, R.feed]); } catch (e) { err = errText(e); }
    must(`GD.relay-${nm}`, !err && parseRelayCfg((await acct(R.cfg.publicKey)).data as Buffer).feed.equals(R.feed.publicKey), `InitRelay mode 0 commits relay ${nm}: ${err || "cfg and FEED live"}`);
  }
  const C1 = Keypair.generate(), [pda1, bump1] = deriveRelayPda(RP, C1.publicKey), M1 = await newMarket(pda1);
  { let err = ""; try { await send([await createIx(C1.publicKey, RP, RELAY_CFG_SIZE), relayIx(C1.publicKey, M1, srcA, { mode: 1, pdaBump: bump1 })], [C1]); } catch (e) { err = errText(e); }
    must("GD.relay-C", !err && parseRelayCfg((await acct(C1.publicKey)).data as Buffer).market.equals(M1), `InitRelay mode 1 commits relay C on market M1 (oracleAuth = PDA["frly", cfg C]): ${err || "market pinned"}`); }
  { const cx = fresh(), bx = deriveRelayPda(RP, cx)[1];
    await expectSim("GD.init1-not-the-oracle-auth", [await createIx(cx, RP, RELAY_CFG_SIZE), relayIx(cx, M1, srcA, { mode: 1, pdaBump: bx })], RERR.badPda, "[L2332PDA1] InitRelay mode 1 with a new cfg on market M1, whose oracleAuth is relay C's PDA"); }

  // =============================== Push. Accounts: 0 cfg, 1 FEED, 2 source, 3 root
  await writeSrc(srcA.publicKey);
  const pushIx = () => push(RP, { cfg: RA.cfg.publicKey, feed: RA.feed.publicKey, source: srcA.publicKey });
  await expectSim("GD.push-baseline", [pushIx()], "ok", "Push on relay A");
  await expectSim("GD.push-other-relays-feed", [withKey(pushIx(), 1, RB.feed.publicKey)], RERR.feedMismatch, "[L2363KEY1] Push on relay A writing relay B's FEED");
  await expectSim("GD.dup-push-feed", alias([pushIx()], 1, 0), ALIASED, "[L2353DUP2] Push with the FEED slot repeating the cfg");
  await expectSim("GD.dup-push-source", alias([pushIx()], 2, 1), ALIASED, "[L2353DUP3] Push with the source slot repeating the FEED");

  // =============================== SetHalt. Accounts: 0 cfg, 1 guardian
  const haltIx = (by: PublicKey = guardian.publicKey) => setHalt(RP, { cfg: RA.cfg.publicKey, guardian: by, halt: true });
  await expectSim("GD.halt-baseline", [haltIx()], "ok", "SetHalt by the guardian");
  await expectSim("GD.halt-stranger", [haltIx(stranger.publicKey)], RERR.notGuardian, "[L2394KEY1] SetHalt signed by a stranger in the guardian slot");
  await expectSim("GD.dup-halt-guardian", alias([haltIx()], 1, 0), ALIASED, "[L2389DUP2] SetHalt with the guardian slot repeating the cfg");

  // =============================== Crank. Accounts: 0 cfg, 1 market, 2 source, 3 relay PDA, 4 percolator, 5 root
  await writeSrc(srcA.publicKey, { priceE6: 103_000_000n });
  const crankIx = () => crank(RP, { cfg: C1.publicKey, market: M1, source: srcA.publicKey, relayPda: pda1, percolator: P });
  await expectSim("GD.crank-baseline", [crankIx()], "ok", "Crank on relay C (source 3% above the mark)", { core: true });
  await expectSim("GD.crank-other-program", [withKey(crankIx(), 4, SystemProgram.programId)], RERR.progMismatch, "[L2512KEY1] Crank naming another program as Percolator", { core: false });
  {
    // market ids are counted per Dex and anyone may open a Dex: a market of a second Dex with M1's id and M1's oracleAuth passes every later check of Crank
    const id = (await acct(M1)).data.readBigUInt64LE(MK.marketId), dex2 = Keypair.generate(); let err = "", M2 = M1;
    try {
      if (id > 40n) throw new Error(`market id ${id} too far to reach`);
      await send([await createIx(dex2.publicKey, P, DEX_SIZE), initDex(P, { dex: dex2.publicKey, admin: funder.publicKey, mint: MINT, decimals: 6 })], [dex2]);
      for (let i = 1n; i <= id; i++) M2 = await newMarket(pda1, dex2.publicKey);
    } catch (e) { err = errText(e); }
    const m2 = err ? null : (await acct(M2)).data;
    must("GD.second-dex-market", !!m2 && !M2.equals(M1) && m2.readBigUInt64LE(MK.marketId) === id && m2.subarray(MK.oracleAuth, MK.oracleAuth + 32).equals(pda1.toBuffer()), `a market on a second, permissionless Dex with M1's market id ${id} and relay C's PDA as oracleAuth: ${err || "created by Core"}`);
    await writeSrc(srcA.publicKey, { priceE6: 103_000_000n });
    await expectSim("GD.crank-second-dex-market", [withKey(crankIx(), 1, M2)], RERR.marketMismatch, "[L2513KEY1] Crank on relay C with that market instead of M1", { core: false });
  }
  await expectSim("GD.dup-crank-market", alias([crankIx()], 1, 0), ALIASED, "[L2502DUP2] Crank with the market slot repeating the cfg", { core: false });
  await expectSim("GD.dup-crank-source", alias([crankIx()], 2, 1), ALIASED, "[L2502DUP3] Crank with the source slot repeating the market", { core: false });
  await expectSim("GD.dup-crank-relay-pda", alias([crankIx()], 3, 2), ALIASED, "[L2502DUP4] Crank with the relay PDA slot repeating the source", { core: false });
  await expectSim("GD.dup-crank-percolator", alias([crankIx()], 4, 3), ALIASED, "[L2503DUP1] Crank with the Percolator slot repeating the relay PDA", { core: false });
  // the market's oracleAuth is no longer relay C's PDA: the relay PDA is checked against the cfg (FR:2520) and against the market (FR:2522), same code
  const other = fresh();
  await withPatched(M1, (b) => { other.toBuffer().copy(b, MK.oracleAuth); return { data: b }; }, async () => {
    await expectSim("GD.forged.crank-relay-pda-is-only-the-oracle-auth", [withKey(crankIx(), 3, other)], RERR.badPda, "[L2520PDA1] Crank on a market whose oracleAuth is key X, passing X as the relay PDA", { core: false });
    await expectSim("GD.forged.crank-relay-pda-is-not-the-oracle-auth", [crankIx()], RERR.badPda, "[L2522KEY1] Crank on a market whose oracleAuth is key X, passing the real relay PDA", { core: false });
  });

  // =============================== forged root: source A is retired for good in the real root; the caller repeats an earlier account in the root slot
  // and lays out a root that lists source A as live in the instruction data (Push and Crank read only data byte 0 and set no upper length)
  { let err = ""; try { await send([retIx(srcA.idx)], [registrar]); } catch (e) { err = errText(e); }
    must("GD.retired-A", !err && (await rootNow()).entries[srcA.idx].status === 2 && srcA.idx === 0, `the registrar retires source A (entry ${srcA.idx}): ${err || "status 2"}`); }
  await writeSrc(srcA.publicKey, { priceE6: 103_000_000n });
  await expectSim("GD.push-retired", [pushIx()], RERR.sourceRetired, "Push on relay A with the real root");
  await expectSim("GD.dup-push-forged-root", alias([pushIx()], 3, 2, forgedRootData(1, srcA)), ALIASED, "[L2353DUP4] Push on relay A with the root slot repeating the source and a forged root in the instruction data");
  await expectSim("GD.crank-retired", [crankIx()], RERR.sourceRetired, "Crank on relay C with the real root", { core: false });
  await expectSim("GD.dup-crank-forged-root", alias([crankIx()], 5, 4, forgedRootData(3, srcA)), ALIASED, "[L2503DUP2] Crank on relay C with the root slot repeating the Percolator program and a forged root in the instruction data", { core: false });

  // =============================== Known limit "Re-created market (mode 1)". Committed transactions. Written directly: the mock Pyth source only.
  const DEP = 200_000_000n, QTY = 10_000_000n, DIRECT = "; written directly: the mock Pyth source only";
  const mkDex = async () => { const d = Keypair.generate();
    await send([await createIx(d.publicKey, P, DEX_SIZE), initDex(P, { dex: d.publicKey, admin: funder.publicKey, mint: MINT, decimals: 6 })], [d]); return d.publicKey; };
  const D1 = await mkDex(), D2 = await mkDex();
  /** two funded portfolios on `dex` (long, short). */
  const traders = async (dex: PublicKey) => {
    const V = { dex, mint: MINT, vault: deriveDexVault(P, dex)[0] };
    return Promise.all([0, 1].map(async () => {
      const owner = Keypair.generate(), pfl = Keypair.generate();
      const tok = await createTokAccount(conn, funder, MINT, owner.publicKey, Keypair.generate(), { commitment: "confirmed" });
      await mintTo(conn, funder, MINT, tok, funder, DEP, [], { commitment: "confirmed" });
      await send([await createIx(pfl.publicKey, P, PORTFOLIO_SIZE), initPortfolio(P, { dex, portfolio: pfl.publicKey, owner: owner.publicKey })], [pfl, owner]);
      await send([depositCollateral(P, V, { portfolio: pfl.publicKey, depositor: owner.publicKey, sourceToken: tok, amount: DEP })], [owner]);
      return { owner, pfl: pfl.publicKey };
    }));
  };
  type Pair = Awaited<ReturnType<typeof traders>>;
  const tradeBoth = (dex: PublicKey, market: PublicKey, [l, s]: Pair, mode: number) =>
    send([trade(P, { dex, market, longPortfolio: l.pfl, longOwner: l.owner.publicKey, shortPortfolio: s.pfl, shortOwner: s.owner.publicKey, mode, qty: QTY })], [l.owner, s.owner]);
  const pflAt = async (k: PublicKey) => parsePortfolio((await acct(k)).data as Buffer);
  const equity = async (k: PublicKey) => { const p = await pflAt(k); return p.capital + p.totalLockedMm + p.legs.reduce((a, l) => a + l.posPnl, 0n); };
  /** send `crankTx` until it lands (crankCount moves; a held crank is not a landing), with the cfg and market on both sides of the landing. */
  const land = async (C: PublicKey, M: PublicKey, crankTx: TransactionInstruction, price: bigint) => {
    for (let k = 0; k < 20; k++) {
      await sleep(1_000); await writeSrc(srcB.publicKey, { priceE6: price });
      const c0 = await cfgAt(C), pre = await marketAt(M);
      await send([crankTx]);
      const c1 = await cfgAt(C), post = await marketAt(M);
      if (c1.crankCount === c0.crankCount + 1n) return { c0, c1, pre, post };
    }
    throw new Error("world: the crank never landed");
  };
  /** A mode 1 relay on a Dex 1 market builds a carry with real positions; the market is wound down, resolved, closed, and created again at the same
   *  key on Dex 2 with the same oracleAuth and other terms (funding base 0, cap 0.1% per 8 h). */
  const recreated = async (tag: string) => {
    const C = Keypair.generate(), M = Keypair.generate(), [pda, bump] = deriveRelayPda(RP, C.publicKey), market = M.publicKey;
    const create = async (dex: PublicKey, maxStaleness: bigint, fundingCfg: bigint) =>
      send([await createIx(market, P, MARKET_SIZE), createMarket(P, { dex, market, mint: MINT, oracleAuth: pda, params: { ...MARKET_PARAMS, maxStaleness, fundingCfg } })], [M]);
    const pair = await traders(D1);
    await create(D1, 100n, funding(60_000n, 1_000n));
    await send([await createIx(C.publicKey, RP, RELAY_CFG_SIZE), relayIx(C.publicKey, market, srcB, { mode: 1, pdaBump: bump })], [C]);
    const crankTx = crank(RP, { cfg: C.publicKey, market, source: srcB.publicKey, relayPda: pda, percolator: P });
    await tradeBoth(D1, market, pair, TRADE_MODE.OPEN);
    await sleep(8_000);
    await land(C.publicKey, market, crankTx, 103_000_000n);   // source 3% above the mark: the step takes the whole move budget, the funding is carried
    await tradeBoth(D1, market, pair, TRADE_MODE.CLOSE);
    const id = (await marketAt(market)).marketId, before = Buffer.from((await acct(C.publicKey)).data);
    for (let k = 0; ; k++) {   // anyone may wind down once the mark is older than maxStaleness (100 slots)
      await sleep(2_000);
      try { await send([startWindDown(P, { market })]); break; } catch (e) { if (k > 60) throw e; }
    }
    await send([resolveMarket(P, { dex: D1, market })]);
    for (const t of pair) if ((await pflAt(t.pfl)).legs.some((l) => l.market.equals(market))) await send([claimResolved(P, { dex: D1, market, portfolio: t.pfl })]);
    await send([closeAccount(P, { account: market, authority: funder.publicKey, destination: funder.publicKey })]);
    must(`GD.recreate.closed-${tag}`, (await conn.getAccountInfo(market, "confirmed")) === null, `[${tag}] real StartWindDown, ResolveMarket and CloseAccount: the Dex 1 market is gone`);
    await create(D2, 200n, funding(0n, 10n));
    return { C: C.publicKey, market, pda, id, before, crankTx };
  };

  {
    const A = await recreated("A"), c = await cfgAt(A.C), m = await marketAt(A.market), now = Buffer.from((await acct(A.C)).data);
    check("GD.recreate.carry-survives", now.equals(A.before) && c.fundCarry >= FD && m.dex.equals(D2) && m.marketId === A.id && m.marketId === c.marketId && m.oracleAuth.equals(A.pda),
      `re-created at the same key on Dex 2 (real CreateMarket; same marketId ${m.marketId} and oracleAuth, other maxStaleness and fundingCfg): relay cfg ${now.equals(A.before) ? "byte for byte unchanged" : "CHANGED"}, carry ${c.fundCarry / FD} whole units, sign ${c.carrySign}${DIRECT}`);
    const e = await land(A.C, A.market, A.crankTx, 100_000_000n);
    const empty = e.pre.oiLong + e.pre.oiShort + e.pre.rawBasisLong + e.pre.rawBasisShort === 0n;
    const pair = await traders(D2);
    await tradeBoth(D2, A.market, pair, TRADE_MODE.OPEN);
    await sleep(4_000);
    const f = await land(A.C, A.market, A.crankTx, 100_000_000n);
    for (const t of pair) await send([refreshLeg(P, { dex: D2, market: A.market, portfolio: t.pfl })]);
    const eq = [await equity(pair[0].pfl), await equity(pair[1].pfl)], sent = f.c1.cumFundK - e.c0.cumFundK;
    check("GD.recreate.empty-crank-clears", empty && e.c0.fundCarry >= FD && e.c1.fundCarry === 0n && e.c1.cumFundK === e.c0.cumFundK && f.c1.fundCarry === 0n && sent === 0n && eq[0] === DEP && eq[1] === DEP,
      `a crank on the still-empty new market lands and stores carry ${e.c1.fundCarry} (was ${e.c0.fundCarry / FD} whole units), sends ${e.c1.cumFundK - e.c0.cumFundK}; positions opened after it are charged ${sent} by the next landing (equity ${eq[0]} / ${eq[1]}, deposit ${DEP})${DIRECT}`);
  }
  {
    const B = await recreated("B"), pair = await traders(D2);
    await tradeBoth(D2, B.market, pair, TRADE_MODE.OPEN);   // positions on the new market BEFORE any crank of it
    const first = await land(B.C, B.market, B.crankTx, 100_000_000n), b = carryBound(first.pre, first.post);
    const owed = first.c0.fundCarry / FD, sent1 = first.c1.cumFundK - first.c0.cumFundK, kept = first.c1.fundCarry / FD, side = first.c0.carrySign;
    must("GD.recreate.carry-exceeds-bound", owed > b.bound && first.c0.fundCarry === parseRelayCfg(B.before).fundCarry,
      `the old carry (${owed} whole units) is above the bound on the new market (${b.bound} = funding cap ${b.fundCap} at dt ${b.dt} + carry limit ${b.carryMaxW} + 1), so the next row can fail`);
    check("GD.recreate.first-landing-bounded", sent1 > 0n && sent1 <= b.fundCap && kept <= b.carryMaxW && sent1 <= b.bound && sent1 === b.fundCap && first.c1.fundCarry === b.carryMaxW * FD + (first.c0.fundCarry % FD),
      `first landing with positions: sent ${sent1} == Core's cap ${b.fundCap} (bound ${b.bound}), keeps ${kept} == carry limit ${b.carryMaxW} whole units plus the fraction, ${owed - sent1 - kept} dropped${DIRECT}`);
    let c = first.c1, n = 1, moved = first.post.markPrice !== first.pre.markPrice;
    while (c.fundCarry >= FD && n < 40) { await sleep(3_000); const x = await land(B.C, B.market, B.crankTx, 100_000_000n); c = x.c1; n++; moved ||= x.post.markPrice !== first.pre.markPrice; }
    for (const t of pair) await send([refreshLeg(P, { dex: D2, market: B.market, portfolio: t.pfl })]);
    const total = c.cumFundK - first.c0.cumFundK, rawAmt = QTY * total, got = rawAmt / 10_000_000_000n, amt = (rawAmt + 9_999_999_999n) / 10_000_000_000n;   // K units: Core rounds the payer's loss up and the receiver's gain down
    const payer = await equity(pair[side].pfl), payee = await equity(pair[1 - side].pfl);
    check("GD.recreate.charge-on-positions-bounded", !moved && c.fundCarry < FD && total === sent1 + kept && total <= b.bound && total > 0n && payer === DEP - amt && payee === DEP + got,
      `${n} landings until the old carry is spent: ${total} K units per base unit in all (<= ${b.bound}), mark unchanged; on ${QTY} base units the ${side === 0 ? "long" : "short"} paid ${DEP - payer} and the other side got ${payee - DEP} (want ${amt} / ${got})${DIRECT}`);
  }
}

main().then(() => {
  const bad = rows.filter((r) => !r.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(rows, null, 1));
  console.log(`\nFEEDRELAY E2E: ${rows.length - bad} ok / ${bad} failed`);
  process.exit(bad ? 1 : 0);
}).catch((e) => {
  const bad = rows.filter((r) => !r.ok).length;
  console.log(`fatal: ${String(e?.stack ?? e).slice(0, 600)}`);
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(rows, null, 1));
  console.log(`\nFEEDRELAY E2E: ${rows.length - bad} ok / ${bad + 1} failed (fatal)`);
  process.exit(1);
});
