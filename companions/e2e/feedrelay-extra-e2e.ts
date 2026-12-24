/**
 * FeedRelay `ex` suite (checklist item 4, appended operators GRD MIN MDC DRP MUL BIT SHF): rows for the mutants of those operators that
 * main / id / cm / long / atk do not kill. Each row is green on the head ELF and names the mutant(s) it separates (`targets`); the kill table
 * (e2e/out/ex-kill-table.tsv) is what the official runner observed on each mutant ELF. Mutants argued equivalent: feedrelay-extra-equivalent.tsv.
 *
 * World: THE relay root created through the pre-funded path (Allocate, then Assign + write), one registered Pyth push source (mock Pyth
 * PriceUpdateV2, as every relay suite: there is no Pyth receiver on the offline simnet), one mode-1 relay on one Core market, one mode-0 relay,
 * and Toly's d8dee78 noop.so deployed as a stand-in for an arbitrary third-party program.
 * Rows whose state no instruction of Core / this relay can write are named `EX.forged.*` and say `[forged]`; the crank-math rows write Core
 * market and relay cfg words with surfnet_setAccount at a FROZEN clock (as the cm suite) and stay inside what Core a653dcf / InitRelay can
 * write unless named forged. Crank / Push rows are simulations (nothing committed).
 * Env: SOLANA_RPC_URL, V2_MANIFEST, FEED_RELAY_ID, FEED_RELAY_SO (optional: ELF hash row), HOME (funder = upgrade authority), BUILD_DIR, SOLANA_CLI, OUT_JSON.
 * Prints `ok   <row>: ...` / `FAIL <row>: ...` and ends with `FEEDRELAY E2E: N ok / M failed` (` (fatal)` when the world could not be built).
 */
import fs from "node:fs";
import crypto from "node:crypto";
import os from "node:os";
import path from "node:path";
import { execFileSync } from "node:child_process";
import {
  Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, TransactionMessage, VersionedTransaction,
  sendAndConfirmTransaction, SYSVAR_CLOCK_PUBKEY,
} from "@solana/web3.js";
import { createMarket } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { MARKET_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { PYTH_FEED_IDS } from "../../work/percolator-cli-local/src/lean/pyth.js";
import { MOCK_PYTH, mockPythBytes } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import {
  RELAY_CFG_SIZE, FEED_SIZE, SOURCE_PYTH_V2, initRelay, push as pushIx, crank as crankIx, deriveRelayPda, parseRelayCfg, parseFeed, initRoot,
  registerSource, parseRelayRoot, deriveRelayRoot, derivePushFeed, programDataOf,
} from "../client/feedrelay.js";
import { crank as cmMirror, show, Cfg, Mkt, packFunding, PREM_ZERO as PZ, FUND_DEN as F } from "./feedrelay-crankmath-mirror.js";
import { crankX } from "./feedrelay-extra-mirror.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const RP = new PublicKey(process.env.FEED_RELAY_ID!);
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const [ROOT] = deriveRelayRoot(RP);
const ROOT_RENT = 70_824_960;

type Rec = { id: string; ok: boolean; detail: string };
const rows: Rec[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); return ok; };
const acct = async (k: PublicKey, c: "confirmed" | "processed" = "confirmed") => (await conn.getAccountInfo(k, c))!;
const send = (ixs: TransactionInstruction[], signers: Keypair[] = []) =>
  sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
async function rpc(method: string, params: any[]) {
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) });
  const j: any = await r.json(); if (j.error) throw new Error(`${method}: ${JSON.stringify(j.error)}`); return j.result;
}
const setAcct = (k: PublicKey, data: Buffer, owner: PublicKey, lamports: number) =>
  rpc("surfnet_setAccount", [k.toBase58(), { lamports, data: data.toString("hex"), owner: owner.toBase58(), executable: false }]);
async function clockNow() { const c = (await acct(SYSVAR_CLOCK_PUBKEY, "processed")).data as Buffer; return { slot: c.readBigUInt64LE(0), ts: c.readBigInt64LE(32) }; }
function norm(err: any): string {
  if (err == null) return "ok";
  if (typeof err === "object" && "InstructionError" in err) { const [i, e] = err.InstructionError; return `${i}:${typeof e === "string" ? e : "Custom" in e ? `Custom(${e.Custom})` : JSON.stringify(e)}`; }
  return JSON.stringify(err);
}
async function sim(ixs: TransactionInstruction[], addresses: PublicKey[]) {
  const { blockhash } = await conn.getLatestBlockhash("processed");
  const tx = new VersionedTransaction(new TransactionMessage({ payerKey: funder.publicKey, recentBlockhash: blockhash, instructions: ixs }).compileToLegacyMessage());
  const r = await conn.simulateTransaction(tx, { sigVerify: false, replaceRecentBlockhash: true, commitment: "processed", accounts: { encoding: "base64", addresses: addresses.map((a) => a.toBase58()) } });
  return { err: norm(r.value.err), logs: r.value.logs ?? [], post: (r.value.accounts ?? []).map((a: any) => (a ? Buffer.from(a.data[0], "base64") : null)) };
}
/** frozen-clock section: pause, run, always resume */
async function frozen<T>(f: () => Promise<T>): Promise<T> { await rpc("surfnet_pauseClock", []); try { return await f(); } finally { await rpc("surfnet_resumeClock", []); } }
const tail = (logs: string[]) => logs.filter((l) => /failed|error|0x7b|0x7f|invoke \[2\]/i.test(l)).slice(-3).join(" | ");
const allZero = (b: Buffer) => b.every((x) => x === 0);
const hex = (b: Buffer) => b.toString("hex").slice(0, 24) + (b.length > 12 ? "…" : "");

// ------------------------------------------------------------------ layouts (relay CfgOff, EntOff; Core a653dcf Market)
const CF = { market: 232, marketId: 264, pdaBump: 272, alpha: 280, maxDev: 288, ewma: 296, mult: 304, minFundDt: 312, crankCount: 320, cumFund: 328, carry: 336, carrySign: 344, rootIdx: 346, tag: 348 };
const MK = { marketId: 8, markPrice: 80, lastSlot: 88, maxStal: 112, maxMove: 160, oiL: 208, oiS: 216, rL: 224, rS: 232, fundingCfg: 344, prem: 352 };
const ENT = 192, ENT_SIZE = 176;
const FEED_ID = Buffer.from(PYTH_FEED_IDS.BTC, "hex"), FEED_ID2 = Buffer.from(PYTH_FEED_IDS.ETH, "hex");
const MOCK_PUSH = Keypair.generate().publicKey, registrar = Keypair.generate(), guardian = Keypair.generate();
const SHARD = 1, [SRC, SRC_BUMP] = derivePushFeed(MOCK_PUSH, SHARD, FEED_ID), [SRC2, SRC2_BUMP] = derivePushFeed(MOCK_PUSH, SHARD, FEED_ID2);
const writeSrcAt = (k: PublicKey, fid: Buffer, priceE6: bigint, confE6: bigint, slot: bigint, ts: bigint) =>
  setAcct(k, mockPythBytes({ authority: funder.publicKey, feedId: fid.toString("hex"), priceE6, confE6, publishTime: ts, postedSlot: slot > 0n ? slot - 1n : 0n }), MOCK_PYTH, 50_000_000);
const writeSrc = (priceE6: bigint, slot: bigint, ts: bigint, confE6 = (priceE6 * 4n) / 10_000n) => writeSrcAt(SRC, FEED_ID, priceE6, confE6, slot, ts);
/** `0x7b, ...` / `0x7f, ...` log64 lines of the relay (EVT_CRANK 123 / EVT_HOLD 127) */
const events = (logs: string[]) => logs.filter((l) => /^Program log: 0x(7b|7f)(, 0x[0-9a-f]+){4}$/.test(l)).map((l) => l.slice(13).split(", ").map((h) => BigInt(h)));
const cpiInto = (logs: string[], prog: PublicKey) => logs.some((l) => l.startsWith(`Program ${prog.toBase58()} invoke [2]`));

/** deploy Toly's d8dee78 noop.so (accepts any instruction) under a fresh program id: a stand-in for any third-party program */
function deployNoop(): { id: PublicKey; err: string } {
  const so = `${process.env.BUILD_DIR ?? `${process.env.HOME}/leanmig/src/percolator-lean-d8dee78/build`}/noop.so`;
  const cli = process.env.SOLANA_CLI ?? `${process.env.HOME}/leanmig/e2e/solana-cli.sh`;
  const kp = Keypair.generate(), dir = fs.mkdtempSync(path.join(os.tmpdir(), "ex-noop-")), f = path.join(dir, "noop.json");
  let err = "";
  try {
    fs.writeFileSync(f, JSON.stringify(Array.from(kp.secretKey)), { mode: 0o600 });
    execFileSync(cli, ["program", "deploy", so, "--program-id", f, "-u", RPC, "-k", `${process.env.HOME}/.config/solana/id.json`], { stdio: "pipe", timeout: 180_000 });
  } catch (e: any) { err = String(e?.stderr ?? e?.message ?? e).slice(-200); }
  finally { fs.rmSync(dir, { recursive: true, force: true }); }
  return { id: kp.publicKey, err };
}

// ------------------------------------------------------------------ crank-math rows (FeedRelay.lean 2534-2605), one frozen-clock simulation each
type XRow = { id: string; why: string; targets: string[]; want: "crank" | "hold" | "fail"; cfg?: Partial<Cfg>; mkt?: Partial<Omit<Mkt, "lastSlot">>;
  rawP?: bigint; conf?: bigint; dt?: bigint; travel?: boolean };
const BASE_CFG: Cfg = { alpha: 0n, maxDev: 0n, ewma: 0n, tag: 0n, mult: 10_000n, minFundDt: 1n, crankCount: 0n, cumFund: 0n, carry: 0n, carrySign: 0 };
const BASE_MKT: Omit<Mkt, "lastSlot"> = { markPrice: 100_000_000n, oiL: 1_000_000n, oiS: 1_000_000n, rL: 100_000_000n, rS: 100_000_000n, maxMove: 50n,
  fundingCfg: 0n, prem: PZ, maxStal: 600n };
const FUND1 = packFunding({ maxFundBps: 1n }), FUND = packFunding({ maxFundBps: 1000n });
const MAX_CONF_BPS = 50n;
const XROWS: XRow[] = [
  { id: "EX.conf-bound-floor-refuses", targets: ["L2534MDC1"], want: "fail",
    why: "maxConfBps 50, source 100000001 conf 500001: bound floor(100000001*50/1e4) = 500000 < conf (the ceiling would be 500001): wideConf 965, nothing written",
    rawP: 100_000_001n, conf: 500_001n },
  { id: "EX.conf-bound-floor-at-bound", targets: [], want: "crank", why: "control: same source with conf 500000 = the floor bound: accepted, lands", rawP: 100_000_001n, conf: 500_000n },
  { id: "EX.ewma-clamp-ceil-inexact", targets: ["L2444MDC1"], want: "crank",
    why: "alpha 10000, maxDevBps 100, EWMA 100000001, source 1.1e8: outlier bound ceil(100000001*100/1e4) = 1000001 (floor 1000000): EWMA 101000002",
    cfg: { alpha: 10_000n, maxDev: 100n, ewma: 100_000_001n }, rawP: 110_000_000n },
  { id: "EX.prem-decay-floor-inexact", targets: ["L2460MDC1"], want: "crank",
    why: "premium +50001, decay 100, dt 10: average floor(50001*190/200) = 47500 (ceil 47501): rate 47500, 6597222 K units and a carry fraction 1.6e6",
    mkt: { fundingCfg: packFunding({ maxFundBps: 1000n, decay: 100n }), prem: PZ + 50_001n } },
  { id: "EX.rate-mult-floor-inexact", targets: ["L2471MDC1"], want: "crank",
    why: "multBps 15001, premium +12345: mag floor(12345*15001/1e4) = 18518 (ceil 18519): 2571944 K units and a carry fraction",
    cfg: { mult: 15_001n }, mkt: { fundingCfg: FUND, prem: PZ + 12_345n } },
  { id: "EX.forged.hold-horizon-100k-carry-cap", targets: ["L2556MUL1"], want: "crank",
    why: "[forged] maxStaleness 114286 (> Core MAX_STALENESS 9000; hold horizon 100001 < 720000), mark 1e6, maxFund8hBps 1, carry 5e7 K units: kept carry = capHold(100001) = 1388902 K units",
    cfg: { carry: 50_000_000n * F }, mkt: { markPrice: 1_000_000n, maxStal: 114_286n, fundingCfg: FUND1, prem: PZ + 100n }, rawP: 1_020_000n },
  // forward clock jump (run last): dt in [72010, 720000)
  { id: "EX.dt-100k-funding-window", targets: ["L2552MUL1"], want: "crank", travel: true,
    why: "dt 100000 (no Core update for ~11 h), mark 1e6, maxFund8hBps 1, premium +100: funding over 100000 slots = 1388888 K units = Core's cap at that dt",
    dt: 100_000n, mkt: { markPrice: 1_000_000n, fundingCfg: FUND1, prem: PZ + 100n } },
  { id: "EX.forged.fits-dt-72499", targets: [], want: "crank", travel: true,
    why: "[forged] maxStaleness 200000 (hold horizon 175000 > dt), mark 1440000, maxMoveBps 2 (maxFull/2 = 144), dt 72499: the next-slot cap (1,450,000 K units = 145 price units) > 144 (fits false): lands, funding 1449981 owed (carry 1 K unit) cut to pCap 1449980, 1 K unit kept. L2576MUL1 is equivalent in K units (scratch fuzz: 0 of 1.5M boundary states differ)",
    dt: 72_499n, rawP: 1_440_100n, cfg: { carry: F - ((1_440_000n * 100n * 72_499n) % F), carrySign: 0 },
    mkt: { markPrice: 1_440_000n, maxMove: 2n, maxStal: 200_000n, fundingCfg: FUND1, prem: PZ + 100n } },
];

async function main() {
  console.log(`feedrelay extra e2e: RPC ${RPC} core ${P.toBase58()} relay ${RP.toBase58()}`);
  await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: registrar.publicKey, lamports: 50_000_000 }),
    SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: guardian.publicKey, lamports: 50_000_000 })]);
  if (process.env.FEED_RELAY_SO) {
    const file = fs.readFileSync(process.env.FEED_RELAY_SO), want = crypto.createHash("sha256").update(file).digest("hex");
    const got = crypto.createHash("sha256").update((await acct(programDataOf(RP))).data.subarray(45, 45 + file.length)).digest("hex");
    check("EX.relay-elf-hash", got === want, `relay ELF under test sha256 ${want.slice(0, 16)}… (${file.length} B); on-chain programdata ${got === want ? "==" : "!= " + got.slice(0, 16)}`);
  }
  const noop = deployNoop(), NOOP = noop.id;
  if (!check("EX.world-noop", !noop.err, `Toly's noop.so deployed as a third-party program ${NOOP.toBase58()}${noop.err ? ": " + noop.err : ""}`)) throw new Error("world: noop");

  // =============================== GRD L2652: InitRoot's system-program pin (FeedRelay.lean 2652), before the root exists
  // The root PDA is pre-funded (a transfer to an address anyone can make), so InitRoot takes the Allocate branch (2659-2660): one system CPI
  // and nothing else. With a third-party program as `systemProgram`, the head refuses (checkSystemProg: IncorrectProgramId); without the pin
  // the relay CPIs into that program with the root PDA's signature and returns success.
  await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: ROOT, lamports: ROOT_RENT })]);
  {
    const ix = initRoot(RP, { authority: funder.publicKey, registrar: registrar.publicKey, pythPushProg: MOCK_PUSH, ownerPyth: MOCK_PYTH });
    ix.keys[2] = { pubkey: NOOP, isSigner: false, isWritable: false };
    const r = await sim([ix], [ROOT]);
    check("EX.initroot-fake-system-program", r.err === "0:IncorrectProgramId" && !cpiInto(r.logs, NOOP),
      `pre-funded root PDA, InitRoot with noop.so as systemProgram: want IncorrectProgramId and no CPI into it; got ${r.err}, cpi ${cpiInto(r.logs, NOOP)} | ${tail(r.logs)}`);
  }
  // the real root: Allocate, then Assign + write (the pre-funded path)
  await send([initRoot(RP, { authority: funder.publicKey, registrar: registrar.publicKey, pythPushProg: MOCK_PUSH, ownerPyth: MOCK_PYTH })]);
  await send([initRoot(RP, { authority: funder.publicKey, registrar: registrar.publicKey, pythPushProg: MOCK_PUSH, ownerPyth: MOCK_PYTH })]);
  const c0 = await clockNow(); await writeSrc(100_000_000n, c0.slot, c0.ts);
  await send([registerSource(RP, { registrar: registrar.publicKey, source: SRC, sourceType: SOURCE_PYTH_V2, shard: SHARD, bump: SRC_BUMP })], [registrar]);
  const rt = parseRelayRoot((await acct(ROOT)).data as Buffer);
  if (!check("EX.world-root", rt.count === 1 && rt.entries[0].feedAccount.equals(SRC) && (await acct(ROOT)).owner.equals(RP),
    `root created through the pre-funded path (Allocate, Assign + write), push source at entry 0 (count ${rt.count})`)) throw new Error("world: root");

  // mode-1 relay on a Core market, mode-0 relay with its FEED
  const C = Keypair.generate(), [PDA, BUMP] = deriveRelayPda(RP, C.publicKey), M = Keypair.generate();
  const mktParams = { initPrice: 100_000_000n, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 0n, maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: 600n, minMm: 1000n,
    fundingCfg: packFunding({ maxFundBps: 1000n }) };
  const mRent = await conn.getMinimumBalanceForRentExemption(MARKET_SIZE), cRent = await conn.getMinimumBalanceForRentExemption(RELAY_CFG_SIZE), fRent = await conn.getMinimumBalanceForRentExemption(FEED_SIZE);
  await send([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: M.publicKey, lamports: mRent, space: MARKET_SIZE, programId: P }),
    createMarket(P, { dex: DEX, market: M.publicKey, mint: MINT, oracleAuth: PDA, params: mktParams as any })], [M]);
  const c1 = await clockNow(); await writeSrc(100_000_000n, c1.slot, c1.ts);
  const relayParams = { sourceType: SOURCE_PYTH_V2, maxSourceAge: 60n, maxConfBps: MAX_CONF_BPS, feedId: FEED_ID, multBps: 10_000n, minFundDt: 1n, rootIdx: 0 };
  await send([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: C.publicKey, lamports: cRent, space: RELAY_CFG_SIZE, programId: RP }),
    initRelay(RP, { cfg: C.publicKey, percolator: P, source: SRC, guardian: guardian.publicKey, feedOrMarket: M.publicKey, params: { ...relayParams, mode: 1, pdaBump: BUMP } })], [C]);
  const C0 = Keypair.generate(), F0 = Keypair.generate();
  const mode0 = (cfg: PublicKey, feed: PublicKey, g: PublicKey) =>
    initRelay(RP, { cfg, percolator: P, source: SRC, guardian: g, feedOrMarket: feed, params: { ...relayParams, mode: 0 } });
  const mk0 = (cfg: PublicKey, feed: PublicKey) => [
    SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: cfg, lamports: cRent, space: RELAY_CFG_SIZE, programId: RP }),
    SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: feed, lamports: fRent, space: FEED_SIZE, programId: RP })];
  await send([...mk0(C0.publicKey, F0.publicKey), mode0(C0.publicKey, F0.publicKey, guardian.publicKey)], [C0, F0]);
  const cfg1 = parseRelayCfg((await acct(C.publicKey)).data as Buffer), cfg0 = parseRelayCfg((await acct(C0.publicKey)).data as Buffer);
  if (!check("EX.world-relays", cfg1.mode === 1 && cfg1.market.equals(M.publicKey) && cfg1.crankCount === 0n && cfg0.mode === 0 && cfg0.feed.equals(F0.publicKey) && cfg0.pushCount === 0n,
    "InitRelay mode 1 on a fresh Core market (maxConfBps 50) and mode 0 with its FEED (maxConfBps 50)")) throw new Error("world: relays");
  const mA = await acct(M.publicKey), cA = await acct(C.publicKey);
  const mTpl = Buffer.from(mA.data), cTpl = Buffer.from(cA.data);

  // =============================== BIT L1604: keyIsZero (`a ||| b ||| c ||| d == 0`) on a guardian key with ONE non-zero 8-byte word
  // InitRelay refuses a zero guardian (FeedRelay.lean 2293); any other 32 bytes are a valid (non-signing) account key. `&&&` for one `|||`
  // makes a key whose only non-zero word sits on either side of that `&&&` read as zero: BIT1 words 0/1, BIT2 words 1/2, BIT3 words 2/3.
  for (const [wd, tg] of [[0, "L1604BIT1"], [1, "L1604BIT1 L1604BIT2"], [2, "L1604BIT2 L1604BIT3"], [3, "L1604BIT3"]] as const) {
    const kb = Buffer.alloc(32); kb[wd * 8] = 1; const G = new PublicKey(kb), Cx = Keypair.generate().publicKey, Fx = Keypair.generate().publicKey;
    const r = await sim([...mk0(Cx, Fx), mode0(Cx, Fx, G)], [Cx]);
    const g = r.post[0] && r.post[0].length === RELAY_CFG_SIZE && r.post[0].readUInt32LE(0) === 0x594c5246 ? parseRelayCfg(r.post[0]).guardian : null;
    check(`EX.guardian-one-word-${wd}`, r.err === "ok" && !!g && g.equals(G),
      `InitRelay mode 0 with guardian = 32 bytes whose only non-zero byte is byte ${wd * 8} (word ${wd}; separates ${tg}): want accepted, guardian stored; got ${r.err}${g ? ", guardian " + (g.equals(G) ? "==" : "!=") : ""} | ${tail(r.logs)}`);
  }
  {
    const Cx = Keypair.generate().publicKey, Fx = Keypair.generate().publicKey, r = await sim([...mk0(Cx, Fx), mode0(Cx, Fx, PublicKey.default)], [Cx]);
    check("EX.guardian-zero-refused", r.err === "2:Custom(963)", `control: guardian all zero: want badParams 963 at InitRelay; got ${r.err}`);
  }

  // =============================== SHF L2295 / L2322: InitRelay zeroes the cfg (352 B) and the FEED (32 B) before writing ([forged] dirty accounts)
  // Unreachable on a cluster: an account becomes relay-owned only zeroed (CreateAccount / Assign), and every relay write sets the magic in the
  // same instruction or runs after checkCfg; the dirty bytes here are surfnet_setAccount. Defence in depth (e.g. a future close / realloc path).
  {
    const Cd = Keypair.generate().publicKey, Fd = Keypair.generate().publicKey;
    const dc = Buffer.alloc(RELAY_CFG_SIZE, 0xa5); dc.writeUInt32LE(0, 0); const df = Buffer.alloc(FEED_SIZE, 0xa5); df.writeUInt32LE(0, 0);
    await setAcct(Cd, dc, RP, cRent); await setAcct(Fd, df, RP, fRent);
    const r = await sim([mode0(Cd, Fd, guardian.publicKey)], [Cd, Fd]);
    const pc = r.post[0], pf = r.post[1];
    const cTailOk = !!pc && allZero(pc.subarray(216, 346)) && allZero(pc.subarray(347, 352));
    check("EX.forged.init-dirty-cfg-zeroed", r.err === "ok" && !!pc && pc.readUInt32LE(0) === 0x594c5246 && cTailOk,
      `[forged] relay-owned 352 B cfg with magic 0 and every other byte 0xa5, InitRelay mode 0: want accepted and every word InitRelay does not write (216..345, 347..351) zero; got ${r.err}, cfg[216..352) ${pc ? hex(pc.subarray(216, 352)) : "-"}`);
    check("EX.forged.init-dirty-feed-zeroed", r.err === "ok" && !!pf && pf.readUInt32LE(0) === 0x44454546 && allZero(pf.subarray(4, 32)),
      `[forged] relay-owned 32 B FEED with magic 0 and every other byte 0xa5: want FEED = magic + zero price / conf / publishSlot; got ${r.err}, feed[4..32) ${pf ? hex(pf.subarray(4, 32)) : "-"}`);
  }

  // =============================== MDC L2373: Push's confidence bound floor(p * maxConfBps / 1e4) (mode-0 relay)
  for (const [id, conf, want] of [["EX.push-conf-bound-floor-refuses", 500_001n, "0:Custom(965)"], ["EX.push-conf-at-floor-bound", 500_000n, "ok"]] as const) {
    const r = await frozen(async () => { const ck = await clockNow(); await writeSrc(100_000_001n, ck.slot, ck.ts, conf); return sim([pushIx(RP, { cfg: C0.publicKey, feed: F0.publicKey, source: SRC })], [F0.publicKey]); });
    const fd = r.post[0] ? parseFeed(r.post[0]) : null;
    const ok = r.err === want && (want !== "ok" || (!!fd && fd.price === 100_000_001n && fd.conf === conf));
    check(id, ok, `${want === "ok" ? "control: " : "separates L2373MDC1: "}maxConfBps 50, source 100000001 conf ${conf} (floor bound 500000, ceiling 500001): want ${want === "ok" ? "accepted, FEED price written" : "wideConf 965"}; got ${r.err}${fd ? `, FEED price ${fd.price} conf ${fd.conf}` : ""}`);
  }

  // =============================== GRD L2506: Crank's checkCfg (owner, size, magic, version)
  // (a) a real state: a 352 B account owned by the relay that was never initialised. The head refuses at checkCfg (invalidMagic 100); without
  //     the check the crank reads its zero bytes as a cfg and refuses later with a different error (sourceType 0: notPinnable 981).
  {
    const U = Keypair.generate(), [PU] = deriveRelayPda(RP, U.publicKey);
    await send([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: U.publicKey, lamports: cRent, space: RELAY_CFG_SIZE, programId: RP })], [U]);
    const ck = await clockNow(); await writeSrc(100_000_000n, ck.slot, ck.ts);
    const r = await sim([crankIx(RP, { cfg: U.publicKey, market: M.publicKey, source: SRC, relayPda: PU, percolator: P })], [U.publicKey]);
    check("EX.crank-uninitialised-cfg", r.err === "0:Custom(100)" && !cpiInto(r.logs, P),
      `separates L2506GRD1: Crank with a relay-owned 352 B account never initialised as the cfg: want invalidMagic 100 at checkCfg, no Core call; got ${r.err} | ${tail(r.logs)}`);
  }
  // (b) [forged]: a cfg owned by a third-party program (noop.so; surfnet_setAccount stands in for that program writing its own account), a byte copy
  //     of a valid mode-1 cfg bound to a Core market whose oracleAuth is the relay PDA of that account. The head refuses (IllegalOwner); without
  //     checkCfg every later check passes and the relay signs UpdateOracle with its PDA for a cfg it does not own.
  {
    const K = Keypair.generate().publicKey, [PK, BK] = deriveRelayPda(RP, K), M2 = Keypair.generate();
    await send([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: M2.publicKey, lamports: mRent, space: MARKET_SIZE, programId: P }),
      createMarket(P, { dex: DEX, market: M2.publicKey, mint: MINT, oracleAuth: PK, params: mktParams as any })], [M2]);
    const kd = Buffer.from(cTpl); M2.publicKey.toBuffer().copy(kd, CF.market);
    kd.writeBigUInt64LE((await acct(M2.publicKey)).data.readBigUInt64LE(MK.marketId), CF.marketId); kd[CF.pdaBump] = BK;
    await setAcct(K, kd, NOOP, cRent);
    const ck = await clockNow(); await writeSrc(100_000_000n, ck.slot, ck.ts);
    const r = await sim([crankIx(RP, { cfg: K, market: M2.publicKey, source: SRC, relayPda: PK, percolator: P })], [K, M2.publicKey]);
    check("EX.forged.crank-foreign-owned-cfg", r.err === "0:IllegalOwner" && !cpiInto(r.logs, P) && events(r.logs).length === 0,
      `[forged] separates L2506GRD1: Crank with a cfg owned by noop.so (valid mode-1 bytes, market oracleAuth = PDA of that cfg): want IllegalOwner, no Core call, no event; got ${r.err}, Core cpi ${cpiInto(r.logs, P)} | ${tail(r.logs)}`);
  }

  // =============================== crank math (MDC L2444 L2460 L2471 L2534, MUL L2552 L2556 L2576) at a frozen clock
  const ix = crankIx(RP, { cfg: C.publicKey, market: M.publicKey, source: SRC, relayPda: PDA, percolator: P });
  async function runRow(r: XRow) {
    let res: Awaited<ReturnType<typeof sim>> | null = null, slot = 0n, thrown = "";
    const c = { ...BASE_CFG, ...r.cfg } as Cfg, m0 = { ...BASE_MKT, ...r.mkt }, rawP = r.rawP ?? m0.markPrice, conf = r.conf ?? (rawP * 4n) / 10_000n;
    let mk: Mkt | null = null;
    try {
      await frozen(async () => {
        if (r.travel) { const cur = (await clockNow()).slot; if (cur < 1_000_000n) await rpc("surfnet_timeTravel", [{ absoluteSlot: 1_000_000 }]); }
        const ck = await clockNow(); slot = ck.slot; mk = { ...m0, lastSlot: slot - (r.dt ?? 10n) } as Mkt;
        await writeSrc(rawP, ck.slot, ck.ts, conf);
        const m = Buffer.from(mTpl);
        for (const f of ["markPrice", "lastSlot", "maxStal", "maxMove", "oiL", "oiS", "rL", "rS", "fundingCfg", "prem"] as const) m.writeBigUInt64LE((mk as any)[f], MK[f]);
        const cb = Buffer.from(cTpl);
        for (const f of ["alpha", "maxDev", "ewma", "mult", "minFundDt", "crankCount", "cumFund", "carry"] as const) cb.writeBigUInt64LE(c[f], CF[f]);
        cb[CF.carrySign] = c.carrySign; cb.writeUInt32LE(Number(c.tag), CF.tag);
        await setAcct(M.publicKey, m, P, mA.lamports); await setAcct(C.publicKey, cb, RP, cA.lamports);
        res = await sim([ix], [C.publicKey, M.publicKey]);
      });
    } catch (e: any) { thrown = String(e?.message ?? e).slice(0, 200); }
    if (!res || !mk) return check(r.id, false, `${r.why}: ${thrown || "no simulation"}`);
    const R = res as Awaited<ReturnType<typeof sim>>, K = mk as Mkt;
    const h = crankX(c, K, rawP, conf, MAX_CONF_BPS, slot);
    // the head mirror here == the cm suite's mirror whenever the confidence passes; each target mutant must differ (row design)
    const same = h.kind === "fail" || show(h) === show(cmMirror(c, K, rawP, slot));
    const sep = r.targets.filter((t) => show(crankX(c, K, rawP, conf, MAX_CONF_BPS, slot, t)) !== show(h));
    const design = h.kind === r.want && same && sep.length === r.targets.length;
    const cpi = cpiInto(R.logs, P), ev = events(R.logs);
    const cp = R.post[0] ? parseRelayCfg(R.post[0]) : null, mp = R.post[1];
    let ok = false;
    if (h.kind === "fail") ok = R.err === "0:Custom(965)" && h.why === "wideConf 965" && !cpi && ev.length === 0;
    else if (R.err === "ok" && cp && mp && ev.length === 1) {
      const e = ev[0];
      if (h.kind === "hold") ok = e[0] === 127n && !cpi && e[1] === h.target && e[2] === h.dt && e[3] === h.need && e[4] === h.fundK && cp.ewmaPrice === h.ewma && BigInt(cp.ewmaTag) === h.tag
        && cp.crankCount === c.crankCount && cp.fundCarry === c.carry && cp.carrySign === c.carrySign && cp.cumFundK === c.cumFund
        && mp.readBigUInt64LE(MK.markPrice) === K.markPrice && mp.readBigUInt64LE(MK.lastSlot) === K.lastSlot;
      if (h.kind === "crank") ok = e[0] === 123n && cpi && e[1] === h.np && e[2] === BigInt(h.fundSign) && e[3] === h.fundK && e[4] === h.cnt && cp.ewmaPrice === h.ewma && BigInt(cp.ewmaTag) === h.tag
        && cp.crankCount === h.cnt && cp.fundCarry === h.carry && cp.carrySign === h.carrySign && cp.cumFundK === h.cumFund
        && mp.readBigUInt64LE(MK.markPrice) === h.np && mp.readBigUInt64LE(MK.lastSlot) === slot;
    }
    const got = R.err !== "ok" ? `error ${R.err}` : !cp || !mp ? "no post-state"
      : `${ev.length === 1 ? (ev[0][0] === 123n ? "crank" : "hold") : `${ev.length} events`} [${ev[0]?.slice(1).join(",")}] cpi ${cpi} cfg ewma ${cp.ewmaPrice} tag ${cp.ewmaTag} cnt ${cp.crankCount} carry ${cp.fundCarry} sign ${cp.carrySign} cum ${cp.cumFundK} | mark ${mp.readBigUInt64LE(MK.markPrice)} last ${mp.readBigUInt64LE(MK.lastSlot)}`;
    return check(r.id, ok && design, `${r.why}${r.targets.length ? ` (separates ${r.targets.join(" ")})` : ""} @slot ${slot}: want ${show(h)}${design ? "" : ` (ROW DESIGN: head ${h.kind} vs want ${r.want}, cm-mirror ${same ? "==" : "!="}, separated ${sep.join(" ") || "-"})`}; got ${got}${ok ? "" : " | " + tail(R.logs)}`);
  }
  for (const r of XROWS.filter((x) => !x.travel)) await runRow(r);

  // =============================== SHF L2698: RegisterSource zeroes the new root entry before writing it ([forged] dirty entry beyond count)
  // Unreachable on a cluster: the root is created zeroed, entries are written only at index `count` and `count` only grows (retire keeps the
  // entry). The dirty entry is surfnet_setAccount; the root is restored after the row.
  {
    const rd = Buffer.from((await acct(ROOT)).data), lam = (await acct(ROOT)).lamports, cnt = Number(rd.readBigUInt64LE(8)), e = ENT + cnt * ENT_SIZE;
    const dirty = Buffer.from(rd); dirty.fill(0xa5, e, e + ENT_SIZE);
    const ck = await clockNow(); await writeSrcAt(SRC2, FEED_ID2, 2_000_000_000n, 800_000n, ck.slot, ck.ts);
    let r: Awaited<ReturnType<typeof sim>> | null = null, thrown = "";
    try { await setAcct(ROOT, dirty, RP, lam); r = await sim([registerSource(RP, { registrar: registrar.publicKey, source: SRC2, sourceType: SOURCE_PYTH_V2, shard: SHARD, bump: SRC2_BUMP })], [ROOT]); }
    catch (x: any) { thrown = String(x?.message ?? x).slice(0, 200); }
    finally { await setAcct(ROOT, rd, RP, lam); }
    const pe = r?.post[0] ? r.post[0].subarray(e, e + ENT_SIZE) : null;
    const ok = !!r && r.err === "ok" && !!pe && new PublicKey(pe.subarray(0, 32)).equals(SRC2) && pe[160] === SOURCE_PYTH_V2 && pe[161] === 1 && allZero(pe.subarray(96, 160)) && allZero(pe.subarray(164, 168));
    check("EX.forged.register-dirty-entry-zeroed", ok,
      `[forged] separates L2698SHF1: root entry ${cnt} (beyond count) filled with 0xa5, RegisterSource of a second Pyth push source: want accepted and the bytes a Pyth entry does not write (ctl1, ctl2 96..159, pad 164..167) zero; got ${r ? r.err : thrown}${pe ? ", entry[96..168) " + hex(pe.subarray(96, 168)) : ""}`);
  }

  for (const r of XROWS.filter((x) => x.travel)) await runRow(r);
}

main().then(() => {
  const bad = rows.filter((r) => !r.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(rows, null, 1));
  console.log(`\nFEEDRELAY E2E: ${rows.length - bad} ok / ${bad} failed`);
  process.exit(bad ? 1 : 0);
}).catch(async (e) => {
  try { await rpc("surfnet_resumeClock", []); } catch { /* best effort */ }
  const bad = rows.filter((r) => !r.ok).length;
  console.log(`fatal: ${String(e?.stack ?? e).slice(0, 600)}`);
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(rows, null, 1));
  console.log(`\nFEEDRELAY E2E: ${rows.length - bad} ok / ${bad + 1} failed (fatal)`);
  process.exit(1);
});
