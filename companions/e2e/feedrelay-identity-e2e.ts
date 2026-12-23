/**
 * FeedRelay `id` suite (checklist item 4): fast negative rows that pin every identity / account / parameter guard of the relay
 * (Companions/FeedRelay.lean) to the EXACT error the head build returns, so a mutant that drops or flips the guard fails the row
 * (it lands, or fails later with another error). One simnet session, one world, then forged-account / wrong-input rows.
 *
 * Rows are simulated (simulateTransaction, sigVerify off, nothing committed) unless they build the world; each asserts
 * `<ix index>:Custom(n)` or `<ix index>:<InstructionError name>` or `ok`. Row names:
 *   ID.<what>         an input any caller can send (own keypairs, accounts owned by the caller's own program, wrong flags / data)
 *   ID.forged.<what>  needs program-owned state no instruction of this build writes (surfnet_setAccount): defence-in-depth guards
 * Env: SOLANA_RPC_URL, V2_MANIFEST, FEED_RELAY_ID, FEED_RELAY_SO (optional: ELF hash row), HOME (funder = upgrade authority), OUT_JSON.
 * Prints `ok   <row>` / `FAIL <row>` and ends with `FEEDRELAY E2E: N ok / M failed` (` (fatal)` when the world could not be built).
 */
import fs from "node:fs";
import crypto from "node:crypto";
import {
  ComputeBudgetProgram, Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, TransactionMessage,
  VersionedTransaction, sendAndConfirmTransaction,
} from "@solana/web3.js";
import { createMarket, startWindDown } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { MARKET_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { PYTH_FEED_IDS } from "../../work/percolator-cli-local/src/lean/pyth.js";
import { MOCK_PYTH, mockPythBytes, clusterClock } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import {
  RELAY_CFG_SIZE, FEED_SIZE, RERR, OERR, SOURCE_PYTH_V2, SOURCE_CHAINLINK, SOURCE_SWITCHBOARD, ROOT_SIZE, ROOT_MAX, RELAY_VERSION,
  initRelay, push, setHalt, crank, deriveRelayPda, parseRelayCfg, parseFeed, initRoot, registerSource, retireSource, parseRelayRoot,
  deriveRelayRoot, derivePushFeed, programDataOf,
} from "../client/feedrelay.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const RP = new PublicKey(process.env.FEED_RELAY_ID!);
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const LOADER = new PublicKey("BPFLoaderUpgradeab1e11111111111111111111111");
const PERR_INVALID_MAGIC = 100, PERR_INVALID_INSTRUCTION = 123;   // Percolator/Layout.lean PErr
const [ROOT] = deriveRelayRoot(RP);

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); return ok; };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))!;
const rentCache = new Map<number, number>();
const rent = async (n: number) => { if (!rentCache.has(n)) rentCache.set(n, await conn.getMinimumBalanceForRentExemption(n)); return rentCache.get(n)!; };
const meta = (ix: TransactionInstruction, i: number, m: { s?: boolean; w?: boolean }) => {
  const k = { ...ix.keys[i] }; if (m.s !== undefined) k.isSigner = m.s; if (m.w !== undefined) k.isWritable = m.w;
  return new TransactionInstruction({ programId: ix.programId, data: ix.data, keys: ix.keys.map((x, j) => (j === i ? k : x)) });
};
const withKey = (ix: TransactionInstruction, i: number, pubkey: PublicKey) =>
  new TransactionInstruction({ programId: ix.programId, data: ix.data, keys: ix.keys.map((x, j) => (j === i ? { ...x, pubkey } : x)) });
const withData = (ix: TransactionInstruction, data: Buffer) => new TransactionInstruction({ programId: ix.programId, keys: ix.keys, data });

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
async function sim(ixs: TransactionInstruction[], payer: PublicKey = funder.publicKey, addresses: PublicKey[] = []) {
  const { blockhash } = await conn.getLatestBlockhash("confirmed");
  const tx = new VersionedTransaction(new TransactionMessage({ payerKey: payer, recentBlockhash: blockhash, instructions: ixs }).compileToLegacyMessage());
  const r = await conn.simulateTransaction(tx, { sigVerify: false, replaceRecentBlockhash: true, commitment: "confirmed",
    ...(addresses.length ? { accounts: { encoding: "base64" as const, addresses: addresses.map((a) => a.toBase58()) } } : {}) });
  const post = (r.value.accounts ?? []).map((a: any) => (a ? { owner: new PublicKey(a.owner), data: Buffer.from(a.data[0], "base64"), lamports: a.lamports } : null));
  return { err: norm(r.value.err), logs: r.value.logs ?? [], post };
}
/** simulate `ixs` and require the exact outcome of the relay instruction (index `at`, default the last one);
 *  `noCpi`: the relay must refuse (or hold) without invoking that program (the guard runs before the Core call). */
async function expectSim(id: string, ixs: TransactionInstruction[], want: number | string, why: string, o: { payer?: PublicKey; at?: number; noCpi?: PublicKey } = {}) {
  const at = o.at ?? ixs.length - 1;
  const w = want === "ok" ? "ok" : `${at}:${typeof want === "number" ? `Custom(${want})` : want}`;
  try {
    const r = await sim(ixs, o.payer);
    const cpi = o.noCpi ? r.logs.some((l) => l.startsWith(`Program ${o.noCpi!.toBase58()} invoke [2]`)) : false;
    return check(id, r.err === w && !cpi, `${why}: ${r.err} (want ${w})${o.noCpi ? `, Core ${cpi ? "INVOKED" : "not invoked"}` : ""}${r.err === w ? "" : " | " + r.logs.filter((l) => /failed|error|consumed/i.test(l)).slice(-2).join(" | ")}`);
  } catch (e: any) { return check(id, false, `${why}: simulation threw ${String(e?.message ?? e).slice(0, 200)}`); }
}
async function setAcct(k: PublicKey, data: Buffer, owner: PublicKey, lamports = 50_000_000) {
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
    params: [k.toBase58(), { lamports, data: data.toString("hex"), owner: owner.toBase58(), executable: false }] }) });
  const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`);
}
/** run `f` with account `k` temporarily replaced, then restore its exact owner, lamports and bytes. */
async function withPatched(k: PublicKey, patch: (b: Buffer) => { data: Buffer; owner?: PublicKey }, f: () => Promise<unknown>) {
  const a = await acct(k); const orig = Buffer.from(a.data);
  const p = patch(Buffer.from(orig));
  await setAcct(k, p.data, p.owner ?? a.owner, a.lamports);
  try { await f(); } finally { await setAcct(k, orig, a.owner, a.lamports); }
}
const fresh = () => Keypair.generate().publicKey;

// ------------------------------------------------------------------ sources (mock Pyth push-oracle PDAs, written with surfnet_setAccount)
const FEED_ID = Buffer.from(PYTH_FEED_IDS.BTC, "hex"), ETH_ID = Buffer.from(PYTH_FEED_IDS.ETH, "hex"), ZERO32 = Buffer.alloc(32);
const MOCK_PUSH = fresh(), MOCK_SB = fresh(), MOCK_CL = fresh();
const registrar = Keypair.generate(), guardian = Keypair.generate(), stranger = Keypair.generate();
type Src = { publicKey: PublicKey; shard: number; bump: number; idx: number };
let nextShard = 1;
const newSrc = (fid: Buffer = FEED_ID): Src => { const shard = nextShard++; const [k, bump] = derivePushFeed(MOCK_PUSH, shard, fid); return { publicKey: k, shard, bump, idx: -1 }; };
async function pythData(o: { priceE6?: bigint; confE6?: bigint; feedId?: Buffer; size?: number } = {}) {
  const { slot, unixTs } = await clusterClock(conn); const priceE6 = o.priceE6 ?? 100_000_000n;
  const b = mockPythBytes({ authority: funder.publicKey, feedId: (o.feedId ?? FEED_ID).toString("hex"), priceE6, confE6: o.confE6 ?? (priceE6 * 4n) / 10_000n, publishTime: unixTs, postedSlot: slot - 1n });
  const size = o.size ?? 200; return size <= b.length ? Buffer.from(b.subarray(0, size)) : Buffer.concat([b, Buffer.alloc(size - b.length)]);
}
async function writeSrc(k: PublicKey, o: { priceE6?: bigint; confE6?: bigint; feedId?: Buffer; size?: number; owner?: PublicKey; patch?: (b: Buffer) => void } = {}) {
  const b = await pythData(o); o.patch?.(b); await setAcct(k, b, o.owner ?? MOCK_PYTH);
}
const regIx = (s: { publicKey: PublicKey; shard?: number; bump?: number }, o: { sourceType?: number; root?: PublicKey } = {}) =>
  registerSource(RP, { registrar: registrar.publicKey, source: s.publicKey, sourceType: o.sourceType ?? SOURCE_PYTH_V2, shard: s.shard, bump: s.bump, root: o.root });
const rootData = async () => Buffer.from((await acct(ROOT)).data);
const rootCount = async () => parseRelayRoot(await rootData()).count;
async function register(id: string, s: Src, why: string) {
  const c0 = await rootCount();
  let err = ""; try { await send([regIx(s)], [registrar]); } catch (e: any) { err = String(e?.message ?? e).slice(0, 160); }
  const r = parseRelayRoot(await rootData()); const e = r.entries[c0];
  const ok = !err && r.count === c0 + 1 && !!e && e.feedAccount.equals(s.publicKey) && e.feedOwner.equals(MOCK_PYTH) && e.feedType === SOURCE_PYTH_V2 && e.status === 1 && Buffer.from(e.feedId).equals(FEED_ID) && e.shard === s.shard;
  s.idx = c0;
  if (!check(id, ok, `${why}: ${err ? "REFUSED " + err : `entry ${c0} = source, owner MOCK_PYTH, Pyth, live, feed id BTC, shard ${s.shard}`}`)) throw new Error(`world: ${id}`);
}

// ------------------------------------------------------------------ relay builders
const SRC_AGE = 60n;
type RelayOpts = { sourceType?: number; mode?: 0 | 1; maxSourceAge?: bigint; maxConfBps?: bigint; feedId?: Buffer | null; pdaBump?: number;
  ewmaAlphaBps?: bigint; ewmaMaxDevBps?: bigint; multBps?: bigint; minFundDt?: bigint; rootIdx?: number; src?: PublicKey; guardianKey?: PublicKey };
const relayIx = (cfg: PublicKey, slot4: PublicKey, src: Src, o: RelayOpts = {}) => initRelay(RP, { cfg, percolator: P, source: o.src ?? src.publicKey, guardian: o.guardianKey ?? guardian.publicKey, feedOrMarket: slot4,
  params: { sourceType: o.sourceType ?? SOURCE_PYTH_V2, mode: o.mode ?? 0, maxSourceAge: o.maxSourceAge ?? SRC_AGE, maxConfBps: o.maxConfBps ?? 50n,
    feedId: o.feedId === null ? undefined : (o.feedId ?? FEED_ID), pdaBump: o.pdaBump, ewmaAlphaBps: o.ewmaAlphaBps, ewmaMaxDevBps: o.ewmaMaxDevBps,
    multBps: o.multBps, minFundDt: o.minFundDt, rootIdx: o.rootIdx ?? src.idx } });
const createIx = async (k: PublicKey, owner: PublicKey, size: number) => SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: k, lamports: await rent(size), space: size, programId: owner });
/** mode 0: [create cfg, create FEED, InitRelay] with fresh keys (simulated: the keys need not sign for real). */
const mode0Ixs = async (src: Src, o: RelayOpts = {}) => { const cfg = fresh(), feed = fresh(); return [await createIx(cfg, RP, RELAY_CFG_SIZE), await createIx(feed, RP, FEED_SIZE), relayIx(cfg, feed, src, o)]; };
const MARKET_PARAMS = { initPrice: 100_000_000n, imBps: 500n, mmBps: 250n, liqFeeBps: 50n, tradeFeeBps: 0n, maxMoveBps: 5n, maxOi: 10_000_000_000n, maxStaleness: 600n, minMm: 1000n };
async function newMarket(oracleAuth: PublicKey, o: { maxMoveBps?: bigint; maxStaleness?: bigint } = {}) {
  const mkt = Keypair.generate();
  await send([await createIx(mkt.publicKey, P, MARKET_SIZE), createMarket(P, { dex: DEX, market: mkt.publicKey, mint: MINT, oracleAuth, params: { ...MARKET_PARAMS, ...o } })], [mkt]);
  return mkt.publicKey;
}
// Market layout (percolator-cli constants.ts MarketOff): magic@0 status@4 marketId@8 oracleAuth@48 maxStaleness@112 maxMoveBps@160, size 464
const MK = { status: 4, marketId: 8, oracleAuth: 48, maxMoveBps: 160 };

async function main() {
  console.log(`feedrelay id e2e: RPC ${RPC} core ${P.toBase58()} relay ${RP.toBase58()} root ${ROOT.toBase58()}`);
  await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: stranger.publicKey, lamports: 200_000_000 }),
    SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: registrar.publicKey, lamports: 50_000_000 }),
    SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: guardian.publicKey, lamports: 50_000_000 })]);
  if (process.env.FEED_RELAY_SO) {
    const file = fs.readFileSync(process.env.FEED_RELAY_SO), want = crypto.createHash("sha256").update(file).digest("hex");
    const pdd = (await acct(programDataOf(RP))).data;
    const got = crypto.createHash("sha256").update(pdd.subarray(45, 45 + file.length)).digest("hex");
    check("ID.relay-elf-hash", got === want, `relay ELF under test sha256 ${want.slice(0, 16)}… (${file.length} B); on-chain programdata ${got === want ? "==" : "!= " + got.slice(0, 16)}`);
  }

  // =============================== InitRoot: THE root at a PRE-FUNDED address (Allocate call, then Assign + write call)
  const rootIx = (o: Partial<Parameters<typeof initRoot>[1]> = {}) => initRoot(RP, { authority: funder.publicKey, registrar: registrar.publicKey, pythPushProg: MOCK_PUSH, ownerPyth: MOCK_PYTH, ownerChainlink: MOCK_CL, ownerSwitchboard: MOCK_SB, ...o });
  // the FRESH root path (one CreateAccount CPI), simulated so the live root below can take the pre-funded path for real
  {
    const r = await sim([rootIx()], funder.publicKey, [ROOT]); const a = r.post[0];
    const rt = a && a.owner.equals(RP) && a.data.length === ROOT_SIZE && a.data.readUInt32LE(0) === 0x54525246 ? parseRelayRoot(a.data) : null;
    check("ID.root-fresh-path", r.err === "ok" && !!rt && a!.lamports === 70_824_960 && rt.count === 0 && rt.version === 1 && rt.bump === deriveRelayRoot(RP)[1] && rt.registrar.equals(registrar.publicKey) && rt.pythPushProg.equals(MOCK_PUSH) && rt.ownerPyth.equals(MOCK_PYTH),
      `InitRoot on the fresh root address (simulated): ${r.err}; post-state owner ${a?.owner.toBase58().slice(0, 8)}…, ${a?.data.length} B, ${a?.lamports} lamports (ROOT_RENT 70824960), header ${rt ? "written" : "MISSING"}`);
  }
  // a pre-funded root address that already holds data (unreachable: only the relay can sign for the PDA) -- Assign path length pin
  let forgedPre = true;
  try { await setAcct(ROOT, Buffer.alloc(100), SystemProgram.programId, 80_000_000); } catch { forgedPre = false; }
  if (forgedPre) await expectSim("ID.forged.root-prefunded-wrong-length", [rootIx()], RERR.badRoot, "InitRoot on a pre-funded root address holding 100 data bytes (Assign path needs exactly RootOff.size)");
  // the reachable pre-funded state: lamports only (anyone may transfer to the PDA before InitRoot)
  if (forgedPre) await setAcct(ROOT, Buffer.alloc(0), SystemProgram.programId, 80_000_000);
  else await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: ROOT, lamports: 80_000_000 })]);
  {
    let e1 = ""; try { await send([rootIx()]); } catch (e: any) { e1 = String(e?.message ?? e).slice(0, 200); }
    const a1 = await conn.getAccountInfo(ROOT, "confirmed");
    if (!check("ID.root-prefunded-allocate", !e1 && !!a1 && a1.owner.equals(SystemProgram.programId) && a1.data.length === ROOT_SIZE,
      `InitRoot call 1 on a pre-funded root (80M lamports, no data): ${e1 || `Allocate -> owner ${a1?.owner.toBase58().slice(0, 8)}…, ${a1?.data.length} B`}`)) throw new Error("world: root allocate");
    let e2 = ""; try { await send([rootIx()]); } catch (e: any) { e2 = String(e?.message ?? e).slice(0, 200); }
    const a2 = await conn.getAccountInfo(ROOT, "confirmed");
    const rt = a2 && a2.owner.equals(RP) && a2.data.length === ROOT_SIZE && a2.data.readUInt32LE(0) === 0x54525246 ? parseRelayRoot(a2.data as Buffer) : null;
    if (!check("ID.root-prefunded-assign-init", !e2 && !!rt && rt.count === 0 && rt.version === 1 && rt.bump === deriveRelayRoot(RP)[1] && rt.registrar.equals(registrar.publicKey) && rt.pythPushProg.equals(MOCK_PUSH) && rt.ownerPyth.equals(MOCK_PYTH) && rt.ownerChainlink.equals(MOCK_CL) && rt.ownerSwitchboard.equals(MOCK_SB),
      `InitRoot call 2: ${e2 || "Assign to the relay + header written (version 1, canonical bump, registrar, push program, per-type owners, 0 entries)"}`)) throw new Error("world: root init");
  }
  // ---- InitRoot guards on the live root (a mutant that lets the call past its guard meets AccountAlreadyInitialized, never the head's code)
  await expectSim("ID.root-stranger-authority", [rootIx({ authority: stranger.publicKey, registrar: stranger.publicKey })], RERR.notUpgradeAuth, "InitRoot signed by a stranger as the upgrade authority");
  await expectSim("ID.root-authority-not-signer", [meta(rootIx(), 1, { s: false })], RERR.notUpgradeAuth, "InitRoot naming the real upgrade authority without its signature (fee payer: stranger)", { payer: stranger.publicKey });
  {
    const pdF = fresh(), progF = fresh(), pd = Buffer.alloc(45); pd.writeUInt32LE(3, 0); pd.writeBigUInt64LE(1n, 4); pd[12] = 1; funder.publicKey.toBuffer().copy(pd, 13);
    const pa = Buffer.alloc(36); pa.writeUInt32LE(2, 0); pdF.toBuffer().copy(pa, 4);
    await setAcct(pdF, pd, LOADER); await setAcct(progF, pa, LOADER);
    await expectSim("ID.root-foreign-program-account", [withKey(withKey(rootIx(), 3, progF), 4, pdF)], RERR.notUpgradeAuth,
      "InitRoot with another loader-owned Program account (-> a ProgramData whose authority is the signer) instead of this program");
    await expectSim("ID.root-foreign-programdata", [withKey(rootIx(), 4, pdF)], RERR.notUpgradeAuth,
      "InitRoot with this program but a different loader-owned ProgramData naming the signer as authority");
  }
  await expectSim("ID.root-zero-registrar", [rootIx({ registrar: PublicKey.default })], RERR.badParams, "InitRoot by the upgrade authority with a zero registrar");
  await expectSim("ID.root-not-the-pda", [rootIx({ root: fresh() })], RERR.badRoot, "InitRoot on an address that is not PDA[\"frrt\"]");
  await expectSim("ID.root-readonly", [meta(rootIx(), 0, { w: false })], "InvalidAccountData", "InitRoot with the root passed read-only");
  await expectSim("ID.root-twice", [rootIx()], "AccountAlreadyInitialized", "InitRoot on the live root (root is final)");

  // =============================== RegisterSource
  const src0 = newSrc(), src1 = newSrc(), src2 = newSrc(), src3 = newSrc(), src4 = newSrc();
  await writeSrc(src0.publicKey); await writeSrc(src1.publicKey, { size: 133 }); for (const s of [src2, src3, src4]) await writeSrc(s.publicKey);
  {
    const s = newSrc(); await writeSrc(s.publicKey);
    await expectSim("ID.reg-ix-too-short", [withData(regIx(s), regIx(s).data.subarray(0, 4))], "InvalidInstructionData", "RegisterSource with 4 data bytes (bump missing)");
    await expectSim("ID.reg-root-readonly", [meta(regIx(s), 0, { w: false })], "InvalidAccountData", "RegisterSource with the root read-only");
    await expectSim("ID.reg-registrar-not-signer", [meta(regIx(s), 1, { s: false })], RERR.notRegistrar, "RegisterSource naming the registrar without its signature");
    await expectSim("ID.reg-unknown-type", [regIx(s, { sourceType: 4 })], RERR.badParams, "RegisterSource with source type 4");
    await expectSim("ID.reg-type-0", [regIx(s, { sourceType: 0 })], RERR.badParams, "RegisterSource with source type 0 (Custom FEED)");
  }
  {
    const cl = fresh(), b = Buffer.alloc(248); b.writeBigUInt64LE(0x754981804245B360n, 0); b.writeUInt8(2, 8); fresh().toBuffer().copy(b, 10); fresh().toBuffer().copy(b, 74);
    await setAcct(cl, b, MOCK_CL);
    await expectSim("ID.reg-chainlink", [regIx({ publicKey: cl }, { sourceType: SOURCE_CHAINLINK })], RERR.notPinnable, "RegisterSource of a Chainlink-format account owned by the root's Chainlink owner");
    const sb = fresh(), d = Buffer.alloc(2392); d.writeBigUInt64LE(0x28DBD70AC46C1BC4n, 0); fresh().toBuffer().copy(d, 2056); crypto.randomBytes(32).copy(d, 2120);
    await setAcct(sb, d, MOCK_SB);
    await expectSim("ID.reg-switchboard", [regIx({ publicKey: sb }, { sourceType: SOURCE_SWITCHBOARD })], RERR.notPinnable, "RegisterSource of a Switchboard-format account owned by the root's Switchboard owner");
  }
  { const s = newSrc(); await writeSrc(s.publicKey, { owner: MOCK_SB });
    await expectSim("ID.reg-wrong-owner", [regIx(s)], RERR.badRoot, "RegisterSource (Pyth) of a push-oracle PDA account owned by another program"); }
  { const s = newSrc(); await writeSrc(s.publicKey, { size: 100 });
    await expectSim("ID.reg-short-account", [regIx(s)], RERR.badRoot, "RegisterSource of a push-oracle PDA holding 100 bytes (< PriceUpdateV2 133)"); }
  { const s = newSrc(); await writeSrc(s.publicKey, { patch: (b) => b.writeBigUInt64LE(0x1111111111111111n, 0) });
    await expectSim("ID.reg-bad-discriminator", [regIx(s)], RERR.badRoot, "RegisterSource of a push-oracle PDA with a foreign account discriminator"); }
  { const s = newSrc(); await writeSrc(s.publicKey, { patch: (b) => { b[40] = 0; } });
    await expectSim("ID.reg-partial-verification", [regIx(s)], RERR.badRoot, "RegisterSource of a partially verified PriceUpdateV2 (verification level 0)"); }
  { const s = newSrc(ZERO32); await writeSrc(s.publicKey, { feedId: ZERO32 });
    await expectSim("ID.reg-zero-feed-id", [regIx(s)], RERR.badRoot, "RegisterSource of the push-oracle PDA of feed id 0 carrying feed id 0"); }
  { const kp = fresh(); await writeSrc(kp);
    await expectSim("ID.reg-keypair-pyth", [regIx({ publicKey: kp, shard: 0, bump: 255 })], RERR.notPushFeed, "RegisterSource of a keypair PriceUpdateV2 (right owner and feed id, not the push PDA)"); }
  await register("ID.register-src0", src0, "registrar registers a push-oracle PDA source (200 B)");
  await register("ID.register-133-byte-source", src1, "registrar registers a push-oracle PDA source of exactly 133 bytes (PriceUpdateV2 minimum)");
  for (const [n, s] of [["2", src2], ["3", src3], ["4", src4]] as const) await register(`ID.register-src${n}`, s, `registrar registers source ${n}`);
  await expectSim("ID.reg-duplicate-entry1", [regIx(src1)], RERR.badRoot, `RegisterSource of the source already at entry ${src1.idx}`);
  await expectSim("ID.reg-duplicate-entry4", [regIx(src4)], RERR.badRoot, `RegisterSource of the source already at entry ${src4.idx}`);
  {
    // a root whose push program is zero (Pyth push feeds disabled at InitRoot): the push-PDA check must not run against the zero key
    const g = await rootData(); ZERO32.copy(g, 48); const fr = fresh(); await setAcct(fr, g, RP, (await acct(ROOT)).lamports);
    const sh = Buffer.alloc(2); sh.writeUInt16LE(7, 0); const [k, bump] = PublicKey.findProgramAddressSync([sh, FEED_ID], SystemProgram.programId);
    await writeSrc(k);
    await expectSim("ID.forged.reg-push-program-zero", [regIx({ publicKey: k, shard: 7, bump }, { root: fr })], RERR.notPushFeed,
      "RegisterSource on a root with zero push program, source = PDA[shard, feed id] of the zero key");
  }

  // =============================== InitRelay (mode 0)
  const R0 = { cfg: Keypair.generate(), feed: Keypair.generate() }, R1 = { cfg: Keypair.generate(), feed: Keypair.generate() }, R3 = { cfg: Keypair.generate(), feed: Keypair.generate() };
  for (const [nm, R, s] of [["R0", R0, src0], ["R1", R1, src1], ["R3", R3, src3]] as const) {
    let err = ""; try { await send([await createIx(R.cfg.publicKey, RP, RELAY_CFG_SIZE), await createIx(R.feed.publicKey, RP, FEED_SIZE), relayIx(R.cfg.publicKey, R.feed.publicKey, s)], [R.cfg, R.feed]); } catch (e: any) { err = String(e?.message ?? e).slice(0, 200); }
    const c = err ? null : parseRelayCfg((await acct(R.cfg.publicKey)).data as Buffer);
    if (!check(`ID.relay-init-${nm}`, !!c && c.version === RELAY_VERSION && c.rootIdx === s.idx && c.sourceAccount.equals(s.publicKey) && c.feed.equals(R.feed.publicKey) && c.guardian.equals(guardian.publicKey) && Buffer.from(c.sourceFeedId).equals(FEED_ID),
      `InitRelay mode 0 on entry ${s.idx}: ${err || "cfg v3, source, feed id, FEED, guardian pinned"}`)) throw new Error("world: relay init");
  }
  await expectSim("ID.init-boundaries-land", await mode0Ixs(src0, { maxSourceAge: 1n, maxConfBps: 10_000n, ewmaAlphaBps: 10_000n, ewmaMaxDevBps: 10_000n, multBps: 1_000_000n, minFundDt: 7200n }), "ok",
    "InitRelay at every inclusive bound: maxSourceAge 1, maxConfBps 10000, alpha 10000, maxDev 10000, mult 1000000, minFundDt 7200");
  await expectSim("ID.init-max-source-age-lands", await mode0Ixs(src0, { maxSourceAge: 9_000n }), "ok", "InitRelay with maxSourceAge = MAX_ORACLE_STALENESS 9000");
  for (const [nm, o] of [["age-0", { maxSourceAge: 0n }], ["age-9001", { maxSourceAge: 9_001n }], ["conf-10001", { maxConfBps: 10_001n }], ["alpha-10001", { ewmaAlphaBps: 10_001n }],
    ["maxdev-10001", { ewmaMaxDevBps: 10_001n }], ["mult-1000001", { multBps: 1_000_001n }], ["minfunddt-7201", { minFundDt: 7_201n }], ["mode-2", { mode: 2 as any }],
    ["source-type-4", { sourceType: 4 }], ["pyth-no-feed-id", { feedId: null }], ["zero-guardian", { guardianKey: PublicKey.default }]] as const)
    await expectSim(`ID.init-${nm}`, await mode0Ixs(src0, o as RelayOpts), RERR.badParams, `InitRelay with ${nm}`);
  await expectSim("ID.init-chainlink-with-feed-id", await mode0Ixs(src0, { sourceType: SOURCE_CHAINLINK }), RERR.notPinnable, "InitRelay sourceType Chainlink (feed id set)");
  await expectSim("ID.init-chainlink-no-feed-id", await mode0Ixs(src0, { sourceType: SOURCE_CHAINLINK, feedId: null }), RERR.notPinnable, "InitRelay sourceType Chainlink (no feed id)");
  await expectSim("ID.init-switchboard-mode-2", await mode0Ixs(src0, { sourceType: SOURCE_SWITCHBOARD, feedId: null, mode: 2 as any }), RERR.notPinnable, "InitRelay sourceType Switchboard, mode 2");
  await expectSim("ID.init-root-idx-255", await mode0Ixs(src0, { rootIdx: 255 }), RERR.notRegistered, "InitRelay naming root entry 255 (beyond the root)");
  {
    // the registered source now carries another feed id; a relay pinning THAT id is refused by the root entry (registered id), not later
    await writeSrc(src2.publicKey, { feedId: ETH_ID });
    await expectSim("ID.init-feed-id-not-the-registered-one", await mode0Ixs(src2, { feedId: ETH_ID }), RERR.notRegistered, `InitRelay pinning the ETH id on entry ${src2.idx} (registered BTC; the account now says ETH)`);
    await writeSrc(src2.publicKey);
  }
  {
    const cfgF = Keypair.generate(), feedF = Keypair.generate();
    await send([await createIx(cfgF.publicKey, RP, RELAY_CFG_SIZE), await createIx(feedF.publicKey, RP, FEED_SIZE)], [cfgF, feedF]);
    const ix = relayIx(cfgF.publicKey, feedF.publicKey, src0);
    await expectSim("ID.init-fresh-baseline", [ix], "ok", "InitRelay on a fresh relay-owned cfg + FEED created in an earlier transaction");
    await expectSim("ID.init-cfg-not-signer", [meta(ix, 0, { s: false })], "MissingRequiredSignature", "InitRelay on someone's fresh cfg without its signature");
    await expectSim("ID.init-cfg-readonly", [meta(ix, 0, { w: false })], "InvalidAccountData", "InitRelay with the cfg read-only");
    await expectSim("ID.init-feed-not-signer", [meta(ix, 4, { s: false })], "MissingRequiredSignature", "InitRelay on someone's fresh FEED without its signature");
    await expectSim("ID.init-feed-readonly", [meta(ix, 4, { w: false })], "InvalidAccountData", "InitRelay with the FEED read-only");
    const sysCfg = fresh(), bigCfg = fresh(), sysFeed = fresh(), bigFeed = fresh();
    await setAcct(sysCfg, Buffer.alloc(RELAY_CFG_SIZE), SystemProgram.programId); await setAcct(bigCfg, Buffer.alloc(RELAY_CFG_SIZE + 8), RP);
    await setAcct(sysFeed, Buffer.alloc(FEED_SIZE), SystemProgram.programId); await setAcct(bigFeed, Buffer.alloc(FEED_SIZE + 8), RP);
    await expectSim("ID.init-cfg-not-relay-owned", [withKey(ix, 0, sysCfg)], "IllegalOwner", "InitRelay with a System-owned 352 B cfg");
    await expectSim("ID.init-cfg-wrong-size", [withKey(ix, 0, bigCfg)], "InvalidAccountData", "InitRelay with a relay-owned 360 B cfg");
    await expectSim("ID.init-feed-not-relay-owned", [withKey(ix, 4, sysFeed)], "IllegalOwner", "InitRelay with a System-owned 32 B FEED");
    await expectSim("ID.init-feed-wrong-size", [withKey(ix, 4, bigFeed)], "InvalidAccountData", "InitRelay with a relay-owned 40 B FEED");
    await expectSim("ID.init-cfg-live", [relayIx(R0.cfg.publicKey, feedF.publicKey, src0)], "AccountAlreadyInitialized", "InitRelay on a live cfg");
  }

  // =============================== Push (mode 0)
  const pushIx = (o: { cfg?: PublicKey; feed?: PublicKey; source?: PublicKey; root?: PublicKey } = {}) => push(RP, { cfg: o.cfg ?? R0.cfg.publicKey, feed: o.feed ?? R0.feed.publicKey, source: o.source ?? src0.publicKey, root: o.root });
  await writeSrc(src0.publicKey); await writeSrc(src1.publicKey, { size: 133 });
  for (const [nm, R, s] of [["entry0", R0, src0], ["entry1-133-byte", R1, src1]] as const) {
    let err = ""; try { await send([push(RP, { cfg: R.cfg.publicKey, feed: R.feed.publicKey, source: s.publicKey })]); } catch (e: any) { err = String(e?.message ?? e).slice(0, 200); }
    const f = err ? null : parseFeed((await acct(R.feed.publicKey)).data as Buffer);
    check(`ID.push-${nm}`, !!f && f.price === 100_000_000n && f.conf === 40_000n, `Push on root entry ${s.idx}: ${err || `FEED price ${f!.price} conf ${f!.conf}`}`);
  }
  await expectSim("ID.push-cfg-readonly", [meta(pushIx(), 0, { w: false })], "InvalidAccountData", "Push with the cfg read-only");
  await expectSim("ID.push-feed-readonly", [meta(pushIx(), 1, { w: false })], "InvalidAccountData", "Push with the FEED read-only");
  { const g = await rootData(); const k1 = fresh(), k2 = fresh(); await setAcct(k1, g, MOCK_SB);
    const k3 = Keypair.generate(); await send([await createIx(k3.publicKey, RP, ROOT_SIZE)], [k3]);
    await expectSim("ID.push-root-foreign-owner", [pushIx({ root: k1 })], RERR.badRoot, "Push with a byte copy of the live root owned by another program");
    await expectSim("ID.push-root-fresh-relay-account", [pushIx({ root: k3.publicKey })], RERR.badRoot, "Push with a fresh relay-owned root-size account (no magic)");
    const g2 = Buffer.concat([g, Buffer.alloc(8)]); await setAcct(k2, g2, RP);
    await expectSim("ID.forged.push-root-wrong-size", [pushIx({ root: k2 })], RERR.badRoot, "Push with a relay-owned byte copy of the live root plus 8 bytes"); }
  await writeSrc(src0.publicKey, { confE6: 500_000n });
  await expectSim("ID.push-conf-at-limit", [pushIx()], "ok", "Push with source conf exactly price * maxConfBps / 1e4 (500000)");
  await writeSrc(src0.publicKey, { confE6: 500_001n });
  await expectSim("ID.push-wide-conf", [pushIx()], RERR.wideConf, "Push with source conf one atom over the limit");
  await writeSrc(src0.publicKey, { feedId: ETH_ID });
  await expectSim("ID.push-source-feed-id-changed", [pushIx()], OERR.badFeedId, "Push after the pinned source account switched to the ETH feed id (Toly's parser pin, first)");
  await writeSrc(src0.publicKey);
  await send([setHalt(RP, { cfg: R0.cfg.publicKey, guardian: guardian.publicKey, halt: true })], [guardian]);
  await expectSim("ID.push-halted", [pushIx()], RERR.halted, "Push while the guardian halt is set");
  await send([setHalt(RP, { cfg: R0.cfg.publicKey, guardian: guardian.publicKey, halt: false })], [guardian]);
  await expectSim("ID.push-unhalted-baseline", [pushIx()], "ok", "Push after unhalt");
  await withPatched(R0.feed.publicKey, (b) => ({ data: b, owner: MOCK_SB }), () => expectSim("ID.forged.push-feed-foreign-owner", [pushIx()], "IllegalOwner", "Push with the cfg's FEED re-owned by another program"));
  await withPatched(R0.feed.publicKey, (b) => ({ data: Buffer.concat([b, Buffer.alloc(8)]) }), () => expectSim("ID.forged.push-feed-wrong-size", [pushIx()], "InvalidAccountData", "Push with the cfg's FEED grown to 40 bytes"));
  await withPatched(R0.feed.publicKey, (b) => { b.writeUInt32LE(0, 0); return { data: b }; }, () => expectSim("ID.forged.push-feed-bad-magic", [pushIx()], PERR_INVALID_MAGIC, "Push with the cfg's FEED magic cleared"));
  { const b = Buffer.from((await acct(R0.cfg.publicKey)).data); b[5] = SOURCE_CHAINLINK; b[7] = 1; const k = fresh(); await setAcct(k, b, RP);
    await expectSim("ID.forged.push-nonpyth-cfg-halted", [pushIx({ cfg: k })], RERR.notPinnable, "Push on a relay-owned copy of a live cfg naming Chainlink and halted (type refused before the halt)"); }

  // =============================== SetHalt + checkCfg
  const haltIx = (o: { cfg?: PublicKey; h?: number } = {}) => withData(setHalt(RP, { cfg: o.cfg ?? R0.cfg.publicKey, guardian: guardian.publicKey, halt: false }), Buffer.from([2, o.h ?? 0]));
  await expectSim("ID.halt-baseline", [haltIx({ h: 1 })], "ok", "SetHalt by the guardian");
  await expectSim("ID.halt-ix-too-short", [withData(haltIx(), Buffer.from([2]))], "InvalidInstructionData", "SetHalt with 1 data byte");
  await expectSim("ID.halt-cfg-readonly", [meta(haltIx(), 0, { w: false })], "InvalidAccountData", "SetHalt with the cfg read-only");
  await expectSim("ID.halt-guardian-not-signer", [meta(haltIx(), 1, { s: false })], "MissingRequiredSignature", "SetHalt naming the guardian without its signature");
  await expectSim("ID.halt-value-2", [haltIx({ h: 2 })], RERR.badParams, "SetHalt with halt byte 2");
  await expectSim("ID.halt-stranger", [setHalt(RP, { cfg: R0.cfg.publicKey, guardian: stranger.publicKey, halt: true })], RERR.notGuardian, "SetHalt signed by a stranger");
  {
    const live = Buffer.from((await acct(R0.cfg.publicKey)).data);
    const kForeign = fresh(); await setAcct(kForeign, live, MOCK_SB);
    await expectSim("ID.halt-cfg-foreign-owner", [haltIx({ cfg: kForeign })], "IllegalOwner", "SetHalt on a byte copy of a live cfg owned by another program (its guardian signs)");
    const kBig = Keypair.generate(), kZero = Keypair.generate();
    await send([await createIx(kBig.publicKey, RP, RELAY_CFG_SIZE + 8), await createIx(kZero.publicKey, RP, RELAY_CFG_SIZE)], [kBig, kZero]);
    await expectSim("ID.halt-cfg-wrong-size", [haltIx({ cfg: kBig.publicKey })], "InvalidAccountData", "SetHalt on a fresh relay-owned 360 B account");
    await expectSim("ID.halt-cfg-uninitialised", [haltIx({ cfg: kZero.publicKey })], PERR_INVALID_MAGIC, "SetHalt on a fresh relay-owned 352 B account (no magic)");
    const v2 = Buffer.from(live); v2[4] = 2; const kV2 = fresh(); await setAcct(kV2, v2, RP);
    await expectSim("ID.forged.halt-cfg-version-2", [haltIx({ cfg: kV2 })], RERR.cfgMismatch, "SetHalt on a relay-owned cfg with version byte 2 (an r3-era cfg)");
  }

  // =============================== RetireSource
  const retIx = (idx: number) => retireSource(RP, { registrar: registrar.publicKey, idx });
  await expectSim("ID.retire-ix-too-short", [withData(retIx(src3.idx), Buffer.from([6]))], "InvalidInstructionData", "RetireSource with 1 data byte");
  await expectSim("ID.retire-root-readonly", [meta(retIx(src3.idx), 0, { w: false })], "InvalidAccountData", "RetireSource with the root read-only");
  await expectSim("ID.retire-registrar-not-signer", [meta(retIx(src3.idx), 1, { s: false })], RERR.notRegistrar, "RetireSource naming the registrar without its signature");
  await expectSim("ID.retire-idx-255", [retIx(255)], RERR.badRoot, "RetireSource of entry 255 (beyond the root)");
  { let err = ""; try { await send([retIx(src3.idx)], [registrar]); } catch (e: any) { err = String(e?.message ?? e).slice(0, 200); }
    const r = parseRelayRoot(await rootData());
    check("ID.retire", !err && r.entries[src3.idx].status === 2 && r.entries.filter((e) => e.status === 2).length === 1, `registrar retires entry ${src3.idx}: ${err || "status 2, the only retired entry"}`); }
  await expectSim("ID.retire-twice", [retIx(src3.idx)], RERR.badRoot, "RetireSource of an already retired entry");
  await writeSrc(src3.publicKey);
  await expectSim("ID.push-retired-source", [push(RP, { cfg: R3.cfg.publicKey, feed: R3.feed.publicKey, source: src3.publicKey })], RERR.sourceRetired, "Push on a relay whose source entry was retired");

  // =============================== dispatch
  await expectSim("ID.empty-ix-data", [new TransactionInstruction({ programId: RP, keys: [{ pubkey: ROOT, isSigner: false, isWritable: true }], data: Buffer.alloc(0) })], "InvalidInstructionData", "relay instruction with no data");
  for (const op of [7, 255])
    await expectSim(`ID.unknown-op-${op}`, [new TransactionInstruction({ programId: RP, keys: [{ pubkey: ROOT, isSigner: false, isWritable: true }, { pubkey: registrar.publicKey, isSigner: true, isWritable: false }], data: Buffer.from([op, 0, 0, 0, 0, 0]) })],
      PERR_INVALID_INSTRUCTION, `opcode ${op}`);

  // =============================== mode 1: InitRelay on a market, Crank
  const C1 = Keypair.generate(), [pda1, bump1] = deriveRelayPda(RP, C1.publicKey);
  const M1 = await newMarket(pda1);
  await writeSrc(src4.publicKey);
  { let err = ""; try { await send([await createIx(C1.publicKey, RP, RELAY_CFG_SIZE), relayIx(C1.publicKey, M1, src4, { mode: 1, pdaBump: bump1, minFundDt: 1n, multBps: 10_000n })], [C1]); } catch (e: any) { err = String(e?.message ?? e).slice(0, 200); }
    const c = err ? null : parseRelayCfg((await acct(C1.publicKey)).data as Buffer);
    if (!check("ID.relay-init-mode1", !!c && c.mode === 1 && c.market.equals(M1) && c.pdaBump === bump1 && c.rootIdx === src4.idx, `InitRelay mode 1 on a market whose oracleAuth is PDA["frly", cfg]: ${err || "market, bump, entry pinned"}`)) throw new Error("world: mode 1"); }
  // InitRelay mode-1 guards: market B (maxMoveBps 2, oracleAuth = PDA of a cfg key never created for real)
  const CB = Keypair.generate(), [pdaB, bumpB] = deriveRelayPda(RP, CB.publicKey);
  const MB = await newMarket(pdaB, { maxMoveBps: 2n });
  const init1 = async (mkt: PublicKey, o: RelayOpts = {}, cfg = CB.publicKey, bump = bumpB) => [await createIx(cfg, RP, RELAY_CFG_SIZE), relayIx(cfg, mkt, src0, { mode: 1, pdaBump: bump, minFundDt: 1n, ...o })];
  await expectSim("ID.init1-min-bounds-land", await init1(MB), "ok", "InitRelay mode 1: minFundDt 1 on a market with maxMoveBps 2 (both lower bounds)");
  await expectSim("ID.init1-min-fund-dt-half-staleness", await init1(MB, { minFundDt: 300n }), "ok", "InitRelay mode 1: minFundDt = maxStaleness / 2 = 300");
  await expectSim("ID.init1-min-fund-dt-0", await init1(MB, { minFundDt: 0n }), RERR.badParams, "InitRelay mode 1 with minFundDt 0");
  await expectSim("ID.init1-min-fund-dt-301", await init1(MB, { minFundDt: 301n }), RERR.badParams, "InitRelay mode 1 with minFundDt 301 > maxStaleness / 2");
  await expectSim("ID.init1-oracle-auth-not-this-cfg", await init1(M1), RERR.badPda, "InitRelay mode 1 on a market whose oracleAuth is another cfg's PDA");
  { const Cm = Keypair.generate(), [pdaM, bumpM] = deriveRelayPda(RP, Cm.publicKey); const Mm = await newMarket(pdaM, { maxMoveBps: 1n });
    await expectSim("ID.init1-max-move-1", await init1(Mm, {}, Cm.publicKey, bumpM), RERR.badParams, "InitRelay mode 1 on a market with maxMoveBps 1"); }
  {
    const mb = Buffer.from((await acct(MB)).data);
    const kForeign = fresh(); await setAcct(kForeign, mb, MOCK_SB);
    await expectSim("ID.init1-market-foreign-owner", await init1(kForeign), "IllegalOwner", "InitRelay mode 1 on a byte copy of the market owned by another program");
    const kBig = Keypair.generate(), kZero = Keypair.generate();
    await send([await createIx(kBig.publicKey, P, MARKET_SIZE + 8), await createIx(kZero.publicKey, P, MARKET_SIZE)], [kBig, kZero]);
    await expectSim("ID.init1-market-wrong-size", await init1(kBig.publicKey), "InvalidAccountData", "InitRelay mode 1 on a fresh Core-owned 472 B account");
    await expectSim("ID.init1-market-uninitialised", await init1(kZero.publicKey), PERR_INVALID_MAGIC, "InitRelay mode 1 on a fresh Core-owned 464 B account (no magic)");
    const na = Buffer.from(mb); na[MK.status] = 1; const kNa = fresh(); await setAcct(kNa, na, P);
    await expectSim("ID.forged.init1-market-not-active", await init1(kNa), RERR.notActive, "InitRelay mode 1 on a Core-owned market copy whose status is not ACTIVE");
  }
  {
    // a REAL wound-down market (Core Op 14 is permissionless once the oracle is maxStaleness old): its relay's Crank is a hold, a new relay on it is refused
    const CW = Keypair.generate(), [pdaW, bumpW] = deriveRelayPda(RP, CW.publicKey);
    const MW = await newMarket(pdaW, { maxStaleness: 4n });
    await writeSrc(src0.publicKey);
    await send([await createIx(CW.publicKey, RP, RELAY_CFG_SIZE), relayIx(CW.publicKey, MW, src0, { mode: 1, pdaBump: bumpW, minFundDt: 1n })], [CW]);
    const lastOr = (await acct(MW)).data.readBigUInt64LE(88);   // MarketOff.lastOracleSlot
    while (BigInt(await conn.getSlot("confirmed")) < lastOr + 4n + 3n) await new Promise((r) => setTimeout(r, 150));
    let wd = ""; try { await send([startWindDown(P, { market: MW })]); } catch (e: any) { wd = String(e?.message ?? e).slice(0, 160); }
    const st = (await acct(MW)).data[MK.status];
    if (!check("ID.market-wound-down", !wd && st !== 0, `Core StartWindDown on a relay market (maxStaleness 4) once its oracle aged: ${wd || `status ${st}`}`)) throw new Error("world: wind-down");
    const r = await sim([crank(RP, { cfg: CW.publicKey, market: MW, source: src0.publicKey, relayPda: pdaW, percolator: P })]);
    const cpi = r.logs.some((l) => l.startsWith(`Program ${P.toBase58()} invoke [2]`));
    check("ID.crank-wound-down-market-holds", r.err === "ok" && !cpi && r.logs.some((l) => l === `Program log: 0x7f, 0x0, 0x0, 0x0, 0x${st.toString(16)}`), `Crank on the wound-down market: ${r.err}, Core ${cpi ? "INVOKED" : "not invoked"} (want ok, no CPI, EVT_HOLD target 0 status ${st})`);
    await expectSim("ID.init1-market-wound-down", await init1(MW, {}, fresh(), 255), RERR.notActive, "InitRelay mode 1 on a wound-down market");
  }
  const crankIx = () => crank(RP, { cfg: C1.publicKey, market: M1, source: src4.publicKey, relayPda: pda1, percolator: P });
  await writeSrc(src4.publicKey);
  await expectSim("ID.crank-baseline", [crankIx()], "ok", "Crank on the live mode-1 relay");
  await expectSim("ID.crank-cfg-readonly", [meta(crankIx(), 0, { w: false })], "InvalidAccountData", "Crank with the cfg read-only", { noCpi: P });
  await expectSim("ID.crank-market-readonly", [meta(crankIx(), 1, { w: false })], "InvalidAccountData", "Crank with the market read-only", { noCpi: P });
  await expectSim("ID.crank-mode0-cfg", [withKey(crankIx(), 0, R0.cfg.publicKey)], RERR.wrongMode, "Crank on a mode-0 cfg", { noCpi: P });
  await expectSim("ID.push-mode1-cfg", [pushIx({ cfg: C1.publicKey, source: src4.publicKey })], RERR.wrongMode, "Push on a mode-1 cfg");
  await writeSrc(src4.publicKey, { confE6: 500_000n });
  await expectSim("ID.crank-conf-at-limit", [crankIx()], "ok", "Crank with source conf exactly price * maxConfBps / 1e4");
  await writeSrc(src4.publicKey, { confE6: 500_001n });
  await expectSim("ID.crank-wide-conf", [crankIx()], RERR.wideConf, "Crank with source conf one atom over the limit", { noCpi: P });
  await writeSrc(src4.publicKey);
  await send([setHalt(RP, { cfg: C1.publicKey, guardian: guardian.publicKey, halt: true })], [guardian]);
  await expectSim("ID.crank-halted", [crankIx()], RERR.halted, "Crank while halted", { noCpi: P });
  await send([setHalt(RP, { cfg: C1.publicKey, guardian: guardian.publicKey, halt: false })], [guardian]);
  { const b = Buffer.from((await acct(C1.publicKey)).data); b[5] = SOURCE_SWITCHBOARD; b[7] = 1; const k = fresh(); await setAcct(k, b, RP);
    await expectSim("ID.forged.crank-nonpyth-cfg-halted", [withKey(crankIx(), 0, k)], RERR.notPinnable, "Crank on a relay-owned copy of the mode-1 cfg naming Switchboard and halted", { noCpi: P }); }
  await withPatched(M1, (b) => ({ data: b, owner: MOCK_SB }), () => expectSim("ID.forged.crank-market-foreign-owner", [crankIx()], "IllegalOwner", "Crank with the cfg's market re-owned by another program", { noCpi: P }));
  await withPatched(M1, (b) => ({ data: Buffer.concat([b, Buffer.alloc(8)]) }), () => expectSim("ID.forged.crank-market-wrong-size", [crankIx()], "InvalidAccountData", "Crank with the cfg's market grown by 8 bytes", { noCpi: P }));
  await withPatched(M1, (b) => { b.writeUInt32LE(0, 0); return { data: b }; }, () => expectSim("ID.forged.crank-market-bad-magic", [crankIx()], PERR_INVALID_MAGIC, "Crank with the cfg's market magic cleared", { noCpi: P }));
  await withPatched(M1, (b) => { b.writeBigUInt64LE(b.readBigUInt64LE(MK.marketId) + 1n, MK.marketId); return { data: b }; },
    () => expectSim("ID.forged.crank-market-id-changed", [crankIx()], RERR.marketMismatch, "Crank with the cfg's market carrying another market id", { noCpi: P }));
  await withPatched(M1, (b) => { b[MK.status] = 1; return { data: b }; }, async () => {
    await writeSrc(src4.publicKey);
    const r = await sim([crankIx()]);
    const cpi = r.logs.some((l) => l.startsWith(`Program ${P.toBase58()} invoke [2]`));
    check("ID.forged.crank-market-not-active-holds", r.err === "ok" && !cpi && r.logs.some((l) => /Program log: 0x7f, 0x0, 0x0, 0x0, 0x1/.test(l)), `Crank on the cfg's market with status 1: ${r.err}, Core ${cpi ? "INVOKED" : "not invoked"} (want ok, no CPI, EVT_HOLD target 0 status 1)`);
  });

  // =============================== end state: root full (56 entries), program made final
  {
    const have = await rootCount(); const extra: Src[] = [];
    for (let i = have; i < ROOT_MAX; i++) { const s = newSrc(); await writeSrc(s.publicKey); extra.push(s); }
    for (let i = 0; i < extra.length; i += 12)
      await send([ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 }), ...extra.slice(i, i + 12).map((s) => regIx(s))], [registrar]);
    const n = await rootCount();
    if (!check("ID.root-filled", n === ROOT_MAX, `registered ${extra.length} more sources: root count ${n} (ROOT_MAX ${ROOT_MAX})`)) throw new Error("world: fill");
    const s = newSrc(); await writeSrc(s.publicKey);
    await expectSim("ID.reg-root-full", [regIx(s)], RERR.badRoot, "RegisterSource on a root holding ROOT_MAX entries");
    await expectSim("ID.retire-idx-at-count", [retIx(ROOT_MAX)], RERR.badRoot, `RetireSource of entry ${ROOT_MAX} = count`);
    await writeSrc(src0.publicKey);
    await expectSim("ID.init-root-idx-at-count", await mode0Ixs(src0, { rootIdx: ROOT_MAX }), RERR.notRegistered, `InitRelay naming entry ${ROOT_MAX} = count`);
  }
  {
    let err = ""; try { await send([new TransactionInstruction({ programId: LOADER, keys: [{ pubkey: programDataOf(RP), isSigner: false, isWritable: true }, { pubkey: funder.publicKey, isSigner: true, isWritable: false }], data: Buffer.from([4, 0, 0, 0]) })]); } catch (e: any) { err = String(e?.message ?? e).slice(0, 200); }
    const pd = (await acct(programDataOf(RP))).data;
    check("ID.program-made-final", !err && pd[12] === 0, `upgradeable loader SetAuthority(None) on the relay: ${err || `ProgramData authority flag ${pd[12]}, bytes 13..45 ${Buffer.from(pd.subarray(13, 45)).equals(funder.publicKey.toBuffer()) ? "still hold the old authority" : "cleared"}`}`);
    await expectSim("ID.root-after-final", [rootIx()], RERR.notUpgradeAuth, "InitRoot signed by the former upgrade authority of a final program");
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
