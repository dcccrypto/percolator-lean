/**
 * L2 e2e: our FeedRelay companion next to Toly's deployed Lean stack (d8dee78 by default, or the certified set of e2e-on-core.sh) on a local surfpool simnet.
 * Spec: ~/orch-lab/kb/lean/specs/feed-relay.md (test plan + premium funding table).
 * Uses Toly's percolator-cli builders/parsers for every Core / OracleAdapter instruction.
 *
 * Env: SOLANA_RPC_URL, V2_MANIFEST (Toly deploy manifest), FEED_RELAY_ID, HOME (isolated; funder = $HOME/.config/solana/id.json),
 *      OUT_JSON (results file), LEAN_LOCAL_OK=1 (local simnet: the mock Pyth source account is written with surfnet_setAccount).
 * Fix round 3 (council lean-feedrelay-r3 + lean-ltv-r3 veto #2): every source is a registered entry of THE relay root
 * (Pyth = push-oracle PDA of its feed id under a stand-in push program; Switchboard / Chainlink = exact accounts with their controller
 * snapshotted); rows ID0-ID7 test the identity pin, FR-B0 / FR-B1 the capHold=0 band and its stated residual.
 * The same file runs on the reviewed ELF e7b17f4c (RED: its InitRelay / Push / Crank ignore the root, so the ID / B0 rows fail there).
 * Exit 1 on any failed assertion.
 */
import fs from "node:fs";
import crypto from "node:crypto";
import {
  Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction,
} from "@solana/web3.js";
import { createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import {
  deriveDexVault, initPortfolio, depositCollateral, trade, refreshLeg, createMarket, deriveOracleAuth, adapterInit, adapterCrank, startWindDown,
} from "../../work/percolator-cli-local/src/lean/instructions.js";
import { parseDex, parseMarket, parsePortfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE, ADAPTER_CFG_SIZE, K_ZERO, ADL_ONE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { LEAN_CODE } from "../../work/percolator-cli-local/src/lean/abi.js";
import { PYTH_FEED_IDS } from "../../work/percolator-cli-local/src/lean/pyth.js";
import { oracleFundingCapE6 } from "../../work/percolator-cli-local/src/lean/abi.js";
import { MOCK_PYTH, mockPythBytes, localSetFeed, clusterClock } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import {
  RELAY_CFG_SIZE, FEED_SIZE, RERR, OERR, SOURCE_PYTH_V2, SOURCE_CHAINLINK, SOURCE_SWITCHBOARD, ROOT_SIZE, initRelay, push, setHalt, crank, deriveRelayPda,
  parseRelayCfg, parseFeed, initRoot, registerSource, retireSource, parseRelayRoot, deriveRelayRoot, derivePushFeed, holdSlots, farTrack, fundingRegime, RELAY_VERSION, MIN_MOVE_BPS, fundingGapSlots,
  smoothSource as smoothTS,
} from "../client/feedrelay.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc), OA = new PublicKey(mani.oracleAdapter);
const RP = new PublicKey(process.env.FEED_RELAY_ID!);
const [VAULT] = deriveDexVault(P, DEX);
const V = { dex: DEX, mint: MINT, vault: VAULT };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
const sleep = (ms: number) => new Promise((r) => setTimeout(r, ms));
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  return sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
}
/** expect the transaction to be refused; `code` = custom program error (from the top-level program or a CPI'd one), null = any refusal. */
async function expectFail(id: string, ixs: TransactionInstruction[], signers: Keypair[], code: number | null, why: string) {
  try {
    await send(ixs, signers);
    check(id, false, `${why}: LANDED, expected ${code ?? "a refusal"}`);
  } catch (e: any) {
    const msg = `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`;
    const m = /custom program error: 0x([0-9a-f]+)/i.exec(msg);
    const got = m ? parseInt(m[1], 16) : null;
    check(id, code === null ? true : got === code, `${why}: refused with ${got ?? "non-custom error: " + msg.slice(0, 140)} (want ${code ?? "any"})`);
  }
}
async function rentFor(n: number) { return conn.getMinimumBalanceForRentExemption(n); }
async function newProgAcct(owner: PublicKey, size: number) {
  const kp = Keypair.generate();
  return { kp, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await rentFor(size), space: size, programId: owner }) };
}
/** Dex-level 5-bucket conservation (Toly's invariant): SPL vault == V and V == C + I + R + F + B. */
async function conservation(id: string) {
  const d = parseDex(await acct(DEX)); const spl = await tokBal(VAULT);
  const sum = d.totalCapital + d.totalInsurance + d.totalResidual + d.totalRewards + d.totalBuffer;
  check(id, spl === d.vaultBalance && sum === d.vaultBalance, `SPL ${spl} == V ${d.vaultBalance} == C+I+R+F+B ${sum}`);
  return d;
}
const slotNow = async () => BigInt(await conn.getSlot("confirmed"));
async function waitUntilSlot(target: bigint) { while ((await slotNow()) < target) await sleep(150); }

// ------------------------------------------------------------------ mock sources (local simnet: surfnet_setAccount)
const FEED_ID = Buffer.from(PYTH_FEED_IDS.BTC, "hex");
// stand-ins for the Pyth push-oracle program and the Switchboard / Chainlink owner programs (only their keys matter to the relay)
const MOCK_PUSH = Keypair.generate().publicKey, MOCK_SB = Keypair.generate().publicKey, MOCK_CL = Keypair.generate().publicKey;
const [ROOT] = deriveRelayRoot(RP);
const registrar = Keypair.generate();
type Src = { publicKey: PublicKey; shard: number; bump: number; idx: number };
let nextShard = 1, regFails = 0;
/** a Pyth source = the push-oracle PDA [shard, BTC feed id] of MOCK_PUSH (fix round 3: only such accounts can be registered) */
async function newSource(): Promise<Src> { const shard = nextShard++; const [k, bump] = derivePushFeed(MOCK_PUSH, shard, FEED_ID); return { publicKey: k, shard, bump, idx: -1 }; }
async function rootCount() { const b = await conn.getAccountInfo(ROOT, "confirmed"); return b && b.data.length === ROOT_SIZE && b.data.readUInt32LE(0) === 0x54525246 ? parseRelayRoot(b.data as Buffer).count : -1; }
/** RegisterSource by the registrar; records the entry index. Never fatal (the reviewed ELF has no root: rows ID* show it). */
async function regSource(src: { publicKey: PublicKey; shard?: number; bump?: number; idx: number }, sourceType = SOURCE_PYTH_V2) {
  const before = await rootCount();
  try { await send([registerSource(RP, { registrar: registrar.publicKey, source: src.publicKey, sourceType, shard: src.shard, bump: src.bump })], [registrar]); src.idx = before; }
  catch { regFails++; src.idx = 0; }
  return src;
}
async function setAcct(k: PublicKey, data: Buffer, owner: PublicKey) {
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
    params: [k.toBase58(), { lamports: 50_000_000, data: data.toString("hex"), owner: owner.toBase58(), executable: false }] }) });
  const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`);
}
const i128 = (b: Buffer, o: number, v: bigint) => { b.writeBigUInt64LE(v & ((1n << 64n) - 1n), o); b.writeBigUInt64LE(v >> 64n, o + 8); };
/** Switchboard On-Demand PullFeedAccountData (OracleAdapter.lean SwitchboardOff): disc, authority@2056, feed_hash@2120, value/std (1e18), samples, slot */
async function writeSb(k: PublicKey, priceE6: bigint, a: { authority: PublicKey; feedHash: Buffer; owner?: PublicKey }) {
  const { slot } = await clusterClock(conn); const b = Buffer.alloc(2392);
  b.writeBigUInt64LE(0x28DBD70AC46C1BC4n, 0); a.authority.toBuffer().copy(b, 2056); a.feedHash.copy(b, 2120);
  i128(b, 2264, priceE6 * 1_000_000_000_000n); i128(b, 2280, (priceE6 / 10_000n) * 1_000_000_000_000n); b.writeUInt8(3, 2360); b.writeBigUInt64LE(slot, 2368);
  await setAcct(k, b, a.owner ?? MOCK_SB);
}
/** Chainlink OCR2 Transmissions v2 (OracleAdapter.lean ChainlinkOff): disc, version 2, owner@10, writer@74, decimals 8, round 1, one live entry */
async function writeCl(k: PublicKey, priceE6: bigint, a: { owner: PublicKey; writer: PublicKey }) {
  const { slot } = await clusterClock(conn); const b = Buffer.alloc(248);
  b.writeBigUInt64LE(0x754981804245B360n, 0); b.writeUInt8(2, 8); a.owner.toBuffer().copy(b, 10); a.writer.toBuffer().copy(b, 74);
  b.writeUInt8(8, 138); b.writeUInt32LE(1, 143); b.writeUInt32LE(1, 148); b.writeUInt32LE(1, 152);
  b.writeBigUInt64LE(slot, 200); i128(b, 216, priceE6 * 100n);
  await setAcct(k, b, MOCK_CL);
}
/** (re)write the source with `priceE6` published "now" on the cluster clock. conf = 4 bps. */
async function writeSource(src: PublicKey, priceE6: bigint, confE6?: bigint, feedId: Buffer = FEED_ID) {
  const { slot, unixTs } = await clusterClock(conn);
  await localSetFeed(conn, src, mockPythBytes({ authority: funder.publicKey, feedId: feedId.toString("hex"), priceE6, confE6: confE6 ?? (priceE6 * 4n) / 10_000n, publishTime: unixTs, postedSlot: slot - 1n }));
}

async function main() {
  console.log(`feedrelay e2e: RPC ${RPC} core ${P.toBase58()} dex ${DEX.toBase58()} adapter ${OA.toBase58()} relay ${RP.toBase58()}`);
  const guardian = Keypair.generate(), stranger = Keypair.generate(), alice = Keypair.generate(), bob = Keypair.generate();
  await sendAndConfirmTransaction(conn, new Transaction().add(
    SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: guardian.publicKey, lamports: 50_000_000 }),
    SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: stranger.publicKey, lamports: 200_000_000 })), [funder], { commitment: "confirmed" });

  // ---------------- C0: Core ELF on chain == Toly's certified mainnet bytes (no Core change)
  {
    const prog = await acct(P); const pd = new PublicKey(prog.subarray(4, 36)); const pdd = await acct(pd);
    const want = (process.env.UB_PINS ? JSON.parse(fs.readFileSync(process.env.UB_PINS, "utf8")).code.percolator : LEAN_CODE.percolator) as { len: number; sha256: string }; const elf = pdd.subarray(45, 45 + want.len);
    const sha = crypto.createHash("sha256").update(elf).digest("hex");
    const tailZero = pdd.subarray(45 + want.len).every((x) => x === 0);
    check("C0.core-hash", sha === want.sha256 && tailZero, `on-chain Core programdata sha256(${want.len} B) ${sha.slice(0, 16)}… ${sha === want.sha256 ? "==" : "!="} certified ${want.sha256.slice(0, 16)}… (pins file, Core ${process.env.CORE_LABEL ?? "abi.ts LEAN_CODE"}); tail zero ${tailZero}`);
  }
  // C0b (council r2 #4): the relay ELF on chain == the file under test; its sha256 is printed in every e2e log
  if (process.env.FEED_RELAY_SO) {
    const file = fs.readFileSync(process.env.FEED_RELAY_SO), want = crypto.createHash("sha256").update(file).digest("hex");
    const prog = await acct(RP); const pdd = await acct(new PublicKey(prog.subarray(4, 36)));
    const got = crypto.createHash("sha256").update(pdd.subarray(45, 45 + file.length)).digest("hex");
    check("C0.relay-elf-hash", got === want && pdd.subarray(45 + file.length).every((x) => x === 0), `relay ELF under test sha256 ${want} (${file.length} B, ${process.env.FEED_RELAY_SO}); on-chain programdata ${got === want ? "==" : "!= " + got}`);
  }
  await conservation("C1.conservation-start");

  // ---------------- ID0 (fix round 3): THE relay root PDA ["frrt"], created only by the relay program's upgrade authority
  await expectFail("ID0.init-root-not-upgrade-authority", [initRoot(RP, { authority: stranger.publicKey, registrar: stranger.publicKey, pythPushProg: MOCK_PUSH, ownerPyth: MOCK_PYTH })], [stranger], RERR.notUpgradeAuth,
    "a stranger signs InitRoot as 'authority' (would make the stranger the registrar of every source)");
  { let ok = true; try { await send([initRoot(RP, { authority: funder.publicKey, registrar: registrar.publicKey, pythPushProg: MOCK_PUSH, ownerPyth: MOCK_PYTH, ownerChainlink: MOCK_CL, ownerSwitchboard: MOCK_SB })], []); } catch (e: any) { ok = false; console.log("ID0.init-root error:", String(e?.message ?? e).slice(0, 1500)); }
    const rb = await conn.getAccountInfo(ROOT, "confirmed");
    const rt = rb && rb.data.length === ROOT_SIZE && rb.owner.equals(RP) ? parseRelayRoot(rb.data as Buffer) : null;
    check("ID0.init-root", ok && !!rt && rt.count === 0 && rt.registrar.equals(registrar.publicKey) && rt.pythPushProg.equals(MOCK_PUSH) && rt.ownerPyth.equals(MOCK_PYTH) && rt.ownerSwitchboard.equals(MOCK_SB) && rt.ownerChainlink.equals(MOCK_CL),
      `InitRoot by the upgrade authority ${ok ? "landed" : "REFUSED"}: root ${ROOT.toBase58()} owner ${rb?.owner.toBase58().slice(0, 8)}…, registrar / push program / per-type owners pinned, 0 entries`); }
  await expectFail("ID0.init-root-twice", [initRoot(RP, { authority: funder.publicKey, registrar: stranger.publicKey })], [], null, "a second InitRoot (root is final)");

  // ---------------- F0/F1: InitRelay (mode 0) + RED rows
  const SRC_AGE = 60n, ADAPTER_FEED_AGE = 25n; // Pyth: seconds; adapter Custom feed age: slots
  const src = await newSource(), spoof = { publicKey: Keypair.generate().publicKey, idx: -1 };
  await writeSource(src.publicKey, 100_040_000n); await regSource(src);
  await writeSource(spoof.publicKey, 150_000_000n); // a spoofed "BTC" account of the same owner, different key (never registered)
  const mkRelay = async (opts: { sourceType?: number; guardianKey?: PublicKey; feedId?: Buffer | null; srcKey?: PublicKey; feedOwner?: PublicKey; rootIdx?: number; maxSourceAge?: bigint } = {}) => {
    const cfg = await newProgAcct(RP, RELAY_CFG_SIZE), feed = await newProgAcct(opts.feedOwner ?? RP, FEED_SIZE);
    const ixs = [cfg.ix, feed.ix, initRelay(RP, { cfg: cfg.kp.publicKey, percolator: P, source: opts.srcKey ?? src.publicKey, guardian: opts.guardianKey ?? guardian.publicKey, feedOrMarket: feed.kp.publicKey,
      params: { sourceType: opts.sourceType ?? SOURCE_PYTH_V2, mode: 0, maxSourceAge: opts.maxSourceAge ?? SRC_AGE, maxConfBps: 50n, feedId: opts.feedId === null ? undefined : (opts.feedId ?? FEED_ID), rootIdx: opts.rootIdx ?? Math.max(src.idx, 0) } })];
    return { cfg, feed, ixs, signers: [cfg.kp, feed.kp] };
  };
  { const t = await mkRelay({ sourceType: 4 }); await expectFail("F1.bad-source-type", t.ixs, t.signers, RERR.badParams, "sourceType 4 is not an oracle type (1 Pyth, 2 Chainlink, 3 Switchboard)"); }
  { const t = await mkRelay({ feedId: null }); await expectFail("F1.pyth-needs-feed-id", t.ixs, t.signers, RERR.badParams, "a Pyth relay without a pinned feed id would accept any Pyth account"); }
  { const t = await mkRelay({ guardianKey: PublicKey.default }); await expectFail("F1.zero-guardian", t.ixs, t.signers, RERR.badParams, "zero guardian"); }
  { const t = await mkRelay({ feedOwner: SystemProgram.programId }); await expectFail("F1.feed-not-ours", t.ixs, t.signers, null, "FEED owned by the System program: relay could never write it"); }
  const R = await mkRelay();
  await send(R.ixs, R.signers);
  const CFG = R.cfg.kp.publicKey, FEED = R.feed.kp.publicKey;
  const c0 = parseRelayCfg(await acct(CFG)), f0 = parseFeed(await acct(FEED));
  check("F2.init", c0.mode === 0 && c0.halt === 0 && c0.feed.equals(FEED) && c0.sourceAccount.equals(src.publicKey) && c0.sourceOwner.equals(MOCK_PYTH) && c0.guardian.equals(guardian.publicKey) && c0.maxSourceAge === SRC_AGE && Buffer.from(c0.sourceFeedId).equals(FEED_ID) && f0.price === 0n && f0.publishSlot === 0n,
    `cfg ${CFG.toBase58()} feed ${FEED.toBase58()}: mode 0, halt 0, source pinned (key+owner+feedId), guardian pinned; FEED magic ok, price 0`);
  { let landed = true; try { await send([initRelay(RP, { cfg: CFG, percolator: P, source: spoof.publicKey, guardian: stranger.publicKey, feedOrMarket: FEED, params: { sourceType: SOURCE_PYTH_V2, mode: 0, maxSourceAge: SRC_AGE, maxConfBps: 50n, feedId: FEED_ID } })], [R.cfg.kp, R.feed.kp]); } catch { landed = false; }
    const c1 = parseRelayCfg(await acct(CFG));
    check("F2.reinit-refused", !landed && c1.guardian.equals(guardian.publicKey) && c1.sourceAccount.equals(src.publicKey), `second InitRelay ${landed ? "LANDED" : "refused"}; cfg unchanged`); }


  // =========================================================================================================
  // ID (fix round 3, LTV r3 veto #2 + launcher r3 #1/#2): every source kind is pinned by IDENTITY through THE relay root
  // =========================================================================================================
  const SB_AGE = 50n; // Switchboard / Chainlink: slots
  { const fresh = await newSource(); await writeSource(fresh.publicKey, 100_040_000n); // fresh + valid: only the registrar check stops it
    await expectFail("ID1.register-not-registrar", [registerSource(RP, { registrar: stranger.publicKey, source: fresh.publicKey, sourceType: SOURCE_PYTH_V2, shard: fresh.shard, bump: fresh.bump })], [stranger], RERR.notRegistrar,
      "a stranger registers a fresh, valid push-oracle source"); }
  // ID2: Pyth -- a keypair PriceUpdateV2 (right owner, right feed id) a creator posts and alone refreshes
  { const kp = Keypair.generate().publicKey; await writeSource(kp, 100_040_000n);
    await expectFail("ID2.pyth-keypair-not-registrable", [registerSource(RP, { registrar: registrar.publicKey, source: kp, sourceType: SOURCE_PYTH_V2, shard: 0, bump: 255 })], [registrar], RERR.notPushFeed, "RegisterSource of a Pyth account that is not the push-oracle PDA of its feed id");
    const t = await mkRelay({ srcKey: kp, rootIdx: Math.max(src.idx, 0) });
    await expectFail("ID2.pyth-keypair-relay-refused", t.ixs, t.signers, RERR.notRegistered, "InitRelay on that keypair Pyth account (owner + feed id are right; identity is not)"); }
  // ID3 / ID4 (fix round 4, council r4 #3): Chainlink and Switchboard cannot be pinned by account bytes (launcher v8 refuses them:
  // notPinnable), so the relay refuses them too -- at RegisterSource AND at InitRelay (there is no entry a relay could point at).
  const sbAuth = Keypair.generate().publicKey, sbHash = crypto.createHash("sha256").update("BTC/USD jobs").digest();
  const sbCreator = Keypair.generate().publicKey;
  { await writeSb(sbCreator, 100_040_000n, { authority: Keypair.generate().publicKey, feedHash: crypto.randomBytes(32) });
    const t = await mkRelay({ srcKey: sbCreator, sourceType: SOURCE_SWITCHBOARD, feedId: null, maxSourceAge: SB_AGE, rootIdx: Math.max(src.idx, 0) });
    await expectFail("ID3.sb-relay-refused", t.ixs, t.signers, RERR.notPinnable, "InitRelay on a Switchboard feed (the LTV r3 veto source; launcher v8 refuses it, so the relay does)"); }
  // fix round 9 (council r9 #3, mutant nopythonlyinit): InitRelay's own type guard runs BEFORE the parameter checks, so a Switchboard InitRelay
  // with a bad parameter (maxSourceAge 0) is still refused as notPinnable 981; without that guard only readSource's later guard would refuse the
  // type, after the parameter check fails first (badParams)
  { const t = await mkRelay({ srcKey: sbCreator, sourceType: SOURCE_SWITCHBOARD, feedId: null, maxSourceAge: 0n, rootIdx: Math.max(src.idx, 0) });
    await expectFail("ID3.sb-relay-refused-before-params", t.ixs, t.signers, RERR.notPinnable, "InitRelay on a Switchboard feed with maxSourceAge 0: the type is refused first"); }
  { const sbOk = Keypair.generate().publicKey; await writeSb(sbOk, 100_040_000n, { authority: sbAuth, feedHash: sbHash });
    await expectFail("ID3.sb-not-registrable", [registerSource(RP, { registrar: registrar.publicKey, source: sbOk, sourceType: SOURCE_SWITCHBOARD })], [registrar], RERR.notPinnable, "RegisterSource of a well-formed Switchboard feed by the registrar (its authority can change config / queue; no field pins that)");
    const t = await mkRelay({ srcKey: sbOk, sourceType: SOURCE_SWITCHBOARD, feedId: null, maxSourceAge: SB_AGE, rootIdx: Math.max(src.idx, 0) });
    await expectFail("ID3.sb-valid-relay-refused", t.ixs, t.signers, RERR.notPinnable, "InitRelay on a well-formed Switchboard feed"); }
  { const clOk = Keypair.generate().publicKey; await writeCl(clOk, 100_040_000n, { owner: Keypair.generate().publicKey, writer: Keypair.generate().publicKey });
    await expectFail("ID4.chainlink-not-registrable", [registerSource(RP, { registrar: registrar.publicKey, source: clOk, sourceType: SOURCE_CHAINLINK })], [registrar], RERR.notPinnable, "RegisterSource of a well-formed Chainlink aggregator (its owner can swap and restore the writer inside one transaction)");
    const t = await mkRelay({ srcKey: clOk, sourceType: SOURCE_CHAINLINK, feedId: null, maxSourceAge: SB_AGE, rootIdx: Math.max(src.idx, 0) });
    await expectFail("ID4.chainlink-relay-refused", t.ixs, t.signers, RERR.notPinnable, "InitRelay on a well-formed Chainlink aggregator"); }
  { const count0 = await rootCount();
    await expectFail("ID4.unknown-type-refused", [registerSource(RP, { registrar: registrar.publicKey, source: Keypair.generate().publicKey, sourceType: 4 })], [registrar], RERR.badParams, "RegisterSource of source type 4");
    check("ID4.root-unchanged", (await rootCount()) === count0, `refused registrations left the root at ${count0} entries`); }
  // ID3b: Pyth -- an account at the right push-oracle PDA but owned by another program is not registrable (per-type owner pin)
  { const wo = await newSource(); await writeSource(wo.publicKey, 100_040_000n);
    const b0 = (await conn.getAccountInfo(wo.publicKey, "confirmed"))!; await setAcct(wo.publicKey, b0.data as Buffer, MOCK_SB);
    await expectFail("ID3.pyth-wrong-owner-type", [registerSource(RP, { registrar: registrar.publicKey, source: wo.publicKey, sourceType: SOURCE_PYTH_V2, shard: wo.shard, bump: wo.bump })], [registrar], RERR.badRoot, "a push-PDA account owned by the Switchboard program registered as Pyth"); }
  // ID5: retirement is final and stops every relay on the source (a Pyth source, now the only kind)
  const ret = await newSource(); await writeSource(ret.publicKey, 100_040_000n); await regSource(ret);
  const RS = await mkRelay({ srcKey: ret.publicKey, rootIdx: Math.max(ret.idx, 0) });
  { let ok = true; try { await send(RS.ixs, RS.signers); } catch { ok = false; }
    const pushRet = () => push(RP, { cfg: RS.cfg.kp.publicKey, feed: RS.feed.kp.publicKey, source: ret.publicKey });
    let pushed = ok; if (ok) { try { await send([pushRet()], []); } catch { pushed = false; } }
    const fp = ok && pushed ? parseFeed(await acct(RS.feed.kp.publicKey)).price : 0n;
    check("ID3.pyth-registered-works", ok && pushed && fp === 100_040_000n && parseRelayCfg(await acct(RS.cfg.kp.publicKey)).rootIdx === ret.idx, `registered Pyth push feed (entry ${ret.idx}): InitRelay ${ok ? "landed" : "REFUSED"}, Push ${pushed ? "landed" : "refused"}, FEED price ${fp}`);
    // owner drift: the registered push-PDA account is re-owned. Push refuses (ctlState / the parser's owner pin: either way it never publishes)
    const b1 = (await conn.getAccountInfo(ret.publicKey, "confirmed"))!;
    await setAcct(ret.publicKey, b1.data as Buffer, MOCK_SB);
    let drifted = true; try { await send([pushRet()], []); } catch { drifted = false; }
    check("ID3.pyth-reowned-never-publishes", !drifted, `Push after the source account changed owner: ${drifted ? "LANDED" : "refused"}`);
    await setAcct(ret.publicKey, b1.data as Buffer, MOCK_PYTH); await writeSource(ret.publicKey, 100_050_000n);
    let back = true; try { await send([pushRet()], []); } catch { back = false; }
    check("ID3.pyth-restored-works", back && parseFeed(await acct(RS.feed.kp.publicKey)).price === 100_050_000n, `owner restored: Push ${back ? "landed" : "REFUSED"}`); }
  await expectFail("ID5.retire-not-registrar", [retireSource(RP, { registrar: stranger.publicKey, idx: Math.max(ret.idx, 0) })], [stranger], RERR.notRegistrar, "a stranger retires an entry");
  { let ok = true; try { await send([retireSource(RP, { registrar: registrar.publicKey, idx: Math.max(ret.idx, 0) })], [registrar]); } catch { ok = false; }
    check("ID5.retire", ok && (await rootCount()) > 0 && parseRelayRoot((await conn.getAccountInfo(ROOT, "confirmed"))!.data as Buffer).entries[ret.idx]?.status === 2, `registrar retired entry ${ret.idx} (Pyth): ${ok ? "landed" : "REFUSED"}`);
    await writeSource(ret.publicKey, 100_040_000n);
    await expectFail("ID5.push-after-retire", [push(RP, { cfg: RS.cfg.kp.publicKey, feed: RS.feed.kp.publicKey, source: ret.publicKey })], [], RERR.sourceRetired, "Push on a retired source");
    await expectFail("ID5.re-register-refused", [registerSource(RP, { registrar: registrar.publicKey, source: ret.publicKey, sourceType: SOURCE_PYTH_V2, shard: ret.shard, bump: ret.bump })], [registrar], RERR.badRoot, "registering the retired account again (retirement is final)"); }
  // ID6: a fake root (program-owned, right size, never initialized) passed instead of THE root
  { const fake = await newProgAcct(RP, ROOT_SIZE); await send([fake.ix], [fake.kp]);
    await writeSource(src.publicKey, 100_040_000n);
    await expectFail("ID6.fake-root-refused", [push(RP, { cfg: CFG, feed: FEED, source: src.publicKey, root: fake.kp.publicKey })], [], RERR.badRoot, "Push with a client-made program-owned account as the root"); }

  // ---------------- F3: Toly's OracleAdapter (Custom FEED = ours, EWMA ON) + market, same tx
  const MARKET_PARAMS = { initPrice: 100_000_000n, imBps: 500n, mmBps: 250n, liqFeeBps: 50n, tradeFeeBps: 0n, maxMoveBps: 5n, maxOi: 10_000_000_000n, maxStaleness: 60n, minMm: 1000n };
  const mkMarket = async (feedKey: PublicKey, maxStaleness: bigint) => {
    const adp = await newProgAcct(OA, ADAPTER_CFG_SIZE), mkt = await newProgAcct(P, MARKET_SIZE);
    const [oracAuth] = deriveOracleAuth(OA, adp.kp.publicKey);
    const ai = adapterInit(OA, { cfg: adp.kp.publicKey, payer: funder.publicKey, percolator: P, market: mkt.kp.publicKey, feed: feedKey, feedType: 0, maxFeedAge: ADAPTER_FEED_AGE, maxConfBps: 500n, fundingBpsPerStep: 0n, feedId: Buffer.alloc(32) });
    // birth-only EWMA config (OracleAdapter.lean:593-607): [hybridAh u8 @92, alphaBps u64 @93, maxDevBps u64 @101, initEwma u64 @109]
    const d = Buffer.alloc(117); ai.data.copy(d); d.writeUInt8(0, 92); d.writeBigUInt64LE(5000n, 93); d.writeBigUInt64LE(500n, 101); d.writeBigUInt64LE(0n, 109); ai.data = d;
    const cm = createMarket(P, { dex: DEX, market: mkt.kp.publicKey, mint: MINT, oracleAuth: oracAuth, params: { ...MARKET_PARAMS, maxStaleness } });
    return { adp, mkt, ixs: [adp.ix, mkt.ix, cm, ai], signers: [adp.kp, mkt.kp] };
  };
  const M1 = await mkMarket(FEED, 60n);
  await send(M1.ixs, M1.signers);
  const ADP = M1.adp.kp.publicKey, MKT = M1.mkt.kp.publicKey;
  const adpData = await acct(ADP);
  check("F3.adapter-pins-our-feed", new PublicKey(adpData.subarray(72, 104)).equals(FEED) && new PublicKey(adpData.subarray(128, 160)).equals(RP) && adpData[5] === 0 && adpData.readBigUInt64LE(288) === 5000n,
    `adapter ${ADP.toBase58()}: feedAccount = our FEED, feedOwner = relay program, feedType Custom(0), ewmaAlphaBps ${adpData.readBigUInt64LE(288)} (Toly's smoothing ON)`);
  const crankIx = (adp: PublicKey, mkt: PublicKey, feed: PublicKey) => adapterCrank(OA, { cfg: adp, market: mkt, feed, percolator: P });
  const pushIx = (cfg = CFG, feed = FEED, source = src.publicKey) => push(RP, { cfg, feed, source });
  // before any Push the adapter refuses (price 0 / stale)
  await expectFail("F3.crank-before-push", [crankIx(ADP, MKT, FEED)], [], null, "adapter crank on a FEED nobody has pushed yet");

  // ---------------- P: Push + Crank (R2)
  await writeSource(src.publicKey, 100_040_000n);
  await send([pushIx()], []);
  const f1 = parseFeed(await acct(FEED)), cc1 = parseRelayCfg(await acct(CFG)), slot1 = await slotNow();
  const srcConf = (100_040_000n * 4n) / 10_000n;
  check("P1.push-writes-source-exactly", f1.price === 100_040_000n && f1.conf === srcConf && f1.publishSlot > 0n && f1.publishSlot <= slot1 && cc1.pushCount === 1n && cc1.lastPushSlot === f1.publishSlot,
    `FEED price ${f1.price} (source 100040000), conf ${f1.conf} (source ${srcConf}), publishSlot ${f1.publishSlot}; pushCount ${cc1.pushCount}`);
  await send([pushIx(), crankIx(ADP, MKT, FEED)], []);
  const m1 = parseMarket(await acct(MKT));
  check("P2.adapter-crank-reads-our-feed", m1.markPrice === 100_040_000n && m1.lastOracleSlot > 0n, `Core mark ${m1.markPrice} == FEED price (first EWMA sample = spot; empty market snaps); lastOracleSlot ${m1.lastOracleSlot}`);

  // ---------------- RED rows
  await expectFail("P3.wrong-source-account", [pushIx(CFG, FEED, spoof.publicKey)], [], OERR.feedMismatch, "Push with a different Pyth account (price 150): Toly's parseOracleFeed pins the account key");
  { const o = await mkRelay(); await send(o.ixs, o.signers);
    await expectFail("P3.wrong-feed-account", [pushIx(CFG, o.feed.kp.publicKey, src.publicKey)], [], RERR.feedMismatch, "Push writing another relay's FEED through this cfg"); }
  { await writeSource(spoof.publicKey, 100_040_000n, undefined, Buffer.from(PYTH_FEED_IDS.ETH, "hex")); const t = await mkRelay({ srcKey: spoof.publicKey, feedId: FEED_ID });
    await expectFail("P3.init-wrong-feed-id", t.ixs, t.signers, OERR.badFeedId, "InitRelay pinning the BTC feed id on an account that carries the ETH feed id"); }
  { await writeSource(src.publicKey, 100_040_000n, undefined, Buffer.from(PYTH_FEED_IDS.ETH, "hex"));
    await expectFail("P3.push-wrong-feed-id", [pushIx()], [], OERR.badFeedId, "pinned source account now carries the ETH feed id (Toly's parser pins the id on every read)");
    await writeSource(src.publicKey, 100_040_000n); }
  await writeSource(src.publicKey, 100_040_000n, 100_040_000n / 20n); // conf 500 bps > maxConfBps 50
  await expectFail("P3.wide-confidence", [pushIx()], [], RERR.wideConf, "source confidence 500 bps > relay maxConfBps 50");
  await writeSource(src.publicKey, 100_040_000n);

  // ---------------- T: users trade through the relay-fed market
  const tokFor = async (owner: PublicKey) => createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" });
  const aliceTok = await tokFor(alice.publicKey), bobTok = await tokFor(bob.publicKey);
  for (const t of [aliceTok, bobTok]) await mintTo(conn, funder, MINT, t, funder, 1_000_000_000n, [], { commitment: "confirmed" });
  const pA = await newProgAcct(P, PORTFOLIO_SIZE), pB = await newProgAcct(P, PORTFOLIO_SIZE);
  await send([pA.ix, initPortfolio(P, { dex: DEX, portfolio: pA.kp.publicKey, owner: alice.publicKey }), pB.ix, initPortfolio(P, { dex: DEX, portfolio: pB.kp.publicKey, owner: bob.publicKey })], [pA.kp, alice, pB.kp, bob]);
  const DEP = 500_000_000n;
  await send([depositCollateral(P, V, { portfolio: pA.kp.publicKey, depositor: alice.publicKey, sourceToken: aliceTok, amount: DEP }), depositCollateral(P, V, { portfolio: pB.kp.publicKey, depositor: bob.publicKey, sourceToken: bobTok, amount: DEP })], [alice, bob]);
  const tradeIx = (mode: number, qty: bigint, mkt = MKT) => trade(P, { dex: DEX, market: mkt, longPortfolio: pA.kp.publicKey, longOwner: alice.publicKey, shortPortfolio: pB.kp.publicKey, shortOwner: bob.publicKey, mode, qty });
  const QTY = 10_000_000n;
  await writeSource(src.publicKey, 100_040_000n);
  await send([pushIx(), crankIx(ADP, MKT, FEED), tradeIx(TRADE_MODE.OPEN, QTY)], [alice, bob]);
  let mo = parseMarket(await acct(MKT));
  check("T1.open-through-relay", mo.oiLong === QTY && mo.oiShort === QTY, `alice long / bob short ${QTY} at mark ${mo.markPrice} (bundle: Push + adapter Crank + Trade)`);
  await conservation("T2.conservation-after-open");
  // price follows the source within Core's clamp: source +0.30% (60 bps > maxMoveBps 5 per slot): mark climbs in clamped steps
  const markPath: bigint[] = [mo.markPrice];
  await writeSource(src.publicKey, 100_340_000n);
  for (let i = 0; i < 4; i++) { await send([pushIx(), crankIx(ADP, MKT, FEED)], []); markPath.push(parseMarket(await acct(MKT)).markPrice); await sleep(450); }
  const steps = markPath.slice(1).map((p, i) => p - markPath[i]);
  const clampOk = steps.every((s, i) => s >= 0n && s <= (markPath[i] * 5n) / 10_000n);
  check("T3.mark-follows-source-within-clamp", clampOk && markPath[markPath.length - 1] > markPath[0] && markPath[markPath.length - 1] <= 100_340_000n,
    `source 100.34: mark path ${markPath.join(" -> ")}; every step in [0, floor(mark*5/1e4)] (Core clamp SimpleOps.lean:213-215 + Toly's EWMA)`);
  await conservation("T4.conservation-after-moves");

  // ---------------- H: guardian halt
  const before = { f: await acct(FEED), c: parseRelayCfg(await acct(CFG)) };
  await expectFail("H1.non-guardian-sethalt", [setHalt(RP, { cfg: CFG, guardian: stranger.publicKey, halt: true })], [stranger], RERR.notGuardian, "a stranger tries to halt");
  { const ix = setHalt(RP, { cfg: CFG, guardian: guardian.publicKey, halt: true }); ix.keys[1].isSigner = false;
    await expectFail("H1.guardian-must-sign", [ix], [], null, "guardian key passed but not signing"); }
  check("H1.nothing-changed", Buffer.compare(await acct(FEED), before.f) === 0 && parseRelayCfg(await acct(CFG)).halt === 0, "refused SetHalts changed neither FEED bytes nor cfg.halt");
  await send([setHalt(RP, { cfg: CFG, guardian: guardian.publicKey, halt: true })], [guardian]);
  const afterHalt = { f: await acct(FEED), c: parseRelayCfg(await acct(CFG)) };
  check("H2.sethalt-by-guardian", afterHalt.c.halt === 1 && Buffer.compare(afterHalt.f, before.f) === 0 && afterHalt.c.pushCount === before.c.pushCount && afterHalt.c.lastPushSlot === before.c.lastPushSlot,
    `halt=1; FEED bytes identical (R3: SetHalt writes no price); pushCount ${afterHalt.c.pushCount}`);
  await writeSource(src.publicKey, 100_340_000n);
  await expectFail("H3.push-while-halted", [pushIx()], [], RERR.halted, "Push while halted (R1)");
  check("H3.feed-untouched", Buffer.compare(await acct(FEED), before.f) === 0, "FEED bytes unchanged after the refused Push");
  const haltSlot = await slotNow(), lastPub = parseFeed(await acct(FEED)).publishSlot;
  // adapter crank still works while the FEED is within maxFeedAge (25 slots), then fails stale
  await waitUntilSlot(lastPub + ADAPTER_FEED_AGE + 2n);
  await expectFail("H4.crank-fails-stale", [crankIx(ADP, MKT, FEED)], [], OERR.feedStale, `adapter Crank once FEED is older than maxFeedAge ${ADAPTER_FEED_AGE} slots (OracleAdapter.lean:263-271)`);
  const mkAtHalt = parseMarket(await acct(MKT));
  // age past Core's maxStaleness (60): opens refused (106), reduce-only close works, wind-down startable (op 14)
  const lastOr = mkAtHalt.lastOracleSlot;
  await expectFail("H5.wind-down-not-yet", [startWindDown(P, { market: MKT })], [], 105, "StartWindDown before the oracle is maxStaleness old (Core 105)");
  await waitUntilSlot(lastOr + 60n + 3n);
  await expectFail("H5.open-refused-stale", [tradeIx(TRADE_MODE.OPEN, 1_000_000n)], [alice, bob], 106, "open trade after the mark is older than maxStaleness 60 (Core oracleStale 106)");
  await send([tradeIx(TRADE_MODE.CLOSE, 4_000_000n)], [alice, bob]);
  mo = parseMarket(await acct(MKT));
  check("H6.reduce-only-close-works", mo.oiLong === QTY - 4_000_000n && mo.oiShort === QTY - 4_000_000n, `mode-1 close of 4_000_000 on the stale market landed (Kernels.lean:1018-1022): OI ${mo.oiLong}/${mo.oiShort}`);
  await send([startWindDown(P, { market: MKT })], []);
  check("H7.wind-down-permissionless", parseMarket(await acct(MKT)).statusName === "WindDown", `Op 14 landed once age > maxStaleness: status ${parseMarket(await acct(MKT)).statusName}`);
  await conservation("H8.conservation-after-wind-down-start");

  // ---------------- U: resume before the oracle goes stale past maxStaleness (second market, same relay program)
  const src2 = await newSource(); await writeSource(src2.publicKey, 100_000_000n); await regSource(src2);
  const R2 = await mkRelay({ srcKey: src2.publicKey, rootIdx: Math.max(src2.idx, 0) }); await send(R2.ixs, R2.signers);
  const CFG2 = R2.cfg.kp.publicKey, FEED2 = R2.feed.kp.publicKey;
  const M2 = await mkMarket(FEED2, 300n); await send(M2.ixs, M2.signers);
  const ADP2 = M2.adp.kp.publicKey, MKT2 = M2.mkt.kp.publicKey;
  const push2 = () => push(RP, { cfg: CFG2, feed: FEED2, source: src2.publicKey });
  // fresh traders for M2 (alice/bob still hold a leg on the wound-down M1, whose oracle can no longer be refreshed)
  const carol = Keypair.generate(), dave = Keypair.generate();
  const carolTok = await tokFor(carol.publicKey), daveTok = await tokFor(dave.publicKey);
  for (const t of [carolTok, daveTok]) await mintTo(conn, funder, MINT, t, funder, 1_000_000_000n, [], { commitment: "confirmed" });
  const pC = await newProgAcct(P, PORTFOLIO_SIZE), pD = await newProgAcct(P, PORTFOLIO_SIZE);
  await send([pC.ix, initPortfolio(P, { dex: DEX, portfolio: pC.kp.publicKey, owner: carol.publicKey }), pD.ix, initPortfolio(P, { dex: DEX, portfolio: pD.kp.publicKey, owner: dave.publicKey })], [pC.kp, carol, pD.kp, dave]);
  await send([depositCollateral(P, V, { portfolio: pC.kp.publicKey, depositor: carol.publicKey, sourceToken: carolTok, amount: DEP }), depositCollateral(P, V, { portfolio: pD.kp.publicKey, depositor: dave.publicKey, sourceToken: daveTok, amount: DEP })], [carol, dave]);
  const trade2 = (mode: number, qty: bigint) => trade(P, { dex: DEX, market: MKT2, longPortfolio: pC.kp.publicKey, longOwner: carol.publicKey, shortPortfolio: pD.kp.publicKey, shortOwner: dave.publicKey, mode, qty });
  await writeSource(src2.publicKey, 100_000_000n);
  await send([push2(), crankIx(ADP2, MKT2, FEED2), trade2(TRADE_MODE.OPEN, QTY)], [carol, dave]);
  await send([setHalt(RP, { cfg: CFG2, guardian: guardian.publicKey, halt: true })], [guardian]);
  const pub2 = parseFeed(await acct(FEED2)).publishSlot;
  await waitUntilSlot(pub2 + ADAPTER_FEED_AGE + 2n);
  await expectFail("U1.halted-crank-stale", [crankIx(ADP2, MKT2, FEED2)], [], OERR.feedStale, "M2 halted: adapter crank stale");
  const stale2 = (await slotNow()) - parseMarket(await acct(MKT2)).lastOracleSlot;
  await send([setHalt(RP, { cfg: CFG2, guardian: guardian.publicKey, halt: false })], [guardian]);
  await writeSource(src2.publicKey, 100_200_000n);
  await send([push2(), crankIx(ADP2, MKT2, FEED2)], []);
  const mk2a = parseMarket(await acct(MKT2));
  check("U2.unhalt-resumes-oracle", stale2 < 300n && mk2a.markPrice > 100_000_000n && mk2a.markPrice <= 100_200_000n && parseRelayCfg(await acct(CFG2)).halt === 0,
    `unhalt after ${stale2} stale slots (< maxStaleness 300): Push + Crank landed, mark 100000000 -> ${mk2a.markPrice} (catching up to 100.20 within the clamp)`);
  await sleep(500);
  await send([refreshLeg(P, { dex: DEX, market: MKT2, portfolio: pC.kp.publicKey }), refreshLeg(P, { dex: DEX, market: MKT2, portfolio: pD.kp.publicKey }), push2(), crankIx(ADP2, MKT2, FEED2), trade2(TRADE_MODE.OPEN, 1_000_000n)], [carol, dave]);
  check("U3.open-after-unhalt", parseMarket(await acct(MKT2)).oiLong === QTY + 1_000_000n, `open trade after unhalt landed: OI ${parseMarket(await acct(MKT2)).oiLong}`);
  await conservation("U4.conservation-end");


  // =========================================================================================================
  // FR: mode 1 (relay = the market's oracleAuth): price clamp + premium funding from Core's own premiumEwma
  // =========================================================================================================
  const PREM_ZERO = 1n << 62n;
  const packFund = (dead: bigint, base: bigint, cap: bigint, decay = 0n) => base | (dead << 16n) | (cap << 32n) | (decay << 48n);
  const premOf = (b: Buffer) => b.readBigUInt64LE(352); // Market.premiumEwma @352 (Layout.lean:168)
  const KS = 10_000n, FUND_D = (1_000_000n * 72_000n) / KS; // the funding carry denominator, in K units (1/10,000 price unit; Core FUND_DEN_K)
  /** fix round 5: the reserve the relay holds back from the price step, min(pCap, owed) rounded up to price units, at most maxAllowed / 2 (Lean `reserveOf`, `unitsCeil`) */
  const reserveOf = (pCapK: bigint, oWK: bigint, maxA: bigint): bigint => { const m = pCapK < oWK ? pCapK : oWK, r = (m + KS - 1n) / KS, h = maxA / 2n; return r < h ? r : h; };
  /** fix round 8: TS mirror of Lean `pricePlanU` (reserve cut to the lag budget lc = min(ceil(5 bp), maxAllowed / 2); 0 beyond maxAllowed + lc); trackLim = dist >= the hold threshold (halved: the
   *  reserved room; else min(ceil(5 bp), reserved room)); step = min(dist, maxAllowed - reserve) */
  const planOf = (oldP: bigint, dist: bigint, maxA: bigint, pCap: bigint, oW: bigint, halved: boolean) => {
    const holdCap = (oldP * 5n + 9_999n) / 10_000n, half = maxA / 2n, lc = holdCap < half ? holdCap : half, r0 = reserveOf(pCap, oW, maxA);
    const r = dist > maxA + lc ? 0n : (r0 < maxA + lc - dist ? r0 : maxA + lc - dist), room = maxA > r ? maxA - r : 0n;
    const thr = halved ? room : (holdCap < room ? holdCap : room);
    return { reserve: r, room, thr, lc, holdCap, trackLim: dist >= thr, step: dist < room ? dist : room };
  };
  /** independent TS re-implementation of the spec formula (specs/feed-relay.md "Lean design" + "Funding carry and crank gate") incl.
   *  r1 fixes (decay-aware average premium, carry) and the r2 fixes (FULL carry netted by sign and kept up to capHold whole units;
   *  cap gate until maxStaleness - max(1, maxStaleness/8) since fix round 3). Signed amounts are plain BigInts here (longs pay = positive), unlike the runtime's pairs.
   *  Returns [fundSign, fundK, rate, carryOut, owedWhole, rateSign, need, held, carrySignOut, accrual, trackLim, fits, pCap, capHold, holdDt]. */
  function expectFund(a: { oldP: bigint; prem: bigint; fundingCfg: bigint; mult: bigint; dt: bigint; maxMove: bigint; diff: bigint; dist?: bigint; empty: boolean; carry?: bigint; carrySign?: number; maxStal?: bigint; minFundDt?: bigint; priceUnchanged?: boolean }): [number, bigint, bigint, bigint, bigint, number, bigint, boolean, number, bigint, boolean, boolean, bigint, bigint, bigint] {
    const stored = a.prem === 0n ? PREM_ZERO : a.prem, dead = (a.fundingCfg >> 16n) & 0xffffn, base = a.fundingCfg & 0xffffn, cap = ((a.fundingCfg >> 32n) & 0xffffn) * 100n, S = (a.fundingCfg >> 48n) & 0xffffn;
    const pos = stored >= PREM_ZERO; let abs = pos ? stored - PREM_ZERO : PREM_ZERO - stored;
    // Core decays the premium linearly over S slots at the END of each update; the relay charges the time-weighted average over the elapsed dt
    if (S !== 0n && a.dt !== 0n) abs = a.dt <= S ? (abs * (2n * S - a.dt)) / (2n * S) : (abs * S) / (2n * a.dt);
    const mag = ((abs > dead ? abs - dead : 0n) * a.mult) / 10_000n;
    let sign = 0, rate: bigint;
    if (pos) rate = mag + base; else if (base >= mag) rate = base - mag; else { rate = mag - base; sign = 1; }
    if (rate > cap) rate = cap;
    const maxAllowed = (a.oldP * a.maxMove) / (a.dt === 1n && a.maxMove > 1n ? 20_000n : 10_000n);
    const rem = (maxAllowed > a.diff ? maxAllowed - a.diff : 0n) * KS, dtCap = a.dt < 720_000n ? a.dt : 720_000n;
    const pCap = dtCap === 0n ? 0n : (a.oldP * (cap * dtCap)) / FUND_D;
    const byCfg = rem === 0n ? 0n : pCap;
    const fundCap = byCfg < rem ? byCfg : rem;
    const maxStal = a.maxStal ?? 600n, holdDt = holdSlots(maxStal), holdCap = holdDt < 720_000n ? holdDt : 720_000n; // fix round 3: maxStal - max(1, maxStal/8)
    const capHold = holdCap === 0n ? 0n : (a.oldP * (cap * holdCap)) / FUND_D, keepMax = capHold < (1n << 27n) * KS ? capHold : (1n << 27n) * KS;
    const active = !(a.empty || a.fundingCfg === 0n);
    const accr = active && rate !== 0n && dtCap !== 0n ? a.oldP * rate * dtCap : 0n;
    const cIn = active ? (a.carry ?? 0n) : 0n, cDir = a.carrySign ?? 0;
    const sv = (d: number, x: bigint) => (d === 0 ? x : -x);
    const net = sv(cDir, cIn) + sv(sign, accr), o = net < 0n ? -net : net;
    const oDir = cDir === sign ? sign : cIn >= accr ? cDir : sign;
    const oW = o / FUND_D, oF = o % FUND_D;
    const f = oW < fundCap ? oW : fundCap;
    const keepW = oW - f < keepMax ? oW - f : keepMax;
    const carryOut = active ? keepW * FUND_D + oF : 0n;
    const cW = cIn / FUND_D, need = oW > cW ? oW - cW : 0n;
    // fix round 6 (council r6 veto, #2, #4): the hold needs the source within one reserved step (`!trackLim`; the reserved step is
    // min(dist, room), so dist >= room <=> the mark moved the whole room), the next slot to fit (2 pCap(dt+1) <= maxAllowed at the full
    // clamp) and Core's cap below 256 units; a crank before holdDt that moves nothing and pays nothing while funding is owed is refused (no-op)
    // fix round 8: trackLim from the price plan at the source distance `dist` (callers that omit it moved the source less than one reserved
    // room, so the step taken IS the distance)
    const trackLim = planOf(a.oldP, a.dist ?? a.diff, maxAllowed, pCap, oW, a.dt === 1n && a.maxMove > 1n && !a.empty).trackLim;
    const maxFull = (a.oldP * a.maxMove) / 10_000n, dtNext = dtCap < 720_000n ? dtCap + 1n : dtCap, fits = ((a.oldP * (cap * dtNext)) / FUND_D + KS - 1n) / KS <= maxFull >> 1n;
    // fix round 7 (council r7 #5): the no-op hold needs Core to be able to pay a unit within holdDt (capHold > 0), else the minFundDt rule
    const noopHeld = a.dt < holdDt && (a.priceUnchanged ?? false) && f === 0n && o !== 0n && capHold > 0n;   // only while funding is owed (netted carry != 0)
    // round 7 (H2): inside the band a crank that would pay 0 while whole units are owed is held as well
    const capHeld = a.dt < holdDt && !trackLim && fits && pCap < 256n && capHold > 0n && ((rem > 0n && pCap <= rem && pCap < need) || (f === 0n && oW > 0n));
    // fix round 4 (council r4 #2): a halved dt = 1 crank is refused unless Core's cap pays its new whole units (no exemption); round 7 (r7 #4, G10):
    // and whenever the source is a half-clamp room away (it lands one slot later with the full clamp)
    const halvedHeld = a.dt === 1n && a.maxMove > 1n && !a.empty && a.dt < holdDt && ((pCap < rem ? pCap : rem) < need || trackLim);
    // fix round 9 (council r9 #1): the hold-distance rule (G15, spec §Theorems G15), mirrored: the target < ceil(5 bp) from the mark
    const nearHd = (a.dist ?? a.diff) < (a.oldP * 5n + 9_999n) / 10_000n || farTrack(a.oldP, (a.dist ?? a.diff), maxAllowed, (a.oldP * a.maxMove) / 10_000n, a.dt === 1n && a.maxMove > 1n && !a.empty, trackLim);   // fix round 9b: + the bounded far tracking hold
    const held = (a.dt === 1n && a.maxMove > 1n && !a.empty && maxAllowed === 0n) || (nearHd && ((a.dt < (a.minFundDt ?? 1n) && (a.priceUnchanged ?? false)) || noopHeld || capHeld || halvedHeld));   // #405: a half step of 0 units is held (FR-HD6)
    return [f === 0n ? 0 : oDir, f, rate, carryOut, oW, sign, need, held, active ? oDir : 0, accr, trackLim, fits, pCap, capHold, holdDt];
  }
  const eqOfP = async (k: PublicKey) => { const f = parsePortfolio(await acct(k)); return f.capital + f.totalLockedMm + f.legs.reduce((a, l) => a + l.posPnl, 0n); };
  /** settle both legs to the current K index (funding is applied lazily) and return both equities */
  const settledEq = async (mkt: PublicKey, pr: { pa: PublicKey; pb: PublicKey }) => { await send([refreshLeg(P, { dex: DEX, market: mkt, portfolio: pr.pa }), refreshLeg(P, { dex: DEX, market: mkt, portfolio: pr.pb })], []); return { l: await eqOfP(pr.pa), s: await eqOfP(pr.pb) }; };
  async function newPair() {
    const a = Keypair.generate(), b = Keypair.generate();
    const at = await tokFor(a.publicKey), bt = await tokFor(b.publicKey);
    for (const t of [at, bt]) await mintTo(conn, funder, MINT, t, funder, 1_000_000_000n, [], { commitment: "confirmed" });
    const pa = await newProgAcct(P, PORTFOLIO_SIZE), pb = await newProgAcct(P, PORTFOLIO_SIZE);
    await send([pa.ix, initPortfolio(P, { dex: DEX, portfolio: pa.kp.publicKey, owner: a.publicKey }), pb.ix, initPortfolio(P, { dex: DEX, portfolio: pb.kp.publicKey, owner: b.publicKey })], [pa.kp, a, pb.kp, b]);
    await send([depositCollateral(P, V, { portfolio: pa.kp.publicKey, depositor: a.publicKey, sourceToken: at, amount: DEP }), depositCollateral(P, V, { portfolio: pb.kp.publicKey, depositor: b.publicKey, sourceToken: bt, amount: DEP })], [a, b]);
    return { a, b, pa: pa.kp.publicKey, pb: pb.kp.publicKey };
  }
  // fix round 9: the relay root holds ROOT_MAX = 56 sources; rows added in round 9 reuse the registered source of a FINISHED row (never
  // written again by it), so the run registers no more sources than before (a 57th RegisterSource is refused: InitRelay then fails 976)
  const spareSrc: Src[] = [];
  async function relay1Market(o: { fundingCfg: bigint; mult: bigint; minFundDt?: bigint; alpha?: bigint; srcPrice?: bigint; oracleAuthOverride?: PublicKey; maxStaleness?: bigint; initPrice?: bigint; maxMove?: bigint; mmBps?: bigint; reuse?: boolean }) {
    const reused = o.reuse ? spareSrc.shift() : undefined;
    const cfg = await newProgAcct(RP, RELAY_CFG_SIZE), mkt = await newProgAcct(P, MARKET_SIZE), srcK = reused ?? await newSource();
    const [pda, bump] = deriveRelayPda(RP, cfg.kp.publicKey);
    await writeSource(srcK.publicKey, o.srcPrice ?? o.initPrice ?? 100_000_000n); if (!reused) await regSource(srcK);
    const cm = createMarket(P, { dex: DEX, market: mkt.kp.publicKey, mint: MINT, oracleAuth: o.oracleAuthOverride ?? pda, params: { ...MARKET_PARAMS, initPrice: o.initPrice ?? MARKET_PARAMS.initPrice, maxMoveBps: o.maxMove ?? MARKET_PARAMS.maxMoveBps, maxStaleness: o.maxStaleness ?? 600n, fundingCfg: o.fundingCfg, tradeFeeBps: 2n, ...(o.mmBps ? { mmBps: o.mmBps, imBps: 2n * o.mmBps } : {}), rewardRecipient: stranger.publicKey } });
    const ini = initRelay(RP, { cfg: cfg.kp.publicKey, percolator: P, source: srcK.publicKey, guardian: guardian.publicKey, feedOrMarket: mkt.kp.publicKey,
      params: { sourceType: SOURCE_PYTH_V2, mode: 1, maxSourceAge: SRC_AGE, maxConfBps: 50n, feedId: FEED_ID, pdaBump: bump, ewmaAlphaBps: o.alpha ?? 0n, ewmaMaxDevBps: 500n, multBps: o.mult, minFundDt: o.minFundDt ?? 1n, rootIdx: Math.max(srcK.idx, 0) } });
    return { cfg, mkt, srcK, pda, bump, ixs: [cfg.ix, mkt.ix, cm, ini], signers: [cfg.kp, mkt.kp], CFG: cfg.kp.publicKey, MKT: mkt.kp.publicKey };
  }
  const crankR = (m: { CFG: PublicKey; MKT: PublicKey; srcK: { publicKey: PublicKey }; pda: PublicKey }) => crank(RP, { cfg: m.CFG, market: m.MKT, source: m.srcK.publicKey, relayPda: m.pda, percolator: P });
  /** fix round 7 (council r7 veto): a crank the gate refuses is a HOLD: the transaction succeeds, Core is not called, `crankCount` and the market
   *  are unchanged, the program logs EVT_HOLD (127 = "0x7f") and only the EWMA + its slot tag may change. One attempt: "landed", "held",
   *  "same-slot" (Core 126: a second update in one slot), "stale" (source older than maxSourceAge, 0x12c) or "refused" (tooSoon 971: the r6/r7
   *  ELFs' failing hold, never the fixed relay's); anything else throws. */
  async function tryCrank(m: { CFG: PublicKey; MKT: PublicKey; srcK: { publicKey: PublicKey }; pda: PublicKey }, extra: TransactionInstruction[] = [], signers: Keypair[] = []): Promise<{ r: "landed" | "held" | "same-slot" | "stale" | "refused"; slot: bigint; logs: string[] }> {
    const c0 = parseRelayCfg(await acct(m.CFG)).crankCount;
    let sig: string;
    try { sig = await send([crankR(m), ...extra], signers); } catch (e: any) {
      const msg = `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`;
      if (/custom program error: 0x7e\b/i.test(msg)) return { r: "same-slot", slot: 0n, logs: [] };
      if (/custom program error: 0x12c\b/i.test(msg)) return { r: "stale", slot: 0n, logs: [] };
      if (/custom program error: 0x3cb\b/i.test(msg)) return { r: "refused", slot: 0n, logs: [] };   // r6/r7 ELFs: a hold FAILED the transaction (tooSoon 971); kept so RED runs finish
      throw e;
    }
    const tx = await conn.getTransaction(sig, { commitment: "confirmed", maxSupportedTransactionVersion: 0 });
    const slot = BigInt(tx?.slot ?? 0), logs = tx?.meta?.logMessages ?? [];
    const landed = parseRelayCfg(await acct(m.CFG)).crankCount > c0;
    if (!landed && !logs.some((l) => /Program log: 0x7f, /.test(l))) throw new Error(`crank neither landed nor logged EVT_HOLD (0x7f): ${logs.join(" | ").slice(0, 300)}`);
    return { r: landed ? "landed" : "held", slot, logs };
  }
  /** the keeper's crank: retried a slot later while the relay holds it (price-unchanged before minFundDt, Core's per-update cap cannot pay its new
   *  whole units, a no-op while funding is owed, or a halved dt = 1 crank one half-clamp away) or Core refuses a same-slot update (126). `extra`
   *  instructions are bundled with the FIRST crank that does not fail (a hold no longer fails the transaction, so they run exactly once).
   *  Returns the number of attempts before the landing. Any other error is thrown. */
  async function crankLand(m: { CFG: PublicKey; MKT: PublicKey; srcK: { publicKey: PublicKey }; pda: PublicKey }, extra: TransactionInstruction[] = [], signers: Keypair[] = [], tries = 400, refresh?: () => Promise<void>) {
    let pend = extra;
    for (let i = 0; ; i++) {
      const t = await tryCrank(m, pend, pend.length ? signers : []);
      if (t.r === "landed" || t.r === "held") pend = [];
      if (t.r === "landed") return i;
      if (i >= tries) throw new Error(`crank not landed after ${tries} attempts (last: ${t.r})`);
      await sleep(400);
      if (t.r === "stale" || (refresh && i % 20 === 19)) await refresh?.();   // a held crank can outlast the 60 s source age (rate == cap: the hold is the normal state): print again
    }
  }
  /** a held crank: the transaction SUCCEEDS (r6/r7 ELFs: tooSoon 971), the market account is byte-identical (no Core CPI), crankCount is unchanged and
   *  the cfg differs at most in ewmaPrice (296..303) and ewmaTag (348..351), and not at all when alpha = 0. */
  async function expectHeld(id: string, m: { CFG: PublicKey; MKT: PublicKey; srcK: { publicKey: PublicKey }; pda: PublicKey }, why: string, extra: TransactionInstruction[] = [], signers: Keypair[] = []) {
    const cB = Buffer.from(await acct(m.CFG)), mB = Buffer.from(await acct(m.MKT));
    let t: Awaited<ReturnType<typeof tryCrank>> | null = null, err = "";
    try { t = await tryCrank(m, extra, signers); } catch (e: any) { const mm = /custom program error: 0x([0-9a-f]+)/i.exec(`${e?.message ?? e} ${(e?.logs ?? []).join(" ")}`); err = mm ? `refused ${parseInt(mm[1], 16)}` : String(e?.message ?? e).slice(0, 120); }
    const cA = await acct(m.CFG), mA = await acct(m.MKT), alpha = parseRelayCfg(cB).ewmaAlphaBps;
    const mask = (b: Buffer) => { const c = Buffer.from(b); c.fill(0, 296, 304); c.fill(0, 348, 352); return c; };
    const cfgOk = alpha === 0n ? Buffer.compare(cA, cB) === 0 : Buffer.compare(mask(cA), mask(cB)) === 0;
    const mktOk = extra.length > 0 ? parseMarket(mA).lastOracleSlot === parseMarket(mB).lastOracleSlot && parseMarket(mA).markPrice === parseMarket(mB).markPrice : Buffer.compare(mA, mB) === 0;
    check(id, t?.r === "held" && cfgOk && mktOk, `${why}: ${t ? (t.r === "refused" ? "FAILED with tooSoon 971" : t.r) : err} (want: held, tx succeeds, EVT_HOLD logged); market ${extra.length ? "oracle slot / mark" : "bytes"} ${mktOk ? "unchanged" : "CHANGED"}; cfg ${cfgOk ? (alpha === 0n ? "byte-identical" : "unchanged but EWMA + tag") : "CHANGED"}`);
    return t;
  }
  /** fix round 9 (council r9 #3): a send the run cannot continue without; a failure is a NAMED failing row (with the program error) before the
   *  harness stops, so mutants such as stub / emptyfund / nocap are killed by a row, not only by FATAL */
  async function rowSend(id: string, why: string, ixs: TransactionInstruction[], signers: Keypair[] = []) {
    try { return await send(ixs, signers); } catch (e: any) {
      const mm = /custom program error: 0x([0-9a-f]+)/i.exec(`${e?.message ?? e} ${(e?.logs ?? []).join(" ")}`);
      check(id, false, `${why}: FAILED ${mm ? `with ${parseInt(mm[1], 16)}` : String(e?.message ?? e).slice(0, 120)}`); throw e;
    }
  }
  /** Core's net funding in K units (1/10,000 price unit): kLong - K_ZERO = +(mark - initPrice) * 10,000 + F, kShort the negative. The CLI's oracleFundingNetE6
   *  returns null unless F is a whole price unit, so it is read here. null = a side was ADL-reduced or the two indexes are not opposite. */
  const fundNet = async (mkt: PublicKey, initPrice = 100_000_000n) => { const k = parseMarket(await acct(mkt)); return k.adlLong !== ADL_ONE || k.adlShort !== ADL_ONE || k.kLong - K_ZERO !== K_ZERO - k.kShort ? null : k.kLong - K_ZERO - (k.markPrice - initPrice) * KS; };
  const SEND_FUND_Q = 10_000_000n;

  /** one funding scenario: empty-market crank, open at exec = mark*(1+execBps/1e4), wait, crank (price unchanged), compare with the formula and Core's K-index */
  async function scenario(id: string, o: { fundingCfg: bigint; mult: bigint; execBps: bigint; qty?: bigint; waitSlots?: bigint; expectSign: number | "zero"; note: string }) {
    const m = await relay1Market({ fundingCfg: o.fundingCfg, mult: o.mult });
    await send(m.ixs, m.signers);
    const c0 = parseRelayCfg(await acct(m.CFG)), mk0 = parseMarket(await acct(m.MKT));
    check(`${id}.init-mode1`, c0.mode === 1 && c0.market.equals(m.MKT) && c0.marketId === mk0.marketId && mk0.oracleAuth.equals(m.pda) && c0.pdaBump === m.bump && c0.multBps === o.mult,
      `relay cfg ${m.CFG.toBase58().slice(0, 8)}… mode 1 bound to market ${m.MKT.toBase58().slice(0, 8)}… (id ${mk0.marketId}); market.oracleAuth == PDA["frly", cfg] ${m.pda.toBase58().slice(0, 8)}…`);
    // FR-Z1: empty market: crank lands with (fundSign, fundK) = (0, 0)
    await rowSend(`${id}.Z1-empty-crank-lands`, "the first crank of an empty mode-1 market (sends fundK 0)", [crankR(m)]);
    const z = parseRelayCfg(await acct(m.CFG)), zm = parseMarket(await acct(m.MKT));
    check(`${id}.Z1-empty-no-funding`, z.crankCount === 1n && z.cumFundK === 0n && zm.lastOracleSlot > mk0.lastOracleSlot, `empty market crank landed, cumFundK ${z.cumFundK} (Core would reject any funding here: SimpleOps.lean:209-212)`);
    const pr = await newPair(), Q = o.qty ?? SEND_FUND_Q;
    const execP = (100_000_000n * (10_000n + o.execBps)) / 10_000n;
    // 4 equal fills at exec != mark: Core's premiumEwma moves by min(qty/oiAfter, 25%) of the (clamped) exec-vs-mark gap per fill, only on fee-charging opens (Kernels.lean:995-1003)
    for (let i = 0; i < 4; i++) await crankLand(m, [trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: Q / 4n, execPrice: execP })], [pr.a, pr.b]);
    const m1 = await acct(m.MKT), mk1 = parseMarket(m1);
    check(`${id}.premium-built`, mk1.oiLong === Q && (o.expectSign === "zero" || (o.expectSign === 0 ? premOf(m1) > PREM_ZERO : premOf(m1) < PREM_ZERO)), `open ${Q} at exec ${execP} vs mark ${mk1.markPrice}: Core premiumEwma ${premOf(m1) - PREM_ZERO} (E6, 100 = 1 bps)`);
    await waitUntilSlot((await slotNow()) + (o.waitSlots ?? 40n));
    const eq0 = await settledEq(m.MKT, pr), F0 = await fundNet(m.MKT), cfgB = parseRelayCfg(await acct(m.CFG));
    const pre = await acct(m.MKT), pm = parseMarket(pre);
    const held = await crankLand(m);
    const post = parseMarket(await acct(m.MKT)), cfgA = parseRelayCfg(await acct(m.CFG)), F1 = await fundNet(m.MKT);
    const dt = post.lastOracleSlot - pm.lastOracleSlot;
    const [wantSign, wantF, rate, wantCarry] = expectFund({ oldP: pm.markPrice, prem: premOf(pre), fundingCfg: o.fundingCfg, mult: o.mult, dt, maxMove: pm.maxMoveBps, maxStal: pm.maxStaleness, diff: post.markPrice - pm.markPrice, empty: false, carry: cfgB.fundCarry, carrySign: cfgB.carrySign });
    const sent = cfgA.cumFundK - cfgB.cumFundK, eq1 = await settledEq(m.MKT, pr);
    check(`${id}.M1-size-exact`, sent === wantF && post.markPrice === pm.markPrice, `dt ${dt} slots: relay sent fundK ${sent} == formula ${wantF} (rate ${rate} E6/8h from premium ${premOf(pre) - PREM_ZERO}, mult ${o.mult}, carry in ${cfgB.fundCarry}); price unchanged ${post.markPrice}; ${held} held attempt(s) before it landed`);
    check(`${id}.K0-carry-exact`, cfgA.fundCarry === wantCarry, `carry out ${cfgA.fundCarry} == formula ${wantCarry}; direction byte ${cfgA.carrySign}`);
    const dF = F1! - F0!;
    if (o.expectSign === "zero") {
      check(`${id}.D1-no-funding`, sent === 0n && dF === 0n && eq1.l === eq0.l && eq1.s === eq0.s, `fundK 0; Core net funding unchanged (${F0} -> ${F1}); long/short equity unchanged`);
    } else {
      const want = wantSign === 0 ? -wantF : wantF;
      const longDelta = eq1.l - eq0.l, shortDelta = eq1.s - eq0.s, atoms = (Q * wantF) / (1_000_000n * KS);
      const near = (x: bigint, y: bigint) => x >= y - 2n && x <= y + 2n;
      const signOk = o.expectSign === wantSign && sent > 0n;
      check(`${id}.S-sign-and-money`, signOk && dF === want && (wantSign === 0 ? near(longDelta, -atoms) && near(shortDelta, atoms) : near(longDelta, atoms) && near(shortDelta, -atoms)),
        `${wantSign === 0 ? "longs pay" : "shorts pay"}: Core K-index net funding ${F0} -> ${F1} (Δ ${dF}, want ${want}); long equity ${longDelta >= 0n ? "+" : ""}${longDelta}, short equity ${shortDelta >= 0n ? "+" : ""}${shortDelta} (qty ${Q}: want ∓${atoms} = qty·fundK/(1e6·1e4))`);
      check(`${id}.conserved-between-sides`, longDelta + shortDelta >= -2n && longDelta + shortDelta <= 2n, `long Δ + short Δ = ${longDelta + shortDelta} (ADL/rounding dust ≤ 2 atoms); funding moved money, did not create it`);
    }
    await conservation(`${id}.conservation`);
    return { ...m, rate, sent };
  }
  const FC = packFund(100n, 0n, 100n);           // deadband 1 bps, base 0, cap 1%/8h, no decay
  // r8 #3 (mutants killed only by the formula mirror or a stall): named rows whose expectation is a literal outcome, not the TS formula.
  // Run before FR-S1 so noopnoowes / noopnofe0 fail here by name, before their first scenario stalls (fix8).
  // FR-NO1: a flat crank with NOTHING owed (rate 0, carry 0) lands (the no-op hold needs `owes`; mutant noopnoowes holds it).
  // FR-NO2: a flat crank that PAYS (rate 0.95 cap, Core's cap covers the new units) lands and pays (the no-op hold needs fundK == 0; noopnofe0 holds it).
  // (fix round 9, council r9 #3: stub / emptyfund die here first, so this snap crank is the named row, not a FATAL)
  for (const [id, base] of [["FR-NO1", 0n], ["FR-NO2", 9_500n]] as const) {
    const m = await relay1Market({ fundingCfg: packFund(0n, base, 100n), mult: 10_000n, minFundDt: 1n });
    await send(m.ixs, m.signers); await rowSend(`${id}.Z1-empty-crank-lands`, "the first crank of an empty mode-1 market (sends fundK 0)", [crankR(m)]);
    const pr = await newPair();
    await send([trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: SEND_FUND_Q })], [pr.a, pr.b]);
    await waitUntilSlot(parseMarket(await acct(m.MKT)).lastOracleSlot + 10n);
    const k0 = parseMarket(await acct(m.MKT)), c0 = parseRelayCfg(await acct(m.CFG)), t = await tryCrank(m), k1 = parseMarket(await acct(m.MKT)), c1 = parseRelayCfg(await acct(m.CFG));
    const sent = c1.cumFundK - c0.cumFundK, flat = k1.markPrice === k0.markPrice;
    if (id === "FR-NO1") check(`${id}.flat-nothing-owed-lands`, t.r === "landed" && flat && sent === 0n && c0.fundCarry === 0n && c1.fundCarry === 0n && c1.crankCount === c0.crankCount + 1n,
      `rate 0, carry ${c0.fundCarry}, flat source, ${k1.lastOracleSlot - k0.lastOracleSlot} slots after the last update: crank ${t.r} (want landed: nothing is owed, so the no-op hold does not apply), sent ${sent}`);
    else check(`${id}.flat-paying-crank-lands`, t.r === "landed" && flat && sent > 0n && c1.crankCount === c0.crankCount + 1n,
      `rate 0.95 cap, flat source, ${k1.lastOracleSlot - k0.lastOracleSlot} slots after the last update: crank ${t.r} (want landed and paying: the no-op hold is only for a crank that pays 0), sent ${sent}`);
    spareSrc.push(m.srcK);   // finished: FR-NO3 / FR-HH1 / FR-HH2 reuse it
  }
  // FR-NO3 (fix round 9, mutant noopnopu: a literal row; under the r9 near rule its extra holds stay inside H, so no bound row sees it):
  // the FR-B0 market ($0.004, 0.005%/8h, cap 0.01%/8h, maxStaleness 60: capHold 1 K unit, Core's cap over a few slots 0) with only a fractional
  // carry owed and the source 1 atom (< H 2) above the mark. The no-op hold is only for a FLAT crank: this one moves the price, pays 0
  // and LANDS (the mark takes the source). noopnopu (no-op hold without priceUnchanged) holds it and leaves the mark behind.
  {
    const m = await relay1Market({ fundingCfg: packFund(0n, 50n, 1n), mult: 10_000n, minFundDt: 1n, initPrice: 4_000n, maxStaleness: 60n, maxMove: 100n, mmBps: 600n, reuse: true });
    await send(m.ixs, m.signers); await rowSend("FR-NO3.Z1-empty-crank-lands", "the first crank of an empty mode-1 market (sends fundK 0)", [crankR(m)]);
    const pr = await newPair();
    await send([trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: SEND_FUND_Q })], [pr.a, pr.b]);
    await waitUntilSlot(parseMarket(await acct(m.MKT)).lastOracleSlot + 2n);
    const k0 = parseMarket(await acct(m.MKT)); await writeSource(m.srcK.publicKey, k0.markPrice + 1n);
    const c0 = parseRelayCfg(await acct(m.CFG)), t = await tryCrank(m), k1 = parseMarket(await acct(m.MKT)), c1 = parseRelayCfg(await acct(m.CFG));
    const dt = k1.lastOracleSlot - k0.lastOracleSlot, sent = c1.cumFundK - c0.cumFundK;
    check("FR-NO3.moving-zero-pay-crank-lands", t.r === "landed" && k1.markPrice === k0.markPrice + 1n && sent === 0n && c0.fundCarry < FUND_D && c1.crankCount === c0.crankCount + 1n,
      `$0.004 0.005%/8h, carry ${c0.fundCarry} (< 1 K unit ${FUND_D}), source +1 atom (H ${(k0.markPrice * 5n + 9_999n) / 10_000n}): crank ${t.r}, dt ${dt}, mark ${k0.markPrice} -> ${k1.markPrice}, sent ${sent} (want landed, mark +1, sent 0: the no-op hold is only for a flat crank)`);
    spareSrc.push(m.srcK);
  }
  await scenario("FR-S1", { fundingCfg: FC, mult: 10_000n, execBps: 4n, expectSign: 0, note: "mark above index" });
  await scenario("FR-S2", { fundingCfg: FC, mult: 10_000n, execBps: -4n, expectSign: 1, note: "mark below index" });
  await scenario("FR-D1", { fundingCfg: packFund(500n, 0n, 100n), mult: 10_000n, execBps: 1n, expectSign: "zero", note: "|premium| <= deadband" });
  // FR-B1: base interest with zero premium (exec == mark): longs pay `base`
  {
    const m = await relay1Market({ fundingCfg: packFund(0n, 50n, 100n), mult: 10_000n });
    await send(m.ixs, m.signers); await send([crankR(m)], []);
    const pr = await newPair();
    await send([crankR(m), trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: SEND_FUND_Q })], [pr.a, pr.b]);
    await waitUntilSlot((await slotNow()) + 40n);
    const pre = await acct(m.MKT), pm = parseMarket(pre), F0 = await fundNet(m.MKT), cB = parseRelayCfg(await acct(m.CFG));
    await send([crankR(m)], []);
    const post = parseMarket(await acct(m.MKT)), cA = parseRelayCfg(await acct(m.CFG)), F1 = await fundNet(m.MKT), dt = post.lastOracleSlot - pm.lastOracleSlot;
    const [ws, wf] = expectFund({ oldP: pm.markPrice, prem: premOf(pre), fundingCfg: packFund(0n, 50n, 100n), mult: 10_000n, dt, maxMove: pm.maxMoveBps, maxStal: pm.maxStaleness, diff: 0n, empty: false, carry: cB.fundCarry, carrySign: cB.carrySign });
    check("FR-B1.base-interest", wf > 0n && ws === 0 && cA.cumFundK - cB.cumFundK === wf && F1! - F0! === -wf, `premium 0, baseIntE6 50: dt ${dt}, fundK ${cA.cumFundK - cB.cumFundK} == formula ${wf}; longs paid (net funding Δ ${F1! - F0!})`);
    // FR-H1: halt blocks Crank for the oracleAuth class; Core's mark ages; unhalt resumes
    await send([setHalt(RP, { cfg: m.CFG, guardian: guardian.publicKey, halt: true })], [guardian]);
    await expectFail("FR-H1.crank-halted", [crankR(m)], [], RERR.halted, "Crank while halted: no CPI, Core's mark is not touched");
    check("FR-H1.core-untouched", parseMarket(await acct(m.MKT)).lastOracleSlot === post.lastOracleSlot, `lastOracleSlot still ${post.lastOracleSlot}`);
    await send([setHalt(RP, { cfg: m.CFG, guardian: guardian.publicKey, halt: false })], [guardian]);
    const heldU = await crankLand(m);   // round 6: a flat crank owing a carry fraction that pays 0 is held until it pays or holdDt
    check("FR-H1.unhalt-resumes", parseMarket(await acct(m.MKT)).lastOracleSlot > post.lastOracleSlot, `after unhalt Crank lands again (${heldU} no-op attempt(s) held first)`);
    // RED rows on this mode-1 relay
    await expectFail("FR-R1.push-on-mode1", [push(RP, { cfg: m.CFG, feed: FEED, source: m.srcK.publicKey })], [], RERR.wrongMode, "Push (mode-0 op) on a mode-1 cfg");
    await expectFail("FR-R2.crank-on-mode0", [crank(RP, { cfg: CFG, market: MKT, source: src.publicKey, relayPda: m.pda, percolator: P })], [], RERR.wrongMode, "Crank on a mode-0 cfg");
    { const bad = deriveRelayPda(RP, Keypair.generate().publicKey)[0];
      await expectFail("FR-R3.wrong-relay-pda", [crank(RP, { cfg: m.CFG, market: m.MKT, source: m.srcK.publicKey, relayPda: bad, percolator: P })], [], RERR.badPda, "Crank with a PDA derived from another cfg"); }
    await expectFail("FR-R4.wrong-market", [crank(RP, { cfg: m.CFG, market: MKT2, source: m.srcK.publicKey, relayPda: m.pda, percolator: P })], [], RERR.marketMismatch, "Crank pointed at another market");
    await expectFail("FR-R5.non-guardian-halt-mode1", [setHalt(RP, { cfg: m.CFG, guardian: stranger.publicKey, halt: true })], [stranger], RERR.notGuardian, "stranger halts the mode-1 relay");
    // ID7 (fix round 3): retiring a mode-1 relay's source stops its Crank (fail closed: Core's mark ages exactly as under a halt)
    const lastBefore = parseMarket(await acct(m.MKT)).lastOracleSlot;
    let ok = true; try { await send([retireSource(RP, { registrar: registrar.publicKey, idx: Math.max(m.srcK.idx, 0) })], [registrar]); } catch { ok = false; }
    await sleep(500); await writeSource(m.srcK.publicKey, 100_000_000n);
    await expectFail("ID7.mode1-crank-after-retire", [crankR(m)], [], RERR.sourceRetired, `Crank after the registrar retired the source (entry ${m.srcK.idx}; retire ${ok ? "landed" : "REFUSED"})`);
    check("ID7.core-untouched", parseMarket(await acct(m.MKT)).lastOracleSlot === lastBefore, `lastOracleSlot still ${lastBefore}`);
    await expectFail("ID7.mode1-fake-root", [crank(RP, { cfg: m.CFG, market: m.MKT, source: m.srcK.publicKey, relayPda: m.pda, percolator: P, root: FEED })], [], RERR.badRoot, "Crank with the FEED account passed as the root");
  }
  // FR-I1: InitRelay mode 1 refuses a market whose oracleAuth is not this relay's PDA
  {
    const m = await relay1Market({ fundingCfg: FC, mult: 10_000n, oracleAuthOverride: stranger.publicKey });
    await expectFail("FR-I1.market-not-bound-to-pda", m.ixs, m.signers, RERR.badPda, "market.oracleAuth is a foreign key, not PDA[\"frly\", cfg]");
  }
  // FR-C1: premium saturates the cap (huge multiplier): rate == maxFund8hBps*100; amount == formula == Core's maxFundDelta, accepted
  {
    const cap1 = packFund(0n, 0n, 1n);
    const m = await scenario("FR-C1", { fundingCfg: cap1, mult: 1_000_000n, execBps: 4n, expectSign: 0, note: "cap" });
    check("FR-C1.cap-binds", m.rate === 100n && m.sent > 0n, `premium x100 saturates the rate at maxFund8hBps 1 -> ${m.rate} E6/8h (F4); sent ${m.sent} atoms/unit; Core accepted it (relay never exceeds fundCap, F1)`);
  }
  // FR-C2: price move uses the whole move budget: funding is starved to 0 on that crank and the crank still lands; since fix round 2
  // the starved amount is CARRIED in full (the r2 ELF kept at most DEN-1, i.e. < 1 unit) and the next crank with room pays it.
  {
    const m = await relay1Market({ fundingCfg: packFund(0n, 0n, 100n), mult: 10_000n });
    await send(m.ixs, m.signers); await send([crankR(m)], []);
    const pr = await newPair();
    await send([crankR(m), trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: SEND_FUND_Q, execPrice: 100_040_000n })], [pr.a, pr.b]);
    await waitUntilSlot((await slotNow()) + 12n);
    // fix round 8: the source exactly one clamp step (5 bps) away, inside clamp + the lag budget lc = 2.5 bps, so the reserve min(pCap, owed,
    // clamp/2) is uncut (was +100 bps; a source further than clamp + lc gets Core's full clamp and no reserve: FR-RB1 below)
    const pm0 = parseMarket(await acct(m.MKT)), distC2 = (pm0.markPrice * 5n) / 10_000n; await writeSource(m.srcK.publicKey, pm0.markPrice + distC2);
    const pm = parseMarket(await acct(m.MKT)), cB = parseRelayCfg(await acct(m.CFG));
    await send([crankR(m)], []);
    const post = parseMarket(await acct(m.MKT)), cA = parseRelayCfg(await acct(m.CFG));
    const maxA = (pm.markPrice * 5n) / 10_000n;
    const [, unstarved] = expectFund({ oldP: pm.markPrice, prem: premOf(await acct(m.MKT)), fundingCfg: packFund(0n, 0n, 100n), mult: 10_000n, dt: post.lastOracleSlot - pm.lastOracleSlot, maxMove: pm.maxMoveBps, maxStal: pm.maxStaleness, diff: 0n, empty: false });
    check("FR-C2.funding-was-due", unstarved > 0n, `without the price move the formula would have sent fundK ${unstarved} (so the 0 of the r4 ELF below is the budget, not a zero rate)`);
    // fix round 5 (council r5 #1): the price step may not take the budget Core's funding needs. The relay pulls the target back by
    // reserve = min(pCap, owedWhole) atoms; Core's remaining budget covers the funding and the crank pays it (r4: 0 sent, carried, later dropped).
    const dtC2 = post.lastOracleSlot - pm.lastOracleSlot, preC2 = await acct(m.MKT);
    const [, , rate0, , oW0] = expectFund({ oldP: pm.markPrice, prem: premOf(preC2), fundingCfg: packFund(0n, 0n, 100n), mult: 10_000n, dt: dtC2, maxMove: pm.maxMoveBps, maxStal: pm.maxStaleness, diff: 0n, empty: false, carry: cB.fundCarry, carrySign: cB.carrySign });
    const pCapC2 = (pm.markPrice * 10_000n * (dtC2 < 720_000n ? dtC2 : 720_000n)) / FUND_D, maxA2 = (pm.markPrice * pm.maxMoveBps) / (dtC2 === 1n && pm.maxMoveBps > 1n ? 20_000n : 10_000n), reserveC2 = reserveOf(pCapC2, oW0, maxA2), sentC2 = pCapC2 < oW0 ? pCapC2 : oW0;
    check("FR-C2.budget-reserved", post.markPrice - pm.markPrice === maxA - reserveC2 && cA.cumFundK - cB.cumFundK === sentC2 && sentC2 > 0n && reserveC2 === (sentC2 + KS - 1n) / KS && cA.crankCount === cB.crankCount + 1n,
      `source +5 bps: mark ${pm.markPrice} -> ${post.markPrice} = full clamp ${maxA} - reserve ${reserveC2} (min(Core's cap ${pCapC2}, owed ${oW0}) at dt ${dtC2}); fundK sent ${cA.cumFundK - cB.cumFundK} == ${reserveC2} (r4 ELF: whole clamp, 0 sent)`);
    const [, f1, , carry1, , , , , dir1] = expectFund({ oldP: pm.markPrice, prem: premOf(preC2), fundingCfg: packFund(0n, 0n, 100n), mult: 10_000n, dt: dtC2, maxMove: pm.maxMoveBps, maxStal: pm.maxStaleness, diff: post.markPrice - pm.markPrice, dist: distC2, empty: false, carry: cB.fundCarry, carrySign: cB.carrySign });
    check("FR-C2.nothing-dropped", cA.cumFundK - cB.cumFundK === f1 && cA.fundCarry === carry1 && cA.carrySign === dir1 && cA.fundCarry < FUND_D,
      `fundK ${cA.cumFundK - cB.cumFundK} == formula ${f1}; carry after ${cA.fundCarry} == formula ${carry1} (< 1 unit: everything owed was sent or kept)`);
    // next crank: flat source at the new mark: cumulative == floor(formula over both gaps)
    await writeSource(m.srcK.publicKey, post.markPrice); await waitUntilSlot(post.lastOracleSlot + 3n);
    const pre2 = await acct(m.MKT), pm2 = parseMarket(pre2);
    await crankLand(m);
    const post2 = parseMarket(await acct(m.MKT)), cA2 = parseRelayCfg(await acct(m.CFG));
    const [, f2, , carry2, , , , , , accr2] = expectFund({ oldP: pm2.markPrice, prem: premOf(pre2), fundingCfg: packFund(0n, 0n, 100n), mult: 10_000n, dt: post2.lastOracleSlot - pm2.lastOracleSlot, maxMove: pm2.maxMoveBps, maxStal: pm2.maxStaleness, diff: 0n, empty: false, carry: cA.fundCarry, carrySign: cA.carrySign });
    const accr1 = pm.markPrice * rate0 * (dtC2 < 720_000n ? dtC2 : 720_000n);
    const paid12 = cA2.cumFundK - cB.cumFundK, ideal12 = (cB.fundCarry + accr1 + accr2) / FUND_D;
    check("FR-C2.repaid-cumulative-formula", paid12 === (cA.cumFundK - cB.cumFundK) + f2 && cA2.fundCarry === carry2 && paid12 === ideal12 && cA2.fundCarry < FUND_D,
      `flat crank after ${post2.lastOracleSlot - pm2.lastOracleSlot} slots paid ${f2}; both cranks together paid ${paid12} == floor((carry in + accruals)/D) ${ideal12}, carry ${cA2.fundCarry} < 1 unit`);
    // FR-U1: min dt between price-unchanged cranks (default birth param 10 slots) -- fresh relay with minFundDt 10
    const m2 = await relay1Market({ fundingCfg: FC, mult: 10_000n, minFundDt: 250n, srcPrice: 100_040_000n }); // 250 <= maxStaleness 600 / 2
    await send(m2.ixs, m2.signers); await send([crankR(m2)], []); // first crank moves the price (empty-market snap), so it is allowed
    await expectHeld("FR-U1.too-soon-held", m2, "price-unchanged Crank 1-2 slots after the last update with minFundDt 250");
  }
  // ===== fix round 8 (council lean-feedrelay-r8) =====================================================================================
  // FR-RB1 (r8 #2, Risk): a source further than Core's clamp + the lag budget (lc = min(5 bps, clamp / 2)) gets Core's FULL clamp, as Core alone:
  // the reserve is not taken, Core's budget is used by the price, 0 is sent and every owed unit stays in the carry. (r8 ELF a46d0c9f: the mark
  // moved clamp - reserve and the reserve was paid, so on a source at Core's own speed limit the mark fell a reserve behind on every landing.)
  // FR-RB2: a source just inside clamp + lc: the reserve is cut to clamp + lc - dist (3 atoms), so the mark ends exactly lc behind the source.
  // FR-RB4 (fix8, mutant nolagcap): FR-RB2 at maxMove 20 bps (Core: 5 x maxMove + liq fee <= mmBps 250), where lc = 5 bps < clamp / 2 = 10 bps (at maxMove <= 10 bps the two are equal).
  for (const [id, off, mm] of [["FR-RB1", 1_000_000n, 5n], ["FR-RB2", -3n, 5n], ["FR-RB4", -3n, 20n]] as const) {
    const fcRB = packFund(0n, 9_500n, 100n);   // rate 0.95 cap: ~13 whole units owed a slot, so the uncut reserve is far above 3
    const m = await relay1Market({ fundingCfg: fcRB, mult: 10_000n, maxMove: mm });
    await send(m.ixs, m.signers); await send([crankR(m)], []);
    const pr = await newPair();
    await send([crankR(m), trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: SEND_FUND_Q, execPrice: 100_040_000n })], [pr.a, pr.b]);
    await waitUntilSlot((await slotNow()) + 12n);
    const pm = parseMarket(await acct(m.MKT)), maxA = (pm.markPrice * pm.maxMoveBps) / 10_000n, hc = (pm.markPrice * 5n + 9_999n) / 10_000n, lc = hc < maxA / 2n ? hc : maxA / 2n;
    const dist = off > 0n ? off : maxA + lc + off; await writeSource(m.srcK.publicKey, pm.markPrice + dist);
    const pre = await acct(m.MKT), cB = parseRelayCfg(await acct(m.CFG));
    await rowSend(`${id}.crank-within-core-cap`, "a crank whose price move takes Core's budget: fundK must stay within Core's fundCap (Core 104 otherwise)", [crankR(m)]);
    const post = parseMarket(await acct(m.MKT)), cA = parseRelayCfg(await acct(m.CFG)), dt = post.lastOracleSlot - pm.lastOracleSlot;
    const step = post.markPrice - pm.markPrice, sent = cA.cumFundK - cB.cumFundK;
    const [, f, , carry, oW, , , , dir] = expectFund({ oldP: pm.markPrice, prem: premOf(pre), fundingCfg: fcRB, mult: 10_000n, dt, maxMove: pm.maxMoveBps, maxStal: pm.maxStaleness, diff: step, dist, empty: false, carry: cB.fundCarry, carrySign: cB.carrySign });
    const pCap = (pm.markPrice * 10_000n * (dt < 720_000n ? dt : 720_000n)) / FUND_D, r0 = reserveOf(pCap, oW, maxA);
    if (id === "FR-RB1") check(`${id}.full-clamp-beyond-budget`, dt >= 2n && step === maxA && sent === 0n && cA.fundCarry === carry && f === 0n && oW > 0n && cA.crankCount === cB.crankCount + 1n,
      `source +${dist} atoms (> clamp ${maxA} + lc ${lc}) at dt ${dt}: mark moved ${step} == Core's full clamp ${maxA} (r8: clamp - reserve ${r0}); sent ${sent} == 0; all ${oW} owed whole units kept in the carry ${cA.fundCarry} == formula ${carry}`);
    else check(`${id}.reserve-cut-to-lag-budget`, dt >= 2n && r0 > 3n && pm.maxMoveBps === mm && (mm <= 10n || lc < maxA / 2n) && step === maxA - 3n && sent === 3n * KS && dist - step === lc && sent === f && cA.fundCarry === carry && cA.carrySign === dir,
      `maxMove ${pm.maxMoveBps} bps, source +${dist} atoms (= clamp ${maxA} + lc ${lc} - 3) at dt ${dt}: reserve cut from ${r0} to 3: mark moved ${step} == clamp - 3, ends ${dist - step} == lc behind; sent ${sent} == 3 atoms = 30,000 K units == formula ${f} (r8: step clamp - ${r0}, sent ${r0})`);
    await conservation(`${id}.conservation`);
    if (id === "FR-RB1") {
      // FR-RB3 (r8 #3, mutant reserveowed): the next landing, with the carried units (> Core's cap) owed and the source one clamp step away:
      // the reserve is Core's cap over the gap, min(pCap, lc), not the owed units; literal from Core's terms
      const q = parseMarket(await acct(m.MKT)), c0 = parseRelayCfg(await acct(m.CFG)); await waitUntilSlot(q.lastOracleSlot + 3n);
      const mA = (q.markPrice * 5n) / 10_000n; await writeSource(m.srcK.publicKey, q.markPrice + mA);
      await send([crankR(m)], []);
      const q2 = parseMarket(await acct(m.MKT)), c2 = parseRelayCfg(await acct(m.CFG)), dt2 = q2.lastOracleSlot - q.lastOracleSlot;
      const pc = (q.markPrice * 10_000n * dt2) / FUND_D, hc = (q.markPrice * 5n + 9_999n) / 10_000n, lc2 = hc < mA / 2n ? hc : mA / 2n, pcU = (pc + KS - 1n) / KS, want = pcU < lc2 ? pcU : lc2, wantK = pc < lc2 * KS ? pc : lc2 * KS, carriedW = c0.fundCarry / FUND_D;
      const st = q2.markPrice - q.markPrice, sn = c2.cumFundK - c0.cumFundK;
      check("FR-RB3.reserve-is-core-cap-not-owed", dt2 >= 2n && carriedW > want * KS && st === mA - want && sn === wantK,
        `after FR-RB1 (${carriedW} K units carried), dt ${dt2}, source one clamp step ${mA} away: mark moved ${st} == clamp - min(Core's cap ${pc} K units = ${pcU} atoms, lc ${lc2}) = ${mA - want}; sent ${sn} == ${wantK} (a reserve of the owed units would move the mark less)`);
    }
  }
  // FR-SS1 / FR-SS2 (r8 #1, G6; the council Attacker's ATK-SS1 row, e2e/feedrelay-atk-r8-e2e.ts): a crank in a slot where Core already took an update
  // (dt = 0) is a HOLD (success, no CPI, EVT_HOLD with dt 0), whatever the price does, so a crank bundled into a user transaction never fails it.
  // (r8 ELF a46d0c9f: with the source still moving the second crank called Core, which refused it 126 and the whole transaction failed.)
  {
    const m = await relay1Market({ fundingCfg: packFund(100n, 0n, 100n), mult: 10_000n, minFundDt: 1n, initPrice: 100_000_000n, srcPrice: 100_000_000n });
    await send(m.ixs, m.signers); await send([crankR(m)], []);
    const pr = await newPair();
    await send([trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: SEND_FUND_Q })], [pr.a, pr.b]);
    await writeSource(m.srcK.publicKey, 103_000_000n);   // +3%: many clamp steps away, every crank is tracking-limited
    const errOf = (e: any) => { const mm = /custom program error: 0x([0-9a-f]+)/i.exec(`${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`); return mm ? parseInt(mm[1], 16) : -1; };
    for (const [id, user] of [["FR-SS1", false], ["FR-SS2", true]] as const) {
      const last = parseMarket(await acct(m.MKT)).lastOracleSlot; await waitUntilSlot(last + 3n);
      const c0 = parseRelayCfg(await acct(m.CFG)), k0 = parseMarket(await acct(m.MKT));
      const ixs = [crankR(m), crankR(m), ...(user ? [trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: 1_000_000n })] : [])];
      let code = 0, logs: string[] = [];
      try { const sig = await send(ixs, user ? [pr.a, pr.b] : []); logs = (await conn.getTransaction(sig, { commitment: "confirmed", maxSupportedTransactionVersion: 0 }))?.meta?.logMessages ?? []; } catch (e: any) { code = errOf(e); }
      const c1 = parseRelayCfg(await acct(m.CFG)), k1 = parseMarket(await acct(m.MKT));
      const hold = logs.map((l) => /Program log: 0x7f, (.*)$/.exec(l)).find((x) => x), hv = hold ? hold[1].split(", ").map((x) => BigInt(x.trim())) : [];
      check(`${id}.${user ? "bundled-user-tx-survives" : "same-slot-crank-held"}`, code === 0 && c1.crankCount === c0.crankCount + 1n && k1.lastOracleSlot > k0.lastOracleSlot && hv.length === 4 && hv[1] === 0n && (!user || k1.oiLong === k0.oiLong + 1_000_000n),
        `[crank, crank${user ? ", open 1_000_000" : ""}] in one transaction on a +3% source: ${code === 0 ? "succeeded" : `FAILED ${code} (r8: Core 126)`}; crankCount ${c0.crankCount} -> ${c1.crankCount} (one landing); second crank EVT_HOLD ${hold ? hold[1] : "none"} (want dt 0)${user ? `; OI long ${k0.oiLong} -> ${k1.oiLong}` : ""}`);
    }
  }
  // FR-NR1: a halved (dt = 1) crank with the source one atom inside the half clamp but past the RESERVED room (half clamp - reserve, reserve >= 1)
  // is tracking-limited and held (the G10 hold, spec §Theorems G10); mutant noroom measures it against the half clamp and lands it at dt = 1.
  {
    const m = await relay1Market({ fundingCfg: packFund(0n, 5_000n, 100n), mult: 10_000n, minFundDt: 1n, initPrice: 100_000_000n, srcPrice: 100_000_010n, maxStaleness: 300n });
    await send(m.ixs, m.signers); await send([crankR(m)], []);
    const pr = await newPair(); await send([trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: SEND_FUND_Q })], [pr.a, pr.b]);
    let seen = "", ok = false, seq = 0;
    for (; seq < 30 && !seen; seq++) {
      const a0 = parseMarket(await acct(m.MKT)); await writeSource(m.srcK.publicKey, a0.markPrice + 1_000_000n); await crankLand(m, [], [], 400, () => writeSource(m.srcK.publicKey, a0.markPrice + 1_000_000n));
      const b0 = parseMarket(await acct(m.MKT)), half = (b0.markPrice * 5n) / 20_000n, target = b0.markPrice + half - 1n;
      await writeSource(m.srcK.publicKey, target);
      const c0 = parseRelayCfg(await acct(m.CFG));
      for (let t = 0; t < 40 && !seen; t++) {
        const tc = await tryCrank(m);
        if (tc.r === "same-slot") { await sleep(5); continue; } if (tc.r === "stale") { await sleep(300); await writeSource(m.srcK.publicKey, target); continue; }
        const post = parseMarket(await acct(m.MKT)), hl = tc.logs.map((l) => /Program log: 0x7f, (.*)$/.exec(l)).find((x) => x), hv = hl ? hl[1].split(", ").map((x) => BigInt(x.trim())) : [];
        if (tc.r === "held" && hv.length === 4 && hv[1] === 0n) continue;   // the landing's own slot (dt = 0): held, try again
        const dt = tc.r === "held" ? (hv[1] ?? -1n) : post.lastOracleSlot - b0.lastOracleSlot;
        if (dt !== 1n) break;   // the slot passed: restart the sequence
        ok = tc.r === "held"; seen = `dt 1 crank with the source ${half - 1n} atoms away (half clamp ${half}, reserve >= 1): ${tc.r}${hl ? ` (EVT_HOLD ${hl[1]})` : `, mark ${b0.markPrice} -> ${post.markPrice}`}; crankCount ${c0.crankCount} -> ${parseRelayCfg(await acct(m.CFG)).crankCount}`;
      }
    }
    check("FR-NR1.halved-past-reserved-room-held", ok, seen || `no crank ran at dt = 1 in ${seq} sequences`);
  }
  // FR-HH1 / FR-HH2 (council r9 #3, mutants nohalfhold / halfzeroonly: a literal row, not the TS mirror): rate == cap 0.01%/8h, flat source, a
  // keeper every slot. Core's 1-slot cap pays floor(accrual) units, so the carry's fraction grows until a dt = 1 crank owes one unit more than the
  // cap: the gate HOLDS it (the source is within H of the mark); the row checks the carry (`halved-landing-adds-no-whole-unit`). FR-HH1 ($1 at cap 0.01%/8h: 13 K
  // units < HOLD_UNITS 256) is also held by the capHold branch, so it does not reach the halved term; FR-HH2 ($20 at cap 0.01%/8h: 277 K units >= 256: only the
  // halved term holds) is the kill row: without the halved funding term (or with it only for remBudget = 0) that crank lands paying 277 and
  // adds a whole unit to the carry (probe fix9b-hhprobe-*: GREEN 13 dt = 1 landings, none adding; nohalfhold / halfzeroonly 119 of 119 adding).
  for (const [hid, px, q] of [["FR-HH1", 1_000_000n, SEND_FUND_Q], ["FR-HH2", 20_000_000n, SEND_FUND_Q]] as [string, bigint, bigint][]) {
    const m = await relay1Market({ fundingCfg: packFund(0n, 100n, 1n), mult: 10_000n, minFundDt: 1n, maxStaleness: 300n, initPrice: px, reuse: true });
    await send(m.ixs, m.signers); await send([crankR(m)], []);
    const pr = await newPair(); await send([trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: q })], [pr.a, pr.b]);
    let dt1 = 0, dt1Land = 0, dt1Whole = 0, landedN = 0, heldN = 0, bad = "";
    for (let t = 0; t < 120; t++) {
      const b0 = parseMarket(await acct(m.MKT)); await writeSource(m.srcK.publicKey, b0.markPrice);
      const cPre = parseRelayCfg(await acct(m.CFG));
      const tc = await tryCrank(m); if (tc.r === "same-slot" || tc.r === "stale") continue;
      const hl = tc.logs.map((l) => /Program log: 0x7f, (.*)$/.exec(l)).find((x) => x), hv = hl ? hl[1].split(", ").map((x) => BigInt(x.trim())) : [];
      const post = parseMarket(await acct(m.MKT)), dt = tc.r === "held" ? (hv[1] ?? -1n) : post.lastOracleSlot - b0.lastOracleSlot;
      if (tc.r === "held") heldN++; else landedN++;
      if (dt !== 1n) continue;
      dt1++; if (tc.r !== "landed") continue;
      // whole units already carried stay carried at rate == cap (Core never pays above the accrual): the row is that a dt = 1 landing ADDS none
      dt1Land++; const c = parseRelayCfg(await acct(m.CFG)), wB = cPre.fundCarry / FUND_D, wA = c.fundCarry / FUND_D;
      if (wA > wB || (c.carrySign !== cPre.carrySign && wA > 0n)) { dt1Whole++; bad ||= `attempt ${t}: a dt = 1 landing took the carry from ${wB} to ${wA} whole unit(s) (carry ${c.fundCarry}, unit ${FUND_D})`; }
    }
    check(`${hid}.halved-landing-adds-no-whole-unit`, dt1 >= 10 && dt1Whole === 0 && (hid === "FR-HH1" || dt1Land > 0), `${landedN} landed / ${heldN} held; ${dt1} cranks at dt 1, ${dt1Land} landed, ${dt1Whole} of them added a whole unit to the carry (want 0: such a crank is held) ${bad}`);
  }
  // FR-HD1 (council r9 #1, mutants nonear / nearle): ONE hold distance on every path. At maxMove 100 bps a dt = 1 crank with the source 60 bps
  // away (past Core's 50 bps half clamp: tracking-limited, G10) was HELD by the r9 ELF 1269e52b (the mark left 60 bps behind for a slot, while
  // Core alone moves 50 bps); the fixed relay holds only within H = ceil(5 bps) of the target, so it lands with the half clamp, like Core alone.
  // FR-HD2 (mutant nearle): the boundary. At maxMove 5 a dt = 1 crank with the source EXACTLY H away is not near (dist < H is strict): it lands.
  // Fix round 9b, the one bounded exception (`farTrackU`). The half clamp is floor(full / 2) (percolator-lean#405), so two half clamps are below one
  // full clamp only when the full clamp is an odd number of atoms, and then by one atom. FR-HD3 at maxMove 5 with the source 11 bp away (beyond H +
  // one full clamp, half clamp 2.5 bp < H) at a mark whose full clamp is odd: the dt = 1 crank is HELD and lands a slot later with the full clamp
  // (mutant nofar). FR-HD4 at maxMove 4 at a mark whose full clamp is even (no gain) and FR-HD5 at maxMove 13 (half clamp 6.5 bp, not < H; full
  // clamp odd) with the source beyond H + one full clamp: no exception, the crank lands (mutants farnogain, farnocost).
  for (const [id, mm, mmB] of [["FR-HD1", 100n, 600n], ["FR-HD2", 5n, 250n], ["FR-HD3", 5n, 250n], ["FR-HD4", 4n, 250n], ["FR-HD5", 13n, 250n]] as const) {
    const wantHeld = id === "FR-HD3";
    const m = await relay1Market({ fundingCfg: packFund(0n, 5_000n, 100n), mult: 10_000n, minFundDt: 1n, initPrice: 100_000_000n, srcPrice: 100_000_010n, maxStaleness: 300n, maxMove: mm, mmBps: mmB });
    await send(m.ixs, m.signers); await send([crankR(m)], []);
    const pr = await newPair(); await send([trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: SEND_FUND_Q })], [pr.a, pr.b]);
    let seen = "", ok = false, seq = 0;
    for (; seq < 30 && !seen; seq++) {
      const a0 = parseMarket(await acct(m.MKT)); await writeSource(m.srcK.publicKey, a0.markPrice + 1_000n); await crankLand(m, [], [], 400, () => writeSource(m.srcK.publicKey, a0.markPrice + 1_000n));
      const b0 = parseMarket(await acct(m.MKT)), hd = (b0.markPrice * 5n + 9_999n) / 10_000n, half = (b0.markPrice * mm) / 20_000n, target0 = 0n;
      const odd = ((b0.markPrice * mm) / 10_000n) % 2n === 1n;
      if ((id === "FR-HD3" || id === "FR-HD5") && !odd || id === "FR-HD4" && odd) continue;   // this mark's full clamp has the other parity: move on
      const awayBp = id === "FR-HD1" ? 60n : id === "FR-HD3" ? 11n : id === "FR-HD4" ? 10n : id === "FR-HD5" ? 19n : 0n, away = awayBp > 0n ? (b0.markPrice * awayBp) / 10_000n : hd, target = b0.markPrice - away + target0;
      await writeSource(m.srcK.publicKey, target);
      const c0 = parseRelayCfg(await acct(m.CFG));
      for (let t = 0; t < 40 && !seen; t++) {
        const tc = await tryCrank(m);
        if (tc.r === "same-slot") { await sleep(5); continue; } if (tc.r === "stale") { await sleep(300); await writeSource(m.srcK.publicKey, target); continue; }
        const post = parseMarket(await acct(m.MKT)), hl = tc.logs.map((l) => /Program log: 0x7f, (.*)$/.exec(l)).find((x) => x), hv = hl ? hl[1].split(", ").map((x) => BigInt(x.trim())) : [];
        if (tc.r === "held" && hv.length === 4 && hv[1] === 0n) continue;   // the landing's own slot (dt = 0): held, try again
        const dt = tc.r === "held" ? (hv[1] ?? -1n) : post.lastOracleSlot - b0.lastOracleSlot;
        if (dt !== 1n) break;   // the slot passed: restart the sequence
        const moved = b0.markPrice - post.markPrice;
        ok = wantHeld ? tc.r === "held" : tc.r === "landed" && moved > 0n && moved <= half && moved + (b0.markPrice * 5n + 9_999n) / 10_000n >= half;   // Core's half clamp, less at most the lag budget H
        seen = `dt 1 crank at maxMove ${mm} with the source ${away} atoms away (H ${hd}), Core's half clamp ${half}: ${tc.r}${hl ? ` (EVT_HOLD ${hl[1]})` : `, mark ${b0.markPrice} -> ${post.markPrice} (moved ${moved})`} (want ${wantHeld ? "held: the bounded far tracking hold" : "landed"}: the target is >= H ${(b0.markPrice * 5n + 9_999n) / 10_000n} away); crankCount ${c0.crankCount} -> ${parseRelayCfg(await acct(m.CFG)).crankCount}`;
      }
    }
    check(`${id}.${wantHeld ? "halved-far-tracking-held" : "halved-far-source-lands"}`, ok, seen || `no crank ran at dt = 1 in ${seq} sequences`);
    spareSrc.push(m.srcK);   // finished: FR-HD6 / FR-HD7 / FR-HD8 / FR-HD9 reuse it
  }
  // FR-HD6 (upstream issue #405): very low prices. At 3000 units and maxMove 5 the full step is 1 unit and the half step 0. A dt = 1 crank with the source
  // far away is HELD: it succeeds, blends the source price and leaves the market and the crank count alone; the next slot's crank moves the mark by 1.
  // FR-HD7: at 1999 units, the first price where the full step is 0 too, a dt >= 2 crank with the source elsewhere fails with 104, so Core's last-update slot is not renewed.
  // FR-HD9: at 1500 units the positions were opened on a mark that cannot move. The crank confirms the mark, so a dust position cannot end the market.
  for (const [id, price] of [["FR-HD6", 3_000n], ["FR-HD7", 1_999n], ["FR-HD9", 1_500n]] as const) {
    const m = await relay1Market({ fundingCfg: packFund(0n, 5_000n, 100n), mult: 10_000n, minFundDt: 1n, alpha: 5_000n, initPrice: price, srcPrice: price, maxStaleness: 300n, maxMove: 5n, reuse: true });
    await send(m.ixs, m.signers); await send([crankR(m)], []);
    const pr = await newPair(); await send([trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: SEND_FUND_Q })], [pr.a, pr.b]);
    const far = price * 2n;
    if (id === "FR-HD7") {
      await writeSource(m.srcK.publicKey, far);
      const b0 = await acct(m.MKT); await waitUntilSlot(parseMarket(b0).lastOracleSlot + 3n);
      for (let t = 0; t < 3; t++) { await expectFail(`${id}.no-step-refused-${t}`, [crankR(m)], [], 104, `mark ${price}, source ${far}, maxMove 5: the full step is 0`); await sleep(900); }
      check(`${id}.market-untouched`, Buffer.compare(await acct(m.MKT), b0) === 0, "the market account is byte-identical: Core's last-update slot was not renewed");
      continue;
    }
    if (id === "FR-HD9") {
      await writeSource(m.srcK.publicKey, far);
      const p0 = parseMarket(await acct(m.MKT)); await waitUntilSlot(p0.lastOracleSlot + 3n);
      await crankLand(m, [], [], 400, () => writeSource(m.srcK.publicKey, far)); const p1 = parseMarket(await acct(m.MKT));
      check(`${id}.low-mark-confirmed`, p1.markPrice === price && p1.lastOracleSlot > p0.lastOracleSlot && p1.lastOracleSlot - p0.lastOracleSlot < 300n,
        `mark ${p0.markPrice} -> ${p1.markPrice}, source ${far}: confirmed ${p1.lastOracleSlot - p0.lastOracleSlot} slots after the last update (stale after 300)`);
      continue;
    }
    let seen = "", ok = false, seq = 0;
    for (; seq < 30 && !seen; seq++) {
      await writeSource(m.srcK.publicKey, far); await crankLand(m, [], [], 400, () => writeSource(m.srcK.publicKey, far));
      const b0 = await acct(m.MKT), p0 = parseMarket(b0), c0 = parseRelayCfg(await acct(m.CFG));
      await writeSource(m.srcK.publicKey, far + 1_000n);   // the blend must move in the held slot
      for (let t = 0; t < 40 && !seen; t++) {
        const tc = await tryCrank(m);
        if (tc.r === "same-slot") { await sleep(5); continue; } if (tc.r === "stale") break;
        const hl = tc.logs.map((l) => /Program log: 0x7f, (.*)$/.exec(l)).find((x) => x), hv = hl ? hl[1].split(", ").map((x) => BigInt(x.trim())) : [];
        if (tc.r === "held" && hv.length === 4 && hv[1] === 0n) continue;   // the landing's own slot (dt = 0): held, try again
        if ((tc.r === "held" ? (hv[1] ?? -1n) : parseMarket(await acct(m.MKT)).lastOracleSlot - p0.lastOracleSlot) !== 1n) break;   // the slot passed: restart the sequence
        const c1 = parseRelayCfg(await acct(m.CFG)), same = Buffer.compare(await acct(m.MKT), b0) === 0;
        await crankLand(m); const p2 = parseMarket(await acct(m.MKT));
        ok = tc.r === "held" && same && c1.crankCount === c0.crankCount && c1.ewmaPrice !== c0.ewmaPrice && p2.markPrice === p0.markPrice + 1n;
        seen = `dt 1 crank at mark ${p0.markPrice}, half step 0: ${tc.r}, market ${same ? "unchanged" : "CHANGED"}, source blend ${c0.ewmaPrice} -> ${c1.ewmaPrice}; the next landing moved the mark ${p0.markPrice} -> ${p2.markPrice} (want +1)`;
      }
    }
    check(`${id}.zero-half-step-held`, ok, seen || `no crank ran at dt = 1 in ${seq} sequences`);
  }
  // FR-HD8 (upstream issue #405): an EMPTY market has no price limit, so a dt = 1 crank lands and takes the source price also where the half step is 0.
  {
    const m = await relay1Market({ fundingCfg: packFund(0n, 5_000n, 100n), mult: 10_000n, minFundDt: 1n, initPrice: 3_000n, srcPrice: 3_000n, maxStaleness: 300n, maxMove: 5n, reuse: true });
    await send(m.ixs, m.signers);
    let seen = "", ok = false, seq = 0;
    for (; seq < 30 && !seen; seq++) {
      await writeSource(m.srcK.publicKey, 3_000n); await crankLand(m, [], [], 400, () => writeSource(m.srcK.publicKey, 3_000n));
      const p0 = parseMarket(await acct(m.MKT)); await writeSource(m.srcK.publicKey, 3_060n);
      for (let t = 0; t < 40 && !seen; t++) {
        const tc = await tryCrank(m);
        if (tc.r === "same-slot") { await sleep(5); continue; } if (tc.r === "stale") break;
        const hl = tc.logs.map((l) => /Program log: 0x7f, (.*)$/.exec(l)).find((x) => x), hv = hl ? hl[1].split(", ").map((x) => BigInt(x.trim())) : [];
        if (tc.r === "held" && hv.length === 4 && hv[1] === 0n) continue;
        const p1 = parseMarket(await acct(m.MKT)), dt = tc.r === "held" ? (hv[1] ?? -1n) : p1.lastOracleSlot - p0.lastOracleSlot;
        if (dt !== 1n) break;
        ok = tc.r === "landed" && p1.markPrice === 3_060n;
        seen = `dt 1 crank on an empty market at mark ${p0.markPrice}, source 3060, half step 0: ${tc.r}, mark ${p1.markPrice} (want landed, 3060)`;
      }
    }
    check("FR-HD8.empty-market-takes-source", ok, seen || `no crank ran at dt = 1 in ${seq} sequences`);
  }
  // ===== fix round 5 (council lean-feedrelay-r5) =====================================================================================
  // VER1 (r5 #6): RELAY_VERSION is 3. A cfg an earlier build created (version 2: it may name Chainlink / Switchboard) is never served. (r4 ELF: version 2 accepted.)
  // PY1 / PY2 (r5 #6): Push and Crank refuse a cfg that names a type other than Pyth (notPinnable 981) before any parse. (r4 ELF: Pyth-only at creation only.)
  {
    const live = await acct(CFG); const copy = async (patch: (b: Buffer) => void) => { const b = Buffer.from(live); patch(b); const k = Keypair.generate().publicKey; await setAcct(k, b, RP); return k; };
    check("VER1.new-relay-version", live.readUInt8(4) === RELAY_VERSION && RELAY_VERSION === 3, `a relay created by InitRelay carries cfg version ${live.readUInt8(4)} (want ${RELAY_VERSION})`);
    const v2 = await copy((b) => b.writeUInt8(2, 4));
    await expectFail("VER1.v2-cfg-refused", [push(RP, { cfg: v2, feed: FEED, source: src.publicKey })], [], RERR.cfgMismatch, "Push on a copy of a live cfg with version byte 2 (an r3-era relay)");
    for (const [t, nm] of [[SOURCE_CHAINLINK, "chainlink"], [SOURCE_SWITCHBOARD, "switchboard"]] as const) {
      const bad = await copy((b) => b.writeUInt8(t, 5));
      await expectFail(`PY1.push-${nm}-cfg-refused`, [push(RP, { cfg: bad, feed: FEED, source: src.publicKey })], [], RERR.notPinnable, `Push on a copy of a live cfg whose source type byte is ${t} (${nm})`);
    }
    const m = await relay1Market({ fundingCfg: packFund(0n, 5_000n, 100n), mult: 10_000n });
    await send(m.ixs, m.signers);
    const live1 = await acct(m.CFG);
    for (const [t, nm] of [[SOURCE_CHAINLINK, "chainlink"], [SOURCE_SWITCHBOARD, "switchboard"]] as const) {
      const b = Buffer.from(live1); b.writeUInt8(t, 5); const k = Keypair.generate().publicKey; await setAcct(k, b, RP);
      await expectFail(`PY2.crank-${nm}-cfg-refused`, [crank(RP, { cfg: k, market: m.MKT, source: m.srcK.publicKey, relayPda: m.pda, percolator: P })], [], RERR.notPinnable, `Crank on a copy of a live mode-1 cfg whose source type byte is ${t} (${nm}): refused before the parse, no CPI`);
    }
    // MM1 (r5 #2, Upstream LOW): a market whose Core maxMoveBps is below 2 cannot be given to the relay (the mark cannot move at the dt = 1 half clamp; Core pays 0 when floor(oldP * maxMove / 1e4) = 0)
    { const t = await relay1Market({ fundingCfg: packFund(0n, 5_000n, 100n), mult: 10_000n, maxMove: 1n });
      await expectFail("MM1.maxmove-1-refused", t.ixs, t.signers, RERR.badParams, `InitRelay mode 1 on a market with maxMoveBps 1 (MIN_MOVE_BPS ${MIN_MOVE_BPS})`); }
    const ok2 = await relay1Market({ fundingCfg: packFund(0n, 5_000n, 100n), mult: 10_000n, maxMove: 2n });
    await send(ok2.ixs, ok2.signers);
    check("MM1.maxmove-2-accepted", parseRelayCfg(await acct(ok2.CFG)).mode === 1, "maxMoveBps 2 (the launcher's CANON_MIN_MOVE_BPS) is accepted");
  }
  // RSV1 (r5 #1): $100, rate 0.95 cap (at rate == cap the hold can outlast the 60 s source age: the long-run rows cover it), the source jumps +100 bps (two clamp steps). The landing crank must leave Core the budget for its
  // funding: mark = oldP + (maxAllowed - reserve), fundK == min(owedWhole, pCap) > 0. (r4 ELF: mark = oldP + maxAllowed, fundK 0: the budget is gone.)
  // RSV2: the same at dt = 1 (Core's half clamp, rate 0.5 cap so that Core's cap pays the crank at once): the keeper cranks again in the very next slot, and the reserve is taken from maxAllowed / 2.
  const rsvRow = async (id: string, base: bigint, m: Awaited<ReturnType<typeof relay1Market>>, pm: ReturnType<typeof parseMarket>, pre: Buffer, cB: ReturnType<typeof parseRelayCfg>, target: bigint, landed: boolean, tries: number) => {
    const post = parseMarket(await acct(m.MKT)), cA = parseRelayCfg(await acct(m.CFG)), dt = post.lastOracleSlot - pm.lastOracleSlot;
    const maxA = (pm.markPrice * pm.maxMoveBps) / (dt === 1n && pm.maxMoveBps > 1n ? 20_000n : 10_000n);
    const [, , , , oW] = expectFund({ oldP: pm.markPrice, prem: premOf(pre), fundingCfg: packFund(0n, base, 100n), mult: 10_000n, dt, maxMove: pm.maxMoveBps, maxStal: pm.maxStaleness, diff: 0n, empty: false, carry: cB.fundCarry, carrySign: cB.carrySign });
    const pCap = (pm.markPrice * 10_000n * (dt < 720_000n ? dt : 720_000n)) / FUND_D, dist = target - pm.markPrice;
    const pl = planOf(pm.markPrice, dist, maxA, pCap, oW, dt === 1n && pm.maxMoveBps > 1n), reserve = pl.reserve, wantStep = pl.step, sent = cA.cumFundK - cB.cumFundK;
    const remB = (maxA - wantStep) * KS, fundCapW = remB === 0n ? 0n : (pCap < remB ? pCap : remB), wantSent = oW < fundCapW ? oW : fundCapW;
    check(`${id}.price-leaves-room`, landed && (id !== "RSV2" || dt === 1n) && post.markPrice - pm.markPrice === wantStep && sent === wantSent && sent > 0n && post.markPrice - pm.markPrice < maxA,
      `${landed ? "landed" : "NOT landed"} at dt ${dt} (${tries} tries, ${dt === 1n ? "half clamp" : "full clamp"} ${maxA}): mark ${pm.markPrice} -> ${post.markPrice}, step ${post.markPrice - pm.markPrice} == min(distance ${dist}, maxAllowed ${maxA} - reserve ${reserve}) = ${wantStep} (reserve = min(Core cap ${pCap}, owed ${oW}, maxAllowed/2), cut to the lag budget); fundK sent ${sent} == ${wantSent} (r4 ELF: step ${maxA}, sent 0)`);
    await conservation(`${id}.conservation`);
  };
  {
    const m = await relay1Market({ fundingCfg: packFund(0n, 9_500n, 100n), mult: 10_000n, minFundDt: 1n, initPrice: 100_000_000n, srcPrice: 100_000_010n, maxStaleness: 300n });
    await send(m.ixs, m.signers); await send([crankR(m)], []);
    const pr = await newPair(); await send([trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: SEND_FUND_Q })], [pr.a, pr.b]);
    const last0 = parseMarket(await acct(m.MKT)).lastOracleSlot; await waitUntilSlot(last0 + 30n);
    const pm = parseMarket(await acct(m.MKT)), target = pm.markPrice + (pm.markPrice * 5n) / 10_000n;   // fix round 8: one full clamp step, inside clamp + lag budget so the reserve is uncut (was +100 bps)
    await writeSource(m.srcK.publicKey, target);
    const pre = await acct(m.MKT), cB = parseRelayCfg(await acct(m.CFG));
    const tries = await crankLand(m, [], [], 400, () => writeSource(m.srcK.publicKey, target));
    await rsvRow("RSV1", 9_500n, m, parseMarket(pre), pre, cB, target, true, tries + 1);
  }
  {
    // RSV2: crank, then crank again in the next slot (dt = 1) with the source 1.5 bps away; a held halved crank or a later slot ends the try, the sequence restarts
    const m = await relay1Market({ fundingCfg: packFund(0n, 5_000n, 100n), mult: 10_000n, minFundDt: 1n, initPrice: 100_000_000n, srcPrice: 100_000_010n, maxStaleness: 300n });
    await send(m.ixs, m.signers); await send([crankR(m)], []);
    const pr = await newPair(); await send([trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: SEND_FUND_Q })], [pr.a, pr.b]);
    let done = false, seq = 0;
    for (; seq < 25 && !done; seq++) {
      const a0 = parseMarket(await acct(m.MKT)); await writeSource(m.srcK.publicKey, a0.markPrice + 1_000_000n); await crankLand(m, [], [], 400, () => writeSource(m.srcK.publicKey, a0.markPrice + 1_000_000n));   // keeps the mark one clamp step below the source
      // fix round 7 (G10): a dt = 1 crank whose source is a half-clamp room away is held (FR-HT1), so the dt = 1 landing here has the source
      // within the half clamp (+1.5 bps of 2.5 bps): Core's halved budget minus the step must still pay the crank's units
      const base = parseMarket(await acct(m.MKT)), target = base.markPrice + 15_000n;
      await writeSource(m.srcK.publicKey, target);
      const pre = await acct(m.MKT), cB = parseRelayCfg(await acct(m.CFG));
      for (let t = 0; t < 40 && !done; t++) {
        const tc = await tryCrank(m); if (tc.r === "same-slot") { await sleep(5); continue; } if (tc.r === "stale") { await sleep(300); await writeSource(m.srcK.publicKey, target); continue; } if (tc.r === "held" || tc.r === "refused") break;
        const post = parseMarket(await acct(m.MKT));
        if (post.lastOracleSlot - base.lastOracleSlot === 1n) { await rsvRow("RSV2", 5_000n, m, base, pre, cB, target, true, seq + 1); done = true; }
        else break;
      }
    }
    if (!done) check("RSV2.price-leaves-room", false, `no crank landed at dt = 1 in ${seq} sequences (the halved crank is held when Core's cap cannot pay its new units, or the slot passed)`);
  }
  // RSV3 (liveness, Lean `reserve_progress`): a funding cap per update above the move budget (cap 1e5 E6/8h, rate 65535 E6/8h, maxMove 2: Core's per-update cap
  // exceeds the whole clamp after ~140 slots, the owed units half of it after ~110) must not freeze the mark: the reserve is capped at maxAllowed / 2, so the mark advances half the clamp
  // and the crank sends min(owed, half the clamp). (Without the cap: reserve = owed, the mark advances less than half the clamp.)
  {
    const fc = packFund(0n, 65_535n, 1_000n);   // Core's maximum cap (1000 bps / 8h); maxMoveBps 2 (the launcher's minimum): after ~140 slots Core's per-update cap exceeds the whole clamp
    const m = await relay1Market({ fundingCfg: fc, mult: 10_000n, minFundDt: 1n, initPrice: 100_000_000n, srcPrice: 100_000_010n, maxStaleness: 600n, maxMove: 2n });
    await send(m.ixs, m.signers); await send([crankR(m)], []);
    const pr = await newPair(); await send([trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: SEND_FUND_Q })], [pr.a, pr.b]);
    const last0 = parseMarket(await acct(m.MKT)).lastOracleSlot; await waitUntilSlot(last0 + 300n);
    // fix round 8: the source half a clamp step + 1 atom away (maxAllowed = 2 bps at the 300-slot gap; lc = 1 bp): the reserve min(pCap, owed,
    // maxAllowed/2) is uncut and the half cap binds: without it (mutant nohalfcap) the lag-budget cut leaves the mark 1 atom of room
    // (was +100 bps: beyond maxAllowed + lc the relay now takes Core's full clamp, FR-RB1)
    const mk3 = parseMarket(await acct(m.MKT)).markPrice, target = mk3 + (mk3 * 2n) / 20_000n + 1n; await writeSource(m.srcK.publicKey, target);
    const pre = await acct(m.MKT), pm = parseMarket(pre), cB = parseRelayCfg(await acct(m.CFG));
    await crankLand(m);
    const post = parseMarket(await acct(m.MKT)), cA = parseRelayCfg(await acct(m.CFG)), dt = post.lastOracleSlot - pm.lastOracleSlot, maxA = (pm.markPrice * pm.maxMoveBps) / 10_000n;
    const [, , , , oW] = expectFund({ oldP: pm.markPrice, prem: premOf(pre), fundingCfg: fc, mult: 10_000n, dt, maxMove: pm.maxMoveBps, maxStal: pm.maxStaleness, diff: 0n, empty: false, carry: cB.fundCarry, carrySign: cB.carrySign });
    const pCap = (pm.markPrice * 100_000n * (dt < 720_000n ? dt : 720_000n)) / FUND_D, reserve = reserveOf(pCap, oW, maxA), step = post.markPrice - pm.markPrice, sent = cA.cumFundK - cB.cumFundK;
    check("RSV3.mark-keeps-moving", pCap > maxA * KS && oW > (maxA / 2n) * KS && step === maxA - reserve && step >= maxA - maxA / 2n && sent === reserve * KS && sent > 0n,
      `dt ${dt}: Core's per-update cap ${pCap} K units > the whole clamp ${maxA} atoms, owed ${oW} K units > half the clamp; the mark moved ${step} == maxAllowed - reserve ${reserve} (reserve capped at maxAllowed/2 = ${maxA / 2n}) >= half the clamp ${maxA - maxA / 2n}; fundK sent ${sent} == ${reserve} * 10,000`);
    await conservation("RSV3.conservation");
  }

  // FR-K1 (council r1 #1, funding floored every crank): the unpaid remainder is carried in cfg, so a crank every slot collects exactly
  // what one chunked crank collects, and both equal floor(oldP * rate * span / (1e6 * 72000)). (Reviewed ELF 2ecefa40: per-slot cranks floor to 0 each time.)
  {
    const mk = async () => { const m = await relay1Market({ fundingCfg: packFund(0n, 10n, 1n), mult: 10_000n, initPrice: 100_000n }); await send(m.ixs, m.signers); await send([crankR(m)], []);
      const pr = await newPair(); await send([crankR(m), trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: SEND_FUND_Q })], [pr.a, pr.b]); return m; };
    const A = await mk(); const aStart = parseMarket(await acct(A.MKT)).lastOracleSlot;
    // round 6 (council r6 #4): a flat crank that would pay no whole unit while funding is owed is held until one is owed; the keeper
    // retries every slot (crankLand), so this is still an every-slot payer and must still collect the formula
    let heldA = 0;
    for (let i = 0; i < 12; i++) { await waitUntilSlot(parseMarket(await acct(A.MKT)).lastOracleSlot + 1n); heldA += await crankLand(A); }
    const aEnd = parseMarket(await acct(A.MKT)).lastOracleSlot, cA = parseRelayCfg(await acct(A.CFG)), paidA = cA.cumFundK, span = aEnd - aStart;
    const B = await mk(); const bStart = parseMarket(await acct(B.MKT)).lastOracleSlot;
    await waitUntilSlot(bStart + span); await send([crankR(B)], []);
    const bEnd = parseMarket(await acct(B.MKT)).lastOracleSlot, cB = parseRelayCfg(await acct(B.CFG)), paidB = cB.cumFundK, spanB = bEnd - bStart;
    const idealA = (100_000n * 10n * span) / FUND_D, idealB = (100_000n * 10n * spanB) / FUND_D;
    check("FR-K1.per-slot-cranks-collect-formula", paidA === idealA && idealA > 0n && cA.fundCarry === (100_000n * 10n * span) % FUND_D, `${span} slots of every-slot cranks (12 landed, ${heldA} no-op attempts refused) at $0.10, 10 E6/8h (0.139 K units a slot): collected ${paidA} K units == floor(formula) ${idealA}; carry ${cA.fundCarry} == formula remainder (the reviewed ELF collected 0)`);
    check("FR-K1.chunked-collects-formula", paidB === idealB && cB.fundCarry === (100_000n * 10n * spanB) % FUND_D, `one crank after ${spanB} slots: collected ${paidB} == floor(formula) ${idealB}; per-slot total == chunked total for equal spans`);
  }
  // FR-CAD / FR-K3 (council r1 #1 + r2 #1, "frequent cranks zero funding once Core's per-update cap binds"): cranks are attempted every
  // `every` slots (or every slot by an attacker moving the price); the relay holds a crank whose new whole units Core's cap cannot pay
  // until maxStaleness/2 (independent of minFundDt) and carries everything unpaid. Every landed crank is checked against the TS formula
  // (fundK, carry, direction), and the headline: total collected == floor(sum over landed cranks of oldP*rate*dt / D), the one-crank
  // formula over the whole span, with the final carry the remainder. (Reviewed ELF 8eb83fd0: RISK-A 0 vs 4, ATK-K3 1 vs 13, r1 ex. 29 vs 38.)
  async function cadence(id: string, o: { initPrice: bigint; fundingCfg: bigint; minFundDt: bigint; every: bigint; attempts: number; move: boolean; note: string; maxStaleness?: bigint; expectZero?: boolean; moveAtoms?: bigint; allowCarry?: boolean; maxMove?: bigint; mmBps?: bigint }) {
    const m = await relay1Market({ fundingCfg: o.fundingCfg, mult: 10_000n, minFundDt: o.minFundDt, initPrice: o.initPrice, srcPrice: o.initPrice + 10n, maxStaleness: o.maxStaleness, maxMove: o.maxMove, mmBps: o.mmBps }); // first crank snaps the empty market (price moves)
    await send(m.ixs, m.signers); await send([crankR(m)], []);
    const pr = await newPair(); await send([trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: SEND_FUND_Q })], [pr.a, pr.b]);
    const c0 = parseRelayCfg(await acct(m.CFG)), start = parseMarket(await acct(m.MKT)).lastOracleSlot;
    let landed = 0, refused = 0, sumAccr = 0n, allExact = true, bad = "", lastTry = start, lastLand = start, maxGap = 0n;
    for (let i = 0; i < o.attempts; i++) {
      await waitUntilSlot(lastTry + o.every);
      const mk0 = parseMarket(await acct(m.MKT)).markPrice;
      const mv = o.moveAtoms ?? 10n; await writeSource(m.srcK.publicKey, o.move ? (i % 2 === 0 ? mk0 + mv : mk0 - mv) : mk0); // fresh publish every attempt
      const pre = await acct(m.MKT), pm = parseMarket(pre), cB = parseRelayCfg(await acct(m.CFG));
      lastTry = await slotNow();
      const cfgB = Buffer.from(await acct(m.CFG));
      const tc = await tryCrank(m);
      if (tc.r === "same-slot") continue; // same slot as the last update (Core 126): not an attempt
      if (tc.r === "stale") throw new Error(`${id}: source stale`);
      if (tc.r === "refused") { refused++; allExact = false; bad ||= `crank ${i}: the hold FAILED its transaction (tooSoon 971)`; continue; }
      if (tc.r === "held") {   // fix round 7: a hold succeeds and writes nothing but the EWMA tag (alpha 0 here: nothing at all) and leaves the market alone
        refused++; const cfgA = await acct(m.CFG), pA = await acct(m.MKT);
        if (Buffer.compare(cfgA.subarray(0, 348), cfgB.subarray(0, 348)) !== 0 || Buffer.compare(pA, pre) !== 0) { allExact = false; bad ||= `held crank ${i} changed the cfg or the market`; }
        continue;
      }
      landed++;
      const post = parseMarket(await acct(m.MKT)), cA = parseRelayCfg(await acct(m.CFG)), dt = post.lastOracleSlot - pm.lastOracleSlot;
      const [, f, , carryOut, , , , held, dirOut, accr] = expectFund({ oldP: pm.markPrice, prem: premOf(pre), fundingCfg: o.fundingCfg, mult: 10_000n, dt, maxMove: pm.maxMoveBps, maxStal: pm.maxStaleness, diff: post.markPrice > pm.markPrice ? post.markPrice - pm.markPrice : pm.markPrice - post.markPrice, empty: false, carry: cB.fundCarry, carrySign: cB.carrySign, minFundDt: o.minFundDt, priceUnchanged: post.markPrice === pm.markPrice });
      sumAccr += accr; if (dt > maxGap) maxGap = dt; lastLand = post.lastOracleSlot;
      if (cA.cumFundK - cB.cumFundK !== f || cA.fundCarry !== carryOut || cA.carrySign !== dirOut || held) { allExact = false; bad ||= `crank ${i} dt ${dt}: sent ${cA.cumFundK - cB.cumFundK} vs ${f}, carry ${cA.fundCarry} vs ${carryOut}, dir ${cA.carrySign} vs ${dirOut}, formula says held ${held}`; }
    }
    const cE = parseRelayCfg(await acct(m.CFG)), paid = cE.cumFundK - c0.cumFundK, ideal = (c0.fundCarry + sumAccr) / FUND_D, rem = (c0.fundCarry + sumAccr) % FUND_D;
    if (o.expectZero) {
      check(`${id}.residual-as-stated`, paid === 0n && ideal > 0n, `${o.note}: ${landed} landed / ${refused} held; collected ${paid} of formula ${ideal} -- the stated residual (Core pays 0 on every gap <= holdSlots, Lean capHold_zero_no_pay)`);
      check(`${id}.every-crank-exact`, allExact && landed > 0, `every landed crank's fundK / carry / direction == TS formula ${bad}`);
      return { landed, refused, paid, ideal, maxGap };
    }
    if (o.allowCarry) {
      // the run ended with some owed whole units still in the carry (held, not dropped): paid + carried == formula, no whole unit lost
      const cu = cE.fundCarry / FUND_D;
      check(`${id}.no-unit-dropped`, paid + cu === ideal && ideal > 0n && cE.fundCarry % FUND_D === rem,
        `${o.note}: ${o.attempts} cranks tried every ${o.every} slot(s): ${landed} landed, ${refused} held, longest landed gap ${maxGap}; collected ${paid} + ${cu} whole unit(s) still carried == floor(formula over ${lastLand - start} slots) ${ideal}, fraction ${cE.fundCarry % FUND_D} == remainder ${rem}`);
      check(`${id}.every-crank-exact`, allExact && landed > 0, `every landed crank's fundK / carry / direction == TS formula and none was one the formula holds ${bad}`);
      await conservation(`${id}.conservation`);
      return { landed, refused, paid, ideal, maxGap, carryUnits: cu };
    }
    check(`${id}.collects-formula`, paid === ideal && ideal > 0n && cE.fundCarry === rem,
      `${o.note}: ${o.attempts} cranks tried every ${o.every} slot(s), minFundDt ${o.minFundDt}: ${landed} landed, ${refused} held, longest landed gap ${maxGap} slots; collected ${paid} == floor(formula over ${lastLand - start} slots) ${ideal}, carry ${cE.fundCarry} == remainder ${rem}`);
    check(`${id}.every-crank-exact`, allExact && landed > 0, `every landed crank's fundK / carry / direction == TS formula and none was one the formula holds ${bad}`);
    await conservation(`${id}.conservation`);
    return { landed, refused, paid, ideal, maxGap, carryUnits: 0n };
  }
  // RISK-A (Risk seat r2): $0.50, base 0.5%/8h, cap 1%/8h, the spec/client default minFundDt 10, cranks every 11 slots. Core's 11-slot cap is 0.
  await cadence("FR-CAD1", { initPrice: 5_000n, fundingCfg: packFund(0n, 50n, 1n), minFundDt: 10n, every: 11n, attempts: 12, move: false, note: "RISK-A $0.005 0.005%/8h cap 0.01%/8h" });
  // r1's example (Risk seat RISK-C): $5 at the 1%/8h cap (rate == cap), cranks every 2 slots, the smallest minFundDt (1).
  await cadence("FR-CAD2", { initPrice: 50_000n, fundingCfg: packFund(0n, 100n, 1n), minFundDt: 1n, every: 2n, attempts: 24, move: false, note: "r1 example $0.05 at the 0.01%/8h cap" });
  // ATK-K3 (Attacker seat r2): $0.20, rate 6%/8h, cap 10%/8h, minFundDt 1 (0 is now refused at init: FR-I0), a price-moving crank EVERY slot.
  {
    const r = await cadence("FR-K3", { initPrice: 20_000n, fundingCfg: packFund(0n, 60n, 1n), minFundDt: 1n, every: 1n, attempts: 40, move: true, moveAtoms: 3n, note: "ATK-K3 attacker $0.02 0.006%/8h cap 0.01%/8h" });
    check("FR-K3.attacker-held", r.refused > 0, `${r.refused} of the attacker's price-moving cranks were held because Core's per-update cap could not pay them`);
  }
  // FR-B0 (council r3 #1, ATK-B0; restated fix round 9): a market whose funding gap G fits inside the hold horizon is held and pays the formula.
  // Fix round 9 (council r9 #6) moved the horizon to holdSlots(ms) = ms - max(max(1, ms/8), min(ms/2, 300)) so a full hold leaves Core's Op 14
  // window min(ms/2, 300) slots of room; at maxStaleness 60 that is 30 slots, the reviewed e7b17f4c window. $0.40 (G = 18 < 30) is held and pays
  // (a market with G exactly at the horizon, $0.24, can only pay on the heartbeat landing and may lose 1 unit there: the stated heartbeat loss);
  // FR-B0R: the r3 ATK-B0 market itself ($0.20, G = 36 > 30) is now the STATED residual (paid 0: the cost of the horizon; r9 ELF: held to 53, paid).
  {
    const r = await cadence("FR-B0", { initPrice: 4_000n, fundingCfg: packFund(0n, 50n, 1n), minFundDt: 1n, every: 1n, attempts: 200, move: true, moveAtoms: 1n, maxMove: 100n, mmBps: 600n, maxStaleness: 60n, note: "payer every slot $0.004 0.005%/8h cap 0.01%/8h maxStal 60 (G = 18 inside the horizon 30)" });
    check("FR-B0.band-held", fundingRegime(4_000n, 100n, 60n) === "held" && holdSlots(60n) === 30n && (4_000n * 100n * 18n) / FUND_D === 1n && (4_000n * 100n * 17n) / FUND_D === 0n && r.refused > 0,
      `regime ${fundingRegime(4_000n, 100n, 60n)} (G = 18; Core cap over holdSlots ${holdSlots(60n)} = ${(4_000n * 100n * holdSlots(60n)) / FUND_D} unit); ${r.refused} of the payer's cranks held`);
  }
  await cadence("FR-B0R", { initPrice: 2_001n, fundingCfg: packFund(0n, 50n, 1n), minFundDt: 1n, every: 1n, attempts: 120, move: true, moveAtoms: 1n, maxMove: 100n, mmBps: 600n, maxStaleness: 60n, expectZero: true, note: `r3 ATK-B0 market $0.002 maxStal 60, G = 36 > horizon ${holdSlots(60n)} (regime ${fundingRegime(2_001n, 100n, 60n)})` });
  // FR-HZ0 (fix round 9 #6, mutants holdhalf / hznold): the no-op hold ends exactly at the horizon. $0.007 rate == cap 0.01%/8h, maxStaleness 21:
  // holdSlots(21) = 11 (holdhalf: 10, where Core's cap is 0 so the no-op hold is off and the crank lands at minFundDt paying 0); G = 11, so the
  // payer's flat cranks are held to dt 11 and each landing pays 1 unit.
  {
    const r = await cadence("FR-HZ0", { initPrice: 7_000n, fundingCfg: packFund(0n, 100n, 1n), minFundDt: 5n, every: 1n, attempts: 40, move: false, maxStaleness: 21n, note: "flat $0.007 rate == cap maxStal 21 (horizon 11, G = 11)" });
    check("FR-HZ0.heartbeat-at-horizon", holdSlots(21n) === 11n && r.maxGap >= 11n && r.maxGap <= 13n && r.paid > 0n, `holdSlots(21) ${holdSlots(21n)}: largest landing gap ${r.maxGap} (want 11..13: held to the horizon, then paid), paid ${r.paid}`);
  }
  // FR-B1: the stated residual. $0.002 at cap 0.01%/8h, maxStaleness 40: Core's cap over holdSlots(40) = 20 slots is 0 and over 40 slots is 1 K unit, so
  // only gaps in (20, 40] could pay, and a cranker who lands first pre-empts them. The relay sends 0 here, exactly as the spec states.
  await cadence("FR-B1", { initPrice: 2_001n, fundingCfg: packFund(0n, 50n, 1n), minFundDt: 1n, every: 1n, attempts: 120, move: true, moveAtoms: 1n, maxMove: 100n, mmBps: 600n, maxStaleness: 40n, expectZero: true, note: `residual band $0.002 maxStal 40 (regime ${fundingRegime(2_001n, 100n, 40n)})` });
  // FR-HC (council r4 #2): the dt = 1 half clamp. Core halves the price-move budget when curSlot == lastSlot + 1 (SimpleOps moveDen), so a
  // source 1.2x the half clamp away uses the whole halved budget: remBudget = 0 and the reviewed ELF 567306a9 exempted that crank from the hold,
  // paid 0 and dropped the carry above capHold (r4 Risk sim: 160456 of 179999 paid by an every-slot payer). The fix refuses a halved crank unless
  // Core's cap pays its new whole units. $0.05 at the 0.01%/8h cap, maxStaleness 36 (horizon 18, capHold 12 units, so the drop shows within ~30 slots;
  // fix round 9: was maxStaleness 20, whose r9 hold window ms - ms/8 = 18 is the new horizon of ms 36), source 3 bps away.
  {
    const r = await cadence("FR-HC1", { initPrice: 50_000n, fundingCfg: packFund(0n, 100n, 1n), minFundDt: 1n, every: 1n, attempts: 150, move: true, moveAtoms: 15n, maxStaleness: 36n, allowCarry: true, note: "r4 #2 payer every slot, remBudget = 0 at dt 1 ($0.05, rate == cap 0.01%/8h, source +-3 bps, maxStal 36)" });
    check("FR-HC1.cranks-held", r.refused > 0 && r.paid + r.carryUnits === r.ideal, `${r.refused} cranks held; collected ${r.paid} + ${r.carryUnits} carried of formula ${r.ideal}`);
    // sibling: remBudget < pCap at dt 1 ($100: Core's 1-slot cap is 13.9 atoms = 138,888 K units, the halved step (25000 atoms) leaves 10 atoms of budget)
    const r2 = await cadence("FR-HC2", { initPrice: 100_000_000n, fundingCfg: packFund(0n, 10_000n, 100n), minFundDt: 1n, every: 1n, attempts: 100, move: true, moveAtoms: 24_990n, maxStaleness: 36n, allowCarry: true, note: "r4 #2 sibling remBudget < pCap at dt 1 ($100, rate == cap, source +-2.499 bps, maxStal 36)" });
    check("FR-HC2.cranks-held", r2.refused > 0 && r2.paid + r2.carryUnits === r2.ideal, `${r2.refused} cranks held; collected ${r2.paid} + ${r2.carryUnits} carried of formula ${r2.ideal}`);
  }
  // FR-CAP (council r4 #4, #7): rate == cap. The hold is the steady state: a payer cranking every slot is held on most attempts and lands about
  // once per `need <= pCap` slots; every landed gap stays below maxStaleness (the keeper window is never closed) and the funding is the formula.
  // Fix round 9 (#6): at rate == cap Core's cap equals the accrual, so a whole unit the carry picks up is never repaid; the hold avoids that by
  // landing at a gap whose fractions do not roll over, and the horizon bounds the gaps it can choose. At maxStaleness 106 (horizon 53, the r9
  // window of ms 60) the run pays the formula (FR-CAP); at maxStaleness 60 (horizon 30) a few whole units stay CARRIED (owed, none dropped:
  // FR-CAP60, the stated cost of the horizon at rate == cap on a 24 s market).
  // K units: FR-CAP starts at 40,002 atoms (5/9 K unit a slot: the fractions close every 9 slots, well inside the horizon). At $0.05 (25/36, a 36-slot
  // cycle) one missed slot can already leave 1 K unit carried, as on FR-CAP60.
  {
    const r = await cadence("FR-CAP", { initPrice: 39_992n, fundingCfg: packFund(0n, 100n, 1n), minFundDt: 1n, every: 1n, attempts: 150, move: true, moveAtoms: 1n, maxStaleness: 106n, note: "r4 #7 rate == cap, every-slot cranker ($0.04, 0.01%/8h cap, maxStal 106, horizon 53)" });
    check("FR-CAP.steady-state", r.landed > 0 && r.refused > 0 && r.maxGap <= holdSlots(106n), `rate == cap: ${r.landed} landed, ${r.refused} held of ${r.landed + r.refused + 0} counted attempts (the hold is the normal state at the cap), longest landed gap ${r.maxGap} <= horizon ${holdSlots(106n)} < maxStaleness 106`);
    const r6 = await cadence("FR-CAP60", { initPrice: 49_990n, fundingCfg: packFund(0n, 100n, 1n), minFundDt: 1n, every: 1n, attempts: 150, move: true, moveAtoms: 1n, maxStaleness: 60n, allowCarry: true, note: "rate == cap, every-slot cranker ($0.05, 0.01%/8h cap, maxStal 60, horizon 30)" });
    check("FR-CAP60.steady-state", r6.landed > 0 && r6.refused > 0 && r6.maxGap <= holdSlots(60n), `rate == cap at maxStaleness 60: ${r6.landed} landed, ${r6.refused} held, longest landed gap ${r6.maxGap} <= horizon ${holdSlots(60n)}; ${r6.carryUnits} whole unit(s) carried at the end`);
  }
  // FR-I0 (council r2 #1): InitRelay mode 1 refuses minFundDt 0 (minFundDtOk: 1 <= minFundDt <= maxStaleness/2).
  {
    const bad0 = await relay1Market({ fundingCfg: FC, mult: 10_000n, minFundDt: 0n });
    await expectFail("FR-I0.min-fund-dt-zero-refused", bad0.ixs, bad0.signers, RERR.badParams, "InitRelay mode 1 with minFundDt 0");
  }
  // FR-I2 (council r1 #2): InitRelay refuses minFundDt > maxStaleness/2 (else a flat source lets anyone force WINDDOWN via Core Op 14).
  {
    const bad = await relay1Market({ fundingCfg: FC, mult: 10_000n, minFundDt: 400n, maxStaleness: 60n, srcPrice: 100_010_000n });
    let landedBad = true; try { await send(bad.ixs, bad.signers); } catch (e: any) { landedBad = false; const m = /custom program error: 0x([0-9a-f]+)/i.exec(`${e?.message} ${(e?.logs ?? []).join(" ")}`); check("FR-I2.init-refused", !!m && parseInt(m[1], 16) === RERR.badParams, `InitRelay with minFundDt 400 on a maxStaleness-60 market refused ${m ? parseInt(m[1], 16) : "?"} (want ${RERR.badParams}): the relay could never refresh a flat source inside maxStaleness`); }
    if (landedBad) {
      check("FR-I2.init-refused", false, "InitRelay with minFundDt 400 > maxStaleness 60 / 2 LANDED");
      // reproduce the attack the bound prevents: flat source, crank held, mark ages past maxStaleness, ANYONE winds the market down
      const pr = await newPair(); await send([crankR(bad)], []); await send([trade(P, { dex: DEX, market: bad.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: SEND_FUND_Q })], [pr.a, pr.b]);
      const last0 = parseMarket(await acct(bad.MKT)).lastOracleSlot; await waitUntilSlot(last0 + 62n);
      await writeSource(bad.srcK.publicKey, 100_010_000n);
      await expectHeld("FR-I2.repro-crank-held", bad, "flat source, dt 62 < minFundDt 400: the keeper cannot refresh");
      let wound = true; try { await send([startWindDown(P, { market: bad.MKT })], []); } catch { wound = false; }
      check("FR-I2.repro-flat-source-cannot-be-forced-down", !wound, `Op 14 on a healthy flat-source market ${wound ? "LANDED (anyone forced WINDDOWN)" : "refused"}`);
    }
    const edge = await relay1Market({ fundingCfg: FC, mult: 10_000n, minFundDt: 30n, maxStaleness: 60n });
    await send(edge.ixs, edge.signers);
    check("FR-I2.boundary-accepted", parseRelayCfg(await acct(edge.CFG)).minFundDt === 30n, "minFundDt 30 == maxStaleness 60 / 2 accepted");
  }
  // FR-F1 (council r1 #2): flat source + boundary params: the crank is refused for dt < minFundDt and always accepted for dt in [minFundDt, maxStaleness],
  // so a keeper that cranks once per window keeps the market alive past several maxStaleness periods (zero-funding heartbeat: price unchanged, nothing due).
  {
    const m = await relay1Market({ fundingCfg: FC, mult: 10_000n, minFundDt: 12n, maxStaleness: 24n, srcPrice: 100_010_000n });
    await send(m.ixs, m.signers); await send([crankR(m)], []);
    const pr = await newPair(); await send([trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: SEND_FUND_Q })], [pr.a, pr.b]);
    const t0 = parseMarket(await acct(m.MKT)).lastOracleSlot; let ok = true, beat = 0, early = "";
    await writeSource(m.srcK.publicKey, 100_010_000n);
    await expectHeld("FR-F1.early-heartbeat-held", m, "flat source, dt 1-2 < minFundDt 12");
    // FR-HOLD1 (fix round 7): a held crank bundled into a user's trade no longer fails the trade (r6/r7: tooSoon 971 reverted the whole transaction)
    { const oi0 = parseMarket(await acct(m.MKT)).oiLong;
      await expectHeld("FR-HOLD1.held-crank-bundled", m, "[flat Crank at dt < minFundDt 12, open 1_000_000] in one transaction", [trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: 1_000_000n })], [pr.a, pr.b]);
      check("FR-HOLD1.trade-landed", parseMarket(await acct(m.MKT)).oiLong === oi0 + 1_000_000n, `the bundled open landed: OI ${oi0} -> ${parseMarket(await acct(m.MKT)).oiLong}`); }
    for (let i = 0; i < 4; i++) {
      const last = parseMarket(await acct(m.MKT)).lastOracleSlot; await waitUntilSlot(last + 12n);
      await writeSource(m.srcK.publicKey, 100_010_000n); // same price, fresh publish time
      try { await send([crankR(m)], []); beat++; } catch (e: any) { ok = false; early = String(e?.message ?? e).slice(0, 100); }
    }
    const t1 = parseMarket(await acct(m.MKT)).lastOracleSlot;
    let wound = true; try { await send([startWindDown(P, { market: m.MKT })], []); } catch { wound = false; }
    check("FR-F1.flat-source-kept-alive", ok && beat === 4 && t1 - t0 >= 48n && !wound && parseMarket(await acct(m.MKT)).statusName !== "WindDown", `${beat}/4 heartbeat cranks (one per 12 slots) landed on a flat source; ${t1 - t0} slots elapsed (> 2 x maxStaleness 24) and Op 14 ${wound ? "LANDED" : "refused"} ${early}`);
  }
  // FR-H2 (council r1 #4): the halt -> reduce-only -> forced wind-down path for the MODE-1 class (oracleAuth = relay PDA), end to end
  {
    const m = await relay1Market({ fundingCfg: FC, mult: 10_000n, maxStaleness: 40n });
    await send(m.ixs, m.signers); await send([crankR(m)], []);
    const pr = await newPair(); const tr = (mode: number, qty: bigint) => trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode, qty });
    await send([crankR(m), tr(TRADE_MODE.OPEN, SEND_FUND_Q)], [pr.a, pr.b]);
    await send([setHalt(RP, { cfg: m.CFG, guardian: guardian.publicKey, halt: true })], [guardian]);
    const lastOr = parseMarket(await acct(m.MKT)).lastOracleSlot;
    await expectFail("FR-H2.crank-refused-while-halted", [crankR(m)], [], RERR.halted, "mode-1 Crank after SetHalt(1): no CPI, the mark ages");
    await expectFail("FR-H2.wind-down-not-yet", [startWindDown(P, { market: m.MKT })], [], 105, "Op 14 before the oracle is maxStaleness 40 old");
    await waitUntilSlot(lastOr + 40n + 3n);
    await expectFail("FR-H2.open-refused-stale", [tr(TRADE_MODE.OPEN, 1_000_000n)], [pr.a, pr.b], 106, "open on the stale mode-1 market (Core oracleStale 106)");
    await send([tr(TRADE_MODE.CLOSE, 4_000_000n)], [pr.a, pr.b]);
    const mo = parseMarket(await acct(m.MKT));
    check("FR-H2.reduce-only-close-works", mo.oiLong === SEND_FUND_Q - 4_000_000n && mo.oiShort === SEND_FUND_Q - 4_000_000n, `mode-1 close of 4_000_000 landed on the stale halted market: OI ${mo.oiLong}/${mo.oiShort}`);
    await send([startWindDown(P, { market: m.MKT })], []);
    check("FR-H2.wind-down-permissionless", parseMarket(await acct(m.MKT)).statusName === "WindDown", `Op 14 landed once age > maxStaleness: ${parseMarket(await acct(m.MKT)).statusName}`);
    // FR-NA1 (council r9 #4): on a market Core no longer runs (WindDown), a crank is a HOLD (EVT_HOLD target 0, status), not notActive 972, so a
    // keeper's bundled [crank, close] still closes (r9 ELF 1269e52b: the whole transaction failed 972). The guardian unhalts first: a halted
    // relay still FAILS its cranks (halted 961, FR-H2.crank-refused-while-halted).
    {
      await send([setHalt(RP, { cfg: m.CFG, guardian: guardian.publicKey, halt: false })], [guardian]);
      const mb = parseMarket(await acct(m.MKT)), cb = parseRelayCfg(await acct(m.CFG)); await writeSource(m.srcK.publicKey, mb.markPrice);
      let seen = "", ok = false;
      try {
        const sig = await send([crankR(m), tr(TRADE_MODE.CLOSE, 1_000_000n)], [pr.a, pr.b]);
        const tx = await conn.getTransaction(sig, { commitment: "confirmed", maxSupportedTransactionVersion: 0 });
        const hl = (tx?.meta?.logMessages ?? []).map((l) => /Program log: 0x7f, (.*)$/.exec(l)).find((x) => x), hv = hl ? hl[1].split(", ").map((x) => BigInt(x.trim())) : [];
        const ma = parseMarket(await acct(m.MKT)), ca = parseRelayCfg(await acct(m.CFG));
        ok = hv.length === 4 && hv[0] === 0n && hv[3] !== 0n && ma.oiLong === mb.oiLong - 1_000_000n && ma.lastOracleSlot === mb.lastOracleSlot && ma.markPrice === mb.markPrice && ca.crankCount === cb.crankCount;
        seen = `bundled [crank, close 1_000_000] on the ${mb.statusName} market: tx succeeded; EVT_HOLD ${hl ? hl[1] : "none"} (want target 0 + status != Active); OI ${mb.oiLong} -> ${ma.oiLong}; oracle slot ${mb.lastOracleSlot} -> ${ma.lastOracleSlot}; crankCount ${cb.crankCount} -> ${ca.crankCount}`;
      } catch (e: any) { const mm = /custom program error: 0x([0-9a-f]+)/i.exec(`${e?.message ?? e} ${(e?.logs ?? []).join(" ")}`); seen = `bundled [crank, close] FAILED ${mm ? parseInt(mm[1], 16) : String(e?.message ?? e).slice(0, 120)} (r9: notActive 972)`; }
      check("FR-NA1.winddown-crank-holds-bundle-closes", ok, seen);
    }
    await conservation("FR-H2.conservation");
  }
  // FR-L1 (council r1 #5): premium decay. With decaySlots 30 and a 40+ slot gap Core would have decayed the premium to zero; the relay charges the
  // time-weighted average premium over the gap (p0*S/(2dt) for dt > S), never the undecayed p0 (the reviewed ELF charged p0 for the whole gap).
  await scenario("FR-L1", { fundingCfg: packFund(0n, 0n, 100n, 30n), mult: 10_000n, execBps: 4n, expectSign: 0, note: "decayed premium over a long gap" });
  // FR-K2 (carry direction, fix round 2: NETTING): premium starts positive (longs pay, carry accrues), then fills at exec < mark flip it
  // negative. An opposite-direction accrual is netted against the carry (signed total == signed formula); it is never dropped (r2 dropped it,
  // which let a payer wipe a multi-unit carry by flipping the premium for one crank) and never charged to the wrong side. Every crank is
  // checked against the independent TS formula (fundK, carry, direction byte); at least one crank must have netted a non-zero opposite carry.
  {
    const FCD = packFund(0n, 0n, 100n);
    const m = await relay1Market({ fundingCfg: FCD, mult: 10_000n });
    await send(m.ixs, m.signers); await send([crankR(m)], []);
    const pr = await newPair();
    const openAt = (bps: bigint) => send([trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: 2_500_000n, execPrice: (100_000_000n * (10_000n + bps)) / 10_000n })], [pr.a, pr.b]);
    let allExact = true, netted = 0, sawPos = 0, sawNeg = 0, bad = "", signedPaid = 0n, signedAccr = 0n; const c0k = parseRelayCfg(await acct(m.CFG));
    const stepCheck = async () => {
      const pre = await acct(m.MKT), pm = parseMarket(pre), cB = parseRelayCfg(await acct(m.CFG));
      await crankLand(m);
      const post = parseMarket(await acct(m.MKT)), cA = parseRelayCfg(await acct(m.CFG));
      const [fs_, f, rate, carryOut, , rSign, , , dirOut, accr] = expectFund({ oldP: pm.markPrice, prem: premOf(pre), fundingCfg: FCD, mult: 10_000n, dt: post.lastOracleSlot - pm.lastOracleSlot, maxMove: pm.maxMoveBps, maxStal: pm.maxStaleness, diff: post.markPrice - pm.markPrice, empty: false, carry: cB.fundCarry, carrySign: cB.carrySign });
      if (cA.cumFundK - cB.cumFundK !== f || cA.fundCarry !== carryOut || cA.carrySign !== dirOut) { allExact = false; bad ||= `sent ${cA.cumFundK - cB.cumFundK} vs ${f}, carry ${cA.fundCarry}/${cA.carrySign} vs ${carryOut}/${dirOut} (in ${cB.fundCarry}/dir ${cB.carrySign}, new dir ${rSign}, rate ${rate})`; }
      if (rate > 0n) { if (rSign === 0) sawPos++; else sawNeg++; }
      if (rate > 0n && cB.fundCarry > 0n && cB.carrySign !== rSign) netted++;
      signedPaid += fs_ === 0 ? f : -f; signedAccr += rSign === 0 ? accr : -accr;
    };
    // The carry is a remainder: for some slot counts it is exactly 0 when the premium flips, and then there is nothing to net. Flip again, at most 5 times.
    for (let round = 0; round === 0 || (netted === 0 && round < 5); round++) {
      for (let i = 0; i < 4; i++) { await openAt(4n); await sleep(300); await stepCheck(); }
      for (let i = 0; i < 7; i++) { await openAt(-4n); await sleep(300); await stepCheck(); }
    }
    const cEk = parseRelayCfg(await acct(m.CFG)), sv = (d: number, x: bigint) => (d === 0 ? x : -x);
    const signedOk = signedPaid * FUND_D + sv(cEk.carrySign, cEk.fundCarry) === sv(c0k.carrySign, c0k.fundCarry) + signedAccr;
    check("FR-K2.carry-direction", allExact && signedOk && sawPos > 0 && sawNeg > 0 && netted > 0, `${sawPos} longs-pay and ${sawNeg} shorts-pay cranks, every fundK / carry / direction == formula; ${netted} crank(s) netted a non-zero opposite carry; signed paid*D + carry == signed carry0 + accruals: ${signedOk} ${bad}`);
    await conservation("FR-K2.conservation");
  }

  // ===== fix round 7 (council lean-feedrelay-r7) =====================================================================================
  // FR-HT1 / FR-EW1 (r7 #4, #1): a dt = 1 crank whose target is a half-clamp room away is HELD (r7 ELF: it landed with Core's halved clamp,
  // so an every-slot keeper fell behind a cadence-2 one at odd maxMove) and lands one slot later with the full clamp. With alpha 5000 the held
  // crank still advances the EWMA (r7 ELF: a refused crank reverted it, the veto): EWMA after == smoothSource(EWMA before, source), the slot tag
  // == slot + 1, and the landing blends once more from there. No funding owed (rate 0), so the gate's only reason is the half clamp.
  const htRow = async (id: string, alpha: bigint, jump: bigint, empty = false) => {
    const m = await relay1Market({ fundingCfg: FC, mult: 10_000n, alpha, minFundDt: 1n, initPrice: 100_000_000n, srcPrice: 100_000_000n });
    await send(m.ixs, m.signers); await send([crankR(m)], []);
    if (!empty) { const pr = await newPair(); await send([trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: SEND_FUND_Q })], [pr.a, pr.b]); }
    let outcome = "", ok = false, seq = 0;
    for (; seq < 25 && !outcome; seq++) {
      const a0 = parseMarket(await acct(m.MKT)); await writeSource(m.srcK.publicKey, a0.markPrice);
      await waitUntilSlot(a0.lastOracleSlot + 2n); await crankLand(m, [], [], 400, () => writeSource(m.srcK.publicKey, a0.markPrice));
      const base = parseMarket(await acct(m.MKT)), src = base.markPrice + jump;
      await writeSource(m.srcK.publicKey, src);
      const c0 = parseRelayCfg(await acct(m.CFG)), mB = Buffer.from(await acct(m.MKT));
      for (let t = 0; t < 40; t++) {
        const tc = await tryCrank(m);
        if (tc.r === "same-slot") { await sleep(5); continue; }
        if (tc.r === "stale") break;
        if (tc.r === "refused") { outcome = "held by FAILING the transaction (tooSoon 971)"; ok = false; break; }
        const dtA = tc.slot - base.lastOracleSlot;
        if (tc.r === "landed") {
          const post = parseMarket(await acct(m.MKT));
          if (post.lastOracleSlot - base.lastOracleSlot === 1n) {
            if (empty) { ok = post.markPrice === src; outcome = `empty market: landed at dt 1 and Core snapped the mark ${base.markPrice} -> ${post.markPrice} (want the source ${src}: an empty market is never held as halved)`; }
            else { outcome = `LANDED at dt 1 with the halved clamp: mark ${base.markPrice} -> ${post.markPrice} (r7 ELF behaviour)`; ok = false; }
          }
          break;   // landed at dt >= 2 (missed the slot): next sequence
        }
        // held
        if (dtA !== 1n || empty) { outcome = `held at dt ${dtA}${empty ? " on an EMPTY market (Core would snap it)" : " (want only dt 1 holds here)"}`; ok = false; break; }
        const c1 = parseRelayCfg(await acct(m.CFG)), mH = await acct(m.MKT);
        const wantE1 = alpha === 0n ? c0.ewmaPrice : smoothTS(c0.ewmaPrice, src, alpha, 500n);
        const ewOk = alpha === 0n ? c1.ewmaPrice === c0.ewmaPrice : c1.ewmaPrice === wantE1 && c1.ewmaPrice !== c0.ewmaPrice && c1.ewmaTag === Number((tc.slot + 1n) & 0xffff_ffffn);
        const half = (base.markPrice * base.maxMoveBps) / 20_000n, tgt = alpha === 0n ? src : wantE1;
        await crankLand(m, [], [], 400, () => writeSource(m.srcK.publicKey, src));
        const post = parseMarket(await acct(m.MKT)), c2 = parseRelayCfg(await acct(m.CFG)), dtL = post.lastOracleSlot - base.lastOracleSlot;
        const full = (base.markPrice * base.maxMoveBps) / 10_000n, tgt2 = alpha === 0n ? src : smoothTS(c1.ewmaPrice, src, alpha, 500n);
        const want = tgt2 - base.markPrice < full ? tgt2 : base.markPrice + full;
        ok = Buffer.compare(mH, mB) === 0 && tgt - base.markPrice >= half && ewOk && dtL >= 2n && post.markPrice === want && (alpha === 0n || c2.ewmaPrice === tgt2);
        outcome = `held at dt 1 (target ${tgt} is ${tgt - base.markPrice} >= the half-clamp room ${half} away), market untouched; EWMA ${c0.ewmaPrice} -> ${c1.ewmaPrice} on the hold (want ${alpha === 0n ? "unchanged, alpha 0" : `${wantE1}, tag ${c1.ewmaTag} == slot + 1`}); landed at dt ${dtL}: mark ${base.markPrice} -> ${post.markPrice} (want ${want}: target ${tgt2}, full clamp ${full})`;
        break;
      }
    }
    check(`${id}.${empty ? "empty-snaps-at-dt1" : "halved-tracking-held"}`, ok, outcome || `no attempt reached dt 1 in ${seq} sequences`);
    await conservation(`${id}.conservation`);
  };
  await htRow("FR-HT1", 0n, 30_000n);        // $100, maxMove 5: half clamp 25000, full 50000; source 3 bps away
  await htRow("FR-EW1", 5_000n, 60_000n);
  await htRow("FR-HT0", 0n, 300_000n, true); // empty market: Core snaps (no clamp, nothing owed), so a dt = 1 crank 30 bps away lands at once    // alpha 5000: the EWMA moves 30000 toward the source on the held crank, 15000 more on the landing
  // FR-EW2 (r7 #1): the EWMA blends at most once per slot (Toly's adapter blends once per accepted update; Core refuses a second update in a slot).
  // [crank, crank] in one transaction: the first lands; the second sees the same EWMA (slot tag), so its price is unchanged and it is held at
  // dt 0. Without the tag (r7 ELF) the second blends again, its price moves and Core refuses the CPI (126): the whole transaction fails.
  {
    const m = await relay1Market({ fundingCfg: FC, mult: 10_000n, alpha: 5_000n, minFundDt: 1n, srcPrice: 100_000_000n });
    await send(m.ixs, m.signers); await send([crankR(m)], []);
    const a0 = parseMarket(await acct(m.MKT)); await waitUntilSlot(a0.lastOracleSlot + 2n);
    await writeSource(m.srcK.publicKey, 100_040_000n);
    const c0 = parseRelayCfg(await acct(m.CFG));
    let res = "", sig = "";
    for (let t = 0; t < 10 && !sig; t++) {
      try { sig = await send([crankR(m), crankR(m)], []); } catch (e: any) { const mm = /custom program error: 0x([0-9a-f]+)/i.exec(`${e?.message ?? e} ${(e?.logs ?? []).join(" ")}`); res = mm ? `refused ${parseInt(mm[1], 16)}` : String(e?.message ?? e).slice(0, 100); if (mm && parseInt(mm[1], 16) === 0x12c) { await writeSource(m.srcK.publicKey, 100_040_000n); continue; } break; }
    }
    const c1 = parseRelayCfg(await acct(m.CFG)), mk = parseMarket(await acct(m.MKT));
    const slot = sig ? BigInt((await conn.getTransaction(sig, { commitment: "confirmed", maxSupportedTransactionVersion: 0 }))?.slot ?? 0) : 0n;
    const once = smoothTS(c0.ewmaPrice, 100_040_000n, 5_000n, 500n);
    check("FR-EW2.once-per-slot", !!sig && c1.crankCount === c0.crankCount + 1n && c1.ewmaPrice === once && mk.markPrice === once && c1.ewmaTag === Number((slot + 1n) & 0xffff_ffffn),
      `[crank, crank] in one transaction: ${sig ? "landed" : res}; crankCount +${c1.crankCount - c0.crankCount} (want +1: the second is held), EWMA ${c0.ewmaPrice} -> ${c1.ewmaPrice} == one blend ${once} (two would be ${smoothTS(once, 100_040_000n, 5_000n, 500n)}), mark ${mk.markPrice}, tag ${c1.ewmaTag} == slot ${slot} + 1`);
  }
  // FR-B2 (r7 #5): when Core cannot pay a whole unit within holdSlots (capHold = 0: $0.0013, cap 0.01%/8h, maxStaleness 60, holdSlots 53), a flat crank
  // owing only a fraction is NOT held by the no-op rule: it lands from minFundDt on (r7 ELF: held until holdSlots, leaving the source's freshness to
  // the last maxStaleness/8 slots, about as close to the launcher's mark-age limit as the r7 council measured).
  {
    const m = await relay1Market({ fundingCfg: packFund(0n, 50n, 1n), mult: 10_000n, minFundDt: 5n, initPrice: 1_300n, srcPrice: 1_310n, maxStaleness: 60n, maxMove: 100n, mmBps: 600n });
    await send(m.ixs, m.signers); await send([crankR(m)], []);
    const pr = await newPair(); await send([trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: SEND_FUND_Q })], [pr.a, pr.b]);
    const mk0 = parseMarket(await acct(m.MKT)); await writeSource(m.srcK.publicKey, mk0.markPrice);
    await waitUntilSlot(mk0.lastOracleSlot + 1n); await crankLand(m);   // a landing just before: the next flat crank owes a fraction only
    const base = parseMarket(await acct(m.MKT)); await waitUntilSlot(base.lastOracleSlot + 6n); await writeSource(m.srcK.publicKey, base.markPrice);
    const capHold = (1_300n * 100n * holdSlots(60n)) / FUND_D;
    const tc = await tryCrank(m), post = parseMarket(await acct(m.MKT)), dt = post.lastOracleSlot - base.lastOracleSlot;
    check("FR-B2.cap0-noop-lands", capHold === 0n && tc.r === "landed" && dt >= 5n && dt < holdSlots(60n) && post.markPrice === base.markPrice,
      `capHold ${capHold} (Core's cap over holdSlots ${holdSlots(60n)} pays no unit), flat source, funding owed (fraction): crank ${tc.r} at dt ${dt} in [minFundDt 5, holdSlots) (r7 ELF: held, tooSoon 971, until holdSlots)`);
  }
  // FR-E1: Toly's EWMA in mode 1 (alpha 50%, maxDev 5%): a spike source moves the target by half, then Core's clamp bounds the step
  {
    const m = await relay1Market({ fundingCfg: FC, mult: 10_000n, alpha: 5000n });
    await send(m.ixs, m.signers); await send([crankR(m)], []);
    const e0 = parseRelayCfg(await acct(m.CFG)).ewmaPrice;
    await writeSource(m.srcK.publicKey, 104_000_000n); await sleep(450);
    await send([crankR(m)], []);
    const e1 = parseRelayCfg(await acct(m.CFG)).ewmaPrice, mk = parseMarket(await acct(m.MKT));
    check("FR-E1.ewma-smooths-source", e0 === 100_000_000n && e1 === 102_000_000n && mk.markPrice === 102_000_000n, `source 104.00 -> EWMA ${e0} -> ${e1} (50% of the gap, Toly's ewmaBlendU64); empty market: Core snaps the mark to ${mk.markPrice}`);
    await writeSource(m.srcK.publicKey, 130_000_000n); await sleep(450);
    await send([crankR(m)], []);
    const e2 = parseRelayCfg(await acct(m.CFG)).ewmaPrice;
    check("FR-E1.outlier-clamp", e2 === 104_550_000n, `source 130.00 (+27%): spike clamped by ewmaMaxDevBps 500 around the EWMA (102 -> 107.10), then blended 50%: EWMA ${e2} (want 104550000)`);
  }

  check("ID0.every-source-registered", regFails === 0, `${regFails} RegisterSource call(s) refused (the reviewed ELF has no root: every one)`);
  const failed = rows.filter((x) => !x.ok).length;
  const res = { relay: RP.toBase58(), cfg: CFG.toBase58(), feed: FEED.toBase58(), market: MKT.toBase58(), market2: MKT2.toBase58(), rows, passed: rows.length - failed, failed };
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(res, null, 1));
  console.log(`\nFEEDRELAY E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n"), "\n", String(e?.stack ?? "").split("\n").slice(0, 8).join("\n")); console.log(`\nFEEDRELAY E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
