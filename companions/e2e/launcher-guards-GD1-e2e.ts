/**
 * launcher guard rows GD1 (lane checklist-launcher, PROD-052 item 4): the registry duplicate loop (regDupLoop), the registry-entry state checks
 * (legState / ctlState), and the Activate oracle checks (checkOracleLeg, checkMarkSynced, legSpot, checkMarkTerms, canonMaxAge, requireEwmaTerms) of
 * Companions/Launcher.lean:1668-1724 and :2171-2221.
 * Every row is SIMULATE-ONLY and every account is PLANTED with the surfnet cheatcode (fresh keys per row, so rows do not depend on each other).
 *  - RegisterFeed (Op 5) rows: the planted registry already holds the feed; feed type 99 so that a skipped duplicate guard ends in feedNotAllowed 914
 *    instead of 1096.
 *  - Unverify (Op 7) rows reach legState / ctlState: a live, valid entry + feed ends in stillValid 1097; a violated legState guard ends in
 *    feedNotRegistered 1094 (rows use a retired entry, status 2, so that a skipped guard makes Unverify SUCCEED); a ctlState mismatch makes
 *    the entry "bad" and Unverify succeeds (a skipped ctlState guard ends in 1097).
 *  - Activate (Op 3) rows: planted cfg / record / registry / adapter / market / buffer pool / Pyth feed that pass on the head ELF (control row simulates OK);
 *    each row then violates exactly one guard and asserts that guard's own error.
 * Not covered here (reason in ci/launcher-mutants-equivalent.tsv): canonMaxAge IT (308).
 * Env as launcher-e2e.ts (SOLANA_RPC_URL, V2_MANIFEST, LAUNCHER_ID, HOME, OUT_JSON).
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, SystemProgram, SYSVAR_CLOCK_PUBKEY, Transaction, TransactionInstruction } from "@solana/web3.js";
import { deriveOracleAuth } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { mockPythBytes } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import { LERR, LAUNCHER_CFG_SIZE_V7, MARKET_RECORD_SIZE, FEED_REGISTRY_SIZE, activate, unverify, PYTH_RECEIVER } from "../client/launcher.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const IM = new PublicKey(mani.insuranceModule), OA = new PublicKey(mani.oracleAdapter);
const LP = new PublicKey(process.env.LAUNCHER_ID!);
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const LAUNCHER_VERSION = 10;

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
async function setRaw(key: PublicKey, owner: PublicKey, data: Buffer, lamports?: number) {
  const lam = lamports ?? await conn.getMinimumBalanceForRentExemption(data.length);
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
    params: [key.toBase58(), { lamports: lam, data: data.toString("hex"), owner: owner.toBase58(), executable: false }] }) });
  const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`);
}
/** simulate one instruction; `want` = custom code (number), built-in InstructionError name (string) or null (must succeed) */
async function simRow(id: string, ix: TransactionInstruction, signers: Keypair[], want: number | string | null, why: string) {
  const tx = new Transaction().add(ix); tx.feePayer = funder.publicKey;
  const sim = await conn.simulateTransaction(tx, [funder, ...signers.filter((k) => !k.publicKey.equals(funder.publicKey))]);
  const err: any = sim.value.err; const ie = err?.InstructionError?.[1];
  const got: number | string | null = err === null ? null : typeof ie?.Custom === "number" ? ie.Custom : typeof ie === "string" ? ie : `other:${JSON.stringify(err).slice(0, 100)}`;
  check(id, got === want, `${why}: ${got === null ? "would LAND (simulated)" : "refused " + got} (want ${want === null ? "success" : want}; simulated)${got !== want && sim.value.logs ? " " + sim.value.logs.slice(-3).join(" | ").slice(0, 200) : ""}`);
}
const fresh = () => Keypair.generate().publicKey;
const u64 = (b: Buffer, o: number, v: bigint) => b.writeBigUInt64LE(v, o);
const r = (pubkey: PublicKey, isSigner = false) => ({ pubkey, isSigner, isWritable: false });
const w = (pubkey: PublicKey, isSigner = false) => ({ pubkey, isSigner, isWritable: true });

// ---- layout (Companions/Launcher.lean CfgOff / RegOff / EntOff / RecOff; Percolator OracleAdapter AdpOff; Core Market via percolator-cli MktOff)
const DISC_PYTH = 0xCDF47E9D6323F122n, DISC_CL = 0x754981804245B360n, DISC_SB = 0x28DBD70AC46C1BC4n;
const MARKET_SIZE_CORE = 464, POOL_SIZE = 168, ADP_SIZE = 312;
const ownerKp = Keypair.generate();
const MK = { magic: 0, status: 4, marketId: 8, dex: 16, oracleAuth: 48, markPrice: 80, lastOracleSlot: 88, maxStaleness: 112, maxMoveBps: 160, fundingCfg: 344, bufferAuth: 408 };

const cfgBytes = (o: { registry: PublicKey; oracleAdapterProg?: PublicKey; feedOwner0?: PublicKey; percProg?: PublicKey; dex?: PublicKey; insProg?: PublicKey }) => {
  const b = Buffer.alloc(LAUNCHER_CFG_SIZE_V7); b.writeUInt32LE(0x46434c50, 0); b[4] = LAUNCHER_VERSION;
  (o.percProg ?? P).toBuffer().copy(b, 8); (o.dex ?? DEX).toBuffer().copy(b, 40); MINT.toBuffer().copy(b, 72); ownerKp.publicKey.toBuffer().copy(b, 104);
  (o.insProg ?? IM).toBuffer().copy(b, 136); (o.oracleAdapterProg ?? fresh()).toBuffer().copy(b, 168);
  if (o.feedOwner0) o.feedOwner0.toBuffer().copy(b, 248);
  o.registry.toBuffer().copy(b, 472); return b;
};
const regBytes = (cfg: PublicKey, count: number, ents: Buffer[]) => {
  const b = Buffer.alloc(FEED_REGISTRY_SIZE); b.writeUInt32LE(0x52464c50, 0); b[4] = LAUNCHER_VERSION; u64(b, 8, BigInt(count)); cfg.toBuffer().copy(b, 16);
  ents.forEach((e, i) => e.copy(b, 64 + 176 * i)); return b;
};
type Ent = { feed: PublicKey; owner: PublicKey; feedId?: Buffer; ctl1?: Buffer; ctl2?: Buffer; type: number; status: number };
const entBytes = (e: Ent) => { const b = Buffer.alloc(176); e.feed.toBuffer().copy(b, 0); e.owner.toBuffer().copy(b, 32); e.feedId?.copy(b, 64); e.ctl1?.copy(b, 96); e.ctl2?.copy(b, 128); b[160] = e.type; b[161] = e.status; return b; };
const recBytes = (o: { cfg: PublicKey; verified: number; adapter: PublicKey; market?: PublicKey; marketId?: bigint }) => {
  const b = Buffer.alloc(MARKET_RECORD_SIZE); b.writeUInt32LE(0x524d4c50, 0); b[5] = o.verified; o.cfg.toBuffer().copy(b, 8); (o.market ?? PublicKey.default).toBuffer().copy(b, 40);
  u64(b, 104, o.marketId ?? 0n); o.adapter.toBuffer().copy(b, 176); return b;
};

async function main() {
  console.log(`launcher GD1 guards e2e: RPC ${RPC} launcher ${LP.toBase58()}`);

  // ================= regDupLoop (Launcher.lean:1668-1676): RegisterFeed of an already registered feed account
  {
    const dupRow = async (id: string, why: string, dupAt: number) => {
      const cfgK = fresh(), regK = fresh(), feed = fresh(); const others = [fresh(), fresh(), fresh()];
      const ents = others.map((k, i) => entBytes({ feed: i === dupAt ? feed : k, owner: fresh(), type: 1, status: 1 }));
      await setRaw(cfgK, LP, cfgBytes({ registry: regK })); await setRaw(regK, LP, regBytes(cfgK, 3, ents));
      const ix = new TransactionInstruction({ programId: LP, keys: [r(cfgK), w(regK), r(ownerKp.publicKey, true), r(feed)], data: Buffer.from([5, 99, 0, 0, 0]) });
      await simRow(id, ix, [ownerKp], LERR.badRegistry, why);
    };
    // control: the feed is not in the registry; the next outcome is feedNotAllowed (type 99)
    { const cfgK = fresh(), regK = fresh(), feed = fresh();
      await setRaw(cfgK, LP, cfgBytes({ registry: regK })); await setRaw(regK, LP, regBytes(cfgK, 1, [entBytes({ feed: fresh(), owner: fresh(), type: 1, status: 1 })]));
      await simRow("GD1.reg.dup-control-absent", new TransactionInstruction({ programId: LP, keys: [r(cfgK), w(regK), r(ownerKp.publicKey, true), r(feed)], data: Buffer.from([5, 99, 0, 0, 0]) }),
        [ownerKp], LERR.feedNotAllowed, "feed not in the registry: the dup loop passes, feed type 99 refused"); }
    await dupRow("GD1.reg.dup-at-0", "the feed account is already entry 0 of 3 (badRegistry, not feedNotAllowed)", 0);
    await dupRow("GD1.reg.dup-at-2", "the feed account is already entry 2 of 3", 2);
  }

  // ================= Unverify rows (legState / ctlState): planted cfg, registry, record (verified = 1), adapter cfg, one leg feed
  type UO = { type?: number; idx?: number; count?: number; status?: number; entMut?: (e: Ent) => void; adpMut?: (a: Buffer) => void; feedLen?: number; feedMut?: (d: Buffer) => void;
    feedOwner?: PublicKey; passKey?: "other" };
  const uvRow = async (id: string, why: string, want: number | null, o: UO = {}) => {
    const type = o.type ?? 1, fid = Buffer.from(Keypair.generate().publicKey.toBuffer()), c1 = Buffer.from(fresh().toBuffer()), c2 = Buffer.from(fresh().toBuffer());
    const cfgK = fresh(), regK = fresh(), recK = fresh(), adpK = fresh(), feedK = fresh(), AO = fresh(), FO = fresh();
    const ent: Ent = { feed: feedK, owner: FO, feedId: type === 1 ? fid : undefined, ctl1: type === 1 ? undefined : c1, ctl2: type === 1 ? undefined : c2, type, status: o.status ?? 1 };
    o.entMut?.(ent);
    const e = entBytes(ent);
    await setRaw(cfgK, LP, cfgBytes({ registry: regK, oracleAdapterProg: AO }));
    await setRaw(regK, LP, regBytes(cfgK, o.count ?? 1, [e, e]));
    await setRaw(recK, LP, recBytes({ cfg: cfgK, verified: 1, adapter: adpK }));
    const a = Buffer.alloc(ADP_SIZE); a[5] = type; feedK.toBuffer().copy(a, 72); FO.toBuffer().copy(a, 128); if (type === 1) fid.copy(a, 160);
    o.adpMut?.(a); await setRaw(adpK, AO, a);
    const len = o.feedLen ?? (type === 1 ? 133 : type === 2 ? 200 : 2392);
    const d = Buffer.alloc(len);
    if (type === 1) { d.writeBigUInt64LE(DISC_PYTH, 0); fid.copy(d, 41); }
    else if (type === 2) { d.writeBigUInt64LE(DISC_CL, 0); c1.copy(d, 10); c2.copy(d, 74); }
    else { d.writeBigUInt64LE(DISC_SB, 0); c1.copy(d, 2056); c2.copy(d, 2120); }
    o.feedMut?.(d);
    const passK = o.passKey === "other" ? fresh() : feedK;
    await setRaw(passK, o.feedOwner ?? FO, d);
    const ix = unverify(LP, { cfg: cfgK, record: recK, oracleCfg: adpK, registry: regK, legs: [{ feed: passK, idx: o.idx ?? 0 }] });
    await simRow(id, ix, [], want, why);
  };
  const SV = LERR.stillValid, NR = LERR.feedNotRegistered;
  // --- controls: a live, valid leg of each type is "still valid" (kills the ftype dispatch at 1695 IT/IF and 1700 IT/IF)
  await uvRow("GD1.uv.live-pyth", "valid live Pyth entry + feed: Unverify refused stillValid", SV, { type: 1 });
  await uvRow("GD1.uv.live-chainlink", "valid live Chainlink entry + feed: Unverify refused stillValid", SV, { type: 2 });
  await uvRow("GD1.uv.live-switchboard", "valid live Switchboard entry + feed: Unverify refused stillValid", SV, { type: 3 });
  // --- legState guards (Launcher.lean:1715-1723); retired entry (status 2) so that a skipped guard lets Unverify succeed
  await uvRow("GD1.leg.idx-at-count", "leg index == registry count (entry beyond the count is a copy of the valid one)", NR, { status: 2, idx: 1, count: 1 });
  await uvRow("GD1.leg.entry-feed-account", "entry.feedAccount != the adapter's feed account", NR, { status: 2, entMut: (e) => { e.feed = fresh(); } });
  await uvRow("GD1.leg.entry-feed-owner", "entry.feedOwner != the adapter's pinned feed owner", NR, { status: 2, entMut: (e) => { e.owner = fresh(); } });
  await uvRow("GD1.leg.entry-feed-type", "entry.feedType != the adapter's feed type", NR, { status: 2, entMut: (e) => { e.type = 9; } });
  await uvRow("GD1.leg.pyth-feed-id", "Pyth: entry.feedId != the adapter's pinned feed id", NR, { type: 1, status: 2, entMut: (e) => { e.feedId = Buffer.from(fresh().toBuffer()); } });
  await uvRow("GD1.leg.chainlink-no-feed-id-check", "Chainlink: the adapter's feed-id field differs from the entry's (zero) feed id: no check applies, retired entry => Unverify succeeds", null,
    { type: 2, status: 2, adpMut: (a) => { fresh().toBuffer().copy(a, 160); } });
  await uvRow("GD1.leg.passed-feed-key", "the feed account passed is not the adapter's feed account (entry and adapter agree)", NR, { status: 2, passKey: "other" });
  await uvRow("GD1.leg.retired", "valid retired entry (status 2) with a valid feed: leg is bad, Unverify succeeds", null, { status: 2 });
  // --- ctlState guards (Launcher.lean:1692-1710): live entry, ONE mismatch in the feed account => bad => Unverify succeeds
  await uvRow("GD1.ctl.owner", "feed account's owner != entry.feedOwner (Pyth)", null, { type: 1, feedOwner: fresh() });
  await uvRow("GD1.ctl.pyth-short", "Pyth feed data 132 B < 133 (disc and feed id in place)", null, { type: 1, feedLen: 132 });
  await uvRow("GD1.ctl.pyth-disc", "Pyth feed data with a wrong discriminator", null, { type: 1, feedMut: (d) => { d.writeBigUInt64LE(DISC_CL, 0); } });
  await uvRow("GD1.ctl.pyth-feed-id", "Pyth feed data carries another feed id than the entry", null, { type: 1, feedMut: (d) => { fresh().toBuffer().copy(d, 41); } });
  await uvRow("GD1.ctl.chainlink-short", "Chainlink feed data 199 B < 200", null, { type: 2, feedLen: 199 });
  await uvRow("GD1.ctl.chainlink-disc", "Chainlink feed data with a wrong discriminator", null, { type: 2, feedMut: (d) => { d.writeBigUInt64LE(DISC_PYTH, 0); } });
  await uvRow("GD1.ctl.chainlink-owner", "Chainlink store owner (@10) changed", null, { type: 2, feedMut: (d) => { fresh().toBuffer().copy(d, 10); } });
  await uvRow("GD1.ctl.chainlink-writer", "Chainlink writer (@74) changed", null, { type: 2, feedMut: (d) => { fresh().toBuffer().copy(d, 74); } });
  await uvRow("GD1.ctl.sb-short", "Switchboard feed data 2391 B < 2392", null, { type: 3, feedLen: 2391 });
  await uvRow("GD1.ctl.sb-disc", "Switchboard feed data with a wrong discriminator", null, { type: 3, feedMut: (d) => { d.writeBigUInt64LE(DISC_PYTH, 0); } });
  await uvRow("GD1.ctl.sb-authority", "Switchboard authority (@2056) changed", null, { type: 3, feedMut: (d) => { fresh().toBuffer().copy(d, 2056); } });
  await uvRow("GD1.ctl.sb-feed-hash", "Switchboard feed hash (@2120) changed", null, { type: 3, feedMut: (d) => { fresh().toBuffer().copy(d, 2120); } });

  // ================= Activate rows: everything planted
  const clk = (await conn.getAccountInfo(SYSVAR_CLOCK_PUBKEY, "confirmed"))!.data as Buffer;
  const curSlot = clk.readBigUInt64LE(0), curTs = clk.readBigInt64LE(32);
  check("GD1.act.clock-sane", curSlot > 1000n, `cluster slot ${curSlot} (the stale-mark row sets lastOracleSlot 0)`);
  type AO2 = { mark?: bigint; feedPx?: bigint; feedConf?: bigint; lastSlot?: bigint; ms?: bigint; mv?: bigint; fund?: bigint; flags?: number; adpFeedType?: number; adpFeedOwner?: PublicKey;
    adpFeedId?: Buffer | null; entStatus?: number; maxAge?: bigint; alpha?: bigint; maxDev?: bigint; ewma?: bigint; maxConf?: bigint };
  const actRow = async (id: string, why: string, want: number | null, o: AO2 = {}) => {
    const cfgK = fresh(), regK = fresh(), recK = fresh(), mktK = fresh(), adpK = fresh(), poolK = fresh(), feedK = fresh(), PYR = fresh();
    const fid = Buffer.from(fresh().toBuffer()), MID = 7n;
    const [oauth, obump] = deriveOracleAuth(OA, adpK);
    await setRaw(cfgK, LP, cfgBytes({ registry: regK, oracleAdapterProg: OA, feedOwner0: PYR }));
    await setRaw(regK, LP, regBytes(cfgK, 1, [entBytes({ feed: feedK, owner: PYR, feedId: fid, type: 1, status: o.entStatus ?? 1 })]));
    await setRaw(recK, LP, recBytes({ cfg: cfgK, verified: 0, adapter: adpK, market: mktK, marketId: MID }));
    const m = Buffer.alloc(MARKET_SIZE_CORE); m.writeUInt32LE(0x50544b4d, MK.magic); m[MK.status] = 0; u64(m, MK.marketId, MID); DEX.toBuffer().copy(m, MK.dex); oauth.toBuffer().copy(m, MK.oracleAuth);
    u64(m, MK.markPrice, o.mark ?? 100_000_000n); u64(m, MK.lastOracleSlot, o.lastSlot ?? (1n << 40n)); u64(m, MK.maxStaleness, o.ms ?? 1000n); u64(m, MK.maxMoveBps, o.mv ?? 50n);
    u64(m, MK.fundingCfg, o.fund ?? 0n); poolK.toBuffer().copy(m, MK.bufferAuth);
    await setRaw(mktK, P, m);
    const a = Buffer.alloc(ADP_SIZE); a.writeUInt32LE(0x5044414f, 0); a[4] = obump; a[5] = o.adpFeedType ?? 1; a[7] = o.flags ?? 2;
    P.toBuffer().copy(a, 8); mktK.toBuffer().copy(a, 40); feedK.toBuffer().copy(a, 72); u64(a, 104, o.maxAge ?? 60n); u64(a, 112, o.maxConf ?? 50n);
    (o.adpFeedOwner ?? PYR).toBuffer().copy(a, 128); if (o.adpFeedId !== null) (o.adpFeedId ?? fid).copy(a, 160);
    u64(a, 288, o.alpha ?? 0n); u64(a, 296, o.ewma ?? 0n); u64(a, 304, o.maxDev ?? 0n);
    await setRaw(adpK, OA, a);
    const pool = Buffer.alloc(POOL_SIZE); pool.writeUInt32LE(0x50534e49, 0); pool[5] = 1; mktK.toBuffer().copy(pool, 88); u64(pool, 160, MID);
    await setRaw(poolK, IM, pool);
    const px = o.feedPx ?? 100_000_000n;
    await setRaw(feedK, PYR, mockPythBytes({ authority: feedK, feedId: fid.toString("hex"), priceE6: px, confE6: o.feedConf ?? (px * 4n) / 10_000n, publishTime: curTs, postedSlot: 1n }));
    const ix = activate(LP, { cfg: cfgK, record: recK, market: mktK, adapterCfg: adpK, bufPool: poolK, registry: regK, legs: [{ feed: feedK, idx: 0 }] });
    await simRow(id, ix, [], want, why);
  };
  await actRow("GD1.act.control", "valid planted Activate (mark 100e6 == feed 100e6, canonical terms) simulates OK (kills 2194 IT, 2218 IF)", null);
  // --- checkOracleLeg (Launcher.lean:2176-2184)
  await actRow("GD1.leg.type-unknown", "adapter feed type 9", LERR.feedNotAllowed, { adpFeedType: 9 });
  await actRow("GD1.leg.type-chainlink", "adapter feed type Chainlink (2): not pinnable", LERR.notPinnable, { adpFeedType: 2 });
  await actRow("GD1.leg.owner-not-allowlisted", "adapter's pinned feed owner is not on the cfg allowlist", LERR.feedNotAllowed, { adpFeedOwner: fresh() });
  await actRow("GD1.leg.pyth-unpinned-flag", "Pyth leg without the PIN_FID flag", LERR.feedNotPinned, { flags: 0 });
  await actRow("GD1.leg.pyth-pinned-zero-id", "Pyth leg with PIN_FID but a zero feed id", LERR.feedNotPinned, { adpFeedId: null });
  await actRow("GD1.leg.registry-entry-retired", "registry entry of the leg is retired (legState returns 1)", LERR.feedNotRegistered, { entStatus: 2 });
  // --- checkMarkSynced (Launcher.lean:2186-2195)
  await actRow("GD1.sync.mark-above-max-price", "mark 1e12+1e9 above MAX_PRICE, feed at MAX_PRICE (inside the step)", LERR.markOffFeed, { mark: 1_001_000_000_000n, feedPx: 1_000_000_000_000n });
  await actRow("GD1.sync.mark-off-step", "mark 100e6, feed 102e6: beyond one clamp step (50 bps)", LERR.markOffFeed, { feedPx: 102_000_000n });
  await actRow("GD1.sync.resolution", "mark 700 == feed 700: halved step < 2 (no headroom)", LERR.markResolution, { mark: 700n, feedPx: 700n });
  await actRow("GD1.sync.headroom-max-mark", "mark == feed == 6e11 above CANON_MAX_MARK (5e11)", LERR.markHeadroom, { mark: 600_000_000_000n, feedPx: 600_000_000_000n });
  await actRow("GD1.sync.stale-mark", "market.lastOracleSlot 0 (mark age = the slot, > 150)", LERR.markStale, { lastSlot: 0n });
  await actRow("GD1.sync.ewma-seeded-off-feed", "EWMA alpha 5000 / maxDev 100 seeded at 1000 while the feed is 100e6", LERR.markOffFeed, { alpha: 5000n, maxDev: 100n, ewma: 1000n });
  // --- legSpot confidence (Launcher.lean:2207)
  await actRow("GD1.spot.conf-wide", "feed confidence 1% > adapter maxConfBps 50", LERR.markOffFeed, { feedConf: 1_000_000n });
  // --- checkMarkTerms (Launcher.lean:2209-2216)
  await actRow("GD1.terms.staleness-high", "market maxStaleness 1501 > 1500", LERR.markTerms, { ms: 1501n });
  await actRow("GD1.terms.move-high", "market maxMoveBps 101 > 100", LERR.markTerms, { mv: 101n });
  await actRow("GD1.terms.move-low", "market maxMoveBps 1 < 2", LERR.markTerms, { mv: 1n });
  await actRow("GD1.terms.funding-high", "market maxFund8hBps 101 > 100", LERR.markTerms, { fund: 101n << 32n });
  // --- requireEwmaTerms (Launcher.lean:2220)
  await actRow("GD1.ewma.alpha-1bps", "adapter EWMA alpha 1 bps < 5000", LERR.oracleTerms, { alpha: 1n });

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(rows, null, 1));
  console.log(`\nLAUNCHER GD1 E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e); console.log(`\nLAUNCHER GD1 E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
