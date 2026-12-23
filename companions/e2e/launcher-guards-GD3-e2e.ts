/**
 * launcher guard rows GD3 (lane checklist-launcher, PROD-052 item 4): the guards and branches of checkAdapterOracle and checkRelayOracle
 * (Companions/Launcher.lean:2357-2423), reached through Activate (Op 3). Every row is SIMULATE-ONLY (nothing lands; rows do not depend on each other).
 *
 * Every account is planted raw with the surfnet cheatcode (surfnet_setAccount, fresh keys per scenario): a launcher cfg, a market record, a Core
 * market (464 B), the oracle account (a Toly OracleAdapter cfg, or a FeedRelay mode-1 cfg), the FeedRegistry with the registered Pyth push entry,
 * a mock PriceUpdateV2 feed and an IM buffer pool. The control scenarios simulate OK (record.verified 1 / 2); each guard row then changes exactly ONE
 * field so that exactly that guard fails (every earlier guard passes) and asserts the guard's own custom code. Branch rows (hasQuote, the
 * alpha > 0 EWMA selection) assert an outcome that only the exact branch gives. Env as launcher-e2e.ts.
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { Connection, Keypair, PublicKey, SYSVAR_CLOCK_PUBKEY, Transaction } from "@solana/web3.js";
import { MARKET_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { mockPythBytes } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import { LERR, MARKET_RECORD_SIZE, LAUNCHER_CFG_SIZE_V7, FEED_REGISTRY_SIZE, activate } from "../client/launcher.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex);
const IM = new PublicKey(mani.insuranceModule), OA = new PublicKey(mani.oracleAdapter);
const LP = new PublicKey(process.env.LAUNCHER_ID!);
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const rk = () => Keypair.generate().publicKey;
async function setRaw(key: PublicKey, owner: PublicKey, data: Buffer) {
  const lamports = await conn.getMinimumBalanceForRentExemption(data.length);
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
    params: [key.toBase58(), { lamports, data: data.toString("hex"), owner: owner.toBase58(), executable: false }] }) });
  const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`);
}
const ekind = (err: any): string => err === null || err === undefined ? "ok" : typeof err === "string" ? err
  : err.InstructionError ? (typeof err.InstructionError[1] === "string" ? err.InstructionError[1] : typeof err.InstructionError[1]?.Custom === "number" ? `custom ${err.InstructionError[1].Custom}` : JSON.stringify(err.InstructionError[1])) : JSON.stringify(err);
const pda3 = (tag: string, key: PublicKey, bump: number, prog: PublicKey) =>
  new PublicKey(crypto.createHash("sha256").update(Buffer.concat([Buffer.from(tag), key.toBuffer(), Buffer.from([bump]), prog.toBuffer(), Buffer.from("ProgramDerivedAddress")])).digest());

// ---- offsets (Companions/Launcher.lean CfgOff / RegOff / EntOff / RecOff; Percolator Layout Market; OracleAdapter AdpOff; FeedRelay CfgOff; InsuranceModule InsPoolOff)
const CF = { magic: 0, version: 4, percProg: 8, dex: 40, protocolOwner: 104, insModuleProg: 136, oracleAdapterProg: 168, feedOwner0: 248, feedRelayProg: 376, feedRegistry: 472 };
const RG = { magic: 0, count: 8, cfg: 16, entries: 64, entSize: 176 };
const EN = { feedAccount: 0, feedOwner: 32, feedId: 64, feedType: 160, status: 161 };
const RC = { magic: 0, verified: 5, oracleClass: 6, oracleBump: 7, cfg: 8, market: 40, marketId: 104, adapterCfg: 176 };
const MK = { magic: 0, status: 4, marketId: 8, dex: 16, oracleAuth: 48, markPrice: 80, lastOracleSlot: 88, maxStaleness: 112, maxMoveBps: 160, fundingCfg: 344, bufferAuth: 408 };
const AD = { size: 312, magic: 0, pdaBump: 4, feedType: 5, quoteFeedType: 6, flags: 7, percProg: 8, market: 40, feedAccount: 72, maxFeedAge: 104, maxConfBps: 112, fundingBpsPerStep: 120,
  feedOwner: 128, feedId: 160, quoteFeed: 192, quoteFeedOwner: 224, quoteFeedId: 256, ewmaAlphaBps: 288, ewmaPrice: 296, ewmaMaxDevBps: 304 };
const RL = { size: 352, magic: 0, version: 4, sourceType: 5, mode: 6, halt: 7, percProg: 8, sourceAccount: 72, sourceOwner: 104, sourceFeedId: 136, guardian: 168, maxSourceAge: 200, maxConfBps: 208,
  market: 232, marketId: 264, pdaBump: 272, ewmaAlphaBps: 280, ewmaMaxDevBps: 288, multBps: 304, minFundDt: 312 };
const IP = { size: 168, magic: 0, poolKind: 5, market: 88, marketId: 160 };
const FLAG_QUOTE = 1, FLAG_PIN_FID = 2, FLAG_PIN_QFID = 4, FLAG_HYBRID = 8;
const putU64 = (b: Buffer, o: number, v: bigint) => b.writeBigUInt64LE(v, o);
const putK = (b: Buffer, o: number, k: PublicKey) => k.toBuffer().copy(b, o);

type Mod = Partial<Record<"cfg" | "rec" | "mkt" | "adp" | "reg" | "feed" | "qfeed" | "pool", (b: Buffer) => void>>;
type SO = { kind: "adp" | "relay"; mod?: Mod; oracleOwner?: PublicKey; oracleLen?: number; quote?: boolean; bIdx?: number; mktStale?: bigint; feedOwnerAllowed?: boolean };

async function main() {
  console.log(`launcher guards GD3: RPC ${RPC} core ${P.toBase58()} launcher ${LP.toBase58()}`);
  const FOWN = rk(), RELAY_PROG = rk(), PO = rk();
  const FID = Buffer.alloc(32, 0x11), QFID = Buffer.alloc(32, 0x22), ZERO = Buffer.alloc(32);
  const MARKET_ID = 77n, BUMP = 254;
  const clk = async () => { const c = (await conn.getAccountInfo(SYSVAR_CLOCK_PUBKEY, "confirmed"))!.data; return { slot: c.readBigUInt64LE(0), ts: c.readBigInt64LE(32) }; };

  const scn = async (o: SO) => {
    const isRelay = o.kind === "relay";
    const cfgK = rk(), regK = rk(), recK = rk(), mktK = rk(), orK = rk(), feedK = rk(), qfeedK = rk(), poolK = rk();
    const feedOwner = o.feedOwnerAllowed === false ? rk() : FOWN;
    const { slot, ts } = await clk();
    // cfg
    const cfg = Buffer.alloc(LAUNCHER_CFG_SIZE_V7); cfg.writeUInt32LE(0x46434C50, CF.magic); cfg[CF.version] = 10;
    putK(cfg, CF.percProg, P); putK(cfg, CF.dex, DEX); putK(cfg, CF.protocolOwner, PO); putK(cfg, CF.insModuleProg, IM); putK(cfg, CF.oracleAdapterProg, OA);
    putK(cfg, CF.feedOwner0, FOWN); putK(cfg, CF.feedRelayProg, RELAY_PROG); putK(cfg, CF.feedRegistry, regK);
    // oracle account
    const orPda = pda3(isRelay ? "frly" : "orac", orK, BUMP, isRelay ? RELAY_PROG : OA);
    let ora: Buffer;
    if (isRelay) {
      ora = Buffer.alloc(o.oracleLen ?? RL.size); ora.writeUInt32LE(0x594C5246, RL.magic); ora[RL.version] = 3; ora[RL.sourceType] = 1; ora[RL.mode] = 1;
      putK(ora, RL.percProg, P); putK(ora, RL.sourceAccount, feedK); putK(ora, RL.sourceOwner, feedOwner); FID.copy(ora, RL.sourceFeedId); putK(ora, RL.guardian, PO);
      putU64(ora, RL.maxSourceAge, 60n); putU64(ora, RL.maxConfBps, 100n); putK(ora, RL.market, mktK); putU64(ora, RL.marketId, MARKET_ID); ora[RL.pdaBump] = BUMP;
      putU64(ora, RL.ewmaAlphaBps, 0n); putU64(ora, RL.ewmaMaxDevBps, 0n); putU64(ora, RL.multBps, 10_000n); putU64(ora, RL.minFundDt, 100n);
    } else {
      ora = Buffer.alloc(o.oracleLen ?? AD.size); ora.writeUInt32LE(0x5044414F, AD.magic); ora[AD.pdaBump] = BUMP; ora[AD.feedType] = 1; ora[AD.quoteFeedType] = o.quote ? 1 : 0;
      ora[AD.flags] = FLAG_PIN_FID | (o.quote ? FLAG_QUOTE | FLAG_PIN_QFID : 0);
      putK(ora, AD.percProg, P); putK(ora, AD.market, mktK); putK(ora, AD.feedAccount, feedK); putU64(ora, AD.maxFeedAge, 60n); putU64(ora, AD.maxConfBps, 100n);
      putU64(ora, AD.fundingBpsPerStep, 5n); putK(ora, AD.feedOwner, feedOwner); FID.copy(ora, AD.feedId);
      if (o.quote) { putK(ora, AD.quoteFeed, qfeedK); putK(ora, AD.quoteFeedOwner, feedOwner); QFID.copy(ora, AD.quoteFeedId); }
    }
    // Core market
    const mkt = Buffer.alloc(MARKET_SIZE); mkt.writeUInt32LE(0x50544B4D, MK.magic); mkt[MK.status] = 0; putU64(mkt, MK.marketId, MARKET_ID); putK(mkt, MK.dex, DEX); putK(mkt, MK.oracleAuth, orPda);
    putU64(mkt, MK.markPrice, 100_000_000n); putU64(mkt, MK.lastOracleSlot, slot); putU64(mkt, MK.maxStaleness, o.mktStale ?? 1000n); putU64(mkt, MK.maxMoveBps, 50n); putK(mkt, MK.bufferAuth, poolK);
    // record
    const rec = Buffer.alloc(MARKET_RECORD_SIZE); rec.writeUInt32LE(0x524D4C50, RC.magic); rec[RC.oracleClass] = isRelay ? 1 : 0; putK(rec, RC.cfg, cfgK); putK(rec, RC.market, mktK);
    putU64(rec, RC.marketId, MARKET_ID); putK(rec, RC.adapterCfg, orK);
    // registry (entry 0 = the base / source feed, entry 1 = the quote feed)
    const reg = Buffer.alloc(FEED_REGISTRY_SIZE); reg.writeUInt32LE(0x52464C50, RG.magic); putK(reg, RG.cfg, cfgK); putU64(reg, RG.count, o.quote ? 2n : 1n);
    const ent = (i: number, k: PublicKey, id: Buffer) => { const e = RG.entries + i * RG.entSize; putK(reg, e + EN.feedAccount, k); putK(reg, e + EN.feedOwner, feedOwner); id.copy(reg, e + EN.feedId); reg[e + EN.feedType] = 1; reg[e + EN.status] = 1; };
    ent(0, feedK, FID); if (o.quote) ent(1, qfeedK, QFID);
    // feeds: base at $100, quote at $1 (so base/quote = $100 = the mark)
    const feed = mockPythBytes({ authority: feedK, feedId: FID.toString("hex"), priceE6: 100_000_000n, confE6: 40_000n, publishTime: ts, postedSlot: slot - 1n });
    const qfeed = mockPythBytes({ authority: qfeedK, feedId: QFID.toString("hex"), priceE6: 1_000_000n, confE6: 400n, publishTime: ts, postedSlot: slot - 1n });
    // buffer pool
    const pool = Buffer.alloc(IP.size); pool.writeUInt32LE(0x50534E49, IP.magic); pool[IP.poolKind] = 1; putK(pool, IP.market, mktK); putU64(pool, IP.marketId, MARKET_ID);
    const m = o.mod ?? {};
    m.cfg?.(cfg); m.rec?.(rec); m.mkt?.(mkt); m.reg?.(reg); m.feed?.(feed); m.qfeed?.(qfeed); m.pool?.(pool); (m.adp)?.(ora);
    await setRaw(cfgK, LP, cfg); await setRaw(regK, LP, reg); await setRaw(recK, LP, rec); await setRaw(mktK, P, mkt);
    await setRaw(orK, o.oracleOwner ?? (isRelay ? RELAY_PROG : OA), ora); await setRaw(feedK, feedOwner, feed); if (o.quote) await setRaw(qfeedK, feedOwner, qfeed);
    await setRaw(poolK, IM, pool);
    const legs = [{ feed: feedK, idx: o.bIdx ?? 0 }, ...(o.quote ? [{ feed: qfeedK, idx: 1 }] : [])];
    const ix = activate(LP, { cfg: cfgK, record: recK, market: mktK, adapterCfg: orK, bufPool: poolK, registry: regK, legs });
    const sim = await conn.simulateTransaction(new Transaction().add(ix), [funder], [recK]);
    const rd = sim.value.accounts?.[0]?.data ? Buffer.from(sim.value.accounts[0]!.data[0], "base64") : undefined;
    return { kind: ekind(sim.value.err), verified: rd ? rd[RC.verified] : -1, logs: (sim.value.logs ?? []).slice(-3).join(" | ").slice(0, 240) };
  };
  const want = (id: string, r: { kind: string; logs: string }, w: number, why: string) => check(id, r.kind === `custom ${w}`, `${why}: ${r.kind === "ok" ? "WOULD LAND (simulated)" : "refused " + r.kind} (want custom ${w}; ${r.logs})`);
  const ok = (id: string, r: { kind: string; verified: number; logs: string }, ver: number, why: string) => check(id, r.kind === "ok" && r.verified === ver, `${why}: ${r.kind === "ok" ? "simulated OK" : "refused " + r.kind} verified ${r.verified} (want ${ver}; ${r.logs})`);
  const A = (f: Mod["adp"], extra: Partial<SO> = {}): SO => ({ kind: "adp", mod: { adp: f }, ...extra });
  const R = (f: Mod["adp"], extra: Partial<SO> = {}): SO => ({ kind: "relay", mod: { adp: f }, ...extra });

  // ================= controls
  ok("GD3.ctl.adapter", await scn({ kind: "adp" }), 1, "adapter class, one Pyth leg, every term canonical");
  ok("GD3.ctl.adapter-quote", await scn({ kind: "adp", quote: true }), 1, "adapter class with a registered pinned Pyth quote leg (base 100 / quote 1)");
  ok("GD3.ctl.relay", await scn({ kind: "relay" }), 2, "FeedRelay class, canonical terms");

  // ================= checkAdapterOracle (2357-2390)
  want("GD3.adp.owner", await scn({ kind: "adp", oracleOwner: rk() }), LERR.badAdapter, "adapter cfg not owned by cfg.oracleAdapterProg");
  want("GD3.adp.size", await scn({ kind: "adp", oracleLen: AD.size - 1 }), LERR.badAdapter, "adapter cfg data 311 B < 312");
  want("GD3.adp.magic", await scn(A((b) => b.writeUInt32LE(0xdeadbeef, AD.magic))), LERR.badAdapter, "adapter magic wrong");
  want("GD3.adp.market", await scn(A((b) => putK(b, AD.market, rk()))), LERR.badAdapter, "adapter bound to another market");
  want("GD3.adp.percprog", await scn(A((b) => putK(b, AD.percProg, rk()))), LERR.badAdapter, "adapter percProg is not the cfg's Core");
  want("GD3.adp.pda", await scn(A((b) => { b[AD.pdaBump] = BUMP - 1; })), LERR.badAdapter, "adapter pdaBump does not derive market.oracleAuth");
  // branch hasQuote (2374): IT = a leg is checked that is not there; IF = the quote leg is skipped
  ok("GD3.adp.noquote-skips-leg", await scn({ kind: "adp", mod: { adp: (b) => { b[AD.quoteFeedType] = 0; } } }), 1, "no quote flag, quoteFeedType 0: no quote leg is checked");
  want("GD3.adp.quote-leg-checked", await scn({ kind: "adp", quote: true, mod: { adp: (b) => { b[AD.quoteFeedType] = 0; } } }), LERR.feedNotAllowed, "quote flag set with a Custom quote leg: the quote leg is checked");
  want("GD3.adp.quote-leg-unregistered", await scn({ kind: "adp", quote: true, mod: { adp: (b) => putK(b, AD.quoteFeed, rk()) } }), LERR.feedNotRegistered, "quote leg account not in the registry");
  want("GD3.adp.maxage", await scn(A((b) => putU64(b, AD.maxFeedAge, 61n))), LERR.oracleTerms, "maxFeedAge 61 != canonical 60 s");
  want("GD3.adp.conf-low", await scn(A((b) => putU64(b, AD.maxConfBps, 49n))), LERR.oracleTerms, "maxConfBps 49 < 50");
  want("GD3.adp.conf-high", await scn(A((b) => putU64(b, AD.maxConfBps, 201n))), LERR.oracleTerms, "maxConfBps 201 > 200");
  want("GD3.adp.hybrid", await scn(A((b) => { b[AD.flags] |= FLAG_HYBRID; })), LERR.oracleTerms, "hybrid after-hours flag set");
  want("GD3.adp.ewma-alpha", await scn(A((b) => putU64(b, AD.ewmaAlphaBps, 1n))), LERR.oracleTerms, "EWMA alpha 1 bps < 5000");
  want("GD3.adp.funding-step", await scn(A((b) => putU64(b, AD.fundingBpsPerStep, 6n))), LERR.markTerms, "fundingBpsPerStep 6 > 5");
  // 2390 alpha > 0 selects the stored EWMA as the target
  ok("GD3.adp.alpha0-ignores-ewma", await scn(A((b) => putU64(b, AD.ewmaPrice, 12_345n))), 1, "alpha 0: the stored ewmaPrice 12345 is not compared with the feed");
  want("GD3.adp.alpha-checks-ewma", await scn(A((b) => { putU64(b, AD.ewmaAlphaBps, 5_000n); putU64(b, AD.ewmaPrice, 1_000n); })), LERR.markOffFeed, "alpha 5000 with stored ewmaPrice 1000 != the feed price");
  ok("GD3.adp.alpha-ewma-equal-ok", await scn(A((b) => { putU64(b, AD.ewmaAlphaBps, 5_000n); putU64(b, AD.ewmaPrice, 100_000_000n); })), 1, "alpha 5000 with stored ewmaPrice == the feed price");

  // ================= checkRelayOracle (2392-2423)
  want("GD3.rly.owner", await scn({ kind: "relay", oracleOwner: rk() }), LERR.badRelay, "relay cfg not owned by cfg.feedRelayProg");
  want("GD3.rly.size", await scn({ kind: "relay", oracleLen: RL.size + 1 }), LERR.badRelay, "relay cfg data 353 B != 352");
  want("GD3.rly.magic", await scn(R((b) => b.writeUInt32LE(0xdeadbeef, RL.magic))), LERR.badRelay, "relay magic wrong");
  want("GD3.rly.version", await scn(R((b) => { b[RL.version] = 2; })), LERR.badRelay, "relay version 2 != 3");
  want("GD3.rly.mode", await scn(R((b) => { b[RL.mode] = 0; })), LERR.badRelay, "relay mode 0 (FEED publisher) != 1");
  want("GD3.rly.market", await scn(R((b) => putK(b, RL.market, rk()))), LERR.badRelay, "relay bound to another market");
  want("GD3.rly.marketid", await scn(R((b) => putU64(b, RL.marketId, MARKET_ID + 1n))), LERR.badRelay, "relay bound to another market id");
  want("GD3.rly.percprog", await scn(R((b) => putK(b, RL.percProg, rk()))), LERR.badRelay, "relay percProg is not the cfg's Core");
  want("GD3.rly.guardian", await scn(R((b) => putK(b, RL.guardian, rk()))), LERR.badRelay, "relay guardian is not cfg.protocolOwner");
  want("GD3.rly.pda", await scn(R((b) => { b[RL.pdaBump] = BUMP - 1; })), LERR.badRelay, "relay pdaBump does not derive market.oracleAuth");
  want("GD3.rly.source-owner", await scn(R((b) => putK(b, RL.sourceOwner, rk()), { feedOwnerAllowed: false })), LERR.feedNotAllowed, "source owner (and registry/feed owner) not on the cfg allowlist");
  // sourceOwner in the relay differs from the allowlisted owner: build a fully consistent non-allowed owner scenario
  want("GD3.rly.type-chainlink", await scn(R((b) => { b[RL.sourceType] = 2; })), LERR.feedNotAllowed, "source type Chainlink (2) not a Pyth/Switchboard source");
  want("GD3.rly.type-custom", await scn(R((b) => { b[RL.sourceType] = 0; })), LERR.feedNotAllowed, "source type Custom (0)");
  want("GD3.rly.type-switchboard", await scn(R((b) => { b[RL.sourceType] = 3; })), LERR.notPinnable, "source type Switchboard (3): allowed type but not pinnable");
  want("GD3.rly.feedid-zero", await scn(R((b) => ZERO.copy(b, RL.sourceFeedId))), LERR.feedNotPinned, "source feed id all zero (not pinned)");
  want("GD3.rly.not-registered", await scn({ kind: "relay", mod: { reg: (b) => { b[RG.entries + EN.status] = 2; } } }), LERR.feedNotRegistered, "the registry entry of the source is retired");
  want("GD3.rly.maxage", await scn(R((b) => putU64(b, RL.maxSourceAge, 61n))), LERR.oracleTerms, "maxSourceAge 61 != canonical 60 s");
  want("GD3.rly.conf-low", await scn(R((b) => putU64(b, RL.maxConfBps, 49n))), LERR.oracleTerms, "maxConfBps 49 < 50");
  want("GD3.rly.conf-high", await scn(R((b) => putU64(b, RL.maxConfBps, 201n))), LERR.oracleTerms, "maxConfBps 201 > 200");
  want("GD3.rly.ewma-alpha", await scn(R((b) => putU64(b, RL.ewmaAlphaBps, 1n))), LERR.oracleTerms, "EWMA alpha 1 bps < 5000");
  want("GD3.rly.mult-low", await scn(R((b) => putU64(b, RL.multBps, 4_999n))), LERR.oracleTerms, "multBps 4999 < 5000");
  want("GD3.rly.mult-high", await scn(R((b) => putU64(b, RL.multBps, 20_001n))), LERR.oracleTerms, "multBps 20001 > 20000");
  want("GD3.rly.fdt-zero", await scn(R((b) => putU64(b, RL.minFundDt, 0n))), LERR.oracleTerms, "minFundDt 0 < 1");
  want("GD3.rly.fdt-high", await scn(R((b) => putU64(b, RL.minFundDt, 601n))), LERR.oracleTerms, "minFundDt 601 > 600");
  want("GD3.rly.fdt-vs-staleness", await scn(R((b) => putU64(b, RL.minFundDt, 201n), { mktStale: 400n })), LERR.oracleTerms, "minFundDt 201 * 2 > market maxStaleness 400");

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nLAUNCHER GD3 E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, e?.stack ?? "", (e?.logs ?? []).join("\n")); console.log(`\nLAUNCHER GD3 E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
