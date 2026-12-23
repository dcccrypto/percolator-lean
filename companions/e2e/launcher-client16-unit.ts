/**
 * Client unit rows (lane lean-launcher-fix16, council lean-launcher-r16 notes 2, 3, 6): the reason string of the paths of rows S0-S3,
 * L0-L4 and R0-R4 is pinned to the clause that returned it; other client strings have no row here. Synthetic accounts, no chain, no ELF. Usage: tsx e2e/launcher-client16-unit.ts (exit 0 = all rows ok)
 * This file asserts what the strings say; the rules they refer to are stated once, in Launcher.lean.
 */
import { Keypair, PublicKey } from "@solana/web3.js";
import { marketIdentity, parseMarketRecord, oracleSpotChecked, pythLegE6, LAUNCHER_CFG_SIZE_V7, MARKET_RECORD_SIZE } from "../client/launcher.js";

const rows: { id: string; ok: boolean }[] = [];
const check = (id: string, ok: boolean, d: string) => { rows.push({ id, ok }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${d}`); };
const has = (v: unknown, re: RegExp) => typeof v === "string" && re.test(v);

// ---- identity: a record whose oracleBump byte is 0 (row f12:X1) returns the oracleAuth message that names the byte
const CORE = Keypair.generate().publicKey, DEX = Keypair.generate().publicKey, OA = Keypair.generate().publicKey, FR = Keypair.generate().publicKey;
const lcfg = Buffer.alloc(LAUNCHER_CFG_SIZE_V7); lcfg.writeUInt32LE(0x46434c50, 0); CORE.toBuffer().copy(lcfg, 8); DEX.toBuffer().copy(lcfg, 40); OA.toBuffer().copy(lcfg, 168); FR.toBuffer().copy(lcfg, 376);
const adapterCfg = Keypair.generate().publicKey; const [auth, bump] = PublicKey.findProgramAddressSync([Buffer.from("orac"), adapterCfg.toBuffer()], OA);
const recBuf = (b: number) => { const r = Buffer.alloc(MARKET_RECORD_SIZE); r.writeUInt32LE(0x524d4c50, 0); r[5] = 1; r[6] = 0; r[7] = b; r.writeBigUInt64LE(7n, 104); adapterCfg.toBuffer().copy(r, 176); return r; };
const mkt = Buffer.alloc(464); mkt.writeUInt32LE(0x50544b4d, 0); mkt.writeBigUInt64LE(7n, 8); DEX.toBuffer().copy(mkt, 16); auth.toBuffer().copy(mkt, 48);
check("S0.recorded-bump-intact", marketIdentity(parseMarketRecord(recBuf(bump)), mkt, CORE, lcfg) === null, `record byte 7 = ${bump} (the PDA bump): ${marketIdentity(parseMarketRecord(recBuf(bump)), mkt, CORE, lcfg) ?? "null"} (want null)`);
const legacy = marketIdentity(parseMarketRecord(recBuf(0)), mkt, CORE, lcfg);
check("S1.legacy-bump0-oracleauth-message", bump !== 0 && has(legacy, /^identity mismatch: the market oracleAuth is not PDA\[tag, record\.adapterCfg, oracleBump 0\]/), `record byte 7 = 0 on the market the record was written for: "${legacy}" (want the oracleAuth mismatch naming oracleBump 0)`);
check("S2.missing-inputs-say-not-checked", has(marketIdentity(parseMarketRecord(recBuf(bump)), mkt, undefined, lcfg), /^identity not checked: /) && has(marketIdentity(parseMarketRecord(recBuf(bump)), mkt, CORE, undefined), /^identity not checked: /), "owner or cfg not supplied: 'identity not checked', not 'identity mismatch'");
check("S3.dex-message-keeps-another-dex", has((() => { const b = Buffer.from(mkt); Keypair.generate().publicKey.toBuffer().copy(b, 16); return marketIdentity(parseMarketRecord(recBuf(bump)), b, CORE, lcfg); })(), /another dex/), "BufferTranche e2e row ATK8 matches /another dex/ on this message");

// ---- price legs: the string names the clause that failed
const key = Keypair.generate().publicKey, owner = Keypair.generate().publicKey, fid = Buffer.alloc(32, 7);
const curTs = 1_800_000_000n, curSlot = 1000n;
const px = (pub: bigint, posted: bigint) => { const p = Buffer.alloc(134); p.writeBigUInt64LE(0xcdf47e9d6323f122n, 0); p[40] = 1; fid.copy(p, 41);
  p.writeBigInt64LE(10_000_000_000n, 73); p.writeBigUInt64LE(4_000_000n, 81); p.writeInt32LE(-8, 89); p.writeBigInt64LE(pub, 93); p.writeBigUInt64LE(posted, 125); return p; };
const leg = (data: Buffer) => pythLegE6({ key, owner, data }, { key, owner, feedId: fid }, 60n, 50n, curTs, curSlot);
check("L0.fresh-readable", leg(px(curTs, curSlot - 1n)) === 100_000_000n, `fresh print: ${leg(px(curTs, curSlot - 1n))} (want 100000000)`);
const fut = leg(px(curTs + 100n, curSlot - 1n)), old = leg(px(curTs - 1000n, curSlot - 1n)), ahead = leg(px(curTs, curSlot + 5n));
check("L1.future-print-names-freshness-clause", has(fut, /fails the freshness clause \(publishTime \d+, now \d+, max age 60 s, postedSlot \d+, slot \d+\)/) && !/stale/.test(String(fut)), `print 100 s ahead of the clock: "${fut}"`);
check("L2.old-print-names-freshness-clause", has(old, /fails the freshness clause/), `print 1000 s old: "${old}"`);
check("L3.posted-slot-ahead-names-freshness-clause", has(ahead, /fails the freshness clause/), `postedSlot ahead of the slot: "${ahead}"`);
check("L4.short-data-names-the-read", has(leg(Buffer.alloc(100)), /fails the Full PriceUpdateV2 read \(data under 133 bytes, discriminator, or verification level not Full\)/), `100-byte account: "${leg(Buffer.alloc(100))}"`);

// ---- relay / adapter cfg: short-or-not-Pyth cfg (one message) and halt are two different messages; missing input is not "unreadable"
const rcfg = Buffer.alloc(352); rcfg[5] = 1; key.toBuffer().copy(rcfg, 72); owner.toBuffer().copy(rcfg, 104); fid.copy(rcfg, 136); rcfg.writeBigUInt64LE(60n, 200); rcfg.writeBigUInt64LE(50n, 208);
const feeds = [{ key, owner, data: px(curTs, curSlot - 1n) }];
check("R0.relay-readable", oracleSpotChecked(1, rcfg, feeds, curTs, curSlot) === 100_000_000n, `relay cfg, fresh source: ${oracleSpotChecked(1, rcfg, feeds, curTs, curSlot)} (want 100000000)`);
const short = oracleSpotChecked(1, rcfg.subarray(0, 200), feeds, curTs, curSlot);
check("R1.relay-short-cfg-says-under-216", has(short, /^relay cfg is under 216 bytes or its source type is not Pyth$/), `200-byte relay cfg: "${short}"`);
const halted = Buffer.from(rcfg); halted[7] = 1;
check("R2.relay-halt-names-the-byte", has(oracleSpotChecked(1, halted, feeds, curTs, curSlot), /^relay halt byte is nonzero \(FeedRelay CfgOff\.halt @7\)$/), `halt byte 1: "${oracleSpotChecked(1, halted, feeds, curTs, curSlot)}"`);
check("R3.relay-missing-source-says-not-supplied", has(oracleSpotChecked(1, rcfg, [], curTs, curSlot), /^relay source account not supplied$/), `no feed accounts: "${oracleSpotChecked(1, rcfg, [], curTs, curSlot)}"`);
check("R4.adapter-short-cfg-says-under-312", has(oracleSpotChecked(0, Buffer.alloc(300), feeds, curTs, curSlot), /^adapter cfg is under 312 bytes$/), `300-byte adapter cfg: "${oracleSpotChecked(0, Buffer.alloc(300), feeds, curTs, curSlot)}"`);

const f = rows.filter((r) => !r.ok).length; console.log(`\nLAUNCHER CLIENT16 UNIT: ${rows.length - f} ok / ${f} failed`); process.exit(f ? 1 : 0);
