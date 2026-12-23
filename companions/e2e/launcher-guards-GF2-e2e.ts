/**
 * launcher guard rows GF2 (lane checklist-launcher, PROD-052 item 4): handleUnverify (Op 7), handleUnverifyMark (Op 9) and the dispatch region
 * of Companions/Launcher.lean (:2630-2760). Every row is SIMULATE-ONLY (nothing lands; rows do not depend on each other). All accounts are planted with
 * the surfnet cheatcode: cfg, registry (two Pyth entries), record, oracle cfg (OracleAdapter or FeedRelay shape), Pyth feed accounts and a Core
 * market copy whose oracleAuth is the real sha256 PDA of the record's oracle cfg. A row violates exactly one guard / flips one branch and asserts the
 * guard's own error (custom code, or the built-in InstructionError name), or success, or (for the Op 9 decision rows) the EVT_UNVERIFY code logged.
 * Env as launcher-e2e.ts (SOLANA_RPC_URL, V2_MANIFEST, LAUNCHER_ID, HOME, OUT_JSON).
 * Mutant ids in the comments below are those of the first table (council r1 head 295e5bb0); the current ids are in ci/launcher-mutants.tsv.
 */
import fs from "node:fs";
import { createHash } from "node:crypto";
import { Connection, Keypair, PublicKey, SystemProgram, SYSVAR_CLOCK_PUBKEY, Transaction, TransactionInstruction } from "@solana/web3.js";
import { MARKET_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { LERR, LAUNCHER_CFG_SIZE_V7, MARKET_RECORD_SIZE, FEED_REGISTRY_SIZE } from "../client/launcher.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), OA = new PublicKey(mani.oracleAdapter);
const LP = new PublicKey(process.env.LAUNCHER_ID!);
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const PERR_INVALID_INSTRUCTION = 123; // Percolator/Layout.lean PErr.invalidInstruction
const EVT_UNVERIFY = 98;
const CFG_SIZE = LAUNCHER_CFG_SIZE_V7, REG_SIZE = FEED_REGISTRY_SIZE, REC_SIZE = MARKET_RECORD_SIZE;
const ADP_SIZE = 312, RELAY_SIZE = 352, MKT_SIZE = MARKET_SIZE, PYTH_SIZE = 134, ENT = 176;
const DISC_PYTH_V2 = 0xCDF47E9D6323F122n;

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };

async function setRaw(key: PublicKey, owner: PublicKey, data: Buffer, lamports?: number) {
  const lam = lamports ?? await conn.getMinimumBalanceForRentExemption(data.length);
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
    params: [key.toBase58(), { lamports: lam, data: data.toString("hex"), owner: owner.toBase58(), executable: false }] }) });
  const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`);
}
/** the EVT_UNVERIFY (98) log line: "Program log: 0x62, <marketId>, <a>, <b>, <c>" -> the second-to-fifth args */
function unverifyEvent(logs: string[] | null): bigint[] | null {
  for (const l of logs ?? []) {
    const m = /Program log: (0x[0-9a-f]+(?:, 0x[0-9a-f]+){4})/i.exec(l);
    if (m) { const a = m[1].split(", ").map((x) => BigInt(x)); if (a[0] === BigInt(EVT_UNVERIFY)) return a.slice(1); }
  }
  return null;
}
/** simulate one instruction; `want` = custom code (number), built-in InstructionError name (string) or null (must succeed); `evt` = expected 3rd event arg */
async function simRow(id: string, ix: TransactionInstruction, want: number | string | null, why: string, evt?: bigint) {
  const tx = new Transaction().add(ix); tx.feePayer = funder.publicKey;
  const sim = await conn.simulateTransaction(tx, [funder]);
  const err: any = sim.value.err; if (process.env.GF2_DEBUG) console.log(sim.value.logs);
  const ie = err?.InstructionError?.[1];
  const got: number | string | null = err === null ? null : typeof ie?.Custom === "number" ? ie.Custom : typeof ie === "string" ? ie : `other:${JSON.stringify(err).slice(0, 100)}`;
  let ok = got === want; let extra = "";
  if (evt !== undefined) { const e = unverifyEvent(sim.value.logs); ok = ok && e !== null && e[1] === evt; extra = ` event arg ${e ? e[1] : "none"} (want ${evt})`; }
  check(id, ok, `${why}: ${got === null ? "would LAND (simulated)" : "refused " + got} (want ${want === null ? "success" : want});${extra} simulated`);
}

// ---------------- layouts (Launcher.lean CfgOff / RegOff / EntOff / RecOff, Layout.lean MktOff, OracleAdapter AdpOff / PythOff, FeedRelay CfgOff)
const rnd = () => Keypair.generate().publicKey;
const r = (pubkey: PublicKey) => ({ pubkey, isSigner: false, isWritable: false });
const w = (pubkey: PublicKey) => ({ pubkey, isSigner: false, isWritable: true });
const RELAYP = rnd(); // cfg.feedRelayProg (distinct from OA, so the class branch decides which owner is accepted)
const FOWN = rnd();   // owner of the planted Pyth feed accounts = the registry entries' feedOwner

function cfgBytes(registry: PublicKey): Buffer {
  const b = Buffer.alloc(CFG_SIZE); b.writeUInt32LE(0x46434c50, 0); b[4] = 10;
  P.toBuffer().copy(b, 8); DEX.toBuffer().copy(b, 40); OA.toBuffer().copy(b, 168); RELAYP.toBuffer().copy(b, 376); registry.toBuffer().copy(b, 472); return b;
}
function pythBytes(fid: Buffer, price: bigint, pubTime: bigint): Buffer {
  const b = Buffer.alloc(PYTH_SIZE); b.writeBigUInt64LE(DISC_PYTH_V2, 0); b[40] = 1; fid.copy(b, 41);
  b.writeBigInt64LE(price, 73); b.writeBigUInt64LE(0n, 81); b.writeInt32LE(-6, 89); b.writeBigInt64LE(pubTime, 93); b.writeBigUInt64LE(0n, 125); return b;
}
const sha = (...p: Buffer[]) => createHash("sha256").update(Buffer.concat(p)).digest();
/** oracleAuth of a market = sha256(tag4 || oracleCfg || bump || oracleProg || "ProgramDerivedAddress") (Launcher.lean pda3Eq) */
const oracleAuthOf = (tag: number, oc: PublicKey, bump: number, prog: PublicKey) => {
  const t = Buffer.alloc(4); t.writeUInt32LE(tag, 0);
  return sha(t, oc.toBuffer(), Buffer.from([bump]), prog.toBuffer(), Buffer.from("ProgramDerivedAddress"));
};
const TAG_ORAC_AUTH = 0x6361726F, TAG_FRLY = 0x796C7266;

type W = {
  cls?: 0 | 1; verified?: number; s0?: number; s1?: number; quote?: boolean;
  ocKey?: PublicKey;          // the oracle cfg account key passed to the instruction (default: record.adapterCfg)
  ocOwner?: PublicKey; ocLen?: number;
  // op 9
  mktStatus?: number; mktDex?: PublicKey; mktKey?: PublicKey; mktRecKey?: PublicKey; spotNum?: bigint; pubAgo?: bigint;
};
const MKT_ID = 7n, BUMP = 254, MARK = 100_000_000n;
async function world(o: W) {
  const cls = o.cls ?? 0;
  const cfgK = rnd(), regK = rnd(), recK = rnd(), adpK = rnd(), bF = rnd(), qF = rnd(), mktK = rnd();
  const fidB = Buffer.from(rnd().toBuffer()), fidQ = Buffer.from(rnd().toBuffer());
  await setRaw(cfgK, LP, cfgBytes(regK));
  // registry: entry 0 = base feed, entry 1 = quote feed
  const reg = Buffer.alloc(REG_SIZE); reg.writeUInt32LE(0x52464c50, 0); reg[4] = 10; reg.writeBigUInt64LE(2n, 8); cfgK.toBuffer().copy(reg, 16);
  const ent = (i: number, feed: PublicKey, fid: Buffer, st: number) => { const e = 64 + i * ENT; feed.toBuffer().copy(reg, e); FOWN.toBuffer().copy(reg, e + 32); fid.copy(reg, e + 64); reg[e + 160] = 1; reg[e + 161] = st; };
  ent(0, bF, fidB, o.s0 ?? 1); ent(1, qF, fidQ, o.s1 ?? 1);
  await setRaw(regK, LP, reg);
  // feeds: valid Pyth accounts owned by FOWN. Spot = MARK * spotNum / 100 (E6, expo -6); publishTime = clock - pubAgo
  const clk = (await conn.getAccountInfo(SYSVAR_CLOCK_PUBKEY, "confirmed"))!.data; const ts = clk.readBigInt64LE(32);
  const spot = MARK * (o.spotNum ?? 100n) / 100n;
  await setRaw(bF, FOWN, pythBytes(fidB, spot, ts - (o.pubAgo ?? 5n)));
  await setRaw(qF, FOWN, pythBytes(fidQ, 1_000_000n, ts - 5n));
  // oracle cfg
  let oc: Buffer, ocOwner: PublicKey;
  if (cls === 0) {
    oc = Buffer.alloc(o.ocLen ?? ADP_SIZE); oc.writeUInt32LE(0x5044414F, 0); oc[5] = 1; oc[6] = 1; oc[7] = o.quote ? 1 : 0;
    bF.toBuffer().copy(oc, 72); oc.writeBigUInt64LE(60n, 104); oc.writeBigUInt64LE(200n, 112); FOWN.toBuffer().copy(oc, 128); fidB.copy(oc, 160);
    qF.toBuffer().copy(oc, 192); FOWN.toBuffer().copy(oc, 224); fidQ.copy(oc, 256); ocOwner = OA;
  } else {
    oc = Buffer.alloc(o.ocLen ?? RELAY_SIZE); oc.writeUInt32LE(0x594C5246, 0); oc[4] = 1; oc[5] = 1; oc[6] = 1;
    bF.toBuffer().copy(oc, 72); FOWN.toBuffer().copy(oc, 104); fidB.copy(oc, 136); ocOwner = RELAYP;
  }
  await setRaw(adpK, o.ocOwner ?? ocOwner, oc);
  if (o.ocKey) await setRaw(o.ocKey, o.ocOwner ?? ocOwner, oc); // a foreign key holding an identical, valid oracle cfg: only the key-equals-record.adapterCfg guard can refuse it
  // record
  const rec = Buffer.alloc(REC_SIZE); rec.writeUInt32LE(0x524d4c50, 0); rec[5] = o.verified ?? 1; rec[6] = cls; rec[7] = BUMP; cfgK.toBuffer().copy(rec, 8);
  (o.mktRecKey ?? mktK).toBuffer().copy(rec, 40); rec.writeBigUInt64LE(MKT_ID, 104); adpK.toBuffer().copy(rec, 176);
  await setRaw(recK, LP, rec);
  // Core market copy
  const m = Buffer.alloc(MKT_SIZE); m.writeUInt32LE(0x50544B4D, 0); m[4] = o.mktStatus ?? 0; m.writeBigUInt64LE(MKT_ID, 8); (o.mktDex ?? DEX).toBuffer().copy(m, 16);
  oracleAuthOf(cls === 1 ? TAG_FRLY : TAG_ORAC_AUTH, adpK, BUMP, cls === 1 ? RELAYP : OA).copy(m, 48);
  m.writeBigUInt64LE(MARK, 80); m.writeBigUInt64LE(1n << 40n, 88); m.writeBigUInt64LE(600n, 112); m.writeBigUInt64LE(50n, 160);
  await setRaw(mktK, P, m);
  return { cfgK, regK, recK, adpK, bF, qF, mktK, ocKey: o.ocKey ?? adpK };
}
/** Unverify (Op 7): accounts cfg, record(w), oracle cfg, registry, feed0 [, feed1]; data [7, idx0, idx1] */
async function uvRow(id: string, why: string, want: number | string | null, o: W & { n6?: boolean; recWritable?: boolean }) {
  const x = await world(o);
  const keys = [r(x.cfgK), o.recWritable === false ? r(x.recK) : w(x.recK), r(x.ocKey), r(x.regK), r(x.bF)]; if (o.n6) keys.push(r(x.qF));
  await simRow(id, new TransactionInstruction({ programId: LP, keys, data: Buffer.from([7, 0, 1]) }), want, why);
}
/** UnverifyMark (Op 9): short form (cfg, record, market) or extended (+ oracle cfg, feed0) */
async function umRow(id: string, why: string, want: number | string | null, o: W & { ext?: boolean; recWritable?: boolean; op?: number; evt?: bigint }) {
  const x = await world(o);
  const keys = [r(x.cfgK), o.recWritable === false ? r(x.recK) : w(x.recK), r(o.mktKey ?? x.mktK)]; if (o.ext) keys.push(r(x.ocKey), r(x.bF));
  await simRow(id, new TransactionInstruction({ programId: LP, keys, data: Buffer.from([o.op ?? 9]) }), want, why, o.evt);
}

async function main() {
  console.log(`launcher GF2 guards e2e: RPC ${RPC} launcher ${LP.toBase58()}`);
  const OK = null, BAD_ADAPTER = LERR.badAdapter, STILL = LERR.stillValid;

  // ================= Unverify (Op 7), Launcher.lean:2630-2666
  // retired base entry (status 2), no quote leg, 5 accounts: Unverify lands. (509IT: f1 must not be read from past the account list at n = 5; 527IF: the base leg's
  // verdict must be returned as is)
  await uvRow("UV.adapter-retired-n5", "adapter record, base entry retired, 5 accounts", OK, { s0: 2 });
  await uvRow("UV.relay-retired-n5", "relay record (class 1), source entry retired", OK, { cls: 1, s0: 2 });          // 521IF: class 1 must take the relay branch
  await uvRow("UV.adapter-retired-class0-owner", "adapter record: owner must be oracleAdapterProg, not feedRelayProg", OK, { cls: 0, s0: 2 }); // 520IT
  await uvRow("UV.record-readonly", "record not writable", "InvalidAccountData", { s0: 2, recWritable: false });          // 517GD
  await uvRow("UV.record-already-unverified", "record.verified = 0 (everything else would let Unverify land)", STILL, { s0: 2, verified: 0 }); // 518GD
  { const x = rnd(); await uvRow("UV.adapter-key-not-record-adapter", "oracle cfg account key differs from record.adapterCfg", BAD_ADAPTER, { s0: 2, ocKey: x }); } // 519GD
  await uvRow("UV.relay-owner-wrong", "relay oracle cfg owned by OracleAdapter instead of feedRelayProg", BAD_ADAPTER, { cls: 1, s0: 2, ocOwner: OA });   // 522GD
  await uvRow("UV.relay-size-wrong", "relay oracle cfg 353 bytes", BAD_ADAPTER, { cls: 1, s0: 2, ocLen: RELAY_SIZE + 1 });                               // 523GD
  await uvRow("UV.adapter-owner-wrong", "adapter oracle cfg owned by feedRelayProg instead of oracleAdapterProg", BAD_ADAPTER, { s0: 2, ocOwner: RELAYP }); // 524GD
  await uvRow("UV.adapter-size-short", "adapter oracle cfg 311 bytes (< 312)", BAD_ADAPTER, { s0: 2, ocLen: ADP_SIZE - 1 });                            // 525GD
  // base live, quote retired, flag hasQuote, 6 accounts: the quote leg decides (526IT: the quote leg must be consulted; 529IF likewise)
  await uvRow("UV.quote-retired-base-live", "base entry live, quote entry retired, quote flag set, 6 accounts", OK, { quote: true, s1: 2, n6: true });
  // base live, quote flag clear: nothing is stale (528IT: no quote read without the flag)
  await uvRow("UV.base-live-no-quote-flag", "base entry live, no quote flag, 5 accounts: still valid", STILL, {});
  await uvRow("UV.base-live-no-quote-flag-n6", "base entry live, no quote flag, 6 accounts: still valid", STILL, { n6: true, s1: 2 });
  await uvRow("UV.all-live-with-quote", "base and quote live, 6 accounts: still valid (530GD)", STILL, { quote: true, n6: true });
  await uvRow("UV.relay-all-live", "relay source live: still valid", STILL, { cls: 1 });

  // ================= UnverifyMark (Op 9), Launcher.lean:2668-2707
  await umRow("UM.short-bound-live", "n=3, market bound and live: nothing to strip", STILL, {});                  // 541IT 546IT 548IT 553GD
  await umRow("UM.short-unbound-dex", "n=3, market.dex differs from cfg.dex: strip (252)", OK, { mktDex: rnd() });         // 547IF
  await umRow("UM.short-not-live", "n=3, market status 1: strip (255)", OK, { mktStatus: 1 });
  await umRow("UM.record-readonly", "record not writable", "InvalidAccountData", { mktStatus: 1, recWritable: false });    // 543GD
  await umRow("UM.record-already-unverified", "record.verified = 0 (a non-live market would otherwise be stripped)", STILL, { mktStatus: 1, verified: 0 }); // 544GD
  await umRow("UM.market-key-not-record-market", "market account key differs from record.market", LERR.mktMismatch, { mktStatus: 1, mktRecKey: rnd() });  // 545GD
  // extended form (5 accounts): a live market is compared with the feed
  await umRow("UM.ext-in-band-keeps", "n=5, live market, spot = mark: stillValid", STILL, { ext: true });             // 550GD
  await umRow("UM.ext-out-of-band-strips", "n=5, live market, spot 30% off the mark: strip (254)", OK, { ext: true, spotNum: 130n, evt: 254n }); // 549IF 551IT
  await umRow("UM.ext-unreadable-strips", "n=5, live market, feed print older than the grace: strip (253)", OK, { ext: true, pubAgo: 1000n, evt: 253n }); // 552IF
  await umRow("UM.ext-not-live-strips", "n=5, market status 1: short path strip (255)", OK, { ext: true, mktStatus: 1, evt: 255n });

  // ================= dispatch (Launcher.lean:2745-2760)
  { const cfgK = rnd(); await setRaw(cfgK, LP, cfgBytes(rnd()));
    await simRow("DP.empty-instruction-data", new TransactionInstruction({ programId: LP, keys: [r(cfgK)], data: Buffer.alloc(0) }), "InvalidInstructionData", "no instruction data at all"); } // 572GD
  await umRow("DP.op-10-unknown", "op 10 over accounts that would let op 9 refuse stillValid: unknown op", PERR_INVALID_INSTRUCTION, { op: 10 });          // 591IT
  await umRow("DP.op-255-unknown", "op 255 over the same accounts", PERR_INVALID_INSTRUCTION, { op: 255 });

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(rows, null, 1));
  console.log(`\nLAUNCHER GF2 E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e); console.log(`\nLAUNCHER GF2 E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
