/**
 * launcher guard rows GF1 (lane checklist-launcher, PROD-052 item 4): the guards of RegisterFeed (Op 5), RetireFeed (Op 6) and RefreshFeed (Op 8)
 * (Companions/Launcher.lean:2553-2593, 2609-2625, 2714-2744). Every row is simulate-only (nothing lands). Accounts are planted with the surfnet
 * cheatcode (cfg, FeedRegistry with hand-written entries, a Pyth PriceUpdateV2-shaped feed at the real push PDA of the cfg's pythPushProg), so rows
 * do not depend on each other. Each row differs from a valid control in exactly ONE guard's input and asserts that guard's own error; the valid
 * input otherwise passes every guard, so a handler with that guard removed lands (simulation succeeds) or fails differently.
 * Env as launcher-e2e.ts (SOLANA_RPC_URL, LAUNCHER_ID, HOME, OUT_JSON).
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction } from "@solana/web3.js";
import { LERR, LAUNCHER_CFG_SIZE_V7, FEED_REGISTRY_SIZE, derivePushFeed } from "../client/launcher.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const LP = new PublicKey(process.env.LAUNCHER_ID!);
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const SYS = SystemProgram.programId;
const PERR_INVALID_MAGIC = 100;
const LAUNCHER_VERSION = 10;
const DISC_PYTH = Buffer.from("22f123639d7ef4cd", "hex"); // 0xCDF47E9D6323F122 LE
const ENT = 176, ENTRIES = 64;

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };

async function setRaw(key: PublicKey, owner: PublicKey, data: Buffer) {
  const lam = await conn.getMinimumBalanceForRentExemption(data.length);
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
    params: [key.toBase58(), { lamports: lam, data: data.toString("hex"), owner: owner.toBase58(), executable: false }] }) });
  const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`);
}
async function simRow(id: string, ix: TransactionInstruction, signers: Keypair[], want: number | string | null, why: string) {
  const tx = new Transaction().add(ix); tx.feePayer = funder.publicKey;
  const sim = await conn.simulateTransaction(tx, [funder, ...signers]);
  const err: any = sim.value.err; const ie = err?.InstructionError?.[1];
  const got: number | string | null = err === null ? null : typeof ie?.Custom === "number" ? ie.Custom : typeof ie === "string" ? ie : `other:${JSON.stringify(err).slice(0, 100)}`;
  check(id, got === want, `${why}: ${got === null ? "would LAND (simulated)" : "refused " + got} (want ${want === null ? "success" : want}; simulated)`);
}
const meta = (pubkey: PublicKey, isSigner: boolean, isWritable: boolean) => ({ pubkey, isSigner, isWritable });

const ownerKp = Keypair.generate();           // cfg.protocolOwner
const FEED_OWNER = Keypair.generate().publicKey; // cfg.feedOwner0 (allowlisted account owner)
const PUSH_PROG = Keypair.generate().publicKey;  // cfg.pythPushProg

type W = Partial<{
  // cfg / signer / registry-account level
  pushZero: boolean; regWritable: boolean; ownerSigner: boolean; ownerKey: PublicKey; ownerKeySigner: Keypair;
  // feed account
  feedOwner: PublicKey; feedLen: number; disc: Buffer; ver: number; fidZero: boolean; badKey: boolean; bump: number; shard: number;
  // registry
  count: number; entStatus: number; entType: number; entFeedAcc: PublicKey; entFeedId: Buffer; entShard: number; planted: boolean;
  // r1 finding 3 call sites: cfg account owner, cfg.feedRegistry pointing elsewhere
  cfgOwner: PublicKey; cfgRegKey: PublicKey;
}>;
/** plant cfg + registry + feed; returns the keys and the PDA feed key / bump used */
async function world(o: W) {
  const cfgK = Keypair.generate().publicKey, regK = Keypair.generate().publicKey;
  const cb = Buffer.alloc(Number(LAUNCHER_CFG_SIZE_V7));
  cb.writeUInt32LE(0x46434c50, 0); cb[4] = LAUNCHER_VERSION;
  ownerKp.publicKey.toBuffer().copy(cb, 104); FEED_OWNER.toBuffer().copy(cb, 248); (o.cfgRegKey ?? regK).toBuffer().copy(cb, 472);
  if (!o.pushZero) PUSH_PROG.toBuffer().copy(cb, 504);
  await setRaw(cfgK, o.cfgOwner ?? LP, cb);
  const fid = o.fidZero ? Buffer.alloc(32) : crypto.randomBytes(32);
  const shard = o.shard ?? 0;
  const [pda, pdaBump] = derivePushFeed(o.pushZero ? SYS : PUSH_PROG, shard, fid);
  const feedK = o.badKey ? Keypair.generate().publicKey : pda;
  const fb = Buffer.alloc(o.feedLen ?? 133);
  (o.disc ?? DISC_PYTH).copy(fb, 0); fb[40] = o.ver ?? 1; fid.copy(fb, 41);
  await setRaw(feedK, o.feedOwner ?? FEED_OWNER, fb);
  const rb = Buffer.alloc(Number(FEED_REGISTRY_SIZE));
  rb.writeUInt32LE(0x52464c50, 0); rb[4] = LAUNCHER_VERSION; cfgK.toBuffer().copy(rb, 16);
  const count = o.count ?? 0; rb.writeBigUInt64LE(BigInt(count), 8);
  if (o.planted) { // entry 0 describes the feed (as RegisterFeed would have written it), modified per option
    const e = 64; (o.entFeedAcc ?? feedK).toBuffer().copy(rb, e); FEED_OWNER.toBuffer().copy(rb, e + 32); (o.entFeedId ?? fid).copy(rb, e + 64);
    rb[e + 160] = o.entType ?? 1; rb[e + 161] = o.entStatus ?? 1; rb.writeUInt16LE(o.entShard ?? shard, e + 162);
  }
  await setRaw(regK, LP, rb);
  return { cfgK, regK, feedK, pdaBump, shard };
}
const ownerKeyOf = (o: W) => o.ownerKeySigner?.publicKey ?? ownerKp.publicKey;
const signersOf = (o: W): Keypair[] => o.ownerKeySigner ? [o.ownerKeySigner] : o.ownerSigner === false ? [] : [ownerKp];

async function regRow(id: string, why: string, want: number | string | null, o: W = {}, ftype = 1, post?: (w: Awaited<ReturnType<typeof world>>) => number) {
  const w = await world(o);
  const ix = new TransactionInstruction({ programId: LP, data: Buffer.from([5, ftype, w.shard & 255, w.shard >> 8, o.bump ?? w.pdaBump]),
    keys: [meta(w.cfgK, false, false), meta(w.regK, false, o.regWritable !== false), meta(ownerKeyOf(o), o.ownerSigner !== false, false), meta(w.feedK, false, false)] });
  await simRow(id, ix, signersOf(o), want, why);
}
async function retRow(id: string, why: string, want: number | string | null, o: W = {}, idx = 0) {
  const w = await world({ planted: true, count: 1, ...o });
  const ix = new TransactionInstruction({ programId: LP, data: Buffer.from([6, idx]),
    keys: [meta(w.cfgK, false, false), meta(w.regK, false, o.regWritable !== false), meta(ownerKeyOf(o), o.ownerSigner !== false, false)] });
  await simRow(id, ix, signersOf(o), want, why);
}
async function refRow(id: string, why: string, want: number | string | null, o: W = {}, idx = 0) {
  const w = await world({ planted: true, count: 1, entStatus: 2, ...o });
  const ix = new TransactionInstruction({ programId: LP, data: Buffer.from([8, idx, o.bump ?? w.pdaBump]),
    keys: [meta(w.cfgK, false, false), meta(w.regK, false, o.regWritable !== false), meta(ownerKeyOf(o), o.ownerSigner !== false, false), meta(w.feedK, false, false)] });
  await simRow(id, ix, signersOf(o), want, why);
}

async function main() {
  console.log(`launcher GF1 guards e2e: RPC ${RPC} launcher ${LP.toBase58()}`);
  const strangerKp = Keypair.generate(), stranger = strangerKp.publicKey;
  const L = LERR as any;
  // ---------------- RegisterFeed (Op 5)
  await regRow("GF1.reg.control-valid", "valid Pyth push feed registered", null);
  await regRow("GF1.reg.registry-not-writable", "registry account not writable", "InvalidAccountData", { regWritable: false });
  await regRow("GF1.reg.owner-not-signer", "protocolOwner's key passed without a signature", L.notAuthorized, { ownerSigner: false });
  await regRow("GF1.reg.owner-wrong-key", "a stranger signs (valid signature, key is not cfg.protocolOwner)", L.notAuthorized, { ownerKeySigner: strangerKp });
  await regRow("GF1.reg.feed-type-unknown", "feed type 99 (not Pyth / Chainlink / Switchboard)", L.feedNotAllowed, {}, 99);
  await regRow("GF1.reg.feed-type-chainlink-not-pinnable", "feed type 2 (Chainlink): known type but not pinnable", L.notPinnable, { feedOwner: stranger }, 2);
  await regRow("GF1.reg.feed-owner-not-allowlisted", "valid Pyth feed whose account owner is not on the cfg allowlist", L.feedNotAllowed, { feedOwner: stranger });
  await regRow("GF1.reg.pyth-data-too-short", "feed data 132 bytes < PythOff.minSize 133", L.badRegistry, { feedLen: 132 });
  await regRow("GF1.reg.pyth-wrong-discriminator", "feed data discriminator is not PriceUpdateV2", L.badRegistry, { disc: Buffer.from("0102030405060708", "hex") });
  await regRow("GF1.reg.pyth-not-full-verification", "feed verification level 0 (not Full)", L.badRegistry, { ver: 0 });
  await regRow("GF1.reg.pyth-zero-feed-id", "feed id all zero (key is the real push PDA for the zero id)", L.badRegistry, { fidZero: true });
  await regRow("GF1.reg.push-program-unset", "cfg.pythPushProg all zero (feed key is the PDA under the zero program, so the PDA check would pass)", L.notPushFeed, { pushZero: true });
  await regRow("GF1.reg.not-push-pda", "feed key is not the push PDA of (shard, feed id) under cfg.pythPushProg", L.notPushFeed, { badKey: true });
  await regRow("GF1.reg.wrong-bump", "bump byte is not the PDA's bump", L.notPushFeed, { bump: 0 }); // bump 0 is not the canonical bump unless it equals it (checked below)

  // ---------------- RetireFeed (Op 6)
  await retRow("GF1.ret.control-valid", "retire live entry 0 of 1", null);
  await retRow("GF1.ret.registry-not-writable", "registry account not writable", "InvalidAccountData", { regWritable: false });
  await retRow("GF1.ret.owner-not-signer", "protocolOwner's key without a signature", L.notAuthorized, { ownerSigner: false });
  await retRow("GF1.ret.owner-wrong-key", "a stranger signs", L.notAuthorized, { ownerKeySigner: strangerKp });
  await retRow("GF1.ret.index-out-of-range", "idx 0 with count 0 (entry 0 is planted live beyond the count)", L.badRegistry, { count: 0 });
  await retRow("GF1.ret.already-retired", "entry 0 already status 2", L.badRegistry, { entStatus: 2 });
  await retRow("GF1.ret.cfg-not-launcher-owned", "cfg bytes (owner = signer, feedRegistry = the registry) in an account the System program owns: checkCfg refuses", "IllegalOwner", { cfgOwner: SYS });
  await retRow("GF1.ret.registry-not-cfgs", "a launcher registry (back-pointer to this cfg) that is not cfg.feedRegistry: checkRegistry refuses", L.badRegistry, { cfgRegKey: stranger });

  // ---------------- RefreshFeed (Op 8)
  await refRow("GF1.ref.control-valid", "refresh retired entry 0 against its live push feed", null);
  await refRow("GF1.ref.registry-not-writable", "registry account not writable", "InvalidAccountData", { regWritable: false });
  await refRow("GF1.ref.owner-not-signer", "protocolOwner's key without a signature", L.notAuthorized, { ownerSigner: false });
  await refRow("GF1.ref.owner-wrong-key", "a stranger signs", L.notAuthorized, { ownerKeySigner: strangerKp });
  await refRow("GF1.ref.index-out-of-range", "idx 0 with count 0 (entry 0 planted beyond the count)", L.badRegistry, { count: 0 });
  await refRow("GF1.ref.feed-not-entry-account", "feed key differs from entry.feedAccount", L.badRegistry, { entFeedAcc: stranger });
  await refRow("GF1.ref.entry-not-pyth", "entry feedType 2", L.notPinnable, { entType: 2 });
  await refRow("GF1.ref.feed-owner-not-allowlisted", "feed account owner not on the allowlist", L.feedNotAllowed, { feedOwner: stranger });
  await refRow("GF1.ref.pyth-data-too-short", "feed data 132 bytes", L.badRegistry, { feedLen: 132 });
  await refRow("GF1.ref.pyth-wrong-discriminator", "feed discriminator wrong", L.badRegistry, { disc: Buffer.from("0102030405060708", "hex") });
  await refRow("GF1.ref.pyth-not-full-verification", "feed verification level 0", L.badRegistry, { ver: 0 });
  await refRow("GF1.ref.feed-id-differs-from-entry", "feed id differs from entry.feedId", L.badRegistry, { entFeedId: crypto.randomBytes(32) });
  await refRow("GF1.ref.push-program-unset", "cfg.pythPushProg all zero (feed key is the PDA under the zero program)", L.notPushFeed, { pushZero: true });
  await refRow("GF1.ref.wrong-bump", "bump byte is not the PDA's bump", L.notPushFeed, { bump: 0 });
  await refRow("GF1.ref.registry-not-cfgs", "a launcher registry (back-pointer to this cfg) that is not cfg.feedRegistry: checkRegistry refuses", L.badRegistry, { cfgRegKey: stranger });
  await refRow("GF1.ref.cfg-not-launcher-owned", "cfg bytes (owner = signer, feedRegistry = a launcher registry) in an account the System program owns: checkCfg refuses", "IllegalOwner", { cfgOwner: SYS });

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(rows, null, 1));
  console.log(`\nLAUNCHER GF1 E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e); console.log(`\nLAUNCHER GF1 E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
