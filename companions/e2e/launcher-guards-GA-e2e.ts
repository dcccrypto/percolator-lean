/**
 * launcher guard rows GA (lane checklist-launcher, PROD-052 item 4): the guards of InitLauncher (Op 0) and of the shared account checks
 * requireUpgradeAuthority, checkCfg, checkRec, checkRegistry, checkCoreDex (Companions/Launcher.lean:1635-1729, 1909-1944).
 * Every row is simulate-only (nothing lands): it builds one instruction in which exactly ONE guard is violated (every earlier guard passes)
 * and asserts that guard's own error (custom code, or the built-in InstructionError string). Accounts are planted with the surfnet
 * cheatcode, so rows do not depend on each other. checkCfg / checkRegistry are exercised through RegisterFeed (Op 5, after the guard the
 * next outcome is feedNotAllowed 914 for feed type 99), checkRec through Unverify (Op 7, next outcome stillValid 1097), checkCoreDex and
 * the upgrade-authority check through InitLauncher (the valid control row simulates OK).
 * Env as launcher-e2e.ts (SOLANA_RPC_URL, V2_MANIFEST, LAUNCHER_ID, HOME, OUT_JSON).
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction } from "@solana/web3.js";
import { LERR, LAUNCHER_CFG_SIZE_V7, MARKET_RECORD_SIZE, FEED_REGISTRY_SIZE, initLauncher, deriveProgramData, PYTH_PUSH_PROGRAM, BPF_UPGRADEABLE_LOADER } from "../client/launcher.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex);
const IM = new PublicKey(mani.insuranceModule), OA = new PublicKey(mani.oracleAdapter), PVP = new PublicKey(mani.percolatorVault);
const LP = new PublicKey(process.env.LAUNCHER_ID!);
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const SYS = SystemProgram.programId;
const PERR_INVALID_MAGIC = 100; // Percolator/Layout.lean PErr.invalidMagic
const LAUNCHER_VERSION = 10;
const CFG_SIZE = LAUNCHER_CFG_SIZE_V7, REG_SIZE = FEED_REGISTRY_SIZE, REC_SIZE = MARKET_RECORD_SIZE;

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
async function simRow(id: string, ix: TransactionInstruction, signers: Keypair[], want: number | string | null, why: string, payer?: Keypair) {
  const tx = new Transaction().add(ix); const pay = payer ?? funder; tx.feePayer = pay.publicKey;
  const all = [pay, ...signers.filter((k) => !k.publicKey.equals(pay.publicKey))];
  const sim = await conn.simulateTransaction(tx, all);
  const err: any = sim.value.err;
  const ie = err?.InstructionError?.[1];
  const got: number | string | null = err === null ? null : typeof ie?.Custom === "number" ? ie.Custom : typeof ie === "string" ? ie : `other:${JSON.stringify(err).slice(0, 100)}`;
  check(id, got === want, `${why}: ${got === null ? "would LAND (simulated)" : "refused " + got} (want ${want === null ? "success" : want}; simulated)`);
}

// ---------------- state builders (planted accounts)
const le32 = (b: Buffer, off: number, v: number) => b.writeUInt32LE(v, off);
const cfgBytes = (o: { owner: PublicKey; registry: PublicKey; magic?: number; version?: number }) => {
  const b = Buffer.alloc(CFG_SIZE); le32(b, 0, o.magic ?? 0x46434c50); b[4] = o.version ?? LAUNCHER_VERSION; o.owner.toBuffer().copy(b, 104); o.registry.toBuffer().copy(b, 472); return b; };
const regBytes = (cfg: PublicKey, magic = 0x52464c50) => { const b = Buffer.alloc(REG_SIZE); le32(b, 0, magic); b[4] = LAUNCHER_VERSION; cfg.toBuffer().copy(b, 16); return b; };
const recBytes = (cfg: PublicKey, magic = 0x524d4c50) => { const b = Buffer.alloc(REC_SIZE); le32(b, 0, magic); cfg.toBuffer().copy(b, 8); return b; }; // verified byte 5 = 0
const grow = (b: Buffer, n = 8) => Buffer.concat([b, Buffer.alloc(n)]);

const ownerKp = Keypair.generate(); // protocolOwner of the planted cfgs
const r = (pubkey: PublicKey, isSigner = false) => ({ pubkey, isSigner, isWritable: false });
const w = (pubkey: PublicKey, isSigner = false) => ({ pubkey, isSigner, isWritable: true });

/** RegisterFeed (Op 5) over planted cfg + registry; feed type 99 so a passing guard chain ends in feedNotAllowed 914. */
async function regRow(id: string, why: string, want: number | string, o: { cfgOwner?: PublicKey; cfgSize?: number; cfgMagic?: number; cfgVersion?: number;
  regKeyInCfg?: PublicKey; regOwner?: PublicKey; regGrow?: boolean; regMagic?: number; regCfg?: PublicKey }) {
  const cfgK = Keypair.generate().publicKey, regK = Keypair.generate().publicKey, feed = Keypair.generate().publicKey;
  let cb = cfgBytes({ owner: ownerKp.publicKey, registry: o.regKeyInCfg ?? regK, magic: o.cfgMagic, version: o.cfgVersion }); if (o.cfgSize) cb = grow(cb, o.cfgSize);
  await setRaw(cfgK, o.cfgOwner ?? LP, cb);
  let rb = regBytes(o.regCfg ?? cfgK, o.regMagic); if (o.regGrow) rb = grow(rb);
  await setRaw(regK, o.regOwner ?? LP, rb);
  const ix = new TransactionInstruction({ programId: LP, keys: [r(cfgK), w(regK), r(ownerKp.publicKey, true), r(feed)], data: Buffer.from([5, 99, 0, 0, 0]) });
  await simRow(id, ix, [ownerKp], want, why);
}
/** Unverify (Op 7) over planted cfg + registry + record (verified = 0, so a passing guard chain ends in stillValid 1097). */
async function recRow(id: string, why: string, want: number | string, o: { recOwner?: PublicKey; recGrow?: boolean; recMagic?: number; recCfg?: PublicKey }) {
  const cfgK = Keypair.generate().publicKey, regK = Keypair.generate().publicKey, recK = Keypair.generate().publicKey;
  await setRaw(cfgK, LP, cfgBytes({ owner: ownerKp.publicKey, registry: regK }));
  await setRaw(regK, LP, regBytes(cfgK));
  let rb = recBytes(o.recCfg ?? cfgK, o.recMagic); if (o.recGrow) rb = grow(rb);
  await setRaw(recK, o.recOwner ?? LP, rb);
  const ix = new TransactionInstruction({ programId: LP, keys: [r(cfgK), w(recK), r(Keypair.generate().publicKey), r(regK), r(Keypair.generate().publicKey), r(Keypair.generate().publicKey)], data: Buffer.from([7, 0, 0]) });
  await simRow(id, ix, [], want, why);
}

async function main() {
  console.log(`launcher GA guards e2e: RPC ${RPC} launcher ${LP.toBase58()}`);
  const dexInfo = (await conn.getAccountInfo(DEX, "confirmed"))!; const dexData = Buffer.from(dexInfo.data);
  const PD = deriveProgramData(LP);
  const stranger = Keypair.generate();
  const fresh = () => Keypair.generate().publicKey;
  const payer2 = Keypair.generate(); await setRaw(payer2.publicKey, SYS, Buffer.alloc(0), 1_000_000_000);

  type IO = Partial<{ cfgOwner: PublicKey; cfgGrow: boolean; cfgInit: boolean; regOwner: PublicKey; regGrow: boolean; regInit: boolean; authority: Keypair; authKey: PublicKey; percProg: PublicKey; dex: PublicKey;
    im: PublicKey; oa: PublicKey; pv: PublicKey; owner: PublicKey; protocolBps: bigint; bufferBps: bigint; lpBps: bigint; minTradeFeeBps: bigint; bufCooldown: bigint; bufDelay: bigint; minLpLockup: bigint; lpDripSlots: bigint;
    launcherProg: PublicKey; programData: PublicKey; cfgSigner: boolean; cfgWritable: boolean; regSigner: boolean; regWritable: boolean; payer: Keypair }>;
  /** a fresh, planted (not created) cfg + registry and one InitLauncher instruction over them with `o` applied */
  const initRow = async (id: string, why: string, want: number | string | null, o: IO = {}) => {
    const cfgKp = Keypair.generate(), regKp = Keypair.generate();
    const cb = Buffer.alloc(CFG_SIZE + (o.cfgGrow ? 8 : 0)); if (o.cfgInit) cb.writeUInt32LE(1, 0);
    const rb = Buffer.alloc(REG_SIZE + (o.regGrow ? 8 : 0)); if (o.regInit) rb.writeUInt32LE(1, 0);
    await setRaw(cfgKp.publicKey, o.cfgOwner ?? LP, cb); await setRaw(regKp.publicKey, o.regOwner ?? LP, rb);
    const auth = o.authority ?? funder;
    const ix = initLauncher(LP, { cfg: cfgKp.publicKey, registry: regKp.publicKey, pythPushProg: PYTH_PUSH_PROGRAM, percolator: o.percProg ?? P, dex: o.dex ?? DEX, protocolOwner: o.owner ?? ownerKp.publicKey,
      insuranceModule: o.im ?? IM, oracleAdapter: o.oa ?? OA, percolatorVault: o.pv ?? PVP, protocolBps: o.protocolBps ?? 2000n, bufferBps: o.bufferBps ?? 1200n, lpBps: o.lpBps ?? 3200n,
      minTradeFeeBps: o.minTradeFeeBps ?? 5n, bufCooldown: o.bufCooldown ?? 0n, bufDelay: o.bufDelay ?? 300n, feedOwners: [fresh(), fresh(), fresh()], authority: o.authKey ?? auth.publicKey,
      minLpLockup: o.minLpLockup ?? 150n, lpDripSlots: o.lpDripSlots ?? 1200n });
    if (o.cfgSigner === false) ix.keys[0].isSigner = false;
    if (o.cfgWritable === false) ix.keys[0].isWritable = false;
    if (o.regSigner === false) ix.keys[10].isSigner = false;
    if (o.regWritable === false) ix.keys[10].isWritable = false;
    if (o.launcherProg) ix.keys[7].pubkey = o.launcherProg;
    if (o.programData) ix.keys[8].pubkey = o.programData;
    if (o.authKey) ix.keys[9].isSigner = false;
    const signers: Keypair[] = o.authKey ? [] : [auth]; if (o.cfgSigner !== false) signers.push(cfgKp); if (o.regSigner !== false) signers.push(regKp);
    await simRow(id, ix, signers, want, why, o.payer);
  };

  // ---- control
  await initRow("GA.init.control-valid", "valid InitLauncher over planted accounts", null);

  // ---- cfg / registry account guards of handleInitLauncher (Launcher.lean:1913-1922)
  await initRow("GA.init.cfg-not-signer", "cfg not a signer", "MissingRequiredSignature", { cfgSigner: false });
  await initRow("GA.init.cfg-not-writable", "cfg not writable", "InvalidAccountData", { cfgWritable: false });
  await initRow("GA.init.cfg-wrong-owner", "cfg owned by the System program", "IllegalOwner", { cfgOwner: SYS });
  await initRow("GA.init.cfg-wrong-size", "cfg 8 bytes too long", "InvalidAccountData", { cfgGrow: true });
  await initRow("GA.init.cfg-already-initialized", "cfg first word non-zero", "AccountAlreadyInitialized", { cfgInit: true });
  await initRow("GA.init.registry-not-signer", "registry not a signer", "MissingRequiredSignature", { regSigner: false });
  await initRow("GA.init.registry-not-writable", "registry not writable", "InvalidAccountData", { regWritable: false });
  await initRow("GA.init.registry-wrong-owner", "registry owned by the System program", "IllegalOwner", { regOwner: SYS });
  await initRow("GA.init.registry-wrong-size", "registry 8 bytes too long", "InvalidAccountData", { regGrow: true });
  await initRow("GA.init.registry-already-initialized", "registry first word non-zero", "AccountAlreadyInitialized", { regInit: true });

  // ---- requireUpgradeAuthority (Launcher.lean:1635-1648)
  await initRow("GA.init.upgrade-auth.authority-not-signer", "authority = the real upgrade authority but not a signer (another fee payer)", LERR.notAuthorized, { authKey: funder.publicKey, payer: payer2 });
  await initRow("GA.init.upgrade-auth.stranger-authority", "a stranger signs as authority", LERR.notAuthorized, { authority: stranger });
  { // planted look-alike launcher program account + programData naming `funder` as upgrade authority: only the key == progId guard (:1637) is violated
    const fakeProg = fresh(), fakePd = fresh();
    const pa = Buffer.alloc(36); pa.writeUInt32LE(2, 0); fakePd.toBuffer().copy(pa, 4);
    const pd = Buffer.alloc(45 + 8); pd.writeUInt32LE(3, 0); pd[12] = 1; funder.publicKey.toBuffer().copy(pd, 13);
    await setRaw(fakeProg, BPF_UPGRADEABLE_LOADER, pa); await setRaw(fakePd, BPF_UPGRADEABLE_LOADER, pd);
    await initRow("GA.init.upgrade-auth.progacc-key-not-progid", "launcherProg account is a look-alike, not this program", LERR.notAuthorized, { launcherProg: fakeProg, programData: fakePd });
  }
  { // programData is a look-alike that names `funder` as authority: only the programdata-key-matches-program guard (:1642) is violated
    const fakePd = fresh(); const pd = Buffer.alloc(45 + 8); pd.writeUInt32LE(3, 0); pd[12] = 1; funder.publicKey.toBuffer().copy(pd, 13);
    await setRaw(fakePd, BPF_UPGRADEABLE_LOADER, pd);
    await initRow("GA.init.upgrade-auth.programdata-key-mismatch", "programData is a look-alike, not the program's own ProgramData", LERR.notAuthorized, { programData: fakePd });
  }

  // ---- checkCoreDex (Launcher.lean:1726-1729)
  { const d = fresh(); await setRaw(d, IM, dexData); await initRow("GA.init.dex-wrong-owner", "dex copy owned by another program than percProg", "IllegalOwner", { dex: d }); }
  { const d = fresh(); await setRaw(d, P, grow(dexData)); await initRow("GA.init.dex-wrong-size", "dex copy 8 bytes too long", "InvalidAccountData", { dex: d }); }
  { const d = fresh(); const b = Buffer.from(dexData); b.fill(0xff, 0, 4); await setRaw(d, P, b); await initRow("GA.init.dex-bad-magic", "dex copy with a wrong magic", PERR_INVALID_MAGIC, { dex: d }); }

  // ---- program accounts must be executable, owner non-zero (Launcher.lean:1925-1929)
  { const wal = fresh(), d = fresh(); await setRaw(d, wal, dexData); await initRow("GA.init.percprog-not-executable", "percProg = a plain wallet key (dex copy owned by it)", LERR.badParams, { percProg: wal, dex: d }); }
  await initRow("GA.init.improg-not-executable", "insuranceModule = a plain wallet key", LERR.badParams, { im: fresh() });
  await initRow("GA.init.oaprog-not-executable", "oracleAdapter = a plain wallet key", LERR.badParams, { oa: fresh() });
  await initRow("GA.init.pvprog-not-executable", "percolatorVault = a plain wallet key", LERR.badParams, { pv: fresh() });
  await initRow("GA.init.protocol-owner-zero", "protocolOwner = the all-zero key", LERR.badParams, { owner: PublicKey.default });

  // ---- parameter guards (Launcher.lean:1938-1944)
  await initRow("GA.init.bps-protocol-plus-buffer-over", "protocolBps 9500 + bufferBps 600 > 10000", LERR.badParams, { protocolBps: 9500n, bufferBps: 600n, lpBps: 0n });
  await initRow("GA.init.bps-lp-over", "protocol 2000 + buffer 1200 + lp 6801 > 10000", LERR.badParams, { lpBps: 6801n });
  await initRow("GA.init.min-trade-fee-zero", "minTradeFeeBps 0 < 1", LERR.badParams, { minTradeFeeBps: 0n });
  await initRow("GA.init.min-trade-fee-over-1000", "minTradeFeeBps 1001 > 1000", LERR.badParams, { minTradeFeeBps: 1001n });
  await initRow("GA.init.buf-cooldown-over-max", "bufCooldown 2^60 above InsuranceModule.MAX_COOLDOWN_SLOTS", LERR.badParams, { bufCooldown: 1n << 60n });
  await initRow("GA.init.buf-delay-over-max", "bufDelay 2^60 above InsuranceModule.MAX_WITHDRAW_DELAY_SLOTS", LERR.badParams, { bufDelay: 1n << 60n });
  await initRow("GA.init.lp-lockup-below-floor", "minLpLockup 10 < floor 150", LERR.badParams, { minLpLockup: 10n });
  await initRow("GA.init.lp-lockup-over-max", "minLpLockup 2^40 above PercolatorVault.MAX_PV_LOCKUP", LERR.badParams, { minLpLockup: 1n << 40n });
  await initRow("GA.init.drip-below-8-lockups", "lpDripSlots 1199 < 8 x 150", LERR.badParams, { lpDripSlots: 1199n });
  await initRow("GA.init.drip-over-max", "lpDripSlots 216001 > LP_DRIP_MAX", LERR.badParams, { lpDripSlots: 216_001n });

  // ---- checkCfg through RegisterFeed (Launcher.lean:1650-1654)
  await regRow("GA.cfg.control-valid", "valid cfg + registry: the chain ends in feedNotAllowed", LERR.feedNotAllowed, {});
  await regRow("GA.cfg.wrong-owner", "cfg owned by the System program", "IllegalOwner", { cfgOwner: SYS });
  await regRow("GA.cfg.wrong-size", "cfg 8 bytes too long", "InvalidAccountData", { cfgSize: 8 });
  await regRow("GA.cfg.bad-magic", "cfg magic wrong", PERR_INVALID_MAGIC, { cfgMagic: 0x12345678 });
  await regRow("GA.cfg.bad-version", "cfg version 9", LERR.badVersion, { cfgVersion: 9 });

  // ---- checkRegistry through RegisterFeed (Launcher.lean:1662-1668)
  await regRow("GA.reg.key-not-cfg-registry", "registry key differs from cfg.feedRegistry", LERR.badRegistry, { regKeyInCfg: fresh() });
  await regRow("GA.reg.wrong-owner", "registry owned by the System program", LERR.badRegistry, { regOwner: SYS });
  await regRow("GA.reg.wrong-size", "registry 8 bytes too long", LERR.badRegistry, { regGrow: true });
  await regRow("GA.reg.bad-magic", "registry magic wrong", LERR.badRegistry, { regMagic: 0x12345678 });
  await regRow("GA.reg.cfg-mismatch", "registry.cfg is another cfg", LERR.badRegistry, { regCfg: fresh() });

  // ---- checkRec through Unverify (Launcher.lean:1656-1660)
  await recRow("GA.rec.control-valid", "valid record (verified 0): the chain ends in stillValid", LERR.stillValid, {});
  await recRow("GA.rec.wrong-owner", "record owned by the System program", "IllegalOwner", { recOwner: SYS });
  await recRow("GA.rec.wrong-size", "record 8 bytes too long", "InvalidAccountData", { recGrow: true });
  await recRow("GA.rec.bad-magic", "record magic wrong", PERR_INVALID_MAGIC, { recMagic: 0x12345678 });
  await recRow("GA.rec.cfg-mismatch", "record.cfg is another cfg", LERR.cfgMismatch, { recCfg: fresh() });

  // ---- programData guards on the launcher's REAL ProgramData (Launcher.lean:1643-1647): the account is replaced with a planted variant for one row and restored
  // afterwards (the program keeps running from the loader's cache), so these rows come last. A stranger-free state: authority = funder, whose key the planted bytes name.
  {
    const pdInfo = (await conn.getAccountInfo(PD, "confirmed"))!; const orig = Buffer.from(pdInfo.data);
    const plant = (owner: PublicKey, data: Buffer) => setRaw(PD, owner, data, pdInfo.lamports);
    const restore = () => setRaw(PD, pdInfo.owner, orig, pdInfo.lamports);
    try {
      let d = Buffer.from(orig); await plant(SYS, d);
      await initRow("GA.init.upgrade-auth.programdata-wrong-owner", "real ProgramData replaced by a System-owned copy with the same bytes", LERR.notAuthorized, {});
      await restore();
      // a keypair whose last pubkey byte equals zero, so that a 44-byte ProgramData (byte 44 reads as zero padding) still matches it
      let g = Keypair.generate(); while (g.publicKey.toBuffer()[31] !== 0) g = Keypair.generate();
      d = Buffer.alloc(44); d.writeUInt32LE(3, 0); d[12] = 1; g.publicKey.toBuffer().copy(d, 13, 0, 31); await plant(pdInfo.owner, d);
      await initRow("GA.init.upgrade-auth.programdata-too-short", "ProgramData 44 bytes (< 45) naming the signing authority (last key byte 0)", LERR.notAuthorized, { authority: g });
      await restore();
      d = Buffer.from(orig); d.writeUInt32LE(5, 0); await plant(pdInfo.owner, d);
      await initRow("GA.init.upgrade-auth.programdata-wrong-tag", "ProgramData state tag 5 instead of 3", LERR.notAuthorized, {});
      await restore();
      d = Buffer.from(orig); d[12] = 0; funder.publicKey.toBuffer().copy(d, 13); await plant(pdInfo.owner, d);
      await initRow("GA.init.upgrade-auth.programdata-authority-none", "ProgramData upgrade-authority option = None (byte 12 = 0) with the signer's key still in the slot", LERR.notAuthorized, {});
    } finally { await restore(); }
    await initRow("GA.init.upgrade-auth.restored-control", "real ProgramData restored: valid InitLauncher simulates OK again", null);
  }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(rows, null, 1));
  console.log(`\nLAUNCHER GA E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e); console.log(`\nLAUNCHER GA E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
