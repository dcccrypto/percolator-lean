/**
 * launcher guard rows GE2 (lane checklist-launcher, PROD-052 item 4): the guards of BindVault (Op 4, handleBindVault, Companions/Launcher.lean:2491-2546).
 * Every row is simulate-only: planted cfg / record / market / vault / seed receipt, and one instruction in which exactly ONE guard is violated
 * (every earlier guard passes); the row asserts that guard's own error. The control row (valid state) must simulate OK.
 * The allowed-market scan (:2526-2534) has, for each slot i, a positive row (only slot i matches, cnt = i+1) and a stale-slot row
 * (slot i holds the market id but cnt = i, so it must be refused). Env as launcher-e2e.ts.
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction } from "@solana/web3.js";
import { LERR, LAUNCHER_CFG_SIZE_V7, MARKET_RECORD_SIZE } from "../client/launcher.js";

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
const CFG_SIZE = LAUNCHER_CFG_SIZE_V7, REC_SIZE = MARKET_RECORD_SIZE;
const MKT_SIZE = 464, PV_SIZE = 304, PVREC_SIZE = 152; // pinned Percolator sizes: MktOff.size, PvOff.size, PvRecOff.size (src/percolator-lean-a653dcf)
const MAGIC_MARKET = 0x50544b4d, MAGIC_PVAULT = 0x544c5650, MAGIC_PVREC = 0x524c5650;
const MIN_LOCKUP = 150n, MARKET_ID = 7n, TOTAL = 200_000n, DEAD = 1000n;
const ownerKp = Keypair.generate();
const r = (pubkey: PublicKey, isSigner = false) => ({ pubkey, isSigner, isWritable: false });
const w = (pubkey: PublicKey, isSigner = false) => ({ pubkey, isSigner, isWritable: true });
const fresh = () => Keypair.generate().publicKey;

type O = Partial<{ nAccts: number; recWritable: boolean; binderSigner: boolean; binderKp: Keypair; lpBound: boolean; mktKey: PublicKey; mktOwner: PublicKey; mktSize: number; mktMagic: number;
  mktId: bigint; pvOwner: PublicKey; pvSize: number; pvMagic: number; pvPercProg: PublicKey; pvDex: PublicKey; pvPfl: PublicKey; cap: bigint; lockup: bigint; cnt: number; markets: bigint[];
  total: bigint; seedOwner: PublicKey; seedSize: number; seedMagic: number; seedVault: PublicKey; seedShares: bigint }>;

async function bindRow(id: string, why: string, want: number | string | null, o: O = {}) {
  const cfgK = fresh(), regK = fresh(), recK = fresh(), mktK = fresh(), pvK = fresh(), pflK = fresh(), seedK = fresh();
  const cb = Buffer.alloc(CFG_SIZE); cb.writeUInt32LE(0x46434c50, 0); cb[4] = LAUNCHER_VERSION; P.toBuffer().copy(cb, 8); DEX.toBuffer().copy(cb, 40);
  ownerKp.publicKey.toBuffer().copy(cb, 104); PVP.toBuffer().copy(cb, 416); cb.writeBigUInt64LE(MIN_LOCKUP, 456); regK.toBuffer().copy(cb, 472);
  await setRaw(cfgK, LP, cb);
  const rb = Buffer.alloc(REC_SIZE); rb.writeUInt32LE(0x524d4c50, 0); cfgK.toBuffer().copy(rb, 8); (o.mktKey ? fresh() : mktK).toBuffer().copy(rb, 40);
  rb.writeBigUInt64LE(MARKET_ID, 104); if (o.lpBound) fresh().toBuffer().copy(rb, 208);
  await setRaw(recK, LP, rb);
  const mb = Buffer.alloc(o.mktSize ?? MKT_SIZE); mb.writeUInt32LE(o.mktMagic ?? MAGIC_MARKET, 0); mb.writeBigUInt64LE(o.mktId ?? MARKET_ID, 8);
  await setRaw(o.mktKey ?? mktK, o.mktOwner ?? P, mb);
  const total = o.total ?? TOTAL;
  const pb = Buffer.alloc(o.pvSize ?? PV_SIZE); pb.writeUInt32LE(o.pvMagic ?? MAGIC_PVAULT, 0);
  const cnt = o.cnt ?? 1; pb[5] = cnt; (o.pvPercProg ?? P).toBuffer().copy(pb, 8); (o.pvDex ?? DEX).toBuffer().copy(pb, 40); (o.pvPfl ?? pflK).toBuffer().copy(pb, 72);
  pb.writeBigUInt64LE(o.lockup ?? MIN_LOCKUP, 136); pb.writeBigUInt64LE(o.cap ?? 0n, 144); pb.writeBigUInt64LE(total, 152);
  const mk = o.markets ?? [MARKET_ID]; mk.forEach((m, i) => pb.writeBigUInt64LE(m, 200 + 8 * i));
  await setRaw(pvK, o.pvOwner ?? PVP, pb);
  const sb = Buffer.alloc(o.seedSize ?? PVREC_SIZE); sb.writeUInt32LE(o.seedMagic ?? MAGIC_PVREC, 0); (o.seedVault ?? pvK).toBuffer().copy(sb, 8);
  sb.writeBigUInt64LE(o.seedShares ?? (total - DEAD), 72);
  await setRaw(seedK, o.seedOwner ?? PVP, sb);
  await setRaw(pflK, SystemProgram.programId, Buffer.alloc(0)); // #392: BindVault refuses a 0-lamport lpPortfolio (AccountNotRentExempt); plant it funded, as the live portfolio is
  const binder = o.binderKp ?? ownerKp;
  const keys = [r(cfgK), o.recWritable === false ? r(recK) : w(recK), r(o.mktKey ?? mktK), r(pvK), r(pflK), r(binder.publicKey, o.binderSigner !== false), r(seedK)].slice(0, o.nAccts ?? 7);
  await simRow(id, new TransactionInstruction({ programId: LP, keys, data: Buffer.from([4]) }), o.binderSigner === false ? [] : [binder], want, why);
}

async function main() {
  console.log(`launcher GE2 guards e2e: RPC ${RPC} launcher ${LP.toBase58()}`);
  const stranger = Keypair.generate();
  const BV = LERR.badVault, DS = LERR.deadShares;
  await bindRow("GE2.control-valid", "valid BindVault over planted accounts", null);

  // ---- account-count / writable / authority guards (:2494-2505)
  await bindRow("GE2.six-accounts", "only 6 accounts (no seed receipt)", "NotEnoughAccountKeys", { nAccts: 6 });
  await bindRow("GE2.record-not-writable", "record account read-only", "InvalidAccountData", { recWritable: false });
  await bindRow("GE2.binder-not-signer", "protocolOwner key present but not a signer", LERR.notAuthorized, { binderSigner: false });
  await bindRow("GE2.binder-not-owner", "a stranger signs as binder", LERR.notAuthorized, { binderKp: stranger });
  await bindRow("GE2.already-bound", "record.lpPortfolio already non-zero", LERR.vaultAlreadyBound, { lpBound: true });

  // ---- market guards (:2507-2513)
  await bindRow("GE2.mkt-key-not-record-market", "market account key differs from record.market", LERR.mktMismatch, { mktKey: fresh() });
  await bindRow("GE2.mkt-wrong-owner", "market owned by the launcher, not percProg", "IllegalOwner", { mktOwner: LP });
  await bindRow("GE2.mkt-wrong-size", "market 8 bytes too long", "InvalidAccountData", { mktSize: MKT_SIZE + 8 });
  await bindRow("GE2.mkt-bad-magic", "market magic wrong", PERR_INVALID_MAGIC, { mktMagic: 0x12345678 });
  await bindRow("GE2.mkt-id-differs-from-record", "market.marketId != record.marketId", LERR.mktMismatch, { mktId: MARKET_ID + 1n });

  // ---- vault guards (:2515-2523)
  await bindRow("GE2.pv-wrong-owner", "vault owned by percProg, not the vault program", BV, { pvOwner: P });
  await bindRow("GE2.pv-wrong-size", "vault 8 bytes too long", BV, { pvSize: PV_SIZE + 8 });
  await bindRow("GE2.pv-bad-magic", "vault magic wrong", BV, { pvMagic: 0x12345678 });
  await bindRow("GE2.pv-percprog-mismatch", "vault.percProg != cfg.percProg", BV, { pvPercProg: fresh() });
  await bindRow("GE2.pv-dex-mismatch", "vault.dex != cfg.dex", BV, { pvDex: fresh() });
  await bindRow("GE2.pv-portfolio-mismatch", "vault.vaultPortfolio != the lpPortfolio account", BV, { pvPfl: fresh() });
  await bindRow("GE2.pv-deposit-cap-set", "vault.depositCap = 1 (not public)", BV, { cap: 1n });
  await bindRow("GE2.pv-lockup-below-min", "vault.lockupSlots 149 < cfg.minLpLockup 150", BV, { lockup: MIN_LOCKUP - 1n });

  // ---- allowed-market scan (:2524-2534)
  await bindRow("GE2.allow.none-match", "allowedCount 1, slot 0 holds another market", BV, { cnt: 1, markets: [MARKET_ID + 1n] });
  await bindRow("GE2.allow.count-zero", "allowedCount 0 (slot 0 stale = market id)", BV, { cnt: 0, markets: [MARKET_ID] });
  for (let i = 0; i < 8; i++) {
    const only = Array(8).fill(0n); only[i] = MARKET_ID;
    await bindRow(`GE2.allow.slot${i}-live`, `allowedCount ${i + 1}, only slot ${i} = market id`, null, { cnt: i + 1, markets: only });
    if (i > 0) await bindRow(`GE2.allow.slot${i}-stale`, `allowedCount ${i}, slot ${i} (beyond the count) = market id`, BV, { cnt: i, markets: only });
  }

  // ---- share guards (:2535-2543)
  await bindRow("GE2.vault-empty", "vault.totalShares 50000 < 1000 + 100000", LERR.vaultEmpty, { total: 50_000n });
  await bindRow("GE2.seed-wrong-owner", "seed receipt owned by percProg, not the vault program", DS, { seedOwner: P });
  await bindRow("GE2.seed-wrong-size", "seed receipt 8 bytes too long", DS, { seedSize: PVREC_SIZE + 8 });
  await bindRow("GE2.seed-bad-magic", "seed receipt magic wrong", DS, { seedMagic: 0x12345678 });
  await bindRow("GE2.seed-other-vault", "seed receipt names another vault", DS, { seedVault: fresh() });
  await bindRow("GE2.seed-shares-mismatch", "seed shares + 1000 != vault.totalShares", DS, { seedShares: TOTAL - DEAD - 1n });

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(rows, null, 1));
  console.log(`\nLAUNCHER GE2 E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e); console.log(`\nLAUNCHER GE2 E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
