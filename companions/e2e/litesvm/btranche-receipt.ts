/**
 * BufferTranche: money that never belonged to the tranche must not raise the creator's claim (`jclaim`). Until the first deposit the creator holds the key of the
 * tranche's InsuranceModule receipt, so the account at that key can be the creator's own receipt, or an account of any other program. `Sync` may not book it.
 * Each case ends the same way: $100 junior, Alice $50 senior, $30 of fees into the buffer. What Alice gets is compared with the control run.
 * Last: who gets the buffer's share of the trading fees (limit 16 of docs/btranche-known-limits.md; a limit, not a fix).
 * All programs are the real ELFs. Run: tsx e2e/litesvm/btranche-receipt.ts (CORE_DIR, OURS_DIR as in world.ts; BT_ELF = another tranche program).
 */
import path from "node:path";
import { Keypair, PublicKey, SYSVAR_CLOCK_PUBKEY, TransactionInstruction } from "@solana/web3.js";
import { LauncherWorld, type Launch } from "./launcherworld.js";
import { check, finish, OURS_DIR, TOKEN, U } from "./world.js";
import * as LC from "../../client/launcher.js";
import * as BT from "../../client/btranche.js";
import * as C from "../../core2/index.js";

const PARAMS: BT.TrParams = { seniorGainBps: 8000n, juniorMinBps: 2000n, exitDelay: 80n, exitMode: 0n, minDeposit: 1000n, exitWindow: 20n };
const usd = (x: bigint) => `$${(Number(x) / 1e6).toFixed(6)}`;

class TrancheWorld extends LauncherWorld {
  bt = Keypair.generate().publicKey; cfg = Keypair.generate(); im = Keypair.generate(); l!: Launch; staging!: PublicKey; pda!: PublicKey; ctok!: PublicKey;
  constructor() {
    super({ init: false }); this.pool.cooldown = 0n; this.pool.delay = 0n;   // a tranche needs a pool without waiting times
    this.set(this.lcfg.publicKey, Buffer.alloc(LC.LAUNCHER_CFG_SIZE), this.launcher); this.set(this.registry.publicKey, Buffer.alloc(LC.FEED_REGISTRY_SIZE), this.launcher);
    this.must(this.initIx(), [this.lcfg, this.registry, this.admin]);
    const so = process.env.BT_ELF ?? path.join(OURS_DIR, "buffer_tranche.so"); this.program(this.bt, path.dirname(so), path.basename(so)); this.hashes["buffer_tranche.so"] = this.hashes[path.basename(so)];
    this.must(BT.initPins(this.bt, { authority: this.admin.publicKey, percProg: this.core, imProg: this.insurance, launcherProg: this.launcher }), [this.admin]);
    this.l = this.live(this.feed(1), 1); [this.pda] = BT.deriveTranchePda(this.bt, this.cfg.publicKey); this.staging = this.token(this.pda, 0n); this.ctok = this.token(this.creator.publicKey, 1_000_000n * U);
    this.must([this.createIx(this.cfg.publicKey, this.bt, BT.BT_CFG_SIZE), this.receiptIx(), BT.initTranche({ prog: this.bt, cfg: this.cfg.publicKey, percProg: this.core, imProg: this.insurance, pool: this.l.pool, market: this.l.market.publicKey, dex: this.dex, mint: this.mint,
      launcherProg: this.launcher, record: this.l.record.publicKey, juniorOwner: this.creator.publicKey, staging: this.staging, imReceipt: this.im.publicKey, tokenProgram: TOKEN, params: PARAMS,
      verify: { launcherCfg: this.lcfg.publicKey, oracleCfg: this.l.oracleCfg.publicKey, legs: [this.l.src.key] } })], [this.cfg, this.im, this.creator]);
  }
  get creator() { return this.l.creator; }
  get e(): BT.TrEnv { return { prog: this.bt, cfg: this.cfg.publicKey, staging: this.staging, imReceipt: this.im.publicKey, pool: this.l.pool, dex: this.dex, market: this.l.market.publicKey, mint: this.mint, dexVault: this.vault, tokenProgram: TOKEN, imProg: this.insurance, percProg: this.core }; }
  get books() { return BT.parseTrCfg(this.data(this.cfg.publicKey)); }
  sync() { return BT.sync(this.e); }
  /** the account at the receipt's key, made (again) by its key holder */
  receiptIx() { return this.createIx(this.im.publicKey, this.insurance, C.MODULE_INS_RECEIPT_SIZE); }
  // the InsuranceModule used directly, by a wallet
  private own(receipt: PublicKey, owner: PublicKey) { return { pool: this.l.pool, receipt, owner, dex: this.dex, market: this.l.market.publicKey, mint: this.mint, vault: this.vault, percolatorProgram: this.core }; }
  putIx(receipt: PublicKey, owner: PublicKey, sourceToken: PublicKey, amount: bigint) { return C.insDeposit(this.insurance, { ...this.own(receipt, owner), sourceToken, amount, minShares: 0n, freshReceipt: true }); }
  takeIx(receipt: PublicKey, owner: PublicKey, destToken: PublicKey, shares: bigint) { return C.insWithdraw(this.insurance, { ...this.own(receipt, owner), destToken, shares, minPayout: 1n, poolKind: 1 }); }
  closeIx(receipt: PublicKey, owner: PublicKey) { return C.insCloseReceipt(this.insurance, { receipt, owner }); }
  get poolShares() { return C.parseInsPool(this.data(this.l.pool)).totalShares; }
  /** another depositor of the pool, who has nothing to do with the tranche: $10 */
  bob() { const k = Keypair.generate(), rec = Keypair.generate(); this.lamports(k.publicKey, 1_000_000_000); this.must([this.createIx(rec.publicKey, this.insurance, C.MODULE_INS_RECEIPT_SIZE), this.putIx(rec.publicKey, k.publicKey, this.token(k.publicKey, 10n * U), 10n * U)], [rec, k]); }
}

type Path = (x: TrancheWorld, id: string) => void;
/** what Alice has at the end: the class value before and after the gain, and what her exit pays */
function round(id: string, before: Path) {
  const x = new TrancheWorld(); x.bob(); before(x, id);
  const b0 = x.books; check(`${id}.books-empty-before-the-first-deposit`, b0.jv === 0n && b0.jclaim === 0n && b0.sv === 0n && b0.claim === 0n, `jv ${b0.jv}, jclaim ${b0.jclaim}`);
  const j = x.send(BT.depositJunior(x.e, { owner: x.creator.publicKey, sourceToken: x.ctok, amount: 100n * U, imReceiptSigner: true }), [x.creator, x.im]); check(`${id}.junior-lands`, j.ok, `DepositJunior $100: ${j.code}`);
  const alice = Keypair.generate(), rec = Keypair.generate(); x.lamports(alice.publicKey, 1_000_000_000); const atok = x.token(alice.publicKey, 50n * U);
  const s = x.send([x.createIx(rec.publicKey, x.bt, BT.BT_REC_SIZE), BT.depositSenior(x.e, { receipt: rec.publicKey, freshReceipt: true, owner: alice.publicKey, sourceToken: atok, amount: 50n * U, minShares: 0n, minJunior: 0n })], [rec, alice]); check(`${id}.senior-lands`, s.ok, `DepositSenior $50: ${s.code}`);
  seen(x, `${id}.funded`); const c0 = x.books; check(`${id}.claim-is-the-junior-value`, c0.jclaim === c0.jv, `jclaim ${usd(c0.jclaim)}, jv ${usd(c0.jv)}`);
  x.donate(24, x.l.market.publicKey, 30n * U); x.must(x.sync()); const c1 = x.books;
  // the exit: request (its cap is the claim of now), wait, complete
  x.must(BT.requestExit(x.e, { receipt: rec.publicKey, owner: alice.publicKey, shares: BT.parseTrReceipt(x.data(rec.publicKey)).shares }), [alice]); x.wait(81);
  x.must(BT.completeExitUnsafe(x.e, { receipt: rec.publicKey, owner: alice.publicKey, destToken: atok }), [alice]);
  const r = { gain: c1.sv - c0.sv, junior: c1.jv - c0.jv, paid: x.balance(atok), cu: s.cu };
  console.log(`${id}: jclaim ${usd(c0.jclaim)} with jv ${usd(c0.jv)}; of the $30, seniors ${usd(r.gain)}, junior ${usd(r.junior)}; Alice put in $50 and her exit paid ${usd(r.paid)}; DepositSenior ${s.cu} CU`); return r;
}

const clockAccount = (slot: number) => { const data = Buffer.alloc(40); data.writeBigUInt64LE(BigInt(slot), 0); return { data, owner: PublicKey.default }; };
/** the client's view of the same accounts (`readTranche`), to be compared with what the program's `Sync` booked. The accounts are copied now, the view is read at the end */
const views: { id: string; jv: bigint; conn: any; cfg: PublicKey; prog: PublicKey }[] = [];
const seen = (x: TrancheWorld, id: string) => {
  const c = x.books, at = new Map([x.cfg.publicKey, c.pool, c.market, c.imReceipt, c.dex].map((k) => { const a = x.get(k); return [k.toBase58(), a && { data: Buffer.from(a.data), owner: a.owner }] as const; })), slot = Number(x.slot);
  const get = (k: PublicKey) => at.get(k.toBase58()) ?? null;
  views.push({ id, jv: c.jv, cfg: x.cfg.publicKey, prog: x.bt, conn: { getAccountInfo: async (k: PublicKey) => get(k), getMultipleAccountsInfo: async (ks: PublicKey[]) => ks.map((k) => (k.equals(SYSVAR_CLOCK_PUBKEY) ? clockAccount(slot) : get(k))), getSlot: async () => slot } });
};
const synced = (x: TrancheWorld, id: string, ixs: TransactionInstruction[], signers: Keypair[]) => { const s = x.send(ixs, signers); check(`${id}.sync-lands`, s.ok, `the transaction with Sync: ${s.code} (${s.bytes} bytes)`); seen(x, id); return s; };

/** 1: the creator's own deposit in the InsuranceModule, in the receipt that the tranche names */
const ownDeposit: Path = (x, id) => {
  const c = x.creator.publicKey, k = x.im.publicKey, money = x.balance(x.ctok);
  synced(x, id, [x.putIx(k, c, x.ctok, 400n * U), x.sync()], [x.im, x.creator]); console.log(`${id}: after Sync jv ${usd(x.books.jv)}, jclaim ${usd(x.books.jclaim)}`);
  x.wait(5); x.must([x.takeIx(k, c, x.ctok, C.parseModuleInsReceipt(x.data(k)).shares), x.closeIx(k, c)], [x.creator]);
  check(`${id}.receipt-gone`, x.get(k) === null, "the creator took the money out and closed the receipt"); check(`${id}.free`, money - x.balance(x.ctok) <= 2n, `it cost the creator ${money - x.balance(x.ctok)} atoms`);
  synced(x, `${id}.receipt-gone`, [x.sync()], []); x.must(x.receiptIx(), [x.im]);
};
/** 1b: the same in one transaction: nobody else can act between the deposit and the withdrawal */
const oneTransaction: Path = (x, id) => {
  const c = x.creator.publicKey, k = x.im.publicKey, amount = 400n * U, minted = (amount * x.poolShares) / x.of(x.l.market.publicKey, "buffer");
  synced(x, id, [x.putIx(k, c, x.ctok, amount), x.sync(), x.takeIx(k, c, x.ctok, minted), x.closeIx(k, c)], [x.im, x.creator]); console.log(`${id}: after it jv ${usd(x.books.jv)}, jclaim ${usd(x.books.jclaim)}`);
  check(`${id}.receipt-gone`, x.get(k) === null, "the receipt is closed at the end of the transaction"); x.must(x.receiptIx(), [x.im]);
};
/** 2: an account of another program at that key. The write of that program is modelled by setting the account's bytes and owner between two transactions. */
const otherProgram = (change: (b: Buffer, x: TrancheWorld) => void): Path => (x, id) => {
  const k = x.im.publicKey, b = Buffer.alloc(C.MODULE_INS_RECEIPT_SIZE); b.write("INSR", 0, "latin1"); b.writeBigUInt64LE(x.poolShares * 40n, 8); change(b, x);
  const forged = C.parseModuleInsReceipt(b); check(`${id}.forgery-parses`, forged.shares === x.poolShares * 40n, `a receipt of ${forged.shares} shares`);
  x.set(k, b, Keypair.generate().publicKey); synced(x, id, [x.sync()], []); console.log(`${id}: after Sync jv ${usd(x.books.jv)}, jclaim ${usd(x.books.jclaim)}`);
  x.set(k, Buffer.alloc(C.MODULE_INS_RECEIPT_SIZE), x.insurance);
};

/** 3: an account of the InsuranceModule that is too short to be a receipt: `Sync` reads nothing past its end */
const shortAccount: Path = (x, id) => {
  const k = x.im.publicKey; for (const size of [0, 4, 64]) { x.set(k, Buffer.alloc(size).fill("INSR", 0, Math.min(size, 4), "latin1"), x.insurance); synced(x, `${id}.${size}-bytes`, [x.sync()], []); }
  x.set(k, Buffer.alloc(C.MODULE_INS_RECEIPT_SIZE), x.insurance);
};

const control = round("control", () => {}); check("control.gain", control.gain > 20n * U && control.paid > 70n * U, `the seniors get 80% of the tranche's part of the gain: ${usd(control.gain)}`);
const cases: [string, Path][] = [["short-account", shortAccount], ["own-deposit", ownDeposit], ["one-transaction", oneTransaction], ["other-program", otherProgram(() => {})],
  ["other-program-that-names-the-tranche", otherProgram((b, x) => { x.l.pool.toBuffer().copy(b, 16); x.pda.toBuffer().copy(b, 48); })]];
for (const [id, p] of cases) { const r = round(id, p); check(`${id}.seniors-lose-nothing`, control.gain - r.gain <= 1000n && control.paid - r.paid <= 1000n, `gain ${usd(r.gain)}, exit ${usd(r.paid)}; control ${usd(control.gain)}, ${usd(control.paid)}`); }

/** $100 junior and $400 senior; three trades with fees, handed out by the Launcher. A stranger with `money` is in the pool for that one transaction */
function feeShare(money: bigint) {
  const x = new TrancheWorld(), m = x.l.market.publicKey, alice = Keypair.generate(), rec = Keypair.generate(), eve = Keypair.generate();
  x.must(BT.depositJunior(x.e, { owner: x.creator.publicKey, sourceToken: x.ctok, amount: 100n * U, imReceiptSigner: true }), [x.creator, x.im]);
  for (const k of [alice, eve]) x.lamports(k.publicKey, 1_000_000_000);
  x.must([x.createIx(rec.publicKey, x.bt, BT.BT_REC_SIZE), BT.depositSenior(x.e, { receipt: rec.publicKey, freshReceipt: true, owner: alice.publicKey, sourceToken: x.token(alice.publicKey, 400n * U), amount: 400n * U, minShares: 0n, minJunior: 0n })], [rec, alice]);
  const b0 = x.books, a = x.owner(100_000n * U), b = x.owner(100_000n * U), pay = x.payees(x.l), etok = x.token(eve.publicKey, money);
  for (let i = 0; i < 3; i++) {
    x.wait(1); x.price(x.l, 100_000_000n); x.trade(m, i % 2 ? b : a, i % 2 ? a : b, 100n * U); if (x.of(m, "rewardAccrued") === 0n) continue;
    if (money === 0n) { x.must(x.distributeIx(x.l, pay)); continue; }
    const k = Keypair.generate(), all = x.balance(etok), shares = (all * x.poolShares) / x.of(m, "buffer"); x.must(x.createIx(k.publicKey, x.insurance, C.MODULE_INS_RECEIPT_SIZE), [k]);
    x.must([x.putIx(k.publicKey, eve.publicKey, etok, all), x.distributeIx(x.l, pay), x.takeIx(k.publicKey, eve.publicKey, etok, shares)], [k, eve]);
  }
  x.must(x.sync()); return { seniors: x.books.sv - b0.sv, junior: x.books.jv - b0.jv, stranger: x.balance(etok) - money };
}
{ const quiet = feeShare(0n), taken = feeShare(5_000n * U), near = (v: bigint, want: number) => Math.abs(Number(v) / 1e6 - want) < 0.01;
  check("X12.fee-share-in-one-transaction", near(quiet.seniors, 64) && near(taken.seniors, 5.82) && near(taken.stranger, 72.73) && taken.junior >= 0n,
    `$80 of fees for the buffer: seniors ${usd(quiet.seniors)}; with a stranger's $5,000 in the pool for one transaction seniors ${usd(taken.seniors)}, stranger ${usd(taken.stranger)}`); }

(async () => { for (const v of views) {
  let t; try { t = await BT.readTranche(v.conn, v.cfg, v.prog); } catch (e) { check(`${v.id}.client-shows-what-the-program-booked`, false, `readTranche: ${(e as Error).message}`); continue; }
  const L = BT.settledOf(t.cfg, t.V);
  check(`${v.id}.client-shows-what-the-program-booked`, t.inSync && L.jv === v.jv && t.juniorKept === v.jv, `the client settles the junior to ${usd(L.jv)} and shows ${usd(t.juniorKept)}; the program booked ${usd(v.jv)}`);
}
console.log(`programs: ${Object.entries(new TrancheWorld().hashes).map(([n, h]) => `${n} ${h.slice(0, 8)}`).join(", ")}`);
finish("btranche-receipt");
})().catch((e) => { console.log(`FAIL btranche-receipt.fatal: ${e?.message ?? e}`); process.exit(1); });
