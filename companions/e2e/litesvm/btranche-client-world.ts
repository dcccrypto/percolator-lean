import path from "node:path";
import { Connection, Keypair, PublicKey, TransactionInstruction } from "@solana/web3.js";
import { LauncherWorld, type Launch } from "./launcherworld.js";
import { OURS_DIR, TOKEN, U } from "./world.js";
import * as LC from "../../client/launcher.js";
import * as BT from "../../client/btranche.js";
import * as C from "../../core2/index.js";

export const PARAMS: BT.TrParams = { seniorGainBps: 8000n, juniorMinBps: 2000n, exitDelay: 80n, exitMode: 0n, minDeposit: 1000n, exitWindow: 20n };
export const usd = (x: bigint) => `$${(Number(x) / 1e6).toFixed(6)}`;

export type Staker = { kp: Keypair; rec: Keypair; tok: PublicKey };
export class TrancheWorld extends LauncherWorld {
  bt = Keypair.generate().publicKey; cfg = Keypair.generate(); im = Keypair.generate(); l!: Launch; staging!: PublicKey; pda!: PublicKey; ctok!: PublicKey;
  constructor(readonly trp: BT.TrParams = PARAMS) {
    super({ init: false }); this.pool.cooldown = 0n; this.pool.delay = 0n;   // a tranche needs a pool without waiting times
    this.set(this.lcfg.publicKey, Buffer.alloc(LC.LAUNCHER_CFG_SIZE), this.launcher); this.set(this.registry.publicKey, Buffer.alloc(LC.FEED_REGISTRY_SIZE), this.launcher);
    this.must(this.initIx(), [this.lcfg, this.registry, this.admin]);
    const so = process.env.BT_ELF ?? path.join(OURS_DIR, "buffer_tranche.so"); this.program(this.bt, path.dirname(so), path.basename(so)); this.hashes["buffer_tranche.so"] = this.hashes[path.basename(so)];
    this.must(BT.initPins(this.bt, { authority: this.admin.publicKey, percProg: this.core, imProg: this.insurance, launcherProg: this.launcher }), [this.admin]);
    this.l = this.live(this.feed(1), 1); [this.pda] = BT.deriveTranchePda(this.bt, this.cfg.publicKey); this.staging = this.token(this.pda, 0n); this.ctok = this.token(this.creator.publicKey, 1_000_000n * U);
    this.must([this.createIx(this.cfg.publicKey, this.bt, BT.BT_CFG_SIZE), this.receiptIx(), BT.initTranche({ prog: this.bt, cfg: this.cfg.publicKey, percProg: this.core, imProg: this.insurance, pool: this.l.pool, market: this.l.market.publicKey, dex: this.dex, mint: this.mint,
      launcherProg: this.launcher, record: this.l.record.publicKey, juniorOwner: this.creator.publicKey, staging: this.staging, imReceipt: this.im.publicKey, tokenProgram: TOKEN, params: this.trp,
      verify: { launcherCfg: this.lcfg.publicKey, oracleCfg: this.l.oracleCfg.publicKey, legs: [this.l.src.key] } })], [this.cfg, this.im, this.creator]);
  }
  get creator() { return this.l.creator; }
  get e(): BT.TrEnv { return { prog: this.bt, cfg: this.cfg.publicKey, staging: this.staging, imReceipt: this.im.publicKey, pool: this.l.pool, dex: this.dex, market: this.l.market.publicKey, mint: this.mint, dexVault: this.vault, tokenProgram: TOKEN, imProg: this.insurance, percProg: this.core }; }
  get books() { return BT.parseTrCfg(this.data(this.cfg.publicKey)); }
  sync() { return BT.sync(this.e); }
  /** the account at the receipt's key, made (again) by its key holder */
  receiptIx() { return this.createIx(this.im.publicKey, this.insurance, C.MODULE_INS_RECEIPT_SIZE); }
  // the InsuranceModule used directly, by a wallet
  own(receipt: PublicKey, owner: PublicKey) { return { pool: this.l.pool, receipt, owner, dex: this.dex, market: this.l.market.publicKey, mint: this.mint, vault: this.vault, percolatorProgram: this.core }; }
  putIx(receipt: PublicKey, owner: PublicKey, sourceToken: PublicKey, amount: bigint) { return C.insDeposit(this.insurance, { ...this.own(receipt, owner), sourceToken, amount, minShares: 0n, freshReceipt: true }); }
  takeIx(receipt: PublicKey, owner: PublicKey, destToken: PublicKey, shares: bigint) { return C.insWithdraw(this.insurance, { ...this.own(receipt, owner), destToken, shares, minPayout: 1n, poolKind: 1 }); }
  closeIx(receipt: PublicKey, owner: PublicKey) { return C.insCloseReceipt(this.insurance, { receipt, owner }); }
  get poolShares() { return C.parseInsPool(this.data(this.l.pool)).totalShares; }
  /** another depositor of the pool, who has nothing to do with the tranche: $10 */
  bob() { const k = Keypair.generate(), rec = Keypair.generate(); this.lamports(k.publicKey, 1_000_000_000); this.must([this.createIx(rec.publicKey, this.insurance, C.MODULE_INS_RECEIPT_SIZE), this.putIx(rec.publicKey, k.publicKey, this.token(k.publicKey, 10n * U), 10n * U)], [rec, k]); }

  /** runs before the n-th RPC call of `conn` is answered: what lands between two reads */
  hook: ((n: number) => void) | null = null; calls = 0;
  /** a Connection that answers from this machine */
  conn = (() => { const one = (k: PublicKey) => { const a = this.get(k); return a ? { data: a.data, owner: a.owner, lamports: Number(a.lamports), executable: false, rentEpoch: 0 } : null; }, tick = () => { this.calls++; this.hook?.(this.calls); };
    return { getAccountInfo: async (k: PublicKey) => { tick(); return one(k); }, getMultipleAccountsInfo: async (ks: PublicKey[]) => { tick(); return ks.map(one); }, getSlot: async () => { tick(); return Number(this.slot); } } as unknown as Connection; })();
  get expect() { return { percProg: this.core, imProg: this.insurance, launcherProg: this.launcher }; }
  quote() { return BT.quoteStakerDeposit(this.conn, this.bt, this.cfg.publicKey, this.expect); }
  view() { return BT.readTranche(this.conn, this.cfg.publicKey, this.bt); }
  staker(money = 1_000_000n * U): Staker { const kp = Keypair.generate(); this.lamports(kp.publicKey, 10_000_000_000); return { kp, rec: Keypair.generate(), tok: this.token(kp.publicKey, money) }; }
  fresh_(s: Staker) { return this.get(s.rec.publicKey) === null; }
  /** the staker path of the SDK: the deposit as `stakerDeposit` builds it, with the account in front when it is new */
  stakerIxs(s: Staker, q: BT.StakerQuote, amount: bigint, o: { minShares?: bigint; slippageBps?: bigint } = {}) {
    const f = this.fresh_(s), d = BT.stakerDeposit(this.e, q, { receipt: s.rec.publicKey, freshReceipt: f, owner: s.kp.publicKey, sourceToken: s.tok, amount, ...o });
    return { d, ixs: [...(f ? [this.createIx(s.rec.publicKey, this.bt, BT.BT_REC_SIZE)] : []), d.ix], signers: f ? [s.rec, s.kp] : [s.kp] }; }
  rawSenior(s: Staker, amount: bigint, minShares = 0n, minJunior = 0n) { const f = this.fresh_(s);
    return this.send([...(f ? [this.createIx(s.rec.publicKey, this.bt, BT.BT_REC_SIZE)] : []), BT.depositSenior(this.e, { receipt: s.rec.publicKey, freshReceipt: f, owner: s.kp.publicKey, sourceToken: s.tok, amount, minShares, minJunior })], f ? [s.rec, s.kp] : [s.kp]); }
  junior(amount: bigint) { return this.send(BT.depositJunior(this.e, { owner: this.creator.publicKey, sourceToken: this.ctok, amount, imReceiptSigner: this.data(this.im.publicKey).readUInt32LE(0) === 0 }), [this.creator, this.im]); }
  receipt(s: Staker) { return BT.parseTrReceipt(this.data(s.rec.publicKey)); }
  request(s: Staker, shares = this.receipt(s).shares) { return this.send(BT.requestExit(this.e, { receipt: s.rec.publicKey, owner: s.kp.publicKey, shares }), [s.kp]); }
  /** Core charges `x` to the buffer: modelled by the bytes (the vault keeps the money, as after a real charge it is in another pot) */
  charge(x: bigint) { const m = this.l.market.publicKey; this.setMarket(m, { buffer: this.of(m, "buffer") - x, rewardAccrued: this.of(m, "rewardAccrued") + x }); }
  gain(x: bigint) { this.donate(24, this.l.market.publicKey, x); }
}
