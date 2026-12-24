/**
 * A local simnet with the rewritten Core and its modules, for the e2e suites of the add-ons (custody-rw-e2e.ts, btranche-rw-e2e.ts).
 * One surfpool process per suite, offline, with the live mainnet feature set; the programs are deployed through the simnet's cheat call with this
 * run's payer as upgrade authority. Core calls are the SDK's (`core2/`, copied in by run-rw.sh). Local only: no other network is contacted.
 */
import fs from "node:fs";
import { AddressLookupTableAccount, ComputeBudgetProgram, Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, TransactionMessage, VersionedTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, MINT_SIZE, ACCOUNT_SIZE, MintLayout, AccountLayout } from "@solana/spl-token";
import * as C from "../core2/index.js";

export { C };
export const RPC = process.env.SOLANA_RPC_URL ?? "";
if (!/^http:\/\/127\.0\.0\.1:\d+$/.test(RPC)) throw new Error("SOLANA_RPC_URL must be a local simnet (http://127.0.0.1:PORT)");
export const conn = new Connection(RPC, "confirmed");
export const payer = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(process.env.PAYER!, "utf8"))));
export const sleep = (ms: number) => new Promise((r) => setTimeout(r, ms));
export async function rpc(method: string, params: unknown[]): Promise<any> {
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) });
  const j: any = await r.json(); if (j.error) throw new Error(`${method}: ${JSON.stringify(j.error)}`); return j.result;
}

// ---------------------------------------------------------------- rows
type Row = { id: string; ok: boolean; detail: string };
export const rows: Row[] = [];
export function check(id: string, ok: boolean, detail: string) { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); }
export function finish(name: string): never {
  const bad = rows.filter((r) => !r.ok), dup = rows.map((r) => r.id).filter((x, i, a) => a.indexOf(x) !== i);
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ name, rows }, null, 1));
  console.log(`${name}: ${rows.length - bad.length} of ${rows.length} rows ok${bad.length ? `; FAILED: ${bad.map((r) => r.id).join(", ")}` : ""}${dup.length ? `; DUPLICATE IDS ${dup.join(", ")}` : ""}`);
  process.exit(bad.length || dup.length ? 1 : 0);
}

// ---------------------------------------------------------------- transactions
/** a custom code, or the runtime's own error name, and the index of the instruction that failed */
export type Outcome = { ok: true; sig: string; cu: number } | { ok: false; ix: number; code: number | string; logs: string[] };
let nonce = 0;
/** the compute limit differs in every transaction, so that sending the same call twice is two transactions and not one */
const limit = () => ComputeBudgetProgram.setComputeUnitLimit({ units: 1_399_999 - (nonce++ % 100_000) });
export async function run(ixs: TransactionInstruction[], signers: Keypair[] = [], feePayer: Keypair = payer): Promise<Outcome> {
  const tx = new Transaction().add(limit(), ...ixs);
  return runTx(tx, signers, feePayer, 1);
}
/** `skip`: instructions before the first one that counts as index 0 */
export async function runTx(tx: Transaction, signers: Keypair[], feePayer: Keypair = payer, skip = 0): Promise<Outcome> {
  tx.feePayer = feePayer.publicKey; tx.recentBlockhash = (await conn.getLatestBlockhash("confirmed")).blockhash;
  const all = [feePayer, ...signers].filter((k, i, a) => a.findIndex((x) => x.publicKey.equals(k.publicKey)) === i);
  tx.sign(...all);
  return landed(await conn.sendRawTransaction(tx.serialize(), { skipPreflight: true }), skip);
}
async function landed(sig: string, skip: number): Promise<Outcome> {
  for (let i = 0; i < 400; i++) {
    const t = await conn.getTransaction(sig, { commitment: "confirmed", maxSupportedTransactionVersion: 0 });
    if (t?.meta) {
      if (!t.meta.err) return { ok: true, sig, cu: t.meta.computeUnitsConsumed ?? 0 };
      const e: any = t.meta.err, ie = e.InstructionError;
      return ie ? { ok: false, ix: ie[0] - skip, code: typeof ie[1] === "string" ? ie[1] : ie[1].Custom ?? JSON.stringify(ie[1]), logs: t.meta.logMessages ?? [] }
        : { ok: false, ix: -1, code: typeof e === "string" ? e : JSON.stringify(e), logs: t.meta.logMessages ?? [] };
    }
    await sleep(25);
  }
  throw new Error(`transaction ${sig} not seen`);
}
/** the same with a lookup table (written into the simnet) for every account that does not sign: for calls with many markets */
export async function runWide(ixs: TransactionInstruction[], signers: Keypair[]): Promise<Outcome> {
  const all = [payer, ...signers], keys = [...new Set(ixs.flatMap((ix) => ix.keys.filter((k) => !k.isSigner).map((k) => k.pubkey.toBase58())))]
    .filter((k) => !all.some((s) => s.publicKey.toBase58() === k)).map((k) => new PublicKey(k));
  const head = Buffer.alloc(56); head.writeUInt32LE(1, 0); head.writeBigUInt64LE(2n ** 64n - 1n, 4); head[21] = 1; payer.publicKey.toBuffer().copy(head, 22);
  const table = Keypair.generate().publicKey, tdata = Buffer.concat([head, ...keys.map((k) => k.toBuffer())]);
  await setAccount(table, { data: tdata, owner: new PublicKey("AddressLookupTab1e1111111111111111111111111") });
  const msg = new TransactionMessage({ payerKey: payer.publicKey, recentBlockhash: (await conn.getLatestBlockhash("confirmed")).blockhash,
    instructions: [limit(), ...ixs] })
    .compileToV0Message([new AddressLookupTableAccount({ key: table, state: AddressLookupTableAccount.deserialize(tdata) })]);
  const tx = new VersionedTransaction(msg); tx.sign(all.filter((k, i, a) => a.findIndex((x) => x.publicKey.equals(k.publicKey)) === i));
  return landed(await conn.sendRawTransaction(tx.serialize(), { skipPreflight: true }), 1);
}
export const say = (o: Outcome) => (o.ok ? `landed (${o.cu} CU)` : `refused at instruction ${o.ix} with ${o.code}`);
/** must land (test setup) */
export async function send(ixs: TransactionInstruction[], signers: Keypair[] = [], feePayer: Keypair = payer) {
  const o = await run(ixs, signers, feePayer);
  if (!o.ok) throw new Error(`setup transaction ${say(o)}\n${o.logs.slice(-25).join("\n")}`);
  return o;
}
/** must be refused with `code`, by the instruction at `ix` (default: the last) */
export async function refused(id: string, ixs: TransactionInstruction[], signers: Keypair[], code: number | string, why: string, ix = ixs.length - 1) {
  const o = await run(ixs, signers);
  check(id, !o.ok && o.code === code && o.ix === ix, `${why}: ${say(o)} (want ${code} at ${ix})`);
}
export async function lands(id: string, ixs: TransactionInstruction[], signers: Keypair[], why: string): Promise<boolean> {
  const o = await run(ixs, signers);
  check(id, o.ok, `${why}: ${say(o)}${o.ok ? "" : "\n" + o.logs.slice(-12).join("\n")}`); return o.ok;
}

// ---------------------------------------------------------------- accounts
export const data = async (k: PublicKey): Promise<Buffer> => { const a = await conn.getAccountInfo(k, "confirmed"); if (!a) throw new Error(`no account ${k.toBase58()}`); return Buffer.from(a.data); };
export const lamports = async (k: PublicKey) => BigInt(await conn.getBalance(k, "confirmed"));
export const setAccount = (k: PublicKey, a: { data: Buffer; owner: PublicKey; lamports?: number; executable?: boolean }) =>
  rpc("surfnet_setAccount", [k.toBase58(), { lamports: a.lamports ?? C.rentExempt(a.data.length), data: a.data.toString("hex"), owner: a.owner.toBase58(), executable: a.executable ?? false }]);
const LOADER = new PublicKey("BPFLoaderUpgradeab1e11111111111111111111111");
/** an upgradeable program with these bytes and `payer` as its upgrade authority */
export async function deploy(file: string, id: PublicKey = Keypair.generate().publicKey): Promise<PublicKey> {
  const elf = fs.readFileSync(file), pd = PublicKey.findProgramAddressSync([id.toBuffer()], LOADER)[0];
  const head = Buffer.alloc(45); head.writeUInt32LE(3, 0); head.writeBigUInt64LE(0n, 4); head[12] = 1; payer.publicKey.toBuffer().copy(head, 13);
  const prog = Buffer.alloc(36); prog.writeUInt32LE(2, 0); pd.toBuffer().copy(prog, 4);
  await setAccount(pd, { data: Buffer.concat([head, elf]), owner: LOADER });
  await setAccount(id, { data: prog, owner: LOADER, executable: true });
  return id;
}
export const rent = (n: number) => C.rentExempt(n);
export function fresh(owner: PublicKey, size: number) {
  const kp = Keypair.generate();
  return { kp, key: kp.publicKey, ix: SystemProgram.createAccount({ fromPubkey: payer.publicKey, newAccountPubkey: kp.publicKey, lamports: rent(size), space: size, programId: owner }) };
}
export const fund = (k: PublicKey, l = 1_000_000_000) => send([SystemProgram.transfer({ fromPubkey: payer.publicKey, toPubkey: k, lamports: l })]);
export async function wallet() { const k = Keypair.generate(); await fund(k.publicKey); return k; }

// ---------------------------------------------------------------- tokens (written straight into the simnet)
export async function newMint(authority: PublicKey, supply = 10n ** 15n, freeze: PublicKey | null = null) {
  const k = Keypair.generate().publicKey, b = Buffer.alloc(MINT_SIZE);
  MintLayout.encode({ mintAuthorityOption: 1, mintAuthority: authority, supply, decimals: 6, isInitialized: true, freezeAuthorityOption: freeze ? 1 : 0, freezeAuthority: freeze ?? PublicKey.default }, b);
  await setAccount(k, { data: b, owner: TOKEN_PROGRAM_ID }); return k;
}
export async function tokenAccount(mint: PublicKey, owner: PublicKey, amount = 0n) {
  const k = Keypair.generate().publicKey, b = Buffer.alloc(ACCOUNT_SIZE);
  AccountLayout.encode({ mint, owner, amount, delegateOption: 0, delegate: PublicKey.default, state: 1, isNativeOption: 0, isNative: 0n, delegatedAmount: 0n, closeAuthorityOption: 0, closeAuthority: PublicKey.default }, b);
  await setAccount(k, { data: b, owner: TOKEN_PROGRAM_ID }); return k;
}
export const balance = async (k: PublicKey) => (await data(k)).readBigUInt64LE(64);

// ---------------------------------------------------------------- time
export const slotNow = async () => (await data(new PublicKey("SysvarC1ock11111111111111111111111111111111"))).readBigUInt64LE(0);
export const unixNow = async () => (await data(new PublicKey("SysvarC1ock11111111111111111111111111111111"))).readBigInt64LE(32);
/** the simnet's clock at `slot` or later */
export async function goTo(slot: bigint) {
  const now = await slotNow();
  if (now < slot) { if (slot - now > 8n) await rpc("surfnet_timeTravel", [{ absoluteSlot: Number(slot) }]); while ((await slotNow()) < slot) await sleep(40); }
  return slotNow();
}
export const skip = async (n: bigint) => goTo((await slotNow()) + n);

// ---------------------------------------------------------------- a Core world
export interface Trader { kp: Keypair; tok: PublicKey; pfl: PublicKey }
export class World {
  constructor(public core: PublicKey, public mint: PublicKey, public dex: PublicKey, public vault: PublicKey) {}
  markets: { key: PublicKey; oracle: Keypair; price: bigint }[] = [];
  static async make(core: PublicKey, mint?: PublicKey, allowFreeze = false): Promise<World> {
    const m = mint ?? (await newMint(payer.publicKey)), dex = Keypair.generate();
    await send(C.createDexIxs(core, { dex: dex.publicKey, payer: payer.publicKey, mint: m, allowFreeze }), [dex]);
    return new World(core, m, dex.publicKey, C.deriveDexVault(core, dex.publicKey)[0]);
  }
  get V() { return { dex: this.dex, mint: this.mint, vault: this.vault }; }
  terms(o: Partial<C.MarketTerms> = {}): C.MarketTerms {
    return { imBps: 1_000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 0n, maxMoveBps: 75n, maxOi: 10_000_000_000n, maxStaleness: 5_000n, minMm: 1_000n, fundingCfg: 0n, maxFrontBps: 0n,
      rewardRecipient: payer.publicKey, insuranceAuth: payer.publicKey, bufferAuth: null, rentTo: payer.publicKey, ...o };
  }
  async market(o: Partial<C.MarketTerms> & { price?: bigint; oracle?: Keypair; oracleAuth?: PublicKey; key?: Keypair; buffer?: bigint } = {}) {
    const key = o.key ?? Keypair.generate(), oracle = o.oracle ?? Keypair.generate(), { price = 100_000_000n, buffer = 1_000_000_000n } = o;
    const t: any = this.terms(); for (const k of Object.keys(t)) if ((o as any)[k] !== undefined) t[k] = (o as any)[k];
    await send(C.createMarketIxs(this.core, { dex: this.dex, payer: payer.publicKey, market: key.publicKey, mint: this.mint, oracleAuth: o.oracleAuth ?? oracle.publicKey, terms: t }), [key]);
    // the first price comes at the earliest in the slot after the market was made
    if (!o.oracleAuth) { await goTo(C.parseMarket(await data(key.publicKey)).lastOracleSlot + 1n); await send([C.updateOracle(this.core, { market: key.publicKey, oracle: oracle.publicKey, price })], [oracle]); }
    if (buffer > 0n) await this.addBuffer(key.publicKey, buffer);
    const m = { key: key.publicKey, oracle, price }; this.markets.push(m); return m;
  }
  async addBuffer(market: PublicKey, amount: bigint) {
    const src = await tokenAccount(this.mint, payer.publicKey, amount);
    await send([C.depositBuffer(this.core, { ...this.V, market, depositor: payer.publicKey, sourceToken: src, amount })]);
  }
  /** move the price there in the steps that the market allows; each step in its own slot */
  async price(m: { key: PublicKey; oracle: Keypair; price: bigint }, target: bigint) {
    for (let i = 0; i < 400; i++) {
      const s = C.parseMarket(await data(m.key)); m.price = s.markPrice;
      if (s.markPrice === target) return s;
      const most = (s.markPrice * s.maxMoveBps) / 10_000n / 2n;   // half a step: good in the next slot too
      const d = target - s.markPrice, step = d > most ? most : d < -most ? -most : d;
      await goTo(s.lastOracleSlot + 2n);
      await send([C.updateOracle(this.core, { market: m.key, oracle: m.oracle.publicKey, price: s.markPrice + step })], [m.oracle]);
    }
    throw new Error("price not reached");
  }
  async touch(m: { key: PublicKey; oracle: Keypair }) { const s = C.parseMarket(await data(m.key)); await goTo(s.lastOracleSlot + 1n); await send([C.updateOracle(this.core, { market: m.key, oracle: m.oracle.publicKey, price: s.markPrice })], [m.oracle]); }
  deposit(pfl: PublicKey, by: PublicKey, src: PublicKey, amount: bigint) { return C.depositCollateral(this.core, { ...this.V, portfolio: pfl, depositor: by, sourceToken: src, amount }); }
  async trader(money: bigint, kp?: Keypair): Promise<Trader> {
    const k = kp ?? (await wallet()), tok = await tokenAccount(this.mint, k.publicKey, money * 2n), pfl = Keypair.generate();
    await send([...C.createPortfolioIxs(this.core, { dex: this.dex, portfolio: pfl.publicKey, owner: k.publicKey, payer: payer.publicKey }), ...(money > 0n ? [this.deposit(pfl.publicKey, k.publicKey, tok, money)] : [])], [pfl, k]);
    return { kp: k, tok, pfl: pfl.publicKey };
  }
  portfolio = async (k: PublicKey) => C.parsePortfolio(await data(k));
  read = async (k: PublicKey) => C.parseMarket(await data(k));
  async refresh(pfl: PublicKey) { const p = await this.portfolio(pfl); return C.refreshPortfolio(this.core, { dex: this.dex, portfolio: pfl, markets: C.marketsOf(p).map((m) => m.market) }); }
  /** one order per market that is traded or held by either side, in the order Core wants */
  async orders(pfls: PublicKey[], traded: { market: PublicKey; qty: bigint; price?: bigint; buyerOnlyReduces?: boolean; sellerOnlyReduces?: boolean }[]): Promise<C.TradeOrder[]> {
    const ps = await Promise.all(pfls.map(this.portfolio));
    const extra = await Promise.all(traded.map(async (t) => ({ market: t.market, marketId: (await this.read(t.market)).marketId })));
    return C.passedMarkets(ps, extra).map((m) => traded.find((t) => t.market.equals(m.market)) ?? { market: m.market, qty: 0n });
  }
  /** every coin in the vault is somewhere in the books */
  async books(pfls: PublicKey[]): Promise<{ vault: bigint; sum: bigint }> {
    let sum = 0n;
    for (const p of pfls) { const a = await conn.getAccountInfo(p, "confirmed"); if (a && a.data.length === C.PORTFOLIO_SIZE) { const x = C.parsePortfolio(a.data); sum += x.capital + x.totalLockedMm; } }
    for (const m of this.markets) { const a = await conn.getAccountInfo(m.key, "confirmed"); if (a && a.data.length === C.MARKET_SIZE) { const x = C.parseMarket(a.data); sum += x.realizedPool + x.insurance + x.buffer + x.rewardAccrued; } }
    return { vault: await balance(this.vault), sum };
  }
}
