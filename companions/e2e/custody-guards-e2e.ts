/**
 * Guard perturbation suite (checklist item 4, program side). One world as in custody-e2e.ts; for each custody op a valid
 * instruction, then systematic perturbations of it: signer / writable flag cleared, account replaced (fresh key, custody-owned
 * wrong size, same owner zeroed, same owner other size, same bytes under another owner, a peer account of the same role,
 * synthetic same-owner copies), account made a duplicate of each other position, data cut / extended / byte-flipped, account
 * count changed. Each perturbation is simulated (no state change) and its outcome class (ok, or the error object and the
 * program that raised it) is compared with e2e/custody-guards-golden.json, recorded on the certified ELF.
 * Env: as custody-e2e.ts, plus EXTRA_PROGRAMS="mirror=build/cpi_mirror.so" (e2e/mirror/build.sh; the same-bytes wrapper). GUARDS_RECORD=1 writes the golden file. GUARDS_MUTANTS=<tsv: name, ELF path> upgrades the custody
 * programs in place to each listed ELF after the base pass, runs the same perturbations and appends a row per ELF to GUARDS_TSV.
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { execFileSync } from "node:child_process";
import {
  Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction, VersionedTransaction,
  AccountMeta, SYSVAR_INSTRUCTIONS_PUBKEY, SYSVAR_CLOCK_PUBKEY,
} from "@solana/web3.js";
import {
  TOKEN_PROGRAM_ID, MINT_SIZE, ACCOUNT_SIZE, createAccount as createTokAccount, mintTo, createInitializeMint2Instruction,
  createInitializeAccount3Instruction, createMint, createApproveInstruction, createSetAuthorityInstruction, AuthorityType,
} from "@solana/spl-token";
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, refreshLeg, initDex, updateOracle } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { oracleAmmTradeFresh } from "../../work/percolator-cli-local/src/lean/refresh.js";
import { parseMarket } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE, DEX_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import * as custody from "../client/custody.js";
import { CUSTODY_REC_SIZE, deriveCustodyPda, deriveCfgPda, deriveProgramData, Holder } from "../client/custody.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const VAULTPROG = new PublicKey(mani.percolatorVault);
const CP = new PublicKey(process.env.CUSTODY_ID!);
const SO = process.env.CUSTODY_SO!;
const [VAULT] = deriveDexVault(P, DEX);
const V = { dex: DEX, mint: MINT, vault: VAULT };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const GOLDEN = process.env.GUARDS_GOLDEN ?? `${process.cwd()}/custody-guards-golden.json`;
const MIRROR = new PublicKey(process.env.MIRROR_ID ?? (() => { throw new Error("MIRROR_ID unset: run with EXTRA_PROGRAMS=\"mirror=<build/cpi_mirror.so>\" (e2e/mirror/build.sh)"); })());
const CERTIFIED = "52588f108716d20681d8519ba2d5cc5c64e572ab9aa06557dccf444bf9582908";

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
async function send(ixs: TransactionInstruction[], signers: Keypair[] = []) {
  return sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
}
async function rpc(method: string, params: any[]) {
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) });
  const j = await r.json(); if (j.error) throw new Error(`${method}: ${JSON.stringify(j.error)}`); return j.result;
}
const rentCache = new Map<number, number>();
const rentFor = async (n: number) => { if (!rentCache.has(n)) rentCache.set(n, await conn.getMinimumBalanceForRentExemption(n)); return rentCache.get(n)!; };
async function newAcct(owner: PublicKey, size: number) {
  const kp = Keypair.generate();
  return { kp, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await rentFor(size), space: size, programId: owner }) };
}
const sha = (b: Buffer) => crypto.createHash("sha256").update(b).digest("hex");

// ---------------- keys we hold (a perturbed instruction marks a key as a signer here and nowhere else)
const held = new Map<string, Keypair>();
const hold = (...ks: Keypair[]) => { for (const k of ks) held.set(k.publicKey.toBase58(), k); };
const isHeld = (k: PublicKey) => held.has(k.toBase58());
/** a key pair whose address is put in place with surfnet_setAccount (owner, data); null data = left absent */
async function setAcct(owner: PublicKey, data: Buffer, kp = Keypair.generate()) {
  hold(kp);
  await rpc("surfnet_setAccount", [kp.publicKey.toBase58(), { lamports: await rentFor(data.length), data: data.toString("hex"), owner: owner.toBase58(), executable: false }]);
  return kp.publicKey;
}
async function setAcctAt(key: PublicKey, owner: PublicKey, data: Buffer) {
  await rpc("surfnet_setAccount", [key.toBase58(), { lamports: await rentFor(data.length), data: data.toString("hex"), owner: owner.toBase58(), executable: false }]);
  return key;
}
const fresh = () => { const k = Keypair.generate(); hold(k); return k.publicKey; };

// ---------------- outcome classes
const ATTACKER = Keypair.generate().publicKey;   // owner of attacker-written accounts (a program id that is not deployed)
let roleOf: Map<string, string> = new Map();
const scrubKeys = (s: string) => s.replace(/[1-9A-HJ-NP-Za-km-z]{32,44}/g, "<key>").replace(/\s+/g, " ").slice(0, 160);
function classOf(r: { err: any; logs: string[] | null }, preLen: number): string {
  if (!r.err) return "ok";
  let e = r.err;
  if (e && typeof e === "object" && Array.isArray(e.InstructionError)) {
    const idx = e.InstructionError[0] - preLen;
    e = { InstructionError: [idx === 0 ? "ix" : idx < 0 ? `pre${idx}` : `post${idx}`, e.InstructionError[1]] };
  }
  let via = "";
  for (const l of r.logs ?? []) { const m = /^Program (\S+) failed/.exec(l); if (m) { via = roleOf.get(m[1]) ?? "other"; break; } }
  return JSON.stringify(e) + (via ? ` via ${via}` : "");
}

type InPlace = { key: PublicKey; owner: PublicKey; data: Buffer };   // the real account at its real address is rewritten for one simulation, then restored
type Pert = { id: string; pre: TransactionInstruction[]; ix: TransactionInstruction; post?: TransactionInstruction[]; refuse?: boolean; inplace?: InPlace; lazy?: () => Promise<TransactionInstruction>; expect?: "ok" | "997" };
/** in-place variants of the real account at position `idx` of `b.ix`: another owner, 8 B longer / shorter, and (offsets < flipTo) one byte flipped */
async function inplaceCases(b: Base, idx: number, tag: string, flipTo: number): Promise<Pert[]> {
  const key = b.ix.keys[idx].pubkey; const info = (await conn.getAccountInfo(key, "confirmed"))!; const d = Buffer.from(info.data);
  const mk = (id: string, owner: PublicKey, data: Buffer): Pert => ({ id: `ip-${tag}-${id}`, pre: b.pre, ix: b.ix, inplace: { key, owner, data } });
  const out = [mk("owner", ATTACKER, d), mk("size+8", info.owner, Buffer.concat([d, Buffer.alloc(8)])), mk("size-8", info.owner, d.subarray(0, d.length - 8))];
  for (let o = 0; o < Math.min(flipTo, d.length); o++) { const x = Buffer.from(d); x[o] ^= 0xff; out.push(mk(`flip${o}`, info.owner, x)); }
  return out;
}
async function simInPlace(p: Pert): Promise<string> {
  const ip = p.inplace!; const orig = (await conn.getAccountInfo(ip.key, "confirmed"))!;
  const put = (owner: PublicKey, data: Buffer, lamports: number) => rpc("surfnet_setAccount", [ip.key.toBase58(), { lamports, data: data.toString("hex"), owner: owner.toBase58(), executable: orig.executable }]);
  const lam = Math.max(orig.lamports, await rentFor(ip.data.length));
  await put(ip.owner, ip.data, lam);
  try { return await simulate(p.lazy ? { ...p, ix: await p.lazy() } : p); } finally { await put(orig.owner, Buffer.from(orig.data), orig.lamports); }
}
let PAYER: Keypair;
async function simulate(p: Pert): Promise<string> {
  const tx = new Transaction(); tx.feePayer = PAYER.publicKey; tx.recentBlockhash = PublicKey.default.toBase58();
  tx.add(...p.pre, p.ix, ...(p.post ?? []));
  let vt: VersionedTransaction;
  try { vt = new VersionedTransaction(tx.compileMessage()); } catch (e: any) { return `build: ${scrubKeys(String(e?.message ?? e))}`; }
  try { if (vt.serialize().length > 1232) return "build: transaction over 1232 B"; } catch (e: any) { return `build: ${scrubKeys(String(e?.message ?? e))}`; }
  for (let t = 0; ; t++) {
    try {
      const r = await conn.simulateTransaction(vt, { sigVerify: false, replaceRecentBlockhash: true, commitment: "confirmed" });
      return classOf(r.value as any, p.pre.length);
    } catch (e: any) {
      const m = scrubKeys(String(e?.message ?? e));
      if (t < 2 && /fetch failed|ECONNRESET|socket|timeout/i.test(m)) { await new Promise((r) => setTimeout(r, 500)); continue; }
      return `rpc: ${m}`;
    }
  }
}
async function pool<T, R>(xs: T[], n: number, f: (x: T) => Promise<R>): Promise<R[]> {
  const out: R[] = new Array(xs.length); let i = 0;
  await Promise.all(Array.from({ length: n }, async () => { while (i < xs.length) { const k = i++; out[k] = await f(xs[k]); } }));
  return out;
}

// ---------------- forms: a valid instruction with named account roles, and how to perturb it
type Base = { pre: TransactionInstruction[]; ix: TransactionInstruction };
type Form = {
  name: string; roles: string[]; build: () => Promise<Base>;
  minData: number; dataLens: number[]; minAccts: number; countLens?: number[];
  peers: Record<string, PublicKey>; extras?: (b: Base) => Promise<Pert[]> | Pert[];
};
const withKeys = (ix: TransactionInstruction, keys: AccountMeta[], data: Buffer = ix.data) =>
  new TransactionInstruction({ programId: ix.programId, keys: keys.map((m) => ({ ...m, isSigner: m.isSigner && isHeld(m.pubkey) })), data });
const repl = (keys: AccountMeta[], i: number, m: AccountMeta) => keys.map((x, j) => (j === i ? m : x));

/** replacement accounts per (form, position), made once per run (they persist across ELF upgrades) */
const altCache = new Map<string, [string, PublicKey][]>();
async function altsFor(form: Form, i: number, m: AccountMeta, role: string): Promise<[string, PublicKey][]> {
  const key = `${form.name}.${i}`;
  if (altCache.has(key)) return altCache.get(key)!;
  const info = await conn.getAccountInfo(m.pubkey, "confirmed");
  const out: [string, PublicKey][] = [["fresh", fresh()], ["cust100", await setAcct(CP, Buffer.alloc(100))]];
  const peer = form.peers[role]; if (peer) out.push(["peer", peer]);
  if (!info) {                                    // absent: a system-owned account with data, and an empty account of another owner
    out.push(["size+8", await setAcct(SystemProgram.programId, Buffer.alloc(8))], ["owner-swap", await setAcct(ATTACKER, Buffer.alloc(0))]);
  }
  if (info && !info.executable && !m.pubkey.equals(SYSVAR_INSTRUCTIONS_PUBKEY)) {
    const d = Buffer.from(info.data), n = d.length;
    if (n > 0 && !d.every((x) => x === 0)) out.push(["zeroed", await setAcct(info.owner, Buffer.alloc(n))]);
    out.push(["size+8", await setAcct(info.owner, Buffer.alloc(n + 8))]);
    if (n === 0 && role === "matcherCtx") out.push(["owner-swap", await setAcct(ATTACKER, Buffer.alloc(0))]);  // #392: the matcherCtx base form is now an existing empty account, so keep its former absent-branch variant (an empty account of another owner)
    if (n > 0) {
      out.push(["owner-swap", await setAcct(ATTACKER, d)]);
      out.push(["syn-copy", await setAcct(info.owner, d)]);
      out.push(["syn-size+8", await setAcct(info.owner, Buffer.concat([d, Buffer.alloc(8)]))]);
      if (n > 8) out.push(["syn-size-8", await setAcct(info.owner, d.subarray(0, n - 8))]);
    }
  }
  altCache.set(key, out);
  return out;
}
/** byte flips: a same-owner copy of the account at a fresh key with byte `off` xor 0xFF, for each offset of a small account (all of it up to
 *  200 B, else the first 128 B). Where the guard under test is not shadowed by an address check the refusal code changes with the guard. */
const flipCache = new Map<string, [string, PublicKey][]>();
async function flipsFor(form: Form, i: number, m: AccountMeta): Promise<[string, PublicKey][]> {
  const key = `${form.name}.${i}`;
  if (flipCache.has(key)) return flipCache.get(key)!;
  const out: [string, PublicKey][] = [];
  const info = await conn.getAccountInfo(m.pubkey, "confirmed");
  if (info && !info.executable && !m.pubkey.equals(SYSVAR_INSTRUCTIONS_PUBKEY) && info.data.length > 0) {
    const d = Buffer.from(info.data); const lim = d.length <= 200 ? d.length : 128;
    const offs = Array.from({ length: lim }, (_, o) => o);
    const keys = await pool(offs, 16, async (o) => { const x = Buffer.from(d); x[o] ^= 0xff; return setAcct(info.owner, x); });
    offs.forEach((o, j) => out.push([`flip${o}`, keys[j]]));
  }
  flipCache.set(key, out);
  return out;
}
const padCache = new Map<string, PublicKey[]>();
const pads = (name: string, k: number) => { const c = padCache.get(name) ?? []; while (c.length < k) c.push(fresh()); padCache.set(name, c); return c.slice(0, k); };

async function perturb(form: Form, b: Base): Promise<Pert[]> {
  const out: Pert[] = []; const k = b.ix.keys; const d = b.ix.data;
  const add = (id: string, ix: TransactionInstruction, o: { pre?: TransactionInstruction[]; post?: TransactionInstruction[]; refuse?: boolean } = {}) =>
    out.push({ id: `GD.${form.name}.${id}`, pre: o.pre ?? b.pre, ix, post: o.post, refuse: o.refuse });
  add("valid", b.ix);
  for (let i = 0; i < k.length; i++) {
    const m = k[i]; const role = form.roles[i] ?? `trail${i - form.roles.length}`; const p = `a${i}-${role}`;
    if (m.isSigner) add(`${p}.signer-cleared`, withKeys(b.ix, repl(k, i, { ...m, isSigner: false })), { refuse: true });
    // a key that is writable in another instruction of the transaction stays writable: that id is tagged "shared"
    const wShared = b.pre.some((x) => x.keys.some((y) => y.isWritable && y.pubkey.equals(m.pubkey)));
    if (m.isWritable) add(`${p}.writable-cleared${wShared ? "-shared" : ""}`, withKeys(b.ix, repl(k, i, { ...m, isWritable: false })));
    for (const [tag, key] of await altsFor(form, i, m, role)) add(`${p}.${tag}`, withKeys(b.ix, repl(k, i, { ...m, pubkey: key })));
    for (const [tag, key] of await flipsFor(form, i, m)) add(`${p}.${tag}`, withKeys(b.ix, repl(k, i, { ...m, pubkey: key })));
    for (let j = 0; j < k.length; j++) if (j !== i && !k[j].pubkey.equals(m.pubkey))
      add(`${p}.dup-of-a${j}`, withKeys(b.ix, repl(k, i, { ...m, pubkey: k[j].pubkey })), { refuse: true });
  }
  // data: cut, extended, each byte after the opcode with its low bit flipped
  const lens = new Set<number>([0, d.length - 1, d.length + 1, ...form.dataLens]);
  for (const L of [...lens].sort((x, y) => x - y)) {
    if (L < 0 || L === d.length) continue;
    const nd = L < d.length ? Buffer.from(d.subarray(0, L)) : Buffer.concat([d, Buffer.alloc(L - d.length)]);
    add(`data.len${L}`, withKeys(b.ix, k, nd), { refuse: L < form.minData });
  }
  for (let j = 1; j < d.length; j++) { const nd = Buffer.from(d); nd[j] ^= 1; add(`data.b${j}x1`, withKeys(b.ix, k, nd)); }
  // account count
  add(`accts.n${k.length - 1}`, withKeys(b.ix, k.slice(0, -1)));
  if (form.minAccts - 1 < k.length - 1) add(`accts.n${form.minAccts - 1}`, withKeys(b.ix, k.slice(0, form.minAccts - 1)));
  add(`accts.n${k.length + 1}`, withKeys(b.ix, [...k, { pubkey: pads(form.name, 1)[0], isSigner: false, isWritable: false }]));
  for (const N of form.countLens ?? []) {
    if (N <= k.length + 1) continue;
    const extra = pads(form.name, N - k.length).map((pubkey) => ({ pubkey, isSigner: false, isWritable: false }));
    add(`accts.n${N}`, withKeys(b.ix, [...k, ...extra]), { pre: N > 26 ? [] : b.pre });
  }
  if (form.extras) for (const x of await form.extras(b)) out.push({ ...x, id: `GD.${form.name}.x.${x.id}` });
  return out;
}

async function main() {
  console.log(`custody guards e2e: RPC ${RPC} core ${P.toBase58()} custody ${CP.toBase58()}`);
  const elfSha = sha(fs.readFileSync(SO));
  const RECORD = process.env.GUARDS_RECORD === "1";
  if (RECORD && elfSha !== CERTIFIED) throw new Error(`GUARDS_RECORD on ELF ${elfSha.slice(0, 16)}, not the certified ELF`);

  // ---------------- keys and funds
  PAYER = Keypair.generate();
  const alice = Keypair.generate(), bob = Keypair.generate(), carol = Keypair.generate(), eve = Keypair.generate(), oracle = Keypair.generate(), sink = Keypair.generate();
  hold(PAYER, funder, alice, bob, carol, eve, oracle);
  await send([PAYER, alice, bob, carol, eve, oracle].map((k) => SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: k.publicKey, lamports: k === PAYER ? 50_000_000_000 : 2_000_000_000 })));

  // ---------------- a second custody program (same ELF) whose config stays uninitialised: the InitConfig form runs on it
  const cp2Kp = Keypair.generate(); const cp2Path = `${process.env.KEYS}/custody2-program.json`;
  fs.writeFileSync(cp2Path, JSON.stringify(Array.from(cp2Kp.secretKey)));
  const deploy = (so: string, idPath: string) => execFileSync(process.env.SOLANA_CLI!, ["program", "deploy", so, "--program-id", idPath, "-u", RPC, "-k", `${process.env.HOME}/.config/solana/id.json`], { stdio: "pipe", timeout: 180_000 });
  deploy(SO, cp2Path);
  const CP2 = cp2Kp.publicKey;
  roleOf = new Map([[CP, "custody"], [CP2, "custody"], [P, "core"], [TOKEN_PROGRAM_ID, "token"], [SystemProgram.programId, "system"], [VAULTPROG, "vault"],
    [new PublicKey(mani.ammVault.matcherProgram), "matcher"]].map(([k, v]) => [(k as PublicKey).toBase58(), v as string]));

  // ---------------- world
  const [CFG] = deriveCfgPda(CP), [CFG2] = deriveCfgPda(CP2);
  await send([custody.initConfig(CP, { authority: funder.publicKey, percolator: P, dex: DEX })]);
  const tokFor = async (owner: PublicKey, mint = MINT) => createTokAccount(conn, funder, mint, owner, Keypair.generate(), { commitment: "confirmed" });
  const aliceTok = await tokFor(alice.publicKey), carolTok = await tokFor(carol.publicKey);
  for (const t of [aliceTok, carolTok]) await mintTo(conn, funder, MINT, t, funder, 1_000_000_000n, [], { commitment: "confirmed" });
  const params = { initPrice: 100_000_000n, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1000n, rewardRecipient: sink.publicKey };
  const mkt = await newAcct(P, MARKET_SIZE);
  await send([mkt.ix, createMarket(P, { dex: DEX, market: mkt.kp.publicKey, mint: MINT, oracleAuth: oracle.publicKey, params })], [mkt.kp]);
  const MKT = mkt.kp.publicKey;
  const pingOracle = () => send([updateOracle(P, { market: MKT, oracleAuth: oracle.publicKey, price: params.initPrice })], [oracle]);
  const pC = await newAcct(P, PORTFOLIO_SIZE);
  await send([pC.ix, initPortfolio(P, { dex: DEX, portfolio: pC.kp.publicKey, owner: carol.publicKey }),
    depositCollateral(P, V, { portfolio: pC.kp.publicKey, depositor: carol.publicKey, sourceToken: carolTok, amount: 500_000_000n })], [pC.kp, carol]);
  const PC = pC.kp.publicKey;
  const fakeUsdc = await createMint(conn, funder, funder.publicKey, null, 6, Keypair.generate(), { commitment: "confirmed" });
  const fd = await newAcct(P, DEX_SIZE);
  await send([fd.ix, initDex(P, { dex: fd.kp.publicKey, admin: funder.publicKey, mint: fakeUsdc, decimals: 6 })], [fd.kp]);
  const FD = fd.kp.publicKey;

  type Pos = { rec: Keypair; pfl: PublicKey; nft: PublicKey; tok: PublicKey; pda: PublicKey; bump: number };
  /** fresh accounts for an Open (record, portfolio, NFT mint, opener token account); `opened` runs the Open */
  async function stage(opener: Keypair, mintPatch?: (nft: Keypair, pda: PublicKey) => TransactionInstruction[]): Promise<Pos & { openIx: TransactionInstruction }> {
    const rec = await newAcct(CP, CUSTODY_REC_SIZE), pfl = await newAcct(P, PORTFOLIO_SIZE), nft = Keypair.generate(), tok = Keypair.generate();
    hold(rec.kp);
    const [pda, bump] = deriveCustodyPda(CP, rec.kp.publicKey);
    await send([rec.ix, pfl.ix,
      SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: nft.publicKey, lamports: await rentFor(MINT_SIZE), space: MINT_SIZE, programId: TOKEN_PROGRAM_ID }),
      createInitializeMint2Instruction(nft.publicKey, 0, pda, pda, TOKEN_PROGRAM_ID),
      SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: tok.publicKey, lamports: await rentFor(ACCOUNT_SIZE), space: ACCOUNT_SIZE, programId: TOKEN_PROGRAM_ID }),
      createInitializeAccount3Instruction(tok.publicKey, nft.publicKey, opener.publicKey, TOKEN_PROGRAM_ID)], [rec.kp, pfl.kp, nft, tok]);
    const openIx = custody.open(CP, { rec: rec.kp.publicKey, opener: opener.publicKey, percolator: P, custodyPda: pda, dex: DEX, portfolio: pfl.kp.publicKey,
      nftMint: nft.publicKey, openerTok: tok.publicKey, tokenProgram: TOKEN_PROGRAM_ID, bump, cfg: CFG });
    return { rec: rec.kp, pfl: pfl.kp.publicKey, nft: nft.publicKey, tok: tok.publicKey, pda, bump, openIx };
  }
  const opened = async (o: Keypair) => { const s = await stage(o); await send([s.openIx], [s.rec, o]); return s; };
  const A = await opened(alice), B = await opened(alice), C = await opened(alice);
  const O = await stage(alice);                                  // staged, not opened: the Open form
  const H = (s: Pos, holder = alice.publicKey): Holder => ({ rec: s.rec.publicKey, holder, holderTok: s.tok, percolator: P, custodyPda: s.pda });
  await send([depositCollateral(P, V, { portfolio: A.pfl, depositor: alice.publicKey, sourceToken: aliceTok, amount: 300_000_000n }),
    depositCollateral(P, V, { portfolio: B.pfl, depositor: alice.publicKey, sourceToken: aliceTok, amount: 100_000_000n })], [alice]);
  const QTY = 10_000_000n;
  const tradeIx = (o: Partial<{ side: 0 | 1; mode: number }> = {}) => custody.trade(CP, H(A), { dex: DEX, market: MKT, custodyPortfolio: A.pfl, otherPortfolio: PC, otherOwner: carol.publicKey, side: o.side ?? 0, mode: o.mode ?? TRADE_MODE.OPEN, qty: QTY });
  await send([tradeIx()], [alice, carol]);                       // A: one leg (custody long on MKT)

  // Open variants of the staged mint / token account (each built the way a user can build it)
  const mintVariant = async (o: { decimals?: number; freeze?: PublicKey | null; preMint?: bigint }) => {
    const nft = Keypair.generate(); const auth = o.preMint ? alice.publicKey : O.pda;
    await send([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: nft.publicKey, lamports: await rentFor(MINT_SIZE), space: MINT_SIZE, programId: TOKEN_PROGRAM_ID }),
      createInitializeMint2Instruction(nft.publicKey, o.decimals ?? 0, auth, o.freeze === undefined ? O.pda : o.freeze, TOKEN_PROGRAM_ID)], [nft]);
    if (o.preMint) { const t = await tokFor(alice.publicKey, nft.publicKey); await mintTo(conn, funder, nft.publicKey, t, alice, o.preMint, [], { commitment: "confirmed" });
      await send([createSetAuthorityInstruction(nft.publicKey, alice.publicKey, AuthorityType.MintTokens, O.pda)], [alice]); }
    return nft.publicKey;
  };
  const mSupply1 = await mintVariant({ preMint: 1n }), mSupplyHi = await mintVariant({ preMint: 1n << 32n }), mNoFreeze = await mintVariant({ freeze: null });
  const tokVariant = async (mint: PublicKey, owner: Keypair, o: { delegate?: boolean; closeAuth?: boolean }) => {
    const t = await tokFor(owner.publicKey, mint);
    if (o.delegate) await send([createApproveInstruction(t, eve.publicKey, owner.publicKey, 1n)], [owner]);
    if (o.closeAuth) await send([createSetAuthorityInstruction(t, owner.publicKey, AuthorityType.CloseAccount, eve.publicKey)], [owner]);
    return t;
  };
  const oTokDeleg = await tokVariant(O.nft, alice, { delegate: true }), oTokClose = await tokVariant(O.nft, alice, { closeAuth: true }), oTokEve = await tokFor(eve.publicKey, O.nft);
  // Transfer destinations (bob)
  const bobDestA = await tokFor(bob.publicKey, A.nft), bobDestB = await tokFor(bob.publicKey, B.nft);
  const bobDestDeleg = await tokVariant(A.nft, bob, { delegate: true }), bobDestClose = await tokVariant(A.nft, bob, { closeAuth: true });
  const DEADLINE = BigInt(await conn.getSlot("confirmed")) + 10_000_000n;
  const BTC = new PublicKey(mani.markets.BTC.market);
  console.log(`world: A ${A.rec.publicKey.toBase58().slice(0, 8)} B ${B.rec.publicKey.toBase58().slice(0, 8)} C ${C.rec.publicKey.toBase58().slice(0, 8)} O ${O.rec.publicKey.toBase58().slice(0, 8)} cp2 ${CP2.toBase58().slice(0, 8)}`);

  const PREFIX = ["rec", "holder", "holderTok", "percProg", "custPda"];
  const prefixPeers = { rec: B.rec.publicKey, holder: bob.publicKey, holderTok: B.tok, percProg: VAULTPROG, custPda: B.pda };
  const xferBase = async (commit: custody.SaleCommit, dest = bobDestA): Promise<Base> => ({ pre: [], ix: custody.transfer(CP, H(A), { portfolio: A.pfl, nftMint: A.nft, destTok: dest, destOwner: bob.publicKey, commit }) });
  const pricedCommit = async () => custody.saleCommit(await custody.snapshotPosition(conn, CP, A.rec.publicKey), { maxValueDrop: 0n, maxMarkMove: 0n, deadlineSlot: DEADLINE });
  /** an account written by an attacker program that mimics the Instructions sysvar of a 1-instruction transaction holding `ix` */
  const forgedIxSysvar = (ix: TransactionInstruction) => { const d = ix.data;
    const b = Buffer.alloc(2 + 2 + 2 + 32 + 2 + d.length + 2); let o = 0;
    b.writeUInt16LE(1, o); o += 2; b.writeUInt16LE(4, o); o += 2; b.writeUInt16LE(0, o); o += 2; ix.programId.toBuffer().copy(b, o); o += 32;
    b.writeUInt16LE(d.length, o); o += 2; d.copy(b, o); o += d.length; b.writeUInt16LE(0, o); return b; };
  const sysvarWordFlip = (w: number) => { const kb = SYSVAR_INSTRUCTIONS_PUBKEY.toBuffer(); kb[w * 8] ^= 1; return new PublicKey(kb); };
  const xferExtras = (gift: boolean) => async (b: Base): Promise<Pert[]> => {
    const k = b.ix.keys; const out: Pert[] = [];
    const set = (i: number, key: PublicKey) => withKeys(b.ix, repl(k, i, { ...k[i], pubkey: key }));
    const forged = forgedIxSysvar(b.ix);
    out.push({ id: "ixsysvar-forged", pre: [], ix: set(10, await setAcct(ATTACKER, forged)) });
    for (let w = 0; w < 4; w++) out.push({ id: `syn-ixsysvar-word${w}`, pre: [], ix: set(10, await setAcctAt(sysvarWordFlip(w), ATTACKER, forged)) });
    // the same-bytes wrapper: a top-level instruction of another program with exactly this instruction's data that CPIs it (custody must
    // refuse: the top-level program id is not custody's). Isolates the program-id compare of requireTopLevelSelf.
    out.push({ id: "wrapped-same-bytes", pre: [], ix: new TransactionInstruction({ programId: MIRROR, data: b.ix.data,
      keys: [{ pubkey: CP, isSigner: false, isWritable: false }, ...k.map((m) => ({ ...m }))] }), refuse: true });
    out.push({ id: "not-last", pre: [], ix: b.ix, post: [SystemProgram.transfer({ fromPubkey: PAYER.publicKey, toPubkey: bob.publicKey, lamports: 1 })] });
    out.push({ id: "dest-delegate", pre: [], ix: set(7, bobDestDeleg) }, { id: "dest-close-auth", pre: [], ix: set(7, bobDestClose) });
    const dd = Buffer.from(b.ix.data); dd.writeBigUInt64LE(0n, 33); out.push({ id: "deadline-0", pre: [], ix: withKeys(b.ix, k, dd) });
    if (!gift) {
      const c = custody.parseTransfer(b.ix.data, k.slice(11).map((x) => x.pubkey));
      const legMod = (f: (l: custody.LegCommit) => custody.LegCommit) => withKeys(b.ix, k, custody.encodeTransfer({ ...c, legs: c.legs.map((l, i) => (i === 0 ? f(l) : l)) }));
      out.push({ id: "leg0-k+1", pre: [], ix: legMod((l) => ({ ...l, k: l.k + 1n })) }, { id: "leg0-k-1", pre: [], ix: legMod((l) => ({ ...l, k: l.k - 1n })) },
        { id: "leg0-mark+1", pre: [], ix: legMod((l) => ({ ...l, mark: l.mark + 1n })) }, { id: "leg0-status+1", pre: [], ix: legMod((l) => ({ ...l, status: l.status + 1 })) });
      const two = custody.encodeTransfer({ ...c, legs: [c.legs[0], c.legs[0]] });
      out.push({ id: "two-commits-two-markets", pre: [], ix: withKeys(b.ix, [...k, { pubkey: BTC, isSigner: false, isWritable: false }], two) });
      out.push({ id: "zero-commits-real-snapshot", pre: [], ix: withKeys(b.ix, k, b.ix.data.subarray(0, 57)) });
      out.push({ id: "gift-shape-with-leg", pre: [], ix: withKeys(b.ix, k.slice(0, 11), custody.encodeTransfer(custody.giftCommit(DEADLINE))) });
    } else {
      const c = custody.parseTransfer(b.ix.data);
      out.push({ id: "drop-not-max", pre: [], ix: withKeys(b.ix, k, custody.encodeTransfer({ ...c, maxValueDrop: c.maxValueDrop - 1n })) });
      out.push({ id: "mark-not-max", pre: [], ix: withKeys(b.ix, k, custody.encodeTransfer({ ...c, maxMarkMove: c.maxMarkMove - 1n })) });
      const s = Buffer.from(b.ix.data); s[1] = 1; out.push({ id: "snapshot-nonzero", pre: [], ix: withKeys(b.ix, k, s) });
    }
    return out;
  };
  const twmBase = async (): Promise<Base> => {
    const LPP = new PublicKey(mani.ammVault.lpPortfolio), MP = new PublicKey(mani.ammVault.matcherProgram), CTX = new PublicKey(mani.ammVault.ctx);
    const mk = parseMarket((await conn.getAccountInfo(BTC, "confirmed"))!.data as Buffer).markPrice;
    const ixs = await oracleAmmTradeFresh(conn, P, { dex: DEX, takerPortfolio: B.pfl, taker: alice.publicKey, lpPortfolio: LPP, matcherProgram: MP, matcherCtx: CTX,
      leg: { market: BTC, mode: TRADE_MODE.NETTED, takerIsLong: false, maxQty: 6_000n, limitPrice: mk - (mk * 50n) / 10_000n } });
    const last = ixs.length - 1; return { pre: ixs.slice(0, last), ix: custody.twm(CP, H(B), ixs[last]) };
  };
  /** The Op 7 leg-cost arithmetic (council lean-custody-checklist-r1 #2): the position's first leg gets rawBasis `rb` (side long or short) in place, the commitment is
   *  built from the portfolio as edited, the leg's committed K is `Δ` above the market's, and the sale is simulated with maxValueDrop = the exact cost (must land) and
   *  cost - 1 (must be refused 997). cost = ceil(rb * Δ / 1e10), U64_MAX when the high word of rb * Δ is not below 1e10 - 1 (the program's saturation rule). */
  const D10 = 10_000_000_000n, U64M = (1n << 64n) - 1n;
  const legCost = (rb: bigint, d: bigint) => ((rb * d) >> 64n) < D10 - 1n ? (rb * d + D10 - 1n) / D10 : U64M;
  const arithCases = async (b: Base): Promise<Pert[]> => {
    const key = b.ix.keys[5].pubkey; const info = (await conn.getAccountInfo(key, "confirmed"))!; const d0 = Buffer.from(info.data);
    const o = 144;                                                   // leg slot 0 (the first and only active leg of the position)
    const rbs = [0n, 1n, 3n, 100_000n, 2_000_000_000n, 9_999_999_999n, D10, 0xFFFFFFFFn, 0x100000000n, (1n << 40n) + 7n, 10n ** 18n, 1n << 63n];
    const dts = [1n, 2n, 5n, 7n, 100_000n, 9_999_999_999n, D10, 0xFFFFFFFFn, 1n << 40n, 2n * D10 - 4n, 2n * D10 - 2n];
    const cases: [number, bigint, bigint][] = [];
    for (const rb of rbs) for (const dt of dts) cases.push([1, rb, dt]);
    for (const [rb, dt] of [[3n, 7n], [10n ** 18n, 7n], [3n, 1n << 40n], [10n ** 18n, 1n << 40n]]) cases.push([2, rb, dt]);
    const out: Pert[] = [];
    for (const [side, rb, dt] of cases) {
      const data = Buffer.from(d0); data[o + 1] = side; data.writeBigUInt64LE(rb, o + 48);
      const cost = legCost(rb, dt);
      for (const [tag, maxDrop] of ([["eq", cost]] as [string, bigint][]).concat(cost > 0n ? [["m1", cost - 1n]] : [])) {
        out.push({ id: `ip-arith-s${side}-rb${rb}-d${dt}-${tag}`, pre: [], ix: b.ix, inplace: { key, owner: info.owner, data }, expect: tag === "eq" ? "ok" : "997",
          lazy: async () => {
            const sn = await custody.snapshotPosition(conn, CP, A.rec.publicKey);
            const c = custody.saleCommit(sn, { maxValueDrop: maxDrop, maxMarkMove: 0n, deadlineSlot: DEADLINE });
            c.legs = c.legs.map((l, i) => (i === 0 ? { ...l, k: l.k + dt } : l));
            return custody.transfer(CP, H(A), { portfolio: A.pfl, nftMint: A.nft, destTok: bobDestA, destOwner: bob.publicKey, commit: c });
          } });
      }
    }
    return out;
  };
  const ctxKey = fresh(); const ctxBind = await setAcctAt(fresh(), SystemProgram.programId, Buffer.alloc(0));  // #392: ctxBind = an existing funded system account for the setmatcher-bind base form; ctxKey (absent) stays the twm peer
  let CP3 = PublicKey.default;

  const forms: Form[] = [
    { name: "open", roles: ["rec", "opener", "percProg", "custPda", "dex", "portfolio", "nftMint", "openerTok", "tokProg", "cfg"],
      build: async () => ({ pre: [], ix: O.openIx }), minData: 2, dataLens: [1, 2, 3], minAccts: 10,
      peers: { rec: A.rec.publicKey, opener: bob.publicKey, percProg: VAULTPROG, custPda: B.pda, dex: FD, portfolio: B.pfl, nftMint: A.nft, openerTok: oTokEve, tokProg: P, cfg: CFG2 },
      extras: async (b) => [...[["mint-supply-1", 6, mSupply1], ["mint-supply-2^32", 6, mSupplyHi], ["mint-no-freeze", 6, mNoFreeze], ["tok-delegate", 7, oTokDeleg], ["tok-close-auth", 7, oTokClose]]
        .map(([id, i, key]) => ({ id: id as string, pre: [], ix: withKeys(b.ix, repl(b.ix.keys, i as number, { ...b.ix.keys[i as number], pubkey: key as PublicKey })) })),
        ...(await inplaceCases(b, 9, "cfg", 80))] },
    { name: "withdraw", roles: [...PREFIX, "dex", "pfl", "destTok", "mint", "vault", "tokProg"],
      build: async () => ({ pre: [refreshLeg(P, { dex: DEX, market: MKT, portfolio: A.pfl })],
        ix: custody.withdraw(CP, H(A), { dex: DEX, portfolio: A.pfl, destTok: aliceTok, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID, amount: 10_000_000n, markets: [MKT] }) }),
      minData: 9, dataLens: [8, 9, 10], minAccts: 11, countLens: [19, 20, 27, 28],
      peers: { ...prefixPeers, dex: FD, pfl: B.pfl, destTok: bobDestA, mint: fakeUsdc, vault: carolTok, tokProg: P, trail0: BTC } },
    { name: "trade", roles: [...PREFIX, "dex", "mkt", "custPfl", "otherPfl", "otherOwner"],
      build: async () => ({ pre: [refreshLeg(P, { dex: DEX, market: MKT, portfolio: A.pfl }), refreshLeg(P, { dex: DEX, market: MKT, portfolio: PC })], ix: tradeIx() }),
      minData: 11, dataLens: [10, 11, 19, 25, 26], minAccts: 10, countLens: [18, 19, 26, 27],
      peers: { ...prefixPeers, dex: FD, mkt: BTC, custPfl: B.pfl, otherPfl: B.pfl, otherOwner: eve.publicKey },
      extras: (b) => { const d = Buffer.from(b.ix.data); d[1] = 2; const c = Buffer.from(b.ix.data); c[1] = 1; return [{ id: "side-2", pre: b.pre, ix: withKeys(b.ix, b.ix.keys, d) }, { id: "side-1", pre: b.pre, ix: withKeys(b.ix, b.ix.keys, c) }]; } },
    { name: "twm", roles: [...PREFIX, "dex", "custPfl", "lpPfl", "matcherProg", "matcherCtx"],
      build: twmBase, minData: 2, dataLens: [1, 2, 152, 153], minAccts: 11, countLens: [18, 19, 26, 27],
      peers: { ...prefixPeers, rec: A.rec.publicKey, holderTok: A.tok, custPda: A.pda, dex: FD, custPfl: A.pfl, lpPfl: PC, matcherProg: VAULTPROG, matcherCtx: ctxKey } },
    { name: "setmatcher-bind", roles: [...PREFIX, "pfl", "matcherCtx"],
      build: async () => ({ pre: [], ix: custody.setMatcher(CP, H(A), { portfolio: A.pfl, matcherCtx: ctxBind }) }), minData: 1, dataLens: [0, 1, 2], minAccts: 6, countLens: [8],
      peers: { ...prefixPeers, pfl: B.pfl, matcherCtx: fresh() } },
    { name: "setmatcher-clear", roles: [...PREFIX, "pfl"],
      build: async () => ({ pre: [], ix: custody.setMatcher(CP, H(A), { portfolio: A.pfl }) }), minData: 1, dataLens: [0, 1, 2], minAccts: 6,
      peers: { ...prefixPeers, pfl: B.pfl } },
    { name: "close", roles: [...PREFIX, "pfl", "nftMint", "tokProg"],
      build: async () => ({ pre: [], ix: custody.close(CP, H(C), { portfolio: C.pfl, nftMint: C.nft, tokenProgram: TOKEN_PROGRAM_ID }) }), minData: 1, dataLens: [0, 1, 2], minAccts: 8,
      peers: { ...prefixPeers, pfl: B.pfl, nftMint: B.nft, tokProg: P } },
    { name: "initconfig", roles: ["cfg", "authority", "selfProg", "progData", "percProg", "dex", "sysProg"],
      build: async () => ({ pre: [], ix: custody.initConfig(CP2, { authority: funder.publicKey, percolator: P, dex: DEX }) }), minData: 2, dataLens: [1, 2, 3], minAccts: 7,
      peers: { cfg: CFG, authority: eve.publicKey, selfProg: CP, progData: deriveProgramData(CP), percProg: VAULTPROG, dex: FD, sysProg: TOKEN_PROGRAM_ID },
      extras: async (b) => { const k = b.ix.keys; const two = repl(repl(k, 2, { ...k[2], pubkey: CP }), 3, { ...k[3], pubkey: deriveProgramData(CP) });
        const self = repl(k, 4, { ...k[4], pubkey: CP2 }); const core = repl(k, 4, { ...k[4], pubkey: TOKEN_PROGRAM_ID });
        return [{ id: "immutable-program-former-authority", pre: [], ix: custody.initConfig(CP3, { authority: funder.publicKey, percolator: P, dex: DEX }) },
          { id: "self-and-programdata-of-other", pre: [], ix: withKeys(b.ix, two) }, { id: "percprog-self", pre: [], ix: withKeys(b.ix, self) }, { id: "percprog-token", pre: [], ix: withKeys(b.ix, core) },
          ...(await inplaceCases(b, 2, "selfprog", 40)), ...(await inplaceCases(b, 3, "progdata", 48))]; } },
    { name: "transfer-gift", roles: [...PREFIX, "pfl", "nftMint", "destTok", "tokProg", "destOwner", "ixSysvar"],
      build: async () => xferBase(custody.giftCommit(DEADLINE)), minData: 57, dataLens: [1, 56, 57, 58, 74, 91], minAccts: 11,
      peers: { ...prefixPeers, pfl: B.pfl, nftMint: B.nft, destTok: bobDestB, tokProg: P, destOwner: carol.publicKey, ixSysvar: SYSVAR_CLOCK_PUBKEY },
      extras: async (b) => [...(await xferExtras(true)(b)), ...(await inplaceCases(b, 5, "pfl", 0))] },
    { name: "transfer-priced", roles: [...PREFIX, "pfl", "nftMint", "destTok", "tokProg", "destOwner", "ixSysvar", "legMkt0"],
      build: async () => xferBase(await pricedCommit()), minData: 74, dataLens: [1, 56, 57, 58, 73, 74, 75, 91, 193, 194, 210], minAccts: 11,
      peers: { ...prefixPeers, pfl: B.pfl, nftMint: B.nft, destTok: bobDestB, tokProg: P, destOwner: carol.publicKey, ixSysvar: SYSVAR_CLOCK_PUBKEY, legMkt0: BTC },
      extras: async (b) => [...(await xferExtras(false)(b)), ...(await inplaceCases(b, 5, "pfl", 0)), ...(await inplaceCases(b, 11, "mkt", 96)), ...(await arithCases(b))] },
  ];

  /** one pass: build each form, perturb it, simulate each perturbation */
  /** a custody program deployed from the ELF under test and then made immutable (no upgrade authority) */
  const immutableProgram = (so: string) => {
    const kp = Keypair.generate(); const f = `${process.env.KEYS}/custody3-program.json`; fs.writeFileSync(f, JSON.stringify(Array.from(kp.secretKey)));
    deploy(so, f);
    execFileSync(process.env.SOLANA_CLI!, ["program", "set-upgrade-authority", kp.publicKey.toBase58(), "--final", "-u", RPC, "-k", `${process.env.HOME}/.config/solana/id.json`], { stdio: "pipe", timeout: 60_000 });
    roleOf.set(kp.publicKey.toBase58(), "custody");
    return kp.publicKey;
  };
  async function pass(so: string): Promise<{ res: Map<string, string>; perts: Pert[]; signerStill: Set<string> }> {
    await pingOracle();
    altCache.clear(); flipCache.clear();   // replacement copies are rebuilt for each pass: a copy of a live market goes stale as slots advance
    CP3 = immutableProgram(so);
    const perts: Pert[] = [];
    for (const f of forms) perts.push(...(await perturb(f, await f.build())));
    const ids = new Set<string>(); for (const p of perts) { if (ids.has(p.id)) throw new Error(`duplicate id ${p.id}`); ids.add(p.id); }
    // a cleared signer flag has no effect when the key signs elsewhere in the transaction: those ids carry no refusal expectation
    const signerStill = new Set<string>();
    for (const p of perts) if (p.id.endsWith(".signer-cleared")) {
      const m = /\.a(\d+)-/.exec(p.id)!; const key = p.ix.keys[Number(m[1])].pubkey;
      if ([...p.pre, ...(p.post ?? [])].some((x) => x.keys.some((y) => y.isSigner && y.pubkey.equals(key))) || p.ix.keys.some((y, j) => j !== Number(m[1]) && y.isSigner && y.pubkey.equals(key))) signerStill.add(p.id);
    }
    const t0 = Date.now();
    const got = await pool(perts.map((p, i) => i), 24, async (i) => (perts[i].inplace ? "(serial)" : simulate(perts[i])));
    for (let i = 0; i < perts.length; i++) if (perts[i].inplace) got[i] = await simInPlace(perts[i]);
    console.log(`pass: ${perts.length} perturbations simulated in ${((Date.now() - t0) / 1000).toFixed(1)}s`);
    return { res: new Map(perts.map((p, i) => [p.id, got[i]])), perts, signerStill };
  }

  // ---------------- base pass (the deployed CUSTODY_SO)
  const base = await pass(SO);
  for (const f of forms) check(`GV.${f.name}.valid`, base.res.get(`GD.${f.name}.valid`) === "ok", `valid ${f.name} instruction simulates ok: ${base.res.get(`GD.${f.name}.valid`)}`);
  for (const p of base.perts) if (p.refuse && !base.signerStill.has(p.id)) {
    const c = base.res.get(p.id)!; check(`GH${p.id.slice(2)}`, c !== "ok", `refused: ${c}`);
  }
  for (const p of base.perts) if (p.expect) {
    const c = base.res.get(p.id)!; const want = p.expect === "ok" ? c === "ok" : c.includes("997") && c.includes("via custody");
    check(`GA${p.id.slice(2)}`, want, `${p.expect === "ok" ? "lands at the exact cost" : "refused 997 one unit below"}: ${c}`);
  }
  const goldenOut = Object.fromEntries([...base.res.entries()].sort());
  const classes = [...new Set(Object.values(goldenOut))].sort();
  if (RECORD) {
    fs.writeFileSync(GOLDEN, JSON.stringify({ elf: elfSha, client: sha(fs.readFileSync("../client/custody.ts")), suite: sha(fs.readFileSync("custody-guards-e2e.ts")), n: base.res.size, classes, outcomes: Object.fromEntries(Object.entries(goldenOut).map(([k, v]) => [k, classes.indexOf(v)])) }, null, 0).replace(/,"/g, ',\n"') + "\n");
    console.log(`golden written: ${GOLDEN} (${base.res.size} ids)`);
  }
  const gj = JSON.parse(fs.readFileSync(GOLDEN, "utf8")); const golden: Record<string, string> = Object.fromEntries(Object.entries(gj.outcomes as Record<string, number>).map(([k, v]) => [k, gj.classes[v]]));
  const diff = (res: Map<string, string>) => {
    const out: [string, string, string][] = [];
    for (const [id, g] of Object.entries(golden)) { const r = res.get(id) ?? "(missing)"; if (r !== g) out.push([id, g, r]); }
    for (const id of res.keys()) if (!(id in golden)) out.push([id, "(absent)", res.get(id)!]);
    return out;
  };
  const d0 = diff(base.res);
  check("GG.id-set", Object.keys(golden).length === base.res.size && d0.every(([, g, r]) => g !== "(absent)" && r !== "(missing)"), `${base.res.size} ids here, ${Object.keys(golden).length} in the golden file`);
  for (const [id] of Object.entries(golden)) { const g = golden[id], r = base.res.get(id); if (r === g) rows.push({ id, ok: true, detail: g }); else check(id, false, `got ${r}, golden ${g}`); }
  if (process.env.OUT_JSON) fs.writeFileSync(`${process.env.OUT_JSON}.classes.json`, JSON.stringify(goldenOut, null, 1));

  // ---------------- ELF upgrades (mutant runs)
  if (process.env.GUARDS_MUTANTS) {
    const list = fs.readFileSync(process.env.GUARDS_MUTANTS, "utf8").split("\n").filter((l) => l.trim()).map((l) => l.split("\t"));
    const tsv = process.env.GUARDS_TSV!;
    const progBytes = async (cp: PublicKey) => { const pa = (await conn.getAccountInfo(cp, "confirmed"))!.data as Buffer; return (await conn.getAccountInfo(new PublicKey(pa.subarray(4, 36)), "confirmed"))!.data as Buffer; };
    for (const [name, so] of list) {
      const t0 = Date.now();
      try {
        const want = fs.readFileSync(so);
        deploy(so, `${process.env.KEYS}/custody-program.json`); deploy(so, cp2Path);
        for (const cp of [CP, CP2]) { const b = await progBytes(cp); if (sha(b.subarray(45, 45 + want.length)) !== sha(want) || !b.subarray(45 + want.length).every((x) => x === 0)) throw new Error(`programdata of ${cp.toBase58().slice(0, 8)} differs from ${name}`); }
        const s0 = await conn.getSlot("confirmed"); while ((await conn.getSlot("confirmed")) < s0 + 2) await new Promise((r) => setTimeout(r, 200));
        const r = await pass(so); const dm = diff(r.res);
        fs.writeFileSync(`${process.env.OUT}/guards-${name}.json`, JSON.stringify(dm, null, 1));
        const first = dm.slice(0, 4).map(([id, g, x]) => `${id.replace(/^GD\./, "")}[${g.slice(0, 40)} -> ${x.slice(0, 40)}]`).join(" ");
        fs.appendFileSync(tsv, `${name}\t${dm.length ? "KILLED" : "SURVIVED"}\t${dm.length ? `${dm.length} ids: ${first}` : "0 ids differ"}\n`);
        console.log(`mutant ${name}: ${dm.length ? "KILLED" : "SURVIVED"} (${dm.length} ids differ) in ${((Date.now() - t0) / 1000).toFixed(0)}s`);
      } catch (e: any) {
        fs.appendFileSync(tsv, `${name}\tERROR\t${scrubKeys(String(e?.message ?? e))}\n`); console.log(`mutant ${name}: ERROR ${String(e?.message ?? e).slice(0, 200)}`);
      }
    }
  }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ custody: CP.toBase58(), elf: elfSha, rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nCUSTODY GUARDS E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nCUSTODY GUARDS E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
