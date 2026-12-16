/** Shared harness of the earn-tranche e2e files (extracted from tranche-e2e.ts v1; Toly's live-mark machinery, sends, checks). */
import fs from "node:fs";
import crypto from "node:crypto";
import { execSync } from "node:child_process";
import {
  AddressLookupTableProgram, ComputeBudgetProgram, Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction,
  TransactionMessage, VersionedTransaction, sendAndConfirmTransaction,
} from "@solana/web3.js";
import {
  TOKEN_PROGRAM_ID, MINT_SIZE, createInitializeMintInstruction, createAssociatedTokenAccountIdempotentInstruction,
  createTransferInstruction, getAssociatedTokenAddressSync, getAccount, getMint, mintTo,
} from "@solana/spl-token";
import {
  deriveDexVault, parseDex, parseMarket, parsePortfolio, parsePvVault, parsePvReceipt, refreshLeg, pvDeposit, pvWithdraw, pvRequestWithdraw,
  pvLiveMarkIxs, PORTFOLIO_SIZE, PV_RECEIPT_SIZE, PV_VAULT_SIZE, MARKET_SIZE, SIDE, type VaultAccounts, type Portfolio,
} from "../../../work/percolator-cli-local/src/lean/index.js";
import { LEAN_CODE } from "../../../work/percolator-cli-local/src/lean/abi.js";
import { U, simulate, sleep } from "../../../work/percolator-cli-local/scripts/_lean-lib.js";
import { pythCranker, mockFeedFor } from "../../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";

export const RPC = process.env.SOLANA_RPC_URL!;
export const conn = new Connection(RPC, "confirmed");
export const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
export const P = new PublicKey(mani.percolator), ADP = new PublicKey(mani.oracleAdapter), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
export const TP = new PublicKey(process.env.TRANCHE_ID!);
export const vi = mani.ammVault.vault, PV = new PublicKey(vi.program), VAULT = new PublicKey(vi.state), LP = new PublicKey(vi.portfolio), CTX = new PublicKey(mani.ammVault.ctx);
export const [DEXV] = deriveDexVault(P, DEX);
export const VA: VaultAccounts = { dex: DEX, mint: MINT, vault: DEXV };
export const SYMS = ["BTC", "ETH"] as const; type Sym = (typeof SYMS)[number];
export const MK = (s: string) => new PublicKey(mani.markets[s].market), CFGA = (s: string) => new PublicKey(mani.markets[s].adapterCfg), FEED = (s: string) => mockFeedFor(s);
export const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));

export type Row = { id: string; ok: boolean; detail: string };
export const rows: Row[] = [];
export const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
/** Run one phase; a thrown error becomes a FAIL row and the run goes on (finding #8: the harness keeps going after a RED). */
export async function phase(name: string, fn: () => Promise<void>) {
  try { await fn(); } catch (e: any) { check(`${name}.phase-threw`, false, `phase ${name} threw: ${customOf(e) ?? String(e?.message ?? e).slice(0, 200)}`); }
}
export const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
export const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
export const supply = async (m: PublicKey) => (await getMint(conn, m, "confirmed")).supply;
export const say = (s: string) => console.log(`    ${new Date().toISOString().slice(11, 23)} ${s}`);

// ------------------------------------------------------------------ transactions (legacy when it fits, else v0 + one lookup table)
export let lut: PublicKey | null = null; export const lutKeys = new Set<string>();
export async function ensureLut(keys: PublicKey[]) {
  const need = keys.filter((k) => !lutKeys.has(k.toBase58()));
  if (!lut) {
    const slot = await conn.getSlot("finalized");
    const [ix, addr] = AddressLookupTableProgram.createLookupTable({ authority: funder.publicKey, payer: funder.publicKey, recentSlot: slot });
    await sendAndConfirmTransaction(conn, new Transaction().add(ix), [funder], { commitment: "confirmed" });
    lut = addr;
  }
  for (let i = 0; i < need.length; i += 20) {
    const part = need.slice(i, i + 20);
    await sendAndConfirmTransaction(conn, new Transaction().add(AddressLookupTableProgram.extendLookupTable({ lookupTable: lut, authority: funder.publicKey, payer: funder.publicKey, addresses: part })), [funder], { commitment: "confirmed" });
    part.forEach((k) => lutKeys.add(k.toBase58()));
  }
  if (need.length) { const s0 = await conn.getSlot("confirmed"); for (let i = 0; i < 40 && (await conn.getSlot("confirmed")) <= s0 + 1; i++) await sleep(300); }
}
export const OPN = ['Init', 'Deposit', 'Sync', 'RequestExit', 'CompleteExit', 'CancelExit', 'LaunchBatch', 'CloseBatch', 'InitPins'];
export const cuRows: { op: string; cu: number; legacy: boolean }[] = [];
export const RACE = new Set([126, 106, 122]); // oracleSameSlot / oracleStale / stalePortfolioLeg: the price driver cranked in the same slot (Toly's own scripts retry these too)
export async function send(ixs: TransactionInstruction[], signers: Keypair[], cu = 1_400_000, retry = true): Promise<string> {
  let sig = "";
  for (let i = 0; ; i++) {
    try { sig = await send0(ixs, signers, cu); break; }
    catch (e: any) { const c = customOf(e); if (retry && i < 4 && c !== null && RACE.has(c)) { await sleep(900); continue; } throw e; }
  }
  const tip = ixs.find((i) => i.programId.equals(TP));
  if (tip) { try { const t = await conn.getTransaction(sig, { commitment: 'confirmed', maxSupportedTransactionVersion: 0 }); if (t?.meta?.computeUnitsConsumed) cuRows.push({ op: OPN[tip.data[0]] ?? String(tip.data[0]), cu: t.meta.computeUnitsConsumed, legacy: t.version === 'legacy' }); } catch { /* best effort */ } }
  return sig;
}
export async function send0(ixs: TransactionInstruction[], signers: Keypair[], cu = 1_400_000): Promise<string> {
  const all = [ComputeBudgetProgram.setComputeUnitLimit({ units: cu }), ...ixs];
  const uniq = [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))];
  const { blockhash } = await conn.getLatestBlockhash("confirmed");
  const legacy = new Transaction({ feePayer: funder.publicKey, recentBlockhash: blockhash }).add(...all);
  let size = 99999; try { legacy.sign(...uniq); size = legacy.serialize().length; } catch { /* too large to serialize */ }
  if (size <= 1232) return sendAndConfirmTransaction(conn, new Transaction().add(...all), uniq, { commitment: "confirmed" });
  const keys = new Map<string, PublicKey>();
  for (const ix of all) { keys.set(ix.programId.toBase58(), ix.programId); for (const k of ix.keys) keys.set(k.pubkey.toBase58(), k.pubkey); }
  const signerSet = new Set(uniq.map((s) => s.publicKey.toBase58()));
  await ensureLut([...keys.values()].filter((k) => !signerSet.has(k.toBase58())));
  const table = (await conn.getAddressLookupTable(lut!, { commitment: "confirmed" })).value!;
  const msg = new TransactionMessage({ payerKey: funder.publicKey, recentBlockhash: blockhash, instructions: all }).compileToV0Message([table]);
  const vt = new VersionedTransaction(msg); vt.sign(uniq);
  const sig = await conn.sendTransaction(vt, { skipPreflight: false, preflightCommitment: "confirmed" });
  const st = await conn.confirmTransaction(sig, "confirmed");
  if (st.value.err) throw new Error(`transaction failed: ${JSON.stringify(st.value.err)}`);
  return sig;
}
export const customOf = (e: any): number | null => {
  const msg = `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`;
  const m = /custom program error: 0x([0-9a-f]+)/i.exec(msg) ?? /"Custom":\s*(\d+)/.exec(msg);
  return m ? (m[0].includes("Custom") ? parseInt(m[1], 10) : parseInt(m[1], 16)) : null;
};
/** expect the transaction to fail with custom program error `code` (from the tranche program or a CPI'd one). */
export async function expectFail(id: string, ixs: TransactionInstruction[], signers: Keypair[], code: number, why: string) {
  try { await send(ixs, signers, 1_400_000, !RACE.has(code)); check(id, false, `${why}: LANDED, expected error ${code}`); }
  catch (e: any) {
    const got = customOf(e);
    check(id, got === code, `${why}: refused with ${got ?? "non-custom error: " + String(e?.message ?? e).slice(0, 200)} (want ${code})`);
  }
}
/** a builtin (non-custom) refusal: must fail, and the given probe must not have changed */
export async function expectRefused(id: string, ixs: TransactionInstruction[], signers: Keypair[], why: string, unchanged: () => Promise<boolean>) {
  let landed = true; try { await send(ixs, signers); } catch { landed = false; }
  check(id, !landed && (await unchanged()), `${why}: ${landed ? "LANDED" : "refused"}; state unchanged`);
}

// ------------------------------------------------------------------ Toly's live-mark machinery for the vault (copied in shape from scripts/_ub3-devnet.ts)
export const crankers = new Map<string, ReturnType<typeof pythCranker>>();
export const cranker = (s: string) => { let c = crankers.get(s); if (!c) { c = pythCranker(conn, funder, { adapter: ADP, adapterCfg: CFGA(s), percolator: P, market: MK(s), feedId: mani.markets[s].feedId ?? mani.pythOracle?.markets?.[s]?.feedId, symbol: s, log: () => undefined }); crankers.set(s, c); } return c; };
export const openOf = (p: Portfolio) => p.legs.filter((l) => l.side !== SIDE.FLAT && l.rawBasis > 0n);
export const pfl = async (k: PublicKey) => parsePortfolio((await acct(k))!);
export const symOfMarket = (m: PublicKey) => SYMS.find((s) => MK(s).equals(m))!;
export async function liveMark(syms: Sym[]): Promise<TransactionInstruction[]> {
  let last = 0n;
  for (const s of syms) { const r = await cranker(s).crank(); if (r.market.lastOracleSlot > last) last = r.market.lastOracleSlot; }
  for (let k = 0; k < 40 && BigInt(await conn.getSlot("confirmed")) <= last; k++) await sleep(250);
  return pvLiveMarkIxs(ADP, P, syms.map((s) => ({ market: MK(s), adapterCfg: CFGA(s), feed: FEED(s) })));
}
export async function vaultRefreshIxs(): Promise<{ ixs: TransactionInstruction[]; legs: PublicKey[] }> {
  const r = await conn.getProgramAccounts(P, { commitment: "confirmed", dataSlice: { offset: 0, length: 0 }, filters: [{ dataSize: PORTFOLIO_SIZE }] });
  const keys = r.map((x) => x.pubkey), infos = await conn.getMultipleAccountsInfo(keys, "confirmed"), ixs: TransactionInstruction[] = [], others: TransactionInstruction[] = [];
  let legs: PublicKey[] = [];
  keys.forEach((k, j) => {
    const x = infos[j]; if (!x || x.data.readUInt32LE(0) === 0) return;
    let p: Portfolio; try { p = parsePortfolio(Buffer.from(x.data)); } catch { return; }
    if (!p.dex.equals(DEX)) return;
    if (k.equals(LP)) { legs = openOf(p).map((l) => l.market); return; }
    for (const l of openOf(p)) others.push(refreshLeg(P, { dex: DEX, market: l.market, portfolio: k }));
  });
  for (const ix of others) { const s = await simulate(conn, funder.publicKey, [ix]); if (s.ok) ixs.push(ix); }
  for (const m of legs) ixs.push(refreshLeg(P, { dex: DEX, market: m, portfolio: LP }));
  return { ixs, legs };
}
export const vaultLegSyms = async () => openOf(await pfl(LP)).map((l) => symOfMarket(l.market));
/** instructions that put the vault's legs in the "fresh this slot, after the oracle" state PV demands, plus the legs' markets / feeds */
export async function fresh(live: boolean) {
  const syms = await vaultLegSyms(), lm = live ? await liveMark(syms) : [], { ixs, legs } = await vaultRefreshIxs();
  const spotAlign = legs.length ? { ammCtx: CTX, feeds: legs.map((m) => FEED(symOfMarket(m))) } : undefined;
  return { pre: [...lm, ...ixs], legs, spotAlign };
}


/** a closed ticket: tombstoned and drained (the runtime drops a 0-lamport account at the end of the transaction) */
export const closed = (b: Buffer | undefined | null) => !b || b.readUInt32LE(0) === 0x44454144;
/** equal up to the funding / rounding drift between our snapshot and the slot the program read (0.1% + 2 atoms) */
export const near = (a: bigint, b: bigint) => (a > b ? a - b : b - a) <= b / 1000n + 2n;
/** value per share did not fall: vA/sA >= vB/sB with 10 bps of snapshot drift */
export const nonDecr = (vA: bigint, sA: bigint, vB: bigint, sB: bigint) => vA * sB * 10_000n >= vB * sA * 9_990n;

// ------------------------------------------------------------------ users
export const mkUser = async (usdc: bigint) => {
  const kp = Keypair.generate(), ata = getAssociatedTokenAddressSync(MINT, kp.publicKey);
  await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: kp.publicKey, lamports: 50_000_000 }), createAssociatedTokenAccountIdempotentInstruction(funder.publicKey, ata, kp.publicKey, MINT)], []);
  if (usdc > 0n) await mintTo(conn, funder, MINT, ata, funder, usdc);
  return { kp, usdc: ata };
};
export const shareAta = async (u: Keypair, mint: PublicKey) => {
  const a = getAssociatedTokenAddressSync(mint, u.publicKey);
  await send([createAssociatedTokenAccountIdempotentInstruction(funder.publicKey, a, u.publicKey, mint)], []);
  return a;
};


export async function waitSlot(target: bigint, why: string) {
  for (;;) { const s = BigInt(await conn.getSlot("confirmed")); if (s >= target) return; say(`waiting for slot ${target} (${why}; now ${s})`); await sleep(Math.min(20_000, Number(target - s) * 400 + 400)); }
}
export const BED = process.env.BED!, WTDIR = process.env.WTDIR!;
export function goto(btc: string, eth: string, label: string) {
  say(`price driver goto BTC ${btc}% ETH ${eth}% (${label})`);
  for (let i = 0; ; i++) {
    try {
      const out = execSync(`GOTO_TIMEOUT_S=700 ${BED} goto ${btc} ${eth} ${label}`, { cwd: WTDIR, env: process.env, encoding: "utf8", timeout: 900_000 });
      say(out.trim().split("\n").slice(-1)[0].slice(0, 220)); return;
    } catch (e: any) { if (i >= 3) throw e; say(`goto tool hiccup (${String(e?.message ?? e).split("\n")[0].slice(0, 80)}): retry ${i + 1}`); }   // transient RPC failure of his tool on a loaded host; the goto is idempotent
  }
}


/** one command of Toly's bed tool (`victim <name> <SYM> <long|short> <usd> <leverage>`, `flat <name> <SYM>`, ...): real fills against the vault's OracleAmm */
export function bedCmd(args: string, label = "") {
  say(`bed ${args}${label ? ` (${label})` : ""}`);
  const out = execSync(`${BED} ${args}`, { cwd: WTDIR, env: process.env, encoding: "utf8", timeout: 900_000 });
  say(out.trim().split("\n").slice(-1)[0].slice(0, 260));
}

/** simnet fixture (surfpool `surfnet_setAccount`, the cheatcode the other companion e2e files use): rewrite part of an account's data. */
export async function patchAccount(k: PublicKey, patch: (b: Buffer) => void) {
  const info = await conn.getAccountInfo(k, "confirmed"); if (!info) throw new Error(`no account ${k.toBase58()}`);
  const data = Buffer.from(info.data); patch(data);
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
    params: [k.toBase58(), { lamports: info.lamports, data: data.toString("hex"), owner: info.owner.toBase58(), executable: info.executable }] }) });
  const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`);
}
