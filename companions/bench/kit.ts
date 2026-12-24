/**
 * Measuring kit for bench/: runs a transaction in LiteSVM (e2e/rw/world.ts) and records what it costs.
 * One row per transaction: compute units, wire bytes, signatures, accounts, rent that the transaction locked or freed, base fee.
 * Keys are made from a fixed seed, so the numbers (a PDA search costs more CU for some keys) are the same on every run.
 */
import crypto from "node:crypto";
import { ComputeBudgetProgram, Keypair, PublicKey, TransactionInstruction } from "@solana/web3.js";
import { World } from "../e2e/rw/world.js";

export const LAMPORTS_PER_SIGNATURE = 5000;

let seedCounter = 0;
/** every Keypair.generate() after this call is a function of a counter */
export function deterministicKeys(tag = "percolator-bench-1224") {
  seedCounter = 0;
  (Keypair as unknown as { generate: () => Keypair }).generate = () =>
    Keypair.fromSeed(crypto.createHash("sha256").update(`${tag}/${seedCounter++}`).digest());
}

export interface Row {
  action: string;
  state: string;
  cu: number;
  bytes: number;
  sigs: number;
  accounts: number;
  ixs: number;
  rentNew: number;
  rentFreed: number;
  fee: number;
  /** compute units per program (as the logs report them) */
  programs: { program: string; cu: number }[];
}
export const rows: Row[] = [];

const CB = ComputeBudgetProgram.programId.toBase58();

/** how many distinct accounts and signers the transaction (compute-limit instruction included) has */
function shape(ixs: TransactionInstruction[], payer: PublicKey, signerKeys: Set<string>) {
  const keys = new Set<string>([payer.toBase58(), CB]);
  const signers = new Set<string>([payer.toBase58()]);
  for (const ix of ixs) {
    keys.add(ix.programId.toBase58());
    for (const k of ix.keys) { keys.add(k.pubkey.toBase58()); if (k.isSigner && signerKeys.has(k.pubkey.toBase58())) signers.add(k.pubkey.toBase58()); }
  }
  return { accounts: keys.size, sigs: signers.size };
}

/** Send `ixs` the way a wallet does (world.send) and record the row. Throws when the transaction is refused. */
export function measure(w: World, action: string, state: string, ixs: TransactionInstruction[], signers: Keypair[] = [], payer: Keypair = w.payer, record = true) {
  const touched = [...new Set(ixs.flatMap((ix) => ix.keys.map((k) => k.pubkey.toBase58())))];
  const snap = () => new Map(touched.map((k) => [k, w.has(new PublicKey(k)) ? Number((w.svm.getAccount(k as never) as { lamports: bigint }).lamports) : -1]));
  const before = snap();
  const r = w.send(ixs, signers, payer);
  if (!r.ok) throw new Error(`${action} [${state}] was refused: ${r.code ?? r.err}\n${r.logs.slice(-10).join("\n")}`);
  const after = snap();
  let rentNew = 0, rentFreed = 0;
  for (const k of touched) {
    const b = before.get(k)!, a = after.get(k)!;
    if (b <= 0 && a > 0) rentNew += a;
    if (b > 0 && a <= 0) rentFreed += b;
  }
  const have = new Set([payer, ...signers].map((k) => k.publicKey.toBase58()));
  const sh = shape(ixs, payer.publicKey, have);
  const row: Row = { action, state, cu: r.cu, bytes: r.bytes, sigs: sh.sigs, accounts: sh.accounts, ixs: ixs.length + 1, rentNew, rentFreed, fee: sh.sigs * LAMPORTS_PER_SIGNATURE, programs: r.perProgram };
  if (record) rows.push(row);
  return Object.assign(r, { row });
}

export const median = (v: number[]) => { const s = [...v].sort((a, b) => a - b), n = s.length; return n % 2 ? s[(n - 1) / 2] : Math.round((s[n / 2 - 1] + s[n / 2]) / 2); };

export interface Summary { action: string; n: number; cuMedian: number; cuWorst: number; cuBest: number; bytesWorst: number; sigs: number; accounts: number; ixs: number; rentNew: number; rentFreed: number; fee: number; states: string[] }

/** one line per action: median and worst over the states that were run */
export function summarise(all: Row[] = rows): Summary[] {
  const by = new Map<string, Row[]>();
  for (const r of all) by.set(r.action, [...(by.get(r.action) ?? []), r]);
  return [...by].map(([action, rs]) => ({
    action, n: rs.length,
    cuMedian: median(rs.map((r) => r.cu)), cuWorst: Math.max(...rs.map((r) => r.cu)), cuBest: Math.min(...rs.map((r) => r.cu)),
    bytesWorst: Math.max(...rs.map((r) => r.bytes)), sigs: Math.max(...rs.map((r) => r.sigs)), accounts: Math.max(...rs.map((r) => r.accounts)), ixs: Math.max(...rs.map((r) => r.ixs)),
    rentNew: Math.max(...rs.map((r) => r.rentNew)), rentFreed: Math.max(...rs.map((r) => r.rentFreed)), fee: Math.max(...rs.map((r) => r.fee)),
    states: rs.map((r) => r.state),
  }));
}
