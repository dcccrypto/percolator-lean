/** Independent reference of the Agave v4.4.2 transaction fee for a legacy or v0 (no address lookup table) message, written from the Agave
 *  source and NOT from client/custody.ts: this file imports nothing (no web3.js, no client). Programs are base58 strings, data is bytes.
 *  Used by custody-fee-fuzz.ts as the reference for `agaveFee` and for the fee guard of `checkSaleTransaction`.
 *
 *  Source files (agave v4.4.2; each hash-checked against the GitHub tag by the council r17 risk seat, evidence
 *  seats/risk-evidence/agave-src-hash-check-r17.out) and the lines this reference follows:
 *   fee/src/lib.rs:42-56                                   calculate_signature_fee: (transaction signatures + ed25519 + secp256k1 + secp256r1
 *                                                          instruction signatures) saturating_add, x lamports_per_signature saturating_mul
 *   runtime/src/bank/check_transactions.rs:159-161         lamports_per_signature = fee_structure default (5000)
 *   runtime-transaction/src/signature_details.rs:30-52     process_instruction, top-level instructions only
 *                                         :71-74           get_num_signatures_in_instruction = data.first() or 0 if empty
 *                                         :112-122         check_program_id (the three precompile program ids)
 *   compute-budget-instruction/src/compute_budget_instruction_details.rs
 *                                         :60-98           each ComputeBudget instruction is parsed with borsh try_from_slice_unchecked
 *                                                          (trailing bytes allowed, empty / unknown / short data is an error, a duplicate is an error)
 *                                         :105-145         heap size must be 32 KiB..256 KiB and a multiple of 1024; loaded-accounts limit 0 is an error
 *                                         :122-128         compute unit limit = requested or default, min(., 1_400_000)
 *                                         :196-218         default limit = (builtin + not-yet-migrated builtin) x 3000 + (non-builtin + migrated) x 200000,
 *                                                          counts saturate (u16), the products and the sum saturate (u32)
 *   builtins-default-costs/src/lib.rs:94-120               MIGRATING builtins: Vote only; NON_MIGRATING builtins: System, ComputeBudget,
 *                                                          BPFLoaderUpgradeable, BPFLoader (v1), BPFLoader2, LoaderV4, secp256k1, ed25519.
 *                                                          Token, Token-2022, ATA and secp256r1 are NOT builtins (200000 CU default).
 *   compute-budget/src/compute_budget_limits.rs:56-69      priority fee = ceil(price x limit / 1_000_000), saturating to u64::MAX
 *   program-runtime/src/execution_budget.rs:26,31,34       MAX_COMPUTE_UNIT_LIMIT 1_400_000, defaults 200_000 / 3_000
 *   runtime-transaction/src/transaction_meta.rs:158-173    a v1 message takes its priority fee from the message config (not modelled here)
 *  Rent and loaded-accounts data fees are not part of this fee. An instruction list Agave rejects before charging a fee comes back as
 *  { rej }. A Vote-program instruction without SetComputeUnitLimit has a default cost that depends on a feature gate the message does not show
 *  (`amb`): both outcomes are computed and `fee` is the one with the migrated-Vote rule off, `feeMax` the larger of the two. */
export const U64 = (1n << 64n) - 1n, U32 = (1n << 32n) - 1n;
const sat64 = (x: bigint) => (x > U64 ? U64 : x);
const SYS = "11111111111111111111111111111111", CB = "ComputeBudget111111111111111111111111111111", LUP = "BPFLoaderUpgradeab1e11111111111111111111111",
  LD1 = "BPFLoader1111111111111111111111111111111111", LD2 = "BPFLoader2111111111111111111111111111111111", LV4 = "LoaderV411111111111111111111111111111111111",
  K1 = "KeccakSecp256k11111111111111111111111111111", ED = "Ed25519SigVerify111111111111111111111111111", R1 = "Secp256r1SigVerify1111111111111111111111111",
  VOTE = "Vote111111111111111111111111111111111111111";
export const REF_IDS = { SYS, CB, LUP, LD1, LD2, LV4, K1, ED, R1, VOTE };
const REF_NONMIG = new Set([SYS, CB, LUP, LD2, LD1, LV4, K1, ED]);
const REF_MIG = new Set([VOTE]);
const REF_PRE: Record<string, string> = { [K1]: "k1", [ED]: "ed", [R1]: "r1" };
export const LAMPORTS_PER_SIGNATURE_REF = 5000n;
export type RefIx = { prog: string; data: Uint8Array };
export type Ref = { rej: string } | { limit: bigint; prio: bigint; fee: bigint; feeMax: bigint; amb: boolean; pre: bigint };
const rd32 = (d: Uint8Array) => BigInt(d[1] | (d[2] << 8) | (d[3] << 16)) | (BigInt(d[4]) << 24n);
const rd64 = (d: Uint8Array) => { let x = 0n; for (let i = 8; i >= 1; i--) x = (x << 8n) | BigInt(d[i]); return x; };
/** cbOverride: the (limit, price) a caller of `agaveFee` passes, instead of parsing ComputeBudget instructions out of `ixs` */
export function agaveRef(nSig: number, ixs: RefIx[], cbOverride?: { lim: bigint | null; price: bigint | null }): Ref {
  let pre = 0n;
  for (const ix of ixs) if (REF_PRE[ix.prog]) pre = (pre + BigInt(ix.data.length ? ix.data[0] : 0)) & U64;   // wrapping_add of first() or 0
  let lim: bigint | null = null, price: bigint | null = null, heap: bigint | null = null, loaded: bigint | null = null;
  if (cbOverride) { lim = cbOverride.lim; price = cbOverride.price; }
  else for (const ix of ixs) {
    if (ix.prog !== CB) continue; const d = ix.data;
    if (d.length < 1) return { rej: "cb-empty" };
    const v = d[0];
    if (v === 0 || v > 4) return { rej: "cb-invalid" };
    if (d.length < (v === 3 ? 9 : 5)) return { rej: "cb-short" };
    if (v === 1) { if (heap !== null) return { rej: "dup" }; heap = rd32(d); }
    if (v === 2) { if (lim !== null) return { rej: "dup" }; lim = rd32(d); }
    if (v === 3) { if (price !== null) return { rej: "dup" }; price = rd64(d); }
    if (v === 4) { if (loaded !== null) return { rej: "dup" }; loaded = rd32(d); }
  }
  if (heap !== null && !(heap >= 32768n && heap <= 262144n && heap % 1024n === 0n)) return { rej: "heap" };
  if (loaded !== null && loaded === 0n) return { rej: "loaded0" };
  const def = (voteMigrated: boolean) => {
    let nb = 0, nn = 0, nm = 0;
    for (const ix of ixs) { if (REF_NONMIG.has(ix.prog)) nb++; else if (REF_MIG.has(ix.prog)) nm++; else nn++; }
    nb = Math.min(nb, 65535); nn = Math.min(nn, 65535); nm = Math.min(nm, 65535);
    const c32 = (x: bigint) => (x > U32 ? U32 : x);
    const b = BigInt(voteMigrated ? nb : nb + nm), o = BigInt(voteMigrated ? nn + nm : nn);
    return c32(c32(b * 3000n) + c32(o * 200000n));
  };
  const amb = lim === null && ixs.some((x) => REF_MIG.has(x.prog));
  const out = (l0: bigint) => {
    const l = l0 < 1_400_000n ? l0 : 1_400_000n, p = price ?? 0n;
    const prio = sat64((p * l + 999_999n) / 1_000_000n), sig = sat64(sat64(BigInt(nSig) + pre) * LAMPORTS_PER_SIGNATURE_REF);
    return { limit: l, prio, fee: sat64(sig + prio) };
  };
  const a = out(lim ?? def(false)), b = lim === null ? out(def(true)) : a;
  return { ...a, feeMax: a.fee > b.fee ? a.fee : b.fee, amb, pre };
}
/** the guard decision the buyer-side check must reach when the buyer pays the fee and no ComputeBudget instruction is itself flagged:
 *  "unknown" (fee not fixed by the message), "flag" (fee above the cap), or "ok" (no fee problem) */
export function refGuard(r: Ref, cap: bigint): "unknown" | "flag" | "ok" | "agave-rejects" {
  if ("rej" in r) return "agave-rejects";
  if (r.amb) return "unknown";
  return r.fee > cap ? "flag" : "ok";
}
