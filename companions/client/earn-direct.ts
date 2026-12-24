/**
 * Client for Companions.EarnDirect (docs/earn-direct.md): senior / junior shares over one PercolatorVault position, no queue.
 * RequestExit hands shares in for a ticket; after `withdrawDelay` slots the owner alone sends Exit and is paid in that transaction; CancelExit
 * gives the shares back at any time. Account orders and layouts mirror Companions/EarnDirect.lean; ../client/earn-direct.vectors.txt pins
 * the bytes against the Rust driver that runs the program's tests.
 *
 * `pvIx` is upstream's own vault builder (`pvDeposit` / `pvWithdraw`) with the tranche PDA as depositor / owner and, on a vault with positions, its
 * markets, ammCtx and feeds; the PDA signs inside the program. Prices are only good in the slot they were made: put the vault's refresh
 * instructions in front, in the same transaction.
 */
import { PublicKey, TransactionInstruction, AccountMeta } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, createApproveInstruction } from "@solana/spl-token";

const w = (pubkey: PublicKey, isSigner = false): AccountMeta => ({ pubkey, isSigner, isWritable: true });
const r = (pubkey: PublicKey, isSigner = false): AccountMeta => ({ pubkey, isSigner, isWritable: false });
const BPF_UPGRADEABLE_LOADER = new PublicKey("BPFLoaderUpgradeab1e11111111111111111111111");
const SYSTEM_PROGRAM = new PublicKey("11111111111111111111111111111111");

export const ED_CFG_SIZE = 448;
export const ED_TICKET_SIZE = 104;
export const ED_PINS_SIZE = 72;
export const ED_MAGIC = { cfg: 0x54524445, ticket: 0x4b544445 } as const;
export const DERR = {
  progMismatch: 1000, dexMismatch: 1001, mintMismatch: 1002, pvMismatch: 1003, badPda: 1004, badParams: 1005, impaired: 1006, coverViolated: 1007,
  sharesZero: 1008, slippage: 1009, ticketMismatch: 1011, delayActive: 1012, badDestination: 1013, navMismatch: 1015, exitTooSmall: 1016,
  badTail: 1018, depositWindow: 1100, notUpgradeAuth: 1102, badPins: 1103, queuedVault: 1116, manyMarkets: 1118, belowMark: 1119, matcherOpen: 1120,
} as const;
export const Class = { senior: 0, junior: 1 } as const;

export const deriveEdPda = (prog: PublicKey, cfg: PublicKey) => PublicKey.findProgramAddressSync([Buffer.from("edrt"), cfg.toBuffer()], prog);
export const deriveEdPins = (prog: PublicKey) => PublicKey.findProgramAddressSync([Buffer.from("edpn")], prog);

/** upstream's account list with the tranche PDA as a non-signer (the program signs it by seeds) */
const pvTail = (pvIx: TransactionInstruction, pda: PublicKey): AccountMeta[] =>
  pvIx.keys.map((k) => (k.pubkey.equals(pda) ? { ...k, isSigner: false } : k));
const u64s = (head: number[], ...v: bigint[]) => {
  const d = Buffer.alloc(head.length + 8 * v.length);
  head.forEach((b, i) => d.writeUInt8(b, i));
  v.forEach((x, i) => d.writeBigUInt64LE(x, head.length + 8 * i));
  return d;
};

/** op 8: once per program, signed by its upgrade authority. */
export function edInitPins(tp: PublicKey, a: { authority: PublicKey; percolator: PublicKey; pvProgram: PublicKey }) {
  const [pins, bump] = deriveEdPins(tp);
  const programData = PublicKey.findProgramAddressSync([tp.toBuffer()], BPF_UPGRADEABLE_LOADER)[0];
  return new TransactionInstruction({ programId: tp, data: Buffer.from([8, bump]), keys: [
    w(pins), w(a.authority, true), r(tp), r(programData), r(a.percolator), r(a.pvProgram), r(SYSTEM_PROGRAM)] });
}

export interface EdParams { seniorTargetBps: bigint; juniorMinBps: bigint; withdrawDelay: bigint; juniorNotice: bigint; depositEvery: bigint; depositWindow: bigint }
/** What InitTranche will refuse (1005), in words; [] when the parameters are fine for a vault with this lockup. */
export function edParamProblems(p: EdParams, lockupSlots: bigint): string[] {
  const out: string[] = [], week = 1_512_000n;
  if (p.seniorTargetBps > 10_000n || p.juniorMinBps > 10_000n) out.push("a rate is over 100%");
  if (p.withdrawDelay <= lockupSlots || p.withdrawDelay > week) out.push("the wait must be above the vault's lockup and at most 7 days");
  if (p.depositEvery > week) out.push("the deposit cycle is over 7 days");
  if (p.depositWindow < 1n || 2n * (p.depositWindow + lockupSlots) > p.depositEvery) out.push("window plus lockup must be at most half of the cycle");
  if (2n * (p.withdrawDelay + p.depositEvery) > p.juniorNotice || p.juniorNotice > 6_480_000n) out.push("the notice must be at least twice wait plus cycle, and at most 30 days");
  return out;
}
/** op 0. The vault must have withdraw delay 0 (1116), at most 2 allowed markets (1118) and a bound matcher (1120). `cfg` signs. */
export function edInitTranche(tp: PublicKey, a: { cfg: PublicKey; percolator: PublicKey; dex: PublicKey; quoteMint: PublicKey; pvProgram: PublicKey; vault: PublicKey; receipt: PublicKey;
  seniorMint: PublicKey; juniorMint: PublicKey; vaultPfl: PublicKey } & EdParams) {
  const [pda, bump] = deriveEdPda(tp, a.cfg);
  return new TransactionInstruction({ programId: tp, data: u64s([0, bump, 0, 0, 0, 0, 0, 0], a.seniorTargetBps, a.juniorMinBps, a.withdrawDelay, a.juniorNotice, a.depositEvery, a.depositWindow), keys: [
    w(a.cfg, true), r(a.percolator), r(a.dex), r(a.quoteMint), r(a.pvProgram), r(a.vault), r(a.receipt), r(a.seniorMint), r(a.juniorMint), r(pda), r(a.vaultPfl), r(deriveEdPins(tp)[0])] });
}
/** op 2 (anybody). `extra`: open legs' markets; with positions open also ammCtx and one feed per market. */
export function edSync(tp: PublicKey, a: { cfg: PublicKey; vault: PublicKey; receipt: PublicKey; vaultPfl: PublicKey; percolator: PublicKey; extra?: PublicKey[] }) {
  return new TransactionInstruction({ programId: tp, data: Buffer.from([2]), keys: [
    w(a.cfg), r(a.vault), r(a.receipt), r(a.vaultPfl), r(a.percolator), ...(a.extra ?? []).map((k) => r(k))] });
}
/** What a senior accepts without being asked: the vault's price at most 0.1% below the mark (`edBelowMarkBps`). A gap costs about gap * seniorTargetBps of the deposit:
 *  here 0.03% at a target of 30%. */
export const ED_BELOW_MARK_BPS = 10n;
/** op 1: [Approve(userTok -> PDA), Deposit]. `minSharesOut` is required: 0n only on purpose. The first deposit of a tranche also needs the receipt's signature.
 *  `maxBelowMarkBps` (seniors only, default 0.1%): seniors earn nothing of a gain up to the mark, so show `edBelowMarkBps` and ask before you send more. */
export function edDeposit(tp: PublicKey, a: { cfg: PublicKey; user: PublicKey; userTok: PublicKey; shareMint: PublicKey; userShareTok: PublicKey; pvProgram: PublicKey;
  pvIx: TransactionInstruction; cls: number; amount: bigint; minSharesOut: bigint; maxBelowMarkBps?: bigint }): TransactionInstruction[] {
  const pda = deriveEdPda(tp, a.cfg)[0];
  return [createApproveInstruction(a.userTok, pda, a.user, a.amount),
    new TransactionInstruction({ programId: tp, data: u64s([1, a.cls, 0, 0, 0, 0, 0, 0], a.amount, a.minSharesOut, a.maxBelowMarkBps ?? ED_BELOW_MARK_BPS), keys: [
      w(a.cfg), r(a.user, true), w(a.shareMint), w(a.userShareTok), r(a.pvProgram), ...pvTail(a.pvIx, pda)] })];
}
/** op 3. `ticket`: a fresh 104 B account of the program, which signs. */
export function edRequestExit(tp: PublicKey, a: { cfg: PublicKey; ticket: PublicKey; user: PublicKey; userShareTok: PublicKey; shareMint: PublicKey; cls: number; shares: bigint }) {
  return new TransactionInstruction({ programId: tp, data: u64s([3, a.cls, 0, 0, 0, 0, 0, 0], a.shares), keys: [
    w(a.cfg), w(a.ticket, true), r(a.user, true), w(a.userShareTok), w(a.shareMint), r(TOKEN_PROGRAM_ID)] });
}
/** op 5 */
export function edCancelExit(tp: PublicKey, a: { cfg: PublicKey; ticket: PublicKey; user: PublicKey; shareMint: PublicKey; userShareTok: PublicKey }) {
  return new TransactionInstruction({ programId: tp, data: Buffer.from([5]), keys: [
    w(a.cfg), w(a.ticket), w(a.user, true), w(a.shareMint), w(a.userShareTok), r(TOKEN_PROGRAM_ID), r(deriveEdPda(tp, a.cfg)[0])] });
}
/** op 4. `pvIx` = `pvWithdraw` with owner = the PDA and destToken = a quote account of the ticket's owner. `shares` 0n = the whole ticket.
 *  `minOut` is required: take `edExitQuote(..).paid` less the user's tolerance. */
export function edExit(tp: PublicKey, a: { cfg: PublicKey; ticket: PublicKey; owner: PublicKey; pvProgram: PublicKey; pvIx: TransactionInstruction; shares: bigint; minOut: bigint }) {
  return new TransactionInstruction({ programId: tp, data: u64s([4], a.shares, a.minOut), keys: [
    w(a.cfg), w(a.ticket), w(a.owner, true), r(a.pvProgram), ...pvTail(a.pvIx, deriveEdPda(tp, a.cfg)[0])] });
}

const u = (b: Buffer, o: number) => b.readBigUInt64LE(o);
const k = (b: Buffer, o: number) => new PublicKey(b.subarray(o, o + 32));
export function parseEdCfg(b: Buffer) {
  if (b.length !== ED_CFG_SIZE || b.readUInt32LE(0) !== ED_MAGIC.cfg) throw new Error("not an EarnDirect tranche");
  return { version: b[4], pdaBump: b[5], percolator: k(b, 8), dex: k(b, 40), quoteMint: k(b, 72), pvProgram: k(b, 104), vault: k(b, 136), receipt: k(b, 168), vaultPfl: k(b, 200),
    seniorMint: k(b, 232), juniorMint: k(b, 264), seniorTargetBps: u(b, 296), juniorMinBps: u(b, 304), withdrawDelay: u(b, 312), juniorNotice: u(b, 320), depositEvery: u(b, 328),
    depositWindow: u(b, 336), seniorShares: u(b, 344), juniorShares: u(b, 352), seniorDead: u(b, 360), juniorDead: u(b, 368), seniorClaim: u(b, 376), markCap: u(b, 384), pendJ: u(b, 392),
    ticketSeq: u(b, 400), openTickets: u(b, 408), navLast: u(b, 416), lastSlot: u(b, 424), markShares: u(b, 432) };
}
export type EdCfg = ReturnType<typeof parseEdCfg>;
/** null when the account is not an open ticket. */
export function parseEdTicket(b: Buffer) {
  if (b.length !== ED_TICKET_SIZE || b.readUInt32LE(0) !== ED_MAGIC.ticket) return null;
  return { cls: b[4], cfg: k(b, 8), owner: k(b, 40), shares: u(b, 72), requestSlot: u(b, 80), ticketNo: u(b, 88), paid: u(b, 96) };
}

/** The vault as the program prices it: the receipt's shares, all shares, and paid capital (`capital + totalLockedMm` of the vault's portfolio). */
export interface EdVault { shares: bigint; totalShares: bigint; paidCapital: bigint }
const min = (a: bigint, b: bigint) => (a < b ? a : b);
/** The two classes' values now (the program's own arithmetic). Profit the vault has not been paid is in neither. */
export function edValues(c: Pick<EdCfg, "seniorShares" | "juniorShares" | "seniorDead" | "seniorClaim" | "markCap" | "markShares" | "seniorTargetBps">, v: EdVault) {
  const nav = v.totalShares === 0n ? 0n : (v.shares * v.paidCapital) / v.totalShares;
  const hw = c.markShares === 0n ? 0n : (v.shares * c.markCap) / c.markShares; // the tranche's vault shares at the mark's price
  let claim = c.seniorClaim;
  if (c.seniorShares > c.seniorDead && hw > 0n && nav > hw && nav > claim)
    claim += min((min(nav - hw, ((nav - hw) * claim) / hw) * c.seniorTargetBps) / 10_000n, nav - claim);
  const senior = min(nav, claim);
  return { nav, claim, senior, junior: nav - senior };
}
/** How many bps the vault's price has to rise before the seniors earn again: the least `maxBelowMarkBps` a senior deposit needs now. A tranche that never had a senior has no mark. A vault that lost everything takes no senior deposit: the largest u64. */
export function edBelowMarkBps(c: Pick<EdCfg, "markCap" | "markShares">, v: EdVault) {
  if (c.markShares === 0n) return 0n;
  const atMark = (v.totalShares * c.markCap) / c.markShares;
  if (v.paidCapital === 0n) return atMark === 0n ? 0n : (1n << 64n) - 1n;
  return atMark <= v.paidCapital ? 0n : ((atMark - v.paidCapital) * 10_000n + v.paidCapital - 1n) / v.paidCapital;
}
/** The shares a deposit of `amount` gets now and what they are worth right after it (0: refused): show `value` beside the amount and take `minSharesOut` from `shares`. The vault mints
 *  whole shares of its own, so on a vault with few, dear shares up to one of them (`paidCapital / totalShares`) is lost to its other holders. A class with
 *  few, dear shares (all juniors have left) rounds a small deposit down a lot. The vault
 *  refuses deposits while it has profit it has not been paid. */
export function edDepositQuote(c: EdCfg, v: EdVault, d: { cls: number; amount: bigint }) {
  const senior = d.cls === Class.senior, belowMarkBps = senior ? edBelowMarkBps(c, v) : 0n, none = { shares: 0n, value: 0n, belowMarkBps };
  const minted = v.paidCapital === 0n ? 0n : (d.amount * v.totalShares) / v.paidCapital;
  if (minted === 0n) return none;
  // the vault after it, with the tranche's old shares: its rounding lifts the price, and that rise is shared out first
  const totalShares = v.totalShares + minted, paidCapital = v.paidCapital + d.amount, x = edValues(c, { ...v, totalShares, paidCapital });
  if (x.nav < x.claim) return none;
  const paid = ((v.shares + minted) * paidCapital) / totalShares - x.nav;
  const [val, n] = senior ? [x.claim, c.seniorShares] : [x.junior, c.juniorShares];
  if (n === 0n) { const s = paid > 1_000n ? paid - 1_000n : 0n; return { shares: s, value: s, belowMarkBps }; }
  const shares = val === 0n ? 0n : (paid * n) / val;
  return { shares, value: (shares * (val + paid)) / (n + shares), belowMarkBps };
}
/** What an Exit of `shares` pays now, and when it can be sent. `coverHeld`: a junior can go before `freeSlot`. */
export function edExitQuote(c: EdCfg, v: EdVault, t: { cls: number; shares: bigint; requestSlot: bigint }) {
  const x = edValues(c, v);
  const [val, n] = t.cls === Class.senior ? [x.senior, c.seniorShares] : [x.junior, c.juniorShares];
  const value = n === 0n ? 0n : (t.shares * val) / n;
  const burn = v.paidCapital === 0n ? 0n : (value * v.totalShares) / v.paidCapital;
  const paid = v.totalShares === 0n ? 0n : (burn * v.paidCapital) / v.totalShares;
  const left = v.totalShares === burn ? 0n : ((v.shares - burn) * (v.paidCapital - paid)) / (v.totalShares - burn);
  const need = (x.claim * c.juniorMinBps + 9_999n) / 10_000n;
  const coverHeld = t.cls === Class.senior || (left > x.claim ? left - x.claim : 0n) >= need;
  return { value, burn, paid, readySlot: t.requestSlot + c.withdrawDelay, freeSlot: t.requestSlot + (t.cls === Class.senior ? c.withdrawDelay : c.juniorNotice), coverHeld };
}
/** From this slot of a cycle on (slot % depositEvery) nobody's deposit can still have the vault locked for the tranche. */
export const edAlwaysOpenFrom = (c: Pick<EdCfg, "depositWindow">, lockupSlots: bigint) => c.depositWindow + lockupSlots;
