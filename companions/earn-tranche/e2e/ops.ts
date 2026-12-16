/**
 * Tranche operations for the e2e files, for BOTH ABIs: v1 = the reviewed ELF c5aae797 (council lean-earn-r1; used only to
 * show the findings fail-first), v2 = the fixed program. Every PV leg is Toly's own builder (pvDeposit / pvRequestWithdraw /
 * pvWithdraw) with the tranche PDA as depositor / owner.
 */
import {
  Keypair, PublicKey, SystemProgram, TransactionInstruction,
} from "@solana/web3.js";
import {
  TOKEN_PROGRAM_ID, MINT_SIZE, createInitializeMintInstruction, createAssociatedTokenAccountIdempotentInstruction,
  createTransferInstruction, getAssociatedTokenAddressSync,
} from "@solana/spl-token";
import { parsePvVault, parsePvReceipt, pvDeposit, pvWithdraw, pvRequestWithdraw, PV_RECEIPT_SIZE } from "../../../work/percolator-cli-local/src/lean/index.js";
import {
  conn, funder, P, DEX, MINT, TP, PV, VAULT, LP, VA, acct, tokBal, supply, send, fresh,
} from "./lib.js";
import * as v2 from "../client/tranche.js";
import * as v1 from "../client/tranche-v1.js";

export const ABI = Number(process.env.ABI ?? "2");
export const isV2 = ABI === 2;
/** the ELF under test with the v2-family client: 3 = v3 (default), 2 = the reviewed v2 ELF d01e5d3a (Sync / LaunchBatch
 *  without the share mints; every other v3 change is an optional field the v2 ELF ignores) */
export const ELF_V = Number(process.env.ELF_V ?? "5");
export const isV5 = isV2 && ELF_V >= 5;
/** v5 launch schedule used by every e2e tranche (LaunchBatch only when slot % LAUNCH_EVERY < LAUNCH_WINDOW) */
export const LAUNCH_EVERY = BigInt(process.env.LAUNCH_EVERY ?? "30"), LAUNCH_WINDOW = BigInt(process.env.LAUNCH_WINDOW ?? "15");
const v3m = (t: Tranche) => (ELF_V >= 3 ? { seniorMint: t.sMint, juniorMint: t.jMint } : {});

export type User = { kp: Keypair; usdc: PublicKey };
export interface Tranche {
  name: string; cfgKp: Keypair; cfg: PublicKey; pda: PublicKey; bump: number; receiptKp: Keypair; receipt: PublicKey;
  sMint: PublicKey; jMint: PublicKey; trTok: PublicKey; first: boolean; vault: PublicKey; pvProg: PublicKey; pfl: PublicKey;
}
/** a normalised view of both cfg layouts */
export interface Cfg {
  version: number; seniorShares: bigint; juniorShares: bigint; seniorDead: bigint; juniorDead: bigint; seniorClaim: bigint; hwNav: bigint;
  seniorTargetBps: bigint; juniorMinBps: bigint; withdrawDelay: bigint; navLast: bigint;
  pendSenior: bigint; pendJunior: bigint; batchActive: bigint; batchUnlock: bigint; batchEligible: bigint; openTickets: bigint; exitWindow: bigint;
  ticketOpen: bigint; pvProgram: PublicKey;
  openClaim: bigint; snapSV: bigint; snapSS: bigint; snapJV: bigint; snapJS: bigint;
  tktPv: bigint; batchPv: bigint; openValue: bigint; launchEvery: bigint; launchWindow: bigint;
}
export function readCfg(b: Buffer): Cfg {
  if (isV2) { const c = v2.parseCfg(b); return { ...c, ticketOpen: c.openTickets }; }
  const c = v1.parseCfg(b);
  return { ...c, pendSenior: 0n, pendJunior: 0n, batchActive: c.ticketOpen, batchUnlock: 0n, batchEligible: c.ticketOpen, openTickets: c.ticketOpen, exitWindow: 0n,
    openClaim: 0n, snapSV: 0n, snapSS: 0n, snapJV: 0n, snapJS: 0n, tktPv: 0n, batchPv: 0n, openValue: 0n, launchEvery: 0n, launchWindow: 0n };
}
export const TERR = isV2 ? v2.TERR : ({ ...v2.TERR, ...(v1.TERR as any) } as typeof v2.TERR); // v1 run: v2 codes for the rows v1 has no code for
export const Class = v2.Class;
export const DEAD = v2.DEAD;
export const model = v2.model;

const rent = (n: number) => conn.getMinimumBalanceForRentExemption(n);
async function mintIxs(m: Keypair, authority: PublicKey) {
  return [SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: m.publicKey, lamports: await rent(MINT_SIZE), space: MINT_SIZE, programId: TOKEN_PROGRAM_ID }),
    createInitializeMintInstruction(m.publicKey, 6, authority, null)];
}

/** create mints / receipt / cfg and (optionally) init. `o.pvProg/vault/pfl` = a different PV deployment (F6). */
export async function makeTranche(name: string, p: { target: bigint; minBps: bigint; wd: bigint; window?: bigint; launchEvery?: bigint; launchWindow?: bigint },
  o: { init?: boolean; pvProg?: PublicKey; vault?: PublicKey; pfl?: PublicKey } = {}) {
  const cfgKp = Keypair.generate(), cfg = cfgKp.publicKey;
  const [pda, bump] = isV2 ? v2.deriveTranchePda(TP, cfg) : v1.deriveTranchePda(TP, cfg);
  const sMint = Keypair.generate(), jMint = Keypair.generate(), receiptKp = Keypair.generate();
  const pvProg = o.pvProg ?? PV, vault = o.vault ?? VAULT, pfl = o.pfl ?? LP;
  await send(await mintIxs(sMint, pda), [sMint]); await send(await mintIxs(jMint, pda), [jMint]);
  const trTok = getAssociatedTokenAddressSync(MINT, pda, true);
  if (!isV2) await send([createAssociatedTokenAccountIdempotentInstruction(funder.publicKey, trTok, pda, MINT)], []);
  const t: Tranche = { name, cfgKp, cfg, pda, bump, receiptKp, receipt: receiptKp.publicKey, sMint: sMint.publicKey, jMint: jMint.publicKey, trTok, first: true, vault, pvProg, pfl };
  if (o.init ?? true) await send(await initIxs(t, p), [cfgKp, receiptKp]);
  return t;
}
export async function initIxs(t: Tranche, p: { target: bigint; minBps: bigint; wd: bigint; window?: bigint; launchEvery?: bigint; launchWindow?: bigint }, o: { sMint?: PublicKey; jMint?: PublicKey } = {}) {
  const cfgIx = SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: t.cfg, lamports: await rent(isV2 ? v2.TRANCHE_CFG_SIZE : v1.TRANCHE_CFG_SIZE), space: isV2 ? v2.TRANCHE_CFG_SIZE : v1.TRANCHE_CFG_SIZE, programId: TP });
  const rcIx = SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: t.receipt, lamports: await rent(PV_RECEIPT_SIZE), space: PV_RECEIPT_SIZE, programId: t.pvProg });
  const base = { cfg: t.cfg, percolator: P, dex: DEX, quoteMint: MINT, pvProgram: t.pvProg, pvVault: t.vault, pvReceipt: t.receipt, seniorMint: o.sMint ?? t.sMint, juniorMint: o.jMint ?? t.jMint,
    pda: t.pda, pvPortfolio: t.pfl, bump: t.bump, seniorTargetBps: p.target, juniorMinBps: p.minBps, withdrawDelay: p.wd };
  const ix = isV2 ? v2.initTranche(TP, { ...base, exitWindow: p.window ?? 150n, launchEvery: p.launchEvery ?? LAUNCH_EVERY, launchWindow: p.launchWindow ?? LAUNCH_WINDOW }) : v1.initTranche(TP, base);
  return [cfgIx, rcIx, ix];
}

export const cfgOf = async (t: Tranche) => readCfg((await acct(t.cfg))!);
export interface Snap { nav: bigint; cap: bigint; totSh: bigint; recSh: bigint; pend: bigint; exitCap: bigint; cfg: Cfg; sSupply: bigint; jSupply: bigint; vs: bigint; vj: bigint; slot: number; lastDep: bigint }
/** chain-side view: v2 pool NAV = ALL receipt shares; v1 pool NAV = receipt shares - pending (its own rule) */
export async function snap(t: Tranche): Promise<Snap> {
  const v = parsePvVault((await acct(t.vault))!), lp = parsePortfolioCap(await acct(t.pfl)), rb = await acct(t.receipt);
  const rc = rb && rb.readUInt32LE(0) === 0x524c5650 ? parsePvReceipt(rb) : null;
  const cap = lp, recSh = rc?.shares ?? 0n, pend = rc?.pendingWithdrawShares ?? 0n;
  const cfg = await cfgOf(t);
  const nav = isV5 ? model.nav5(recSh, cfg.tktPv, cap, v.totalShares) : model.pvValue(isV2 ? recSh : recSh - pend, cap, v.totalShares);
  return { nav, cap, totSh: v.totalShares, recSh, pend, exitCap: rc?.exitCapPayout ?? 0n, cfg, sSupply: await supply(t.sMint), jSupply: await supply(t.jMint),
    vs: model.seniorVal(nav, cfg.seniorClaim), vj: model.juniorVal(nav, cfg.seniorClaim), slot: await conn.getSlot("confirmed"), lastDep: rc?.lastDepositSlot ?? 0n };
}
import { parsePortfolio } from "../../../work/percolator-cli-local/src/lean/index.js";
function parsePortfolioCap(b: Buffer) { const p = parsePortfolio(b); return p.capital + p.totalLockedMm; }

// ------------------------------------------------------------------ instructions (both ABIs)
export async function depositIxs(t: Tranche, u: User, shareTok: PublicKey, cls: number, amount: bigint, o: { minOut?: bigint; noFunding?: boolean; fromTok?: PublicKey } = {}) {
  const { pre, legs, spotAlign } = await fresh(true);
  const first = t.first;
  if (isV2) {
    const src = o.fromTok ?? u.usdc;
    const pvIx = pvDeposit(t.pvProg, VA, { vault: t.vault, receipt: t.receipt, owner: t.pda, vaultPortfolio: t.pfl, percolatorProgram: P, sourceToken: src, amount, receiptSigner: first, openLegMarkets: legs, spotAlign });
    const ixs = v2.deposit(TP, { cfg: t.cfg, user: u.kp.publicKey, userTok: src, shareMint: cls === Class.senior ? t.sMint : t.jMint, userShareTok: shareTok, pvProgram: t.pvProg, pvIx, pda: t.pda, cls, amount, minSharesOut: o.minOut });
    return { ixs: [...pre, ...(o.noFunding ? ixs.slice(1) : ixs)], signers: first ? [u.kp, t.receiptKp] : [u.kp], first };
  }
  const pvIx = pvDeposit(t.pvProg, VA, { vault: t.vault, receipt: t.receipt, owner: t.pda, vaultPortfolio: t.pfl, percolatorProgram: P, sourceToken: t.trTok, amount, receiptSigner: first, openLegMarkets: legs, spotAlign });
  const xfer = createTransferInstruction(u.usdc, t.trTok, u.kp.publicKey, amount);
  const ix = v1.deposit(TP, { cfg: t.cfg, user: u.kp.publicKey, shareMint: cls === Class.senior ? t.sMint : t.jMint, userShareTok: shareTok, pvProgram: t.pvProg, pvIx, pda: t.pda, cls, amount, minSharesOut: o.minOut });
  return { ixs: o.noFunding ? [...pre, ix] : [...pre, xfer, ix], signers: first ? [u.kp, t.receiptKp] : [u.kp], first };
}
export async function doDeposit(t: Tranche, u: User, shareTok: PublicKey, cls: number, amount: bigint) {
  const before = await snap(t);
  const d = await depositIxs(t, u, shareTok, cls, amount);
  await send(d.ixs, d.signers); t.first = false;
  const after = await snap(t);
  return { before, after, aEff: after.nav - before.nav };
}
export async function ticketIx(): Promise<Keypair> { return Keypair.generate(); }
export async function requestIxs(t: Tranche, u: User, shareTok: PublicKey, ticket: Keypair, cls: number, shares: bigint, o: { minClaim?: bigint } = {}) {
  const { pre, legs } = await fresh(true);
  const tk = SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: ticket.publicKey, lamports: await rent(v2.TICKET_SIZE), space: v2.TICKET_SIZE, programId: TP });
  const shareMint = cls === Class.senior ? t.sMint : t.jMint;
  if (isV2) {
    const ix = v2.requestExit(TP, { cfg: t.cfg, ticket: ticket.publicKey, user: u.kp.publicKey, userShareTok: shareTok, shareMint, vault: t.vault, receipt: t.receipt, vaultPfl: t.pfl, percolator: P, markets: legs, cls, shares, minClaim: o.minClaim });
    return { ixs: [...pre, tk, ix], signers: [u.kp, ticket] };
  }
  const pvIx = pvRequestWithdraw(t.pvProg, { vault: t.vault, receipt: t.receipt, owner: t.pda, vaultPortfolio: t.pfl, percolatorProgram: P, shares: 1n, openLegMarkets: legs });
  const ix = v1.requestExit(TP, { cfg: t.cfg, ticket: ticket.publicKey, user: u.kp.publicKey, userShareTok: shareTok, shareMint, pvProgram: t.pvProg, pvIx, pda: t.pda, cls, shares, minClaim: o.minClaim });
  return { ixs: [...pre, tk, ix], signers: [u.kp, ticket] };
}
/** v2 only: LaunchBatch (permissionless). v5: only in the launch window (`slot % launchEvery < launchWindow`); unless
 *  `o.anySlot`, this waits until the window has at least 6 slots left before returning the instructions. */
export async function launchIxs(t: Tranche, o: { anySlot?: boolean } = {}) {
  const { pre, legs } = await fresh(true);
  const pvIx = pvRequestWithdraw(t.pvProg, { vault: t.vault, receipt: t.receipt, owner: t.pda, vaultPortfolio: t.pfl, percolatorProgram: P, shares: 1n, openLegMarkets: legs });
  if (isV5 && !o.anySlot) await waitLaunchWindow(t);
  return [...pre, v2.launchBatch(TP, { cfg: t.cfg, pvProgram: t.pvProg, pvIx, pda: t.pda, ...v3m(t) })];
}
/** v5: wait until `slot % launchEvery` is inside the window with >= 6 slots of room (or, with `outside`, outside it with >= 4 slots of room) */
export async function waitLaunchWindow(t: Tranche, outside = false) {
  const c = await cfgOf(t), E = c.launchEvery || 1n, W = c.launchWindow || 1n;
  for (let i = 0; i < 400; i++) {
    const s = BigInt(await conn.getSlot("confirmed")), m = s % E;
    if (!outside && m + 6n <= W) return s;
    if (outside && m >= W && m + 4n <= E) return s;
    await new Promise((r) => setTimeout(r, 150));
  }
  throw new Error("launch window wait timed out");
}
export const closeIx = (t: Tranche) => v2.closeBatch(TP, { cfg: t.cfg, pvProgram: t.pvProg, vault: t.vault, receipt: t.receipt, pda: t.pda });
export async function completeIxs(t: Tranche, ticket: PublicKey, ownerWallet: PublicKey, destTok: PublicKey, cls: number, o: { maxPay?: bigint; ownerSigns?: boolean } = {}) {
  const { pre, legs, spotAlign } = await fresh(true);
  const pvIx = pvWithdraw(t.pvProg, VA, { vault: t.vault, receipt: t.receipt, owner: t.pda, vaultPortfolio: t.pfl, percolatorProgram: P, destToken: destTok, burnShares: 1n, openLegMarkets: legs, spotAlign });
  if (isV2) return [...pre, v2.completeExit(TP, { cfg: t.cfg, ticket, ownerWallet, shareMint: cls === Class.senior ? t.sMint : t.jMint, pvProgram: t.pvProg, pvIx, pda: t.pda, ...o })];
  return [...pre, v1.completeExit(TP, { cfg: t.cfg, ticket, ownerWallet, pvProgram: t.pvProg, pvIx, pda: t.pda })];
}
export async function cancelIxs(t: Tranche, ticket: PublicKey, u: User, shareTok: PublicKey, cls: number) {
  const shareMint = cls === Class.senior ? t.sMint : t.jMint;
  if (isV5) { const f = await fresh(true); return [...f.pre, v2.cancelExit(TP, { cfg: t.cfg, ticket, user: u.kp.publicKey, shareMint, userShareTok: shareTok, pda: t.pda, vault: t.vault, receipt: t.receipt, vaultPfl: t.pfl, percolator: P, markets: f.legs })]; }
  if (isV2) return [v2.cancelExit(TP, { cfg: t.cfg, ticket, user: u.kp.publicKey, shareMint, userShareTok: shareTok, pda: t.pda })];
  const f = await fresh(true);
  return [...f.pre, v1.cancelExit(TP, { cfg: t.cfg, ticket, user: u.kp.publicKey, shareMint, userShareTok: shareTok, pvProgram: t.pvProg, vault: t.vault, receipt: t.receipt, pda: t.pda, vaultPfl: t.pfl, percolator: P, markets: f.legs })];
}
export async function syncIxs(t: Tranche, receipt = t.receipt) {
  const f = await fresh(true);
  return [...f.pre, (isV2 ? v2.sync : v1.sync)(TP, { cfg: t.cfg, vault: t.vault, receipt, vaultPfl: t.pfl, percolator: P, markets: f.legs, ...(isV2 ? v3m(t) : {}) })];
}
/** the batch unlock slot of v2 (or the ticket's own unlock on v1) */
export async function unlockOf(t: Tranche, ticket: PublicKey): Promise<bigint> {
  if (isV2) return (await cfgOf(t)).batchUnlock;
  return v1.parseTicket((await acct(ticket))!)!.unlockSlot;
}
export const parseTicketAny = (b: Buffer) => (isV2 ? v2.parseTicket(b) : v1.parseTicket(b));
export { tokBal };
