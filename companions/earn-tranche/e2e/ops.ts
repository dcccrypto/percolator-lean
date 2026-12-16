/**
 * Tranche operations for the e2e files on Toly's live AMM vault (tranche-e2e / findings / r2 / r3 / gate), v6 ABI
 * (council lean-earn-r5, lane lean-earn-fix5): client/tranche.ts. Every PV leg is Toly's own builder (pvDeposit /
 * pvRequestWithdraw / pvWithdraw) with the tranche PDA as depositor / owner, after his live-mark machinery (`fresh`).
 * v6 in short: RequestExit escrows class shares (no price); CancelExit returns them while unlaunched; LaunchBatch (in a
 * window, after a spot-aligned Sync in the same transaction) converts each class's escrowed group at the class price of
 * that slot; CompleteExit materialises a launched ticket and pays exactly PV's payout. Class prices use the anticipated
 * NAV (`model.ancNav`, D3).
 * The earlier ABIs (v1 ELF c5aae797, v2..v5) are no longer driven from here: their fail-first evidence is in the old run
 * logs, and the v5 fail-first rows of council r5 run from flat.ts (tranche-r5-e2e.ts). `ELF_V`, `isV5`, `Class`, `model`
 * stay exported for tranche-r4-e2e.ts / tranche-prop-e2e.ts.
 */
import { Keypair, PublicKey, SystemProgram, TransactionInstruction } from "@solana/web3.js";
import {
  TOKEN_PROGRAM_ID, MINT_SIZE, createInitializeMintInstruction, createAssociatedTokenAccountIdempotentInstruction, getAssociatedTokenAddressSync,
} from "@solana/spl-token";
import { parsePvVault, parsePvReceipt, parsePortfolio, pvDeposit, pvWithdraw, pvRequestWithdraw, PV_RECEIPT_SIZE } from "../../../work/percolator-cli-local/src/lean/index.js";
import { conn, funder, P, DEX, MINT, TP, PV, VAULT, LP, VA, acct, tokBal, supply, send, fresh } from "./lib.js";
import * as v6 from "../client/tranche.js";

export const ABI = Number(process.env.ABI ?? "2");
export const isV2 = ABI === 2;
/** the ELF under test: 6 = v6 (default; the only ABI this file drives) */
export const ELF_V = Number(process.env.ELF_V ?? "6");
export const isV5 = isV2 && ELF_V >= 5;
export const isV6 = isV2 && ELF_V >= 6;
/** launch schedule of every e2e tranche here (LaunchBatch only when slot % LAUNCH_EVERY < LAUNCH_WINDOW; v6: window < every) */
export const LAUNCH_EVERY = BigInt(process.env.LAUNCH_EVERY ?? "30"), LAUNCH_WINDOW = BigInt(process.env.LAUNCH_WINDOW ?? "15");
/** the suites on this file are v6 only */
export function requireV6(file: string) { if (!isV6) { console.error(`${file} drives the v6 ABI only (ABI=2, ELF_V>=6; got ABI ${ABI} ELF_V ${ELF_V})`); process.exit(2); } }

export type User = { kp: Keypair; usdc: PublicKey };
export interface Tranche {
  name: string; cfgKp: Keypair; cfg: PublicKey; pda: PublicKey; bump: number; receiptKp: Keypair; receipt: PublicKey;
  sMint: PublicKey; jMint: PublicKey; trTok: PublicKey; cashTok: PublicKey; first: boolean; vault: PublicKey; pvProg: PublicKey; pfl: PublicKey;
}
/** the v6 cfg plus the older names the suites use (pendSenior / pendJunior = the escrowed shares, ticketOpen = openTickets) */
export type Cfg = v6.TrancheCfg & { pendSenior: bigint; pendJunior: bigint; ticketOpen: bigint };
export function readCfg(b: Buffer): Cfg { const c = v6.parseCfg(b); return { ...c, pendSenior: c.pendS, pendJunior: c.pendJ, ticketOpen: c.openTickets }; }
export const TERR = v6.TERR;
export const Class = v6.Class;
export const DEAD = v6.DEAD;
export const model = v6.model;
export const mx = (a: bigint, b: bigint) => (a > b ? a : b);
export const mn = (a: bigint, b: bigint) => (a < b ? a : b);
/** PV value of `x` PV shares at PV's live price (floor(x*cap/T)) */
export const pvValue = (x: bigint, cap: bigint, T: bigint) => (T === 0n ? 0n : (x * cap) / T);

const rent = (n: number) => conn.getMinimumBalanceForRentExemption(n);
async function mintIxs(m: Keypair, authority: PublicKey) {
  return [SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: m.publicKey, lamports: await rent(MINT_SIZE), space: MINT_SIZE, programId: TOKEN_PROGRAM_ID }),
    createInitializeMintInstruction(m.publicKey, 6, authority, null)];
}

export type Params = { target: bigint; minBps: bigint; wd: bigint; window?: bigint; launchEvery?: bigint; launchWindow?: bigint };
/** create mints / cash account / receipt / cfg and (optionally) init. `o.pvProg/vault/pfl` = a different PV deployment (F6). */
export async function makeTranche(name: string, p: Params, o: { init?: boolean; pvProg?: PublicKey; vault?: PublicKey; pfl?: PublicKey } = {}) {
  const cfgKp = Keypair.generate(), cfg = cfgKp.publicKey;
  const [pda, bump] = v6.deriveTranchePda(TP, cfg);
  const sMint = Keypair.generate(), jMint = Keypair.generate(), receiptKp = Keypair.generate();
  const pvProg = o.pvProg ?? PV, vault = o.vault ?? VAULT, pfl = o.pfl ?? LP;
  await send(await mintIxs(sMint, pda), [sMint]); await send(await mintIxs(jMint, pda), [jMint]);
  const cashTok = getAssociatedTokenAddressSync(MINT, pda, true);
  await send([createAssociatedTokenAccountIdempotentInstruction(funder.publicKey, cashTok, pda, MINT)], []);
  const t: Tranche = { name, cfgKp, cfg, pda, bump, receiptKp, receipt: receiptKp.publicKey, sMint: sMint.publicKey, jMint: jMint.publicKey, trTok: cashTok, cashTok, first: true, vault, pvProg, pfl };
  if (o.init ?? true) await send(await initIxs(t, p), [cfgKp, receiptKp]);
  return t;
}
export async function initIxs(t: Tranche, p: Params, o: { sMint?: PublicKey; jMint?: PublicKey } = {}) {
  const cfgIx = SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: t.cfg, lamports: await rent(v6.TRANCHE_CFG_SIZE), space: v6.TRANCHE_CFG_SIZE, programId: TP });
  const rcIx = SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: t.receipt, lamports: await rent(PV_RECEIPT_SIZE), space: PV_RECEIPT_SIZE, programId: t.pvProg });
  const ix = v6.initTranche(TP, { cfg: t.cfg, percolator: P, dex: DEX, quoteMint: MINT, pvProgram: t.pvProg, pvVault: t.vault, pvReceipt: t.receipt, seniorMint: o.sMint ?? t.sMint, juniorMint: o.jMint ?? t.jMint,
    pda: t.pda, pvPortfolio: t.pfl, bump: t.bump, seniorTargetBps: p.target, juniorMinBps: p.minBps, withdrawDelay: p.wd,
    exitWindow: p.window ?? 150n, launchEvery: p.launchEvery ?? LAUNCH_EVERY, launchWindow: p.launchWindow ?? LAUNCH_WINDOW, cashTok: t.cashTok });
  return [cfgIx, rcIx, ix];
}

export const cfgOf = async (t: Tranche) => readCfg((await acct(t.cfg))!);
export interface Snap {
  nav: bigint; cap: bigint; totSh: bigint; recSh: bigint; pend: bigint; exitCap: bigint; snapOn: boolean; cfg: Cfg; sSupply: bigint; jSupply: bigint;
  /** the class share counts the program prices with: supply + dead + escrowed (v6c: junior + `jBack`, the escrowed shares of
   *  a partially launched junior group owed back to their holders, still junior class shares until op 11 mints them) */
  S: bigint; Sj: bigint; vs: bigint; vj: bigint; slot: number; lastDep: bigint;
}
const pflCap = (b: Buffer) => { const p = parsePortfolio(b); return p.capital + p.totalLockedMm; };
/** chain-side view: the class NAV is the anticipated NAV of the receipt's non-ticket PV shares (`ancNavNat`, D3) */
export async function snap(t: Tranche): Promise<Snap> {
  const v = parsePvVault((await acct(t.vault))!), cap = pflCap((await acct(t.pfl))!), rb = await acct(t.receipt);
  const rc = rb && rb.readUInt32LE(0) === 0x524c5650 ? parsePvReceipt(rb) : null;
  const recSh = rc?.shares ?? 0n, pend = rc?.pendingWithdrawShares ?? 0n, exitCap = rc?.exitCapPayout ?? 0n, snapOn = v.withdrawDelaySlots > 0n;
  const cfg = await cfgOf(t);
  const nav = rc ? model.ancNav(snapOn, recSh, cfg.tktPv, cap, v.totalShares, pend, exitCap) : 0n;
  const sSupply = await supply(t.sMint), jSupply = await supply(t.jMint);
  return { nav, cap, totSh: v.totalShares, recSh, pend, exitCap, snapOn, cfg, sSupply, jSupply, S: sSupply + cfg.seniorDead + cfg.pendS, Sj: jSupply + cfg.juniorDead + cfg.pendJ + cfg.jBack,
    vs: model.seniorVal(nav, cfg.seniorClaim), vj: model.juniorVal(nav, cfg.seniorClaim), slot: await conn.getSlot("confirmed"), lastDep: rc?.lastDepositSlot ?? 0n };
}

// ------------------------------------------------------------------ instructions
export async function depositIxs(t: Tranche, u: User, shareTok: PublicKey, cls: number, amount: bigint, o: { minOut?: bigint; noFunding?: boolean; fromTok?: PublicKey } = {}) {
  const { pre, legs, spotAlign } = await fresh(true);
  const first = t.first, src = o.fromTok ?? u.usdc;
  const pvIx = pvDeposit(t.pvProg, VA, { vault: t.vault, receipt: t.receipt, owner: t.pda, vaultPortfolio: t.pfl, percolatorProgram: P, sourceToken: src, amount, receiptSigner: first, openLegMarkets: legs, spotAlign });
  const ixs = v6.deposit(TP, { cfg: t.cfg, user: u.kp.publicKey, userTok: src, shareMint: cls === Class.senior ? t.sMint : t.jMint, userShareTok: shareTok, pvProgram: t.pvProg, pvIx, pda: t.pda, cls, amount, minSharesOut: o.minOut });
  return { ixs: [...pre, ...(o.noFunding ? ixs.slice(1) : ixs)], signers: first ? [u.kp, t.receiptKp] : [u.kp], first };
}
export async function doDeposit(t: Tranche, u: User, shareTok: PublicKey, cls: number, amount: bigint) {
  const before = await snap(t);
  const d = await depositIxs(t, u, shareTok, cls, amount);
  await send(d.ixs, d.signers); t.first = false;
  const after = await snap(t);
  return { before, after, aEff: after.nav - before.nav };
}
/** v6 RequestExit (escrow). A junior request carries the PV accounts + the legs (its cover check reads a fresh NAV), so the
 *  live-mark instructions go in front; a senior request has no PV account. */
export async function requestIxs(t: Tranche, u: User, shareTok: PublicKey, ticket: Keypair, cls: number, shares: bigint) {
  const tk = SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: ticket.publicKey, lamports: await rent(v6.TICKET_SIZE), space: v6.TICKET_SIZE, programId: TP });
  const shareMint = cls === Class.senior ? t.sMint : t.jMint;
  const f = cls === Class.junior ? await fresh(true) : { pre: [] as TransactionInstruction[], legs: [] as PublicKey[] };
  const ix = v6.requestExit(TP, { cfg: t.cfg, ticket: ticket.publicKey, user: u.kp.publicKey, userShareTok: shareTok, shareMint, vault: t.vault, receipt: t.receipt, vaultPfl: t.pfl, percolator: P, markets: f.legs, cls, shares });
  return { ixs: [...f.pre, tk, ix], signers: [u.kp, ticket] };
}
/** v6 LaunchBatch: [live mark + refreshes, Sync(spot), LaunchBatch] in ONE transaction (the launch needs a spot-aligned Sync
 *  in its own slot, 1114). Unless `o.anySlot`, waits until the window has >= 6 slots left before returning. `o.noSpot`: the
 *  Sync without the spot flag (the 1114 row). */
export async function launchIxs(t: Tranche, o: { anySlot?: boolean; noSpot?: boolean } = {}) {
  const { pre, legs, spotAlign } = await fresh(true);
  const pvIx = pvRequestWithdraw(t.pvProg, { vault: t.vault, receipt: t.receipt, owner: t.pda, vaultPortfolio: t.pfl, percolatorProgram: P, shares: 1n, openLegMarkets: legs });
  const sy = v6.sync(TP, { cfg: t.cfg, vault: t.vault, receipt: t.receipt, vaultPfl: t.pfl, percolator: P, markets: legs, seniorMint: t.sMint, juniorMint: t.jMint,
    spot: o.noSpot ? undefined : (spotAlign ?? {}) });
  if (!o.anySlot) await waitLaunchWindow(t);
  return [...pre, sy, v6.launchBatch(TP, { cfg: t.cfg, pvProgram: t.pvProg, pvIx, pda: t.pda, seniorMint: t.sMint, juniorMint: t.jMint })];
}
/** wait until `slot % launchEvery` is inside the window with >= 6 slots of room (or, with `outside`, outside it with >= 4 slots of room) */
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
export const closeIx = (t: Tranche) => v6.closeBatch(TP, { cfg: t.cfg, pvProgram: t.pvProg, vault: t.vault, receipt: t.receipt, pda: t.pda, vaultPfl: t.pfl });
/** v6 CompleteExit. `maxShares` > 0: a partial of that many of the ticket's PV shares. v6c: a junior ticket of a partially
 *  launched group (its view has `back > 0`) is refused 1111 until op 11 minted its rest back, so op 11 goes first in the
 *  same transaction (`o.noMaterialize`: leave it out, the 1111 row). */
export async function completeIxs(t: Tranche, ticket: PublicKey, ownerWallet: PublicKey, destTok: PublicKey, cls: number, o: { maxShares?: bigint; ownerSigns?: boolean; noMaterialize?: boolean } = {}) {
  const tv = o.noMaterialize ? null : await ticketView(t, ticket);
  const mat = tv && tv.state === 0 && tv.launched && tv.back > 0n ? [materializeIx(t, ticket, ownerWallet)] : [];
  const { pre, legs, spotAlign } = await fresh(true);
  const pvIx = pvWithdraw(t.pvProg, VA, { vault: t.vault, receipt: t.receipt, owner: t.pda, vaultPortfolio: t.pfl, percolatorProgram: P, destToken: destTok, burnShares: 1n, openLegMarkets: legs, spotAlign });
  return [...pre, ...mat, v6.completeExit(TP, { cfg: t.cfg, ticket, ownerWallet, shareMint: cls === Class.senior ? t.sMint : t.jMint, pvProgram: t.pvProg, pvIx, pda: t.pda,
    maxShares: o.maxShares, ownerSigns: o.ownerSigns })];
}
/** v6 CancelExit (7 accounts, no PV account). Refused in the request's own slot: callers wait a slot. */
export function cancelIxs(t: Tranche, ticket: PublicKey, u: User, shareTok: PublicKey, cls: number) {
  return [v6.cancelExit(TP, { cfg: t.cfg, ticket, user: u.kp.publicKey, shareMint: cls === Class.senior ? t.sMint : t.jMint, userShareTok: shareTok, pda: t.pda })];
}
/** v6b: the owner's junior ATA receives the rest of a partially launched junior ticket (ignored when nothing is owed) */
export const materializeIx = (t: Tranche, ticket: PublicKey, ownerWallet: PublicKey) => v6.materialize(TP, { cfg: t.cfg, ticket, ownerWallet,
  back: { juniorMint: t.jMint, ownerShareTok: getAssociatedTokenAddressSync(t.jMint, ownerWallet), pda: t.pda } });
export async function syncIxs(t: Tranche, receipt = t.receipt, o: { spot?: boolean } = {}) {
  const f = await fresh(true);
  return [...f.pre, v6.sync(TP, { cfg: t.cfg, vault: t.vault, receipt, vaultPfl: t.pfl, percolator: P, markets: f.legs, seniorMint: t.sMint, juniorMint: t.jMint, spot: o.spot ? (f.spotAlign ?? {}) : undefined })];
}
export async function unlockOf(t: Tranche, _ticket?: PublicKey): Promise<bigint> { return (await cfgOf(t)).batchUnlock; }
export const parseTicketAny = (b: Buffer) => v6.parseTicket(b);
export async function waitNextSlot() { const s = await conn.getSlot("confirmed"); for (let i = 0; i < 100 && (await conn.getSlot("confirmed")) <= s; i++) await new Promise((r) => setTimeout(r, 100)); }

/** A ticket as the program will see it: a launched, not yet materialised ticket gets its pro-rata part of its group
 *  (`matNat`: PV shares, launch value), exactly what CompleteExit / Materialize would write. v6c: a junior ticket of a
 *  partially launched group launched `part = mat(s, grpJRemSh, grpJFill)` of its shares; the rest `back = s - part` is
 *  still junior class shares (in `jBack`, counted in Sj) until op 11 mints it to the owner. */
export type TicketView = v6.Ticket & { launched: boolean; part: bigint };
export async function ticketView(t: Tranche, k: PublicKey): Promise<TicketView | null> {
  const b = await acct(k); const tk = b ? v6.parseTicket(b) : null; if (!tk) return null;
  const c = v6.parseCfg((await acct(t.cfg))!), launched = v6.isLaunched(c, tk);
  if (tk.state === 1) return { ...tk, launched, part: tk.shares - tk.back };
  if (!launched) return { ...tk, launched, part: 0n };
  const g = tk.cls === Class.senior ? c.grpS : c.grpJ;
  const part = tk.cls === Class.senior ? tk.shares : model.mat(tk.shares, g.sh, c.grpJFill);
  return { ...tk, launched, part, back: tk.shares - part, pvShares: model.mat(tk.shares, g.sh, g.pv), claim: model.mat(tk.shares, g.sh, g.val) };
}

// ------------------------------------------------------------------ the v6 launch model (handleLaunchBatch: launchSenior, launchJunior)
export interface LaunchM {
  nav0: bigint; bump: bigint; C: bigint; S: bigint; Sj: bigint; tkt: bigint; hw: bigint; navEnd: bigint;
  sv: bigint; sq: bigint; sp: bigint; jv: bigint; jq: bigint; jp: bigint; jl: bigint; jBack: bigint; jSkip: boolean; pendS: bigint; pendJ: bigint;
}
/** From the state before the launch transaction (`b0`: cfg and class supplies) and PV's price / receipt shares right after
 *  it (`R`, `cap`, `T`: LaunchBatch's only PV call is RequestWithdrawVault, which moves none of them; the receipt queue was
 *  empty before, CloseBatch cancels it), what the program must have written. */
export function launchModel(b0: Snap, R: bigint, cap: bigint, T: bigint): LaunchM {
  const c0 = b0.cfg;
  let S = b0.S, Sj = b0.Sj, tkt = c0.tktPv;
  const nav0 = ((R - tkt) * cap) / T;
  const bump = model.bump6(nav0, c0.hwNav, c0.seniorClaim, c0.seniorTargetBps, S, c0.seniorDead);
  let C = c0.seniorClaim + bump, hw = mx(nav0, c0.hwNav), pendS = c0.pendS, pendJ = c0.pendJ;
  let sv = 0n, sq = 0n, sp = 0n, jv = 0n, jq = 0n, jp = 0n, jl = 0n, jBack = c0.jBack, jSkip = false;
  if (pendS > 0n) {
    const v = (pendS * mn(nav0, C)) / S, q = (v * T) / cap;
    if (q > 0n) { const cc = (pendS * C) / S; C -= cc; S -= pendS; tkt += q; sv = v; sq = q; sp = pendS; pendS = 0n; }
  }
  const nav1 = ((R - tkt) * cap) / T;
  if (pendJ > 0n) {
    // v6c launchJunior: the whole group if the cover holds after it, else l = floor((vj - need) * Sj / vj) of its p shares
    // (the rest is owed back, jBack); skipped (jSkipSeq) when l == 0, q == 0 or the post-launch cover fails
    const vj = nav1 - mn(nav1, C), need = model.ceilBps(C, c0.juniorMinBps);
    const vF = (pendJ * vj) / Sj, qF = (vF * T) / cap, tF = tkt + qF;
    const navF = qF > 0n && tF < R ? ((R - tF) * cap) / T : 0n;
    const fullOk = qF > 0n && tF < R && navF - mn(navF, C) >= need;
    const l = mn(fullOk ? pendJ : vj > need ? ((vj - need) * Sj) / vj : 0n, pendJ);
    const v = fullOk ? vF : (l * vj) / Sj, q = fullOk ? qF : (v * T) / cap, t2 = tkt + q;
    const nav2 = q > 0n && t2 < R ? ((R - t2) * cap) / T : 0n, vj2 = nav2 - mn(nav2, C);
    if (l === 0n || q === 0n || t2 >= R || vj2 < need) jSkip = true;
    else { Sj -= l; jBack += pendJ - l; tkt = t2; jv = v; jq = q; jp = pendJ; jl = l; pendJ = 0n; }
  }
  const navEnd = ((R - tkt) * cap) / T;
  if (tkt > 0n) hw -= nav0 - navEnd;
  return { nav0, bump, C, S, Sj, tkt, hw, navEnd, sv, sq, sp, jv, jq, jp, jl, jBack, jSkip, pendS, pendJ };
}
/** send a launch and check the cfg it wrote against `launchModel` exactly */
export async function doLaunch(t: Tranche) {
  const b0 = await snap(t);   // the cfg / supplies before (fresh() and the window wait move neither)
  const ixs = await launchIxs(t);
  let landed = true, err = "";
  try { await send(ixs, []); } catch (e: any) { landed = false; err = String(e?.message ?? e).slice(0, 200); }
  const b1 = await snap(t), c1 = b1.cfg, m = launchModel(b0, b1.recSh, b1.cap, b1.totSh);
  const exact = landed && c1.seniorClaim === m.C && b1.S === m.S && b1.Sj === m.Sj && c1.tktPv === m.tkt && c1.pendS === m.pendS && c1.pendJ === m.pendJ
    && (m.sq === 0n || (c1.grpS.sh === m.sp && c1.grpS.pv === m.sq && c1.grpS.val === m.sv)) && (m.jq === 0n || (c1.grpJ.sh === m.jp && c1.grpJ.pv === m.jq && c1.grpJ.val === m.jv && c1.grpJFill === m.jl)) && c1.jBack === m.jBack
    && (m.jSkip ? c1.jSkipSeq === c1.ticketSeq : true) && c1.hwNav === m.hw
    && (m.tkt > 0n ? c1.batchActive === 1n && b1.pend === m.tkt && c1.pvQueued === m.tkt && c1.batchPv === m.tkt && c1.navLast === m.navEnd : c1.batchActive === 0n);
  const detail = `${landed ? "launched" : `REFUSED ${err}`}: NAV ${m.nav0} at the launch (bump ${m.bump}); senior group ${m.sp} sh -> value ${m.sv}, ${m.sq} PV sh (cfg ${c1.grpS.sh}/${c1.grpS.val}/${c1.grpS.pv}); `
    + `junior group ${m.jp} sh (launched ${m.jl}${m.jl < m.jp ? ", PARTIAL" : ""}) -> value ${m.jv}, ${m.jq} PV sh${m.jSkip ? " (SKIPPED for cover)" : ""} (cfg ${c1.grpJ.sh}/${c1.grpJ.val}/${c1.grpJ.pv}, fill ${c1.grpJFill}), jBack ${b0.cfg.jBack} -> ${c1.jBack} (model ${m.jBack}); C ${b0.cfg.seniorClaim} -> ${c1.seniorClaim} (model ${m.C}), `
    + `S ${b0.S} -> ${b1.S} (model ${m.S}), Sj ${b0.Sj} -> ${b1.Sj} (model ${m.Sj}), tktPv ${c1.tktPv} (model ${m.tkt}), PV queue ${b1.pend}, hw ${c1.hwNav} (model ${m.hw}); ${exact ? "exact" : "MISMATCH"}`;
  return { landed, err, b0, b1, m, exact, detail };
}
export { tokBal };
