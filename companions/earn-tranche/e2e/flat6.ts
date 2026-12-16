/**
 * v6 flat-vault bed (council lean-earn-r5): the flat.ts PercolatorVault (no legs, lockup 0, price moved only by the ops and
 * the `moveCap` fixture) with a v6 tranche on it (768 B cfg, pinned cashTok = the PDA's quote ATA), the v6 builders and
 * the v6 holder valuation `world6`:
 *   holder value = cash + own class shares at the class price + every open ticket of the holder, where
 *   - an unlaunched (escrowed) ticket is its escrowed shares at the class price (the escrow is still class shares),
 *   - a launched ticket is its PV shares (its part of its group while not materialised, `model.mat`) at PV's payout
 *     (queued: min(live, x*exitCap/pending); else live),
 *   - a ticket of a batch settled by others is its pro-rata part of the credited cash.
 *   The class price uses the anticipated NAV (`model.ancNav`, D3) and the synced claim (`model.bump6`).
 * Everything is micro-atoms (x MU) so pro-rata parts do not round away.
 */
import { Keypair, PublicKey, SystemProgram, TransactionInstruction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, MINT_SIZE, createInitializeMintInstruction, getAssociatedTokenAddressSync, createAssociatedTokenAccountIdempotentInstruction } from "@solana/spl-token";
import { parsePvVault, parsePvReceipt, pvDeposit, pvWithdraw, pvRequestWithdraw, PV_RECEIPT_SIZE } from "../../../work/percolator-cli-local/src/lean/index.js";
import { conn, P, DEX, MINT, TP, PV, VA, funder, acct, tokBal, supply, send, mkUser, shareAta } from "./lib.js";
import { flatVault, moveCap as moveCap5, rent, tryTx, D, MU, PVD, mn, fmt, type H, type Tk } from "./flat.js";
import * as v6 from "../client/tranche.js";
export { D, MU, PVD, fmt, tryTx, rent, mn, type H, type Tk };

export const Class = v6.Class, model = v6.model;
export const WD = 6n, XW = 6n, LE = 16n, LW = 8n;

export interface Bed6 { pvd: bigint; vault: PublicKey; pfl: PublicKey; cfg: PublicKey; cfgKp: Keypair; pda: PublicKey; bump: number; receipt: PublicKey; receiptKp: Keypair;
  sMint: PublicKey; jMint: PublicKey; cashTok: PublicKey; first: boolean; pvProg: PublicKey }
/** a flat vault (PV delay `pvd`) and a v6 tranche on it (on PV program `pvProg`, default Toly's pinned PV) */
export async function makeBed6(o: { pvd?: bigint; pvProg?: PublicKey; seniorTargetBps?: bigint; juniorMinBps?: bigint } = {}): Promise<Bed6> {
  const pvProg = o.pvProg ?? PV;
  const { vault, pfl } = await flatVault(o.pvd ?? PVD, pvProg);
  const cfgKp = Keypair.generate(), cfg = cfgKp.publicKey, [pda, bump] = v6.deriveTranchePda(TP, cfg);
  const sKp = Keypair.generate(), jKp = Keypair.generate(), receiptKp = Keypair.generate();
  for (const m of [sKp, jKp]) await send([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: m.publicKey, lamports: await rent(MINT_SIZE), space: MINT_SIZE, programId: TOKEN_PROGRAM_ID }),
    createInitializeMintInstruction(m.publicKey, 6, pda, null)], [m]);
  const cashTok = getAssociatedTokenAddressSync(MINT, pda, true);
  await send([createAssociatedTokenAccountIdempotentInstruction(funder.publicKey, cashTok, pda, MINT)], []);
  const b: Bed6 = { pvd: o.pvd ?? PVD, vault, pfl, cfg, cfgKp, pda, bump, receipt: receiptKp.publicKey, receiptKp, sMint: sKp.publicKey, jMint: jKp.publicKey, cashTok, first: true, pvProg };
  await send([
    SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: cfg, lamports: await rent(v6.TRANCHE_CFG_SIZE), space: v6.TRANCHE_CFG_SIZE, programId: TP }),
    SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: b.receipt, lamports: await rent(PV_RECEIPT_SIZE), space: PV_RECEIPT_SIZE, programId: pvProg }),
    v6.initTranche(TP, { cfg, percolator: P, dex: DEX, quoteMint: MINT, pvProgram: pvProg, pvVault: vault, pvReceipt: b.receipt, seniorMint: b.sMint, juniorMint: b.jMint,
      pda, pvPortfolio: pfl, bump, seniorTargetBps: o.seniorTargetBps ?? 3000n, juniorMinBps: o.juniorMinBps ?? 1000n, withdrawDelay: WD, exitWindow: XW, launchEvery: LE, launchWindow: LW, cashTok })], [cfgKp, receiptKp]);
  return b;
}
export const pvAcc = (b: Bed6) => ({ vault: b.vault, receipt: b.receipt, owner: b.pda, vaultPortfolio: b.pfl, percolatorProgram: P, openLegMarkets: [] as PublicKey[] });
export const mintOf = (b: Bed6, cls: number) => (cls === Class.senior ? b.sMint : b.jMint);
export const depositIxs = (b: Bed6, u: H, cls: number, amount: bigint) => v6.deposit(TP, { cfg: b.cfg, user: u.kp.publicKey, userTok: u.usdc, shareMint: mintOf(b, cls), userShareTok: u.tok[cls],
  pvProgram: b.pvProg, pda: b.pda, cls, amount, pvIx: pvDeposit(b.pvProg, VA, { ...pvAcc(b), sourceToken: u.usdc, amount, receiptSigner: b.first }) });
export const requestIx = (b: Bed6, u: H, tk: PublicKey, cls: number, shares: bigint) => v6.requestExit(TP, { cfg: b.cfg, ticket: tk, user: u.kp.publicKey, userShareTok: u.tok[cls], shareMint: mintOf(b, cls),
  vault: b.vault, receipt: b.receipt, vaultPfl: b.pfl, percolator: P, markets: [], cls, shares });
export const cancelIx = (b: Bed6, tk: PublicKey, u: H, cls: number) => v6.cancelExit(TP, { cfg: b.cfg, ticket: tk, user: u.kp.publicKey, shareMint: mintOf(b, cls), userShareTok: u.tok[cls], pda: b.pda });
export const syncIx = (b: Bed6, spot = true) => v6.sync(TP, { cfg: b.cfg, vault: b.vault, receipt: b.receipt, vaultPfl: b.pfl, percolator: P, markets: [], seniorMint: b.sMint, juniorMint: b.jMint, spot: spot ? {} : undefined });
export const launchIx = (b: Bed6) => v6.launchBatch(TP, { cfg: b.cfg, pvProgram: b.pvProg, pda: b.pda, seniorMint: b.sMint, juniorMint: b.jMint, pvIx: pvRequestWithdraw(b.pvProg, { ...pvAcc(b), shares: 1n }) });
export const closeIx = (b: Bed6) => v6.closeBatch(TP, { cfg: b.cfg, pvProgram: b.pvProg, vault: b.vault, receipt: b.receipt, pda: b.pda, vaultPfl: b.pfl });
export const completeIx = (b: Bed6, tk: PublicKey, owner: H, cls: number, ownerSigns: boolean, maxShares?: bigint) => v6.completeExit(TP, { cfg: b.cfg, ticket: tk, ownerWallet: owner.kp.publicKey, shareMint: mintOf(b, cls),
  pvProgram: b.pvProg, pda: b.pda, ownerSigns, maxShares, pvIx: pvWithdraw(b.pvProg, VA, { ...pvAcc(b), destToken: owner.usdc, burnShares: 1n }) });
export const materializeIx = (b: Bed6, tk: PublicKey, owner: H) => v6.materialize(TP, { cfg: b.cfg, ticket: tk, ownerWallet: owner.kp.publicKey, back: { juniorMint: b.jMint, ownerShareTok: owner.tok[1], pda: b.pda } });
export const claimIx = (b: Bed6, tk: PublicKey, owner: H) => v6.claimSettled(TP, { cfg: b.cfg, ticket: tk, ownerWallet: owner.kp.publicKey, destTok: owner.usdc, cashTok: b.cashTok, pda: b.pda, quoteMint: MINT });
export const sweepIx = (b: Bed6, src: PublicKey) => v6.sweep(TP, { cfg: b.cfg, receipt: b.receipt, srcTok: src, cashTok: b.cashTok, pda: b.pda, quoteMint: MINT });
export const moveCap = (b: Bed6, d: bigint) => moveCap5(b as any, d);
export const cfgOf = async (b: Bed6) => v6.parseCfg((await acct(b.cfg))!);

export async function holders(b: Bed6, names: string[], usdc = 5000) {
  const hs: H[] = [];
  for (const name of names) { const u = await mkUser(D(usdc)); hs.push({ name, kp: u.kp, usdc: u.usdc, tok: [await shareAta(u.kp, b.sMint), await shareAta(u.kp, b.jMint)], tickets: [] }); }
  return hs;
}
export async function dep(b: Bed6, h: H, cls: number, amt: bigint) {
  const t = await tryTx(depositIxs(b, h, cls, amt), b.first ? [h.kp, b.receiptKp] : [h.kp]); if (t.landed) b.first = false;
  return t;
}
export async function newTicket(b: Bed6, h: H, cls: number, shares: bigint): Promise<{ landed: boolean; code: string; tk: Tk | null }> {
  const kp = Keypair.generate();
  const t = await tryTx([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await rent(v6.TICKET_SIZE), space: v6.TICKET_SIZE, programId: TP }),
    requestIx(b, h, kp.publicKey, cls, shares)], [h.kp, kp]);
  if (!t.landed) return { ...t, tk: null };
  const tk: Tk = { kp, cls, open: true }; h.tickets.push(tk); return { ...t, tk };
}
/** Sync(spot) + LaunchBatch in one transaction, in a launch window */
export async function launch(b: Bed6) { await waitWindow6(); return tryTx([syncIx(b), launchIx(b)], []); }
export async function waitWindow6() {
  for (let i = 0; i < 400; i++) { const s = BigInt(await conn.getSlot("confirmed")); if (s % LE + 3n <= LW) return; await new Promise((r) => setTimeout(r, 120)); }
}
export async function waitSlot(target: bigint) { for (let i = 0; i < 600 && BigInt(await conn.getSlot("confirmed")) < target; i++) await new Promise((r) => setTimeout(r, 150)); }

export interface World6 {
  cap: bigint; T: bigint; R: bigint; pend: bigint; exitCap: bigint; snap: boolean; nav: bigint; C: bigint; S: bigint; Sj: bigint; cfg: v6.TrancheCfg;
  vals: Map<string, bigint>; parts: Map<string, { cash: bigint; sv: bigint; jv: bigint; tv: bigint }>;
}
export async function world6(b: Bed6, hs: H[]): Promise<World6> {
  const v = parsePvVault((await acct(b.vault))!), pf = (await acct(b.pfl))!, cap = pf.readBigUInt64LE(88) + pf.readBigUInt64LE(16);
  const rb = await acct(b.receipt), rc = rb && rb.readUInt32LE(0) === 0x524c5650 ? parsePvReceipt(rb) : null;
  const R = rc?.shares ?? 0n, pend = rc?.pendingWithdrawShares ?? 0n, exitCap = rc?.exitCapPayout ?? 0n, T = v.totalShares, snap = v.withdrawDelaySlots > 0n;
  const cfg = v6.parseCfg((await acct(b.cfg))!);
  const nav = rc ? model.ancNav(snap, R, cfg.tktPv, cap, T, pend, exitCap) : 0n;
  const C = cfg.seniorClaim + model.bump6(nav, cfg.hwNav, cfg.seniorClaim, cfg.seniorTargetBps, cfg.seniorShares, cfg.seniorDead);
  const S = (await supply(b.sMint)) + cfg.seniorDead + cfg.pendS, Sj = (await supply(b.jMint)) + cfg.juniorDead + cfg.pendJ + cfg.jBack;
  const sv = mn(nav, C), jv = nav - sv;
  const vals = new Map<string, bigint>(), parts = new Map<string, { cash: bigint; sv: bigint; jv: bigint; tv: bigint }>();
  for (const h of hs) {
    const cash = (await tokBal(h.usdc)) * MU;
    const ss = await tokBal(h.tok[Class.senior]), js = await tokBal(h.tok[Class.junior]);
    const hsv = S === 0n ? 0n : (ss * sv * MU) / S, hjv = Sj === 0n ? 0n : (js * jv * MU) / Sj;
    let tv = 0n;
    for (const t of h.tickets.filter((x) => x.open)) {
      const tb = await acct(t.kp.publicKey); const tk = tb ? v6.parseTicket(tb) : null;
      if (!tk) { t.open = false; continue; }
      if (!v6.isLaunched(cfg, tk)) { tv += tk.cls === Class.senior ? (S === 0n ? 0n : (tk.shares * sv * MU) / S) : (Sj === 0n ? 0n : (tk.shares * jv * MU) / Sj); continue; }
      const g = tk.cls === Class.senior ? cfg.grpS : cfg.grpJ;
      const x = tk.state === 1 ? tk.pvShares : model.mat(tk.shares, g.sh, g.pv);
      // v6b: the unlaunched rest of a partially launched junior ticket is still junior class shares (owed back)
      if (tk.state !== 1 && tk.cls === Class.junior && Sj > 0n) tv += ((tk.shares - model.mat(tk.shares, g.sh, cfg.grpJFill)) * jv * MU) / Sj;
      if (cfg.extActive !== 0n) { tv += cfg.extSharesRem === 0n ? 0n : (x * cfg.extCashRem * MU) / cfg.extSharesRem; continue; }
      const live = T === 0n ? 0n : (x * cap * MU) / T;
      tv += cfg.batchActive === 1n && pend > 0n && snap ? mn(live, (x * exitCap * MU) / pend) : live;
    }
    vals.set(h.name, cash + hsv + hjv + tv); parts.set(h.name, { cash, sv: hsv, jv: hjv, tv });
  }
  return { cap, T, R, pend, exitCap, snap, nav, C, S, Sj, cfg, vals, parts };
}
export const val6 = async (b: Bed6, hs: H[], n: string) => (await world6(b, hs)).vals.get(n)!;
export const deltas = (w0: World6, w1: World6, hs: H[]) => hs.map((h) => `${h.name} ${fmt(w1.vals.get(h.name)! - w0.vals.get(h.name)!)}`).join(", ");
