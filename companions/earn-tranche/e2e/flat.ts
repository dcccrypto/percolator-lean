/**
 * Flat-vault bed for the per-holder property e2e (tranche-prop-e2e.ts) and the council r4 rows (tranche-r4-e2e.ts): a
 * PercolatorVault on Toly's pinned PV program with no legs and lockup 0, so its price moves only by the ops and by the
 * gain / loss fixture `moveCap`; a tranche on it; builders; the holder valuation `world` and the checked `step`.
 * See tranche-prop-e2e.ts for the valuation and the step rules. `slack` (atoms) = the dead-share floor the FIRST deposit
 * into an empty class pays by design (1000 class dead shares + 1000 PV dead shares on the first PV deposit).
 */
import { Keypair, PublicKey, SystemProgram, TransactionInstruction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, MINT_SIZE, createInitializeAccount3Instruction, createInitializeMintInstruction, getAssociatedTokenAddressSync } from "@solana/spl-token";
import {
  parsePvVault, parsePvReceipt, pvInitVault, pvDeposit, pvWithdraw, pvRequestWithdraw, deriveVaultAuthority, PV_VAULT_SIZE, PV_RECEIPT_SIZE, PORTFOLIO_SIZE,
} from "../../../work/percolator-cli-local/src/lean/index.js";
import { conn, mani, P, DEX, DEXV, MINT, TP, PV, VA, funder, rows, check, acct, tokBal, supply, say, send, customOf, mkUser, shareAta, patchAccount, cuRows } from "./lib.js";
import { ELF_V, isV5, Class } from "./ops.js";
import * as v2 from "../client/tranche-v5.js";
const model = v2.model;

export const D = (x: number) => BigInt(Math.round(x * 1e6));
export const MU = 1_000_000n; // micro-atoms per atom
export const PVD = 6n, WD = 6n, XW = 6n, LE = 16n, LW = 8n;
/** a bed: the flat vault (PV delay `pvd`, default PVD) and a tranche on it */
export const PFL_CAPITAL = 88, DEX_V = 88, DEX_C = 96, TOK_AMOUNT = 64;

// ---------------------------------------------------------------- seeded PRNG (mulberry32)
export function rng(seed: number) {
  let a = seed >>> 0;
  const next = () => { a = (a + 0x6d2b79f5) >>> 0; let t = a; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
  return { f: next, int: (lo: number, hi: number) => lo + Math.floor(next() * (hi - lo + 1)), pick: <T,>(xs: T[]) => xs[Math.floor(next() * xs.length)] };
}

// ---------------------------------------------------------------- flat vault + tranche
export interface Bed { pvd: bigint; vault: PublicKey; pfl: PublicKey; cfg: PublicKey; cfgKp: Keypair; pda: PublicKey; bump: number; receipt: PublicKey; receiptKp: Keypair; sMint: PublicKey; jMint: PublicKey; first: boolean }
export const rent = (n: number) => conn.getMinimumBalanceForRentExemption(n);
export async function flatVault(pvd = PVD, pvProg: PublicKey = PV) {
  const vKp = Keypair.generate(), lpKp = Keypair.generate(), feeKp = Keypair.generate(), [vAuth] = deriveVaultAuthority(pvProg, vKp.publicKey);
  await send([
    SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: vKp.publicKey, lamports: await rent(PV_VAULT_SIZE), space: PV_VAULT_SIZE, programId: pvProg }),
    SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: lpKp.publicKey, lamports: await rent(PORTFOLIO_SIZE), space: PORTFOLIO_SIZE, programId: P }),
    SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: feeKp.publicKey, lamports: await rent(165), space: 165, programId: TOKEN_PROGRAM_ID }),
    createInitializeAccount3Instruction(feeKp.publicKey, MINT, vAuth),
    pvInitVault(pvProg, { vault: vKp.publicKey, payer: funder.publicKey, dex: DEX, vaultPortfolio: lpKp.publicKey, vaultFeeTok: feeKp.publicKey, percolatorProgram: P,
      matcherProgram: new PublicKey(mani.ammVault.matcherProgram), lockupSlots: 0n, depositCap: 0n, minDeposit: 1_000_000n,
      allowedMarketIds: ["BTC", "ETH"].map((s) => BigInt(mani.markets[s].marketId)), withdrawDelaySlots: pvd })], [vKp, lpKp, feeKp], 600_000);
  return { vault: vKp.publicKey, pfl: lpKp.publicKey };
}
export async function makeBed(o: { pvd?: bigint } = {}): Promise<Bed> {
  const { vault, pfl } = await flatVault(o.pvd ?? PVD);
  const cfgKp = Keypair.generate(), cfg = cfgKp.publicKey, [pda, bump] = v2.deriveTranchePda(TP, cfg);
  const sKp = Keypair.generate(), jKp = Keypair.generate(), receiptKp = Keypair.generate();
  for (const m of [sKp, jKp]) await send([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: m.publicKey, lamports: await rent(MINT_SIZE), space: MINT_SIZE, programId: TOKEN_PROGRAM_ID }),
    createInitializeMintInstruction(m.publicKey, 6, pda, null)], [m]);
  const b: Bed = { pvd: o.pvd ?? PVD, vault, pfl, cfg, cfgKp, pda, bump, receipt: receiptKp.publicKey, receiptKp, sMint: sKp.publicKey, jMint: jKp.publicKey, first: true };
  await send([
    SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: cfg, lamports: await rent(v2.TRANCHE_CFG_SIZE), space: v2.TRANCHE_CFG_SIZE, programId: TP }),
    SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: b.receipt, lamports: await rent(PV_RECEIPT_SIZE), space: PV_RECEIPT_SIZE, programId: PV }),
    v2.initTranche(TP, { cfg, percolator: P, dex: DEX, quoteMint: MINT, pvProgram: PV, pvVault: vault, pvReceipt: b.receipt, seniorMint: b.sMint, juniorMint: b.jMint,
      pda, pvPortfolio: pfl, bump, seniorTargetBps: 3000n, juniorMinBps: 1000n, withdrawDelay: WD, exitWindow: XW, launchEvery: LE, launchWindow: LW } as any)], [cfgKp, receiptKp]);
  return b;
}
export const pvAcc = (b: Bed) => ({ vault: b.vault, receipt: b.receipt, owner: b.pda, vaultPortfolio: b.pfl, percolatorProgram: P, openLegMarkets: [] as PublicKey[] });
export const mintOf = (b: Bed, cls: number) => (cls === Class.senior ? b.sMint : b.jMint);
export const depositIxs = (b: Bed, u: H, cls: number, amount: bigint) => v2.deposit(TP, { cfg: b.cfg, user: u.kp.publicKey, userTok: u.usdc, shareMint: mintOf(b, cls), userShareTok: u.tok[cls],
  pvProgram: PV, pda: b.pda, cls, amount, pvIx: pvDeposit(PV, VA, { ...pvAcc(b), sourceToken: u.usdc, amount, receiptSigner: b.first }) });
export const requestIx = (b: Bed, u: H, tk: PublicKey, cls: number, shares: bigint) => v2.requestExit(TP, { cfg: b.cfg, ticket: tk, user: u.kp.publicKey, userShareTok: u.tok[cls], shareMint: mintOf(b, cls),
  vault: b.vault, receipt: b.receipt, vaultPfl: b.pfl, percolator: P, markets: [], cls, shares });
export const launchIx = (b: Bed) => v2.launchBatch(TP, { cfg: b.cfg, pvProgram: PV, pda: b.pda, seniorMint: b.sMint, juniorMint: b.jMint, pvIx: pvRequestWithdraw(PV, { ...pvAcc(b), shares: 1n }) });
export const closeIx = (b: Bed) => v2.closeBatch(TP, { cfg: b.cfg, pvProgram: PV, vault: b.vault, receipt: b.receipt, pda: b.pda });
export const completeIx = (b: Bed, tk: PublicKey, owner: H, cls: number, ownerSigns: boolean) => v2.completeExit(TP, { cfg: b.cfg, ticket: tk, ownerWallet: owner.kp.publicKey, shareMint: mintOf(b, cls),
  pvProgram: PV, pda: b.pda, ownerSigns, pvIx: pvWithdraw(PV, VA, { ...pvAcc(b), destToken: owner.usdc, burnShares: 1n }) });
export const cancelIx = (b: Bed, tk: PublicKey, u: H, cls: number) => v2.cancelExit(TP, { cfg: b.cfg, ticket: tk, user: u.kp.publicKey, shareMint: mintOf(b, cls), userShareTok: u.tok[cls], pda: b.pda,
  vault: b.vault, receipt: b.receipt, vaultPfl: b.pfl, percolator: P, markets: [] });
export const syncIx = (b: Bed) => v2.sync(TP, { cfg: b.cfg, vault: b.vault, receipt: b.receipt, vaultPfl: b.pfl, percolator: P, markets: [], seniorMint: b.sMint, juniorMint: b.jMint });

/** the gain / loss fixture: the flat vault Portfolio's capital moves by `d`, and the Dex totals + SPL vault with it */
export async function moveCap(b: Bed, d: bigint) {
  const add = (buf: Buffer, off: number) => { const v = buf.readBigUInt64LE(off) + d; if (v < 0n) throw new Error("fixture underflow"); buf.writeBigUInt64LE(v, off); };
  await patchAccount(b.pfl, (x) => add(x, PFL_CAPITAL));
  await patchAccount(DEX, (x) => { add(x, DEX_V); add(x, DEX_C); });
  await patchAccount(DEXV, (x) => add(x, TOK_AMOUNT));
}

// ---------------------------------------------------------------- holders and valuation
export interface Tk { kp: Keypair; cls: number; open: boolean }
export interface H { name: string; kp: Keypair; usdc: PublicKey; tok: PublicKey[]; tickets: Tk[] }
export interface World {
  cap: bigint; T: bigint; R: bigint; pend: bigint; exitCap: bigint; nav: bigint; C: bigint; S: bigint; Sj: bigint; cfg: v2.TrancheCfg;
  vals: Map<string, bigint>; parts: Map<string, { cash: bigint; sv: bigint; jv: bigint; tv: bigint }>; sPrice: bigint; jPrice: bigint; pvPrice: bigint;
}
export const mn = (a: bigint, b: bigint) => (a < b ? a : b), ceilDiv = (a: bigint, b: bigint) => (b === 0n ? 0n : (a + b - 1n) / b);
export async function world(b: Bed, hs: H[]): Promise<World> {
  const v = parsePvVault((await acct(b.vault))!), pf = (await acct(b.pfl))!, cap = pf.readBigUInt64LE(PFL_CAPITAL) + pf.readBigUInt64LE(16);
  const rb = await acct(b.receipt), rc = rb && rb.readUInt32LE(0) === 0x524c5650 ? parsePvReceipt(rb) : null;
  const R = rc?.shares ?? 0n, pend = rc?.pendingWithdrawShares ?? 0n, exitCap = rc?.exitCapPayout ?? 0n, T = v.totalShares;
  const cfg = v2.parseCfg((await acct(b.cfg))!);
  const nav = T === 0n ? 0n : isV5 ? ((R - cfg.tktPv) * cap) / T : (R * cap) / T;
  // the SYNCED view: the claim after the Sync any op runs first (`syncCfg`: bumpU on the gain above the high-water mark;
  // v5 passes pend 0, v4 its pending senior shares), so an op's own Sync is not counted as a transfer by that op
  const C = cfg.seniorClaim + model.bump3(nav, cfg.hwNav, cfg.seniorClaim, cfg.seniorTargetBps, cfg.seniorShares, cfg.seniorDead, isV5 ? 0n : cfg.pendSenior);
  const S = isV5 ? (await supply(b.sMint)) + cfg.seniorDead : cfg.seniorShares, Sj = isV5 ? (await supply(b.jMint)) + cfg.juniorDead : cfg.juniorShares;
  const sv = mn(nav, C), jv = nav - sv;
  const vals = new Map<string, bigint>(), parts = new Map<string, { cash: bigint; sv: bigint; jv: bigint; tv: bigint }>();
  for (const h of hs) {
    const cash = (await tokBal(h.usdc)) * MU;
    const ss = await tokBal(h.tok[Class.senior]), js = await tokBal(h.tok[Class.junior]);
    const hsv = S === 0n ? 0n : (ss * sv * MU) / S, hjv = Sj === 0n ? 0n : (js * jv * MU) / Sj;
    let tv = 0n;
    for (const t of h.tickets.filter((x) => x.open)) {
      const tb = await acct(t.kp.publicKey); const tk = tb ? v2.parseTicket(tb) : null;
      if (!tk) { t.open = false; continue; }
      if (isV5) {
        const live = T === 0n ? 0n : (tk.pvShares * cap * MU) / T;
        const queued = cfg.batchActive === 1n && tk.ticketNo <= cfg.batchLaunchSeq && pend > 0n;
        tv += queued ? mn(live, (tk.pvShares * exitCap * MU) / pend) : live;
      } else {
        const cv = tk.cls === Class.senior ? sv : jv, cS = tk.cls === Class.senior ? S : Sj;
        tv += mn(tk.claim * MU, cS === 0n ? 0n : (tk.shares * cv * MU) / cS);
      }
    }
    vals.set(h.name, cash + hsv + hjv + tv); parts.set(h.name, { cash, sv: hsv, jv: hjv, tv });
  }
  return { cap, T, R, pend, exitCap, nav, C, S, Sj, cfg, vals, parts, sPrice: S === 0n ? 0n : ceilDiv(sv, S), jPrice: Sj === 0n ? 0n : ceilDiv(jv, Sj), pvPrice: T === 0n ? 0n : ceilDiv(cap, T) };
}
export const fmt = (x: bigint) => (Number(x) / 1e12).toFixed(6); // micro-atoms -> USDC

// ---------------------------------------------------------------- one checked step
export interface Stats { ops: Record<string, number>; refused: Record<string, number>; viol: number; steps: number }
export async function step(b: Bed, hs: H[], st: Stats, kind: string, actor: H | null, run: () => Promise<{ landed: boolean; detail: string; forfeit?: bigint; gain?: bigint; code?: string; slack?: bigint }>, seqId: string, rowId?: string) {
  const w0 = await world(b, hs);
  const r = await run();
  const w1 = await world(b, hs);
  st.steps++;
  const key = `${kind}${r.landed ? "" : "-refused"}`;
  (r.landed ? st.ops : st.refused)[kind] = ((r.landed ? st.ops : st.refused)[kind] ?? 0) + 1;
  const bad: string[] = [];
  const PRICE = (mx(w0.sPrice, w0.jPrice, w0.pvPrice, w1.sPrice, w1.jPrice, w1.pvPrice) + 1n) * MU, A = MU;
  for (const h of hs) {
    const d = w1.vals.get(h.name)! - w0.vals.get(h.name)!, me = actor?.name === h.name;
    if (!r.landed) { if (d !== 0n) bad.push(`${h.name} moved ${fmt(d)} on a refused op`); continue; }
    if (kind === "gain" || kind === "loss") {
      if (kind === "gain" && d < -A) bad.push(`${h.name} lost ${fmt(-d)} on a gain`);
      if (kind === "loss" && d > A) bad.push(`${h.name} gained ${fmt(d)} on a loss`);
      if (kind === "loss" && w1.nav > w1.C) { const p0 = w0.parts.get(h.name)!, p1 = w1.parts.get(h.name)!; const ds = p1.sv - p0.sv; if (ds < -A || ds > A) bad.push(`${h.name} senior value moved ${fmt(ds)} on a loss the junior covers`); }
    } else if (kind === "launch" || kind === "close" || kind === "sync") {
      const p0 = w0.parts.get(h.name)!, p1 = w1.parts.get(h.name)!, dt = p1.tv - p0.tv, dn = d - dt;
      if (dn < -A || dn > A) bad.push(`${h.name} non-ticket value moved ${fmt(dn)} on ${kind}`);
      if (dt < -A || (kind !== "close" && dt > A)) bad.push(`${h.name} ticket value moved ${fmt(dt)} on ${kind}`);
    } else if (me) {
      if (d > 2n * A) bad.push(`${h.name} (actor) gained ${fmt(d)} on own ${kind}`);
      if (d < -(2n * A + 2n * PRICE + (r.slack ?? 0n) * MU)) bad.push(`${h.name} (actor) lost ${fmt(-d)} on own ${kind}`);
    } else {
      const up = kind === "complete" ? (r.forfeit ?? 0n) * MU + 2n * A : 3n * A + PRICE;
      if (d < -A) bad.push(`${h.name} lost ${fmt(-d)} on ${actor?.name}'s ${kind}`);
      if (d > up) bad.push(`${h.name} gained ${fmt(d)} on ${actor?.name}'s ${kind} (bound ${fmt(up)})`);
    }
  }
  if (r.landed && (kind === "gain" || kind === "loss")) {
    let sum = 0n; for (const h of hs) sum += w1.vals.get(h.name)! - w0.vals.get(h.name)!;
    const g = (r.gain ?? 0n) * MU;
    if (kind === "gain" && sum > g + A * BigInt(hs.length)) bad.push(`holders gained ${fmt(sum)} > the vault gain ${fmt(g)}`);
    if (kind === "loss" && sum < g - A * BigInt(hs.length)) bad.push(`holders lost ${fmt(-sum)} > the vault loss ${fmt(-g)}`);
  }
  const deltas = hs.map((h) => `${h.name}${fmt(w1.vals.get(h.name)! - w0.vals.get(h.name)!)}`).join(" ");
  const line = `${seqId}#${st.steps} ${actor ? actor.name + " " : ""}${key}: ${r.detail}; dV ${deltas}; nav ${w0.nav}->${w1.nav} C ${w0.C}->${w1.C}`;
  if (bad.length) st.viol++;
  if (rowId) check(rowId, !bad.length, `${line}${bad.length ? " :: " + bad.join("; ") : " :: no transfer between holders"}`);
  else if (bad.length) check(`PROP.${seqId}.${st.steps}.${kind}`, false, `${line} :: ${bad.join("; ")}`);
  else say(`ok ${line}`);
  return { ok: !bad.length, landed: r.landed, code: r.code ?? "", w0, w1, bad };
}
export const mx = (...xs: bigint[]) => xs.reduce((a, b) => (a > b ? a : b), 0n);
export async function tryTx(ixs: TransactionInstruction[], signers: Keypair[]): Promise<{ landed: boolean; code: string }> {
  try { await send(ixs, signers); return { landed: true, code: "" }; }
  catch (e: any) {
    const c = customOf(e); if (c !== null) return { landed: false, code: String(c) };
    const m = `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`;
    return { landed: false, code: /missing required signature|MissingRequiredSignature/i.test(m) ? "MissingRequiredSignature" : m.replace(/\s+/g, " ").slice(0, 100) };
  }
}
export async function waitWindow(b: Bed) {
  if (!isV5) return;
  for (let i = 0; i < 400; i++) { const s = BigInt(await conn.getSlot("confirmed")); if (s % LE + 3n <= LW) return; await new Promise((r) => setTimeout(r, 120)); }
}
export async function waitSlotN(target: bigint) { for (let i = 0; i < 600 && BigInt(await conn.getSlot("confirmed")) < target; i++) await new Promise((r) => setTimeout(r, 150)); }

/** the pins singleton (Toly's Core + PV ids) must exist before any InitTranche; idempotent */
export async function ensurePins() {
  if (await acct(v2.derivePins(TP)[0])) return;
  await send([v2.initPins(TP, { authority: funder.publicKey, percolator: P, pvProgram: PV })], []);
}
