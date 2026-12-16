/**
 * v8 exit transaction builder for Companions.RiskController (one LP + two receivers, DESIGN.md §3). Reads the Core market,
 * the holder's portfolio and the LP and returns the instructions of ONE transaction (≤ 3 program instructions) that takes the
 * holder's leg (or `qty` of it) out of this market. No step needs another party's signature or capital except the LP's
 * (a hand-off) or a receiver's (≤ 4 atoms, Split):
 *   - ACTIVE, fresh oracle, own side oi > 0, close cap q of the leg, the LP's opposite cap c (Lean `exitCase`):
 *       q = 0 (Core dust): Core ClearDeadLeg of the holder's own leg + RC SyncRec (route case 0);
 *       LP flat / same side: RC Trade reduce-only close-all, the whole cap handed into the LP (case 2);
 *       LP opposite leg Core dust (c = 0): Core ClearDeadLeg of the LP's leg, then the RC Trade (case 1);
 *       c = q or c ≥ q + 2: RC Trade (Core mode 1 of q; 3a/3b); c ≤ q − 2: RC Trade (mode 4 of c + q2; 3c);
 *       |q − c| = 1: RC Split (j ≤ 4 atoms into the same-side receiver) then, unless that emptied the leg, the RC Trade (3d/3e).
 *         If that receiver would be left short of one more exit (the RC's post-Split check, 1037), the RC itself deposits the
 *         shortfall (settle debt included) from the holder's token account inside the Split (`topUp` accounts; v8b, council
 *         r10c #3), and holds it in `rxHeld` out of lpAuth's reach (#4).
 *     A partial `qty` is one RC Trade reduce-only of `qty`.
 *   - ACTIVE with the oracle older than maxStaleness: Core StartWindDown (permissionless) first, then as WINDDOWN.
 *   - WINDDOWN (or ACTIVE with the holder's side oi 0): Core ClearDeadLeg of the holder's own leg (permissionless; RefreshLeg
 *     of her other markets first), then RC SyncRec so the coverage record follows the cleared leg.
 * The on-chain program decides; `ec` is what this client expects (client/risk-plan.ts closeAllPlan, ExitV8.solo_exit_v8).
 * Capital (v8b, owner decisions PROD-016 / PROD-018 / PROD-020; `EXIT_WINDOW_TEXT` is the user-facing wording): a same-side
 * exit needs LP capital, and the LP's stress lock guarantees it, with no deposit by anyone, inside a TWO-SIDED window
 * (CapitalV8.window_path, hypotheses hb + hp): since the last LANDED lock check (`lpCovers`: an open or uncovered fill 1035, an
 * LpWithdraw src 0 1029, a Drain of case 0/4 1035; NOT a case-3 or qty-0 Drain, NOT a receiver LpWithdraw src 1/2, self-attack r5
 * A3-RANCH), the K move in price units per effective unit (= the mark move + the funding paid to longs since that check; it equals
 * Core's kSide move only while the side's oi = raw) stays within ±⌈p0·σ/1e4⌉ (20% of the lock mark p0) after every oracle update
 * (funding-only ones included), in EITHER direction, and the mark at the exit is ≤ p0 + σ. A K excursion beyond σ either way
 * ends the window even if K comes back, including one from funding paid TO the LP's side (council r11; rows FUND22 / FUND23).
 * Past the window the hand-off can be refused 107; the client then has no gift-free route to offer. The runtime hypotheses
 * hUa / hDa / hbook / hfees / hpost of window_path, and no liquidation / ADL on the market since the lock (the model has no
 * ADL event), are assumed, not proved (spec §2.11, self-attack r6).
 */
import { Connection, PublicKey, TransactionInstruction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID } from "@solana/spl-token";
import { clearDeadLeg, refreshLeg, startWindDown, type VaultAccounts } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { parseMarket, parsePortfolio, type Portfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import * as rc from "./risk.js";
import { closeAllPlan, simFrom } from "./risk-plan.js";

export type ExitCtx = {
  program: PublicKey; cfg: PublicKey; percolator: PublicKey; dex: PublicKey; market: PublicKey; lpPortfolio: PublicKey; rxLong: PublicKey; rxShort: PublicKey; rcPda: PublicKey;
  holderPortfolio: PublicKey; holderOwner: PublicKey; slot?: bigint;
  /** the holder's token account (and the Core vault) the RC's Split draws a receiver top-up from; without it the Split carries no
   *  top-up accounts (and lands only if the receiver is already covered) */
  topUp?: { vault: VaultAccounts; sourceToken: PublicKey };
};
export type ExitStep = { op: "trade"; buys: boolean; qty: bigint; closeAll: boolean; ec: number } | { op: "windDown" } | { op: "clearOwn" } | { op: "clearLp" } | { op: "syncRec" }
  | { op: "split"; j: bigint; topUp: bigint };
const legIn = (p: Portfolio, mkt: PublicKey) => p.legs.find((l) => l.market.equals(mkt) && l.sideName !== "flat" && l.rawBasis > 0n);
export const MAXQ = (1n << 64n) - 1n;

/** The exit promise in user terms (PROD-016 / PROD-018 / PROD-020; spec §2.11 v8d; CapitalV8.window_path hb + hp; rows FUND20-23). */
export const EXIT_WINDOW_TEXT =
  "While your own position is solvent, you can close it in one transaction without anyone else depositing anything, as long " +
  "as, since the pool's lock was last checked: (1) after every oracle update (including ones that only charge funding), the " +
  "pool's price-plus-funding index has moved by no more than 20% of the price at that check, up or down, and (2) when you " +
  "close, the price is at most 20% above the price at that check. The index moves with the price and with funding: funding " +
  "paid by shorts pushes it up, funding paid by longs pushes it down, whichever side the pool is on. A move of the index " +
  "beyond 20% in either direction ends the guarantee, even a move in the pool's favour and even if the index later comes " +
  "back. The guarantee also assumes no forced deleveraging (ADL) on this market since that check. In one rare case (a " +
  "one-unit mismatch with the pool) the close first tops up a small helper account from your own wallet; the pool sizes it " +
  "on-chain, and in every test it has been far below your own position's margin. The lock is checked by every new position " +
  "or uncovered fill through the pool, every withdrawal from the pool's own account, and every drain that hands a position " +
  "into the pool; other drains and withdrawals from the pool's receivers do not restart the window. With a flat price, " +
  "maximum funding in one direction uses the whole window in about 6.5 days on a market capped at 1%/8h, or 16 hours at " +
  "10%/8h. Beyond the window you can wait (the next lock check that passes restarts the window; a close may also go through " +
  "without it, but that is not promised), close peer-to-peer with any counterparty, or, if the oracle goes stale, use the " +
  "market's wind-down. To back this, the pool's own exposure is capped at 3.83x its capital (at the 20% setting).";

/** Build the exit of `qty` (default: the whole leg). `steps` empty = nothing to exit in this market. */
export async function buildExit(conn: Connection, a: ExitCtx, qty: bigint = MAXQ): Promise<{ steps: ExitStep[]; ixs: TransactionInstruction[]; desc: string[]; ec: number }> {
  const get = async (k: PublicKey) => { const i = await conn.getAccountInfo(k, "confirmed"); if (!i) throw new Error(`missing account ${k.toBase58()}`); return i.data as Buffer; };
  const m = parseMarket(await get(a.market)); const H = parsePortfolio(await get(a.holderPortfolio));
  const slot = a.slot ?? BigInt(await conn.getSlot("confirmed"));
  const hLeg = legIn(H, a.market); const steps: ExitStep[] = [], ixs: TransactionInstruction[] = [], desc: string[] = [];
  if (!hLeg) return { steps, ixs, desc, ec: 9 };
  const push = (st: ExitStep, ix: TransactionInstruction, d: string) => { steps.push(st); ixs.push(ix); desc.push(d); };
  const long = hLeg.sideName === "long"; const ownOi = long ? m.oiLong : m.oiShort;
  const stale = m.status === 0 && slot > m.lastOracleSlot && slot - m.lastOracleSlot > m.maxStaleness;
  const otherMarkets = H.legs.filter((l) => l.sideName !== "flat" && l.rawBasis > 0n && !l.market.equals(a.market)).map((l) => l.market);
  const hasRec = !!(await conn.getAccountInfo(rc.deriveTakerRec(a.program, a.cfg, a.holderPortfolio)[0], "confirmed"));
  const clearOwn = () => {
    for (const mk of otherMarkets) { const ix = refreshLeg(a.percolator, { dex: a.dex, market: mk, portfolio: a.holderPortfolio }); ixs.push(ix); desc.push(`Core RefreshLeg ${mk.toBase58().slice(0, 8)}`); }
    push({ op: "clearOwn" }, clearDeadLeg(a.percolator, { dex: a.dex, market: a.market, portfolio: a.holderPortfolio, otherMarkets }), "Core ClearDeadLeg (own leg)");
    if (hasRec) push({ op: "syncRec" }, rc.syncRec(a.program, { cfg: a.cfg, takerPortfolio: a.holderPortfolio, market: a.market }), "RC SyncRec (the record follows the cleared leg)");
  };
  if (m.status === 0 && !stale && ownOi > 0n) {
    const tBuys = !long; const LP = parsePortfolio(await get(a.lpPortfolio));
    const plan = closeAllPlan(simFrom(m, hLeg, legIn(LP, a.market)));
    const accts = { cfg: a.cfg, percolator: a.percolator, dex: a.dex, market: a.market, lpPortfolio: a.lpPortfolio, rxLong: a.rxLong, rxShort: a.rxShort, rcPda: a.rcPda };
    const tr = (ec: number) => push({ op: "trade", buys: tBuys, qty, closeAll: qty === MAXQ, ec }, rc.trade(a.program, { ...accts, takerPortfolio: a.holderPortfolio, takerOwner: a.holderOwner,
      takerBuys: tBuys, qty, reduceOnly: true, markets: otherMarkets }), `RC Trade reduce-only ${qty === MAXQ ? "close-all" : `${tBuys ? "buy" : "sell"} ${qty}`} (exit case ${ec})`);
    if (qty !== MAXQ && qty < plan.q) { tr(9); return { steps, ixs, desc, ec: 9 }; }
    if (plan.q === 0n) { clearOwn(); return { steps, ixs, desc, ec: 9 }; }
    if (plan.ec === 1) {
      push({ op: "clearLp" }, clearDeadLeg(a.percolator, { dex: a.dex, market: a.market, portfolio: a.lpPortfolio, otherMarkets: [] }), "Core ClearDeadLeg (the LP's Core-dust leg, F1)");
      tr(0); return { steps, ixs, desc, ec: 1 };
    }
    if (plan.ec === 5 && plan.qty === null) {
      await splitSteps(conn, a, m, long, plan.j, push);
      if (plan.j < plan.q) tr(3);
      return { steps, ixs, desc, ec: 5 };
    }
    tr(plan.ec); return { steps, ixs, desc, ec: plan.ec };
  }
  if (m.status === 2) throw new Error("market RESOLVED: exit via Core settlement, not a trade");
  if (stale) push({ op: "windDown" }, startWindDown(a.percolator, { market: a.market }), "Core StartWindDown (oracle older than maxStaleness)");
  clearOwn();
  return { steps, ixs, desc, ec: 9 };
}
type Push = (st: ExitStep, ix: TransactionInstruction, d: string) => void;
/** The Split step of an exit (case 5): the RC Split, with the holder's token accounts (`a.topUp`) so the RC deposits the
 *  receiver's shortfall to its Split need itself (`rxTopUp`: settle debt included; event 168). The split step's `topUp` is the
 *  amount this client expects the RC to deposit (0 = none); the chain decides. */
async function splitSteps(conn: Connection, a: ExitCtx, m: ReturnType<typeof parseMarket>, long: boolean, j: bigint, push: Push) {
  const rxK = long ? a.rxLong : a.rxShort; const i = await conn.getAccountInfo(rxK, "confirmed"); if (!i) throw new Error(`missing receiver ${rxK.toBase58()}`);
  const amt = rc.rxTopUp(m, parsePortfolio(i.data as Buffer), a.market, long, j);
  const t = a.topUp ? { holderTok: a.topUp.sourceToken, mint: a.topUp.vault.mint, vault: a.topUp.vault.vault, tokenProgram: a.topUp.vault.tokenProgram ?? TOKEN_PROGRAM_ID } : undefined;
  push({ op: "split", j, topUp: t ? amt : 0n }, rc.split(a.program, { cfg: a.cfg, percolator: a.percolator, dex: a.dex, market: a.market, lpPortfolio: a.lpPortfolio, rxLong: a.rxLong, rxShort: a.rxShort,
    rcPda: a.rcPda, holderPortfolio: a.holderPortfolio, holderOwner: a.holderOwner, topUp: t }),
    `RC Split ${j} into ${long ? "RX_L" : "RX_S"}${amt > 0n ? ` (the RC deposits ${amt} atoms of the holder's into it first)` : ""}`);
}
/** The Split step alone (top-up + RC Split) for a holder in exit case 5, whether or not Core would net the plain close-all. */
export async function buildSplit(conn: Connection, a: ExitCtx) {
  const get = async (k: PublicKey) => { const i = await conn.getAccountInfo(k, "confirmed"); if (!i) throw new Error(`missing account ${k.toBase58()}`); return i.data as Buffer; };
  const m = parseMarket(await get(a.market)); const hLeg = legIn(parsePortfolio(await get(a.holderPortfolio)), a.market); if (!hLeg) throw new Error("holder has no leg");
  const plan = closeAllPlan(simFrom(m, hLeg, legIn(parsePortfolio(await get(a.lpPortfolio)), a.market))); if (plan.ec !== 5) throw new Error(`exit case ${plan.ec}, not 5`);
  const steps: ExitStep[] = [], ixs: TransactionInstruction[] = [], desc: string[] = [];
  await splitSteps(conn, a, m, hLeg.sideName === "long", plan.j, (st, ix, d) => { steps.push(st); ixs.push(ix); desc.push(d); });
  return { steps, ixs, desc, j: plan.j };
}
/** The whole leg: `buildExit` with qty u64::MAX. */
export const buildFullExit = (conn: Connection, a: ExitCtx) => buildExit(conn, a, MAXQ);
