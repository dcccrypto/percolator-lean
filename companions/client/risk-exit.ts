/**
 * v7 exit transaction builder for Companions.RiskController (decision PROD-010, two books LP_L / LP_S). Reads the Core market
 * and the holder's portfolio and returns the instructions of ONE transaction that takes the holder's leg (or `qty` of it)
 * out of this market. No step needs another party's signature or another party's capital except the receiving book's:
 *   - ACTIVE, fresh oracle, own side oi > 0: ONE RC Trade, reduce-only (close-all = qty u64::MAX). The RC routes it: a pure
 *     Core mode 1 against the opposite book when its exact simulation lands it, else the holder's whole close cap handed at
 *     mark into the book on the holder's own side (Core mode 2 / 3).
 *     v7b (council lean-risk-r8 #3): when the own-side book is under its rule on settled equity (its hand-off may get Core
 *     107/108), the same tx first moves the other book's capital into it: Core RefreshLeg of the other book + RC Rebalance (op 14,
 *     permissionless, capped at the book's deficit). No gift from the holder; needs `cure` (an rcPda-authority escrow token
 *     account and the vault accounts).
 *   - ACTIVE with the oracle older than maxStaleness: Core StartWindDown (permissionless) first, then as WINDDOWN.
 *   - WINDDOWN (or ACTIVE with the holder's side oi 0): Core ClearDeadLeg of the holder's own leg (permissionless; RefreshLeg
 *     of her other markets first), then RC SyncRec so the coverage record follows the cleared leg.
 * lpShort == lpPortfolio = a v6 cfg (one LP; RED runs on the reviewed v6 ELF only): the trade goes out in the v6 layout.
 * The on-chain program decides; `route` is what this client expects the RC to do (client/risk-plan.ts rcRoute).
 */
import { ComputeBudgetProgram, Connection, PublicKey, Transaction, TransactionInstruction } from "@solana/web3.js";
import { clearDeadLeg, refreshLeg, startWindDown } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { parseMarket, parsePortfolio, type Portfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import * as rc from "./risk.js";
import { rcRoute, simFrom } from "./risk-plan.js";

export type ExitCtx = {
  program: PublicKey; cfg: PublicKey; percolator: PublicKey; dex: PublicKey; market: PublicKey; lpPortfolio: PublicKey; lpShort: PublicKey; rcPda: PublicKey;
  holderPortfolio: PublicKey; holderOwner: PublicKey; slot?: bigint;
  /** v7 flags bit 2: hand into the holder's own-side book only; default: decided by simulating the opposite-book route */
  ownOnly?: boolean; noSimulate?: boolean;
  /** v7b: accounts for the RC Rebalance cure (escrow = SPL token account whose authority is rcPda); no cure without it */
  cure?: { escrow: PublicKey; mint: PublicKey; vault: PublicKey; tokenProgram: PublicKey };
};
export type ExitStep = { op: "trade"; buys: boolean; qty: bigint; closeAll: boolean; opp: boolean; bookLong: boolean } | { op: "windDown" } | { op: "clearOwn" } | { op: "syncRec" }
  | { op: "rebalance"; amount: bigint; srcLong: boolean };
const legIn = (p: Portfolio, mkt: PublicKey) => p.legs.find((l) => l.market.equals(mkt) && l.sideName !== "flat" && l.rawBasis > 0n);
export const MAXQ = (1n << 64n) - 1n;

/** Build the exit of `qty` (default: the whole leg). `steps` empty = nothing to exit in this market. */
export async function buildExit(conn: Connection, a: ExitCtx, qty: bigint = MAXQ): Promise<{ steps: ExitStep[]; ixs: TransactionInstruction[]; desc: string[] }> {
  const get = async (k: PublicKey) => { const i = await conn.getAccountInfo(k, "confirmed"); if (!i) throw new Error(`missing account ${k.toBase58()}`); return i.data as Buffer; };
  const m = parseMarket(await get(a.market)); const H = parsePortfolio(await get(a.holderPortfolio));
  const slot = a.slot ?? BigInt(await conn.getSlot("confirmed"));
  const hLeg = legIn(H, a.market); const steps: ExitStep[] = [], ixs: TransactionInstruction[] = [], desc: string[] = [];
  if (!hLeg) return { steps, ixs, desc };
  const push = (st: ExitStep, ix: TransactionInstruction, d: string) => { steps.push(st); ixs.push(ix); desc.push(d); };
  const long = hLeg.sideName === "long"; const ownOi = long ? m.oiLong : m.oiShort;
  const stale = m.status === 0 && slot > m.lastOracleSlot && slot - m.lastOracleSlot > m.maxStaleness;
  const otherMarkets = H.legs.filter((l) => l.sideName !== "flat" && l.rawBasis > 0n && !l.market.equals(a.market)).map((l) => l.market);
  if (m.status === 0 && !stale && ownOi > 0n) {
    const tBuys = !long; const opp = parsePortfolio(await get(tBuys ? a.lpPortfolio : a.lpShort));
    const r = rcRoute(simFrom(m, hLeg, legIn(opp, a.market)), qty, tBuys, true);
    const v6 = a.lpShort.equals(a.lpPortfolio);
    const mk = (ownOnly: boolean) => rc.trade(a.program, { cfg: a.cfg, percolator: a.percolator, dex: a.dex, market: a.market, lpPortfolio: a.lpPortfolio, lpShort: v6 ? undefined : a.lpShort, rcPda: a.rcPda,
      takerPortfolio: a.holderPortfolio, takerOwner: a.holderOwner, takerBuys: tBuys, qty, reduceOnly: true, ownOnly, markets: otherMarkets });
    // the opposite book's mode 1 also settles that book; if the simulated tx is refused, the holder asks for her own side only
    // (flags bit 2): then nothing about the opposite book is on her path (risk-v22 spec 2.8, ExitV7.own_only_never_opp)
    let ownOnly = !!a.ownOnly && !v6;
    if (r.opp && !ownOnly && !v6 && !a.noSimulate) { const tx = new Transaction().add(ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 }), mk(false));
      tx.feePayer = a.holderOwner; tx.recentBlockhash = (await conn.getLatestBlockhash("confirmed")).blockhash;
      const sim = await conn.simulateTransaction(tx); if (sim.value.err !== null) ownOnly = true; }
    const viaOpp = r.opp && !ownOnly;
    // v7b cure: the own-side book (LP_L for a long holder) is under its rule on settled equity -> Rebalance from the other book first
    if (!viaOpp && !v6 && a.cure) {
      const cfg = rc.parseRiskCfg(await get(a.cfg)); const fL = parsePortfolio(await get(a.lpPortfolio)), fS = parsePortfolio(await get(a.lpShort));
      const bm = rc.booksModel(m, cfg, fL, fS, a.market); const dst = long ? bm.L : bm.S, src = long ? bm.S : bm.L;
      const amt = dst.eq < dst.req0 ? rc.cureAmount(src.eq, src.free, src.req, src.req0, dst.eq, dst.req, dst.req0, dst.debt) : 0n;
      if (amt > 0n) {
        const srcK = long ? a.lpShort : a.lpPortfolio, dstK = long ? a.lpPortfolio : a.lpShort; const srcF = long ? fS : fL;
        const cureIxs: TransactionInstruction[] = [];
        if (legIn(srcF, a.market)) cureIxs.push(refreshLeg(a.percolator, { dex: a.dex, market: a.market, portfolio: srcK }));
        cureIxs.push(rc.rebalance(a.program, { cfg: a.cfg, percolator: a.percolator, dex: a.dex, market: a.market, src: srcK, dst: dstK, rcPda: a.rcPda,
          escrow: a.cure.escrow, mint: a.cure.mint, vault: a.cure.vault, tokenProgram: a.cure.tokenProgram, caller: a.holderOwner, amount: amt }));
        for (const ix of cureIxs) ixs.push(ix);
        steps.push({ op: "rebalance", amount: amt, srcLong: !long }); desc.push(`RC Rebalance ${amt} from ${long ? "LP_S" : "LP_L"} into ${long ? "LP_L" : "LP_S"} (book under its rule)`);
      }
    }
    push({ op: "trade", buys: tBuys, qty, closeAll: qty === MAXQ, opp: viaOpp, bookLong: viaOpp ? r.bookLong : !tBuys }, mk(ownOnly),
      `RC Trade reduce-only${ownOnly ? " own-side-only" : ""} ${qty === MAXQ ? "close-all" : `${tBuys ? "buy" : "sell"} ${qty}`} -> ${viaOpp ? "mode 1 vs the opposite book" : `hand-off into ${!tBuys ? "LP_L" : "LP_S"}`}`);
    return { steps, ixs, desc };
  }
  if (m.status === 2) throw new Error("market RESOLVED: exit via Core settlement, not a trade");
  if (stale) push({ op: "windDown" }, startWindDown(a.percolator, { market: a.market }), "Core StartWindDown (oracle older than maxStaleness)");
  for (const mk of otherMarkets) { const ix = refreshLeg(a.percolator, { dex: a.dex, market: mk, portfolio: a.holderPortfolio }); ixs.push(ix); desc.push(`Core RefreshLeg ${mk.toBase58().slice(0, 8)}`); }
  push({ op: "clearOwn" }, clearDeadLeg(a.percolator, { dex: a.dex, market: a.market, portfolio: a.holderPortfolio, otherMarkets }), "Core ClearDeadLeg (own leg)");
  if (await conn.getAccountInfo(rc.deriveTakerRec(a.program, a.cfg, a.holderPortfolio)[0], "confirmed"))
    push({ op: "syncRec" }, rc.syncRec(a.program, { cfg: a.cfg, takerPortfolio: a.holderPortfolio, market: a.market }), "RC SyncRec (the record follows the cleared leg)");
  return { steps, ixs, desc };
}
/** The whole leg: `buildExit` with qty u64::MAX. */
export const buildFullExit = (conn: Connection, a: ExitCtx) => buildExit(conn, a, MAXQ);
