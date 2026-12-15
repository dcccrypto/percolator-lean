/**
 * v7b keeper tick for Companions.RiskController (council lean-risk-r8 #5). Everything here is permissionless and optional:
 * no exit depends on it (an exit hands into the holder's own-side book, and client/risk-exit.ts adds its own Rebalance cure).
 *   1. RC Crank (op 2): stress snapshot + ratchet.
 *   2. RC Rebalance (op 14) into a book that is under its rule on settled equity, from the other book, capped at the deficit
 *      (the RC refuses 1036 unless the source keeps its rule; see `rc.cureAmount`).
 *   3. RC Net (op 13) when it simulates: it lowers OI and gross IM; the RC reverts it (1035) if it would leave a book under
 *      its rule, so it can never strip a holder's landing exit.
 * Why Net is not inside Crank: Crank needs no Core accounts and never fails on book state; Net needs the Core accounts, is
 * refused whenever a book is under its rule, and is never needed for liveness.
 * Each instruction is returned separately with the result of its own simulation; the caller sends the ones that land.
 */
import { ComputeBudgetProgram, Connection, PublicKey, Transaction, TransactionInstruction } from "@solana/web3.js";
import { refreshLeg } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { parseMarket, parsePortfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import * as rc from "./risk.js";

export type KeeperCtx = {
  program: PublicKey; cfg: PublicKey; percolator: PublicKey; dex: PublicKey; market: PublicKey; lpPortfolio: PublicKey; lpShort: PublicKey; rcPda: PublicKey;
  payer: PublicKey; cure?: { escrow: PublicKey; mint: PublicKey; vault: PublicKey; tokenProgram: PublicKey };
};
export type KeeperStep = { what: "crank" | "rebalance" | "net"; ixs: TransactionInstruction[]; lands: boolean; note: string };

export async function keeperTick(conn: Connection, k: KeeperCtx): Promise<KeeperStep[]> {
  const get = async (x: PublicKey) => { const i = await conn.getAccountInfo(x, "confirmed"); if (!i) throw new Error(`missing account ${x.toBase58()}`); return i.data as Buffer; };
  const sim = async (ixs: TransactionInstruction[]) => { const tx = new Transaction().add(ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 }), ...ixs);
    tx.feePayer = k.payer; tx.recentBlockhash = (await conn.getLatestBlockhash("confirmed")).blockhash; return (await conn.simulateTransaction(tx)).value.err === null; };
  const out: KeeperStep[] = [];
  const crank = [rc.crank(k.program, { cfg: k.cfg, market: k.market, lpPortfolio: k.lpPortfolio, lpShort: k.lpShort })];
  out.push({ what: "crank", ixs: crank, lands: await sim(crank), note: "RC Crank" });
  const m = parseMarket(await get(k.market)), c = rc.parseRiskCfg(await get(k.cfg));
  const fL = parsePortfolio(await get(k.lpPortfolio)), fS = parsePortfolio(await get(k.lpShort));
  const bm = rc.booksModel(m, c, fL, fS, k.market);
  if (k.cure) for (const [dstLong, dst, src] of [[true, bm.L, bm.S], [false, bm.S, bm.L]] as const) {
    if (dst.eq >= dst.req) continue;
    const amt = rc.cureAmount(src.eq, src.free, src.req, src.req0, dst.eq, dst.req, dst.req0, dst.debt); if (amt === 0n) continue;
    const srcK = dstLong ? k.lpShort : k.lpPortfolio, dstK = dstLong ? k.lpPortfolio : k.lpShort, srcF = dstLong ? fS : fL;
    const ixs: TransactionInstruction[] = [];
    if (srcF.legs.some((l) => l.market.equals(k.market) && l.sideName !== "flat" && l.rawBasis > 0n)) ixs.push(refreshLeg(k.percolator, { dex: k.dex, market: k.market, portfolio: srcK }));
    ixs.push(rc.rebalance(k.program, { cfg: k.cfg, percolator: k.percolator, dex: k.dex, market: k.market, src: srcK, dst: dstK, rcPda: k.rcPda, ...k.cure, caller: k.payer, amount: amt }));
    out.push({ what: "rebalance", ixs, lands: await sim(ixs), note: `Rebalance ${amt} into ${dstLong ? "LP_L" : "LP_S"} (settled equity ${dst.eq} < rule ${dst.req})` });
  }
  const net = [rc.net(k.program, { cfg: k.cfg, percolator: k.percolator, dex: k.dex, market: k.market, lpPortfolio: k.lpPortfolio, lpShort: k.lpShort, rcPda: k.rcPda })];
  out.push({ what: "net", ixs: net, lands: await sim(net), note: "RC Net (reverts 1035 if a book would end under its rule)" });
  return out;
}
