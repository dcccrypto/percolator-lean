/**
 * Transactions of Companions.RiskController for a holder: open (or change) a position, and leave a market. Both return the instructions
 * of ONE transaction, without the compute budget.
 *
 * Leaving, by the state of the market (the program decides; this only picks the way):
 *   - ACTIVE, the position is worth at least one contract: the program's reduce-only Trade. What the holder's record covers (opened against
 *     the pool) fills at the mark, for free, whatever the LP holds: Core lets the LP close, take over and drop dust in one fill. A part
 *     held against other traders (P2P) is not in the record. An order that reaches into such a part gets the pool's spread on ALL of it
 *     (at most the edge of Core's band) and must pass the pool's size gate and LP lock (1031, 1035). So the covered part goes first, as an
 *     order of its own, and `rest` says what is left: send that, read again and call this again. The transactions are not joined,
 *     because a refusal of the second would take the free one with it.
 *   - ACTIVE, the position is worth no contract (a liquidation has cut its side): Core ClearPosition, then SyncRec for the record.
 *   - ACTIVE, the price is too old: who only closes at the mark needs no young price, so the Trade still works if the record covers all
 *     of it and the LP can close as much itself. Otherwise Core StartWindDown (anybody may call it), then as below.
 *   - WINDDOWN: no order. Core ClearPosition, then SyncRec. No counterparty is needed; the whole position goes (a smaller `qty` is ignored).
 * A Core RefreshPortfolio of the holder comes first wherever Core asks for settled positions: before ClearPosition, and before a Trade
 * if the portfolio has a place in another market.
 *
 * `EXIT_WINDOW_TEXT` is the wording for users. It promises little on purpose; what the risk window is, and what happens past it,
 * is written in docs/risk-spec-2.11.md only.
 */
import { PublicKey, TransactionInstruction } from "@solana/web3.js";
import { STATUS, clearDeadLeg, marketsOf, ownedData, readSnapshot, refreshPortfolio, startWindDown, type Leg, type Market, type Portfolio, type Reader, type Snapshot } from "../core2/index.js";
import * as rc from "./risk.js";

export type { Reader };
export type PoolKeys = { program: PublicKey; cfg: PublicKey; percolator: PublicKey; dex: PublicKey; market: PublicKey; lpPortfolio: PublicKey; rcPda: PublicKey };
export type ExitCtx = PoolKeys & {
  holderPortfolio: PublicKey; holderOwner: PublicKey;
  /** the worst price taken for a part that no record covers. Without it any price inside Core's band is taken: a close must always be possible */
  limitPx?: bigint;
  /** a part that no record covers cannot be traded while the holder has a position in another market whose price is too old (106). True: wind
   *  those markets down in the same transaction, which ends them for everybody. Else this throws and names them */
  windDownOthers?: boolean;
};
/** `free`: at exactly the mark, because the record covers it */
export type ExitStep = { op: "record" } | { op: "refresh" } | { op: "trade"; buys: boolean; qty: bigint; free: boolean } | { op: "windDown"; market: PublicKey } | { op: "clear" } | { op: "syncRec" };
export interface Exit {
  steps: ExitStep[]; ixs: TransactionInstruction[]; desc: string[];
  /** contracts of what was asked that these instructions leave open (0 = all of it goes) */
  rest: bigint;
}
export const MAXQ = rc.U64_MAX;

export const EXIT_WINDOW_TEXT =
  "While the pool is inside its risk window and your own position is solvent, you can close your whole position with no " +
  "deposit from anyone. Outside the window, for example in extreme moves, you may have to wait, trade peer-to-peer, or use wind-down.";

const openLeg = (p: Portfolio, market: PublicKey): Leg | undefined => p.legs.find((l) => l.market.equals(market) && l.side !== 0);
const totalsOf = (m: Market, l: Leg) => (l.sideName === "long" ? { oi: m.oiLong, raw: m.rawBasisLong } : { oi: m.oiShort, raw: m.rawBasisShort });
/** contracts a position is worth, rounded down: the most its holder can trade away */
export const worthOf = (m: Market, l: Leg | undefined): bigint => (l ? rc.closeCap(l.rawBasis, totalsOf(m, l).oi, totalsOf(m, l).raw) : 0n);
export const priceIsOld = (m: Market, slot: bigint): boolean => slot > m.lastOracleSlot && slot - m.lastOracleSlot > m.maxStaleness;
/** Contracts of the position that go for free: the most whose units the record covers (Lean `burnOf`, `quoteExit`). */
export function coveredOf(m: Market, l: Leg | undefined, rec: Pick<rc.TakerRec, "isLong" | "mag"> | null): bigint {
  const worth = worthOf(m, l);
  if (!l || !rec || worth === 0n || rec.mag === 0n || rec.isLong !== (l.sideName === "long")) return 0n;
  if (rec.mag >= l.rawBasis) return worth;
  const { oi, raw } = totalsOf(m, l), q = (rec.mag * oi) / raw;   // the last contract takes all units with it, so a part stays below it
  return q < worth ? q : worth - 1n;
}

type Rec = Parameters<typeof rc.recordFirst>[2];
/** An order against the pool, with the refresh that a taker with other markets needs. Not reduce-only: `limitPx` or `rc.NO_LIMIT`.
 *  `rec`: the account at the taker's record address (null = none). Without it a stranger who sent lamports there makes the first order fail (1032). */
export function orderIxs(a: PoolKeys & { rec?: Rec; marketId: bigint; taker: Portfolio; takerPortfolio: PublicKey; takerOwner: PublicKey; buys: boolean; qty: bigint; limitPx?: rc.LimitPx; reduceOnly?: boolean }): TransactionInstruction[] {
  const held = marketsOf(a.taker), others = held.some((h) => !h.market.equals(a.market));
  return [
    ...rc.recordFirst(a.program, { cfg: a.cfg, payer: a.takerOwner, takerPortfolio: a.takerPortfolio }, a.rec ?? null),
    ...(others ? [refreshPortfolio(a.percolator, { dex: a.dex, portfolio: a.takerPortfolio, markets: held.map((h) => h.market) })] : []),
    rc.trade(a.program, { cfg: a.cfg, percolator: a.percolator, dex: a.dex, market: a.market, marketId: a.marketId, lpPortfolio: a.lpPortfolio, rcPda: a.rcPda,
      takerPortfolio: a.takerPortfolio, takerOwner: a.takerOwner, takerBuys: a.buys, qty: a.qty, limitPx: a.limitPx, reduceOnly: a.reduceOnly, held }),
  ];
}
/** The pool, the trader, the LP, their markets and the record, checked against each other and out of one read. */
async function readPool(conn: Reader, a: PoolKeys, portfolio: PublicKey): Promise<{ s: Snapshot; m: Market; p: Portfolio; cfg: rc.RiskCfg; rec: Rec }> {
  const at = rc.deriveTakerRec(a.program, a.cfg, portfolio)[0];
  const s = await readSnapshot(conn, { core: a.percolator, dex: a.dex }, { portfolios: [portfolio, a.lpPortfolio], markets: [{ market: a.market }], also: [a.cfg, at] });
  const m = s.market(a.market), cfg = rc.parseRiskCfg(ownedData(s.account(a.cfg), a.cfg, a.program, "risk cfg", "RiskController"));
  rc.assertCfgBound(cfg, { percolator: a.percolator, dex: a.dex, market: a.market, marketId: m.marketId });
  if (!cfg.lpPortfolio.equals(a.lpPortfolio)) throw new Error(`the pool of this RiskCfg is ${cfg.lpPortfolio.toBase58()}, not ${a.lpPortfolio.toBase58()}`);
  return { s, m, p: s.portfolio(portfolio), cfg, rec: s.account(at) };
}
/** The same, reading the pool and the taker. */
export async function buildTrade(conn: Reader, a: PoolKeys & { takerPortfolio: PublicKey; takerOwner: PublicKey; buys: boolean; qty: bigint; limitPx?: rc.LimitPx; reduceOnly?: boolean }) {
  const { m, p, rec } = await readPool(conn, a, a.takerPortfolio);
  return orderIxs({ ...a, marketId: m.marketId, taker: p, rec });
}

/** Leave the market with `qty` contracts (default: everything). No steps = nothing to leave. `rest` above 0: the covered part goes now, the
 *  rest needs another call after it. On an old price a part that the pool cannot close by itself is refused here (throws): only a whole exit
 *  may wind the market down. The order is reduce-only; a part that no record covers pays the pool's spread, at most the edge of Core's band. */
export async function buildExit(conn: Reader, a: ExitCtx, qty: bigint = MAXQ): Promise<Exit> {
  if (qty <= 0n) throw new RangeError(`exit: qty must be above 0, got ${qty}`);
  const { s, m, p: H, cfg, rec } = await readPool(conn, a, a.holderPortfolio);
  const steps: ExitStep[] = [], ixs: TransactionInstruction[] = [], desc: string[] = [];
  const push = (st: ExitStep, ix: TransactionInstruction, d: string) => { steps.push(st); ixs.push(ix); desc.push(d); };
  const leg = openLeg(H, a.market);
  if (!leg) return { steps, ixs, desc, rest: 0n };
  const held = marketsOf(H), long = leg.sideName === "long", worth = worthOf(m, leg), ask = qty < worth ? qty : worth;
  const refresh = () => push({ op: "refresh" }, refreshPortfolio(a.percolator, { dex: a.dex, portfolio: a.holderPortfolio, markets: held.map((h) => h.market) }), "Core RefreshPortfolio of the holder");
  const mine = rc.isRecord(a.program, rec), old = m.status === STATUS.ACTIVE && priceIsOld(m, s.slot);
  const covered = coveredOf(m, leg, mine && rec ? rc.parseTakerRec(s.account(rc.deriveTakerRec(a.program, a.cfg, a.holderPortfolio)[0])!.data) : null);
  let trade = m.status === STATUS.ACTIVE && worth > 0n;
  if (trade && old) { // only at the mark, and only if the LP can close the same amount itself
    const lp = openLeg(s.portfolio(a.lpPortfolio), a.market);
    trade = covered >= ask && !!lp && lp.side !== leg.side && worthOf(m, lp) >= ask;
  }
  if (trade) {
    const free = covered > 0n, send = !free || covered >= ask ? qty : covered, rest = !free || covered >= ask ? 0n : ask - covered;
    if (!free && (cfg.spreadBps > 0n || m.tradeFeeBps > 0n)) {
      const dead = H.legs.filter((l) => l.side !== 0 && !l.market.equals(a.market) && s.market(l.market).status === STATUS.ACTIVE && priceIsOld(s.market(l.market), s.slot));
      if (dead.length && !a.windDownOthers)
        throw new Error(`this position was not opened against the pool, so Core closes it only while all your other positions have a young price. Too old: market ${dead.map((l) => l.market.toBase58()).join(", ")}. Wait for a price there, or wind that market down first`);
      for (const l of dead) push({ op: "windDown", market: l.market }, startWindDown(a.percolator, { market: l.market }), `Core StartWindDown of the other market ${l.market.toBase58()} (its price is too old)`);
    }
    for (const ix of rc.recordFirst(a.program, { cfg: a.cfg, payer: a.holderOwner, takerPortfolio: a.holderPortfolio }, rec)) push({ op: "record" }, ix, "the record's address holds somebody's lamports: make the record first");
    if (held.some((h) => !h.market.equals(a.market))) refresh();
    push({ op: "trade", buys: !long, qty: send, free }, rc.trade(a.program, { ...a, marketId: m.marketId, takerPortfolio: a.holderPortfolio, takerOwner: a.holderOwner, takerBuys: !long, qty: send, limitPx: free ? undefined : a.limitPx, reduceOnly: true, held }),
      `RC Trade reduce-only ${send === MAXQ ? "everything" : `${long ? "sell" : "buy"} ${send}`}, ${free ? "at the mark" : `at the pool's spread (${cfg.spreadBps} bps, at most the edge of Core's band)`}`);
    return { steps, ixs, desc, rest };
  }
  // From here on everything goes and, with an old price, the market ends for everybody: never as the answer to a wish to close a part
  if (old && worth > 0n && qty < worth) throw new Error(`the price is too old and the pool cannot close ${qty} by itself: wait for a price, or close everything (that winds the market down)`);
  if (old && worth > 0n) push({ op: "windDown", market: a.market }, startWindDown(a.percolator, { market: a.market }), "Core StartWindDown (the price is too old)");
  refresh();
  push({ op: "clear" }, clearDeadLeg(a.percolator, { market: a.market, portfolio: a.holderPortfolio }), "Core ClearPosition");
  if (mine) push({ op: "syncRec" }, rc.syncRec(a.program, { cfg: a.cfg, takerPortfolio: a.holderPortfolio, market: a.market }), "RC SyncRec (the record follows)");
  return { steps, ixs, desc, rest: 0n };
}
/** Everything: `buildExit` with qty u64::MAX. */
export const buildFullExit = (conn: Reader, a: ExitCtx) => buildExit(conn, a, MAXQ);
