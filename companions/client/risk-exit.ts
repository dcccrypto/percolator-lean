/**
 * v6 full-exit transaction builder for Companions.RiskController (council lean-risk-r6 finding 4: the client builds the
 * whole exit, not abstract steps). Reads the Core market, the holder's and the LP's portfolios and the cfg's reserves,
 * takes `fullExitRoute` (client/risk-plan.ts; spec §2.7) and returns the instructions of ONE transaction:
 *   - the holder's coverage record when missing (RC Op 7, the holder pays its rent: REC_RENT lamports);
 *   - `fund`: a Core deposit into each receiver of a step that has less free capital than `fund.minFree` (Core 107/108 cure);
 *   - RefreshLeg of the holder's other-market legs before a GIVE (Core 122 cure: GIVE checks her whole-portfolio IM);
 *   - StartWindDown + ClearDeadLeg of her own leg when the oracle is older than maxStaleness (Core 106 cure);
 *   - the route steps: Cure (op 10), Sink/Give (op 11), reduce-only close-all (op 1 flags 1), ClearDeadLeg.
 * No step needs another party's signature; the holder signs (and pays fees). The on-chain program decides.
 */
import { Connection, PublicKey, TransactionInstruction } from "@solana/web3.js";
import { clearDeadLeg, depositCollateral, refreshLeg, startWindDown } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { parseMarket, parsePortfolio, type Portfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { PORTFOLIO_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import * as rc from "./risk.js";
import { exitRoute, simCap, simFrom, type RouteStep, type SimState } from "./risk-plan.js";

const OWNER_OFF = 56, DEX_OFF = 24; // Core Portfolio header (PflOff.owner / PflOff.dex)
/** Unlocked capital (µ-units) a reserve must hold to RECEIVE a SINK (it is the buyer: Core's fee K:1104-1106 and IM K:1114).
 *  Anyone can create a reserve (op 8 is permissionless), so a donated, unfunded one is skipped when a funded one exists. */
export const RES_MIN_FREE = 10_000n;
export type Reserve = { key: PublicKey; side: 0 | 1 | 2; raw: bigint; cap: bigint; capital: bigint };
export type ExitCtx = {
  program: PublicKey; cfg: PublicKey; percolator: PublicKey; dex: PublicKey; market: PublicKey; lpPortfolio: PublicKey; rcPda: PublicKey;
  holderPortfolio: PublicKey; holderOwner: PublicKey;
  /** the cfg's reserves; default: every Core portfolio of `dex` owned by `rcPda` other than the LP (`findReserves`) */
  reserves?: PublicKey[];
  /** optional Core deposits (Core 107/108 cures) into each receiver with less than `minFree` free capital */
  fund?: { depositor: PublicKey; sourceToken: PublicKey; mint: PublicKey; vault: PublicKey; tokenProgram?: PublicKey; amount: bigint; minFree: bigint };
  slot?: bigint;
};
const sideOf = (n: string): 0 | 1 | 2 => (n === "long" ? 1 : n === "short" ? 2 : 0);
const legIn = (p: Portfolio, mkt: PublicKey) => p.legs.find((l) => l.market.equals(mkt) && l.sideName !== "flat" && l.rawBasis > 0n);

/** Every Core portfolio of `dex` whose owner is the cfg's rcPda, except the LP: the cfg's reserves (op 8 InitReserve). */
export async function findReserves(conn: Connection, percolator: PublicKey, dex: PublicKey, rcPda: PublicKey, lp: PublicKey): Promise<PublicKey[]> {
  const xs = await conn.getProgramAccounts(percolator, { commitment: "confirmed", filters: [{ dataSize: PORTFOLIO_SIZE },
    { memcmp: { offset: OWNER_OFF, bytes: rcPda.toBase58() } }, { memcmp: { offset: DEX_OFF, bytes: dex.toBase58() } }] });
  return xs.map((x) => x.pubkey).filter((k) => !k.equals(lp));
}

const MAXQ = (1n << 64n) - 1n;
/** Build the exit of `qty` (default: the whole leg). Returns the route, the instructions (in order) and a one-line
 *  description per instruction. A full exit always has a route (`ExitN.exit_route_ok`); a partial size may have none
 *  (`steps` empty: close fully instead). */
export async function buildExit(conn: Connection, a: ExitCtx, qty: bigint = MAXQ): Promise<{ steps: RouteStep[]; ixs: TransactionInstruction[]; desc: string[]; reserves: Reserve[]; full: boolean }> {
  const get = async (k: PublicKey) => { const i = await conn.getAccountInfo(k, "confirmed"); if (!i) throw new Error(`missing account ${k.toBase58()}`); return i.data as Buffer; };
  const m = parseMarket(await get(a.market)); const H = parsePortfolio(await get(a.holderPortfolio)); const L = parsePortfolio(await get(a.lpPortfolio));
  const slot = a.slot ?? BigInt(await conn.getSlot("confirmed"));
  const hLeg = legIn(H, a.market), lLeg = legIn(L, a.market);
  const s: SimState = simFrom(m, hLeg, lLeg);
  const x = s.t.side; const tBuys = x === 2;
  const active = m.status === 0, wd = m.status === 1;
  const stale = active && slot > m.lastOracleSlot && slot - m.lastOracleSlot > m.maxStaleness;
  const { steps, full } = exitRoute(s, qty, tBuys, active, wd, 0n, { stale });
  // reserves on this market, with their Core close caps
  const keys = a.reserves ?? (await findReserves(conn, a.percolator, a.dex, a.rcPda, a.lpPortfolio));
  const reserves: Reserve[] = [];
  for (const k of keys) { const P = parsePortfolio(await get(k)); const l = legIn(P, a.market); const side = l ? sideOf(l.sideName) : 0;
    const raw = l?.rawBasis ?? 0n; const cap = side ? simCap({ ...s, t: { side, raw } }, "t", side) : 0n;
    reserves.push({ key: k, side, raw, cap, capital: P.capital }); }
  const byCap = (xs: Reserve[]) => xs.sort((p, q) => (q.cap > p.cap ? 1 : q.cap < p.cap ? -1 : 0));
  const best = (f: (r: Reserve) => boolean) => byCap(reserves.filter(f))[0];
  // a receiving reserve (SINK): one with free capital first, then the largest cap; else (all broke) `fund` deposits into it
  const bestRecv = (f: (r: Reserve) => boolean) => { const xs = reserves.filter(f); const ok = xs.filter((r) => r.capital >= RES_MIN_FREE); return byCap(ok.length ? ok : xs)[0]; };
  const ox = x === 1 ? 2 : 1;
  const ixs: TransactionInstruction[] = [], desc: string[] = [];
  const push = (ix: TransactionInstruction, d: string) => { ixs.push(ix); desc.push(d); };
  const otherMarkets = H.legs.filter((l) => l.sideName !== "flat" && !l.market.equals(a.market)).map((l) => l.market);
  const fundInto = (k: PublicKey, capital: bigint, who: string) => {
    if (a.fund && capital < a.fund.minFree) push(depositCollateral(a.percolator, { dex: a.dex, mint: a.fund.mint, vault: a.fund.vault, tokenProgram: a.fund.tokenProgram },
      { portfolio: k, depositor: a.fund.depositor, sourceToken: a.fund.sourceToken, amount: a.fund.amount }), `Core deposit ${a.fund.amount} into ${who} (107/108 cure)`); };
  const needsRec = steps.some((st) => st.op === "sink" || st.op === "give");
  if (needsRec && !(await conn.getAccountInfo(rc.deriveTakerRec(a.program, a.cfg, a.holderPortfolio)[0], "confirmed")))
    push(rc.initRec(a.program, { cfg: a.cfg, payer: a.holderOwner, takerPortfolio: a.holderPortfolio }), `RC InitRec (holder pays ${rc.REC_RENT} lamports rent)`);
  const base = { cfg: a.cfg, percolator: a.percolator, dex: a.dex, market: a.market, rcPda: a.rcPda };
  for (const st of steps) {
    if (st.op === "windDown") push(startWindDown(a.percolator, { market: a.market }), "Core StartWindDown (oracle older than maxStaleness: 106 cure)");
    else if (st.op === "clearOwn") { for (const mk of otherMarkets) push(refreshLeg(a.percolator, { dex: a.dex, market: mk, portfolio: a.holderPortfolio }), `Core RefreshLeg ${mk.toBase58().slice(0, 8)} (ClearDeadLeg checks every leg when it settles a shortfall)`);
      push(clearDeadLeg(a.percolator, { dex: a.dex, market: a.market, portfolio: a.holderPortfolio, otherMarkets }), "Core ClearDeadLeg (own leg)");
      if (await conn.getAccountInfo(rc.deriveTakerRec(a.program, a.cfg, a.holderPortfolio)[0], "confirmed"))
        push(rc.syncRec(a.program, { cfg: a.cfg, takerPortfolio: a.holderPortfolio, market: a.market }), "RC SyncRec (the record follows the cleared leg)"); }
    else if (st.op === "clearLp") push(clearDeadLeg(a.percolator, { dex: a.dex, market: a.market, portfolio: a.lpPortfolio }), "Core ClearDeadLeg (LP)");
    else if (st.op === "cure") { const r = best((r) => r.side === ox && r.cap >= rc.RES_MIN); if (!r) throw new Error(`no reserve on the LP's dust side with cap ≥ ${rc.RES_MIN}`);
      push(rc.cure(a.program, { ...base, lpPortfolio: a.lpPortfolio, reserve: r.key }), `RC Cure: reserve ${r.key.toBase58().slice(0, 8)} hands 1 atom into the LP's dust leg`); }
    else if (st.op === "sink") { const r = bestRecv((r) => r.side === x || r.side === 0); if (!r) throw new Error("no reserve on the holder's side or flat");
      fundInto(r.key, r.capital, "the reserve");
      push(rc.resTaker(a.program, { ...base, reserve: r.key, takerPortfolio: a.holderPortfolio, takerOwner: a.holderOwner, kind: "sink", qty: st.qty }),
        `RC Sink ${st.qty === (1n << 64n) - 1n ? "all" : st.qty} atoms into reserve ${r.key.toBase58().slice(0, 8)}`); }
    else if (st.op === "give") { const r = best((r) => r.side === x && r.cap > rc.RES_FLOOR); if (!r) throw new Error(`no same-side reserve above floor ${rc.RES_FLOOR}`);
      fundInto(a.holderPortfolio, H.capital, "the holder");
      for (const mk of otherMarkets) push(refreshLeg(a.percolator, { dex: a.dex, market: mk, portfolio: a.holderPortfolio }), `Core RefreshLeg ${mk.toBase58().slice(0, 8)} (122 cure)`);
      push(rc.resTaker(a.program, { ...base, reserve: r.key, takerPortfolio: a.holderPortfolio, takerOwner: a.holderOwner, kind: "give", markets: otherMarkets }),
        `RC Give: reserve ${r.key.toBase58().slice(0, 8)} hands 1 atom into the holder's dust leg`); }
    else { fundInto(a.lpPortfolio, L.capital, "the LP");
      push(rc.trade(a.program, { ...base, lpPortfolio: a.lpPortfolio, takerPortfolio: a.holderPortfolio, takerOwner: a.holderOwner, takerBuys: st.buys, qty: st.qty, reduceOnly: st.closeAll }),
        st.closeAll ? "RC Trade reduce-only close-all" : `RC Trade ${st.buys ? "buy" : "sell"} ${st.qty}`); }
  }
  return { steps, ixs, desc, reserves, full };
}
/** The whole leg (spec §2.7): `buildExit` with qty u64::MAX. */
export const buildFullExit = (conn: Connection, a: ExitCtx) => buildExit(conn, a, MAXQ);
