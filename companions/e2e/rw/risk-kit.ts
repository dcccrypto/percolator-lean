/** What the RiskController suites share: orders, the pool's numbers, and rows for one closed market each. */
import { Keypair, TransactionInstruction } from "@solana/web3.js";
import * as core from "../../core2/index.js";
import * as rc from "../../client/risk.js";
import { TOKEN_PROGRAM_ID } from "@solana/spl-token";
import { orderIxs, buildFullExit } from "../../client/risk-exit.js";
import { World, check, type Mkt, type Pool, type Sent, type User } from "./world.js";

export const E = rc.RERR;
export const fx = (q: bigint) => { const s = q < 0n ? "-" : "", a = q < 0n ? -q : q; return `${s}${a / 1_000_000n}${a % 1_000_000n ? "." + (a % 1_000_000n).toString().padStart(6, "0").replace(/0+$/, "") : ""}`; };
export type OrderOpt = { limitPx?: bigint; reduceOnly?: boolean; edit?: (ix: TransactionInstruction) => void; signers?: Keypair[] };

/** does the holder's record cover what a reduce-only order closes? Then the order goes without the price accounts, in every suite */
const covered = (w: World, p: Pool, m: Mkt, u: User, buys: boolean, qty: bigint) => { const r = w.rec(p, u), x = w.units(u.pfl, m), n = x < 0n ? -x : x; return !!r && x !== 0n && r.isLong === x > 0n && buys === x < 0n && r.mag >= (qty < n ? qty : n); };
export function order(w: World, p: Pool, m: Mkt, u: User, buys: boolean, qty: bigint, o: OrderOpt = {}): TransactionInstruction[] {
  const ixs = orderIxs({ ...p, feedProof: o.reduceOnly && covered(w, p, m, u, buys, qty) ? undefined : m.proof, market: m.key, marketId: m.id, taker: w.P(u.pfl), takerPortfolio: u.pfl, takerOwner: u.key, buys, qty, limitPx: o.limitPx ?? (o.reduceOnly ? undefined : rc.NO_LIMIT), reduceOnly: o.reduceOnly });
  o.edit?.(ixs[ixs.length - 1]); return ixs;
}
/** an order through the pool, paid and signed by its owner alone */
export const go = (w: World, p: Pool, m: Mkt, u: User, buys: boolean, qty: bigint, o: OrderOpt = {}): Sent => w.send(order(w, p, m, u, buys, qty, o), o.signers ?? [u.kp], u.kp);
/** close all: one reduce-only order over the largest number */
export const closeAll = (w: World, p: Pool, m: Mkt, u: User, o: OrderOpt = {}): Sent => go(w, p, m, u, w.units(u.pfl, m) < 0n, rc.U64_MAX, { reduceOnly: true, ...o });
/** what the client's exit builder sends */
export async function clientExit(w: World, p: Pool, u: User): Promise<Sent & { steps: string }> {
  const e = await buildFullExit(w.conn, { ...p, holderPortfolio: u.pfl, holderOwner: u.key }); const r = w.send(e.ixs, [u.kp], u.kp); return { ...r, steps: e.steps.map((s) => s.op).join("+") };
}
export const sync = (w: World, p: Pool, u: User) => w.send([rc.syncRec(p.program, { cfg: p.cfg, takerPortfolio: u.pfl, market: p.market })]);
export const crank = (w: World, p: Pool) => w.send([rc.crank(p.program, { cfg: p.cfg, market: p.market, lpPortfolio: p.lpPortfolio })]);
export function lpWithdraw(w: World, p: Pool, amount: bigint, o: { auth?: Keypair; edit?: (ix: TransactionInstruction) => void } = {}): Sent {
  const auth = o.auth ?? p.lpAuth, ix = rc.lpWithdraw(p.program, { ...p, lpAuth: auth.publicKey, destTok: p.lpTok, mint: w.mint, vault: w.vault, tokenProgram: TOKEN_PROGRAM_ID, amount }); o.edit?.(ix);
  return w.send([...(w.P(p.lpPortfolio).legs.length ? [w.refreshIx(p.lpPortfolio)] : []), ix], [auth]);
}
/** all numbers of the pool as the program sees them */
export function state(w: World, p: Pool, m: Mkt) {
  const x = w.M(m), f = w.P(p.lpPortfolio), c = w.cfg(p), lp = rc.lpModel(x, c, f, m.key), N = rc.nCap(lp.eq, c.lambdaBps, x.markPrice);
  return { x, f, c, lp, N, W: lp.W, C: lp.eq, uL: x.oiLong - (lp.long ? lp.eff : 0n), uS: x.oiShort - (lp.long ? 0n : lp.eff), mark: x.markPrice };
}
/** the cfg's sums are exactly the sums of the records */
export function sumsMatch(w: World, p: Pool, users: User[]): string | null {
  let l = 0n, s = 0n; for (const u of users) { const r = w.rec(p, u); if (r) { if (r.isLong) l += r.mag; else s += r.mag; } }
  const c = w.cfg(p); return c.rcLong === l && c.rcShort === s ? null : `cfg ${c.rcLong} / ${c.rcShort}, records ${l} / ${s}`;
}
export const books = (name: string, w: World) => { const e = w.conserved(); check(`${name}.money-adds-up`, e === null, e ?? "the vault holds exactly what the records say"); };
/** one section: its own crash does not stop the others */
export async function section(name: string, f: () => void | Promise<void>) {
  const only = (process.env.ONLY ?? "").split(",").filter(Boolean); if (only.length && !only.includes(name)) return;
  try { await f(); } catch (e: any) { check(`${name}.crash`, false, String(e?.stack ?? e).split("\n").slice(0, 6).join(" | ")); }
}
export { core, rc };
