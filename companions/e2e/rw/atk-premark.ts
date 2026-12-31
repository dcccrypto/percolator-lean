/** Attacker seat: a pool made BEFORE step 5 by the launch's controller with a report key that carries the lock's mark; then the controller is upgraded in place. */
import { Keypair, PublicKey } from "@solana/web3.js";
// @ts-ignore
import { check, finish, packFunding, TOKEN } from "@litesvm/world.js";
import { Case, U, core, rc, usd } from "./empty-kit.js";
import path from "node:path";
const NEW = process.env.NEW_RISK!; const P0 = 100n * U;
const mk = (end: bigint) => { const b = Buffer.alloc(32); b.writeBigUInt64LE(end, 0); b.writeBigUInt64LE(rc.LOCK_MARK[0], 16); b.writeBigUInt64LE(rc.LOCK_MARK[1], 24); return new PublicKey(b); };
const start = (end: (W: any) => bigint, terms: any = {}, dials: any = {}) => { const c = new Case({ pool: 1_000n * U, stakes: [] }), W = c.W; const p = W.pyth(20_000n * U, terms, { riskKey: mk(end(W)), ...dials }); const up = () => W.program(W.rc, path.dirname(NEW), path.basename(NEW)); return { W, p, up, C: p.l.creator as Keypair }; };
const out = (W: any, p: any, by: Keypair, tok: PublicKey, amount: bigint) => W.send([rc.lpWithdraw(W.rc, { cfg: p.rcfg, percolator: W.core, dex: W.dex, lpPortfolio: p.lp, rcPda: p.rcPda, lpAuth: by.publicKey, destTok: tok, mint: W.mint, vault: W.vault, tokenProgram: TOKEN, market: p.l.market.publicKey, amount })], [by]);
const NEVER = 0xffffffffffffffffn;
const go = (id: string, f: () => void) => { try { f(); } catch (e: any) { check(id + ".runs", false, String(e?.message ?? e).slice(0, 700)); } };
go("A", () => { // shows a lock with "never", on draining terms (a base rate)
  const { W, p, up, C } = start(() => NEVER, { fundingCfg: packFunding({ base: 10_000n, max: 100n }) }), tok = W.token(C.publicKey, 0n);
  check("A.old-controller-makes-it", true, `lockOf ${JSON.stringify(rc.lockOf(W.data(p.rcfg)))}, risk ${W.hashes["risk_controller.so"]?.slice(0, 8)}`);
  check("A.before-the-upgrade-money-leaves", out(W, p, C, tok, 1_000n * U).ok);
  up(); const r = out(W, p, C, tok, 1_000n * U); check("A.after-the-upgrade-it-is-locked-and-shown-as-locked", r.code === 1056 && rc.lockOf(W.data(p.rcfg))?.end === null, `op 5: ${r.code}, lockOf end ${rc.lockOf(W.data(p.rcfg))?.end}, risk ${W.hashes["risk_controller.so"]?.slice(0, 8)}`);
  console.log("  funding of that locked pool:", W.of(p.l.market.publicKey, "fundingCfg").toString(16), "maxMove", W.of(p.l.market.publicKey, "maxMoveBps"));
  const n = W.send(rc.notice(W.rc, { cfg: p.rcfg, creator: C.publicKey }), [C]); check("A.notice", n.ok, `${n.code}`);
});
go("B", () => { // an end that the creator chose beforehand: a trader's position is closed by a stranger, and nobody opens
  const { W, p, up, C } = start((W) => (W.ts as bigint) + 3_600n), s = W.sit(p, 5_000n * U); void C;
  const o = W.fast(s, { buys: true, qty: 5n * U, ro: false }, { px: P0 }); check("B.trader-opens-on-the-old-controller", o.ok, `${o.code}`);
  const u0 = W.under(p, [s]); check("B.old: op 22 leaves a healthy seat", u0.ok && W.size(p, s) === 5n * U, `${u0.code} ${W.size(p, s)}`);
  up(); const u1 = W.under(p, [s]); check("B.new, before the planted end: left alone", u1.ok && W.size(p, s) === 5n * U, `${u1.code}`);
  W.wait(1); const o1 = W.fast(s, { buys: true, qty: U, ro: false }, { px: P0 }); check("B.new, before: opens", o1.ok, `${o1.code}`);
  W.days(1 / 24); W.wait(1); W.price?.(p.l, P0); const o2 = W.fast(s, { buys: true, qty: U, ro: false }, { px: P0 }); check("B.new, after the planted end: the trader cannot open", o2.code === 1057, `${o2.code}`);
  const u2 = W.under(p, [s]); check("B.new, after the planted end: a stranger closes the healthy seat", u2.ok && W.size(p, s) === 0n, `${u2.code}, size ${W.size(p, s)}, no notice was ever given`);
});
go("C", () => { // an end that is not "never" and never comes; the money's key is another wallet than the maker's
  const other = Keypair.generate(), { W, p, up, C } = start(() => NEVER - 1n, {}, { lpAuth: other.publicKey }), tok = W.token(other.publicKey, 0n); W.lamports(other.publicKey, 1_000_000_000);
  check("C.before: the money's owner can take it", out(W, p, other, tok, 1_000n * U).ok);
  up(); W.days(30); const r = out(W, p, other, tok, 1_000n * U), n = W.send(rc.notice(W.rc, { cfg: p.rcfg, creator: C.publicKey }), [C]); check("C.after: locked for ever, no notice possible", r.code === 1056 && n.code === 1058, `op 5 ${r.code}, notice ${n.code}, ${usd(W.money(p.lp))} stay in`);
});
go("A2", () => { // the same lock on a base rate: seven days on the NEW controller, the price stands still, nobody gives notice
  const { W, p, up } = start(() => NEVER, { fundingCfg: packFunding({ base: 10_000n, max: 100n }) }); up(); const s = W.sit(p, 5_000n * U), o = W.fast(s, { buys: false, qty: 30n * U, ro: false }, { px: P0 }); if (!o.ok) throw new Error(`opens ${o.code}`);
  const lp0 = W.money(p.lp) as bigint, s0 = W.money(s.pfl) as bigint, t0 = W.ts as bigint; let n = 0; while (W.ts - t0 < 7n * 86_400n) { W.wait(1_400); W.price(p.l, P0); n++; } const lp1 = W.money(p.lp) as bigint, s1 = W.money(s.pfl) as bigint;
  check("A2.a-pool-that-shows-a-lock-is-drained-at-a-standing-price", lp1 < lp0 && s1 > s0 && rc.lockOf(W.data(p.rcfg))?.end === null, `mark ${W.markOf(p)}, a seat of $3000; the pool ${usd(lp0)} -> ${usd(lp1)}, the seat ${usd(s0)} -> ${usd(s1)}, ${n} cranks`);
});
finish("atk-premark");
