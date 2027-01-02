/**
 * The split of the trading fee in four parts: 48 % to the pool's liquidity, 16 % creator, 16 % loss buffer, 20 % protocol. launcher.so beside the
 * real Core, InsuranceModule and RiskController, in the closed dex, with fees of real orders. Markets of the older config, with three parts, are beside them.
 */
import { Keypair, PublicKey } from "@solana/web3.js";
import { OrderWorld, type GPool, type Seat } from "./orderworld.js";
import { TOKEN, U, WINDDOWN, RESOLVED, alias, check, events, finish, withKey, type Sent } from "./world.js";
import type { Launch } from "./launcherworld.js";
import * as LC from "../../client/launcher.js";
import * as rc from "../../client/risk.js";
import * as C from "../../core2/index.js";

const E = LC.LERR, P = 100n * U, usd = (x: bigint) => `$${(Number(x) / 1e6).toFixed(6)}`, TERMS = {};
const W = new OrderWorld(), M = (l: Launch) => l.market.publicKey;
/** free and locked money of the pool, as it is stored */
const pot = (k: PublicKey) => { const x = C.parsePortfolio(W.data(k)); return x.capital + x.totalLockedMm; };
/** fees of 0.1 %: a seat opens a position and closes it */
const fees = (p: GPool, s: Seat, qty = 20n * U) => { for (const buys of [true, false]) { const r = W.fast(s, { buys, qty, ro: !buys }, { px: P }); if (!r.ok) throw new Error(`order refused with ${r.code}\n${r.logs.slice(-8).join("\n")}`); } return W.of(M(p.l), "rewardAccrued"); };
type Got = { protocol: bigint; creator: bigint; buffer: bigint; liquidity: bigint; s: Sent };
/** pays out; what each of the four got */
const pay = (l: Launch, lp?: PublicKey, t = W.payees(l)): Got => {
  const b = W.of(M(l), "buffer"), q = lp ? pot(lp) : 0n, s = W.must(W.distributeIx(l, t));
  return { protocol: W.balance(t.protocol), creator: W.balance(t.creator), buffer: W.of(M(l), "buffer") - b, liquidity: lp ? pot(lp) - q : 0n, s };
};
const shown = (f: bigint, x: Got) => `${usd(f)}: liquidity ${usd(x.liquidity)}, creator ${usd(x.creator)}, buffer ${usd(x.buffer)}, protocol ${usd(x.protocol)}; ${x.s.cu} CU, ${x.s.bytes} bytes`;
const part = (f: bigint, bps: bigint) => (f * bps) / 10_000n;
/** the numbers of the brief, and the client's `feeParts` says the same */
const is = (l: Launch, f: bigint, x: Got, w: { buffer: boolean; pool: boolean }) => {
  const c = LC.feeParts(W.rec(l), f, w), protocol = part(f, 2000n), buffer = w.buffer ? part(f, 1600n) : 0n, creator = w.pool ? part(f, 1600n) : f - protocol - buffer, liquidity = f - protocol - buffer - creator;
  return f > 0n && x.protocol === protocol && x.buffer === buffer && x.creator === creator && x.liquidity === liquidity && c.protocol === protocol && c.buffer === buffer && c.creator === creator && c.liquidity === liquidity && W.of(M(l), "rewardAccrued") === 0n;
};
/** a launch without a pool of the creator, in the closed dex; its fees are written into the market */
const bare = () => { const src = W.feed(++tag, P); return W.live(src, 1, TERMS, P); };
let tag = 0x90;
const put = (l: Launch, f: bigint) => { W.setMarket(M(l), { rewardAccrued: f }); return f; };

// ================================================================ an old market first; then the second config
const old = W.pyth(20_000n * U, TERMS), oldSeat = W.sit(old, 5_000n * U), oldCfg = W.lcfg, oldReg = W.registry;
{
  const c = LC.parseLauncherCfg(W.data(W.lcfg.publicKey)), r = W.rec(old.l); check("FS1.the-older-config-has-no-liquidity-part", c.liquidityBps === 0n && c.riskController.equals(PublicKey.default) && r.liquidityBps === 0n && r.cumLiquidity === 0n);
  W.stake(old.l, 100n * U); const f = fees(old, oldSeat), ix = W.distributeIx(old.l, W.payees(old.l)), x = pay(old.l, old.lp);
  check("FS1.a-market-with-three-parts-pays-as-before", ix.keys.length === 13 && x.protocol === part(f, 3000n) && x.buffer === part(f, 2000n) && x.creator === f - x.protocol - x.buffer && x.liquidity === 0n && W.rec(old.l).cumLiquidity === 0n && W.conserved(), shown(f, x));
  check("FS1.no-event-of-the-fourth-part", !events(x.s.logs).some((e) => e[0] === 95n));
}
W.fourParts(W.rc);
{
  const c = LC.parseLauncherCfg(W.data(W.lcfg.publicKey)); check("FS2.config", c.protocolBps === 2000n && c.bufferBps === 1600n && c.liquidityBps === 4800n && c.riskController.equals(W.rc));
  // InitLauncher: what it refuses
  const fresh = () => { W.set(cfg.publicKey, Buffer.alloc(LC.LAUNCHER_CFG_SIZE), W.launcher); W.set(reg.publicKey, Buffer.alloc(LC.FEED_REGISTRY_SIZE), W.launcher); }, cfg = Keypair.generate(), reg = Keypair.generate(), S = [cfg, reg, W.admin];
  const ix = (o: any) => { fresh(); return W.initIx(o, cfg.publicKey, reg.publicKey); }, liq = (bps: bigint, riskController = W.rc) => ({ liquidity: { bps, riskController } });
  W.refused("FS2.more-than-all", ix(liq(6401n)), S, E.badParams); W.refused("FS2.a-number-that-wraps", ix(liq((1n << 64n) - 1n)), S, E.badParams); W.refused("FS2.no-program", ix(liq(4800n, Keypair.generate().publicKey)), S, E.badParams);
  W.refused("FS2.an-account-that-is-no-program", ix(liq(4800n, W.mint)), S, E.badParams);
  { const i = ix(liq(4800n)); i.keys.pop(); W.refused("FS2.without-the-program", i, S, "InvalidInstructionData"); } { const i = ix(liq(4800n)); i.data = i.data.subarray(0, 247); W.refused("FS2.a-byte-short", i, S, "InvalidInstructionData"); }
  W.refused("FS2.alias", alias(ix(liq(4800n)), 10, 1), S, null);
  check("FS2.everything-given-away", W.send(ix(liq(6400n)), S).ok && LC.parseLauncherCfg(W.data(cfg.publicKey)).liquidityBps === 6400n);
  { const i = ix({}); i.keys.push({ pubkey: W.rc, isSigner: false, isWritable: false }); check("FS2.the-short-form-has-no-part", W.send(i, S).ok && LC.parseLauncherCfg(W.data(cfg.publicKey)).liquidityBps === 0n && LC.parseLauncherCfg(W.data(cfg.publicKey)).riskController.equals(PublicKey.default)); }
}

// ================================================================ a market with a pool: 48 / 16 / 16 / 20
const p = W.pyth(20_000n * U, TERMS), l = p.l, s = W.sit(p, 5_000n * U);
{
  const r = W.rec(l); check("FS3.record", r.protocolBps === 2000n && r.bufferBps === 1600n && r.liquidityBps === 4800n && r.cumLiquidity === 0n, `${r.protocolBps} ${r.bufferBps} ${r.liquidityBps}`);
  const f0 = fees(p, s), x0 = pay(l, p.lp); check("FS3.buffer-empty-its-part-goes-to-the-liquidity", is(l, f0, x0, { buffer: false, pool: true }) && W.conserved(), shown(f0, x0));
  W.stake(l, 100n * U); const f = fees(p, s), x = pay(l, p.lp), rec = W.rec(l), ev = events(x.s.logs);
  check("FS3.all-four", is(l, f, x, { buffer: true, pool: true }) && W.conserved(), shown(f, x));
  check("FS3.record-counts", rec.cumProtocol === x0.protocol + x.protocol && rec.cumBuffer === x.buffer && rec.cumLiquidity === x0.liquidity + x.liquidity && rec.cumCreator === x0.creator + x.creator && rec.distributions === 2n);
  check("FS3.events", ev.some((e) => e[0] === 92n && e[1] === x.protocol && e[2] === x.buffer && e[3] === x.creator && e[4] === 2n) && ev.some((e) => e[0] === 95n && e[1] === x.liquidity && e[2] === 0n && e[3] === 0n && e[4] === 2n));
  W.refused("FS3.nothing-to-pay", W.distributeIx(l, W.payees(l)), [], E.nothingAccrued);
}
{ // with an open position on the pool, and the money can be taken out again by its owner alone
  const r = W.fast(s, { buys: true, qty: 10n * U }, { px: P }); if (!r.ok) throw new Error(`${r.code}`); const m = C.parsePortfolio(W.data(p.lp)).legs.filter((g: any) => g.side !== 0).length, f = W.of(M(l), "rewardAccrued"), x = pay(l, p.lp);
  check("FS4.while-the-pool-holds-a-position", m === 1 && is(l, f, x, { buffer: true, pool: true }) && W.conserved(), shown(f, x));
  if (!W.exit(s, P).ok) throw new Error("exit"); W.settle(); const C_ = l.creator, tok = W.token(C_.publicKey, 0n), all = pot(p.lp);
  const out = (by: Keypair, amount: bigint) => [W.refreshOf(p.lp), rc.lpWithdraw(W.rc, { cfg: p.rcfg, percolator: W.core, dex: W.dex, lpPortfolio: p.lp, rcPda: p.rcPda, lpAuth: by.publicKey, destTok: tok, mint: W.mint, vault: W.vault, tokenProgram: TOKEN, market: M(l), amount })].slice(W.held(p.lp).length ? 0 : 1);
  W.lamports(W.stranger.publicKey, 1_000_000_000); W.refused("FS4.nobody-else-takes-it-out", out(W.stranger, 1n), [W.stranger], null);
  const back = W.send(out(C_, all - 1000n * U), [C_]); check("FS4.the-owner-takes-it-out", back.ok && W.balance(tok) === all - 1000n * U, `${usd(all)} in the pool, ${back.code ?? "landed"}`);
  W.must(W.payIx(6, p.lp, C_.publicKey, tok, all - 1000n * U), [C_]);
}

// ================================================================ the two accounts of the fourth part
{
  const q = W.pyth(20_000n * U, TERMS); fees(p, s); const t = W.payees(l), ix = () => W.distributeIx(l, t), cut = (n: number) => { const i = ix(); i.keys = i.keys.slice(0, n); return i; };
  check("FS5.fifteen-accounts", ix().keys.length === 15); W.refused("FS5.thirteen-accounts", cut(13), [], "NotEnoughAccountKeys"); W.refused("FS5.fourteen-accounts-though-there-is-a-pool", cut(14), [], "NotEnoughAccountKeys");
  W.refused("FS5.config-of-another-market", W.distributeIx(l, t, { cfg: q.rcfg, portfolio: q.lp }), [], E.badRiskCfg); W.refused("FS5.no-config-at-all", withKey(cut(14), 13, new PublicKey(Buffer.alloc(32, 9))), [], E.badRiskCfg);
  W.refused("FS5.portfolio-of-another-pool", withKey(ix(), 14, q.lp), [], E.badRiskCfg); W.refused("FS5.portfolio-of-a-trader", withKey(ix(), 14, s.pfl), [], E.badRiskCfg);
  W.refused("FS5.alias-config", alias(ix(), 13, 12), [], null); W.refused("FS5.alias-portfolio", alias(ix(), 14, 13), [], null);
  // parts that are more than all of it: no launch writes such a record
  { const k = l.record.publicKey; W.patch(k, (b) => b.writeBigUInt64LE(6401n, 208)); W.refused("FS5.a-record-with-more-than-all", ix(), [], E.badParams); W.patch(k, (b) => b.writeBigUInt64LE(4800n, 208)); }
  // a stranger's own config for this market is at another address
  { const k = rc.deriveRiskCfg(W.rc, M(l), W.stranger.publicKey)[0]; W.set(k, W.data(p.rcfg), W.rc); W.refused("FS5.config-of-another-creator", withKey(ix(), 13, k), [], E.badRiskCfg); }
  // the market's own config, but made for something else at the same key: no pool, and the payout is not held up
  for (const [name, at, len] of [["core", 8, 1], ["dex", 40, 1], ["market-number", 232, 1], ["magic", 0, 1]] as [string, number, number][]) {
    const was = W.data(p.rcfg); W.patch(p.rcfg, (b) => { b[at + len - 1] ^= 1; }); const f = W.of(M(l), "rewardAccrued"), before = pot(p.lp), i = ix(); if (i.keys.length === 15 && name !== "magic") i.keys.pop();
    const x = pay2(l, i, t); check(`FS6.config-of-another-${name}-is-no-pool`, is(l, f, x, { buffer: true, pool: false }) && pot(p.lp) === before && W.conserved(), shown(f, x)); W.patch(p.rcfg, (b) => { was.copy(b); }); fees(p, s);
  }
  { const was = W.get(p.rcfg)!; W.set(p.rcfg, was.data, W.core); const f = W.of(M(l), "rewardAccrued"), i = ix(), x = pay2(l, i, t); check("FS6.config-of-another-program-is-no-pool", i.keys.length === 14 && is(l, f, x, { buffer: true, pool: false }), shown(f, x)); W.set(p.rcfg, was.data, W.rc); }
  { fees(p, s); const was = W.data(p.rcfg); W.set(p.rcfg, Buffer.concat([was, Buffer.alloc(8)]), W.rc); const f = W.of(M(l), "rewardAccrued"), x = pay2(l, ix(), t); check("FS6.config-of-another-size-is-no-pool", is(l, f, x, { buffer: true, pool: false }), shown(f, x)); W.set(p.rcfg, was, W.rc); }
  fees(p, s); const f = W.of(M(l), "rewardAccrued"), x = pay2(l, ix(), t, p.lp); check("FS6.then-it-pays-the-pool", is(l, f, x, { buffer: true, pool: true }) && W.conserved(), shown(f, x));
}
function pay2(l: Launch, ix: ReturnType<typeof W.distributeIx>, t: ReturnType<typeof W.payees>, lp?: PublicKey): Got {
  const was = [W.balance(t.protocol), W.balance(t.creator)], b = W.of(M(l), "buffer"), q = lp ? pot(lp) : 0n, s = W.must(ix);
  return { protocol: W.balance(t.protocol) - was[0], creator: W.balance(t.creator) - was[1], buffer: W.of(M(l), "buffer") - b, liquidity: lp ? pot(lp) - q : 0n, s };
}

// ================================================================ no pool: both parts are the creator's, never the protocol's
{
  const n = bare(), M_ = M(n), cfg = rc.deriveRiskCfg(W.rc, M_, n.creator.publicKey)[0], give = (f: bigint) => { W.patch(W.vault, (b) => b.writeBigUInt64LE(b.readBigUInt64LE(64) + f, 64)); return put(n, f); };
  let f = give(20n * U), x = pay(n); check("FS7.no-pool-no-buffer", x.s.ok && W.get(cfg) === null && is(n, f, x, { buffer: false, pool: false }) && W.conserved(), shown(f, x)); check("FS7.event", events(x.s.logs).some((e) => e[0] === 95n && e[1] === 0n && e[4] === 1n));
  W.stake(n, 100n * U); f = give(20n * U); x = pay(n); check("FS7.no-pool-with-buffer", is(n, f, x, { buffer: true, pool: false }) && W.conserved(), shown(f, x));
  W.lamports(cfg, 1_000_000); f = give(20n * U); x = pay(n); check("FS7.lamports-on-the-address-are-no-pool", is(n, f, x, { buffer: true, pool: false }), shown(f, x));
  W.must(rc.prepareCfgIxs(W.rc, { market: M_, creator: n.creator.publicKey, payer: n.creator.publicKey, lamports: W.rent(rc.RC_CFG_SIZE) }), [n.creator]);
  f = give(20n * U); x = pay(n); check("FS7.a-prepared-config-is-no-pool", W.data(cfg).length === rc.RC_CFG_SIZE && is(n, f, x, { buffer: true, pool: false }), shown(f, x));
  // single atoms: nothing is lost and nothing is held up
  for (const a of [1n, 2n, 3n, 4n, 5n, 6n, 7n, 9n, 624n, 625n, 9_999n, 10_001n]) { give(a); const y = pay(n); check(`FS8.no-pool-${a}-atoms`, is(n, a, y, { buffer: true, pool: false }) && W.conserved(), shown(a, y)); }
}
for (const a of [1n, 2n, 3n, 4n, 5n, 6n, 7n, 9n, 624n, 625n, 9_999n, 10_001n]) {
  W.patch(W.vault, (b) => b.writeBigUInt64LE(b.readBigUInt64LE(64) + a, 64)); put(l, a); const x = pay(l, p.lp); check(`FS8.${a}-atoms`, is(l, a, x, { buffer: true, pool: true }) && x.liquidity >= part(a, 4800n) && W.conserved(), shown(a, x));
}

// ================================================================ money paid in is no gain, and it moves nobody's limits against him
{
  const u = W.user(50_000n * U, { ...TERMS, maxOi: 10_000n * U }), a = W.sit(u, 5_000n * U); W.stake(u.l, 100n * U); if (!W.fast(a, { buys: true, qty: 10n * U }, { px: P }).ok) throw new Error("open");
  for (let i = 0; i < 6; i++) W.step(u, 101n * U); W.settle(); W.money(u.lp); const was = W.book(u)!, had = pot(u.lp), f = W.of(M(u.l), "rewardAccrued"), x = pay(u.l, u.lp), now = W.book(u)!;
  check("FS9.the-loss-book-does-not-see-a-gain", was.loss > 0n && now.loss === was.loss && x.liquidity > 0n && pot(u.lp) === had + x.liquidity, `loss ${usd(was.loss)} before and ${usd(now.loss)} after`);
  check("FS9.the-room-grows-by-a-fifth-of-it-and-no-more", now.room - was.room <= x.liquidity / 5n + 2n && now.room >= was.room, `room ${usd(was.room)} to ${usd(now.room)}`); check("FS9.payout", is(u.l, f, x, { buffer: true, pool: true }), shown(f, x));
}

// ================================================================ the market is over
{
  if (W.size(p, s) !== 0n) throw new Error("the seat still holds"); W.fast(s, { buys: true, qty: 5n * U }, { px: P }); W.wait(Number(W.of(M(l), "maxStaleness")) + 1); W.must(W.windDownIx(M(l)));
  const f = W.of(M(l), "rewardAccrued"), x = pay(l, p.lp); check("FS10.wind-down-pays-all-four", W.of(M(l), "status") === BigInt(WINDDOWN) && is(l, f, x, { buffer: true, pool: true }), shown(f, x));
  for (const k of [s.pfl, p.lp]) { W.must(W.refreshOf(k)); W.must(W.clearIx(M(l), k)); } W.must(W.resolveIx(M(l)));
  W.patch(W.vault, (b) => b.writeBigUInt64LE(b.readBigUInt64LE(64) + 20n * U, 64)); const g = put(l, 20n * U), y = pay(l, p.lp);
  check("FS10.resolved-the-buffer-still-gets-its-part", W.of(M(l), "status") === BigInt(RESOLVED) && is(l, g, y, { buffer: true, pool: true }) && W.conserved(), shown(g, y));
}

// ================================================================ the older market, after all this
{ const cfg = W.lcfg, reg = W.registry; W.lcfg = oldCfg; W.registry = oldReg; W.post(old.src, P); W.must(W.priceIxs(old.l)); const f = fees(old, oldSeat), x = pay(old.l, old.lp); check("FS11.the-older-market-still-pays-in-three", x.protocol === part(f, 3000n) && x.buffer === part(f, 2000n) && x.liquidity === 0n && x.creator === f - x.protocol - x.buffer, shown(f, x)); W.lcfg = cfg; W.registry = reg; }

// ================================================================ a config that keeps, with a creator's pool: one payout does both
{
  W.fourParts(W.rc, { keepsAtEnd: true });
  const p = W.pyth(20_000n * U, TERMS), l = p.l, s = W.sit(p, 5_000n * U); W.stake(l, 100n * U); fees(p, s);
  W.wait(Number(W.of(M(l), "maxStaleness")) + 1); W.must(W.windDownIx(M(l))); for (const k of [s.pfl, p.lp]) if (W.leg(k, M(l)) >= 0) { W.must(W.refreshOf(k)); W.must(W.clearIx(M(l), k)); } W.must(W.resolveIx(M(l)));
  const f = W.of(M(l), "rewardAccrued"), t = W.payees(l), x = pay(l, p.lp, t), held = W.rec(l).kept;
  check("FS12.one-payout-pays-the-pool-and-keeps-the-stakers-part", f > 0n && held === part(f, 1600n) && W.balance(t.transit) === held && x.protocol === part(f, 2000n) && x.creator === part(f, 1600n) && x.liquidity === f - x.protocol - held - x.creator && x.liquidity > 0n && x.buffer === 0n && W.of(M(l), "rewardAccrued") === 0n && W.conserved(), `${shown(f, x)}; kept ${usd(held)}`);
}
finish("feesplit");
