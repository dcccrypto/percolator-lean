/**
 * #392 in RiskController: an account without lamports is deleted at the end of the transaction, so no op may trust one. Ported from
 * tools/scenario-harness/tests/addon_392_risk.rs and addon_392_risk_trade.rs (PR #59). A ghost = System Allocate + Assign, never funded.
 * The receiver rows went with InitReceiver. The rewritten Core now refuses to make a portfolio on a ghost (G4), which closes the old
 * attack one step earlier; G5 and G6 show that our own check still stands in front of it.
 */
import { Keypair } from "@solana/web3.js";
import { World, U, check, equal, lands, refused, report } from "./world.js";
import { section, books, rc, core } from "./risk-kit.js";
import { ghost } from "./ghost.js";

const w = new World(), R = "NotRentExempt";
await section("INIT", () => {
  const m = w.market({ rewardRecipient: w.admin.publicKey });
  { const t = w.initPool(m, {}, { payer: w.admin }); refused("G1.ghost-cfg", w.send(t.ixs.slice(1), t.signers), R); check("G1b.nothing-left", !w.has(t.pool.cfg)); }
  { const t = w.initPool(m, {}, { payer: w.admin }), g = ghost(w, w.core, core.PORTFOLIO_SIZE, t.signers.find((k) => k.publicKey.equals(t.pool.lpPortfolio))); refused("G2.ghost-lp-portfolio", w.send([...t.ixs.slice(0, 3), ...g.ixs, t.ixs[4]], t.signers), R); check("G2b.nothing-left", !w.has(t.pool.lpPortfolio) && !w.has(t.pool.cfg));
    lands("G3.control-funded", w.send([...t.ixs.slice(0, 3), ...g.ixs, g.fund, t.ixs[4]], t.signers)); w.portfolios.push(t.pool.lpPortfolio); }
});
await section("TAKER", () => {
  const m = w.market(), p = w.pool(m, 10_000n * U), kp = Keypair.generate(), tok = w.tokenAccount(kp.publicKey, 1000n * U); w.sol(kp.publicKey); w.wait(500n);
  const g = ghost(w, w.core, core.PORTFOLIO_SIZE), made = core.initPortfolio(w.core, { dex: w.dex, portfolio: g.key, owner: kp.publicKey });
  const gate = rc.feedCheck(w.rc, { ...p, ...m.proof! });
  const trade = rc.trade(w.rc, { ...p, marketId: m.id, held: [], takerPortfolio: g.key, takerOwner: kp.publicKey, takerBuys: true, qty: U, limitPx: rc.NO_LIMIT }), rec = rc.initRec(w.rc, { cfg: p.cfg, payer: kp.publicKey, takerPortfolio: g.key });
  const before = [w.data(p.cfg), w.data(p.lpPortfolio), w.data(m.key)], same = (id: string) => check(id, before.every((b, i) => b.equals(w.data([p.cfg, p.lpPortfolio, m.key][i]))));
  const r = w.send([...g.ixs, made, w.depositIx(g.key, kp, tok, 500n * U), trade], [g.kp, kp], kp); check("G4.core-makes-no-portfolio-on-a-ghost", !r.ok, r.err.slice(0, 120)); check("G4b.our-program-was-not-reached", !r.perProgram.some((x) => x.program === w.rc.toBase58())); same("G4c.nothing-moved"); equal("G4d.tokens", w.tokens(tok), 1000n * U);
  refused("G5.trade-with-a-ghost", w.send([...g.ixs, trade], [g.kp, kp], kp), R); same("G5b.nothing-moved"); refused("G6.record-for-a-ghost", w.send([...g.ixs, rec], [g.kp, kp], kp), R); check("G6b.no-record", !w.has(rc.deriveTakerRec(w.rc, p.cfg, g.key)[0]));
  lands("G7.control-funded-trade", w.send([...g.ixs, g.fund, made, w.depositIx(g.key, kp, tok, 500n * U), gate, trade], [g.kp, kp, w.payer], kp)); w.portfolios.push(g.key); check("G7b.record", w.has(rc.deriveTakerRec(w.rc, p.cfg, g.key)[0]));
  { const h = ghost(w, w.core, core.PORTFOLIO_SIZE); lands("G8.control-funded-record", w.send([...h.ixs, h.fund, core.initPortfolio(w.core, { dex: w.dex, portfolio: h.key, owner: kp.publicKey }), rc.initRec(w.rc, { cfg: p.cfg, payer: kp.publicKey, takerPortfolio: h.key })], [h.kp, kp, w.payer], kp)); w.portfolios.push(h.key); }
  books("GHOST", w);
});
report();
