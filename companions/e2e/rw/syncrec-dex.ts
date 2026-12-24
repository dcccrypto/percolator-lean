/** SyncRec and a portfolio made again at the same key in another dex: the record of a trader who has left must go to zero, else it locks the LP's money. */
import { Keypair } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID } from "@solana/spl-token";
import { U, World, check, equal, lands, refused, report, type User } from "./world.js";
import { E, go, sync, lpWithdraw, section, core } from "./risk-kit.js";

for (const again of [false, true]) await section(again ? "AGAIN" : "CONTROL", () => {
  const n = again ? "AGAIN" : "CONTROL", w = new World(), m = w.market(), p = w.pool(m, 1000n * U), b = w.user(5000n * U), kp = Keypair.generate(), pk = Keypair.generate(); w.sol(kp.publicKey);
  const open = () => w.must(core.createPortfolioIxs(w.core, { dex: w.dex, portfolio: pk.publicKey, owner: kp.publicKey, payer: w.payer.publicKey, lamports: w.rent(core.PORTFOLIO_SIZE) }), [pk, kp]);
  open(); w.portfolios.push(pk.publicKey); const a: User = { kp, key: kp.publicKey, tok: w.tokenAccount(kp.publicKey, 5000n * U), pfl: pk.publicKey }; w.deposit(a.pfl, 5000n * U, a);
  lands(`${n}1.alice-opens-through-the-pool`, go(w, p, m, a, true, 5n * U)); lands(`${n}2.bob-takes-it-over`, w.p2p(m, b, a, 5n * U)); equal(`${n}2b.alice-is-flat`, w.units(a.pfl, m), 0n);
  lands(`${n}3.alice-takes-her-money`, w.withdraw(a, w.eq(a.pfl))); lands(`${n}4.and-closes-her-portfolio`, w.send([core.closeAccount(w.core, { portfolio: a.pfl, owner: a.key })], [kp]));
  const { dex, mint, vault, portfolios } = w;
  if (again) { // her own dex with her own token: market number 1 there, and the portfolio at the old key
    const d = Keypair.generate(); w.mint = Keypair.generate().publicKey; w.put(w.mint, TOKEN_PROGRAM_ID, w.data(mint)); w.dex = d.publicKey; w.vault = core.deriveDexVault(w.core, w.dex)[0]; w.portfolios = [];
    w.must(core.createDexIxs(w.core, { dex: w.dex, payer: w.payer.publicKey, mint: w.mint, lamports: w.rent(core.DEX_SIZE) }), [d]);
    const m2 = w.market(); equal(`${n}5.same-market-number`, m2.id, m.id); open(); const a2 = { ...a, tok: w.tokenAccount(kp.publicKey, 5000n * U) }, c = w.user(5000n * U); w.deposit(a.pfl, 5000n * U, a2); lands(`${n}6.a-position-in-worthless-tokens`, w.p2p(m2, a2, c, 5n * U));
  }
  Object.assign(w, { dex, mint, vault, portfolios });
  lands(`${n}7.anybody-syncs`, sync(w, p, a)); equal(`${n}8.record`, w.rec(p, a)!.mag, 0n); equal(`${n}9.sum-of-longs`, w.cfg(p).rcLong, 0n); lands(`${n}10.lp-can-withdraw`, lpWithdraw(w, p, 10n * U));
});
void refused; void E; void check; report();
