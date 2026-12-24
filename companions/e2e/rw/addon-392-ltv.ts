/** #392 in LongTailVault: no op trusts an account without lamports. Ported from addon_392_ltv.rs and addon_392_ltv_relay.rs (PR #59). */
import { Keypair } from "@solana/web3.js";
import { World, U, check, lands, refused, report } from "./world.js";
import { section, books, rc, core } from "./risk-kit.js";
import { Ltv, ltv } from "./ltv-kit.js";
import { ghost } from "./ghost.js";

const w = new World(), L = new Ltv(w), R = "NotRentExempt";
await section("ROOT", () => {
  const t = L.rootIxs(), g = ghost(w, L.ltv, ltv.ROOT_SIZE, t.root); refused("H1.ghost-root", w.send([...g.ixs, t.ixs[1]], [t.root, w.admin]), R); check("H1b.nothing-left", !w.has(t.root.publicKey));
  lands("H2.control-funded", w.send([...g.ixs, g.fund, t.ixs[1]], [t.root, w.admin]));
});
await section("VAULT", () => {
  const t = L.prepare(), C = t.v.creator, go = (ixs: typeof t.ixs, more: Keypair[] = []) => L.as(t.v.m, t.auth, () => w.send(ixs, [C, ...more], C)), swap = (i: number, key: typeof L.root) => { const x = L.initIxs(t.v); x[3].keys[i].pubkey = key; return x; };
  refused("H3.ghost-cfg", go(t.ixs.slice(1)), R); check("H3b.nothing-left", !w.has(t.v.cfg));
  { const g = ghost(w, L.relay, 352), r = go([...g.ixs, ...swap(10, g.key)], [g.kp]); refused("H4.ghost-relay-cfg", r, R); check("H4b", !w.has(g.key) && !w.has(t.v.cfg)); }
  // these three must also be the ones the RC names, so a ghost cannot pass in any case; the row only says "refused"
  for (const [id, i, owner, size] of [["market", 4, w.core, core.MARKET_SIZE], ["lp", 5, w.core, core.PORTFOLIO_SIZE], ["rc-cfg", 7, w.rc, rc.RC_CFG_SIZE]] as const) { const g = ghost(w, owner, size), r = go([...g.ixs, ...swap(i, g.key)], [g.kp]); check(`H5.ghost-${id}`, !r.ok, r.err.slice(0, 90)); }
  lands("H6.control", L.init(t)); lands("H7.junior", L.junior(t.v, 1000n * U));
  { const h = Keypair.generate(), g = ghost(w, L.ltv, ltv.SHARE_SIZE, h), dep = L.seniorIxs(t.v, 100n * U, undefined, undefined, h).ixs[1]; refused("H8.ghost-receipt", w.send([...g.ixs, dep], [C, h], C), R); check("H8b", !w.has(h.publicKey) && L.C(t.v).shares === 0n); lands("H9.control-funded-receipt", w.send([...g.ixs, g.fund, dep], [C, h, w.payer], C)); }
  books("GHOST", w);
});
report();
