/**
 * What a stranger can put on one of our price feeds (relay and pool), and what tells it from ours. Real programs in LiteSVM; none of our keys signs for the stranger.
 * OUT=<file>: writes the accounts, for the test of the orders feed (percolator-oracle-keeper, src/lean-orders-feed-own.test.ts).
 */
import fs from "node:fs";
import { Keypair, PublicKey } from "@solana/web3.js";
// @ts-ignore a directory chosen by run.sh
import { OrderWorld } from "@litesvm/orderworld.js";
// @ts-ignore
import { check, finish, U, TOKEN } from "@litesvm/world.js";
import * as rc from "../../client/risk.js";
import * as core from "../../core2/index.js";
import * as fr from "../../client/feedrelay.js";
import * as LC from "../../client/launcher.js";
import * as ord from "../../client/orders.js";

const w: any = new OrderWorld(), b58 = (k: PublicKey) => k.toBase58(), ok = (id: string, s: any) => check(id, s.ok, s.ok ? "landed" : `REFUSED ${s.code}\n${s.logs.slice(-5).join("\n")}`), got: Record<string, any> = {};
const ours = { core: w.core, dex: w.dex, mint: w.mint, vault: w.vault }, mine = w.user(20_000n * U), feed: PublicKey = mine.src.key; w.all(feed, 100n * U);
const dump = (k: PublicKey) => { const a = w.get(k); return { pubkey: b58(k), account: { owner: b58(a.owner), lamports: 1, executable: false, rentEpoch: 0, data: [Buffer.from(a.data).toString("base64"), "base64"] } }; };
const record = (l: any) => dump(l.record.publicKey);
got.ours = { pool: dump(mine.rcfg), relay: dump(mine.l.oracleCfg.publicKey), record: record(mine.l) };

/** a stranger's market on the dex of the moment, made straight in Core, with a relay on OUR feed and a pool of their own */
function bind(name: string) {
  const X = Keypair.generate(); w.lamports(X.publicKey, 1e13); w.wait(1); w.all(feed, 100n * U); const cfg = Keypair.generate(), pda = fr.deriveRelayPda(w.relay, cfg.publicKey)[0];
  const m = w.market(pda, { im: 2000n, mm: 1000n, maxMove: 90n, maxStaleness: 4500n, maxOi: 10_000n * U, tradeFee: 10n, reward: X.publicKey }); w.set(cfg.publicKey, Buffer.alloc(fr.RELAY_CFG_SIZE), w.relay);
  const l = { cls: 1, oracleCfg: cfg, market: { publicKey: m }, src: w.src(feed) }; ok(`${name}.relay-on-our-feed`, w.send(w.oracleIx(l, w.relayOpts()), [cfg]));
  const rcfg = rc.deriveRiskCfg(w.rc, m, X.publicKey)[0], [rcPda, bump] = rc.deriveRcPda(w.rc, rcfg), lp = Keypair.generate();
  ok(`${name}.pool`, w.send([...rc.prepareCfgIxs(w.rc, { market: m, creator: X.publicKey, payer: X.publicKey, lamports: w.rent(rc.RC_CFG_SIZE) }), core.createProgramAccount({ payer: X.publicKey, account: lp.publicKey, programId: w.core, space: core.PORTFOLIO_SIZE, lamports: w.rent(core.PORTFOLIO_SIZE) }),
    rc.initRisk(w.rc, { cfg: rcfg, payer: X.publicKey, percolator: w.core, dex: w.dex, market: m, lpPortfolio: lp.publicKey, rcPda, bump, dials: w.dials(X.publicKey, {}) })], [X, lp]));
  got[name] = { pool: dump(rcfg), relay: dump(cfg.publicKey) }; w.portfolios.push(lp.publicKey); return { l, src: l.src, rcfg, rcPda, lp: lp.publicKey, X };
}
// 1. our Core and our dex, but no launch: made straight in Core
bind("straight");
// 2. our Core, our controller, a closed dex on a coin of the stranger's own: anybody can make one (Op 26), and money there costs nothing
w.mint = Keypair.generate().publicKey; { const m = Buffer.alloc(82), X = Keypair.generate(); m.writeUInt32LE(1, 0); X.publicKey.toBuffer().copy(m, 4); m[44] = 6; m[45] = 1; w.set(w.mint, m, TOKEN); }
w.newDex(); check("coin.another-dex-of-our-Core", w.core.equals(ours.core) && !w.dex.equals(ours.dex), `${b58(w.dex)}`);
{ const p = bind("coin"), crank = () => w.send(w.crankIx({ cfg: p.l.oracleCfg.publicKey, pda: fr.deriveRelayPda(w.relay, p.l.oracleCfg.publicKey)[0], market: p.l.market.publicKey, src: p.src })); w.wait(2); w.all(feed, 100n * U); ok("coin.price", crank());
  w.must(w.payIx(6, p.lp, p.X.publicKey, w.token(p.X.publicKey, 1_000_000n * U), 1_000_000n * U), [p.X]); const s = w.sit(p, 1_000_000n * U); w.wait(2); w.all(feed, 100n * U); crank(); if (process.env.VERBOSE) console.log("mark", w.of(p.l.market.publicKey, "markPrice"));
  ok("coin.our-price-keys-fill-it-with-their-coin", w.fast(s, { buys: true, qty: 100n * U }, { px: 100n * U })); got.coin.pool = dump(p.rcfg); }
// 3. a Core of the stranger's own (here a copy of ours)
const fake = Keypair.generate().publicKey; w.program(fake, process.env.CORE_DIR, "percolator.so"); w.core = fake; w.mint = ours.mint; w.openDex = undefined; w.newDex();
{ const p = bind("core"), kp = Keypair.generate(), big = Keypair.generate(); w.lamports(kp.publicKey, 1e12); // and a seat there: an account of our controller that names whatever that Core calls a portfolio
  ok("core.seat", w.send(w.seatIxs({ ...p }, kp, big), [kp, big])); got.core.seat = b58(ord.deriveSeat(w.rc, p.rcfg, kp.publicKey)[0]); got.core.seatAccount = dump(ord.deriveSeat(w.rc, p.rcfg, kp.publicKey)[0]); got.core.portfolio = b58(big.publicKey); }
// 4. the launcher's record can not be had: its config takes the key that upgrades the launcher
{ const X = Keypair.generate(), cfg = Keypair.generate(), reg = Keypair.generate(); w.lamports(X.publicKey, 1e13); w.set(cfg.publicKey, Buffer.alloc(LC.LAUNCHER_CFG_SIZE), w.launcher); w.set(reg.publicKey, Buffer.alloc(LC.FEED_REGISTRY_SIZE), w.launcher);
  const ix = w.initIx({}, cfg.publicKey, reg.publicKey); for (const k of ix.keys) if (k.pubkey.equals(w.admin.publicKey) && k.isSigner) k.pubkey = X.publicKey; const s = w.send(ix, [X, cfg, reg, ...(ix.keys.some((k: any) => k.isSigner && k.pubkey.equals(w.owner_.publicKey)) ? [w.owner_] : [])]); check("launcher.stranger-makes-a-config", !s.ok, s.ok ? "LANDED" : `refused ${s.code}`); }
if (process.env.OUT) fs.writeFileSync(process.env.OUT, JSON.stringify({ programs: { percolator: b58(ours.core), risk_controller: b58(w.rc), feed_relay: b58(w.relay), launcher: b58(w.launcher), push_feed: b58(w.pf) }, dex: b58(ours.dex), launcherCfg: b58(w.lcfg.publicKey), relayRoot: b58(w.root), pushSet: b58(w.set_), feed: dump(feed), ...got }, null, 1));
finish("feed-strangers");
