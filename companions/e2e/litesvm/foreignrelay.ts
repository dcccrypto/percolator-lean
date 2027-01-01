/**
 * The relay of a market is made for that market: InitRelay looks at the market's terms once. A relay remembers the market's key and number, and
 * both can be had again: on another dex first, with the terms that InitRelay wants, then on ours with others (foreignpool.ts does it with the
 * buffer pool). A feed of our own pushers may only price a market with the terms of user markets, whatever was there before.
 */
import { PublicKey, SystemProgram } from "@solana/web3.js";
import { DEX_SIZE, TOKEN, U, check, finish, r, w } from "./world.js";
import { USER_TERMS, UserWorld } from "./userworld.js";
import { RERR, RELAY_CFG_SIZE } from "../../client/feedrelay.js";
import * as C from "../../core2/index.js";

const P = 100n * U, BAD = { imBps: 1000n, mmBps: 600n, maxMoveBps: 90n, maxStaleness: 1500n, maxOi: 1_000_000n * U };
const nextId = (W: UserWorld, dex: PublicKey) => C.parseDex(W.data(dex)).nextMarketId;

{ // the control: InitRelay refuses such a market
  const W = new UserWorld(), f = W.newFeed(1_000_000n * U); W.all(f, P); const l = W.launched(f, BAD);
  W.refused("FR1.the-rule-of-InitRelay", W.oracleIx(l, W.relayOpts()), [l.oracleCfg], RERR.userTerms);
}
{
  const W = new UserWorld(), f = W.newFeed(1_000_000n * U); W.all(f, P); const l = W.plan(W.src(f), 1, { ...USER_TERMS, ...BAD }), M = l.market.publicKey, n = nextId(W, W.dex);
  const k = W.fresh(W.core, DEX_SIZE), vault = PublicKey.findProgramAddressSync([Buffer.from("dvlt"), k.publicKey.toBuffer()], W.core)[0], ours = { dex: W.dex, vault: W.vault, markets: W.markets };
  W.must(W.ix([0, 0], [w(k.publicKey, true), w(W.payer.publicKey, true), r(W.mint), w(vault), r(TOKEN), r(SystemProgram.programId)]), [k]);
  W.dex = k.publicKey; W.vault = vault; W.markets = []; while (nextId(W, W.dex) < n) W.market(W.stranger.publicKey);
  // on the other dex: the terms of a user market, and the relay is made
  W.market(l.auth, { im: 2000n, mm: 1000n, maxMove: 90n, maxStaleness: 1500n, maxOi: 10_000n * U }, l.market); W.set(l.oracleCfg.publicKey, Buffer.alloc(RELAY_CFG_SIZE), W.relay); W.must(W.oracleIx(l, W.relayOpts()), [l.oracleCfg]);
  W.wait(1501); W.must([W.windDownIx(M), W.resolveIx(M), W.closeMarketIx(M, W.admin.publicKey)]); if (W.get(M)) throw new Error("the market is still there");
  // on ours: the same key with other terms
  W.dex = ours.dex; W.vault = ours.vault; W.markets = ours.markets; W.must([...W.accountIxs(l), W.launchIx(l)], W.signers(l)); W.markets.push(M); W.wait(1); W.all(f, P);
  const s = W.send(W.crankIx(W.relayOf(l))), mark = W.of(M, "markPrice");
  check("FR2.no-price-for-a-market-with-other-terms", mark === 0n, `crank ${s.code ?? "landed"}, mark ${mark}: margin ${W.of(M, "imBps")} bps (a user market has 2000 or more), open interest up to ${W.of(M, "maxOi") / U} contracts of $100 on a feed with a cap of $1,000,000`);
}
{ // a relay from before the rule has no dex: it works as it did
  const W = new UserWorld(), f = W.newFeed(1_000_000n * U); W.all(f, P); const u = W.userMarket(f, 20_000n * U), at = (b: Buffer) => new PublicKey(b.subarray(40, 72)), k = u.l.oracleCfg.publicKey;
  check("FR3.the-relay-knows-the-dex", at(W.data(k)).equals(W.dex)); W.patch(k, (b) => { b.fill(0, 40, 72); }); W.wait(5); W.all(f, P); check("FR3.a-relay-from-before-still-works", W.crankUser(u).ok);
  W.patch(k, (b) => { W.stranger.publicKey.toBuffer().copy(b, 40); }); W.wait(5); W.all(f, P); const s = W.crankUser(u); check("FR3.another-dex-is-refused", !s.ok && s.code === RERR.marketMismatch, `${s.code}`);
}
finish("foreignrelay");
