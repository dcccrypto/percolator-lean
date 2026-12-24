/** The World with a FeedRelay root, registered Pyth sources and relays in both modes, for the suites of this directory. */
import { Keypair, PublicKey, SystemProgram, TransactionInstruction } from "@solana/web3.js";
import { World, Terms, w, r, le, pythBytes, MARKET_SIZE } from "./world.js";
import { initRoot, registerSource, initRelay, crank, push, setHalt, derivePushFeed, deriveRelayPda, deriveRelayRoot, parseRelayCfg, RELAY_CFG_SIZE, FEED_SIZE,
  SOURCE_PYTH_V2, InitRelayParams } from "../../client/feedrelay.js";

export type Source = { key: PublicKey; feedId: Buffer; shard: number; bump: number; idx: number };
export type Relay = { cfg: PublicKey; pda: PublicKey; market: PublicKey; src: Source };
/** size of an OracleAdapter record: 472 bytes on the final Core text, 432 on the first one (rewrite/elfs-core-first) */
export const ADAPTER_SIZE = Number(process.env.ADAPTER_SIZE ?? 472);

export const pythIds: { push?: PublicKey; owner?: PublicKey } = {};

export class RelayWorld extends World {
  /** fresh keys; e2e/rw/fastlane-dump.ts puts the real Pyth programs here */ pushProg = pythIds.push ?? Keypair.generate().publicKey; pythOwner = pythIds.owner ?? Keypair.generate().publicKey;
  registrar = Keypair.generate(); guardian = Keypair.generate(); stranger = Keypair.generate();
  root = deriveRelayRoot(this.relay)[0]; sources: Source[] = [];
  constructor(o: { root?: boolean } = {}) {
    super();
    for (const k of [this.registrar, this.guardian, this.stranger]) this.lamports(k.publicKey, 10_000_000_000);
    if (o.root !== false) this.must(this.rootIx(), [this.admin]);
  }
  rootIx(authority = this.admin.publicKey, registrar = this.registrar.publicKey) { return initRoot(this.relay, { authority, registrar, pythPushProg: this.pushProg, ownerPyth: this.pythOwner }); }
  registerIx(s: Source, by = this.registrar.publicKey) { return registerSource(this.relay, { registrar: by, source: s.key, sourceType: SOURCE_PYTH_V2, shard: s.shard, bump: s.bump }); }
  feedIdOf(tag: number) { return Buffer.alloc(32, tag); }
  unregistered(tag: number, price = 100_000_000n, shard = 0): Source {
    const feedId = this.feedIdOf(tag), [key, bump] = derivePushFeed(this.pushProg, shard, feedId), s = { key, feedId, shard, bump, idx: -1 }; this.post(s, price); return s;
  }
  source(tag: number, price = 100_000_000n, shard = 0): Source {
    const s = this.unregistered(tag, price, shard); this.must(this.registerIx(s), [this.registrar]); s.idx = this.sources.length; this.sources.push(s); return s;
  }
  /** the publisher writes a price now */
  post(s: { key: PublicKey; feedId: Buffer }, price: bigint, o: { conf?: bigint; ts?: bigint; slot?: bigint; expo?: number; full?: boolean; feedId?: Buffer; owner?: PublicKey } = {}) {
    this.set(s.key, pythBytes({ feedId: o.feedId ?? s.feedId, price, conf: o.conf ?? (price * 4n) / 10_000n, ts: o.ts ?? this.ts, slot: o.slot ?? this.slot, expo: o.expo, full: o.full }), o.owner ?? this.pythOwner, 5_000_000);
  }
  params(s: Source, o: Partial<InitRelayParams> = {}): InitRelayParams {
    return { sourceType: SOURCE_PYTH_V2, mode: 1, maxSourceAge: 60n, maxConfBps: 200n, feedId: s.feedId, multBps: 10_000n, minFundDt: 1n, rootIdx: s.idx, ...o };
  }
  relayIx(cfg: PublicKey, slot4: PublicKey, s: Source, o: Partial<InitRelayParams> = {}) {
    return initRelay(this.relay, { cfg, percolator: this.core, source: s.key, guardian: this.guardian.publicKey, feedOrMarket: slot4, params: this.params(s, { pdaBump: deriveRelayPda(this.relay, cfg)[1], ...o }) });
  }
  /** a market whose prices come from a mode 1 relay on `s`; no price yet */
  relayMarket(s: Source, terms: Partial<Terms> = {}, o: Partial<InitRelayParams> = {}): Relay {
    const c = this.fresh(this.relay, RELAY_CFG_SIZE), [pda] = deriveRelayPda(this.relay, c.publicKey), market = this.market(pda, terms);
    this.must(this.relayIx(c.publicKey, market, s, o), [c]); return { cfg: c.publicKey, pda, market, src: s };
  }
  crankIx(x: Relay) { return crank(this.relay, { cfg: x.cfg, market: x.market, source: x.src.key, relayPda: x.pda, percolator: this.core }); }
  /** the publisher posts, and anybody cranks */
  crankAt(x: Relay, price: bigint) { this.post(x.src, price); return this.must(this.crankIx(x)); }
  cfg(x: { cfg: PublicKey }) { return parseRelayCfg(this.data(x.cfg)); }
  haltIx(cfg: PublicKey, halt: boolean, by = this.guardian.publicKey) { return setHalt(this.relay, { cfg, guardian: by, halt }); }
  /** a mode 0 relay: this program publishes a Custom FEED */
  feedRelay(s: Source, o: Partial<InitRelayParams> = {}) {
    const c = this.fresh(this.relay, RELAY_CFG_SIZE), f = this.fresh(this.relay, FEED_SIZE);
    this.must(this.relayIx(c.publicKey, f.publicKey, s, { mode: 0, ...o }), [c, f]); return { cfg: c.publicKey, feed: f.publicKey, src: s };
  }
  pushIx(x: { cfg: PublicKey; feed: PublicKey; src: Source }) { return push(this.relay, { cfg: x.cfg, feed: x.feed, source: x.src.key }); }
  // ---- Toly's OracleAdapter ----
  oracleAuth(adapterCfg: PublicKey) { return PublicKey.findProgramAddressSync([Buffer.from("orac"), adapterCfg.toBuffer()], this.adapter)[0]; }
  adapterInitIx(cfg: PublicKey, market: PublicKey, base: { key: PublicKey; type: number; feedId?: Buffer }, o: { quote?: { key: PublicKey; type: number; feedId?: Buffer }; maxAge?: bigint; maxConf?: bigint; fundingBps?: bigint; alpha?: bigint; maxDev?: bigint; hybrid?: boolean } = {}) {
    const d = Buffer.alloc(109); d[1] = o.quote ? 1 : 0; d[2] = base.type; d[3] = o.quote?.type ?? 0;
    le(o.maxAge ?? 60n).copy(d, 4); le(o.maxConf ?? 200n).copy(d, 12); le(o.fundingBps ?? 0n).copy(d, 20); base.feedId?.copy(d, 28); o.quote?.feedId?.copy(d, 60); d[92] = o.hybrid ? 1 : 0; le(o.alpha ?? 0n).copy(d, 93); le(o.maxDev ?? 0n).copy(d, 101);
    return new TransactionInstruction({ programId: this.adapter, data: d, keys: [w(cfg, true), r(this.oracleAuth(cfg)), r(this.core), r(market), r(base.key), ...(o.quote ? [r(o.quote.key)] : [])] });
  }
  recordIx(cfg: PublicKey, feed: PublicKey, type: number, quote = false) { return new TransactionInstruction({ programId: this.adapter, data: Buffer.from([2, type + (quote ? 4 : 0)]), keys: [w(cfg), r(feed)] }); }
  adapterCrankIx(cfg: PublicKey, market: PublicKey) { return new TransactionInstruction({ programId: this.adapter, data: Buffer.from([1]), keys: [r(cfg), w(market), r(this.oracleAuth(cfg)), r(this.core)] }); }
  createIx(k: PublicKey, owner: PublicKey, size: number, from = this.payer.publicKey) { return SystemProgram.createAccount({ fromPubkey: from, newAccountPubkey: k, lamports: (size + 128) * 6960, space: size, programId: owner }); }
}
export { MARKET_SIZE };
