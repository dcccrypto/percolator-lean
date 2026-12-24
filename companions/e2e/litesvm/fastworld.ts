/** The GateWorld with a set of three pushers and the fast lane of the relay (FeedRelay ops 8 and 9), for fastlane.ts. */
import { Keypair, PublicKey, TransactionInstruction } from "@solana/web3.js";
import { GateWorld, type GPool } from "./gateworld.js";
import { OURS_DIR, type Sent } from "./world.js";
import type { Source } from "./relayworld.js";
import * as PF from "../../client/pushfeed.js";
import { fastCrank, setFast, setPush, parseRelayCfg } from "../../client/feedrelay.js";

export type Fast = Partial<{ a: bigint; b: bigint; ia: number; ib: number; ka: Keypair; kb: Keypair; slot: bigint; ms: bigint; set: PublicKey; source: PublicKey }>;
export class FastWorld extends GateWorld {
  pf = Keypair.generate().publicKey; pfAdmin = Keypair.generate(); pfGuardian = Keypair.generate(); pushers = [0, 1, 2].map(() => Keypair.generate()); set_: PublicKey; private seq = 0n;
  constructor(o: { band?: bigint | null } = {}) {
    super(); this.program(this.pf, OURS_DIR, "push_feed.so");
    for (const k of [this.pfAdmin, this.pfGuardian, ...this.pushers]) this.lamports(k.publicKey, 10_000_000_000);
    this.must(PF.initRoot(this.pf, { authority: this.admin.publicKey, admin: this.pfAdmin.publicKey, guardian: this.pfGuardian.publicKey, pauser0: Keypair.generate().publicKey, pauser1: Keypair.generate().publicKey, addDelaySlots: 216_000n }), [this.admin]);
    this.set_ = this.newSet(this.pushers); this.must(setPush(this.relay, { registrar: this.registrar.publicKey, pushProg: this.pf, pushSet: this.set_ }), [this.registrar]);
  }
  newSet(keys: Keypair[], params: PF.Params = PF.DEFAULT_PARAMS) { const s = this.fresh(this.pf, PF.SET_SIZE); this.must(PF.initSet(this.pf, { set: s.publicKey, admin: this.pfAdmin.publicKey, params, keys: keys.map((k) => k.publicKey) }), [s, this.pfAdmin]); return s.publicKey; }
  setFastIx(s: Source, bandBps: bigint, o: { by?: PublicKey; set?: PublicKey; idx?: number } = {}) { return setFast(this.relay, { registrar: o.by ?? this.registrar.publicKey, idx: o.idx ?? s.idx, set: o.set ?? this.set_, bandBps }); }
  enable(s: Source, bandBps = 100n) { this.must(this.setFastIx(s, bandBps), [this.registrar]); }
  /** unix ms of now; every call one ms later, so that two prices of one slot have an order */
  ms() { return this.ts * 1000n + (++this.seq % 900n) + 1n; }
  fastIx(p: GPool, price: bigint, o: Fast = {}): TransactionInstruction {
    const ia = o.ia ?? 0, ib = o.ib ?? 1;
    return fastCrank(this.relay, { cfg: p.l.oracleCfg.publicKey, market: this.mkt(p), source: o.source ?? p.src.key, relayPda: p.l.auth, percolator: this.core, set: o.set ?? this.set_,
      signers: [{ key: (o.ka ?? this.pushers[ia]).publicKey, idx: ia, price: o.a ?? price }, { key: (o.kb ?? this.pushers[ib]).publicKey, idx: ib, price: o.b ?? price }], slot: o.slot ?? this.slot, timeMs: o.ms ?? this.ms() });
  }
  fast(p: GPool, price: bigint, o: Fast = {}): Sent { return this.send(this.fastIx(p, price, o), [o.ka ?? this.pushers[o.ia ?? 0], o.kb ?? this.pushers[o.ib ?? 1]]); }
  rcfgOf(p: GPool) { return parseRelayCfg(this.data(p.l.oracleCfg.publicKey)); }
  plain(p: GPool): Sent { return this.send(this.priceIxs(p.l)); }
}
