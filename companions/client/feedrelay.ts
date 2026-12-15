/**
 * Client for Companions.FeedRelay (percolator_feed_relay.so): instruction builders + account parsers.
 * Account orders and data layouts mirror Companions/FeedRelay.lean (CfgOff, InitIx).
 */
import { PublicKey, TransactionInstruction, AccountMeta, SystemProgram } from "@solana/web3.js";

const w = (pubkey: PublicKey, isSigner = false): AccountMeta => ({ pubkey, isSigner, isWritable: true });
const r = (pubkey: PublicKey, isSigner = false): AccountMeta => ({ pubkey, isSigner, isWritable: false });

export const RELAY_CFG_SIZE = 352;
/** cfg version written by InitRelay (2 = identity-pinned source, fix round 3); Push / SetHalt / Crank refuse any other version. */
export const RELAY_VERSION = 2;
/** Spec default for `minFundDt` (slots between price-unchanged cranks). InitRelay (mode 1) requires `1 <= minFundDt <= maxStaleness / 2`
 *  (`minFundDtOk`, councils lean-feedrelay-r1 #2 / r2 #1). Launcher v7/v8 does not call minFundDtOk: it checks `minFundDt in [1, 600]` and
 *  `2 * minFundDt <= maxStaleness` at Activate (the same bound, plus its own 600 cap; Lean `minFundDtOk_eq_launcher`). */
export const DEFAULT_MIN_FUND_DT = 10n;
/** Largest `minFundDt` InitRelay accepts for a Core market with this `maxStaleness` (so a flat source can always be kept fresh). */
export const maxMinFundDt = (maxStaleness: bigint): bigint => maxStaleness / 2n;
/** `minFundDtOk` mirror: the range InitRelay (mode 1) accepts. */
export const minFundDtOk = (minFundDt: bigint, maxStaleness: bigint): boolean => minFundDt >= 1n && minFundDt <= maxStaleness / 2n;
/** Fix round 4 (council r4 #2): a crank at dt = 1 (Core halves the price-move budget) is refused (tooSoon 971) unless Core's per-update cap pays
 *  all its new whole funding units; a keeper retries one slot later (dt = 2 has the full clamp). At rate = cap the hold is the steady state:
 *  most every-slot attempts are refused, the mark updates about once per `holdSlots` and can sit up to one Core clamp step off the source. */
/** Crank hold window (fix round 3, `holdDtOf`): a crank whose new whole funding units Core's per-update cap cannot pay is refused
 *  (tooSoon 971) until `maxStaleness - max(1, maxStaleness / 8)` slots after the last oracle update; a keeper should retry it a slot later.
 *  The last `max(1, maxStaleness / 8) + 1` slots before Core's Op 14 wind-down are never refused (heartbeat window). */
export const holdSlots = (maxStaleness: bigint): bigint => { const w = maxStaleness / 8n < 1n ? 1n : maxStaleness / 8n; return maxStaleness > w ? maxStaleness - w : 0n; };
/** Core's per-update funding cap in whole units over `dt` slots: floor(oldP * maxFundE6 * min(dt, 720000) / (1e6 * 72000)). */
export const coreFundCapUnits = (oldP: bigint, maxFundE6: bigint, dt: bigint): bigint => (oldP * maxFundE6 * (dt < 720_000n ? dt : 720_000n)) / (1_000_000n * 72_000n);
/** Where a market sits for funding (fix round 3, Lean `band_now_held` / `capHold_zero_no_pay`):
 *  "held"       - Core can pay >= 1 unit within the hold window: frequent cranks cannot lower funding (the hold is on);
 *  "residual"   - Core pays a unit only on gaps in (holdSlots, maxStaleness]: a frequent cranker can pre-empt them, funding may be lost;
 *  "unfundable" - Core's own cap pays 0 on every gap up to maxStaleness (Core-inherent; funding is 0 whoever cranks).
 *  "residual" is an accepted, Core-inherent band (council r4 #1: closing it would leave about one slot before Core's Op 14 wind-down):
 *  any cadence collects 0 there. A launcher / UI should refuse or label markets whose price sits in it. */
export function fundingRegime(oldP: bigint, maxFundE6: bigint, maxStaleness: bigint): "held" | "residual" | "unfundable" {
  if (coreFundCapUnits(oldP, maxFundE6, holdSlots(maxStaleness)) > 0n) return "held";
  return coreFundCapUnits(oldP, maxFundE6, maxStaleness) > 0n ? "residual" : "unfundable";
}
/** Funding carry denominator: `POS_SCALE * SLOTS_PER_8H` (Core units). `fundCarry / FUND_CARRY_DEN` = carried whole units
 *  (at most Core's cap over the hold window), `fundCarry % FUND_CARRY_DEN` = the fraction. */
export const FUND_CARRY_DEN = 1_000_000n * 72_000n;
export const FEED_SIZE = 32;
export const RELAY_SEED = Buffer.from("frly");
export const SOURCE_PYTH_V2 = 1;
/** Chainlink / Switchboard: refused by RegisterSource and InitRelay (notPinnable 981) since fix round 4, like launcher v8. Kept only so tests can name them. */
export const SOURCE_CHAINLINK = 2;
export const SOURCE_SWITCHBOARD = 3;
/** The only source type the relay (and launcher v8) accepts. */
export const relayAcceptsType = (t: number): boolean => t === SOURCE_PYTH_V2;
/** Relay root (fix round 3): canonical PDA ["frrt"] of the relay program, 10,048 B, up to 56 source entries of 176 B. */
export const ROOT_SEED = Buffer.from("frrt");
export const ROOT_SIZE = 10_048;
export const ROOT_MAX = 56;
export const deriveRelayRoot = (relayProgram: PublicKey): [PublicKey, number] => PublicKey.findProgramAddressSync([ROOT_SEED], relayProgram);
const BPF_UPGRADEABLE = new PublicKey("BPFLoaderUpgradeab1e11111111111111111111111");
export const programDataOf = (prog: PublicKey): PublicKey => PublicKey.findProgramAddressSync([prog.toBuffer()], BPF_UPGRADEABLE)[0];
/** Pyth push-oracle price-feed PDA [shard u16 LE, feed_id] (Toly percolator-cli src/lean/pyth.ts:62-66; same as client/launcher.ts). */
export function derivePushFeed(pushProg: PublicKey, shard: number, feedId: Buffer): [PublicKey, number] {
  const sh = Buffer.alloc(2); sh.writeUInt16LE(shard, 0);
  return PublicKey.findProgramAddressSync([sh, feedId], pushProg);
}
export const RERR = {
  progMismatch: 960, halted: 961, notGuardian: 962, badParams: 963, sourceMismatch: 964, wideConf: 965,
  feedMismatch: 966, badPda: 967, cfgMismatch: 968, marketMismatch: 969, wrongMode: 970, tooSoon: 971,
  notActive: 972, badSource: 973,
  // fix round 3 (source identity)
  notRegistrar: 974, badRoot: 975, notRegistered: 976, sourceRetired: 977, sourceDrift: 978, notPushFeed: 979, notUpgradeAuth: 980,
  // fix round 4 (Chainlink / Switchboard cannot be pinned: Pyth push feeds only, like launcher v8)
  notPinnable: 981,
} as const;
/** Toly's OracleAdapter error codes the relay surfaces through `parseOracleFeed` (OracleAdapter.lean:65-70). */
export const OERR = { feedStale: 300, feedWideConf: 301, feedMismatch: 302, badFeedFormat: 304, badFeedId: 305 } as const;

/** PDA `["frly", cfg]` of the relay program (mode 1: the market's oracleAuth). */
export function deriveRelayPda(relayProgram: PublicKey, cfg: PublicKey): [PublicKey, number] {
  return PublicKey.findProgramAddressSync([RELAY_SEED, cfg.toBuffer()], relayProgram);
}

export interface InitRelayParams {
  sourceType: number; mode: 0 | 1; maxSourceAge: bigint; maxConfBps: bigint; feedId?: Buffer;
  pdaBump?: number; ewmaAlphaBps?: bigint; ewmaMaxDevBps?: bigint; multBps?: bigint; minFundDt?: bigint;
  /** v2: index of the source's entry in the relay root (RegisterSource order). */
  rootIdx?: number;
}

/** Op 0. mode 0: `feedOrMarket` is the fresh 32 B FEED (signs); mode 1: the Core market whose oracleAuth is the relay PDA.
 *  v2: account 5 is the relay root (derived from the program id unless given); `params.rootIdx` is the source's root entry. */
export function initRelay(rp: PublicKey, a: {
  cfg: PublicKey; percolator: PublicKey; source: PublicKey; guardian: PublicKey; feedOrMarket: PublicKey; params: InitRelayParams; root?: PublicKey;
}) {
  const p = a.params, d = Buffer.alloc(96);
  d.writeUInt8(0, 0);
  d.writeUInt8(p.sourceType, 1);
  d.writeUInt8(p.mode, 2);
  d.writeUInt8(p.pdaBump ?? 0, 3);
  d.writeBigUInt64LE(p.maxSourceAge, 8);
  d.writeBigUInt64LE(p.maxConfBps, 16);
  if (p.feedId) { if (p.feedId.length !== 32) throw new Error("feedId must be 32 bytes"); p.feedId.copy(d, 24); }
  d.writeBigUInt64LE(p.ewmaAlphaBps ?? 0n, 56);
  d.writeBigUInt64LE(p.ewmaMaxDevBps ?? 0n, 64);
  d.writeBigUInt64LE(p.multBps ?? 0n, 72);
  d.writeBigUInt64LE(p.minFundDt ?? DEFAULT_MIN_FUND_DT, 80);
  d.writeUInt8(p.rootIdx ?? 0, 88);
  return new TransactionInstruction({ programId: rp,
    keys: [w(a.cfg, true), r(a.percolator), r(a.source), r(a.guardian), w(a.feedOrMarket, p.mode === 0), r(a.root ?? deriveRelayRoot(rp)[0])], data: d });
}

/** Op 1 (mode 0, permissionless). v2: account 3 is the relay root. */
export function push(rp: PublicKey, a: { cfg: PublicKey; feed: PublicKey; source: PublicKey; root?: PublicKey }) {
  return new TransactionInstruction({ programId: rp, keys: [w(a.cfg), w(a.feed), r(a.source), r(a.root ?? deriveRelayRoot(rp)[0])], data: Buffer.from([1]) });
}

/** Op 2 (guardian only). */
export function setHalt(rp: PublicKey, a: { cfg: PublicKey; guardian: PublicKey; halt: boolean }) {
  return new TransactionInstruction({ programId: rp, keys: [w(a.cfg), r(a.guardian, true)], data: Buffer.from([2, a.halt ? 1 : 0]) });
}

/** Op 3 (mode 1, permissionless): price + premium funding CPI into Core UpdateOracle. v2: account 5 is the relay root. */
export function crank(rp: PublicKey, a: { cfg: PublicKey; market: PublicKey; source: PublicKey; relayPda: PublicKey; percolator: PublicKey; root?: PublicKey }) {
  return new TransactionInstruction({ programId: rp,
    keys: [w(a.cfg), w(a.market), r(a.source), r(a.relayPda), r(a.percolator), r(a.root ?? deriveRelayRoot(rp)[0])], data: Buffer.from([3]) });
}

/** Op 4 (InitRoot, fix round 3): creates THE relay root PDA ["frrt"]; `authority` must be the relay program's upgrade authority and sign.
 *  A zero owner disables that source type; a zero `pythPushProg` disables Pyth. */
export function initRoot(rp: PublicKey, a: { authority: PublicKey; registrar: PublicKey; pythPushProg?: PublicKey; ownerPyth?: PublicKey; ownerChainlink?: PublicKey; ownerSwitchboard?: PublicKey; root?: PublicKey; programData?: PublicKey }) {
  const d = Buffer.alloc(168); d.writeUInt8(4, 0);
  a.registrar.toBuffer().copy(d, 8);
  (a.pythPushProg ?? PublicKey.default).toBuffer().copy(d, 40);
  (a.ownerPyth ?? PublicKey.default).toBuffer().copy(d, 72);
  (a.ownerChainlink ?? PublicKey.default).toBuffer().copy(d, 104);
  (a.ownerSwitchboard ?? PublicKey.default).toBuffer().copy(d, 136);
  return new TransactionInstruction({ programId: rp, keys: [w(a.root ?? deriveRelayRoot(rp)[0]), w(a.authority, true), r(SystemProgram.programId), r(rp), r(a.programData ?? programDataOf(rp))], data: d });
}

/** Op 5 (RegisterSource): the registrar adds one exact source account. Pyth: `shard` + `bump` of its push-oracle PDA. */
export function registerSource(rp: PublicKey, a: { registrar: PublicKey; source: PublicKey; sourceType: number; shard?: number; bump?: number; root?: PublicKey }) {
  const d = Buffer.alloc(5); d.writeUInt8(5, 0); d.writeUInt8(a.sourceType, 1); d.writeUInt16LE(a.shard ?? 0, 2); d.writeUInt8(a.bump ?? 0, 4);
  return new TransactionInstruction({ programId: rp, keys: [w(a.root ?? deriveRelayRoot(rp)[0]), r(a.registrar, true), r(a.source)], data: d });
}

/** Op 6 (RetireSource): the registrar retires root entry `idx` for good. */
export function retireSource(rp: PublicKey, a: { registrar: PublicKey; idx: number; root?: PublicKey }) {
  return new TransactionInstruction({ programId: rp, keys: [w(a.root ?? deriveRelayRoot(rp)[0]), r(a.registrar, true)], data: Buffer.from([6, a.idx]) });
}

/** Relay root (RootOff / EntOff in FeedRelay.lean). */
export function parseRelayRoot(b: Buffer) {
  if (b.length !== ROOT_SIZE || b.readUInt32LE(0) !== 0x54525246) throw new Error("not a relay root");
  const count = Number(b.readBigUInt64LE(8));
  const entries = Array.from({ length: count }, (_, i) => { const e = 192 + i * 176;
    return { feedAccount: pk(b, e), feedOwner: pk(b, e + 32), feedId: b.subarray(e + 64, e + 96), ctl1: b.subarray(e + 96, e + 128), ctl2: b.subarray(e + 128, e + 160),
      feedType: b[e + 160], status: b[e + 161], shard: b.readUInt16LE(e + 162), regSlot: b.readBigUInt64LE(e + 168) }; });
  return { version: b[4], bump: b[5], count, registrar: pk(b, 16), pythPushProg: pk(b, 48), ownerPyth: pk(b, 80), ownerChainlink: pk(b, 112), ownerSwitchboard: pk(b, 144), entries };
}

const u64 = (b: Buffer, o: number) => b.readBigUInt64LE(o);
const pk = (b: Buffer, o: number) => new PublicKey(b.subarray(o, o + 32));
export function parseRelayCfg(b: Buffer) {
  if (b.length !== RELAY_CFG_SIZE || b.readUInt32LE(0) !== 0x594c5246) throw new Error("not a RelayCfg");
  return { version: b[4], sourceType: b[5], mode: b[6], halt: b[7], percolator: pk(b, 8), feed: pk(b, 40),
    sourceAccount: pk(b, 72), sourceOwner: pk(b, 104), sourceFeedId: b.subarray(136, 168), guardian: pk(b, 168),
    maxSourceAge: u64(b, 200), maxConfBps: u64(b, 208), lastPushSlot: u64(b, 216), pushCount: u64(b, 224),
    market: pk(b, 232), marketId: u64(b, 264), pdaBump: b[272], ewmaAlphaBps: u64(b, 280), ewmaMaxDevBps: u64(b, 288),
    ewmaPrice: u64(b, 296), multBps: u64(b, 304), minFundDt: u64(b, 312), crankCount: u64(b, 320), cumFundE6: u64(b, 328),
    /** mode 1: unpaid funding numerator in 1/FUND_CARRY_DEN units (whole units + fraction, fix round 2) and its direction (0 = longs pay). */
    fundCarry: u64(b, 336), carrySign: b[344], /** v2: the source's relay-root entry */ rootIdx: b[346] };
}
/** Toly's Custom FEED (OracleAdapter.lean FeedOff): magic "FEED"@0, price@8, conf@16, publishSlot@24. */
export function parseFeed(b: Buffer) {
  if (b.length !== FEED_SIZE || b.readUInt32LE(0) !== 0x44454546) throw new Error("not a FEED");
  return { price: u64(b, 8), conf: u64(b, 16), publishSlot: u64(b, 24) };
}
