/**
 * Shared v7 launcher setup for the BufferTranche e2e scripts (btranche-e2e.ts, btranche-findings3-e2e.ts): the recipe launcher-e2e.ts uses.
 * v7 InitLauncher takes a FeedRegistry + the Pyth push-oracle program; a Pyth leg must be a push-oracle PDA registered by protocolOwner;
 * canonical oracle terms (maxFeedAge 60 s, maxConfBps <= 200) and canonical mark terms (maxStaleness in [300, 1500]) are needed to Activate.
 * Only market/oracle plumbing lives here; no tranche row logic.
 */
import { Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction } from "@solana/web3.js";
import { LAUNCHER_CFG_SIZE_V7, FEED_REGISTRY_SIZE, derivePushFeed, initLauncher, registerFeed, activate } from "../client/launcher.js";

/** stands in for the Pyth push-oracle program on this simnet (the feed account itself is owned by the mock Pyth receiver, as on devnet) */
export const MOCK_PUSH = Keypair.generate().publicKey;
export const pushFeedOf = (feedId: Buffer) => derivePushFeed(MOCK_PUSH, 0, feedId);
/** canonical terms the v7 launcher accepts (Launcher.lean CANON_*): feed age 60 s, conf <= 200 bps; Core maxStaleness in [300, 1500] slots */
export const V7_MAX_STALENESS = 1500n, V7_MIN_STALENESS = 300n, V7_MAX_FEED_AGE = 60n, V7_MAX_CONF_BPS = 50n;

type Send = (ixs: TransactionInstruction[], signers: Keypair[]) => Promise<unknown>;
type NewAcct = (owner: PublicKey, size: number) => Promise<{ kp: Keypair; ix: TransactionInstruction }>;

/** InitLauncher v7 (cfg + registry accounts, push program pinned, feed owner = the mock receiver) then protocolOwner registers the one push feed. */
export async function initLauncherV7(o: {
  send: Send; newProgAcct: NewAcct; lp: PublicKey; P: PublicKey; DEX: PublicKey; IM: PublicKey; OA: PublicKey; PVP: PublicKey;
  funder: PublicKey; protocolOwner: Keypair; feedOwner: PublicKey; pfeed: PublicKey; pbump: number;
  protocolBps: bigint; bufferBps: bigint; lpBps: bigint; minTradeFeeBps: bigint; bufCooldown: bigint; bufDelay: bigint;
}) {
  const cfg = await o.newProgAcct(o.lp, LAUNCHER_CFG_SIZE_V7), reg = await o.newProgAcct(o.lp, FEED_REGISTRY_SIZE);
  await o.send([cfg.ix, reg.ix, initLauncher(o.lp, { cfg: cfg.kp.publicKey, registry: reg.kp.publicKey, pythPushProg: MOCK_PUSH, percolator: o.P, dex: o.DEX,
    protocolOwner: o.protocolOwner.publicKey, insuranceModule: o.IM, oracleAdapter: o.OA, percolatorVault: o.PVP, protocolBps: o.protocolBps, bufferBps: o.bufferBps, lpBps: o.lpBps,
    minTradeFeeBps: o.minTradeFeeBps, bufCooldown: o.bufCooldown, bufDelay: o.bufDelay, feedOwners: [o.feedOwner], authority: o.funder })], [cfg.kp, reg.kp]);
  await o.send([registerFeed(o.lp, { cfg: cfg.kp.publicKey, registry: reg.kp.publicKey, protocolOwner: o.protocolOwner.publicKey, feed: o.pfeed, feedType: 1, shard: 0, bump: o.pbump })], [o.protocolOwner]);
  return { cfg: cfg.kp.publicKey, registry: reg.kp.publicKey };
}

/** v7 Activate with the registry and the single push-feed leg (registry entry 0) */
export const activateV7 = (lp: PublicKey, a: { cfg: PublicKey; registry: PublicKey; record: PublicKey; market: PublicKey; adapterCfg: PublicKey; bufPool: PublicKey; pfeed: PublicKey }) =>
  activate(lp, { cfg: a.cfg, record: a.record, market: a.market, adapterCfg: a.adapterCfg, bufPool: a.bufPool, registry: a.registry, legs: [{ feed: a.pfeed, idx: 0 }] });
