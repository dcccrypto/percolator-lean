/**
 * OpeningStake: the first money in a market's buffer pool stays there until the market is RESOLVED, or until the creator's notice for his pool has run out and
 * nobody holds a position against it and none is open in Core (Companions/OpeningStake.lean, docs/opening-stake.md).
 *
 * In a launch: `openLock` and `approveLock` go into the transaction that makes the empty accounts, `lockStake` takes the place of the deposit
 * in the transaction that makes the market.
 */
import { PublicKey, SystemProgram, SYSVAR_CLOCK_PUBKEY, TransactionInstruction, type AccountMeta } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID } from "@solana/spl-token";
import { deriveRiskCfg, lockEnded } from "./risk.js";

export const OS_IX = { Open: 0, Lock: 1, Ask: 2, Take: 3 } as const;
export const OS_RECORD_SIZE = 288, OS_MAGIC = 0x534f4c50; // "PLOS"
export const OSERR = { locked: 1400, wrongCreator: 1401, wrongMarket: 1402, wrongPool: 1403, wrongProgram: 1404, usedBefore: 1405, notUsed: 1406, wrongReceipt: 1407, /** the notice has run out, but somebody holds a position against the pool, or one is still open in Core, the pool's own too */ holders: 1408, wrongClock: 1409, /** the market is not a user's in a closed dex, or on terms on which the controller makes no pool */ notUsers: 1410, /** `openLock` after the market was made */ tooLate: 1411 } as const;

const r = (pubkey: PublicKey): AccountMeta => ({ pubkey, isSigner: false, isWritable: false });
const w = (pubkey: PublicKey): AccountMeta => ({ pubkey, isSigner: false, isWritable: true });
const s = (pubkey: PublicKey): AccountMeta => ({ pubkey, isSigner: true, isWritable: false });
const sw = (pubkey: PublicKey): AccountMeta => ({ pubkey, isSigner: true, isWritable: true });
const data = (op: number, ...n: bigint[]) => { const b = Buffer.alloc(1 + 8 * n.length); b[0] = op; n.forEach((x, i) => b.writeBigUInt64LE(x, 1 + 8 * i)); return b; };

/** The one lock of this market and creator: it owns the receipt. */
export const deriveLock = (program: PublicKey, market: PublicKey, creator: PublicKey): [PublicKey, number] =>
  PublicKey.findProgramAddressSync([Buffer.from("opst"), market.toBuffer(), creator.toBuffer()], program);

/** Before `LaunchMarket`, in the transaction that makes the empty accounts: refused with 1411 when the market is there. The creator pays the rent. `controller`: the RiskController's program, whose notice will free the stake. */
export function openLock(program: PublicKey, a: { market: PublicKey; creator: PublicKey; controller: PublicKey }): TransactionInstruction {
  return new TransactionInstruction({ programId: program, data: data(OS_IX.Open), keys: [w(deriveLock(program, a.market, a.creator)[0]), sw(a.creator), r(a.market), r(a.controller), r(SystemProgram.programId)] });
}
/** SPL Token Approve: the lock may move exactly the stake out of the creator's token account, and does so in `lockStake` only. */
export function approveLock(program: PublicKey, a: { market: PublicKey; creator: PublicKey; sourceToken: PublicKey; amount: bigint }): TransactionInstruction {
  return new TransactionInstruction({ programId: TOKEN_PROGRAM_ID, data: data(4, a.amount), keys: [w(a.sourceToken), r(deriveLock(program, a.market, a.creator)[0]), s(a.creator)] });
}

export interface LockAccounts { market: PublicKey; creator: PublicKey; pool: PublicKey; receipt: PublicKey; dex: PublicKey; mint: PublicKey; vault: PublicKey; percolator: PublicKey; insuranceModule: PublicKey }
/** `receipt` is an empty account of the InsuranceModule and signs. `minShares`: the fewest shares accepted; it has to be named. Leave it some room: a stranger who deposits first and gives money to the buffer lowers the number, and below `minShares` the call is refused (510) and has to be sent with a new one. */
export function lockStake(program: PublicKey, a: LockAccounts & { sourceToken: PublicKey; amount: bigint; minShares: bigint }): TransactionInstruction {
  if (typeof a.minShares !== "bigint") throw new Error("lockStake: name minShares, the fewest shares accepted (0n = any)");
  return new TransactionInstruction({ programId: program, data: data(OS_IX.Lock, a.amount, a.minShares), keys: [w(deriveLock(program, a.market, a.creator)[0]), s(a.creator), w(a.pool), sw(a.receipt), w(a.dex), w(a.market),
    w(a.sourceToken), r(a.mint), w(a.vault), r(TOKEN_PROGRAM_ID), r(a.percolator), r(a.insuranceModule)] });
}
/** The two last accounts of `askStake` and `takeStake`: the pool of the market's creator, whose notice frees the stake, and the chain's clock. */
const freedBy = (a: { market: PublicKey; creator: PublicKey; controller: PublicKey; riskCfg?: PublicKey }) => [r(a.riskCfg ?? deriveRiskCfg(a.controller, a.market, a.creator)[0]), r(SYSVAR_CLOCK_PUBKEY)];
/** Starts the waiting time of the buffer, for the whole stake. Refused with 1400 until the stake is free, with 1408 when the notice has run out and a position is still open. */
export function askStake(program: PublicKey, a: Pick<LockAccounts, "market" | "creator" | "pool" | "receipt" | "insuranceModule"> & { controller: PublicKey; riskCfg?: PublicKey }): TransactionInstruction {
  return new TransactionInstruction({ programId: program, data: data(OS_IX.Ask), keys: [r(deriveLock(program, a.market, a.creator)[0]), s(a.creator), r(a.pool), w(a.receipt), r(a.market), r(a.insuranceModule), ...freedBy(a)] });
}
/** After the waiting time. `minPayout`: the least money accepted, at least 1. */
export function takeStake(program: PublicKey, a: LockAccounts & { destToken: PublicKey; shares: bigint; minPayout: bigint; controller: PublicKey; riskCfg?: PublicKey }): TransactionInstruction {
  if (typeof a.minPayout !== "bigint" || a.minPayout < 1n) throw new RangeError(`takeStake: minPayout must be at least 1, got ${a.minPayout}`);
  return new TransactionInstruction({ programId: program, data: data(OS_IX.Take, a.shares, a.minPayout), keys: [r(deriveLock(program, a.market, a.creator)[0]), s(a.creator), w(a.pool), w(a.receipt), r(a.dex), w(a.market),
    w(a.destToken), r(a.mint), w(a.vault), r(TOKEN_PROGRAM_ID), r(a.percolator), r(a.insuranceModule), ...freedBy(a)] });
}

export interface Lock { market: PublicKey; creator: PublicKey; pool: PublicKey; receipt: PublicKey; insuranceModule: PublicKey; percolator: PublicKey; marketId: bigint; amount: bigint; lockedAt: bigint; controller: PublicKey; dex: PublicKey }
export function parseLock(b: Buffer): Lock {
  if (b.length !== OS_RECORD_SIZE || b.readUInt32LE(0) !== OS_MAGIC) throw new Error("not a lock");
  const key = (at: number) => new PublicKey(b.subarray(at, at + 32));
  return { market: key(8), creator: key(40), pool: key(72), receipt: key(104), insuranceModule: key(136), percolator: key(168), marketId: b.readBigUInt64LE(200), amount: b.readBigUInt64LE(208), lockedAt: b.readBigUInt64LE(216), controller: key(224), dex: key(256) };
}
type Acct = { owner: PublicKey; data: Buffer } | null;
/**
 * What the creator of this market has locked, in USDC atoms as deposited; 0n when there is no lock that counts, or once he has asked for it, which he can only when it is free. `receiptAccount`: the receipt that the lock names. The program stores which InsuranceModule,
 * Core and RiskController a lock used, but cannot know which ones are right, so this is the place where they are compared: pass your own ids, never the lock's. Say "locked" only if the four checks of docs/creator-lock.md hold (record of our Launcher, `onePool`, our dex, our relay) and `stakeFree` is not "free". Losses may have made the stake smaller since.
 */
export function lockedStake(program: PublicKey, a: { market: PublicKey; creator: PublicKey; percolator: PublicKey; insuranceModule: PublicKey; controller: PublicKey; marketAccount: Acct; lockAccount: Acct; receiptAccount: Acct }): bigint {
  const m = a.marketAccount, l = a.lockAccount, t = a.receiptAccount; if (!m || !l || !t || !m.owner.equals(a.percolator) || !l.owner.equals(program) || l.data.length !== OS_RECORD_SIZE || l.data.readUInt32LE(0) !== OS_MAGIC) return 0n;
  const x = parseLock(l.data), bufferAuth = new PublicKey(m.data.subarray(144, 176));
  if (!t.owner.equals(a.insuranceModule) || t.data.readBigUInt64LE(8) === 0n || t.data.readBigUInt64LE(88) !== 0n) return 0n; // taken out, or on its way: no request is ever taken back
  return x.market.equals(a.market) && x.creator.equals(a.creator) && x.percolator.equals(a.percolator) && x.insuranceModule.equals(a.insuranceModule) && x.controller.equals(a.controller) && x.pool.equals(bufferAuth) && x.dex.equals(new PublicKey(m.data.subarray(16, 48))) && x.marketId === m.data.readBigUInt64LE(8) ? x.amount : 0n;
}
/**
 * Is a stake in this market free, and if not, what is missing? It reads neither the lock nor the receipt: "free" does not say that there is a stake, or that it was not asked for already. `now`: the chain's clock in seconds. `riskAccount`: the pool of the market's creator.
 * "locked": no notice, or its end has not come. "positions": the end has come, somebody holds a position against the pool (in an active market op 22 of the RiskController closes it if the pool can take it over, a healthy one on the first day after the end only while the mark is within 1 % of the source; if the pool cannot, op 23 on a long and a short seat comes first; in a wind-down Core op 10, then 13, closes it, or 12 if it owes more than it has; the record of a seat that is closed in Core already stays until op 6, `syncRec`; one worth no contract needs Core ops 10 and 13 before that), or a position is still open in Core, the pool's own too: in a wind-down, or a leftover worth no contract (Core op 10, then 13, or 12 if it owes more than it has; from anybody).
 */
export function stakeFree(a: { marketAccount: Acct; riskAccount: Acct; now: bigint }): "free" | "locked" | "positions" {
  const m = a.marketAccount?.data, c = a.riskAccount?.data; if (m && m[4] === 2) return "free"; if (!m || !c || !lockEnded(c, a.now)) return "locked";
  if (!c.subarray(40, 72).equals(m.subarray(16, 48)) || c.readBigUInt64LE(232) !== m.readBigUInt64LE(8)) return "locked"; // the pool of an earlier market at this address
  return c.readBigUInt64LE(440) === 0n && c.readBigUInt64LE(448) === 0n && m.readBigUInt64LE(352) === 0n ? "free" : "positions";
}
