/**
 * Client for Companions.EarnTranche v5 (earn_tranche.so; council lean-earn-r4: a ticket leaves its class at the request and holds its own PV shares;
 * launch windows; CancelExit = re-deposit). The v5 ABI is append-compatible with v3/v4 (extra init data and extra CancelExit accounts are ignored by
 * the older ELFs), so this client also drives the reviewed v4 ELF dd0d61c1 / v3 2fb62936 / v2 d01e5d3a for the fail-first rows: instruction builders + account parsers + `verifyTranche`.
 * Account orders and data layouts mirror Companions/EarnTranche.lean (CfgOff, TktOff, PinsOff, handler docs).
 *
 * The PV-facing part of Deposit / LaunchBatch / CompleteExit is NOT re-implemented here: it is the instruction Toly's own
 * builder produces (`pvDeposit` / `pvRequestWithdraw` / `pvWithdraw` from percolator-cli src/lean/percolator-vault.ts)
 * with the tranche PDA as depositor / owner; its account list is forwarded as the tail of the tranche instruction (the
 * PDA signs by seeds inside the program, so it is NOT a signer of the outer transaction).
 *
 * v2 flow (council lean-earn-r1): Deposit pulls from the user's own token account (Approve the PDA as delegate first);
 * RequestExit only burns into a ticket; LaunchBatch (anyone) books the PV request; CompleteExit (anyone) pays a ticket
 * of the open batch once it is unlocked; CloseBatch (anyone) ends the batch; CancelExit re-mints the shares.
 */
import { PublicKey, TransactionInstruction, AccountMeta } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, createApproveInstruction } from "@solana/spl-token";

const w = (pubkey: PublicKey, isSigner = false): AccountMeta => ({ pubkey, isSigner, isWritable: true });
const r = (pubkey: PublicKey, isSigner = false): AccountMeta => ({ pubkey, isSigner, isWritable: false });

export const TRANCHE_CFG_SIZE = 512;
export const TICKET_SIZE = 128;
export const PINS_SIZE = 72;
export const TRANCHE_SEED = Buffer.from("etrn");
export const PINS_SEED = Buffer.from("etpn");
export const DEAD = 1_000n;
export const TERR = {
  progMismatch: 1000, dexMismatch: 1001, mintMismatch: 1002, pvMismatch: 1003, badPda: 1004, badParams: 1005,
  impaired: 1006, coverViolated: 1007, sharesZero: 1008, slippage: 1009, batchBusy: 1010, ticketMismatch: 1011,
  delayActive: 1012, badDestination: 1013, supplyMismatch: 1014, navMismatch: 1015, exitTooSmall: 1016,
  lastPvShare: 1017, badTail: 1018, notPending: 1019, depositWindow: 1100, notEligible: 1101, notUpgradeAuth: 1102,
  badPins: 1103, batchOpen: 1104, noTickets: 1105, queueShort: 1106, launchWindow: 1107, notCancelable: 1108,
} as const;
export const Class = { senior: 0, junior: 1 } as const;
const BPF_UPGRADEABLE_LOADER = new PublicKey("BPFLoaderUpgradeab1e11111111111111111111111");
const SYSTEM_PROGRAM = new PublicKey("11111111111111111111111111111111");

export function deriveTranchePda(prog: PublicKey, cfg: PublicKey): [PublicKey, number] {
  return PublicKey.findProgramAddressSync([TRANCHE_SEED, cfg.toBuffer()], prog);
}
export function derivePins(prog: PublicKey): [PublicKey, number] {
  return PublicKey.findProgramAddressSync([PINS_SEED], prog);
}
export function deriveProgramData(prog: PublicKey): PublicKey {
  return PublicKey.findProgramAddressSync([prog.toBuffer()], BPF_UPGRADEABLE_LOADER)[0];
}

/** the PV instruction's account list with the tranche PDA turned into a non-signer (the program signs it by seeds) */
const pvTail = (pvIx: TransactionInstruction, pda: PublicKey): AccountMeta[] =>
  pvIx.keys.map((k) => (k.pubkey.equals(pda) ? { ...k, isSigner: false } : k));

/** op 8 InitPins: only the tranche program's upgrade authority; pins Toly's Core and PercolatorVault ids for this cluster. */
export function initPins(tp: PublicKey, a: { authority: PublicKey; percolator: PublicKey; pvProgram: PublicKey }) {
  const [pins, bump] = derivePins(tp);
  return new TransactionInstruction({ programId: tp, data: Buffer.from([8, bump]), keys: [
    w(pins), w(a.authority, true), r(tp), r(deriveProgramData(tp)), r(a.percolator), r(a.pvProgram), r(SYSTEM_PROGRAM)] });
}

export function initTranche(tp: PublicKey, a: {
  cfg: PublicKey; percolator: PublicKey; dex: PublicKey; quoteMint: PublicKey; pvProgram: PublicKey; pvVault: PublicKey;
  pvReceipt: PublicKey; seniorMint: PublicKey; juniorMint: PublicKey; pda: PublicKey; pvPortfolio: PublicKey; bump: number;
  seniorTargetBps: bigint; juniorMinBps: bigint; withdrawDelay: bigint; exitWindow: bigint; pins?: PublicKey;
  launchEvery?: bigint; launchWindow?: bigint;
}) {
  const d = Buffer.alloc(56);
  d.writeUInt8(0, 0); d.writeUInt8(a.bump, 1);
  d.writeBigUInt64LE(a.seniorTargetBps, 8); d.writeBigUInt64LE(a.juniorMinBps, 16); d.writeBigUInt64LE(a.withdrawDelay, 24);
  d.writeBigUInt64LE(a.exitWindow, 32);
  d.writeBigUInt64LE(a.launchEvery ?? 1n, 40); d.writeBigUInt64LE(a.launchWindow ?? 1n, 48);
  return new TransactionInstruction({ programId: tp, data: d, keys: [
    w(a.cfg, true), r(a.percolator), r(a.dex), r(a.quoteMint), r(a.pvProgram), r(a.pvVault), r(a.pvReceipt),
    r(a.seniorMint), r(a.juniorMint), r(a.pda), r(a.pvPortfolio), r(a.pins ?? derivePins(tp)[0])] });
}

/** v3: pass both share mints (Sync re-reads both classes' live supply, council r2 #6); without them = the v2 layout. */
export function sync(tp: PublicKey, a: { cfg: PublicKey; vault: PublicKey; receipt: PublicKey; vaultPfl: PublicKey; percolator: PublicKey; markets: PublicKey[];
  seniorMint?: PublicKey; juniorMint?: PublicKey }) {
  const mints = a.seniorMint && a.juniorMint ? [r(a.seniorMint), r(a.juniorMint)] : [];
  return new TransactionInstruction({ programId: tp, data: Buffer.from([2]), keys: [
    w(a.cfg), ...mints, r(a.vault), r(a.receipt), r(a.vaultPfl), r(a.percolator), ...a.markets.map((m) => r(m))] });
}

/** `pvIx` = Toly's `pvDeposit(PV, ..., { owner: pda, sourceToken: <the user's own quote token account>, ... })`.
 *  Returns [Approve(userTok -> PDA, amount), Deposit]: PV pulls `amount` from the user's account with the PDA as delegate. */
export function deposit(tp: PublicKey, a: {
  cfg: PublicKey; user: PublicKey; userTok: PublicKey; shareMint: PublicKey; userShareTok: PublicKey; pvProgram: PublicKey; pvIx: TransactionInstruction; pda: PublicKey;
  cls: number; amount: bigint; minSharesOut?: bigint;
}): TransactionInstruction[] {
  const d = Buffer.alloc(24);
  d.writeUInt8(1, 0); d.writeUInt8(a.cls, 1); d.writeBigUInt64LE(a.amount, 8); d.writeBigUInt64LE(a.minSharesOut ?? 0n, 16);
  return [createApproveInstruction(a.userTok, a.pda, a.user, a.amount),
    new TransactionInstruction({ programId: tp, data: d, keys: [
      w(a.cfg), r(a.user, true), w(a.shareMint), w(a.userShareTok), r(a.pvProgram), ...pvTail(a.pvIx, a.pda)] })];
}

export function requestExit(tp: PublicKey, a: {
  cfg: PublicKey; ticket: PublicKey; user: PublicKey; userShareTok: PublicKey; shareMint: PublicKey;
  vault: PublicKey; receipt: PublicKey; vaultPfl: PublicKey; percolator: PublicKey; markets: PublicKey[]; cls: number; shares: bigint; minClaim?: bigint;
}) {
  const d = Buffer.alloc(24);
  d.writeUInt8(3, 0); d.writeUInt8(a.cls, 1); d.writeBigUInt64LE(a.shares, 8); d.writeBigUInt64LE(a.minClaim ?? 0n, 16);
  return new TransactionInstruction({ programId: tp, data: d, keys: [
    w(a.cfg), w(a.ticket, true), r(a.user, true), w(a.userShareTok), w(a.shareMint), r(TOKEN_PROGRAM_ID),
    r(a.vault), r(a.receipt), r(a.vaultPfl), r(a.percolator), ...a.markets.map((m) => r(m))] });
}

/** `pvIx` = Toly's `pvRequestWithdraw(PV, { owner: pda, shares: <ignored>, ... })` (the program sets the shares). */
/** v3: pass both share mints (the launch snapshot uses both classes' live counts); without them = the v2 layout. */
export function launchBatch(tp: PublicKey, a: { cfg: PublicKey; pvProgram: PublicKey; pvIx: TransactionInstruction; pda: PublicKey; seniorMint?: PublicKey; juniorMint?: PublicKey }) {
  const mints = a.seniorMint && a.juniorMint ? [r(a.seniorMint), r(a.juniorMint)] : [];
  return new TransactionInstruction({ programId: tp, data: Buffer.from([6]), keys: [w(a.cfg), ...mints, r(a.pvProgram), ...pvTail(a.pvIx, a.pda)] });
}

export function closeBatch(tp: PublicKey, a: { cfg: PublicKey; pvProgram: PublicKey; vault: PublicKey; receipt: PublicKey; pda: PublicKey }) {
  return new TransactionInstruction({ programId: tp, data: Buffer.from([7]), keys: [w(a.cfg), r(a.pvProgram), w(a.vault), w(a.receipt), r(a.pda)] });
}

/** `pvIx` = Toly's `pvWithdraw(PV, VA, { owner: pda, destToken: <ticket owner's token account>, burnShares: <ignored>, ... })`.
 *  v3: optional `maxPay` (> 0: pay at most this now; the ticket owner must sign, `ownerSigns`).
 *  v4 (council r3 #2): anyone may complete a ticket only at its full request claim `q` and in full; a value below `q` (a loss, a launch
 *  snapshot taken in a dip) or a partial needs the owner's signature (`model.needsOwner`); a ticket worth 0 is refused (1016) and rolls on. */
export function completeExit(tp: PublicKey, a: { cfg: PublicKey; ticket: PublicKey; ownerWallet: PublicKey; shareMint: PublicKey; pvProgram: PublicKey; pvIx: TransactionInstruction; pda: PublicKey;
  maxPay?: bigint; ownerSigns?: boolean }) {
  const d = a.maxPay !== undefined ? Buffer.alloc(9) : Buffer.from([4]);
  if (a.maxPay !== undefined) { d.writeUInt8(4, 0); d.writeBigUInt64LE(a.maxPay, 1); }
  return new TransactionInstruction({ programId: tp, data: d, keys: [
    w(a.cfg), w(a.ticket), w(a.ownerWallet, !!a.ownerSigns), r(a.shareMint), r(a.pvProgram), ...pvTail(a.pvIx, a.pda)] });
}

/** v5: CancelExit is a re-deposit at the class price after a Sync, so it takes the PV accounts + the open legs' markets (older ELFs ignore them). */
export function cancelExit(tp: PublicKey, a: { cfg: PublicKey; ticket: PublicKey; user: PublicKey; shareMint: PublicKey; userShareTok: PublicKey; pda: PublicKey;
  vault?: PublicKey; receipt?: PublicKey; vaultPfl?: PublicKey; percolator?: PublicKey; markets?: PublicKey[] }) {
  const pv = a.vault && a.receipt && a.vaultPfl && a.percolator ? [r(a.vault), r(a.receipt), r(a.vaultPfl), r(a.percolator), ...(a.markets ?? []).map((m) => r(m))] : [];
  return new TransactionInstruction({ programId: tp, data: Buffer.from([5]), keys: [
    w(a.cfg), w(a.ticket), w(a.user, true), w(a.shareMint), w(a.userShareTok), r(TOKEN_PROGRAM_ID), r(a.pda), ...pv] });
}

export interface TrancheCfg {
  version: number; pdaBump: number; percolator: PublicKey; dex: PublicKey; quoteMint: PublicKey; pvProgram: PublicKey; pvVault: PublicKey;
  pvReceipt: PublicKey; pvPortfolio: PublicKey; seniorMint: PublicKey; juniorMint: PublicKey;
  seniorTargetBps: bigint; juniorMinBps: bigint; withdrawDelay: bigint;
  seniorShares: bigint; juniorShares: bigint; seniorDead: bigint; juniorDead: bigint;
  seniorClaim: bigint; hwNav: bigint; navLast: bigint; lastSyncSlot: bigint;
  batchActive: bigint; batchLaunchSeq: bigint; batchUnlock: bigint; batchEligible: bigint; exitWindow: bigint; ticketSeq: bigint;
  pendSenior: bigint; pendJunior: bigint; openTickets: bigint; batchLaunchSlot: bigint; batchCount: bigint;
  openClaim: bigint; snapSV: bigint; snapSS: bigint; snapJV: bigint; snapJS: bigint;
  /** v5 names of the same offsets: tktPv = 432 (PV shares owned by open tickets), batchPv = 440, openValue = 472, launchEvery = 480, launchWindow = 488 */
  tktPv: bigint; batchPv: bigint; openValue: bigint; launchEvery: bigint; launchWindow: bigint;
}
export function parseCfg(b: Buffer): TrancheCfg {
  if (b.length !== TRANCHE_CFG_SIZE || b.readUInt32LE(0) !== 0x4e525445) throw new Error("not a TrancheCfg v2/v3");
  const k = (o: number) => new PublicKey(b.subarray(o, o + 32)), u = (o: number) => b.readBigUInt64LE(o);
  return {
    version: b[4], pdaBump: b[5], percolator: k(8), dex: k(40), quoteMint: k(72), pvProgram: k(104), pvVault: k(136), pvReceipt: k(168),
    pvPortfolio: k(200), seniorMint: k(232), juniorMint: k(264), seniorTargetBps: u(296), juniorMinBps: u(304), withdrawDelay: u(312),
    seniorShares: u(320), juniorShares: u(328), seniorDead: u(336), juniorDead: u(344), seniorClaim: u(352), hwNav: u(360),
    navLast: u(368), lastSyncSlot: u(376), batchActive: u(384), batchLaunchSeq: u(392), batchUnlock: u(400), batchEligible: u(408),
    exitWindow: u(416), ticketSeq: u(424), pendSenior: u(432), pendJunior: u(440), openTickets: u(448), batchLaunchSlot: u(456), batchCount: u(464),
    openClaim: u(472), snapSV: u(480), snapSS: u(488), snapJV: u(496), snapJS: u(504),
    tktPv: u(432), batchPv: u(440), openValue: u(472), launchEvery: u(480), launchWindow: u(488),
  };
}
/** v5: `claim` = the exit value at the request, `pvShares` = the ticket's own PV shares (offset 104, 0 on older ELFs) */
export interface Ticket { cls: number; cfg: PublicKey; owner: PublicKey; shares: bigint; claim: bigint; paid: bigint; requestSlot: bigint; ticketNo: bigint; pvShares: bigint }
export function parseTicket(b: Buffer): Ticket | null {
  if (b.length !== TICKET_SIZE || b.readUInt32LE(0) !== 0x544b5445) return null;
  const k = (o: number) => new PublicKey(b.subarray(o, o + 32)), u = (o: number) => b.readBigUInt64LE(o);
  return { cls: b[4], cfg: k(8), owner: k(40), shares: u(72), claim: u(80), paid: u(88), requestSlot: u(96), ticketNo: u(112), pvShares: u(104) };
}
export interface Pins { bump: number; percolator: PublicKey; pvProgram: PublicKey }
export function parsePins(b: Buffer): Pins | null {
  if (b.length !== PINS_SIZE || b.readUInt32LE(0) !== 0x4e505445) return null;
  return { bump: b[4], percolator: new PublicKey(b.subarray(8, 40)), pvProgram: new PublicKey(b.subarray(40, 72)) };
}

/** Client-side check before any deposit (council r1 #6): the cfg is a v2 cfg of THIS tranche program, its Core and PV
 *  program ids equal the on-chain pins AND the ids the app expects (Toly's deployment on this cluster). */
export function verifyTranche(cfg: TrancheCfg, pins: Pins | null, expect: { percolator: PublicKey; pvProgram: PublicKey }): string[] {
  const p: string[] = [];
  if (cfg.version !== 5) p.push(`cfg version ${cfg.version} != 5`);
  if (!pins) p.push("no InitPins singleton for this tranche program");
  else {
    if (!pins.percolator.equals(expect.percolator)) p.push(`pinned Core ${pins.percolator.toBase58()} != expected ${expect.percolator.toBase58()}`);
    if (!pins.pvProgram.equals(expect.pvProgram)) p.push(`pinned PV ${pins.pvProgram.toBase58()} != expected ${expect.pvProgram.toBase58()}`);
  }
  if (!cfg.percolator.equals(expect.percolator)) p.push(`cfg Core ${cfg.percolator.toBase58()} != expected`);
  if (!cfg.pvProgram.equals(expect.pvProgram)) p.push(`cfg PV ${cfg.pvProgram.toBase58()} != expected`);
  if (cfg.exitWindow < 1n || cfg.exitWindow > cfg.withdrawDelay) p.push(`exitWindow ${cfg.exitWindow} outside 1..withdrawDelay`);
  if (cfg.launchWindow < 1n || cfg.launchWindow > cfg.launchEvery) p.push(`launchWindow ${cfg.launchWindow} outside 1..launchEvery ${cfg.launchEvery}`);
  return p;
}

/** TS mirror of the pure model in EarnTranche.lean: the e2e checks the chain against it. */
export const model = {
  seniorVal: (nav: bigint, claim: bigint) => (nav < claim ? nav : claim),
  juniorVal: (nav: bigint, claim: bigint) => nav - (nav < claim ? nav : claim),
  /** v2: pro-rata bump `floor(floor(gain * C / hw) * bps / 1e4)`, 0 with no live senior share */
  claimBump: (nav: bigint, hw: bigint, claim: bigint, bps: bigint, liveSenior = true) =>
    (!liveSenior || hw === 0n || nav <= hw ? 0n : (((nav - hw) * claim) / hw * bps) / 10_000n),
  /** v3 (`bumpFreeNat`): the bump on the FREE live seniors' claim `floor(C * (S - dead - pend) / S)`; 0 with none */
  bump3: (nav: bigint, hw: bigint, claim: bigint, bps: bigint, ss: bigint, sd: bigint, pend: bigint) => {
    const free = ss - sd - pend; if (free <= 0n || hw === 0n || nav <= hw || ss === 0n) return 0n;
    return ((((nav - hw) * ((claim * free) / ss)) / hw) * bps) / 10_000n;
  },
  /** v3 ticket target (`target3`): min(claim, live class share, class share at the batch launch) */
  target3: (q: bigint, s: bigint, S: bigint, V: bigint, sS: bigint, sV: bigint) => {
    const live = (s * V) / S, l0 = sS === 0n ? 0n : (s * sV) / sS, m = live < l0 ? live : l0; return q < m ? q : m;
  },
  /** v3 batch request (`batchReqNat`): min(need + need/4 + nOpen + 2, R - 1), need = ceil(Q*T/cap) */
  batchReq: (Q: bigint, T: bigint, cap: bigint, nOpen: bigint, R: bigint) => {
    const need = (Q * T + cap - 1n) / cap, x = need + need / 4n + nOpen + 2n; return x < R - 1n ? x : R - 1n;
  },
  /** v4 cancel (`cancelMintNat`, council r3 #1): shares a senior ticket gets back: all `s` unless the class gained, else floor(q*(S-s)/(C-q)); the rest leave the class */
  cancelMint: (s: bigint, q: bigint, S: bigint, C: bigint) => (S === 0n || (s * C) / S <= q ? s : (q * (S - s)) / (C - q)),
  /** v4 batch base (`launchQNat`, council r3 #3): min(sum of claims, live value of the pending shares of both classes) */
  launchQ: (openClaim: bigint, pS: bigint, vs: bigint, Ss: bigint, pJ: bigint, vj: bigint, Sj: bigint) => {
    const l = (Ss === 0n ? 0n : (pS * vs) / Ss) + (Sj === 0n ? 0n : (pJ * vj) / Sj); return openClaim < l ? openClaim : l;
  },
  /** v4 (`needsOwner`, council r3 #2): the ticket owner must sign unless the ticket is paid its full claim in full */
  needsOwner: (q: bigint, target: bigint, maxPay: bigint) => (target < q && q - target > q / 100000n + 2n) || (maxPay > 0n && maxPay < target),
  /** v5 (`navNat`): tranche NAV = PV value of the receipt's shares not owned by open tickets */
  nav5: (R: bigint, B: bigint, cap: bigint, T: bigint) => (T === 0n ? 0n : ((R - B) * cap) / T),
  /** v5 (`sExitVal` / `sExitClaim` / `jExitVal`): the request value at the class price, the claim a senior request takes */
  sExitVal: (s: bigint, S: bigint, nav: bigint, C: bigint) => (s * (nav < C ? nav : C)) / S,
  sExitClaim: (s: bigint, S: bigint, C: bigint) => (s * C) / S,
  jExitVal: (s: bigint, Sj: bigint, nav: bigint, C: bigint) => (s * (nav - (nav < C ? nav : C))) / Sj,
  /** v5 (`pvSharesFor`): the ticket's own PV shares for request value v at PV's live price */
  pvShares: (v: bigint, T: bigint, cap: bigint) => (v * T) / cap,
  /** PV's payout for burning x queued shares (`pvPayNat`, PV:894-905) */
  pvPay: (snap: boolean, x: bigint, T: bigint, cap: bigint, P: bigint, E: bigint) => { const live = (x * cap) / T; if (!snap) return live; const c = (x * E) / P; return live < c ? live : c; },
  /** v5 (`strangerMayPay`): anyone may pay a ticket only at PV's snapshot cap, in full, and when that cap is at least the request value `v` (claim) up to one PV share + 3 atoms */
  strangerMayPay: (snap: boolean, live: bigint, capLim: bigint, x: bigint, b: bigint, v?: bigint) =>
    snap && capLim <= live && x === b && (v === undefined || v <= capLim + (b === 0n ? 0n : v / b) + 3n),
  mint: (a: bigint, S: bigint, V: bigint) => (a * S) / V,
  exit: (s: bigint, S: bigint, V: bigint) => (s * V) / S,
  freeVal: (v: bigint, S: bigint, pend: bigint) => (S === 0n ? 0n : (v * (S - pend)) / S),
  /** PV withdrawal NAV of `shares` PV shares: floor(shares * (capital + lockedMm) / totalShares) */
  pvValue: (shares: bigint, cap: bigint, tot: bigint) => (tot === 0n ? 0n : (shares * cap) / tot),
  batchUnlock: (launch: bigint, pvDelay: bigint, wd: bigint, lastDep: bigint, lockup: bigint) => {
    const a = launch + (pvDelay > wd ? pvDelay : wd), b = lastDep + lockup, c = lastDep + 1n;
    const bc = b > c ? b : c; return a > bc ? a : bc;
  },
};
