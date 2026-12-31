/**
 * OpeningStake on the real programs: opening_stake.so beside Core, the InsuranceModule, the Launcher and the FeedRelay. The launch as the app would send it,
 * what the creator and strangers try while the market runs, winds down or has a position open, a real loss, and the way out once it is RESOLVED.
 * Signatures are checked here. OPENING_STAKE_SO: another build of the program.
 */
import path from "node:path";
import { ComputeBudgetProgram as CB, Keypair, PublicKey, TransactionInstruction } from "@solana/web3.js";
import { check, finish, withKey, alias, TOKEN, U, MKT, OURS_DIR, RC_ID, ACTIVE, WINDDOWN, RESOLVED, type Owner } from "./world.js";
import { LauncherWorld, type Launch } from "./launcherworld.js";
import * as OS from "../../client/opening-stake.js";
import * as C from "../../core2/index.js";

const E = OS.OSERR, P = 100_000_000n, STAKE = 200n * U, DELAY = 1500, SO = process.env.OPENING_STAKE_SO ?? path.join(OURS_DIR, "opening_stake.so"), os = Keypair.generate().publicKey, usd = (x: bigint) => `$${(Number(x) / 1e6).toFixed(6)}`;
const W = new LauncherWorld(), A = W.feed(1); W.oldPools = false; /* no pools here; its helper takes some of the instructions below for the controller's */ W.program(os, path.dirname(SO), path.basename(SO));
const budget = [CB.requestHeapFrame({ bytes: 131_072 }), CB.setComputeUnitLimit({ units: 1_400_000 }), CB.setComputeUnitPrice({ microLamports: 1000 })];
/** `f` with `k` as the one who pays the fee, as in the app */
const shut = (closed: number) => W.patch(W.dex, (b) => { b[7] = closed; }); // `Lock` takes a market of a closed dex only; wallets trade here, so the dex is a closed one for `Lock` alone. opening-stake-end.ts runs in a real one
const lockIn = <T>(f: () => T): T => { shut(1); try { return f(); } finally { shut(0); } };
const paidBy = <T>(k: Keypair, f: () => T): T => { const was = W.payer; W.payer = k; try { return f(); } finally { W.payer = was; } };
const status = (l: Launch) => Number(W.of(l.market.publicKey, "status")), buffer = (l: Launch) => W.of(l.market.publicKey, "buffer");

/** a market of a user, as `Lock` takes it, and what this suite makes of it afterwards */
const USERS = { maxMoveBps: 90n, imBps: 2000n, mmBps: 1000n, maxStaleness: 1500n }, TRADED = { maxMoveBps: 50n, imBps: 1000n, mmBps: 500n, maxStaleness: 600n };
function plan(stake = STAKE, move = 90n) { // 90: a market of a user, the only one that `Lock` takes
  const l = W.plan(A, 1, { ...USERS, maxMoveBps: move }), c = l.creator, market = l.market.publicKey, receipt = Keypair.generate(), tok = W.token(c.publicKey, 1000n * U), [lock] = OS.deriveLock(os, market, c.publicKey);
  const a = { market, creator: c.publicKey, pool: l.pool, receipt: receipt.publicKey, dex: W.dex, mint: W.mint, vault: W.vault, percolator: W.core, insuranceModule: W.insurance, controller: RC_ID };
  const accounts = [...W.accountIxs(l), W.createIx(receipt.publicKey, W.insurance, C.MODULE_INS_RECEIPT_SIZE, c.publicKey), OS.openLock(os, a), OS.approveLock(os, { ...a, sourceToken: tok, amount: stake })];
  const pool = C.insInitPool(W.insurance, { payer: c.publicKey, market, dex: W.dex, quoteMint: W.mint, percolatorProgram: W.core, cooldownSlots: W.pool.cooldown, withdrawDelaySlots: W.pool.delay, poolKind: 1 });
  const put = OS.lockStake(os, { ...a, sourceToken: tok, amount: stake, minShares: stake - 1000n }), shares = () => C.parseModuleInsReceipt(W.data(receipt.publicKey)).shares;
  return { l, c, a, receipt, tok, lock, accounts, pool, put, stake, shares, ask: () => OS.askStake(os, a), take: (n = shares(), to = tok, least = 1n) => OS.takeStake(os, { ...a, destToken: to, shares: n, minPayout: least }) };
}
type Plan = ReturnType<typeof plan>;
const S = (q: Plan) => [q.l.market, q.l.record, q.receipt, q.c];
/** both transactions of a launch, sent by the creator, and the oracle after it */
function launch(q = plan()) {
  W.post(A, P); const first = paidBy(q.c, () => W.must([...budget, ...q.accounts], S(q))), second = lockIn(() => paidBy(q.c, () => W.must([...budget, W.launchIx(q.l), q.pool, q.put], S(q)))); W.markets.push(q.a.market); W.setMarket(q.a.market, TRADED); // the relay takes a Pyth feed, as this suite has one, only for other markets; opening-stake-end.ts runs on a user's own
  W.set(q.l.oracleCfg.publicKey, Buffer.alloc(352), W.relay); W.must(W.oracleIx(q.l), [q.l.oracleCfg]); W.wait(1); return Object.assign(q, { first, second });
}
const locked = (q: Plan) => OS.lockedStake(os, { ...q.a, marketAccount: W.get(q.a.market), lockAccount: W.get(q.lock), receiptAccount: W.get(q.receipt.publicKey) });
/** the stake does not move: neither by the lock nor past it */
function stays(id: string, q: Plan, still = true) {
  W.refused(`${id}.ask`, q.ask(), [q.c], still ? E.locked : null); W.refused(`${id}.take`, q.take(), [q.c], still ? E.locked : null);
  const own = { ...q.a, owner: q.c.publicKey, percolatorProgram: W.core }, n = q.shares(), i = W.insurance;
  const past: [string, TransactionInstruction][] = [["ask", C.insRequestWithdraw(i, { ...own, shares: n })], ["take", C.insWithdraw(i, { ...own, destToken: q.tok, shares: n, minPayout: 1n, poolKind: 1 })], ["cancel", C.insCancelWithdraw(i, own)], ["close", C.insCloseReceipt(i, own)], ["forfeit", C.insForfeit(i, own)]];
  for (const [t, ix] of past) {
    W.refused(`${id}.past-the-lock-as-owner-${t}`, ix, [q.c], null);
    const at = ix.keys.findIndex((k) => k.pubkey.equals(q.c.publicKey)), un = withKey(ix, at, q.lock); un.keys[at].isSigner = false; W.refused(`${id}.past-the-lock-in-its-name-${t}`, un, [], null);
  }
}
const windDown = (q: Plan) => { W.wait(Number(W.of(q.a.market, "maxStaleness")) + 1); W.must(W.windDownIx(q.a.market)); }, resolve = (q: Plan) => W.must(W.resolveIx(q.a.market));

// ================================================================ the launch
const q = launch();
check("OS1.sizes", q.first.bytes <= 1232 && q.second.bytes <= 1232, `accounts ${q.first.bytes} bytes, market ${q.second.bytes} bytes of 1232`);
{ // the same market with the plain deposit of today
  const p = plan(), plain = C.insDeposit(W.insurance, { ...p.a, owner: p.c.publicKey, percolatorProgram: W.core, sourceToken: p.tok, amount: STAKE, minShares: 0n, freshReceipt: true });
  const now = paidBy(p.c, () => W.tx([...budget, W.launchIx(p.l), p.pool, plain], S(p))).bytes; console.log(`market transaction: ${now} bytes today, ${q.second.bytes} with the lock; ${q.second.cu} CU`);
}
{
  const x = OS.parseLock(W.data(q.lock)), rc = C.parseModuleInsReceipt(W.data(q.receipt.publicKey));
  check("OS1.the-lock-owns-the-receipt", rc.owner.equals(q.lock) && rc.shares === STAKE - 1000n, `${rc.shares} shares`); check("OS1.the-money-is-in-the-buffer", buffer(q.l) === STAKE && W.balance(q.tok) === 800n * U && W.conserved());
  check("OS1.the-record", x.market.equals(q.a.market) && x.creator.equals(q.c.publicKey) && x.pool.equals(q.l.pool) && x.receipt.equals(q.receipt.publicKey) && x.insuranceModule.equals(W.insurance) && x.percolator.equals(W.core) && x.controller.equals(RC_ID) && x.amount === STAKE && x.marketId === W.of(q.a.market, "marketId"));
  check("OS1.the-client-counts-it", locked(q) === STAKE); check("OS1.nothing-is-left-to-move", W.data(q.tok).readBigUInt64LE(121) === 0n, "the approval is used up");
  for (const [t, o] of [["core", { percolator: W.insurance }], ["module", { insuranceModule: W.core }], ["controller", { controller: W.core }], ["creator", { creator: W.admin.publicKey }], ["market", { market: W.dex }]] as [string, any][]) check(`OS1.the-client-refuses-another-${t}`, OS.lockedStake(os, { ...q.a, marketAccount: W.get(q.a.market), lockAccount: W.get(q.lock), receiptAccount: W.get(q.receipt.publicKey), ...o }) === 0n);
  { const m = W.get(q.a.market)!, d = Buffer.from(m.data); W.mint.toBuffer().copy(d, MKT.dex.at); check("OS1.the-client-refuses-another-dex", OS.lockedStake(os, { ...q.a, marketAccount: { owner: m.owner, data: d }, lockAccount: W.get(q.lock), receiptAccount: W.get(q.receipt.publicKey) }) === 0n, "the same address and number in another dex is another market"); }
  check("OS1.a-foreign-account-is-no-lock", OS.lockedStake(os, { ...q.a, marketAccount: W.get(q.a.market), lockAccount: { owner: W.core, data: W.data(q.lock) }, receiptAccount: W.get(q.receipt.publicKey) }) === 0n);
}

// ================================================================ while people trade
stays("OS2.active", q); W.price(q.l, P); stays("OS2.active-with-a-price", q);
W.refused("OS2.no-second-stake", q.put, [q.c, q.receipt], null); { const again = withKey(q.put, 3, Keypair.generate().publicKey), k = Keypair.generate(); again.keys[3].pubkey = k.publicKey; W.set(k.publicKey, Buffer.alloc(C.MODULE_INS_RECEIPT_SIZE), W.insurance);
  W.must(OS.approveLock(os, { ...q.a, sourceToken: q.tok, amount: STAKE }), [q.c]); W.setMarket(q.a.market, USERS); /* on the terms of the first one, so only the record stands in the way */ lockIn(() => W.refused("OS2.not-with-another-receipt", again, [q.c, k], E.usedBefore)); W.setMarket(q.a.market, TRADED); }
W.refused("OS2.open-again", OS.openLock(os, q.a), [q.c], null);
{ // what he adds later has a receipt of its own and is not locked
  const tok = W.token(q.c.publicKey, 50n * U), mine = Keypair.generate(), own = { ...q.a, receipt: mine.publicKey, owner: q.c.publicKey, percolatorProgram: W.core };
  W.set(mine.publicKey, Buffer.alloc(C.MODULE_INS_RECEIPT_SIZE), W.insurance); W.must(C.insDeposit(W.insurance, { ...own, sourceToken: tok, amount: 50n * U, minShares: 0n, freshReceipt: true }), [q.c, mine]);
  W.wait(151); W.must(C.insRequestWithdraw(W.insurance, { ...own, shares: 50n * U }), [q.c]); W.wait(DELAY); W.must(C.insWithdraw(W.insurance, { ...own, destToken: tok, shares: 50n * U, minPayout: 1n, poolKind: 1 }), [q.c]);
  check("OS2.what-he-added-later-leaves", W.balance(tok) === 50n * U && status(q.l) === ACTIVE && buffer(q.l) === STAKE);
}
{ // every instruction number, signed by him, with the accounts of his lock in every order that a handler takes
  const lists = [q.ask().keys, q.take().keys, q.put.keys, OS.openLock(os, q.a).keys, q.take().keys.slice(0, 6), [...q.take().keys, ...q.ask().keys]], was = [q.lock, q.receipt.publicKey, q.a.pool, q.a.market].map((k) => W.data(k)); let n = 0; const landed: string[] = [];
  for (let op = 0; op < 24; op++) for (const keys of lists) for (const len of [1, 9, 17, 25]) for (const fill of [1n, q.shares()]) { const d = Buffer.alloc(len); d[0] = op; for (let i = 1; i < len; i += 8) d.writeBigUInt64LE(fill, i); n++; if (W.send(new TransactionInstruction({ programId: os, keys, data: d }), [q.c, q.receipt]).ok) landed.push(`${op}/${len}`); }
  check("OS2.no-instruction-of-his-lands", landed.length === 0 && [q.lock, q.receipt.publicKey, q.a.pool, q.a.market].every((k, i) => W.data(k).equals(was[i])), `${n} sent, landed: ${landed.join(" ") || "none"}`);
}

// ================================================================ the market ends
windDown(q); check("OS3.winding-down", status(q.l) === WINDDOWN); stays("OS3.winding-down", q); resolve(q); check("OS3.resolved", status(q.l) === RESOLVED);
const eve = Keypair.generate(); W.lamports(eve.publicKey, 1_000_000_000); const eveTok = W.token(eve.publicKey, 0n);
{ // wrong accounts, one at a time, for both ways out
  const other = launch(); other.l.src = q.l.src; windDown(other); resolve(other);
  const junk = Keypair.generate().publicKey; W.set(junk, Buffer.alloc(424), W.core);
  for (const [t, ix, names] of [["ask", q.ask(), ["lock", "creator", "pool", "receipt", "market", "module"]], ["take", q.take(), ["lock", "creator", "pool", "receipt", "dex", "market", "", "mint", "vault", "token", "core", "module"]]] as [string, TransactionInstruction, string[]][]) {
    const theirs: Record<string, PublicKey> = { lock: other.lock, creator: eve.publicKey, pool: other.a.pool, receipt: other.receipt.publicKey, dex: junk, market: other.a.market, mint: junk, vault: eveTok, token: W.core, core: W.launcher, module: W.launcher };
    names.forEach((x, i) => { if (!x) return; W.refused(`OS4.${t}.another-${x}`, withKey(ix, i, theirs[x]), [q.c, eve], x === "creator" || x === "market" ? "InvalidSeeds" : x === "pool" ? E.wrongPool : x === "receipt" ? E.wrongReceipt : x === "module" ? E.wrongProgram : null); });
    { const un = withKey(ix, 1, q.c.publicKey); un.keys[1].isSigner = false; W.refused(`OS4.${t}.without-his-signature`, un, [], "MissingRequiredSignature"); }
    { const x = new TransactionInstruction({ programId: os, data: ix.data, keys: ix.keys.slice(0, -1) }); W.refused(`OS4.${t}.too-few-accounts`, x, [q.c], null); }
    { const x = new TransactionInstruction({ programId: os, data: ix.data, keys: [...ix.keys, { pubkey: junk, isSigner: false, isWritable: true }] }); W.refused(`OS4.${t}.too-many-accounts`, x, [q.c], null); }
    W.refused(`OS4.${t}.alias`, alias(ix, 2, 3), [q.c], null);
    // the same address, but not the market that was locked
    const m = W.get(q.a.market)!; W.set(q.a.market, m.data, W.launcher); W.refused(`OS4.${t}.market-of-another-program`, ix, [q.c], E.wrongProgram); W.set(q.a.market, m.data, W.core);
    const id = W.of(q.a.market, "marketId"); W.setMarket(q.a.market, { marketId: id + 1n }); W.refused(`OS4.${t}.a-later-market-at-the-address`, ix, [q.c], E.wrongMarket); W.setMarket(q.a.market, { marketId: id });
    { const was = W.data(q.a.market); W.patch(q.a.market, (b) => { W.mint.toBuffer().copy(b, MKT.dex.at); }); W.refused(`OS4.${t}.the-same-number-in-another-dex`, ix, [q.c], E.wrongMarket); W.patch(q.a.market, (b) => { was.copy(b); }); }
    for (const st of [0n, 1n, 3n, 255n]) { W.setMarket(q.a.market, { status: st }); W.refused(`OS4.${t}.status-${st}`, ix, [q.c], E.locked); } W.setMarket(q.a.market, { status: 2n });
  }
  { // a forged signature: his address in the list of signers, the signature by somebody else
    const t = W.tx([q.ask()], [q.c]).tx; t.signatures[q.c.publicKey.toBase58()] = new Uint8Array(64).fill(7); const x: any = W.svm.sendTransaction(t); check("OS4.a-forged-signature", typeof x.err === "function" && /SignatureFailure/.test(String(x.toString()) + String(x.err())), String(x.err?.() ?? "LANDED").slice(0, 60));
  }
}
{ // the way out
  const rentTo = new PublicKey(W.data(q.a.market).subarray(MKT.rentTo.at, MKT.rentTo.at + 32)); W.refused("OS5.nobody-closes-the-market-before-he-has-it", W.closeMarketIx(q.a.market, rentTo), [], null);
  const least = q.shares(); W.refused("OS5.nothing-asked-yet", q.take(), [q.c], null); W.must(q.ask(), [q.c]); check("OS5.asks-for-all", C.parseModuleInsReceipt(W.data(q.receipt.publicKey)).pendingWithdrawShares === least); check("OS5.the-client-counts-nothing-once-he-asked", locked(q) === 0n); W.refused("OS5.more-than-there-is", q.take(least + 1n), [q.c], null); W.refused("OS5.not-at-once", q.take(), [q.c], null); W.wait(DELAY - 1); W.refused("OS5.not-one-slot-early", q.take(), [q.c], null); W.wait(1);
  W.refused("OS5.not-less-than-he-accepts", q.take(least, q.tok, STAKE), [q.c], null); const had = W.balance(q.tok); W.must(q.take(least / 2n), [q.c]); W.must(q.take(), [q.c]); const got = W.balance(q.tok) - had;
  check("OS5.he-has-it-back", got === STAKE - 1000n && q.shares() === 0n && W.conserved(), usd(got)); W.refused("OS5.not-twice", q.take(1n), [q.c], null); check("OS5.the-client-counts-nothing-then", locked(q) === 0n);
}

// ================================================================ a real loss, and a position that stays open
{
  const x = launch(); W.price(x.l, P); const a = W.owner(1_150n * U), b = W.owner(20_000n * U); W.trade(x.a.market, a, b, 100n * U); const before = buffer(x.l); let px = P, n = 0;
  const out = (o: Owner) => W.send(W.ix([12], [{ pubkey: W.dex, isSigner: false, isWritable: false }, ...[o.pfl, ...W.marketsOf(o.pfl)].map((k) => ({ pubkey: k, isSigner: false, isWritable: true }))]));
  while (buffer(x.l) === before && n++ < 400) { px = (px * 9_960n) / 10_000n; W.wait(1); W.price(x.l, px); if (n > 30) { W.send(W.refreshIx(a)); out(a); } }
  const left = buffer(x.l); check("OS6.the-locked-money-pays-a-loss", left < before && left > 0n, `price ${usd(px)}, buffer ${usd(before)} -> ${usd(left)}`); stays("OS6.after-the-loss", x);
  windDown(x); W.refused("OS6.not-resolved-with-a-position-open", W.resolveIx(x.a.market), [], null); stays("OS6.a-position-is-open", x);
  for (const o of [a, b]) if (W.leg(o.pfl, x.a.market) >= 0) { W.send(W.refreshIx(o)); W.send(W.clearIx(x.a.market, o.pfl)); }
  resolve(x); const rest = buffer(x.l), had = W.balance(x.tok); W.must(x.ask(), [x.c]); W.wait(DELAY); W.must(x.take(), [x.c]); const got = W.balance(x.tok) - had;
  check("OS6.he-gets-what-is-left", got > 0n && got <= rest && rest - got < 1_000n && rest === left && W.conserved(), `${usd(got)} of ${usd(rest)}`);
}

// ================================================================ who can make a lock, and when
{
  W.post(A, P); const x = plan(), open = OS.openLock(os, x.a);
  { const un = withKey(open, 1, x.c.publicKey); un.keys[1].isSigner = false; W.refused("OS7.nobody-opens-it-for-him", un, [], "MissingRequiredSignature"); } W.refused("OS7.not-at-another-address", withKey(open, 0, Keypair.generate().publicKey), [x.c], null); W.refused("OS7.not-with-his-name-and-another-market", withKey(open, 2, W.dex), [x.c], null);
  W.lamports(x.lock, 5_000_000); paidBy(x.c, () => W.must(x.accounts, S(x))); check("OS7.lamports-sent-ahead-do-not-block-it", W.get(x.lock)!.owner.equals(os), "a stranger had put 0.005 SOL there");
  W.refused("OS7.no-stake-without-a-market", x.put, [x.c, x.receipt], null); check("OS7.an-open-lock-counts-nothing", locked(x) === 0n);
  const y = { ...x.a, creator: eve.publicKey, receipt: Keypair.generate() }; W.must(OS.openLock(os, { ...y }), [eve]); // somebody else, also before the market is there
  { const un = withKey(x.put, 1, x.c.publicKey); un.keys[1].isSigner = false; W.must([W.launchIx(x.l), x.pool], S(x)); W.markets.push(x.a.market); W.refused("OS7.only-he-locks", un, [x.receipt], "MissingRequiredSignature"); }
  { const late = Keypair.generate(); W.lamports(late.publicKey, 1_000_000_000); W.refused("OS7.no-lock-for-a-market-that-is-there", OS.openLock(os, { ...x.a, creator: late.publicKey }), [late], E.tooLate); }
  W.refused("OS7.not-in-an-open-dex", x.put, [x.c, x.receipt], E.notUsers); shut(1);
  W.setMarket(x.a.market, { maxMoveBps: 50n }); W.refused("OS7.not-on-a-market-without-a-notice", x.put, [x.c, x.receipt], E.notUsers); W.setMarket(x.a.market, { maxMoveBps: 90n });
  const bad = (id: string, i: number, k: PublicKey, code: any, s: Keypair[] = [x.c, x.receipt]) => W.refused(`OS7.${id}`, withKey(x.put, i, k), s, code);
  bad("not-somebody-elses-lock", 0, q.lock, null); bad("not-the-pool-of-another-market", 2, q.a.pool, null); { const k = Keypair.generate().publicKey; W.set(k, W.data(W.dex), W.core); bad("not-another-dex", 4, k, E.wrongMarket); } bad("not-another-core", 10, W.launcher, null); bad("not-another-module", 11, W.launcher, null); bad("not-itself-as-the-module", 11, os, null);
  { const z = Buffer.from(x.put.data); z.writeBigUInt64LE(0n, 1); W.refused("OS7.not-nothing", new TransactionInstruction({ ...x.put, data: z }), [x.c, x.receipt], null); } { const z = Buffer.from(x.put.data); z.writeBigUInt64LE(STAKE + 1n, 1); W.refused("OS7.not-more-than-approved", new TransactionInstruction({ ...x.put, data: z }), [x.c, x.receipt], null); }
  { // a pool of the market for its insurance, kind 0: not the buffer
    const [ins] = C.deriveInsPool(W.insurance, x.a.market, 150n, 1500n, 0), p = Buffer.from(W.data(x.a.pool)); p[5] = 0; W.set(ins, p, W.insurance); const m = W.data(x.a.market).subarray(MKT.bufferAuth.at, MKT.bufferAuth.at + 32); W.patch(x.a.market, (b) => { ins.toBuffer().copy(b, MKT.bufferAuth.at); });
    bad("not-an-insurance-pool", 2, ins, E.wrongPool); W.patch(x.a.market, (b) => { Buffer.from(m).copy(b, MKT.bufferAuth.at); }); }
  { const p = PublicKey.findProgramAddressSync([Buffer.from("bufp"), x.a.market.toBuffer(), Buffer.alloc(16)], W.insurance)[0]; W.set(p, W.data(x.a.pool), W.insurance); bad("not-a-pool-that-the-market-does-not-name", 2, p, E.wrongPool); }
  // the pool that the market names, but made for another market or another Core
  for (const [id, at, code] of [["another-market", 88, E.wrongPool], ["another-core", 24, E.wrongProgram]] as const) { const was = W.data(x.a.pool), p = Buffer.from(was); W.dex.toBuffer().copy(p, at); W.set(x.a.pool, p, W.insurance); W.refused(`OS7.not-a-pool-made-for-${id}`, x.put, [x.c, x.receipt], code); W.set(x.a.pool, was, W.insurance); }
  check("OS7.then-it-locks", W.send(x.put, [x.c, x.receipt]).ok && locked(x) === STAKE);
  // somebody else locks money in the same market: his own lock, and the creator's is not touched
  const tok = W.token(eve.publicKey, 10n * U), was = W.data(x.lock); W.set(y.receipt.publicKey, Buffer.alloc(C.MODULE_INS_RECEIPT_SIZE), W.insurance); const ya = { ...y, receipt: y.receipt.publicKey };
  W.must([OS.approveLock(os, { ...ya, sourceToken: tok, amount: 10n * U }), OS.lockStake(os, { ...ya, sourceToken: tok, amount: 10n * U, minShares: 0n })], [eve, y.receipt]); check("OS7.a-stranger-has-his-own", W.data(x.lock).equals(was) && locked(x) === STAKE); shut(0);
}
// ================================================================ a launch that stops half way
{
  const x = plan(); paidBy(x.c, () => W.must(x.accounts, S(x))); // the second transaction never came: nothing is in the lock, and he takes his approval back himself
  check("OS8.no-market-no-stake", locked(x) === 0n && W.balance(x.tok) === 1000n * U); W.must(new TransactionInstruction({ programId: TOKEN, data: Buffer.from([5]), keys: [{ pubkey: x.tok, isSigner: false, isWritable: true }, { pubkey: x.c.publicKey, isSigner: true, isWritable: false }] }), [x.c]); check("OS8.the-approval-is-gone", W.data(x.tok).readUInt32LE(72) === 0);
  // a market that nobody ever opened: no oracle, no price, no pool of the creator
  const y = plan(); paidBy(y.c, () => { W.must([...budget, ...y.accounts], S(y)); lockIn(() => W.must([...budget, W.launchIx(y.l), y.pool, y.put], S(y))); }); W.markets.push(y.a.market); W.refused("OS8.never-opened.not-at-once", y.ask(), [y.c], E.locked);
  windDown(y); W.refused("OS8.never-opened.not-while-it-winds-down", y.ask(), [y.c], E.locked); resolve(y); const had = W.balance(y.tok); W.must(y.ask(), [y.c]); W.wait(DELAY); W.must(y.take(), [y.c]); check("OS8.never-opened.he-has-it-back", W.balance(y.tok) - had === STAKE - 1000n, usd(W.balance(y.tok) - had));
}
{ // a wallet that adds instructions of its own has no room beside the stake: then the stake goes in a transaction of its own, after the market
  const x = plan(), t = (ixs: TransactionInstruction[]) => paidBy(x.c, () => W.must([...budget, ...ixs], S(x))); t(x.accounts); const m = t([W.launchIx(x.l), x.pool]), d = lockIn(() => t([x.put])); W.markets.push(x.a.market);
  check("OS8.the-stake-in-a-transaction-of-its-own", locked(x) === STAKE, `free bytes: accounts ${1232 - q.first.bytes}; market with the stake ${1232 - q.second.bytes}; market alone ${1232 - m.bytes}, the stake alone ${1232 - d.bytes}`);
}
check("OS.vault-holds-what-the-records-say", W.conserved());
finish("openingstake");
