/**
 * The end of a market (docs/market-end.md), on the real programs: the stakers' part of the fees waits with the Launcher (END.1), a staker leaves with
 * the buffer part and their part of it in one call (END.2 to END.4), the order of the steps (END.5, END.6), fees that become free late (END.7),
 * shares that are worth nothing in the buffer (END.8), strangers and wrong accounts (END.9), a config made before (END.10), somebody who leaves
 * by the pool alone (END.11), the split with a liquidity part (END.12), asking again after the end (END.13) and one account that keeps (END.14).
 * PIN_CORE=1: CORE_DIR holds Core and InsuranceModule of Toly's tree without changes of ours, which take no payment into the buffer of a resolved market.
 */
import { Keypair, PublicKey, TransactionInstruction } from "@solana/web3.js";
import { LauncherWorld, type Launch } from "./launcherworld.js";
import { TOKEN, U, WINDDOWN, RESOLVED, check, finish, type Owner } from "./world.js";
import * as LC from "../../client/launcher.js";
import * as C from "../../core2/index.js";

const PIN = process.env.PIN_CORE === "1", P = 100n * U, DEAD = 1_000n, PAY_FIRST = 1137, NOT_ENDED = 1138;
const usd = (x: bigint) => `$${(Number(x) / 1e6).toFixed(6)}`, part = (f: bigint, bps: bigint) => (f * bps) / 10_000n;
const guard = (id: string, f: () => void) => { try { f(); } catch (e) { check(`${id}.runs-to-the-end`, false, String((e as Error).message).split("\n")[0]); } };
type Staker = ReturnType<LauncherWorld["stake"]>;
type Case = { W: LauncherWorld; l: Launch; M: PublicKey; t: ReturnType<LauncherWorld["payees"]>; s: Staker[]; long: Owner; short: Owner };

/** a running market with these stakes and trades that left fees in it; `open`: the traders keep their positions */
function start(stakes: bigint[] = [1_000n * U], o: { open?: boolean; setup?: (W: LauncherWorld) => void } = {}): Case {
  const W = new LauncherWorld(); o.setup?.(W);
  const l = W.live(W.feed(0x72, P), 1, { imBps: 2000n, mmBps: 1500n, liqFeeBps: 0n, tradeFeeBps: 50n, maxMoveBps: 100n, maxOi: 10_000n * U, maxStaleness: 1500n, minMm: 1000n }), M = l.market.publicKey;
  const s = stakes.map((a) => W.stake(l, a)), long = W.owner(5_000n * U), short = W.owner(5_000n * U);
  W.trade(M, long, short, 20n * U); if (!o.open) W.trade(M, short, long, 20n * U);
  return { W, l, M, t: W.payees(l), s, long, short };
}
/** the price stops, the market winds down, every position is cleared, and it is resolved */
function end({ W, M, long, short }: Case) {
  if (W.of(M, "status") !== BigInt(WINDDOWN)) { W.wait(Number(W.of(M, "maxStaleness")) + 1); W.must(W.windDownIx(M)); }
  for (const o of [long, short]) if (W.leg(o.pfl, M) >= 0) { W.refresh(o); W.must(W.clearIx(M, o.pfl)); }
  W.must(W.resolveIx(M));
}
const distribute = ({ W, l, t }: Case) => W.distributeIx(l, t);
const pool = ({ W, l }: Case) => C.parseInsPool(W.data(l.pool)).totalShares;
const kept = ({ W, l }: Case) => W.rec(l).kept;
/** the account that holds the kept part; before the first payout that keeps, the one that `distribute` names */
const keptAt = ({ W, l, t }: Case) => (W.rec(l).kept === 0n ? t.transit : W.rec(l).keptAt);
/** the kept part is there in money */
const covered = (c: Case) => c.W.balance(keptAt(c)) === kept(c);
const fees = ({ W, M }: Case) => W.of(M, "rewardAccrued");
const buffer = ({ W, M }: Case) => W.of(M, "buffer");
function leaveIx(c: Case, s: Staker, shares = s.shares(), o: Partial<Parameters<typeof LC.leave>[1]> = {}): TransactionInstruction {
  const { W, l, M } = c;
  return LC.leave(W.launcher, { cfg: W.lcfg.publicKey, record: l.record.publicKey, percolator: W.core, dex: W.dex, market: M, splitPda: l.split, mint: W.mint, dexVault: W.vault, tokenProgram: TOKEN,
    insuranceModule: W.insurance, bufPool: l.pool, receipt: s.receipt.publicKey, owner: s.k.publicKey, dest: s.tok, keptAt: keptAt(c), shares, least: shares === 0n ? 0n : 1n, ...o });
}
/** all who ask have asked, and the pool's waiting time is over */
function ask({ W }: Case, ...who: Staker[]) { W.wait(151); for (const s of who) W.must(s.ask(s.shares()), [s.k]); W.wait(1501); }
/** what arrives at the staker by `Leave` */
function leave(c: Case, s: Staker, shares = s.shares(), front: TransactionInstruction[] = []): bigint {
  const had = c.W.balance(s.tok); c.W.must([...front, leaveIx(c, s, shares)], [s.k]); return c.W.balance(s.tok) - had;
}
const signers = (s: Staker) => [s.k];

// ================================================================ END.1: after the end the stakers' part waits with the Launcher
guard("END.1", () => {
  const c = start(); end(c); const { W, l, M, t } = c, f = fees(c), b = buffer(c), had = [W.balance(t.protocol), W.balance(t.creator)];
  const r = W.send(distribute(c)); check("END.1.the-payout-lands-after-the-end", r.ok, `${r.code}; fees ${usd(f)}`);
  if (!r.ok) return;
  const p = part(f, W.bps.protocol), k = part(f, W.bps.buffer);
  check("END.1.the-buffer-is-not-paid-into", buffer(c) === b, `${usd(b)} -> ${usd(buffer(c))}`);
  check("END.1.the-stakers-part-is-kept-and-counted", f > 0n && kept(c) === k - 1n && covered(c) && W.rec(l).keptAt.equals(t.transit) && W.rec(l).cumBuffer === k, `held ${usd(W.balance(t.transit))}, counted ${usd(kept(c))}, want ${usd(k - 1n)}`);
  check("END.1.one-unit-stays-in-the-market", fees(c) === 1n, `${fees(c)}`);
  check("END.1.the-other-parts-are-paid-as-before", W.balance(t.protocol) - had[0] === p && W.balance(t.creator) - had[1] === f - p - k && W.conserved() && W.of(M, "status") === BigInt(RESOLVED), `${usd(W.balance(t.protocol) - had[0])}, ${usd(W.balance(t.creator) - had[1])}`);
});

// ================================================================ END.2: one call, both parts
guard("END.2", () => {
  const c = start(); end(c); c.W.must(distribute(c)); const [a] = c.s; ask(c, a);
  const n = a.shares(), total = pool(c), k = kept(c), b = buffer(c), got = leave(c, a), want = (n * b) / total + (n * k) / total;
  check("END.2.the-staker-gets-the-buffer-part-and-the-counted-part", got === want && (n * k) / total > 0n, `${usd(got)}, want ${usd(want)} (of it fees ${usd((n * k) / total)})`);
  check("END.2.the-books-follow", a.shares() === 0n && pool(c) === DEAD && kept(c) === k - (n * k) / total && covered(c) && fees(c) === 1n && c.W.conserved(), `counted ${kept(c)}, market ${fees(c)}`);
  c.W.refused("END.2.nothing-twice", [leaveIx(c, a, n)], signers(a), null);
});

// ================================================================ END.3: who goes first does not matter
guard("END.3", () => {
  const got: bigint[][] = [];
  for (const order of [[0, 1], [1, 0]]) {
    const c = start([1_000n * U, 3_000n * U]); end(c); c.W.must(distribute(c)); ask(c, ...c.s); const out = [0n, 0n];
    for (const i of order) { const total = pool(c), k = kept(c); out[i] = leave(c, c.s[i]); check(`END.3.the-part-per-share-of-those-who-stay-never-falls-${order.join("")}-${i}`, kept(c) * total >= k * pool(c), `${kept(c)}/${pool(c)} after ${k}/${total}`); }
    got.push(out); check(`END.3.all-out-${order.join("")}`, pool(c) === DEAD && c.W.conserved() && covered(c) && kept(c) > 0n, `${usd(out[0])}, ${usd(out[1])}, ${usd(kept(c))} counted for the locked shares`);
  }
  check("END.3.either-order-gives-the-same", got[0].every((x, i) => x - got[1][i] <= 2n && got[1][i] - x <= 2n), got.map((o) => o.map(usd).join(" ")).join(" | "));
});

// ================================================================ END.4: many small steps give no more than one
guard("END.4", () => {
  const c = start(); end(c); c.W.must(distribute(c)); const [a] = c.s; ask(c, a);
  const n = a.shares(), total = pool(c), whole = (n * buffer(c)) / total + (n * kept(c)) / total; let sum = 0n, steps = 0n;
  for (let left = n; left > 0n; left = a.shares(), steps++) sum += leave(c, a, left > n / 40n ? n / 40n : left);
  check("END.4.never-more-than-at-once", sum <= whole && sum >= whole - 2n * steps && c.W.conserved(), `${usd(sum)} in ${steps} steps, ${usd(whole)} at once`);
});

// ================================================================ END.5: the payout first
guard("END.5", () => {
  const c = start(); const [a] = c.s; ask(c, a); c.W.refused("END.5.no-leave-while-the-market-runs", [leaveIx(c, a)], signers(a), NOT_ENDED);
  end(c); c.W.refused("END.5.no-leave-past-fees-that-are-not-split", [leaveIx(c, a)], signers(a), PAY_FIRST);
  const f = fees(c), n = a.shares(), total = pool(c), want = (n * buffer(c)) / total + (n * (part(f, c.W.bps.buffer) - 1n)) / total, got = leave(c, a, n, [distribute(c)]);
  check("END.5.payout-and-leave-in-one-transaction", got === want && c.W.conserved(), `${usd(got)}, want ${usd(want)}`);
});

// ================================================================ END.6: what is counted is not split again
guard("END.6", () => {
  const c = start(); end(c); c.W.must(distribute(c)); const k = kept(c), f = fees(c);
  for (let i = 0; i < 50; i++) { const r = c.W.send(distribute(c)); if (r.ok || r.code !== 909) { check("END.6.nothing-new-is-nothing-to-split", false, `press ${i}: ${r.code}`); return; } }
  check("END.6.fifty-more-payouts-move-nothing", kept(c) === k && fees(c) === f && covered(c) && c.W.rec(c.l).distributions === 1n && c.W.conserved(), `counted ${usd(kept(c))}`);
});

// ================================================================ END.7: fees that become free late
guard("END.7", () => {
  const c = start([1_000n * U, 1_000n * U], { open: true }), { W, l, M, long } = c, [a, b] = c.s;
  for (let i = 0; i < 20 && W.of(M, "markPrice") < 105n * U; i++) { W.wait(2); W.price(l, 105n * U); }
  W.wait(Number(W.of(M, "maxStaleness")) + 1); W.must(W.windDownIx(M)); W.donate(8, M, 100n * U); end(c); W.must(distribute(c)); ask(c, a, b);
  const n = a.shares(), total = pool(c), k = kept(c), wantA = (n * buffer(c)) / total + (n * k) / total, gotA = leave(c, a);
  check("END.7.the-first-gets-their-part-of-what-is-there", gotA === wantA && kept(c) === k - (n * k) / total, `${usd(gotA)}, want ${usd(wantA)}`);
  W.must(W.claimIx(M, long.pfl)); const late = fees(c) - 1n; check("END.7.the-last-claim-frees-fees", late >= 100n * U, usd(late));
  W.refused("END.7.no-leave-past-them", [leaveIx(c, b)], signers(b), PAY_FIRST);
  W.refused("END.7.the-kept-part-stays-in-one-account", [W.distributeIx(l, { ...c.t, transit: W.token(l.split, 0n) })], [], 908);
  const before = kept(c), t2 = pool(c), m = b.shares(), buf = buffer(c); const gotB = leave(c, b, m, [distribute(c)]), want = (m * buf) / t2 + (m * (before + part(late, W.bps.buffer))) / t2;
  check("END.7.they-go-to-those-who-still-have-shares", gotB === want && gotB > gotA && W.conserved(), `${usd(gotB)}, want ${usd(want)}; the first had ${usd(gotA)}`);
});

// ================================================================ END.8: shares worth nothing in the buffer still have their part
guard("END.8", () => {
  const W = new LauncherWorld(), l = W.live(W.feed(0x71, P), 1, { imBps: 2000n, mmBps: 1500n, liqFeeBps: 0n, tradeFeeBps: 100n, maxMoveBps: 100n, maxOi: 10_000n * U, maxStaleness: 1500n, minMm: 1000n }), M = l.market.publicKey;
  const alice = W.stake(l, 1_000n * U), long = W.owner(5_000n * U), short = W.owner(1_050n * U); W.trade(M, long, short, 50n * U);
  const c: Case = { W, l, M, t: W.payees(l), s: [alice], long, short };
  { const d = start(); end(d); d.W.must(distribute(d)); const [x] = d.s; d.W.refused("END.8.shares-that-are-worth-something-are-not-given-up", [leaveIx(d, x, 0n)], signers(x), 516); }
  for (let i = 0; i < 60 && W.of(M, "markPrice") < 150n * U; i++) { W.wait(2); W.price(l, 150n * U); }
  W.must(C.liquidatePortfolio(W.core, { dex: W.dex, portfolio: short.pfl, markets: [M] }));
  if (buffer(c) !== 0n) throw new Error(`the buffer is not used up: ${buffer(c)}`);
  end(c); W.must(distribute(c)); const n = alice.shares(), total = pool(c), k = kept(c), got = leave(c, alice, 0n);
  check("END.8.the-part-of-the-fees-comes-out-of-an-empty-buffer", got === (n * k) / total && got > 0n && alice.shares() === 0n && fees(c) === 1n && covered(c) && W.conserved(), `${usd(got)} of ${usd(k)}`);
  // Nothing but the one unit holds the market: without it Core would close it, and who has not left yet could not.
  W.send(W.claimIx(M, long.pfl)); W.send(distribute(c));
  const held = ["activeLegs", "totalPosPnl", "realizedPool", "insurance", "buffer", "rewardAccrued"].map((x) => W.of(M, x));
  check("END.8.nothing-else-holds-the-market", held.join() === "0,0,0,0,0,1", held.join());
  W.refused("END.8.the-market-is-not-closed-while-something-is-kept", [W.closeMarketIx(M, l.creator.publicKey)], [], 119);
});

// ================================================================ END.9: strangers, wrong accounts, no new stake
guard("END.9", () => {
  const c = start(), d = start(); end(c); c.W.must(distribute(c)); const { W } = c, [a] = c.s; ask(c, a);
  const eve = W.staker(c.l, 1_000n * U); W.refused("END.9.no-stake-after-the-end", [eve.new_, eve.put()], [eve.receipt, eve.k], 101);
  W.refused("END.9.not-somebody-elses-stake", [leaveIx(c, a, a.shares(), { owner: eve.k.publicKey, dest: eve.tok })], [eve.k], null);
  W.refused("END.9.the-buffer-pool-of-this-market", [leaveIx(c, a, a.shares(), { bufPool: d.l.pool })], signers(a), 911);
  W.refused("END.9.the-configs-pool-program", [leaveIx(c, a, a.shares(), { insuranceModule: W.adapter })], signers(a), 900);
  W.refused("END.9.to-the-owners-own-account", [leaveIx(c, a, a.shares(), { dest: eve.tok })], signers(a), 908);
  W.refused("END.9.out-of-the-account-that-keeps", [leaveIx(c, a, a.shares(), { keptAt: d.t.transit })], signers(a), 908);
  W.refused("END.9.not-out-of-another-account-of-this-market", [leaveIx(c, a, a.shares(), { keptAt: W.token(c.l.split, 1_000n * U) })], signers(a), 908);
  W.refused("END.9.not-more-shares-than-they-have", [leaveIx(c, a, a.shares() + 1n)], signers(a), null);
  check("END.9.still-all-there", a.shares() > 0n && c.W.conserved());
});

// ================================================================ END.10: a config made before works as before
guard("END.10", () => {
  const c = start(); const { W } = c; check("END.10.a-config-made-now-keeps", LC.parseLauncherCfg(W.data(W.lcfg.publicKey)).keepsAtEnd === 1, `${W.data(W.lcfg.publicKey)[448]}`);
  W.patch(W.lcfg.publicKey, (x) => { x[448] = 0; }); end(c); const f = fees(c), b = buffer(c), r = W.send(distribute(c));
  if (PIN) check("END.10.as-before-this-core-refuses-its-payout", !r.ok && r.code === 101, `${r.code}`);
  else check("END.10.as-before-the-buffer-is-paid-into", r.ok && buffer(c) === b + part(f, W.bps.buffer) && fees(c) === 0n && kept(c) === 0n && W.conserved(), `${r.code}; buffer ${usd(buffer(c) - b)}`);
});

// ================================================================ END.11: somebody who leaves by the pool alone
guard("END.11", () => {
  const c = start([1_000n * U, 1_000n * U]); end(c); c.W.must(distribute(c)); const [a, b] = c.s; ask(c, a, b);
  const k = kept(c), had = c.W.balance(a.tok), want = (a.shares() * buffer(c)) / pool(c); c.W.must(a.take(a.shares()), [a.k]);
  check("END.11.the-pool-alone-pays-the-buffer-part-only", c.W.balance(a.tok) - had === want && kept(c) === k, usd(c.W.balance(a.tok) - had));
  const n = b.shares(), total = pool(c), buf = buffer(c), got = leave(c, b);
  check("END.11.what-was-left-raises-the-others", got === (n * buf) / total + (n * k) / total && got > want && c.W.conserved(), `${usd(got)}`);
});

// ================================================================ END.12: the split with a liquidity part, no creator's pool
guard("END.12", () => {
  const c = start([1_000n * U], { setup: (W) => W.fourParts(W.relay) }); end(c); const { W, t } = c, f = fees(c), had = [W.balance(t.protocol), W.balance(t.creator)];
  W.must(distribute(c)); const p = part(f, LC.FEE_SPLIT.protocolBps), k = part(f, LC.FEE_SPLIT.bufferBps);
  check("END.12.four-parts", kept(c) === k - 1n && covered(c) && fees(c) === 1n && W.balance(t.protocol) - had[0] === p && W.balance(t.creator) - had[1] === f - p - k && W.conserved(), `counted ${usd(kept(c))}`);
});

// ================================================================ END.13: asked before the fees went in, the market ends, ask again
guard("END.13", () => {
  const c = start(), { W, M } = c, [a] = c.s; W.wait(151); W.must(a.ask(a.shares()), [a.k]); const cap = (a.shares() * buffer(c)) / pool(c);
  const b0 = buffer(c); W.must(distribute(c)); check("END.13.fees-go-into-the-buffer-of-a-running-market", buffer(c) > b0 && kept(c) === 0n, usd(buffer(c) - b0));
  end(c); const now = (a.shares() * buffer(c)) / pool(c);
  W.must([C.insCancelWithdraw(W.insurance, { receipt: a.receipt.publicKey, owner: a.k.publicKey }), a.ask(a.shares())], [a.k]); W.wait(1501);
  const had = W.balance(a.tok); W.must(a.take(a.shares()), [a.k]);
  check("END.13.asked-again-after-the-end-gets-the-whole-buffer-part", W.balance(a.tok) - had === now && now > cap && W.conserved() && W.get(M) !== null, `${usd(W.balance(a.tok) - had)}; the first request was for ${usd(cap)}`);
});

// ================================================================ END.14: whoever is first names the account, and nothing else changes
guard("END.14", () => {
  const c = start(); end(c); const { W, l } = c, [a] = c.s, other = { ...c.t, transit: W.token(l.split, 0n) };
  W.must(W.distributeIx(l, other)); check("END.14.another-account-of-the-split-address-holds-it", W.rec(l).keptAt.equals(other.transit) && covered(c) && kept(c) > 0n, usd(kept(c)));
  ask(c, a); const n = a.shares(), total = pool(c), want = (n * buffer(c)) / total + (n * kept(c)) / total, got = leave(c, a);
  check("END.14.and-pays-the-same", got === want && covered(c) && W.conserved(), `${usd(got)}, want ${usd(want)}`);
});

finish(PIN ? "marketend (Toly's Core)" : "marketend");
