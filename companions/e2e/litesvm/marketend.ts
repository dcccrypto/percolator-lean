/**
 * The end of a market (docs/market-end.md), on the real programs: the stakers' part of the fees waits with the Launcher (END.1), a staker leaves with
 * the buffer part and their part of it in one call (END.2 to END.4), the order of the steps (END.5, END.6), fees that become free late (END.7),
 * shares that are worth nothing in the buffer (END.8), strangers and wrong accounts (END.9), a config that did not ask to keep (END.10), somebody
 * who leaves by the pool alone (END.11), the split with a liquidity part (END.12), asking again after the end (END.13), one account that keeps
 * (END.14), gifts into a used-up buffer (END.15), random stakes, gifts, fees and orders (END.16), a market of a config that keeps is
 * never closed (END.17), who did not ask to keep (END.18), guards (END.19), the setup instruction (END.20), a market that can still be closed
 * (END.21), a withdrawal by the pool alone that must not land after the end (END.22) and leaving while nothing is kept (END.23).
 * PIN_CORE=1: CORE_DIR holds Core and InsuranceModule of Toly's tree without changes of ours, which take no payment into the buffer of a resolved market.
 */
import { Keypair, PublicKey, TransactionInstruction } from "@solana/web3.js";
import { LauncherWorld, type Launch } from "./launcherworld.js";
import { MKT, TOKEN, U, WINDDOWN, RESOLVED, check, finish, key, type Owner } from "./world.js";
import * as LC from "../../client/launcher.js";
import * as C from "../../core2/index.js";

const CLOCK = new PublicKey("SysvarC1ock11111111111111111111111111111111");
const PIN = process.env.PIN_CORE === "1", P = 100n * U, DEAD = 1_000n, PAY_FIRST = 1137, NOT_ENDED = 1138, NOT_ASKED = 1139;
const usd = (x: bigint) => `$${(Number(x) / 1e6).toFixed(6)}`, part = (f: bigint, bps: bigint) => (f * bps) / 10_000n;
const guard = (id: string, f: () => void) => { try { f(); } catch (e) { check(`${id}.runs-to-the-end`, false, String((e as Error).message).split("\n")[0]); } };
type Staker = ReturnType<LauncherWorld["stake"]>;
type Case = { W: LauncherWorld; l: Launch; M: PublicKey; t: ReturnType<LauncherWorld["payees"]>; s: Staker[]; long: Owner; short: Owner };

/** a config that keeps the stakers' part after the end; without `bps` the split has no liquidity part */
const keeping = (W: LauncherWorld, bps = 0n) => W.fourParts(W.relay, { keepsAtEnd: true, liquidity: { bps, riskController: W.relay } });
/** a running market with these stakes and trades that left fees in it, of a config that keeps; `open`: the traders keep their positions */
function start(stakes: bigint[] = [1_000n * U], o: { open?: boolean; setup?: (W: LauncherWorld) => void } = {}): Case {
  const W = new LauncherWorld(); (o.setup ?? keeping)(W);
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
  check("END.1.the-stakers-part-is-kept-and-counted", f > 0n && kept(c) === k && covered(c) && W.rec(l).keptAt.equals(t.transit) && W.rec(l).cumBuffer === k, `held ${usd(W.balance(t.transit))}, counted ${usd(kept(c))}, want ${usd(k)}`);
  check("END.1.nothing-stays-in-the-market", fees(c) === 0n, `${fees(c)}`);
  check("END.1.the-other-parts-are-paid-as-before", W.balance(t.protocol) - had[0] === p && W.balance(t.creator) - had[1] === f - p - k && W.conserved() && W.of(M, "status") === BigInt(RESOLVED), `${usd(W.balance(t.protocol) - had[0])}, ${usd(W.balance(t.creator) - had[1])}`);
});

// ================================================================ END.2: one call, both parts
guard("END.2", () => {
  const c = start(); end(c); c.W.must(distribute(c)); const [a] = c.s; ask(c, a);
  const n = a.shares(), total = pool(c), k = kept(c), b = buffer(c), got = leave(c, a), want = (n * b) / total + (n * k) / total;
  check("END.2.the-staker-gets-the-buffer-part-and-the-counted-part", got === want && (n * k) / total > 0n, `${usd(got)}, want ${usd(want)} (of it fees ${usd((n * k) / total)})`);
  check("END.2.the-books-follow", a.shares() === 0n && pool(c) === DEAD && kept(c) === k - (n * k) / total && covered(c) && fees(c) === 0n && c.W.conserved(), `counted ${kept(c)}, market ${fees(c)}`);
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
  const f = fees(c), n = a.shares(), total = pool(c), want = (n * buffer(c)) / total + (n * part(f, c.W.bps.buffer)) / total, got = leave(c, a, n, [distribute(c)]);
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
  W.must(W.claimIx(M, long.pfl)); const late = fees(c); check("END.7.the-last-claim-frees-fees", late >= 100n * U, usd(late));
  W.refused("END.7.no-leave-past-them", [leaveIx(c, b)], signers(b), PAY_FIRST);
  W.refused("END.7.the-kept-part-stays-in-one-account", [W.distributeIx(l, { ...c.t, transit: W.token(l.split, 0n) })], [], 908);
  const before = kept(c), t2 = pool(c), m = b.shares(), buf = buffer(c); const gotB = leave(c, b, m, [distribute(c)]), want = (m * buf) / t2 + (m * (before + part(late, W.bps.buffer))) / t2;
  check("END.7.they-go-to-those-who-still-have-shares", gotB === want && gotB > gotA && W.conserved(), `${usd(gotB)}, want ${usd(want)}; the first had ${usd(gotA)}`);
});

// ================================================================ END.8: shares worth nothing in the buffer still have their part
/** one staker whose whole buffer went to a trader's debt; the market still runs */
function usedUp(): Case {
  const W = new LauncherWorld(); keeping(W); const l = W.live(W.feed(0x71, P), 1, { imBps: 2000n, mmBps: 1500n, liqFeeBps: 0n, tradeFeeBps: 100n, maxMoveBps: 100n, maxOi: 10_000n * U, maxStaleness: 1500n, minMm: 1000n }), M = l.market.publicKey;
  const alice = W.stake(l, 1_000n * U), long = W.owner(5_000n * U), short = W.owner(1_050n * U); W.trade(M, long, short, 50n * U);
  const c: Case = { W, l, M, t: W.payees(l), s: [alice], long, short };
  for (let i = 0; i < 60 && W.of(M, "markPrice") < 150n * U; i++) { W.wait(2); W.price(l, 150n * U); }
  W.must(C.liquidatePortfolio(W.core, { dex: W.dex, portfolio: short.pfl, markets: [M] }));
  if (buffer(c) !== 0n) throw new Error(`the buffer is not used up: ${buffer(c)}`);
  return c;
}
guard("END.8", () => {
  { const d = start(); end(d); d.W.must(distribute(d)); const [x] = d.s; d.W.refused("END.8.shares-that-are-worth-something-are-not-given-up", [leaveIx(d, x, 0n)], signers(x), 516); }
  const c = usedUp(), { W, l, M, long } = c, [alice] = c.s;
  end(c); W.must(distribute(c)); const n = alice.shares(), total = pool(c), k = kept(c), got = leave(c, alice, 0n);
  check("END.8.the-part-of-the-fees-comes-out-of-an-empty-buffer", got === (n * k) / total && got > 0n && alice.shares() === 0n && fees(c) === 0n && covered(c) && W.conserved(), `${usd(got)} of ${usd(k)}`);
  W.send(W.claimIx(M, long.pfl)); W.send(distribute(c));
  const held = ["activeLegs", "totalPosPnl", "realizedPool", "insurance", "buffer", "rewardAccrued"].map((x) => W.of(M, x));
  check("END.8.nothing-in-the-market-holds-money", held.join() === "0,0,0,0,0,0", held.join());
  const r = W.send(W.closeMarketIx(M, l.creator.publicKey)); check("END.8.nobody-closes-the-market-while-something-is-kept", !r.ok && r.code === 111 && W.get(M) !== null && kept(c) > 0n && covered(c), `${r.code}`);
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

// ================================================================ END.10: a config that did not ask to keep works as before
guard("END.10", () => {
  const asks = start(); check("END.10.a-config-that-asks-keeps", LC.parseLauncherCfg(asks.W.data(asks.W.lcfg.publicKey)).keepsAtEnd === 1, `${asks.W.data(asks.W.lcfg.publicKey)[448]}`);
  for (const keep of [false, true]) {
    const c = start([1_000n * U], { setup: () => {} }); const { W } = c; end(c); const f = fees(c), b = buffer(c), n = `END.10.data-${keep ? "2-1" : "2"}`;
    check(`${n}.a-config-that-did-not-ask`, LC.parseLauncherCfg(W.data(W.lcfg.publicKey)).keepsAtEnd === 0, `${W.data(W.lcfg.publicKey)[448]}`);
    const r = W.send(W.distributeIx(c.l, c.t, undefined, keep));
    if (PIN) check(`${n}.as-before-this-core-refuses-its-payout`, !r.ok && r.code === 101, `${r.code}`);
    else check(`${n}.as-before-the-buffer-is-paid-into`, r.ok && buffer(c) === b + part(f, W.bps.buffer) && fees(c) === 0n && kept(c) === 0n && W.conserved(), `${r.code}; buffer ${usd(buffer(c) - b)}`);
  }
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
  const c = start([1_000n * U], { setup: (W) => keeping(W, LC.FEE_SPLIT.liquidityBps) }); end(c); const { W, t } = c, f = fees(c), had = [W.balance(t.protocol), W.balance(t.creator)];
  W.must(distribute(c)); const p = part(f, LC.FEE_SPLIT.protocolBps), k = part(f, LC.FEE_SPLIT.bufferBps);
  check("END.12.four-parts", kept(c) === k && covered(c) && fees(c) === 0n && W.balance(t.protocol) - had[0] === p && W.balance(t.creator) - had[1] === f - p - k && W.conserved(), `counted ${usd(kept(c))}`);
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

// ================================================================ END.15: anybody can put a unit into a used-up buffer
// With one staker of $1,000 a unit is worth nothing to their shares and two units are worth one: one on each side of the line.
for (const when of PIN ? ["before"] : ["before", "after"]) for (const gift of [1n, 2n]) guard(`END.15.${when}-${gift}`, () => {
  const c = usedUp(), { W, M } = c, [a] = c.s, id = `END.15.gift-of-${gift}-${when}-the-end`;
  if (when === "before") W.donate(24, M, gift);
  end(c); W.must(distribute(c));
  if (when === "after") W.donate(24, M, gift);
  if (buffer(c) !== gift) throw new Error(`buffer ${buffer(c)}, gift ${gift}`);
  const n = a.shares(), total = pool(c), k = kept(c), worth = (n * gift) / total;
  check(`${id}.is-on-its-side-of-the-line`, (worth === 0n) === (gift === 1n) && k > 0n, `worth ${worth}`);
  if (worth === 0n) { const got = leave(c, a, 0n); check(`${id}.the-staker-still-leaves`, got === (n * k) / total && got > 0n && a.shares() === 0n && W.conserved(), usd(got)); return; }
  W.refused(`${id}.not-given-up`, [leaveIx(c, a, 0n)], signers(a), 516);
  ask(c, a); const got = leave(c, a);
  check(`${id}.the-staker-still-leaves`, got === worth + (n * k) / total && a.shares() === 0n && W.conserved(), usd(got));
});

// ================================================================ END.16: random stakes, fees, buffers and gifts, then everybody leaves
guard("END.16", () => {
  const FROM = Number(process.env.FROM ?? 1), TO = Number(process.env.TO ?? 40); let left = 0, forfeits = 0, tried = 0; const bad: string[] = [];
  for (let seed = FROM; seed <= TO; seed++) {
    let x = (seed * 2654435761) >>> 0; const rnd = (m: number) => { x ^= x << 13; x >>>= 0; x ^= x >>> 17; x ^= x << 5; x >>>= 0; return x % m; };
    const size = () => BigInt(1 + rnd(9)) * 10n ** BigInt(rnd(9));
    const c = start([2_000n + size(), 2_000n + size(), 2_000n + size()].slice(0, 1 + rnd(3))), { W, l, M } = c;
    const setBuffer = (v: bigint) => { const was = buffer(c); W.patch(W.vault, (y) => y.writeBigUInt64LE(y.readBigUInt64LE(64) - was + v, 64)); W.setMarket(M, { buffer: v }); };
    const moreFees = (v: bigint) => { const was = fees(c); W.patch(W.vault, (y) => y.writeBigUInt64LE(y.readBigUInt64LE(64) + v, 64)); W.setMarket(M, { rewardAccrued: was + v }); };
    end(c);
    const b = rnd(3); if (b === 0) setBuffer(0n); else if (b === 1) setBuffer(BigInt(rnd(20)));
    if (rnd(2)) moreFees(size()); if (fees(c) > 0n) W.must(distribute(c));
    const order = c.s.map((s) => [rnd(1000), s] as const).sort((p, q) => p[0] - q[0]).map((p) => p[1]);
    for (const s of order) {
      if (rnd(4) === 0) { moreFees(BigInt(1 + rnd(30))); W.must(distribute(c)); }
      if (rnd(3) === 0 && buffer(c) === 0n && fees(c) === 0n) { tried++; if (W.send(W.closeMarketIx(M, l.creator.publicKey)).ok || W.send(W.closeMarketIx(M, CLOCK)).ok) bad.push(`seed ${seed}: the market was closed`); }
      const n = s.shares(), total = pool(c), k = kept(c), buf = buffer(c), worth = (n * buf) / total, want = worth + (n * k) / total;
      if (worth > 0n) ask(c, s); // asked just before, so that the request's limit is what the shares are worth
      const had = W.balance(s.tok), r = W.send(leaveIx(c, s, worth === 0n ? 0n : n), [s.k]);
      if (!r.ok || W.balance(s.tok) - had !== want || s.shares() !== 0n || !covered(c)) { bad.push(`seed ${seed}: ${r.code}, got ${W.balance(s.tok) - had}, want ${want}, buffer ${buf}, kept ${k}`); break; }
      left++; if (worth === 0n) forfeits++;
    }
    if (!W.conserved()) bad.push(`seed ${seed}: money`);
  }
  check("END.16.everybody-leaves-with-their-two-parts", bad.length === 0, bad.slice(0, 4).join(" | "));
  check("END.16.all-ways-were-taken", forfeits > 0 && left > forfeits && tried > 0, `${left} left, ${forfeits} by Forfeit, ${tried} times a close was refused`);
});

// ================================================================ END.17: the market of a config that keeps is never closed
guard("END.17", () => {
  // Everything is paid out and nobody holds a position: by the Core's rules this market can be closed, and only its `rentTo` holds it open.
  const c = usedUp(), { W, M, l } = c, [a] = c.s; end(c); W.must(distribute(c)); W.send(W.claimIx(M, c.long.pfl)); W.send(distribute(c));
  check("END.17.keeps.the-new-market-names-the-clock", key(W.data(M), MKT.rentTo).equals(CLOCK), key(W.data(M), MKT.rentTo).toBase58());
  W.refused("END.17.keeps.nobody-closes-it-to-the-clock", [W.closeMarketIx(M, CLOCK)], [], null);
  W.refused("END.17.keeps.nobody-closes-it-to-the-creator", [W.closeMarketIx(M, l.creator.publicKey)], [], null);
  const was = Buffer.from(W.data(M)); W.patch(M, (y) => { l.creator.publicKey.toBuffer().copy(y, MKT.rentTo.at); });
  const r = W.send(W.closeMarketIx(M, l.creator.publicKey)); check("END.17.keeps.nothing-else-holds-it-open", r.ok, `${r.code}`);
  W.set(M, was, W.core);
  const n = a.shares(), total = pool(c), k = kept(c), got = leave(c, a, 0n);
  check("END.17.keeps.the-staker-leaves-when-they-like", got === (n * k) / total && got > 0n && a.shares() === 0n && covered(c), usd(got));
});
guard("END.17.does-not-keep", () => {
  const c = start([], { setup: () => {} }), { W, M, l } = c; end(c); W.must(distribute(c));
  const named = key(W.data(M), MKT.rentTo), r = W.send(W.closeMarketIx(M, l.creator.publicKey));
  check("END.17.does-not-keep.closes-as-before", named.equals(l.creator.publicKey) && r.ok && W.get(M) === null, `${named.toBase58()}, ${r.code}`);
});

// ================================================================ END.18: whoever did not ask to keep is refused, not short-changed
guard("END.18", () => {
  { const r = start(), plain = r.W.distributeIx(r.l, r.t, undefined, false); r.W.must(plain); check("END.18.a-running-market-needs-nothing-new", kept(r) === 0n && r.W.conserved()); }
  const c = start(), { W, l, t } = c, [a] = c.s, plain = () => W.distributeIx(l, t, undefined, false);
  ask(c, a); end(c);
  W.refused("END.18.data-2-after-the-end", [plain()], [], NOT_ASKED);
  // signed while the market ran, sent after somebody resolved it: the payout and the take-out together
  W.refused("END.18.signed-before-the-end", [plain(), a.take(a.shares())], signers(a), NOT_ASKED);
  const r = W.send(distribute(c)); check("END.18.asked-it-keeps", r.ok && kept(c) > 0n && covered(c), `${r.code}`);
});

// ================================================================ END.19: guards
guard("END.19", () => {
  const c = start(), d = start(); end(c); c.W.must(distribute(c)); const { W, M } = c, [a] = c.s; ask(c, a);
  const unsigned = leaveIx(c, a); unsigned.keys[12].isSigner = false;
  W.refused("END.19.the-owner-signs", [unsigned], [], "MissingRequiredSignature");
  W.refused("END.19.the-records-market", [leaveIx(c, a, a.shares(), { market: d.M })], signers(a), 903);
  const was = Buffer.from(W.data(M)); W.patch(M, (y) => { Keypair.generate().publicKey.toBuffer().copy(y, MKT.rewardRecipient.at); });
  W.refused("END.19.the-markets-fees-still-go-to-the-split-address", [leaveIx(c, a)], signers(a), 905);
  W.set(M, was, W.core); W.setMarket(M, { marketId: W.of(M, "marketId") + 1n });
  W.refused("END.19.the-records-number", [leaveIx(c, a)], signers(a), 903);
  W.set(M, was, W.core);
  check("END.19.and-with-all-right-it-lands", leave(c, a) > 0n && W.conserved());
});
guard("END.19.pool", () => {
  // A pool account with the same fields at another address: its receipt would name any share of any total.
  const c = usedUp(), { W, l } = c, [a] = c.s, fake = Keypair.generate().publicKey, forged = Keypair.generate().publicKey; end(c); W.must(distribute(c));
  W.set(fake, Buffer.from(W.data(l.pool)), W.insurance);
  const rb = Buffer.from(W.data(a.receipt.publicKey)), at = rb.indexOf(l.pool.toBuffer());
  if (at < 0) throw new Error("the receipt does not name its pool"); fake.toBuffer().copy(rb, at); W.set(forged, rb, W.insurance);
  W.refused("END.19.only-the-markets-buffer-pool", [leaveIx(c, a, 0n, { bufPool: fake, receipt: forged })], signers(a), 911);
});

// ================================================================ END.20: asking to keep
guard("END.20", () => {
  const W = new LauncherWorld();
  for (const [word, want] of [[0n, 907], [2n, 907], [1n, null]] as const) {
    const cfg = Keypair.generate(), reg = Keypair.generate(); W.set(cfg.publicKey, Buffer.alloc(LC.LAUNCHER_CFG_SIZE), W.launcher); W.set(reg.publicKey, Buffer.alloc(LC.FEED_REGISTRY_SIZE), W.launcher);
    const ix = W.initIx({ keepsAtEnd: true, liquidity: { bps: 0n, riskController: W.relay } }, cfg.publicKey, reg.publicKey); ix.data.writeBigUInt64LE(word, 248);
    if (want !== null) W.refused(`END.20.the-last-word-${word}`, [ix], [cfg, reg, W.admin], want);
    else { W.must(ix, [cfg, reg, W.admin]); check("END.20.the-last-word-1-is-kept", LC.parseLauncherCfg(W.data(cfg.publicKey)).keepsAtEnd === 1); }
  }
});

// ================================================================ END.21: a market that can still be closed keeps nothing
// A launcher from before this one names the creator as `rentTo`, also under a config that keeps. What such a market held for stakers would be lost with it.
guard("END.21", () => {
  const c = start(), { W, M, l } = c; end(c); W.patch(M, (y) => { l.creator.publicKey.toBuffer().copy(y, MKT.rentTo.at); });
  const b0 = buffer(c), r = W.send(distribute(c));
  check("END.21.a-market-that-can-be-closed-keeps-nothing", kept(c) === 0n && (PIN ? !r.ok && r.code === 101 : r.ok && buffer(c) > b0) && W.conserved(), `${r.code}, counted ${usd(kept(c))}`);
});

// ================================================================ END.22: a withdrawal by the pool alone that is not to land after the end
// With it goes one atom to the market's insurance, which a resolved market takes from nobody: then the whole transaction is refused.
guard("END.22", () => {
  const c = start([1_000n * U, 1_000n * U]), { W, M } = c, [a, b] = c.s; ask(c, a, b);
  const atom = (s: Staker) => C.depositInsurance(W.core, { dex: W.dex, mint: W.mint, vault: W.vault, market: M, depositor: s.k.publicKey, sourceToken: s.tok, amount: 1n });
  const had = W.balance(a.tok), want = (a.shares() * buffer(c)) / pool(c); W.must([a.take(a.shares()), atom(a)], [a.k]);
  check("END.22.while-the-market-runs-it-lands", W.balance(a.tok) - had === want - 1n && W.conserved(), usd(W.balance(a.tok) - had));
  end(c);
  W.refused("END.22.once-it-has-ended-it-is-refused", [b.take(b.shares()), atom(b)], signers(b), 101);
});

// ================================================================ END.23: ended, and nothing kept yet
guard("END.23", () => {
  const c = start(), { W } = c, [a] = c.s; W.must(distribute(c)); ask(c, a); end(c);
  const n = a.shares(), want = (n * buffer(c)) / pool(c), had = W.balance(a.tok), waits = fees(c);
  W.must(leaveIx(c, a, n, { keptAt: Keypair.generate().publicKey }), [a.k]);
  check("END.23.with-nothing-kept-leave-pays-the-buffer-part", waits === 0n && kept(c) === 0n && W.balance(a.tok) - had === want && want > 0n && W.conserved(), usd(W.balance(a.tok) - had));
});

finish(PIN ? "marketend (Toly's Core)" : "marketend");
