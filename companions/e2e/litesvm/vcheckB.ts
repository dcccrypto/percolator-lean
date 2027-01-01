/** A scene that prints what happens; nothing is asserted. */
import { PublicKey, TransactionInstruction } from "@solana/web3.js";
import { LauncherWorld, type Launch } from "./launcherworld.js";
import { TOKEN, U, WINDDOWN, RESOLVED, type Owner } from "./world.js";
import * as LC from "../../client/launcher.js";
import * as C from "../../core2/index.js";

const PIN = process.env.PIN_CORE === "1", BASE = (process.env.OURS_DIR ?? "").includes("base-build"), P = 100n * U;
const usd = (x: bigint) => `$${(Number(x) / 1e6).toFixed(6)}`;
const say = (...a: unknown[]) => console.log(...a);
type Staker = ReturnType<LauncherWorld["stake"]>;
type Case = { W: LauncherWorld; l: Launch; M: PublicKey; t: ReturnType<LauncherWorld["payees"]>; s: Staker[]; long: Owner; short: Owner };

/** a market whose buffer a broke short has used up whole; not resolved yet */
function wiped(stakes: bigint[]): Case {
  const W = new LauncherWorld(), l = W.live(W.feed(0x71, P), 1, { imBps: 2000n, mmBps: 1500n, liqFeeBps: 0n, tradeFeeBps: 100n, maxMoveBps: 100n, maxOi: 10_000n * U, maxStaleness: 1500n, minMm: 1000n }), M = l.market.publicKey;
  const s = stakes.map((a) => W.stake(l, a)), long = W.owner(5_000n * U), short = W.owner(1_050n * U); W.trade(M, long, short, 50n * U);
  for (let i = 0; i < 60 && W.of(M, "markPrice") < 150n * U; i++) { W.wait(2); W.price(l, 150n * U); }
  W.must(C.liquidatePortfolio(W.core, { dex: W.dex, portfolio: short.pfl, markets: [M] }));
  if (W.of(M, "buffer") !== 0n) throw new Error(`the buffer is not used up: ${W.of(M, "buffer")}`);
  return { W, l, M, t: W.payees(l), s, long, short };
}
/** a running market with a whole buffer and fees from two trades */
function running(stakes: bigint[]): Case {
  const W = new LauncherWorld(), l = W.live(W.feed(0x72, P), 1, { imBps: 2000n, mmBps: 1500n, liqFeeBps: 0n, tradeFeeBps: 50n, maxMoveBps: 100n, maxOi: 10_000n * U, maxStaleness: 1500n, minMm: 1000n }), M = l.market.publicKey;
  const s = stakes.map((a) => W.stake(l, a)), long = W.owner(5_000n * U), short = W.owner(5_000n * U); W.trade(M, long, short, 20n * U); W.trade(M, short, long, 20n * U);
  return { W, l, M, t: W.payees(l), s, long, short };
}
function windDown({ W, M }: Case) { if (W.of(M, "status") !== BigInt(WINDDOWN)) { W.wait(Number(W.of(M, "maxStaleness")) + 1); W.must(W.windDownIx(M)); } }
function resolve(c: Case) { const { W, M, long, short } = c; windDown(c); for (const o of [long, short]) if (W.leg(o.pfl, M) >= 0) { W.refresh(o); W.must(W.clearIx(M, o.pfl)); } W.must(W.resolveIx(M)); }
const distribute = ({ W, l, t }: Case) => W.distributeIx(l, t);
const total = ({ W, l }: Case) => C.parseInsPool(W.data(l.pool)).totalShares;
const kept = ({ W, l }: Case) => W.rec(l).kept;
const keptAt = ({ W, l, t }: Case) => (W.rec(l).kept === 0n ? t.transit : W.rec(l).keptAt);
const fees = ({ W, M }: Case) => W.of(M, "rewardAccrued");
const buffer = ({ W, M }: Case) => W.of(M, "buffer");
const state = (c: Case) => `status ${c.W.of(c.M, "status") === BigInt(RESOLVED) ? "RESOLVED" : c.W.of(c.M, "status") === BigInt(WINDDOWN) ? "WINDDOWN" : "ACTIVE"}, buffer ${usd(buffer(c))}, fees in market ${usd(fees(c))}, kept ${usd(kept(c))}, pool shares ${total(c)}`;
function leaveIx(c: Case, s: Staker, shares: bigint): TransactionInstruction {
  const { W, l, M } = c;
  return LC.leave(W.launcher, { cfg: W.lcfg.publicKey, record: l.record.publicKey, percolator: W.core, dex: W.dex, market: M, splitPda: l.split, mint: W.mint, dexVault: W.vault, tokenProgram: TOKEN,
    insuranceModule: W.insurance, bufPool: l.pool, receipt: s.receipt.publicKey, owner: s.k.publicKey, dest: s.tok, keptAt: keptAt(c), shares, least: shares === 0n ? 0n : 1n });
}
const forfeitIx = ({ W, l, M }: Case, s: Staker) => C.insForfeit(W.insurance, { pool: l.pool, receipt: s.receipt.publicKey, owner: s.k.publicKey, market: M });
const res = (r: { ok: boolean; code: unknown }) => (r.ok ? "LANDS" : `refused ${r.code}`);
/** the best the staker can still get afterwards, by every way there is; what arrives */
function rest(c: Case, s: Staker, tag: string): bigint {
  const { W } = c, had = W.balance(s.tok); if (s.shares() === 0n) { say(`    ${tag}: no shares left, nothing more to get`); return 0n; }
  if (fees(c) > (kept(c) === 0n ? 0n : 1n)) say(`    ${tag}: Distribute ${res(W.send(distribute(c)))}`);
  if (!BASE && W.of(c.M, "status") === BigInt(RESOLVED)) { const r = W.send(leaveIx(c, s, 0n), [s.k]); say(`    ${tag}: Launcher Leave(0) ${res(r)}`); if (r.ok) return W.balance(s.tok) - had; }
  else { const f = W.send(forfeitIx(c, s), [s.k]); say(`    ${tag}: pool Forfeit ${res(f)}`); if (f.ok) return W.balance(s.tok) - had; }
  if (C.parseModuleInsReceipt(W.data(s.receipt.publicKey)).pendingWithdrawShares === 0n) { W.wait(151); const a = W.send(s.ask(s.shares()), [s.k]); say(`    ${tag}: pool RequestWithdraw ${res(a)}`); if (a.ok) W.wait(1501); }
  const n = s.shares(), r = !BASE && W.of(c.M, "status") === BigInt(RESOLVED) ? W.send(leaveIx(c, s, n), [s.k]) : W.send(s.take(n), [s.k]);
  say(`    ${tag}: ${!BASE && W.of(c.M, "status") === BigInt(RESOLVED) ? "Launcher Leave(all)" : "pool Withdraw(all)"} ${res(r)}`);
  if (!r.ok && !BASE && W.of(c.M, "status") === BigInt(RESOLVED)) say(`    ${tag}: then the pool's own Withdraw(all) ${res(W.send(s.take(n), [s.k]))}`);
  return W.balance(s.tok) - had;
}

say(`==== B ${process.env.VKEEP === "1" ? "a config that keeps" : "a config that does not keep"}, ${PIN ? "Toly's Core+pool" : "our Core+pool"}`);

// ---------------------------------------------------------------- B1: used-up buffer, resolved, the victim sends Forfeit straight to the pool
for (const how of ["one transaction [Distribute, Forfeit]", "a stranger's Distribute, then the victim's Forfeit", "Forfeit before any Distribute"] as const) {
  try {
    const c = wiped([500n * U, 500n * U]), { W } = c, [victim, co] = c.s; resolve(c); say(`B1 ${how}: ${state(c)}`);
    const v0 = W.balance(victim.tok), c0 = W.balance(co.tok); let r;
    if (how.startsWith("one")) r = W.send([distribute(c), forfeitIx(c, victim)], [victim.k]);
    else if (how.startsWith("a stranger")) { say(`    Distribute by a stranger: ${res(W.send(distribute(c)))}; ${state(c)}`); r = W.send(forfeitIx(c, victim), [victim.k]); }
    else r = W.send(forfeitIx(c, victim), [victim.k]);
    say(`    the victim's pool Forfeit: ${res(r)}; victim shares ${victim.shares()}; ${state(c)}`);
    const more = rest(c, victim, "victim, afterwards"), vGot = W.balance(victim.tok) - v0; void more;
    const coGot = rest(c, co, "co-staker, afterwards"); void c0;
    say(`    => VICTIM ${usd(vGot)}, CO-STAKER ${usd(coGot)}; left: ${state(c)}; conserved ${W.conserved()}`);
  } catch (e) { say(`B1 ${how}: stopped: ${String((e as Error).message).split("\n")[0]}`); }
}
// what the victim gets on the way the design means (head only)
if (!BASE) try { const c = wiped([500n * U, 500n * U]), { W } = c, [victim] = c.s; resolve(c); W.must(distribute(c)); const had = W.balance(victim.tok), r = W.send(leaveIx(c, victim, 0n), [victim.k]); say(`B1 the meant way, Launcher Leave(0): ${res(r)}, victim ${usd(W.balance(victim.tok) - had)}`); } catch (e) { say(`B1 meant way: stopped: ${String((e as Error).message).split("\n")[0]}`); }

// ---------------------------------------------------------------- B2: [Distribute, pool Withdraw(all)] of a staker whose request is ripe, built while the market winds down
for (const stakes of [[1_000n * U], [1_000n * U, 1_000n * U]]) for (const when of ["sent in wind-down", "somebody resolves first"] as const) {
  try {
    const c = running(stakes), { W } = c, [a, b] = c.s; W.wait(151); W.must(a.ask(a.shares()), [a.k]); windDown(c); W.wait(1501);
    const tx = [distribute(c), a.take(a.shares())], before = state(c); if (when === "somebody resolves first") resolve(c);
    const had = W.balance(a.tok), r = W.send(tx, [a.k]), got = W.balance(a.tok) - had;
    say(`B2 stakes ${stakes.map((x) => Number(x / U)).join("/")}, ${when}: built at [${before}]`);
    say(`    [Distribute, pool Withdraw(all)]: ${res(r)}; staker gets ${usd(got)}; after: ${state(c)}`);
    if (!r.ok) { const again = rest(c, a, "staker, afterwards"); say(`    => after the refusal the staker can still get ${usd(again)}; ${state(c)}`); }
    if (b) { const g = rest(c, b, "co-staker, afterwards"); say(`    => the co-staker then gets ${usd(g)}; left: ${state(c)}`); }
    say(`    conserved ${W.conserved()}`);
  } catch (e) { say(`B2 ${when}: stopped: ${String((e as Error).message).split("\n")[0]}`); }
}
// ---------------------------------------------------------------- B3: the same transaction with `least` set to what the staker expects (the pool's own guard)
try {
  const c = running([1_000n * U]), { W, l, M } = c, [a] = c.s; W.wait(151); W.must(a.ask(a.shares()), [a.k]); windDown(c); W.wait(1501);
  const expect = (a.shares() * (buffer(c) + (fees(c) * W.bps.buffer) / 10_000n)) / total(c), least = expect - 10n;
  const take = C.insWithdraw(W.insurance, { pool: l.pool, receipt: a.receipt.publicKey, owner: a.k.publicKey, dex: W.dex, market: M, mint: W.mint, vault: W.vault, percolatorProgram: W.core, destToken: a.tok, shares: a.shares(), minPayout: least, poolKind: 1 });
  const tx = [distribute(c), take]; resolve(c); const had = W.balance(a.tok), r = W.send(tx, [a.k]);
  say(`B3 least = ${usd(least)}, somebody resolves first: [Distribute, pool Withdraw(all)] ${res(r)}; staker gets ${usd(W.balance(a.tok) - had)}, shares ${a.shares()}; ${state(c)}`);
  if (!r.ok && !BASE) { W.send(distribute(c)); const h = W.balance(a.tok), q = W.send(leaveIx(c, a, a.shares()), [a.k]); say(`    then Launcher Leave(all): ${res(q)}, ${usd(W.balance(a.tok) - h)}`); }
} catch (e) { say(`B3: stopped: ${String((e as Error).message).split("\n")[0]}`); }
say("done");
