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

/** a market whose buffer a broke short has used up whole (the setup of the builder's END.8), status WINDDOWN or ACTIVE, not resolved yet */
function wiped(stakes: bigint[]): Case {
  const W = new LauncherWorld(), l = W.live(W.feed(0x71, P), 1, { imBps: 2000n, mmBps: 1500n, liqFeeBps: 0n, tradeFeeBps: 100n, maxMoveBps: 100n, maxOi: 10_000n * U, maxStaleness: 1500n, minMm: 1000n }), M = l.market.publicKey;
  const s = stakes.map((a) => W.stake(l, a)), long = W.owner(5_000n * U), short = W.owner(1_050n * U); W.trade(M, long, short, 50n * U);
  for (let i = 0; i < 60 && W.of(M, "markPrice") < 150n * U; i++) { W.wait(2); W.price(l, 150n * U); }
  W.must(C.liquidatePortfolio(W.core, { dex: W.dex, portfolio: short.pfl, markets: [M] }));
  if (W.of(M, "buffer") !== 0n) throw new Error(`the buffer is not used up: ${W.of(M, "buffer")}`);
  return { W, l, M, t: W.payees(l), s, long, short };
}
function resolve({ W, M, long, short }: Case) {
  if (W.of(M, "status") !== BigInt(WINDDOWN)) { W.wait(Number(W.of(M, "maxStaleness")) + 1); W.must(W.windDownIx(M)); }
  for (const o of [long, short]) if (W.leg(o.pfl, M) >= 0) { W.refresh(o); W.must(W.clearIx(M, o.pfl)); }
  W.must(W.resolveIx(M));
}
const distribute = ({ W, l, t }: Case) => W.distributeIx(l, t);
const total = ({ W, l }: Case) => C.parseInsPool(W.data(l.pool)).totalShares;
const kept = ({ W, l }: Case) => W.rec(l).kept;
const keptAt = ({ W, l, t }: Case) => (W.rec(l).kept === 0n ? t.transit : W.rec(l).keptAt);
const fees = ({ W, M }: Case) => W.of(M, "rewardAccrued");
const buffer = ({ W, M }: Case) => W.of(M, "buffer");
function leaveIx(c: Case, s: Staker, shares: bigint): TransactionInstruction {
  const { W, l, M } = c;
  return LC.leave(W.launcher, { cfg: W.lcfg.publicKey, record: l.record.publicKey, percolator: W.core, dex: W.dex, market: M, splitPda: l.split, mint: W.mint, dexVault: W.vault, tokenProgram: TOKEN,
    insuranceModule: W.insurance, bufPool: l.pool, receipt: s.receipt.publicKey, owner: s.k.publicKey, dest: s.tok, keptAt: keptAt(c), shares, least: shares === 0n ? 0n : 1n });
}
const forfeitIx = ({ W, l, M }: Case, s: Staker) => C.insForfeit(W.insurance, { pool: l.pool, receipt: s.receipt.publicKey, owner: s.k.publicKey, market: M });
const donateIx = (W: LauncherWorld, M: PublicKey, n: bigint) => { const k = W.owner(0n), tok = W.token(k.kp.publicKey, n); return { ix: W.payIx(24, M, k.kp.publicKey, tok, n), k: k.kp }; };
function donate(W: LauncherWorld, M: PublicKey, n: bigint): string { const d = donateIx(W, M, n), r = W.send(d.ix, [d.k]); return r.ok ? "lands" : `refused ${r.code}`; }
const res = (r: { ok: boolean; code: unknown }) => (r.ok ? "LANDS" : `refused ${r.code}`);
/** every exit the staker has, tried in the order a careful staker would; returns what arrived, or null if nothing works */
function exits(c: Case, s: Staker, tag: string): bigint | null {
  const { W } = c, had = W.balance(s.tok), n = s.shares(), T = total(c);
  say(`  [${tag}] staker ${n} of ${T} shares; buffer ${buffer(c)} units, fees in market ${fees(c)}, kept ${usd(kept(c))}; their part of kept ${usd((kept(c) * n) / T)}`);
  if (!BASE) { const r = W.send(leaveIx(c, s, 0n), [s.k]); say(`    Launcher Leave(0)            : ${res(r)}`); if (r.ok) return W.balance(s.tok) - had; }
  { const f = W.send(forfeitIx(c, s), [s.k]); say(`    pool Forfeit                 : ${res(f)}`); if (f.ok) return W.balance(s.tok) - had; }
  const pending = C.parseModuleInsReceipt(W.data(s.receipt.publicKey)).pendingWithdrawShares;
  if (pending === 0n) { W.wait(151); const a = W.send(s.ask(n), [s.k]); say(`    pool RequestWithdraw(all)    : ${res(a)}`); if (a.ok) { W.wait(1501); say(`    (waited the pool's 1501 slots)`); } }
  if (!BASE) { const r = W.send(leaveIx(c, s, n), [s.k]); say(`    Launcher Leave(all, least 1) : ${res(r)}`); if (r.ok) return W.balance(s.tok) - had; }
  { const w = W.send(s.take(n), [s.k]); say(`    pool Withdraw(all, least 1)  : ${res(w)}`); if (w.ok) return W.balance(s.tok) - had; }
  return null;
}

say(`==== A ${process.env.VKEEP === "1" ? "a config that keeps" : "a config that does not keep"}, ${PIN ? "Toly's Core+pool" : "our Core+pool"}`);

// ---------------------------------------------------------------- A1: one staker, $1000, buffer used up, the unit comes in at different moments
for (const when of ["none", "wind-down", "resolved-before-payout", "resolved-after-payout"] as const) {
  try {
    const c = wiped([1_000n * U]), { W, M } = c, [a] = c.s; let gift = "-";
    if (when === "wind-down") { if (W.of(M, "status") !== BigInt(WINDDOWN)) { W.wait(Number(W.of(M, "maxStaleness")) + 1); W.must(W.windDownIx(M)); } gift = donate(W, M, 1n); }
    resolve(c);
    if (when === "resolved-before-payout") gift = donate(W, M, 1n);
    const f = fees(c), d = W.send(distribute(c));
    if (when === "resolved-after-payout") gift = donate(W, M, 1n);
    say(`A1 unit given: ${when} (${gift}); status ${W.of(M, "status") === BigInt(RESOLVED) ? "RESOLVED" : W.of(M, "status")}; fees ${usd(f)}; Distribute ${res(d)}; buffer now ${buffer(c)}, fees now ${fees(c)}, kept ${usd(kept(c))}`);
    const got = exits(c, a, "first try");
    if (got !== null) { say(`    => OUT with ${usd(got)}; conserved ${W.conserved()}`); continue; }
    say(`    => NO EXIT WORKS. kept ${usd(kept(c))} of which theirs ${usd((kept(c) * a.shares()) / total(c))}`);
    // who can free it, how, how long: one more unit from anybody
    const slot0 = W.slot, g2 = donate(W, M, 1n); say(`    freeing: one more unit by anybody (op 24): ${g2}; buffer ${buffer(c)}`);
    // the attacker tries again behind it: more units
    const g3 = donate(W, M, 1n); say(`    the attacker adds another unit: ${g3}; buffer ${buffer(c)}`);
    const got2 = exits(c, a, "after the freeing unit");
    say(got2 === null ? `    => STILL LOCKED` : `    => OUT with ${usd(got2)} after ${W.slot - slot0} slots; kept left ${usd(kept(c))}; conserved ${W.conserved()}`);
  } catch (e) { say(`A1 ${when}: stopped: ${String((e as Error).message).split("\n")[0]}`); }
}

// ---------------------------------------------------------------- A3: real instructions only, two equal stakers, two units given in wind-down
for (const units of [1n, 2n]) {
  try {
    const c = wiped([500n * U, 500n * U]), { W, M } = c;
    if (W.of(M, "status") !== BigInt(WINDDOWN)) { W.wait(Number(W.of(M, "maxStaleness")) + 1); W.must(W.windDownIx(M)); }
    const gift = donate(W, M, units); resolve(c); const d = W.send(distribute(c));
    say(`A3 two stakers $500/$500, ${units} unit(s) given in wind-down (${gift}); Distribute ${res(d)}; buffer ${buffer(c)}, fees ${fees(c)}, kept ${usd(kept(c))}`);
    for (const [i, s] of c.s.entries()) { const got = exits(c, s, `staker ${i}`); say(got === null ? `    => staker ${i}: NO EXIT WORKS` : `    => staker ${i} OUT with ${usd(got)}`); }
  } catch (e) { say(`A3 ${units}: stopped: ${String((e as Error).message).split("\n")[0]}`); }
}

// ---------------------------------------------------------------- A2: which share sizes and buffer sizes. The buffer is set to b units as a loss would leave it
// (the field is written together with the vault, as the repo's bufferend.ts BE2.case-2 does), in wind-down, before the end. One fresh world for each cell.
if (!BASE) {
  say(`A2 table (buffer PATCHED to b units, as a loss could leave it): L = no exit works, f = Leave(0), w = Leave(all). Predicted lock: b == ceil(total/shares) - 1`);
  for (const stakes of [[1_000n * U], [1_000n * U, 1_000n * U], [1_000n * U, 3_000n * U], [1_000n * U, 9_000n * U], [100n * U, 100n * U, 100n * U]]) {
    for (let who = 0; who < (stakes.length === 3 ? 1 : stakes.length); who++) {
      let line = "", pred = "", err = "";
      for (let b = 0n; b <= 10n; b++) {
        try {
          const W = new LauncherWorld(), l = W.live(W.feed(0x72, P), 1, { imBps: 2000n, mmBps: 1500n, liqFeeBps: 0n, tradeFeeBps: 50n, maxMoveBps: 100n, maxOi: 10_000n * U, maxStaleness: 1500n, minMm: 1000n }), M = l.market.publicKey;
          const ss = stakes.map((a) => W.stake(l, a)), long = W.owner(5_000n * U), short = W.owner(5_000n * U); W.trade(M, long, short, 20n * U); W.trade(M, short, long, 20n * U);
          const c: Case = { W, l, M, t: W.payees(l), s: ss, long, short }, s = ss[who];
          W.wait(Number(W.of(M, "maxStaleness")) + 1); W.must(W.windDownIx(M));
          W.patch(W.vault, (x) => x.writeBigUInt64LE(x.readBigUInt64LE(64) - W.of(M, "buffer") + b, 64)); W.setMarket(M, { buffer: b });
          resolve(c); W.must(distribute(c)); const n = s.shares(), T = total(c);
          pred += (T + n - 1n) / n - 1n === b ? "L" : ".";
          let out = "L"; if (W.send(leaveIx(c, s, 0n), [s.k]).ok) out = "f"; else { W.wait(151); if (W.send(s.ask(n), [s.k]).ok) W.wait(1501); if (W.send(leaveIx(c, s, n), [s.k]).ok) out = "w"; else if (W.send(forfeitIx(c, s), [s.k]).ok || W.send(s.take(n), [s.k]).ok) out = "p"; }
          line += out;
        } catch (e) { line += "?"; pred += "?"; err = String((e as Error).message).split("\n")[0]; }
      }
      say(`  stakes ${stakes.map((x) => Number(x / U)).join("/")} staker ${who}: b=0..10  got ${line}  predicted ${pred} ${err}`);
    }
  }
}
say(`done`);
