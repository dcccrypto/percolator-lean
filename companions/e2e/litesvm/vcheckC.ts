/** A scene that prints what happens; nothing is asserted. */
import { PublicKey, TransactionInstruction } from "@solana/web3.js";
import { LauncherWorld, type Launch } from "./launcherworld.js";
import { TOKEN, U, WINDDOWN, RESOLVED, type Owner } from "./world.js";
import * as LC from "../../client/launcher.js";
import * as C from "../../core2/index.js";
import { MKT } from "./world.js";
import { Keypair } from "@solana/web3.js";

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

// A market that was closed, and whose account is a market again with the same number in another dex (its bytes are patched: the dex, the status, the buffer).
for (const [name, otherDex, units] of [["another dex, buffer 0", true, 0n], ["another dex, buffer 5 units", true, 5n], ["another dex, buffer $100", true, 100n * U], ["the next number in this dex, buffer $100", false, 100n * U]] as const) {
  try {
    const c = wiped([500n * U, 500n * U]), { W, M, l } = c, [a, b] = c.s; resolve(c); W.must(distribute(c)); W.send(W.claimIx(M, c.long.pfl)); W.send(distribute(c));
    const was = Buffer.from(W.data(M)); const shut = W.send(W.closeMarketIx(M, l.creator.publicKey));
    if (!shut.ok) { say(`C ${name}: the market cannot be closed (${shut.code}), so its key cannot be used again`); continue; }
    const again = Buffer.from(was); if (otherDex) Keypair.generate().publicKey.toBuffer().copy(again, MKT.dex.at);
    W.set(M, again, W.core); W.setMarket(M, otherDex ? { status: 0n, buffer: units } : { status: 0n, buffer: units, marketId: W.of(M, "marketId") + 1n });
    say(`C ${name}: kept ${usd(kept(c))}, theirs ${usd((kept(c) * a.shares()) / total(c))}`);
    const had = W.balance(a.tok), n = a.shares();
    say(`    Launcher Leave(0)          : ${res(W.send(leaveIx(c, a, 0n), [a.k]))}`);
    if (a.shares() > 0n) say(`    pool Forfeit               : ${res(W.send(forfeitIx(c, a), [a.k]))}`);
    if (a.shares() > 0n) { W.wait(151); const q = W.send(a.ask(n), [a.k]); say(`    pool RequestWithdraw(all)  : ${res(q)}`); W.wait(1501); say(`    Launcher Leave(all)        : ${res(W.send(leaveIx(c, a, n), [a.k]))}`); }
    if (a.shares() > 0n) say(`    pool Withdraw(all)         : ${res(W.send(a.take(n), [a.k]))}`);
    say(`    => arrived ${usd(W.balance(a.tok) - had)}, shares left ${a.shares()}, kept ${usd(kept(c))}`);
    void b;
  } catch (e) { say(`C ${name}: stopped: ${String((e as Error).message).split("\n")[0]}`); }
}
say("done");
