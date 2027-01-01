/** Every place of a market that holds money, filled, then the market is ended and all of it is taken out. ONLY=a,b picks sections, SEEDS=n random orders each, RED=1 shows every coin that stays. docs/ending-a-market.md */
import { Keypair, type PublicKey } from "@solana/web3.js";
// @ts-ignore a directory chosen by run.sh
import { OrderWorld } from "@litesvm/orderworld.js";
import * as PF from "../../client/pushfeed.js";
import { USER_MARKET } from "../../client/feedrelay.js";
import * as ord from "../../client/orders.js";
import { Case as Kit, crowd, rng, usd, U, core, rc, TOKEN, type Opt } from "./empty-kit.js";
/** the longest time without a price that a token market launched today may have, and the one it is launched with */
const STALE = USER_MARKET.maxStaleness;
class Case extends Kit {
  constructor(o: Opt = {}) { super({ ...o, terms: { maxStaleness: STALE, ...o.terms } }); }
  lock() { return rc.lockOf(this.W.data(this.p.rcfg)); }
  notice() { return this.W.send(rc.notice(this.W.rc, { cfg: this.p.rcfg, creator: this.C.publicKey }), [this.C]); }
  /** a pool made today is locked (docs/creator-lock.md): the creator's way to it is the notice (op 24), seven days by the chain's clock, then op 5 */
  override owners() {
    return super.owners().map(([n, f]): [string, () => boolean] => n !== "pool" ? [n, f] : [n, () => {
      if (!this.F(this.p.lp)?.capital) return false; const end = this.lock()!.end; if (end === null) return this.note("op 24", this.notice()); if (this.W.ts < end) { this.W.clock(this.W.slot, end); return true; } return f(); }]);
  }
}
const ONLY = (process.env.ONLY ?? "").split(",").filter(Boolean), SEEDS = Number(process.env.SEEDS ?? 3); let bad = 0, good = 0;
const ok = (id: string, yes: boolean, why = "") => { yes ? good++ : bad++; console.log(`${yes ? "ok  " : "FAIL"} ${id}${why ? `: ${why}` : ""}`); };
/** a coin that stays for ever: the row holds as long as it is exactly what docs/ending-a-market.md says. RED=1 asks for nothing to stay, and then each of these rows is red */
const stuck = (id: string, left: bigint, as: boolean, why: string) => (process.env.RED === "1" ? ok(`${id}.nothing-stays`, left === 0n, why) : ok(`${id}.stays-as-described`, as, why));
const names: string[] = [];
const section = (n: string, f: () => void) => { names.push(n); if (ONLY.length && !ONLY.includes(n)) return; try { f(); } catch (e: any) { ok(`${n}.crash`, false, String(e?.stack ?? e).slice(0, 700)); } };

const books = (c: Case, id: string) => ok(`${id}.the-vault-holds-what-the-records-say`, c.vault() === c.sum(c.left()), `${usd(c.vault())}: ${c.say(c.left())}`);
const only = (c: Case, id: string, may: string[], most = U) => { const l = c.left(), not = [...l].filter(([k]) => !may.includes(k)); ok(`${id}.nothing-else-stays`, not.length === 0 && [...l].every(([, v]) => v <= most), c.say(l)); };
/** the ways a market ends */
const ENDS: Record<string, (c: Case) => void> = {
  "dead price, in a fall": (c) => { c.walk(70n * U); const r = c.dead(); if (!r.ok) throw new Error(`op 14 ${r.code}`); },
  "dead price, in a rise": (c) => { c.walk(125n * U); const r = c.dead(); if (!r.ok) throw new Error(`op 14 ${r.code}`); },
  "a debt larger than the buffer": (c) => { c.walk(45n * U); const k = c.seats.get("broke")!.pfl, r = c.W.send(core.liquidatePortfolio(c.W.core, { dex: c.W.dex, portfolio: k, markets: [c.m] })); if (!r.ok || c.M().status !== 1) throw new Error(`op 12 ${r.code}, status ${c.M().status}`); },
};
const markNow = (c: Case): bigint => c.W.markOf(c.p);
const STAKES = ["stake 0", "stake 1", "stake 2"];

// 1. every end, random orders, some steps left out each round. A seat gets the same money in every order.
section("orders", () => {
  for (const [end, f] of Object.entries(ENDS)) { const got = new Map<string, Set<bigint>>(); let most = 0n;
    for (let s = 0; s < SEEDS; s++) { const small = end.startsWith("a debt"), c = crowd(new Case({ giftIns: 7n * U, ...(small ? { stakes: [U, 3n * U, 2n * U] } : { giftBuf: 3n * U }) })); c.W.ask(c.seats.get("asker")!); f(c); c.drain(rng(s + 1), [], { skip: [0, 0.5, 0.85][s % 3] });
      const id = `orders.${end}.${s}`; books(c, id); only(c, id, ["market: buffer"], 10_000n); for (const n of c.seats.keys()) { const x = got.get(n) ?? new Set(); x.add(c.paid.get(n) ?? 0n); got.set(n, x); } const b = c.left().get("market: buffer") ?? 0n; if (b > most) most = b;
      ok(`${id}.seats-are-gone`, [...c.seats.values()].every((x) => !c.W.get(x.seat) && !c.W.get(x.pfl)), [...c.refusals].map(([k, v]) => `${k} x${v}`).join("; ")); }
    ok(`orders.${end}.a-seat-gets-the-same-in-every-order`, [...got.values()].every((x) => x.size === 1), [...got].map(([k, v]) => `${k} ${[...v].map(usd).join("/")}`).join(", ")); console.log(`     most left in the buffer: ${usd(most)}`); }
});

// 2. somebody never comes back: the others get the same, and only that one's money stays
section("absent", () => {
  const run = (away: string[]) => { const c = crowd(new Case()); c.lateStakes = true; c.W.ask(c.seats.get("asker")!); ENDS["dead price, in a fall"](c); c.distribute(); c.drain(rng(5), away); return c; }, all = run([]);
  for (const who of ["pool", "winner", "loser", "ghost", "asker", "idle", "stake 1"]) { const c = run([who]), l = c.left(), place = who.startsWith("stake") ? "market: buffer" : who; books(c, `absent.${who}`);
    const others = [...all.paid].filter(([k]) => k !== who && !k.includes("fees")), same = others.every(([k, v]) => { const x = c.paid.get(k) ?? 0n; return x === v; });
    ok(`absent.${who}.the-others-get-the-same`, same, same ? "" : `${c.say(c.paid)} instead of ${c.say(all.paid)}`); ok(`absent.${who}.only-that-money-stays`, [...l.keys()].every((k) => k === place || k === "market: buffer") && (l.get(place) ?? 0n) >= (all.paid.get(who) ?? 0n), c.say(l));
    // and weeks later it is still there for its owner
    c.W.wait(10_000_000n); c.drain(rng(6)); ok(`absent.${who}.comes-back-much-later`, (c.paid.get(who) ?? 0n) === all.paid.get(who), `${usd(c.paid.get(who) ?? 0n)}, want ${usd(all.paid.get(who) ?? 0n)}; left ${c.say(c.left())}`); }
});

// 3. delete the market with money still in the portfolios, and make another one at its address
section("delete", () => {
  for (const again of [false, true]) { const id = `delete${again ? ".made-again" : ""}`, c = crowd(new Case({ stakes: [] })); c.W.ask(c.seats.get("asker")!); c.walk(80n * U); if (!c.dead().ok) throw new Error("op 14");
    const everybody = [...c.seats.keys(), "pool"]; c.drain(rng(2), everybody); ok(`${id}.a-stranger-deletes-it-with-everybody-away`, !c.alive(), `in the portfolios ${c.say(c.left())}`);
    if (again) { c.W.wait(5); c.W.market(Keypair.generate().publicKey, {}, c.p.l.market); ok(`${id}.another-market-there`, c.alive() && c.M().status === 0); }
    c.drain(rng(3)); ok(`${id}.everybody-takes-everything-out`, c.vault() === 0n, `${c.say(c.left())}; ${[...c.refusals].map(([k, v]) => `${k} x${v}`).join("; ")}`); }
});

// 4. a gift at a bad moment: one atom, or real money, into the insurance or the buffer, before a deposit and after the end
section("gifts", () => {
  for (const [pot, op] of [["insurance", 8], ["buffer", 24]] as const) for (const when of ["while it is open", "in the wind-down", "resolved, gains still owed", "resolved, all paid"] as const) { const id = `gifts.${pot}.${when}`, c = crowd(new Case({ stakes: [] })); c.walk(80n * U); const give = () => { try { c.W.donate(op, c.m, 5n * U); return true; } catch (e: any) { return String(e.message).split("\n")[0]; } };
    let r: any = null; if (when === "while it is open") r = give(); if (!c.dead().ok) throw new Error("op 14"); if (when === "in the wind-down") r = give();
    if (when.startsWith("resolved")) { for (let i = 0; i < 4; i++) for (const [n, f] of c.anybody()) if (n.startsWith("flatten") || n === "resolve") f(); if (c.M().status !== 2) throw new Error("not resolved"); if (when.endsWith("paid")) for (const [n, f] of c.anybody()) if (n.startsWith("claim")) f(); r = give(); }
    c.drain(rng(4)); console.log(`     ${id}: ${r === true ? "taken" : r}; left ${c.say(c.left())}; market ${c.alive() ? "cannot be deleted" : "deleted"}`); books(c, id); const v = c.vault(); if (pot === "buffer" && r === true) stuck(id, v, v === 5n * U && c.alive(), c.say(c.left())); else ok(`${id}.nothing-stays`, v === 0n && !c.alive(), c.say(c.left()));
    const want = pot === "buffer" || !when.startsWith("resolved"); ok(`${id}.${want ? "taken" : "refused"}`, want ? r === true : `${r}`.includes("101"), `${r}`); }
  // a gift that is there before the first stake belongs to nobody, and the first staker does not get it
  const c = new Case({ stakes: [], giftBuf: 5n * U }); c.stake(50n * U); c.lateStakes = true; if (!c.dead().ok) throw new Error("op 14"); c.drain(rng(22)); const got = c.paid.get("stake 0") ?? 0n; books(c, "gifts.before-the-first-stake");
  stuck("gifts.before-the-first-stake", c.vault(), c.vault() >= 5n * U && c.vault() <= 5n * U + 10_000n && got <= 50n * U, `the staker of $50 gets ${usd(got)}; ${usd(c.vault())} stays`);
});

// 5. the market never got a price: the creator's pool and the stakes are in already
section("half", () => {
  for (const end of [false, true]) { const W: any = new OrderWorld(), id = `half.${end ? "after-op-14" : "while-it-is-open"}`; W.fourParts(W.rc); const f = W.newFeed(1_000_000n * U), l = W.launched(f, { maxStaleness: STALE }), C = l.creator, m = l.market.publicKey, lp = Keypair.generate(), rcfg = rc.deriveRiskCfg(W.rc, m, C.publicKey)[0], [rcPda, bump] = rc.deriveRcPda(W.rc, rcfg);
    W.must(W.poolIx(l)); W.must([...rc.prepareCfgIxs(W.rc, { market: m, creator: C.publicKey, payer: C.publicKey, lamports: W.rent(rc.RC_CFG_SIZE) }), core.createProgramAccount({ payer: C.publicKey, account: lp.publicKey, programId: W.core, space: core.PORTFOLIO_SIZE, lamports: W.rent(core.PORTFOLIO_SIZE) }),
      rc.initRisk(W.rc, { cfg: rcfg, payer: C.publicKey, percolator: W.core, dex: W.dex, market: m, lpPortfolio: lp.publicKey, rcPda, bump, dials: W.dials(C.publicKey), launcherRecord: l.record.publicKey })], [C, lp]);
    W.must(W.payIx(6, lp.publicKey, C.publicKey, W.token(C.publicKey, 1_000n * U), 1_000n * U), [C]); const st = W.stake(l, 50n * U), tok = W.token(C.publicKey, 0n);
    if (end) { W.wait(STALE + 100n); const r = W.send(W.windDownIx(m)); ok(`${id}.anybody-ends-it`, r.ok, `${r.code}`); if (!W.send(W.resolveIx(m)).ok) ok(`${id}.resolve`, false); }
    const out = () => W.send(rc.lpWithdraw(W.rc, { cfg: rcfg, percolator: W.core, dex: W.dex, lpPortfolio: lp.publicKey, rcPda, lpAuth: C.publicKey, destTok: tok, mint: W.mint, vault: W.vault, tokenProgram: TOKEN, market: m, amount: 1_000n * U }), [C]);
    const early = out(); ok(`${id}.the-pool-is-locked-without-a-notice`, `${early.code}` === "1056", `${early.code}`); W.must(rc.notice(W.rc, { cfg: rcfg, creator: C.publicKey }), [C]); W.days(7);
    const r = out(); ok(`${id}.the-creator-takes-the-pool-out`, r.ok, `${r.code}`);
    W.must(st.ask(st.shares()), [st.k]); W.wait(1600); const q = W.send(st.take(st.shares()), [st.k]); ok(`${id}.the-staker-too`, q.ok && W.balance(W.vault) === 1_000n, `${q.code}; left ${usd(W.balance(W.vault))}`); }
});

// 5a. the first thousand shares of a buffer pool belong to nobody
section("locked-shares", () => { const c = new Case({ stakes: [50n * U] }); c.lateStakes = true; if (!c.dead().ok) throw new Error("op 14"); c.drain(rng(21)); stuck("locked-shares", c.vault(), c.vault() === 1_000n && c.alive(), `${usd(c.vault())}; the market account stays too`); });

// 5b. the feed is paused, or the relay halted, and never comes back
section("stopped", () => {
  for (const how of ["paused feed", "halted relay", "both price keys gone"] as const) { const id = `stopped.${how}`, c = crowd(new Case()), W = c.W; c.lateStakes = true; c.walk(80n * U);
    if (how === "paused feed") W.must(PF.setPause(W.pf, { signer: W.pausers[0].publicKey, feeds: [c.p.src.key], on: true }), [W.pausers[0]]); if (how === "halted relay") W.must(W.haltIx(c.p.l.oracleCfg.publicKey, true, W.registrar.publicKey), [W.registrar]);
    if (how === "both price keys gone") for (const i of [2, 1]) { const r = W.send(PF.removeKey(W.pf, { set: W.set_, signer: W.pfGuardian.publicKey, idx: i }), [W.pfGuardian]); if (!r.ok) console.log(`     removeKey ${i}: ${r.code}`); }
    const at = W.markOf(c.p); let why = ""; for (let i = 0; i < 5; i++) { try { const q = W.step(c.p, 90n * U, 12); why = q.ok ? "taken" : `${q.code}`; } catch (e: any) { why = String(e.message).split("\n")[0]; } } ok(`${id}.no-price-comes-through`, W.markOf(c.p) === at && why !== "taken", `mark ${usd(at)}, then ${usd(W.markOf(c.p))}: ${why}`);
    const r = c.dead(); ok(`${id}.op-14`, r.ok, `${r.code}`); c.drain(rng(11)); ok(`${id}.all-out`, [...c.left().keys()].every((k) => k === "market: buffer") && c.vault() <= 10_000n, c.say(c.left())); books(c, id); }
});

// 5c. coins sent past the programs: straight to the vault, and to the account that Distribute pays through
section("stray", () => {
  const c = new Case({ stakes: [] }), W = c.W; c.sit("a", 500n * U, 5n * U); W.patch(W.vault, (b: Buffer) => b.writeBigUInt64LE(b.readBigUInt64LE(64) + 9n * U, 64)); const t = W.payees(c.p.l); W.patch(t.transit, (b: Buffer) => b.writeBigUInt64LE(4n * U, 64)); const fees = c.M().rewardAccrued ?? 0n, r = W.send(W.distributeIx(c.p.l, t));
  ok("stray.distribute-works-beside-them", r.ok); console.log(`     fees ${usd(fees)}; the transit account holds ${usd(W.balance(t.transit))} afterwards, 4 were sent there`); if (!c.dead().ok) throw new Error("op 14"); c.drain(rng(12)); console.log(`     vault ${usd(c.vault())} with the market ${c.alive() ? "there" : "deleted"} and every record empty`);
  stuck("stray.sent-to-the-vault", c.vault(), c.vault() === 9n * U && c.sum(c.left()) === 0n, usd(c.vault())); stuck("stray.sent-to-the-transit-account", W.balance(t.transit), W.balance(t.transit) === 4n * U, usd(W.balance(t.transit)));
});

// 9. rent: what each account costs and which instruction gives it back
section("rent", () => {
  const c = crowd(new Case({ stakes: [] })), W = c.W, l = c.p.l, s = c.seats.get("idle")!, st = c.stake(5n * U); void st; const k: [string, PublicKey, string][] = [["market", c.m, ""], ["market record", l.record.publicKey, ""], ["relay cfg", l.oracleCfg.publicKey, ""], ["feed", c.p.src.key, ""], ["insurance pool (buffer)", l.pool, ""], ["risk cfg", c.p.rcfg, ""], ["portfolio of the pool", c.p.lp, ""], ["seat", s.seat, "op 19"], ["portfolio of a seat", s.pfl, "op 19"], ["taker record", rc.deriveTakerRec(W.rc, c.p.rcfg, s.pfl)[0], ""], ["stake receipt", c.stakers[0].receipt.publicKey, "op 3"]];
  c.walk(80n * U); if (!c.dead().ok) throw new Error("op 14"); const size = new Map(k.map(([n, a]) => [n, W.data(a).length as number])), was = new Map(k.map(([n, a]) => [n, W.get(a)!.lamports as bigint])); c.lateStakes = true; c.drain(rng(13));
  let lost = 0; for (const [n, a, op] of k) { const g = W.get(a), sol = W.rent(size.get(n)!) / 1e9, gone = !g; if (!gone && n !== "taker record" && n !== "market") lost += sol; console.log(`     ${n}: ${size.get(n)} bytes, ${sol.toFixed(6)} SOL, ${gone ? "given back" : "stays"}`); if (!op) stuck(`rent.${n}`, gone ? 0n : (g!.lamports as bigint), !gone && g!.lamports >= was.get(n)!, `${sol.toFixed(6)} SOL`); else ok(`rent.${n}.given-back`, gone); }
  console.log(`     stays for ever for each market, without the market account and the taker records: ${lost.toFixed(6)} SOL; market account ${(W.rent(size.get("market")!) / 1e9).toFixed(6)}; split's transit account 165 bytes ${(W.rent(165) / 1e9).toFixed(6)}`);
});

// 6. wishes and forced closes that are open when the market ends. The pool is at its stop, so op 21 really marks the seat
section("wishes", () => {
  for (const kind of ["own wish", "closed by the pool", "both"] as const) for (const end of ["wind-down", "deleted"] as const) { const id = `wishes.${kind}.${end}`, c = new Case({ pool: 5_000n * U, stakes: end === "deleted" ? [] : undefined }), W = c.W; c.lateStakes = true; c.sit("winner", 900n * U, 9n * U); const s = c.seats.get("winner")!;
    for (let i = 0; i < 300 && c.walk(400n * U, 1, true) < 390n * U; i++); W.wait(c.M().maxStaleness);
    if (kind !== "closed by the pool") { const r = W.ask(s); if (!r.ok) throw new Error(`ask ${r.code}`); } if (kind !== "own wish") { const r = W.closeWinner(s); if (!r.ok) throw new Error(`op 21 ${r.code}`); }
    const w = W.seatOf(s), want = kind !== "own wish"; ok(`${id}.the-state-is-there`, w.asked && w.forced === want && (kind !== "both" || w.askQty !== 0n), `asked ${w.asked}, forced ${w.forced}, own quantity ${w.askQty}, mark ${usd(W.markOf(c.p))}`);
    W.wait(1); const r = W.send(core.startWindDown(W.core, { market: c.m })); if (!r.ok) throw new Error(`op 14 ${r.code}`); const first = W.takeOut(s, U); console.log(`     ${id}: money out right after the end: ${first.ok ? "lands" : first.code}`); if (first.ok) c.add("winner", U);
    c.drain(rng(7)); ok(`${id}.both-seats-out-and-gone`, !W.get(s.seat) && !c.F(s.pfl) && [...c.left().keys()].every((x) => x === "market: buffer"), `${c.say(c.paid)}; left ${c.say(c.left())}; ${[...c.refusals].map(([a, v]) => `${a} x${v}`).join("; ")}`); books(c, id); }
});

// 7. one speck of a position: before the notice has run out nothing leaves the pool; after it anybody may close the speck, and the creator leaves while the price lives
section("locked", () => {
  const c = new Case(), W = c.W; c.sit("speck", 200n * U, 1n); const says = () => { const r = c.lpOut(U)!; return r.ok ? "lands" : `${r.code}`; }, end = () => { const r = W.send(core.startWindDown(W.core, { market: c.m })); return r.ok ? "lands" : `${r.code}`; };
  const live = () => { for (let i = 0; i < 40; i++) W.step(c.p, 100n * U, 100); }, row = (id: string, five: string) => { const a = says(), b = end(); ok(`locked.${id}`, a === five && b === "105", `op 5 ${a}, op 14 ${b}`); };
  live(); row("no-money-out-without-a-notice", "1056");
  const n = c.notice(); ok("locked.the-notice-is-taken", n.ok, `${n.code}`); const at = c.lock()!.end!; W.clock(W.slot, at - 1n); row("nor-one-second-before-its-end", "1056");
  W.clock(W.slot, at); live(); row("then-it-waits-for-the-open-seat", "1036");
  const q = W.under(c.p, [c.seats.get("speck")!]); ok("locked.anybody-closes-the-speck-after-the-end", q.ok, `${q.code}`); row("the-creator-leaves-while-the-price-lives", "lands"); ok("locked.the-market-runs-on", c.M().status === 0);
  if (!c.dead().ok) throw new Error("op 14"); c.drain(rng(8)); ok("locked.the-end-of-the-price-frees-it", c.vault() <= 10_000n, c.say(c.left())); books(c, "locked");
});

// 8. fees that arrive after a staker has asked to leave. A request fixes the most that it pays only while the market runs or winds down (docs/buffer-exits.md):
// in a resolved market everybody gets their shares' part. Every amount here is to the atom. "early", "late", "one stays": the market is resolved before anybody takes.
// "running": both take before the market ends, and what came in after their requests stays for ever. "again": the same, but they cancel and ask again first.
// "unpaid": resolved, and they take before Distribute: the fees that wait are not theirs yet. The limit of a request is rounded down when it is made,
// so in "again" the one who takes last gets an atom less than what is there for him
/** the payouts and what is left, if the stakes of these shares leave in this order from `cash`, each at most its `most` */
const leave = (cash: bigint, total: bigint, shares: bigint[], order: number[], most?: bigint[]) => { const pays: bigint[] = []; for (const i of order) { let p = (shares[i] * cash) / total; if (most && most[i] < p) p = most[i]; pays[i] = p; cash -= p; total -= shares[i]; } return { pays, left: cash }; };
section("lastfees", () => {
  for (const how of ["early", "late", "one stays", "again", "running", "unpaid"] as const) {
    const c = new Case({ stakes: [U, 100n * U], pool: 100_000n * U }), W = c.W, id = `lastfees.${how}`, sh: bigint[] = c.stakers.map((x) => x.shares()), total = sh[0] + sh[1] + 1_000n, order = [1, 0];
    c.lateStakes = how === "late"; for (const n of ["a", "b", "c", "d"]) c.sit(n, 3_000n * U);
    const act = (i: number) => { if (!c.staker(i)) throw new Error(`stake ${i}: ${[...c.refusals.keys()].join("; ")}`); };
    const at = c.M().buffer; if (how !== "late") for (const i of order) if (how !== "one stays" || i > 0) act(i);
    for (let i = 0; i < 6; i++) for (const n of ["a", "b", "c", "d"]) { c.trade(n, 50n * U); W.wait(2); c.trade(n, -50n * U, true); }
    const fees: bigint = c.M().rewardAccrued ?? 0n, part = (fees * 16n) / 100n, end = () => { if (!c.dead().ok) throw new Error("op 14"); for (let i = 0; i < 4; i++) for (const [n, f] of c.anybody()) if (n.startsWith("flatten") || n === "resolve") f(); if (c.M().status !== 2) throw new Error("not resolved"); };
    const runs = how === "running" || how === "again";
    if (!runs) end(); if (how !== "unpaid") c.distribute();
    const cash: bigint = c.M().buffer;
    if (how === "again") for (const i of order) { if (!c.askAgain(i)) throw new Error("cancel"); act(i); }
    if (how === "late") for (const i of order) act(i);
    if (how === "late" || how === "again") W.wait(1600);
    if (how === "running") W.wait(1600);
    for (const i of order) { if (how === "one stays" && i === 0) { act(0); W.wait(1600); } act(i); }
    const status = c.M().status, want = leave(cash, total, sh, order, runs ? sh.map((x) => (x * (how === "again" ? cash : at)) / total) : undefined), paid = [0, 1].map((i) => c.paid.get(`stake ${i}`) ?? 0n);
    if (how === "unpaid") c.distribute(); if (runs) end(); c.drain(rng(9)); books(c, id);
    const left = c.left().get("market: buffer") ?? 0n, why = `fees ${usd(fees)}, buffer's part ${usd(part)}; stake 0 ${usd(paid[0])}, stake 1 ${usd(paid[1])}; ${usd(left)} stays`;
    ok(`${id}.each-stake-gets-exactly-this`, paid[0] === want.pays[0] && paid[1] === want.pays[1] && status === (runs ? 0 : 2) && cash === at + (how === "unpaid" ? 0n : part), `${why}; want ${want.pays.map(usd).join(" and ")}, cash ${usd(cash)}, status ${status}`);
    stuck(id, left, left === want.left, why);
  }
});

// 8b. fees that are earned already but wait in the market when the only staker asks to leave: the limit of a request counts them, so a Distribute in front of the request changes nothing
section("askfirst", () => {
  const got = [false, true].map((first) => { const c = new Case({ stakes: [100n * U], pool: 100_000n * U }), W = c.W, sh: bigint = c.stakers[0].shares(); for (const n of ["a", "b", "c", "d"]) c.sit(n, 3_000n * U); for (let i = 0; i < 6; i++) for (const n of ["a", "b", "c", "d"]) { c.trade(n, 50n * U); W.wait(2); c.trade(n, -50n * U, true); }
    const fees: bigint = c.M().rewardAccrued ?? 0n; if (first) c.distribute(); c.staker(0); W.wait(1600); if (!first) c.distribute(); const st = c.M().status; c.staker(0); return { st, fees, want: leave(100n * U + (fees * 16n) / 100n, sh + 1_000n, [sh], [0]), pays: c.paid.get("stake 0") ?? 0n, left: c.M().buffer as bigint }; });
  const why = `a running market, ${usd(got[0].fees)} of fees wait: asked alone the staker of $100 gets ${usd(got[0].pays)}, with Distribute in front ${usd(got[1].pays)}; ${usd(got[0].left)} and ${usd(got[1].left)} stay`;
  ok("askfirst.asking-before-the-payout-loses-nothing", got.every((x) => x.st === 0 && x.pays === x.want.pays[0]), why);
  stuck("askfirst", got[0].left, got.every((x) => x.left === x.want.left), why);
});

// 8c. a debt that is there but not booked yet, and a staker whose wait is over: who is first, the staker's withdrawal or the close of the broke seat?
section("ahead", () => {
  const got = [true, false].map((first) => { const c = new Case({ stakes: [300n * U] }), W = c.W; c.sit("winner", 900n * U, -20n * U); c.sit("broke", 430n * U, 15n * U); c.staker(0); W.wait(1600); c.walk(60n * U); const at = usd(W.markOf(c.p)); if (!c.dead().ok) throw new Error("op 14");
    const flat = c.anybody().find(([n]) => n === "flatten broke")![1]; const took = first ? c.staker(0) : null; flat(); if (!first) c.staker(0); c.drain(rng(3)); const g = (k: string) => c.paid.get(k) ?? 0n; books(c, `ahead.${first ? "staker" : "close"}-first`); return { at, took, stake: g("stake 0"), winner: g("winner"), pool: g("pool"), broke: g("broke"), gone: !c.alive() }; });
  ok("ahead.a-buffer-that-a-debt-has-emptied-lets-the-market-go", got[0].gone && !got[1].gone, `deleted: staker first ${got[0].gone}, close first ${got[1].gone}`);
  const say = (x: (typeof got)[0]) => `staker ${usd(x.stake)}, winner ${usd(x.winner)}, pool ${usd(x.pool)}, broke seat ${usd(x.broke)}`;
  ok("ahead.the-order-decides-who-bears-the-debt", got[0].stake === 299_999_000n && got[0].winner === 1_491_501_000n && got[1].stake === 113_499_621n && got[1].winner === 1_678_000_000n && got[0].pool === got[1].pool, `mark ${got[0].at}; staker first: ${say(got[0])}; broke seat closed first: ${say(got[1])}`);
});

// 8d. what the order of the page is for: a debt closed while the market still waits for its end, a payout in front of the last price, and the mark at which everybody is closed
section("before", () => {
  // the price has just stopped, a staker asks at once. His wait is 1,500 slots, the market's 9,000: who waits with the close until the wind-down finds the buffer empty
  const debt = [true, false].map((early) => { const c = new Case({ stakes: [300n * U] }), W = c.W; c.sit("winner", 900n * U, -20n * U); c.sit("broke", 430n * U, 15n * U); c.walk(60n * U); c.staker(0);
    const close = () => W.send(core.liquidatePortfolio(W.core, { dex: W.dex, portfolio: c.seats.get("broke")!.pfl, markets: [c.m] })); let at = "", late = ""; if (early) { const r = close(); at = r.ok ? "taken" : `${r.code}`; } const st = c.M().status;
    W.wait(1600); c.staker(0); W.wait(c.M().maxStaleness); if (!early) late = `${close().code}`; if (!c.dead().ok) throw new Error("op 14"); c.drain(rng(3)); books(c, `before.debt.${early ? "closed-at-once" : "closed-after-the-wait"}`); const g = (k: string) => c.paid.get(k) ?? 0n; return { at, late, st, stake: g("stake 0"), winner: g("winner"), pool: g("pool") }; });
  const say = (x: (typeof debt)[0]) => `staker ${usd(x.stake)}, winner ${usd(x.winner)}, pool ${usd(x.pool)}`;
  ok("before.a-broke-position-can-be-closed-while-the-market-waits", debt[0].at === "taken" && debt[0].st === 0, `op 12 ${debt[0].at}, status ${debt[0].st}`); ok("before.not-between-the-wait-and-the-wind-down", debt[1].late === "106", debt[1].late);
  ok("before.closed-at-once-the-buffer-pays", debt[0].stake < debt[1].stake && debt[0].winner + debt[0].pool > debt[1].winner + debt[1].pool, `at once: ${say(debt[0])}; after the wait: ${say(debt[1])}`);
  // fees wait, the price has stopped, somebody stakes as much as is there. Paid out before, he gets his money back and no more; paid out after the end, he gets half of the stakers' part
  const late = [true, false].map((first) => { const c = new Case({ stakes: [U, 100n * U], pool: 100_000n * U }), W = c.W; c.lateStakes = true; for (const n of ["a", "b", "c", "d"]) c.sit(n, 3_000n * U); for (let i = 0; i < 6; i++) for (const n of ["a", "b", "c", "d"]) { c.trade(n, 50n * U); W.wait(2); c.trade(n, -50n * U, true); }
    const part = ((c.M().rewardAccrued ?? 0n) * 16n) / 100n; if (first) c.distribute(); W.wait(100); const put: bigint = c.M().buffer; c.stake(put); if (!c.dead().ok) throw new Error("op 14"); for (let i = 0; i < 4; i++) for (const [n, f] of c.anybody()) if (n.startsWith("flatten") || n === "resolve") f(); c.distribute(); c.drain(rng(9)); books(c, `before.fees.${first ? "paid-before-the-end" : "paid-after-it"}`); return { part, won: (c.paid.get("stake 2") ?? 0n) - put }; });
  const near = (a: bigint, b: bigint) => a - b < 1_000n && b - a < 1_000n; ok("before.paid-out-first-a-newcomer-gets-none-of-the-fees", near(late[0].won, 0n), usd(late[0].won)); ok("before.paid-out-late-he-gets-half-of-the-stakers-part", late[1].part > U && near(late[1].won, late[1].part / 2n), `${usd(late[1].won)} of ${usd(late[1].part)}`);
  // the source has gone to 70, the mark follows in steps and has not got there when the price stops: a long of 5 is closed at the mark
  const ends = [3, 200].map((looks) => { const c = new Case(); c.sit("a", 900n * U, 5n * U); c.sit("b", 900n * U, -5n * U); c.lateStakes = true; c.walk(70n * U, looks); const mark: bigint = markNow(c); if (!c.dead().ok) throw new Error("op 14"); c.drain(rng(4)); return { mark, a: c.paid.get("a") ?? 0n }; });
  ok("before.who-stays-is-closed-at-the-last-mark", ends[0].mark > 90n * U && ends[1].mark === 70n * U && near(ends[0].a - ends[1].a, 5n * (ends[0].mark - ends[1].mark)), `the source at $70; mark ${usd(ends[0].mark)}: a long of 5 gets ${usd(ends[0].a)}; mark ${usd(ends[1].mark)}: ${usd(ends[1].a)}`);
});

// 8e. steps 2 and 3 of the page: `Distribute` and the close of the broke seats in one transaction, by Core's op 12 or the controller's op 22. The stakers' part of the fees that wait is $39.28, the debt $186.50 (mark 60) or $21.50 (mark 71).
// "close first": the close, then `Distribute`. "apart": `Distribute`, then the close, in two transactions. ORDER=close-first or ORDER=apart runs the page's rows that way: those that the page's order is for are red then
type How = "page" | "close first" | "apart";
const PAGE: How = process.env.ORDER === "close-first" ? "close first" : process.env.ORDER === "apart" ? "apart" : "page";
type Pay = { stakes: bigint[]; how: How; /** a stake that comes as soon as it can after the first step */ put?: bigint; /** or in front of both */ front?: bigint; by?: 12 | 22; /** closed after op 14 */ down?: boolean; to?: bigint; /** a second broke seat, with a debt of $46.60 */ two?: boolean; /** the first staker has asked and waited: he takes between the steps where he can, else in front of them */ ready?: boolean };
const payout = (o: Pay) => {
  const c = new Case({ stakes: o.stakes.map((x) => x * U), pool: 100_000n * U }), W = c.W, to = (o.to ?? 60n) * U; c.sit("winner", 900n * U, o.two ? -25n * U : -20n * U); c.sit("broke", 430n * U, 15n * U); if (o.two) c.sit("broke too", 200n * U, 6n * U); for (const n of ["a", "b", "c", "d"]) c.sit(n, 3_000n * U);
  for (let i = 0; i < 6; i++) for (const n of ["a", "b", "c", "d"]) { c.trade(n, 50n * U); W.wait(2); c.trade(n, -50n * U, true); }
  // op 22 closes these seats on any day; here the creator's date has passed, as where the site offers it
  if (o.by === 22) { if (!c.notice().ok) throw new Error("op 24"); W.clock(W.slot, c.lock()!.end!); for (let i = 0; i < 20; i++) W.step(c.p, 100n * U, 12); }
  const must = (r: any, what: string) => { if (!r.ok) throw new Error(`${what} ${r.code}`); }, take = () => { if (!c.staker(0)) throw new Error(`stake 0: ${[...c.refusals.keys()].join("; ")}`); };
  if (o.ready) { take(); W.wait(1_600); } c.lateStakes = true; c.walk(to); if (markNow(c) !== to) throw new Error(`mark ${usd(markNow(c))}`); if (o.down) must(c.dead(), "op 14");
  const part = ((c.M().rewardAccrued ?? 0n) * 16n) / 100n, seats = ["broke", "broke too"].flatMap((n) => c.seats.get(n) ?? []), came: Staker[] = []; let won = 0n, refused = "";
  const come = (a?: bigint) => { if (a) try { came.push(Object.assign(W.stake(c.p.l, a * U), { put_: a * U, asked: false }) as Staker); } catch (e: any) { refused = String(e.message).split("\n")[0]; } };
  const close = o.by === 22 ? [ord.closeUnder(W.at(c.p), { relayCfg: c.p.l.oracleCfg.publicKey, source: c.p.src.key, seats: seats.map((s) => ({ seat: s.seat, portfolio: s.pfl })) })] : seats.map((s) => core.liquidatePortfolio(W.core, { dex: W.dex, portfolio: s.pfl, markets: [c.m] })), t = W.payees(c.p.l), pay = W.distributeIx(c.p.l, t);
  const go = (ixs: any[], what: string) => must(W.send(ixs.flat()), what), early = () => { if (!o.ready) return; c.lateStakes = false; take(); c.lateStakes = true; };
  come(o.front); if (o.how !== "apart") early();
  if (o.how === "page") go([pay, ...close], "Distribute and the close"); else { go(o.how === "apart" ? [pay] : close, "the first step"); if (o.how === "apart") early(); come(o.put); go(o.how === "apart" ? close : [pay], "the second step"); } if (o.how === "page") come(o.put);
  if (seats.some((s) => W.size(c.p, s) !== 0n)) throw new Error("a broke seat is open"); const status: number = c.M().status, pool: bigint = c.F(c.p.lp)!.capital;
  for (const x of came) { const n = x.shares() as bigint; W.must(x.ask(n), [x.k]); for (let i = 0; i < 16; i++) W.step(c.p, to, 100); const b = W.balance(x.tok); W.must(x.take(n), [x.k]); won += W.balance(x.tok) - b - x.put_; }
  if (status === 0) must(c.dead(), "op 14"); c.drain(rng(3)); const g = (k: string) => c.paid.get(k) ?? 0n; return { part, status, won, refused, pool, stake: g("stake 0"), stays: g("stake 1"), winner: g("winner"), creator: W.balance(t.creator) as bigint };
};
const near = (a: bigint, b: bigint, by = 1_000n) => a - b < by && b - a < by, most = (x: bigint) => (x > 0n ? x : 0n), DEBT = 186_500_000n, PART = 39_280_000n, FULL = 1_678_000_000n;
section("payout", () => {
  const say = (x: ReturnType<typeof payout>) => `staker ${usd(x.stake)}, winner ${usd(x.winner)}, status ${x.status}`;
  // a stake that comes between the two steps, or after the one transaction
  for (const by of [12, 22] as const) for (const put of [10n, 100n]) { const id = `payout.op-${by}.a-new-stake-of-${put}`, page = payout({ stakes: [190n], how: PAGE, put, by }), other = payout({ stakes: [190n], how: "close first", put, by });
    ok(`${id}.gets-none-of-the-fees`, page.part === PART && page.won <= 0n && near(page.stake, 190n * U + PART - DEBT) && page.winner === FULL, `${say(page)}, the new stake ${usd(page.won)}`);
    ok(`${id}.close-first`, near(other.stake, put === 10n ? 13_683_631n : 4_828_284n) && near(other.won, put === 10n ? 29_096_296n : 37_951_690n) && other.winner === FULL, `${say(other)}, the new stake ${usd(other.won)}`); }
  // what the order does not do: a stake that is there before `Distribute` has its part of the fees, and of the debt
  for (const [to, want] of [[60n, -7_361_000n], [71n, 889_000n]] as const) { const x = payout({ stakes: [190n], how: PAGE, front: 10n, to }); ok(`payout.a-stake-in-front.mark-${to}`, near(x.won, want), `the new stake ${usd(x.won)}, ${say(x)}`); }
  // once the close has ended the market nobody can stake
  const late = payout({ stakes: [170n], how: "close first", put: 10n }); ok("payout.no-new-stake-once-the-close-has-ended-the-market", late.status === 1 && late.refused.includes("101") && near(late.stake, PART), `${late.refused}; ${say(late)}`);
});
// who bears the debt: the buffer with the fees in it, and only then the winners. A debt as large as the buffer or larger ends the market (status 1)
section("bears", () => {
  const say = (x: ReturnType<typeof payout>) => `staker ${usd(x.stake)}, winner ${usd(x.winner)}, creator ${usd(x.creator)}, pool ${usd(x.pool)}, status ${x.status}`;
  for (const how of ["op-12", "op-22", "op-12-in-the-wind-down"] as const) { let base = 0n; for (const stake of [190n, 170n, 100n, 0n]) { const id = `bears.${how}.stake-${stake}`, down = how === "op-12-in-the-wind-down", by = how === "op-22" ? 22 : 12, stakes = stake ? [stake] : [], page = payout({ stakes, how: PAGE, by, down }), other = payout({ stakes, how: "close first", by, down }), has = stake * U, part = stake ? PART : 0n; if (stake === 190n) base = page.pool;
    ok(`${id}.the-buffer-pays-with-the-fees-in-it`, near(page.stake, most(has + part - DEBT)) && near(page.winner, FULL - most(DEBT - has - part)) && page.status === (down || has + part <= DEBT ? 1 : 0) && page.pool === base + PART - part, say(page));
    ok(`${id}.close-first`, near(other.stake, most(has - DEBT) + part) && near(other.winner, FULL - most(DEBT - has)) && other.status === (down || has <= DEBT ? 1 : 0) && other.creator === page.creator && other.pool === page.pool, say(other)); } }
});
// a staker whose wait is over, and one who stays (the first 1,000 shares belong to nobody: $0.001 of what he asks for); and two broke seats, each with a debt smaller than the buffer, together larger
section("waited", () => {
  const say = (x: ReturnType<typeof payout>) => `the one who leaves ${usd(x.stake)}, the one who stays ${usd(x.stays)}, winner ${usd(x.winner)}`, stakes = [120n, 50n], page = payout({ stakes, how: PAGE, ready: true }), first = payout({ stakes, how: "close first", ready: true }), apart = payout({ stakes, how: "apart", ready: true });
  ok("waited.in-one-transaction-he-leaves-without-the-fees", near(page.stake, 120n * U, 2_000n) && page.stays === 0n && near(page.winner, FULL - DEBT + 50n * U + PART, 2_000n), say(page)); ok("waited.close-first", near(first.stake, 120n * U, 2_000n) && near(first.stays, PART) && near(first.winner, FULL - DEBT + 50n * U, 2_000n), say(first));
  ok("waited.apart-he-takes-his-part-of-them-along", near(apart.stake, 147_726_000n, 2_000n) && apart.stays === 0n && near(apart.stake - page.stake, page.winner - apart.winner), say(apart));
  const two = payout({ stakes: [220n], how: PAGE, two: true }), old = payout({ stakes: [220n], how: "close first", two: true }), both = DEBT + 46_600_000n; ok("waited.two-debts-count-together", near(two.stake, 220n * U + two.part - both) && near(old.stake, two.part) && near(two.winner - old.winner, both - 220n * U), `debts ${usd(both)}, part ${usd(two.part)}: staker ${usd(two.stake)}, winner ${usd(two.winner)}; close first ${usd(old.stake)}, ${usd(old.winner)}`);
});

// 8f. the mark after a broke seat was closed in Core: it stands until somebody looks when the other side that was cut is the pool's, and goes on by itself when it is a trader's
section("stands", () => {
  for (const [short, stands] of [[0n, true], [10n, true], [15n, false], [20n, false]] as const) { const c = new Case(), W = c.W; if (short) c.sit("winner", 900n * U, -short * U); c.sit("broke", 430n * U, 15n * U); c.walk(65n * U); const r = W.send(core.liquidatePortfolio(W.core, { dex: W.dex, portfolio: c.seats.get("broke")!.pfl, markets: [c.m] })); if (!r.ok) throw new Error(`op 12 ${r.code}`);
    const go = (n: number) => { for (let i = 0; i < n; i++) W.step(c.p, 50n * U, 12); return markNow(c); }, a = markNow(c), b = go(26), look = W.look(c.p), d = go(6); ok(`stands.a-trader-short-${short}-of-15`, a === 65n * U && (b === a) === stands && look.ok && d < b, `mark ${usd(a)}, 26 prices later ${usd(b)}, after a look and 6 more ${usd(d)}`); }
});

// 11. a small market: 130 in the pool, 50 in the buffer, our seat of 20 with a position of 5; a stranger with the rest of the room, and one with a speck who never comes back
section("small", () => {
  for (const [how, to] of [["quiet", 100n], ["up", 130n], ["down", 70n]] as const) { const c = new Case({ pool: 130n * U, stakes: [50n * U] }), W = c.W; c.lateStakes = true; c.sit("ours", 20n * U, 50_000n); c.sit("stranger", 20n * U, -150_000n); c.sit("speck", U, 1n); c.walk(to * U, 100); const at = usd(W.markOf(c.p)); if (!c.dead().ok) throw new Error("op 14"); const t0 = W.slot as bigint; c.drain(rng(14), ["speck"]);
    const got = (k: string) => c.paid.get(k) ?? 0n; /* to the atom what the page says: who got how much goes by the price */ ok(`small.${how}.the-sums-of-the-page`, got("stake 0") === 50_004_599n && got("pool") === { quiet: 130_225_802n, up: 133_225_772n, down: 127_225_832n }[how] && got("ours") === { quiet: 19_945_000n, up: 21_445_000n, down: 18_445_000n }[how]); ok(`small.${how}`, [...c.left().keys()].every((k) => k === "speck" || k === "market: buffer") && (c.left().get("market: buffer") ?? 0n) <= 10_000n, `mark ${at}; pool ${usd(got("pool"))}, buffer ${usd(got("stake 0"))}, our seat ${usd(got("ours"))}, stranger ${usd(got("stranger"))}, fees ${usd(got("creator's fees") + got("protocol's fees"))}; stays ${c.say(c.left())}; at most ${W.slot - t0} slots after op 14, which was possible ${c.M().maxStaleness} slots after the last price`); books(c, `small.${how}`); }
});

// 10. random markets: FROM..FROM+SEEDS. Random money, crowds, prices, keeper or none, broke seats closed in Core; ended; drained in two random orders
section("random", () => {
  const from = Number(process.env.FROM ?? 1), t0 = Date.now(), max = Number(process.env.SECS ?? 50) * 1000; let runs = 0, markets = 0, held = 0, gifts = 0, cuts = 0, debts = 0, top = 0n, topId = "", ref = new Map<string, number>(), ahead = 0; const failed = bad;
  for (let seed = from; seed < from + SEEDS && Date.now() - t0 < max; seed++) { let was: bigint[] = [], moved = 0n;
    for (const d of [1, 2]) { const R = rng(seed * 7919), pick = (a: number, b: number) => a + Math.floor(R() * (b - a + 1)), id = `random.${seed}.${d}`, stakes = Array.from({ length: pick(0, 3) }, () => BigInt(pick(1, 400)) * U);
      const c = new Case({ pool: BigInt(pick(2, 60)) * 1_000n * U, stakes, giftIns: R() < 0.3 ? BigInt(pick(1, 50)) * U : undefined, giftBuf: R() < 0.3 ? BigInt(pick(1, 30)) * U : undefined, three: R() < 0.2, terms: R() < 0.5 ? { fundingCfg: (3600n << 48n) | (5n << 32n) } : {} }), W = c.W, keeper = R() < 0.5, n = pick(2, 8); let px = 100n * U;
      for (let i = 0; i < n; i++) c.sit(`s${i}`, BigInt(pick(50, 2_000)) * U + BigInt(pick(0, 999_999)));
      for (let step = 0; step < pick(3, 14) && c.M().status === 0; step++) {
        for (const [name, s] of c.seats) if (R() < 0.5) { const q = W.size(c.p, s) as bigint, close = q !== 0n && R() < 0.4; W.fast(s, { buys: close ? q < 0n : R() < 0.5, qty: close ? (R() < 0.5 ? (1n << 64n) - 1n : BigInt(pick(1, 5_000_000))) : BigInt(pick(1, 30_000_000)), ro: close }, { px: W.markOf(c.p) }); if (R() < 0.15) { const f = c.F(s.pfl)!; const b = W.balance(s.tok); if (f.capital > 2n && W.takeOut(s, f.capital / BigInt(pick(2, 4))).ok) c.add(name, W.balance(s.tok) - b); } }
        px = (px * BigInt(pick(55, 170))) / 100n; if (px < U) px = U; for (let i = 0, g = pick(1, 45); i < g && c.M().status === 0; i++) { W.step(c.p, px, pick(2, 30)); if (keeper) { W.look(c.p); for (const s of c.seats.values()) if (W.size(c.p, s) !== 0n) { W.under(c.p, [s]); if (R() < 0.3) { W.closeWinner(s); W.settleAsk(s); } } } }
        if (R() < 0.5) for (const [, k] of c.portfolios()) if (c.leg(k)) { const r = W.send(core.liquidatePortfolio(W.core, { dex: W.dex, portfolio: k, markets: [c.m] })); if (r.ok) debts++; } if (R() < 0.3) for (const [, k] of c.portfolios()) if (c.leg(k)) W.send([W.refreshOf(k), core.clearDeadLeg(W.core, { market: c.m, portfolio: k })]);
        if (R() < 0.3) c.distribute(); if (R() < 0.15 && c.stakers.length) c.staker(pick(0, c.stakers.length - 1)); if (R() < 0.2) { const s = [...c.seats.values()][pick(0, n - 1)]; W.ask(s); } W.wait(pick(1, 400)); }
      c.early = c.stakers.filter((x) => x.asked).length; { const m = c.M(); if (m.rawBasisLong !== m.oiLong || m.rawBasisShort !== m.oiShort) cuts++; if (m.status === 0 && !c.dead().ok) { ok(`${id}.op-14`, false); continue; } }
      if (process.env.TRACE) c.show(`end of ${id}`); if (d === 1) { markets++; if (c.portfolios().some(([, k]) => (c.leg(k)?.side ?? 0) !== 0)) held++; }
      c.drain(rng(seed * 31 + d), [], { skip: d === 1 ? 0 : 0.6 }); runs++; const l = c.left(), b = l.get("market: buffer") ?? 0n, inn = c.sum(c.put), out = c.sum(c.paid) + c.vault(); if (!stakes.length) { gifts++; if (b > (c.put.get("gift to the buffer") ?? 0n)) ok(`${id}.more-than-the-gift-in-a-pool-without-stakes`, false, usd(b)); } else if (b > top) { top = b; topId = `${id}, stakes ${usd(stakes.reduce((x, y) => x + y, 0n))}, gift ${usd(c.put.get("gift to the buffer") ?? 0n)}, asked before the end ${c.early}`; } for (const [k, v] of c.refusals) { const x = k.replace(/ (s\d|pool|\d)/, ""); ref.set(x, (ref.get(x) ?? 0) + v); }
      if (c.vault() !== c.sum(l)) ok(`${id}.books`, false, `${c.vault()} ${c.say(l)}`); if (inn !== out) ok(`${id}.what-went-in-came-out-or-is-there`, false, `${usd(inn)} in, ${usd(out)} out`); if (![...l.keys()].every((k) => k === "market: buffer")) ok(`${id}.stuck`, false, `${c.say(l)}; status ${c.alive() ? c.M().status : "deleted"}; ${[...c.refusals].map(([k, v]) => `${k} x${v}`).join("; ")}`);
      if (c.alive() && c.M().status !== 2) ok(`${id}.not-resolved`, false, `status ${c.M().status}`); if ([...c.seats.values()].some((s) => W.get(s.seat) || W.get(s.pfl))) ok(`${id}.a-seat-is-left`, false, [...c.refusals].map(([k, v]) => `${k} x${v}`).join("; "));
      const seats = [...c.seats.keys()].map((k) => c.paid.get(k) ?? 0n); moved += c.bufferMoved;
      // a seat gets the same in both orders, but for what the buffer won or lost before the last debt was closed (section `ahead`): never more than that
      if (d === 1) was = seats; else { const by = seats.reduce((x, y, i) => x + (y > was[i] ? y - was[i] : was[i] - y), 0n); if (by > moved) ok(`${id}.a-seat-gets-another-sum-in-another-order`, false, `${was} / ${seats}; the buffer moved by ${moved}`); else if (by) ahead++; } }
  }
  console.log(`     ${markets} markets from seed ${from}, ${held} of them with a position at the end, ${runs} drains (two of each market; the next three numbers count drains), ${cuts} with a cut side at the end, ${debts} broke seats closed in Core; ${gifts} drains without stakes (what stays there is a gift at most); ${ahead} where the seats' money depends on who was first, a staker or the close of a debt; else most left in a buffer ${usd(top)} (${topId}); refusals on the way out: ${[...ref].sort((a, b) => b[1] - a[1]).slice(0, 14).map(([k, v]) => `${k} x${v}`).join("; ")}`); ok("random.no-coin-outside-the-buffer", bad === failed && runs === 2 * markets && markets >= Math.min(SEEDS, 50) && 10 * held >= markets, `${markets} markets, ${held} with a position, ${runs} drains`);
});
for (const n of ONLY) if (!names.includes(n)) ok(`no-section-${n}`, false, `there are ${names.join(", ")}`);
console.log(`empty-all: ${good} ok / ${bad} failed`); process.exit(bad || !good ? 1 : 0);
