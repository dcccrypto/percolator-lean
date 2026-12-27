/**
 * What the programs themselves hold when the homes of price keys are taken over: five keys of which three make a price, two of them stolen; what one stolen power key can do; how a key moves to another home without a gap.
 * The servers that run in the homes: homes.ts.
 */
import { Keypair, PublicKey, TransactionMessage, VersionedTransaction } from "@solana/web3.js";
// @ts-ignore a directory chosen by run.sh
import { OrderWorld } from "@litesvm/orderworld.js";
// @ts-ignore
import { check, finish, U } from "@litesvm/world.js";
import * as PF from "../../client/pushfeed.js";
import { setPush } from "../../client/feedrelay.js";

let seed = 7; const rnd = () => ((seed = (Math.imul(seed, 1103515245) + 12345) >>> 0) / 2 ** 32), pick = <T>(l: T[]) => l[Math.floor(rnd() * l.length)], P0 = 100n * U, bps = (p: bigint, n: number) => p + (p * BigInt(Math.round(n * 100))) / 1_000_000n, DAY = 216_000n;
const gap = (a: bigint, b: bigint) => Number(((a - b) * 1_000_000n) / b) / 100, keysOf = (n: number, W: any): Keypair[] => Array.from({ length: n }, () => { const k = Keypair.generate(); W.lamports(k.publicKey, 1e12); return k; });
/** a world whose fills and feeds stand on a set of five */
function five() {
  const W: any = new OrderWorld(), keys = keysOf(5, W), s = W.fresh(W.pf, PF.SET_SIZE);
  W.must(PF.initSet(W.pf, { set: s.publicKey, admin: W.pfAdmin.publicKey, params: { ...PF.DEFAULT_PARAMS, k: 3n }, keys: keys.map((k) => k.publicKey) }), [s, W.pfAdmin]); W.set_ = s.publicKey; W.pushers = keys; W.must(W.setPushIx(), [W.registrar]);
  const p = W.user(100_000n * U, {}, {}, P0, 100_000_000n * U); return { W, p, keys };
}
const run = (name: string, f: () => void) => { try { f(); } catch (e: any) { check(`${name}.crash`, false, String(e?.stack ?? e).slice(0, 600)); } }, note = (s: string) => console.log(`NUM ${s}`);

run("fill", () => { // three signatures: they fit, and nothing less will do
  const { W, p, keys } = five(), s = W.sit(p, 20_000n * U), buy = { buys: true, qty: 5n * U }, px = P0, all = [0, 1, 2];
  const ixs = [W.signed(s, buy), ...W.fresh_(p, s), W.fillIx(s, { px, idx: all })], msg = new TransactionMessage({ payerKey: keys[0].publicKey, recentBlockhash: PublicKey.default.toBase58(), instructions: ixs }).compileToLegacyMessage(); // (the servers add a line for the compute limit: 40 bytes)
  W.wait(1); W.posts(p.feed, [px, px, px]); const r = W.fast(s, buy, { px, idx: all }); check("FILL.three-of-five", r.ok, `${r.code}`); W.wait(1); W.posts(p.feed, [px, px, px]);
  for (const idx of [[0, 1, 4], [0, 3, 4], [2, 3, 4]]) { W.wait(1); W.posts(p.feed, [px, px, px]); const x = W.fast(s, buy, { px, idx }); check(`FILL.by-${idx.join("")}`, x.ok, `${x.code}`); }
  const full = W.fast(s, buy, { px, idx: [1, 2, 3] }); note(`fill with three signatures: ${VersionedTransaction.deserialize(new VersionedTransaction(msg).serialize()).serialize().length + 0} bytes without the limit line, ${full.cu} CU`); check("FILL.size", new VersionedTransaction(msg).serialize().length + 40 <= 1232);
  const no = (n: string, q: any) => { W.wait(1); W.posts(p.feed, [px, px, px]); const x = W.fast(s, buy, q); check(`FILL.${n}`, !x.ok && [1047, 109].includes(x.code), `${x.ok ? "landed" : x.code}`); }, thief = keysOf(1, W)[0];
  no("not-two-stolen-keys", { px, idx: [0, 1] }); no("nor-with-a-key-of-his-own", { px, idx: [0, 1, 2], keys: [keys[0], keys[1], thief] }); no("nor-with-a-place-that-is-empty", { px, idx: [0, 1, 6], keys: [keys[0], keys[1], thief] }); no("nor-the-same-one-twice", { px, idx: [0, 1, 1], keys: [keys[0], keys[1], keys[1]] });
  { W.wait(1); W.posts(p.feed, [px, px, px]); const x = W.fast(s, { ...buy, buys: false }, { px: [bps(px, 100), bps(px, 100), px], idx: all }); check("FILL.nor-a-price-that-the-third-is-not-near", !x.ok && x.code === 1048, `${x.code}`); }
});

run("lie", () => { // 0 and 1 are stolen and post what they like, when they like; 2, 3, 4 post what they see
  const { W, p } = five(); let truth = P0, worst = 0, stale = 0, rounds = 0, off = 0; const modes = ["high", "low", "split", "edge", "far", "silent", "one", "echo"];
  for (let i = 0; i < 600; i++) {
    truth = bps(truth, (rnd() - 0.5) * 20); const honest = [0, 0, 0].map(() => bps(truth, (rnd() - 0.5) * 20)), m = modes[Math.floor(i / 25) % modes.length], h = pick(honest);
    const [a, b]: (bigint | null)[] = m === "high" ? [bps(truth, 900), bps(truth, 900)] : m === "low" ? [bps(truth, -900), bps(truth, -900)] : m === "split" ? [bps(truth, 900), bps(truth, -900)] : m === "edge" ? [bps(h, 49), bps(h, 49)] : m === "far" ? [1n, 900_000_000_000n] : m === "one" ? [bps(truth, 60), null] : m === "echo" ? [h, h] : [null, null];
    const posts: [number, bigint | null][] = [[2, honest[0]], [3, honest[1]], [4, honest[2]]], evil: [number, bigint | null][] = [[0, a], [1, b]], order = pick([[...evil, ...posts], [...posts, ...evil], [posts[0], evil[0], posts[1], evil[1], posts[2]]]);
    W.wait(1 + Math.floor(rnd() * 8)); for (const [k, v] of order) if (v !== null) W.must(W.postIx(k, p.feed, v), [W.pushers[k]]);
    const f = W.feedOf(p.feed), lo = honest.reduce((x, y) => (x < y ? x : y)), hi = honest.reduce((x, y) => (x > y ? x : y)); rounds++; if (f.publishSlot !== W.slot) stale++;
    const d = f.price > hi ? gap(f.price, hi) : f.price < lo ? -gap(f.price, lo) : 0; worst = Math.max(worst, d); if (d > 50.01) off++; W.must(W.crankIx(W.relayOf(p.l)));
  }
  check("LIE.never-further-than-the-band-from-an-honest-price", off === 0, `${off} of ${rounds}`); check("LIE.every-round-has-a-new-price", stale === 0, `${stale} of ${rounds} old`); check("LIE.the-mark-follows-the-truth", Math.abs(gap(W.markOf(p), truth)) < 100, `${gap(W.markOf(p), truth)} bps`); note(`two of five lie for ${rounds} rounds: at most ${worst.toFixed(1)} bps outside of what honest homes said, ${stale} rounds without a new price`);
});

run("alone", () => { // two stolen keys and nobody else: no price at all
  const { W, p } = five(); W.wait(200); const was = W.feedOf(p.feed); for (let i = 0; i < 20; i++) { W.wait(5); W.posts(p.feed, [P0 * 2n, P0 * 2n]); } const f = W.feedOf(p.feed); check("ALONE.two-of-five-make-nothing", f.price === was.price && f.publishSlot === was.publishSlot && f.limPrice === was.limPrice);
});

run("swap", () => { // a key goes to another home: asked for a day before, then the old one out and the new one in, in one transaction
  for (const n of [3, 5]) {
    let W: any, feed: PublicKey; if (n === 5) { const x = five(); W = x.W; feed = x.p.feed; } else { W = new OrderWorld(); feed = W.newFeed(1_000_000n * U); W.posts(feed, [P0, P0, P0]); }
    const A = W.pfAdmin, fresh = keysOf(1, W)[0], old = W.pushers[1], spot = 7, k = n === 5 ? 3 : 2; W.must(PF.proposeAddKey(W.pf, { set: W.set_, admin: A.publicKey, idx: spot, newKey: fresh.publicKey }), [A]);
    const both = [PF.removeKey(W.pf, { set: W.set_, signer: A.publicKey, idx: 1 }), PF.applySet(W.pf, { set: W.set_ })]; W.wait(DAY - 1n); W.refused(`SWAP${n}.not-before-the-day`, both, [A], 1311); check(`SWAP${n}.and-nothing-is-gone`, PF.parseSet(W.data(W.set_)).nLive === n);
    W.wait(1); W.posts(feed, W.pushers.map(() => P0)); W.must(both, [A]); const s = PF.parseSet(W.data(W.set_)); check(`SWAP${n}.as-many-as-before`, s.nLive === n && Number(s.params.k) === k && s.keys[spot].live && !s.keys[1].live);
    W.wait(1); const bad = W.send(W.postIx(1, feed, P0), [old]); check(`SWAP${n}.the-old-key-is-nothing`, !bad.ok && bad.code === 1306, `${bad.code}`); W.pushers[spot] = fresh; const who = [spot, ...W.pushers.map((_: any, i: number) => i).filter((i: number) => i !== 1 && i !== spot)].slice(0, k); for (const i of who) W.must(W.postIx(i, feed, P0 + 5n), [W.pushers[i]]);
    check(`SWAP${n}.the-new-one-counts-at-once`, W.feedOf(feed).price === P0 + 5n && W.feedOf(feed).publishSlot === W.slot);
  }
});

run("grow", () => { // two of three can never become three of five
  const W: any = new OrderWorld(), A = W.pfAdmin; W.must(PF.proposeAddKey(W.pf, { set: W.set_, admin: A.publicKey, idx: 3, newKey: keysOf(1, W)[0].publicKey }), [A]); W.wait(DAY); W.refused("GROW.no-fourth-key", PF.applySet(W.pf, { set: W.set_ }), [], 1308);
  W.must(PF.cancelSet(W.pf, { set: W.set_, signer: A.publicKey }), [A]); W.must(PF.proposeSetParams(W.pf, { set: W.set_, admin: A.publicKey, params: { ...PF.DEFAULT_PARAMS, k: 3n } }), [A]); W.wait(DAY); W.refused("GROW.nor-three-signatures", PF.applySet(W.pf, { set: W.set_ }), [], 1308);
});

run("admin", () => { // the price admin's key alone (today it is on the Mac and in the website's settings)
  const W: any = new OrderWorld(), A = W.pfAdmin, G = W.pfGuardian, feed = W.newFeed(1_000_000n * U), T = keysOf(2, W), t0 = W.slot; W.posts(feed, [P0, P0, P0]); const add = (idx: number, k: Keypair) => PF.proposeAddKey(W.pf, { set: W.set_, admin: A.publicKey, idx, newKey: k.publicKey });
  for (const i of [0, 1]) W.must(PF.removeKey(W.pf, { set: W.set_, signer: A.publicKey, idx: i }), [A]); W.must(add(5, T[0]), [A]); check("ADMIN.a-guard-can-stop-it", (() => { const w = W.slot; void w; return W.send(PF.cancelSet(W.pf, { set: W.set_, signer: G.publicKey }), [G]).ok; })()); W.must(add(5, T[0]), [A]);
  W.wait(DAY); W.must(PF.applySet(W.pf, { set: W.set_ })); W.must(add(6, T[1]), [A]); W.wait(DAY); W.must(PF.applySet(W.pf, { set: W.set_ })); W.pushers[5] = T[0]; W.pushers[6] = T[1]; for (const i of [5, 6]) W.must(W.postIx(i, feed, P0 * 7n), [W.pushers[i]]);
  check("ADMIN.alone-a-false-price-after-two-waits", W.feedOf(feed).price === P0 * 7n && W.slot - t0 === 2n * DAY, `${W.slot - t0} slots`);
});

run("registrar", () => { // the registrar's key alone: his own program's account as the set, at once; a market on a feed of our pushers keeps its set, a pool on a public feed does not
  const { W, p } = five(), y = W.pyth(100_000n * U, {}, {}, P0), T = keysOf(3, W), prog = Keypair.generate().publicKey, mine = Keypair.generate().publicKey, b = Buffer.from(W.data(W.set_)); T.forEach((k, i) => k.publicKey.toBuffer().copy(b, 200 + 48 * i)); W.set(mine, b, prog);
  const q = { px: P0, idx: [0, 1, 2], keys: T, set: mine }, buy = { buys: true, qty: 5n * U }, on = (g: any) => { const s = W.sit(g, 20_000n * U); W.wait(1); W.posts(p.feed, [P0, P0, P0]); return W.fast(s, buy, q); };
  for (const [n, g] of [["user", p], ["public", y]] as const) { const r = on(g); check(`REGISTRAR.${n}.a-strange-set-is-refused`, !r.ok && r.code === 1047, `${r.code}`); }
  W.must(setPush(W.relay, { registrar: W.registrar.publicKey, pushProg: prog, pushSet: mine }), [W.registrar]); const u = on(p), v = on(y); check("REGISTRAR.user.the-market-keeps-its-own-set", !u.ok && u.code === 1047, `${u.code}`); check("REGISTRAR.public.he-names-it-at-once", v.ok, `${v.code}`);
});

run("three", () => { // a third home falls too: how fast, and what a brake in the honest homes saves
  const walk = (brake: number | null) => {
    const { W, p } = five(), B = W.pausers[0]; let s: any = null, cash = 0n; for (cash of [250n, 300n, 350n, 400n, 500n, 700n, 1000n]) { const x = W.sit(p, cash * U); W.wait(1); W.posts(p.feed, [P0, P0, P0]); if (W.fast(x, { buys: true, qty: 10n * U }, { px: P0, idx: [0, 1, 2] }).ok) { s = x; break; } } if (!s) throw new Error("nothing opens"); const had = W.money(s.pfl), lev = 1000 / Number(cash), t0 = W.slot, at: Record<number, number> = {}; let out = -1, paused = false;
    for (let i = 1; i <= 450; i++) { W.wait(1); const low = bps(P0, -5_000); if (!paused) W.posts(p.feed, [low, low, low]); if (brake !== null && i === brake) { W.must(PF.setPause(W.pf, { signer: B.publicKey, feeds: [p.feed], on: true }), [B]); paused = true; } W.send(W.crankIx(W.relayOf(p.l)));
      if (out < 0 && W.size(p, s) !== 0n) { W.under(p, [s]); if (W.size(p, s) === 0n) out = Number(W.slot - t0); } if ([5, 10, 25, 75, 150, 450].includes(i)) at[i] = -gap(W.markOf(p), P0) / 100; }
    return { at, out, had, lev, left: W.size(p, s) === 0n ? W.money(s.pfl) : null, conserved: W.conserved?.() ?? true };
  };
  const none = walk(null); note(`three stolen keys, no brake: the mark is down ${Object.entries(none.at).map(([k, v]) => `${v.toFixed(1)} % after ${k}`).join(", ")} slots; a buyer at ${none.lev.toFixed(1)}x with ${Number(none.had / 10_000n) / 100} USD is ${none.out < 0 ? "not closed" : `closed after ${none.out} slots`}`);
  check("THREE.they-can-but-slowly", none.at[150] > 5 && none.at[150] < 10.5, `${none.at[150]} %`); for (const n of [5, 10, 25]) { const x = walk(n); note(`with a brake after ${n} slots: down ${x.at[450].toFixed(1)} % and there it stays, the buyer ${x.out < 0 ? "is not closed" : `is closed after ${x.out}`}`); check(`THREE.brake-${n}`, x.out < 0 && x.at[450] <= 3, `${x.at[450]} % ${x.out}`); }
});
finish("homes-chain");
