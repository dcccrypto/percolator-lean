/**
 * The fast lane: one transaction brings a price that two of our pushers signed, checks it and moves the mark (FeedRelay ops 8 and 9), and the pool's open gate
 * looks at the newer of that price and the Pyth account. Real programs, launch terms. ONLY=section,.. runs some sections.
 */
import { ComputeBudgetProgram, Keypair, PublicKey } from "@solana/web3.js";
// @ts-ignore a directory chosen by run.sh
import { FastWorld } from "@litesvm/fastworld.js";
// @ts-ignore
import { type GPool } from "@litesvm/gateworld.js";
// @ts-ignore
import { check, finish, U } from "@litesvm/world.js";
import * as rc from "../../client/risk.js";
import * as PF from "../../client/pushfeed.js";
import { openGate } from "../../client/risk-exit.js";
import { FAST, RERR, fastTarget, parseRelayRoot, retireSource } from "../../client/feedrelay.js";

const ONLY = (process.env.ONLY ?? "").split(",").filter(Boolean), f = (x: bigint) => (Number(x) / 1e6).toFixed(4), P = 100n * U;
const section = (name: string, g: () => void) => { if (ONLY.length && !ONLY.includes(name)) return; try { g(); } catch (e: any) { check(`${name}.crash`, false, String(e?.stack ?? e).slice(0, 700)); } };
const ok = (id: string, s: any) => check(id, s.ok, s.ok ? `landed, ${s.cu} CU, ${s.bytes} B` : `REFUSED ${s.code}\n${s.logs.slice(-5).join("\n")}`);
const no = (id: string, s: any, code: number) => check(id, !s.ok && s.code === code, s.ok ? "LANDED" : `refused with ${s.code}, want ${code}`);
/** a market with two small positions (an empty one takes any price at once), the fast lane open */
const start = (o: { terms?: any; band?: bigint; relay?: any; dials?: any; open?: boolean } = {}) => {
  const W = new FastWorld(), p: GPool = W.pool_(undefined, { maxMoveBps: 50n, ...o.terms }, o.dials, P, o.relay), z = [W.owner(1000n * U), W.owner(1000n * U)];
  for (const [i, x] of z.entries()) { const s = W.sneak(p, x, i === 0, U); if (!s.ok) throw new Error(`seed ${s.code}\n${s.logs.join("\n")}`); }
  if (o.open !== false) W.enable(p.src, o.band ?? 100n); W.wait(2); return { W, p, z };
};
const bps = (a: bigint, n: bigint) => (a * n) / 10_000n;

section("path", () => {
  const { W, p } = start(); const px = P + bps(P, 12n), before = W.data(p.src.key), s = W.fast(p, px); ok("PATH.one-transaction-moves-the-mark", s); check("PATH.to-the-signed-price", W.mark(p) === px, f(W.mark(p)));
  check("PATH.pyth-account-not-needed-anew", before.equals(W.data(p.src.key))); const c = W.rcfgOf(p); check("PATH.what-the-relay-keeps", c.fastPx === px && c.fastSlot === W.slot && c.fastSeen === W.slot && c.fastMs > 0n, `${c.fastPx} ${c.fastSlot} ${c.fastMs}`);
  let hit = 0; for (let i = 1; i <= 20; i++) { W.wait(1); const y = px + bps(px, BigInt(i % 2 ? 7 : 0)); if (W.fast(p, y).ok && W.mark(p) === y) hit++; } check("PATH.every-slot", hit === 20, `${hit} of 20 slots`);
  console.log(`NUM one market, both signatures: ${s.cu} CU, ${s.bytes} B (a third key pays; ${s.bytes - 96} B when the first pusher pays)`);
});
section("three", () => {
  const W = new FastWorld(), ps = [0, 1, 2].map(() => W.pool_(undefined, { maxMoveBps: 50n })); for (const p of ps) W.enable(p.src); W.wait(2);
  const s = W.send([ComputeBudgetProgram.setComputeUnitLimit({ units: 200_000 }), ...ps.map((p, i) => W.fastIx(p, P + BigInt(i + 1) * 50_000n))], [W.pushers[0], W.pushers[1]]); ok("THREE.markets-in-one-transaction", s);
  check("THREE.each-at-its-own-price", ps.every((p, i) => W.mark(p) === P + BigInt(i + 1) * 50_000n)); console.log(`NUM three markets in one transaction: ${s.cu} CU, ${s.bytes} B without a lookup table (a third key pays)`);
});
section("signers", () => {
  const { W, p } = start(), x = P + 50_000n, E = RERR.fastSigner, other = Keypair.generate(), foreign = [0, 1, 2].map(() => Keypair.generate());
  no("SIG.a-stranger", W.fast(p, x, { ka: other }), E); no("SIG.right-key-wrong-place", W.fast(p, x, { ka: W.pushers[2], ia: 0 }), E); no("SIG.no-such-place", W.fast(p, x, { ka: W.pushers[0], ia: 9 }), E); no("SIG.empty-place", W.fast(p, x, { ka: W.pushers[0], ia: 5 }), E);
  no("SIG.one-pusher-twice", W.fast(p, x, { ia: 1, ib: 1 }), 109); no("SIG.one-pusher-at-two-places", W.fast(p, x, { ka: W.pushers[0], ia: 0, kb: W.pushers[2], ib: 0 }), E); { const i = W.fastIx(p, x); i.keys[8] = { ...i.keys[8], isSigner: false }; const s = W.send(i, [W.pushers[0]]); check("SIG.one-signature", !s.ok && s.code !== null, `${s.code}`); }
  { const i = W.fastIx(p, x); i.keys[7] = { ...i.keys[7], isSigner: false }; i.keys[8] = { ...i.keys[8], isSigner: false }; const s = W.send(i); check("SIG.no-signature", !s.ok && s.code !== null, `${s.code}`); }
  { const i = W.fastIx(p, x); i.keys.pop(); const s = W.send(i, [W.pushers[0]]); check("SIG.an-account-short", !s.ok && s.code !== null, `${s.code}`); }
  const set2 = W.newSet(foreign); no("SIG.another-set-of-the-same-program", W.fast(p, x, { set: set2, ka: foreign[0], kb: foreign[1] }), E);
  { const fake = Keypair.generate().publicKey; W.set(fake, W.data(W.set_), Keypair.generate().publicKey); no("SIG.copy-of-the-set-under-another-program", W.fast(p, x, { set: fake }), E); W.set(fake, W.data(W.set_), W.pf); no("SIG.copy-of-the-set-at-another-address", W.fast(p, x, { set: fake }), E); }
  { const b0 = Buffer.from(W.data(W.set_)), at = b0.indexOf(W.pushers[1].publicKey.toBuffer()) + 32; W.patch(W.set_, (b: Buffer) => b.writeBigUInt64LE(W.slot + 1n, at)); no("SIG.a-key-that-is-not-active-yet", W.fast(p, x), E); W.patch(W.set_, (b: Buffer) => b0.copy(b)); } ok("SIG.first-and-third", W.fast(p, x, { ia: 0, ib: 2 })); W.wait(1); ok("SIG.the-other-way-round", W.fast(p, x, { ia: 2, ib: 1 })); W.wait(1);
  W.must(PF.removeKey(W.pf, { set: W.set_, signer: W.pfGuardian.publicKey, idx: 1 }), [W.pfGuardian]); no("SIG.a-key-that-was-taken-out", W.fast(p, x), E); ok("SIG.the-two-that-are-left", W.fast(p, x, { ia: 0, ib: 2 }));
});
section("three-of-five", () => {
  const { W, p } = start(), ks = [0, 1, 2, 3, 4].map(() => Keypair.generate()), s5 = W.newSet(ks, { ...PF.DEFAULT_PARAMS, k: 3n }); const s = W.send(W.setFastIx(p.src, 100n, { set: s5 }), [W.registrar]); no("K3.a-set-that-wants-three-is-refused", s, RERR.fastOff);
  // and if the set's rule is raised after the lane was opened, two signatures are no longer enough
  W.patch(W.set_, (b: Buffer) => b.writeBigUInt64LE(3n, 8)); no("K3.two-are-not-enough", W.fast(p, P), RERR.fastSigner);
});
section("prices", () => {
  const { W, p } = start({ terms: { maxMoveBps: 87n } }), t = (id: string, a: bigint, b: bigint, code?: number) => { W.wait(2); const m = W.mark(p), want = fastTarget(a, b, P, 100n), s = W.fast(p, a, { a, b }); if (code === undefined) for (let i = 0; i < 5 && W.mark(p) !== want; i++) { W.wait(2); W.fast(p, a, { a, b }); } if (code !== undefined) { check(`PX.${id}.client`, want === null); no(`PX.${id}`, s, code); check(`PX.${id}.mark-stays`, W.mark(p) === m); } else { ok(`PX.${id}`, s); check(`PX.${id}.mark`, W.mark(p) === want, `${f(W.mark(p))}, client says ${want}`); } }, S = RERR.fastSplit;
  t("equal", P + 30_000n, P + 30_000n); t("mean-of-two", P + 30_000n, P + 70_001n); t("the-other-order", P + 70_001n, P + 30_000n);
  t("15-bps-apart", P, P + bps(P, 15n)); t("one-atom-more", P, P + bps(P, 15n) + 1n, S); t("one-says-double", P, 2n * P, S); t("one-says-nothing", P, 0n, S); t("both-zero", 0n, 0n, S); t("over-the-largest-price", 1_000_000_000_001n, 1_000_000_000_001n, S); t("u64-max", (1n << 64n) - 1n, (1n << 64n) - 1n, S); t("u64-max-and-one", (1n << 64n) - 1n, P, S);
  t("at-the-band", P + bps(P, 100n), P + bps(P, 100n)); t("past-the-band-stops-at-it", P + bps(P, 300n), P + bps(P, 300n)); t("below-the-band-too", P - bps(P, 300n), P - bps(P, 300n)); t("ten-times", 10n * P, 10n * P); t("one-atom", 1n, 1n);
});
section("time", () => {
  const { W, p } = start(), x = P + 60_000n, T = RERR.fastTime; const ms = W.ts * 1000n + 500n; ok("TIME.first", W.fast(p, x, { ms })); W.wait(1);
  no("TIME.the-same-moment-again", W.fast(p, P, { ms }), T); no("TIME.one-ms-older", W.fast(p, P, { ms: ms - 1n }), T); ok("TIME.one-ms-newer", W.fast(p, x + 1000n, { ms: ms + 1n })); check("TIME.late-ones-did-nothing", W.mark(p) === x + 1000n);
  W.wait(5); const now = W.ts; no("TIME.31-s-ahead", W.fast(p, x, { ms: (now + 31n) * 1000n }), T); no("TIME.ahead-for-ever", W.fast(p, x, { ms: (1n << 64n) - 1n }), T); ok("TIME.slot-12-back", W.fast(p, x, { slot: W.slot - FAST.slots })); W.wait(1); no("TIME.slot-13-back", W.fast(p, x, { slot: W.slot - FAST.slots - 1n }), T); no("TIME.a-slot-to-come", W.fast(p, x, { slot: W.slot + 1n }), T);
  W.wait(5); W.post(p.src, P); no("TIME.older-than-the-pyth-price", W.fast(p, x, { ms: W.ts * 1000n - 1n }), T); ok("TIME.as-old-as-the-pyth-price", W.fast(p, x, { ms: W.ts * 1000n + 1n })); W.wait(1); ok("TIME.30-s-ahead", W.fast(p, x, { ms: (W.ts + 30n) * 1000n }));
});
section("order", () => {
  const { W, p } = start(), x = P + 80_000n; W.wait(5); ok("ORD.fast", W.fast(p, x)); W.wait(2); no("ORD.an-older-pyth-price-cannot-pull-the-mark-back", W.plain(p), RERR.older); check("ORD.mark-stays", W.mark(p) === x, f(W.mark(p)));
  W.wait(5); W.post(p.src, P + 20_000n); ok("ORD.a-newer-pyth-price-counts", W.plain(p)); check("ORD.mark-goes-towards-it", W.mark(p) < x, f(W.mark(p))); W.wait(3); ok("ORD.fast-again", W.fast(p, x)); check("ORD.and-back", W.mark(p) === x, f(W.mark(p)));
  const q = start({ open: false }); q.W.wait(2); ok("ORD.a-market-without-the-lane-is-as-before", q.W.plain(q.p)); check("ORD.nothing-kept-there", q.W.rcfgOf(q.p).fastMs === 0n);
});
section("anchor", () => {
  const { W, p } = start(), x = P + 50_000n, q = W.pool_(undefined, { maxMoveBps: 50n }); W.enable(q.src);
  { const s = W.fast(p, x, { source: q.src.key }), m = W.mark(p); check("ANC.the-pyth-account-of-another-market", !s.ok && m === P, `${s.code}`); }
  W.wait(2); W.post(p.src, P, { full: false }); { const s = W.fast(p, x); check("ANC.a-partly-verified-pyth-price-holds-nothing", !s.ok, `${s.code}`); } W.wait(1); W.post(p.src, P, { conf: 201n * 10_000n }); no("ANC.an-unsure-pyth-price", W.fast(p, x), RERR.wideConf);
  W.wait(1); W.post(p.src, P); ok("ANC.good-again", W.fast(p, x)); W.wait(150); ok("ANC.60-s-old", W.fast(p, x)); W.wait(5); { const s = W.fast(p, P); check("ANC.62-s-old-the-lane-stops", !s.ok && s.code === 300, `${s.code}`); } check("ANC.mark-stays", W.mark(p) === x);
});
section("switch", () => {
  const { W, p } = start({ open: false }), x = P + 50_000n, B = (o: any, band = 100n, by = W.registrar) => W.send(W.setFastIx(p.src, band, o), [by]); no("SW.shut-by-default", W.fast(p, x), RERR.fastOff);
  { const i = W.setFastIx(p.src, 100n); i.keys = i.keys.map((k: any) => (k.pubkey.equals(W.registrar.publicKey) ? { ...k, isSigner: false } : k)); no("SW.the-registrar-did-not-sign", W.send(i), RERR.notRegistrar); } no("SW.not-the-registrar", B({ by: W.stranger.publicKey }, 100n, W.stranger), RERR.notRegistrar); no("SW.band-over-200", B({}, 201n), RERR.badParams); no("SW.no-such-source", B({ idx: 40 }), RERR.notRegistered); { const k = Keypair.generate().publicKey; W.set(k, W.data(W.set_), Keypair.generate().publicKey); no("SW.a-set-of-another-program", B({ set: k }), RERR.fastOff); } { const k = Keypair.generate().publicKey; W.set(k, Buffer.alloc(640), W.pf); no("SW.not-a-set", B({ set: k }), RERR.fastOff); }
  ok("SW.open", B({})); { const e = parseRelayRoot(W.data(W.root)).entries[p.src.idx]; check("SW.what-the-root-says", e.fastSet.equals(W.set_) && e.fastBandBps === 100n && e.status === 1); } ok("SW.works", W.fast(p, x)); ok("SW.shut-again", B({}, 0n)); W.wait(1); no("SW.shut-at-once", W.fast(p, x), RERR.fastOff); check("SW.set-is-gone", parseRelayRoot(W.data(W.root)).entries[p.src.idx].fastBandBps === 0n);
  ok("SW.open-again", B({}, 200n)); W.wait(1); W.must(W.haltIx(p.l.oracleCfg.publicKey, true, W.owner_.publicKey), [W.owner_]); no("SW.halted", W.fast(p, x), RERR.halted); W.must(W.haltIx(p.l.oracleCfg.publicKey, false, W.owner_.publicKey), [W.owner_]); ok("SW.not-halted", W.fast(p, x + 1000n));
  W.must(retireSource(W.relay, { registrar: W.registrar.publicKey, idx: p.src.idx }), [W.registrar]); W.wait(1); no("SW.retired-source", W.fast(p, x), RERR.sourceRetired); no("SW.a-retired-source-cannot-be-opened", B({}), RERR.sourceRetired);
});
section("stop", () => {
  const { W, p } = start(); for (let i = 0; i < 10; i++) { W.wait(1); W.fast(p, P + bps(P, 40n)); } const m = W.mark(p); W.wait(20); no("STOP.old-pyth-does-not-take-over", W.plain(p), RERR.older); W.post(p.src, P + bps(P, 80n)); ok("STOP.the-next-pyth-price-does", W.plain(p)); check("STOP.mark-goes-on", W.mark(p) > m, f(W.mark(p)));
  let i = 0; for (; i < 40 && W.mark(p) !== P + bps(P, 80n); i++) { W.wait(2); W.post(p.src, P + bps(P, 80n)); W.plain(p); } check("STOP.arrives-as-before-the-lane", i < 40, `${i} cranks`);
});
section("gate", () => {
  const { W, p } = start(), a = W.owner(5000n * U), G = rc.RERR.feedGate, jump = P + bps(P, 90n); W.wait(2); W.post(p.src, P); W.plain(p); ok("GATE.calm", W.open(p, a, true, U));
  W.wait(2); ok("GATE.a-jump-arrives", W.fast(p, jump)); check("GATE.the-mark-is-on-its-way", W.mark(p) > P && W.mark(p) < jump, f(W.mark(p))); no("GATE.no-buying-on-the-way", W.open(p, a, true, U), G); no("GATE.no-selling-either", W.open(p, a, false, U), G);
  for (let i = 0; i < 10 && W.mark(p) !== jump; i++) { W.wait(2); W.fast(p, jump); } check("GATE.arrived", W.mark(p) === jump, f(W.mark(p))); ok("GATE.open-at-the-fast-price-while-pyth-is-behind", W.open(p, a, true, U));
  W.wait(25); ok("GATE.25-slots-later", W.open(p, a, true, U)); W.wait(1); no("GATE.26-slots-without-news", W.open(p, a, true, U), G); ok("GATE.closing-needs-nothing", W.close(p, a)); W.post(p.src, jump); ok("GATE.a-newer-pyth-price-opens-it", W.open(p, a, true, U)); W.wait(2); W.post(p.src, P); no("GATE.and-shuts-it", W.open(p, a, true, U), G);
});
section("small-step", () => { // the case that a gate on the old Pyth price would let through: the mark's first step is still inside its band
  const { W, p } = start({ terms: { maxMoveBps: 12n } }), a = W.owner(5000n * U); W.post(p.src, P); W.plain(p); W.wait(1); W.fast(p, P + bps(P, 100n)); const m = W.mark(p); check("STEP.first-step-inside-the-band-of-the-old-pyth-price", m > P && m - P < bps(P, 20n), f(m)); no("STEP.nobody-buys-at-it", W.open(p, a, true, U), rc.RERR.feedGate);
});
section("stolen", () => { // two of three keys are stolen: what the band leaves them
  for (const band of [25n, 50n, 100n, 200n]) { const { W, p } = start({ band }), a = W.owner(100_000n * U), a0 = W.money(a.pfl), p0 = W.money(p.lp), q = 20n * U; let rounds = 0;
    for (let k = 0; k < 6; k++) { for (const [px, buys] of [[P / 2n, true], [2n * P, false]] as [bigint, boolean][]) { W.post(p.src, P); let i = 0; for (let m = -1n; i < 40 && m !== W.mark(p); i++) { m = W.mark(p); W.wait(2); W.fast(p, px); } if (buys) { if (W.open(p, a, true, q).ok) rounds++; } else if (W.size(p, a) !== 0n) W.close(p, a); } }
    W.settle(); const t = W.money(a.pfl) - a0; console.log(`NUM stolen pair, band ${band} bps: ${rounds} round trips of ${f(q)} contracts, thief ${f(t)}, pool ${f(W.money(p.lp) - p0)}: ${rounds ? ((Number(t) / 1e6 / rounds / 2000) * 1e4).toFixed(1) : "-"} bps of the size a round`);
    check(`STOLEN.${band}.at-most-twice-the-band`, t <= (BigInt(rounds) * 2000n * U * 2n * band) / 10_000n, f(t)); }
});
section("walk", () => { // how many slots a jump takes by move limit and by how often a price lands
  for (const mv of [6n, 50n, 87n]) for (const jump of [20n, 100n, 500n]) { const row: string[] = []; for (const every of [1, 2, 3, 5]) { const { W, p } = start({ terms: { maxMoveBps: mv }, band: 200n }), to = P + bps(P, jump); let n = 0; for (; n < 700 && W.mark(p) !== to; ) { W.wait(every); n += every; W.post(p.src, to, { ts: W.ts - 1n }); W.fast(p, to); } row.push(`${every}: ${n}`); }
    console.log(`NUM walk, limit ${mv} bps, jump ${jump} bps, slots until the mark is there, by slots between prices: ${row.join(", ")}`); }
});
if (!ONLY.length || ONLY.includes("client")) { // the client's own price check says what the program says
  const jump = P + bps(P, 90n);
  const conn = (W: FastWorld): any => ({ getAccountInfo: async (k: PublicKey) => { if (!k.toBase58().startsWith("SysvarC1ock")) return W.get(k); const d = Buffer.alloc(40); d.writeBigUInt64LE(W.slot, 0); d.writeBigInt64LE(W.ts, 32); return { data: d, owner: PublicKey.default, lamports: 1n }; } });
  const states: [string, (W: FastWorld, p: GPool) => void, rc.Refusal | null][] = [
    ["on-its-way", (W, p) => { W.fast(p, jump); }, "far"], ["arrived", (W, p) => { for (let i = 0; i < 10 && W.mark(p) !== jump; i++) { W.wait(2); W.fast(p, jump); } }, null],
    ["26-slots", (W, p) => { W.fast(p, P); W.wait(26); }, "old"], ["newer-pyth", (W, p) => { W.fast(p, P); W.wait(26); W.post(p.src, P); }, null], ["newer-pyth-elsewhere", (W, p) => { W.fast(p, P); W.wait(3); W.post(p.src, jump); }, "far"]];
  for (const [id, g, want] of states) { const { W, p } = start(), a = W.owner(5000n * U); W.wait(2); W.post(p.src, P); W.plain(p); W.wait(2); g(W, p);
    const r = await openGate(conn(W), { ...W.keys(p), feedProof: W.proof(p) }), s = W.open(p, a, true, U); check(`CLIENT.${id}`, r.refusal === want && (r.refusal === null) === s.ok, `client says ${r.refusal}, chain ${s.ok ? "landed" : s.code}`); }
}
finish("fastlane");
