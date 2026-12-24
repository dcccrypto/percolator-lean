/**
 * The open gate of the RiskController on a market with a Pyth feed: the pool sells no new position at a mark that is behind its public source.
 * Real programs, launch terms. The first sections are the cases of council rw-programs-1224-r1 (seats/attacker/atk-lag.ts, seats/risk/risk-seat-lag.ts)
 * with an attacker who sends the check or leaves it out, whichever lands.
 * ONLY=section,.. runs some of them.
 */
import { Keypair, PublicKey } from "@solana/web3.js";
// @ts-ignore a directory chosen by run.sh
import { GateWorld, MAX, type GPool } from "@litesvm/gateworld.js";
// @ts-ignore
import { check, finish, U, type Owner } from "@litesvm/world.js";
import * as rc from "../../client/risk.js";
import { buildExit, buildTrade, openGate } from "../../client/risk-exit.js";

const ONLY = (process.env.ONLY ?? "").split(",").filter(Boolean), f = (x: bigint) => (Number(x) / 1e6).toFixed(2);
const section = (name: string, g: () => void) => { if (ONLY.length && !ONLY.includes(name)) return; try { g(); } catch (e: any) { check(`${name}.crash`, false, String(e?.stack ?? e).slice(0, 900)); } };
const ok = (id: string, s: any) => check(id, s.ok, s.ok ? `landed, ${s.cu} CU, ${s.bytes} B` : `REFUSED ${s.code}\n${s.logs.slice(-6).join("\n")}`);

/** a market that is not empty (an empty one takes the source at once) */
const start = (o: { money?: bigint; terms?: any; dials?: any } = {}) => {
  const W = new GateWorld(), p = W.pool_(o.money, o.terms, o.dials), z = [W.owner(1000n * U), W.owner(1000n * U)];
  for (const [i, x] of z.entries()) { const s = W.sneak(p, x, i === 0, U); if (!s.ok) throw new Error(`seed ${s.code}\n${s.logs.join("\n")}`); }
  return { W, p, z };
};
/** the largest size that lands, in parts, at the present mark */
const fill = (W: GateWorld, p: GPool, o: Owner, buys: boolean, from = 64n * U) => { let got = 0n, st = from; while (st >= U / 4n) { if (W.sneak(p, o, buys, st).ok) got += st; else st /= 2n; } return got; };
/** cranks until the mark is at `px`; `each` runs after every crank */
const walk = (W: GateWorld, p: GPool, px: bigint, who: PublicKey[], each = () => {}) => {
  let i = 0; for (; i < 2500 && W.mark(p) !== px; i++) { W.tick(p, px); each(); if (i % 40 === 0) for (const k of who) W.money(k); }
  W.settle(); return i;
};

// ---- one jump ----
section("lag", () => {
  for (const px of [100n, 103n, 105n, 110n, 130n, 95n, 70n]) {
    const { W, p, z } = start(), a = W.owner(100_000n * U), up = px >= 100n, a0 = W.money(a.pfl), p0 = W.money(p.lp), who = [a.pfl, p.lp, z[0].pfl, z[1].pfl];
    W.tick(p, px * U); const m0 = W.mark(p), first = fill(W, p, a, up), wrong = first ? 0n : fill(W, p, a, !up); let got = first, at = m0;
    if (px === 100n) check("LAG.100.a-calm-market-opens", first > 0n, `${f(first)}`);
    else { check(`LAG.${px}.no-opening-towards-the-source`, first === 0n, `opened ${f(first)} at mark ${f(m0)}, source ${px}`); check(`LAG.${px}.nor-away-from-it`, wrong === 0n, `opened ${f(wrong)}`); }
    // and he goes on trying after every crank
    const n = walk(W, p, px * U, who, () => { if (!got && W.sneak(p, a, up, 32n * U).ok) { at = W.mark(p); got = 32n * U + fill(W, p, a, up); } });
    if (W.size(p, a) !== 0n) ok(`LAG.${px}.closes`, W.close(p, a)); W.settle(); const t = W.money(a.pfl) - a0, l = W.money(p.lp) - p0, value = (got * at) / U;
    check(`LAG.${px}.nothing-to-win`, t <= 0n, `trader ${f(t)}`); check(`LAG.${px}.the-pool-loses-at-most-its-fees`, l >= -(value * 20n) / 10_000n, `pool ${f(l)}`); check(`LAG.${px}.money`, W.conserved());
    console.log(`source ${px}: let in with ${f(got)} contracts at mark ${f(at)}, ${n} cranks to arrive; trader ${f(t)}, pool ${f(l)} of ${f(p0)}`);
  }
});
// ---- nobody cranked for 500 slots ----
section("silence", () => {
  const { W, p, z } = start(), a = W.owner(100_000n * U), a0 = W.money(a.pfl), p0 = W.money(p.lp); W.wait(500); W.post(p.src, 105n * U); const got = fill(W, p, a, true);
  check("SIL.no-opening-before-the-first-crank", got === 0n, `opened ${f(got)} at ${f(W.mark(p))}`); walk(W, p, 105n * U, [a.pfl, p.lp, z[0].pfl]); if (got) ok("SIL.closes", W.close(p, a)); W.settle();
  check("SIL.nothing-to-win", W.money(a.pfl) - a0 <= 0n, `trader ${f(W.money(a.pfl) - a0)}, pool ${f(W.money(p.lp) - p0)}`);
});
// ---- eight moves of 5 %, always towards the source ----
section("repeat", () => {
  const { W, p, z } = start(), a = W.owner(100_000n * U), a0 = W.money(a.pfl), p0 = W.money(p.lp), who = [a.pfl, p.lp, z[0].pfl, z[1].pfl]; let let_in = 0;
  for (let k = 0; k < 8; k++) { const up = k % 2 === 0, px = (up ? 105n : 100n) * U; W.tick(p, px); let got = fill(W, p, a, up); walk(W, p, px, who, () => { if (!got && W.sneak(p, a, up, 32n * U).ok) got = 32n * U + fill(W, p, a, up); }); if (got) { let_in++; W.must(W.orderIx(p, a, !up, MAX, true), [a.kp]); } }
  W.settle(); const t = W.money(a.pfl) - a0, l = W.money(p.lp) - p0; check("REP.nothing-to-win", t <= 0n, `trader ${f(t)}`); check("REP.the-pool-keeps-its-money", l >= -(p0 * 8n * 20n) / 10_000n, `pool ${f(l)}`); console.log(`REPEAT 8 moves of 5 %: let in ${let_in} times; trader ${f(t)}, pool ${f(l)} of ${f(p0)}`);
});
// ---- small orders pay no crowd fee: opening costs 0.3 %, not the 0.73 % of an order that fills the pool ----
section("small", () => {
  for (const gap of [15n, 25n, 32n, 38n, 60n]) { const { W, p, z } = start(), a = W.owner(20_000n * U), a0 = W.money(a.pfl), p0 = W.money(p.lp), px = 100n * U + gap * 10_000n; W.wait(2); W.post(p.src, px); const s = W.sneak(p, a, true, 10n * U), n = walk(W, p, px, [p.lp, z[1].pfl, a.pfl, z[0].pfl]); if (s.ok) W.must(W.orderIx(p, a, false, MAX, true), [a.kp]);
    W.settle(); const t = W.money(a.pfl) - a0, l = W.money(p.lp) - p0; check(`SMALL.${gap}.nothing-to-win`, t <= 0n, `trader ${f(t)}`); console.log(`gap ${gap} bps, order $1,000: ${s.ok ? "let in" : `refused ${s.code}`}, ${n} cranks; trader ${f(t)}, pool ${f(l)}`); }
});
// ---- the way round through Core: two accounts of one person open against each other at the late mark, one closes into the pool ----
// Reduce-only for him, but the pool gives up contracts at the old price. With an empty pool its size limit refuses that anyway (1031). With a pool that
// already holds the other side nothing did.
section("route", () => {
  for (const inv of [0n, 100n]) {
    const { W, p } = start(), h = W.owner(20_000n * U), a = W.owner(50_000n * U), b = W.owner(50_000n * U), q = 100n * U; if (inv) ok("ROUTE.somebody-is-short", W.sneak(p, h, false, inv * U));
    W.settle(); const m0 = W.money(a.pfl) + W.money(b.pfl), p0 = W.money(p.lp); W.tick(p, 105n * U); W.trade(W.mkt(p), a, b, q); const s = W.sneak(p, b, true, MAX, true);
    check(`ROUTE.${inv}.no-closing-of-a-core-position-into-the-pool`, !s.ok, s.ok ? "LANDED" : `refused ${s.code}`);
    walk(W, p, 105n * U, []); if (s.ok) { const u = W.sneak(p, a, false, MAX, true); check(`ROUTE.${inv}.a-leaves`, u.ok, `${u.code}`); } else W.trade(W.mkt(p), b, a, q);
    W.settle(); const t = W.money(a.pfl) + W.money(b.pfl) - m0, l = W.money(p.lp) - p0; check(`ROUTE.${inv}.nothing-to-win`, t <= 0n, `the two together ${f(t)}, pool ${f(l)}`); check(`ROUTE.${inv}.money`, W.conserved());
    console.log(`NUM route, the pool holds ${inv} the other way: ${s.ok ? "landed" : `refused ${s.code}`}; the two together ${f(t)}, pool ${f(l)}`);
  }
});
// ---- closing what was opened here: no price accounts, no check, in every state of the source ----
const states: [string, (W: GateWorld, p: GPool) => void][] = [
  ["behind", (W, p) => { W.tick(p, 105n * U); }], ["old", (W, _p) => { W.wait(200); }], ["halted", (W, p) => { W.must(W.haltIx(p.l.oracleCfg.publicKey, true, W.owner_.publicKey), [W.owner_]); }],
  ["unsure", (W, p) => { W.wait(2); W.post(p.src, 100n * U, { conf: 201n * 10_000n }); }], ["partly-verified", (W, p) => { W.wait(2); W.post(p.src, 100n * U, { full: false }); }], ["gone", (W, p) => { W.set(p.src.key, Buffer.alloc(0), PublicKey.default, 0); }]];
section("closes", () => {
  for (const [id, f] of states) {
    const { W, p } = start(), a = W.owner(5000n * U), b = W.owner(5000n * U), c = W.owner(5000n * U); W.must([W.checkIx(p), W.orderIx(p, a, true, 20n * U)], [a.kp]); W.must([W.checkIx(p), W.orderIx(p, b, false, 10n * U)], [b.kp]); f(W, p);
    for (const [side, buys] of [["long", true], ["short", false]] as [string, boolean][]) { const x = W.open(p, c, buys, U), y = W.send(W.orderIx(p, c, buys, U), [c.kp]); check(`CLOSES.${id}.no-new-${side}`, !x.ok && !y.ok, `with the check ${x.code}, without ${y.code}`); }
    ok(`CLOSES.${id}.a-part`, W.send(W.orderIx(p, a, false, 5n * U, true), [a.kp])); ok(`CLOSES.${id}.the-long-leaves`, W.close(p, a)); ok(`CLOSES.${id}.the-short-leaves`, W.close(p, b)); check(`CLOSES.${id}.money`, W.conserved());
  }
});
// ---- nobody can bring another source ----
section("sources", () => {
  const { W, p } = start(), q = W.pool_(5000n * U), E = rc.RERR, fake = Keypair.generate().publicKey, copy = Keypair.generate().publicKey, no = (id: string, ix: any, code?: number) => { const s = W.send(ix); check(`SRC.${id}`, !s.ok && (code === undefined || s.code === code), s.ok ? "LANDED" : `refused with ${s.code}${code === undefined ? "" : `, want ${code}`}`); };
  W.wait(2); W.post(p.src, 100n * U); W.post(q.src, 100n * U); ok("SRC.the-right-one", W.send(W.checkIx(p)));
  no("relay-and-feed-of-another-market", W.checkIx(p, { relayCfg: q.l.oracleCfg.publicKey, feed: q.src.key }), E.feedProof); no("feed-of-another-market", W.checkIx(p, { feed: q.src.key }), E.feedProof); no("relay-of-another-market", W.checkIx(p, { relayCfg: q.l.oracleCfg.publicKey }), E.feedProof);
  W.set(fake, W.data(p.l.oracleCfg.publicKey), Keypair.generate().publicKey); no("copy-of-the-relay-under-another-program", W.checkIx(p, { relayCfg: fake }), E.feedProof); W.set(fake, W.data(p.l.oracleCfg.publicKey), W.relay); no("copy-of-the-relay-at-another-address", W.checkIx(p, { relayCfg: fake }), E.feedProof);
  W.set(copy, W.data(p.src.key), W.pythOwner); no("copy-of-the-price-account", W.checkIx(p, { feed: copy }), E.feedProof);
  { const d = W.data(p.src.key); W.set(p.src.key, d, Keypair.generate().publicKey); no("price-account-of-another-program", W.checkIx(p), E.feedProof); }
  { const x = W.checkIx(p); W.post(p.src, 100n * U); x.keys[1] = { ...x.keys[1], pubkey: W.mkt(q) }; no("another-market", x); } { const x = W.checkIx(p); x.keys[0] = { ...x.keys[0], pubkey: q.rcfg }; no("another-pool", x); } { const x = W.checkIx(p); x.keys[0] = { ...x.keys[0], isWritable: false }; no("pool-read-only", x); }
  { const x = W.checkIx(p); x.keys[3] = { ...x.keys[2] }; no("the-relay-twice", x); } { const x = W.checkIx(p); x.keys.pop(); no("without-the-price-account", x); }
  // the price account itself
  const at = (id: string, good: boolean, px: bigint, o: any = {}) => { W.wait(1); W.post(p.src, px, o); const s = W.send(W.checkIx(p)); check(`SRC.${id}`, s.ok === good, s.ok ? "passes" : `refused with ${s.code}`); }, now = () => { W.wait(1); return W.ts; }, P = 100n * U;
  at("another-feed-id", false, P, { feedId: Buffer.alloc(32, 9) }); at("partly-verified", false, P, { full: false }); at("no-price", false, 0n, { conf: 0n }); at("below-zero", false, -P, { conf: 0n }); at("nine-decimals", true, P * 1000n, { expo: -9, conf: 0n }); at("wrong-decimals", false, P, { expo: -9, conf: 0n });
  at("confidence-2-percent", true, P, { conf: 2n * U }); at("one-atom-wider", false, P, { conf: 2n * U + 1n }); now();
  for (const [age, good] of [[40n, true], [41n, false], [61n, false], [-30n, true], [-31n, false]] as [bigint, boolean][]) { W.wait(1); W.post(p.src, P, { ts: W.ts - age }); const s = W.send(W.checkIx(p)); check(`SRC.age-${age}-s`, s.ok === good, s.ok ? "passes" : `refused with ${s.code}`); }
  at("posted-in-a-later-slot", false, P, { slot: W.slot + 5n });
});
// ---- the ticket ----
section("ticket", () => {
  const { W, p } = start(), a = W.owner(50_000n * U), E = rc.RERR, o = (b = true) => W.orderIx(p, a, b, U), c = () => W.checkIx(p), no = (id: string, ixs: any[], code: number) => { const s = W.send(ixs, [a.kp]); check(`TK.${id}`, !s.ok && s.code === code, s.ok ? "LANDED" : `refused with ${s.code}, want ${code}`); };
  W.tick(p, 100n * U); W.wait(1); W.post(p.src, 100n * U); no("no-check", [o()], E.feedGate); ok("TK.check-and-order", W.send([c(), o()], [a.kp])); no("one-check-one-order", [c(), o(), o()], E.feedGate); ok("TK.two-checks-two-orders", W.send([c(), o(), c(), o()], [a.kp]));
  ok("TK.a-check-alone", W.send(c())); { const t = rc.parseTicket(rc.parseRiskCfg(W.data(p.rcfg)).lastTarget); check("TK.what-it-says", t?.slot === W.slot && t.stepped === false && t.capUsd === 0n, JSON.stringify(t, (_, v) => String(v))); } W.wait(1); no("of-an-earlier-slot", [o()], E.feedGate);
  no("a-crank-of-the-pool-uses-it-up", [c(), rc.crank(W.rc, { cfg: p.rcfg, market: W.mkt(p), lpPortfolio: p.lp }), o()], E.feedGate);
  { W.post(p.src, 100n * U + 10_000n); no("a-price-between-the-check-and-the-order", [c(), ...W.priceIxs(p.l), o()], E.feedGate); ok("TK.the-price-first", W.send([...W.priceIxs(p.l), c(), o()], [a.kp])); const t = W.send(c()); check("TK.the-price-of-this-slot-is-in-it", t.ok && rc.parseTicket(rc.parseRiskCfg(W.data(p.rcfg)).lastTarget)?.stepped === true); }
  W.wait(1); W.post(p.src, 100n * U); { const s = W.send([c(), W.orderIx(p, a, false, U, true), o()], [a.kp]); check("TK.a-covered-close-uses-it-up-too", !s.ok && s.code === E.feedGate, `${s.code}`); }
  { const s = W.send([c()]), u = W.send(o(), [a.kp]), t = W.open(p, a, true, U); check("TK.the-order-after-a-check-sent-before-it-in-the-slot", u.ok); console.log(`NUM FeedCheck on a Pyth market: ${s.cu} CU; the order alone ${u.cu} CU, ${u.bytes} B; both ${t.cu} CU, ${t.bytes} B; ${W.close(p, a).cu} CU a covered close`); }
});
// ---- the edge of the band, both sides, for several spreads; the client says the same ----
section("edge", () => {
  for (const spread of [0n, 2n, 20n, 30n, 31n, 100n]) {
    const { W, p } = start(); W.patch(p.rcfg, (b: Buffer) => b.writeBigUInt64LE(spread, 264)); if (rc.parseRiskCfg(W.data(p.rcfg)).spreadBps !== spread) throw new Error("offset");
    const M = W.mark(p), g = spread < 30n ? spread : 30n, d = (M * g) / 10_000n; let same = true, seen = 0;
    for (const [id, px, good] of [["above", M + d, true], ["above-by-one-more", M + d + 1n, false], ["below", M - d, true], ["below-by-one-more", M - d - 1n, false], ["equal", M, true]] as [string, bigint, boolean][]) {
      W.wait(1); W.post(p.src, px, { conf: 0n }); const s = W.send(W.checkIx(p)); check(`EDGE.${spread}.${id}`, s.ok === good && (s.ok || s.code === rc.RERR.feedGate), s.ok ? "passes" : `refused with ${s.code}`); seen++;
      if ((rc.openRefusal({ price: px, old: false, halted: false }, M, spread) === null) !== s.ok) same = false; }
    check(`EDGE.${spread}.client`, same && seen === 5);
  }
  { const { W, p } = start(); W.wait(1); W.post(p.src, 100n * U); for (const [x, good] of [[10_000n, true], [10_001n, false], [(1n << 64n) - 100n, false]] as [bigint, boolean][]) { W.patch(p.rcfg, (b: Buffer) => b.writeBigUInt64LE(x, 264)); const s = W.send(W.checkIx(p)); check(`EDGE.an-old-pool-with-spread-${x}`, s.ok === good, `${s.code}`); } }
});
// ---- a market without positions: the relay may let the mark rest up to 0.25 % away, which is more than the band ----
section("empty", () => {
  const W = new GateWorld(), p = W.pool_(), a = W.owner(5000n * U); W.wait(2); W.post(p.src, 100n * U + 220_000n); const s = W.open(p, a, true, U); check("EMPTY.22-bps-away-refused", !s.ok && s.code === rc.RERR.feedGate, `${s.code}`);
  ok("EMPTY.the-relay's-crank-in-the-same-transaction", W.send([...W.priceIxs(p.l), W.checkIx(p), W.orderIx(p, a, true, U)], [a.kp]));
});
// ---- what the gate does NOT stop: somebody who holds both sides since before the jump closes the losing one at the late mark ----
section("straddle", () => {
  for (const px of [90n, 95n, 70n]) {
    const { W, p } = start(), l = W.owner(50_000n * U), s = W.owner(50_000n * U), m0 = W.money(l.pfl) + W.money(s.pfl), p0 = W.money(p.lp); let q = 0n; for (let i = 0; i < 40; i++) { if (!W.sneak(p, l, true, 10n * U).ok) break; if (!W.sneak(p, s, false, 10n * U).ok) { W.must(W.orderIx(p, l, false, 10n * U, true), [l.kp]); break; } q += 10n; }
    W.settle(); const in0 = W.money(l.pfl) + W.money(s.pfl) - m0; W.tick(p, px * U); ok(`STR.${px}.the-long-leaves-at-the-late-mark`, W.close(p, l)); walk(W, p, px * U, [s.pfl, p.lp]); ok(`STR.${px}.the-short-leaves`, W.close(p, s)); W.settle(); const t = W.money(l.pfl) + W.money(s.pfl) - m0, pl = W.money(p.lp) - p0;
    check(`STR.${px}.money`, W.conserved()); check(`STR.${px}.at-most-the-jump-on-his-size`, t <= q * (100n - px) * U, `${f(t)}`); console.log(`STR source ${px}: ${q} contracts a side; he pays ${f(-in0)} to be in, wins ${f(t)} in all; pool ${f(pl)} of ${f(p0)}`);
  }
});
// ---- a spread below zero, written as 2^64 - 100: with a crowd fee of 100 the old sum wrapped to 0 and passed ----
section("negative", () => {
  const W = new GateWorld(); let p: GPool; try { p = W.pool_(20_000n * U, {}, { spreadBps: (1n << 64n) - 100n, utilMaxBps: 100n }); } catch (e: any) { check("NEG.no-pool-with-a-spread-below-zero", /1023|0x3ff/.test(String(e.message)), String(e.message).slice(0, 160)); return; }
  check("NEG.no-pool-with-a-spread-below-zero", false, "the pool was made"); const a = W.owner(5000n * U), b = W.owner(5000n * U), a0 = W.money(a.pfl) + W.money(b.pfl), p0 = W.money(p.lp), s = W.sneak(p, a, true, 32n * U), t = W.sneak(p, b, false, 32n * U); if (s.ok) W.close(p, a); if (t.ok) W.close(p, b);
  W.settle(); console.log(`NUM a pool with a spread of -1 %: ${s.ok ? "a buyer let in" : s.code}, ${t.ok ? "a seller let in" : t.code}; the two together ${f(W.money(a.pfl) + W.money(b.pfl) - a0)}, pool ${f(W.money(p.lp) - p0)}`);
});
// ---- the client reads the same state and says the same ----
async function client() {
  const conn = (W: GateWorld): any => ({ getAccountInfo: async (k: PublicKey) => (k.toBase58().startsWith("SysvarC1ock") ? clock(W) : W.get(k)), getSlot: async () => Number(W.slot) });
  const clock = (W: GateWorld) => { const d = Buffer.alloc(40); d.writeBigUInt64LE(W.slot, 0); d.writeBigInt64LE(W.ts, 32); return { data: d, owner: PublicKey.default, lamports: 1n }; };
  const want: Record<string, rc.Refusal | null> = { calm: null, behind: "far", old: "old", halted: "halted", unsure: "no-price", "partly-verified": "no-price", gone: "no-price" };
  for (const [id, f] of [["calm", (W: GateWorld, p: GPool) => { W.wait(1); W.post(p.src, 100n * U); }], ...states] as typeof states) {
    const { W, p } = start(), a = W.owner(5000n * U), keys = { ...W.keys(p), feedProof: W.proof(p) }, c = conn(W); f(W, p); const g = await openGate(c, keys), s = W.open(p, a, true, U); check(`CL.${id}`, g.refusal === want[id] && (g.refusal === null) === s.ok, `client says ${g.refusal} (${g.text}), chain ${s.ok ? "landed" : s.code}`);
  }
  const { W, p, z } = start(), a = W.owner(5000n * U), b = W.owner(5000n * U), c = conn(W), keys = { ...W.keys(p), feedProof: W.proof(p) }, tr = (o: Owner, x: any = {}) => buildTrade(c, { ...keys, takerPortfolio: o.pfl, takerOwner: o.kp.publicKey, buys: true, qty: 5n * U, limitPx: rc.NO_LIMIT, ...x }), ex = (o: Owner) => buildExit(c, { ...keys, holderPortfolio: o.pfl, holderOwner: o.kp.publicKey }), ops = (x: any) => x.steps.map((q: any) => q.op).join();
  let threw = ""; try { await tr(a, { feedProof: undefined }); } catch (e: any) { threw = e.message; } check("CL.an-order-without-the-price-accounts-is-not-built", /feedProof/.test(threw), threw); check("CL.an-old-program-gets-the-old-order", (await tr(a, { feedProof: rc.NO_GATE })).length === 1);
  W.tick(p, 100n * U); ok("CL.order", W.send(await tr(a), [a.kp])); W.post(p.src, 100n * U + 220_000n); W.wait(1); ok("CL.order-with-the-relay's-crank-first", W.send(await tr(a, { first: W.priceIxs(p.l) }), [a.kp]));
  ok("CL.somebody-is-short", W.send(await tr(b, { buys: false, qty: 30n * U }), [b.kp])); const d = W.owner(5000n * U), e = W.owner(5000n * U); W.trade(W.mkt(p), d, e, 4n * U); // made in Core
  W.tick(p, 100n * U); { const x = await ex(a); check("CL.a-covered-exit-names-no-price-account", ops(x) === "trade" && !x.ixs.some((i) => i.keys.some((k) => k.pubkey.equals(p.src.key) || k.pubkey.equals(p.l.oracleCfg.publicKey))), ops(x)); ok("CL.it-lands", W.send(x.ixs, [a.kp])); }
  { const x = await ex(e); check("CL.a-core-position-brings-the-check", ops(x) === "feedCheck,trade", ops(x)); ok("CL.it-lands-too", W.send(x.ixs, [e.kp])); } check("CL.money", W.conserved()); void z;
}
if (!ONLY.length || ONLY.includes("client")) try { await client(); } catch (e: any) { check("client.crash", false, String(e?.stack ?? e).slice(0, 900)); }
finish("opengate");
