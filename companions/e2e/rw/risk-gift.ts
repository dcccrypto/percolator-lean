/** A stranger sends lamports to the address of a holder's TakerRec before the holder has one. The program refuses an order then (1032) until the record
 *  is made; the builders must make it first, and must not take the gift for a record. (Attacker's case, council rw-sdk-1224-r1.) */
import { SystemProgram } from "@solana/web3.js";
import { World, U, check, lands, refused, report, type Mkt, type Pool, type User } from "./world.js";
import { E, go, clientExit, state, section, rc, core, books } from "./risk-kit.js";
import { clearWorthless, wipedOut } from "../../client/risk-keeper.js";
import { buildExit, buildTrade } from "../../client/risk-exit.js";
import { exitWithSplitFallback } from "../../client/risk-exit-fallback.js";
const D: Partial<rc.Dials> = { utilMaxBps: 200n, lLaunch: 2000n, lev: [2000n, 2000n, 2000n], epochSlots: 12n };
const w = new World(), user = (m: bigint) => w.user(m), GIFT = w.rent(0);
const gift = (p: Pool, u: User) => { const thief = w.payer; w.must([SystemProgram.transfer({ fromPubkey: thief.publicKey, toPubkey: w.recKey(p, u), lamports: GIFT })]); };
console.log(`the gift is ${GIFT} lamports (rent of an account without data)`);
const steps = async (p: Pool, u: User) => { const e = await buildExit(w.conn, { ...p, holderPortfolio: u.pfl, holderOwner: u.key }); return e.steps.map((s) => s.op).join("+"); };

await section("ACTIVE", async () => {
  const m = w.market(), p = w.pool(m, 100_000n * U, D), a = user(1000n * U), b = user(1000n * U), c = user(1000n * U);
  lands("A0.p2p", w.p2p(m, a, c, 5n * U)); lands("A0.p2p2", w.p2p(m, b, c, 5n * U));
  const s1 = user(5000n * U); w.wait(1n); lands("A0.somebody-is-short-against-the-pool", go(w, p, m, s1, false, 20n * U)); check("A0b.pool-is-long-so-a-long-may...", true, `pool ${w.units(p.lpPortfolio, m)}`);
  // the exits below sell a P2P long: they need a pool that is SHORT
  const l1 = user(5000n * U); lands("A0c.somebody-is-long-against-the-pool", go(w, p, m, l1, true, 60n * U)); console.log(`pool ${w.units(p.lpPortfolio, m)}`);
  lands("A1.control-no-gift-exit-lands", await clientExit(w, p, a));
  gift(p, b); const r = await clientExit(w, p, b); check("A2.gift-exit", r.ok, `steps ${r.steps}: ${r.ok ? "landed" : `refused ${r.code}`}; still holds ${w.units(b.pfl, m)}`);
  const f = await exitWithSplitFallback({ build: (q) => buildExit(w.conn, { ...p, holderPortfolio: b.pfl, holderOwner: b.key }, q), send: async (ixs) => { const s = w.send(ixs, [b.kp], b.kp); return { landed: s.ok, code: s.code }; }, legQty: async () => { const u = w.units(b.pfl, m); return u < 0n ? -u : u; } });
  check("A3.split-fallback-gets-out", f.flat, `stop ${f.stop}, left ${f.remaining}`);
  const n = user(1000n * U); gift(p, n); const t = w.send(await buildTrade(w.conn, { ...p, takerPortfolio: n.pfl, takerOwner: n.key, buys: true, qty: U, limitPx: 200n * U }), [n.kp], n.kp);
  check("A4.new-user-first-order-after-a-gift", t.ok, t.ok ? "landed" : `refused ${t.code}`);
  // more lamports than the rent; and an address that somebody else has got halfway (allocated, not ours yet)
  const init = (u: User) => rc.initRec(w.rc, { cfg: p.cfg, payer: w.payer.publicKey, takerPortfolio: u.pfl }), first = async (u: User) => w.send(await buildTrade(w.conn, { ...p, takerPortfolio: u.pfl, takerOwner: u.key, buys: true, qty: U, limitPx: 200n * U }), [u.kp], u.kp);
  const rich = user(1000n * U), half = user(1000n * U), before = async (u: User) => BigInt((await w.conn.getAccountInfo(u.key))!.lamports);
  w.must([SystemProgram.transfer({ fromPubkey: w.payer.publicKey, toPubkey: w.recKey(p, rich), lamports: 5_000_000 })]); const x0 = await before(rich); lands("G1.more-than-the-rent", await first(rich)); { const paid = x0 - await before(rich); check("G1b.the-holder-pays-no-rent", paid <= 10_000n, `${paid} lamports`); };
  w.must([SystemProgram.transfer({ fromPubkey: w.payer.publicKey, toPubkey: w.recKey(p, half), lamports: Number(rc.REC_RENT) }), init(half)]); lands("G2.halfway", await first(half));
  const again = await buildTrade(w.conn, { ...p, takerPortfolio: half.pfl, takerOwner: half.key, buys: true, qty: U, limitPx: 200n * U }); check("G3.with-a-record-only-the-price-check-and-the-order", again.length === 2, `${again.length} instructions`);
  const fresh = await buildTrade(w.conn, { ...p, takerPortfolio: user(1000n * U).pfl, takerOwner: a.key, buys: true, qty: U, limitPx: 200n * U }); check("G4.nor-for-a-free-address", fresh.length === 2, `${fresh.length} instructions`);
});
await section("WINDDOWN", async () => {
  const m = w.market({ maxStaleness: 40n }), p = w.pool(m, 10_000n * U, D), a = user(1000n * U), b = user(1000n * U), c = user(1000n * U);
  lands("W0.p2p", w.p2p(m, a, c, 5n * U)); lands("W0.p2p2", w.p2p(m, b, c, 5n * U)); w.wait(60n);
  gift(p, a); gift(p, b); const s = await clientExit(w, p, a); check("W1.old-price-exit-after-a-gift", s.ok, `steps ${s.steps}: ${s.ok ? "landed" : `refused ${s.code}`}; market status ${w.M(m).status}`);
  if (w.M(m).status === 0) w.must([core.startWindDown(w.core, { market: m.key })]);
  { const r = await clientExit(w, p, b); check("W3.wind-down-exit-after-a-gift", r.ok, `steps ${r.steps}: ${r.ok ? "landed" : `refused ${r.code}`}; still holds ${w.units(b.pfl, m)}`); }
  lands("W2.control-without-gift", await clientExit(w, p, c));
});
await section("WIPE", async () => {
  const m = w.market(), p = w.pool(m, 50_000n * U, D), a = user(107n * U), l = user(1000n * U), z = user(1000n * U), z2 = user(1000n * U); w.fundPot(m, "buffer", 1000n * U);
  lands("K0.p2p", w.p2p(m, l, a, 20n * U)); w.price(m, 112n * U); lands("K1.short-liquidated", w.liquidate(a.pfl)); const x = w.M(m); check("K1b.longs-wiped", wipedOut(x).long, `contracts ${x.oiLong}, units ${x.rawBasisLong}`);
  { const r = go(w, p, m, z, true, U); check("K2.nobody-can-open", !r.ok, r.ok ? "LANDED" : r.err.slice(0, 90)); }
  gift(p, l); const r = w.send(await clearWorthless(w.conn, { ...p }, l.pfl)); check("K3.keeper-clearWorthless-after-a-gift", r.ok, r.ok ? "landed" : `refused ${r.code}`);
  { const q = go(w, p, m, z2, true, U); check("K4.market-open-again", q.ok, q.ok ? "landed" : q.err.slice(0, 90)); }
});
books("END", w);
report();
