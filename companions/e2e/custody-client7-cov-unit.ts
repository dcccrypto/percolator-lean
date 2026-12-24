/** Offline unit rows for the coverage-mirror functions of client/custody.ts (checklist item 4, group cov): marketBacking, legRefreshOutcome,
 *  corePaysNow (through legRefreshOutcome), legsOf (through legViews), lazyLegPnl, positionValue. Exact values at the boundaries the grid in
 *  custody-coverage-diff.ts does not hit. CUSTODY_CLIENT = module path (default ../client/custody.js). Run: tsx custody-client7-cov-unit.ts */
import { PublicKey } from "@solana/web3.js";
import { refreshOne, settle } from "../core2/math.js";

const CLIENT = process.env.CUSTODY_CLIENT || "../client/custody.js";
let bad = 0; const row = (id: string, ok: boolean, d: string) => { if (!ok) bad++; console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${d}`); return ok; };
const M64 = (1n << 64n) - 1n, KDEN = 10n ** 10n, K0 = 10n ** 12n;
const MKT = new PublicKey(Buffer.alloc(32, 9));
type MO = { status?: number; bps?: number; R?: bigint; I?: bigint; P?: bigint; F?: bigint };
const mk = (o: MO = {}) => { const m = Buffer.alloc(424); m[4] = o.status ?? 0; m.writeUInt16LE(o.bps ?? 0, 6);
  m.writeBigUInt64LE(o.R ?? 0n, 360); m.writeBigUInt64LE(o.I ?? 0n, 368); m.writeBigUInt64LE(o.P ?? 0n, 376); m.writeBigUInt64LE(o.F ?? 0n, 384);
  m.writeBigUInt64LE(K0, 304); m.writeBigUInt64LE(K0, 312); return m; };
const thrown = (f: () => unknown) => { try { f(); return ""; } catch (e: any) { return String(e?.message ?? e); } };

async function main() {
  const C: any = await import(CLIENT);

  // --- marketBacking: length guard (line 158)
  for (const n of [0, 400, 423, 425, 464, 600]) row(`CV1.len-${n}`, thrown(() => C.marketBacking(Buffer.alloc(n))).includes("not a Core market"), `length ${n} refused`);
  row("CV1.len-424", thrown(() => C.marketBacking(Buffer.alloc(424))) === "", "424 accepted");

  // --- availIns (lines 159-165)
  const av = (o: MO) => C.marketBacking(mk(o)).availIns as bigint;
  row("CV2.avail-bps0", av({ bps: 0, I: 100n, F: 7n }) === 0n, "bps 0 -> 0 even with insurance");
  row("CV2.avail-half", av({ bps: 5000, I: 100n }) === 50n, "cap 50 of nav 100");
  row("CV2.avail-1bp", av({ bps: 1, I: 10000n }) === 1n, "1 bp of 10000 = 1");
  row("CV2.avail-div", av({ bps: 5000, I: 20000n }) === 10000n, "20000*5000/10000 (divisor exactly 10000)");
  row("CV2.avail-floor", av({ bps: 3333, I: 10001n }) === 3333n, "floor(10001*3333/10000)=3333");
  row("CV2.avail-full", av({ bps: 10000, I: 100n, F: 40n }) === 100n, "bps 10000: cap = nav 140, minus F 40 = 100, I-limited to 100");
  row("CV2.avail-fronted", av({ bps: 5000, I: 100n, F: 40n }) === 30n, "cap 70 - F 40 = 30 < I");
  row("CV2.avail-F>cap", av({ bps: 1000, I: 100n, F: 100n }) === 0n, "cap 20 <= F 100 -> 0 (not negative)");
  row("CV2.avail-F=cap", av({ bps: 5000, I: 100n, F: 100n }) === 0n, "cap 100 = F 100 -> 0");
  row("CV2.avail-Fcap-eq", av({ bps: 5000, I: 0n, F: 0n }) === 0n, "all zero");
  row("CV2.avail-I-limit", av({ bps: 20000, I: 100n }) === 100n, "bps 20000: cap 200 - F 0 = 200, limited to I 100");
  row("CV2.avail-over-10000", av({ bps: 10001, I: 10000n, F: 10000n }) === 10000n, "bps>10000 still I-limited");
  row("CV2.avail-sat-10001", av({ bps: 10001, I: 1n << 63n, F: 1n << 63n }) === 1n << 63n, "nav saturates at 2^64-1; cap = nav*10001/10000 exceeds nav, cap-F >= I");
  row("CV2.avail-sat-10000", av({ bps: 10000, I: 1n << 63n, F: 1n << 63n }) === (1n << 63n) - 1n, "bps 10000, nav saturated: cap = 2^64-1, cap-F = 2^63-1 < I");
  row("CV2.avail-sat-edge", av({ bps: 10000, I: M64 - 5n, F: 5n }) === M64 - 5n, "I+F = 2^64-1 exactly: nav = 2^64-1, cap-F = I");
  row("CV2.avail-sat-edge+1", av({ bps: 10000, I: M64 - 4n, F: 5n }) === M64 - 5n, "I+F = 2^64: nav saturates at 2^64-1, cap-F = I-1");

  // --- covered / deferred (line 168)
  const cv = (o: MO) => { const b = C.marketBacking(mk(o)); return `${b.covered}/${b.deferred}`; };
  const cases: [string, MO, string][] = [
    ["P0", { P: 0n }, "true/false"], ["P0-deferred", { P: 0n, status: 1 }, "false/true"], ["P0-bps", { P: 0n, bps: 100 }, "true/false"],
    ["R=P", { R: 5n, P: 5n }, "true/false"], ["R=P-1", { R: 4n, P: 5n }, "false/false"], ["R=P+1", { R: 6n, P: 5n }, "true/false"],
    ["R>=P-deferred", { R: 6n, P: 5n, status: 2 }, "false/true"], ["R0P1", { R: 0n, P: 1n }, "false/false"], ["R1P2-bps0", { R: 1n, P: 2n }, "false/false"],
    ["ins-exact", { R: 0n, I: 100n, bps: 5000, P: 50n }, "true/false"], ["ins-short", { R: 0n, I: 100n, bps: 5000, P: 51n }, "false/false"],
    ["ins-R+avail", { R: 10n, I: 100n, bps: 5000, P: 60n }, "true/false"], ["ins-R+avail-1", { R: 10n, I: 100n, bps: 5000, P: 61n }, "false/false"],
    ["ins-deferred", { R: 10n, I: 100n, bps: 5000, P: 60n, status: 1 }, "false/true"],
    ["ins-1bp", { I: 10000n, bps: 1, P: 1n }, "true/false"], ["ins-1bp-short", { I: 10000n, bps: 1, P: 2n }, "false/false"],
    ["ins-bps0", { I: 10000n, bps: 0, P: 1n }, "false/false"],
    ["ovf-exact", { R: M64 - 5n, I: 5n, bps: 10000, P: M64 }, "true/false"], ["ovf-by1", { R: M64 - 4n, I: 5n, bps: 10000, P: M64 }, "false/false"],
    ["ovf-big", { R: M64 - 1n, I: 5n, bps: 10000, P: M64 }, "false/false"], ["ovf-huge", { R: M64, I: 5n, bps: 10000, P: M64 }, "false/false"],
    ["ovf-lowP", { R: M64 - 1n, I: 9n, bps: 10000, P: 3n }, "false/false"],   // the rewritten Core always adds the two: past 2^64-1 the refresh is refused
  ];
  for (const [n, o, w] of cases) { const g = cv(o); row(`CV3.cov-${n}`, g === w, `${g} want ${w}`); }
  // overflow with R < P and R + avail overflowing: not paid even though the (wrapped/unbounded) sum >= P
  row("CV3.cov-ovf-notpaid", C.marketBacking(mk({ R: M64 - 2n, I: 9n, bps: 10000, P: M64 })).covered === false, "R+avail overflows 2^64-1 -> checkedAdd64 error -> not covered");

  // --- authority offsets (line 170): distinct bytes everywhere
  const pat = Buffer.alloc(424); for (let i = 0; i < 424; i++) pat[i] = (i * 37 + 11) & 255; pat[4] = 0;
  const b = C.marketBacking(pat);
  row("CV4.insAuth", Buffer.from(b.insuranceAuth.toBytes()).equals(pat.subarray(112, 144)), "insuranceAuth = bytes 112..144");
  row("CV4.bufAuth", Buffer.from(b.bufferAuth.toBytes()).equals(pat.subarray(144, 176)), "bufferAuth = bytes 144..176");
  const zz = mk(); zz.fill(0xaa, 111, 112); zz.fill(0xdd, 176, 177);
  const bz = C.marketBacking(zz);
  row("CV4.auth-zero-edges", bz.insuranceAuth.equals(PublicKey.default) && bz.bufferAuth.equals(PublicKey.default), "neighbouring bytes not part of the keys");

  // --- legRefreshOutcome (lines 180-188), exact values
  const lo = (side: number, rb: bigint, eK: bigint, k: bigint, pp: bigint, o: MO) => C.legRefreshOutcome(side, rb, eK, k, pp, mk(o));
  const eq = (id: string, got: any, claim: bigint, tot: bigint, paid: boolean) => row(id, got.claim === claim && got.totalPosPnl === tot && got.paidNow === paid,
    `claim ${got.claim} P ${got.totalPosPnl} paid ${got.paidNow} want ${claim} ${tot} ${paid}`);
  const rich = { R: M64 / 2n, P: 1000n };
  eq("CV5.side0-no-gain", lo(0, 100n, K0, 2n * K0, 10n, rich), 10n, 1000n, true);
  eq("CV5.side0-no-loss", lo(0, 100n, 2n * K0, K0, 10n, rich), 10n, 1000n, true);
  eq("CV5.side1-gain", lo(1, 100n, K0, 2n * K0, 10n, rich), 10010n, 11000n, true);
  eq("CV5.side2-gain", lo(2, 100n, K0, 2n * K0, 10n, rich), 10010n, 11000n, true);
  eq("CV5.gain-floor", lo(1, 3n, K0, K0 + 7_000_000_000n, 0n, { R: 100n, P: 0n }), 2n, 2n, true);
  eq("CV5.gain-same-k", lo(1, 100n, K0, K0, 10n, rich), 10n, 1000n, true);
  eq("CV5.gain-roomPos", lo(1, 100n, K0, 2n * K0, M64 - 10n, { P: 0n }), M64, 10n, false);
  eq("CV5.gain-roomTot", lo(1, 100n, K0, 2n * K0, 0n, { P: M64 - 10n, R: M64 }), 10n, M64, true);
  eq("CV5.gain-roomTot-lt", lo(1, 100n, K0, 2n * K0, 5n, { P: M64 - 10n, R: 0n }), 15n, M64, false);
  eq("CV5.gain-clamp-raw", lo(1, M64, K0, K0 + M64, 0n, { P: 0n, R: M64 }), M64, M64, true);
  eq("CV5.loss-ceil", lo(1, 3n, K0 + 1n, K0, 5n, rich), 4n, 999n, true);
  eq("CV5.loss-dk", lo(1, 3n, 2n * K0 + 1n, K0, 700n, { R: M64 / 2n, P: 700n }), 399n, 399n, true);
  eq("CV5.loss-all-burned", lo(1, 100n, 2n * K0, K0, 3n, { R: M64 / 2n, P: 10n }), 0n, 7n, true);
  eq("CV5.loss-exact", lo(1, 100n, 2n * K0, K0, 20000n, { R: M64 / 2n, P: 20000n }), 10000n, 10000n, true);
  eq("CV5.loss-same-k", lo(1, 100n, K0, K0, 20n, { R: M64 / 2n, P: 20n }), 20n, 20n, true);
  eq("CV5.loss-clamp", lo(1, M64, M64, 0n, M64, { R: 0n, P: M64 }), 0n, 0n, true);
  eq("CV5.loss-clamp-pp", lo(1, M64, K0 + M64, K0, 7n, { R: 0n, P: 7n }), 0n, 0n, true);
  eq("CV5.rb0", lo(1, 0n, K0, 2n * K0, 4n, { R: 0n, P: 9n }), 4n, 9n, false);

  // --- corePaysNow through the outcome (lines 190-195)
  eq("CV6.P0-posPnl", lo(0, 0n, 0n, 0n, 5n, { R: 0n, P: 0n }), 5n, 0n, false);
  eq("CV6.P0-posPnl-bps", lo(0, 0n, 0n, 0n, 5n, { R: 0n, P: 0n, bps: 10000, I: 100n }), 5n, 0n, false);
  eq("CV6.pp>P", lo(0, 0n, 0n, 0n, 20n, { R: 0n, I: 100n, bps: 10000, P: 10n }), 20n, 10n, false);
  eq("CV6.pp=P", lo(0, 0n, 0n, 0n, 10n, { R: 0n, I: 100n, bps: 10000, P: 10n }), 10n, 10n, true);
  eq("CV6.pp=P-1", lo(0, 0n, 0n, 0n, 9n, { R: 0n, I: 100n, bps: 10000, P: 10n }), 9n, 10n, true);
  eq("CV6.ins-exact", lo(0, 0n, 0n, 0n, 50n, { R: 0n, I: 100n, bps: 5000, P: 50n }), 50n, 50n, true);
  eq("CV6.ins-short", lo(0, 0n, 0n, 0n, 51n, { R: 0n, I: 100n, bps: 5000, P: 51n }), 51n, 51n, false);
  eq("CV6.ins-deferred", lo(0, 0n, 0n, 0n, 50n, { R: 0n, I: 100n, bps: 5000, P: 50n, status: 1 }), 50n, 50n, false);
  eq("CV6.R>=P-deferred", lo(0, 0n, 0n, 0n, 5n, { R: 9n, P: 5n, status: 1 }), 5n, 5n, false);
  eq("CV6.R=P", lo(0, 0n, 0n, 0n, 5n, { R: 5n, P: 5n }), 5n, 5n, true);
  eq("CV6.R=P-1", lo(0, 0n, 0n, 0n, 5n, { R: 4n, P: 5n }), 5n, 5n, false);
  eq("CV6.tot-ovf", lo(0, 0n, 0n, 0n, M64, { R: M64 - 1n, I: 9n, bps: 10000, P: M64 }), M64, M64, false);
  eq("CV6.tot-exact", lo(0, 0n, 0n, 0n, M64, { R: M64 - 5n, I: 5n, bps: 10000, P: M64 }), M64, M64, true);
  eq("CV6.pp0", lo(0, 0n, 0n, 0n, 0n, { R: 0n, P: 77n, status: 2 }), 0n, 77n, true);

  // --- lazyLegPnl (lines 199-205)
  const lz = (rb: bigint, eK: bigint, k: bigint) => C.lazyLegPnl(rb, eK, k) as bigint;
  const lzr = (id: string, g: bigint, w: bigint) => row(id, g === w, `${g} want ${w}`);
  lzr("CV7.rb0-gain", lz(0n, K0, 2n * K0), 0n); lzr("CV7.rb0-loss", lz(0n, 2n * K0, K0), 0n); lzr("CV7.rb0-same", lz(0n, K0, K0), 0n);
  lzr("CV7.rb1-gain", lz(1n, K0, 2n * K0), 100n); lzr("CV7.rb1-same", lz(1n, K0, K0), 0n);
  lzr("CV7.gain", lz(100n, K0, 2n * K0), 10000n); lzr("CV7.gain-floor", lz(3n, K0, K0 + 7_000_000_000n), 2n);
  lzr("CV7.gain-floor1", lz(1n, K0, K0 + 1n), 0n); lzr("CV7.gain-big-k", lz(7n, 5n, 10n ** 12n + 5n), 700n);
  lzr("CV7.gain-sub", lz(1000n, 3n * K0, 4n * K0), 100000n);
  lzr("CV7.loss", lz(100n, 2n * K0, K0), -10000n); lzr("CV7.loss-ceil1", lz(1n, K0 + 1n, K0), -1n);
  lzr("CV7.loss-ceil3", lz(3n, K0 + 1n, K0), -1n); lzr("CV7.loss-ceil2", lz(1n, K0 + KDEN + 1n, K0), -2n);
  lzr("CV7.loss-exact1", lz(1n, K0 + KDEN, K0), -1n); lzr("CV7.loss-exact+1", lz(2n, K0 + KDEN + 1n, K0), -3n);
  lzr("CV7.loss-big-rb", lz(10n ** 10n, 2n * K0, K0), -(10n ** 12n)); lzr("CV7.loss-sub", lz(1000n, 4n * K0, 3n * K0), -100000n);
  lzr("CV7.same", lz(5n, K0, K0), 0n); lzr("CV7.same-big", lz(M64, M64, M64), 0n);
  lzr("CV7.loss-neg-zero", Object.is(Number(lz(0n, 3n, 2n)), 0) ? 0n : 1n, 0n);

  // --- legsOf through legViews (lines 197-198)
  const o = (i: number) => 136 + 96 * i;
  const put = (d: Buffer, i: number, side = 1, rb = 100n, eK = K0, pp = 0n) => { const p = o(i); d[p] = 1; d[p + 1] = side; MKT.toBuffer().copy(d, p + 16);
    d.writeBigUInt64LE(rb, p + 48); d.writeBigUInt64LE(eK, p + 56); d.writeBigUInt64LE(pp, p + 64); return d; };
  const mm = new Map([[MKT.toBase58(), mk({ R: 5n })]]);
  const slots = (d: Buffer) => { try { return C.legViews(d, mm).map((l: any) => l.slot).join(","); } catch (e: any) { return "throws:" + String(e?.message).slice(0, 40); } };
  for (let i = 0; i < 8; i++) row(`CV8.slot-${i}`, slots(put(Buffer.alloc(904), i)) === String(i), `only slot ${i} found: ${slots(put(Buffer.alloc(904), i))}`);
  row("CV8.slot-all", slots([0, 1, 2, 3, 4, 5, 6, 7].reduce((d, i) => put(d, i), Buffer.alloc(904))) === "0,1,2,3,4,5,6,7", "all 8 slots in order");
  row("CV8.slot-8-ignored", slots(put(Buffer.alloc(1100), 8)) === "", "slot 8 (offset 904) is not a leg even in a longer buffer");
  row("CV8.flag-0", slots(Buffer.alloc(904)) === "", "no active leg");
  row("CV8.flag-2", slots((() => { const d = Buffer.alloc(904); d[o(2)] = 2; return put(d, 2); })()) === "2", "flag 2 is active (!== 0)");
  // truncated buffers: a leg slot is only read if all 96 bytes are present
  for (const [n, len] of [["short95", o(1) + 95], ["short50", o(1) + 50], ["short1", o(1) + 1], ["short-prev", o(0) + 96 - 1]] as [string, number][]) {
    const d = Buffer.alloc(len); d[o(1)] = len > o(1) ? 1 : 0; if (len >= o(0) + 96) { /* slot 0 empty */ }
    row(`CV8.${n}`, slots(d) === "", `truncated to ${len}: slot 1 not read: ${slots(d)}`);
  }
  { const d = Buffer.alloc(o(1) + 96); put(d, 1); row("CV8.exact-fit", slots(d) === "1", "buffer exactly o+96 holds slot 1"); }
  { const d = Buffer.alloc(o(7) + 96); put(d, 7); row("CV8.exact-fit-7", slots(d) === "7", "904-byte buffer holds slot 7"); }
  { const d = Buffer.alloc(300); d[o(2) - 1] = 1; row("CV8.short-flag-undefined", slots(d) === "", "past-the-end flag byte is not a leg"); }
  row("CV8.no-market", slots(put(Buffer.alloc(904), 3)) === "3" && thrown(() => C.legViews(put(Buffer.alloc(904), 3), new Map())).includes("leg 3: market"), "missing market refused");
  // leg fields at their offsets
  { const d = Buffer.alloc(904); put(d, 2, 1, 777n, K0, 55n); d.writeBigUInt64LE(33n, o(2) + 80); d.writeBigUInt64LE(44n, o(2) + 88);
    const l = C.legViews(d, mm)[0];
    row("CV8.fields", l.slot === 2 && l.rawBasis === 777n && l.entryK === K0 && l.posPnl === 55n && l.lockedMm === 44n && l.k === K0 && l.market.equals(MKT), "leg fields"); }

  // --- positionValue (lines 224-227)
  const pd = (cap: bigint, lock: bigint) => { const d = Buffer.alloc(904); for (const [off, v] of [[8, 3n], [24, 5n], [96, 7n], [120, 11n], [128, 13n]] as [number, bigint][]) d.writeBigUInt64LE(v << 40n, off);
    d.writeBigUInt64LE(lock, 112); d.writeBigUInt64LE(cap, 104); return d; };
  const L = (pp: bigint, lz: bigint) => ({ posPnl: pp, lazyPnl: lz }) as any;
  const pv = (cap: bigint, lock: bigint, legs: any[]) => C.positionValue(pd(cap, lock), legs) as bigint;
  const pvr = (id: string, g: bigint, w: bigint) => row(id, g === w, `${g} want ${w}`);
  pvr("CV9.empty", pv(0n, 0n, []), 0n); pvr("CV9.cap-only", pv(1000n, 0n, []), 1000n); pvr("CV9.lock-only", pv(0n, 20n, []), 20n);
  pvr("CV9.cap+lock", pv(1000n, 20n, []), 1020n); pvr("CV9.one-leg", pv(1000n, 20n, [L(300n, 4000n)]), 5320n);
  pvr("CV9.two-legs", pv(1000n, 20n, [L(300n, 4000n), L(50n, 600n)]), 5970n);
  pvr("CV9.neg-lazy", pv(1000n, 20n, [L(300n, -200n), L(50n, -60n)]), 1110n);
  pvr("CV9.v=1", pv(0n, 0n, [L(2n, -1n)]), 1n); pvr("CV9.v=2", pv(1n, 0n, [L(2n, -1n)]), 2n);
  pvr("CV9.v=0", pv(1n, 0n, [L(0n, -1n)]), 0n); pvr("CV9.v=-1", pv(0n, 0n, [L(0n, -1n)]), 0n);
  pvr("CV9.neg-big", pv(10n, 5n, [L(0n, -1000n)]), 0n); pvr("CV9.pos-single-neg-pp", pv(100n, 0n, [L(0n, -99n)]), 1n);
  pvr("CV9.lock-offset", pv(0n, 1n << 40n, []), 1n << 40n); pvr("CV9.cap-offset", pv(1n << 40n, 0n, []), 1n << 40n);

  // --- the same answer as the SDK's mirror of Core (core2 `refreshOne`) on random books
  { let x = 20261224, wrong = 0, paid = 0, first = ""; const rnd = () => { x = (Math.imul(x, 1103515245) + 12345) >>> 0; return x >>> 4; }, big = (n: number) => BigInt(rnd()) % (10n ** BigInt(1 + (rnd() % n)));
    for (let i = 0; i < 20_000; i++) {
      const rb = big(9), eK = K0 + big(9) * 10n ** BigInt(rnd() % 5), kk = K0 + big(9) * 10n ** BigInt(rnd() % 5), pp = big(8), P = pp + big(8), R = big(9), I = big(9), F = big(8), bps = BigInt(rnd() % 3 === 0 ? 0 : rnd() % 10_001), status = rnd() % 5 === 0 ? 1 : 0;
      const a = C.legRefreshOutcome(1, rb, eK, kk, pp, mk({ R, I, P, F, bps: Number(bps), status }));
      const c = refreshOne({ mark: 1n, imBps: 0n, mmBps: 0n, minMargin: 0n, lendBps: bps, active: status === 0 } as any, { k: kk, units: rb, contracts: rb } as any, { owed: P, cash: R, insurance: I, lent: F }, { cash: 0n, units: rb, entryK: eK, unpaid: pp, mm: 0n, im: 0n } as any);
      const s = settle(kk, { owed: P, cash: R, insurance: I, lent: F }, { cash: 0n, units: rb, entryK: eK, unpaid: pp, mm: 0n, im: 0n } as any);
      const ok = a.claim === s.trader.unpaid && a.totalPosPnl === s.pool.owed && a.paidNow === (c.trader.unpaid === 0n); if (a.paidNow && a.claim > 0n) paid++; if (!ok) { wrong++; first ||= `claim ${a.claim}/${s.trader.unpaid} owed ${a.totalPosPnl}/${s.pool.owed} paid ${a.paidNow}/${c.trader.unpaid === 0n}`; }
    }
    row("CV10.same-as-the-sdk-mirror-of-core", wrong === 0 && paid > 100, `20000 random books, ${paid} with a claim paid now, ${wrong} different ${first}`); }

  console.log(bad ? `${bad} FAILED` : "custody-client7-cov-unit: all ok"); process.exit(bad ? 1 : 0);
}
main();
