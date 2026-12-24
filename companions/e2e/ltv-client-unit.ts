/**
 * Unit (no chain) for client/ltv.ts v7 helpers (PROD-027, pre-review MED-2): `rcLockOpen` and the 1128-aware `lpExitHeadroom`.
 * Run: tsx e2e/ltv-client-unit.ts   (exit 1 on any failure). LTV_CLIENT=<path> runs it against another copy of the client
 * (used to show it FAILS on the ec808a69 client).
 */
import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { PublicKey } from "@solana/web3.js";

let failed = 0;
const check = (id: string, ok: boolean, detail: string) => { if (!ok) failed++; console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const SRC = process.env.LTV_CLIENT ?? "../client/ltv.js";
let L: any;
const call = (f: () => unknown) => { try { return { v: f() as any, err: "" }; } catch (e: any) { return { v: undefined as any, err: String(e?.message ?? e) }; } };

const rcfg = (o: { len?: number; ver?: number; l?: bigint; s?: bigint } = {}) => {
  const b = Buffer.alloc(o.len ?? 472); b.writeUInt32LE(0x43524c50, 0); b.writeUInt8(o.ver ?? 7, 7);
  if (b.length >= 448) b.writeBigUInt64LE(o.l ?? 0n, 440); if (b.length >= 456) b.writeBigUInt64LE(o.s ?? 0n, 448); return b;
};
const mkt = (st: number, len = 1024) => { const b = Buffer.alloc(len); b.writeUInt8(st, 4); return b; };
const ACTIVE = 0, WINDDOWN = 1, RESOLVED = 2, TOMBSTONED = 3;

// A flat LP with 2,006 USDC, lambda 3 (30000 bps), mark 1, no margin terms: only the lock and the RC's size limit W <= N decide.
const V = 2006n * 1_000_000n, KEY = new PublicKey(Buffer.alloc(32, 7));
const head = (lock: { rcLong: bigint; rcShort: bigint; status: number }): bigint => {
  const market = { status: lock.status, marketId: 1n, markPrice: 1_000_000n, lastOracleSlot: 100n, maxStaleness: 10n, imBps: 0n, mmBps: 0n, minMm: 0n, tradeFeeBps: 0n, kLong: 0n, kShort: 0n,
    oiLong: 20_000_000n, oiShort: 20_000_000n, rawBasisLong: 20_000_000n, rawBasisShort: 20_000_000n, realizedPool: 0n, insurance: 0n, buffer: 0n, totalPosPnl: 0n };
  const lp = { capital: V, totalLockedMm: 0n, totalMm: 0n, totalIm: 0n, legs: [] };
  const vault = { market: KEY, seniorClaim: 0n, shares: 0n, floorBps: 0n, minJunior: 0n }, rcfg = { rcLong: lock.rcLong, rcShort: lock.rcShort, lambdaBps: 30_000n, padBps: 0n };
  const h = L.lpExitHeadroom({ vault, rcfg, market, lp, slot: 100n }); if (h.junior !== h.redeem) throw new Error(`junior ${h.junior}, redeem ${h.redeem}: equal without a senior claim`);
  return h.junior;
};
const open = { rcLong: 20_000_000n, rcShort: 20_000_000n };

(async () => {
L = await import(SRC);
check("U0.exports", typeof L.rcLockOpen === "function", "rcLockOpen is exported");
{ const base = head({ rcLong: 0n, rcShort: 0n, status: ACTIVE });
  check("U1.no-records-everything-is-free", base === V, `no record open: ${base} (want ${V})`);
  for (const st of [ACTIVE, WINDDOWN]) check(`U2.records-open-headroom-0-status-${st}`, head({ ...open, status: st }) === 0n, `rcLong = rcShort = 20,000,000, status ${st}: ${head({ ...open, status: st })} (want 0: the LTV refuses 1128)`);
  check("U3.rcLong-only-headroom-0", head({ rcLong: 1n, rcShort: 0n, status: ACTIVE }) === 0n, `rcLong 1 (one atom): ${head({ rcLong: 1n, rcShort: 0n, status: ACTIVE })}`);
  check("U3b.rcShort-only-headroom-0", head({ rcLong: 0n, rcShort: 1n, status: ACTIVE }) === 0n, `rcShort 1: ${head({ rcLong: 0n, rcShort: 1n, status: ACTIVE })}`);
const want = V - 6_666_667n; // 20 units need N = C * 3 / 1 >= 20,000,000, so 6,666,667 must stay
  check("U4.resolved-releases-to-the-rc-rule", head({ ...open, status: RESOLVED }) === want, `RESOLVED with records open: ${head({ ...open, status: RESOLVED })} (want ${want}: the RC's own size limit, no lock)`); }

{ const r = (o: Parameters<typeof rcfg>[0], st: number) => call(() => L.rcLockOpen(rcfg(o), mkt(st)));
  check("U5.open-and-active-is-locked", r({ l: 1n }, ACTIVE).v === true, `rcLong 1, ACTIVE: ${r({ l: 1n }, ACTIVE).v}`);
  check("U5b.short-only-is-locked", r({ s: 1n }, ACTIVE).v === true, `rcShort 1, ACTIVE: ${r({ s: 1n }, ACTIVE).v}`);
  check("U5c.winddown-is-locked", r({ l: 5n, s: 5n }, WINDDOWN).v === true, `WINDDOWN with records open: ${r({ l: 5n, s: 5n }, WINDDOWN).v}`);
  check("U6.resolved-releases", r({ l: 5n, s: 5n }, RESOLVED).v === false, `RESOLVED: ${r({ l: 5n, s: 5n }, RESOLVED).v}`);
  check("U6b.tombstoned-releases", r({ l: 5n, s: 5n }, TOMBSTONED).v === false, `TOMBSTONED (code branch, never produced by Core): ${r({ l: 5n, s: 5n }, TOMBSTONED).v}`);
  check("U7.flat-is-open", r({}, ACTIVE).v === false, `no record: ${r({}, ACTIVE).v}`);
  check("U8.short-rcfg-throws", /456|shorter/.test(r({ len: 455 }, ACTIVE).err), `455 B: ${r({ len: 455 }, ACTIVE).err.slice(0, 90)}`);
  check("U8b.450B-throws", r({ len: 450 }, ACTIVE).err !== "", `450 B (rcShort would read past the end): ${r({ len: 450 }, ACTIVE).err.slice(0, 60)}`);
  for (const ver of [2, 3, 4, 5, 6, 8]) check(`U9.version-${ver}-throws`, /version byte/.test(r({ ver }, ACTIVE).err), `version byte ${ver} (6 = RC v8): ${r({ ver }, ACTIVE).err.slice(0, 80) || "accepted"}`);
  check("U10.short-market-throws", call(() => L.rcLockOpen(rcfg(), Buffer.alloc(4))).err !== "", "market account of 4 B (no status byte) throws"); }

{ const src = readFileSync(resolve(__dirname, SRC.replace(/\.js$/, ".ts")), "utf8");
  check("U11.no-frees-1-advice", !/each \$1 added frees \$1|frees \$1 per \$1/.test(src), "client text carries no 'each $1 added frees $1' advice (a top-up does not release 1128)");
  check("U12.sync-text-says-1128", /1128/.test(src.slice(src.indexOf("syncStaleRecords") - 900, src.indexOf("syncStaleRecords"))) && !/hold an LpWithdraw at 1029/.test(src), "syncStaleRecords text names 1128, not 1029"); }
process.exit(failed ? 1 : 0);
})();
