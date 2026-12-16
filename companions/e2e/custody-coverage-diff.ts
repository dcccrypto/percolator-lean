/** Differential grid (lane lean-custody-fix6, stop rule for the coverage class): client `legViews(..).backing.covered` and
 *  `claimAfterRefresh` vs an independent mirror of Core d8dee78 Kernels.lean `settleAndRefreshLeg` (793) -> `creditSatGain` (724) /
 *  `settleFirewallLoss` (760, posPnl burn) -> `realizeWinnerPnl` (654) -> `realizeFrontedPnl` (625, checkedAdd64). Offline, no chain.
 *  "pays" = the refresh moves the leg's whole posPnl into capital now (or there is nothing to pay). A checkedAdd64 overflow fails the
 *  refresh in Core (nothing paid), so it counts as "not paid". Exit 1 on any disagreement.
 *  Run: CUSTODY_CLIENT=../client/custody.js tsx custody-coverage-diff.ts   (default head client) */
import { PublicKey } from "@solana/web3.js";
let C: any;
const M64 = (1n << 64n) - 1n, KDEN = 1_000_000n * 10_000n; // POS_SCALE 1e6 * K_SCALE 1e4 (Layout.lean:15,23)
const MKT = new PublicKey("Mkt1111111111111111111111111111111111111111");
type S = { status: number; bps: bigint; R: bigint; I: bigint; P: bigint; F: bigint; side: number; rb: bigint; eK: bigint; k: bigint; pp: bigint };

function core(s: S): { paid: boolean; claim: bigint } {
  let P = s.P, pos = s.pp;
  if (s.side !== 0 && s.rb > 0n) {
    if (s.k > s.eK) { const prod = s.rb * (s.k - s.eK); const g = (prod >> 64n) >= KDEN ? M64 : prod / KDEN;  // mulDiv64Sat
      const room = (M64 - pos) < (M64 - P) ? M64 - pos : M64 - P; const gain = g < room ? g : room; P += gain; pos += gain; }
    else if (s.eK > s.k) { const prod = s.rb * (s.eK - s.k); let loss = (prod + KDEN - 1n) / KDEN; if (loss > M64) loss = M64;  // mulDiv64CeilSat
      const burned = loss < pos ? loss : pos; pos -= burned; P -= burned; }
  }
  if (pos === 0n) return { paid: true, claim: 0n };
  if (s.status !== 0) return { paid: false, claim: pos };
  if (s.R >= P && P > 0n) return { paid: true, claim: pos };
  if (s.bps > 0n && P > 0n) {
    const nav = s.I > M64 - s.F ? M64 : s.I + s.F;
    const capIns = s.bps === 10000n ? nav : (nav * s.bps) / 10000n;
    const avail = capIns > s.F ? (capIns - s.F < s.I ? capIns - s.F : s.I) : 0n;
    if (s.R + avail > M64) return { paid: false, claim: pos };      // checkedAdd64 -> the refresh fails
    return { paid: s.R + avail >= P && pos <= P, claim: pos };
  }
  return { paid: false, claim: pos };
}
function bytes(s: S): { pfl: Buffer; mkt: Buffer } {
  const m = Buffer.alloc(464); m[4] = s.status; m.writeUInt16LE(Number(s.bps), 6);
  m.writeBigUInt64LE(s.R, 176); m.writeBigUInt64LE(s.I, 184); m.writeBigUInt64LE(s.P, 192); m.writeBigUInt64LE(s.F, 360);
  m.writeBigUInt64LE(s.side === 1 ? s.k : 1n, 256); m.writeBigUInt64LE(s.side === 2 ? s.k : 1n, 264);
  const d = Buffer.alloc(976); const o = 144; d[o] = 1; d[o + 1] = s.side; MKT.toBuffer().copy(d, o + 16);
  d.writeBigUInt64LE(s.rb, o + 48); d.writeBigUInt64LE(s.eK, o + 56); d.writeBigUInt64LE(s.pp, o + 64); return { pfl: d, mkt: m };
}
async function main() {
C = await import(process.env.CUSTODY_CLIENT || "../client/custody.js");
let seed = 0x5eed6n; const rnd = (bits: bigint) => { seed = (seed * 6364136223846793005n + 1442695040888963407n) & M64; return seed >> (64n - bits); };
const pick = <T>(a: T[]) => a[Number(rnd(16n)) % a.length];
const edge = (bits: bigint) => pick([0n, 1n, M64, M64 - 1n, rnd(bits), rnd(bits), rnd(bits), rnd(64n)]);
let n = 0, bad = 0, paidCnt = 0, gainCnt = 0, lossCnt = 0, sat = 0; const ex: string[] = [];
const N = Number(process.env.N ?? 300000);
for (let i = 0; i < N; i++) {
  const P = edge(40n); const s: S = { status: pick([0, 0, 0, 0, 1, 2]), bps: pick([0n, 0n, 1n, 2000n, 5000n, 9999n, 10000n]),
    R: edge(40n), I: edge(40n), P, F: edge(38n), side: pick([1, 2]), rb: pick([0n, 1n, rnd(30n), rnd(40n), rnd(64n)]),
    eK: 0n, k: 0n, pp: P === 0n ? 0n : rnd(64n) % (P + 1n) };              // Core invariant: a leg's posPnl <= P+_m
  const base = 10n ** 12n + rnd(40n); const dk = pick([0n, 1n, rnd(20n), rnd(40n), rnd(62n)]);
  const dir = Number(rnd(2n)) % 3; s.eK = base; s.k = dir === 0 ? base : dir === 1 ? base + dk : (base > dk ? base - dk : 0n);
  if (s.k > s.eK) gainCnt++; else if (s.k < s.eK) lossCnt++;
  const { pfl, mkt } = bytes(s); const want = core(s); if (want.claim === M64 || s.P === M64) sat++;
  const lv = C.legViews(pfl, new Map([[MKT.toBase58(), mkt]]))[0]; n++; if (want.paid) paidCnt++;
  const got = { paid: lv.backing.covered as boolean, claim: lv.backing.claimAfterRefresh as bigint };
  if (got.paid !== want.paid || got.claim !== want.claim) { bad++; if (ex.length < 5) ex.push(JSON.stringify({ s, want, got }, (_, v) => typeof v === "bigint" ? v.toString() : v)); }
  const ub = C.unbackedClaims([lv]); if (ub !== (want.paid ? 0n : want.claim)) { bad++; if (ex.length < 5) ex.push(`unbackedClaims ${ub} vs ${want.paid ? 0n : want.claim}`); }
}
console.log(`COVERAGE DIFF: ${n} states (gain ${gainCnt}, loss ${lossCnt}, saturated ${sat}, Core pays ${paidCnt}, pending ${n - paidCnt}): ${bad} disagreements`);
for (const e of ex) console.log(`  ${e}`);
process.exit(bad ? 1 : 0);
}
main();
