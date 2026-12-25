/**
 * The crank arithmetic of FeedRelay against its BigInt mirror (../feedrelay-crankmath-mirror.ts), with the real Core behind it: every row of
 * ../feedrelay-crankmath-rows.ts, then random states (FUZZ, SEED). A row writes one relay cfg and one Core market, cranks once, and compares
 * the event, the cfg, the price and the slot of the market. Whatever the mirror calls a failure must leave both accounts as they were.
 */
import { PublicKey } from "@solana/web3.js";
import { RelayWorld } from "./relayworld.js";
import { check, events, finish, MKT, num, rows } from "./world.js";
import { parseRelayCfg } from "../../client/feedrelay.js";
import { ROWS, rowState, Row } from "../feedrelay-crankmath-rows.js";
import { crank as mirror, show, Cfg, Mkt, PREM_ZERO as PZ, packFunding, FUND_DEN as F, MAX_PRICE } from "../feedrelay-crankmath-mirror.js";

const CF = { alpha: 280, maxDev: 288, ewma: 296, mult: 304, minFundDt: 312, crankCount: 320, cumFund: 328, carry: 336 } as const;
const MF: Record<keyof Mkt, string> = { markPrice: "markPrice", lastSlot: "lastOracleSlot", maxStal: "maxStaleness", maxMove: "maxMoveBps", oiL: "oiLong", oiS: "oiShort", rL: "rawBasisLong", rS: "rawBasisShort",
  fundingCfg: "fundingCfg", prem: "premiumEwma" };
const wd = new RelayWorld(), src = wd.source(0xb7), x = wd.relayMarket(src, { fundingCfg: packFunding({ maxFundBps: 1000n }) });
const cfg0 = Buffer.from(wd.data(x.cfg)), mkt0 = Buffer.from(wd.data(x.market));

/** what happened, against the mirror; null when they agree */
function run(c: Cfg, mk: Mkt, rawP: bigint, cur: bigint): { bad: string | null; kind: string } {
  const cb = Buffer.from(cfg0), mb = Buffer.from(mkt0);
  for (const [f, at] of Object.entries(CF)) cb.writeBigUInt64LE(c[f as keyof typeof CF] as bigint, at);
  cb[344] = c.carrySign; cb.writeUInt32LE(Number(c.tag), 348);
  for (const [f, name] of Object.entries(MF)) mb.writeBigUInt64LE(mk[f as keyof Mkt], MKT[name].at);
  wd.set(x.cfg, cb, wd.relay); wd.set(x.market, mb, wd.core); wd.post(src, rawP);
  const h = mirror(c, mk, rawP, cur), s = wd.send(wd.crankIx(x)), ca = wd.data(x.cfg), ma = wd.data(x.market), p = parseRelayCfg(ca), e = events(s.logs).filter((v) => v[0] === 123n || v[0] === 127n);
  const m = (f: string) => num(ma, MKT[f]);
  let ok = false;
  if (h.kind === "fail") ok = !s.ok && ca.equals(cb) && ma.equals(mb);
  else if (s.ok && e.length === 1) {
    const sm = p.ewmaPrice === h.ewma && BigInt(p.ewmaTag) === h.tag;
    if (h.kind === "hold") ok = sm && e[0][0] === 127n && e[0][1] === h.target && e[0][2] === h.dt && e[0][3] === h.need && e[0][4] === h.fundK && ma.equals(mb) && p.crankCount === c.crankCount && p.fundCarry === c.carry && p.carrySign === c.carrySign && p.cumFundK === c.cumFund;
    else ok = sm && e[0][0] === 123n && e[0][1] === h.np && e[0][2] === BigInt(h.fundSign) && e[0][3] === h.fundK && e[0][4] === h.cnt && p.crankCount === h.cnt && p.fundCarry === h.carry && p.carrySign === h.carrySign && p.cumFundK === h.cumFund
      && m("markPrice") === h.np && m("lastOracleSlot") === cur;
  }
  return { bad: ok ? null : `want ${show(h)}; got ${s.ok ? "ok" : `error ${s.code}`} ${e.map(String)} mark ${m("markPrice")} carry ${p.fundCarry}/${p.carrySign}\n${s.logs.slice(-5).join("\n")}`, kind: h.kind };
}
function at(slot: bigint) { wd.clock(slot, wd.ts + 1n); }

function row(r: Row) {
  if (r.travel === "past-720k") at(1_000_000n);
  if (r.travel === "tag-wrap") at((wd.slot / (1n << 32n) + 2n) * (1n << 32n) - 1n);
  if (r.travel === "plus-2^41") at(wd.slot + (1n << 41n) + 1_000n);
  const { c, mk, rawP } = rowState(r, wd.slot), o = run(c, mk, rawP, wd.slot);
  check(r.id, !o.bad && o.kind === r.want, `${r.why}: ${o.bad ?? o.kind}`);
}
at(20_000n);
for (const r of ROWS.filter((v) => !v.travel)) row(r);
for (const t of ["past-720k", "tag-wrap", "plus-2^41"] as const) for (const r of ROWS.filter((v) => v.travel === t)) row(r);

// ---- the first price of a market, and prices so low that a step rounds to nothing ----
at(1_000_000n);
const base: Cfg = { alpha: 0n, maxDev: 0n, ewma: 0n, tag: 0n, mult: 10_000n, minFundDt: 1n, crankCount: 0n, cumFund: 0n, carry: 0n, carrySign: 0 };
const none: Mkt = { markPrice: 0n, lastSlot: 999_999n, oiL: 0n, oiS: 0n, rL: 0n, rS: 0n, maxMove: 50n, fundingCfg: 0n, prem: PZ, maxStal: 600n }, held = { oiL: 1_000_000n, oiS: 1_000_000n, rL: 100_000_000n, rS: 100_000_000n };
const one = (id: string, kind: string, mk: Partial<Mkt>, p: bigint) => { const o = run(base, { ...none, ...mk }, p, wd.slot); check(id, !o.bad && o.kind === kind, o.bad ?? `${o.kind}, wanted ${kind}`); };
one("FP.first-price-lands-whole", "crank", {}, 100_000_000n);
one("FP.first-price-one-cent", "crank", {}, 10_000n);
one("FP.first-price-below-one-cent-refused", "fail", {}, 9_999n);
one("FP.same-slot-as-the-market-held", "hold", { lastSlot: 1_000_000n }, 100_000_000n);
one("HD.next-slot-without-room-held", "hold", { ...held, markPrice: 399n }, 500n);
one("HD.full-step-without-room-refused", "fail", { ...held, markPrice: 199n, lastSlot: 999_990n }, 500n);
one("HD.half-step-rounds-the-rate-down", "hold", { ...held, maxMove: 5n, markPrice: 100_000_000n }, 100_022_000n);   // 5 bps halved is 2, not 2.5
one("HD.half-step-inside-lands", "crank", { ...held, maxMove: 5n, markPrice: 100_000_000n }, 100_019_999n);
one("OI.price-above-the-size-limit-refused", "fail", { ...held, oiL: 1_000_000_000_000_000n, oiS: 1_000_000_000_000_000n, markPrice: 100_000_000n, lastSlot: 999_990n }, 100_400_000n);

// ---- random states ----
const N = Number(process.env.FUZZ ?? 6_000); let seed = BigInt(process.env.SEED ?? 1);
const rnd = (n: bigint) => { seed = (seed * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n); return ((seed >> 20n) * n) >> 44n; };
const pick = <T,>(a: T[]) => a[Number(rnd(BigInt(a.length)))];
const kinds: Record<string, number> = {}; let bad = 0;
at(5_000_000n);
for (let i = 0; i < N; i++) {
  const mark = pick([rnd(300n), rnd(20_000n), rnd(1_000_000n), 1_000_000n + rnd(200_000_000n), 100_000_000_000n + rnd(100_000_000_000n), MAX_PRICE - rnd(1000n)]), empty = rnd(8n) === 0n;
  const oi = pick([1n, 1_000_000n, rnd(1_000_000_000_000n)]), maxMove = pick([1n, 2n, 3n, 5n, 50n, 100n, rnd(1500n) + 1n]), step = (mark * maxMove) / 10_000n;
  const maxFund = pick([1n, 10n, 100n, 1000n]), dt = pick([0n, 1n, 1n, 2n, 3n, rnd(50n), rnd(700n), rnd(9_000n), 700_000n + rnd(40_000n)]);
  const paper = () => pick([oi, oi, oi + rnd(oi) + 1n, (oi * 19n) / 10n, oi * 100n, oi * 1_000n + rnd(oi)]);   // raw units of a side: whole, or cut by a bankruptcy
  const mk: Mkt = { markPrice: mark, lastSlot: wd.slot - dt, oiL: empty ? 0n : oi, oiS: empty ? 0n : oi, rL: empty ? 0n : paper(), rS: empty ? 0n : paper(), maxMove,
    fundingCfg: rnd(5n) === 0n ? 0n : packFunding({ base: pick([0n, rnd(3000n)]), dead: pick([0n, rnd(500n)]), maxFundBps: maxFund, decay: pick([0n, 10n, rnd(9_000n)]) }),
    prem: pick([PZ, PZ + rnd(150_001n), PZ - rnd(150_001n)]), maxStal: pick([2n, 300n, 600n, 1500n, 9_000n]) };
  const alpha = pick([0n, 0n, 5_000n, 10_000n, rnd(10_001n)]), ewma = alpha === 0n ? 0n : pick([0n, mark, mark + rnd(step * 3n + 2n)]);
  const c: Cfg = { alpha, maxDev: alpha === 0n ? 0n : pick([0n, 10n, 100n, 2_000n]), ewma, tag: pick([0n, (wd.slot + 1n) & 0xFFFFFFFFn]), mult: pick([5_000n, 10_000n, 20_000n, 0n]), minFundDt: pick([1n, 10n, 100n]),
    crankCount: rnd(1000n), cumFund: rnd(1n << 40n), carry: pick([0n, rnd(F), rnd(100n * F), rnd(1n << 58n)]), carrySign: Number(rnd(2n)) };
  const off = pick([0n, rnd(10n), rnd(step + 2n), step, step / 2n, step + 1n, rnd(3n * step + 3n)]), raw = rnd(2n) === 0n ? mark + off : mark > off ? mark - off : 1n, rawP = raw < 1n ? 1n : raw > MAX_PRICE ? MAX_PRICE : raw;
  const o = run(c, mk, rawP, wd.slot); kinds[o.kind] = (kinds[o.kind] ?? 0) + 1;
  if (o.bad && ++bad <= 5) console.log(`#${i} ${show({ c, mk, rawP } as any)}\n${o.bad}`);
}
check("FZ.random-states-agree-with-the-mirror", bad === 0, `${bad} of ${N} differ`);
check("FZ.every-kind-was-reached", ["crank", "hold", "fail"].every((k) => (kinds[k] ?? 0) > N / 100), JSON.stringify(kinds));
console.log(`random states: ${N}, ${JSON.stringify(kinds)}`);
finish("crankmath");
