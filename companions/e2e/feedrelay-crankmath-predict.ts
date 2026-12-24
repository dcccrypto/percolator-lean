/**
 * Offline check of the `cm` suite design (no chain): for every row of feedrelay-crankmath-rows.ts, the head mirror's outcome must be the row's
 * `want`, and each listed target mutant's mirror outcome must differ from the head's (a PREDICTED kill; the kill table records the real run on the
 * mutant ELF). Then a boundary-biased random differential test of every id in feedrelay-crankmath-equivalent.tsv: the mutated mirror must equal the
 * head mirror on every sampled state (supplementary evidence for the written equivalence reasons, which are the argument).
 *   tsx feedrelay-crankmath-predict.ts [IDS_FILE] [N_FUZZ]      IDS_FILE: the ids to cover (default: every target + every equivalent)
 * Exit 1 on a row whose head outcome is not `want`, a target the row does not separate, an uncovered id, or a fuzz difference.
 */
import fs from "node:fs";
import { crank, show, Cfg, Mkt, FUND_DEN, PREM_ZERO, packFunding, Outcome } from "./feedrelay-crankmath-mirror.js";
import { ROWS, Row, rowState } from "./feedrelay-crankmath-rows.js";

const here = new URL(".", import.meta.url).pathname;
const EQ = fs.readFileSync(here + "feedrelay-crankmath-equivalent.tsv", "utf8").split("\n").filter((l) => l && !l.startsWith("#")).map((l) => l.split("\t")[0]);
const ids = process.argv[2] ? fs.readFileSync(process.argv[2], "utf8").split(/\s+/).filter(Boolean) : [...new Set([...ROWS.flatMap((r) => r.targets), ...EQ])];
const N = Number(process.argv[3] ?? 200_000);
let bad = 0;
const say = (ok: boolean, s: string) => { if (!ok) bad++; console.log(`${ok ? "ok  " : "FAIL"} ${s}`); };

/** the slot a row runs at in this offline check (travel rows: a slot of the kind the suite travels to) */
function slotOf(r: Row): bigint {
  if (r.travel === "tag-wrap") return 3n * (1n << 32n) - 1n;
  if (r.travel === "plus-2^41") return (1n << 41n) + 12_345_678n;
  return 12_345_678n;
}
const killedBy = new Map<string, string[]>();
for (const r of ROWS) {
  const cur = slotOf(r), { c, mk, rawP } = rowState(r, cur), h = crank(c, mk, rawP, cur);
  say(h.kind === r.want, `${r.id}: head ${show(h)}`);
  const sep: string[] = [];
  for (const id of ids) { const o = crank(c, mk, rawP, cur, id); if (show(o) !== show(h)) { sep.push(id); killedBy.set(id, [...(killedBy.get(id) ?? []), r.id]); } }
  for (const t of r.targets) say(sep.includes(t), `${r.id}: separates target ${t}${sep.includes(t) ? ": " + show(crank(c, mk, rawP, cur, t)).slice(0, 160) : ""}`);
  console.log(`     ${r.id} separates: ${sep.join(" ") || "-"}`);
}
for (const id of ids) {
  const k = killedBy.get(id), e = EQ.includes(id);
  if (e && k) say(false, `${id}: listed EQUIVALENT but row(s) ${k.join(", ")} separate it in the mirror`);
  else if (!e && !k) say(false, `${id}: no row separates it and it is not listed equivalent`);
}
console.log(`coverage: ${ids.filter((i) => killedBy.has(i)).length} predicted killed, ${ids.filter((i) => EQ.includes(i)).length} equivalent, of ${ids.length}`);

// ---------------------------------------------------------------- boundary-biased differential fuzz of the equivalents
let seed = 0x9e3779b97f4a7c15n;
const rnd = (n: bigint): bigint => { seed = (seed * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n); return n <= 0n ? 0n : (seed >> 11n) % n; };
const pick = <T,>(a: T[]): T => a[Number(rnd(BigInt(a.length)))];
const near = (x: bigint, s: bigint) => { const d = rnd(2n * s + 1n) - s; const v = x + d; return v < 1n ? 1n : v; };
function randomState(): { c: Cfg; mk: Mkt; rawP: bigint; cur: bigint } {
  const cur = pick([12_345_678n, (1n << 32n) - 1n, (1n << 41n) + 99n, 800_000n + rnd(10n)]);
  const markPrice = pick([1n, 2n, 3n, 1_000n, 1_000_000n, 2_000_001n, 100_000_000n, 100_000_000_000n, 1_000_000_000_000n, 1n + rnd(1_000_000_000_000n)]);
  const maxMove = pick([1n, 2n, 3n, 5n, 50n, 1500n, 1n + rnd(1500n)]);
  const maxStal = pick([1n, 2n, 8n, 600n, 2400n, 9000n, 822_858n, 1_000_000n, rnd(9001n)]);
  const fundingCfg = pick([0n, packFunding({ maxFundBps: 1000n }), packFunding({ base: rnd(65536n), dead: rnd(3n) * rnd(65536n), maxFundBps: rnd(65536n), decay: rnd(2n) * rnd(65536n) }),
    packFunding({ base: rnd(5000n), dead: rnd(5000n), maxFundBps: 1n + rnd(1000n), decay: rnd(200n) })]);
  const prem = pick([PREM_ZERO, 0n, PREM_ZERO + rnd(150_001n), PREM_ZERO - rnd(150_001n), PREM_ZERO + rnd(1n << 40n), rnd(1n << 63n)]);
  const z = () => pick([0n, 0n, 1n, 1_000_000n, rnd(1n << 40n)]);
  const dt = pick([0n, 1n, 2n, 3n, 10n, 71n, 72n, 299n, 300n, 720_000n, 720_001n, 800_000n, (1n << 40n), (1n << 40n) + 1n, rnd(1000n)]);
  const lastSlot = rnd(4n) === 0n ? cur + rnd(10n) : (cur > dt ? cur - dt : 0n);
  const mk: Mkt = { markPrice, lastSlot, oiL: z(), oiS: z(), rL: z(), rS: z(), maxMove, fundingCfg, prem, maxStal };
  const alpha = pick([0n, 1n, 5_000n, 9_999n, 10_000n, rnd(10_001n)]), maxDev = pick([0n, 1n, 100n, 10_000n, rnd(10_001n)]);
  const ewma = pick([0n, markPrice, near(markPrice, markPrice / 50n + 2n), 1n]);
  const tag = pick([0n, (cur + 1n) & 0xFFFFFFFFn, rnd(1n << 32n)]);
  const cW = pick([0n, 1n, rnd(1000n), 0x8000000n * 10_000n, rnd(0x8000001n * 10_000n)]), cF = pick([0n, rnd(FUND_DEN), FUND_DEN - 1n]);
  const c: Cfg = { alpha, maxDev, ewma, tag, mult: pick([0n, 10_000n, rnd(1_000_001n)]), minFundDt: pick([1n, 2n, 20n, rnd(301n)]), crankCount: rnd(1000n), cumFund: rnd(1n << 40n),
    carry: cW * FUND_DEN + cF, carrySign: Number(rnd(2n)) };
  const md = ewma > 0n ? (ewma * maxDev + 9_999n) / 10_000n : 0n;
  const rawP = pick([markPrice, near(markPrice, markPrice / 100n + 3n), near(markPrice, markPrice / 5n + 3n), ewma > 0n ? ewma : markPrice, ewma + md, ewma > md ? ewma - md : 1n,
    near(markPrice, (markPrice * maxMove) / 10_000n + 3n)]);
  return { c, mk, rawP: rawP < 1n ? 1n : rawP, cur };
}
const hits = new Map<string, number>();
for (let i = 0; i < N; i++) {
  const s = randomState(); const h = show(crank(s.c, s.mk, s.rawP, s.cur));
  for (const id of EQ) {
    const o = crank(s.c, s.mk, s.rawP, s.cur, id);
    if (show(o) !== h) { if ((hits.get(id) ?? 0) < 1) console.log(`FAIL fuzz ${id}: differs on ${show({ ...s } as any)}\n     head ${h}\n     mut  ${show(o)}`); hits.set(id, (hits.get(id) ?? 0) + 1); }
  }
}
for (const id of EQ) say(!hits.has(id), `fuzz ${id}: ${hits.get(id) ?? 0} differing of ${N} random states`);
console.log(`\nPREDICT: ${bad === 0 ? "clean" : bad + " problem(s)"}`);
process.exit(bad ? 1 : 0);
