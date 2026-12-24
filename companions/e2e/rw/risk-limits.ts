/**
 * Compute and transaction size of an ordinary open and close by a user who also holds positions in other markets. One signature
 * (the user pays), legacy transaction, compute-limit instruction included. The budget is 1,400,000 units and 1,232 bytes.
 */
import { World, U, check, report, type Sent } from "./world.js";
import { go, closeAll, section, books, sync, crank, lpWithdraw } from "./risk-kit.js";

const w = new World(); const D = { utilMaxBps: 100n, lLaunch: 1000n };
const row = (name: string, r: Sent) => { check(name, r.ok, r.ok ? `${r.cu} CU, ${r.bytes} B; ${r.perProgram.map((p) => `${p.program === w.rc.toBase58() ? "RC" : p.program === w.core.toBase58() ? "Core" : p.program.slice(0, 6)} ${p.cu}`).join(", ")}` : `REFUSED ${r.code ?? r.err}`); return r; };
await section("LIMITS", () => {
  const ms = Array.from({ length: 8 }, () => w.market()), ps = ms.map((m) => w.pool(m, 100_000n * U, D)); let worst = 0, size = 0;
  for (let others = 0; others < 8; others++) { const u = w.user(50_000n * U), last = 7; // others in markets 0.. , trades in market 7 (its place among the others does not matter)
    const other = w.user(50_000n * U); go(w, ps[last], ms[last], other, false, 9n * U); let ok = true;
    for (let i = 0; i < others; i++) ok = go(w, ps[i], ms[i], u, i % 2 === 0, 2n * U).ok && ok; if (!ok) { check(`LIM.setup-${others}`, false); continue; }
    const t = [["first-open", go(w, ps[last], ms[last], u, true, 3n * U)], ["add", go(w, ps[last], ms[last], u, true, 1_234_567n)], ["partial-close", go(w, ps[last], ms[last], u, false, U)], ["flip", go(w, ps[last], ms[last], u, false, 7n * U)], ["close-all", closeAll(w, ps[last], ms[last], u)]] as [string, Sent][];
    for (const [n, r] of t) { row(`LIM.${others}-others.${n}`, r); worst = Math.max(worst, r.cu); size = Math.max(size, r.bytes); } closeAll(w, ps[last], ms[last], other); for (let i = 0; i < others; i++) closeAll(w, ps[i], ms[i], u);
    if (!others) { row("LIM.sync", sync(w, ps[last], u)); row("LIM.crank", crank(w, ps[last])); row("LIM.lp-withdraw", lpWithdraw(w, ps[last], U)); } }
  check("LIM.compute", worst < 1_400_000, `worst ${worst} of 1,400,000`); check("LIM.size", size <= 1232, `largest ${size} of 1,232`); books("LIM", w);
});
report();
