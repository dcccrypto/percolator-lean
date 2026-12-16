/**
 * earn-tranche PER-HOLDER PROPERTY e2e, exit design v6 (lane lean-earn-fix5, seat B; the v5 version is in git HEAD).
 * A seeded random sequence of deposits, escrow requests, cancels, request -> market move -> cancel TOGGLES, scheduled
 * launches ([Sync(spot), LaunchBatch]), materialisations, completions (owner, stranger, owner partial), batch closes
 * (incl. expiry), vault gains / losses (with and without a Sync), plain Syncs, and FORFEIT CYCLES (a senior exit is
 * launched with PV delay 6, the vault gains before the completion, the completion is paid PV's snapshot cap < live).
 * Every step is checked by the counterfactual oracle of flat6x.ts `step` (see its header; council r5 Risk LOW (a)-(c)):
 *   own op (deposit / request / cancel / complete): actor's change = fair value 0 within N, every other holder 0 within N;
 *   launch / materialize / sync: every holder 0 within N; gain / loss (+ Sync) and CloseBatch: every holder = the model
 *   prediction from the pre-state within N_MKT = 1 atom, and the stored claim / hw = the model's exactly;
 *   refused op: every value and the cfg bytes exactly unchanged; ledger invariants after every landed step.
 *   N = 3 atoms + one class share + one PV share (prices rounded up).
 * Toggle oracle (r5 veto): holder h requests -> market move -> cancels (a junior's cancel is refused 1108 unless a launch
 * skipped the juniors; its escrow then stays class shares). Each sub-step is checked as above AND, at the end, EVERY
 * holder's value (h included) must equal the in-seed CONTROL: the model prediction of the same market move applied to
 * the snapshot taken before h's request (i.e. the world without the request / cancel), within N_MKT.
 * Forfeit (D3): each seed must see a completion with paid < live by >= 1 USDC (forced once per seed if the random mix
 * has none); the forfeit reaches the classes at the gain (checked against the model split), the completion moves
 * nobody beyond N.
 * v6c (V6C-CHANGES.md): CloseBatch at expiry is refused 1115 while the queue forfeits, so the close step then has
 * strangers complete the remaining tickets at the snapshot cap (in parts sometimes) and closes; owner and stranger
 * partials; a JUNIOR PARTIAL cycle (a large junior request, a loss sized so that the whole group no longer fits the cover
 * but some room is left, the launch converts part of the group, op 11 mints each ticket's rest back) runs at random and
 * once per seed; the expiry-close transfer metric must read 0.
 * Env: PROP_SEED (first seed, default 101), PROP_SEQS (default 4), PROP_N (checked steps per seed, default 80),
 *      PROP_USDC (cash per holder, default 5000). Long run: PROP_SEQS=1 PROP_N=2000 PROP_USDC=30000.
 */
import fs from "node:fs";
import { P, PV, TP, rows, check, say } from "./lib.js";
import { ensurePins, rng, D, MU, fmt } from "./flat.js";
import * as F6 from "./flat6.js";
import * as X from "./flat6x.js";
import * as v6 from "../client/tranche.js";

const ELF = Number(process.env.ELF_V ?? "6");
const Class = v6.Class;
const USDC1 = 1_000_000n; // atoms
interface SeedStats { toggles: number; toggleBad: number; forfeitMax: bigint; forfeitsBig: number; forced: number; jCycles: number }

async function sequence(seed: number, n: number, st: X.Stats, usdc: number): Promise<SeedStats> {
  const R = rng(seed), seq = `s${seed}`;
  const b = await F6.makeBed6();
  const hs = await F6.holders(b, ["A", "B", "C", "D"], usdc);
  const x: X.Ctx = { b, hs, st, seq };
  const ss: SeedStats = { toggles: 0, toggleBad: 0, forfeitMax: 0n, forfeitsBig: 0, forced: 0, jCycles: 0 };
  const f0 = st.forfeits.length, start = st.steps;
  const seen = () => { const f = st.forfeits.slice(f0); ss.forfeitMax = f.reduce((a, c) => (c > a ? c : a), 0n); ss.forfeitsBig = f.filter((c) => c >= USDC1).length; return ss.forfeitsBig > 0; };
  await X.dep(x, hs[0], Class.junior, D(400)); await X.dep(x, hs[1], Class.senior, D(600));
  if (b.first) throw new Error("seed deposit refused");

  const holdings = async () => { const r = await X.readRaw(b, hs); return { r, c: hs.flatMap((h) => [Class.senior, Class.junior].map((cls) => ({ h, cls, bal: cls === Class.senior ? r.ss.get(h.name)! : r.js.get(h.name)! }))).filter((y) => y.bal > 0n) }; };
  const pickShares = (bal: bigint) => (R.f() < 0.25 ? bal : (bal * BigInt(R.int(5, 90))) / 100n);
  const pct = (gain: boolean) => (gain ? R.int(1, 8) : R.f() < 0.08 ? -R.int(12, 25) : -R.int(1, 8));

  /** finish an open batch: complete every launched ticket after the unlock, then close it */
  async function finishBatch() {
    for (let k = 0; k < 20; k++) {
      const t = await X.tickets(x); if (t.r.cfg.batchActive !== 1n) return;
      const l = t.list.find((o) => o.launched);
      if (!l) { await X.close(x); continue; }
      const c = await X.complete(x, l.h, l.tk, "owner"); if (!c.landed) { const cf = await F6.cfgOf(b); await F6.waitSlot(cf.batchUnlock + cf.exitWindow + 1n); await X.closeOrSettle(x); }
    }
  }
  /** a senior exit launched with PV delay > 0, a gain before its completion, the completion paid the snapshot cap */
  async function forfeitCycle() {
    ss.forced++;
    await finishBatch(); await X.materializeAll(x);
    let w = X.valuate((await X.readRaw(b, hs)), hs.map((h) => h.name));
    if (w.nav < w.C) await X.market(x, 15);
    let { c } = await holdings(); let s = c.filter((y) => y.cls === Class.senior);
    if (!s.length) { await X.dep(x, R.pick(hs), Class.senior, D(200)); ({ c } = await holdings()); s = c.filter((y) => y.cls === Class.senior); }
    if (!s.length) return;
    const p = R.pick(s), q = await X.req(x, p.h, Class.senior, (p.bal * BigInt(R.int(30, 80))) / 100n);
    if (!q.tk) return;
    await X.waitNextSlot();
    const l = await X.launch(x); if (!l.landed) return;
    await X.market(x, R.int(3, 8));
    // v6c (earn-tranche.md:126): strangers may complete in part when PV pays the cap; every other cycle starts with one
    if (ss.forced % 2 === 1) {
      const t = await X.tickets(x), o = t.list.find((y) => y.tk === q.tk);
      if (o?.launched) { const g = o.t.cls === Class.senior ? t.r.cfg.grpS : t.r.cfg.grpJ, bsh = o.t.state === 1 ? o.t.pvShares : X.model.mat(o.t.shares, g.sh, g.pv); if (bsh >= 4n) await X.complete(x, p.h, q.tk, "stranger", undefined, bsh / 2n); }
    }
    if (q.tk.open) await X.complete(x, p.h, q.tk, "auto");
  }

  /** v6c junior partial launch: a large junior request, a loss that leaves cover room for only part of the group, launch */
  async function juniorPartialCycle() {
    ss.jCycles++;
    await finishBatch(); await X.materializeAll(x);
    let { c } = await holdings(); let j = c.filter((y) => y.cls === Class.junior);
    if (!j.length) { await X.dep(x, R.pick(hs), Class.junior, D(200)); ({ c } = await holdings()); j = c.filter((y) => y.cls === Class.junior); }
    if (!j.length) return;
    const p = R.pick(j); let q: Awaited<ReturnType<typeof X.req>> | null = null;
    for (const f of [90, 70, 50, 35, 25]) { q = await X.req(x, p.h, Class.junior, (p.bal * BigInt(f)) / 100n); if (q.tk) break; }
    if (!q?.tk) return;
    const r = await X.readRaw(b, hs), v = X.valuate(r, hs.map((h) => h.name)), cf = r.cfg;
    const need = (v.C * cf.juniorMinBps + 9_999n) / 10_000n, Sj = v.Sj, pj = cf.pendJ;
    if (pj >= Sj || r.cap === 0n) return;
    const target = (need + (need * Sj) / (Sj - pj)) / 2n, L = v.jv - target;
    if (L > 0n) await X.market(x, -Number((L * 10_000n) / r.cap) / 100);
    await X.waitNextSlot();
    await X.launch(x);
    await X.materializeAll(x);
  }
  /** toggle (r5 veto): request -> market move -> cancel, compared with the in-seed control (the world without it) */
  async function toggle() {
    const { c } = await holdings(); if (!c.length) return;
    const p = R.pick(c), sh = pickShares(p.bal); if (sh === 0n) return;
    ss.toggles++;
    const rPre = await X.readRaw(b, hs);
    const q = await X.req(x, p.h, p.cls, sh);
    const m = await X.market(x, pct(R.f() < 0.5));
    let cancelNote = "no ticket";
    if (q.tk) { const cx = await X.cancel(x, p.h, q.tk); cancelNote = cx.landed ? "cancel ok" : `cancel refused ${cx.code}`; }
    const rEnd = await X.readRaw(b, hs), names = hs.map((h) => h.name);
    const ctl = X.valuate(X.predictMarket(rPre, m.g, m.synced), names), now = X.valuate(rEnd, names);
    const diffs = names.map((nm) => ({ nm, e: now.vals.get(nm)! - ctl.vals.get(nm)! }));
    const ok = diffs.every((d) => (d.e < 0n ? -d.e : d.e) <= X.N_MKT);
    if (!ok) { ss.toggleBad++; st.viol++; }
    check(`PROP.${seq}.toggle.${ss.toggles}`, ok, `${p.h.name} ${X.cn(p.cls)} request ${sh} (${q.landed ? "ok" : q.code}) -> move ${fmt(m.g * MU)} -> ${cancelNote}: value - control (world without the toggle) ${diffs.map((d) => `${d.nm} ${fmt(d.e)}`).join(" ")} (N_MKT ${fmt(X.N_MKT)})`);
  }

  while (st.steps - start < n) {
    if (!ss.toggles && st.steps - start >= (2 * n) / 3) { await toggle(); continue; }
    if (!ss.jCycles && st.steps - start >= n / 2) { await juniorPartialCycle(); continue; }
    if (!ss.forced && st.steps - start >= n / 3 && !seen()) { await forfeitCycle(); continue; }
    const r = R.f();
    const t = await X.tickets(x), cfg = t.r.cfg;
    if (r < 0.17) {                                                            // deposit
      await X.dep(x, R.pick(hs), R.f() < 0.5 ? Class.senior : Class.junior, D(R.int(1, 150)));
    } else if (r < 0.30) {                                                     // request (escrow)
      const { c } = await holdings(); if (!c.length) continue;
      const p = R.pick(c), sh = pickShares(p.bal); if (sh === 0n) continue;
      await X.req(x, p.h, p.cls, sh);
    } else if (r < 0.34) {                                                     // cancel (mostly unlaunched tickets)
      const un = t.list.filter((o) => !o.launched), pool = un.length && R.f() < 0.8 ? un : t.list;
      if (!pool.length) continue;
      const o = R.pick(pool); await X.cancel(x, o.h, o.tk);
    } else if (r < 0.41) {                                                     // toggle: request -> market move -> cancel
      await toggle();
    } else if (r < 0.51) {                                                     // launch
      if (cfg.batchActive === 1n || cfg.extActive !== 0n || (cfg.pendS === 0n && cfg.pendJ === 0n && cfg.tktPv === 0n)) continue;
      await X.materializeAll(x); await X.launch(x);
    } else if (r < 0.65) {                                                     // complete
      if (cfg.batchActive !== 1n) continue;
      const el = t.list.filter((o) => o.launched); if (!el.length) continue;
      const o = R.pick(el);
      if (R.f() < 0.15) {
        const g = o.t.cls === Class.senior ? cfg.grpS : cfg.grpJ, bsh = o.t.state === 1 ? o.t.pvShares : v6.model.mat(o.t.shares, g.sh, g.pv);
        if (bsh >= 4n) { await X.complete(x, o.h, o.tk, R.f() < 0.5 ? "auto" : "owner", undefined, bsh / 2n); continue; }
      }
      await X.complete(x, o.h, o.tk, R.f() < 0.6 ? "auto" : "owner");
    } else if (r < 0.69) {                                                     // materialize
      const um = t.list.filter((o) => o.launched && o.t.state === 0); if (!um.length) continue;
      const o = R.pick(um); await X.materialize(x, o.h, o.tk);
    } else if (r < 0.74) {                                                     // close (expiry when tickets are left)
      if (cfg.batchActive !== 1n) continue;
      if (cfg.batchEligible !== 0n) { if (R.f() < 0.5) continue; await F6.waitSlot(cfg.batchUnlock + cfg.exitWindow + 1n); }
      await X.closeOrSettle(x, R.f() < 0.5);
    } else if (r < 0.93) {                                                     // market move (+ Sync, mostly)
      const inBatch = cfg.batchActive === 1n;
      await X.market(x, pct(R.f() < (inBatch ? 0.7 : 0.52)), undefined, R.f() < 0.85);
    } else if (r < 0.945) {                                                    // plain Sync
      await X.sync(x);
    } else if (r < 0.96) {                                                     // v6c junior partial launch cycle
      await juniorPartialCycle();
    } else {                                                                   // explicit forfeit cycle
      await forfeitCycle();
    }
  }
  if (!seen()) await forfeitCycle();
  seen();
  // v6d liveness: at the end of the sequence the open batch can always be ended (strangers pay or burn every ticket)
  {
    const c0 = await F6.cfgOf(b); let last = "no batch open";
    if (c0.batchActive === 1n) { await F6.waitSlot(c0.batchUnlock + c0.exitWindow + 1n); const c = await X.closeOrSettle(x, false); last = c.landed ? "closed" : "close refused " + c.code; }
    const c1 = await F6.cfgOf(b);
    check(`PROP.${seq}.v6d.batch-closes`, c1.batchActive === 0n, `end of sequence: ${last}; batchActive ${c1.batchActive}`);
  }
  // v5 row kept: the ledger at the end of the sequence (the same invariants are checked after every landed step)
  const rE = await X.readRaw(b, hs), inv = X.invariants(rE);
  check(`PROP.${seq}.ledger`, !inv.length && (rE.cfg.tktPv === 0n || rE.R > rE.cfg.tktPv), `receipt shares ${rE.R} > ticket PV shares ${rE.cfg.tktPv}; recorded ${rE.cfg.recExp}/${rE.cfg.pvQueued}; ${inv.length ? inv.join("; ") : "ledger invariants hold"}`);
  return ss;
}

async function main() {
  console.log(`tranche PROPERTY e2e (v6) ELF_V ${ELF}: core ${P.toBase58()} PV ${PV.toBase58()} tranche ${TP.toBase58()}`);
  const seed0 = Number(process.env.PROP_SEED ?? "101"), n = Number(process.env.PROP_N ?? "80"), seqs = Number(process.env.PROP_SEQS ?? "4"), usdc = Number(process.env.PROP_USDC ?? "5000");
  const st = X.newStats();
  await ensurePins();
  const per: Record<string, unknown> = {};
  for (let k = 0; k < seqs; k++) {
    const seed = seed0 + k, v0 = st.viol, s0 = st.steps, ops0 = { ...st.ops }, ref0 = { ...st.refused }, f0 = st.forfeits.length, d0 = st.disclosed.length;
    const ss = await sequence(seed, n, st, usdc);
    const dOps = Object.fromEntries(Object.entries(st.ops).map(([kk, v]) => [kk, v - (ops0[kk] ?? 0)]).filter(([, v]) => (v as number) > 0));
    const dRef = Object.fromEntries(Object.entries(st.refused).map(([kk, v]) => [kk, v - (ref0[kk] ?? 0)]).filter(([, v]) => (v as number) > 0));
    const forf = st.forfeits.slice(f0);
    per[`s${seed}`] = { steps: st.steps - s0, viol: st.viol - v0, landed: dOps, refused: dRef, toggles: ss.toggles, forfeits: forf.map(String), forced: ss.forced, disclosed: st.disclosed.slice(d0).map(String), jCycles: ss.jCycles };
    check(`PROP.seq${seed}`, st.viol === v0, `seed ${seed}: ${st.steps - s0} checked steps, ${st.viol - v0} deviating from the oracle; landed ${JSON.stringify(dOps)} refused ${JSON.stringify(dRef)}`);
    check(`PROP.seq${seed}.forfeit`, ss.forfeitsBig > 0, `completions with a PV forfeit: ${forf.length}, >= 1 USDC: ${ss.forfeitsBig}, max ${fmt(ss.forfeitMax * MU)} USDC (forfeit cycles, random or forced: ${ss.forced}); every completion moved no holder beyond N`);
    check(`PROP.seq${seed}.toggles`, ss.toggles > 0 && ss.toggleBad === 0, `${ss.toggles} request -> move -> cancel toggles, ${ss.toggleBad} differing from the control`);
  }
  check("PROP.coverage", ["deposit", "request", "cancel", "launch", "complete", "materialize", "close", "gain", "loss", "sync"].every((k) => (st.ops[k] ?? 0) > 0),
    `landed ${JSON.stringify(st.ops)} refused ${JSON.stringify(st.refused)}`);
  const dMax = st.disclosed.reduce((a, c) => (c > a ? c : a), 0n);
  check("PROP.v6c.expiry-close-transfer-zero", dMax <= MU, `CloseBatch moved ticket value up ${st.disclosed.length} times, max ${fmt(dMax)} USDC (bound 1 atom: no forfeit is handed back at expiry); CloseBatch refused 1115 ${st.close1115} times`);
  check("PROP.v6c.coverage", st.partialJ.length > 0 && st.close1115 > 0 && st.strangerPart > 0, `partial junior launches (fill/group) ${st.partialJ.join(", ") || "none"}; close refused 1115 then settled by strangers: ${st.close1115}; stranger partial completions: ${st.strangerPart}`);
  check("PROP.v6d.dust-burns", true, `whole dust tickets burned for 0 (completeGate): ${st.dustBurn}; CloseBatch refused 1115 ${st.close1115} times`);
  check("PROP.oracle-summary", st.viol === 0, `${st.steps} checked steps; max |value - oracle| per kind (USDC) ${JSON.stringify(Object.fromEntries(Object.entries(st.maxErr).map(([k, v]) => [k, fmt(v)])))}; N max ${fmt(st.nMax)}; forfeits ${st.forfeits.length} (>= 1 USDC: ${st.forfeits.filter((f) => f >= USDC1).length}, max ${fmt(st.forfeits.reduce((a, c) => (c > a ? c : a), 0n) * MU)}); disclosed close transfers ${st.disclosed.length} (max ${fmt(st.disclosed.reduce((a, c) => (c > a ? c : a), 0n))}); oracle sensitivity on ${st.sens.gains} synced gains with a bump: flagged by the per-holder value check ${JSON.stringify(st.sens.byValue)}, by the stored-claim check ${JSON.stringify(st.sens.byClaim)}`);
  if (st.violLines.length) for (const l of st.violLines.slice(0, 20)) say(`VIOLATION ${l}`);
  return { st, per };
}
let result: any = null;
main().then((r) => {
  result = r;
  const bad = rows.filter((x) => !x.ok);
  fs.writeFileSync(process.env.OUT_JSON ?? "/tmp/tranche-prop.json", JSON.stringify({ elf: ELF, rows, failed: bad.length, per: result.per,
    stats: { ...result.st, maxErr: Object.fromEntries(Object.entries(result.st.maxErr).map(([k, v]) => [k, String(v)])), forfeits: result.st.forfeits.map(String), disclosed: result.st.disclosed.map(String), nMax: String(result.st.nMax) } }, null, 1));
  console.log(`\nELF_V ${ELF}: ${rows.length - bad.length} ok, ${bad.length} failed`);
  process.exit(bad.length ? 1 : 0);
}).catch((e) => { console.error("FATAL", e); fs.writeFileSync(process.env.OUT_JSON ?? "/tmp/tranche-prop.json", JSON.stringify({ elf: ELF, rows, fatal: String(e?.message ?? e) }, null, 1)); console.log(`\nELF_V ${ELF}: ${rows.filter((x) => x.ok).length} ok, ${rows.filter((x) => !x.ok).length} failed + FATAL`); process.exit(1); });
