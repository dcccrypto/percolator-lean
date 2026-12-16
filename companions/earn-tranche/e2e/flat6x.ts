/**
 * Counterfactual per-holder oracle on the v6 flat bed (flat6.ts; lane lean-earn-fix5, seat B). Used by the v6 ports of
 * tranche-prop-e2e.ts and tranche-r4-e2e.ts. Closes council r5 Risk LOW (property oracle):
 *  (a) every market move (gain / loss, with or without its Sync) is checked against the MODEL split: from the pre-state,
 *      the predicted post-state is the pre-state with `cap += g` and, when the Sync lands, `claim += bump6(nav', hw, C)`,
 *      `hw = max(hw, nav')` (client/tranche.ts `model`; senior min(nav, C), junior the rest, launched tickets at PV's
 *      payout); EVERY holder's post value must equal the predicted value within N_MKT, and the stored claim / hw must
 *      equal the predicted ones exactly (so a dropped / too big / too small bump cannot hide behind the synced view).
 *  (b) completion (the forfeit path) is an own op with fair value 0: D3 prices the forfeit into the classes when it
 *      arises (at the gain), so a completion moves no holder (actor included) by more than N.
 *  (c) every own op (deposit / request / cancel / complete): the actor's change equals the fair value of its op at the
 *      model price (0: it swaps cash, shares and tickets at the model price) within N (the first deposit into an empty
 *      class may cost the actor the dead-share floor `slack`, by design), every OTHER holder's change is 0 within N;
 *      permissionless ops (launch, materialize, sync) move nobody beyond N; CloseBatch is checked against its model
 *      (the PV queue is cancelled: pend = exitCap = 0, the launched tickets go back to live, the classes lose the
 *      anticipated forfeit - the disclosed "forfeit vanishes if the batch expires unpaid").
 *  A refused op must leave every holder's value AND the cfg bytes exactly unchanged.
 * N (per holder per step) = 3 atoms + one class share + one PV share (prices rounded up, max of pre / post): the floors
 * of the program's integer math (PV mint, class mint, ancNav, matNat, PV payout). N_MKT = 1 atom.
 * Valuation (= flat6.ts world6, with one refinement): a launched ticket that is not materialised yet is valued at its
 * EXACT pro-rata part s * remPv / remSh of its group (rational, micro-atoms) instead of the floor `model.mat`, so the
 * floor redistribution among the group's tickets at materialisation does not show up as a transfer.
 * Every snapshot is ONE getMultipleAccountsInfo call (one slot).
 * Invariants after every landed step: cfg S / Sj == supply + dead + pend; pendS / pendJ == sum of escrowed unlaunched
 * tickets; group remSh == sum of launched unmaterialised tickets; tktPv == sum of materialised PV shares + group remPv;
 * recExp / pvQueued == the receipt; tktPv < receipt shares (or both 0).
 * v6c (V6C-CHANGES.md): Sj = supply + dead + pendJ + jBack; a launched, unmaterialised junior ticket of a partially
 * launched group is its rational part of the group's PV shares PLUS its owed-back shares s*(remSh - fill)/remSh at the
 * junior price (op 11 mints them); invariant jBack == grpJ remSh - grpJFill; CloseBatch must be refused 1115 while the
 * open queue forfeits (pend > 0, PV delay > 0, exitCap < floor(pend*cap/T)) and may not land then (checked per step);
 * strangers may complete in full or in part whenever PV pays the snapshot cap (capLim <= live).
 */
import { PublicKey } from "@solana/web3.js";
import { parsePvVault, parsePvReceipt } from "../../../work/percolator-cli-local/src/lean/index.js";
import { conn, check, say } from "./lib.js";
import * as F6 from "./flat6.js";
import * as v6 from "../client/tranche.js";
import type { H, Tk } from "./flat.js";

export const { MU, fmt, tryTx, rent, mn } = F6;
export const model = v6.model, Class = v6.Class;
export const N_MKT = 1n * MU;
const ab = (x: bigint) => (x < 0n ? -x : x);
const mx = (...xs: bigint[]) => xs.reduce((a, b) => (a > b ? a : b), 0n);
const cdiv = (a: bigint, b: bigint) => (b === 0n ? 0n : (a + b - 1n) / b);

// ---------------------------------------------------------------- raw snapshot (one RPC, one slot)
export interface TkSnap { h: string; tk: Tk; t: v6.Ticket }
export interface Raw {
  slot: number; hasRc: boolean; cap: bigint; T: bigint; R: bigint; pend: bigint; E: bigint; snap: boolean; cfg: v6.TrancheCfg; cfgBuf: Buffer;
  supS: bigint; supJ: bigint; cash: Map<string, bigint>; ss: Map<string, bigint>; js: Map<string, bigint>; tks: TkSnap[];
}
export async function readRaw(b: F6.Bed6, hs: H[]): Promise<Raw> {
  const open = hs.flatMap((h) => h.tickets.filter((t) => t.open).map((tk) => ({ h: h.name, tk })));
  const keys: PublicKey[] = [b.vault, b.pfl, b.receipt, b.cfg, b.sMint, b.jMint, ...hs.flatMap((h) => [h.usdc, h.tok[0], h.tok[1]]), ...open.map((o) => o.tk.kp.publicKey)];
  const infos: (Buffer | null)[] = []; let slot = 0;
  for (let i = 0; i < keys.length; i += 99) {
    const r = await conn.getMultipleAccountsInfoAndContext(keys.slice(i, i + 99), "confirmed");
    slot = r.context.slot; r.value.forEach((x) => infos.push(x ? Buffer.from(x.data) : null));
  }
  const [vb, pb, rb, cb, sm, jm] = infos;
  const v = parsePvVault(vb!), cap = pb!.readBigUInt64LE(88) + pb!.readBigUInt64LE(16);
  const rc = rb && rb.length >= 4 && rb.readUInt32LE(0) === 0x524c5650 ? parsePvReceipt(rb) : null;
  const cash = new Map<string, bigint>(), ss = new Map<string, bigint>(), js = new Map<string, bigint>();
  hs.forEach((h, k) => { const a = (j: number) => infos[6 + 3 * k + j]!.readBigUInt64LE(64); cash.set(h.name, a(0)); ss.set(h.name, a(1)); js.set(h.name, a(2)); });
  const tks: TkSnap[] = [];
  open.forEach((o, k) => { const d = infos[6 + 3 * hs.length + k]; const t = d ? v6.parseTicket(d) : null; if (t) tks.push({ h: o.h, tk: o.tk, t }); });
  return { slot, hasRc: !!rc, cap, T: v.totalShares, R: rc?.shares ?? 0n, pend: rc?.pendingWithdrawShares ?? 0n, E: rc?.exitCapPayout ?? 0n, snap: v.withdrawDelaySlots > 0n,
    cfg: v6.parseCfg(cb!), cfgBuf: cb!, supS: sm!.readBigUInt64LE(36), supJ: jm!.readBigUInt64LE(36), cash, ss, js, tks };
}
/** after a landed step: tickets whose account is gone are closed */
export function markClosed(r: Raw, hs: H[]) {
  const live = new Set(r.tks.map((x) => x.tk));
  for (const h of hs) for (const t of h.tickets) if (t.open && !live.has(t)) t.open = false;
}
export const clone = (r: Raw): Raw => ({ ...r, cfg: { ...r.cfg, grpS: { ...r.cfg.grpS }, grpJ: { ...r.cfg.grpJ } }, cash: new Map(r.cash), ss: new Map(r.ss), js: new Map(r.js), tks: r.tks.map((x) => ({ ...x, t: { ...x.t } })) });

// ---------------------------------------------------------------- valuation (micro-atoms)
export interface Val { nav: bigint; C: bigint; S: bigint; Sj: bigint; sv: bigint; jv: bigint; vals: Map<string, bigint>; tv: Map<string, bigint>; pS: bigint; pJ: bigint; pPv: bigint }
export function valuate(r: Raw, names: string[]): Val {
  const c = r.cfg;
  const nav = r.hasRc ? model.ancNav(r.snap, r.R, c.tktPv, r.cap, r.T, r.pend, r.E) : 0n;
  const C = c.seniorClaim + model.bump6(nav, c.hwNav, c.seniorClaim, c.seniorTargetBps, c.seniorShares, c.seniorDead);
  const S = r.supS + c.seniorDead + c.pendS, Sj = r.supJ + c.juniorDead + c.pendJ + c.jBack;
  const sv = mn(nav, C), jv = nav - sv;
  const queued = c.extActive === 0n && c.batchActive === 1n && r.pend > 0n && r.snap;
  /** value of num/den PV shares of a launched ticket */
  const pvv = (num: bigint, den: bigint) => {
    if (den === 0n) return 0n;
    if (c.extActive !== 0n) return c.extSharesRem === 0n ? 0n : (num * c.extCashRem * MU) / (den * c.extSharesRem);
    if (r.T === 0n) return 0n;
    const live = (num * r.cap * MU) / (den * r.T);
    return queued ? mn(live, (num * r.E * MU) / (den * r.pend)) : live;
  };
  const vals = new Map<string, bigint>(), tv = new Map<string, bigint>();
  for (const n of names) {
    const hsv = S === 0n ? 0n : (r.ss.get(n)! * sv * MU) / S, hjv = Sj === 0n ? 0n : (r.js.get(n)! * jv * MU) / Sj;
    let t = 0n;
    for (const x of r.tks.filter((y) => y.h === n)) {
      const k = x.t;
      if (!v6.isLaunched(c, k)) { t += k.cls === Class.senior ? (S === 0n ? 0n : (k.shares * sv * MU) / S) : (Sj === 0n ? 0n : (k.shares * jv * MU) / Sj); continue; }
      if (k.state === 1) { t += pvv(k.pvShares, 1n) + (k.back > 0n && Sj > 0n ? (k.back * jv * MU) / Sj : 0n); continue; }
      const g = k.cls === Class.senior ? c.grpS : c.grpJ;
      t += pvv(k.shares * g.pv, g.sh);
      // v6c: the owed-back part of a partially launched junior ticket is still junior class shares
      if (k.cls === Class.junior && g.sh > 0n && Sj > 0n) t += (k.shares * (g.sh - c.grpJFill) * jv * MU) / (g.sh * Sj);
    }
    vals.set(n, r.cash.get(n)! * MU + hsv + hjv + t); tv.set(n, t);
  }
  return { nav, C, S, Sj, sv, jv, vals, tv, pS: S === 0n ? 0n : cdiv(sv, S), pJ: Sj === 0n ? 0n : cdiv(jv, Sj), pPv: r.T === 0n ? 0n : cdiv(r.cap, r.T) };
}

// ---------------------------------------------------------------- model transitions used as oracles
/** a market move of `g` atoms on the vault capital, then (if `synced`) the program's Sync: `syncCfg` on the anticipated NAV */
export function predictMarket(r0: Raw, g: bigint, synced: boolean): Raw {
  const r = clone(r0); r.cap = r0.cap + g;
  if (synced && r.hasRc) {
    const c = r.cfg, nav = model.ancNav(r.snap, r.R, c.tktPv, r.cap, r.T, r.pend, r.E);
    c.seniorClaim = c.seniorClaim + model.bump6(nav, c.hwNav, c.seniorClaim, c.seniorTargetBps, c.seniorShares, c.seniorDead);
    c.hwNav = nav > c.hwNav ? nav : c.hwNav;
  }
  return r;
}
/** CloseBatch: PV's CancelWithdrawVault drops the queue (pending, exitCap); the launched tickets are live PV shares again */
export function predictClose(r0: Raw): Raw { const r = clone(r0); r.pend = 0n; r.E = 0n; r.cfg.batchActive = 0n; return r; }
/** v6c: the open queue forfeits (PV pays its snapshot cap below live): CloseBatch must be refused 1115 */
export const queueForfeits = (r: Raw) => r.pend > 0n && r.snap && r.T > 0n && r.E < (r.pend * r.cap) / r.T;

// ---------------------------------------------------------------- the checked step
export interface Stats {
  ops: Record<string, number>; refused: Record<string, number>; viol: number; steps: number;
  maxErr: Record<string, bigint>; forfeits: bigint[]; disclosed: bigint[]; nMax: bigint; violLines: string[];
  /** oracle sensitivity on synced gains with a bump > 0: how many wrong bumps (dropped, doubled, -1 atom, +1 atom) the
   *  per-holder value check alone (> N_MKT) and the stored-claim check would flag */
  sens: { gains: number; byValue: Record<string, number>; byClaim: Record<string, number> };
  /** v6c: partial junior launches (fill/group) and CloseBatch refusals 1115 */
  partialJ: string[]; close1115: number; strangerPart: number; dustBurn: number;
}
export const newStats = (): Stats => ({ ops: {}, refused: {}, viol: 0, steps: 0, maxErr: {}, forfeits: [], disclosed: [], nMax: 0n, violLines: [], sens: { gains: 0, byValue: {}, byClaim: {} }, partialJ: [], close1115: 0, strangerPart: 0, dustBurn: 0 });
/** count which wrong bumps the oracle would flag at this gain step (r0 pre, r1 actual post) */
function sensitivity(st: Stats, r0: Raw, r1: Raw, g: bigint, names: string[]) {
  const ok = predictMarket(r0, g, true), bump = ok.cfg.seniorClaim - r0.cfg.seniorClaim;
  if (bump <= 0n) return;
  st.sens.gains++;
  const act = valuate(r1, names);
  for (const [k, wrong] of [["dropped", 0n], ["doubled", 2n * bump], ["minus1", bump - 1n], ["plus1", bump + 1n]] as [string, bigint][]) {
    const alt = clone(ok); alt.cfg.seniorClaim = r0.cfg.seniorClaim + wrong;
    const av = valuate(alt, names);
    if (names.some((n) => ab(av.vals.get(n)! - act.vals.get(n)!) > N_MKT)) st.sens.byValue[k] = (st.sens.byValue[k] ?? 0) + 1;
    if (alt.cfg.seniorClaim !== r1.cfg.seniorClaim) st.sens.byClaim[k] = (st.sens.byClaim[k] ?? 0) + 1;
  }
}
export interface RunRes { landed: boolean; code: string; detail: string; slack?: bigint; fair?: bigint; predict?: (r0: Raw) => Raw; extra?: string[] }
export interface StepOut { ok: boolean; landed: boolean; code: string; r0: Raw; r1: Raw; v0: Val; v1: Val; bad: string[] }
const PERMISSIONLESS = new Set(["launch", "materialize", "sync", "close"]);

export async function step(b: F6.Bed6, hs: H[], st: Stats, kind: string, actor: H | null, run: (r0: Raw, v0: Val) => Promise<RunRes>, seqId: string, rowId?: string): Promise<StepOut> {
  const names = hs.map((h) => h.name);
  const r0 = await readRaw(b, hs), v0 = valuate(r0, names);
  const res = await run(r0, v0);
  const r1 = await readRaw(b, hs), v1 = valuate(r1, names);
  st.steps++;
  (res.landed ? st.ops : st.refused)[kind] = ((res.landed ? st.ops : st.refused)[kind] ?? 0) + 1;
  const bad: string[] = [...(res.extra ?? [])];
  const N = (3n + mx(v0.pS, v0.pJ, v1.pS, v1.pJ) + mx(v0.pPv, v1.pPv)) * MU;
  if (N > st.nMax) st.nMax = N;
  const errK = res.landed ? (res.predict ? `${kind}:model` : kind) : `${kind}:refused`;
  const note = (e: bigint) => { const a = ab(e); if (st.maxErr[errK] === undefined || a > st.maxErr[errK]) st.maxErr[errK] = a; };
  if (!res.landed) {
    for (const n of names) { const d = v1.vals.get(n)! - v0.vals.get(n)!; note(d); if (d !== 0n) bad.push(`${n} moved ${fmt(d)} on a refused ${kind}`); }
    if (!r0.cfgBuf.equals(r1.cfgBuf)) bad.push(`cfg bytes changed on a refused ${kind}`);
  } else {
    markClosed(r1, hs);
    if (res.predict) {
      const pr = res.predict(r0), pv = valuate(pr, names);
      for (const n of names) { const e = v1.vals.get(n)! - pv.vals.get(n)!; note(e); if (ab(e) > N_MKT) bad.push(`${n} value ${fmt(v1.vals.get(n)!)} != model ${fmt(pv.vals.get(n)!)} (err ${fmt(e)}, N_MKT ${fmt(N_MKT)})`); }
      if (kind === "gain" || kind === "loss") {
        if (r1.cfg.seniorClaim !== pr.cfg.seniorClaim || r1.cfg.hwNav !== pr.cfg.hwNav)
          bad.push(`stored claim/hw ${r1.cfg.seniorClaim}/${r1.cfg.hwNav} != model ${pr.cfg.seniorClaim}/${pr.cfg.hwNav}`);
      }
      if (kind === "close") for (const n of names) { const d = v1.vals.get(n)! - v0.vals.get(n)!; if (d > 0n && v1.tv.get(n)! > v0.tv.get(n)!) st.disclosed.push(d); }
    } else {
      for (const h of hs) {
        const me = actor?.name === h.name && !PERMISSIONLESS.has(kind);
        const d = v1.vals.get(h.name)! - v0.vals.get(h.name)!, e = d - (me ? res.fair ?? 0n : 0n);
        if (me && res.slack) { if (e > (st.maxErr["deposit:first-into-empty-class"] ?? 0n) || -e > (st.maxErr["deposit:first-into-empty-class"] ?? 0n)) st.maxErr["deposit:first-into-empty-class"] = ab(e); } else note(e);
        if (me) { if (e > N || e < -(N + (res.slack ?? 0n) * MU)) bad.push(`${h.name} (actor) changed ${fmt(d)} != fair ${fmt(res.fair ?? 0n)} on own ${kind} (N ${fmt(N)}${res.slack ? ` + slack ${res.slack} atoms` : ""})`); }
        else if (ab(e) > N) bad.push(`${h.name} changed ${fmt(d)} on ${actor ? actor.name + "'s " : ""}${kind} (N ${fmt(N)})`);
      }
    }
    bad.push(...invariants(r1));
  }
  const line = `${seqId}#${st.steps} ${actor ? actor.name + " " : ""}${kind}${res.landed ? "" : "-refused"}: ${res.detail}; dV ${names.map((n) => `${n}${fmt(v1.vals.get(n)! - v0.vals.get(n)!)}`).join(" ")}; nav ${v0.nav}->${v1.nav} C ${v0.C}->${v1.C} N ${fmt(N)}`;
  if (bad.length) { st.viol++; st.violLines.push(`${line} :: ${bad.join("; ")}`); }
  if (rowId) check(rowId, !bad.length, `${line}${bad.length ? " :: " + bad.join("; ") : " :: matches the counterfactual oracle"}`);
  else if (bad.length) check(`PROP.${seqId}.${st.steps}.${kind}`, false, `${line} :: ${bad.join("; ")}`);
  else say(`ok ${line}`);
  return { ok: !bad.length, landed: res.landed, code: res.code, r0, r1, v0, v1, bad };
}

/** ledger invariants of the v6 state (see header) */
export function invariants(r: Raw): string[] {
  const c = r.cfg, p: string[] = [];
  if (c.seniorShares !== r.supS + c.seniorDead + c.pendS) p.push(`S ${c.seniorShares} != supply ${r.supS} + dead ${c.seniorDead} + pend ${c.pendS}`);
  if (c.juniorShares !== r.supJ + c.juniorDead + c.pendJ + c.jBack) p.push(`Sj ${c.juniorShares} != supply ${r.supJ} + dead ${c.juniorDead} + pend ${c.pendJ} + jBack ${c.jBack}`);
  if (c.jBack !== c.grpJ.sh - c.grpJFill) p.push(`jBack ${c.jBack} != junior group remSh ${c.grpJ.sh} - fill ${c.grpJFill}`);
  for (const { t } of r.tks) if (t.state === 1 && t.back !== 0n) p.push(`materialised ticket ${t.ticketNo} still owes back ${t.back}`);
  let eS = 0n, eJ = 0n, gS = 0n, gJ = 0n, mat = 0n;
  for (const { t } of r.tks) {
    if (!v6.isLaunched(c, t)) { if (t.cls === Class.senior) eS += t.shares; else eJ += t.shares; }
    else if (t.state === 0) { if (t.cls === Class.senior) gS += t.shares; else gJ += t.shares; }
    else mat += t.pvShares;
  }
  if (eS !== c.pendS || eJ !== c.pendJ) p.push(`escrow S/J ${eS}/${eJ} != pend ${c.pendS}/${c.pendJ}`);
  if (gS !== c.grpS.sh || gJ !== c.grpJ.sh) p.push(`unmaterialised S/J ${gS}/${gJ} != group remSh ${c.grpS.sh}/${c.grpJ.sh}`);
  if (c.extActive === 0n && c.tktPv !== mat + c.grpS.pv + c.grpJ.pv) p.push(`tktPv ${c.tktPv} != materialised ${mat} + group remPv ${c.grpS.pv}+${c.grpJ.pv}`);
  if (r.hasRc && (c.recExp !== r.R || c.pvQueued !== r.pend)) p.push(`recorded receipt ${c.recExp}/${c.pvQueued} != receipt ${r.R}/${r.pend}`);
  if (r.hasRc && c.tktPv > 0n && c.tktPv >= r.R) p.push(`tktPv ${c.tktPv} >= receipt shares ${r.R}`);
  return p;
}

// ---------------------------------------------------------------- checked operations (shared by the prop and r4 suites)
export const cn = (cls: number) => (cls === Class.senior ? "senior" : "junior");
export async function waitNextSlot(after?: number) { const s = after ?? (await conn.getSlot("confirmed")); for (let i = 0; i < 100 && (await conn.getSlot("confirmed")) <= s; i++) await new Promise((r) => setTimeout(r, 100)); }
export interface Ctx { b: F6.Bed6; hs: H[]; st: Stats; seq: string }

export async function dep(x: Ctx, h: H, cls: number, amt: bigint, id?: string) {
  return step(x.b, x.hs, x.st, "deposit", h, async (r0) => {
    const empty = cls === Class.senior ? r0.cfg.seniorShares === 0n : r0.cfg.juniorShares === 0n;
    const t = await F6.dep(x.b, h, cls, amt);
    return { landed: t.landed, code: t.code, detail: `${cn(cls)} deposit ${fmt(amt * MU)} ${t.code}`, slack: empty ? 2000n : 0n };
  }, x.seq, id);
}
export async function req(x: Ctx, h: H, cls: number, shares: bigint, id?: string) {
  let tk: Tk | null = null;
  const r = await step(x.b, x.hs, x.st, "request", h, async () => {
    const q = await F6.newTicket(x.b, h, cls, shares); tk = q.tk;
    return { landed: q.landed, code: q.code, detail: `${cn(cls)} request ${shares} shares ${q.code}` };
  }, x.seq, id);
  return { ...r, tk: tk as Tk | null };
}
export async function cancel(x: Ctx, h: H, t: Tk, id?: string) {
  await waitNextSlot();
  return step(x.b, x.hs, x.st, "cancel", h, async () => {
    const c = await tryTx([F6.cancelIx(x.b, t.kp.publicKey, h, t.cls)], [h.kp]);
    return { landed: c.landed, code: c.code, detail: `cancel ${cn(t.cls)} ticket ${t.kp.publicKey.toBase58().slice(0, 6)} ${c.code}` };
  }, x.seq, id);
}
export async function materialize(x: Ctx, h: H, t: Tk, id?: string) {
  return step(x.b, x.hs, x.st, "materialize", h, async () => {
    const m = await tryTx([F6.materializeIx(x.b, t.kp.publicKey, h)], []);
    return { landed: m.landed, code: m.code, detail: `materialize ${cn(t.cls)} ticket ${m.code}` };
  }, x.seq, id);
}
/** materialise every launched, unmaterialised ticket (LaunchBatch needs the previous groups done: 1111) */
export async function materializeAll(x: Ctx) {
  const r = await readRaw(x.b, x.hs);
  for (const o of r.tks) if (o.t.state === 0 && v6.isLaunched(r.cfg, o.t)) await materialize(x, x.hs.find((h) => h.name === o.h)!, o.tk);
}
/** Sync(spot) + LaunchBatch in one transaction (in a window unless `anySlot`) */
export async function launch(x: Ctx, id?: string, anySlot = false) {
  if (!anySlot) await F6.waitWindow6();
  return step(x.b, x.hs, x.st, "launch", null, async (r0) => {
    const l = await tryTx([F6.syncIx(x.b), F6.launchIx(x.b)], []);
    if (l.landed) { const c = await F6.cfgOf(x.b); if (c.grpJFill < c.grpJ.sh && c.grpSeqJ !== r0.cfg.grpSeqJ) { x.st.partialJ.push(`${c.grpJFill}/${c.grpJ.sh}`); } }
    return { landed: l.landed, code: l.code, detail: `launch (pendS ${r0.cfg.pendS} pendJ ${r0.cfg.pendJ} tktPv ${r0.cfg.tktPv}) ${l.code}` };
  }, x.seq, id);
}
export async function sync(x: Ctx, id?: string) {
  return step(x.b, x.hs, x.st, "sync", null, async () => { const s = await tryTx([F6.syncIx(x.b, false)], []); return { landed: s.landed, code: s.code, detail: `sync ${s.code}` }; }, x.seq, id);
}
/** a vault gain / loss of `pct` % of the capital (the moveCap fixture) and, if `withSync`, a permissionless Sync */
export async function market(x: Ctx, pct: number, id?: string, withSync = true) {
  const r = await readRaw(x.b, x.hs), g = (r.cap * BigInt(Math.round(pct * 100))) / 10_000n;
  let synced = false;
  const o = await step(x.b, x.hs, x.st, g >= 0n ? "gain" : "loss", null, async () => {
    await F6.moveCap(x.b, g);
    const s = withSync ? await tryTx([F6.syncIx(x.b, false)], []) : { landed: false, code: "no sync" };
    synced = s.landed;
    const extra = withSync && !s.landed ? [`Sync after the move refused ${s.code}`] : [];
    return { landed: true, code: "", detail: `vault ${pct > 0 ? "+" : ""}${pct}% (${fmt(g * MU)}) sync ${withSync ? (s.landed ? "ok" : s.code) : "not run"}`, predict: (r0) => predictMarket(r0, g, synced), extra };
  }, x.seq, id);
  if (synced && g > 0n) sensitivity(x.st, o.r0, o.r1, g, x.hs.map((h) => h.name));
  return { ...o, g, synced };
}
export async function close(x: Ctx, id?: string) {
  return step(x.b, x.hs, x.st, "close", null, async (r0) => {
    const ff = queueForfeits(r0);
    const c = await tryTx([F6.closeIx(x.b)], []);
    if (!c.landed && c.code === "1115") x.st.close1115++;
    const extra = c.landed && ff ? [`CloseBatch landed while the queue forfeits (pend ${r0.pend}, exitCap ${r0.E} < live ${(r0.pend * r0.cap) / r0.T})`]
      : !c.landed && c.code === "1115" && !ff ? [`CloseBatch refused 1115 with no forfeit (exitCap ${r0.E}, live ${r0.T === 0n ? 0n : (r0.pend * r0.cap) / r0.T})`] : [];
    return { landed: c.landed, code: c.code, detail: `close (eligible ${r0.cfg.batchEligible}, pend ${r0.pend}, forfeits ${ff}) ${c.code}`, predict: predictClose, extra };
  }, x.seq, id);
}
/** complete a launched ticket (waits for the unlock). `by`: "owner", "stranger" or "auto" (stranger when the stranger rule allows). */
export async function complete(x: Ctx, h: H, t: Tk, by: "owner" | "stranger" | "auto", id?: string, maxShares?: bigint) {
  const c0 = await F6.cfgOf(x.b); if (c0.batchActive === 1n) await F6.waitSlot(c0.batchUnlock);
  // v6c: a ticket of a partially launched junior group is materialised by op 11 first (CompleteExit refuses it, 1111)
  if (t.cls === Class.junior && c0.grpJ.sh > c0.grpJFill) { const r = await readRaw(x.b, x.hs), o = r.tks.find((y) => y.tk === t); if (o && o.t.state === 0 && v6.isLaunched(r.cfg, o.t)) await materialize(x, h, t); }
  let paid = 0n, want = 0n, live = 0n, xb = 0n, lv = 0n, stranger = false;
  const o = await step(x.b, x.hs, x.st, "complete", h, async (r0) => {
    const tk = r0.tks.find((y) => y.tk === t)!.t, g = tk.cls === Class.senior ? r0.cfg.grpS : r0.cfg.grpJ;
    const b = tk.state === 1 ? tk.pvShares : model.mat(tk.shares, g.sh, g.pv);
    lv = tk.state === 1 ? tk.claim : model.mat(tk.shares, g.sh, g.val);
    xb = maxShares && maxShares > 0n && maxShares < b ? maxShares : b;
    live = r0.T === 0n ? 0n : (xb * r0.cap) / r0.T;
    const capLim = r0.snap && r0.pend > 0n ? (xb * r0.E) / r0.pend : live;
    want = model.pvPay(r0.snap, xb, r0.T, r0.cap, r0.pend, r0.E);
    stranger = by === "stranger" || (by === "auto" && model.strangerMayPay(r0.snap, live, capLim, xb, b, lv));
    const u0 = r0.cash.get(h.name)!;
    const c = await tryTx([F6.completeIx(x.b, t.kp.publicKey, h, t.cls, !stranger, maxShares)], stranger ? [] : [h.kp]);
    const r1 = await readRaw(x.b, x.hs); paid = r1.cash.get(h.name)! - u0;
    const extra = c.landed && paid !== want ? [`paid ${paid} != PV payout ${want}`] : [];
    if (extra.length) check(`PROP.${x.seq}.exact-pay.${x.st.steps + 1}`, false, `${h.name} paid ${paid} != PV payout ${want}`); // v5 row id kept
    if (c.landed && live > paid) x.st.forfeits.push(live - paid);
    if (c.landed && stranger && xb < b) x.st.strangerPart++;
    if (c.landed && xb === b && want === 0n) x.st.dustBurn++;   // v6d: a whole dust ticket burned for 0 (completeGate)
    return { landed: c.landed, code: c.code, extra,
      detail: `${stranger ? "stranger" : "owner"} completes ${maxShares ? "part " + xb + " of " : ""}${b} PV sh: paid ${paid}, PV payout ${want}, live ${live}, forfeit ${live > paid ? live - paid : 0n}, launch value ${lv} ${c.code}` };
  }, x.seq, id);
  return { ...o, paid, want, live, x: xb, launchVal: lv, stranger };
}
/** v6c: CloseBatch; while the queue forfeits it is refused 1115, so strangers complete the remaining launched tickets
 *  at the snapshot cap (the first one in two parts when `parts`), then the batch closes */
export async function closeOrSettle(x: Ctx, parts = false, id?: string) {
  const c1 = await close(x, id);
  if (c1.landed || c1.code !== "1115") return c1;
  // v6d: every launched ticket, in turn (a refused one is skipped, not a stop): a stranger (the first one in two parts when
  // `parts`), else the owner; dust tickets are burned whole for 0 (completeGate)
  const tried = new Set<Tk>(); let first = true;
  for (let k = 0; k < 40; k++) {
    const t = await tickets(x); if (t.r.cfg.batchActive !== 1n) break;
    const l = t.list.find((o) => o.launched && !tried.has(o.tk)); if (!l) break;
    const g = l.t.cls === Class.senior ? t.r.cfg.grpS : t.r.cfg.grpJ, bsh = l.t.state === 1 ? l.t.pvShares : model.mat(l.t.shares, g.sh, g.pv);
    const c = parts && first && bsh >= 4n ? await complete(x, l.h, l.tk, "stranger", undefined, bsh / 2n) : await complete(x, l.h, l.tk, "stranger");
    first = false;
    if (!c.landed) { tried.add(l.tk); const c2 = await complete(x, l.h, l.tk, "owner"); void c2; }
  }
  return close(x);
}
/** the open tickets with their parsed state */
export async function tickets(x: Ctx) { const r = await readRaw(x.b, x.hs); return { r, list: r.tks.map((o) => ({ ...o, h: x.hs.find((h) => h.name === o.h)!, launched: v6.isLaunched(r.cfg, o.t) })) }; }
export { F6 };
export const newH = async (b: F6.Bed6, names: string[], usdc = 5000) => F6.holders(b, names, usdc);
