// prop-model.ts: fast property test of the EarnTranche v6 money rules (exact BigInt model, floors as the program).
// Lane lean-earn-fix5 seat B port (the v5 model is in git HEAD). Source of truth: Companions/EarnTranche.lean v6
// (handleDeposit/applyDeposit aPay=min(aEff,amount), syncCfg/bump6U, handleRequestExit (escrow, juniorRequestCover),
// handleCancelExit (unlaunched, junior only after a skip, not in the request slot), handleLaunchBatch
// (launchSenior / launchJunior at the class price of the slot), handleMaterialize (matU), handleCompleteExit,
// handleCloseBatch, poolNav = ancNavNat (D3)) over a PercolatorVault model (deposit mint, RequestWithdrawVault snapshot,
// WithdrawVault min(live, snapshot), queue commit, CancelWithdrawVault).
// Checks per accepted op (values in micro-atoms; holder value = cash + class shares + tickets, tickets valued as in
// flat6x.ts):
//  (a) counterfactual oracle: every op except market moves / outsider PV deposits / CloseBatch: every non-actor's value
//      changes by 0 within DUST, the actor's by 0 within DUST (minus the dead-share floor on a genesis deposit);
//      CloseBatch: value moves only from the classes to launched tickets (the disclosed vanishing forfeit), net 0.
//  (b) market moves: no holder loses on a gain / gains on a loss; a loss the junior covers leaves every senior's class
//      value unchanged.
//  (c) completion: paid == PV's payout formula; the completion is in (a) (D3: no class moves at a completion).
//  (d) conservation: the tranche's positions sum to the anticipated value of its receipt (up to the floors).
//  (e) Sync: bump == bump6Nat; the senior class gains the bump, the junior pays it.
//  (f) ledger invariants (S / Sj, escrow, groups, tktPv, PV queue == tktPv while a batch is open, claim <= hw).
//  (g) toggle_noop (r5 veto): for every landed request whose ticket is later cancelled (landed), the state right after the
//      cancel equals the state of the SAME sequence with that request and cancel replaced by plain waits (every holder's
//      value, cash and wallet shares; claim, hw, class counts, PV state). A junior toggle whose window contains a launch
//      that skipped the juniors in the run but launched them in the counterfactual is counted separately (the junior's
//      escrow held cover capacity: by design, `toggle_noop_J` excludes junior launches).
// v6c (V6C-CHANGES.md; Lean handleCloseBatch / launchJunior / materialize / handleMaterialize / applyDeposit):
//  CloseBatch refused 1115 while the queue forfeits (P > 0, delay > 0, E < floor(P*cap/T)); so (a') is now strict: a
//  close moves no value to anyone (within DUST); partial junior launch (fill l, jBack += p - l), op 11 mints each
//  ticket's back = s - matU(s, remSh, fill) to its owner, CompleteExit refuses 1111 while back > 0; senior deposit cover
//  with the escrowed juniors gone at the junior price; S_j = supply + dead + pendJ + jBack; strangers may complete in part.
// v6d (EarnTranche.lean CompleteExit `completeGateU snap live capLim (x == b)`, kernel `batch_resolvable`): a whole dust
//  ticket (capLim 0 under PV's snapshot) may be burned for 0 by anyone. LIVENESS (L): every 15 ops and at the end of each
//  sequence, on a copy: past expiry, CloseBatch; if refused, strangers only materialise / complete every launched ticket,
//  then CloseBatch again: a violation if the batch still cannot be closed.
// Run:  $TSX e2e/prop-model.ts      env: SEEDS=3000 NOPS=60 MUT=noanc|bumpdrop|cancelanytime|closeforfeit|backlost|nodust
import * as fs from 'fs';
import * as path from 'path';

const MUT = process.env.MUT || '';
const SEEDS = Number(process.env.SEEDS || 3000);
const NOPS = Number(process.env.NOPS || 60);
const NU = 4;
const DEAD = 1000n, BPSD = 10000n, U64 = 1n << 64n, MU = 1_000_000n;

class Refuse extends Error { constructor(public code: string) { super(code); } }
const need = (c: boolean, code: string) => { if (!c) throw new Refuse(code); };
const mulDiv = (a: bigint, b: bigint, c: bigint) => { need(c !== 0n, 'DIV0'); const r = a * b / c; need(r < U64, 'OVF'); return r; };
const ceilDiv = (a: bigint, b: bigint) => (b === 0n ? 0n : (a + b - 1n) / b);
const min = (a: bigint, b: bigint) => (a < b ? a : b);
const max = (a: bigint, b: bigint) => (a > b ? a : b);
const sub = (a: bigint, b: bigint) => { need(a >= b, 'OVF'); return a - b; };
const ab = (a: bigint) => (a < 0n ? -a : a);

interface Cfg { bps: bigint; minBps: bigint; pvDelay: bigint; lockup: bigint; wd: bigint; window: bigint; }
interface Ticket { op: number; no: number; owner: number; cls: number; shares: bigint; state: number; pv: bigint; val: bigint; reqSlot: bigint; back: bigint; }
interface Grp { sh: bigint; pv: bigint; val: bigint; }
interface St {
  cfg: Cfg; slot: bigint;
  cap: bigint; T: bigint; R: bigint; out: bigint; lastDep: bigint; P: bigint; E: bigint;
  ss: bigint; sj: bigint; sd: bigint; jd: bigint; claim: bigint; hw: bigint; tkt: bigint;
  pendS: bigint; pendJ: bigint; gS: Grp; gJ: Grp; gJFill: bigint; jBack: bigint; seqS: number; seqJ: number; jSkip: number;
  batchActive: boolean; launchSeq: number; unlock: bigint; eligible: number; launchedOpen: number; ticketSeq: number;
  ys: bigint[]; yj: bigint[]; cash: bigint[]; tickets: Ticket[];
}
const snapOn = (s: St) => s.cfg.pvDelay > 0n;
function mkState(cfg: Cfg): St {
  return { cfg, slot: 100n, cap: 0n, T: 0n, R: 0n, out: 0n, lastDep: 0n, P: 0n, E: 0n, ss: 0n, sj: 0n, sd: 0n, jd: 0n, claim: 0n, hw: 0n, tkt: 0n,
    pendS: 0n, pendJ: 0n, gS: { sh: 0n, pv: 0n, val: 0n }, gJ: { sh: 0n, pv: 0n, val: 0n }, gJFill: 0n, jBack: 0n, seqS: 0, seqJ: 0, jSkip: 0,
    batchActive: false, launchSeq: 0, unlock: 0n, eligible: 0, launchedOpen: 0, ticketSeq: 0,
    ys: Array(NU).fill(0n), yj: Array(NU).fill(0n), cash: Array(NU).fill(0n), tickets: [] };
}

// ---- tranche model ----
function payNow(s: St) { const live = s.T === 0n ? 0n : s.P * s.cap / s.T; return snapOn(s) ? min(live, s.E) : live; }
/** poolNav (v6, D3): ancNavNat; MUT=noanc: the plain v5 NAV (no anticipation of the batch's forfeit) */
function navOf(s: St): bigint {
  if (s.R === 0n || s.T === 0n) return 0n;
  need(s.tkt <= s.R, '1014');
  if (MUT === 'noanc') return mulDiv(s.R - s.tkt, s.cap, s.T);
  return mulDiv(s.R - s.tkt, s.cap - payNow(s), s.T - s.P);
}
const navU = (s: St, R: bigint, B: bigint) => (s.T === 0n ? 0n : mulDiv(R - B, s.cap, s.T));
function bump6(gain: bigint, hw: bigint, claim: bigint, bps: bigint, ss: bigint, sd: bigint) {
  if (ss <= sd || hw === 0n || gain === 0n) return 0n;
  return mulDiv(mulDiv(gain, claim, hw), bps, BPSD);
}
function syncCfg(s: St, nav: bigint): bigint {
  const gain = nav > s.hw ? nav - s.hw : 0n;
  const bump = MUT === 'bumpdrop' ? 0n : bump6(gain, s.hw, s.claim, s.cfg.bps, s.ss, s.sd);
  s.claim += bump; need(s.claim < U64, 'OVF');
  s.hw = nav > s.hw ? nav : s.hw;
  return bump;
}
function applyDeposit(s: St, cls: number, navPre: bigint, navPost: bigint, aEff: bigint, aPay: bigint): bigint {
  const claim = s.claim;
  need(navPre >= claim, '1006');
  need(aPay <= aEff, '1015');
  s.hw += aEff;
  if (cls === 0) {
    let m: bigint, newTot: bigint;
    if (s.ss === 0n) { need(claim === 0n && aPay > DEAD, '1008'); m = aPay - DEAD; newTot = aEff; }
    else { need(claim > 0n, '1008'); m = mulDiv(aPay, s.ss, claim); newTot = s.ss + m; }
    need(m > 0n, '1008');
    if (s.ss === 0n) s.sd = newTot - m;
    s.ss = newTot;
    s.claim = claim + aEff;
    const vj0 = sub(navPost, s.claim), pj = s.pendJ;
    const vj = pj > 0n && pj < s.sj ? vj0 - mulDiv(pj, vj0, s.sj) : vj0;   // v6c: escrowed juniors gone at the junior price
    need(vj >= ceilDiv(s.claim * s.cfg.minBps, BPSD), '1007');
    return m;
  } else {
    const vj = sub(navPre, claim);
    let m: bigint, newTot: bigint;
    if (s.sj === 0n) { need(aPay > DEAD, '1008'); m = aPay - DEAD; newTot = vj + aEff; }
    else { need(vj > 0n, '1008'); m = mulDiv(aPay, s.sj, vj); newTot = s.sj + m; }
    need(m > 0n, '1008');
    if (s.sj === 0n) s.jd = newTot - m;
    s.sj = newTot;
    return m;
  }
}
function pvDeposit(s: St, amount: bigint, toTranche: boolean): bigint {
  let m: bigint;
  if (s.T === 0n) { need(amount > DEAD, 'PV'); m = amount - DEAD; s.T = s.cap + amount; s.cap += amount; }
  else { need(s.cap > 0n, 'PV'); m = mulDiv(amount, s.T, s.cap); need(m > 0n, 'PV'); s.T += m; s.cap += amount; }
  need(s.cap < U64 && s.T < U64, 'OVF');
  if (toTranche) { s.R += m; s.lastDep = s.slot; } else s.out += m;
  return m;
}
const isLaunched = (s: St, t: Ticket) => t.state === 1 || t.no <= (t.cls === 0 ? s.seqS : s.seqJ);
const matU = (x: bigint, remSh: bigint, rem: bigint) => (x === remSh ? rem : remSh === 0n ? 0n : x * rem / remSh);
const strangerMayPay = (snap: boolean, live: bigint, capLim: bigint, _x?: bigint, _b?: bigint, _v?: bigint) => snap && capLim <= live; // v6b
function ticketOf(s: St, ti: number): Ticket { const t = s.tickets.find((y) => y.op === ti); need(!!t, 'NOTKT'); return t!; }
function closeTicket(s: St, t: Ticket, launched: boolean) {
  s.tkt = sub(s.tkt, t.pv);
  s.tickets = s.tickets.filter((y) => y !== t);
  if (launched) { s.launchedOpen -= 1; if (s.batchActive) s.eligible -= 1; }
}
function materialize(s: St, t: Ticket) {
  const g = t.cls === 0 ? s.gS : s.gJ;
  need(g.sh > 0n && t.shares <= g.sh, '1011');
  const x = matU(t.shares, g.sh, g.pv), v = matU(t.shares, g.sh, g.val);
  if (t.cls === 1) { const part = matU(t.shares, g.sh, s.gJFill); s.gJFill = sub(s.gJFill, part); t.back = t.shares - part; }
  g.sh -= t.shares; g.pv = sub(g.pv, x); g.val = sub(g.val, v);
  t.pv = x; t.val = v; t.state = 1;
}
function launchJunior(s: St, nav: bigint, recSh: bigint): bigint {
  // v6c (Lean launchJunior): the whole group if it keeps the cover, else the part the cover leaves room for
  const p = s.pendJ; if (p === 0n) return 0n;
  need(p < s.sj, '1005');
  const vj = nav - min(nav, s.claim), needV = ceilDiv(s.claim * s.cfg.minBps, BPSD), tk0 = s.tkt;
  const vF = mulDiv(p, vj, s.sj), qF = mulDiv(vF, s.T, s.cap), tF = tk0 + qF;
  const navF = qF > 0n && tF < recSh ? navU(s, recSh, tF) : 0n;
  const fullOk = qF > 0n && tF < recSh && navF - min(navF, s.claim) >= needV;
  let l = fullOk ? p : vj > needV ? mulDiv(vj - needV, s.sj, vj) : 0n; l = min(l, p);
  const v = fullOk ? vF : mulDiv(l, vj, s.sj), q = fullOk ? qF : mulDiv(v, s.T, s.cap), tk2 = tk0 + q;
  const nav2 = q > 0n && tk2 < recSh ? navU(s, recSh, tk2) : 0n, vj2 = nav2 - min(nav2, s.claim);
  if (l === 0n || q === 0n || tk2 >= recSh || vj2 < needV) { s.jSkip = s.ticketSeq; return 0n; }
  s.sj -= l; s.tkt = tk2; s.gJ = { sh: p, pv: q, val: v }; s.gJFill = l; s.jBack += p - l; s.seqJ = s.ticketSeq;
  s.pendJ = 0n;
  return v;
}

type OpK = 'dep' | 'req' | 'cancel' | 'launch' | 'mat' | 'complete' | 'close' | 'mkt' | 'mktJ' | 'sync' | 'odep' | 'wait';
interface Op { k: OpK; u: number; cls: number; amt: bigint; frac: number; ti: number; r: number; adv: number; stranger: boolean; }
const opStr = (o: Op) => {
  switch (o.k) {
    case 'dep': return `deposit(u${o.u},${o.cls ? 'J' : 'S'},${o.amt})`;
    case 'odep': return `outsiderDeposit(${o.amt})`;
    case 'req': return o.amt > 0n ? `request(u${o.u},${o.cls ? 'J' : 'S'},${o.amt} shares)` : `request(u${o.u},${o.cls ? 'J' : 'S'},${o.frac}bps)`;
    case 'cancel': return `cancel(ticket@${o.ti})`;
    case 'mat': return `materialize(ticket@${o.ti})`;
    case 'complete': return `complete(ticket@${o.ti},${o.frac ? 'part ' + o.frac + 'bps' : 'full'}${o.stranger ? ',stranger' : ''})`;
    case 'mkt': return `market(${o.r}bps)`;
    case 'mktJ': return 'market(loss into the junior partial-launch window)';
    default: return o.k + '()';
  }
};
interface Info { actor: number; syncs: boolean; mkt?: boolean; close?: boolean; slack?: bigint; x?: bigint; paid?: bigint; expected?: bigint; live?: bigint; partial?: boolean; launchedS?: boolean; launchedJ?: boolean; skipJ?: boolean; partialJ?: boolean; back?: bigint; }

/** applies op `o` (index `i`) to s (mutating); throws Refuse */
function applyOp(s: St, o: Op, i: number): Info {
  s.slot += BigInt(o.adv);
  switch (o.k) {
    case 'wait': return { actor: -1, syncs: false };
    case 'odep': { need(s.T > 0n, 'NOPV'); pvDeposit(s, o.amt, false); return { actor: -1, syncs: false, mkt: true }; }
    case 'mkt': {
      need(s.T > 0n, 'NOPV');
      const rb = BigInt(o.r), cap2 = s.cap * (BPSD + rb) / BPSD;
      need(cap2 > 0n && cap2 < U64, 'NOPV'); need(cap2 >= 10000n || rb > 0n, 'NOPV');
      s.cap = cap2; return { actor: -1, syncs: false, mkt: true };
    }
    case 'mktJ': {
      // v6c adversarial loss sized from the state: the junior value lands inside the partial-launch window
      // (need < vj < need * Sj / (Sj - pendJ)), so the whole escrowed junior group no longer fits the cover
      need(s.T > 0n && !s.batchActive && s.R > s.tkt && s.pendJ > 0n && s.pendJ < s.sj, 'NOPAT');
      const nav = navOf(s), C = s.claim, nd = ceilDiv(C * s.cfg.minBps, BPSD);
      need(nd > 0n && nav > C, 'NOPAT');
      const hi = nd * s.sj / (s.sj - s.pendJ), tgt = (nd + hi) / 2n, vj = nav - C;
      need(vj > tgt && hi > nd + 2n, 'NOPAT');
      const dCap = (vj - tgt) * s.T / (s.R - s.tkt);
      need(dCap > 0n && dCap < s.cap, 'NOPAT');
      s.cap -= dCap; return { actor: -1, syncs: false, mkt: true };
    }
    case 'sync': { need(s.R > 0n, 'NOPV'); syncCfg(s, navOf(s)); return { actor: -1, syncs: true }; }
    case 'dep': {
      need(o.amt > 0n, '1005');
      if (s.batchActive) need(s.slot + s.cfg.lockup < s.unlock, '1100');
      const genesis = (o.cls === 0 ? s.ss : s.sj) === 0n || s.T === 0n;
      const navPre = navOf(s); syncCfg(s, navPre);
      pvDeposit(s, o.amt, true);
      const navPost = navOf(s);
      need(navPost > navPre, '1015');
      const aEff = navPost - navPre, aPay = min(aEff, o.amt);
      const m = applyDeposit(s, o.cls, navPre, navPost, aEff, aPay);
      if (o.cls === 0) s.ys[o.u] += m; else s.yj[o.u] += m;
      s.cash[o.u] -= o.amt;
      return { actor: o.u, syncs: true, slack: genesis ? 2n * DEAD : 0n };
    }
    case 'req': {
      const have = o.cls === 0 ? s.ys[o.u] : s.yj[o.u];
      const shares = o.amt > 0n ? min(o.amt, have) : have * BigInt(o.frac) / BPSD;   // amt > 0: an absolute share count (dust)
      need(shares > 0n, '1005');
      if (o.cls === 1) {
        const nav = navOf(s), pj = s.pendJ + shares;
        need(pj < s.sj, '1005');
        const vj = nav - min(nav, s.claim), outV = mulDiv(pj, vj, s.sj), post = nav - outV, vj2 = post - min(post, s.claim);
        need(vj2 >= ceilDiv(s.claim * s.cfg.minBps, BPSD), '1007');
      }
      if (o.cls === 0) { s.ys[o.u] -= shares; s.pendS += shares; } else { s.yj[o.u] -= shares; s.pendJ += shares; }
      s.ticketSeq += 1;
      s.tickets.push({ op: i, no: s.ticketSeq, owner: o.u, cls: o.cls, shares, state: 0, pv: 0n, val: 0n, reqSlot: s.slot, back: 0n });
      return { actor: o.u, syncs: false };
    }
    case 'cancel': {
      const t = ticketOf(s, o.ti);
      const launched = isLaunched(s, t);
      if (MUT !== 'cancelanytime') {
        need(!launched, '1108');
        if (t.cls === 1) need(t.no <= s.jSkip, '1108');
      }
      need(s.slot > t.reqSlot, '1108');
      if (!launched) { if (t.cls === 0) s.pendS -= t.shares; else s.pendJ -= t.shares; }
      if (t.cls === 0) { s.ys[t.owner] += t.shares; if (launched) s.ss += t.shares; } else { s.yj[t.owner] += t.shares; if (launched) s.sj += t.shares; }
      closeTicket(s, t, false);
      return { actor: t.owner, syncs: false };
    }
    case 'launch': {
      need(!s.batchActive, '1010');
      need(s.gS.sh === 0n && s.gJ.sh === 0n, '1111');
      need(s.R > 0n, 'NOPV');
      const nav0 = navOf(s); syncCfg(s, nav0);
      need(s.cap > 0n && s.T > 0n && s.R >= 2n, '1017');
      const cntS = s.tickets.filter((t) => t.cls === 0 && !isLaunched(s, t)).length, cntJ = s.tickets.filter((t) => t.cls === 1 && !isLaunched(s, t)).length;
      const seqS0 = s.seqS, seqJ0 = s.seqJ, skip0 = s.jSkip, pendJ0 = s.pendJ;
      const vS = launchSenior2(s, nav0, cntS);
      const nav1 = navOf(s);
      const vJ = launchJunior2(s, nav1, s.R, cntJ);
      const info: Info = { actor: -1, syncs: true, launchedS: s.seqS !== seqS0, launchedJ: s.seqJ !== seqJ0, skipJ: s.jSkip !== skip0 && pendJ0 > 0n && s.seqJ === seqJ0, partialJ: s.seqJ !== seqJ0 && s.gJFill < s.gJ.sh };
      if (s.tkt === 0n) { need(s.pendJ > 0n, '1105'); return info; }
      need(s.tkt < s.R, '1017');
      const navEnd = navOf(s);
      need(navEnd <= nav0 && nav0 - navEnd <= vS + vJ, '1015');
      s.hw = sub(s.hw, nav0 - navEnd);
      const d = max(s.cfg.pvDelay, s.cfg.wd);
      s.unlock = [s.slot + d, s.lastDep + s.cfg.lockup, s.lastDep + 1n].reduce((a, b) => (a > b ? a : b));
      need(s.P === 0n, 'PVPEND');
      s.P = s.tkt; s.E = mulDiv(s.tkt, s.cap, s.T);
      s.batchActive = true; s.launchSeq = s.ticketSeq; s.eligible = s.launchedOpen;
      return info;
    }
    case 'mat': {
      const t = ticketOf(s, o.ti);
      need(t.state === 0 && isLaunched(s, t), '1101');
      materialize(s, t);
      const back = t.back;
      if (back > 0n) { s.jBack = sub(s.jBack, back); if (MUT !== 'backlost') s.yj[t.owner] += back; else s.sj -= back; t.back = 0n; }
      if (t.pv === 0n) closeTicket(s, t, true);
      return { actor: -1, syncs: false, back };
    }
    case 'close': {
      need(s.batchActive, '1019');
      need(s.eligible === 0 || s.slot > s.unlock + s.cfg.window, '1104');
      if (MUT !== 'closeforfeit' && s.P > 0n && snapOn(s)) need(s.E >= mulDiv(s.P, s.cap, s.T), '1115');
      s.P = 0n; s.E = 0n; s.batchActive = false; s.eligible = 0;
      return { actor: -1, syncs: false, close: true };
    }
    case 'complete': {
      const t = ticketOf(s, o.ti);
      need(isLaunched(s, t), '1101');
      if (t.state === 0) materialize(s, t);
      need(t.back === 0n, '1111');            // v6c: op 11 mints a partially launched junior ticket's rest first
      const b = t.pv;
      if (b === 0n) { closeTicket(s, t, true); return { actor: t.owner, syncs: false }; }
      need(s.batchActive, '1019');
      need(s.slot >= s.unlock, '1012');
      const maxSh = o.frac > 0 ? b * BigInt(o.frac) / BPSD : 0n;
      const x = maxSh > 0n && maxSh < b ? maxSh : b;
      need(s.cap > 0n && s.T > x, '1003');
      need(s.P > 0n && x <= s.P, '1106');
      const live = mulDiv(x, s.cap, s.T), capLim = snapOn(s) ? mulDiv(x, s.E, s.P) : live, expected = min(live, capLim);
      if (o.stranger) need(strangerMayPay(snapOn(s), live, capLim, x, b, t.val), 'SIG');
      // v6d completeGate: min(live, capLim) > 0, or a WHOLE ticket under PV's snapshot with capLim 0 (a dust burn for 0);
      // MUT=nodust: the v6c gate (expected > 0)
      need(expected > 0n || (MUT !== 'nodust' && snapOn(s) && capLim === 0n && x === b), '1016');
      need(x === b || mulDiv(b - x, s.cap, s.T) > 0n, '1016');
      const navPre = navOf(s);
      s.cap -= expected; s.T -= x; s.R -= x;
      if (x >= s.P) { s.P = 0n; s.E = 0n; } else { const used = mulDiv(x, s.E, s.P); s.E -= used; s.P -= x; }
      s.tkt = sub(s.tkt, x); t.pv -= x;
      if (x < b) t.val -= mulDiv(t.val, x, b);
      s.cash[t.owner] += expected;
      const navPost = navOf(s);
      need(navPost >= navPre, '1015');
      if (x === b) closeTicket(s, t, true);
      return { actor: t.owner, syncs: false, x, paid: expected, expected, live, partial: x < b };
    }
  }
}
// launchSenior / launchJunior with the escrowed-ticket count (pendCnt) passed in
function launchSenior2(s: St, nav: bigint, cnt: number): bigint {
  const p = s.pendS; if (p === 0n) return 0n;
  need(p < s.ss, '1005');
  const v = mulDiv(p, min(nav, s.claim), s.ss), q = mulDiv(v, s.T, s.cap);
  if (q === 0n) return 0n;
  const c = mulDiv(p, s.claim, s.ss);
  s.claim = sub(s.claim, c); s.ss -= p; s.tkt += q; s.gS = { sh: p, pv: q, val: v }; s.seqS = s.ticketSeq;
  s.launchedOpen += cnt; s.pendS = 0n;
  return v;
}
function launchJunior2(s: St, nav: bigint, recSh: bigint, cnt: number): bigint {
  const pj0 = s.pendJ, v = launchJunior(s, nav, recSh);
  if (s.pendJ === 0n && pj0 > 0n) s.launchedOpen += cnt;
  return v;
}

// ---- valuation (micro-atoms) ----
function classVals(s: St) {
  const nav = navOf(s), C = s.claim + bump6(nav > s.hw ? nav - s.hw : 0n, s.hw, s.claim, s.cfg.bps, s.ss, s.sd);
  const sv = min(nav, C); return { nav, C, sv, jv: nav - sv };
}
function pvv(s: St, num: bigint, den: bigint) {
  if (den === 0n || s.T === 0n) return 0n;
  const live = num * s.cap * MU / (den * s.T);
  return s.batchActive && s.P > 0n && snapOn(s) ? min(live, num * s.E * MU / (den * s.P)) : live;
}
interface Vals { V: bigint[]; cls: bigint[]; lt: bigint[]; dead: bigint; O: bigint; sPrice: bigint; jPrice: bigint; pvPrice: bigint; seniorCls: bigint[] }
/** per-share basis of the PV shares that are not queued (the classes' own, outsiders', PV dead): D3's settle-anticipated price */
function basis(s: St): [bigint, bigint] { return s.batchActive && s.P > 0n ? [s.cap - payNow(s), s.T - s.P] : [s.cap, s.T]; }
function values(s: St): Vals {
  const { sv, jv } = classVals(s);
  const V = s.cash.map((c) => c * MU), cls = Array(NU).fill(0n), lt = Array(NU).fill(0n), seniorCls = Array(NU).fill(0n);
  for (let u = 0; u < NU; u++) {
    const a = s.ss > 0n ? s.ys[u] * sv * MU / s.ss : 0n, b = s.sj > 0n ? s.yj[u] * jv * MU / s.sj : 0n;
    cls[u] = a + b; seniorCls[u] = a; V[u] += a + b;
  }
  for (const t of s.tickets) {
    let v: bigint;
    if (!isLaunched(s, t)) { v = t.cls === 0 ? (s.ss > 0n ? t.shares * sv * MU / s.ss : 0n) : (s.sj > 0n ? t.shares * jv * MU / s.sj : 0n); cls[t.owner] += v; }
    else {
      v = t.state === 1 ? pvv(s, t.pv, 1n) : pvv(s, t.shares * (t.cls === 0 ? s.gS : s.gJ).pv, (t.cls === 0 ? s.gS : s.gJ).sh); lt[t.owner] += v;
      // v6c: the owed-back junior shares of a partially launched group (class value, minted by op 11)
      if (t.cls === 1 && t.state === 0 && s.gJ.sh > s.gJFill && s.sj > 0n) { const w = t.shares * (s.gJ.sh - s.gJFill) * jv * MU / (s.gJ.sh * s.sj); cls[t.owner] += w; v += w; }
    }
    V[t.owner] += v;
  }
  const dead = (s.ss > 0n ? s.sd * sv * MU / s.ss : 0n) + (s.sj > 0n ? s.jd * jv * MU / s.sj : 0n);
  const [bn, bd] = basis(s), O = bd === 0n ? 0n : (s.T - s.R) * bn * MU / bd;
  return { V, cls, lt, dead, O, sPrice: s.ss > 0n ? ceilDiv(sv, s.ss) : 0n, jPrice: s.sj > 0n ? ceilDiv(jv, s.sj) : 0n, pvPrice: s.T > 0n ? ceilDiv(s.cap, s.T) : 0n, seniorCls };
}

// ---- checks ----
interface Viol { seed: number; step: number; op: string; check: string; holder: string; before: string; after: string; note: string; }
type Out = (check: string, holder: string, b: any, a: any, note?: string) => void;
const maxErr: Record<string, bigint> = {};
const noteErr = (k: string, e: bigint) => { const a = ab(e); if (maxErr[k] === undefined || a > maxErr[k]) maxErr[k] = a; };
let disclosedClose = 0, disclosedMax = 0n;
function runChecks(pre: St, post: St, o: Op, info: Info, out: Out) {
  const v0 = values(pre), v1 = values(post);
  const DUST = (3n + max(max(v0.sPrice, v0.jPrice), max(v1.sPrice, v1.jPrice)) + max(v0.pvPrice, v1.pvPrice)) * MU;
  // value the outside PV holders (outsiders + PV dead shares) lose to the tranche: PV's own forfeit dilution, e.g. a
  // tranche deposit in the middle of a batch takes part of the batch's forfeit from every other PV share (D3 gives that
  // part to the incumbents, the depositor is minted on min(aEff, amount)); with no outsiders it is ~0
  const dO = v1.O - v0.O, fromOut = dO < 0n ? -dO : 0n;
  if (fromOut > 0n && !info.mkt) noteErr(o.k + ':from-outside-PV-holders', fromOut);
  if (info.close) {
    // (a') CloseBatch (v6c): refused while the queue forfeits (1115), so a close moves no value: every holder's class
    // and ticket value unchanged within DUST (v6 disclosed a class -> launched-ticket transfer here)
    let net = v1.dead - v0.dead;
    for (let u = 0; u < NU; u++) {
      const dc = v1.cls[u] - v0.cls[u], dt = v1.lt[u] - v0.lt[u]; net += dc + dt;
      if (dc > DUST) out('a:close-class-gain', 'u' + u, v0.cls[u], v1.cls[u]);
      if (dt < -DUST) out('a:close-ticket-loss', 'u' + u, v0.lt[u], v1.lt[u]);
      if (dt > 0n) { disclosedClose++; if (dt > disclosedMax) disclosedMax = dt; }
      if (dt > DUST) out('a:close-transfer-to-ticket', 'u' + u, v0.lt[u], v1.lt[u], `CloseBatch handed ${dt} uatoms to u${u}'s launched tickets (DUST ${DUST})`);
    }
    if (ab(net + dO) > BigInt(NU + 2) * DUST) out('a:close-not-conservative', 'all', -dO, net, 'tranche change != outside PV holders\' change');
  } else if (!info.mkt) {
    // (a) counterfactual oracle: actor fair 0, others 0 (within DUST); tranche holders may only gain what the outside PV
    // holders lose
    let sum = 0n;
    for (let u = 0; u < NU; u++) {
      const d = v1.V[u] - v0.V[u]; sum += d;
      noteErr(o.k + (u === info.actor ? ':actor' : ':other'), d);
      const lo = u === info.actor ? -(DUST + (info.slack ?? 0n) * MU) : -DUST;
      if (d < lo || d > DUST + fromOut) out(u === info.actor ? 'a:actor!=fair' : 'a:transfer', 'u' + u, v0.V[u], v1.V[u], `delta ${d} uatoms on u${info.actor}'s ${o.k}, DUST ${DUST}, from outside PV holders ${fromOut}`);
    }
    if (sum > fromOut + BigInt(NU) * DUST) out('a:sum>outside-loss', 'all', fromOut, sum);
    if (dO > BigInt(NU + 2) * DUST + (info.slack ?? 0n) * MU) out('a:outside-gain', 'outside', v0.O, v1.O, 'outside PV holders gained on a tranche op');
  } else {
    // (b) market moves / outsider PV deposits: monotone; a loss the junior covers leaves every senior's class value
    // unchanged (when no unsynced bump is pending: a bump is only crystallised by a Sync)
    const up = o.k === 'mkt' ? o.r >= 0 : o.k === 'mktJ' ? false : null;
    const nav0 = navOf(pre), cv = classVals(post);
    for (let u = 0; u < NU; u++) {
      const d = v1.V[u] - v0.V[u];
      if (up === true && d < -MU) out('b:lost-on-gain', 'u' + u, v0.V[u], v1.V[u]);
      if (up === false && d > MU) out('b:gained-on-loss', 'u' + u, v0.V[u], v1.V[u]);
      if (up === false && nav0 <= pre.hw && cv.nav >= cv.C && ab(v1.seniorCls[u] - v0.seniorCls[u]) > MU) out('b:senior-moved-on-covered-loss', 'u' + u, v0.seniorCls[u], v1.seniorCls[u]);
    }
  }
  // (c) completion pays PV's formula
  if (o.k === 'complete' && info.x) {
    const exp = model_pvPay(pre, info.x);
    if (info.paid !== exp) out('c:complete-paid!=pv-formula', 'ticket', exp, info.paid);
  }
  // (d) conservation: holders' positions + dead class shares + outside PV holders == the PV capital (D3 basis)
  {
    let sum = v1.dead + v1.O; for (let u = 0; u < NU; u++) sum += v1.V[u] - post.cash[u] * MU;
    const tot = post.cap * MU, n = BigInt(2 * NU + post.tickets.length + 6) * MU * max(1n, max(v1.pvPrice, max(v1.sPrice, v1.jPrice)));
    if (post.T > 0n && sum > tot + n) out('d:conservation-over', 'all', tot, sum, 'positions exceed the capital');
    if (post.T > 0n && sum < tot - n) out('d:conservation-under', 'all', tot, sum, `slack ${n}`);
  }
  invariants(post, out);
}
function model_pvPay(s: St, x: bigint) { const live = x * s.cap / s.T; return snapOn(s) ? min(live, x * s.E / s.P) : live; }
function invariants(s: St, out: Out) {
  const sy = s.ys.reduce((a, b) => a + b, 0n), syj = s.yj.reduce((a, b) => a + b, 0n);
  if (s.ss !== sy + s.sd + s.pendS && !(s.ss === 0n && sy === 0n)) out('f:senior-shares', 'class', s.ss, sy + s.sd + s.pendS);
  if (s.sj !== syj + s.jd + s.pendJ + s.jBack && !(s.sj === 0n && syj === 0n)) out('f:junior-shares', 'class', s.sj, syj + s.jd + s.pendJ + s.jBack);
  if (s.jBack !== s.gJ.sh - s.gJFill) out('f:jBack==grpJRemSh-grpJFill', 'cfg', s.jBack, s.gJ.sh - s.gJFill);
  for (const t of s.tickets) if (t.state === 1 && t.back !== 0n) out('f:materialised-back==0', 'ticket', 0n, t.back);
  let eS = 0n, eJ = 0n, gS = 0n, gJ = 0n, mat = 0n;
  for (const t of s.tickets) {
    if (!isLaunched(s, t)) { if (t.cls === 0) eS += t.shares; else eJ += t.shares; }
    else if (t.state === 0) { if (t.cls === 0) gS += t.shares; else gJ += t.shares; }
    else mat += t.pv;
  }
  if (eS !== s.pendS || eJ !== s.pendJ) out('f:escrow', 'cfg', `${s.pendS}/${s.pendJ}`, `${eS}/${eJ}`);
  if (gS !== s.gS.sh || gJ !== s.gJ.sh) out('f:group-shares', 'cfg', `${s.gS.sh}/${s.gJ.sh}`, `${gS}/${gJ}`);
  if (s.tkt !== mat + s.gS.pv + s.gJ.pv) out('f:tktPv', 'cfg', s.tkt, mat + s.gS.pv + s.gJ.pv);
  if (s.R > 0n && s.tkt > 0n && s.tkt >= s.R) out('f:tkt<R', 'cfg', s.R, s.tkt);
  if (s.claim > s.hw) out('f:claim<=hw', 'cfg', s.hw, s.claim);
  if (s.batchActive ? s.P !== s.tkt : s.P !== 0n) out('f:queue==tktPv', 'cfg', s.P, s.tkt, `batch ${s.batchActive}`);
  const lo = s.tickets.filter((t) => isLaunched(s, t)).length;
  if (s.launchedOpen !== lo) out('f:launchedOpen', 'cfg', s.launchedOpen, lo);
}
// (e) sync: bump == bump6Nat, the senior class gains it, the junior pays it
function checkE(pre: St, out: Out) {
  const c = structuredClone(pre), nav = navOf(c);
  const gain = nav > c.hw ? nav - c.hw : 0n;
  const formula = c.ss <= c.sd || c.hw === 0n ? 0n : (gain * c.claim / c.hw) * c.cfg.bps / BPSD;
  const sv0 = min(nav, c.claim), jv0 = nav - sv0;
  const bump = syncCfg(c, nav);
  const sv1 = min(nav, c.claim), jv1 = nav - sv1;
  if (bump !== formula) out('e:bump!=bump6Nat', 'cfg', formula, bump);
  if (nav >= c.claim && sv1 - sv0 !== bump) out('e:senior-gain!=bump', 'senior', bump, sv1 - sv0);
  if (nav >= c.claim && jv0 - jv1 !== bump) out('e:junior-pays!=bump', 'junior', bump, jv0 - jv1);
}

// ---- generator / runner ----
function mulberry(a: number) { return () => { a |= 0; a = (a + 0x6D2B79F5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }
function genSeq(seed: number): { cfg: Cfg; ops: Op[] } {
  const r = mulberry(seed * 7919 + 13);
  const pick = <T>(a: T[]) => a[Math.floor(r() * a.length)];
  const int = (n: number) => Math.floor(r() * n);
  const pvDelay = BigInt(pick([0, 10, 60, 60]));
  const lockup = BigInt(pick([0, 3]));
  const wd = pvDelay + BigInt(pick([5, 20, 40])) + lockup;
  const cfg: Cfg = { bps: BigInt(pick([0, 2000, 5000, 8000, 10000])), minBps: BigInt(pick([0, 0, 500, 2000, 5000])), pvDelay, lockup, wd, window: 1n + BigInt(int(Number(wd))) };
  const amt = (lo: number, hi: number) => BigInt(Math.floor(Math.pow(10, lo + (hi - lo) * r())));
  const ops: Op[] = [], reqs: number[] = [];
  const mk = (k: OpK, extra: Partial<Op> = {}): Op => ({ k, u: int(NU), cls: int(2), amt: 0n, frac: 0, ti: reqs.length ? pick(reqs) : 0, r: 0, adv: 1 + int(8), stranger: false, ...extra });
  const push = (o: Op) => { if (o.k === 'req') reqs.push(ops.length); ops.push(o); };
  if (r() < 0.6) push(mk('odep', { amt: amt(5, 9) }));
  push(mk('dep', { u: 0, cls: 1, amt: amt(7, 9) }));
  push(mk('dep', { u: 1, cls: 0, amt: amt(6, 8.5) }));
  push(mk('dep', { u: 2, cls: 1, amt: amt(6, 8.5) }));
  push(mk('dep', { u: 3, cls: 0, amt: amt(5, 8) }));
  const reqFrac = () => 1 + int(10000) * (r() < 0.3 ? 1 : 0.2) | 0;
  while (ops.length < NOPS) {
    const x = r();
    if (x < 0.08) {                                   // a toggle pattern: request, a market move (or a few ops), cancel
      const ri = ops.length; push(mk('req', { frac: reqFrac() }));
      push(mk('mkt', { r: Math.floor(-2000 + 4000 * r()) }));
      if (r() < 0.3) push(mk(pick(['dep', 'sync', 'odep'] as OpK[]), { amt: amt(4, 8) }));
      push(mk('cancel', { ti: ri }));
      continue;
    }
    if (x < 0.19 && x >= 0.14) {                      // v6d: a dust ticket: end the batch, a loss (PV share < 1 atom), a 1-3 share
      push(mk('close', { adv: 300 }));                // senior request, launch, a gain (its live value passes PV's 0 snapshot)
      push(mk('mkt', { r: -Math.floor(200 + r() * 1500) }));
      push(mk('req', { cls: 0, amt: 1n + BigInt(int(3)) }));
      push(mk('launch'));
      push(mk('mkt', { r: Math.floor(300 + r() * 2500) }));
      if (r() < 0.5) push(mk('complete', { stranger: true, adv: 100 }));
      continue;
    }
    if (x < 0.14) {                                   // v6c: a junior partial-launch pattern: a large junior request, a small loss, launch, op 11
      push(mk('close', { adv: 300 })); if (r() < 0.5) { push(mk('complete', { stranger: true })); push(mk('close')); }
      const ri = ops.length; push(mk('req', { cls: 1, frac: 3000 + int(7000) }));
      push(r() < 0.7 ? mk('mktJ', { r: -1 }) : mk('mkt', { r: -Math.floor(r() * r() * 1500) }));
      push(mk('launch'));
      push(mk('mat', { ti: ri }));
      continue;
    }
    let o: Op;
    if (x < 0.25) o = mk('dep', { amt: amt(3.5, 9) });
    else if (x < 0.38) o = mk('req', { frac: reqFrac() });
    else if (x < 0.43) o = mk('cancel');
    else if (x < 0.52) o = mk('launch');
    else if (x < 0.56) o = mk('mat');
    else if (x < 0.68) o = mk('complete', { frac: r() < 0.3 ? 1 + int(9999) : 0, stranger: r() < 0.3 });
    else if (x < 0.73) o = mk('close');
    else if (x < 0.87) o = mk('mkt', { r: Math.floor(-3000 + 5000 * r()) });
    else if (x < 0.93) o = mk('sync');
    else o = mk('odep', { amt: amt(4, 9) });
    if (r() < 0.12) o.adv = 40 + int(250);
    push(o);
  }
  return { cfg, ops: ops.slice(0, NOPS + 3) };
}

interface Stats { attempted: Record<string, number>; executed: Record<string, number>; refused: Record<string, number>; viol: Record<string, number>; cov: Record<string, number>; total: number; forfeitMax: bigint; }
const newStats = (): Stats => ({ attempted: {}, executed: {}, refused: {}, viol: {}, cov: {}, total: 0, forfeitMax: 0n });
const inc = (m: Record<string, number>, k: string) => { m[k] = (m[k] || 0) + 1; };
const jstr = (s: unknown) => JSON.stringify(s, (_k, v) => typeof v === 'bigint' ? v.toString() : v);

// (L) liveness: can strangers alone (plus the permissionless op 11 and CloseBatch) always end the open batch?
const liveStats = { checks: 0, open: 0, closedDirect: 0, closedAfterStrangers: 0, dustBurns: 0, stuck: 0 };
function liveness(s0: St): string | null {
  liveStats.checks++;
  if (!s0.batchActive) return null;
  liveStats.open++;
  const s = structuredClone(s0);
  const O = (k: OpK, ti = 0): Op => ({ k, u: 0, cls: 0, amt: 0n, frac: 0, ti, r: 0, adv: 0, stranger: true });
  const tryOp = (o: Op): string => {
    const w = structuredClone(s);
    try { const inf = applyOp(w, o, -1); Object.assign(s, w); if (o.k === 'complete' && inf.x && inf.paid === 0n) liveStats.dustBurns++; return ''; }
    catch (e) { if (e instanceof Refuse) return e.message; throw e; }
  };
  const exp = s.unlock + s.cfg.window + 1n; if (s.slot < exp) s.slot = exp;
  const c1 = tryOp(O('close')); if (c1 === '') { liveStats.closedDirect++; return null; }
  const codes: string[] = [];
  for (const t of s0.tickets) {
    if (!isLaunched(s0, t)) continue;
    if (t.cls === 1 && t.state === 0) { const m = tryOp(O('mat', t.op)); if (m) codes.push(`mat#${t.op}:${m}`); }
    if (!s.tickets.some((y) => y.op === t.op)) continue;
    const c = tryOp(O('complete', t.op)); if (c) codes.push(`complete#${t.op}:${c}`);
  }
  const c2 = tryOp(O('close'));
  if (c2 === '') { liveStats.closedAfterStrangers++; return null; }
  liveStats.stuck++;
  return `close ${c1} at expiry, strangers: ${codes.join(' ') || 'all landed'}, close again ${c2} (P ${s.P} E ${s.E} cap ${s.cap} T ${s.T})`;
}

/** run ops; returns the state after each op (index -> state) when `keep` */
function execute(seed: number, cfg: Cfg, ops: Op[], st: Stats | null, vs: Viol[] | null, trace?: string[], keep?: Map<number, St>, landed?: Set<number>, infos?: Map<number, Info>): number {
  let s = mkState(cfg); let nv = 0;
  // (L) every 15 ops and at the end, on a copy of the state (the run itself goes on unchanged)
  const live = (i: number) => {
    if (!vs) return;
    const m = liveness(s);
    if (m) { nv++; if (st) inc(st.viol, 'L:batch-stuck'); vs.push({ seed, step: i, op: i < ops.length ? 'before ' + opStr(ops[i]) : 'end of sequence', check: 'L:batch-stuck', holder: 'all', before: '-', after: '-', note: m }); if (trace) trace.push(`  LIVENESS before #${i}: ${m}`); }
  };
  for (let i = 0; i < ops.length; i++) {
    if (i > 0 && i % 15 === 0) live(i);
    const o = ops[i];
    if (st) inc(st.attempted, o.k);
    const snapshot = jstr(s);
    const pre = structuredClone(s); const work = structuredClone(s);
    let info: Info;
    try { info = applyOp(work, o, i); }
    catch (e) {
      if (!(e instanceof Refuse)) throw e;
      if (st) inc(st.refused, `${o.k}:${e.message}`);
      if (jstr(s) !== snapshot) throw new Error('model bug: state mutated by a refused op');
      s.slot += BigInt(o.adv);
      if (keep) keep.set(i, structuredClone(s));
      if ((o.k === 'launch' || o.k === 'complete') && e.message === '1015' && vs) {
        nv++; if (st) inc(st.viol, 'x:proven-require-tripped'); vs.push({ seed, step: i, op: opStr(o), check: 'x:proven-require-tripped', holder: 'n/a', before: '-', after: '-', note: `${o.k} refused 1015 on a path the Lean proves monotone` });
      }
      if (trace) trace.push(`#${i} ${opStr(o)} -> REFUSED ${e.message}`);
      continue;
    }
    if (landed) landed.add(i);
    if (infos) infos.set(i, info);
    if (st) {
      inc(st.executed, o.k); st.total++;
      if (o.k === 'complete' && info.x) {
        inc(st.cov, info.partial ? 'complete-partial' : 'complete-full'); if (info.paid === 0n) inc(st.cov, 'complete-dust-burn-for-0'); if (o.stranger) inc(st.cov, 'complete-by-stranger');
        const f = info.live! - info.paid!; if (f > 0n) inc(st.cov, 'complete-with-forfeit'); if (f >= 1_000_000n) inc(st.cov, 'complete-with-forfeit>=1USDC'); if (f > st.forfeitMax) st.forfeitMax = f;
      }
      if (o.k === 'req') inc(st.cov, info.actor >= 0 && work.tickets[work.tickets.length - 1].cls ? 'request-junior' : 'request-senior');
      if (o.k === 'cancel') inc(st.cov, 'cancel');
      if (o.k === 'launch') { if (info.launchedS) inc(st.cov, 'launch-senior-group'); if (info.launchedJ) inc(st.cov, 'launch-junior-group'); if (info.skipJ) inc(st.cov, 'launch-junior-skipped-for-cover'); if (info.partialJ) inc(st.cov, 'launch-junior-partial'); }
      if (o.k === 'mat' && info.back) inc(st.cov, 'materialize-mints-back');
      if (o.k === 'complete' && info.x && o.stranger && info.partial) inc(st.cov, 'complete-stranger-partial');
      if (o.k === 'close' && pre.eligible > 0) inc(st.cov, 'close-on-expiry-with-tickets');
      if (o.k === 'close' && pre.P > 0n) inc(st.cov, 'close-with-queue');
      const cv = classVals(work); if (work.claim > 0n && cv.nav < cv.C) inc(st.cov, 'steps-impaired(nav<C)');
      if (work.batchActive && work.tickets.some((t) => !isLaunched(work, t))) inc(st.cov, 'steps-with-escrow-during-open-batch');
      if (o.k === 'dep' && pre.batchActive && pre.P > 0n && snapOn(pre) && payNow(pre) < pre.P * pre.cap / pre.T) inc(st.cov, 'deposit-during-batch-with-anticipated-forfeit');
    }
    pre.slot += BigInt(o.adv);
    const local: Viol[] = [];
    const out: Out = (check, holder, b, a, note = '') => local.push({ seed, step: i, op: opStr(o), check, holder, before: String(b), after: String(a), note });
    try {
      if (info.syncs) checkE(pre, out);
      runChecks(pre, work, o, info, out);
    } catch (e) {
      if (e instanceof Refuse) out('x:model-eval-refusal', 'n/a', '-', '-', e.message); else throw e;
    }
    for (const v of local) { nv++; if (st) inc(st.viol, v.check); if (vs) vs.push(v); }
    if (trace) trace.push(`#${i} ${opStr(o)} -> ok${local.length ? ' VIOLATION ' + local.map((v) => v.check + '[' + v.holder + ' ' + v.before + '->' + v.after + ']').join(' ') : ''}  nav=${navOf(work)} C=${work.claim} hw=${work.hw} R=${work.R} tkt=${work.tkt} P=${work.P} E=${work.E} cap=${work.cap} T=${work.T}`);
    s = work;
    if (keep) keep.set(i, structuredClone(s));
  }
  live(ops.length);
  return nv;
}

// (g) toggle_noop: request i ... cancel j  ==  waits at i and j
const toggleStats = { compared: 0, equal: 0, juniorSkipInfluenced: 0, juniorWindowsWithLaunch: 0, notComparable: 0 };
function econ(s: St) {
  const v = values(s);
  return jstr({ V: v.V, cash: s.cash, ys: s.ys, yj: s.yj, claim: s.claim, hw: s.hw, ss: s.ss, sj: s.sj, jBack: s.jBack, gJFill: s.gJFill, sd: s.sd, jd: s.jd, cap: s.cap, T: s.T, R: s.R, P: s.P, E: s.E, tkt: s.tkt, gS: s.gS, gJ: s.gJ, batch: s.batchActive, unlock: s.unlock });
}
function checkToggles(seed: number, cfg: Cfg, ops: Op[], st: Stats, vs: Viol[]) {
  const keep = new Map<number, St>(), landed = new Set<number>(), infos = new Map<number, Info>();
  execute(seed, cfg, ops, null, null, undefined, keep, landed, infos);
  for (let j = 0; j < ops.length; j++) {
    const o = ops[j]; if (o.k !== 'cancel' || !landed.has(j)) continue;
    const i = o.ti; if (ops[i]?.k !== 'req' || !landed.has(i)) continue;
    // the op stream must not depend on the toggler's wallet: a later request by the same holder is sized from it
    // (v6c) nor may a state-sized loss (mktJ) sit in the window: its size depends on the escrowed juniors, the toggler's too
    if (ops.slice(i + 1, j).some((y) => (y.k === 'req' && y.u === ops[i].u) || y.k === 'mktJ')) { toggleStats.notComparable++; continue; }
    const alt = ops.map((x, k) => (k === i || k === j ? { ...x, k: 'wait' as OpK } : x));
    const keep2 = new Map<number, St>(), infos2 = new Map<number, Info>();
    execute(seed, cfg, alt.slice(0, j + 1), null, null, undefined, keep2, undefined, infos2);
    toggleStats.compared++; inc(st.cov, 'toggles-compared');
    if (econ(keep.get(j)!) === econ(keep2.get(j)!)) { toggleStats.equal++; continue; }
    // a junior toggle: did a launch in (i, j) skip the juniors in the run but launch them in the counterfactual?
    let infl = false;
    if (ops[i].cls === 1) for (let k = i + 1; k < j; k++) if (ops[k].k === 'launch') { toggleStats.juniorWindowsWithLaunch++; if (infos.get(k)?.skipJ && infos2.get(k)?.launchedJ) infl = true; }
    if (infl) { toggleStats.juniorSkipInfluenced++; continue; }
    if (process.env.DIAG) {
      const l2 = new Set<number>(); execute(seed, cfg, alt.slice(0, j + 1), null, null, undefined, undefined, l2);
      const win: string[] = []; for (let k = i + 1; k < j; k++) if (landed.has(k) !== l2.has(k)) win.push(`#${k} ${opStr(ops[k])} run:${landed.has(k) ? 'ok' : 'refused'} cf:${l2.has(k) ? 'ok' : 'refused'}`);
      const A = JSON.parse(econ(keep.get(j)!)), B = JSON.parse(econ(keep2.get(j)!)); const dif = Object.keys(A).filter((k) => JSON.stringify(A[k]) !== JSON.stringify(B[k])).map((k) => `${k}: run ${JSON.stringify(A[k])} cf ${JSON.stringify(B[k])}`);
      console.log(`DIAG toggle seed ${seed} ${opStr(ops[i])}@${i}..${j}: landed-status differences [${win.join(' | ')}]; differing fields ${dif.join('; ')}`); }
    inc(st.viol, 'g:toggle-not-noop');
    vs.push({ seed, step: j, op: `${opStr(ops[i])}@${i} .. ${opStr(o)}`, check: 'g:toggle-not-noop', holder: 'all', before: econ(keep2.get(j)!).slice(0, 300), after: econ(keep.get(j)!).slice(0, 300), note: 'state after request..cancel != state with both replaced by waits' });
  }
}

function shrink(seed: number, cfg: Cfg, ops: Op[], check: string): Op[] {
  const has = (c: Op[]) => { const vs: Viol[] = []; execute(seed, cfg, c, null, vs); return vs.some((v) => v.check === check); };
  let cur = ops.slice(); let changed = true;
  while (changed) {
    changed = false;
    // ops refer to tickets by the index of their request: "remove" = replace by a zero-length wait
    for (let i = cur.length - 1; i >= 0; i--) { if (cur[i].k === 'wait' && cur[i].adv === 0) continue; const cand = cur.slice(); cand[i] = { ...cand[i], k: 'wait', adv: 0 }; if (has(cand)) { cur = cand; changed = true; } }
    for (let i = 0; i < cur.length; i++) if (cur[i].adv > 1) { const c2 = cur.slice(); c2[i] = { ...c2[i], adv: 1 }; if (has(c2)) { cur = c2; changed = true; } }
  }
  return cur;
}

// ---- main ----
const lines: string[] = [];
const PR = (s: string) => { lines.push(s); console.log(s); };
const stats = newStats(); const allViol: Viol[] = [];
const firstBySeed = new Map<number, { cfg: Cfg; ops: Op[]; check: string }>();
const t0 = Date.now();
for (let seed = 1; seed <= SEEDS; seed++) {
  const { cfg, ops } = genSeq(seed);
  const vs: Viol[] = [];
  execute(seed, cfg, ops, stats, vs);
  checkToggles(seed, cfg, ops, stats, vs);
  if (vs.length > 0) { for (const v of vs) allViol.push(v); firstBySeed.set(seed, { cfg, ops, check: vs[0].check }); }
}
const totalViol = Object.values(stats.viol).reduce((a, b) => a + b, 0);
PR(`EarnTranche v6d property model  MUT=${MUT || 'none'}  seeds=${SEEDS}  ops/seq=${NOPS}  (${((Date.now() - t0) / 1000).toFixed(1)}s)`);
PR(`sequences run: ${SEEDS}   ops executed (accepted): ${stats.total}`);
PR(`executed by kind: ${JSON.stringify(stats.executed)}`);
PR(`attempted by kind: ${JSON.stringify(stats.attempted)}`);
PR(`coverage: ${JSON.stringify(Object.fromEntries(Object.entries(stats.cov).sort()))}`);
PR(`max forfeit at one completion: ${stats.forfeitMax} atoms`);
PR(`refusals by kind:code: ${JSON.stringify(Object.fromEntries(Object.entries(stats.refused).sort()))}`);
PR(`max |value change| per op kind and role (uatoms; actor/other bound DUST = 3 atoms + one class share + one PV share): ${JSON.stringify(Object.fromEntries(Object.entries(maxErr).sort().map(([k, v]) => [k, v.toString()])))}`);
PR(`toggle_noop: ${toggleStats.compared} request..cancel pairs compared, ${toggleStats.equal} exactly equal to the counterfactual (${toggleStats.notComparable} pairs not comparable: the toggler requested again inside the window, sized from its wallet, or a state-sized mktJ loss sits in the window); junior toggles whose escrow changed a launch's skip decision (out of toggle_noop_J's scope, by design): ${toggleStats.juniorSkipInfluenced}`);
PR(`CloseBatch moved value to launched tickets ${disclosedClose} times (any amount > 0), max ${disclosedMax} uatoms (v6c: must be <= DUST, check a:close-transfer-to-ticket)`);
PR(`liveness (L): ${liveStats.checks} checks, ${liveStats.open} with an open batch: closed at expiry ${liveStats.closedDirect}, closed after strangers paid / burned every ticket ${liveStats.closedAfterStrangers} (dust burns for 0: ${liveStats.dustBurns}), STUCK ${liveStats.stuck}`);
PR(`violations: ${totalViol} in ${firstBySeed.size} sequences`);
PR(`violations by check: ${JSON.stringify(Object.fromEntries(Object.entries(stats.viol).sort()))}`);
if (totalViol > 0) {
  PR('--- first 15 violations (seed, step, op, check, holder, before -> after) ---');
  for (const v of allViol.slice(0, 15)) PR(`seed=${v.seed} step=${v.step} op=${v.op} check=${v.check} holder=${v.holder} before=${v.before} after=${v.after} ${v.note}`);
  const seen = new Set<string>(); let shown = 0;
  for (const [seed, f] of firstBySeed) {
    if (seen.has(f.check) || shown >= 4 || f.check.startsWith('g:')) continue; seen.add(f.check); shown++;
    const mn = shrink(seed, f.cfg, f.ops, f.check);
    PR(`--- minimal failing sequence for ${f.check} (seed ${seed}, ${mn.filter((o) => !(o.k === 'wait' && o.adv === 0)).length} ops; cfg bps=${f.cfg.bps} minBps=${f.cfg.minBps} pvDelay=${f.cfg.pvDelay} lockup=${f.cfg.lockup} wd=${f.cfg.wd} window=${f.cfg.window}) ---`);
    const tr: string[] = []; execute(seed, f.cfg, mn, null, null, tr); for (const l of tr) if (!l.includes(' wait() -> ')) PR('  ' + l);
  }
}
const outDir = path.join(__dirname, 'out'); fs.mkdirSync(outDir, { recursive: true });
fs.writeFileSync(path.join(outDir, MUT ? `prop-model-v6d-${MUT}.txt` : 'prop-model-v6d.txt'), lines.join('\n') + '\n');
process.exit(totalViol > 0 ? 1 : 0);
