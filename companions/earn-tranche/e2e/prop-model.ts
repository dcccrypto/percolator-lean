// prop-model.ts: fast property test of the EarnTranche v5 money rules (exact BigInt model, floors as the program).
// Source of truth: Companions/EarnTranche.lean (handleDeposit/applyDeposit, syncCfg/bumpU, handleRequestExit,
// handleLaunchBatch, handleCompleteExit, handleCancelExit, handleCloseBatch, closeTicket, poolNav/navU) over a
// PercolatorVault model (PV: deposit mint, RequestWithdrawVault snapshot, WithdrawVault min(live,snapshot), queue commit).
// Run:  $TSX e2e/prop-model.ts      env: SEEDS=3000 NOPS=60 MUT=inclass|v4cancel
import * as fs from 'fs';
import * as path from 'path';

const MUT = process.env.MUT || '';
const SEEDS = Number(process.env.SEEDS || 3000);
const NOPS = Number(process.env.NOPS || 60);
const NU = 4;
const DEAD = 1000n, BPSD = 10000n, U64 = 1n << 64n;

class Refuse extends Error { constructor(public code: string) { super(code); } }
const need = (c: boolean, code: string) => { if (!c) throw new Refuse(code); };
const mulDiv = (a: bigint, b: bigint, c: bigint) => { need(c !== 0n, 'DIV0'); const r = a * b / c; need(r < U64, 'OVF'); return r; };
const ceilDiv = (a: bigint, b: bigint) => (a + b - 1n) / b;
const min = (a: bigint, b: bigint) => (a < b ? a : b);
const sub = (a: bigint, b: bigint) => { need(a >= b, 'OVF'); return a - b; };

interface Cfg { bps: bigint; minBps: bigint; pvDelay: bigint; lockup: bigint; wd: bigint; window: bigint; }
interface Ticket { no: number; owner: number; cls: number; b: bigint; shares: bigint; c: bigint; v: bigint; }
interface St {
  cfg: Cfg; slot: bigint;
  cap: bigint; T: bigint; R: bigint; lastDep: bigint; P: bigint; E: bigint;      // PV: cap = capital+lockedMm, T totalShares, R tranche receipt, P/E pending + exitCap
  ss: bigint; sj: bigint; sd: bigint; jd: bigint; claim: bigint; hw: bigint; tkt: bigint;
  batchActive: boolean; launchSeq: number; unlock: bigint; eligible: number; ticketSeq: number;
  ys: bigint[]; yj: bigint[]; tickets: Ticket[];
}
const snapOn = (s: St) => s.cfg.pvDelay > 0n;

function mkState(cfg: Cfg): St {
  return { cfg, slot: 100n, cap: 0n, T: 0n, R: 0n, lastDep: 0n, P: 0n, E: 0n, ss: 0n, sj: 0n, sd: 0n, jd: 0n, claim: 0n, hw: 0n, tkt: 0n,
    batchActive: false, launchSeq: 0, unlock: 0n, eligible: 0, ticketSeq: 0,
    ys: Array(NU).fill(0n), yj: Array(NU).fill(0n), tickets: [] };
}

// ---- tranche model ----
// poolNav / navU: floor((R - B) * cap / T), 0 before the receipt exists. MUT=inclass: B ignored (tickets' PV shares counted in NAV).
function navOf(s: St): bigint {
  if (s.R === 0n || s.T === 0n) return 0n;
  const B = MUT === 'inclass' ? 0n : s.tkt;
  need(B <= s.R, '1014');
  return mulDiv(s.R - B, s.cap, s.T);
}
function bumpU(gain: bigint, hw: bigint, claim: bigint, bps: bigint, ss: bigint, sd: bigint): bigint {
  if (ss <= sd) return 0n;
  if (hw === 0n || gain === 0n) return 0n;
  const cf = mulDiv(claim, ss - sd, ss);
  const pr = mulDiv(gain, cf, hw);
  return mulDiv(pr, bps, BPSD);
}
function syncCfg(s: St): bigint {
  const nav = navOf(s);
  const gain = nav > s.hw ? nav - s.hw : 0n;
  const bump = bumpU(gain, s.hw, s.claim, s.cfg.bps, s.ss, s.sd);
  s.claim += bump; need(s.claim < U64, 'OVF');
  s.hw = nav > s.hw ? nav : s.hw;
  return bump;
}
// applyDeposit (after syncCfg navPre): returns minted class shares
function applyDeposit(s: St, cls: number, navPre: bigint, navPost: bigint, aEff: bigint, v4cancel?: Ticket): bigint {
  const claim = s.claim;
  need(navPre >= claim, '1006');
  s.hw += aEff;
  if (v4cancel) { // MUT=v4cancel: the v4 rule, the ticket's original shares re-minted 1:1 (senior: its original claim back)
    if (cls === 0) { s.ss += v4cancel.shares; s.claim += v4cancel.c; } else s.sj += v4cancel.shares;
    return v4cancel.shares;
  }
  if (cls === 0) {
    let m: bigint, newTot: bigint;
    if (s.ss === 0n) { need(claim === 0n && aEff > DEAD, '1008'); m = aEff - DEAD; newTot = aEff; }
    else { need(claim > 0n, '1008'); m = mulDiv(aEff, s.ss, claim); newTot = s.ss + m; }
    need(m > 0n, '1008');
    if (s.ss === 0n) s.sd = newTot - m;
    s.ss = newTot;
    const claim2 = claim + aEff; s.claim = claim2;
    const vj = sub(navPost, claim2);
    need(vj >= ceilDiv(claim2 * s.cfg.minBps, BPSD), '1007');
    return m;
  } else {
    const vj = navPre - claim;
    let m: bigint, newTot: bigint;
    if (s.sj === 0n) { need(aEff > DEAD, '1008'); m = aEff - DEAD; newTot = vj + aEff; }
    else { need(vj > 0n, '1008'); m = mulDiv(aEff, s.sj, vj); newTot = s.sj + m; }
    need(m > 0n, '1008');
    if (s.sj === 0n) s.jd = newTot - m;
    s.sj = newTot;
    return m;
  }
}
// PV deposit mint (pvMintSharesNat / handleDepositVault): returns minted shares, updates cap/T
function pvDeposit(s: St, amount: bigint, toTranche: boolean): bigint {
  let m: bigint;
  if (s.T === 0n) { need(amount > DEAD, 'PV'); m = amount - DEAD; s.T = s.cap + amount; s.cap += amount; }
  else { need(s.cap > 0n, 'PV'); m = mulDiv(amount, s.T, s.cap); need(m > 0n, 'PV'); s.T += m; s.cap += amount; }
  need(s.cap < U64 && s.T < U64, 'OVF');
  if (toTranche) { s.R += m; s.lastDep = s.slot; }
  return m;
}

type OpK = 'dep' | 'req' | 'cancel' | 'launch' | 'complete' | 'close' | 'mkt' | 'sync' | 'odep';
interface Op { k: OpK; u: number; cls: number; amt: bigint; frac: number; ti: number; r: number; adv: number; stranger: boolean; }
const opStr = (o: Op) => {
  switch (o.k) {
    case 'dep': return `deposit(u${o.u},${o.cls ? 'J' : 'S'},${o.amt})`;
    case 'odep': return `outsiderDeposit(${o.amt})`;
    case 'req': return `request(u${o.u},${o.cls ? 'J' : 'S'},${o.frac}bps)`;
    case 'cancel': return `cancel(ticket#${o.ti})`;
    case 'complete': return `complete(ticket#${o.ti},${o.frac ? 'part ' + o.frac + 'bps' : 'full'}${o.stranger ? ',stranger u' + o.u : ''})`;
    case 'mkt': return `market(${o.r}bps)`;
    default: return o.k + '()';
  }
};

interface Info { excl: number[]; syncs: boolean; m?: bigint; cls?: number; user?: number; v?: bigint; b?: bigint; shares?: bigint; tktVal?: bigint;
  x?: bigint; paid?: bigint; expected?: bigint; live?: bigint; owner?: number; mkt?: boolean; pre?: St; partial?: boolean; }

function openTicket(s: St, ti: number): Ticket { need(s.tickets.length > 0, 'NOTKT'); return s.tickets[ti % s.tickets.length]; }
function closeTicket(s: St, t: Ticket) {
  s.tkt -= t.b; // t.b == 0 here
  s.tickets = s.tickets.filter(x => x !== t);
  if (s.batchActive && t.no <= s.launchSeq) s.eligible -= 1;
}

// Applies op to s (mutating); throws Refuse. Returns Info.
function applyOp(s: St, o: Op): Info {
  s.slot += BigInt(o.adv);
  switch (o.k) {
    case 'odep': { pvDeposit(s, o.amt, false); return { excl: [], syncs: false }; }
    case 'mkt': {
      need(s.T > 0n, 'NOPV');
      const rb = BigInt(o.r);
      let cap2 = s.cap * (BPSD + rb) / BPSD;
      need(cap2 > 0n && cap2 < U64, 'NOPV'); need(cap2 >= 10000n || rb > 0n, 'NOPV');
      s.cap = cap2; return { excl: [], syncs: false, mkt: true };
    }
    case 'sync': { syncCfg(s); return { excl: [], syncs: true }; }
    case 'dep': {
      need(o.amt > 0n, '1005');
      if (s.batchActive) need(s.slot + s.cfg.lockup < s.unlock, '1100');
      const navPre = navOf(s); syncCfg(s);
      pvDeposit(s, o.amt, true); // PV pulls `amount`, the receipt gets the shares
      const navPost = navOf(s);
      need(navPost > navPre, '1015');
      const aEff = navPost - navPre;
      need(aEff <= o.amt, '1015');
      const m = applyDeposit(s, o.cls, navPre, navPost, aEff);
      if (o.cls === 0) s.ys[o.u] += m; else s.yj[o.u] += m;
      return { excl: [o.u], syncs: true, user: o.u, cls: o.cls, m };
    }
    case 'req': {
      const have = o.cls === 0 ? s.ys[o.u] : s.yj[o.u];
      const shares = have * BigInt(o.frac) / BPSD;
      need(shares > 0n, '1005');
      const navPre = navOf(s); syncCfg(s);
      const claim1 = s.claim;
      const vs = min(navPre, claim1), vjv = navPre - vs;
      const sx = o.cls === 0 ? s.ss : s.sj, vx = o.cls === 0 ? vs : vjv;
      need(shares < sx, '1005');
      const v = mulDiv(shares, vx, sx);
      need(v > 0n, '1016');
      need(s.cap > 0n && s.T > 0n, '1003');
      const b = mulDiv(v, s.T, s.cap);
      need(b > 0n, '1016');
      const tkt2 = s.tkt + b;
      need(tkt2 < s.R, '1017');
      let c = 0n;
      if (o.cls === 0) { c = mulDiv(shares, claim1, s.ss); s.claim = claim1 - c; s.ss -= shares; s.ys[o.u] -= shares; }
      else { s.sj -= shares; s.yj[o.u] -= shares; }
      s.tkt = tkt2;
      const navPost = navOf(s);
      need(navPost <= navPre && navPre - navPost <= v, '1015');
      s.hw = sub(s.hw, navPre - navPost);
      if (o.cls === 1) {
        const c2 = s.claim;
        const vjPost = navPost - min(navPost, c2);
        need(vjPost >= ceilDiv(c2 * s.cfg.minBps, BPSD), '1007');
      }
      s.ticketSeq += 1;
      s.tickets.push({ no: s.ticketSeq, owner: o.u, cls: o.cls, b, shares, c, v });
      return { excl: [o.u], syncs: true, v, b, shares, cls: o.cls, user: o.u };
    }
    case 'cancel': {
      const t = openTicket(s, o.ti);
      if (s.batchActive) need(t.no > s.launchSeq, '1108');
      const navPre = navOf(s); syncCfg(s);
      const b = t.b;
      const tktVal = b * s.cap / s.T;
      s.tkt -= b; t.b = 0n;
      const navPost = navOf(s);
      need(navPost > navPre, '1015');
      const m = applyDeposit(s, t.cls, navPre, navPost, navPost - navPre, MUT === 'v4cancel' ? t : undefined);
      if (t.cls === 0) s.ys[t.owner] += m; else s.yj[t.owner] += m;
      closeTicket(s, t);
      return { excl: [t.owner], syncs: true, m, cls: t.cls, user: t.owner, tktVal, b };
    }
    case 'launch': {
      need(!s.batchActive, '1010');
      need(s.tickets.length > 0, '1105');
      need(s.R >= 2n, '1017');
      need(s.tkt > 0n, '1105');
      const reqSh = s.tkt < s.R ? s.tkt : s.R - 1n;
      need(s.P === 0n, 'PVPEND');
      const d = s.cfg.pvDelay > s.cfg.wd ? s.cfg.pvDelay : s.cfg.wd;
      const u1 = s.slot + d, u2 = s.lastDep + s.cfg.lockup, u3 = s.lastDep + 1n;
      const unlock = [u1, u2, u3].reduce((a, b) => (a > b ? a : b));
      s.E = s.cap === 0n ? 0n : mulDiv(reqSh, s.cap, s.T); s.P = reqSh;
      s.batchActive = true; s.launchSeq = s.ticketSeq; s.unlock = unlock; s.eligible = s.tickets.length;
      return { excl: [], syncs: false };
    }
    case 'close': {
      need(s.batchActive, '1019');
      need(s.eligible === 0 || s.slot > s.unlock + s.cfg.window, '1104');
      s.P = 0n; s.E = 0n; s.batchActive = false; s.eligible = 0;
      return { excl: [], syncs: false };
    }
    case 'complete': {
      const t = openTicket(s, o.ti);
      need(s.batchActive, '1019');
      need(t.no <= s.launchSeq, '1101');
      need(s.slot >= s.unlock, '1012');
      const b = t.b; need(b > 0n, '1016');
      const maxSh = o.frac > 0 ? b * BigInt(o.frac) / BPSD : 0n;
      const x = maxSh > 0n && maxSh < b ? maxSh : b;
      need(s.cap > 0n && s.T > x, '1003');
      need(s.P > 0n && x <= s.P, '1106');
      const live = mulDiv(x, s.cap, s.T);
      const capLim = snapOn(s) ? mulDiv(x, s.E, s.P) : live;
      const expected = live < capLim ? live : capLim;
      const strangerOk = snapOn(s) && capLim <= live && x === b;
      if (!strangerOk || o.stranger) { if (o.stranger) need(strangerOk, 'SIG'); }
      need(expected > 0n, '1016');
      const navPre = navOf(s);
      // PV WithdrawVault: burn x, pay `expected`, commit the queue
      s.cap -= expected; s.T -= x; s.R -= x;
      if (x >= s.P) { s.P = 0n; s.E = 0n; } else { const used = mulDiv(x, s.E, s.P); s.E -= used; s.P -= x; }
      s.tkt -= x; t.b -= x;
      const navPost = navOf(s);
      need(navPost >= navPre, '1015');
      if (x === b) { s.tkt += 0n; s.tickets = s.tickets.filter(y => y !== t); s.eligible -= 1; }
      return { excl: [t.owner], syncs: false, x, paid: expected, expected, live, owner: t.owner, partial: x < b };
    }
  }
}

// ---- valuation ----
interface Pos { owner: number; live: bigint; pay: bigint | null; unit: bigint; }
function classVals(s: St) { const nav = navOf(s); const sv = min(nav, s.claim); return { nav, sv, jv: nav - sv }; }
function positions(s: St): Map<string, Pos> {
  const m = new Map<string, Pos>();
  const { sv, jv } = classVals(s);
  const us = s.ss > 0n ? ceilDiv(sv, s.ss) : 0n, uj = s.sj > 0n ? ceilDiv(jv, s.sj) : 0n;
  for (let u = 0; u < NU; u++) {
    if (s.ys[u] > 0n) m.set('S' + u, { owner: u, live: s.ys[u] * sv / s.ss, pay: null, unit: us });
    if (s.yj[u] > 0n) m.set('J' + u, { owner: u, live: s.yj[u] * jv / s.sj, pay: null, unit: uj });
  }
  if (s.ss > 0n) m.set('SD', { owner: -1, live: s.sd * sv / s.ss, pay: null, unit: us });
  if (s.sj > 0n) m.set('JD', { owner: -1, live: s.jd * jv / s.sj, pay: null, unit: uj });
  for (const t of s.tickets) {
    if (t.b === 0n || s.T === 0n) continue;
    const live = t.b * s.cap / s.T;
    const queued = s.batchActive && t.no <= s.launchSeq && s.P > 0n;
    const pay = queued ? (snapOn(s) ? min(live, t.b * s.E / s.P) : live) : null;
    m.set('T' + t.no, { owner: t.owner, live, pay, unit: ceilDiv(s.cap, s.T) });
  }
  return m;
}
const syncedClone = (s: St) => { const c = structuredClone(s); syncCfg(c); return c; };

// ---- checks ----
interface Viol { seed: number; step: number; op: string; check: string; holder: string; before: string; after: string; note: string; }
const DUST = 3n;
let strictCancel = 0;
function runChecks(pre: St, post: St, o: Op, info: Info, out: (check: string, holder: string, b: any, a: any, note?: string) => void) {
  const base = info.syncs ? syncedClone(pre) : pre;
  const before = positions(base), after = positions(post);
  const excl = new Set(info.excl);
  const nonMarket = o.k !== 'mkt';
  const nPos = after.size;
  let dustHits = 0;

  // (a) non-market ops: non-actors never lose, gain only rounding dust (a sync with a crystallised bump is checked in (e))
  if (nonMarket) {
    const forfeit = o.k === 'complete' ? info.live! - info.paid! : 0n;
    let gains = 0n;
    for (const [k, b] of before) {
      if (excl.has(b.owner)) continue;
      const a = after.get(k);
      if (!a) { out('a:vanished', k, b.live, 'absent'); continue; }
      const d = a.live - b.live;
      if (d < 0n) out('a:decrease', k, b.live, a.live, `delta ${d}`);
      if (d > DUST) dustHits++;
      if (d > 0n) gains += d;
      if (forfeit === 0n && d > DUST + a.unit) out('a:gain>dust', k, b.live, a.live, `delta ${d}, dust bound ${DUST + a.unit}`);
      if (b.pay !== null && a.pay !== null) {
        const dp = a.pay - b.pay;
        if (dp < 0n) out('a:pay-decrease', k, b.pay, a.pay, `delta ${dp}`);
        if (forfeit === 0n && dp > DUST + a.unit) out('a:pay-gain>dust', k, b.pay, a.pay, `delta ${dp}`);
      }
    }
    if (forfeit > 0n && gains > forfeit + BigInt(nPos) + DUST) out('a:gains>forfeit', 'all', forfeit, gains, 'non-owner gains exceed the PV snapshot forfeit');
  }

  // (b) the actor
  const cv = classVals(post);
  const classShareVal = (cls: number, m: bigint) => cls === 0 ? m * cv.sv / post.ss : m * cv.jv / post.sj;
  const classUnit = (cls: number) => cls === 0 ? ceilDiv(cv.sv, post.ss) : ceilDiv(cv.jv, post.sj);
  if (o.k === 'dep') {
    const val = classShareVal(info.cls!, info.m!);
    if (val > o.amt) out('b:deposit-value>amount', 'u' + o.u, o.amt, val);
  } else if (o.k === 'req') {
    const t = post.tickets[post.tickets.length - 1];
    const tv = t.b * post.cap / post.T;
    const b4 = syncedClone(pre); const cvb = classVals(b4);
    const clsVal = info.cls === 0 ? info.shares! * cvb.sv / b4.ss : info.shares! * cvb.jv / b4.sj;
    const pvUnit = ceilDiv(post.cap, post.T);
    if (tv > clsVal) out('b:request-ticket>class-value', 'u' + o.u, clsVal, tv);
    if (tv < clsVal - (pvUnit + 2n)) out('b:request-ticket<class-value-1pv', 'u' + o.u, clsVal, tv, `one PV share ${pvUnit}`);
  } else if (o.k === 'complete') {
    const x = info.x!;
    const live = x * pre.cap / pre.T;
    const exp = snapOn(pre) ? min(live, x * pre.E / pre.P) : live;
    if (info.paid !== exp) out('b:complete-paid!=pv-formula', 'ticket', exp, info.paid);
  } else if (o.k === 'cancel') {
    const val = classShareVal(info.cls!, info.m!);
    const unit = classUnit(info.cls!);
    // floor(a+b) vs floor(a)+floor(b): the pool NAV credit navPost-navPre can exceed floor(b*cap/T) by 1 atom, so the strict
    // bound is ticket value + 1; strict excesses (exactly +1) are counted separately and reported.
    if (val > info.tktVal! + 1n) out('b:cancel-value>ticket+1', 'u' + info.user, info.tktVal, val);
    else if (val > info.tktVal!) strictCancel++;
    if (val < info.tktVal! - (unit + 2n)) out('b:cancel-value<ticket-1share', 'u' + info.user, info.tktVal, val, `one class share ${unit}`);
  }

  // (c) market moves
  if (info.mkt) {
    for (const [k, a] of after) if (k[0] === 'T') {
      const t = post.tickets.find(y => 'T' + y.no === k)!;
      const exact = t.b * post.cap / post.T;
      if (a.live !== exact) out('c:ticket-exact', k, exact, a.live);
    }
    const trueNav = post.R > 0n ? (post.R - post.tkt) * post.cap / post.T : 0n;
    if (navOf(post) !== trueNav) out('c:nav-formula', 'pool', trueNav, navOf(post));
    for (const cls of [0, 1]) {
      let sum = 0n, cnt = 0n;
      for (const [k, a] of after) if (k[0] === (cls ? 'J' : 'S')) { sum += a.live; cnt++; }
      const tot = cls ? cv.jv : cv.sv;
      if (sum > tot || sum < tot - cnt) out('c:waterfall-' + (cls ? 'junior' : 'senior'), 'class', tot, sum, `holders+dead ${cnt}`);
    }
  }

  // (d) conservation
  {
    let sum = 0n; for (const [, a] of after) sum += a.live;
    const tot = post.R > 0n && post.T > 0n ? post.R * post.cap / post.T : 0n;
    if (sum > tot) out('d:conservation-over', 'all', tot, sum, 'positions exceed floor(R*cap/T)');
    if (sum < tot - BigInt(nPos + 4)) out('d:conservation-under', 'all', tot, sum, `slack ${nPos + 4}`);
  }

  // (f) accounting invariants
  invariants(post, out);
  return dustHits;
}
function invariants(s: St, out: (check: string, holder: string, b: any, a: any, note?: string) => void) {
  const sy = s.ys.reduce((a, b) => a + b, 0n), sj = s.yj.reduce((a, b) => a + b, 0n);
  if (s.ss !== sy + s.sd && !(s.ss === 0n && sy === 0n)) out('f:senior-shares', 'class', s.ss, sy + s.sd);
  if (s.sj !== sj + s.jd && !(s.sj === 0n && sj === 0n)) out('f:junior-shares', 'class', s.sj, sj + s.jd);
  const tb = s.tickets.reduce((a, t) => a + t.b, 0n);
  if (s.tkt !== tb) out('f:tktPv', 'cfg', s.tkt, tb);
  if (s.R > 0n && s.tkt >= s.R) out('f:tkt<R', 'cfg', s.R, s.tkt);
  if (s.claim > s.hw) out('f:claim<=hw', 'cfg', s.hw, s.claim);
  if (s.batchActive) {
    const el = s.tickets.filter(t => t.no <= s.launchSeq);
    if (s.eligible !== el.length) out('f:eligible', 'cfg', s.eligible, el.length);
    const eb = el.reduce((a, t) => a + t.b, 0n);
    if (s.P !== eb) out('f:queue-pending', 'cfg', s.P, eb, 'PV pending != sum of eligible tickets PV shares');
  } else if (s.P !== 0n) out('f:queue-pending', 'cfg', s.P, 0n, 'pending with no batch');
}
// (e) sync: senior gain == bump == Lean formula, junior pays exactly the bump
function checkE(pre: St, out: (check: string, holder: string, b: any, a: any, note?: string) => void) {
  const c = structuredClone(pre);
  const nav = navOf(c);
  const gain = nav > c.hw ? nav - c.hw : 0n;
  const free = c.ss > c.sd ? c.claim * (c.ss - c.sd) / c.ss : 0n;
  const formula = c.hw === 0n ? 0n : (gain * free / c.hw) * c.cfg.bps / BPSD;
  const v0 = classVals(c);
  const bump = syncCfg(c);
  const v1 = classVals(c);
  if (bump !== formula) out('e:bump!=lean-formula', 'cfg', formula, bump);
  if (v1.sv - v0.sv !== bump) out('e:senior-gain!=bump', 'senior', bump, v1.sv - v0.sv);
  if (v0.jv - v1.jv !== bump) out('e:junior-pays!=bump', 'junior', bump, v0.jv - v1.jv);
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
  const mk = (k: OpK, extra: Partial<Op> = {}): Op => ({ k, u: int(NU), cls: int(2), amt: 0n, frac: 0, ti: int(1000), r: 0, adv: 1 + int(8), stranger: false, ...extra });
  const ops: Op[] = [];
  if (r() < 0.6) ops.push(mk('odep', { amt: amt(5, 9) }));
  ops.push(mk('dep', { u: 0, cls: 1, amt: amt(7, 9) }));
  ops.push(mk('dep', { u: 1, cls: 0, amt: amt(6, 8.5) }));
  ops.push(mk('dep', { u: 2, cls: 1, amt: amt(6, 8.5) }));
  ops.push(mk('dep', { u: 3, cls: 0, amt: amt(5, 8) }));
  while (ops.length < NOPS) {
    const x = r(); let o: Op;
    if (x < 0.20) o = mk('dep', { amt: amt(3.5, 9) });
    else if (x < 0.34) o = mk('req', { frac: 1 + int(10000) * (r() < 0.3 ? 1 : 0.2) | 0 });
    else if (x < 0.41) o = mk('cancel');
    else if (x < 0.50) o = mk('launch');
    else if (x < 0.64) o = mk('complete', { frac: r() < 0.3 ? 1 + int(9999) : 0, stranger: r() < 0.3 });
    else if (x < 0.70) o = mk('close');
    else if (x < 0.84) o = mk('mkt', { r: Math.floor(-3000 + 5000 * r()) });
    else if (x < 0.90) o = mk('sync');
    else o = mk('odep', { amt: amt(4, 9) });
    if (r() < 0.12) o.adv = 40 + int(250);
    ops.push(o);
  }
  return { cfg, ops };
}

interface Stats { attempted: Record<string, number>; executed: Record<string, number>; refused: Record<string, number>; viol: Record<string, number>; cov: Record<string, number>; total: number; dustHits: number; }
const newStats = (): Stats => ({ attempted: {}, executed: {}, refused: {}, viol: {}, cov: {}, total: 0, dustHits: 0 });
const inc = (m: Record<string, number>, k: string) => { m[k] = (m[k] || 0) + 1; };
const jstr = (s: St) => JSON.stringify(s, (_k, v) => typeof v === 'bigint' ? v.toString() : v);

function execute(seed: number, cfg: Cfg, ops: Op[], st: Stats | null, vs: Viol[] | null, trace?: string[]): number {
  let s = mkState(cfg); let nv = 0;
  for (let i = 0; i < ops.length; i++) {
    const o = ops[i];
    if (st) inc(st.attempted, o.k);
    const snapshot = jstr(s);
    const pre = structuredClone(s); const work = structuredClone(s);
    let info: Info;
    try { info = applyOp(work, o); }
    catch (e) {
      if (!(e instanceof Refuse)) throw e;
      if (st) inc(st.refused, `${o.k}:${e.message}`);
      if (jstr(s) !== snapshot) throw new Error('model bug: state mutated by a refused op');
      // slot still advances (clock), nothing else
      s.slot += BigInt(o.adv);
      // unexpected refusals of requires that the Lean proves unreachable
      if ((o.k === 'req' || o.k === 'complete') && e.message === '1015' && vs) {
        nv++; if (st) inc(st.viol, 'x:proven-require-tripped'); vs.push({ seed, step: i, op: opStr(o), check: 'x:proven-require-tripped', holder: 'n/a', before: '-', after: '-', note: `${o.k} refused 1015 (navMismatch) on a path the Lean proves monotone` });
      }
      if (trace) trace.push(`#${i} ${opStr(o)} -> REFUSED ${e.message}`);
      continue;
    }
    if (st) {
      inc(st.executed, o.k); st.total++;
      if (o.k === 'complete') { inc(st.cov, info.partial ? 'complete-partial' : 'complete-full'); if (info.live! > info.paid!) inc(st.cov, 'complete-with-snapshot-forfeit'); if (o.stranger) inc(st.cov, 'complete-by-stranger'); }
      if (o.k === 'req') inc(st.cov, info.cls ? 'request-junior' : 'request-senior');
      if (o.k === 'cancel') inc(st.cov, info.cls ? 'cancel-junior' : 'cancel-senior');
      if (work.claim > 0n && navOf(work) < work.claim) inc(st.cov, 'steps-impaired(nav<C)');
      if (work.batchActive && work.tickets.some(x => x.no > work.launchSeq)) inc(st.cov, 'steps-with-late-ticket-in-open-batch');
      if (work.tickets.length >= 2) inc(st.cov, 'steps-with>=2-open-tickets');
      if (info.syncs && navOf(pre) > pre.hw) inc(st.cov, 'syncing-ops-with-bump(nav>hw)');
    }
    // pre-state for checks must carry the slot advance too
    pre.slot += BigInt(o.adv);
    const local: Viol[] = [];
    const out = (check: string, holder: string, b: any, a: any, note = '') => local.push({ seed, step: i, op: opStr(o), check, holder, before: String(b), after: String(a), note });
    try {
      if (info.syncs) checkE(pre, out);
      const d = runChecks(pre, work, o, info, out);
      if (st) st.dustHits += d;
    } catch (e) {
      if (e instanceof Refuse) out('x:model-eval-refusal', 'n/a', '-', '-', e.message); else throw e;
    }
    for (const v of local) { nv++; if (st) inc(st.viol, v.check); if (vs) vs.push(v); }
    if (trace) trace.push(`#${i} ${opStr(o)} -> ok${local.length ? ' VIOLATION ' + local.map(v => v.check + '[' + v.holder + ' ' + v.before + '->' + v.after + ']').join(' ') : ''}  nav=${navOf(work)} C=${work.claim} hw=${work.hw} R=${work.R} tkt=${work.tkt} cap=${work.cap} T=${work.T}`);
    s = work;
  }
  return nv;
}

function firstCheck(cfg: Cfg, ops: Op[], seed: number): string | null {
  const vs: Viol[] = []; execute(seed, cfg, ops, null, vs); return vs.length ? vs[0].check : null;
}
function shrink(seed: number, cfg: Cfg, ops: Op[], check: string): Op[] {
  const has = (c: Op[]) => { const vs: Viol[] = []; execute(seed, cfg, c, null, vs); return vs.some(v => v.check === check); };
  let cur = ops.slice(); let changed = true;
  while (changed) {
    changed = false;
    for (let i = cur.length - 1; i >= 0; i--) {
      const cand = cur.slice(0, i).concat(cur.slice(i + 1));
      if (has(cand)) { cur = cand; changed = true; }
    }
    // simplify: shrink time gaps
    for (let i = 0; i < cur.length; i++) if (cur[i].adv > 1) { const c2 = cur.slice(); c2[i] = { ...c2[i], adv: 1 }; if (has(c2)) { cur = c2; changed = true; } }
  }
  return cur;
}

// ---- main ----
const lines: string[] = [];
const P = (s: string) => { lines.push(s); console.log(s); };
const stats = newStats(); const allViol: Viol[] = [];
const firstBySeed = new Map<number, { cfg: Cfg; ops: Op[]; check: string }>();
const t0 = Date.now();
for (let seed = 1; seed <= SEEDS; seed++) {
  const { cfg, ops } = genSeq(seed);
  const vs: Viol[] = [];
  const n = execute(seed, cfg, ops, stats, vs);
  if (n > 0) { for (const v of vs) allViol.push(v); firstBySeed.set(seed, { cfg, ops, check: vs[0].check }); }
}
const totalViol = Object.values(stats.viol).reduce((a, b) => a + b, 0);
P(`EarnTranche v5 property model  MUT=${MUT || 'none'}  seeds=${SEEDS}  ops/seq=${NOPS}  (${((Date.now() - t0) / 1000).toFixed(1)}s)`);
P(`sequences run: ${SEEDS}   ops attempted: ${SEEDS * NOPS}   ops executed (accepted): ${stats.total}`);
P(`executed by kind: ${JSON.stringify(stats.executed)}`);
P(`attempted by kind: ${JSON.stringify(stats.attempted)}`);
P(`coverage: ${JSON.stringify(Object.fromEntries(Object.entries(stats.cov).sort()))}`);
P(`refusals by kind:code: ${JSON.stringify(Object.fromEntries(Object.entries(stats.refused).sort()))}`);
P(`refusal total: ${Object.values(stats.refused).reduce((a, b) => a + b, 0)}`);
P(`non-actor gains above the literal 3-atom dust (still within one-share-value bound, informational): ${stats.dustHits}`);
P(`cancel re-minted value exceeded ticket PV value by exactly 1 atom (floor(a+b) vs floor(a)+floor(b) NAV credit; accepted as rounding, strict spec bound would flag these): ${strictCancel}`);
P(`violations: ${totalViol} in ${firstBySeed.size} sequences`);
P(`violations by check: ${JSON.stringify(Object.fromEntries(Object.entries(stats.viol).sort()))}`);
if (totalViol > 0) {
  P('--- first 15 violations (seed, step, op, check, holder, before -> after) ---');
  for (const v of allViol.slice(0, 15)) P(`seed=${v.seed} step=${v.step} op=${v.op} check=${v.check} holder=${v.holder} before=${v.before} after=${v.after} ${v.note}`);
  // minimal failing sequence for the first sequence of each distinct check (max 4)
  const seen = new Set<string>(); let shown = 0;
  for (const [seed, f] of firstBySeed) {
    if (seen.has(f.check) || shown >= 4) continue; seen.add(f.check); shown++;
    const min = shrink(seed, f.cfg, f.ops, f.check);
    P(`--- minimal failing sequence for ${f.check} (seed ${seed}, ${min.length} ops; cfg bps=${f.cfg.bps} minBps=${f.cfg.minBps} pvDelay=${f.cfg.pvDelay} lockup=${f.cfg.lockup} wd=${f.cfg.wd} window=${f.cfg.window}) ---`);
    const tr: string[] = []; execute(seed, f.cfg, min, null, null, tr); for (const l of tr) P('  ' + l);
  }
}
const outDir = path.join(__dirname, 'out'); fs.mkdirSync(outDir, { recursive: true });
fs.writeFileSync(path.join(outDir, MUT ? `prop-model-${MUT}.txt` : 'prop-model.txt'), lines.join('\n') + '\n');
process.exit(totalViol > 0 ? 1 : 0);
