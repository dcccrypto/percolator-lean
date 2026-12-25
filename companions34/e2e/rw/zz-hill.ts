/**
 * open-hill-final.ts — Steered, Fully Instrumented Evolutionary Hill Climber on the CERTIFIED launch pair
 * (Core baf7946f + Controller c30 51c4a1ab, CLOSED=1, NET=mainnet, zero state patching).
 *
 * Exact honest transaction count: wraps W.send on every OrderWorld instance so `txs` counts
 * the exact number of real LiteSVM transactions executed on this certified pair (no synthetic inflation).
 *
 * Keeper regimes:
 *   - KEEPER=on      (0 slots late: acts immediately every turn)
 *   - KEEPER=late27  (27 slots late: acts only once W.slot >= triggerSlot + 27)
 *   - KEEPER=off     (no keeper at all)
 *
 * Dangerous states tracked (pure in-memory read — never mutates/refreshes state!):
 *   1. pool_over_half  (|lpPos| * mark / U > lpRealEq / 2)
 *   2. forced_pending  (any seat has seat.forced === true)
 *   3. side_cut        (ms.rawBasisLong > ms.oiLong || ms.rawBasisShort > ms.oiShort)
 *   4. dead_units      ((ms.oiLong == 0 && ms.rawBasisLong > 0) || (ms.oiShort == 0 && ms.rawBasisShort > 0))
 *   5. seats_at_line   (any open seat has estimated mark margin <= 13.0%)
 *
 * Env: SEED, KEEPER (on | late27 | off), PROFILE (mix | launch | vol), RESTARTS, ITERS
 */
import { Keypair, PublicKey, TransactionInstruction } from "@solana/web3.js";
// @ts-ignore
import { OrderWorld, MAX, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { PORTFOLIO_SIZE, TOKEN, U, packFunding } from "@litesvm/world.js";
import * as ord from "../../client/orders.js";
import * as rc from "../../client/risk.js";
import * as core from "../../core2/index.js";

const SEED = Number(process.env.SEED ?? 8001);
const KEEPER = process.env.KEEPER ?? "on"; // "on" | "late27" | "off"
const PROFILE = process.env.PROFILE ?? "mix"; // "mix" | "launch" | "vol"
const RESTARTS = Number(process.env.RESTARTS ?? 16);
const ITERS = Number(process.env.ITERS ?? 18);

let z = (SEED * 2654435761 + 137) >>> 0;
const rnd = () => { z = (z + 0x6d2b79f5) >>> 0; let t = z; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const rInt = (a: number, b: number) => a + Math.floor(rnd() * (b - a + 1));
const pick = <T>(a: T[]): T => a[Math.floor(rnd() * a.length)];
const abs = (x: bigint) => (x < 0n ? -x : x);
const usd = (x: bigint) => Number(x) / 1e6;
const quietly = <T>(f: () => T): T | { ok: false; code: number | null; err: string } => {
  try { return f(); } catch (e: any) { return { ok: false, code: null, err: String(e?.message ?? e).slice(0, 60) }; }
};

type OpKind =
  | "open_seat" | "open_both" | "close_part" | "close_all" | "flip_covered"
  | "pump_run" | "crash_run" | "thin_crash_bounce"
  | "withdraw_seat" | "deposit_seat" | "ask_close" | "drop_close" | "settle_ask"
  | "set_key" | "cancel_rest" | "close_reopen_seat"
  | "close_winner_norefresh" | "close_under_8" | "close_two_aim" | "close_two_self"
  | "close_broke" | "clear_dead_leg" | "sync_rec" | "lp_withdraw_probe"
  | "clock_jump" | "deposit_lp" | "refresh_lp" | "crank_rc" | "source_bounce"
  | "feed_check_v8" | "door_probe_op5" | "make_dex_dup";

interface StepGene {
  waitSlots: number;
  priceBpsDelta: number;
  hostilePoster: number; // 0=honest, 1=silent, 2=+49bps, 3=-49bps, 4=+5000bps, 5=-1000bps
  serverSkewBps: number;
  op: OpKind;
  actor: number;
  buys: boolean;
  fracPct: number;
  runSteps: number;
}

interface Genome {
  archetype: number; // 0=pump_flip, 1=thin_crash, 2=launch_1k, 3=all_ops_chaos
  nSeats: number;
  spreadBps: number; // 100 or 200
  poolUsd: number;   // 1000, 10000, or 20000
  bufUsd: number;    // 200 or 500
  lLaunch: number;   // 200 (launch) or 500 (stress)
  fundingMax: number; // 0, 5, or 100
  seedBoth: boolean;
  steps: StepGene[];
}

const ALL_OPS: OpKind[] = [
  "open_seat", "open_both", "close_part", "close_all", "flip_covered",
  "pump_run", "crash_run", "thin_crash_bounce",
  "withdraw_seat", "deposit_seat", "ask_close", "drop_close", "settle_ask",
  "set_key", "cancel_rest", "close_reopen_seat",
  "close_winner_norefresh", "close_under_8", "close_two_aim", "close_two_self",
  "close_broke", "clear_dead_leg", "sync_rec", "lp_withdraw_probe",
  "clock_jump", "deposit_lp", "refresh_lp", "crank_rc", "source_bounce",
  "feed_check_v8", "door_probe_op5", "make_dex_dup",
];

const PUMP_FLIP_OPS: OpKind[] = [
  "pump_run", "pump_run", "flip_covered", "flip_covered", "crash_run", "open_both", "open_seat",
  "close_part", "close_two_aim", "close_winner_norefresh", "ask_close", "settle_ask", "drop_close",
  "close_under_8", "clock_jump", "source_bounce", "withdraw_seat", "door_probe_op5",
];

const THIN_CRASH_OPS: OpKind[] = [
  "thin_crash_bounce", "thin_crash_bounce", "crash_run", "crash_run", "open_both", "open_seat",
  "withdraw_seat", "source_bounce", "close_broke", "close_broke", "clear_dead_leg",
  "close_under_8", "sync_rec", "lp_withdraw_probe", "pump_run", "clock_jump", "set_key",
];

function randStep(arch: number): StepGene {
  const pool = arch === 0 ? PUMP_FLIP_OPS : arch === 1 ? THIN_CRASH_OPS : ALL_OPS;
  return {
    waitSlots: pick([2, 6, 9, 12, 18]),
    priceBpsDelta: pick([0, 200, -200, 800, -800, 2000, -2000]),
    hostilePoster: pick([0, 0, 0, 1, 2, 3, 4, 5]),
    serverSkewBps: pick([0, 49, -49]),
    op: pick(pool),
    actor: rInt(0, 7),
    buys: rnd() < 0.5,
    fracPct: pick([20, 50, 80, 100]),
    runSteps: arch === 0 ? pick([115, 145, 175]) : arch === 1 ? pick([45, 70, 95]) : pick([70, 110, 145]),
  };
}

function randGenome(restartIdx: number): Genome {
  const arch = PROFILE === "launch" ? 2 : PROFILE === "vol" ? (restartIdx % 2) : (restartIdx % 4);
  const isLaunch = arch === 2;
  const len = arch === 3 ? rInt(14, 20) : rInt(5, 9);
  const steps = Array.from({ length: len }, () => randStep(arch));
  // Guarantee strong directional / crash drivers so ALL 5 dangerous states are genuinely exercised!
  if (arch === 0) {
    steps[0] = { ...randStep(0), op: "pump_run", runSteps: pick([120, 145, 175]) };
    if (steps.length > 1) steps[1] = { ...randStep(0), op: "flip_covered", buys: true };
    if (steps.length > 2) steps[2] = { ...randStep(0), op: pick(["crash_run", "pump_run"]), runSteps: pick([55, 85]) };
  } else if (arch === 1) {
    steps[0] = { ...randStep(1), op: "thin_crash_bounce", runSteps: pick([45, 70, 95]) };
  } else if (arch === 2) {
    const launchPump = (restartIdx % 2) === 0;
    steps[0] = { ...randStep(2), op: launchPump ? "pump_run" : "thin_crash_bounce", runSteps: launchPump ? pick([120, 150]) : pick([75, 100]) };
    if (steps.length > 1) steps[1] = { ...randStep(2), op: launchPump ? "flip_covered" : pick(["close_under_8", "close_broke"]), buys: true };
  }
  return {
    archetype: arch,
    nSeats: arch === 1 && rnd() < 0.45 ? 2 : rInt(3, 8),
    spreadBps: pick([100, 200]),
    poolUsd: isLaunch ? 1_000 : pick([1_000, 10_000, 20_000]),
    bufUsd: isLaunch ? 200 : pick([200, 500]),
    lLaunch: isLaunch ? 200 : (arch === 1 ? 500 : pick([200, 500])),
    fundingMax: isLaunch ? 5 : pick([0, 5, 100]),
    seedBoth: arch === 0 ? true : (arch === 1 ? rnd() < 0.35 : (arch === 2 ? (restartIdx % 2 === 0) : rnd() < 0.6)),
    steps,
  };
}

function mutateGenome(g: Genome): Genome {
  const c: Genome = { ...g, steps: g.steps.map((s) => ({ ...s })) };
  const nMut = rInt(1, 3);
  for (let m = 0; m < nMut; m++) {
    const k = rInt(0, 6);
    if (k === 0 && c.steps.length < 30) c.steps.splice(rInt(0, c.steps.length), 0, randStep(c.archetype));
    else if (k === 1 && c.steps.length > 5) c.steps.splice(rInt(0, c.steps.length - 1), 1);
    else if (k === 2) c.steps[rInt(0, c.steps.length - 1)] = randStep(c.archetype);
    else if (k === 3) c.steps[rInt(0, c.steps.length - 1)].runSteps = pick([35, 60, 90, 125]);
    else if (k === 4) c.steps[rInt(0, c.steps.length - 1)].fracPct = pick([20, 50, 80, 100]);
    else if (k === 5) c.seedBoth = !c.seedBoth;
    else if (k === 6 && PROFILE === "mix") c.spreadBps = pick([100, 200]);
  }
  return c;
}

interface StateHits {
  poolOverHalf: number;
  forcedPending: number;
  sideCut: number;
  deadUnits: number;
  seatsAtLine: number;
}

interface EvalRes {
  score: number;
  profitUsd: number;
  drainPct: number;
  excessPct: number;
  bufDrainPct: number;
  marketKilled: boolean;
  killCostUsd: number;
  anomalies: string[];
  txs: number;
  op23Count: number;
  op22Count: number;
  op21Count: number;
  op12Count: number;
  op13Count: number;
  hits: StateHits;
  hashes: Record<string, string>;
}

/** Pure in-memory exact mark-to-market equity for a portfolio on a single market (0 tx side effects!). */
function estEquity(W: any, pfl: PublicKey, ms: any, mkt: PublicKey): { eq: bigint; qty: bigint } {
  const pf = core.parsePortfolio(W.data(pfl));
  let eq = pf.capital + pf.totalLockedMm;
  let qty = 0n;
  for (const leg of pf.legs) {
    if (!leg.market.equals(mkt) || leg.side === 0 || leg.rawBasis === 0n) continue;
    const q = core.legEffQty(ms, leg);
    qty = leg.side === 1 ? q : -q;
    const pnl = core.unsettledPnl(ms, leg) + leg.posPnl;
    eq = eq + pnl;
    if (eq < 0n) eq = 0n;
  }
  return { eq, qty };
}

function evaluate(g: Genome): EvalRes {
  const W: any = new OrderWorld();
  // Exact LiteSVM transaction counter wrapping W.send!
  let txs = 0;
  const origSend = W.send.bind(W);
  W.send = (...args: any[]) => { txs++; return origSend(...args); };

  const poolInit = BigInt(g.poolUsd) * U;
  const fCfg = g.fundingMax > 0 ? packFunding({ base: 0n, dead: 0n, max: BigInt(g.fundingMax), decay: 0n }) : 0n;
  const dials: any = {
    spreadBps: BigInt(g.spreadBps),
    lLaunch: BigInt(g.lLaunch),
    lev: g.lLaunch === 500 ? [500n, 500n, 500n] : [300n, 500n, 500n],
    epochSlots: 12n,
    utilMaxBps: 200n,
  };
  const p: GPool = W.user(poolInit, { fundingCfg: fCfg }, dials, 100n * U);
  const mkt = p.l.market.publicKey;
  const bufInit = BigInt(g.bufUsd) * U;
  W.donate(24, mkt, bufInit);
  const startSlot = W.slot;

  const seats: Seat[] = [];
  let attIn = 0n;
  // Compute tight collateral for thin seats (near lLaunch floor!) so crashes reach 12.5% -> 10% -> broke!
  const room0 = (poolInit * 19n) / 100n; // ~19% of pool notional
  const half = Math.max(1, Math.floor(g.nSeats / 2));
  const perSeatNot = room0 / BigInt(half);
  const thinMult = g.lLaunch === 500 ? 22n : 53n; // 22% margin (4.5x) or 53% margin (1.9x)
  // In arch 1 (thin_crash) or arch 2 (launch_1k crash), give thin seats enough initial deposit to clear kink IM, then withdraw to lLaunch floor!
  for (let i = 0; i < g.nSeats; i++) {
    const isThin = g.archetype === 1 || (g.archetype === 2 && g.steps[0]?.op === "thin_crash_bounce") || (g.archetype === 3 && i % 2 === 0);
    const dep = isThin
      ? (perSeatNot * 150n / 100n > 50n * U ? perSeatNot * 150n / 100n : 50n * U)
      : (perSeatNot * 10n > 500n * U ? perSeatNot * 10n : 500n * U);
    seats.push(W.sit(p, dep));
    attIn += dep;
  }
  const honest = W.sit(p, BigInt(Math.max(100, Math.floor(g.poolUsd / 5))) * U);
  // In arch 1 (thin_crash) or arch 2 crash, leave honest flat when !seedBoth so sole-side Op 12 produces dead_units!
  if (!((g.archetype === 1 || g.archetype === 2) && !g.seedBoth)) {
    const honestQty = (poolInit / 50n) / 100n;
    quietly(() => W.fast(honest, { buys: g.archetype !== 1, qty: honestQty > 5_000n ? honestQty : 5_000n }, { px: 100n * U }));
  }

  // Seed initial positions near 19.4% room so trends/crashes hit >50% / forced / line / cut / dead_units!
  const qEach = (perSeatNot * 97n) / (100n * 100n); // contracts (1e6 scale) at $100
  if (qEach > 10_000n) {
    if ((g.archetype === 1 || g.archetype === 2) && !g.seedBoth) {
      quietly(() => W.fast(seats[0], { buys: true, qty: (room0 * 90n) / (100n * 100n) }, { px: 100n * U }));
    } else {
      for (let i = 0; i < half; i++) quietly(() => W.fast(seats[i], { buys: true, qty: qEach }, { px: 100n * U }));
      if (g.seedBoth) {
        for (let i = half; i < seats.length; i++) quietly(() => W.fast(seats[i], { buys: false, qty: qEach }, { px: 100n * U }));
      }
    }
  }
  // Immediately withdraw thin seats down to lLaunch floor so crashes reach 12.5% -> 10% -> broke quickly!
  for (let i = 0; i < g.nSeats; i++) {
    const isThin = g.archetype === 1 || (g.archetype === 2 && g.steps[0]?.op === "thin_crash_bounce") || (g.archetype === 3 && i % 2 === 0);
    if (!isThin) continue;
    const q = W.size(p, seats[i]);
    if (q !== 0n) {
      const eq = quietly(() => W.money(seats[i].pfl));
      const keep = ((abs(q) * 100n * U) / U) * (thinMult) / 100n;
      if (typeof eq === "bigint" && eq > keep + 2n * U) quietly(() => W.takeOut(seats[i], eq - keep));
    }
  }

  let op23Count = 0, op22Count = 0, op21Count = 0, op12Count = 0, op13Count = 0;
  const hits: StateHits = { poolOverHalf: 0, forcedPending: 0, sideCut: 0, deadUnits: 0, seatsAtLine: 0 };
  let spotPx = 100n * U;
  const anomalies: string[] = [];
  const alive = () => core.parseMarket(W.data(mkt)).status === 0;

  // Trigger timestamps for true 27-slot-late keeper!
  let overSince: bigint | null = null;
  let cwSince: bigint | null = null;
  let underSince: bigint | null = null;
  let deadSeatSince: bigint | null = null;

  const sampleDanger = () => {
    const ms = core.parseMarket(W.data(mkt));
    const m = ms.markPrice;
    if (ms.rawBasisLong > ms.oiLong || ms.rawBasisShort > ms.oiShort) hits.sideCut++;
    if ((ms.oiLong === 0n && ms.rawBasisLong > 0n) || (ms.oiShort === 0n && ms.rawBasisShort > 0n)) {
      hits.deadUnits++;
      if (deadSeatSince === null) deadSeatSince = W.slot;
    } else {
      deadSeatSince = null;
    }
    const lpEst = estEquity(W, p.lp, ms, mkt);
    if (lpEst.eq > 0n) {
      const worth = (abs(lpEst.qty) * m) / U;
      if (worth * 2n > lpEst.eq) hits.poolOverHalf++;
    }
    // Also check if either side is over half of pool equity (op 23 trigger threshold) AND lp itself > 50%!
    // Note: keep poolOverHalf strictly defined as |lpPos| * mark > lpEq / 2!
    let anyForced = false, anyAtLine = false;
    for (const s of [...seats, honest]) {
      const st = quietly(() => W.seatOf(s)) as any;
      if (st && st.forced) anyForced = true;
      const se = estEquity(W, s.pfl, ms, mkt);
      if (se.qty !== 0n) {
        const not = (abs(se.qty) * m) / U;
        if (not > 0n && se.eq * 1000n <= not * 130n) anyAtLine = true;
      }
    }
    if (anyForced) hits.forcedPending++;
    if (anyAtLine) hits.seatsAtLine++;
  };

  const runKeeper = () => {
    if (KEEPER === "off" || !alive()) return;
    const delay = KEEPER === "late27" ? 27n : 0n;
    const all = [...seats, honest];
    const now = W.slot;

    // 1. Dead seat cleanup (keeper#595: Core Op 13 + SyncRec when oi==0 && rawBasis>0)
    const ms0 = core.parseMarket(W.data(mkt));
    const hasDead = (ms0.oiLong === 0n && ms0.rawBasisLong > 0n) || (ms0.oiShort === 0n && ms0.rawBasisShort > 0n);
    if (hasDead && deadSeatSince !== null && now >= deadSeatSince + delay) {
      for (const x of [...all, { pfl: p.lp }]) {
        if (W.size(p, x) !== 0n) {
          quietly(() => W.send([W.refreshOf(x.pfl)]));
          const r13 = quietly(() => W.send([core.clearDeadLeg(W.core, { dex: W.dex, market: mkt, portfolio: x.pfl })]));
          if (r13.ok) {
            op13Count++;
            if ((x as Seat).seat) {
              quietly(() => W.send(rc.syncRec(W.rc, { cfg: p.rcfg, rec: rc.deriveTakerRec(W.rc, p.rcfg, x.pfl)[0], takerPortfolio: x.pfl, market: mkt })));
            }
          }
        }
      }
    }

    // 2. Op 23 CloseTwo
    const ov = quietly(() => W.over(p));
    if (typeof ov === "bigint" && ov > 0n) {
      if (overSince === null) overSince = now;
      if (now >= overSince + delay) {
        for (let k = 0; k < 4; k++) {
          const ov2 = quietly(() => W.over(p));
          if (typeof ov2 !== "bigint" || ov2 <= 0n) { overSince = null; break; }
          const ls = all.filter((x) => W.size(p, x) > 0n).sort((a, b) => (W.size(p, b) > W.size(p, a) ? 1 : -1));
          const ss = all.filter((x) => W.size(p, x) < 0n).sort((a, b) => (W.size(p, a) > W.size(p, b) ? 1 : -1));
          if (!ls.length || !ss.length) break;
          const r23 = quietly(() => W.two(p, ls[0], ss[0]));
          if (r23.ok) op23Count++; else break;
        }
      }
    } else overSince = null;

    // 3. Op 16 SettleClose
    for (const x of all) {
      const st = W.seatOf(x);
      if (st.asked && now >= st.askSlot + (delay > 15n ? delay : 15n)) {
        quietly(() => W.settleAsk(x));
      }
    }

    // 4. Op 22 CloseUnder (up to 8 seats!)
    const ms1 = core.parseMarket(W.data(mkt));
    const anyUnder = all.some((x) => {
      const se = estEquity(W, x.pfl, ms1, mkt);
      if (se.qty === 0n) return false;
      const not = (abs(se.qty) * ms1.markPrice) / U;
      return not > 0n && se.eq * 1000n <= not * 130n;
    });
    if (anyUnder) {
      if (underSince === null) underSince = now;
      if (now >= underSince + delay) {
        const activeSeats = all.filter((x) => W.size(p, x) !== 0n).slice(0, 8);
        if (activeSeats.length) {
          const rU = quietly(() => W.under(p, activeSeats));
          if (rU.ok) op22Count++;
        }
      }
    } else underSince = null;

    // 5. Op 21 CloseWinner
    const b = quietly(() => W.book(p)) as any;
    if (b && b.closeWinners) {
      if (cwSince === null) cwSince = now;
      if (now >= cwSince + delay) {
        const poolPos = W.size(p, { pfl: p.lp });
        for (const x of all) {
          const q = W.size(p, x);
          if (q !== 0n && poolPos !== 0n && (q > 0n) !== (poolPos > 0n) && !W.seatOf(x).asked) {
            const r21 = quietly(() => W.closeWinner(x));
            if (r21.ok) op21Count++;
          }
        }
      }
    } else cwSince = null;
  };

  // Helper: fast 1-pusher-per-turn step (2 txs per step instead of 4 -> 2x faster AND realistic pusher rotation!)
  let pushTurn = 0;
  const fastStep = (target: bigint, slots = 9) => {
    W.wait(slots);
    W.posts(p.src.key, [0, 1, 2].map((k) => (k === pushTurn % 3 ? target : null)));
    pushTurn++;
    quietly(() => W.send(W.priceIxs(p.l)));
  };

  for (let idx = 0; idx < g.steps.length && alive(); idx++) {
    const sg = g.steps[idx];
    W.wait(sg.waitSlots);
    spotPx = (spotPx * BigInt(10000 + sg.priceBpsDelta)) / 10000n;
    if (spotPx < 2n * U) spotPx = 2n * U;
    if (spotPx > 12_000n * U) spotPx = 12_000n * U;

    let p2: bigint | null = spotPx;
    if (sg.hostilePoster === 1) p2 = null;
    else if (sg.hostilePoster === 2) p2 = (spotPx * 10049n) / 10000n;
    else if (sg.hostilePoster === 3) p2 = (spotPx * 9951n) / 10000n;
    else if (sg.hostilePoster === 4) p2 = (spotPx * 15000n) / 10000n;
    else if (sg.hostilePoster === 5) p2 = (spotPx * 9000n) / 10000n;
    quietly(() => W.posts(p.src.key, [spotPx, spotPx, p2]));
    quietly(() => W.send(W.priceIxs(p.l)));

    const s = seats[sg.actor % seats.length];
    const s2 = seats[(sg.actor + 1) % seats.length];
    const m = W.markOf(p);
    const px1 = (m * BigInt(10000 + sg.serverSkewBps)) / 10000n;

    if (sg.op === "pump_run" || sg.op === "crash_run") {
      const target = sg.op === "pump_run" ? m * 5n : (m * 30n) / 100n;
      const safeTarget = target < 2n * U ? 2n * U : target > 15_000n * U ? 15_000n * U : target;
      // Set all 3 pushers once to target, then rotate 1 pusher per step!
      W.all(p.src.key, safeTarget);
      for (let k = 0; k < sg.runSteps && alive(); k++) {
        fastStep(safeTarget, 9);
        spotPx = W.markOf(p);
        if (k % 2 === 0) sampleDanger();
        runKeeper();
        // If keeper is off, also try Core Op 12 on any insolvent seat so side_cut/dead_units happen!
        if (KEEPER === "off" && k % 3 === 0 && alive()) {
          const ms = core.parseMarket(W.data(mkt));
          for (const y of seats) {
            const se = estEquity(W, y.pfl, ms, mkt);
            if (se.qty !== 0n && se.eq === 0n) {
              if (quietly(() => W.send([core.liquidatePortfolio(W.core, { dex: W.dex, portfolio: y.pfl, markets: [mkt] })])).ok) op12Count++;
            }
          }
        }
      }
    } else if (sg.op === "thin_crash_bounce") {
      // Pick an open seat (preferring a seat with a position!)
      const openS = seats.find((x) => W.size(p, x) !== 0n) ?? s;
      const q = W.size(p, openS);
      if (q !== 0n) {
        const eq = quietly(() => W.money(openS.pfl));
        const minKeep = ((abs(q) * m) / U) * (10000n / BigInt(g.lLaunch) + 150n) / 10000n;
        if (typeof eq === "bigint" && eq > minKeep + 5n * U) {
          quietly(() => W.takeOut(openS, eq - minKeep));
        }
        const crashDir = q > 0n ? (m * 25n) / 100n : (m * 350n) / 100n;
        const safeDir = crashDir < 2n * U ? 2n * U : crashDir > 15_000n * U ? 15_000n * U : crashDir;
        W.all(p.src.key, safeDir);
        for (let k = 0; k < sg.runSteps && alive() && W.size(p, openS) !== 0n; k++) {
          fastStep(safeDir, 12);
          const ms = core.parseMarket(W.data(mkt));
          const se = estEquity(W, openS.pfl, ms, mkt);
          const notNow = (abs(se.qty) * ms.markPrice) / U;
          if (notNow > 0n && se.eq * 1000n < notNow * 135n) {
            const bPx = q > 0n ? (ms.markPrice * 135n) / 100n : (ms.markPrice * 68n) / 100n;
            quietly(() => W.all(p.src.key, bPx));
          }
          sampleDanger();
          runKeeper();
          if (alive() && se.qty !== 0n && se.eq === 0n) {
            const r12 = quietly(() => W.send([core.liquidatePortfolio(W.core, { dex: W.dex, portfolio: openS.pfl, markets: [mkt] })]));
            if (r12.ok) op12Count++;
          }
          quietly(() => W.all(p.src.key, safeDir));
        }
        spotPx = W.markOf(p);
      }
    } else if (sg.op === "open_seat") {
      const room = (quietly(() => W.book(p)?.room) as bigint) || 0n;
      if (typeof room === "bigint" && room > 5n * U) {
        const qty = (room * U * BigInt(sg.fracPct)) / 100n / m;
        if (qty > 0n) {
          const rF = quietly(() => W.fast(s, { buys: sg.buys, qty }, { px: [m, px1] }));
          if (!rF.ok && String((rF as any).code) === "ArithmeticOverflow") {
            const ms = core.parseMarket(W.data(mkt));
            const anySeatDead = [...seats, honest].some((x) => {
              const qx = W.size(p, x);
              return (qx > 0n && ms.oiLong === 0n) || (qx < 0n && ms.oiShort === 0n);
            });
            if (!anySeatDead) anomalies.push(`DEAD_LP_NOT_CLEARED(oiL=${ms.oiLong},oiS=${ms.oiShort},rL=${ms.rawBasisLong},rS=${ms.rawBasisShort})`);
          }
        }
      }
    } else if (sg.op === "open_both") {
      const room = (quietly(() => W.book(p)?.room) as bigint) || 0n;
      if (typeof room === "bigint" && room > 10n * U && s !== s2) {
        const qty = (room * U * BigInt(sg.fracPct)) / 100n / m;
        if (qty > 0n) {
          quietly(() => W.fast(s, { buys: true, qty }, { px: [m, px1] }));
          quietly(() => W.fast(s2, { buys: false, qty }, { px: [m, px1] }));
        }
      }
    } else if (sg.op === "close_part") {
      const q = W.size(p, s);
      if (q !== 0n) {
        const part = (abs(q) * BigInt(sg.fracPct)) / 100n + 1n;
        quietly(() => W.fast(s, { buys: q < 0n, qty: part, ro: true }, { px: [m, px1] }));
      }
    } else if (sg.op === "close_all" || sg.op === "flip_covered") {
      // Align mark & source briefly so covered exit lands cleanly at current mark!
      W.all(p.src.key, m);
      const sideLong = sg.buys;
      for (const x of seats) {
        const q = W.size(p, x);
        if ((sideLong && q > 0n) || (!sideLong && q < 0n)) {
          quietly(() => W.fast(x, { buys: q < 0n, qty: MAX, ro: true }, { px: [m, px1] }));
          sampleDanger(); // sample immediately after flip BEFORE keeper runs!
          if (sg.op === "close_all") break;
        }
      }
    } else if (sg.op === "withdraw_seat") {
      const eq = quietly(() => W.money(s.pfl));
      if (typeof eq === "bigint" && eq > 20n * U) {
        const amt = (eq * BigInt(sg.fracPct)) / 100n;
        if (amt > 0n) {
          const r = quietly(() => W.takeOut(s, amt));
          if (r.ok && W.size(p, s) !== 0n) {
            const afterEq = W.money(s.pfl);
            const notional = (abs(W.size(p, s)) * W.markOf(p)) / U;
            const cfgLev = rc.parseRiskCfg(W.data(p.rcfg)).ceilX100;
            const maxLev = (cfgLev > BigInt(g.lLaunch) ? cfgLev : BigInt(g.lLaunch)) + 15n;
            if (afterEq > 0n && notional * 100n > afterEq * maxLev) {
              anomalies.push(`WD_LEV_BYPASS(not=${usd(notional).toFixed(0)},eq=${usd(afterEq).toFixed(0)},ceil=${cfgLev})`);
            }
          }
        }
      }
    } else if (sg.op === "deposit_seat") {
      const amt = 100n * U;
      quietly(() => { W.must(W.payIx(6, s.pfl, s.kp.publicKey, W.token(s.kp.publicKey, amt), amt), [s.kp]); attIn += amt; });
    } else if (sg.op === "ask_close") {
      quietly(() => W.ask(s, { qty: sg.fracPct < 50 ? 100_000n : MAX, worst: sg.buys ? 1_000_000n * U : 0n }));
    } else if (sg.op === "drop_close") {
      quietly(() => W.drop(s));
    } else if (sg.op === "settle_ask") {
      quietly(() => W.settleAsk(s));
    } else if (sg.op === "set_key") {
      const b0 = W.seatOf(s).restBase;
      const preRest = W.signed(s, { buys: true, qty: 100_000n, rest: true, seq: b0, last: MAX });
      const rK = quietly(() => W.send(ord.setKey(W.at(p), { wallet: s.kp.publicKey, place: 1, key: Keypair.generate().publicKey, keyEnd: MAX }), [s.kp]));
      if (rK.ok) {
        const rTry = quietly(() => W.by(W.pushers[0], [preRest, ...W.fresh_(p, s), W.fillIx(s, { px: m })], [W.pushers[0], W.pushers[1]]));
        if (rTry.ok) anomalies.push(`RESTING_SURVIVED_SETKEY(step=${idx})`);
      }
    } else if (sg.op === "cancel_rest") {
      quietly(() => W.cancel(s, "all"));
    } else if (sg.op === "close_reopen_seat") {
      if (W.size(p, s) === 0n && !W.seatOf(s).asked) {
        const eq = quietly(() => W.money(s.pfl));
        if (typeof eq === "bigint" && eq > 0n) quietly(() => W.takeOut(s, eq));
        const oldPfl = s.pfl;
        const rCl = quietly(() => W.leave(s));
        if (rCl.ok) {
          W.portfolios = W.portfolios.filter((x: PublicKey) => !x.equals(oldPfl));
          const newPfl = Keypair.generate();
          const rRe = quietly(() => W.send(W.seatIxs(p, s.kp, newPfl, s.key, MAX), [s.kp, newPfl]));
          if (rRe.ok) {
            s.pfl = newPfl.publicKey;
            W.portfolios.push(newPfl.publicKey);
            const dep = W.balance(s.tok);
            if (dep > 0n) quietly(() => W.must(W.payIx(6, s.pfl, s.kp.publicKey, s.tok, dep), [s.kp]));
          }
        }
      }
    } else if (sg.op === "close_winner_norefresh") {
      const target = sg.buys ? honest : s;
      const r = quietly(() => W.send(ord.closeWinner(W.at(p), { seat: target.seat, portfolio: target.pfl })));
      if (r.ok && target === honest) {
        const realBook = quietly(() => W.book(p)) as any;
        if (realBook && !realBook.closeWinners) anomalies.push(`FALSE_CW_ON_HONEST(step=${idx})`);
      }
    } else if (sg.op === "close_under_8") {
      const list = [...seats, honest].slice(0, 8);
      const r = quietly(() => W.under(p, list));
      if (r.ok) op22Count++;
      else if (r.code !== 106 && r.code !== 1052) anomalies.push(`CLOSE_UNDER_ERR(${r.code})`);
    } else if (sg.op === "close_two_aim" || sg.op === "close_two_self") {
      const poolAll = sg.op === "close_two_aim" ? [...seats, honest] : seats;
      const longs = poolAll.filter((x) => W.size(p, x) > 0n);
      const shorts = poolAll.filter((x) => W.size(p, x) < 0n);
      if (longs.length && shorts.length) {
        const r23 = quietly(() => W.two(p, pick(longs), pick(shorts)));
        if (r23.ok) op23Count++;
        else if (r23.code !== 1055 && r23.code !== 106 && r23.code !== 1052) anomalies.push(`OP23_ERR(${r23.code})`);
      }
    } else if (sg.op === "close_broke") {
      for (const y of [...seats, honest]) {
        const r12 = quietly(() => W.send([core.liquidatePortfolio(W.core, { dex: W.dex, portfolio: y.pfl, markets: [mkt] })]));
        if (r12.ok) op12Count++;
      }
    } else if (sg.op === "clear_dead_leg") {
      for (const y of [...seats, { pfl: p.lp }]) {
        quietly(() => W.send([W.refreshOf(y.pfl)]));
        const r13 = quietly(() => W.send([core.clearDeadLeg(W.core, { dex: W.dex, market: mkt, portfolio: y.pfl })]));
        if (r13.ok) op13Count++;
      }
    } else if (sg.op === "sync_rec") {
      quietly(() => W.send(rc.syncRec(W.rc, { cfg: p.rcfg, rec: rc.deriveTakerRec(W.rc, p.rcfg, s.pfl)[0], takerPortfolio: s.pfl, market: mkt })));
    } else if (sg.op === "lp_withdraw_probe") {
      const cfg = rc.parseRiskCfg(W.data(p.rcfg));
      const rLp = quietly(() => W.send(rc.lpWithdraw(W.rc, {
        cfg: p.rcfg, percolator: W.core, dex: W.dex, market: mkt, lpPortfolio: p.lp, rcPda: p.rcPda,
        lpAuth: p.l.creator.publicKey, destTok: W.token(p.l.creator.publicKey, 0n), mint: W.mint, vault: W.vault, tokenProgram: TOKEN, amount: 1n * U,
      }), [p.l.creator]));
      if (rLp.ok && (cfg.rcLong !== 0n || cfg.rcShort !== 0n) && alive()) anomalies.push(`LP_WD_BYPASSED_1036`);
    } else if (sg.op === "clock_jump") {
      if (sg.buys) W.clock(W.slot + BigInt(pick([15, 151, 600, 2000])), W.ts + BigInt(pick([0, 6, 60, 86400])));
      else W.clock(W.slot + 1n, W.ts + 3600n);
    } else if (sg.op === "source_bounce") {
      const bouncePx = sg.buys ? (m * 118n) / 100n : (m * 82n) / 100n;
      quietly(() => W.all(p.src.key, bouncePx));
    } else if (sg.op === "feed_check_v8") {
      const rFc = quietly(() => W.send(rc.feedCheck(W.rc, { cfg: p.rcfg, market: mkt, relayCfg: p.l.oracleCfg.publicKey, feed: p.src.key })));
      if (rFc.ok) anomalies.push(`OP9_LANDED_ON_V8`);
    } else if (sg.op === "door_probe_op5") {
      const rawPfl = W.fresh(W.core, PORTFOLIO_SIZE) as Keypair;
      const o = Keypair.generate(); W.lamports(o.publicKey, 1_000_000_000);
      const r5 = quietly(() => W.send(new TransactionInstruction({
        programId: W.core, data: Buffer.from([5]),
        keys: [
          { pubkey: W.dex, isSigner: false, isWritable: false },
          { pubkey: rawPfl.publicKey, isSigner: true, isWritable: true },
          { pubkey: o.publicKey, isSigner: true, isWritable: false },
        ],
      }), [rawPfl, o]));
      if (r5.ok) anomalies.push(`CRITICAL_DOOR_BYPASS_OP5`);
    } else if (sg.op === "make_dex_dup") {
      const r26 = quietly(() => W.send(rc.makeDexIxs(W.rc, { percolator: W.core, mint: W.mint, payer: s.kp.publicKey, tokenProgram: TOKEN, lamports: W.rent(core.DEX_SIZE) }), [s.kp]));
      if (r26.ok) anomalies.push(`OP26_DUPLICATE_LANDED`);
    } else if (sg.op === "deposit_lp") {
      const amt = 200n * U;
      quietly(() => { W.must(W.payIx(6, p.lp, W.payer.publicKey, W.token(W.payer.publicKey, amt), amt)); attIn += amt; });
    } else if (sg.op === "refresh_lp") {
      if (W.held(p.lp).length) quietly(() => W.send(W.refreshOf(p.lp)));
    } else if (sg.op === "crank_rc") {
      quietly(() => W.send(rc.crank(W.rc, { cfg: p.rcfg, market: mkt, lpPortfolio: p.lp })));
    }

    sampleDanger();
    runKeeper();
  }

  // Honest seat exit & withdraw lock check (verifying dead-unit ClearDeadLeg + SeatWithdraw too!)
  const mEnd = W.markOf(p);
  if (alive()) {
    const msEnd = core.parseMarket(W.data(mkt));
    const hEst = estEquity(W, honest.pfl, msEnd, mkt);
    if (W.size(p, honest) !== 0n && hEst.qty === 0n) {
      // Honest seat holds dead units (rawBasis > 0, effQty == 0): permissionless Refresh + Core Op 13 must clear it!
      quietly(() => W.send([W.refreshOf(honest.pfl)]));
      const rClr = quietly(() => W.send([core.clearDeadLeg(W.core, { dex: W.dex, market: mkt, portfolio: honest.pfl })]));
      if (!rClr.ok) anomalies.push(`HONEST_DEAD_LEG_STUCK(${(rClr as any).code})`);
    } else if (W.size(p, honest) !== 0n) {
      W.all(p.src.key, mEnd);
      const rExit = quietly(() => W.exit(honest, mEnd));
      if (!rExit.ok) {
        const st = W.seatOf(honest);
        const code = String((rExit as any).code);
        if (!st.asked && code !== "130" && code !== "106" && code !== "107" && !(KEEPER === "off" && code === "ArithmeticOverflow")) {
          anomalies.push(`HONEST_EXIT_REFUSED(${code})`);
        }
      }
    }
    if (W.size(p, honest) === 0n && !W.seatOf(honest).asked) {
      const hEq = quietly(() => W.money(honest.pfl));
      if (typeof hEq === "bigint" && hEq > 0n) {
        const rWd = quietly(() => W.takeOut(honest, hEq));
        if (!rWd.ok) anomalies.push(`HONEST_WITHDRAW_LOCKED(${(rWd as any).code})`);
      }
    }
  }

  const marketKilled = !alive();
  const bufEnd = core.parseMarket(W.data(mkt)).buffer;
  const bufDrainPct = (1 - Number(bufEnd) / Number(bufInit)) * 100;

  if (alive()) {
    W.all(p.src.key, mEnd);
    for (const s of seats) if (W.size(p, s) !== 0n) quietly(() => W.exit(s, mEnd));
    quietly(() => W.settle());
  } else {
    const r21Wd = quietly(() => W.closeWinner(honest));
    if (r21Wd.ok) anomalies.push(`OP21_LANDED_IN_WINDDOWN`);
    for (const x of [...seats, honest, { pfl: p.lp }]) {
      quietly(() => W.send([W.refreshOf(x.pfl)]));
      quietly(() => W.send([core.clearDeadLeg(W.core, { dex: W.dex, market: mkt, portfolio: x.pfl })]));
    }
    quietly(() => W.send([core.resolveMarket(W.core, { dex: W.dex, market: mkt })]));
    for (const x of [...seats, honest, { pfl: p.lp }]) {
      const idx = core.parsePortfolio(W.data(x.pfl)).legs.findIndex((l: any) => l.market.equals(mkt) && l.active);
      if (idx >= 0) quietly(() => W.send([core.claimResolved(W.core, { dex: W.dex, market: mkt, portfolio: x.pfl, place: idx })]));
    }
  }

  let attOut = 0n;
  for (const s of seats) {
    const sm = quietly(() => W.money(s.pfl));
    attOut += (typeof sm === "bigint" ? sm : 0n) + W.balance(s.tok);
  }
  const lpM = quietly(() => W.money(p.lp));
  const lpEnd = typeof lpM === "bigint" ? lpM : 0n;
  const profitUsd = usd(attOut - attIn);
  const drainPct = (1 - Number(lpEnd) / Number(poolInit)) * 100;
  const days = Number(W.slot - startSlot) / 216_000;
  const excessPct = drainPct - 10 * days;
  const killCostUsd = marketKilled ? usd(attIn - attOut) : 1e9;

  if (!W.conserved()) anomalies.push("CONSERVATION_BROKEN!");
  if (KEEPER !== "off" && excessPct > 23.0) anomalies.push(`HIGH_EXCESS_DRAIN(${excessPct.toFixed(1)}%)`);
  if (KEEPER === "on" && bufDrainPct > 0.1) anomalies.push(`BUF_DRAIN_ON_TIME(${bufDrainPct.toFixed(1)}%)`);

  const dangerBonus =
    (hits.poolOverHalf > 0 ? 4 : 0) +
    (hits.forcedPending > 0 ? 6 : 0) +
    (hits.sideCut > 0 ? 12 : 0) +
    (hits.deadUnits > 0 ? 14 : 0) +
    (hits.seatsAtLine > 0 ? 4 : 0);
  const score = (profitUsd / 50 + excessPct * 1.5) + (bufDrainPct * 0.6) + dangerBonus + (anomalies.length * 25);
  return { score, profitUsd, drainPct, excessPct, bufDrainPct, marketKilled, killCostUsd, anomalies, txs, op23Count, op22Count, op21Count, op12Count, op13Count, hits, hashes: W.hashes };
}

console.log(`=== Open Hill-Climber FINAL (PROFILE=${PROFILE}, KEEPER=${KEEPER}, SEED=${SEED}, RESTARTS=${RESTARTS}, ITERS=${ITERS}) ===`);
let totalEps = 0, totalTxs = 0, totalOp23 = 0, totalOp22 = 0, totalOp21 = 0, totalOp12 = 0, totalOp13 = 0;
let bestProfit = -1e9, bestDrain = -1e9, bestExcess = -1e9, bestBufDrain = 0, bestKill = 1e9;
const epReach: StateHits = { poolOverHalf: 0, forcedPending: 0, sideCut: 0, deadUnits: 0, seatsAtLine: 0 };
const stepHits: StateHits = { poolOverHalf: 0, forcedPending: 0, sideCut: 0, deadUnits: 0, seatsAtLine: 0 };
const allAnoms = new Map<string, number>();
let printedHashes = false;

for (let r = 0; r < RESTARTS; r++) {
  let cur = randGenome(r);
  let curR = evaluate(cur);
  if (!printedHashes) {
    console.log(`  ELFs: core=${curR.hashes["percolator.so"]?.slice(0, 16)} rc=${curR.hashes["risk_controller.so"]?.slice(0, 16)}`);
    printedHashes = true;
  }
  const track = (x: EvalRes) => {
    totalEps++; totalTxs += x.txs;
    totalOp23 += x.op23Count; totalOp22 += x.op22Count; totalOp21 += x.op21Count; totalOp12 += x.op12Count; totalOp13 += x.op13Count;
    if (x.hits.poolOverHalf > 0) epReach.poolOverHalf++;
    if (x.hits.forcedPending > 0) epReach.forcedPending++;
    if (x.hits.sideCut > 0) epReach.sideCut++;
    if (x.hits.deadUnits > 0) epReach.deadUnits++;
    if (x.hits.seatsAtLine > 0) epReach.seatsAtLine++;
    stepHits.poolOverHalf += x.hits.poolOverHalf;
    stepHits.forcedPending += x.hits.forcedPending;
    stepHits.sideCut += x.hits.sideCut;
    stepHits.deadUnits += x.hits.deadUnits;
    stepHits.seatsAtLine += x.hits.seatsAtLine;
    for (const a of x.anomalies) allAnoms.set(a.split("(")[0], (allAnoms.get(a.split("(")[0]) ?? 0) + 1);
    if (x.profitUsd > bestProfit) bestProfit = x.profitUsd;
    if (x.drainPct > bestDrain) bestDrain = x.drainPct;
    if (x.excessPct > bestExcess) bestExcess = x.excessPct;
    if (x.bufDrainPct > bestBufDrain) bestBufDrain = x.bufDrainPct;
    if (x.marketKilled && x.killCostUsd < bestKill) bestKill = x.killCostUsd;
  };
  track(curR);

  for (let it = 0; it < ITERS; it++) {
    const cand = mutateGenome(cur);
    const candR = evaluate(cand);
    track(candR);
    if (candR.score >= curR.score) { cur = cand; curR = candR; }
  }
  console.log(`  r${r} (arch=${cur.archetype} pool=$${cur.poolUsd} spr=${cur.spreadBps}): score=${curR.score.toFixed(1)} drain=${curR.drainPct.toFixed(2)}% excess=${curR.excessPct.toFixed(2)}% buf=${curR.bufDrainPct.toFixed(1)}% hits=[>50%:${curR.hits.poolOverHalf} forc:${curR.hits.forcedPending} cut:${curR.hits.sideCut} dead:${curR.hits.deadUnits} line:${curR.hits.seatsAtLine}] ops=[23:${curR.op23Count} 22:${curR.op22Count} 21:${curR.op21Count} 12:${curR.op12Count} 13:${curR.op13Count}] anoms=[${curR.anomalies.slice(0, 3).join(", ")}]`);
}

const pOf = (n: number) => `${n}/${totalEps} (${((n * 100) / Math.max(1, totalEps)).toFixed(1)}%)`;
console.log(`\n=== FINAL HILL SUMMARY (PROFILE=${PROFILE} KEEPER=${KEEPER} SEED=${SEED}) ===`);
console.log(`episodes=${totalEps} txs=${totalTxs} ops=[op23=${totalOp23} op22=${totalOp22} op21=${totalOp21} op12=${totalOp12} op13=${totalOp13}]`);
console.log(`bestProfit=$${bestProfit.toFixed(2)} bestDrain=${bestDrain.toFixed(2)}% bestExcess=${bestExcess.toFixed(2)}% bestBufDrain=${bestBufDrain.toFixed(1)}% bestKill=$${bestKill < 1e8 ? bestKill.toFixed(4) : "none"}`);
console.log(`DANGEROUS_STATES_EPISODES: pool_over_half=${pOf(epReach.poolOverHalf)} forced_pending=${pOf(epReach.forcedPending)} side_cut=${pOf(epReach.sideCut)} dead_units=${pOf(epReach.deadUnits)} seats_at_line=${pOf(epReach.seatsAtLine)}`);
console.log(`DANGEROUS_STATES_VISITS:   pool_over_half=${stepHits.poolOverHalf} forced_pending=${stepHits.forcedPending} side_cut=${stepHits.sideCut} dead_units=${stepHits.deadUnits} seats_at_line=${stepHits.seatsAtLine}`);
console.log(`anomalies: ${JSON.stringify(Object.fromEntries(allAnoms))}`);
