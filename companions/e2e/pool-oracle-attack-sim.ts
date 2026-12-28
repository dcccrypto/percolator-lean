/**
 * Quantitative Attack Cost/Profit Analysis + Honest Latency Cost Simulation (Calm vs Wild Minutes)
 * for Companions.PoolOracle vs today's off-chain 3s price robots (oracle-keeper/src/lean/price).
 */

// =========================================================================
// PART 1: Attack Cost vs Profit Table at Our Market Sizes
// =========================================================================
// Our actual market tiers (from launch-pools.json, room.ts, price-dead-1227):
//   - Small user token:  D = $100k counted depth, f = 25 bp, on-chain cap = $110/side (off-chain w/ $500k vol = $360)
//   - Mid starter token: D = $500k counted depth, f = 25 bp, on-chain cap = $550/side (off-chain w/ $3M vol = $2,050)
//   - Large starter:     D = $2.0M counted depth, f = 25 bp, on-chain cap = $2,200/side (off-chain w/ $15M vol = $9,700)
//   - Max-cap market:    D = $20M counted depth,  f = 25 bp, on-chain cap = $20,000/side
//   - Low-fee CLMM:      D = $500k counted depth, f = 1 bp,  on-chain cap = $22/side  (off-chain w/ $3M vol = $1,522)

function capOnChain(D: number, feeBp: number): number {
  return Math.min(20_000, Math.floor((11 * Math.min(feeBp, 25) * D) / (25 * 10_000)));
}
function capOffChain(D: number, feeBp: number, vol24h: number): number {
  return Math.min(20_000, Math.floor(0.0011 * Math.min(1, feeBp / 25) * D + 0.0005 * vol24h));
}

// Exact x*y = k swap cost for pushing spot price by fractional `delta` (>0):
// Pool reserves: x = D/(2*P), y = D/2. To push P -> P*(1+delta):
//   y' = (D/2)*sqrt(1+delta), dy_in = (D/2)*(sqrt(1+delta) - 1)
// Round-trip atomic/Jito swap fee (zero arb): 2 * (feeBp/10000) * dy_in (approx f * D * delta / 2)
// Arb loss if held across slot boundary (non-Jito): arbs capture (sqrt(1+delta) - 1)^2 * (D/2) per cycle!
function pushSwapFeeOneSlot(D: number, feeBp: number, delta: number): number {
  const dy = (D / 2) * (Math.sqrt(1 + delta) - 1);
  // Push in + revert out: exact round-trip fee = 2 * f * dy
  return 2 * (feeBp / 10_000) * dy;
}
function pushArbLossOneCycle(D: number, delta: number): number {
  // Classical AMM arbitrageur extraction on a mispriced x*y=k pool: L = (D/2) * (sqrt(1+delta) - 1)^2 / sqrt(1+delta)
  const s = Math.sqrt(1 + delta);
  return (D / 2) * ((s - 1) ** 2) / s;
}

console.log("=== ATTACK COST VS PROFIT AT OUR MARKET SIZES (7-sample median, gap=10 slots, K_need=4) ===");
const tiers = [
  { name: "Small ($100k, 25bp)", D: 100_000, feeBp: 25, vol24h: 500_000 },
  { name: "Mid ($500k, 25bp)", D: 500_000, feeBp: 25, vol24h: 3_000_000 },
  { name: "Large ($2M, 25bp)", D: 2_000_000, feeBp: 25, vol24h: 15_000_000 },
  { name: "Max ($20M, 25bp)", D: 20_000_000, feeBp: 25, vol24h: 80_000_000 },
  { name: "1bp CLMM ($500k, 1bp)", D: 500_000, feeBp: 1, vol24h: 3_000_000 },
];

const JITO_TIP_USD = 2; // conservative $2/bundle tip
for (const t of tiers) {
  const capOn = capOnChain(t.D, t.feeBp);
  const capOff = capOffChain(t.D, t.feeBp, t.vol24h);
  // 4-slot Jito bundle pushing +10% (zero arb, pure swap fees + 4 tips)
  const jito4Cost10 = 4 * (pushSwapFeeOneSlot(t.D, t.feeBp, 0.10) + JITO_TIP_USD);
  const jito4BringOn = capOn * 0.10;
  const jito4BringOff = capOff * 0.10;
  // 1-minute sustained +10% push (150 slots, ~10 arb resets/min + fees; limPrice caps move at +10%)
  const minArbCost10 = 6 * pushSwapFeeOneSlot(t.D, t.feeBp, 0.10) + 6 * pushArbLossOneCycle(t.D, 0.10);
  const minBringOn = capOn * 0.10;
  console.log(
    `${t.name.padEnd(24)} | capOn=$${String(capOn).padStart(5)} (capOff=$${String(capOff).padStart(5)}) | ` +
    `4-slot Jito +10%: cost=$${jito4Cost10.toFixed(1).padStart(7)}, bringOn=$${jito4BringOn.toFixed(1).padStart(6)} (bringOff=$${jito4BringOff.toFixed(1).padStart(6)}) | ` +
    `1-min push +10%: cost=$${minArbCost10.toFixed(0).padStart(7)}, bringOn=$${minBringOn.toFixed(1).padStart(6)}`
  );
}

// =========================================================================
// PART 2: Cranker Cherry-Picking Simulation (Timing Cranks at Local Peaks)
// =========================================================================
function mulberry32(seed: number) {
  let a = seed >>> 0;
  return () => {
    a |= 0; a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}
function randn(rng: () => number): number {
  const u = Math.max(1e-12, rng()), v = rng();
  return Math.sqrt(-2 * Math.log(u)) * Math.cos(2 * Math.PI * v);
}

function median(xs: number[]): number {
  const s = [...xs].sort((a, b) => a - b);
  return s[Math.floor((s.length - 1) / 2)]!;
}
function mean(xs: number[]): number {
  return xs.reduce((a, b) => a + b, 0) / xs.length;
}
function pct(xs: number[], p: number): number {
  const s = [...xs].sort((a, b) => a - b);
  return s[Math.min(s.length - 1, Math.floor(s.length * p))]!;
}

// Simulate 1000 minutes at 1-slot resolution (0.4s/slot = 150 slots/min)
// Compare:
//   - Today's off-chain robot (`index.ts`: 3s poll = every 7.5 slots, 20s mean of >=3 looks over >=8s)
//   - Today's off-chain fast order lane (~3.6s lag = 9 slots)
//   - On-chain PoolOracle:
//       * Config A (fast): 5-sample median, minGap = 8 slots (3.2s), minSpan = 32 slots (12.8s)
//       * Config B (canon): 7-sample median, minGap = 10 slots (4.0s), minSpan = 40 slots (16.0s)
//       * Config C (tight): 7-sample median, minGap = 6 slots (2.4s), minSpan = 30 slots (12.0s)
//   - Cherry-picking cranker: only cranks when price is near local high (when no honest cranker runs!)
//     vs with an honest keeper cranking every minGap slots!
interface Scenario {
  name: string;
  sigmaPerMin: number; // volatility per minute
  jumpProbPerMin: number;
  jumpSize: number; // e.g. 0.08 = 8% jump
  trendPerMin: number;
}

const scenarios: Scenario[] = [
  { name: "Calm (0.5%/min vol)", sigmaPerMin: 0.005, jumpProbPerMin: 0, jumpSize: 0, trendPerMin: 0 },
  { name: "Active (2%/min vol)", sigmaPerMin: 0.02, jumpProbPerMin: 0, jumpSize: 0, trendPerMin: 0 },
  { name: "Wild (5%/min + 8% jumps)", sigmaPerMin: 0.05, jumpProbPerMin: 0.5, jumpSize: 0.08, trendPerMin: 0 },
  { name: "Crash (-15%/min trend + 10% jump)", sigmaPerMin: 0.04, jumpProbPerMin: 0.5, jumpSize: -0.10, trendPerMin: -0.15 },
];

function limitStep(lim: number, raw: number, dt: number): number {
  if (lim === 0) return raw;
  const d = Math.min(dt, 150);
  const room = (lim * d) / 1500;
  if (raw >= lim) return Math.min(raw, lim + room);
  return Math.max(raw, lim - room);
}

function runLatencyAndCherryPick() {
  const SLOTS_PER_MIN = 150; // 400ms/slot
  const TOTAL_SLOTS = 120 * SLOTS_PER_MIN; // 120 minutes per scenario
  const rng = mulberry32(42);

  console.log("\n=== HONEST LATENCY COST: ON-CHAIN POOL ORACLE VS TODAY'S OFF-CHAIN ROBOTS ===");
  const configs = [
    { name: "Off-chain fast lane (~3s)", kind: "off_fast" as const },
    { name: "Off-chain robot (20s mean, 3s poll)", kind: "off_robot" as const },
    { name: "On-chain 5-med (gap 6sl=2.4s)", kind: "on" as const, win: 5, gap: 6 },
    { name: "On-chain 7-med (gap 8sl=3.2s)", kind: "on" as const, win: 7, gap: 8 },
    { name: "On-chain 7-med (gap 10sl=4.0s)", kind: "on" as const, win: 7, gap: 10 },
  ];

  for (const sc of scenarios) {
    // Generate price path (1 slot = 0.4s)
    const px = new Float64Array(TOTAL_SLOTS);
    px[0] = 1.0;
    const sigSlot = sc.sigmaPerMin / Math.sqrt(SLOTS_PER_MIN);
    const driftSlot = sc.trendPerMin / SLOTS_PER_MIN;
    const jumpSlotP = sc.jumpProbPerMin / SLOTS_PER_MIN;
    for (let s = 1; s < TOTAL_SLOTS; s++) {
      let ret = driftSlot + sigSlot * randn(rng);
      if (rng() < jumpSlotP) ret += sc.jumpSize * (sc.jumpSize < 0 ? 1 : (rng() < 0.5 ? 1 : -1));
      px[s] = Math.max(0.01, px[s - 1]! * Math.exp(ret));
    }

    console.log(`\nScenario: ${sc.name}`);
    const rows: Record<string, any> = {};

    for (const cfg of configs) {
      const errRawBps: number[] = [];
      const errLimBps: number[] = [];
      const lagsSec: number[] = [];
      let rawOut = px[0]!, limOut = px[0]!, limSlot = 0;

      if (cfg.kind === "off_fast") {
        // Off-chain fast lane: 6 slots (2.4s) + ~1.5 slots RPC = 7.5 slots (~3.0s)
        for (let s = 200; s < TOTAL_SLOTS; s++) {
          const seen = px[s - 8]!;
          rawOut = seen;
          errRawBps.push(Math.abs(rawOut / px[s]! - 1) * 10_000);
          lagsSec.push(8 * 0.4);
        }
        rows[cfg.name] = {
          effLagS: mean(lagsSec).toFixed(1),
          medErrBp: pct(errRawBps, 0.5).toFixed(1),
          p95ErrBp: pct(errRawBps, 0.95).toFixed(1),
          maxErrBp: Math.max(...errRawBps).toFixed(0),
          limP95Bp: "-",
        };
      } else if (cfg.kind === "off_robot") {
        // Off-chain robot: reads every 8 slots (~3.2s), 20s mean (50 slots), pushed with ~1s tx latency (+2 slots)
        const reads: { slot: number; p: number }[] = [];
        for (let s = 0; s < TOTAL_SLOTS; s++) {
          if (s % 8 === 0) {
            reads.push({ slot: s, p: px[Math.max(0, s - 2)]! });
            while (reads.length && s - reads[0]!.slot > 50) reads.shift();
            if (reads.length >= 3) {
              rawOut = mean(reads.map((x) => x.p));
              limOut = limitStep(limOut, rawOut, s - limSlot);
              limSlot = s;
            }
          }
          if (s >= 200) {
            errRawBps.push(Math.abs(rawOut / px[s]! - 1) * 10_000);
            errLimBps.push(Math.abs(limOut / px[s]! - 1) * 10_000);
            // Mean of uniform samples over [s-50, s] + 2 slot rpc + avg 4 slot poll wait = ~31 slots = 12.4s
            lagsSec.push(31 * 0.4);
          }
        }
        rows[cfg.name] = {
          effLagS: mean(lagsSec).toFixed(1),
          medErrBp: pct(errRawBps, 0.5).toFixed(1),
          p95ErrBp: pct(errRawBps, 0.95).toFixed(1),
          maxErrBp: Math.max(...errRawBps).toFixed(0),
          limP95Bp: pct(errLimBps, 0.95).toFixed(1),
        };
      } else {
        // On-chain PoolOracle: honest cranker cranks every `gap` slots (plus 0..2 slot jitter)
        const ring: number[] = [];
        let lastSlot = -1000;
        for (let s = 0; s < TOTAL_SLOTS; s++) {
          if (s - lastSlot >= cfg.gap) {
            ring.push(px[s]!);
            if (ring.length > cfg.win) ring.shift();
            lastSlot = s;
            if (ring.length === cfg.win) {
              rawOut = median(ring);
              limOut = limitStep(limOut, rawOut, s - limSlot);
              limSlot = s;
            }
          }
          if (s >= 200) {
            errRawBps.push(Math.abs(rawOut / px[s]! - 1) * 10_000);
            errLimBps.push(Math.abs(limOut / px[s]! - 1) * 10_000);
            // Effective delay of centered median over `win` samples spaced `gap` slots + avg `gap/2` wait:
            const effSlots = ((cfg.win - 1) / 2) * cfg.gap + cfg.gap / 2;
            lagsSec.push(effSlots * 0.4);
          }
        }
        rows[cfg.name] = {
          effLagS: mean(lagsSec).toFixed(1),
          medErrBp: pct(errRawBps, 0.5).toFixed(1),
          p95ErrBp: pct(errRawBps, 0.95).toFixed(1),
          maxErrBp: Math.max(...errRawBps).toFixed(0),
          limP95Bp: pct(errLimBps, 0.95).toFixed(1),
        };
      }
    }
    console.table(rows);

    // Cherry-picking cranker bias (alone vs with 1 honest cranker):
    // Attacker waits up to `waitMax = 10` extra slots after `minGap=10` to pick the highest price in [10..20] slots!
    const ringCherry: number[] = [];
    let lastC = 0;
    const cherryBiasBps: number[] = [];
    for (let s = 200; s < TOTAL_SLOTS - 25; ) {
      // Attacker picks argmax over [lastC + 10, lastC + 20]
      let bestS = s, bestP = -1;
      for (let t = Math.max(s, lastC + 10); t <= Math.min(TOTAL_SLOTS - 1, Math.max(s, lastC + 10) + 10); t++) {
        if (px[t]! > bestP) { bestP = px[t]!; bestS = t; }
      }
      ringCherry.push(bestP);
      if (ringCherry.length > 7) ringCherry.shift();
      lastC = bestS;
      s = bestS + 10;
      if (ringCherry.length === 7) {
        const medC = median(ringCherry);
        const trueWinMean = mean(Array.from({ length: 60 }, (_, k) => px[Math.max(0, bestS - k)]!));
        cherryBiasBps.push((medC / trueWinMean - 1) * 10_000);
      }
    }
    console.log(
      `  Cherry-picking cranker alone (0 honest keepers, +10sl lookahead window): ` +
      `median bias = +${pct(cherryBiasBps, 0.5).toFixed(1)} bp, p95 bias = +${pct(cherryBiasBps, 0.95).toFixed(1)} bp`
    );
  }
}

runLatencyAndCherryPick();
