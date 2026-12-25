/**
 * Run (from companions/, npm ci done; UPSTREAM = a checkout of aeyakovenko/percolator-lean at 23576fa56):
 *   CORE_DIR=$UPSTREAM/build CORE_SO=$UPSTREAM/build/percolator.so RECORDS_LEAN=$UPSTREAM/Percolator/Records.lean NET=mainnet sh -c \
 *   'node_modules/.bin/esbuild e2e/litesvm/replay-upstream-457.ts --bundle --platform=node --format=esm --packages=external --outfile=e2e/rw/r457.mjs && node e2e/rw/r457.mjs'
 *
 * Issue #457 replay on certified `build/percolator.so` of `aeyakovenko/percolator-lean` main (`23576fa56`).
 *
 * Verifies four scenarios on the real certified sBPF ELF in local LiteSVM:
 *   1. Toly's case: loss > lock -> `lockedMm' == 0`, `capital' == 0`.
 *   2. 1-atom bypass: loss == lock - 1 -> `lockedMm' == 1`, `capital' == 0` (passes `lockedMm' > 0`,
 *      Op 12 refuses with `PErr.positionHealthy` (116), Op 15 takeover fee = 1 atom, next move drains buffer).
 *   3. Control: `lockedMm'` = `floorOf(mm) + 1` (just above 3/5 * mm) stays open, survives next move with
 *      0 buffer loss, pays a real partial-takeover fee, and with cross-market unpaid gains is untakeable
 *      (`Headline 1b` CoveredByGains).
 *   4. Evaluates rule `own = lockedMm' + posPnl' < floorOf(cachedMm')` (with `mayClose`) on cases 1, 2, 3.
 */
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { Keypair, PublicKey } from "@solana/web3.js";
import { World, CORE_DIR, U, MKT, PFL, LEG, num, r, w, le } from "./world.ts";

const EXPECTED_CORE_SIZE = 265_912;
const EXPECTED_CORE_SHA256 = "02ac408ab31285572d2da7a64c628ac7b5432a99470f1c15376c1e3853fc26bf";
const MAX_MOVE_BPS = 75n;
const MAX_U64 = (1n << 64n) - 1n;

const op4 = (W: World, m: PublicKey, o: Keypair, price: bigint) =>
  W.ix(Buffer.concat([Buffer.from([4]), le(price)]), [w(m), r(o.publicKey, true)]);

const op12 = (W: World, pfl: PublicKey) =>
  W.ix([12], [r(W.dex), w(pfl), ...W.marketsOf(pfl).map((m) => w(m))]);

const op15 = (W: World, m: PublicKey, loserPfl: PublicKey, taker: { kp: Keypair; pfl: PublicKey }, asks = MAX_U64) => {
  const theirs = [...W.marketsOf(loserPfl), ...W.marketsOf(taker.pfl)];
  const all = W.markets.filter((x) => theirs.some((y) => y.equals(x)));
  const data = Buffer.concat([Buffer.from([15]), ...all.map((x) => le(x.equals(m) ? asks : 0n))]);
  return W.ix(data, [r(W.dex), w(loserPfl), w(taker.pfl), r(taker.kp.publicKey, true), ...all.map((x) => w(x))]);
};

function legInfo(W: World, pfl: PublicKey, m: PublicKey) {
  const idx = W.leg(pfl, m);
  if (idx < 0) return null;
  const b = W.legs(pfl)[idx];
  return {
    side: num(b, LEG.side),
    rawBasis: num(b, LEG.rawBasis),
    lockedMm: num(b, LEG.lockedMm),
    cachedMm: num(b, LEG.cachedMm),
    posPnl: num(b, LEG.posPnl),
  };
}

function money(W: World, pfl: PublicKey): bigint {
  const b = W.data(pfl);
  return num(b, PFL.capital) + num(b, PFL.totalLockedMm);
}

function pushPrice(W: World, m: PublicKey, o: Keypair, price: bigint) {
  W.wait(2);
  W.must(op4(W, m, o, price), [o]);
}

function drivePrices(W: World, targets: Array<[PublicKey, Keypair, bigint]>) {
  for (let step = 0; step < 500; step++) {
    W.wait(2);
    let done = true;
    for (const [m, o, target] of targets) {
      const old = W.of(m, "markPrice");
      const maxStep = (old * MAX_MOVE_BPS) / 10_000n;
      let next = target;
      if (target < old - maxStep) next = old - maxStep;
      else if (target > old + maxStep) next = old + maxStep;
      if (next !== target) done = false;
      W.must(op4(W, m, o, next), [o]);
    }
    if (done) return;
  }
  throw new Error("drivePrices did not converge");
}

function setupAfterOp12(m1Target: bigint) {
  const W = new World({ ours: false });
  const elfPath = path.join(CORE_DIR, "percolator.so");
  assert.equal(fs.statSync(elfPath).size, EXPECTED_CORE_SIZE, "percolator.so size mismatch");
  assert.equal(W.hashes["percolator.so"], EXPECTED_CORE_SHA256, "percolator.so sha256 mismatch");

  const terms = { im: 1000n, mm: 500n, liqFee: 50n, tradeFee: 0n, maxMove: MAX_MOVE_BPS, maxOi: 1_000_000n * U, maxStaleness: 50n, minMm: 1n, fundingCfg: 0n, maxFront: 5000n };
  const o1 = Keypair.generate(), o2 = Keypair.generate();
  const M1 = W.market(o1.publicKey, terms);
  const M2 = W.market(o2.publicKey, terms);
  W.wait(1);
  W.must(op4(W, M1, o1, 100n * U), [o1]);
  W.must(op4(W, M2, o2, 100n * U), [o2]);
  W.donate(24, M1, 100n * U);
  W.donate(24, M2, 100n * U);

  const Tr = W.owner(60n * U);
  const Cp1 = W.owner(1_000n * U);
  const Cp2 = W.owner(1_000n * U);
  const Taker = W.owner(1_000n * U);

  W.trade(M1, Tr, Cp1, 1n * U, 0n); // notional $100, mm $5, lockedMm = 5_000_000
  W.trade(M2, Tr, Cp2, 2n * U, 0n); // notional $200, mm $10, lockedMm = 10_000_000
  assert.equal(num(W.data(Tr.pfl), PFL.capital), 45n * U);
  assert.equal(legInfo(W, Tr.pfl, M1)!.lockedMm, 5n * U);
  assert.equal(legInfo(W, Tr.pfl, M2)!.lockedMm, 10n * U);

  drivePrices(W, [[M1, o1, m1Target], [M2, o2, 70n * U]]);
  assert.equal(W.of(M1, "markPrice"), m1Target);
  assert.equal(W.of(M2, "markPrice"), 70n * U);

  W.must(op12(W, Tr.pfl));
  assert.equal(legInfo(W, Tr.pfl, M2), null, "M2 leg closed as broke");
  assert.equal(legInfo(W, Tr.pfl, M1)!.rawBasis, 1n * U, "M1 leg stays open");
  assert.equal(num(W.data(Tr.pfl), PFL.capital), 0n, "capital drained to 0");
  assert.equal(W.conserved(), true, "vault conserved");

  return { W, M1, M2, o1, o2, Tr, Cp1, Taker };
}

function oneMaxStepDown(W: World, M1: PublicKey, o1: Keypair): bigint {
  const old = W.of(M1, "markPrice");
  const step = (old * MAX_MOVE_BPS) / 10_000n;
  pushPrice(W, M1, o1, old - step);
  return step;
}

const fmt = (o: Record<string, unknown>) =>
  JSON.stringify(o, (_, v) => (typeof v === "bigint" ? v.toString() : v));

// ---- Case 1: Toly's case (loss > lock -> lockedMm' = 0, capital' = 0) ----
{
  const target = 92_500_000n;
  const { W, M1, Tr, Taker } = setupAfterOp12(target);
  const leg = legInfo(W, Tr.pfl, M1)!;
  const cap = num(W.data(Tr.pfl), PFL.capital);
  const floor = (leg.cachedMm * 3n) / 5n;
  assert.equal(leg.lockedMm, 0n);
  assert.equal(cap, 0n);
  assert.equal(leg.posPnl, 0n);
  assert.equal(leg.cachedMm, 4_625_000n);
  assert.equal(floor, 2_775_000n);

  const repeat12 = W.send(op12(W, Tr.pfl));
  assert.equal(repeat12.ok, false);
  assert.equal(repeat12.code, 116, "PErr.positionHealthy");

  const t0 = money(W, Taker.pfl);
  W.must(op15(W, M1, Tr.pfl, Taker), [Taker.kp]);
  const fee = money(W, Taker.pfl) - t0;
  assert.equal(legInfo(W, Tr.pfl, M1), null);
  assert.equal(fee, 0n);
  assert.equal(W.conserved(), true);

  // Next 1-step max-clamped move (0.75%) -> buffer loss
  const s2 = setupAfterOp12(target);
  const b0 = s2.W.of(s2.M1, "buffer");
  const step = oneMaxStepDown(s2.W, s2.M1, s2.o1);
  s2.W.must(op12(s2.W, s2.Tr.pfl));
  assert.equal(legInfo(s2.W, s2.Tr.pfl, s2.M1), null);
  const bufLoss = b0 - s2.W.of(s2.M1, "buffer");
  assert.equal(step, 693_750n);
  assert.equal(bufLoss, 693_750n);
  assert.equal(s2.W.conserved(), true);

  console.log("CASE1", fmt({
    m1Target: target, lock: leg.lockedMm, unpaid: leg.posPnl, capital: cap,
    mm: leg.cachedMm, floor, ownUnderFloor: leg.lockedMm + leg.posPnl < floor,
    op12RepeatCode: repeat12.code, takeoverFee: fee, nextStep: step, bufLoss,
  }));
}

// ---- Case 2: 1-atom bypass (loss = lock - 1 -> lockedMm' = 1, capital' = 0) ----
{
  const target = 95_000_001n;
  const { W, M1, Tr, Taker } = setupAfterOp12(target);
  const leg = legInfo(W, Tr.pfl, M1)!;
  const cap = num(W.data(Tr.pfl), PFL.capital);
  const floor = (leg.cachedMm * 3n) / 5n;
  assert.equal(leg.lockedMm, 1n);
  assert.equal(cap, 0n);
  assert.equal(leg.posPnl, 0n);
  assert.equal(leg.cachedMm, 4_750_001n);
  assert.equal(floor, 2_850_000n);

  const repeat12 = W.send(op12(W, Tr.pfl));
  assert.equal(repeat12.ok, false);
  assert.equal(repeat12.code, 116, "PErr.positionHealthy");

  const t0 = money(W, Taker.pfl);
  W.must(op15(W, M1, Tr.pfl, Taker), [Taker.kp]);
  const fee = money(W, Taker.pfl) - t0;
  assert.equal(legInfo(W, Tr.pfl, M1), null);
  assert.equal(fee, 1n, "takeover fee capped at 1 atom");
  assert.equal(W.conserved(), true);

  // Next 1-step max-clamped move (0.75% = 712_500) -> buffer pays step - 1 = 712_499
  const s2 = setupAfterOp12(target);
  const b0 = s2.W.of(s2.M1, "buffer");
  const step = oneMaxStepDown(s2.W, s2.M1, s2.o1);
  s2.W.must(op12(s2.W, s2.Tr.pfl));
  assert.equal(legInfo(s2.W, s2.Tr.pfl, s2.M1), null);
  const bufLoss = b0 - s2.W.of(s2.M1, "buffer");
  assert.equal(step, 712_500n);
  assert.equal(bufLoss, 712_499n);
  assert.equal(s2.W.conserved(), true);

  // Even a tiny 2-atom move breaks it and takes 1 atom from buffer
  const s3 = setupAfterOp12(target);
  const b3 = s3.W.of(s3.M1, "buffer");
  pushPrice(s3.W, s3.M1, s3.o1, target - 2n);
  s3.W.must(op12(s3.W, s3.Tr.pfl));
  assert.equal(legInfo(s3.W, s3.Tr.pfl, s3.M1), null);
  const tinyBufLoss = b3 - s3.W.of(s3.M1, "buffer");
  assert.equal(tinyBufLoss, 1n);
  assert.equal(s3.W.conserved(), true);

  console.log("CASE2", fmt({
    m1Target: target, lock: leg.lockedMm, unpaid: leg.posPnl, capital: cap,
    mm: leg.cachedMm, floor, ownUnderFloor: leg.lockedMm + leg.posPnl < floor,
    op12RepeatCode: repeat12.code, takeoverFee: fee, nextStep: step, bufLoss, tiny2BufLoss: tinyBufLoss,
  }));
}

// ---- Case 3: Control just above floor (own = floor + 1 = 2_938_145 > 2_938_144) ----
{
  const target = 97_938_145n;
  const { W, M1, Tr, Taker } = setupAfterOp12(target);
  const leg = legInfo(W, Tr.pfl, M1)!;
  const cap = num(W.data(Tr.pfl), PFL.capital);
  const floor = (leg.cachedMm * 3n) / 5n;
  assert.equal(leg.lockedMm, 2_938_145n);
  assert.equal(cap, 0n);
  assert.equal(leg.posPnl, 0n);
  assert.equal(leg.cachedMm, 4_896_908n);
  assert.equal(floor, 2_938_144n);
  assert.equal(leg.lockedMm + leg.posPnl, floor + 1n);

  const repeat12 = W.send(op12(W, Tr.pfl));
  assert.equal(repeat12.ok, false);
  assert.equal(repeat12.code, 116);

  // Partial takeover pays full-rate fee & restores remainder to full lock
  const t0 = money(W, Taker.pfl);
  W.must(op15(W, M1, Tr.pfl, Taker), [Taker.kp]);
  const fee = money(W, Taker.pfl) - t0;
  const rem = legInfo(W, Tr.pfl, M1)!;
  assert.ok(rem !== null && rem.rawBasis > 0n && rem.lockedMm === rem.cachedMm, "remainder stays open with full lock");
  assert.ok(fee > 200_000n, `real positive fee paid: ${fee}`);
  assert.equal(W.conserved(), true);

  // Next 1-step max-clamped move (0.75% = 734_536) does NOT break it -> 0 buffer loss
  const s2 = setupAfterOp12(target);
  const b0 = s2.W.of(s2.M1, "buffer");
  const step = oneMaxStepDown(s2.W, s2.M1, s2.o1);
  s2.W.refresh(s2.Tr);
  const op12After = s2.W.send(op12(s2.W, s2.Tr.pfl));
  assert.equal(op12After.ok, false);
  assert.equal(op12After.code, 116);
  const lockAfter = legInfo(s2.W, s2.Tr.pfl, s2.M1)!.lockedMm;
  const bufLoss = b0 - s2.W.of(s2.M1, "buffer");
  assert.equal(step, 734_536n);
  assert.equal(lockAfter, 2_938_145n - 734_536n);
  assert.equal(bufLoss, 0n);
  assert.equal(s2.W.conserved(), true);

  // 3-market CoveredByGains control: with unpaid gain in M3 covering totalMm,
  // M1 at lock = floor + 1 is untakeable (Op 15 refused with 116) -> must stay open!
  const W3 = new World({ ours: false });
  const terms = { im: 1000n, mm: 500n, liqFee: 50n, tradeFee: 0n, maxMove: MAX_MOVE_BPS, maxOi: 1_000_000n * U, maxStaleness: 50n, minMm: 1n, fundingCfg: 0n, maxFront: 5000n };
  const co1 = Keypair.generate(), co2 = Keypair.generate(), co3 = Keypair.generate();
  const cM1 = W3.market(co1.publicKey, terms);
  const cM2 = W3.market(co2.publicKey, terms);
  const cM3 = W3.market(co3.publicKey, terms);
  W3.wait(1);
  W3.must(op4(W3, cM1, co1, 100n * U), [co1]);
  W3.must(op4(W3, cM2, co2, 100n * U), [co2]);
  W3.must(op4(W3, cM3, co3, 100n * U), [co3]);
  W3.donate(24, cM1, 100n * U);
  W3.donate(24, cM2, 100n * U);
  W3.donate(24, cM3, 100n * U);
  const cTr = W3.owner(65n * U), cCp1 = W3.owner(1_000n * U), cCp2 = W3.owner(1_000n * U), cCp3 = W3.owner(1_000n * U), cTaker = W3.owner(1_000n * U);
  W3.trade(cM1, cTr, cCp1, 1n * U, 0n);
  W3.trade(cM2, cTr, cCp2, 2n * U, 0n);
  W3.trade(cM3, cTr, cCp3, 1n * U, 0n);
  drivePrices(W3, [[cM1, co1, target], [cM2, co2, 70n * U], [cM3, co3, 105n * U]]);
  W3.must(op12(W3, cTr.pfl));
  assert.equal(legInfo(W3, cTr.pfl, cM2), null);
  assert.equal(legInfo(W3, cTr.pfl, cM1)!.lockedMm, 2_938_145n);
  assert.equal(legInfo(W3, cTr.pfl, cM3)!.posPnl, 5n * U);
  const tkCovered = W3.send(op15(W3, cM1, cTr.pfl, cTaker), [cTaker.kp]);
  assert.equal(tkCovered.ok, false);
  assert.equal(tkCovered.code, 116, "CoveredByGains + own >= floor refuses takeover");
  assert.equal(W3.conserved(), true);

  console.log("CASE3", fmt({
    m1Target: target, lock: leg.lockedMm, unpaid: leg.posPnl, capital: cap,
    mm: leg.cachedMm, floor, ownUnderFloor: leg.lockedMm + leg.posPnl < floor,
    op12RepeatCode: repeat12.code, partialTakeoverFee: fee, remUnits: rem.rawBasis,
    nextStep: step, lockAfter, bufLoss, op12AfterCode: op12After.code,
    coveredByGainsTakeoverCode: tkCovered.code,
  }));
}

console.log("ALL_REPLAY_ASSERTIONS_PASSED");
