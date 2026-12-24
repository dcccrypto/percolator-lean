/**
 * Offline unit test of the v6 staker path in client/btranche.ts (lane lean-buffertranche-fix6, council lean-buffertranche-r5 #3):
 * no chain. A synthetic `readTranche` view goes through `stakerQuoteOf` -> `stakerDeposit`; the deposit carries minJunior = the junior
 * the disclosure states; every fail-closed path throws; `juniorWithdrawable` mirrors the release rule of
 * docs/btranche-design.md section 7.1 (JUNIOR-RELEASE). Run: $TSX e2e/btranche-client-unit.ts   (exit 0 = all rows ok)
 */
import fs from "node:fs";
import { Keypair, PublicKey, SYSVAR_CLOCK_PUBKEY } from "@solana/web3.js";
import { run, pins, depositSenior as modelDeposit, completeExit as modelExit, exitIm, settleTo, nav, sentencesOf, limitsOf, settlingOps, finding1, HIST, PROPS, WRONG } from "./btranche-sentence-model.js";
import { stakerQuoteOf, stakerDeposit, depositSenior, juniorWithdrawable, noticeUnlockOf, noticeExpiryOf, GATE, juniorKept, mintQuote, mintLines, mintGuardOk, juniorNow, settledOf, seniorMint, trancheDisclosure, exitPayout, completeExit, completeExitOn, completeExitUnsafe, juniorWithdraw, juniorWithdrawOn, juniorWithdrawUnsafe, BERR, BT_VERSION, BT_CFG_SIZE, readTranche, deriveTranchePda, STATUS_RESOLVED, BIX, type TrEnv, type PayoutState, type PoolState } from "../client/btranche.js";
import { INS_POOL_SIZE, MAGIC, MARKET_SIZE, MktOff, MODULE_INS_RECEIPT_SIZE } from "../core2/index.js";

const rows: { id: string; ok: boolean; detail: string }[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const thrown = (f: () => unknown) => { try { f(); return false; } catch { return true; } };
const k = () => Keypair.generate().publicKey;
const D = 40n, W = 10n;
const cfgKey = k();
const env: TrEnv = { prog: k(), cfg: cfgKey, staging: k(), imReceipt: k(), pool: k(), dex: k(), market: k(), mint: k(), dexVault: k(), tokenProgram: k(), imProg: k(), percProg: k() };
function view(o: { version?: number; jv?: bigint; jPending?: bigint; jUnlock?: bigint; sv?: bigint; claim?: bigint; seniorShares?: bigint; now?: bigint; gate?: number; allowFreeze?: number | null; decimals?: number | null; V?: bigint; jclaim?: bigint; poolState?: PoolState } = {}) {
  const cfg = { version: o.version ?? 7, jv: o.jv ?? 39_999_000n, jPending: o.jPending ?? 0n, jUnlock: o.jUnlock ?? 0n, sv: o.sv ?? 100_000_000n, seniorShares: o.seniorShares ?? 100_000_000n,
    exitDelay: D, exitWindow: W, exitMode: 0n, juniorMinBps: 2000n, seniorGainBps: 8000n } as any;
  cfg.claim = o.claim ?? cfg.sv; cfg.jclaim = o.jclaim ?? cfg.jv;
  const V = o.V ?? cfg.sv + cfg.jv, poolState = o.poolState ?? { imShares: V, totalShares: V + 1_000n, buffer: V + 1_000n };   // a pool share is worth 1 atom
  return { cfg, V, poolState, foreignShares: 0n, now: o.now ?? 1_000n, gate: o.gate ?? GATE.flat, allowFreeze: o.allowFreeze, decimals: o.decimals === undefined ? 6 : o.decimals } as any;
}
const U = (n: bigint) => (Number(n) / 1e6).toFixed(6);   // sample tranches use 6 decimals

// quote -> deposit binding
{ const q = stakerQuoteOf(cfgKey, view({ jPending: 9_999_000n, jUnlock: 1_090n }), []);
  // r16c: 40 (not 60): with 30 of junior kept and juniorMinBps 2000 the program takes at most 150 of senior value (1069), so 100 + 60 is refused there and now in the quote
  const sd = stakerDeposit(env, q, { receipt: k(), freshReceipt: true, owner: k(), sourceToken: k(), amount: 40_000_000n });
  const all = q.disclosure.join("\n");
  check("u1.quote-binds-minJunior", q.minJunior === 30_000_000n && sd.ix.data.length === 25 && sd.ix.data.readBigUInt64LE(17) === 30_000_000n && sd.ix.data.readBigUInt64LE(1) === 40_000_000n,
    `jv 39.999 - announced 9.999 -> minJunior ${U(q.minJunior)}; ix ${sd.ix.data.length} B, word 17 = ${U(sd.ix.data.readBigUInt64LE(17))}`);
  check("u2.disclosure-live-numbers", all.includes(`stays after announced releases: ${U(30_000_000n)}`) && all.includes("usable only from slot 1090 to slot 1140") && all.includes("plus 1 atom")
    && all.includes("last stakers to stay can lose everything") && all.includes("whole life"),
    `announced-release line: ${q.disclosure.find((l) => l.startsWith("Announced")) ?? "missing"}`);
  check("u3.disclosure-returned-with-ix", sd.disclosure === q.disclosure && sd.mintLines.length === 2 && sd.minJunior === q.minJunior, "stakerDeposit returns the lines it was bound to, and in mintLines the share price and minted value lines"); }
{ const q = stakerQuoteOf(cfgKey, view({ jPending: 1n, jUnlock: 1_090n, now: 1_141n }), []);
  check("u4.expired-notice-shown", q.disclosure.some((l) => l.includes("EXPIRED")), "a notice past jUnlock + exitDelay + exitWindow is shown as expired"); }
{ const q = stakerQuoteOf(cfgKey, view(), []);
  check("u5.no-notice-terms", q.disclosure.some((l) => l.includes(`from ${2n * D + 2n * W} slots after the notice`) && l.includes(`any of the ${D + W} slots after it`)), "no notice: the reaction window and use window are stated"); }
// fail closed
{ const a0 = { receipt: k(), freshReceipt: false, owner: k(), sourceToken: k(), amount: 1n };
  const q = stakerQuoteOf(cfgKey, view(), []);
  check("u6.raw-needs-minJunior", thrown(() => depositSenior(env, a0 as any)) && !thrown(() => depositSenior(env, { minShares: 0n, ...a0, minJunior: 0n })), "depositSenior without minJunior throws; explicit 0n is allowed (test setups)");
  check("u7.problems-refused", thrown(() => stakerDeposit(env, stakerQuoteOf(cfgKey, view(), ["pins.imProg != expected"]), a0)), "a quote with verification problems cannot build a deposit");
  check("u8.other-cfg-refused", thrown(() => stakerDeposit({ ...env, cfg: k() }, q, a0)), "a quote for another tranche cannot build a deposit");
  check("u9.empty-disclosure-refused", thrown(() => stakerDeposit(env, { ...q, disclosure: [] }, a0)), "a quote without a disclosure cannot build a deposit"); }
// v6 withdrawable mirror
{ const v6 = (o: { jPending: bigint; jUnlock: bigint; now: bigint }) => ({ version: 6, exitDelay: D, exitWindow: W, ...o });
  const none = { jPending: 0n, jUnlock: 0n, now: 1_000n };
  const r = [
    juniorWithdrawable(GATE.open, 40n, 1n, 1_000n, 2000n, v6(none)),                                    // no staker, no notice: 0 (v5: 40)
    juniorWithdrawable(GATE.open, 40n, 1n, 1_000n, 2000n, v6({ jPending: 30n, jUnlock: 900n, now: 950n })),    // no staker, matured, last usable slot: 30
    juniorWithdrawable(GATE.open, 40n, 1n, 1_000n, 2000n, v6({ jPending: 30n, jUnlock: 900n, now: 951n })),    // expired (> 900 + 50): 0
    juniorWithdrawable(GATE.open, 40n, 100n, 5_000n, 2000n, v6({ jPending: 30n, jUnlock: 900n, now: 920n })),  // stakers + OPEN: 0
    juniorWithdrawable(GATE.flat, 40n, 100n, 5_000n, 2000n, v6({ jPending: 30n, jUnlock: 900n, now: 920n })),  // stakers + FLAT: min(30, 40 - 20) = 20
    juniorWithdrawable(GATE.final, 40n, 100n, 5_000n, 2000n, v6(none)),                                  // FINAL: 40
    juniorWithdrawable(GATE.open, 40n, 1n, 1_000n, 2000n, { version: 5, jPending: 0n, jUnlock: 0n, now: 1_000n }), // v5 contrast: 40 at once
  ];
  check("u10.withdrawable-v6", JSON.stringify(r.map(String)) === JSON.stringify(["0", "30", "0", "0", "20", "40", "40"]), `[${r.join(", ")}] (want 0, 30, 0, 0, 20, 40 | v5 40)`);
  { const c = { version: 6, sv: 100n, claim: 100n, jv: 40n, jclaim: 40n, seniorShares: 5_000n, seniorGainBps: 5_000n, juniorMinBps: 0n, jPending: 5n, jUnlock: 900n, exitDelay: D, exitWindow: W } as any;
    const of = (V: bigint) => juniorNow(c, settledOf(c, V), GATE.final, 1_000n), full = of(140n), loss = of(125n), deep = of(90n);
    check("u10b.a-charged-loss-is-off-the-junior-figures", full.juniorWithdrawable === 40n && full.juniorKept === 35n && loss.juniorWithdrawable === 25n && loss.juniorKept === 20n && deep.juniorWithdrawable === 0n && deep.juniorKept === 0n,
      `books 40/100: live 140 gives ${full.juniorWithdrawable}/${full.juniorKept}, live 125 ${loss.juniorWithdrawable}/${loss.juniorKept}, live 90 ${deep.juniorWithdrawable}/${deep.juniorKept}`); }
  check("u11.notice-slots", noticeUnlockOf(6, 100n, D, W) === 200n && noticeUnlockOf(5, 100n, D, W) === 150n && noticeExpiryOf(6, 190n, D, W) === 240n && juniorKept(5n, 9n) === 0n,
    `v6 unlock 100 + 2*40 + 2*10 = ${noticeUnlockOf(6, 100n, D, W)} (v5 ${noticeUnlockOf(5, 100n, D, W)}); expiry ${noticeExpiryOf(6, 190n, D, W)}`); }

// v6: no deposit while an announced release is usable (program 1086); the client fails closed on such a quote
{ const a0 = { receipt: k(), freshReceipt: true, owner: k(), sourceToken: k(), amount: 1n };
  const qIn = stakerQuoteOf(cfgKey, view({ jPending: 5n, jUnlock: 1_000n, now: 1_020n }), []);
  const qBefore = stakerQuoteOf(cfgKey, view({ jPending: 5n, jUnlock: 1_000n, now: 999n }), []);
  const qAfter = stakerQuoteOf(cfgKey, view({ jPending: 5n, jUnlock: 1_000n, now: 1_051n }), []);
  check("u12.release-window-blocks-deposit", qIn.depositsBlocked && thrown(() => stakerDeposit(env, qIn, a0)) && qIn.disclosure.some((l) => l.includes("deposits are refused NOW"))
    && !qBefore.depositsBlocked && !thrown(() => stakerDeposit(env, qBefore, a0)) && !qAfter.depositsBlocked,
    `in window: blocked ${qIn.depositsBlocked}; before maturity: ${qBefore.depositsBlocked}; after expiry (1000 + 50): ${qAfter.depositsBlocked}`); }

// the staker text states whether the dex's issuer powers (allowFreeze byte) apply, and the staging-account freeze and junior-first scope are shown
{ const t = (o: number | null | undefined) => stakerQuoteOf(cfgKey, view({ allowFreeze: o }), []).disclosure.join("\n");
  const a1 = t(1), a0 = t(0), an = t(undefined);
  check("u13.issuer-powers-by-allowFreeze", a1.includes("created with allowFreeze 1: the issuer powers above") && !a1.includes("created with allowFreeze 0") && a0.includes("created with allowFreeze 0") && !a0.includes("allowFreeze 1: the issuer powers above")
    && an.includes("could not be read") && a1.includes("the tranche's staging account") && a1.includes("not a promise that no staker loses anything") && a1.includes("taken from the junior first"),
    "allowFreeze 1 / 0 / unread each shown as applying / not expected / assume applying; staging freeze and the junior-first scope are in the text"); }

// the amounts are scaled by the quote mint's own decimals (a 9-decimal mint printed 1000x too large when the client divided by 1e6)
{ const t = (o: { decimals?: number | null; jv?: bigint; sv?: bigint }) => stakerQuoteOf(cfgKey, view({ allowFreeze: 1, ...o }), []).disclosure.join("\n");
  const d9 = t({ decimals: 9, jv: 39_999_000_000n, sv: 100_000_000_000n }), d0 = t({ decimals: 0, jv: 39n, sv: 100n }), dn = t({ decimals: null }), d6 = t({});
  check("u14.decimals-of-the-quote-mint", d9.includes("Creator first-loss junior: 39.999000000 ") && d9.includes("senior (stakers) value 100.000000000") && d9.includes("9 decimals") && !d9.includes("39999.0")
    && d0.includes("Creator first-loss junior: 39 ") && d0.includes("0 decimals") && dn.includes("raw token atoms") && dn.includes("39999000 atoms") && d6.includes("Creator first-loss junior: 39.999000 ") && d6.includes("6 decimals"),
    "9, 0, 6 decimals and unread decimals each print the junior in the mint's own units"); }

// the staker text states the scope items a depositor needs: pricing rule, gains split, upgrade authorities, dead shares, final-market notice scope, who bears a vault burn
{ const a = stakerQuoteOf(cfgKey, view({ allowFreeze: 1 }), []).disclosure.join("\n");
  check("u15.scope-items-in-staker-text", a.includes("priced at the value Core has charged") && a.includes("not in the price: when Core charges it, the ledger takes it from the junior first") && a.includes("spreads the part the junior does not cover over the senior shares, yours included") && a.includes("seniorGainBps 8000") && a.includes("80%")
    && a.includes("upgrade authority") && a.includes("X9") && a.includes("1000 atoms") && a.includes("On a market that is not final, a notice") && a.includes("On a final market the creator can take the junior in one step")
    && a.includes("the last to withdraw from that vault") && a.includes("junior at the time of the charge") && !a.includes("the whole junior"),
    "pricing rule, gain split, upgrade authority, dead shares, final-market scope, vault-burn bearer, junior at the time of the charge"); }

// v7 (decision PROD-028): the deposit price guard and the live minShares
const SS0 = 100_000_000n, SV0 = 100_000_000n;
{ const q = stakerQuoteOf(cfgKey, view(), []);
  const sd = stakerDeposit(env, q, { receipt: k(), freshReceipt: true, owner: k(), sourceToken: k(), amount: 60_000_000n });
  const ms = sd.ix.data.readBigUInt64LE(9);
  check("u16.minShares-from-live-quote", BT_VERSION === 8 && ms === (60_000_000n * 9950n) / 10_000n && ms > 0n && sd.minShares === ms && sd.mint.shares === 60_000_000n,
    `price 1.0, deposit 60: minShares word ${ms} (= 60 less 0.5%), quoted shares ${sd.mint.shares}`);
  const sd2 = stakerDeposit(env, q, { receipt: k(), freshReceipt: true, owner: k(), sourceToken: k(), amount: 60_000_000n, slippageBps: 100n });
  const sd3 = stakerDeposit(env, q, { receipt: k(), freshReceipt: true, owner: k(), sourceToken: k(), amount: 60_000_000n, minShares: 7n });
  check("u17.slippage-and-minShares-overridable", sd2.ix.data.readBigUInt64LE(9) === 59_400_000n && sd3.ix.data.readBigUInt64LE(9) === 7n && thrown(() => stakerDeposit(env, q, { receipt: k(), freshReceipt: true, owner: k(), sourceToken: k(), amount: 1n, slippageBps: 10_000n })),
    "slippage 100 bps -> 59.4; explicit minShares 7 passes through; slippage 10000 is refused"); }
{ const q = stakerQuoteOf(cfgKey, view(), []);
  const sd = stakerDeposit(env, q, { receipt: k(), freshReceipt: true, owner: k(), sourceToken: k(), amount: 60_000_000n });
  const all = [...sd.disclosure, ...sd.mintLines].join("\n");
  check("u18.price-and-minted-value-shown", all.includes("Share price: 1.000000 atoms per share") && all.includes("Your 60.000000 mints about 60000000 shares, worth 60.000000 at that price") && all.includes("asks for at least 59700000 shares (50 bps slippage)")
    && all.includes("refused (1090) when the shares it mints would be worth more than 1 bp (0.01%) less than the amount credited"),
    "the staker path prints the share price, the shares, their value, minShares, and the 1 bp rule"); }
{ // the r12 veto A5 case: 1 real share (1001 incl. dead), a donation lifts the senior value, a 1990 deposit would mint 1 share
  const qInfl = stakerQuoteOf(cfgKey, view({ seniorShares: 1_001n, sv: 1_000_000_000_000n, jv: 400_000_000_000n, V: 1_400_000_000_000n }), []);
  const m = mintQuote(qInfl.books, 1_990_000_000n);
  check("u19.inflated-price-refused-before-sending", m.refusal === "price-guard" && m.shares === 1n && m.value === 999_000_999n && thrown(() => stakerDeposit(env, qInfl, { receipt: k(), freshReceipt: true, owner: k(), sourceToken: k(), amount: 1_990_000_000n })),
    `ss 1001, sv 1000, deposit 1990: ${m.shares} shares worth ${m.value} atoms (loss ${m.lossAtoms}): ${m.refusal}; stakerDeposit throws`); }
{ // the client guard equals the Nat spec `mintGuardOk` on the mint, and flips exactly at 1 bp
  let bad = 0, flips = 0;
  for (const [ss, sv] of [[1_001n, 1_000_000n], [7n, 5n], [1_000_001n, 1_000_000n], [3n, 10_000_000_007n], [123_456_789n, 123_456_790n]] as [bigint, bigint][])
    for (let c = 1n; c < 40_000n; c += 37n) {
      const m = seniorMint(ss, sv, c); if (m === 0n) continue;
      const exact = c * ss * 9999n <= m * sv * 10000n, loss = c * ss - m * sv;                       // value lost, scaled by ss
      if (mintGuardOk(c, ss, sv, m) !== exact || exact !== (loss * 10000n <= c * ss)) bad++;
      flips += exact ? 0 : 1;
    }
  const b = (credit: bigint, ss: bigint, sv: bigint) => mintQuote({ L: { sv, claim: sv, jv: 0n, jclaim: 0n }, seniorShares: ss, decimals: 6 }, credit).refusal;
  // price 10 atoms/share (ss 1000.., sv = 10 ss): credit 99_999 -> 9_999 shares (rounding loss 9 atoms); at 1 bp of 99_999 = 9.99 atoms the loss 9 passes; credit 99_990 -> loss 0
  check("u20.client-guard-equals-spec", bad === 0 && flips > 0 && b(100_000n, 100_000n, 1_000_000n) === null && b(99_999n, 100_000n, 1_000_000n) === null && b(9_999n, 100_000n, 1_000_009n) === "price-guard" && b(10_009n, 100_000n, 1_000_009n) === "price-guard" && b(10_001n, 100_000n, 1_000_009n) === null && BERR.priceGuard === 1090,
    `${flips} refusing and ${bad} mismatching cases over the grid; error code ${BERR.priceGuard}`); }
{ const q6 = stakerQuoteOf(cfgKey, view({ version: 6 }), ["cfg version 6 != 8"]);   // r14 (pre-review v7 LOW-3): the program does not read the version byte
  check("u21.v6-cfg-text-exact", q6.disclosure.some((l) => l.includes("cfg is version 6, not 8: verifyTranche refuses it and the staker path does not run on it") && l.includes("The program does not read the version byte")) && !q6.disclosure.some((l) => l.includes("the program has no deposit price guard")) && thrown(() => stakerDeposit(env, q6, { receipt: k(), freshReceipt: true, owner: k(), sourceToken: k(), amount: 1_000_000n })),
    "a v6 cfg says that the program does not read the version byte (no claim about the program's guard) and fails closed on the verification problem"); }
{ // r14 (pre-review v7 LOW-1): the staker path never builds a deposit with minShares 0 on its own, also not against an open deficit
  const a = { receipt: k(), freshReceipt: true, owner: k(), sourceToken: k(), amount: 50_000_000n };
  const qd = stakerQuoteOf(cfgKey, view({ sv: 900_000_000n, claim: 1_000_000_000n, seniorShares: 1_000_000_000n }), []);
  const mq = mintQuote(qd.books, a.amount); const withMs = stakerDeposit(env, qd, { ...a, minShares: 5n });
  let built = 0, zero = 0, why = ""; try { stakerDeposit(env, qd, a); } catch (e) { why = String((e as Error).message); }
  for (const [sv, claim, ss] of [[900_000_000n, 1_000_000_000n, 1_000_000_000n], [1_000_000_000n, 1_000_000_000n, 1_000_000_000n], [1_000_000_000n, 1_000_000_000n, 1_001n], [5n, 5n, 1_001n], [0n, 0n, 1_000n], [0n, 0n, 1_001n], [2_000_000_000n, 2_500_000_000n, 1_000_000_000n]] as bigint[][])
    for (const amount of [1n, 999n, 1_000n, 1_001n, 50_000_000n]) {
      try { const sd = stakerDeposit(env, stakerQuoteOf(cfgKey, view({ sv, claim, seniorShares: ss }), []), { ...a, amount }); built++; if (sd.ix.data.readBigUInt64LE(9) === 0n) zero++; } catch { /* refused by the client */ }
    }
  check("u22.no-zero-minShares-unless-passed", mq.refusal === "deficit-open" && mq.shares === 0n && thrown(() => stakerDeposit(env, qd, a)) && why.includes("the recorded senior claim is above the senior value while real stakers hold shares") && withMs.ix.data.readBigUInt64LE(9) === 5n && built > 0 && zero === 0,
    `open deficit (sv 900 < claim 1000): refusal ${mq.refusal}, stakerDeposit without minShares throws, with minShares 5 the word is ${withMs.ix.data.readBigUInt64LE(9)}; ${built} deposits built over the grid, ${zero} with a zero minShares word`); }
{ // r14 (pre-review v7 LOW-2, LOW-4): the exact refusal condition, the threshold of 10000 times the share price, and the liveness disclosure
  const all = stakerQuoteOf(cfgKey, view(), []).disclosure.join("\n");
  let atOrAbove = 0, badAbove = 0, passBelow = 0, refusedBelow = 0;
  for (const [ss, sv] of [[100_000n, 1_000_009n], [1_001n, 1_000_000n], [7n, 5n], [123_456_789n, 123_456_790n], [3n, 10_000_000_007n]] as [bigint, bigint][]) {
    for (let c = 1n; c < 60_000n; c += 7n) { const m = seniorMint(ss, sv, c); if (m === 0n) continue; const ok = mintGuardOk(c, ss, sv, m);
      if (c * ss >= 10_000n * sv) { atOrAbove++; if (!ok) badAbove++; } else if (ok) passBelow++; else refusedBelow++; }
    for (const c of [10_000n * sv / ss + 1n, 10_000n * sv / ss + 11n, 20_000n * sv / ss]) { const m = seniorMint(ss, sv, c); if (m > 0n && c * ss >= 10_000n * sv) { atOrAbove++; if (!mintGuardOk(c, ss, sv, m)) badAbove++; } }
  }
  check("u23.threshold-and-liveness-text", all.includes("A credit of at least 10000 times the share price passes this rule; with a smaller one the deposit passes or is refused, depending on how its share count rounds") && !all.includes("less than about 10000 times the share price is refused")
    && all.includes("from a third party or the creator") && all.includes("on a quote mint with few decimals 10000 atoms can be a large amount of tokens") && all.includes("a refusal moves no value") && all.includes("give or take 1 atom")
    && atOrAbove > 0 && badAbove === 0 && passBelow > 0 && refusedBelow > 0,
    `credit * ss >= 10000 * sv: ${atOrAbove} cases, ${badAbove} refused; below it ${passBelow} pass and ${refusedBelow} are refused (so the old sentence was false); liveness and rounding disclosed`); }
{ // r14 (pre-review v7 NOTE-2): a wiped-out class has no share price; the line does not call it the first deposit
  const qw = stakerQuoteOf(cfgKey, view({ sv: 0n, claim: 0n, jv: 39_999_000n, seniorShares: 5_000n }), []); const mw = mintQuote(qw.books, 1_000_000n);
  const line = mintLines(mw, 1_000_000n).join(" ");
  check("u24.wiped-out-price-line", mw.refusal === "wiped-out" && line.includes("Share price: n/a (no senior value is left)") && line.includes("would be refused now (wiped-out)") && !line.includes("first deposit"), line); }

{ // r16 (council r13 #5): the raw builder fails closed on minShares too; an explicit 0n is sent as given (test setups), the on-chain guard 1090 still applies
  const a1 = { receipt: k(), freshReceipt: false, owner: k(), sourceToken: k(), amount: 1n, minJunior: 0n };
  let msg = ""; try { depositSenior(env, a1 as any); } catch (e) { msg = String((e as Error).message); }
  const ix0 = depositSenior(env, { ...a1, minShares: 0n }), ix7 = depositSenior(env, { ...a1, minShares: 7n });
  check("u25.raw-needs-minShares", msg.includes("minShares is required") && ix0.data.readBigUInt64LE(9) === 0n && ix7.data.readBigUInt64LE(9) === 7n,
    `depositSenior without minShares: ${msg || "NO THROW"}; explicit 0n -> word 9 = ${ix0.data.readBigUInt64LE(9)}, 7n -> ${ix7.data.readBigUInt64LE(9)}`); }
{ // r16c (council r15 finding 1): the reachable books after a loss beyond the junior (jv 0: the junior takes a loss first). A gain restores the senior
  // claim first (1081 ends) and the junior after it; the cushion (1069, every branch) refuses until the junior that stays covers juniorMinBps of sv + credit
  const base = { seniorShares: 1_000_000n, sv: 400_000n, claim: 1_000_000n, jv: 0n, jclaim: 300_000n };
  const at = (gain: bigint, b: object = base) => { const q = stakerQuoteOf(cfgKey, view({ ...base, ...b, V: 400_000n + gain }), []); return { q, m: mintQuote(q.books, 100_000n) }; };
  const w0 = (() => { const q = stakerQuoteOf(cfgKey, view({ ...base, sv: 0n, V: 0n }), []); return mintQuote(q.books, 100_000n); })();
  const g0 = at(0n), g6 = at(600_000n), g9 = at(900_000n);
  const all = g0.q.disclosure.join(" ");
  let thrown = ""; try { stakerDeposit(env, g6.q, { receipt: k(), freshReceipt: true, owner: k(), sourceToken: k(), amount: 100_000n }); } catch (e) { thrown = String((e as Error).message); }
  check("u26.reopen-needs-claim-and-cushion", w0.refusal === "wiped-out" && g0.m.refusal === "deficit-open" && g6.m.refusal === "junior-cushion" && g6.q.books.L.sv === 1_000_000n && g6.q.books.L.jv === 0n
    && g9.m.refusal === null && g9.q.books.L.jv === 300_000n && g9.m.shares === 100_000n && thrown.includes("junior-cushion")
    && all.includes("with 1075 when the recorded senior value is 0 after the settle, and with 1081 when it is above 0 and below the recorded senior claim") && all.includes("is also refused (1069) when the junior that stays would be less than")
    && all.includes("Core winds the market down when a charge empties the buffer of an ACTIVE market, a step that is final"),
    `after a loss beyond the junior (sv 0.4 of claim 1.0, jv 0): sv 0 -> ${w0.refusal}; gain 0 -> ${g0.m.refusal}; gain 0.6 (sv back at claim, jv ${g6.q.books.L.jv}) -> ${g6.m.refusal} (stakerDeposit throws: ${thrown ? "yes" : "NO"}); gain 0.9 (jv ${g9.q.books.L.jv}) -> ${g9.m.refusal ?? "lands"} (${g9.m.shares} shares); the disclosure states the 1075, 1081 and 1069 conditions on the recorded fields`); }
{ // r16c (council r15 finding 1 + NOTE 4): after the last real staker exits only the 1000 dead shares are left: a re-seed if sv is 0 (and the cushion
  // still applies), else priced at the dead shares' value (the deficit is forgiven), not a re-seed
  const q = (o: object) => stakerQuoteOf(cfgKey, view({ seniorShares: 1_000n, ...o }), []);
  const a = mintQuote(q({ sv: 0n, claim: 1_000n, jv: 0n }).books, 500_000n), b = mintQuote(q({ sv: 0n, claim: 1_000n, jv: 200_000n }).books, 500_000n);
  const c = mintQuote(q({ sv: 400n, claim: 1_000n, jv: 5_000_000n }).books, 500_000n);
  const all = q({ sv: 0n, jv: 0n }).disclosure.join(" ");
  check("u27.last-exit-reseed-or-priced", a.reseed && a.refusal === "junior-cushion" && b.reseed && b.refusal === null && b.shares === 499_000n && !c.reseed && c.refusal === null && c.shares === 1_250_000n
    && all.includes("When no real staker holds shares, neither of the two applies: the deposit is a re-seed if the senior value is 0, and otherwise it is priced at the value left to the dead shares."),
    `dead shares only: sv 0 jv 0 -> re-seed ${a.reseed}, ${a.refusal}; sv 0 jv 0.2 -> re-seed ${b.reseed}, ${b.refusal ?? "lands"} ${b.shares}; sv 400 atoms claim 1000 -> re-seed ${c.reseed}, ${c.refusal ?? "lands"} ${c.shares} shares (priced at sv / 1000)`); }

{ // r16d (council lean-checklist-buffertranche-r1 F4), r16e: the live value of the receipt is floor(receipt shares * buffer / pool shares): 0 for an empty buffer, for a buffer of
  // 1 atom, and for a larger one when the receipt is a small part of the pool; the market can stay ACTIVE then, and the disclosure must not say the buffer is empty
  const all = stakerQuoteOf(cfgKey, view({ sv: 0n, claim: 0n, jv: 0n, seniorShares: 5_000n, V: 0n }), []).disclosure.join(" ");
  const nav = (rec: bigint, buffer: bigint, tot: bigint) => (rec * buffer) / tot;
  const rec = 1_000_000n, tot = rec + 1_000n;
  check("u28.wiped-zero-is-not-empty-buffer", nav(rec, 1n, tot) === 0n && nav(rec, 0n, tot) === 0n && nav(rec, 2n, tot) === 1n && nav(1n, 1_000n, 1_001n) === 0n && nav(1n, 1_001n, 1_001n) === 1n
    && all.includes("so it is 0 while the receipt's shares times the buffer are below the pool's shares: for an empty buffer, for a buffer of 1 atom, and for a larger buffer when the receipt is a small part of the pool")
    && all.includes("a charge that leaves a nonzero buffer does not by itself cause that step")
    && !all.includes("a few atoms") && !all.includes("the market's buffer is then empty"),
    `receipt 1000000 of 1001000 pool shares: buffer 1 -> live value ${nav(rec, 1n, tot)}, buffer 2 -> ${nav(rec, 2n, tot)}; receipt 1 of 1001: buffer 1000 -> ${nav(1n, 1_000n, 1_001n)}, buffer 1001 -> ${nav(1n, 1_001n, 1_001n)}; the disclosure states the formula`); }
{ // r16d (F5): stored values predate a charged loss that no operation has settled (junior 40 shown, 15 once settled); the deposit names the settled junior
  const sv = 100_000_000n, jv = 40_000_000n;
  const qs = stakerQuoteOf(cfgKey, view({ sv, jv, seniorShares: sv }), []), qu = stakerQuoteOf(cfgKey, view({ sv, jv, seniorShares: sv, V: 115_000_000n }), []);
  const us = qu.disclosure.join(" "), ss = qs.disclosure.join(" ");
  let thrownMsg = ""; try { stakerDeposit(env, qu, { receipt: k(), freshReceipt: true, owner: k(), sourceToken: k(), amount: 10_000_000n }); } catch (e) { thrownMsg = String((e as Error).message); }
  const built = stakerDeposit(env, qs, { receipt: k(), freshReceipt: true, owner: k(), sourceToken: k(), amount: 10_000_000n });
  check("u29.stale-books-disclosure", qu.books.L.jv === 15_000_000n && qu.books.L.sv === sv && qu.minJunior === 15_000_000n && qs.minJunior === jv
    && us.includes("These are the values the tranche has stored: a loss that Core has charged to the buffer since the last settle")
    && us.includes(`The stored books do not match the buffer now: the live value of the tranche's InsuranceModule receipt is ${U(115_000_000n)} against ${U(sv + jv)} stored. Settled to the live value, the junior would be ${U(15_000_000n)} and the senior value ${U(sv)}`)
    && us.includes("has fallen below 15.000000 (minJunior), measured after the ledger settles the buffer's charged loss")
    && !ss.includes("The stored books do not match the buffer now") && ss.includes("These are the values the tranche has stored")
    && built.ix.data.readBigUInt64LE(17) === jv,
    `stored sv ${U(sv)} jv ${U(jv)}, live value ${U(115_000_000n)}: settled jv ${U(qu.books.L.jv)}; the disclosure says so (a synced view has no such line); minJunior is the settled junior ${U(qu.minJunior)}, as the program compares it (stakerDeposit on the stale view: ${thrownMsg ? "throws" : "builds"})`); }
{ // r16d (F7 + F3 + F6): an ordinary staker's exit is capped at the claim share at request; payouts round down by less than one IM share plus 1 atom; the client shows limits 7, 10, 11
  const all = stakerQuoteOf(cfgKey, view(), []).disclosure.join(" ");
  const B = 5n, T = 3n, d = 3n, ims = (d * T) / B, paid = (ims * B) / T;   // buffer 5, pool shares 3, ledger debit 3: 1 share burned, 1 paid, short 2 against 5/3
  check("u30.exit-cap-rounding-and-limits-text", d - paid === 2n && (d - paid) * T > B && (d - paid - 1n) * T < B
    && all.includes("Your exit pays the smaller of two amounts, each rounded down to the atom, less the payout rounding stated below.") && all.includes("times the recorded senior value (sv) divided by the senior shares") && all.includes("times the recorded senior claim (claim) divided by the senior shares, after the settle of that request")
    && stakerQuoteOf(cfgKey, view({ sv: 60_000_000n, claim: 70_000_000n }), []).disclosure.join(" ").includes(`senior (stakers) value ${U(60_000_000n)}, recorded senior claim ${U(70_000_000n)}.`)
    && all.includes("a payout can be less than the ledger debits by less than one InsuranceModule share's value plus 1 atom") && !all.includes("by up to one InsuranceModule share's value")
    && all.includes("Exit refusals that move no value: the smaller amount of the line above is at least 1 atom but worth less than one InsuranceModule pool share, or pays 0 after the payout rounding (1077;") && all.includes("An amount of 0 is not one of those refusals") && all.includes("the ticket is early (1071) or expired (1080)")
    && all.includes("Core closes a market only when its buffer is 0 (then anybody can close it)"),
    `buffer ${B}, pool shares ${T}, debit ${d}: burns ${ims}, pays ${paid}, short ${d - paid} > ${B}/${T} = 1.667 and < 1.667 + 1; the disclosure states the exit cap, the payout bound with the plus 1 atom, exit refusals 1077/1071/1080 and that Core keeps a funded market open`); }

// ---- the client's payout check (PR #29): an exit or a junior withdrawal that would pay 0 is not built. `G` counts what the client did on the states of the histories against the model's payout.
const G = { zero: 0, zeroRound: 0, dust: 0, one: 0, more: 0, jZero: 0, jPay: 0, bad: 0, first: "" };
const ce = { receipt: k(), owner: k(), destToken: k() }, jo = { owner: k(), destToken: k() };
const stateOf = (b: { sv: bigint; claim: bigint; jv: bigint; jclaim: bigint; ss: bigint }, p: { r: bigint; T: bigint; B: bigint; live: boolean }, g: bigint, dead: bigint): PayoutState =>
  ({ led: { sv: b.sv, claim: b.claim, jv: b.jv, jclaim: b.jclaim }, hasSenior: b.ss > dead, seniorShares: b.ss, gBps: g, imShares: p.r, totalShares: p.T, buffer: p.live ? p.B : 0n });
const msgOf = (f: () => unknown) => { try { f(); return ""; } catch (e: any) { return `${e?.message ?? e}`; } };
const refusal = "not sent, the payout would be 0";
const guardOn = (h: Parameters<NonNullable<Parameters<typeof run>[1]>>[0], e: Parameters<NonNullable<Parameters<typeof run>[1]>>[1]) => {
  const st = stateOf(h.b, h.p, e.g, e.dead), miss = (why: string, x: object) => { if (G.bad++ === 0) G.first = `${why} ${JSON.stringify({ history: h.path, ...x }, (_, v) => (typeof v === "bigint" ? Number(v) : v))}`; };
  for (const t of h.t) { if (t.x === 0n) continue; const m = modelExit(h.b, h.p, t, 0n, 2n, e); if (!m.lands && m.code !== 1077) continue;
    const paid = m.lands ? m.paid : 0n, said = msgOf(() => completeExitOn(st, { pending: t.x, capVal: t.cap }, env, ce));
    if (paid === 0n) { if (m.lands) G.zero++; else if (exitPayout(st, { pending: t.x, capVal: t.cap }).ims === 0n) G.dust++; else G.zeroRound++; } else if (paid === 1n) G.one++; else G.more++;
    if (paid === 0n ? !said.includes(refusal) : said !== "") miss(paid === 0n ? "a payout of 0 was built" : "a paying exit was refused", { t, paid, said });
    else if (paid > 0n && exitPayout(st, { pending: t.x, capVal: t.cap }).paid !== paid) miss("the quote is off", { t, paid }); }
  const s = settleTo(h.b, nav(h.p), e); if (!s) return;
  for (const amount of [1n, 2n, s.jv]) { if (amount === 0n || amount > s.jv) continue; const im = exitIm(h.p, amount); if ("code" in im && im.code !== 1077) continue;
    const paid = "code" in im ? 0n : im.paid, said = msgOf(() => juniorWithdrawOn(st, env, { ...jo, amount })); if (paid === 0n) G.jZero++; else G.jPay++;
    if (paid === 0n ? !said.includes(refusal) : said !== "") miss("junior", { amount, paid, said }); } };

// ---- r16e (council lean-checklist-buffertranche-r2): each user sentence against an integer model of the program over small states (e2e/btranche-sentence-model.ts), not one state
{ const read = (p: string) => fs.readFileSync(new URL(`../${p}`, import.meta.url), "utf8"), flat = (x: string) => x.replace(/\*\*/g, "").replace(/\s+/g, " ");
  const lean = read("Companions/BufferTranche.lean"), md = read("docs/btranche-known-limits.md"), t = run(lean, guardOn), limits = limitsOf(md);
  const at = (o: object) => trancheDisclosure({ ...view(o), foreignShares: 7n });
  const views = [at({ allowFreeze: 1 }), at({ allowFreeze: 1, V: 115_000_000n }), at({ allowFreeze: 0, jPending: 9_999_000n, jUnlock: 1_090n, now: 1_100n }), at({ allowFreeze: 0, jPending: 9_999_000n, jUnlock: 1_090n, now: 1_141n }), at({ decimals: null })];
  const shown = new Set(views.flat().flatMap(sentencesOf)), listed = new Set([...limits.values()].flatMap(sentencesOf));
  const table = read("ci/btranche-sentences.tsv").split("\n").filter((l) => l && !l.startsWith("#")).map((l) => l.split("\t"));
  const text = { client: flat(views.flat().join(" ")), limits: flat([...limits.values()].join(" ")) };
  // a property row: every state agrees, at least one state was reached, and the sentences that lean on it are shown now
  const prop = (id: string, ids: string[], need: string[]) => { const bad = ids.filter((p) => !t[p] || t[p].bad > 0 || t[p].n === 0), gone = need.filter((x) => !text.client.includes(x));
    check(id, bad.length === 0 && gone.length === 0, `${ids.map((p) => `${p} ${t[p]?.n ?? "?"}`).join(", ")} states, ${bad.length} properties contradicted${bad.length ? `: ${bad[0]} ${t[bad[0]]?.first}` : ""}${gone.length ? `; not shown: ${gone[0]}` : ""}`); };
  prop("u31.exit-amount-cap-refusal-rounding", ["exit-amount", "exit-cap", "exit-refusals", "exit-rounding", "charge-residual", "charge-example", "settle-overflow"],
    ["the smaller of two amounts, each rounded down to the atom", "is at least 1 atom but worth less than one InsuranceModule pool share, or pays 0 after the payout rounding (1077;", "both taken as if they had stayed"]);
  prop("u32.payout-0-lands-and-burns", ["exit-zero-lands", "exit-one-atom", "burned-shares-out"],
    ["a completion that lands with an amount of 0 burns the shares in the ticket and pays 0", "An amount of at least 1 atom that pays 0 after the payout rounding is refused (1077) and you keep the shares.", "The burned shares take no part in what the buffer receives later.", "refuses to build a completion that would pay 0"]);
  // the enumeration must be able to fail: each wrong sentence is contradicted by a state, and its text is in neither the client nor the page
  { const held = Object.keys(WRONG).filter((w) => t[w].bad === 0), back = Object.keys(WRONG).filter((w) => [WRONG[w].old].flat().some((o) => o && (text.client.includes(o) || flat(md).includes(o))));
    check("u33.wrong-sentences-refuted-and-gone", held.length === 0 && back.length === 0, `${Object.keys(WRONG).length} wrong sentences: ${held.length} not contradicted${held.length ? ` (${held.join()})` : ""}, ${back.length} still in the client or the page${back.length ? ` (${back.join()})` : ""}`); }
  prop("u34.live-value-0", ["nav-zero", "loss-junior-first", "gain-split", "gain-price"], ["it is 0 while the receipt's shares times the buffer are below the pool's shares"]);
  prop("u35.deposit-rules", ["dep-price", "dep-threshold", "dep-reseed", "dep-deficit", "dep-wiped", "dep-cushion", "dep-minjunior", "dep-release", "dep-inactive", "dep-first-code", "dep-credit", "last-exit"],
    ["a deposit is refused with 1075 when the recorded senior value is 0 after the settle, and with 1081 when it is above 0 and below the recorded senior claim.", "the error code is that of the rule the program checks first"]);
  prop("u36.windows-settle-ops-junior", ["exit-window", "settle-ops", "junior-locked", "junior-final", "junior-notice"],
    ["If you miss that window the ticket expires (1080) and you keep the shares", "a deposit, an exit request, an exit completion, a junior withdrawal or a sync"]);
  // no sentence without a row, no row without a sentence, no property without a sentence
  { const have = { client: shown, limits: listed } as Record<string, Set<string>>, key = (a: string, b: string) => `${a}\t${b}`, rowsOf = new Set(table.map((r) => key(r[0], r[2])));
    const missing = Object.entries(have).flatMap(([src, set]) => [...set].filter((x) => !rowsOf.has(key(src, x))).map((x) => `${src}: ${x}`)), stale = table.filter((r) => !have[r[0]]?.has(r[2])).map((r) => `${r[0]}: ${r[2]}`);
    const used = new Set<string>(), badRow = table.filter((r) => { const [a, b] = r[1].split("; "), free = (x: string) => /^(code-read|display): .{4,}/.test(x) || x === "pointer" || x === "rows"; if (free(a)) return b !== undefined;
      const ids = a.split(","); ids.forEach((x) => used.add(x)); return !ids.every((x) => PROPS[x]) || (b !== undefined && !/^code-read: .{4,}/.test(b)); }), idle = Object.keys(PROPS).filter((p) => !used.has(p));
    const modelled = table.filter((r) => PROPS[r[1].split(/[,;]/)[0]]).length;
    check("u37.every-sentence-has-a-check", missing.length + stale.length + badRow.length + idle.length === 0 && shown.size > 70 && listed.size > 50,
      `${shown.size} disclosure and ${listed.size} limits sentences, ${modelled} of ${table.length} rows name a property (the rest: code read, display or pointer); without a row ${missing.length}, stale ${stale.length}, malformed ${badRow.length}, idle properties ${idle.length}${[...missing, ...stale, ...badRow.map((r) => r[1]), ...idle].slice(0, 2).map((x) => ` | ${x}`).join("")}`); }
  // the test rows the page cites exist, and limits 1 to 11 and 16 have their sentence in the client too
  { const cited: [string, string][] = [["X12.fee-share-in-one-transaction", "e2e/litesvm/btranche-receipt.ts"], ["L10c.model", "e2e/btranche-rw-e2e.ts"], ["L10d.dust-below-par", "e2e/btranche-rw-e2e.ts"], ["W10.dead-share-deficit", "e2e/btranche-findings13-e2e.ts"], ["W10.newcomer-after-deficit-exits", "e2e/btranche-findings13-e2e.ts"], ["W7.reseed-dead-shares-at-0", "e2e/btranche-findings13-e2e.ts"],
      ["Y4.dust-exit", "e2e/btranche-findings11-e2e.ts"], ["Y3.complete-over-shares", "e2e/btranche-findings11-e2e.ts"], ["Y3.complete-over-ss", "e2e/btranche-findings11-e2e.ts"], ["Y4.settle-wrap", "e2e/btranche-findings11-e2e.ts"], ["Y4.wiped-out", "e2e/btranche-findings11-e2e.ts"], ["closed_market_complete_exit_then_close_receipt", "tools/live-svm/tests/btranche_reaped.rs"]];
    const src = new Map([...new Set(cited.map((c) => c[1]))].map((f) => [f, read(f)])), named = [...md.matchAll(/\b[LWYZX]\d+[a-z]?\.[a-z0-9-]+/g)].map((m) => m[0]);
    const noRow = cited.filter(([r, f]) => !md.includes(r) || !(f.endsWith(".rs") ? src.get(f)!.includes(`fn ${r}(`) : src.get(f)!.includes(`"${r}"`))).map((c) => c[0]), unknown = named.filter((n) => !cited.some((c) => c[0] === n));
    const both: [number, string, string][] = [[1, "takes a loss that Core charges", "a loss that Core charges to the buffer is taken from the junior first"], [2, "a new request, which sets a new cap, and wait a full `exitDelay` again", "to exit you make a new request, which sets a new cap, and wait 40 slots again"], [3, "A deposit that is not a re-seed is priced at the value Core has charged", "A deposit that is not a re-seed is priced at the value Core has charged"],
      [4, "is refused (1090)", "is refused (1090)"], [5, "1081: real stakers hold shares and the recorded senior value, after the settle, is above 0 and below the recorded senior claim", "with 1081 when it is above 0 and below the recorded senior claim"], [6, "single open position", "single open position"], [7, "An amount of 0 is not refused", "An amount of 0 is not one of those refusals"], [8, "allowFreeze == 1", "allowFreeze 1"],
      [9, "takes the stakers' value and the junior together", "can take the stakers' value and the junior together"], [10, "less than one InsuranceModule share's value plus 1 atom", "less than one InsuranceModule share's value plus 1 atom"], [11, "can make later payouts revert while its buffer is nonzero", "can make later payouts revert while its buffer is nonzero"], [16, "Do not count on fee income", "Do not count on fee income"]];
    const off = both.filter(([n, a, b]) => !flat(limits.get(n) ?? "").includes(a) || !text.client.includes(b)).map((x) => x[0]);
    check("u38.cited-rows-exist-and-limits-match", noRow.length === 0 && unknown.length === 0 && off.length === 0 && limits.size === 12, `${cited.length} cited rows, missing ${noRow.length}${noRow.length ? ` (${noRow.join()})` : ""}, cited but not listed here ${unknown.length}${unknown.length ? ` (${unknown.join()})` : ""}; ${limits.size} limits stated in both texts, off: ${off.length ? off.join() : "none"}`); }
  { const p = pins(), wrong = p.filter((x) => !x.ok), ops = settlingOps(lean);
    check("u39.model-matches-on-chain-rows", p.length === 13 && wrong.length === 0 && ops.settles.length === 6, `${p.length} groups of numbers reproduced by the model (12 from on-chain rows, 1 from the council's separate model), ${wrong.length} off${wrong.length ? `: ${wrong[0].row} ${wrong[0].got}` : ""}; settling handlers in the Lean source: ${ops.settles.join(", ")}`); }
  // r16f (council lean-checklist-buffertranche-r3 finding 1): the past of a field. The states come from sequences of operations, exits among them; the user text names the recorded field and
  // the condition, and carries no word that tells its past (the wording guard is a guard on words; what is true is the enumeration's part)
  { const f = finding1(), told = [...shown, ...listed].filter((x) => /\brestor|\bunrestor|\bdeficit|\bback at\b/i.test(x)), byHist = ["w-claim", "w-1081-loss", "w-1081-ends", "w-stayers", "w-escape-part", "w-price"].filter((w) => !t[w].first.includes('"history"'));
    check("u40.histories-with-exits", HIST.small > 10_000 && HIST.real > 1_000 && HIST.exits > 1_000 && HIST.alone > 100 && t.reader.n > 1_000 && t.reader.bad === 0 && byHist.length === 0 && f.cap === 50_000_000n && f.bySentence === 69_999_151n && told.length === 0,
      `${HIST.small} states of short histories and ${HIST.real} of seeded ones with the program's constants (${HIST.exits} after an exit, ${HIST.alone} after a last exit); with no exit in the past claim = value + unrestored loss in ${t.reader.n - t.reader.bad} of ${t.reader.n} states, over all histories it fails in ${t["w-claim"].bad} of ${t["w-claim"].n}, first: ${t["w-claim"].first}; the council's case [${f.history}]: cap ${U(f.cap)}, ${U(f.bySentence)} by the old sentence; sentences that tell a field's past: ${told.length}${told.length ? ` (${told[0].slice(0, 160)})` : ""}`); } }

// u41: over the histories the client refuses the exits whose model payout is 0 and builds the ones that pay (the sentence "This client works out the payout ..." rests on it)
check("u41.client-refuses-payout-0", G.bad === 0 && G.zero > 100 && G.zeroRound > 100 && G.one > 100 && G.more > 1_000 && G.jZero > 100 && G.jPay > 1_000,
  `tickets of the histories: ${G.zero} with a ledger amount of 0, ${G.zeroRound} that the pool rounds to 0 and ${G.dust} below one pool share (both 1077): each one throws; ${G.one} that pay 1 atom and ${G.more} that pay more are built; junior withdrawals: ${G.jZero} pay 0 and throw, ${G.jPay} pay and are built; wrong ${G.bad}${G.bad ? `, first: ${G.first}` : ""}`);
{ // u42: the boundary with the program's constants, on both ways to 0 (the ledger amount, the pool's rounding), and the stale-books case
  const M = 1_000_000n, lossy = stateOf({ sv: 75n * M, claim: 100n * M, jv: 0n, jclaim: 40n * M, ss: 100n * M }, { r: 75n * M, T: 75n * M + 1_000n, B: 75n * M + 1_000n, live: true }, 8000n, 1000n);
  const w9 = stateOf({ sv: 112_999_437n, claim: 160_000_000n, jv: 44_998_999n, jclaim: 44_998_999n, ss: 160_000_000n }, { r: 280_354_357n, T: 280_355_357n, B: 157_999_000n, live: true }, 8000n, 1000n);   // books of the on-chain row W9.exit-pays-0
  const go = (s: PayoutState, x: bigint, cap = x) => { const said = msgOf(() => completeExitOn(s, { pending: x, capVal: cap }, env, ce)); return `${exitPayout(s, { pending: x, capVal: cap }).paid}${said.includes(refusal) ? "x" : said ? "?" : "ok"}`; };
  const emptied = { ...lossy, buffer: 0n }, closed = stateOf({ sv: 100n, claim: 100n, jv: 40n, jclaim: 40n, ss: 1_100n }, { r: 500n, T: 500n, B: 140n, live: false }, 8000n, 1000n);
  const got = { ledger: [go(lossy, 1n), go(lossy, 2n)], rounding: [go(w9, 2n), go(w9, 3n)], cap: [go(lossy, 50n * M, 0n), go(lossy, 50n * M, 1n)], emptied: go(emptied, 50n * M), closed: go(closed, 100n) };
  const raw = completeExitUnsafe(env, ce); let ix: typeof raw | null = null; try { ix = completeExitOn(lossy, { pending: 2n, capVal: 2n }, env, ce).ix; } catch { /* the row fails below */ }
  const same = ix !== null && ix.data.equals(raw.data) && ix.data[0] === BIX.CompleteExit && ix.keys.length === raw.keys.length && ix.keys.every((x, i) => x.pubkey.equals(raw.keys[i].pubkey) && x.isSigner === raw.keys[i].isSigner && x.isWritable === raw.keys[i].isWritable);
  const j = [1n, 2n].map((amount) => msgOf(() => juniorWithdrawOn(w9, env, { ...jo, amount })).includes(refusal)), said = msgOf(() => completeExitOn(lossy, { pending: 1n, capVal: 1n }, env, ce));
  check("u42.payout-boundary", got.ledger.join() === "0x,1ok" && got.rounding[0] === "0x" && got.rounding[1].endsWith("ok") && got.cap.join() === "0x,1ok" && got.emptied === "0x" && got.closed === "0x" && same && j[0] && !j[1]
    && said.includes("Cancel the request or let the ticket expire: you keep the shares.") && msgOf(() => completeExitOn(lossy, { pending: 0n, capVal: 0n }, env, ce)).includes("no exit request"),
    `payout and result (x = refused, ok = built): 1 / 2 shares at a price of 0.75 ${got.ledger.join(" / ")}; on the books of W9 2 / 3 shares ${got.rounding.join(" / ")}; cap 0 / 1 ${got.cap.join(" / ")}; stored books with an emptied buffer ${got.emptied}, closed market ${got.closed}; junior of 1 / 2 atoms on W9 ${j.map((x) => (x ? "refused" : "built")).join(" / ")}; the message: ${said}`); }
async function u43() { // u43: the app builders read the chain themselves and return no instruction without it: the old call form, a missing account and a cfg that is not one all fail
  const fails = async (f: () => Promise<unknown>) => { try { await f(); return false; } catch { return true; } }, conn = (r: unknown[]) => ({ getMultipleAccountsInfo: async () => r }) as any, junk = { owner: k(), data: Buffer.alloc(8) };
  const r = [await fails(() => (completeExit as any)(env, ce)), await fails(() => (juniorWithdraw as any)(env, { ...jo, amount: 5n })), await fails(() => completeExit(conn([null, null, null, null, null]), env, ce)), await fails(() => completeExit(conn([junk, junk, junk, junk, junk]), env, ce)), await fails(() => juniorWithdraw(conn([junk, junk, junk, junk]), env, { ...jo, amount: 5n }))];
  check("u43.no-instruction-without-the-chain-state", r.every(Boolean) && juniorWithdrawUnsafe(env, { ...jo, amount: 5n }).data.readBigUInt64LE(1) === 5n, `${r.filter(Boolean).length} of ${r.length} calls without a readable state are refused`); }

{ // u44: the quote follows the money through the InsuranceModule's pool: on random books and pools the client quotes exactly the shares that the model (which does not import the client) mints,
  // refuses what it refuses, and quotes fewer shares than the bare share price gives when a pool share is worth many atoms. The repro is deposit #73 of the e2e random run, seed 20261224.
  let x = 7n; const rnd = (n: bigint) => { x = (x * 6364136223846793005n + 1442695040888963407n) % 2n ** 64n; return (x >> 20n) % n; }, dead = 1_000n;
  const code: Record<string, number[]> = { "zero-shares": [103, 1074], "wiped-out": [508, 1075, 103, 1074], "deficit-open": [508, 1081, 103, 1074], "price-guard": [1090], "below-dead-shares": [508, 103, 1074], "junior-cushion": [1069], "pool-rounding": [1079] };
  const seen: Record<string, number> = {}, bad: string[] = []; let lands = 0, fewer = 0;
  for (let i = 0; i < 60_000; i++) {
    const T = i % 50 === 0 ? 0n : dead + 1n + rnd(10n ** (3n + rnd(6n))), B = T === 0n ? rnd(3n) * rnd(10n ** 6n) : rnd(20n) === 0n ? 0n : (T * (1n + rnd(10n ** (1n + rnd(7n))))) / (1n + rnd(20n)), r = T === 0n ? 0n : rnd(4n) === 0n ? rnd(T - dead + 1n) : T - dead;
    const p = { r, T, B, live: true, active: true }, V = nav(p), sv = rnd(3n) === 0n ? rnd(V + 1n) : (V * (1n + rnd(83n))) / 100n, jv = V - sv, ss = rnd(6n) === 0n ? dead * rnd(2n) : dead + 1n + rnd(10n ** (1n + rnd(8n)));
    const b = { sv: ss === 0n ? 0n : sv, claim: ss === 0n ? 0n : rnd(8n) === 0n ? sv + rnd(1_000n) : sv, jv: ss === 0n ? V : jv, jclaim: ss === 0n ? V : jv, ss }, amount = 1n + rnd(10n ** (1n + rnd(9n)));
    const q = stakerQuoteOf(cfgKey, view({ version: 8, sv: b.sv, claim: b.claim, jv: b.jv, jclaim: b.jclaim, seniorShares: ss, V, poolState: { imShares: r, totalShares: T, buffer: B } }), []), m = mintQuote(q.books, amount), full = mintQuote({ ...q.books, pool: undefined }, amount);
    const d = modelDeposit(b, p, { amount, minShares: m.minShares, minJunior: 0n, jPending: 0n, usable: false, minBps: 2_000n }, { g: 8_000n, dead, max: 2n ** 64n - 1n });
    const same = d.lands ? m.refusal === null && m.shares === d.minted && m.credit === d.credit : m.refusal !== null && code[m.refusal].includes(d.code);
    if (!same) bad.push(`${JSON.stringify({ b, p, amount }, (_, v) => (typeof v === "bigint" ? `${v}` : v))}: client ${m.shares} ${m.refusal}, model ${d.lands ? d.minted : d.code}`);
    if (d.lands) { lands++; if (m.shares < full.shares) fewer++; } else seen[m.refusal ?? "none"] = (seen[m.refusal ?? "none"] ?? 0) + 1;
  }
  check("u44.quote-through-the-pool", bad.length === 0 && lands > 3_000 && fewer > 500 && Object.keys(code).every((c) => (seen[c] ?? 0) > 20), `60000 random books and pools: ${lands} deposits land with exactly the quoted shares, ${fewer} of them with fewer than the bare share price gives; refusals ${JSON.stringify(seen)}; ${bad.length} differ${bad.length ? ": " + bad.slice(0, 2).join(" | ") : ""}`);
  const dear = stakerQuoteOf(cfgKey, view({ version: 8, sv: 0n, claim: 0n, seniorShares: 0n, jv: 100_000_000n, poolState: { imShares: 10_000n, totalShares: 1_001_000n, buffer: 10_010_000_000n } }), []), a = { receipt: k(), freshReceipt: true, owner: k(), sourceToken: k() };
  let why = ""; try { stakerDeposit(env, dear, { ...a, amount: 1_009_999n }); } catch (e) { why = String((e as Error).message); }
  const near = stakerDeposit(env, dear, { ...a, amount: 10_009_999n }), forced = stakerDeposit(env, dear, { ...a, amount: 1_009_999n, minShares: 1n });
  check("u45.a-dear-pool-share", why.includes("rounds this amount down to full pool shares") && near.mint.credit === 10_000_109n && near.mint.shares === 9_999_109n && near.mint.lossAtoms === 10_890n && near.minShares === ((10_008_999n * 9_950n) / 10_000n) && forced.ix.data.readBigUInt64LE(9) === 1n,
    `a pool share worth 10000 atoms, 1% of the pool the tranche's: a deposit of 1.009999 would lose 0.98% and is not built (${why}); one of 10.009999 is quoted ${near.mint.shares} shares, ${near.mint.lossAtoms} atoms of rounding shown, minShares ${near.minShares}`); }

// a market that is closed (no account at its address): the program settles to a live value of 0 before it pays the junior, so nothing of it can leave
const clockAt = (slot: bigint) => { const b = Buffer.alloc(40); b.writeBigUInt64LE(slot, 0); return b; };
async function u10c() {
  const cfgAt = k(), pool = k(), rec = k(), im = k(), c = Buffer.alloc(BT_CFG_SIZE), p = Buffer.alloc(INS_POOL_SIZE), r = Buffer.alloc(MODULE_INS_RECEIPT_SIZE);
  c.writeUInt32LE(0x46435442, 0); c[5] = BT_VERSION; p.writeUInt32LE(MAGIC.INS_POOL, 0); r.writeUInt32LE(MAGIC.INS_RECEIPT, 0);
  [k(), im, pool, k(), k(), k(), k(), k(), k(), k(), rec].forEach((x, i) => x.toBuffer().copy(c, 8 + 32 * i));
  for (const [o, v] of [[368, 2000n], [376, D], [456, W], [400, 60n], [408, 60n], [416, 40n], [424, 5_000n], [464, 40n]] as const) c.writeBigUInt64LE(v, o);   // sv, claim 60; jv, jclaim 40; 5,000 senior shares
  const at = (x: PublicKey) => (x.equals(SYSVAR_CLOCK_PUBKEY) ? { data: clockAt(1_000n), owner: k() } : x.equals(cfgAt) ? { data: c, owner: env.prog } : x.equals(pool) ? { data: p, owner: im } : x.equals(rec) ? { data: r, owner: im } : null);
  const t = await readTranche({ getAccountInfo: async (x: PublicKey) => at(x), getMultipleAccountsInfo: async (xs: PublicKey[]) => xs.map(at), getSlot: async () => 1_000 } as any, cfgAt, env.prog);
  check("u10c.nothing-of-the-junior-leaves-a-closed-market", t.gate === GATE.final && t.V === 0n && t.juniorWithdrawable === 0n && t.juniorKept === 0n, `books 60/40, no market account: withdrawable ${t.juniorWithdrawable}, kept ${t.juniorKept} (want 0, 0)`);
}

// what stands at the tranche's receipt key counts only when it is the tranche's own InsuranceModule receipt (the program's `ownReceipt`); a cfg counts only
// under its own program; and a market made again on another dex pays nothing out
async function u10d() {
  const cfgAt = k(), pool = k(), recAt = k(), im = k(), core = k(), dex = k(), market = k(), pda = deriveTranchePda(env.prog, cfgAt)[0], amount = 400n * 10n ** 6n;
  const c = Buffer.alloc(BT_CFG_SIZE), p = Buffer.alloc(INS_POOL_SIZE), m = Buffer.alloc(MARKET_SIZE);
  c.writeUInt32LE(0x46435442, 0); c[5] = BT_VERSION; [core, im, pool, market, dex, k(), k(), k(), k(), k(), recAt].forEach((x, i) => x.toBuffer().copy(c, 8 + 32 * i));
  for (const [o, v] of [[368, 2000n], [376, D], [456, W]] as const) c.writeBigUInt64LE(v, o);   // empty books, as before the first deposit
  p.writeUInt32LE(MAGIC.INS_POOL, 0); p.writeBigUInt64LE(1_010_000_000n, 16); core.toBuffer().copy(p, 24); dex.toBuffer().copy(p, 56); p.writeBigUInt64LE(7n, 160);
  m.writeUInt32LE(MAGIC.MARKET, 0); m.writeBigUInt64LE(7n, MktOff.marketId); dex.toBuffer().copy(m, MktOff.dex); m.writeBigUInt64LE(1_010_000_000n, MktOff.buffer);
  const receipt = (o: { pool?: PublicKey; owner?: PublicKey; size?: number; marker?: number } = {}) => { const r = Buffer.alloc(MODULE_INS_RECEIPT_SIZE); r.writeUInt32LE(o.marker ?? MAGIC.INS_RECEIPT, 0); r.writeBigUInt64LE(1_000_000_000n, 8); (o.pool ?? pool).toBuffer().copy(r, 16); (o.owner ?? pda).toBuffer().copy(r, 48); return r.subarray(0, o.size ?? r.length); };
  const read = async (r: Buffer, owner: PublicKey, cfgOwner = env.prog) => {
    const at = (x: PublicKey) => (x.equals(SYSVAR_CLOCK_PUBKEY) ? { data: clockAt(1_000n), owner: k() } : x.equals(cfgAt) ? { data: c, owner: cfgOwner } : x.equals(pool) ? { data: p, owner: im } : x.equals(recAt) ? { data: r, owner } : x.equals(market) ? { data: m, owner: core } : null);
    return readTranche({ getAccountInfo: async (x: PublicKey) => at(x), getMultipleAccountsInfo: async (xs: PublicKey[]) => xs.map(at), getSlot: async () => 1_000 } as any, cfgAt, env.prog); };
  const builds = (q: ReturnType<typeof stakerQuoteOf>) => { try { stakerDeposit({ ...env, cfg: cfgAt }, q, { receipt: k(), freshReceipt: true, owner: k(), sourceToken: k(), amount }); return true; } catch { return false; } };
  const own = await read(receipt(), im), ownBuilds = builds(stakerQuoteOf(cfgAt, own, []));
  check("u10d.the-tranches-own-receipt-counts", own.V === 1_000_000_000n && own.poolState.imShares === 1_000_000_000n && own.foreignShares === 9_999_000n && ownBuilds, `value ${own.V}, shares ${own.poolState.imShares}, shares of others ${own.foreignShares}, a deposit of 400 is ${ownBuilds ? "built" : "refused"}`);
  const bad: string[] = [];
  const cases: [string, Buffer, PublicKey][] = [["the creator's own receipt", receipt({ owner: k() }), im], ["a receipt of another pool", receipt({ pool: k() }), im], ["an account of another program", receipt(), k()], ["a short account", receipt({ size: 127 }), im], ["another marker", receipt({ marker: 1 }), im], ["an empty account", Buffer.alloc(0), im]];
  for (const [what, r, owner] of cases) try {
    const t = await read(r, owner), q = stakerQuoteOf(cfgAt, t, []), built = builds(q);
    if (t.V !== 0n || t.poolState.imShares !== 0n || t.juniorKept !== 0n || t.juniorWithdrawable !== 0n || q.books.L.jv !== 0n || t.foreignShares !== 1_009_999_000n || built) bad.push(`${what}: value ${t.V}, junior ${q.books.L.jv}, deposit ${built ? "built" : "refused"}`);
  } catch (x) { bad.push(`${what}: ${(x as Error).message}`); }
  check("u10d.nothing-else-at-that-key-counts", bad.length === 0, `${cases.length} other accounts at the receipt key: value 0, no junior shown, no deposit built${bad.length ? "; WRONG: " + bad.join(" | ") : ""}`);
  let why = ""; try { await read(receipt(), im, k()); } catch (x) { why = String((x as Error).message); }
  check("u10d.a-cfg-of-another-program-is-refused", why.includes("not an account of the tranche program"), why || "it was read");
  for (const [o, v] of [[416, 1_000_000_000n], [464, 1_000_000_000n]] as const) c.writeBigUInt64LE(v, o);   // the junior is in, no senior
  m[MktOff.status] = STATUS_RESOLVED; const same = await read(receipt(), im); k().toBuffer().copy(m, MktOff.dex); const other = await read(receipt(), im);
  check("u10d.a-market-on-another-dex-pays-nothing-out", same.juniorWithdrawable === 1_000_000_000n && other.V === 1_000_000_000n && other.juniorWithdrawable === 0n, `withdrawable ${same.juniorWithdrawable} on the pool's dex, ${other.juniorWithdrawable} on another; the books' value stays ${other.V}`);
}

u43().then(u10c).then(u10d).then(() => {
  const failed = rows.filter((x) => !x.ok).length;
  console.log(`\nBTRANCHE CLIENT UNIT: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}, (e) => { console.log(`FAIL u43.fatal: ${e?.message ?? e}`); process.exit(1); });
