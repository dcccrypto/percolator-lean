/** Random mixes of Launcher, PushFeed, FeedRelay, RiskController, InsuranceModule and Core, with a second ledger beside them: nobody gets more than he is owed, everybody gets out, the vault equals the records. SEED, RUNS, STEPS. Written by the risk seat of the review of 24 Dec 2026. */
import { Keypair, PublicKey } from "@solana/web3.js";
import { UserWorld, type User } from "./userworld.js";
import { U, TOKEN, type Owner } from "./world.js";
import * as rc from "../../client/risk.js";
import * as core from "../../core2/index.js";
const SEED = Number(process.env.SEED ?? 1), RUNS = Number(process.env.RUNS ?? 4), STEPS = Number(process.env.STEPS ?? 260), VOL = Number(process.env.VOL ?? 1);
let S = SEED * 7919 + 13; const rnd = () => { S = (S * 1103515245 + 12345) % 2147483648; return S / 2147483648; }, ri = (n: number) => Math.floor(rnd() * n), pick = <T,>(a: T[]) => a[ri(a.length)];
const tot: Record<string, number> = {}, refusals: Record<string, number> = {}; const hit = (k: string, n = 1) => { tot[k] = (tot[k] ?? 0) + n; };
const bad: string[] = []; const flag = (s: string) => { bad.push(s); if (bad.length < 40) console.log("BAD " + s); };
let worstUp = 0n, worstDown = 0n, worstRes = 0n;
for (let run = 0; run < RUNS; run++) {
  const W = new UserWorld(), f = W.newFeed(40_000n * U); let p = U; W.all(f, p);
  const lpMoney = BigInt(pick([3000, 20_000, 50_000])) * U, u: User = W.userMarket(f, lpMoney, { maxOi: 40_000n * U }), M = W.mkt(u), C = u.l.creator; W.wait(1);
  const traders: Owner[] = Array.from({ length: 6 }, () => W.owner(BigInt(pick([200, 1500, 8000])) * U)), lp: any = { pfl: u.lp }, all: any[] = [lp, ...traders];
  let injected = lpMoney + traders.reduce((a, t) => a + W.of ? a + W.equity(t) : a, 0n);
  const staked = rnd() < 0.8, seed = staked ? W.stake(u.l, U) : null; if (seed) injected += U; const stk: any[] = []; const pay = W.payees(u.l);
  // my ledger: what each portfolio is owed, fees not taken off (an upper bound), and the fees the market booked
  const owed = all.map((o) => W.equity(o)), fees = { n: 0n }; let ops = 0, cutSeen = false, status = 0;
  const eff = (k: PublicKey) => { const l = core.parsePortfolio(W.data(k)).legs.find((x) => x.market.equals(M) && x.side !== 0); if (!l) return 0n; const m = core.parseMarket(W.data(M)); const long = l.sideName === "long", oi = long ? m.oiLong : m.oiShort, raw = long ? m.rawBasisLong : m.rawBasisShort; const e = raw <= oi ? l.rawBasis : (l.rawBasis * oi) / raw; if (raw > oi) cutSeen = true; return long ? e : -e; };
  const rew = () => W.of(M, "rewardAccrued"), mark = () => W.mark(u);
  const crank = () => { const q = all.map((o) => eff(o.pfl)), m0 = mark(), s = W.crankUser(u); if (s.ok) { const d = mark() - m0; all.forEach((_, i) => { owed[i] += (q[i] * d) / U; }); hit("crank"); } else ref("crank", s); };
  const ref = (k: string, s: any) => { const c = `${k}:${s.code}`; refusals[c] = (refusals[c] ?? 0) + 1; };
  const book = (i: number, j: number, buy: boolean, q: bigint, px: bigint) => { const d = (q * (mark() - px)) / U; owed[i] += buy ? d : -d; owed[j] -= buy ? d : -d; };
  const fill = (s: any) => { const e = s.logs.filter((l: string) => l.startsWith("Program log: 0x")).map((l: string) => l.slice(13).split(", ").map((h: string) => BigInt(h))).filter((x: bigint[]) => x[0] === 152n).at(-1); return e as bigint[]; };
  const withRef = (o: Owner, ixs: any[]) => ixs;
  const poolTrade = (i: number, buy: boolean, q: bigint, ro: boolean) => { const o = all[i]; const r0 = rew(), chk = !ro || rnd() < 0.5; const s = W.send([...(chk ? [W.checkIx(u)] : []), W.orderIx(u, o, buy, q, ro)], [o.kp]); if (!s.ok) { ref(ro ? "close" : "open", s); return false; } const e = fill(s); book(i, 0, buy, e[1], e[2]); fees.n += rew() - r0; hit(ro ? "poolClose" : "poolOpen"); return true; };
  const settle = (i: number) => { const o = all[i]; if (!W.marketsOf(o.pfl).length) return true; const s = W.send(W.refreshIx(o)); return s.ok; };
  const liq = (i: number) => { const o = all[i]; const b0 = W.of(M, "buffer"); const s = W.send(core.liquidatePortfolio(W.core, { dex: W.dex, portfolio: o.pfl, markets: [M] })); if (s.ok) { hit(i ? "bankruptTrader" : "bankruptLP"); hit("bufferPaid$", Number(b0 - W.of(M, "buffer")) / 1e6); owed[i] = W.equity(o); } else if (process.env.VERBOSE) ref("liq", s); return s.ok; };
  const checkAll = (tag: string) => {
    if (!W.conserved()) flag(`run ${run} ${tag}: vault differs from the records`);
    all.forEach((o, i) => { if (!settle(i)) { liq(i); return; } const e = W.equity(o), d = e - owed[i], eps = BigInt(20 + 12 * ops) * (1n + p / U); if (d > worstUp) worstUp = d; if (d > eps) { flag(`run ${run} ${tag}: portfolio ${i} has ${d} more than it is owed (${e} / ${owed[i]})`); } if (d > 0n || cutSeen) owed[i] = d > 0n ? owed[i] : owed[i]; });
  };
  const px = () => { const r = rnd(); if (r < 0.06 * VOL) { const j = 1 + (rnd() - 0.45) * 0.9; p = BigInt(Math.max(20_000, Math.floor(Number(p) * j))); hit("jump"); } else p = BigInt(Math.max(20_000, Math.floor(Number(p) * (1 + (rnd() - 0.5) * 0.03 * VOL)))); if (p > 60n * U) p = 60n * U; };
  const post = () => { const n = () => (p * BigInt(9985 + ri(30))) / 10_000n, a: (bigint | null)[] = [n(), n(), n()]; const r = rnd(); if (r < 0.1) a[ri(3)] = null; else if (r < 0.2) a[ri(3)] = p * 3n; for (let i = 0; i < 3; i++) if (a[i] !== null) W.send(W.postIx(i, u.feed, a[i]!), [W.pushers[i]]); };
  for (let st = 0; st < STEPS && status === 0; st++) {
    ops++; const r = ri(100);
    if (r < 40) { px(); for (let k = ri(8) + 1; k--;) { W.wait(3 + ri(14)); post(); crank(); } }
    else if (r < 42) { W.wait(120 + ri(900)); hit("outage"); if (rnd() < 0.5) px(); }
    else if (r < 43 && st > STEPS * 0.6) { W.wait(4600); hit("longOutage"); if (rnd() < 0.6) { const s = W.send(W.windDownIx(M)); if (s.ok) hit("windDown"); } }
    else if (r < 58) { const i = 1 + ri(6), b = rnd() < 0.5; poolTrade(i, b, BigInt(Math.max(1, Math.floor((rnd() * 0.5 * Number(lpMoney)) / Number(mark()) * 1e6))), false); }
    else if (r < 68) { const c = all.map((_, i) => i).filter((i) => i && eff(all[i].pfl) !== 0n); if (c.length) { const i = pick(c), e = eff(all[i].pfl), n = e < 0n ? -e : e; poolTrade(i, e < 0n, rnd() < 0.5 ? rc.U64_MAX : n / 3n + 1n, true); } }
    else if (r < 75) { const i = 1 + ri(6), j = 1 + ri(6); if (i !== j) { const q = BigInt(Math.max(1, Math.floor(rnd() * 3e9 / Number(mark()) * 1e6))), s = W.send(W.tradeIx(M, all[i], all[j], q), [all[i].kp, all[j].kp]); if (s.ok) hit("p2p"); else ref("p2p", s); } }
    else if (r < 79) { const i = 1 + ri(6), o = all[i]; if (settle(i)) { const b = core.parsePortfolio(W.data(o.pfl)), a = b.capital / BigInt(1 + ri(4)); if (a > 0n) { const s = W.send(core.withdrawCollateral(W.core, { dex: W.dex, mint: W.mint, vault: W.vault, portfolio: o.pfl, owner: o.kp.publicKey, destToken: o.tok, amount: a, markets: W.marketsOf(o.pfl) }), [o.kp]); if (s.ok) { owed[i] -= a; hit("withdraw"); } else ref("withdraw", s); } } }
    else if (r < 82) { const i = 1 + ri(6), o = all[i], a = W.balance(o.tok); if (a > 0n) { const s = W.send(W.payIx(6, o.pfl, o.kp.publicKey, o.tok, a), [o.kp]); if (s.ok) { owed[i] += a; hit("deposit"); } } }
    else if (r < 86) { const i = ri(7); if (!settle(i)) liq(i); }
    else if (r < 89) { const a = lpMoney / BigInt(5 + ri(20)); if (rnd() < 0.3) { const t = W.token(C.publicKey, a); W.must(W.payIx(6, u.lp, C.publicKey, t, a), [C]); owed[0] += a; injected += a; hit("lpDeposit"); } else { settle(0); const t = W.token(C.publicKey, 0n), s = W.send(rc.lpWithdraw(W.rc, { cfg: u.rcfg, percolator: W.core, dex: W.dex, market: M, lpPortfolio: u.lp, rcPda: u.rcPda, lpAuth: C.publicKey, destTok: t, mint: W.mint, vault: W.vault, tokenProgram: TOKEN, amount: a } as any), [C]); if (s.ok) { owed[0] -= a; hit("lpWithdraw"); } else ref("lpWithdraw", s); } }
    else if (r < 93) { if (stk.length < 3 && rnd() < 0.5 && W.of(M, "status") === 0n) { const a = BigInt(5 + ri(2000)) * U, x = W.staker(u.l, a), s = W.send([x.new_, x.put()], [x.receipt, x.k]); if (s.ok) { injected += a; stk.push({ x, put: a, req: false }); hit("stake"); } else ref("stake", s); } else if (stk.length) { const y = pick(stk); if (!y.req) { const s = W.send(y.x.ask(y.x.shares()), [y.x.k]); if (s.ok) { y.req = true; hit("ask"); } else ref("ask", s); } else { const s = W.send(y.x.take(y.x.shares()), [y.x.k]); if (s.ok) { hit("take"); stk.splice(stk.indexOf(y), 1); } else ref("take", s); } } }
    else if (r < 97) { const a = rew(), bf = W.of(M, "buffer"), pr = W.balance(pay.protocol), cr = W.balance(pay.creator), sh = W.get(u.l.pool) ? core.parseInsPool(W.data(u.l.pool)).totalShares : 0n; const s = W.send(W.distributeIx(u.l, pay)); if (s.ok) { hit("distribute"); const dp = W.balance(pay.protocol) - pr, dc = W.balance(pay.creator) - cr, db = W.of(M, "buffer") - bf, P = (a * 3000n) / 10_000n, B = (a * 2000n) / 10_000n, on = sh >= 1_000_000n; if (dp + dc + db !== a || rew() !== 0n || db !== (on ? B : 0n) || dp !== P + (on ? 0n : B)) flag(`run ${run} payout ${a}: ${dp}/${dc}/${db} shares ${sh}`); if (on) hit("distributeToPool"); } else ref("distribute", s); }
    else { const i = 1 + ri(6), k = rc.deriveTakerRec(W.rc, u.rcfg, all[i].pfl)[0]; if (W.get(k)) { const s = W.send(rc.syncRec(W.rc, { cfg: u.rcfg, takerPortfolio: all[i].pfl, market: M })); if (s.ok) hit("sync"); } }
    status = Number(W.of(M, "status")); if (st % 8 === 0 || status) checkAll(`step ${st} op ${r}`);
  }
  hit(`ended-as-${status}`);
  // ---- everybody leaves. First as they would: through the pool at a price that has settled.
  if (status === 0) { let n = 0; while (mark() !== p && n++ < 900) { W.wait(5); W.all(u.feed, p); crank(); if (n % 20 === 0) for (let i = 0; i < 7; i++) if (!settle(i)) liq(i); if (Number(W.of(M, "status"))) break; } }
  for (let turn = 0; turn < 3 && Number(W.of(M, "status")) === 0; turn++) for (let i = 1; i < 7; i++) { if (eff(all[i].pfl) === 0n) continue; if (!settle(i)) { liq(i); continue; } const l = eff(all[i].pfl); if (l !== 0n) { const ok = poolTrade(i, l < 0n, rc.U64_MAX, true); hit(ok ? "exitByPool" : "exitByPoolRefused"); } }
  const left = traders.filter((o) => eff(o.pfl) !== 0n || W.leg(o.pfl, M) >= 0).length; if (left) hit("leftForWindDown", left);
  if (Number(W.of(M, "status")) === 0) { W.wait(4600); const s = W.send(W.windDownIx(M)); if (!s.ok) flag(`run ${run}: wind-down refused ${s.code}`); }
  checkAll("wind-down"); const oi0 = W.of(M, "oiLong") + W.of(M, "oiShort"); void oi0;
  for (let i = 0; i < 7; i++) { if (eff(all[i].pfl) === 0n && !core.parsePortfolio(W.data(all[i].pfl)).legs.some((l) => l.market.equals(M) && l.side !== 0)) continue; if (!settle(i)) { if (!liq(i)) flag(`run ${run}: portfolio ${i} neither settles nor closes`); continue; } const s = W.send(W.clearIx(M, all[i].pfl)); if (!s.ok) flag(`run ${run}: position ${i} cannot be cleared: ${s.code}`); }
  for (let i = 1; i < 7; i++) { const k = rc.deriveTakerRec(W.rc, u.rcfg, all[i].pfl)[0]; if (W.get(k)) { const s = W.send(rc.syncRec(W.rc, { cfg: u.rcfg, takerPortfolio: all[i].pfl, market: M })); if (!s.ok) flag(`run ${run}: record ${i}: ${s.code}`); } }
  { const s = W.send(W.resolveIx(M)); if (!s.ok) flag(`run ${run}: resolve ${s.code}`); const n = W.of(M, "resolvedNum"), d = W.of(M, "resolvedDen"); if (d > 0n && n < d) { hit("haircut"); } }
  for (const o of all) for (;;) { const at = W.leg(o.pfl, M); if (at < 0) break; const s = W.send(W.claimIx(M, o.pfl)); if (!s.ok) { flag(`run ${run}: claim ${s.code}`); break; } }
  all.forEach((o, i) => { const e = W.equity(o), d = e - owed[i], eps = BigInt(50 + 14 * ops) * (1n + p / U); if (d > eps) flag(`run ${run} end: portfolio ${i} has ${d} more than owed`); if (d < worstDown) worstDown = d; });
  // the money goes out
  let out = 0n; traders.forEach((o, i) => { const a = core.parsePortfolio(W.data(o.pfl)).capital; if (a > 0n) { const s = W.send(core.withdrawCollateral(W.core, { dex: W.dex, mint: W.mint, vault: W.vault, portfolio: o.pfl, owner: o.kp.publicKey, destToken: o.tok, amount: a, markets: [] }), [o.kp]); if (!s.ok) flag(`run ${run}: trader ${i} cannot withdraw ${a}: ${s.code}`); } if (W.equity(o) !== 0n) flag(`run ${run}: trader ${i} leaves ${W.equity(o)} behind`); });
  { const a = core.parsePortfolio(W.data(u.lp)).capital; if (a > 0n) { const t = W.token(C.publicKey, 0n), s = W.send(rc.lpWithdraw(W.rc, { cfg: u.rcfg, percolator: W.core, dex: W.dex, market: M, lpPortfolio: u.lp, rcPda: u.rcPda, lpAuth: C.publicKey, destTok: t, mint: W.mint, vault: W.vault, tokenProgram: TOKEN, amount: a } as any), [C]); if (!s.ok) flag(`run ${run}: the pool cannot withdraw ${a}: ${s.code}`); else hit("lpOut"); } }
  W.wait(151); for (const y of [...stk, ...(seed ? [{ x: seed, req: false, put: U }] : [])]) { if (W.of(M, "buffer") === 0n) { hit("stakerWiped"); continue; } if (!y.req) { const s = W.send(y.x.ask(y.x.shares()), [y.x.k]); if (!s.ok) { flag(`run ${run}: ask ${s.code} buffer ${W.of(M, "buffer")}`); continue; } } W.wait(1501); const s = W.send(y.x.take(y.x.shares()), [y.x.k]); if (!s.ok) flag(`run ${run}: staker cannot leave: ${s.code}, shares ${y.x.shares()}, buffer ${W.of(M, "buffer")}`); else hit("stakerOut"); }
  if (rew() > 0n) { const s = W.send(W.distributeIx(u.l, pay)); if (!s.ok) flag(`run ${run}: last payout ${s.code}`); }
  if (!W.conserved()) flag(`run ${run}: end, vault differs`); const residue = W.balance(W.vault); if (residue > worstRes) worstRes = residue; hit("residue$", Number(residue) / 1e6); if (residue !== W.of(M, "buffer")) flag(`run ${run}: residue ${residue}, buffer ${W.of(M, "buffer")}`); if (process.env.VERBOSE) console.log(`run ${run}: lp ${lpMoney / U}, end price ${p}, residue ${residue}`);
}
console.log(`launch-mix seed ${SEED}, ${RUNS} runs of ${STEPS}: ${bad.length} BAD`); console.log(JSON.stringify(tot)); console.log("refusals", JSON.stringify(refusals)); console.log(`most above what is owed ${worstUp} atoms, most below (fees, bad debt) ${worstDown}, largest residue in the vault ${worstRes} atoms`);
process.exit(bad.length ? 1 : 0);
