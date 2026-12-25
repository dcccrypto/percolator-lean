/**
 * Lock (RiskController op 23): a creator gives up his rights over a market, on the real programs. What he could do before he cannot do after, by no instruction;
 * trading, prices, the wind-down and his own money go on. ONLY=section,.. runs some of them.
 */
import { Keypair, PublicKey, TransactionInstruction } from "@solana/web3.js";
// @ts-ignore a directory chosen by run.sh
import { OrderWorld, MAX, type GPool } from "@litesvm/orderworld.js";
// @ts-ignore
import { check, finish, U, withKey, TOKEN, PORTFOLIO_SIZE } from "@litesvm/world.js";
import * as rc from "../../client/risk.js";
import * as ord from "../../client/orders.js";
import * as core from "../../core2/index.js";

const E = rc.RERR, ONLY = (process.env.ONLY ?? "").split(",").filter(Boolean), px = 100n * U;
const section = (name: string, g: () => void) => { if (ONLY.length && !ONLY.includes(name)) return; try { g(); } catch (e: any) { check(`${name}.crash`, false, String(e?.stack ?? e).slice(0, 1200)); } };
const ok = (id: string, s: any) => check(id, s.ok, s.ok ? `landed, ${s.cu} CU` : `REFUSED ${s.code}\n${s.logs.slice(-6).join("\n")}`);
const no = (id: string, s: any, code: number | string | null) => check(id, !s.ok && (code === null || s.code === code), `${s.ok ? "LANDED" : `refused ${s.code}`} (want ${code ?? "a refusal"})`);
type P = GPool; const KINDS = [["user", true], ["pyth", false]] as const;
const make = (user: boolean, dials: any = {}, old = false) => { const W = new OrderWorld(), p: P = user ? W.user(undefined, {}, dials) : W.pyth(undefined, {}, dials, px, old); return { W, p, C: p.l.creator as Keypair }; };
const lockIx = (W: any, p: P, who: PublicKey, stay = 0n) => rc.lock(W.rc, { cfg: p.rcfg, who, stay });
const lock = (W: any, p: P, by: Keypair, stay = 0n) => W.send(lockIx(W, p, by.publicKey, stay), [by]);
const cfg = (W: any, p: P): Buffer => Buffer.from(W.data(p.rcfg)), see = (W: any, p: P) => rc.parseRiskCfg(cfg(W, p));
const dialsIx = (W: any, p: P, by: PublicKey, o: any = {}) => { const c = see(W, p); return rc.setDials(W.rc, { cfg: p.rcfg, riskAuth: by, market: W.at(p).market, lambdaBps: c.lambdaBps, kinkBps: c.kinkBps, utilMaxBps: c.utilMaxBps, thr: c.thr as any, lev: c.lev as any, ...o }); };
const reportIx = (W: any, p: P, by: PublicKey) => rc.report(W.rc, { cfg: p.rcfg, riskKey: by, lCapX100: 200n, nMultBps: 5000n, attestedDepth: 1n });
const outIx = (W: any, p: P, by: PublicKey, amount: bigint) => { const a = W.at(p), k = W.payIx(7, p.lp, by, W.token(by, 0n), 1n).keys.map((x: any) => x.pubkey); void k; return rc.lpWithdraw(W.rc, { cfg: p.rcfg, percolator: W.core, dex: W.dex, lpPortfolio: p.lp, rcPda: p.rcPda, lpAuth: by, destTok: W.token(by, 0n), mint: W.mint, vault: W.vault, tokenProgram: TOKEN, market: a.market, amount }); };
const out = (W: any, p: P, by: Keypair, amount = U) => W.send([...(W.held(p.lp).length ? [W.refreshOf(p.lp)] : []), outIx(W, p, by.publicKey, amount)], [by]);
const powers = (W: any, p: P, o: any = {}) => { const m = W.at(p).market, r = p.l.oracleCfg.publicKey; return rc.creatorPowers({ program: W.rc, relayProgram: W.relay, market: m, creator: p.l.creator.publicKey, cfg: { key: p.rcfg, owner: W.rc, data: cfg(W, p) }, relayCfg: { owner: W.relay, data: Buffer.from(W.data(r)) }, ...o }); };

// ---- one press, and what he could do is over ----
section("gone", () => { for (const [t, user] of KINDS) {
  const { W, p, C } = make(user); ok(`GONE.${t}.dials-before`, W.send(dialsIx(W, p, C.publicKey, { lambdaBps: 9000n }), [C])); if (!user) ok(`GONE.${t}.report-before`, W.send(reportIx(W, p, C.publicKey), [C]));
  check(`GONE.${t}.no-badge-before`, !powers(W, p).badge); const was = cfg(W, p), s = lock(W, p, C); ok(`GONE.${t}.lock`, s); const now = cfg(W, p), z = Buffer.alloc(32);
  check(`GONE.${t}.keys-are-zero`, now.subarray(136, 168).equals(z) && now.subarray(200, 232).equals(z)); check(`GONE.${t}.badge`, powers(W, p).badge && powers(W, p).stay === 0n);
  const rest = (b: Buffer) => Buffer.concat([b.subarray(0, 136), b.subarray(168, 200), b.subarray(232, 416), b.subarray(432)]); check(`GONE.${t}.nothing-else-changed`, rest(was).equals(rest(now)));
  no(`GONE.${t}.dials`, W.send(dialsIx(W, p, C.publicKey, { lambdaBps: 8000n }), [C]), E.unauthorized); no(`GONE.${t}.report`, W.send(reportIx(W, p, C.publicKey), [C]), E.unauthorized);
  const d = dialsIx(W, p, PublicKey.default); d.keys[1].isSigner = false; no(`GONE.${t}.nobody-is-not-a-signer`, W.send(d, []), E.unauthorized); check(`GONE.${t}.same-bytes`, cfg(W, p).equals(now));
} });
// ---- every instruction number, signed by him, with the accounts of his market ----
section("every", () => { for (const [t, user] of KINDS) {
  const { W, p, C } = make(user); if (!lock(W, p, C, W.ts + 1000n).ok) return check(`EVERY.${t}.lock`, false, "refused"); const was = cfg(W, p), a = W.at(p), tok = W.token(C.publicKey, 0n); let n = 0, landed: string[] = [];
  const w = (k: PublicKey, s = false) => ({ pubkey: k, isSigner: s, isWritable: true }), me = w(C.publicKey, true), lists = [
    [w(p.rcfg), me], [w(p.rcfg), me, w(a.market)], [w(p.rcfg), me, w(a.market), w(p.lp)], [me, w(p.rcfg), w(a.market), w(p.lp), w(p.rcPda), w(W.core), w(W.dex)],
    [w(p.rcfg), w(W.core), w(W.dex), w(p.lp), w(p.rcPda), me, w(tok), w(W.mint), w(W.vault), w(TOKEN), w(a.market)], [w(p.rcfg), w(a.market), w(p.l.oracleCfg.publicKey), w(p.src.key), me]];
  for (let op = 0; op < 32; op++) for (const keys of lists) for (const len of [8, 16, 32, 80, 88, 200]) for (const fill of [0, 1, 255]) {
    if (op === 23 && len === 16 && fill === 255) continue; // a later date: section "money"
    const data = Buffer.alloc(len, 0); for (let i = 8; i < len; i += 8) fill === 255 ? data.fill(255, i, i + 8) : data.writeUInt8(fill, i); data[0] = op;
    const r = W.send(new TransactionInstruction({ programId: W.rc, keys, data }), [C]); n++; if (r.ok) landed.push(`${op}/${len}/${fill}`);
  }
  const now = cfg(W, p), same = (x: number, y: number) => now.subarray(x, y).equals(was.subarray(x, y));
  check(`EVERY.${t}.keys-and-date`, same(136, 232) && same(416, 432), `${n} sent, landed: ${[...new Set(landed)].join(" ") || "none"}`); check(`EVERY.${t}.dials`, same(0, 136) && same(232, 352) && same(432, 440) && same(464, 472));
  const again = Keypair.generate(), rent = W.rent(PORTFOLIO_SIZE); ok(`EVERY.${t}.a-new-portfolio`, W.send(core.createProgramAccount({ payer: C.publicKey, account: again.publicKey, programId: W.core, space: PORTFOLIO_SIZE, lamports: rent }), [C, again]));
  const init = (lp: PublicKey) => rc.initRisk(W.rc, { cfg: p.rcfg, payer: C.publicKey, percolator: W.core, dex: W.dex, market: a.market, lpPortfolio: lp, rcPda: p.rcPda, bump: was[4], dials: W.dials(C.publicKey), launcherRecord: p.l.record.publicKey });
  const s = W.send(init(again.publicKey), [C, again]); check(`EVERY.${t}.init-again`, !s.ok && s.code !== "MissingRequiredSignature" && s.logs.length > 0, `${s.ok ? "LANDED" : `refused ${s.code}`}`); check(`EVERY.${t}.init-changed-nothing`, cfg(W, p).equals(now));
  const pre = W.send(rc.prepareCfgIxs(W.rc, { market: a.market, creator: C.publicKey, payer: C.publicKey, lamports: W.rent(rc.RC_CFG_SIZE) }), [C]); check(`EVERY.${t}.prepare-again-changed-nothing`, cfg(W, p).equals(now), pre.ok ? "landed" : `refused ${pre.code}`);
} });
// ---- he goes on as a trader of his own market; whatever lands, the lock stays ----
section("trader", () => { for (const [t, user] of KINDS) {
  const { W, p, C } = make(user); ok(`TRADER.${t}.lock`, lock(W, p, C, MAX)); const was = cfg(W, p), keep = (id: string, r: any) => { ok(`TRADER.${t}.${id}`, r); const b = cfg(W, p); check(`TRADER.${t}.${id}-keeps-the-lock`, [[0, 352], [424, 440], [464, 472]].every(([x, y]) => b.subarray(x, y).equals(was.subarray(x, y)))); };
  const s = W.sit(p, 5000n * U, 0n, C), k = Keypair.generate(); keep("opens", W.fast(s, { buys: true, qty: U }, { px })); keep("signs-as-owner", W.fast(s, { buys: true, qty: U, signer: C }, { px }));
  keep("asks", W.ask(s)); W.wait(30); W.step(p, px); const d = W.settleAsk(s); if (d.ok) keep("settles", d); else { W.wait(200); keep("drops", W.drop(s)); } if (W.size(p, s) !== 0n) keep("closes", W.exit(s, px));
  keep("sets-a-key", W.send(ord.setKey(W.at(p), { wallet: C.publicKey, place: 0, key: k.publicKey, keyEnd: MAX }), [C])); W.settle(); keep("withdraws", W.takeOut(s, core.parsePortfolio(W.data(s.pfl)).capital)); keep("leaves", W.leave(s)); keep("cranks", W.step(p, px)); no(`TRADER.${t}.pool-money-stays`, out(W, p, C), E.moneyStays);
} });
// ---- the market goes on ----
section("on", () => { for (const [t, user] of KINDS) {
  const { W, p, C } = make(user), s = W.sit(p, 5000n * U), b = W.sit(p, 5000n * U); ok(`ON.${t}.long-before`, W.fast(s, { buys: true, qty: 5n * U }, { px })); W.settle(); const book = cfg(W, p).subarray(392, 416); ok(`ON.${t}.lock-with-open-positions`, lock(W, p, C, MAX));
  check(`ON.${t}.loss-book-stays`, cfg(W, p).subarray(392, 416).equals(book)); ok(`ON.${t}.short-opens`, W.fast(b, { buys: false, qty: 5n * U }, { px })); let r: any; for (let i = 0; i < 40; i++) r = W.step(p, 101n * U); ok(`ON.${t}.price`, r); check(`ON.${t}.mark-moved`, W.markOf(p) > px);
  W.settle(); ok(`ON.${t}.long-closes`, W.exit(s, 101n * U)); ok(`ON.${t}.short-closes`, W.exit(b, 101n * U)); W.settle(); ok(`ON.${t}.trader-withdraws`, W.takeOut(s, 1000n * U)); check(`ON.${t}.money`, W.conserved());
} });
// ---- his own money ----
section("money", () => { for (const [t, user] of KINDS) {
  const free = make(user); ok(`MONEY.${t}.free.lock`, lock(free.W, free.p, free.C)); ok(`MONEY.${t}.free.out`, out(free.W, free.p, free.C));
  const { W, p, C } = make(user), day = W.ts + 400n; ok(`MONEY.${t}.lock`, lock(W, p, C, day)); check(`MONEY.${t}.shown`, powers(W, p).stay === day); no(`MONEY.${t}.not-yet`, out(W, p, C), E.moneyStays);
  no(`MONEY.${t}.not-earlier`, lock(W, p, C, day - 1n), E.badParams); no(`MONEY.${t}.not-dropped`, lock(W, p, C), E.badParams); no(`MONEY.${t}.not-by-others`, lock(W, p, W.stranger, day + 9n), E.unauthorized);
  ok(`MONEY.${t}.later`, lock(W, p, C, day + 400n)); W.wait(1000); check(`MONEY.${t}.clock`, W.ts === day); no(`MONEY.${t}.still-not`, out(W, p, C), E.moneyStays);
  W.wait(990); W.clock(W.slot, day + 399n); check(`MONEY.${t}.last-second`, W.ts === day + 399n); no(`MONEY.${t}.one-second-early`, out(W, p, C), E.moneyStays); W.clock(W.slot, day + 400n); W.step(p, px); ok(`MONEY.${t}.in-time`, out(W, p, C)); no(`MONEY.${t}.others-never`, out(W, p, W.stranger), E.unauthorized);
} });
// ---- an open pool has no date, whatever its report time says ----
section("wait", () => { const { W, p, C } = make(true, { reportTtl: MAX }); ok("WAIT.not-locked", out(W, p, C)); check("WAIT.no-date-shown", powers(W, p).stay === 0n); });
// ---- a promise to the end of the market ----
section("end", () => { for (const [t, user] of KINDS) {
  const { W, p, C } = make(user), all = W.money(p.lp); ok(`END.${t}.lock`, lock(W, p, C, rc.STAY_TO_THE_END)); W.wait(1000); W.step(p, px); no(`END.${t}.runs`, out(W, p, C), E.moneyStays);
  W.wait(9100); no(`END.${t}.a-stale-price-is-not-the-end`, out(W, p, C), E.moneyStays); ok(`END.${t}.anybody-winds-down`, W.send(W.windDownIx(W.at(p).market))); ok(`END.${t}.all-of-it`, out(W, p, C, all)); check(`END.${t}.empty`, W.money(p.lp) === 0n && W.conserved());
} });
// ---- nothing is stuck: anybody ends and closes the market without him, and his money still comes out (Toly's old program refuses to give up the admin key for this reason) ----
section("closed", () => { for (const [t, user] of KINDS) {
  const { W, p, C } = make(user), all = W.money(p.lp), m = W.at(p).market; ok(`CLOSED.${t}.lock`, lock(W, p, C, rc.STAY_TO_THE_END)); W.wait(9100); ok(`CLOSED.${t}.wind-down`, W.send(W.windDownIx(m))); ok(`CLOSED.${t}.resolve-by-anybody`, W.send(W.resolveIx(m))); ok(`CLOSED.${t}.close-by-anybody`, W.send(W.closeMarketIx(m, C.publicKey)));
  check(`CLOSED.${t}.gone`, W.get(m) === null); const to = W.token(C.publicKey, 0n), a = W.at(p); ok(`CLOSED.${t}.all-of-it`, W.send(rc.lpWithdraw(W.rc, { cfg: p.rcfg, percolator: W.core, dex: W.dex, lpPortfolio: p.lp, rcPda: p.rcPda, lpAuth: C.publicKey, destTok: to, mint: W.mint, vault: W.vault, tokenProgram: TOKEN, market: a.market, amount: all }), [C]));
  check(`CLOSED.${t}.paid`, W.balance(to) === all, `${W.balance(to)} of ${all}`);
} });
// ---- who may press ----
section("who", () => {
  const a = Keypair.generate(), k = Keypair.generate(), l = Keypair.generate(), none = PublicKey.default; const pay = (W: any) => [a, k, l].forEach((x) => W.lamports(x.publicKey, 1_000_000_000));
  { const { W, p } = make(false, { riskAuth: a.publicKey, riskKey: k.publicKey, lpAuth: l.publicKey }); pay(W); no("WHO.stranger", lock(W, p, W.stranger), E.unauthorized); no("WHO.report-key", lock(W, p, k), E.unauthorized); no("WHO.lp", lock(W, p, l), E.unauthorized);
    const un = lockIx(W, p, a.publicKey); un.keys[1].isSigner = false; no("WHO.unsigned", W.send(un), "MissingRequiredSignature"); no("WHO.not-the-lp's-money", lock(W, p, a, 1n), E.unauthorized); ok("WHO.dial-setter", lock(W, p, a));
    no("WHO.not-twice", lock(W, p, a), E.unauthorized); no("WHO.report-key-is-out-too", W.send(reportIx(W, p, k.publicKey), [k]), E.unauthorized); ok("WHO.lp-promises-later", lock(W, p, l, W.ts + 100n)); no("WHO.lp-keeps-it", out(W, p, l), E.moneyStays); }
  { const { W, p } = make(false, { riskAuth: none, riskKey: k.publicKey, lpAuth: l.publicKey }); pay(W); check("WHO.half.no-badge", !powers(W, p).badge); no("WHO.half.lp", lock(W, p, l), E.unauthorized); no("WHO.half.stranger", lock(W, p, W.stranger), E.unauthorized); ok("WHO.half.report-key", lock(W, p, k)); check("WHO.half.badge", powers(W, p).badge); }
  { const { W, p, C } = make(true, { riskAuth: none, riskKey: none }); check("WHO.born.badge", powers(W, p).badge); no("WHO.born.dials", W.send(dialsIx(W, p, C.publicKey), [C]), E.unauthorized); ok("WHO.born.money-is-free", out(W, p, C)); ok("WHO.born.promises", lock(W, p, C, MAX)); no("WHO.born.stays", out(W, p, C), E.moneyStays); }
});
// ---- forged input ----
section("forged", () => {
  const { W, p, C } = make(true), ix = () => lockIx(W, p, C.publicKey), x = make(false);
  for (const n of [1, 8, 15, 17, 24]) { const i = ix(); i.data = Buffer.concat([i.data, Buffer.alloc(16)]).subarray(0, n); no(`FORGED.length-${n}`, W.send(i, [C]), "InvalidInstructionData"); }
  { const i = ix(); i.keys[0].isWritable = false; no("FORGED.read-only", W.send(i, [C]), "InvalidAccountData"); } { const i = ix(); i.keys.pop(); no("FORGED.one-account", W.send(i, [C]), "InvalidInstructionData"); }
  { const i = ix(); i.keys[1] = { ...i.keys[0] }; no("FORGED.the-pool-signs", W.send(i, []), 109); } for (const [t, key, code] of [["market", W.at(p).market, "IllegalOwner"], ["lp", p.lp, "IllegalOwner"], ["seat", W.sit(p, U).seat, "InvalidAccountData"]] as const) no(`FORGED.cfg-is-${t}`, W.send(withKey(ix(), 0, key), [C]), code);
  { const fake = Keypair.generate().publicKey; W.set(fake, cfg(W, p), W.core); no("FORGED.owned-by-another-program", W.send(withKey(ix(), 0, fake), [C]), "IllegalOwner"); }
  check("FORGED.unchanged", !powers(W, p).locked); void x;
  const bad = (id: string, o: any) => { let t = false; try { powers(W, p, o); } catch { t = true; } check(id, t); }, c = { key: p.rcfg, owner: W.rc, data: cfg(W, p) }, r = { owner: W.relay, data: Buffer.from(W.data(p.l.oracleCfg.publicKey)) };
  bad("BADGE.cfg-of-another-program", { cfg: { ...c, owner: W.core } }); bad("BADGE.cfg-elsewhere", { cfg: { ...c, key: p.lp } }); bad("BADGE.another-creator", { creator: W.stranger.publicKey }); bad("BADGE.another-relay", { relayCfg: { ...r, owner: W.core } });
  bad("BADGE.relay-of-another-market", { relayCfg: { ...r, data: Buffer.from(x.W.data(x.p.l.oracleCfg.publicKey)) } }); const g = Buffer.from(r.data); C.publicKey.toBuffer().copy(g, 168); lock(W, p, C); const h = powers(W, p, { relayCfg: { ...r, data: g } }); check("BADGE.a-creator-who-can-halt", h.locked && h.halts && !h.badge);
});
// ---- an older pool, where a report counts ----
section("old", () => { const { W, p, C } = make(false, {}, true); ok("OLD.report", W.send(reportIx(W, p, C.publicKey), [C])); check("OLD.report-is-there", see(W, p).repSlot > 0n); ok("OLD.lock", lock(W, p, C, MAX)); check("OLD.report-is-gone", see(W, p).repSlot === 0n);
  const o = W.owner(1000n * U); ok("OLD.trades", (W as any).send([...W.priceIxs(p.l), rc.feedCheck(W.rc, { cfg: p.rcfg, market: W.at(p).market, relayCfg: p.l.oracleCfg.publicKey, feed: p.src.key }), rc.trade(W.rc, { cfg: p.rcfg, percolator: W.core, dex: W.dex, market: W.at(p).market, marketId: p.id, lpPortfolio: p.lp, rcPda: p.rcPda, takerPortfolio: o.pfl, takerOwner: o.kp.publicKey, takerBuys: true, qty: U, limitPx: rc.NO_LIMIT, held: core.marketsOf(core.parsePortfolio(W.data(o.pfl))), reduceOnly: false })], [o.kp])); no("OLD.stays", out(W, p, C), E.moneyStays); });
finish("lock");
