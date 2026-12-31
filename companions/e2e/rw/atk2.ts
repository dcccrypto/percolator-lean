/** Attacker seat, round 2. Parts: RENT, HAND, TWOPOOL, SIDES, FAR (on one set of files); PERM, BYTE (begin on the launch's files, NEW_CORE / NEW_OURS replace them). */
import { Keypair, PublicKey } from "@solana/web3.js";
// @ts-ignore
import { check, finish, OURS_DIR, CORE_DIR, TOKEN } from "@litesvm/world.js";
// @ts-ignore
import { OrderWorld } from "@litesvm/orderworld.js";
import { Case, U, core, rc, rng, usd } from "./empty-kit.js";
const P0 = 100n * U, abs = (x: bigint) => (x < 0n ? -x : x), ONLY = process.env.PARTS?.split(",");
const part = (n: string, f: () => void) => { if (!ONLY?.includes(n)) return; const t = Date.now(); try { f(); } catch (e: any) { check(`${n}.runs-to-the-end`, false, String(e?.stack ?? e).slice(0, 700)); } console.log(`TIME ${n} ${(Date.now() - t) / 1000}`); };
const code = (r: any) => (!r ? "none" : r.ok ? "ok" : String(r.code));
const wallet = (W: any) => { const k = Keypair.generate(); W.lamports(k.publicKey, 5_000_000_000); return k; };
const T = (W: any, p: any, s: any, q: bigint, ro = false) => W.fast(s, { buys: q > 0n, qty: abs(q), ro }, { px: W.markOf(p) });
const recs = (W: any, p: any) => { const b = W.data(p.rcfg); return b.readBigUInt64LE(440) + b.readBigUInt64LE(448); };
const out = (W: any, p: any, by: Keypair, tok: PublicKey, amount: bigint) => W.send([...(W.held(p.lp).length ? [W.refreshOf(p.lp)] : []), rc.lpWithdraw(W.rc, { cfg: p.rcfg, percolator: W.core, dex: W.dex, lpPortfolio: p.lp, rcPda: p.rcPda, lpAuth: by.publicKey, destTok: tok, mint: W.mint, vault: W.vault, tokenProgram: TOKEN, market: p.l.market.publicKey, amount })], [by]);
const notice = (W: any, p: any, by: Keypair) => W.send(rc.notice(W.rc, { cfg: p.rcfg, creator: by.publicKey }), [by]);

part("RENT", () => { // the last question of the brief: a dust gift into a resolved market
  const size = 424, W0 = new Case({ pool: 100n * U, stakes: [] }).W; console.log(`NUM a market account has ${size} bytes: its rent ${W0.rent(size)} lamports here, ${(128 + size) * 6960} by the client's own rule; a record of 88 bytes ${W0.rent(88)}`);
  for (const [id, stake, gift] of [["nobody-staked, no gift", 0n, 0n], ["nobody-staked, gift of 1", 0n, 1n], ["used up by a loss, given up, no gift", 500n * U, 0n], ["used up by a loss, given up, gift of 1", 500n * U, 1n]] as [string, bigint, bigint][]) {
    const c = new Case({ pool: 1_000n * U, stakes: stake ? [stake] : [] }), W = c.W, x = wallet(W);
    if (stake) { W.patch(W.vault, (b: Buffer) => b.writeBigUInt64LE(b.readBigUInt64LE(64) - c.M().buffer, 64)); W.setMarket(c.m, { buffer: 0n }); W.wait(151); const s = c.stakers[0], f = W.send(core.insForfeit(W.insurance, { pool: c.p.l.pool, receipt: s.receipt.publicKey, owner: s.k.publicKey, market: c.m }), [s.k]); if (!f.ok) console.log(`  gives up: ${f.code}`); }
    c.dead(); W.must(core.resolveMarket(W.core, { market: c.m }));
    let g = "none"; if (gift) { const tok = W.token(x.publicKey, gift), r = W.send(W.payIx(24, c.m, x.publicKey, tok, gift), [x]); g = code(r); }
    const cl = W.send(core.closeMarket(W.core, { market: c.m, rentTo: c.M().rentTo })); let later = "";
    if (!cl.ok) { W.days(400); W.wait(5_000_000); const again = W.send(core.closeMarket(W.core, { market: c.m, rentTo: c.M().rentTo })), pay = c.distribute(); let st = "refused"; try { W.stake(c.p.l, 5_000n); st = "LANDED"; } catch (e: any) { st = String(e.message).slice(0, 60); } later = `; 400 days later ${code(again)}, Distribute ${pay}, a new stake: ${st}`; }
    console.log(`NUM RENT ${id}: gift ${g}, CloseMarket ${code(cl)}, buffer ${c.alive() ? c.M().buffer : "-"}${later}`);
  }
  check("RENT.ran", true);
});

/** a market made by hand, straight in Core, on OUR relay; its fees go to `reward`; the pools are made by whoever the maker's own record names */
const byHand = (W: any, reward: PublicKey, terms: any = {}) => { const feed = W.newFeed(1_000_000n * U); W.all(feed, P0); const l = W.plan(W.src(feed), 1, {}); W.set(l.oracleCfg.publicKey, Buffer.alloc(352), W.relay);
  W.market(l.auth, { im: 2000n, mm: 1000n, maxMove: 90n, maxStaleness: 4500n, maxOi: 10_000n * U, minMm: 1000n, tradeFee: 10n, reward, ...terms }, l.market); const r = W.send(W.oracleIx(l, W.relayOpts()), [l.oracleCfg]); if (!r.ok) throw new Error(`InitRelay ${r.code}`); W.wait(1); W.all(feed, P0); W.must(W.crankIx({ ...W.relayOf(l), pool: undefined })); return { l, feed }; };
const poolOf = (W: any, h: any, who: Keypair, rec: PublicKey | undefined, money: bigint, dials: any = {}) => { const m = h.l.market.publicKey, cfg = rc.deriveRiskCfg(W.rc, m, who.publicKey)[0], [pda, bump] = rc.deriveRcPda(W.rc, cfg), lp = Keypair.generate();
  const r = W.send([...rc.prepareCfgIxs(W.rc, { market: m, creator: who.publicKey, payer: who.publicKey, lamports: W.rent(rc.RC_CFG_SIZE) }), core.createProgramAccount({ payer: who.publicKey, account: lp.publicKey, programId: W.core, space: core.PORTFOLIO_SIZE, lamports: W.rent(core.PORTFOLIO_SIZE) }),
    rc.initRisk(W.rc, { cfg, payer: who.publicKey, percolator: W.core, dex: W.dex, market: m, lpPortfolio: lp.publicKey, rcPda: pda, bump, dials: W.dials(who.publicKey, { spreadBps: 100n, lLaunch: 400n, lev: [400n, 400n, 400n], ...dials }), launcherRecord: rec })], [who, lp]);
  if (!r.ok) return { code: r.code, p: null as any }; W.portfolios.push(lp.publicKey); if (money) W.must(W.payIx(6, lp.publicKey, who.publicKey, W.token(who.publicKey, money), money), [who]); return { code: null, p: { l: h.l, feed: h.feed, rcfg: cfg, rcPda: pda, lp: lp.publicKey, id: core.parseMarket(W.data(m)).marketId, src: W.src(h.feed) } }; };

part("HAND", () => { // the payer is the market's reward recipient; a stranger; the address taken before
  const W: any = new Case({ pool: 1_000n * U, stakes: [] }).W, x = wallet(W), y = wallet(W), h = byHand(W, x.publicKey), m = h.l.market.publicKey;
  // a stranger prepares the maker's address with lamports and op 8 first
  const cfg = rc.deriveRiskCfg(W.rc, m, x.publicKey)[0]; W.lamports(cfg, 1); const pre = W.send(rc.prepareCfgIxs(W.rc, { market: m, creator: x.publicKey, payer: y.publicKey, lamports: W.rent(rc.RC_CFG_SIZE) }), [y]);
  const s = poolOf(W, h, y, undefined, 0n), a = poolOf(W, h, x, undefined, 10_000n * U); check("HAND.a-stranger-makes-no-pool", s.code === 1039, String(s.code)); check("HAND.the-recipient-does-and-it-is-locked", a.code === null && rc.lockOf(W.data(a.p.rcfg)) !== null, `the address taken before: ${code(pre)}; ${a.code}`);
  const tok = W.token(x.publicKey, 0n); check("HAND.no-money-out", out(W, a.p, x, tok, U).code === 1056); W.pools.set(m.toBase58(), { cfg: a.p.rcfg, lpPortfolio: a.p.lp }); const t = W.sit(a.p, 900n * U), o = T(W, a.p, t, 3n * U); check("HAND.trades", o.ok, code(o));
  const n = notice(W, a.p, x); W.days(7); W.step(a.p, P0, 2); const u = W.under(a.p, [t]), e = out(W, a.p, x, tok, core.parsePortfolio(W.data(a.p.lp)).capital); check("HAND.the-end-as-ever", n.ok && u.ok && e.ok && recs(W, a.p) === 0n, `${code(n)} ${code(u)} ${code(e)}`);
});

part("TWOPOOL", () => { // our relay, our controller, both pools locked: whom does Crank ask?
  const run = (ask: "A" | "B", keeper: boolean, first: bigint) => { const W: any = new Case({ pool: 1_000n * U, stakes: [] }).W, x = wallet(W), y = wallet(W), prog = Keypair.generate().publicKey, rec = Keypair.generate().publicKey, [to, bump] = PublicKey.findProgramAddressSync([Buffer.from("lspl"), rec.toBuffer()], prog), h = byHand(W, to), m = h.l.market.publicKey;
    const write = (who: PublicKey) => { const b = Buffer.alloc(272); b.writeUInt32LE(0x524d4c50, 0); b[4] = bump; m.toBuffer().copy(b, 40); who.toBuffer().copy(b, 72); W.set(rec, b, prog); };
    write(x.publicKey); const A = poolOf(W, h, x, rec, 10_000n * U); write(y.publicKey); const B = poolOf(W, h, y, rec, 100n * U); if (A.code || B.code) throw new Error(`pools ${A.code} ${B.code}`);
    const relayIsOurs = W.get(h.l.oracleCfg.publicKey).owner.equals(W.relay), locked = [A, B].map((q) => rc.lockOf(W.data(q.p.rcfg)) !== null), z = ask === "A" ? A.p : B.p; W.pools.set(m.toBase58(), { cfg: z.rcfg, lpPortfolio: z.lp });
    const s = W.sit(A.p, 9_000n * U), was = W.money(A.p.lp) as bigint, t0 = W.ts, q = (was * first * U) / 100n / P0, o = T(W, A.p, s, q); if (!o.ok) throw new Error(`opens ${o.code}`); let i = 0, closed = -1;
    for (; i < 3000 && W.markOf(A.p) < 600n * U && core.parseMarket(W.data(m)).status === 0; i++) { W.step(A.p, 600n * U, 12); if (keeper && W.size(A.p, s) !== 0n) { W.closeWinner(s); W.settleAsk(s); if (W.size(A.p, s) === 0n && closed < 0) closed = i; } }
    const mk = W.markOf(A.p) as bigint; let ex = "closed by op 21/16"; if (W.size(A.p, s) !== 0n) { W.wait(3); W.all(h.feed, mk); ex = code(W.exit(s, mk)); } W.refreshOf; const left = W.money(A.p.lp) as bigint, got = W.money(s.pfl) as bigint, tk = W.takeOut(s, got);
    console.log(`NUM TWOPOOL Crank asks ${ask}, keeper ${keeper}: relay ours ${relayIsOurs}, locks ${locked}, bet ${first} % of the pool, mark ends at ${usd(mk)} after ${i} cranks (${Number(W.ts - t0) / 3600} h), the seat's close ${ex}; the locked pool ${usd(was)} -> ${usd(left)} (loses ${(Number(was - left) * 100 / Number(was)).toFixed(1)} %), the seat takes ${usd(got - 9_000n * U)} more than it put in: ${code(tk)}`); return { was, left, locked, relayIsOurs, tk }; };
  const a = run("A", false, 19n), b = run("B", false, 19n), k = run("B", true, 19n); check("TWOPOOL.asked-itself-it-stops", (a.was - a.left) * 100n < a.was * 62n); check("TWOPOOL.the-other-pool-asked-the-same-limit-holds", (b.was - b.left) * 100n < b.was * 62n, `${usd(b.left)} left of ${usd(b.was)} in a locked pool on our relay`); check("TWOPOOL.with-a-keeper-on-the-first-pool", (k.was - k.left) * 100n < k.was * 62n);
});

part("SIDES", () => { // both sides full by seats, the pool has nothing; after the end the pool must take the other side of the first that goes
  for (const order of [[0, 1], [1, 0]]) { const c = new Case({ pool: 20_000n * U, stakes: [500n * U], terms: { maxOi: 10n * U } }), W = c.W, a = c.sit("a", 900n * U, 10n * U), b = c.sit("b", 900n * U, -10n * U), S = [a, b], full = W.of(c.m, "oiLong") === 10n * U && W.of(c.m, "oiShort") === 10n * U && W.size(c.p, { pfl: c.p.lp }) === 0n;
    const d = c.sit("d", 900n * U), over = T(W, c.p, d, 1n); notice(W, c.p, c.C); W.days(7); W.step(c.p, W.markOf(c.p), 2); const r1 = W.under(c.p, [S[order[0]]]), pool = W.size(c.p, { pfl: c.p.lp }), r2 = W.under(c.p, [S[order[1]]]); c.distribute(); let o = c.lpOut(); if (o?.ok && c.F(c.p.lp)!.capital > 0n) o = c.lpOut();
    check(`SIDES.${order}.empties`, full && !over.ok && r1.ok && r2.ok && recs(W, c.p) === 0n && !!o?.ok && c.F(c.p.lp)!.capital === 0n && W.conserved(), `full ${full}, one more ${code(over)}, first ${code(r1)} the pool then holds ${pool}, second ${code(r2)}, op 5 ${code(o)}`); }
});

part("FAR", () => { // after the end a source that never rests: a $1 seat and a pool of $10,000
  for (const [bps, every] of [[160n, 5], [250n, 25], [300n, 25], [400n, 25]] as [bigint, number][]) { const c = new Case({ pool: 10_000n * U, stakes: [500n * U] }), W = c.W, a = c.sit("a", U, 5_000n); notice(W, c.p, c.C); W.days(7); W.step(c.p, P0, 2); let n = 0, up = true; const t0 = W.slot;
    for (; n < 400 && W.size(c.p, a) !== 0n; n++) { up = !up; const px = (P0 * (10_000n + (up ? bps : -bps))) / 10_000n; W.wait(5); W.all(c.p.src.key, px); for (let k = 0; k < every; k += 5) { W.under(c.p, [a]); W.send(W.priceIxs(c.p.l)); W.wait(5); W.all(c.p.src.key, px); } W.under(c.p, [a]); }
    const held = W.size(c.p, a) !== 0n, no = code(c.lpOut()), mk = W.markOf(c.p); let m = 0; for (; m < 100 && W.size(c.p, a) !== 0n; m++) { W.step(c.p, P0, 5); W.under(c.p, [a]); } const o = c.lpOut();
    console.log(`NUM FAR +-${bps} bps, turned every ${every} slots: ${held ? "still open" : "closed"} after ${n} turns and ${W.slot - t0} slots, op 5 ${no}, mark ${usd(mk)}; when the source rests it closes after ${m} looks, op 5 ${code(o)}`); } check("FAR.ran", true);
});

// ---------------------------------------------------------------- orders of the five steps, and back, from the launch's files
const NC = process.env.NEW_CORE!, NO = process.env.NEW_OURS!;
const S5 = (W: any): Record<string, (n: boolean) => void> => ({ core: (n) => W.program(W.core, n ? NC : CORE_DIR, "percolator.so"), ins: (n) => W.program(W.insurance, n ? NC : CORE_DIR, "insurance_module.so"), launcher: (n) => W.program(W.launcher, n ? NO : OURS_DIR, "launcher.so"), relay: (n) => W.program(W.relay, n ? NO : OURS_DIR, "feed_relay.so"), risk: (n) => W.program(W.rc, n ? NO : OURS_DIR, "risk_controller.so") });
part("PERM", () => { let bad = 0, made = 0, locks = 0, steps = 0; const no = new Map<string, number>(); const say = (x: string) => { bad++; console.log(`BAD ${x}`); };
  for (let seed = 1; seed <= Number(process.env.N ?? 12); seed++) { const r = rng(seed * 7919), mix = (a: string[]) => { for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(r() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; } return a; };
    const c = new Case({ pool: 20_000n * U, stakes: [500n * U], terms: { tradeFeeBps: 50n } }), W = c.W, a = c.sit("a", 1_500n * U, 10n * U), f = S5(W), isNew: Record<string, boolean> = {}, pools: { p: any; lock: boolean; bytes: string; end: boolean; tok: PublicKey }[] = [], names = Object.keys(f);
    const plan: [string, boolean][] = [...mix([...names]).map((n) => [n, true] as [string, boolean]), ...mix([...names]).map((n) => [n, false] as [string, boolean]), ...mix([...names]).map((n) => [n, true] as [string, boolean])];
    const lockBytes = (p: any) => Buffer.concat([W.data(p.rcfg).subarray(6, 7), W.data(p.rcfg).subarray(200, 232)]).toString("hex"), old = lockBytes(c.p);
    for (const [n, to] of plan) { steps++; f[n](to); isNew[n] = to; W.wait(2); const at = `seed ${seed} after ${n}->${to ? "new" : "old"}`; W.step(c.p, P0, 2);
      if (r() < 0.5) { try { const p = W.user(1_000n * U), lock = rc.lockOf(W.data(p.rcfg)) !== null; made++; if (lock) locks++; if (lock !== !!isNew.risk) say(`${at}: a pool made with risk ${isNew.risk ? "new" : "old"} has lock ${lock}`); pools.push({ p, lock, bytes: lockBytes(p), end: false, tok: W.token(p.l.creator.publicKey, 0n) }); } catch (e: any) { const k = `a new market refused with ${/refused with (\w+)/.exec(String(e.message))?.[1] ?? String(e.message).slice(0, 60)}`; no.set(k, (no.get(k) ?? 0) + 1); } }
      for (const q of pools) { if (lockBytes(q.p) !== q.bytes) say(`${at}: the lock's bytes changed`); const o = out(W, q.p, q.p.l.creator, q.tok, U), want = isNew.risk && q.lock ? "1056" : "ok"; if (code(o) !== want) say(`${at}: op 5 on a pool with lock ${q.lock}: ${code(o)}, want ${want}`); if (!q.lock && isNew.risk) { const z = code(notice(W, q.p, q.p.l.creator)); if (z !== "1058") say(`${at}: notice on an unlocked pool ${z}`); } }
      if (lockBytes(c.p) !== old || rc.lockOf(W.data(c.p.rcfg))) say(`${at}: the old pool has a lock`); const t1 = T(W, c.p, a, U), t2 = T(W, c.p, a, -U, true); if (!t1.ok || !t2.ok) say(`${at}: a trader's order ${code(t1)} ${code(t2)}`); if (c.M().rewardAccrued > 0n && !c.distribute()) say(`${at}: Distribute on a running market`); if (W.size(c.p, a) !== 10n * U) say(`${at}: position`); }
    if (!W.conserved()) say(`seed ${seed}: vault`); const x = T(W, c.p, a, -10n * U, true), m = c.lpOut(); if (!x.ok || !m?.ok) say(`seed ${seed}: at the end ${code(x)} ${code(m)}`);
    for (const q of pools.filter((z) => z.lock)) { const z = notice(W, q.p, q.p.l.creator); if (!z.ok) say(`seed ${seed}: notice ${code(z)}`); } W.days(7.01); for (const q of pools) { const z = out(W, q.p, q.p.l.creator, q.tok, core.parsePortfolio(W.data(q.p.lp)).capital); if (!z.ok || core.parsePortfolio(W.data(q.p.lp)).capital !== 0n) say(`seed ${seed}: the end ${code(z)}`); } }
  check("PERM.no-order-of-steps-sets-or-loses-a-lock", bad === 0 && locks > 0 && made > locks, `${steps} steps, ${made} pools made, ${locks} locked, ${bad} bad; ${[...no].map(([k, v]) => `${k} x${v}`).join(", ")}`);
});
part("BYTE", () => { // every value of byte 6 on a pool whose 32 bytes are a lock without an end: program and client must agree
  const W: any = new Case({ pool: 1_000n * U, stakes: [] }).W, f = S5(W); for (const n of Object.keys(f)) f[n](true); W.wait(1); const p = W.user(20_000n * U), C = p.l.creator, tok = W.token(C.publicKey, 0n); let bad: string[] = [], shut = 0; const base = W.data(p.rcfg);
  for (let v = 0; v < 256; v++) { W.patch(p.rcfg, (b: Buffer) => { b[6] = v; }); W.svm.expireBlockhash?.(); const c = code(out(W, p, C, tok, 1n)), l = rc.lockOf(W.data(p.rcfg)) !== null; if (c === "1056") shut++; if ((c === "1056") !== l || l !== v >= 128 || (c !== "1056" && c !== "ok")) bad.push(`${v}: ${c}/${l}`); }
  W.patch(p.rcfg, (b: Buffer) => { base.copy(b); b[6] = 0x81; }); for (let i = 208; i < 232; i++) { if (i < 216) continue; W.patch(p.rcfg, (b: Buffer) => { b[i] ^= 1; }); const c = code(out(W, p, C, tok, 1n)), l = rc.lockOf(W.data(p.rcfg)) !== null; if (l || c !== "ok") bad.push(`mark byte ${i}: ${c}/${l}`); W.patch(p.rcfg, (b: Buffer) => { b[i] ^= 1; }); }
  check("BYTE.program-and-client-agree-on-256-values", bad.length === 0 && shut === 128, `${shut} shut; ${bad.slice(0, 5)}`);
});
part("STAKERS", () => { // every mixture of steps 1 to 3 (r: Core, i: InsuranceModule, l: Launcher; capital: new), a market that resolves in it with fees waiting; then the rest of the steps come, or the mixture stays
  let stuck = 0; for (let m = 0; m < 8; m++) for (const finish_ of [false, true]) { const c = new Case({ pool: 20_000n * U, stakes: [500n * U, 300n * U], terms: { tradeFeeBps: 50n } }), W = c.W, f = S5(W), a = c.sit("a", 1_500n * U, 10n * U); c.trade("a", -5n * U, true); W.wait(151); const [A, B] = c.stakers, n = A.shares() as bigint; W.must(A.ask(n), [A.k]);
    c.trade("a", 2n * U); if (m & 1) f.core(true); if (m & 2) f.ins(true); if (m & 4) f.launcher(true); W.wait(1); c.trade("a", -7n * U, true); const fees = c.M().rewardAccrued as bigint; c.dead(); const rs = W.send(core.resolveMarket(W.core, { market: c.m })); if (finish_) { f.core(true); f.ins(true); f.launcher(true); W.wait(1); }
    const d = c.distribute(), nB = B.shares() as bigint, q = W.send(B.ask(nB), [B.k]); W.wait(1_501); const b0 = W.balance(A.tok) as bigint, tA = W.send(A.take(n), [A.k]), gA = (W.balance(A.tok) as bigint) - b0, b1 = W.balance(B.tok) as bigint, tB = W.send(B.take(nB), [B.k]), gB = (W.balance(B.tok) as bigint) - b1; if (!tA.ok || !tB.ok || !W.conserved()) stuck++;
    const cr = c.paid.get("creator's fees") ?? 0n; console.log(`NUM STAKERS ${m & 1 ? "R" : "r"}${m & 2 ? "I" : "i"}${m & 4 ? "L" : "l"}${finish_ ? " then all" : ""}: fees ${usd(fees)}, resolve ${code(rs)}, Distribute ${d ? "ok" : [...c.refusals].map(([k]) => k).join()}, asked before ${code(tA)} ${usd(gA)}, asked after ${code(q)} ${code(tB)} ${usd(gB)}; stays: buffer ${usd(c.M().buffer)}, fees ${usd(c.M().rewardAccrued)}`); }
  check("STAKERS.nobody-is-stuck-in-any-mixture", stuck === 0, `${stuck}`);
});
finish("atk2");
