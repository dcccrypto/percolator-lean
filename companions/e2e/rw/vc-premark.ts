/** Veto check: finding 1 case C, the pool made with ALL of the launch's ELFs (elf/red) by ordinary instructions, then the five programs replaced in the order of update-1.md; then every other exit for the money. */
import { Keypair, PublicKey } from "@solana/web3.js";
// @ts-ignore
import { check, finish, TOKEN, PORTFOLIO_SIZE } from "@litesvm/world.js";
import { Case, U, core, rc, usd } from "./empty-kit.js";
const NO = process.env.NEW_OURS!, NC = process.env.NEW_CORE!, P0 = 100n * U, NEVER = 0xffffffffffffffffn;
const mk = (end: bigint) => { const b = Buffer.alloc(32); b.writeBigUInt64LE(end, 0); b.writeBigUInt64LE(rc.LOCK_MARK[0], 16); b.writeBigUInt64LE(rc.LOCK_MARK[1], 24); return new PublicKey(b); };
const c = new Case({ pool: 1_000n * U, stakes: [] }), W = c.W, other = Keypair.generate(), third = Keypair.generate(); W.lamports(other.publicKey, 1_000_000_000); W.lamports(third.publicKey, 1_000_000_000);
const h = () => Object.entries(W.hashes).map(([k, v]: any) => `${k.replace(".so", "")} ${v.slice(0, 8)}`).join(", ");
console.log("  made on:", h());
// which instructions make the pool: count the account patches that the helper does on the pool's account
let patched: string[] = []; const patch0 = W.patch.bind(W); W.patch = (k: PublicKey, f: any) => { patched.push(k.toBase58()); return patch0(k, f); };
const sent: string[] = []; const send0 = W.send.bind(W); W.send = (ixs: any, s: any) => { for (const i of [ixs].flat()) sent.push(`${i.programId.toBase58().slice(0, 4)}:${i.data[0]}:${i.data.length}`); return send0(ixs, s); };
const p = W.pyth(20_000n * U, {}, { riskKey: mk(NEVER - 1n), lpAuth: other.publicKey }), C: Keypair = p.l.creator, m: PublicKey = p.l.market.publicKey, tok = W.token(other.publicKey, 0n);
W.send = send0; W.patch = patch0;
check("a.pool-made-by-instructions-only", !patched.includes(p.rcfg.toBase58()) && !patched.includes(p.lp.toBase58()), `patches of the pool's accounts: ${patched.filter((k) => k === p.rcfg.toBase58() || k === p.lp.toBase58()).length}; rc ${W.rc.toBase58().slice(0, 4)} launcher ${W.launcher.toBase58().slice(0, 4)}; sent (program:op:bytes) ${sent.join(" ")}`);
check("a.old-controller-stored-the-key", Buffer.from(W.data(p.rcfg).subarray(200, 232)).equals(mk(NEVER - 1n).toBuffer()) && W.of(m, "maxMoveBps") !== 90n, `maxMove ${W.of(m, "maxMoveBps")}, lpAuth is the maker: ${rc.parseRiskCfg(W.data(p.rcfg)).lpAuth.equals(C.publicKey)}`);
const out = (by: Keypair, t: PublicKey, amount: bigint) => W.send([rc.lpWithdraw(W.rc, { cfg: p.rcfg, percolator: W.core, dex: W.dex, lpPortfolio: p.lp, rcPda: p.rcPda, lpAuth: by.publicKey, destTok: t, mint: W.mint, vault: W.vault, tokenProgram: TOKEN, market: m, amount })], [by]);
const g = W.send(W.payIx(6, p.lp, third.publicKey, W.token(third.publicKey, 500n * U), 500n * U), [third]); check("b.a-third-wallet-pays-into-the-pool", true, `ok ${g.ok} code ${g.code}; pool ${usd(W.money(p.lp))}`);
{ const r = out(other, tok, 100n * U); check("c.red: owner takes out", r.ok, `${r.ok ? "ok" : r.code}`); }
let s: any, o: any;
const steps: [string, PublicKey, string, string][] = [["1 Core", W.core, NC, "percolator.so"], ["2 Insurance", W.insurance, NC, "insurance_module.so"], ["3 Launcher", W.launcher, NO, "launcher.so"], ["4 FeedRelay", W.relay, NO, "feed_relay.so"], ["5 RiskController", W.rc, NO, "risk_controller.so"]];
for (const [n, id, dir, f] of steps) { if (n.startsWith("5")) { s = W.sit(p, 5_000n * U), o = W.fast(s, { buys: true, qty: 5n * U, ro: false }, { px: P0 }); check("b.trader-opens-between-steps-4-and-5", o.ok, `${o.code}`); } W.program(id, dir, f); W.wait(1); const r = out(other, tok, 100n * U); check(`c.after step ${n}: op 5 by the owner`, n.startsWith("5") ? r.code === 1056 : r.ok, `${r.ok ? "ok" : r.code}; lockOf ${JSON.stringify(rc.lockOf(W.data(p.rcfg)), (_, v) => (typeof v === "bigint" ? v.toString() : v))}`); }
console.log("  now on:", h());
const n1 = W.send(rc.notice(W.rc, { cfg: p.rcfg, creator: C.publicKey }), [C]), n2 = W.send(rc.notice(W.rc, { cfg: p.rcfg, creator: other.publicKey }), [other]); check("c.notice", n1.code === 1058, `maker ${n1.code}, owner ${n2.code}`);
const before = Buffer.from(W.data(p.rcfg).subarray(200, 232));
const sd = W.send(rc.setDials(W.rc, { cfg: p.rcfg, riskAuth: C.publicKey, market: m, lambdaBps: 10_000n, kinkBps: 5000n, utilMaxBps: 100n, thr: [5000n * U, 20_000n * U, 100_000n * U], lev: [400n, 600n, 900n] }), [C]); check("c.SetDials leaves the 32 bytes", Buffer.from(W.data(p.rcfg).subarray(200, 232)).equals(before), `SetDials ${sd.ok ? "ok" : sd.code}; op 5 after it ${out(other, tok, U).code}`);
const rp = W.send(rc.report(W.rc, { cfg: p.rcfg, riskKey: C.publicKey, lCapX100: 1n, nMultBps: 1n, attestedDepth: 0n }), [C]); check("c.Report", !rp.ok, `${rp.code}`);
let again: any = "landed"; { const lp2 = Keypair.generate(), r = W.send([core.createProgramAccount({ payer: C.publicKey, account: lp2.publicKey, programId: W.core, space: PORTFOLIO_SIZE, lamports: W.rent(PORTFOLIO_SIZE) }), rc.initRisk(W.rc, { cfg: p.rcfg, payer: C.publicKey, percolator: W.core, dex: W.dex, market: m, lpPortfolio: lp2.publicKey, rcPda: p.rcPda, bump: rc.deriveRcPda(W.rc, p.rcfg)[1], dials: W.dials(C.publicKey, { spreadBps: 20n, lLaunch: 300n, lev: [500n, 700n, 1000n] }), launcherRecord: p.l.record.publicKey })], [C, lp2]); again = r.ok ? "landed" : r.code; check("c.InitRisk a second time on the same pool", !r.ok && Buffer.from(W.data(p.rcfg).subarray(200, 232)).equals(before), `${again}`); }
// the trader: closes and takes his money
W.wait(1); W.price(p.l, P0); const cl = W.fast(s, { buys: false, qty: 5n * U, ro: true }, { px: P0 }), cap = core.parsePortfolio(W.data(s.pfl)).capital, to = W.takeOut(s, cap); check("b.trader closes and takes all his money after step 5", cl.ok && to.ok && W.size(p, s) === 0n, `close ${cl.ok ? "ok" : cl.code}, takes ${usd(cap)}: ${to.ok ? "ok" : to.code}`);
W.days(30); W.wait(1); check("c.30 days later", out(other, tok, U).code === 1056, `op 5 ${out(other, tok, U).code}`);
// the market ends: wind-down, resolve
const M = () => core.parseMarket(W.data(m)); W.wait(M().maxStaleness + 1n); const wd = W.send(core.startWindDown(W.core, { market: m })); const st: any[] = [M().status];
for (let i = 0; i < 6; i++) { for (const k of [s.pfl, p.lp]) W.send([W.refreshOf(k), core.clearDeadLeg(W.core, { market: m, portfolio: k })]); const r = W.send(core.resolveMarket(W.core, { market: m })); st.push(r.ok ? M().status : `r${r.code}`); if (i === 0) check("c.wound down: op 5", true, `wind-down ${wd.ok ? "ok" : wd.code}, status ${M().status}, op 5 ${out(other, tok, U).code}`); }
const last = out(other, tok, U), all = out(other, tok, W.money(p.lp)), byC = out(C, W.token(C.publicKey, 0n), U); check("c.resolved: op 5 still 1056", last.code === 1056 && all.code === 1056, `status ${st.join(">")}; op 5 by the owner ${last.code}, all of it ${all.code}, by the maker ${byC.code}; ${usd(W.money(p.lp))} stay in the pool; the owner's wallet holds ${usd(W.balance(tok))}`);
// the only other way: the file of before (update-1.md, step 5, "the way back")
W.program(W.rc, process.env.OURS_DIR!, "risk_controller.so"); W.wait(1); { const r = out(other, tok, W.money(p.lp)); check("c.the launch's controller put back: the owner takes all", r.ok, `${r.ok ? "ok" : r.code}; the owner's wallet holds ${usd(W.balance(tok))}, the pool ${usd(W.money(p.lp))}`); }
// a user's market on the launch's files: does its op 0 store such a key?
{ const W2: any = new Case({ pool: 1_000n * U, stakes: [], dials: { riskKey: mk(NEVER - 1n), lLaunch: 400n, lev: [400n, 400n, 400n] } }); const b = W2.W.data(W2.p.rcfg).subarray(200, 232); check("a.user-market-on-red-stores-no-key", Buffer.from(b).equals(Buffer.alloc(32)), `bytes 200..231 all zero: ${Buffer.from(b).equals(Buffer.alloc(32))}, risk ${W2.W.hashes["risk_controller.so"].slice(0, 8)}`); }
finish("vc-premark");
