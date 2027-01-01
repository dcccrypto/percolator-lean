/** client/btranche.ts against the program, part 2: texts, edges, sizes. Run: tsx e2e/litesvm/btranche-client-b.ts */
import { ComputeBudgetProgram, Keypair, PublicKey, TransactionInstruction } from "@solana/web3.js";
import { check, finish, TOKEN, U } from "./world.js";
import { TrancheWorld, PARAMS, usd } from "./btranche-client-world.js";
import * as BT from "../../client/btranche.js";
import * as C from "../../core2/index.js";
import * as LC from "../../client/launcher.js";
const err = async (f: () => any): Promise<string | null> => { try { await f(); return null; } catch (e) { return `${(e as Error).name}: ${String((e as Error).message ?? e).slice(0, 220)}`; } };
const world = (s = 50n) => { const x = new TrancheWorld(); x.bob(); { const r = x.junior(100n * U); if (!r.ok) throw new Error(`junior ${r.code}`); } const a = x.staker(); if (s) { const r = x.rawSenior(a, s * U); if (!r.ok) throw new Error(`senior ${r.code}`); } return { x, a }; };
const size = (x: TrancheWorld, ixs: TransactionInstruction[], signers: Keypair[], pay?: Keypair) => { const was = x.payer; if (pay) x.payer = pay; try { return x.tx(ixs, signers).bytes; } finally { x.payer = was; } };
async function main() {
  // ---- BT-final: a resolved market, the last staker is out, value is left on the dead shares
  for (const [id, gain] of [["control.final.nothing-left", 0n], ["final.dead-share-value", 30n]] as [string, bigint][]) {
    const { x, a } = world(); x.must(BT.requestExit(x.e, { receipt: a.rec.publicKey, owner: a.kp.publicKey, shares: x.receipt(a).shares }), [a.kp]); if (gain) x.gain(gain * U); x.wait(81); x.must(BT.completeExitUnsafe(x.e, { receipt: a.rec.publicKey, owner: a.kp.publicKey, destToken: a.tok }), [a.kp]);
    x.setMarket(x.l.market.publicKey, { status: 2n }); const v = await x.view(), b = x.books, all = b.jv + b.sv, r = x.send(BT.juniorWithdrawUnsafe(x.e, { owner: x.creator.publicKey, destToken: x.ctok, amount: all }), [x.creator]);
    check(id, r.ok && all - v.juniorWithdrawable <= 1000n, `shown as withdrawable ${usd(v.juniorWithdrawable)}, the program pays out ${usd(all)}: ${r.code ?? "landed"}`);
  }
  { const { x } = world(); x.setMarket(x.l.market.publicKey, { status: 2n }); const b0 = x.balance(x.ctok), v = await x.view(), ix = await BT.juniorWithdraw(x.conn, x.e, { owner: x.creator.publicKey, destToken: x.ctok, amount: v.juniorWithdrawable }), r = x.send(ix, [x.creator]); check("control.junior-withdraw", r.ok && v.juniorWithdrawable > 0n, `${r.code ?? "landed"}, shown ${usd(v.juniorWithdrawable)}, paid ${usd(x.balance(x.ctok) - b0)}`); }
  // ---- BT-lines: the caller passes its own minShares, the deposit lands, and the lines say it would be refused. One InsuranceModule share is worth 1 cent here
  for (const [id, amount, own] of [["control.lines.normal", 10n * U, undefined], ["lines.own-minshares", 499_999n, 1n]] as [string, bigint, bigint | undefined][]) {
    const x = new TrancheWorld(); x.bob(); x.gain(100_000n * U); x.must(BT.sync(x.e)); { const a = x.junior(100n * U), b = x.rawSenior(x.staker(), 50n * U); if (!a.ok || !b.ok) throw new Error(`${a.code} ${b.code}`); }
    const s = x.staker(), q = await x.quote(); let d: any = null; const e = await err(() => { d = x.stakerIxs(s, q, amount, own ? { minShares: own } : {}); }); const r = d ? x.send(d.ixs, d.signers) : null;
    check(id, !!r?.ok && !/would be refused/.test(d.d.mintLines.join(" ")), `amount ${amount}, refusal ${BT.mintQuote(q.books, amount).refusal}, build ${e ?? "ok"}, program ${r ? r.code ?? "landed" : "-"}, lines "${d?.d.mintLines[0]?.slice(0, 160)}"`);
  }
  // ---- BT-minjunior, the creator's side: a gain that nobody has settled (the creator's own donation: with no real staker in, all of it is the junior's), then a notice after the quote
  for (const [id, sync] of [["control.minjunior.notice-settled", true], ["minjunior.notice-after-quote", false]] as [string, boolean][]) {
    const x = new TrancheWorld(), s = x.staker(); x.junior(U); x.gain(100n * U); if (sync) x.must(BT.sync(x.e)); const q = await x.quote(), v = await x.view(), d = x.stakerIxs(s, q, 100n * U);
    x.must(BT.juniorNotice(x.bt, x.cfg.publicKey, { owner: x.creator.publicKey, amount: 80n * U }), [x.creator]); const r = x.send(d.ixs, d.signers), w = await x.view();
    check(id, !r.ok, `the view says ${usd(v.juniorKept)} of junior stays, the deposit carries minJunior ${usd(d.d.minJunior)}; the creator announces a release of $80: ${r.ok ? `the deposit LANDS with ${usd(w.juniorKept)} that stays` : `refused ${r.code}`}`);
  }
  // ---- BT-null: an answer of the node without the pool (a lagging node, or a wrong cfg)
  { const { x } = world(), c = x.conn as any, was = c.getMultipleAccountsInfo; c.getMultipleAccountsInfo = async (k: PublicKey[]) => { const r = await was(k); r[1] = null; return r; }; const e = await err(() => x.view()); check("null.pool", !!e && !/^TypeError/.test(e), `${e}`);
    c.getMultipleAccountsInfo = async (k: PublicKey[]) => { const r = await was(k); r[2] = null; return r; }; const v = await x.view(); console.log(`note.null.market: V ${usd(v.V)}, gate ${v.gate}, refusal ${BT.mintQuote(BT.stakerQuoteOf(x.cfg.publicKey, v, []).books, U).refusal}`); }
  // ---- BT-verify-accounts: a record account that is made but not launched yet
  { const { x } = world(), k = Keypair.generate().publicKey, ok = await err(() => BT.trancheVerifyAccounts(x.conn, k)); x.set(k, Buffer.alloc(LC.MARKET_RECORD_SIZE), x.launcher); const e = await err(() => BT.trancheVerifyAccounts(x.conn, k)); check("control.verify-accounts.missing", ok === null, `${ok}`); check("verify-accounts.zeroed", e === null, `${e}`); }
  // ---- an old quote: 10 000 slots later, and after the creator's notice; and a deposit before any junior
  { const { x } = world(), s = x.staker(), q = await x.quote(); x.wait(10_000); let d = x.stakerIxs(s, q, U); console.log("note.old-quote, nothing changed:", x.send(d.ixs, d.signers).code ?? "landed"); x.must(BT.juniorNotice(x.bt, x.cfg.publicKey, { owner: x.creator.publicKey, amount: 40n * U }), [x.creator]); d = x.stakerIxs(s, q, U); console.log("note.old-quote, after a notice:", x.send(d.ixs, d.signers).code ?? "landed");
    const y = new TrancheWorld(), t = y.staker(), qy = await y.quote(); console.log("note.first-deposit without a junior:", BT.mintQuote(qy.books, 10n * U).refusal, "| program", y.send([y.createIx(t.rec.publicKey, y.bt, BT.BT_REC_SIZE), BT.depositSenior(y.e, { receipt: t.rec.publicKey, freshReceipt: true, owner: t.kp.publicKey, sourceToken: t.tok, amount: 10n * U, minShares: 0n, minJunior: 0n, imReceiptSigner: true })], [t.rec, t.kp, y.im]).code ?? "landed"); }
  // ---- the other way round: a staker's exit lands between the two reads, so the view shows a loss that never was
  for (const [id, at] of [["control.torn.exit-quiet", 0], ["torn.exit-between", 2]] as [string, number][]) { const { x, a } = world(), b = x.staker(), s = x.staker(); x.must([x.createIx(b.rec.publicKey, x.bt, BT.BT_REC_SIZE), BT.depositSenior(x.e, { receipt: b.rec.publicKey, freshReceipt: true, owner: b.kp.publicKey, sourceToken: b.tok, amount: 120n * U, minShares: 0n, minJunior: 0n })], [b.rec, b.kp]);
    x.must(BT.requestExit(x.e, { receipt: b.rec.publicKey, owner: b.kp.publicKey, shares: x.receipt(b).shares }), [b.kp]); x.wait(81); x.calls = 0; x.hook = at ? (n) => { if (n === at) { x.hook = null; x.must(BT.completeExitUnsafe(x.e, { receipt: b.rec.publicKey, owner: b.kp.publicKey, destToken: b.tok }), [b.kp]); } } : null;
    const v = await x.view(); x.hook = null; const w = await x.view(), h = x.receipt(a).shares, val = (z: any) => BT.seniorRedeem(h, z.cfg.seniorShares, BT.settledOf(z.cfg, z.V).sv); let d: any = null; const e = await err(() => { d = x.stakerIxs(s, BT.stakerQuoteOf(x.cfg.publicKey, v, []), 10n * U); }); const r = d ? x.send(d.ixs, d.signers) : null;
    check(id, val(v) === val(w) && v.juniorKept === w.juniorKept, `a $50 stake is shown as ${usd(val(v))}, a moment later ${usd(val(w))}; junior ${usd(v.juniorKept)}, later ${usd(w.juniorKept)}; a deposit: ${e ?? r?.code ?? "lands"}`); }
  // ---- a stranger's tokens in the tranche's staging account and lamports on a receipt: nothing changes
  { const { x, a } = world(), s = x.staker(); x.patch(x.staging, (b) => b.writeBigUInt64LE(12_345n, 64)); const q = await x.quote(), d = x.stakerIxs(s, q, 10n * U), r = x.send(d.ixs, d.signers); check("control.stranger.staging-deposit", r.ok && x.receipt(s).shares === d.d.mint.shares, `${r.code ?? "landed"}`);
    x.must(BT.requestExit(x.e, { receipt: a.rec.publicKey, owner: a.kp.publicKey, shares: x.receipt(a).shares }), [a.kp]); x.wait(81); const b0 = x.balance(a.tok), ix = await BT.completeExit(x.conn, x.e, { receipt: a.rec.publicKey, owner: a.kp.publicKey, destToken: a.tok }), z = x.send(ix, [a.kp]); check("control.stranger.staging-exit", z.ok, `${z.code ?? "landed"}, paid ${usd(x.balance(a.tok) - b0)}, staging ${x.balance(x.staging)}`);
    const c = x.send(BT.closeReceipt(x.bt, { receipt: a.rec.publicKey, owner: a.kp.publicKey }), [a.kp]); check("control.close-receipt", c.ok, `${c.code ?? "landed"}`); }
  // ---- sizes with the two compute budget instructions, the owner pays
  { const { x, a } = world(), cb = [ComputeBudgetProgram.setComputeUnitLimit({ units: 400_000 }), ComputeBudgetProgram.setComputeUnitPrice({ microLamports: 1000 })], s = x.staker(), q = await x.quote(), d = x.stakerIxs(s, q, U), cfg = Keypair.generate(), im = Keypair.generate(), c = x.creator;
    const init = BT.initTranche({ prog: x.bt, cfg: cfg.publicKey, percProg: x.core, imProg: x.insurance, pool: x.l.pool, market: x.l.market.publicKey, dex: x.dex, mint: x.mint, launcherProg: x.launcher, record: x.l.record.publicKey, juniorOwner: c.publicKey, staging: x.staging, imReceipt: im.publicKey, tokenProgram: TOKEN, params: PARAMS, verify: { launcherCfg: x.lcfg.publicKey, oracleCfg: x.l.oracleCfg.publicKey, legs: [x.l.src.key] } } as any);
    const mk = [x.createIx(cfg.publicKey, x.bt, BT.BT_CFG_SIZE, c.publicKey), x.createIx(im.publicKey, x.insurance, C.MODULE_INS_RECEIPT_SIZE, c.publicKey)], l = x.plan(x.l.src, 1);
    const rows: [string, number][] = [["init tranche + 2 accounts", size(x, [...cb, ...mk, init], [cfg, im, c], c)], ["init tranche alone", size(x, [...cb, init], [cfg, im, c], c)], ["staker deposit + account", size(x, [...cb, ...d.ixs], d.signers, s.kp)], ["complete exit", size(x, [...cb, BT.completeExitUnsafe(x.e, { receipt: a.rec.publicKey, owner: a.kp.publicKey, destToken: a.tok })], [a.kp], a.kp)], ["launch market + 2 accounts", size(x, [...cb, ...x.accountIxs(l), x.launchIx(l)], x.signers(l), l.creator)]];
    for (const [k, b] of rows) check(`size.${k}`, b <= 1232, `${b} B`); }
  finish("btranche-client-b");
}
main().catch((e) => { console.log(e); process.exit(2); });
