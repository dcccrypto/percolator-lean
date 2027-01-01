/** What client/btranche.ts shows and builds, against the program, in the states where the two once differed. `control.*` is the same scene without the
 *  difficulty. Real ELFs. Run: tsx e2e/litesvm/btranche-client-a.ts */
import { Keypair, PublicKey } from "@solana/web3.js";
import { check, finish, U } from "./world.js";
import { TrancheWorld, usd } from "./btranche-client-world.js";
import * as BT from "../../client/btranche.js";
import * as C from "../../core2/index.js";
import * as LC from "../../client/launcher.js";
const err = async (f: () => any): Promise<string | null> => { try { await f(); return null; } catch (e) { return String((e as Error).message ?? e).slice(0, 220); } };
const world = (j = 100n, s = 50n) => { const x = new TrancheWorld(); const bob = x.bob(); void bob; if (j) { const r = x.junior(j * U); if (!r.ok) throw new Error(`junior ${r.code}`); } const a = x.staker(); if (s) { const r = x.rawSenior(a, s * U); if (!r.ok) throw new Error(`senior ${r.code}`); } return { x, a }; };

async function main() {
// ---- BT-status: the market is winding down or resolved
for (const [id, status] of [["control.status.active", 0], ["status.winddown", 1], ["status.resolved", 2]] as [string, number][]) {
  const { x } = world(), s = x.staker(); if (status) x.setMarket(x.l.market.publicKey, { status: BigInt(status) });
  const q = await x.quote(), mq = BT.mintQuote(q.books, 10n * U); let built: any = null; const e = await err(() => { built = x.stakerIxs(s, q, 10n * U); });
  const r = built ? x.send(built.ixs, built.signers) : null;
  check(id, status === 0 ? !!r?.ok : !(built && !r!.ok), `problems ${JSON.stringify(q.problems)}, refusal ${mq.refusal}, build ${e ?? "ok"}, program ${r ? r.code ?? "landed" : "-"}`);
}
// ---- BT-min: below minDeposit
for (const [id, amount] of [["control.min.at", 1000n], ["min.below", 999n]] as [string, bigint][]) {
  const { x } = world(), s = x.staker(), q = await x.quote(), mq = BT.mintQuote(q.books, amount); let built: any = null; const e = await err(() => { built = x.stakerIxs(s, q, amount); });
  const r = built ? x.send(built.ixs, built.signers) : null; check(id, id.startsWith("control") ? !!r?.ok : !(built && !r!.ok), `minDeposit ${x.books.minDeposit}, amount ${amount}, refusal ${mq.refusal}, build ${e ?? "ok"}, program ${r ? r.code ?? "landed" : "-"}`);
}
// ---- BT-minjunior: a charge that no one has settled yet
for (const [id, loss, sync] of [["control.minjunior.settled", 10n, true], ["minjunior.unsettled-loss", 10n, false]] as [string, bigint, boolean][]) {
  const { x } = world(), s = x.staker(); x.charge(loss * U); if (sync) x.must(x.sync());
  const q = await x.quote(); let built: any = null; const e = await err(() => { built = x.stakerIxs(s, q, 10n * U); }); const r = built ? x.send(built.ixs, built.signers) : null;
  check(id, !(built && !r!.ok), `books kept ${usd(q.books.cushion!.kept)}, minJunior ${usd(q.minJunior)}, problems ${q.problems.length}, refusal ${BT.mintQuote(q.books, 10n * U).refusal}, build ${e ?? "ok"}, program ${r ? r.code ?? "landed" : "-"}`);
}
// the other side: an unsettled gain: the cushion passes on the settled junior, the bound is the stored one
for (const [id, sync] of [["control.minjunior.gain-settled", true], ["minjunior.unsettled-gain", false]] as [string, boolean][]) {
  const { x } = world(100n, 50n), s = x.staker(); x.charge(90n * U); x.must(x.sync()); x.gain(90n * U); if (sync) x.must(x.sync());
  const q = await x.quote(), kept = q.books.cushion!.kept, d = x.stakerIxs(s, q, 10n * U);
  // between the quote and the deposit the same gain goes again: the junior falls far below the one the quote priced
  x.charge(60n * U); const r = x.send(d.ixs, d.signers);
  check(id, !r.ok, `the quote's cushion counts ${usd(kept)} of junior, minJunior ${usd(q.minJunior)}; after a charge of $60 the deposit ${r.ok ? `LANDED against a junior of ${usd(x.books.jv)}` : `is refused ${r.code}`}`);
}
// ---- BT-torn: a deposit of another staker lands between the two reads
for (const [id, at] of [["control.torn.quiet", 0], ["torn.deposit-between", 2]] as [string, number][]) {
  const { x } = world(), b = x.staker(); x.calls = 0; x.hook = at ? (n) => { if (n === at) { const h = x.hook; x.hook = null; const r = x.rawSenior(b, 100n * U); if (!r.ok) throw new Error(`b ${r.code}`); x.hook = h; } } : null;
  const v = await x.view(); x.hook = null; const w = await x.view(), q = BT.stakerQuoteOf(x.cfg.publicKey, v, []), q2 = BT.stakerQuoteOf(x.cfg.publicKey, w, []);
  const m = BT.mintQuote(q.books, 10n * U), m2 = BT.mintQuote(q2.books, 10n * U);
  check(id, m.priceE6 === m2.priceE6 && q.books.L.jv === q2.books.L.jv, `price ${m.priceE6} against ${m2.priceE6}, junior ${usd(q.books.L.jv)} against ${usd(q2.books.L.jv)}, minShares ${m.minShares} against ${m2.minShares}, inSync ${v.inSync}`);
}
// ---- BT-dex: the market key holds a market of another dex (closed and made again): what the pay-out path says
{
  const { x, a } = world(); x.must(BT.requestExit(x.e, { receipt: a.rec.publicKey, owner: a.kp.publicKey, shares: x.receipt(a).shares }), [a.kp]); x.wait(81);
  const go = async (id: string, want: boolean) => { let ix: any = null; const e = await err(async () => { ix = await BT.completeExit(x.conn, x.e, { receipt: a.rec.publicKey, owner: a.kp.publicKey, destToken: a.tok }); }); const r = ix ? x.send(ix, [a.kp]) : null;
    check(id, want ? !!r?.ok : !(ix && !r!.ok), `build ${e ?? "ok"}, program ${r ? r.code ?? "landed" : "-"}`); };
  const snap = x.data(x.l.market.publicKey), other = Keypair.generate().publicKey; x.patch(x.l.market.publicKey, (b) => other.toBuffer().copy(b, 16)); await go("dex.complete-exit", false);
  let ix: any = null; const je = await err(async () => { ix = await BT.juniorWithdraw(x.conn, x.e, { owner: x.creator.publicKey, destToken: x.ctok, amount: U }); }); void je; const v = await x.view(); x.setMarket(x.l.market.publicKey, { status: 2n }); const v2 = await x.view();
  const jr = x.send(BT.juniorWithdrawUnsafe(x.e, { owner: x.creator.publicKey, destToken: x.ctok, amount: v2.juniorWithdrawable }), [x.creator]);
  check("dex.junior-withdrawable", v2.juniorWithdrawable === 0n || jr.ok, `shown ${usd(v2.juniorWithdrawable)} (open ${usd(v.juniorWithdrawable)}), program ${jr.code ?? "landed"}`);
  x.patch(x.l.market.publicKey, (b) => snap.copy(b)); await go("control.dex.complete-exit", true);
}
// ---- BT-verified: the launcher has taken its mark off the market
for (const [id, v] of [["control.verified.1", 1], ["verified.0", 0]] as [string, number][]) { const { x } = world(); x.patch(x.l.record.publicKey, (b) => { b[5] = v; }); const p = (await x.quote()).problems, leave = await BT.verifyTranche(x.conn, x.bt, x.cfg.publicKey, x.expect); check(id, (v ? !p.length : p.length > 0) && !leave.length, `record.verified ${v}: problems of a deposit ${JSON.stringify(p)}, of the tranche for somebody who leaves ${JSON.stringify(leave)}`); }
// ---- BT-foreign: a receipt that is not the tranche's, before the first deposit
{ const x = new TrancheWorld(); x.bob(); const v0 = await x.view(); check("control.foreign.empty", v0.V === 0n && v0.juniorWithdrawable === 0n, `V ${v0.V}`);
  x.must([x.putIx(x.im.publicKey, x.creator.publicKey, x.ctok, 400n * U)], [x.im, x.creator]); const v = await x.view(); check("foreign.own-deposit", v.V === 0n, `V ${usd(v.V)} shown for a tranche with no deposit; the program reads 0`); }
// ---- BT-owner: a cfg and a staker receipt of another program
{ const { x, a } = world(); x.must(BT.requestExit(x.e, { receipt: a.rec.publicKey, owner: a.kp.publicKey, shares: x.receipt(a).shares }), [a.kp]); x.wait(81);
  const fake = Keypair.generate().publicKey, d = x.data(x.cfg.publicKey); d.writeBigUInt64LE(10n ** 12n, 400); x.set(fake, d, Keypair.generate().publicKey); const e = await err(() => BT.readTranche(x.conn, fake, x.bt));
  check("owner.cfg", e !== null, `readTranche of a cfg owned by another program: ${e ?? "shown"}`);
  const fr = Keypair.generate().publicKey; x.set(fr, x.data(a.rec.publicKey), Keypair.generate().publicKey); let ix: any = null; const e2 = await err(async () => { ix = await BT.completeExit(x.conn, x.e, { receipt: fr, owner: a.kp.publicKey, destToken: a.tok }); }); const r = ix ? x.send(ix, [a.kp]) : null;
  check("owner.receipt", !(ix && !r!.ok), `build ${e2 ?? "ok"}, program ${r ? r.code ?? "landed" : "-"}`); }
// ---- BT-ticket: early, expired, no request
{ const { x, a } = world(); const go = async () => { let ix: any = null; const e = await err(async () => { ix = await BT.completeExit(x.conn, x.e, { receipt: a.rec.publicKey, owner: a.kp.publicKey, destToken: a.tok }); }); const r = ix ? x.send(ix, [a.kp]) : null; return `build ${e ?? "ok"}, program ${r ? r.code ?? "landed" : "-"}`; };
  console.log("note.ticket.none:", await go()); x.must(BT.requestExit(x.e, { receipt: a.rec.publicKey, owner: a.kp.publicKey, shares: x.receipt(a).shares }), [a.kp]); console.log("note.ticket.early:", await go()); x.wait(500); console.log("note.ticket.expired:", await go()); }
void PublicKey; void C; void LC;
finish("btranche-client-a");
}
main().catch((e) => { console.log(e); process.exit(2); });
