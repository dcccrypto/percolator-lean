/**
 * docs/closed-dex.md, "One pool for each market". A market of the Launcher takes its creator's pool and no other. A market that somebody makes straight in Core
 * can have several: its fees go to an address of a program of theirs, and that program's record names whom it likes, one after the other.
 */
// @ts-ignore
import { OrderWorld, type GPool } from "@litesvm/orderworld.js";
// @ts-ignore
import { U } from "@litesvm/world.js";
import { Keypair, PublicKey } from "@solana/web3.js";
import * as core from "../../core2/index.js";
import * as rc from "../../client/risk.js";
const W: any = new OrderWorld(), p: GPool = W.user(20_000n * U, {}, {}, 100n * U), C = p.l.creator, m = p.l.market.publicKey, record = p.l.record.publicKey;
let bad = 0;
const row = (id: string, got: any, want: number | string | null) => { const good = want === null ? got.ok : !got.ok && got.code === want; if (!good) bad++; console.log(`${good ? "ok  " : "FAIL"} ${id}: ${got.ok ? "works" : `refused ${got.code}`}`); };
const wallet = () => { const k = Keypair.generate(); W.lamports(k.publicKey, 5_000_000_000); return k; };
/** InitRisk of `who` on `market`; `at`: whose address the config stands at */
const pool = (who: Keypair, market: PublicKey, rec: PublicKey | undefined, fresh = true, at = who.publicKey) => {
  const cfg = rc.deriveRiskCfg(W.rc, market, at)[0], [pda, bump] = rc.deriveRcPda(W.rc, cfg), lp = Keypair.generate();
  return W.send([...(fresh ? rc.prepareCfgIxs(W.rc, { market, creator: at, payer: who.publicKey, lamports: W.rent(rc.RC_CFG_SIZE) }) : []),
    core.createProgramAccount({ payer: who.publicKey, account: lp.publicKey, programId: W.core, space: core.PORTFOLIO_SIZE, lamports: W.rent(core.PORTFOLIO_SIZE) }),
    rc.initRisk(W.rc, { cfg, payer: who.publicKey, percolator: W.core, dex: W.dex, market, lpPortfolio: lp.publicKey, rcPda: pda, bump, dials: W.dials(who.publicKey), launcherRecord: rec })], [who, lp]);
};
const x = wallet(), y = wallet(), before = Buffer.from(W.data(p.rcfg));
row("launched market: the creator again", pool(C, m, record, false), "AccountAlreadyInitialized");
row("launched market: a stranger with the creator's record", pool(x, m, record), 1039);
row("launched market: a stranger without a record", pool(x, m, undefined), 1039);
{ // the same bytes with the stranger's name in them, in an account of another program
  const false_ = Keypair.generate().publicKey, b = Buffer.from(W.data(record)); x.publicKey.toBuffer().copy(b, 72); W.set(false_, b, Keypair.generate().publicKey);
  row("launched market: a stranger with a record of another program", pool(x, m, false_), 1039);
}
if (!before.equals(W.data(p.rcfg))) { bad++; console.log("FAIL the pool's config changed"); }
{ // straight in Core: the fees go to an address of the maker's own program, whose record can be written anew
  const prog = Keypair.generate().publicKey, rec = Keypair.generate().publicKey, [to, bump] = PublicKey.findProgramAddressSync([Buffer.from("lspl"), rec.toBuffer()], prog);
  const own = W.market(x.publicKey, { im: 2000n, mm: 1000n, maxMove: 90n, maxStaleness: 4500n, reward: to, tradeFee: 10n }) as PublicKey;
  const write = (who: PublicKey) => { const b = Buffer.alloc(272); b.writeUInt32LE(0x524d4c50, 0); b[4] = bump; own.toBuffer().copy(b, 40); who.toBuffer().copy(b, 72); W.set(rec, b, prog); };
  write(x.publicKey); row("a market made straight in Core: its maker's first pool", pool(x, own, rec), null);
  write(y.publicKey); row("a market made straight in Core: a second pool", pool(y, own, rec), null);
  // so the promise of the lock is for a market whose fees go to a record of our Launcher (`onePool`); that the relay is ours says nothing about it
  const says = (id: string, got: boolean, want: boolean) => { if (got !== want) bad++; console.log(`${got === want ? "ok  " : "FAIL"} ${id}: ${got}`); }, at = (k: PublicKey) => core.parseMarket(W.data(k));
  says("one pool: the launched market", rc.onePool(W.launcher, record, at(m)), true); says("one pool: the one with two, by its own record", rc.onePool(W.launcher, rec, at(own)), false); says("one pool: the one with two, by the record of another market", rc.onePool(W.launcher, record, at(own)), false);
}
console.log(`closed-onepool: ${bad} failed`); process.exit(bad ? 1 : 0);
