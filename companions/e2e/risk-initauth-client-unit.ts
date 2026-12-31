/**
 * M4b client unit (no chain): the canonical-cfg rule `pickCanonicalCfg`, `assertCfgBound`, and the InitRisk account list with the
 * optional Launcher record (T8). Run: tsx e2e/risk-initauth-client-unit.ts (exit 1 on any failure).
 */
import { Keypair, PublicKey } from "@solana/web3.js";
import * as rc from "../client/risk.js";
import * as fr from "../client/feedrelay.js";
import { RC_CFG_SIZE, RERR, MREC, pickCanonicalCfg, assertCfgBound, initRisk, Dials } from "../client/risk.js";

let failed = 0;
const check = (id: string, ok: boolean, detail: string) => { if (!ok) failed++; console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const k = () => Keypair.generate().publicKey;
const RP = k(), CORE = k(), DEX = k(), MKT = k();
/** a cfg with the header fields the client binds on (magic "PLRC" @0, percolator @8, dex @40, market @72) */
const cfgBytes = (o: { percolator?: PublicKey; dex?: PublicKey; market?: PublicKey } = {}) => {
  const b = Buffer.alloc(RC_CFG_SIZE); b.writeUInt32LE(0x43524c50, 0); b.writeUInt8(rc.RC_CFG_VERSION, 7);
  (o.percolator ?? CORE).toBuffer().copy(b, 8); (o.dex ?? DEX).toBuffer().copy(b, 40); (o.market ?? MKT).toBuffer().copy(b, 72); return b;
};
const cand = (owner: PublicKey, data: Buffer) => ({ key: k(), owner, data });
const pins = { rcProgram: RP, percolator: CORE, dex: DEX, market: MKT, marketId: 0n };
const throws = (f: () => unknown, re: RegExp) => { try { f(); return false; } catch (e: any) { return re.test(String(e?.message)); } };

check("U1.error-code", RERR.notAuthority === 1039, `RERR.notAuthority = ${RERR.notAuthority}`);
check("U2.record-layout", MREC.size === 272 && MREC.market === 40 && MREC.creator === 72 && MREC.splitBump === 4 && MREC.magic === 0x524d4c50 && MREC.splitSeed.toString() === "lspl", "MREC mirrors Launcher RecOff");
{ const a = cand(RP, cfgBytes()); const p = pickCanonicalCfg([a], pins); check("U3.single-canonical", p.key.equals(a.key) && p.cfg.market.equals(MKT), "one cfg owned by the pinned RC, bound to Core/dex/market"); }
check("U4.wrong-owner", throws(() => pickCanonicalCfg([cand(k(), cfgBytes())], pins), /no RiskCfg owned by the pinned RC/), "a cfg under another program id is never canonical (retired RC ids accept strangers)");
check("U5.wrong-core", throws(() => pickCanonicalCfg([cand(RP, cfgBytes({ percolator: k() }))], pins), /no RiskCfg/), "cfg bound to another Core refused");
check("U6.wrong-market", throws(() => pickCanonicalCfg([cand(RP, cfgBytes({ market: k() }))], pins), /no RiskCfg/), "cfg bound to another market refused");
check("U7.not-a-cfg", throws(() => pickCanonicalCfg([cand(RP, Buffer.alloc(RC_CFG_SIZE))], pins), /no RiskCfg/), "a zeroed account of the RC is not a cfg");
check("U8.ambiguous", throws(() => pickCanonicalCfg([cand(RP, cfgBytes()), cand(RP, cfgBytes())], pins), /ambiguous: 2 RiskCfgs/), "two cfgs of the pinned RC for one market: refuse to pick");
{ const good = cand(RP, cfgBytes()); const p = pickCanonicalCfg([cand(k(), cfgBytes()), good, cand(RP, cfgBytes({ market: k() }))], pins);
  check("U9.foreign-ignored", p.key.equals(good.key), "foreign-owner and other-market candidates do not make a market ambiguous"); }
check("U10.assertCfgBound-kept", throws(() => assertCfgBound(rc.parseRiskCfg(cfgBytes()), { ...pins, percolator: k() }), /bound to Core/), "a cfg of another Core refused");
check("U11.remade-market", throws(() => pickCanonicalCfg([cand(RP, cfgBytes())], { ...pins, marketId: 7n }), /no RiskCfg/) && throws(() => assertCfgBound(rc.parseRiskCfg(cfgBytes()), { ...pins, marketId: 7n }), /closed and made again/), "the cfg of a closed market at the same address is not the cfg of the new one");
const dials: Dials = { lambdaBps: 1n, kinkBps: 1n, utilMaxBps: 1n, spreadBps: 1n, lLaunch: 1n, thr: [1n, 2n, 3n], lev: [1n, 1n, 1n], epochSlots: 1n, minAgeSlots: 0n,
  reportTtl: 1n, nFloorAtoms: 1n, venueMode: 0, attMaxTier: 0, riskAuth: k(), lpAuth: k(), riskKey: k() };
const base = { cfg: k(), payer: k(), percolator: CORE, dex: DEX, market: MKT, lpPortfolio: k(), rcPda: k(), bump: 255, dials };
{ const ix0 = initRisk(RP, base), rec = k(), ix1 = initRisk(RP, { ...base, launcherRecord: rec });
  check("U11.accounts", ix0.keys.length === 7 && ix1.keys.length === 8 && ix1.keys[7].pubkey.equals(rec) && !ix1.keys[7].isSigner && !ix1.keys[7].isWritable, `without a record 7 accounts, with a record 8 (read-only, 8th = record)`); }
{ const old = cfgBytes(); old.writeUInt8(6, 7); check("U7b.older-version", throws(() => rc.parseRiskCfg(old), /not a RiskCfg/), "a cfg of an older program version is not read as one of this version"); }
{ const [a, b, c] = [k(), k(), k()], h = [{ market: c, marketId: 9n }, { market: MKT, marketId: 5n }, { market: a, marketId: 2n }, { market: b, marketId: 4n }], o = rc.otherMarkets(MKT, 5n, h);
  check("U12.other-markets", o.pos === 2 && o.others.length === 3 && o.others[0].equals(a) && o.others[1].equals(b) && o.others[2].equals(c), "ascending, without the traded one, and its place among them");
  check("U13.two-markets-one-number", throws(() => rc.otherMarkets(MKT, 5n, [{ market: a, marketId: 5n }]), /one number/), "a stale read is refused");
  const t = rc.trade(RP, { ...base, marketId: 5n, takerPortfolio: k(), takerOwner: k(), takerBuys: true, qty: 7n, limitPx: rc.NO_LIMIT, held: h });
  check("U14.trade-accounts", t.keys.length === 13 && t.data.length === 24 && t.data[2] === 2 && t.keys.slice(10).every((x) => x.isWritable && !x.isSigner) && t.keys.filter((x) => x.isSigner).length === 1 && t.keys[7].isSigner, "10 fixed accounts, then the others; the taker's owner is the only signer"); }
check("U15.an-open-names-its-limit", throws(() => rc.trade(RP, { ...base, marketId: 5n, takerPortfolio: k(), takerOwner: k(), takerBuys: true, qty: 7n, held: [] }), /needs limitPx/), "an order that is not reduce-only without a limit is refused by the client");
// a balance is a node's word: one below nothing builds no transfer
{ const rec = (lamports: bigint) => () => rc.recordFirst(RP, { cfg: k(), payer: k(), takerPortfolio: k() }, { owner: k(), lamports });
  check("U16.record-balance-below-nothing", throws(rec(-1n), /holds -1 lamports/), "a balance below nothing at the record's address is refused");
  check("U17.record-balance-of-one", rec(1n)().length === 3, "one lamport of a stranger: a transfer of the rest and two calls"); }
{ const root = (lamports: bigint) => () => fr.initRootIxs(k(), { authority: k(), registrar: k() }, lamports);
  check("U18.root-balance-below-nothing", throws(root(-1n), /holds -1 lamports/), "a balance below nothing at the relay root's address is refused");
  check("U19.root-balance-of-nothing", root(0n)().length === 3, "nothing there: the whole rent and two calls"); }
console.log(failed ? `\nCLIENT UNIT: ${failed} FAILED` : "\nCLIENT UNIT: all ok"); process.exit(failed ? 1 : 0);
