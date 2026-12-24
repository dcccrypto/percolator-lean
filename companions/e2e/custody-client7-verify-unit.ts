/** Offline unit rows for client/custody.ts verifyPosition (checklist item 4, group verify, ids VF*). No chain: synthetic Core / custody accounts.
 *  CUSTODY_CLIENT = module path (default ../client/custody.js). Each row asserts an exact problem list or a problem substring.
 *  Run: tsx custody-client7-verify-unit.ts */
import { Keypair, PublicKey } from "@solana/web3.js";
import * as H from "../client/custody.js";
import { MktOff } from "../core2/index.js";

const CLIENT = process.env.CUSTODY_CLIENT || "../client/custody.js";
const K = (b: number) => new PublicKey(Buffer.alloc(32, b));
const CP = K(1), P = K(2), DEX = K(3), REC = K(4), PFL = K(5), NFT = K(6), MKT = K(7), TOK = K(8), SELLER = K(9), OTHER = K(10), INS = K(11), BUF = K(12);
const TOKEN = new PublicKey("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"), TOKEN22 = new PublicKey("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
const PDA = H.deriveCustodyPda(CP, REC)[0];
const U64 = H.U64_MAX;
let bad = 0; const row = (id: string, ok: boolean, d: string) => { if (!ok) bad++; console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${d}`); return ok; };
const seq = (x: string[]) => `[${x.join("; ")}]`;
const has = (r: string[], s: string) => r.some((x) => x.includes(s));
type Acct = { owner: PublicKey; data: Buffer } | null;

function market(o: { status?: number; bps?: number; R?: bigint; I?: bigint; P?: bigint; F?: bigint; kLong?: bigint; kShort?: bigint; oracle?: PublicKey; ins?: PublicKey; buf?: PublicKey } = {}) {
  const m = Buffer.alloc(424); m[4] = o.status ?? 0; m.writeUInt16LE(o.bps ?? 0, 6);
  (o.oracle ?? K(40)).toBuffer().copy(m, 48);
  m.writeBigUInt64LE(o.R ?? 0n, 360); m.writeBigUInt64LE(o.I ?? 0n, 368); m.writeBigUInt64LE(o.P ?? 0n, 376);
  m.writeBigUInt64LE(o.kLong ?? 10n ** 12n, 304); m.writeBigUInt64LE(o.kShort ?? 10n ** 12n, 312); m.writeBigUInt64LE(o.F ?? 0n, 384);
  if (o.ins) o.ins.toBuffer().copy(m, 112); if (o.buf) o.buf.toBuffer().copy(m, 144); return m;
}
function portfolio(o: { side?: number; rawBasis?: bigint; entryK?: bigint; posPnl?: bigint } = {}) {   // one leg in slot 0
  const d = Buffer.alloc(904); DEX.toBuffer().copy(d, 8); PDA.toBuffer().copy(d, 40);
  const l = 136; d[l] = 1; d[l + 1] = o.side ?? 1; MKT.toBuffer().copy(d, l + 16);
  d.writeBigUInt64LE(o.rawBasis ?? 20_000_000n, l + 48); d.writeBigUInt64LE(o.entryK ?? 10n ** 12n, l + 56); d.writeBigUInt64LE(o.posPnl ?? 0n, l + 64); return d;
}
function world(o: { mk?: Buffer; pf?: Buffer } = {}) {
  const recB = Buffer.alloc(144); recB.writeUInt32LE(0x53554350, 0); P.toBuffer().copy(recB, 8); DEX.toBuffer().copy(recB, 40); PFL.toBuffer().copy(recB, 72); NFT.toBuffer().copy(recB, 104);
  const cfgB = Buffer.alloc(80); cfgB.writeUInt32LE(0x46434350, 0); P.toBuffer().copy(cfgB, 8); DEX.toBuffer().copy(cfgB, 40);
  const mint = Buffer.alloc(82); mint.writeBigUInt64LE(1n, 36); mint.writeUInt32LE(1, 46); PDA.toBuffer().copy(mint, 50);
  const tok = Buffer.alloc(165); NFT.toBuffer().copy(tok, 0); tok.writeBigUInt64LE(1n, 64); tok[108] = 2;
  return new Map<string, Acct>([[REC, { owner: CP, data: recB }], [H.deriveCfgPda(CP)[0], { owner: CP, data: cfgB }], [PFL, { owner: P, data: o.pf ?? portfolio() }],
    [MKT, { owner: P, data: o.mk ?? market() }], [NFT, { owner: TOKEN, data: mint }], [TOK, { owner: TOKEN, data: tok }]].map(([k, v]) => [(k as PublicKey).toBase58(), v as Acct]));
}
let slotNow = 0;
const conn = (w: Map<string, Acct>) => ({ getSlot: async () => slotNow, getAccountInfo: async (key: PublicKey) => { const a = w.get(key.toBase58()); return a ? { ...a, lamports: 1, executable: false, rentEpoch: 0 } : null; } }) as any;
const at = (w: Map<string, Acct>, k: PublicKey) => w.get(k.toBase58())!;

async function main() {
  const C: any = await import(CLIENT);
  const vp = async (w: Map<string, Acct>, ex: any = {}): Promise<string[] | string> => { try { return await C.verifyPosition(conn(w), CP, REC, { percolator: P, dex: DEX, ...ex }); } catch (e: any) { return `THROWS ${e.message}`; } };
  const vl = async (w: Map<string, Acct>, ex: any = {}) => { const r = await vp(w, ex); return Array.isArray(r) ? r : [String(r)]; };
  const eq = (r: string[], want: string[]) => r.length === want.length && r.every((x, i) => x === want[i]);
  const pfls = (w: Map<string, Acct>) => at(w, PFL)!.data;
  let r: string[], w: Map<string, Acct>;

  // ---- VF1: record / config
  r = await vl(world(), { sellerTok: TOK, snapshot: C.portfolioSnapshot(PFL, portfolio()) });
  row("VF1a.genuine-position-with-sellerTok-and-snapshot-no-problems", r.length === 0, seq(r));
  w = world(); w.delete(REC.toBase58()); r = await vl(w);
  row("VF1b.record-missing-refused", eq(r, ["record is not owned by the custody program"]), seq(r));
  w = world(); at(w, REC)!.owner = OTHER; r = await vl(w);
  row("VF1c.record-owned-by-other-program-refused", eq(r, ["record is not owned by the custody program"]), seq(r));
  w = world(); w.delete(H.deriveCfgPda(CP)[0].toBase58()); r = await vl(w);
  row("VF1d.config-missing-flagged", eq(r, ["custody config is not initialised"]), seq(r));
  w = world(); at(w, H.deriveCfgPda(CP)[0])!.owner = OTHER; r = await vl(w);
  row("VF1e.config-owned-by-other-program-flagged", eq(r, ["custody config is not initialised"]), seq(r));
  w = world(); K(60).toBuffer().copy(at(w, H.deriveCfgPda(CP)[0])!.data, 8); r = await vl(w);
  row("VF1f.config-percolator-pin-differs-only-flagged", eq(r, ["record Core/Dex differ from the custody config pins"]), seq(r));
  w = world(); K(61).toBuffer().copy(at(w, H.deriveCfgPda(CP)[0])!.data, 40); r = await vl(w);
  row("VF1g.config-dex-pin-differs-only-flagged", eq(r, ["record Core/Dex differ from the custody config pins"]), seq(r));
  r = await vl(world(), { percolator: K(62) });
  row("VF1h.expected-core-differs-flagged", r.length === 1 && r[0] === `record Core ${P.toBase58()} is not the expected Core`, seq(r));
  r = await vl(world(), { dex: K(63) });
  row("VF1i.expected-dex-differs-flagged", r.length === 1 && r[0] === `record Dex ${DEX.toBase58()} is not the expected Dex`, seq(r));

  // ---- VF2: portfolio account
  w = world(); w.delete(PFL.toBase58()); r = await vl(w);
  row("VF2a.portfolio-missing-flagged", eq(r, ["portfolio is not owned by the record's Core"]), seq(r));
  w = world(); at(w, PFL)!.owner = OTHER; r = await vl(w);
  row("VF2b.portfolio-owned-by-other-flagged", eq(r, ["portfolio is not owned by the record's Core"]), seq(r));
  w = world(); K(64).toBuffer().copy(pfls(w), 8); r = await vl(w);
  row("VF2c.portfolio-dex-differs-flagged", eq(r, ["portfolio Dex differs"]), seq(r));
  w = world(); pfls(w)[7] = 1; r = await vl(w);
  row("VF2d.byte-before-dex-field-is-not-part-of-the-dex", r.length === 0, seq(r));
  w = world(); K(65).toBuffer().copy(pfls(w), 40); r = await vl(w);
  row("VF2e.portfolio-owner-not-custody-pda-flagged", eq(r, ["portfolio owner is not the custody PDA"]), seq(r));
  for (const [id, off] of [["first", 72], ["middle", 90], ["last", 103]] as const) {
    w = world(); pfls(w)[off] = 1; r = await vl(w);
    row(`VF2f.matcher-binding-byte-${id}-flagged`, eq(r, ["portfolio has a matcher binding (an LP matcher can trade it)"]), seq(r));
  }
  w = world(); pfls(w)[104] = 1; r = await vl(w);
  row("VF2g.byte-104-is-not-matcher-binding", r.length === 0, seq(r));
  w = world(); pfls(w)[136 + 15] = 1; r = await vl(w);
  row("VF2h.byte-15-of-a-leg-is-not-the-market-key", r.length === 0, seq(r));

  // ---- VF3: snapshot
  const snap = C.portfolioSnapshot(PFL, portfolio());
  w = world(); pfls(w)[900] = 1; r = await vl(w, { snapshot: snap });
  row("VF3a.changed-bytes-same-length-flagged", eq(r, ["portfolio bytes changed since the snapshot"]), seq(r));
  w = world(); at(w, PFL)!.data = Buffer.concat([portfolio(), Buffer.alloc(8)]); r = await vl(w, { snapshot: snap });
  row("VF3b.longer-portfolio-flagged-not-thrown", eq(r, ["portfolio has 912 bytes, want 904"]), seq(r));
  w = world(); r = await vl(w, { snapshot: snap });
  row("VF3c.matching-snapshot-quiet", r.length === 0, seq(r));
  w = world(); at(w, PFL)!.data = Buffer.concat([portfolio(), Buffer.alloc(8)]); r = await vl(w);
  row("VF3d.the-length-is-checked-without-a-snapshot-too", eq(r, ["portfolio has 912 bytes, want 904"]), seq(r));

  // ---- VF4: market account and authorities
  w = world(); w.delete(MKT.toBase58()); r = await vl(w);
  row("VF4a.market-missing-flagged", eq(r, [`leg 0: market ${MKT.toBase58()} missing`]), seq(r));
  for (const len of [423, 425]) { w = world(); at(w, MKT)!.data = Buffer.alloc(len); r = await vl(w);
    row(`VF4b.market-${len}B-flagged-not-thrown`, eq(r, [`leg 0: market ${MKT.toBase58()} missing`]), seq(r)); }
  w = world({ mk: market({ oracle: OTHER }) }); r = await vl(w, { seller: SELLER });
  row("VF4c.seller-given-oracle-authority-is-someone-else-quiet", r.length === 0, seq(r));
  w = world({ mk: market({ oracle: SELLER }) }); r = await vl(w, { seller: SELLER });
  row("VF4d.seller-is-oracle-authority-flagged", eq(r, [`leg 0: the seller is market ${MKT.toBase58()}'s oracle authority (spec: R-7)`]), seq(r));
  w = world({ mk: market({ oracle: new PublicKey(Buffer.concat([Buffer.from([1]), Buffer.alloc(31, 3)])) }) }); r = await vl(w);
  row("VF4e.oracle-key-read-from-offset-48-exactly", r.length === 0, seq(r));
  { const m = market({ oracle: K(40) }); m[47] = 1; w = world({ mk: m }); r = await vl(w);
    row("VF4f.byte-47-is-not-part-of-the-oracle-key", r.length === 0, seq(r)); }
  { const m = market(); m[3] = 9; m[5] = 9; w = world({ mk: m }); r = await vl(w);
    row("VF4g.status-read-at-offset-4-only", r.length === 0, seq(r)); }
  for (const st of [1, 2]) { w = world({ mk: market({ status: st }) }); r = await vl(w);
    row(`VF4h.market-status-${st}-flagged-with-its-status`, eq(r, [`leg 0: market ${MKT.toBase58()} is not active (status ${st})`]), seq(r)); }
  // insurance / buffer authority
  w = world({ mk: market({ ins: INS }) }); r = await vl(w, { seller: SELLER });
  row("VF4i.seller-given-insurance-authority-someone-else-quiet", r.length === 0, seq(r));
  w = world({ mk: market({ ins: INS }) }); r = await vl(w);
  row("VF4j.insurance-authority-no-seller-no-trusted-quiet", r.length === 0, seq(r));
  w = world({ mk: market({ buf: BUF }) }); r = await vl(w, { seller: SELLER });
  row("VF4k.seller-given-buffer-authority-someone-else-quiet", r.length === 0, seq(r));
  w = world({ mk: market({ ins: SELLER }) }); r = await vl(w, { seller: SELLER });
  row("VF4l.seller-is-insurance-authority-flagged", eq(r, [`leg 0: the seller is market ${MKT.toBase58()}'s insurance authority (spec: R-4)`]), seq(r));
  w = world({ mk: market({ ins: SELLER }) }); r = await vl(w, { seller: SELLER, trustedOracleAuths: [K(40)] });
  row("VF4m.seller-insurance-authority-flagged-once-not-also-untrusted", eq(r, [`leg 0: the seller is market ${MKT.toBase58()}'s insurance authority (spec: R-4)`]), seq(r));
  w = world({ mk: market({ ins: INS }) }); r = await vl(w, { seller: SELLER, trustedOracleAuths: [K(40), INS] });
  row("VF4n.trusted-insurance-authority-quiet", r.length === 0, seq(r));
  w = world({ mk: market({ ins: INS }) }); r = await vl(w, { seller: SELLER, trustedOracleAuths: [K(40)] });
  row("VF4o.untrusted-insurance-authority-flagged-when-not-seller", eq(r, [`leg 0: market ${MKT.toBase58()} insurance authority ${INS.toBase58()} is not trusted`]), seq(r));

  // ---- VF4p: the age of the price (Core: at most maxStaleness slots); a leg without a position has no value that a price could change
  for (const [now, side, old] of [[1050, 1, false], [1051, 1, true], [1051, 2, true], [1051, 0, false], [900, 1, false]] as const) {
    w = world({ pf: portfolio({ side, ...(side ? {} : { rawBasis: 0n }) }) }); const m = at(w, MKT)!.data; m.writeBigUInt64LE(1000n, Number(MktOff.lastOracleSlot)); m.writeBigUInt64LE(50n, Number(MktOff.maxStaleness)); slotNow = now; r = await vl(w); slotNow = 0;
    row(`VF4p.price-of-slot-1000-with-50-allowed-at-slot-${now}-side-${side}`, old ? r.length === 1 && has(r, "is too old (51 slots, at most 50)") : r.length === 0, seq(r)); }

  // ---- VF5: leg refresh outcome through verifyPosition (side, K, claim)
  const SK = 10n ** 12n + 5_000_000_000n;   // a K gain of 5e9 on rawBasis 2e7 = 2e7 * 5e9 / 1e10 = 1e7
  const claimMsg = (n: bigint) => `PnL claim ${n} now`;
  w = world({ pf: portfolio({ side: 2, posPnl: 7n }), mk: market({ kLong: 10n ** 12n, kShort: SK }) }); r = await vl(w);
  row("VF5a.short-leg-side-2-reads-short-K-lazy-gain-in-claim", r.length === 1 && has(r, claimMsg(10_000_007n)) && has(r, "would not pay"), seq(r));
  w = world({ pf: portfolio({ side: 1, posPnl: 7n }), mk: market({ kLong: SK, kShort: 10n ** 12n }) }); r = await vl(w);
  row("VF5b.long-leg-side-1-reads-long-K-lazy-gain-in-claim", r.length === 1 && has(r, claimMsg(10_000_007n)) && has(r, "would not pay"), seq(r));
  w = world({ pf: portfolio({ side: 1, posPnl: 7n }), mk: market({ kLong: 10n ** 12n, kShort: SK }) }); r = await vl(w);
  row("VF5c.long-leg-ignores-short-K", r.length === 1 && has(r, claimMsg(7n)), seq(r));
  w = world({ pf: portfolio({ side: 2, posPnl: 7n }), mk: market({ kLong: SK, kShort: 10n ** 12n }) }); r = await vl(w);
  row("VF5d.short-leg-ignores-long-K", r.length === 1 && has(r, claimMsg(7n)), seq(r));
  // deferred market: Core pays nothing now, ResolveMarket / ClaimResolved handle it: only the status flag
  w = world({ pf: portfolio({ posPnl: 50n }), mk: market({ status: 1, bps: 10000, R: 1000n, I: 1000n, P: 50n }) }); r = await vl(w);
  row("VF5e.deferred-market-with-claim-only-status-flag", eq(r, [`leg 0: market ${MKT.toBase58()} is not active (status 1)`]), seq(r));
  // the two wordings of the unpaid-claim flag
  w = world({ pf: portfolio({ posPnl: 100n }), mk: market({ bps: 0, R: 0n, I: 1000n, P: 100n }) }); r = await vl(w);
  row("VF5f.unpaid-claim-sum-below-claims-wording", r.length === 1 && has(r, "< claims 100") && !has(r, "passes 2^64-1"), seq(r));
  w = world({ pf: portfolio({ posPnl: U64 - 40n }), mk: market({ bps: 10000, R: U64 - 100n, I: 100n, P: U64 - 50n }) }); r = await vl(w);
  row("VF5g.sum-exactly-2^64-1-is-not-an-overflow", r.length === 1 && has(r, "would not pay") && has(r, "< claims") && !has(r, "passes 2^64-1"), seq(r));
  w = world({ pf: portfolio({ posPnl: 1n }), mk: market({ bps: 0, R: 1n, I: 0n, P: 1n }) }); r = await vl(w);
  row("VF5h.paid-now-claim-of-1-flagged-not-in-capital", r.length === 1 && has(r, "PnL claim 1 is not in capital yet"), seq(r));
  w = world({ pf: portfolio({ posPnl: 0n }), mk: market({ bps: 0, R: 1n, I: 0n, P: 1n }) }); r = await vl(w);
  row("VF5i.paid-now-claim-of-0-quiet", r.length === 0, seq(r));

  // ---- VF6: NFT mint
  w = world(); w.delete(NFT.toBase58()); r = await vl(w);
  row("VF6a.mint-missing-flagged", eq(r, ["NFT mint is not a classic SPL mint"]), seq(r));
  w = world(); at(w, NFT)!.owner = TOKEN22; r = await vl(w);
  row("VF6b.mint-owned-by-token-2022-flagged", eq(r, ["NFT mint is not a classic SPL mint"]), seq(r));
  for (const len of [81, 83]) { w = world(); at(w, NFT)!.data = Buffer.alloc(len); r = await vl(w);
    row(`VF6c.mint-${len}B-flagged`, eq(r, ["NFT mint is not a classic SPL mint"]), seq(r)); }
  w = world(); at(w, NFT)!.data[0] = 1; r = await vl(w);
  row("VF6d.mint-authority-set-flagged", eq(r, ["NFT mint still has a mint authority"]), seq(r));
  w = world(); at(w, NFT)!.data[3] = 1; r = await vl(w);
  row("VF6e.mint-authority-tag-high-byte-flagged", eq(r, ["NFT mint still has a mint authority"]), seq(r));
  w = world(); at(w, NFT)!.data[4] = 1; r = await vl(w);
  row("VF6f.byte-4-is-not-the-mint-authority-tag", r.length === 0, seq(r));
  w = world(); at(w, NFT)!.data.writeBigUInt64LE(2n, 36); r = await vl(w);
  row("VF6g.supply-2-flagged-with-its-value", eq(r, ["NFT supply 2 != 1"]), seq(r));
  w = world(); at(w, NFT)!.data.writeBigUInt64LE(0n, 36); r = await vl(w);
  row("VF6h.supply-0-flagged-with-its-value", eq(r, ["NFT supply 0 != 1"]), seq(r));
  w = world(); at(w, NFT)!.data.writeUInt32LE(0, 46); r = await vl(w);
  row("VF6i.no-freeze-authority-flagged", eq(r, ["NFT freeze authority is not the custody PDA"]), seq(r));
  w = world(); K(66).toBuffer().copy(at(w, NFT)!.data, 50); r = await vl(w);
  row("VF6j.freeze-authority-other-key-flagged", eq(r, ["NFT freeze authority is not the custody PDA"]), seq(r));
  w = world(); at(w, NFT)!.data.writeUInt32LE(0, 46); K(66).toBuffer().copy(at(w, NFT)!.data, 50); r = await vl(w);
  row("VF6k.freeze-tag-0-and-other-key-flagged-once", eq(r, ["NFT freeze authority is not the custody PDA"]), seq(r));

  // ---- VF7: seller's token account
  const tokBad = "seller's token account does not hold the NFT frozen";
  const tokCase = (id: string, mut: (t: Buffer) => Buffer | null | "tok-missing", want: boolean) => {
    const w = world(); const t = mut(at(w, TOK)!.data);
    if (t === "tok-missing") w.delete(TOK.toBase58()); else if (t) at(w, TOK)!.data = t;
    return vl(w, { sellerTok: TOK }).then((r) => row(id, want ? eq(r, [tokBad]) : r.length === 0, seq(r)));
  };
  await tokCase("VF7a.good-frozen-token-account-quiet", (t) => t, false);
  await tokCase("VF7b.token-account-missing-flagged", () => "tok-missing", true);
  await tokCase("VF7c.token-account-164B-flagged", (t) => t.subarray(0, 164), true);
  await tokCase("VF7d.token-account-166B-flagged", (t) => Buffer.concat([t, Buffer.alloc(1)]), true);
  await tokCase("VF7e.other-mint-flagged", (t) => { K(67).toBuffer().copy(t, 0); return t; }, true);
  await tokCase("VF7f.mint-key-last-byte-differs-flagged", (t) => { t[31] ^= 1; return t; }, true);
  await tokCase("VF7g.mint-key-first-byte-differs-flagged", (t) => { t[0] ^= 1; return t; }, true);
  await tokCase("VF7h.amount-0-flagged", (t) => { t.writeBigUInt64LE(0n, 64); return t; }, true);
  await tokCase("VF7i.amount-2-flagged", (t) => { t.writeBigUInt64LE(2n, 64); return t; }, true);
  await tokCase("VF7j.state-initialized-not-frozen-flagged", (t) => { t[108] = 1; return t; }, true);
  await tokCase("VF7k.state-3-flagged", (t) => { t[108] = 3; return t; }, true);
  await tokCase("VF7l.bytes-before-and-after-the-fields-not-compared", (t) => { t[32] = 1; t[63] = 1; t[72] = 1; t[107] = 1; t[109] = 1; return t; }, false);
  w = world(); K(68).toBuffer().copy(at(w, TOK)!.data, 32); r = await vl(w);
  row("VF7m.no-sellerTok-no-token-check", r.length === 0, seq(r));

  if (bad) { console.log(`${bad} FAIL`); process.exit(1); }
  console.log("custody-client7-verify-unit: all ok");
}
main().catch((e) => { console.error(e); process.exit(1); });
