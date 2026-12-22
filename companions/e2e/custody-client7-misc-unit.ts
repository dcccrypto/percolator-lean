/** Offline unit rows, group misc (checklist item 4): parseTransfer, encodeTransfer, saleCommit, isGiftCommit, messageOf (through checkSaleTransaction),
 *  agaveFee, portfolioSnapshot, parseCustodyRec, parseCustodyCfg. CUSTODY_CLIENT = module under test. Run: tsx custody-client7-misc-unit.ts */
import { ComputeBudgetProgram, Keypair, PublicKey, Transaction, TransactionInstruction, TransactionMessage } from "@solana/web3.js";
import { createTransferInstruction, getAssociatedTokenAddressSync } from "@solana/spl-token";
import { sha256 } from "@noble/hashes/sha256";
import * as H from "../client/custody.js";

const CLIENT = process.env.CUSTODY_CLIENT || "../client/custody.js";
let bad = 0; const row = (id: string, ok: boolean, d: string) => { if (!ok) bad++; console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${d}`); return ok; };
const msgOf = (f: () => any): string => { try { f(); return "NO THROW"; } catch (e: any) { return String(e?.message ?? e); } };
const k = () => Keypair.generate();
const pk = (n: number) => new PublicKey(Buffer.alloc(32, n));
const u64 = (v: bigint) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(v); return b; };

async function main() {
  const C: any = await import(CLIENT);
  const MAX = (1n << 64n) - 1n;

  // ---- MS1 parseCustodyCfg / MS2 parseCustodyRec
  const pat = (n: number, magic: number) => { const b = Buffer.alloc(n); for (let i = 0; i < n; i++) b[i] = (i * 7 + 3) & 0xff; b.writeUInt32LE(magic, 0); return b; };
  const cfg = pat(80, 0x46434350);
  const pc = C.parseCustodyCfg(cfg);
  row("MS1.cfg-fields-at-exact-offsets", pc.bump === cfg[4] && pc.percolator.equals(new PublicKey(cfg.subarray(8, 40))) && pc.dex.equals(new PublicKey(cfg.subarray(40, 72))) && pc.createdSlot === cfg.readBigUInt64LE(72) && pc.createdSlot !== 0n,
    `bump ${pc.bump} want ${cfg[4]}, slot ${pc.createdSlot}`);
  const cfgBadMagic = Buffer.from(cfg); cfgBadMagic[0] ^= 1;
  const cfgLong = Buffer.concat([cfg, Buffer.alloc(1)]), cfgShort = cfg.subarray(0, 79);
  row("MS1b.cfg-refusals", [cfgBadMagic, cfgLong, cfgShort, Buffer.alloc(80), Buffer.alloc(0)].every((x) => msgOf(() => C.parseCustodyCfg(x)) === "not a CustodyCfg"),
    `badMagic: ${msgOf(() => C.parseCustodyCfg(cfgBadMagic))}; 81 B right magic: ${msgOf(() => C.parseCustodyCfg(cfgLong))}; 79 B: ${msgOf(() => C.parseCustodyCfg(cfgShort))}`);
  const rec = pat(144, 0x53554350);
  const pr = C.parseCustodyRec(rec);
  row("MS2.rec-fields-at-exact-offsets", pr.bump === rec[4] && pr.percolator.equals(new PublicKey(rec.subarray(8, 40))) && pr.dex.equals(new PublicKey(rec.subarray(40, 72))) && pr.portfolio.equals(new PublicKey(rec.subarray(72, 104)))
    && pr.nftMint.equals(new PublicKey(rec.subarray(104, 136))) && pr.createdSlot === rec.readBigUInt64LE(136) && pr.createdSlot !== 0n, `bump ${pr.bump} want ${rec[4]}, slot ${pr.createdSlot}`);
  const recBadMagic = Buffer.from(rec); recBadMagic[3] ^= 1;
  const recLong = Buffer.concat([rec, Buffer.alloc(1)]), recShort = rec.subarray(0, 143);
  row("MS2b.rec-refusals", [recBadMagic, recLong, recShort, Buffer.alloc(144), Buffer.alloc(0)].every((x) => msgOf(() => C.parseCustodyRec(x)) === "not a CustodyRec"),
    `badMagic: ${msgOf(() => C.parseCustodyRec(recBadMagic))}; 145 B right magic: ${msgOf(() => C.parseCustodyRec(recLong))}; 143 B: ${msgOf(() => C.parseCustodyRec(recShort))}`);

  // ---- MS3 portfolioSnapshot
  const pf = pat(976, 0x12345678), pfKey = pk(9);
  const want = Buffer.from(sha256(Buffer.concat([pfKey.toBuffer(), pf])));
  row("MS3.snapshot-976B-is-sha256-of-key-and-data", C.portfolioSnapshot(pfKey, pf).equals(want), "976 B accepted, hash = sha256(key || data)");
  const m975 = msgOf(() => C.portfolioSnapshot(pfKey, pf.subarray(0, 975))), m977 = msgOf(() => C.portfolioSnapshot(pfKey, Buffer.concat([pf, Buffer.alloc(1)])));
  row("MS3b.snapshot-refuses-975-and-977", m975 === "portfolio data must be 976 bytes, got 975" && m977 === "portfolio data must be 976 bytes, got 977", `${m975}; ${m977}`);

  // ---- MS4 encodeTransfer
  const leg = (i: number) => ({ market: pk(100 + i), k: BigInt(1000 + i), status: i + 1, mark: BigInt(5000 + i) });
  const base = (n: number, snap = Buffer.alloc(32, 5)) => ({ snapshot: snap, deadlineSlot: 11n, maxValueDrop: 22n, maxMarkMove: 33n, legs: Array.from({ length: n }, (_, i) => leg(i)) });
  const e8 = C.encodeTransfer(base(8));
  row("MS4.encode-8-legs-ok-and-length", e8.length === 57 + 17 * 8 && e8[0] === 7, `8 legs: ${e8.length} B`);
  row("MS4b.encode-refuses-9-legs", msgOf(() => C.encodeTransfer(base(9))) === "at most 8 legs", msgOf(() => C.encodeTransfer(base(9))));
  row("MS4c.encode-refuses-snapshot-31-and-33", msgOf(() => C.encodeTransfer(base(0, Buffer.alloc(31)))) === "snapshot must be 32 bytes" && msgOf(() => C.encodeTransfer(base(0, Buffer.alloc(33)))) === "snapshot must be 32 bytes",
    `${msgOf(() => C.encodeTransfer(base(0, Buffer.alloc(31))))}; ${msgOf(() => C.encodeTransfer(base(0, Buffer.alloc(33))))}`);
  const e0 = C.encodeTransfer(base(0));
  row("MS4d.encode-0-legs-is-57B-in-order", e0.length === 57 && Buffer.compare(e0, Buffer.concat([Buffer.from([7]), Buffer.alloc(32, 5), u64(11n), u64(22n), u64(33n)])) === 0, `${e0.length} B`);

  // ---- MS5 parseTransfer
  const raw = (n: number, tag = 7) => Buffer.concat([Buffer.from([tag]), Buffer.alloc(32, 5), u64(11n), u64(22n), u64(33n),
    ...Array.from({ length: n }, (_, i) => Buffer.concat([u64(BigInt(1000 + i)), Buffer.from([i + 1]), u64(BigInt(5000 + i))]))]);
  const p3 = C.parseTransfer(raw(3), [pk(100), pk(101), pk(102)]);
  row("MS5.parse-3-legs-every-field", p3.snapshot.equals(Buffer.alloc(32, 5)) && p3.deadlineSlot === 11n && p3.maxValueDrop === 22n && p3.maxMarkMove === 33n && p3.legs.length === 3
    && p3.legs.every((l: any, i: number) => l.market.equals(pk(100 + i)) && l.k === BigInt(1000 + i) && l.status === i + 1 && l.mark === BigInt(5000 + i)), `legs ${p3.legs.length}, drop ${p3.maxValueDrop}, mark ${p3.maxMarkMove}`);
  const pm = C.parseTransfer(raw(3), [pk(100)]);
  row("MS5b.parse-markets-default-when-missing", pm.legs[0].market.equals(pk(100)) && pm.legs[1].market.equals(PublicKey.default) && pm.legs[2].market.equals(PublicKey.default) && C.parseTransfer(raw(2)).legs.every((l: any) => l.market.equals(PublicKey.default)),
    "missing markets are PublicKey.default");
  const p0 = C.parseTransfer(raw(0));
  row("MS5c.parse-0-legs", p0.legs.length === 0 && p0.maxMarkMove === 33n && p0.deadlineSlot === 11n, `legs ${p0.legs.length}`);
  const p8 = C.parseTransfer(raw(8));
  row("MS5d.parse-8-legs-ok", p8.legs.length === 8 && p8.legs[7].k === 1007n && p8.legs[7].mark === 5007n && p8.legs[7].status === 8, `legs ${p8.legs.length}`);
  const bigMsg = (len: number) => `Transfer data is ${len} B, want 57 + 17n (n <= 8) (the program refuses it with 987)`;
  const sizes = [210, 58, 56, 40, 0 + 1, 74 + 1, 57 + 17 * 9];
  row("MS5e.parse-refuses-bad-sizes-with-length-message", sizes.every((n) => msgOf(() => C.parseTransfer(Buffer.concat([Buffer.from([7]), Buffer.alloc(Math.max(0, n - 1))]))) === bigMsg(n)),
    sizes.map((n) => `${n}: ${msgOf(() => C.parseTransfer(Buffer.concat([Buffer.from([7]), Buffer.alloc(Math.max(0, n - 1))])))}`).join(" | ").slice(0, 300));
  const t = msgOf(() => C.parseTransfer(raw(1, 8))), t0 = msgOf(() => C.parseTransfer(Buffer.alloc(0)));
  row("MS5f.parse-refuses-wrong-tag", t === "not a custody Transfer instruction" && t0 === "not a custody Transfer instruction", `${t}; empty: ${t0}`);

  // ---- MS6 saleCommit
  const sn = { snapshot: Buffer.alloc(32, 4), slot: 1000n, legs: [{ market: pk(1), k: 7n, status: 2, markPrice: 9n }] };
  const o = { maxValueDrop: 5n, maxMarkMove: 6n };
  const s1 = C.saleCommit(sn, o), s2 = C.saleCommit(sn, { ...o, window: 40n }), s3 = C.saleCommit(sn, { ...o, deadlineSlot: 77n, window: 40n }), s4 = C.saleCommit(sn, { ...o, window: 0n }), s5 = C.saleCommit(sn, { ...o, deadlineSlot: 0n, window: 40n });
  row("MS6.sale-deadline-default-window-explicit-deadline", s1.deadlineSlot === 1150n && s2.deadlineSlot === 1040n && s3.deadlineSlot === 77n && s4.deadlineSlot === 1000n && s5.deadlineSlot === 0n,
    `default ${s1.deadlineSlot}, window 40 ${s2.deadlineSlot}, explicit 77 ${s3.deadlineSlot}, window 0 ${s4.deadlineSlot}, explicit 0 ${s5.deadlineSlot}`);
  row("MS6b.sale-fields-copied", s1.snapshot.equals(sn.snapshot) && s1.maxValueDrop === 5n && s1.maxMarkMove === 6n && s1.legs.length === 1 && s1.legs[0].market.equals(pk(1)) && s1.legs[0].k === 7n && s1.legs[0].status === 2 && s1.legs[0].mark === 9n, "legs copy market, k, status, markPrice");

  // ---- MS7 isGiftCommit
  const gift = () => ({ snapshot: Buffer.alloc(32), deadlineSlot: 5n, maxValueDrop: MAX, maxMarkMove: MAX, legs: [] as any[] });
  const nz = Buffer.alloc(32); nz[31] = 1;
  const cases: [string, any, boolean][] = [
    ["gift", gift(), true],
    ["nonzero-snapshot", { ...gift(), snapshot: nz }, false],
    ["drop-not-max", { ...gift(), maxValueDrop: MAX - 1n }, false],
    ["move-not-max", { ...gift(), maxMarkMove: MAX - 1n }, false],
    ["has-leg", { ...gift(), legs: [leg(0)] }, false],
    ["only-snapshot-zero", { ...gift(), maxValueDrop: 0n, maxMarkMove: 0n, legs: [leg(0)] }, false],
    ["only-bounds-max", { ...gift(), snapshot: nz }, false],
    ["only-markmove-and-legs-ok", { ...gift(), snapshot: nz, maxValueDrop: 0n }, false],
    ["move-and-legs-ok-only", { ...gift(), maxValueDrop: 0n }, false],
    ["only-drop-max",{ ...gift(), snapshot: nz, maxMarkMove: 0n, legs: [leg(0)] }, false],
  ];
  const got = cases.map(([n, c, w]) => `${n}=${C.isGiftCommit(c)}${C.isGiftCommit(c) === w ? "" : "!"}`);
  row("MS7.isGiftCommit-truth-table", cases.every(([, c, w]) => C.isGiftCommit(c) === w), got.join(" "));

  // ---- MS8 messageOf, through checkSaleTransaction
  const seller = k(), buyer = k(), recK = k().publicKey, pfl = k().publicKey, nft = k().publicKey, CP = k().publicKey, P = k().publicKey;
  const PDA = H.deriveCustodyPda(CP, recK)[0];
  const bobUsdc = k().publicKey, aliceUsdc = k().publicKey, destTok = getAssociatedTokenAddressSync(nft, buyer.publicKey);
  const commit = { snapshot: Buffer.alloc(32, 7), deadlineSlot: 1000n, maxValueDrop: 0n, maxMarkMove: 0n, legs: [] as any[] };
  const h = { rec: recK, holder: seller.publicKey, holderTok: k().publicKey, percolator: P, custodyPda: PDA };
  const op7 = H.transfer(CP, h, { portfolio: pfl, nftMint: nft, destTok, destOwner: buyer.publicKey, commit });
  const pay = createTransferInstruction(bobUsdc, aliceUsdc, buyer.publicKey, 10n);
  const ixs: TransactionInstruction[] = [pay, op7];
  const expect = { program: CP, rec: recK, buyer: buyer.publicKey, destTok, commit, payment: { kind: "spl" as const, source: bobUsdc, dest: aliceUsdc, amount: 10n } };
  const bh = PublicKey.default.toBase58();
  const legacyTx = new Transaction().add(...ixs); legacyTx.feePayer = buyer.publicKey; legacyTx.recentBlockhash = bh;
  const legacyMsg = legacyTx.compileMessage();
  const v0Msg = new TransactionMessage({ payerKey: buyer.publicKey, recentBlockhash: bh, instructions: ixs }).compileToV0Message();
  const rTx = C.checkSaleTransaction(legacyTx, expect) as string[], rL = C.checkSaleTransaction(legacyMsg, expect) as string[], rV = C.checkSaleTransaction(v0Msg, expect) as string[];
  row("MS8.legacy-Transaction-message-and-v0-message-all-judged", rTx.length === 0 && rL.length === 0 && rV.length === 0, `Transaction [${rTx}] legacy Message [${rL}] MessageV0 [${rV}]`);
  const rB = C.checkSaleTransaction(legacyMsg.serialize(), expect) as string[], rB0 = C.checkSaleTransaction(v0Msg.serialize(), expect) as string[];
  row("MS8b.serialised-bytes-judged", rB.length === 0 && rB0.length === 0, `legacy bytes [${rB}] v0 bytes [${rB0}]`);

  // ---- MS9 agaveFee
  const SYS = new PublicKey("11111111111111111111111111111111"), ED = new PublicKey("Ed25519SigVerify111111111111111111111111111"), OTHER = k().publicKey;
  const a = (progs: PublicKey[], lim: bigint | null, pr: bigint | null, nSig: number, datas?: any[]) => C.agaveFee(progs, lim, pr, nSig, datas);
  const f0 = a([OTHER], 1_400_000n, null, 1);
  row("MS9.limit-exactly-1.4M-kept", f0 && f0.limit === 1_400_000n && f0.fee === 5000n, `limit ${f0?.limit}`);
  const f1 = a([OTHER], 1_400_001n, 1_000_000n, 1);
  row("MS9b.limit-above-1.4M-clamped", f1 && f1.limit === 1_400_000n && f1.prio === 1_400_000n && f1.fee === 5000n + 1_400_000n, `limit ${f1?.limit} prio ${f1?.prio}`);
  const f2 = a([ED], null, null, 1, [[3, 0]]), f3 = a([ED], null, null, 1, []), f4 = a([ED, SYS], null, null, 1, [[3]]), f5 = a([ED], null, null, 1);
  row("MS9c.precompile-datas-length-must-match-progs", f2 && f2.preSigs === 3n && f2.fee === 20_000n && f3 === null && f4 === null && f5 === null, `ok ${f2?.fee}; datas [] ${f3}; datas len 1 vs 2 progs ${f4}; no datas ${f5}`);
  // saturation to u64::MAX: price huge
  const f6 = a([OTHER], 1_000_000n, MAX, 1);
  row("MS9d.priority-and-fee-saturate-at-u64-max", f6 && f6.prio === MAX && f6.fee === MAX, `prio ${f6?.prio} fee ${f6?.fee}`);
  // prio exactly u64::MAX: price * 1e6 limit => price = MAX when limit = 1e6 gives (MAX*1e6+999999)/1e6 = MAX + 0 (floor of MAX + 0.999999) = MAX
  const f7 = a([OTHER], 1_000_000n, MAX - 5000n, 1);
  row("MS9e.fee-just-below-and-at-boundary", f7 && f7.prio === MAX - 5000n && f7.fee === MAX, `prio ${f7?.prio} fee ${f7?.fee}`);

  if (bad) { console.log(`${bad} FAIL`); process.exit(1); }
  console.log("custody-client7-misc-unit: all ok");
}
main().catch((e) => { console.error(e); process.exit(1); });
