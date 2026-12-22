/** Offline unit rows for the chain-reading helpers of client/custody.ts: legViews, snapshotPosition (mock Connection) and activeLegs.
 *  Group "read" of the op-mutant kill lane (checklist item 4). CUSTODY_CLIENT = module path (default ../client/custody.js).
 *  Run: tsx custody-client7-read-unit.ts */
import { Keypair, PublicKey } from "@solana/web3.js";

const CLIENT = process.env.CUSTODY_CLIENT || "../client/custody.js";
const k = () => Keypair.generate().publicKey;
let bad = 0; const row = (id: string, ok: boolean, d: string) => { if (!ok) bad++; console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${d}`); return ok; };
const P = k(), DEX = k(), CP = k(), REC = k(), PFL = k(), NFT = k();
const w64 = (b: Buffer, o: number, v: bigint) => b.writeBigUInt64LE(v, o);
const str = (x: any) => JSON.stringify(x, (_, v) => typeof v === "bigint" ? v.toString() + "n" : v);

// ---- synthetic Core accounts (layouts: Percolator/Layout.lean, pin d8dee78)
type LegSpec = { slot: number; side: number; market: PublicKey; rawBasis: bigint; entryK: bigint; posPnl: bigint; lastRefresh: bigint; lockedMm: bigint };
type Hdr = { capital: bigint; locked: bigint; mm: bigint; im: bigint };
function portfolio(h: Hdr, legs: LegSpec[]) {
  const d = Buffer.alloc(976);
  w64(d, 16, h.locked); w64(d, 88, h.capital); w64(d, 96, h.mm); w64(d, 104, h.im);
  for (const l of legs) {
    const o = 144 + 104 * l.slot; d.fill(0x5a, o + 2, o + 16); d.fill(0x5a, o + 72, o + 88);   // junk in the unread gaps (byte o+15 sits next to the market key)
    d[o] = 1; d[o + 1] = l.side; l.market.toBuffer().copy(d, o + 16);
    w64(d, o + 48, l.rawBasis); w64(d, o + 56, l.entryK); w64(d, o + 64, l.posPnl); w64(d, o + 88, l.lastRefresh); w64(d, o + 96, l.lockedMm);
  }
  return d;
}
function market(o: { status: number; auth: PublicKey; mark: bigint; oracleSlot: bigint; kLong: bigint; kShort: bigint }) {
  const m = Buffer.alloc(464); m[4] = o.status; o.auth.toBuffer().copy(m, 48); m[47] = 0x99; w64(m, 80, o.mark); w64(m, 88, o.oracleSlot); w64(m, 256, o.kLong); w64(m, 264, o.kShort); return m;
}
const info = (owner: PublicKey, data: Buffer) => ({ owner, data, lamports: 1, executable: false, rentEpoch: 0 });
function recBytes() {
  const b = Buffer.alloc(144); b.writeUInt32LE(0x53554350, 0); P.toBuffer().copy(b, 8); DEX.toBuffer().copy(b, 40); PFL.toBuffer().copy(b, 72); NFT.toBuffer().copy(b, 104); return b;
}
type Mock = { rec?: any; p0?: any; second?: (keys: PublicKey[]) => any[]; slot?: number };
function conn(m: Mock) {
  const calls: PublicKey[][] = [];
  const c = {
    getAccountInfo: async (key: PublicKey) => key.equals(REC) ? (m.rec === undefined ? null : m.rec) : key.equals(PFL) ? (m.p0 === undefined ? null : m.p0) : null,
    getMultipleAccountsInfoAndContext: async (keys: PublicKey[]) => { calls.push(keys); return { context: { slot: m.slot ?? 424242 }, value: m.second ? m.second(keys) : [] }; },
  } as any;
  return { c, calls };
}
const thrown = async (f: () => Promise<any> | any): Promise<string> => { try { await f(); return "(no throw)"; } catch (e: any) { return String(e?.message ?? e); } };

async function main() {
  const C: any = await import(CLIENT);
  const M0 = k(), M1 = k(), M2 = k(), AUTH0 = k(), AUTH1 = k(), AUTH2 = k();
  // three legs, slots 0 (long), 3 (side 2), 6 (side 0), each with its own market and distinct field values
  const L0: LegSpec = { slot: 0, side: 1, market: M0, rawBasis: 50_000_000_007n, entryK: 4_000_000_000n, posPnl: 0x0102030405060708n, lastRefresh: 0x1112131415161718n, lockedMm: 0x2122232425262728n };
  const L3: LegSpec = { slot: 3, side: 2, market: M1, rawBasis: 50_000_000_007n, entryK: 4_000_000_000n, posPnl: 0x0203040506070809n, lastRefresh: 0x1213141516171819n, lockedMm: 0x2223242526272829n };
  const L6: LegSpec = { slot: 6, side: 0, market: M2, rawBasis: 50_000_000_007n, entryK: 4_000_000_000n, posPnl: 0x030405060708090an, lastRefresh: 0x131415161718191an, lockedMm: 0x232425262728292an };
  const mk0 = market({ status: 0, auth: AUTH0, mark: 0x0a0b0c0d0e0f1011n, oracleSlot: 0x0b0c0d0e0f101112n, kLong: 7_000_000_000n, kShort: 777n });
  const mk1 = market({ status: 3, auth: AUTH1, mark: 0x0a0b0c0d0e0f1012n, oracleSlot: 0x0b0c0d0e0f101113n, kLong: 888n, kShort: 1_000_000_000n });
  const mk2 = market({ status: 2, auth: AUTH2, mark: 0x0a0b0c0d0e0f1013n, oracleSlot: 0x0b0c0d0e0f101114n, kLong: 999n, kShort: 9_000_000_000n });
  const hdr: Hdr = { capital: 0x3132333435363738n, locked: 0x4142434445464748n, mm: 0x5152535455565758n, im: 0x6162636465666768n };
  const pf = portfolio(hdr, [L0, L3, L6]);
  const mmap = new Map([[M0.toBase58(), mk0], [M1.toBase58(), mk1], [M2.toBase58(), mk2]]);

  // ---- RD1 legViews: every field from its own offset; K by side; lazy PnL by side
  const lv = C.legViews(pf, mmap) as any[];
  row("RD1a.legViews-active-leg-slots", lv.length === 3 && lv[0].slot === 0 && lv[1].slot === 3 && lv[2].slot === 6, str(lv.map((l) => l.slot)));
  const f = (l: any, s: LegSpec, mkt: Buffer, auth: PublicKey, kk: bigint, status: number, lazy: bigint) =>
    l.market.equals(s.market) && l.side === s.side && l.rawBasis === s.rawBasis && l.entryK === s.entryK && l.posPnl === s.posPnl && l.lockedMm === s.lockedMm
    && l.lastRefreshSlot === s.lastRefresh && l.k === kk && l.status === status && l.markPrice === mkt.readBigUInt64LE(80) && l.lastOracleSlot === mkt.readBigUInt64LE(88)
    && l.oracleAuth.equals(auth) && l.lazyPnl === lazy;
  row("RD1b.legViews-long-leg-reads-kLong-lazy-gain", f(lv[0], L0, mk0, AUTH0, 7_000_000_000n, 0, 15_000_000_002n), `lazy ${lv[0].lazyPnl} k ${lv[0].k} posPnl ${lv[0].posPnl} locked ${lv[0].lockedMm} lastRefresh ${lv[0].lastRefreshSlot}`);
  row("RD1c.legViews-side2-leg-reads-kShort-lazy-loss-ceiled", f(lv[1], L3, mk1, AUTH1, 1_000_000_000n, 3, -15_000_000_003n), `lazy ${lv[1].lazyPnl} k ${lv[1].k}`);
  row("RD1d.legViews-side0-leg-reads-kShort-lazy-zero", f(lv[2], L6, mk2, AUTH2, 9_000_000_000n, 2, 0n), `lazy ${lv[2].lazyPnl} k ${lv[2].k}`);

  // ---- RD2 legViews: a leg whose market is missing or not a 464 B account is refused with the named error
  const missing = new Map([[M0.toBase58(), mk0], [M2.toBase58(), mk2]]);
  const want1 = `leg 3: market ${M1.toBase58()} not supplied`;
  const g1 = await thrown(() => C.legViews(pf, missing));
  row("RD2a.legViews-missing-market-refused", g1 === want1, g1);
  const wl = (n: number) => new Map([[M0.toBase58(), mk0], [M1.toBase58(), Buffer.alloc(n, 1)], [M2.toBase58(), mk2]]);
  for (const n of [0, 463, 465]) { const g = await thrown(() => C.legViews(pf, wl(n))); row(`RD2b.legViews-market-of-${n}-bytes-refused`, g === want1, g); }
  { const g = await thrown(() => C.legViews(pf, new Map([[M0.toBase58(), mk0], [M1.toBase58(), mk1]]))); row("RD2c.legViews-third-leg-market-missing-refused", g === `leg 6: market ${M2.toBase58()} not supplied`, g); }

  // ---- RD3 snapshotPosition: success path with a recorded second read
  const p0 = info(CP, Buffer.from(pf));
  const hdr2: Hdr = { capital: 0x7172737475767778n, locked: 0x8182838485868788n, mm: 0x9192939495969798n, im: 0xa1a2a3a4a5a6a7a8n };
  const pf2 = portfolio(hdr2, [L0, L3, L6]);
  const second = (keys: PublicKey[]) => keys.map((key, i) => i === 0 ? info(CP, Buffer.from(pf2)) : info(P, key.equals(M0) ? mk0 : key.equals(M1) ? mk1 : mk2));
  const okRec = info(CP, recBytes());
  { const { c, calls } = conn({ rec: okRec, p0, second });
    const s = await C.snapshotPosition(c, CP, REC);
    row("RD3a.snapshot-second-read-keys-portfolio-then-leg-markets", calls.length === 1 && calls[0].length === 4 && calls[0][0].equals(PFL) && calls[0][1].equals(M0) && calls[0][2].equals(M1) && calls[0][3].equals(M2), calls.map((x) => x.map((y) => y.toBase58().slice(0, 6)).join(",")).join("|"));
    row("RD3b.snapshot-header-totals-from-second-read", s.capital === hdr2.capital && s.totalLockedMm === hdr2.locked && s.totalMm === hdr2.mm && s.totalIm === hdr2.im && s.bookCollateral === hdr2.capital + hdr2.locked,
      `capital ${s.capital} locked ${s.totalLockedMm} mm ${s.totalMm} im ${s.totalIm} book ${s.bookCollateral}`);
    row("RD3c.snapshot-legs-and-slot", s.activeLegs === 3 && s.legs.length === 3 && s.slot === 424242n && s.portfolio.equals(PFL) && Buffer.compare(s.data, pf2) === 0 && s.rec.nftMint.equals(NFT),
      `legs ${s.activeLegs} slot ${s.slot}`);
    row("RD3d.snapshot-legs-bound-to-own-market", s.legs[0].status === 0 && s.legs[1].status === 3 && s.legs[2].status === 2 && s.legs[0].oracleAuth.equals(AUTH0) && s.legs[1].oracleAuth.equals(AUTH1) && s.legs[2].oracleAuth.equals(AUTH2),
      s.legs.map((l: any) => l.status).join(","));
    row("RD3e.snapshot-value-sums-capital-locked-posPnl-lazy", s.value === hdr2.capital + hdr2.locked + (L0.posPnl + L3.posPnl + L6.posPnl) + 15_000_000_002n - 15_000_000_003n, `value ${s.value}`); }

  // ---- RD4 the record must exist and be owned by the custody program
  for (const [id, rec] of [["null", null], ["foreign-owner", info(P, recBytes())]] as [string, any][]) {
    const { c } = conn({ rec, p0, second }); const g = await thrown(() => C.snapshotPosition(c, CP, REC));
    row(`RD4.snapshot-record-${id}-refused`, g === "record is not owned by the custody program", g); }

  // ---- RD5 first read: the portfolio must exist and be 976 B
  for (const [id, p] of [["null", null], ["0B", info(CP, Buffer.alloc(0))], ["975B", info(CP, Buffer.alloc(975))], ["977B", info(CP, Buffer.alloc(977))]] as [string, any][]) {
    const { c, calls } = conn({ rec: okRec, p0: p, second }); const g = await thrown(() => C.snapshotPosition(c, CP, REC));
    row(`RD5.snapshot-first-read-portfolio-${id}-refused`, g === "portfolio account missing" && calls.length === 0, `${g} (second reads ${calls.length})`); }

  // ---- RD6 second read: the portfolio must still exist and be 976 B
  for (const [id, p] of [["null", null], ["0B", info(CP, Buffer.alloc(0))], ["975B", info(CP, Buffer.alloc(975))], ["977B", info(CP, Buffer.alloc(977))]] as [string, any][]) {
    const { c } = conn({ rec: okRec, p0, second: (keys) => second(keys).map((a, i) => i === 0 ? p : a) });
    const g = await thrown(() => C.snapshotPosition(c, CP, REC));
    row(`RD6.snapshot-second-read-portfolio-${id}-refused`, g === "portfolio account missing", g); }

  // ---- RD7 a leg market missing from the second read refuses (the legs changed between the reads)
  for (const gone of [0, 1, 2]) {
    const { c } = conn({ rec: okRec, p0, second: (keys) => second(keys).map((a, i) => i === gone + 1 ? null : a) });
    const g = await thrown(() => C.snapshotPosition(c, CP, REC)); const slot = [0, 3, 6][gone], mk = [M0, M1, M2][gone];
    row(`RD7.snapshot-leg-market-${gone}-missing-in-second-read-refused`, g === `leg ${slot}: market ${mk.toBase58()} not supplied`, g); }
  { // a market that is present in the second read goes to its own leg (swap the two accounts' contents: statuses swap)
    const { c } = conn({ rec: okRec, p0, second: (keys) => second(keys).map((a, i) => i === 1 ? info(P, mk2) : i === 3 ? info(P, mk0) : a) });
    const s = await C.snapshotPosition(c, CP, REC);
    row("RD7b.snapshot-market-accounts-matched-by-position", s.legs[0].status === 2 && s.legs[2].status === 0 && s.legs[1].status === 3, s.legs.map((l: any) => l.status).join(",")); }
  { // no active leg: only the portfolio is read again, legs empty
    const { c, calls } = conn({ rec: okRec, p0: info(CP, portfolio(hdr, [])), second: (keys) => [info(CP, portfolio(hdr2, []))] });
    const s = await C.snapshotPosition(c, CP, REC);
    row("RD7c.snapshot-no-legs-reads-portfolio-only", calls[0].length === 1 && s.activeLegs === 0 && s.legs.length === 0 && s.capital === hdr2.capital && s.value === hdr2.capital + hdr2.locked, `keys ${calls[0].length} legs ${s.activeLegs} value ${s.value}`); }

  // ---- RD8 activeLegs
  const al = (d: Buffer) => C.activeLegs(d) as number;
  const act = (len: number, slots: number[], v = 1) => { const d = Buffer.alloc(len); for (const s of slots) if (144 + 104 * s < len) d[144 + 104 * s] = v; return d; };
  row("RD8a.activeLegs-empty-and-short-buffers-zero", al(Buffer.alloc(0)) === 0 && al(Buffer.alloc(143)) === 0 && al(Buffer.alloc(247)) === 0 && al(Buffer.alloc(976)) === 0, "0/143/247/976 zero bytes");
  row("RD8b.activeLegs-all-eight", al(act(976, [0, 1, 2, 3, 4, 5, 6, 7])) === 8, String(al(act(976, [0, 1, 2, 3, 4, 5, 6, 7]))));
  row("RD8c.activeLegs-only-first-eight-slots-count", al(act(1200, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])) === 8 && al(act(1200, [8])) === 0, `${al(act(1200, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]))} / ${al(act(1200, [8]))}`);
  row("RD8d.activeLegs-leg-must-fit-whole-in-buffer", al(act(248, [0])) === 1 && al(act(247, [0])) === 0 && al(act(455, [0, 1, 2])) === 2 && al(act(456, [0, 1, 2])) === 3
    && al(act(351, [1])) === 0 && al(act(352, [1])) === 1 && al(act(975, [7])) === 0 && al(act(976, [7])) === 1, "exact-fit counts, one byte short does not");
  row("RD8e.activeLegs-sparse-slots-and-any-nonzero-flag", al(act(976, [3])) === 1 && al(act(976, [0])) === 1 && al(act(976, [7])) === 1 && al(act(976, [1, 4, 6], 2)) === 3 && al(act(976, [2, 5], 255)) === 2, "single slots 0/3/7 and flags 2/255");
  { const d = Buffer.alloc(1200, 0xff); for (const s of [0, 2, 5]) d[144 + 104 * s] = 0; row("RD8f.activeLegs-only-the-flag-byte-decides", al(d) === 5, `nonzero filler, flag zero at 0/2/5: ${al(d)}`); }
  { const d = Buffer.alloc(976); d.fill(0xff, 0, 144); for (const s of [0, 1, 7]) d.fill(0xff, 144 + 104 * s + 1, 144 + 104 * (s + 1)); row("RD8g.activeLegs-zero-flags-with-nonzero-neighbours", al(d) === 0, `${al(d)}`); }

  console.log(`\nCUSTODY CLIENT7 READ UNIT: ${bad === 0 ? "all ok" : bad + " FAILED"}`); process.exit(bad ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e); console.log("\nCUSTODY CLIENT7 READ UNIT: FATAL"); process.exit(1); });
