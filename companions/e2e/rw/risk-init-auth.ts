/**
 * Who may bind a pool to a market (InitRisk). Ported row by row from e2e/v8/risk-init-auth-e2e.ts: the payer must be the market's
 * rewardRecipient, or a Launcher MarketRecord must name it as the creator. The records are written straight into the machine.
 */
import { Keypair, PublicKey, SystemProgram } from "@solana/web3.js";
import { World, U, check, refused, lands, report, type Mkt } from "./world.js";
import { E, section, books, rc } from "./risk-kit.js";

const w = new World(), P2 = Keypair.generate().publicKey; // P2 stands for the Launcher
const [creatorW, creator2, stranger] = [0, 0, 0].map(() => { const k = Keypair.generate(); w.sol(k.publicKey); return k; });
const made: { cfg: PublicKey; m: Mkt }[] = [];
const recBytes = (o: { market: PublicKey; creator: PublicKey; bump: number }, x: { size?: number; magic?: number } = {}) => { const b = Buffer.alloc(x.size ?? rc.MREC.size); b.writeUInt32LE(x.magic ?? rc.MREC.magic, 0); b.writeUInt8(o.bump, rc.MREC.splitBump); o.market.toBuffer().copy(b, rc.MREC.market); o.creator.toBuffer().copy(b, rc.MREC.creator); return b; };
const attempt = (m: Mkt, payer: Keypair, record?: PublicKey, unsigned = false) => { const t = w.initPool(m, {}, { payer, record }); if (unsigned) { t.ixs[2].keys[1].isSigner = false; t.signers.pop(); } const r = w.send(t.ixs, t.signers); if (r.ok) made.push({ cfg: t.pool.cfg, m }); return r; };
const no = (id: string, m: Mkt, payer: Keypair, record?: PublicKey, code: number = E.notAuthority) => refused(id, attempt(m, payer, record), code);
const split = () => { const rec = Keypair.generate().publicKey, [pda, bump] = PublicKey.findProgramAddressSync([rc.MREC.splitSeed, rec.toBuffer()], P2); return { rec, pda, bump }; };

await section("W", () => {
  const MA = w.market({ rewardRecipient: creatorW.publicKey }), MF = w.market();
  no("W1.stranger-refused", MA, stranger); no("W2.admin-not-recipient-refused", MA, w.admin); no("W3.junk-eighth-account-refused", MA, stranger, MF.key); no("W3b.duplicate-eighth-account-refused", MA, stranger, w.dex, 109);
  lands("W4.recipient-lands", attempt(MA, creatorW)); lands("W5.admin-recipient-lands", attempt(MF, w.admin)); lands("W6.recipient-ignores-eighth", attempt(MA, creatorW, P2));
  refused("W7.recipient-key-unsigned-refused", attempt(MA, creatorW, undefined, true), "MissingRequiredSignature");
  const MZ = w.market({ tradeFeeBps: 0n, rewardRecipient: null }); no("Z1.zero-recipient-stranger", MZ, stranger); no("Z2.zero-recipient-admin", MZ, w.admin);
});
await section("M", () => {
  const recMarket = (creator: PublicKey, x: { size?: number; magic?: number; bump?: number } = {}) => { const s = split(), m = w.market({ rewardRecipient: s.pda }); w.put(s.rec, P2, recBytes({ market: m.key, creator, bump: x.bump ?? s.bump }, x)); return { ...s, m }; };
  const R1 = recMarket(creatorW.publicKey), R2 = recMarket(creator2.publicKey);
  no("M1.stranger-with-creators-record", R1.m, stranger, R1.rec); no("M2.no-record", R1.m, creatorW); no("M3.record-of-another-market", R2.m, creator2, R1.rec); no("M4.record-of-other-market-same-creator", R1.m, creatorW, R2.rec);
  { const s = split(), own = w.market({ rewardRecipient: s.pda }), twin = w.market({ rewardRecipient: s.pda }); w.put(s.rec, P2, recBytes({ market: own.key, creator: creatorW.publicKey, bump: s.bump })); no("M13.record-of-twin-market", twin, creatorW, s.rec); lands("M13b.record-own-market-lands", attempt(own, creatorW, s.rec)); }
  for (const [id, owner] of [["M5.forged-record-wrong-pda", P2], ["M5b.forged-record-system-owned", SystemProgram.programId]] as [string, PublicKey][]) { const s = split(); w.put(s.rec, owner, recBytes({ market: R1.m.key, creator: stranger.publicKey, bump: s.bump })); no(id, R1.m, stranger, s.rec); }
  for (const [id, x] of [["M6.bad-magic", { magic: 0x524d4c51 }], ["M7.short-record", { size: rc.MREC.size - 1 }], ["M8.long-record", { size: rc.MREC.size + 1 }]] as [string, object][]) { const r = recMarket(creatorW.publicKey, x); no(id, r.m, creatorW, r.rec); }
  { const s = split(), m = w.market({ rewardRecipient: s.pda }); w.put(s.rec, P2, recBytes({ market: m.key, creator: creatorW.publicKey, bump: s.bump === 255 ? 254 : s.bump + 1 })); no("M9.wrong-split-bump", m, creatorW, s.rec); }
  refused("M14.creator-key-unsigned-refused", attempt(R1.m, creatorW, R1.rec, true), "MissingRequiredSignature");
  lands("M10.creator-lands", attempt(R1.m, creatorW, R1.rec)); lands("M11.creator2-lands", attempt(R2.m, creator2, R2.rec)); lands("M12.creator-second-cfg", attempt(R1.m, creatorW, R1.rec));
  const pins = (m: Mkt) => ({ rcProgram: w.rc, percolator: w.core, dex: w.dex, market: m.key }), cands = (m: Mkt) => made.filter((x) => x.m === m).map((x) => ({ key: x.cfg, owner: w.rc, data: w.data(x.cfg) })), msg = (f: () => unknown) => { try { f(); return ""; } catch (e: any) { return String(e.message); } };
  check("CL1.single-cfg-canonical", rc.pickCanonicalCfg(cands(R2.m), pins(R2.m)).key.equals(cands(R2.m)[0].key)); check("CL2.two-cfgs-ambiguous", /ambiguous/.test(msg(() => rc.pickCanonicalCfg(cands(R1.m), pins(R1.m))))); check("CL3.other-rc-program-not-canonical", /no RiskCfg/.test(msg(() => rc.pickCanonicalCfg(cands(R2.m), { ...pins(R2.m), rcProgram: P2 }))));
  books("AUTH", w); void U;
});
report();
