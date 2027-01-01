/**
 * Who may bind a pool to a market (InitRisk). Ported row by row from e2e/v8/risk-init-auth-e2e.ts: the payer must be the market's
 * rewardRecipient, or a Launcher MarketRecord must name it as the creator. The records are written straight into the machine.
 */
import { Keypair, PublicKey, SystemProgram } from "@solana/web3.js";
import { World, U, check, equal, refused, lands, report, type Mkt } from "./world.js";
import { E, section, books, rc, core } from "./risk-kit.js";

const w = new World(), P2 = Keypair.generate().publicKey; // P2 stands for the Launcher
const [creatorW, creator2, stranger] = [0, 0, 0].map(() => { const k = Keypair.generate(); w.sol(k.publicKey); return k; });
const made: { cfg: PublicKey; m: Mkt }[] = [];
const recBytes = (o: { market: PublicKey; creator: PublicKey; bump: number }, x: { size?: number; magic?: number } = {}) => { const b = Buffer.alloc(x.size ?? rc.MREC.size); b.writeUInt32LE(x.magic ?? rc.MREC.magic, 0); b.writeUInt8(o.bump, rc.MREC.splitBump); o.market.toBuffer().copy(b, rc.MREC.market); o.creator.toBuffer().copy(b, rc.MREC.creator); return b; };
const attempt = (m: Mkt, payer: Keypair, record?: PublicKey, unsigned = false) => { const t = w.initPool(m, {}, { payer, record }); if (unsigned) { t.ixs[4].keys[1].isSigner = false; t.signers.pop(); } const r = w.send(t.ixs, t.signers); if (r.ok) made.push({ cfg: t.pool.cfg, m }); return r; };
const no = (id: string, m: Mkt, payer: Keypair, record?: PublicKey, code: number | string = E.notAuthority) => refused(id, attempt(m, payer, record), code);
const split = () => { const rec = Keypair.generate().publicKey, [pda, bump] = PublicKey.findProgramAddressSync([rc.MREC.splitSeed, rec.toBuffer()], P2); return { rec, pda, bump }; };

await section("W", () => {
  const MA = w.market({ rewardRecipient: creatorW.publicKey }), MF = w.market();
  no("W1.stranger-refused", MA, stranger); no("W2.admin-not-recipient-refused", MA, w.admin); no("W3.junk-eighth-account-refused", MA, stranger, MF.key); no("W3b.duplicate-eighth-account-refused", MA, stranger, w.dex, 109);
  lands("W4.recipient-lands", attempt(MA, creatorW)); lands("W5.admin-recipient-lands", attempt(MF, w.admin)); lands("W6.recipient-ignores-eighth", attempt(w.market({ rewardRecipient: creatorW.publicKey }), creatorW, P2));
  refused("W7.recipient-key-unsigned-refused", attempt(w.market({ rewardRecipient: creatorW.publicKey }), creatorW, undefined, true), "MissingRequiredSignature");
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
  lands("M10.creator-lands", attempt(R1.m, creatorW, R1.rec)); lands("M11.creator2-lands", attempt(R2.m, creator2, R2.rec)); no("M12.creator-second-cfg", R1.m, creatorW, R1.rec, "AlreadyInitialized");
  const pins = (m: Mkt) => ({ rcProgram: w.rc, percolator: w.core, dex: w.dex, market: m.key, marketId: m.id }), cands = (m: Mkt) => made.filter((x) => x.m === m).map((x) => ({ key: x.cfg, owner: w.rc, data: w.data(x.cfg) })), msg = (f: () => unknown) => { try { f(); return ""; } catch (e: any) { return String(e.message); } };
  check("CL1.single-cfg-canonical", rc.pickCanonicalCfg(cands(R2.m), pins(R2.m)).key.equals(cands(R2.m)[0].key)); check("CL2.two-cfgs-ambiguous", /ambiguous/.test(msg(() => rc.pickCanonicalCfg([...cands(R1.m), ...cands(R1.m)], pins(R1.m))))); check("CL3.other-rc-program-not-canonical", /no RiskCfg/.test(msg(() => rc.pickCanonicalCfg(cands(R2.m), { ...pins(R2.m), rcProgram: P2 }))));
  books("AUTH", w);
});

await section("ONCE", () => { // one controller per market and creator, and nobody can take the creator's place
  const mk = () => w.market({ rewardRecipient: creatorW.publicKey }), money = 500n * U, rent = w.rent(rc.RC_CFG_SIZE), addr = (m: Mkt, who = creatorW) => rc.deriveRiskCfg(w.rc, m.key, who.publicKey)[0];
  // the app's one transaction: rent, op 8 twice, LP account, InitRisk, first deposit
  const press = (m: Mkt, tok: PublicKey, edit?: (t: ReturnType<World["initPool"]>) => void) => { const t = w.initPool(m, {}, { payer: creatorW }); edit?.(t); return { t, r: w.send([...t.ixs, w.depositIx(t.pool.lpPortfolio, creatorW, tok, money)], t.signers, creatorW) }; };
  const m = mk(), tok = w.tokenAccount(creatorW.publicKey, 10n * money), one = press(m, tok); lands("ON1.first-press", one.r); if (one.r.ok) w.portfolios.push(one.t.pool.lpPortfolio); equal("ON1b.deposited-once", w.tokens(tok), 9n * money);
  refused("ON2.second-press", press(m, tok).r, "AlreadyInitialized"); equal("ON2b.no-second-deposit", w.tokens(tok), 9n * money); w.wait(500n); refused("ON2c.much-later", press(m, tok).r, "AlreadyInitialized");
  { const t = w.initPool(m, {}, { payer: creatorW }); refused("ON2d.without-preparing", w.send(t.ixs.slice(3), t.signers), "AlreadyInitialized"); }
  { const before = w.data(one.t.pool.cfg); lands("ON3.op8-on-a-live-cfg-changes-nothing", w.send([rc.prepareCfg(w.rc, { market: m.key, creator: creatorW.publicKey }), SystemProgram.transfer({ fromPubkey: w.payer.publicKey, toPubkey: one.t.pool.cfg, lamports: 1 })])); check("ON3b", w.data(one.t.pool.cfg).equals(before)); }
  // a cfg that is not at the address: fresh account of the program, and the address of somebody else
  { const m1 = mk(), k = Keypair.generate(), t = w.initPool(m1, {}, { payer: creatorW }); t.ixs[4].keys[0].pubkey = k.publicKey; t.ixs[4].keys[6].pubkey = rc.deriveRcPda(w.rc, k.publicKey)[0]; t.ixs[4].data[1] = rc.deriveRcPda(w.rc, k.publicKey)[1];
    refused("ON4.keypair-cfg-refused", w.send([core.createProgramAccount({ payer: w.payer.publicKey, account: k.publicKey, programId: w.rc, space: rc.RC_CFG_SIZE, lamports: rent }), ...t.ixs.slice(3)], [k, ...t.signers]), E.badPda);
    const f = addr(m1, stranger); t.ixs[4].keys[0].pubkey = f; t.ixs[4].keys[6].pubkey = rc.deriveRcPda(w.rc, f)[0]; t.ixs[4].data[1] = rc.deriveRcPda(w.rc, f)[1];
    refused("ON4b.address-of-another-creator", w.send([...rc.prepareCfgIxs(w.rc, { market: m1.key, creator: stranger.publicKey, payer: w.payer.publicKey, lamports: rent }), ...t.ixs.slice(3)], t.signers), E.badPda); }
  // strangers go first
  const step = (x: Mkt, who = creatorW) => rc.prepareCfg(w.rc, { market: x.key, creator: who.publicKey }), gift = (x: Mkt, n: number) => SystemProgram.transfer({ fromPubkey: stranger.publicKey, toPubkey: addr(x), lamports: n }), dust = w.rent(0);
  for (const [id, first] of [["dust", (x: Mkt) => [gift(x, dust)]], ["full-rent", (x: Mkt) => [gift(x, rent)]], ["allocated", (x: Mkt) => [gift(x, rent), step(x)]], ["allocated-and-assigned", (x: Mkt) => [gift(x, rent), step(x), step(x)]], ["called-without-rent", (x: Mkt) => [step(x), step(x)]], ["called-three-times", (x: Mkt) => [gift(x, rent), step(x), step(x), step(x)]]] as [string, (x: Mkt) => any[]][]) {
    const x = mk(); lands(`ON5.${id}.stranger`, w.send(first(x), [stranger], stranger)); const y = press(x, tok); lands(`ON5.${id}.creator-still-lands`, y.r); if (y.r.ok) w.portfolios.push(y.t.pool.lpPortfolio); refused(`ON5.${id}.second-press`, press(x, tok).r, "AlreadyInitialized"); }
  { const x = mk(); no("ON6.stranger-first", x, stranger); lands("ON6b.creator-lands", press(x, tok).r); }
  { const x = mk(), t = w.initPool(x, {}, { payer: creatorW }); refused("ON7.no-rent-refused", w.send(t.ixs.slice(1), t.signers), "NotRentExempt"); refused("ON7b.one-step-only", w.send([t.ixs[0], ...t.ixs.slice(2)], t.signers), "IllegalOwner"); }
  { const x = mk(), s = step(x); s.keys[0].pubkey = Keypair.generate().publicKey; refused("ON8.op8-other-address", w.send([s]), E.badPda); s.keys[0].pubkey = addr(x); s.keys[3].pubkey = P2; check("ON8b.op8-other-system-program", !w.send([s]).ok); }
  { const x = w.market({ rewardRecipient: creatorW.publicKey }), t = w.initPool(x, {}, { payer: creatorW }); w.put(t.pool.lpPortfolio, w.core, Buffer.alloc(core.PORTFOLIO_SIZE), 0); check("ON9.unfunded-lp-refused", !w.send([...t.ixs.slice(0, 3), t.ixs[4]], t.signers).ok); }
}); void U;
report();
