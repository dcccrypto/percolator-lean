/**
 * PositionCustody on the rewritten Core: who may act, what every call does to the money, and how a sale is protected.
 * Run: e2e/run-rw.sh custody-rw-e2e.ts (CORE_ELFS, ELFS, CORE2; RELAY = build/cpi_relay.so of e2e/relay). Local simnet only.
 * Rows of the suites before the rewrite keep their topic letter where they came from (O open, T trade, X sale, K close, W wrapper ...).
 */
import path from "node:path";
import { AccountMeta, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, SYSVAR_INSTRUCTIONS_PUBKEY } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, MINT_SIZE, MintLayout, AccountLayout, createApproveInstruction, createBurnInstruction, createMintToInstruction, createSetAuthorityInstruction,
  createTransferInstruction, AuthorityType } from "@solana/spl-token";
import * as K from "./rw-kit.js";
import { C, check, conn, data, balance, fresh, lamports, lands, payer, refused, rent, run, runWide, say, send, skip, slotNow, tokenAccount, wallet, World, type Trader } from "./rw-kit.js";
import * as V from "../client/custody.js";

const E = V.CERR, USD = 1_000_000n, ONE = 1_000_000n; // one contract = 1e6 units; prices are 1e6 per dollar
const NO_LAMPORTS = "AccountNotRentExempt", NO_SIG = "MissingRequiredSignature", BAD_IX = "InvalidInstructionData", USED = "AccountAlreadyInitialized", OWNER = "IllegalOwner";
let CP: PublicKey, P: PublicKey, W: World, RELAY: PublicKey, PROP: PublicKey;
type Mkt = Awaited<ReturnType<World["market"]>>;
interface Pos { rec: PublicKey; pda: PublicKey; pfl: PublicKey; nft: PublicKey; tok: PublicKey; owner: Keypair; h: V.Holder }

const holderOf = (p: Pos, who: PublicKey, tok: PublicKey): V.Holder => ({ rec: p.rec, holder: who, holderTok: tok, percolator: P, custodyPda: p.pda });
async function nftMint(o: { auth?: PublicKey | null; freeze?: PublicKey | null; decimals?: number; supply?: bigint }) {
  const k = Keypair.generate().publicKey, b = Buffer.alloc(MINT_SIZE);
  MintLayout.encode({ mintAuthorityOption: o.auth ? 1 : 0, mintAuthority: o.auth ?? PublicKey.default, supply: o.supply ?? 0n, decimals: o.decimals ?? 0, isInitialized: true,
    freezeAuthorityOption: o.freeze ? 1 : 0, freezeAuthority: o.freeze ?? PublicKey.default }, b);
  await K.setAccount(k, { data: b, owner: TOKEN_PROGRAM_ID }); return k;
}
/** the parts of an Open; every part can be replaced */
async function openParts(owner: Keypair, o: Partial<{ dex: PublicKey; core: PublicKey; mint: { auth?: PublicKey | null; freeze?: PublicKey | null; decimals?: number; supply?: bigint }; tokOwner: PublicKey; cfg: PublicKey; bump: number; pda: PublicKey }> = {}) {
  const core = o.core ?? P, rec = fresh(CP, V.CUSTODY_REC_SIZE), pfl = fresh(core, C.PORTFOLIO_SIZE);
  const [pda, bump] = V.deriveCustodyPda(CP, rec.key);
  const nft = await nftMint({ auth: pda, freeze: pda, ...o.mint }), tok = await tokenAccount(nft, o.tokOwner ?? owner.publicKey);
  const a = { rec: rec.key, opener: owner.publicKey, percolator: core, custodyPda: o.pda ?? pda, dex: o.dex ?? W.dex, portfolio: pfl.key, nftMint: nft, openerTok: tok, tokenProgram: TOKEN_PROGRAM_ID, bump: o.bump ?? bump, cfg: o.cfg };
  const pos: Pos = { rec: rec.key, pda, pfl: pfl.key, nft, tok, owner, h: { rec: rec.key, holder: owner.publicKey, holderTok: tok, percolator: core, custodyPda: pda } };
  return { rec, pfl, a, pos, ixs: [rec.ix, pfl.ix, V.open(CP, a)], signers: [owner, rec.kp, pfl.kp] };
}
const positions: PublicKey[] = [];
async function openPos(owner: Keypair, money = 0n): Promise<Pos> {
  const p = await openParts(owner); await send(p.ixs, p.signers); positions.push(p.pos.pfl);
  if (money > 0n) await fundPos(p.pos.pfl, money); return p.pos;
}
async function fundPos(pfl: PublicKey, money: bigint) { const src = await tokenAccount(W.mint, payer.publicKey, money); await send([W.deposit(pfl, payer.publicKey, src, money)]); }
const nftDest = (p: Pos, owner: PublicKey) => tokenAccount(p.nft, owner);
type T = { market: PublicKey; qty: bigint; price?: bigint; buyerOnlyReduces?: boolean; sellerOnlyReduces?: boolean };
const tradeIx = async (p: Pos, other: Trader, side: 0 | 1, t: T[], h = p.h) => V.trade(CP, h, { dex: W.dex, custodyPortfolio: p.pfl, otherPortfolio: other.pfl, otherOwner: other.kp.publicKey, side, orders: await W.orders([p.pfl, other.pfl], t) });
const doTrade = async (p: Pos, other: Trader, side: 0 | 1, t: T[]) => send([await W.refresh(p.pfl), await W.refresh(other.pfl), await tradeIx(p, other, side, t)], [p.owner, other.kp]);
async function wd(p: Pos, amount: bigint, dest: PublicKey, h = p.h, markets?: PublicKey[]) {
  const ms = markets ?? C.openMarketsOf(await W.portfolio(p.pfl)).map((m) => m.market);
  return V.withdraw(CP, h, { dex: W.dex, portfolio: p.pfl, destTok: dest, mint: W.mint, vault: W.vault, amount, markets: ms });
}
const pos1 = (pf: C.Portfolio, m: PublicKey) => { const l = pf.legs.find((x) => x.market.equals(m)); return l ? (l.side === 1 ? 1n : -1n) * (l.side === 0 ? 0n : l.rawBasis) : 0n; };
async function books(id: string) { const pf = [...positions, ...traders.map((t) => t.pfl)], b = await W.books(pf); check(id, b.vault === b.sum, `vault ${b.vault} = everything booked ${b.sum}`); }
const traders: Trader[] = [];
const trader = async (m: bigint) => { const t = await W.trader(m); traders.push(t); return t; };
/** one top-level instruction of the test relay that calls each inner one (signer flags pass through) */
function relayIx(inner: TransactionInstruction[]): TransactionInstruction {
  const order: string[] = [], meta = new Map<string, AccountMeta>();
  const add = (k: PublicKey, s: boolean, w: boolean) => { const b = k.toBase58(), m = meta.get(b); if (!m) { order.push(b); meta.set(b, { pubkey: k, isSigner: s, isWritable: w }); } else { m.isSigner ||= s; m.isWritable ||= w; } };
  for (const ix of inner) { add(ix.programId, false, false); for (const k of ix.keys) add(k.pubkey, k.isSigner, k.isWritable); }
  const idx = (k: PublicKey) => order.indexOf(k.toBase58());
  const parts: Buffer[] = [Buffer.from([inner.length])];
  for (const ix of inner) { const dl = Buffer.alloc(2); dl.writeUInt16LE(ix.data.length); parts.push(Buffer.from([idx(ix.programId), ix.keys.length, ...ix.keys.map((k) => idx(k.pubkey))]), dl, ix.data); }
  return new TransactionInstruction({ programId: RELAY, keys: order.map((b) => meta.get(b)!), data: Buffer.concat(parts) });
}

async function main() {
  const core = process.env.CORE_ELFS!, elfs = process.env.ELFS!;
  P = await K.deploy(path.join(core, "percolator.so")); CP = await K.deploy(process.env.CUSTODY_ELF ?? path.join(elfs, "position_custody.so"));
  PROP = await K.deploy(path.join(core, "propamm.so")); RELAY = await K.deploy(process.env.RELAY ?? path.join(process.cwd(), "../build/cpi_relay.so"));
  W = await World.make(P);
  const alice = await wallet(), bob = await wallet(), eve = await wallet();

  // ---------------------------------------------------------------- CF: the config pins one Core and one Dex
  const [cfg, cfgBump] = V.deriveCfgPda(CP), init = (o: any = {}, a = payer) => V.initConfig(CP, { authority: a.publicKey, percolator: P, dex: W.dex, ...o });
  await refused("CF0a.only-the-upgrade-authority", [init({}, eve)], [eve], E.notUpgradeAuth, "InitConfig by a stranger");
  await refused("CF0b.other-programs-data", [init({ programData: V.deriveProgramData(P) })], [], E.notUpgradeAuth, "InitConfig with Core's program data");
  { const b2 = [...Array(cfgBump).keys()].reverse().find((b) => { try { PublicKey.createProgramAddressSync([V.CFG_SEED, Buffer.from([b])], CP); return true; } catch { return false; } })!;
    const k2 = PublicKey.createProgramAddressSync([V.CFG_SEED, Buffer.from([b2])], CP);
    await refused("C0.second-config-address", [init({ cfg: k2, bump: b2 })], [], E.badCfg, "InitConfig at another bump"); }
  { const early = await openParts(alice); await refused("CF0c.open-before-config", early.ixs, early.signers, E.badCfg, "Open without a config"); }
  await lands("CF1.config", [init()], [], "InitConfig by the upgrade authority");
  { const c = V.parseCustodyCfg(await data(cfg)); check("CF1b.config-pins", c.percolator.equals(P) && c.dex.equals(W.dex), "Core and Dex are the pinned ones"); }
  check("CIPLANT.simnet", false);
  await refused("CF2.once", [init()], [], USED, "a second InitConfig");

  // ---------------------------------------------------------------- O: Open
  { const p = await openParts(alice), before = { a: await lamports(alice.publicKey) }, o = await run(p.ixs, p.signers);
    check("O1.open", o.ok, say(o)); positions.push(p.pos.pfl);
    const pf = await W.portfolio(p.pos.pfl), r = V.parseCustodyRec(await data(p.pos.rec)), m = await data(p.pos.nft), t = await data(p.pos.tok);
    check("O1a.portfolio-belongs-to-the-pda", pf.owner.equals(p.pos.pda) && pf.dex.equals(W.dex) && pf.capital === 0n, `owner ${pf.owner.toBase58()}`);
    check("O1b.nft-fixed", m.readUInt32LE(0) === 0 && m.readBigUInt64LE(36) === 1n && new PublicKey(m.subarray(50, 82)).equals(p.pos.pda) && t.readBigUInt64LE(64) === 1n && t[108] === 2, "supply 1, no mint authority, freeze authority = pda, the holder's account is frozen");
    check("O1c.record", r.percolator.equals(P) && r.dex.equals(W.dex) && r.portfolio.equals(p.pos.pfl) && r.nftMint.equals(p.pos.nft), "the record names all four"); void before;
    await refused("O2a.no-second-nft", [createMintToInstruction(p.pos.nft, await nftDest(p.pos, eve.publicKey), eve.publicKey, 1)], [eve], 5, "MintTo after Open");
    const again = await openParts(alice); await refused("O2b.record-used-once", [again.pfl.ix, V.open(CP, { ...again.a, rec: p.pos.rec, custodyPda: p.pos.pda, bump: p.a.bump })], [alice, p.rec.kp, again.pfl.kp], USED, "Open on a used record");
    await refused("O2c.portfolio-used-once", [again.rec.ix, V.open(CP, { ...again.a, portfolio: p.pos.pfl })], [alice, again.rec.kp, p.pfl.kp], USED, "Open on a used portfolio"); }
  for (const [id, mint, code] of [["O0a.mint-authority", { auth: eve.publicKey }, E.badMint], ["O0b.no-freeze-authority", { freeze: null }, E.badMint], ["O0c.freeze-authority", { freeze: eve.publicKey }, E.badMint],
    ["O0d.decimals", { decimals: 6 }, E.badMint], ["O0e.supply", { supply: 1n }, E.badMint]] as const) {
    const p = await openParts(alice, { mint: mint as any }); await refused(id, p.ixs, p.signers, code, "Open with a wrong NFT mint"); }
  { const other = Keypair.generate().publicKey, p = await openParts(alice, { pda: V.deriveCustodyPda(CP, other)[0] }); await refused("O0f.pda-of-another-record", p.ixs, p.signers, E.badPda, "Open");
    const w2 = await World.make(P, W.mint), d = await openParts(alice, { dex: w2.dex }); await refused("O0h.foreign-dex", d.ixs, d.signers, E.dexMismatch, "Open on another Dex");
    const P2 = await K.deploy(path.join(core, "percolator.so")), w3 = await World.make(P2, W.mint), f = await openParts(alice, { core: P2, dex: w3.dex }); await refused("O0i.another-core", f.ixs, f.signers, E.progMismatch, "Open on another Core");
    const s = await openParts(alice, { tokOwner: eve.publicKey }); await refused("O0k.nft-to-somebody-else", s.ixs, s.signers, E.badTokenAcct, "Open into another owner's token account");
    const n = await openParts(alice); await send([n.pfl.ix], [n.pfl.kp]); n.ixs[2].keys[5].isSigner = false; await refused("O0l.portfolio-signs", [n.ixs[0], n.ixs[2]], n.signers.slice(0, 2), NO_SIG, "Open without the portfolio's signature flag");
    const l = await openParts(alice); const fake = Keypair.generate().publicKey; await K.setAccount(fake, { data: await data(cfg), owner: CP }); const lk = await openParts(alice, { cfg: fake }); void l;
    await refused("C1.lookalike-config", lk.ixs, lk.signers, E.badCfg, "Open with a copy of the config at another address"); }
  // #392: a record without lamports disappears when the transaction ends
  { const ghost = (kp: Keypair, size: number, owner: PublicKey) => [SystemProgram.allocate({ accountPubkey: kp.publicKey, space: size }), SystemProgram.assign({ accountPubkey: kp.publicKey, programId: owner })];
    const a = await openParts(alice); await refused("G392a.record-without-lamports", [...ghost(a.rec.kp, V.CUSTODY_REC_SIZE, CP), a.pfl.ix, a.ixs[2]], a.signers, NO_LAMPORTS, "Open with a record that holds no lamports");
    const b = await openParts(alice); await refused("G392b.portfolio-without-lamports", [b.rec.ix, ...ghost(b.pfl.kp, C.PORTFOLIO_SIZE, P), b.ixs[2]], b.signers, NO_LAMPORTS, "Open with a portfolio that holds no lamports"); }

  // ---------------------------------------------------------------- markets and people
  const M: Mkt[] = []; for (let i = 0; i < 16; i++) M.push(await W.market(i < 3 ? { tradeFeeBps: 10n, maxFrontBps: 0n } : {}));
  const maker = await trader(100_000n * USD);
  mm = await matcherMaker(); ctxKey = mm.ctx;
  const p1 = await openPos(alice, 1_000n * USD), aliceTok = await tokenAccount(W.mint, alice.publicKey), eveTok = await tokenAccount(W.mint, eve.publicKey), bobTok = await tokenAccount(W.mint, bob.publicKey, 5_000n * USD);
  { const pf = await W.portfolio(p1.pfl); check("D1.anyone-may-deposit", pf.capital === 1_000n * USD, `capital ${pf.capital}`); }

  // ---------------------------------------------------------------- T: Trade
  { const o = await run([await tradeIx(p1, maker, 0, [{ market: M[0].key, qty: 10n * ONE }])], [alice, maker.kp]); check("T1.custody-buys", o.ok, say(o));
    const a = await W.portfolio(p1.pfl), b = await W.portfolio(maker.pfl);
    check("T1a.sides", pos1(a, M[0].key) === 10n * ONE && pos1(b, M[0].key) === -10n * ONE, `custody ${pos1(a, M[0].key)}, maker ${pos1(b, M[0].key)}`);
    check("T1b.money", a.capital + a.totalLockedMm === 1_000n * USD - USD, `1,000 USDC less the 10 bps fee on 1,000 USDC = ${a.capital + a.totalLockedMm}`);
    await doTrade(p1, maker, 1, [{ market: M[1].key, qty: 5n * ONE }]);
    const c = await W.portfolio(p1.pfl); check("T2.custody-sells-with-another-leg-open", pos1(c, M[1].key) === -5n * ONE && pos1(c, M[0].key) === 10n * ONE, `legs ${pos1(c, M[0].key)} / ${pos1(c, M[1].key)}`);
    const two = await W.orders([p1.pfl, maker.pfl], [{ market: M[0].key, qty: ONE }, { market: M[2].key, qty: 2n * ONE }]);
    const o2 = await run([V.trade(CP, p1.h, { dex: W.dex, custodyPortfolio: p1.pfl, otherPortfolio: maker.pfl, otherOwner: maker.kp.publicKey, side: 0, orders: two })], [alice, maker.kp]);
    const d = await W.portfolio(p1.pfl); check("T3.two-markets-one-call", o2.ok && pos1(d, M[0].key) === 11n * ONE && pos1(d, M[2].key) === 2n * ONE && pos1(d, M[1].key) === -5n * ONE, say(o2));
    const px = 100_100_000n, o3 = await run([await tradeIx(p1, maker, 0, [{ market: M[2].key, qty: ONE, price: px }])], [alice, maker.kp]), e = await W.portfolio(p1.pfl);
    const eq = (x: C.Portfolio) => x.capital + x.totalLockedMm;
    check("T4.price-reaches-core", o3.ok && eq(d) - eq(e) === 100_000n + 100_000n, `${say(o3)}; paid ${eq(d) - eq(e)} = 0.10 above the mark + 0.10 fee`);
    const o4 = await run([await tradeIx(p1, maker, 1, [{ market: M[2].key, qty: 9n * ONE, sellerOnlyReduces: true }])], [alice, maker.kp]), f = await W.portfolio(p1.pfl);
    check("T5.only-reduce-flag-reaches-core", o4.ok ? pos1(f, M[2].key) === 0n : pos1(f, M[2].key) === 3n * ONE, `sell 9 of 3, only reducing: ${say(o4)}, position ${pos1(f, M[2].key)}`);
    if (pos1(f, M[2].key) !== 0n) await doTrade(p1, maker, 1, [{ market: M[2].key, qty: pos1(f, M[2].key), sellerOnlyReduces: true }]); }
  const t1 = async (h: V.Holder, sgn: Keypair[], mut?: (ix: TransactionInstruction) => void) => { const ix = await tradeIx(p1, maker, 0, [{ market: M[0].key, qty: ONE }], h); mut?.(ix); return [[ix], sgn] as const; };
  { // the holder gate, on the op with the most accounts first
    const evil = await nftMint({ auth: eve.publicKey, freeze: eve.publicKey }), evilTok = await tokenAccount(evil, eve.publicKey, 1n), emptyTok = await nftDest(p1, eve.publicKey), p2 = await openPos(eve);
    const g: [string, V.Holder, number | string][] = [["other-nft", holderOf(p1, eve.publicKey, evilTok), E.notHolder], ["empty-account", holderOf(p1, eve.publicKey, emptyTok), E.notHolder],
      ["holders-account-wrong-signer", holderOf(p1, eve.publicKey, p1.tok), E.notHolder], ["own-position-other-record", { ...p2.h, rec: p1.rec, custodyPda: p1.pda }, E.notHolder],
      ["own-record-other-portfolio", p2.h, E.pflMismatch]];
    const dest = await nftDest(p1, bob.publicKey), gift = V.giftCommit((await slotNow()) + 100_000n);
    for (const [n, h, code] of g) {
      const [ix, s] = await t1(h, [eve, maker.kp]); await refused(`T3.trade.${n}`, [...ix], [...s], code, "Trade");
      await refused(`X1a.withdraw.${n}`, [await wd(p1, USD, eveTok, h)], [eve], code, "Withdraw");
      const tw = await twmIx(p1, h); await refused(`X0j.twm.${n}`, [tw], [eve], code, "TradeWithMatcher");
      await refused(`S0.matcher.${n}`, [V.setMatcher(CP, h, { portfolio: p1.pfl, matcherCtx: ctxKey })], [eve], code, "SetMatcher");
      await refused(`K1.close.${n}`, [V.close(CP, h, { portfolio: p1.pfl, nftMint: p1.nft })], [eve], code, "Close");
      await refused(`X0f.sale.${n}`, [V.transfer(CP, h, { portfolio: p1.pfl, nftMint: p1.nft, destTok: dest, destOwner: bob.publicKey, commit: gift })], [eve, bob], code, "Transfer"); }
    const [ns, ss] = await t1(p1.h, [maker.kp], (ix) => { ix.keys[1].isSigner = false; }); await refused("T3f.holder-signs", [...ns], [...ss], NO_SIG, "Trade that the holder did not sign");
    const [nm, sm] = await t1(p1.h, [alice], (ix) => { ix.keys[8].isSigner = false; }); await refused("T3g.other-owner-signs", [...nm], [...sm], NO_SIG, "Trade that the other owner did not sign");
    const [fc, sc] = await t1({ ...p1.h, percolator: RELAY }, [alice, maker.kp]); await refused("T3h.another-core", [...fc], [...sc], E.progMismatch, "Trade with another program as Core");
    const [bs, bss] = await t1(p1.h, [alice, maker.kp], (ix) => { ix.data[1] = 2; }); await refused("T4b.side", [...bs], [...bss], E.badSide, "Trade with side 2");
    const [sh, shs] = await t1(p1.h, [alice, maker.kp], (ix) => { ix.data = ix.data.subarray(0, ix.data.length - 1); }); await refused("T4c.length", [...sh], [...shs], BAD_IX, "Trade with one byte less");
    const [mm, ms] = await t1(p1.h, [alice, maker.kp], (ix) => { ix.keys.pop(); ix.data = ix.data.subarray(0, ix.data.length - 18); }); const om = await run([...mm], [...ms]); check("T4d.a-held-market-left-out", !om.ok, `Core refuses it: ${say(om)}`);
    const direct = C.withdrawCollateral(P, { ...W.V, portfolio: p1.pfl, owner: eve.publicKey, destToken: eveTok, amount: USD, markets: [] }); await refused("X2.core-directly", [direct], [eve], 111, "Core's own withdraw by a stranger");
    const byHolder = C.withdrawCollateral(P, { ...W.V, portfolio: p1.pfl, owner: alice.publicKey, destToken: aliceTok, amount: USD, markets: [] }); await refused("X2b.core-directly-by-the-holder", [byHolder], [alice], 111, "Core's own withdraw by the NFT holder"); }

  // ---------------------------------------------------------------- W: Withdraw
  { await send([await W.refresh(p1.pfl)]); const a = await W.portfolio(p1.pfl), b0 = await balance(aliceTok), v0 = await balance(W.vault);
    await lands("W1.holder-withdraws-with-open-legs", [await W.refresh(p1.pfl), await wd(p1, 100n * USD, aliceTok)], [alice], "100 USDC");
    const b = await W.portfolio(p1.pfl); check("W1a.exact", (await balance(aliceTok)) - b0 === 100n * USD && v0 - (await balance(W.vault)) === 100n * USD && a.capital + a.totalLockedMm - b.capital - b.totalLockedMm === 100n * USD, "account + vault + portfolio move by 100 USDC");
    await refused("W2.margin-stays", [await W.refresh(p1.pfl), await wd(p1, b.capital, aliceTok)], [alice], 107, "Withdraw all free money below the initial margin");
    const leave = C.openMarketsOf(b).map((m) => m.market); const lo = await run([await W.refresh(p1.pfl), await wd(p1, USD, aliceTok, p1.h, leave.slice(1))], [alice]); check("W3.a-market-left-out", !lo.ok, `Core refuses it: ${say(lo)}`);
    const nine = await wd(p1, USD, aliceTok, p1.h, M.slice(0, 8).map((m) => m.key)); nine.keys.push({ pubkey: M[8].key, isSigner: false, isWritable: false });
    await refused("W4.nine-markets", [nine], [alice], E.badParams, "Withdraw with nine markets");
    const long = await wd(p1, USD, aliceTok); long.data = Buffer.concat([long.data, Buffer.from([0])]); await refused("W4b.length", [long], [alice], BAD_IX, "Withdraw with one more byte");
    const other = await openPos(alice, 5n * USD); await refused("W5.other-portfolio", [await wd({ ...other, h: p1.h } as Pos, USD, aliceTok, p1.h, [])], [alice], E.pflMismatch, "Withdraw from a portfolio that the record does not name");
    await lands("W6.to-any-account", [await wd(other, 5n * USD, bobTok)], [alice], "a holder pays out to somebody else"); }
  { // #389: an old price keeps the money in
    const q = await W.market({ maxStaleness: 40n }), z = await openPos(alice, 500n * USD), mk = await trader(1_000n * USD); await doTrade(z, mk, 0, [{ market: q.key, qty: ONE }]); await skip(60n);
    const o = await run([await wd(z, USD, aliceTok)], [alice]); check("W7.old-price-refused", !o.ok && (o.code === 122 || o.code === 106), `Withdraw at an old price: ${say(o)}`);
    const o2 = await run([await tradeIx(z, mk, 0, [{ market: q.key, qty: ONE }])], [alice, mk.kp]); check("W7b.old-price-no-open", !o2.ok, `opening at an old price: ${say(o2)}`);
    await W.touch(q); await lands("W7c.new-price", [await W.refresh(z.pfl), await wd(z, USD, aliceTok)], [alice], "Withdraw after the next price"); }

  // ---------------------------------------------------------------- S, M: matcher
  await refused("S1a.matcher-without-lamports", [V.setMatcher(CP, p1.h, { portfolio: p1.pfl, matcherCtx: Keypair.generate().publicKey })], [alice], NO_LAMPORTS, "SetMatcher to an account that does not exist");
  await lands("S1.bound", [V.setMatcher(CP, p1.h, { portfolio: p1.pfl, matcherCtx: ctxKey })], [alice], "SetMatcher");
  check("S1b.bound-state", (await W.portfolio(p1.pfl)).matcherCtx.equals(ctxKey), "Core stores the context");
  await lands("S2.cleared", [V.setMatcher(CP, p1.h, { portfolio: p1.pfl })], [alice], "SetMatcher with the System program");
  check("S2b.cleared-state", (await W.portfolio(p1.pfl)).matcherCtx.equals(PublicKey.default), "the binding is zero");
  async function matcherMaker() { const lp = await trader(50_000n * USD), ctx = fresh(PROP, C.PROPAMM_CTX_SIZE), ids = await Promise.all(M.slice(0, 8).map(async (m) => (await W.read(m.key)).marketId));
    await send([ctx.ix, C.propAmmInit(PROP, { ctx: ctx.key, owner: lp.kp.publicKey, marketIds: ids, halfSpreadBps: 10n, impactBps: 0n, maxFillQty: 1_000n * ONE })], [ctx.kp, lp.kp]);
    await send([C.setPortfolioMatcher(P, { portfolio: lp.pfl, owner: lp.kp.publicKey, matcherCtx: ctx.key })], [lp.kp]); return { lp, ctx: ctx.key }; }
  { const { lp, ctx } = mm!; const before = await W.portfolio(p1.pfl);
    const mk = async (o: C.MatcherOrder[]) => { const ps = [await W.portfolio(p1.pfl), await W.portfolio(lp.pfl)], extra = await Promise.all(o.map(async (x) => ({ market: x.market, marketId: (await W.read(x.market)).marketId })));
      return V.twm(CP, p1.h, C.tradeWithMatcher(P, { dex: W.dex, takerPortfolio: p1.pfl, taker: p1.pda, makerPortfolio: lp.pfl, matcherProgram: PROP, matcherCtx: ctx, orders: C.passedMarkets(ps, extra).map((m) => o.find((x) => x.market.equals(m.market)) ?? { market: m.market, qty: 0n }) })); };
    const o = await run([await W.refresh(p1.pfl), await mk([{ market: M[0].key, qty: 2n * ONE, buy: true, limit: 101_000_000n }, { market: M[3].key, qty: ONE, buy: false, limit: 99_000_000n }])], [alice]);
    const a = await W.portfolio(p1.pfl), l = await W.portfolio(lp.pfl);
    check("M1.two-markets-against-a-matcher", o.ok && pos1(a, M[0].key) - pos1(before, M[0].key) === 2n * ONE && pos1(a, M[3].key) === -ONE && pos1(l, M[0].key) === -2n * ONE && pos1(l, M[3].key) === ONE, `${say(o)}; custody ${pos1(a, M[0].key)} / ${pos1(a, M[3].key)}`);
    const lim = await run([await mk([{ market: M[0].key, qty: ONE, buy: true, limit: 100_000_000n }])], [alice]); check("M2.limit-reaches-core", !lim.ok || pos1(await W.portfolio(p1.pfl), M[0].key) === pos1(a, M[0].key), `a limit below the maker's price fills nothing: ${say(lim)}`);
    const red = await run([await W.refresh(p1.pfl), await mk([{ market: M[3].key, qty: 5n * ONE, buy: true, limit: 101_000_000n, onlyReduce: true }])], [alice]), c = await W.portfolio(p1.pfl);
    check("M3.only-reduce-reaches-core", red.ok ? pos1(c, M[3].key) === 0n : pos1(c, M[3].key) === -ONE, `buy 5 against a short of 1, only reducing: ${say(red)}, position ${pos1(c, M[3].key)}`);
    await refused("M4.nine-traded-markets-or-short-data", [(() => { const ix = V.twm(CP, p1.h, C.tradeWithMatcher(P, { dex: W.dex, takerPortfolio: p1.pfl, taker: p1.pda, makerPortfolio: lp.pfl, matcherProgram: PROP, matcherCtx: ctx, orders: [{ market: M[0].key, qty: ONE, buy: true, limit: 1n }] })); ix.data = ix.data.subarray(0, 18); return ix; })()], [alice], BAD_IX, "TradeWithMatcher with one byte less"); }

  // ---------------------------------------------------------------- X: the NFT is moved by the program only
  await refused("X0a.spl-transfer", [createTransferInstruction(p1.tok, await nftDest(p1, bob.publicKey), alice.publicKey, 1)], [alice], 17, "a plain transfer of the frozen NFT");
  await refused("X0b.spl-burn", [createBurnInstruction(p1.tok, p1.nft, alice.publicKey, 1)], [alice], 17, "a plain burn");
  await refused("X0c.spl-approve", [createApproveInstruction(p1.tok, eve.publicKey, alice.publicKey, 1)], [alice], 17, "a delegate");
  await refused("X0d.spl-reown", [createSetAuthorityInstruction(p1.tok, alice.publicKey, AuthorityType.AccountOwner, eve.publicKey)], [alice], 17, "a new account owner");

  // ---------------------------------------------------------------- sale of a position with two legs
  const sale = async (p: Pos, buyer: Keypair, o: { drop?: bigint; mark?: bigint; dest?: PublicKey; edit?: (c: V.SaleCommit) => void; window?: bigint } = {}) => {
    const sn = await V.snapshotPosition(conn, CP, p.rec), c = V.saleCommit(sn, { maxValueDrop: o.drop ?? 0n, maxMarkMove: o.mark ?? 0n, window: o.window ?? 100_000n }); o.edit?.(c);
    const dest = o.dest ?? (await nftDest(p, buyer.publicKey)); return { sn, c, dest, ix: V.transfer(CP, p.h, { portfolio: p.pfl, nftMint: p.nft, destTok: dest, destOwner: buyer.publicKey, commit: c }) }; };
  { const pay = () => createTransferInstruction(bobTok, aliceTok, bob.publicKey, 700n * USD);
    await W.touch(M[0]); await W.touch(M[1]); await send([await W.refresh(p1.pfl)]);
    const chk = async (id: string, code: number | string, why: string, o: Parameters<typeof sale>[2], mut?: (ix: TransactionInstruction) => void) => { const s = await sale(p1, bob, o); mut?.(s.ix); await refused(id, [pay(), s.ix], [alice, bob], code, why); };
    await chk("X3a.other-snapshot", E.snapshotMismatch, "a snapshot of other bytes", { edit: (c) => { c.snapshot[0] ^= 1; } });
    await chk("X3b.deadline", E.saleExpired, "after the deadline", { edit: (c) => { c.deadlineSlot = 1n; } });
    await chk("X3c.leg-missing", E.badParams, "one leg commitment too few", { edit: (c) => { c.legs.pop(); } });
    await chk("X3d.leg-market", E.legMarketMismatch, "another market for a leg", { edit: (c) => { c.legs[0].market = M[5].key; } });
    await chk("X3e.leg-status", E.valueDrift, "another market status", { edit: (c) => { c.legs[1].status = 1; } });
    await chk("X3f.mark-up", E.valueDrift, "mark 1001 off with 1000 allowed", { mark: 1_000n, edit: (c) => { c.legs[1].mark += 1_001n; } });
    await chk("X3g.mark-down", E.valueDrift, "mark 1001 off with 1000 allowed", { mark: 1_000n, edit: (c) => { c.legs[0].mark -= 1_001n; } });
    { const s = await V.snapshotPosition(conn, CP, p1.rec), dk = 7_000n, cost = s.legs.map((l) => (l.rawBasis * dk + 9_999_999_999n) / 10_000_000_000n), sum = cost.reduce((a, b) => a + b, 0n), up = (c: V.SaleCommit) => c.legs.forEach((l) => { l.k += dk; });
      await chk("X3h.value-each-leg-under-the-sum-over", E.valueDrift, `the legs lost ${cost.join(" + ")}, allowed ${sum - 1n}`, { drop: sum - 1n, edit: up }); }
    { const s = await sale(p1, bob); s.ix.keys[9].isSigner = false; await refused("X3i.new-owner-signs", [s.ix], [alice], NO_SIG, "the buyer does not sign"); }
    { const s = await sale(p1, bob, { dest: await nftDest(p1, eve.publicKey) }); await refused("X3j.dest-owner", [pay(), s.ix], [alice, bob], E.badTokenAcct, "the token account belongs to somebody else"); }
    { const bad = Keypair.generate().publicKey, b = Buffer.from(await data(await nftDest(p1, bob.publicKey))), a = AccountLayout.decode(b); AccountLayout.encode({ ...a, delegateOption: 1, delegate: alice.publicKey, delegatedAmount: 1n }, b); await K.setAccount(bad, { data: b, owner: TOKEN_PROGRAM_ID });
      const s = await sale(p1, bob, { dest: bad }); await refused("X3k.dest-with-a-delegate", [pay(), s.ix], [alice, bob], E.badTokenAcct, "the buyer's account has a delegate");
      AccountLayout.encode({ ...a, closeAuthorityOption: 1, closeAuthority: alice.publicKey }, b); await K.setAccount(bad, { data: b, owner: TOKEN_PROGRAM_ID }); await refused("X3l.dest-with-a-close-authority", [pay(), s.ix], [alice, bob], E.badTokenAcct, "the buyer's account has a close authority"); }
    { const s = await sale(p1, bob); const drain = V.withdraw(CP, holderOf(p1, bob.publicKey, s.dest), { dex: W.dex, portfolio: p1.pfl, destTok: aliceTok, mint: W.mint, vault: W.vault, amount: 100n * USD, markets: s.c.legs.map((l) => l.market) });
      await refused("W4.sale-is-the-last-instruction", [pay(), s.ix, drain], [alice, bob], E.notLastIx, "a drain with the buyer's signature after the sale", 1);
      await refused("W5.sale-inside-another-program", [pay(), relayIx([s.ix, drain])], [alice, bob], E.notLastIx, "a wrapper program calls the sale and then the drain");
      await refused("W5b.sale-alone-inside-another-program", [pay(), relayIx([s.ix])], [alice, bob], E.notLastIx, "a wrapper program calls the sale");
      const fakeSys = Keypair.generate().publicKey; await K.setAccount(fakeSys, { data: Buffer.from([1, 0, 0, 0]), owner: SystemProgram.programId }); s.ix.keys[10] = { ...s.ix.keys[10], pubkey: fakeSys }; await refused("E2.fake-instructions-sysvar", [pay(), s.ix], [alice, bob], E.notLastIx, "another account as the instructions sysvar"); }
    { // state changed after the buyer looked
      const s = await sale(p1, bob); await send([await W.refresh(p1.pfl), await wd(p1, USD, aliceTok)], [alice]); await refused("G1.seller-takes-money-first", [pay(), s.ix], [alice, bob], E.snapshotMismatch, "the seller withdrew after the buyer's look"); }
    { // the binding is cleared by the sale
      await send([V.setMatcher(CP, p1.h, { portfolio: p1.pfl, matcherCtx: ctxKey })], [alice]);
      const s = await sale(p1, bob), flag = await V.verifyPosition(conn, CP, p1.rec, { percolator: P, dex: W.dex, sellerTok: p1.tok, seller: alice.publicKey }), a0 = await balance(aliceTok), value = s.sn.value;
      check("X4a.client-shows-the-binding", flag.some((x) => x.includes("matcher binding")), flag.join(" | ") || "no problem listed");
      const tx = new Transaction().add(pay(), s.ix); tx.feePayer = alice.publicKey; tx.recentBlockhash = (await conn.getLatestBlockhash()).blockhash;
      const says = V.checkSaleTransaction(tx, { program: CP, rec: p1.rec, buyer: bob.publicKey, destTok: s.dest, commit: s.c, payment: { kind: "spl", source: bobTok, dest: aliceTok, amount: 700n * USD } });
      check("X4b.client-accepts-the-honest-sale", says.length === 0, says.join(" | ") || "nothing to object");
      await lands("X4.sale", [pay(), s.ix], [alice, bob], "sale of a position with two legs");
      const pf = await W.portfolio(p1.pfl), t = await data(s.dest); check("X4c.nft-and-money", t.readBigUInt64LE(64) === 1n && t[108] === 2 && (await balance(p1.tok)) === 0n && (await balance(aliceTok)) - a0 === 700n * USD, "the buyer holds the frozen NFT, the seller the price");
      check("X4d.binding-cleared", pf.matcherCtx.equals(PublicKey.default), "no matcher"); check("X4e.same-position", pos1(pf, M[0].key) === 13n * ONE && pos1(pf, M[1].key) === -5n * ONE, `legs ${pos1(pf, M[0].key)} / ${pos1(pf, M[1].key)}, value at the sale ${value}`);
      const oldH = p1.h; await refused("X1a.seller-withdraw", [await W.refresh(p1.pfl), await wd(p1, USD, aliceTok, oldH)], [alice], E.notHolder, "the old holder withdraws");
      await refused("X1c.seller-rebind", [V.setMatcher(CP, oldH, { portfolio: p1.pfl, matcherCtx: ctxKey })], [alice], E.notHolder, "the old holder names a matcher");
      p1.h = holderOf(p1, bob.publicKey, s.dest); p1.tok = s.dest; p1.owner = bob; await lands("X3.buyer-withdraws", [await W.refresh(p1.pfl), await wd(p1, USD, bobTok)], [bob], "the new holder"); } }
  { // the price moves between the look and the sale: a long and a short leg
    const z = await openPos(alice, 1_000n * USD), mk = await trader(10_000n * USD); await doTrade(z, mk, 0, [{ market: M[6].key, qty: 10n * ONE }]); await doTrade(z, mk, 1, [{ market: M[7].key, qty: 10n * ONE }]);
    const s = await sale(z, bob, { mark: 1_000_000n }); await W.price(M[6], 99_700_000n); await refused("M1.long-leg-lost", [s.ix], [alice, bob], E.valueDrift, "the long leg lost 3 USDC");
    const s2 = await sale(z, bob, { mark: 1_000_000n }); await W.price(M[7], 100_300_000n); await refused("M1b.short-leg-lost", [s2.ix], [alice, bob], E.valueDrift, "the short leg lost 3 USDC");
    const s3 = await sale(z, bob, { mark: 1_000_000n, drop: 3n * USD - 1n }); await W.price(M[7], 100_600_000n); await refused("M2a.one-unit-over", [s3.ix], [alice, bob], E.valueDrift, "lost 3 USDC, allowed 1 unit less");
    const s4 = await sale(z, bob, { mark: 100_000n, drop: 1_000n * USD }); await W.price(M[6], 99_900_000n); await refused("M2b.mark-bound", [s4.ix], [alice, bob], E.valueDrift, "a gain, but the mark moved by more than allowed");
    const s5 = await sale(z, bob, { mark: 1_000_000n, drop: 3n * USD }), v5 = s5.sn.value; await W.price(M[7], 100_900_000n); await W.price(M[6], 100_000_000n);
    await lands("M2.inside-the-bound", [s5.ix], [alice, bob], "lost exactly 3 USDC on one leg and gained on the other"); z.h = holderOf(z, bob.publicKey, s5.dest); z.owner = bob; z.tok = s5.dest;
    const v6 = (await V.snapshotPosition(conn, CP, z.rec)).value; await send([await W.refresh(z.pfl)]); const v7 = (await V.snapshotPosition(conn, CP, z.rec)).value; check("K1.value-with-the-move", v5 - v6 === 2n * USD && v6 === v7, `before ${v5}, after ${v6}, after a refresh ${v7}`); }
  { // a gift takes the position as it is
    const g = await openPos(alice, 50n * USD), c = V.giftCommit((await slotNow()) + 100_000n), d = await nftDest(g, bob.publicKey), ix = (x: V.SaleCommit) => V.transfer(CP, g.h, { portfolio: g.pfl, nftMint: g.nft, destTok: d, destOwner: bob.publicKey, commit: x });
    await refused("G3a.zero-snapshot-with-a-bound", [ix({ ...c, maxMarkMove: 0n })], [alice, bob], E.snapshotMismatch, "not a gift"); await refused("G6.gift-deadline", [ix({ ...c, deadlineSlot: 1n })], [alice, bob], E.saleExpired, "a late gift");
    await fundPos(g.pfl, 1n); await lands("G1.gift", [ix(c)], [alice, bob], "a gift after a stranger's deposit"); }

  // ---------------------------------------------------------------- 8 legs, 15 markets in one call
  { const big = await openPos(alice, 20_000n * USD), oth = await trader(20_000n * USD), helper = await trader(100_000n * USD);
    for (const m of M) await W.touch(m);
    const o8 = await runWide([await tradeIx(big, oth, 0, M.slice(0, 8).map((m, i) => ({ market: m.key, qty: BigInt(i + 1) * ONE })))], [alice, oth.kp]); check("L1.eight-markets-in-one-trade", o8.ok, say(o8));
    const pf = await W.portfolio(big.pfl); check("L1a.every-order-to-its-market", M.slice(0, 8).every((m, i) => pos1(pf, m.key) === BigInt(i + 1) * ONE), M.slice(0, 8).map((m) => pos1(pf, m.key)).join(","));
    // the other side leaves seven of the eight markets and opens seven others: 15 markets passed
    const ord = async (t: T[]) => C.trade(P, { dex: W.dex, buyerPortfolio: oth.pfl, sellerPortfolio: helper.pfl, buyer: oth.kp.publicKey, seller: helper.kp.publicKey, orders: await W.orders([oth.pfl, helper.pfl], t) });
    const c1 = await runWide([await ord(M.slice(1, 8).map((m, i) => ({ market: m.key, qty: BigInt(i + 2) * ONE, buyerOnlyReduces: true })))], [oth.kp, helper.kp]); if (!c1.ok) throw new Error("close " + say(c1));
    const helper2 = await trader(100_000n * USD); const c2 = await runWide([C.trade(P, { dex: W.dex, buyerPortfolio: oth.pfl, sellerPortfolio: helper2.pfl, buyer: oth.kp.publicKey, seller: helper2.kp.publicKey, orders: await W.orders([oth.pfl, helper2.pfl], M.slice(8, 15).map((m) => ({ market: m.key, qty: ONE }))) })], [oth.kp, helper2.kp]); if (!c2.ok) throw new Error("open " + say(c2));
    for (const m of M) await W.touch(m);
    const t15 = await tradeIx(big, oth, 1, [{ market: M[0].key, qty: ONE, sellerOnlyReduces: true, buyerOnlyReduces: true }]);
    const o15 = await runWide([await W.refresh(big.pfl), await W.refresh(oth.pfl), t15], [alice, oth.kp]); check("L2.fifteen-markets", o15.ok && t15.keys.length === 24 && pos1(await W.portfolio(big.pfl), M[0].key) === 0n, `${t15.keys.length} accounts: ${say(o15)}`);
    const t16 = V.trade(CP, big.h, { dex: W.dex, custodyPortfolio: big.pfl, otherPortfolio: oth.pfl, otherOwner: oth.kp.publicKey, side: 0, orders: M.map((m) => ({ market: m.key, qty: m === M[1] ? ONE : 0n, price: 1n })) });
    const o16 = await runWide([t16], [alice, oth.kp]); check("L2b.sixteen-markets-reach-core", !o16.ok && typeof o16.code === "number" && o16.code < 200, `custody hands all 16 to Core, which refuses the price: ${say(o16)}`);
    const t17 = new TransactionInstruction({ programId: CP, keys: [...t16.keys, { pubkey: maker.pfl, isSigner: false, isWritable: true }], data: Buffer.concat([t16.data, Buffer.alloc(18)]) }); const o17 = await runWide([t17], [alice, oth.kp]); check("L2c.seventeen-markets", !o17.ok && o17.code === BAD_IX, say(o17));
    // matcher with 8 + 8 markets, exit of a full portfolio
    const lp = mm!.lp, ps = [await W.portfolio(big.pfl), await W.portfolio(lp.pfl)], passed = C.passedMarkets(ps, []); const lim = async (m: PublicKey) => (await W.read(m)).markPrice;
    const orders: C.MatcherOrder[] = []; for (const m of passed) { const q = pos1(ps[0], m.market); orders.push(q > 0n ? { market: m.market, qty: q, buy: false, limit: (await lim(m.market)) * 99n / 100n, onlyReduce: true } : { market: m.market, qty: 0n }); }
    const v0 = await V.snapshotPosition(conn, CP, big.rec);
    { const s = await sale(big, bob, { drop: 0n }); const n = s.c.legs.length, bad = async (id: string, f: (c: V.SaleCommit) => void, drop = 0n, mark = 1_000n) => { const x = await sale(big, bob, { drop, mark, dest: s.dest, edit: f }); await refused(id, [x.ix], [alice, bob], E.valueDrift, `${n} legs`); };
      const last = n - 1, dk = 10_000n, costs = s.sn.legs.map((l) => (l.rawBasis * dk + 9_999_999_999n) / 10_000_000_000n), sum = costs.reduce((a, b) => a + b, 0n);
      await bad("LG1.last-leg-lost", (c) => { c.legs[last].k += dk; }); await bad("LG2.last-leg-mark", (c) => { c.legs[last].mark += 1_001n; }); await bad("LG3.last-leg-status", (c) => { c.legs[last].status = 1; }); await bad("LG5.sum-minus-1", (c) => c.legs.forEach((l) => { l.k += dk; }), sum - 1n);
      const ok = await sale(big, bob, { drop: sum, mark: 1_000n, dest: s.dest, edit: (c) => c.legs.forEach((l) => { l.k += dk; l.mark += 1_000n; }) }); await lands("LG7.sum-equal-lands", [ok.ix], [alice, bob], `${n} legs, lost ${sum}, allowed ${sum}`); big.h = holderOf(big, bob.publicKey, s.dest); big.owner = bob; }
    for (const m of M) await W.touch(m);
    const ox = await runWide([await W.refresh(big.pfl), await W.refresh(lp.pfl), V.twm(CP, big.h, C.tradeWithMatcher(P, { dex: W.dex, takerPortfolio: big.pfl, taker: big.pda, makerPortfolio: lp.pfl, matcherProgram: PROP, matcherCtx: mm!.ctx, orders }))], [bob]);
    const flat = await W.portfolio(big.pfl); check("L3.exit-of-every-leg-in-one-call", ox.ok && flat.legs.every((l) => l.side === 0), `${orders.filter((o) => o.qty > 0n).length} legs, ${passed.length} markets: ${say(ox)}; value before ${v0.value}, money after ${flat.capital + flat.totalLockedMm}`); }

  // ---------------------------------------------------------------- K: Close
  { const z = await openPos(alice, 10n * USD), cl = () => V.close(CP, z.h, { portfolio: z.pfl, nftMint: z.nft });
    await refused("K0.not-empty", [cl()], [alice], 119, "Close with money inside");
    await fundPos(z.pfl, 1n); await refused("AT1a.a-strangers-deposit", [await wd(z, 10n * USD, aliceTok), cl()], [alice], 119, "Close after a stranger's deposit of 1 unit");
    await send([SystemProgram.transfer({ fromPubkey: payer.publicKey, toPubkey: z.pda, lamports: 1_234_567 })]);
    const l0 = await lamports(alice.publicKey), back = (await lamports(z.pfl)) + (await lamports(z.rec)) + (await lamports(z.tok)) + (await lamports(z.pda));
    { const bad = cl(); bad.keys[8] = { ...bad.keys[8], pubkey: RELAY }; await refused("K4.system-program", [await wd(z, 10n * USD + 1n, aliceTok), bad], [alice], "IncorrectProgramId", "another program instead of the System program"); }
    { const bad = V.close(CP, z.h, { portfolio: p1.pfl, nftMint: z.nft }); await refused("K4b.other-portfolio", [bad], [alice], E.pflMismatch, "Close of another portfolio"); }
    await lands("K5.close", [await wd(z, 10n * USD + 1n, aliceTok), cl()], [alice], "withdraw everything and close");
    const gone = await Promise.all([z.pfl, z.rec, z.tok, z.pda].map((k) => conn.getAccountInfo(k, "confirmed"))); check("K5a.accounts-gone", gone.every((x) => x === null), "portfolio, record, NFT account and pda hold nothing");
    check("K6.rent-to-the-holder", (await lamports(alice.publicKey)) - l0 === back, `the holder got ${(await lamports(alice.publicKey)) - l0} of ${back} lamports (portfolio, record, NFT account, and what somebody sent to the pda)`);
    check("K7.nft-burned", (await data(z.nft)).readBigUInt64LE(36) === 0n, "supply 0");
    const y = await openPos(alice), re = [V.close(CP, y.h, { portfolio: y.pfl, nftMint: y.nft }), SystemProgram.transfer({ fromPubkey: alice.publicKey, toPubkey: y.rec, lamports: rent(V.CUSTODY_REC_SIZE) }), V.setMatcher(CP, y.h, { portfolio: y.pfl })];
    const o = await run(re, [alice]); check("K8.closed-record-stays-dead", !o.ok && o.ix === 2, `the record is funded again in the same transaction and used: ${say(o)}`); }
  await books("Z.books");
  void eveTok; K.finish("custody-rw");
}
let mm: { lp: Trader; ctx: PublicKey } | undefined, ctxKey = PublicKey.default;
const twmIx = async (p: Pos, h: V.Holder) => V.twm(CP, h, C.tradeWithMatcher(P, { dex: W.dex, takerPortfolio: p.pfl, taker: p.pda, makerPortfolio: mm!.lp.pfl, matcherProgram: PROP, matcherCtx: ctxKey, orders: await W.orders([p.pfl, mm!.lp.pfl], []).then((o) => o.map((x) => ({ market: x.market, qty: 0n }))) }));
main().catch((e) => { console.error(e); K.finish("custody-rw (stopped)"); });
