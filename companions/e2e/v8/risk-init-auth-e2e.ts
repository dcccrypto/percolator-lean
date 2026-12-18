/**
 * M4b e2e (RC v8c, InitRisk authority): "who may InitRisk a market" on Toly's Core a653dcf (local surfpool simnet; e2e/v8/e2e-risk-v8.sh).
 * Rule under test (docs/risk-spec-2.11.md "InitRisk authority", RiskController.lean `initAuthOk`): the payer must control the market's
 * immutable rewardRecipient, either DIRECTLY (payer == rewardRecipient: a wallet-fee market) or through a record (8th account) owned by
 * the program whose PDA ["lspl", record, record.splitBump] IS the rewardRecipient, with magic "PLMR" @0, size 272, market @40 == the
 * market and creator @72 == the payer. A stranger gets RErr.notAuthority 1039. Records are made with the surfnet_setAccount cheatcode
 * (an arbitrary program P' that is not the Launcher: the RC pins no Launcher id), so every branch of the rule is reachable here; the
 * genuine Launcher flow (T1/T2/T4) is e2e/launcher-rc-init-e2e.ts (e2e/e2e-launcher-rc.sh).
 *   W*  wallet-recipient markets (mode B)       T6, T5 (no record), T7 (second InitRisk by the creator)
 *   M*  record-vouched markets (mode A)         T1-like (stranger with the creator's record), T2 (record of another market),
 *       T3 (forged record: right market + creator, wrong PDA), magic / size / bump variants, the honest creator
 *   Z   zero recipient: no authority exists, every payer refused
 *   CL  client: pickCanonicalCfg over the cfgs the run created
 * Every row that expects 1039 is RED on the pre-M4b ELF dddc00ba (InitRisk is accepted: "LANDED").
 * Env: SOLANA_RPC_URL, V2_MANIFEST, RISK_ID, RISK_SO, EXPECT_RISK_SHA, OUT_JSON, HOME.
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { ComputeBudgetProgram, Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { deriveDexVault, createMarket, marketParamsProblem } from "../../../work/percolator-cli-local/src/lean/instructions.js";
import { parseDex } from "../../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE } from "../../../work/percolator-cli-local/src/lean/constants.js";
import * as rc from "../../client/risk.js";
import { RERR, RC_CFG_SIZE, MREC, deriveRcPda, parseRiskCfg, pickCanonicalCfg, Dials } from "../../client/risk.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const RP = new PublicKey(process.env.RISK_ID!);
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));

type Row = { id: string; ok: boolean | null; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  return sendAndConfirmTransaction(conn, new Transaction().add(ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 }), ...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
}
const errText = (e: any) => `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`;
const errCode = (e: any) => { const m = /custom program error: 0x([0-9a-f]+)/i.exec(errText(e)); return m ? parseInt(m[1], 16) : null; };
async function expectFail(id: string, ixs: TransactionInstruction[], signers: Keypair[], code: number, why: string) {
  try { await send(ixs, signers); check(id, false, `${why}: LANDED, expected error ${code}`); }
  catch (e: any) { const got = errCode(e); check(id, got === code, `${why}: refused with ${got ?? "non-custom error: " + errText(e).slice(0, 160)} (want ${code})`); }
}
async function expectLand(id: string, ixs: TransactionInstruction[], signers: Keypair[], why: string) {
  try { await send(ixs, signers); check(id, true, `${why}: landed`); return true; }
  catch (e: any) { check(id, false, `${why}: REFUSED ${errCode(e) ?? ""} ${errText(e).replace(/\s+/g, " ").slice(0, 200)}`); return false; }
}
/** refusal by the runtime/program signer check (no custom code): the log carries "missing required signature" */
async function expectNoSig(id: string, ixs: TransactionInstruction[], signers: Keypair[], why: string) {
  try { await send(ixs, signers); check(id, false, `${why}: LANDED, expected a missing-signature refusal`); }
  catch (e: any) { const t = errText(e); check(id, /missing required signature/i.test(t), `${why}: refused with ${errCode(e) ?? "non-custom"} ${t.replace(/\s+/g, " ").slice(0, 140)} (want missing required signature)`); }
}
async function newAcct(owner: PublicKey, size: number) {
  const k = Keypair.generate();
  return { kp: k, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: k.publicKey, lamports: await conn.getMinimumBalanceForRentExemption(size), space: size, programId: owner }) };
}
/** an arbitrary data account (surfpool cheatcode), as in e2e/launcher-e2e.ts setRawAccount */
async function setRawAccount(key: PublicKey, owner: PublicKey, data: Buffer, lamports = 10_000_000) {
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
    params: [key.toBase58(), { lamports, data: data.toString("hex"), owner: owner.toBase58(), executable: false }] }) });
  const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`);
}
/** a MarketRecord-shaped account: magic "PLMR" @0, splitBump @4, market @40, creator @72 (Launcher RecOff); `o` breaks one field */
function recBytes(a: { market: PublicKey; creator: PublicKey; bump: number }, o: { size?: number; magic?: number } = {}) {
  const b = Buffer.alloc(o.size ?? MREC.size); b.writeUInt32LE(o.magic ?? MREC.magic, 0); b.writeUInt8(a.bump, MREC.splitBump);
  a.market.toBuffer().copy(b, MREC.market); a.creator.toBuffer().copy(b, MREC.creator); return b;
}

async function main() {
  console.log(`risk init-auth e2e: RPC ${RPC} core ${P.toBase58()} dex ${DEX.toBase58()} risk ${RP.toBase58()}`);
  {
    const rpa = await acct(RP); const rpd = await acct(new PublicKey(rpa.subarray(4, 36))); const local = fs.readFileSync(process.env.RISK_SO!);
    const rsha = crypto.createHash("sha256").update(rpd.subarray(45, 45 + local.length)).digest("hex"); const wantR = process.env.EXPECT_RISK_SHA ?? "";
    check("C0.risk-hash", wantR.length === 64 && rsha === wantR, `on-chain RiskController sha256 ${rsha} ${rsha === wantR ? "==" : "!="} pinned ${wantR.slice(0, 16)}… (${local.length} B)`);
  }
  const [riskAuth, lpAuth, riskKey, oracle, creatorW, stranger, creator2] = Array.from({ length: 7 }, () => Keypair.generate());
  const FAKE_PROG = Keypair.generate().publicKey; // P': a program that is not the Launcher and is not deployed (records are cheatcode accounts)
  const params = { initPrice: 100_000_000n, imBps: 500n, mmBps: 250n, liqFeeBps: 25n, tradeFeeBps: 10n, maxMoveBps: 20n, maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1_000_000n, rewardRecipient: funder.publicKey };
  const mkMarket = async (o: Partial<typeof params> = {}) => { const pr = { ...params, ...o }; const pb = marketParamsProblem(pr as any); if (pb) throw new Error(`market params: ${pb}`);
    const m = await newAcct(P, MARKET_SIZE); await send([m.ix, createMarket(P, { dex: DEX, market: m.kp.publicKey, mint: MINT, oracleAuth: oracle.publicKey, params: pr })], [m.kp]); return m.kp.publicKey; };
  const dials: Dials = { lambdaBps: 10_000n, kinkBps: 5_000n, utilMaxBps: 200n, spreadBps: 20n, lLaunch: 200n,
    thr: [5_000_000_000n, 20_000_000_000n, 100_000_000_000n], lev: [500n, 1000n, 2000n], epochSlots: 12n, minAgeSlots: 0n,
    reportTtl: 216_000n, nFloorAtoms: 200_000_000n, venueMode: 0, attMaxTier: 1, riskAuth: riskAuth.publicKey, lpAuth: lpAuth.publicKey, riskKey: riskKey.publicKey };
  /** one InitRisk transaction (fresh cfg keypair + LP portfolio), payer = `payer`, optional 8th account */
  const mkInit = async (market: PublicKey, payer: Keypair, rec?: PublicKey) => {
    const cfg = await newAcct(RP, RC_CFG_SIZE), lp = await newAcct(P, PORTFOLIO_SIZE); const [pda, bump] = deriveRcPda(RP, cfg.kp.publicKey);
    const ix = rc.initRisk(RP, { cfg: cfg.kp.publicKey, payer: payer.publicKey, percolator: P, dex: DEX, market, lpPortfolio: lp.kp.publicKey, rcPda: pda, bump, dials, launcherRecord: rec });
    return { cfg: cfg.kp.publicKey, ixs: [cfg.ix, lp.ix, ix], signers: [cfg.kp, lp.kp, payer] };
  };
  /** v8c review note (RiskController.lean `require isSigner payer`): the attacker names the victim's key in the payer slot but does NOT have the victim sign.
   *  Only the funder (tx fee payer), the cfg and the LP portfolio sign. Without the signer check the recipient rule alone would pass. */
  const mkInitUnsigned = async (market: PublicKey, victim: PublicKey, rec?: PublicKey) => {
    const cfg = await newAcct(RP, RC_CFG_SIZE), lp = await newAcct(P, PORTFOLIO_SIZE); const [pda, bump] = deriveRcPda(RP, cfg.kp.publicKey);
    const ix = rc.initRisk(RP, { cfg: cfg.kp.publicKey, payer: victim, percolator: P, dex: DEX, market, lpPortfolio: lp.kp.publicKey, rcPda: pda, bump, dials, launcherRecord: rec });
    ix.keys[1].isSigner = false; // payer slot (index 1): not a signer
    return { cfg: cfg.kp.publicKey, ixs: [cfg.ix, lp.ix, ix], signers: [cfg.kp, lp.kp] };
  };
  const made: { cfg: PublicKey; market: PublicKey }[] = [];
  const refuse = async (id: string, market: PublicKey, payer: Keypair, rec: PublicKey | undefined, why: string, code: number = RERR.notAuthority) => { const t = await mkInit(market, payer, rec); await expectFail(id, t.ixs, t.signers, code, why); };
  const land = async (id: string, market: PublicKey, payer: Keypair, rec: PublicKey | undefined, why: string) => { const t = await mkInit(market, payer, rec);
    const ok = await expectLand(id, t.ixs, t.signers, why); if (ok) made.push({ cfg: t.cfg, market }); return ok ? t.cfg : null; };

  // ---------------- W: wallet-recipient markets (mode B)
  const MA = await mkMarket({ rewardRecipient: creatorW.publicKey }), MF = await mkMarket();
  await refuse("W1.stranger-refused", MA, stranger, undefined, "a stranger InitRisks a market whose fee recipient is another wallet (T6)");
  await refuse("W2.funder-not-recipient-refused", MA, funder, undefined, "the funder (not the recipient) with no record (T5)");
  await refuse("W3.junk-eighth-account-refused", MA, stranger, MF, "a stranger passes another Core market account as an 8th account (not a record: 464 B)");
  await refuse("W3b.duplicate-eighth-account-refused", MA, stranger, DEX, "a stranger passes the dex again as an 8th account: a duplicate account is refused (109)", 109);
  { const cfg = await land("W4.recipient-lands", MA, creatorW, undefined, "the recipient wallet InitRisks its own market (T6)");
    if (cfg) { const c = parseRiskCfg(await acct(cfg)); check("W4b.cfg-bound", c.market.equals(MA) && c.percolator.equals(P) && c.dex.equals(DEX) && c.lpAuth.equals(lpAuth.publicKey), `cfg market ${c.market.toBase58().slice(0, 8)}… == MA, lpAuth as given`); } }
  await land("W5.funder-recipient-lands", MF, funder, undefined, "payer == rewardRecipient (the harness path of every other suite)");
  await land("W6.recipient-ignores-eighth", MA, creatorW, DEX, "recipient payer with a junk 8th account: the recipient rule decides, the 8th is not read (T7: a second cfg by the creator)");
  { const t = await mkInitUnsigned(MA, creatorW.publicKey, undefined); await expectNoSig("W7.recipient-key-unsigned-refused", t.ixs, t.signers, "the recipient's key in the payer slot WITHOUT its signature (drop-isSigner-payer mutant lands this)"); }
  // ---------------- Z: no recipient
  const MZ = await mkMarket({ tradeFeeBps: 0n, rewardRecipient: PublicKey.default });
  await refuse("Z1.zero-recipient-stranger", MZ, stranger, undefined, "zero-fee market with a zero rewardRecipient: no authority exists");
  await refuse("Z2.zero-recipient-funder", MZ, funder, undefined, "same, payer = funder");

  // ---------------- M: record-vouched markets (mode A). P' owns the records and the markets' fee-recipient PDAs.
  const mkRecMarket = async (creator: PublicKey) => {
    const rec = Keypair.generate().publicKey; const [split, bump] = PublicKey.findProgramAddressSync([MREC.splitSeed, rec.toBuffer()], FAKE_PROG);
    const mkt = await mkMarket({ rewardRecipient: split }); await setRawAccount(rec, FAKE_PROG, recBytes({ market: mkt, creator, bump })); return { rec, mkt, split, bump };
  };
  const R1 = await mkRecMarket(creatorW.publicKey), R2 = await mkRecMarket(creator2.publicKey);
  await refuse("M1.stranger-with-creators-record", R1.mkt, stranger, R1.rec, "a stranger passes the creator's genuine record: record.creator != payer (T1)");
  await refuse("M2.no-record", R1.mkt, creatorW, undefined, "the creator signs but passes no record: the market's recipient is a PDA, not the payer (T5)");
  await refuse("M3.record-of-another-market", R2.mkt, creator2, R1.rec, "creator2 passes creator W's record for ITS market: record.market != market (T2)");
  await refuse("M4.record-of-other-market-same-creator", R1.mkt, creatorW, R2.rec, "creator W passes creator2's record against W's own market: record.market != market");
  // the record vouches for ITS market only: a second market that shares the record's split-PDA recipient is not vouched for
  { const rec = Keypair.generate().publicKey, [split, bump] = PublicKey.findProgramAddressSync([MREC.splitSeed, rec.toBuffer()], FAKE_PROG);
    const own = await mkMarket({ rewardRecipient: split }), twin = await mkMarket({ rewardRecipient: split }); await setRawAccount(rec, FAKE_PROG, recBytes({ market: own, creator: creatorW.publicKey, bump }));
    await refuse("M13.record-of-twin-market", twin, creatorW, rec, "the record's creator passes it for a second market with the same recipient PDA: record.market != market");
    await land("M13b.record-own-market-lands", own, creatorW, rec, "the same record for the market it names: lands"); }
  // T3: forged record. Right market, right creator (= the stranger), but the market's recipient is not the record's PDA under its owner.
  { const rec = Keypair.generate().publicKey, [, bump] = PublicKey.findProgramAddressSync([MREC.splitSeed, rec.toBuffer()], FAKE_PROG);
    await setRawAccount(rec, FAKE_PROG, recBytes({ market: R1.mkt, creator: stranger.publicKey, bump }));
    await refuse("M5.forged-record-wrong-pda", R1.mkt, stranger, rec, "T3: a stranger's own program writes a record naming the victim market and the stranger; PDA(owner, lspl, record) != the market's recipient"); }
  { const rec = Keypair.generate().publicKey, [, bump] = PublicKey.findProgramAddressSync([MREC.splitSeed, rec.toBuffer()], FAKE_PROG);
    await setRawAccount(rec, SystemProgram.programId, recBytes({ market: R1.mkt, creator: stranger.publicKey, bump }));
    await refuse("M5b.forged-record-system-owned", R1.mkt, stranger, rec, "T3: the same bytes in a system-owned account"); }
  // each broken field of an otherwise honest record (market recipient = the record's PDA under P', creator = payer)
  for (const [id, o, why] of [["M6.bad-magic", { magic: 0x524d4c51 }, "magic != PLMR"], ["M7.short-record", { size: MREC.size - 1 }, "271 B record"], ["M8.long-record", { size: MREC.size + 1 }, "273 B record"]] as [string, { size?: number; magic?: number }, string][]) {
    const rec = Keypair.generate().publicKey, [split, bump] = PublicKey.findProgramAddressSync([MREC.splitSeed, rec.toBuffer()], FAKE_PROG);
    const mkt = await mkMarket({ rewardRecipient: split }); await setRawAccount(rec, FAKE_PROG, recBytes({ market: mkt, creator: creatorW.publicKey, bump }, o));
    await refuse(id, mkt, creatorW, rec, `honest record with ${why}`); }
  { const rec = Keypair.generate().publicKey, [split, bump] = PublicKey.findProgramAddressSync([MREC.splitSeed, rec.toBuffer()], FAKE_PROG);
    const mkt = await mkMarket({ rewardRecipient: split }); await setRawAccount(rec, FAKE_PROG, recBytes({ market: mkt, creator: creatorW.publicKey, bump: bump === 255 ? 254 : bump + 1 }));
    await refuse("M9.wrong-split-bump", mkt, creatorW, rec, "record.splitBump != the PDA's bump: the recipient is not reproduced"); }
  { const t = await mkInitUnsigned(R1.mkt, creatorW.publicKey, R1.rec); await expectNoSig("M14.creator-key-unsigned-refused", t.ixs, t.signers, "the creator's key in the payer slot with the creator's genuine record, WITHOUT the creator's signature"); }
  await land("M10.creator-lands", R1.mkt, creatorW, R1.rec, "the record's creator InitRisks the record-vouched market (T4: the honest flow)");
  await land("M11.creator2-lands", R2.mkt, creator2, R2.rec, "a second creator on a second record-vouched market");
  await land("M12.creator-second-cfg", R1.mkt, creatorW, R1.rec, "the creator InitRisks again (T7: allowed, the RC does not enforce one cfg per market)");

  // ---------------- CL: the client's canonical-cfg rule over what this run created
  const pins = (m: PublicKey) => ({ rcProgram: RP, percolator: P, dex: DEX, market: m });
  const cands = async (m: PublicKey) => Promise.all(made.filter((x) => x.market.equals(m)).map(async (x) => { const i = await conn.getAccountInfo(x.cfg, "confirmed"); return { key: x.cfg, owner: i!.owner, data: i!.data as Buffer }; }));
  { const one = await cands(R2.mkt); let ok = false, why = ""; try { const p = pickCanonicalCfg(one, pins(R2.mkt)); ok = p.key.equals(one[0].key); } catch (e: any) { why = e.message; }
    check("CL1.single-cfg-canonical", ok, `one creator cfg for ${R2.mkt.toBase58().slice(0, 8)}…: ${ok ? "picked" : "refused " + why}`); }
  { const two = await cands(R1.mkt); let msg = ""; try { pickCanonicalCfg(two, pins(R1.mkt)); } catch (e: any) { msg = e.message; }
    check("CL2.two-cfgs-ambiguous", two.length === 2 && /ambiguous/.test(msg), `${two.length} cfgs for ${R1.mkt.toBase58().slice(0, 8)}…: ${msg.slice(0, 80) || "NOT refused"}`); }
  { const one = await cands(R2.mkt); let msg = ""; try { pickCanonicalCfg(one, { ...pins(R2.mkt), rcProgram: Keypair.generate().publicKey }); } catch (e: any) { msg = e.message; }
    check("CL3.other-rc-program-not-canonical", /no RiskCfg owned by the pinned RC/.test(msg), `cfg under the pinned id picked only under that id: ${msg.slice(0, 80) || "NOT refused"}`); }

  const d = parseDex(await acct(DEX)); const spl = d.totalCapital + d.totalInsurance + d.totalResidual + d.totalRewards + d.totalBuffer;
  check("Z.conservation-end", spl === d.vaultBalance, `C+I+R+F+B ${spl} == V ${d.vaultBalance}`);
  const bad = rows.filter((r) => r.ok === false);
  console.log(`\nRISK INIT-AUTH E2E: ${rows.filter((r) => r.ok === true).length} ok / ${bad.length} failed`);
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ rows }, null, 1));
  process.exit(bad.length ? 1 : 0);
}
main().catch((e) => { console.error(e); process.exit(2); });
