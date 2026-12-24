/**
 * BufferTranche on the rewritten Core and InsuranceModule, with real launcher markets (launcher.so, feed_relay.so): who may act, who bears a loss, what an exit
 * pays, and what a stranger can do to the tranche's one InsuranceModule receipt. Losses of topics L and Z come from real liquidations.
 * Run: e2e/run-rw.sh btranche-rw-e2e.ts (CORE_ELFS, ELFS, CORE2, LAUNCH_CLIENT; BT_ELF replaces the tranche program for mutant runs). Local simnet only.
 * Topics: P pins, I init, G funded records (#392), D deposits, S settle and gains, E exits, J junior release, A wrong accounts, X strangers, L losses, F final market, R random run.
 */
import { Keypair, PublicKey, SystemProgram, TransactionInstruction } from "@solana/web3.js";
import { createTransferInstruction } from "@solana/spl-token";
import * as K from "./rw-kit.js";
import { C, balance, check, conn, data, fresh, lands, payer, refused, run, say, send, tokenAccount, wallet } from "./rw-kit.js";
import { BT, FR, LaunchWorld, PARAMS, Tranche, type Launch } from "./rw-launch.js";

const E = BT.BERR, U = 1_000_000n, DEAD = 1_000n;
const NO_LAMPORTS = "AccountNotRentExempt", NO_SIG = "MissingRequiredSignature", BAD_IX = "InvalidInstructionData", USED = "AccountAlreadyInitialized", OWNER = "IllegalOwner";
const ALIAS = 109, BAD_STATUS = 101, CORE_OWNER = 111;
let X: LaunchWorld, creator: Keypair, alice: Keypair, bob: Keypair, eve: Keypair;
const topics = (process.env.TOPICS ?? "").split(",").filter(Boolean), on = (t: string) => topics.length === 0 || topics.includes(t);
const eq = (id: string, got: bigint, want: bigint, what: string) => check(id, got === want, `${what}: ${got} (want ${want})`);
const near = (id: string, got: bigint, want: bigint, tol: bigint, what: string) => check(id, got <= want && want - got <= tol, `${what}: ${got} (want ${want}, at most ${tol} less)`);
/** the instruction with one account replaced, or with other flags */
const swap = (ix: TransactionInstruction, at: number, k: PublicKey, o: { signer?: boolean; writable?: boolean } = {}) =>
  new TransactionInstruction({ programId: ix.programId, data: ix.data, keys: ix.keys.map((a, i) => (i === at ? { pubkey: k, isSigner: o.signer ?? a.isSigner, isWritable: o.writable ?? a.isWritable } : a)) });
/** run `f` while one account has other bytes, then put the old ones back */
async function edited(k: PublicKey, change: (b: Buffer) => void, f: () => Promise<unknown>, o: { owner?: PublicKey; lamports?: number; size?: number } = {}) {
  const a = (await conn.getAccountInfo(k, "confirmed"))!, b = o.size === undefined ? Buffer.from(a.data) : Buffer.from(a.data).subarray(0, o.size); change(b);
  await K.setAccount(k, { data: b, owner: o.owner ?? a.owner, lamports: o.lamports ?? a.lamports });
  try { await f(); } finally { await K.setAccount(k, { data: Buffer.from(a.data), owner: a.owner, lamports: a.lamports }); }
}
const traderKeys: PublicKey[] = [];
async function books(id: string) { const b = await X.W.books(traderKeys); check(id, b.vault === b.sum, `vault ${b.vault} = everything booked ${b.sum}`); }
/** the ledger adds up to the live value, and the shares of the class to those of the receipts and the 1000 dead ones */
async function sound(id: string, t: Tranche) {
  const s = await t.state(); let sum = 0n; for (const r of t.receipts) sum += (await t.rec(r.key)).shares;
  check(id, s.c.sv + s.c.jv === s.V && (s.c.seniorShares === 0n ? sum === 0n : s.c.seniorShares === sum + DEAD), `sv ${s.c.sv} + jv ${s.c.jv} = live value ${s.V}; shares ${s.c.seniorShares} = receipts ${sum} + 1000`);
}
const dest = (who: PublicKey) => tokenAccount(X.W.mint, who);
const donate = (l: Launch, amount: bigint) => X.W.addBuffer(l.market.publicKey, amount);
const sync = (t: Tranche) => send([BT.sync(t.e)]);
/** request, wait, complete; returns what arrived */
async function exit(t: Tranche, rec: PublicKey, who: Keypair, shares: bigint) {
  await send([t.request(rec, who, shares)], [who]); await K.goTo((await t.rec(rec)).unlock); const to = await dest(who.publicKey); await send([t.complete(rec, who, to)], [who]); return balance(to);
}

// ---------------------------------------------------------------- P: the pins, once, by the upgrade authority
async function pins() {
  const init = (o: Partial<Parameters<typeof BT.initPins>[1]> = {}) => BT.initPins(X.bt, { authority: payer.publicKey, percProg: X.core, imProg: X.im, launcherProg: X.launcher, ...o });
  const [pda, bump] = BT.derivePinsPda(X.bt);
  await refused("P1.only-the-upgrade-authority", [init({ authority: eve.publicKey })], [eve], E.notUpgradeAuth, "InitPins by a stranger");
  await refused("P2.other-programs-data", [init({ programData: BT.programDataOf(X.core) })], [], E.notUpgradeAuth, "with the program data of Core");
  await refused("P3.other-address", [init({ pins: Keypair.generate().publicKey })], [], E.badPins, "at another address");
  await refused("P4.other-bump", [init({ bump: bump - 1 })], [], E.badPins, "with another bump");
  await refused("P5.not-a-program", [init({ launcherProg: Keypair.generate().publicKey })], [], E.progMismatch, "a launcher that is no program");
  await refused("P6.authority-must-sign", [swap(init(), 1, eve.publicKey, { signer: false })], [], NO_SIG, "the authority does not sign");
  // somebody sent lamports to the address before: it still works
  await send([SystemProgram.transfer({ fromPubkey: payer.publicKey, toPubkey: pda, lamports: 1_000_000 })]);
  await lands("P7.init-with-lamports-there", [init()], [], "InitPins at an address that already holds lamports");
  const p = BT.parsePins(await data(pda)); check("P8.contents", p.percProg.equals(X.core) && p.imProg.equals(X.im) && p.launcherProg.equals(X.launcher) && p.bump === bump, "the pins name the three programs");
  await refused("P9.only-once", [init({ percProg: X.adapter })], [], USED, "a second InitPins");
}

// ---------------------------------------------------------------- I, G: what InitTranche accepts
async function init() {
  const l = await X.launch(creator);
  const tryInit = async (id: string, code: number | string, why: string, o: any = {}, change?: (ix: TransactionInstruction) => TransactionInstruction, signers?: Keypair[]) => {
    const p = await Tranche.parts(X, l, o), ix = change ? change(p.ix) : p.ix; await send(p.create, p.signers.filter((k) => !k.publicKey.equals(creator.publicKey))); await refused(id, [ix], signers ?? p.signers, code, why); };
  await tryInit("I1.not-verified", E.badRecord, "a record that the launcher has not verified");
  await X.activate(l);
  const prm = (o: Partial<BT.TrParams>) => ({ params: { ...PARAMS, ...o } });
  for (const [id, o, why] of [["I2a", { juniorMinBps: 999n }, "a cushion under 10%"], ["I2b", { juniorMinBps: 10_001n }, "a cushion over 100%"], ["I2c", { seniorGainBps: 10_001n }, "a gain part over 100%"], ["I2d", { exitDelay: 19n, exitWindow: 1n }, "an exit delay under 20 slots"],
    ["I2e", { exitWindow: 21n }, "a window over a quarter of the delay"], ["I2f", { exitWindow: 0n }, "no window"], ["I2g", { exitMode: 1n }, "the strict mode of v4"], ["I2h", { minDeposit: 0n }, "no least deposit"]] as const)
    await tryInit(`${id}.params`, E.badParams, why, prm(o));
  {
    const p = await Tranche.parts(X, l, { juniorOwner: eve.publicKey }); await send(p.create, p.signers.slice(0, 2));
    await refused("I3.not-the-creator", [p.ix], [p.signers[0], p.signers[1], eve], E.notJuniorOwner, "a stranger as junior owner");
    const q = await Tranche.parts(X, l); await send(q.create, q.signers.slice(0, 2));
    await refused("I4.creator-signs", [swap(q.ix, 9, creator.publicKey, { signer: false })], q.signers.slice(0, 2), NO_SIG, "the creator does not sign");
    await refused("I5.cfg-signs", [swap(q.ix, 0, q.a.cfg, { signer: false })], q.signers.slice(1), NO_SIG, "the new cfg does not sign");
    await refused("I6.receipt-signs", [swap(q.ix, 11, q.a.imReceipt, { signer: false })], [q.signers[0], creator], NO_SIG, "the new InsuranceModule receipt does not sign");
  }
  // programs that are not the pinned ones
  await tryInit("I7a.other-core", E.progMismatch, "another program as Core", { percProg: X.adapter });
  await tryInit("I7b.other-im", E.progMismatch, "another program as InsuranceModule", { imProg: X.adapter });
  await tryInit("I7c.other-launcher", E.progMismatch, "another program as launcher", { launcherProg: X.adapter });
  await tryInit("I7d.other-pins", E.badPins, "a copy of the pins at another address", { pins: await (async () => { const k = Keypair.generate().publicKey; await K.setAccount(k, { data: await data(BT.derivePinsPda(X.bt)[0]), owner: X.adapter }); return k; })() });
  // staging
  const pdaTok = async (ix: InitP, o: any) => { const k = Keypair.generate().publicKey, b = Buffer.from(await data(ix.t.staging)); o(b); await K.setAccount(k, { data: b, owner: (await conn.getAccountInfo(ix.t.staging))!.owner }); return k; };
  type InitP = Awaited<ReturnType<typeof Tranche.parts>>;
  for (const [id, change, why] of [["I8a", (b: Buffer) => eve.publicKey.toBuffer().copy(b, 32), "staging of another owner"], ["I8b", (b: Buffer) => { b[64] = 1; }, "staging that holds money"], ["I8c", (b: Buffer) => { b[72] = 1; eve.publicKey.toBuffer().copy(b, 76); }, "staging with a delegate"],
    ["I8d", (b: Buffer) => { b[129] = 1; eve.publicKey.toBuffer().copy(b, 133); }, "staging with a close authority"], ["I8e", (b: Buffer) => { b[108] = 2; }, "frozen staging"], ["I8f", (b: Buffer) => { X.core.toBuffer().copy(b, 0); }, "staging of another mint"]] as const) {
    const p = await Tranche.parts(X, l); const k = await pdaTok(p, change); await send(p.create, p.signers.slice(0, 2)); await refused(`${id}.staging`, [swap(p.ix, 10, k)], p.signers, E.badStaging, why);
  }
  await tryInit("I9.other-pda", E.badPda, "another tranche address", {}, (ix) => swap(ix, 12, Keypair.generate().publicKey));
  await tryInit("I10.count", BAD_IX, "one account more", {}, (ix) => new TransactionInstruction({ ...ix, keys: [...ix.keys, { pubkey: eve.publicKey, isSigner: false, isWritable: false }] }));
  await tryInit("I11.length", BAD_IX, "one byte more", {}, (ix) => new TransactionInstruction({ ...ix, data: Buffer.concat([ix.data, Buffer.alloc(1)]) }));
  // the pool: only the market's buffer pool without waiting times
  await refused("I12.pool-with-delay-cannot-exist", [X.poolIx(l, 0n, 50n)], [], 506, "the InsuranceModule makes no second buffer pool for the market");
  const im = (o: (b: Buffer) => void, id: string, why: string) => edited(l.pool, o, () => tryInit(id, E.badPool, why));
  await im((b) => { b[5] = 0; }, "I13a.pool-kind", "a pool of the insurance kind");
  await im((b) => b.writeBigUInt64LE(1n, 8), "I13b.pool-cooldown", "a pool with a cooldown");
  await im((b) => b.writeBigUInt64LE(1n, 152), "I13c.pool-delay", "a pool with a delay");
  await im((b) => b.writeBigUInt64LE(b.readBigUInt64LE(160) + 1n, 160), "I13d.pool-market-number", "a pool of another market number");
  await im((b) => eve.publicKey.toBuffer().copy(b, 88), "I13e.pool-market", "a pool of another market");
  await edited(l.market.publicKey, (b) => eve.publicKey.toBuffer().copy(b, C.MktOff.bufferAuth), () => tryInit("I13f.market-names-another-key", E.badPool, "a market whose buffer key is not the pool"));
  { const k = Keypair.generate().publicKey; await K.setAccount(k, { data: await data(l.pool), owner: X.im }); await edited(l.market.publicKey, (b) => k.toBuffer().copy(b, C.MktOff.bufferAuth), () => tryInit("I13g.pool-at-another-address", E.badPool, "a pool that is not at the canonical address", { pool: k })); }
  // the launch record
  const rec = (id: string, o: (b: Buffer) => void, why: string) => edited(l.record.publicKey, o, () => tryInit(id, E.badRecord, why));
  await rec("I14a.record-byte5", (b) => { b[5] = 0; }, "byte 5 of the record is 0");
  await rec("I14b.record-class-0", (b) => { b[6] = 0; }, "a record of an OracleAdapter market");
  await rec("I14c.record-market-number", (b) => b.writeBigUInt64LE(b.readBigUInt64LE(104) + 1n, 104), "the record is of another market number (a market made again at this address)");
  await rec("I14d.record-market", (b) => eve.publicKey.toBuffer().copy(b, 40), "the record is of another market");
  await rec("I14e.record-relay", (b) => eve.publicKey.toBuffer().copy(b, 176), "the record names another relay");
  await edited(l.record.publicKey, () => {}, () => tryInit("I14f.record-of-another-program", E.badRecord, "a record of another program"), { owner: X.adapter });
  await edited(X.lcfg.publicKey, (b) => { b[4] = 10; }, () => tryInit("I15a.launcher-version", E.badRecord, "a launcher cfg of version 10"));
  await edited(X.lcfg.publicKey, () => {}, () => tryInit("I15b.launcher-cfg-owner", OWNER, "a launcher cfg of another program"), { owner: X.adapter });
  { const k = Keypair.generate().publicKey; await K.setAccount(k, { data: await data(X.lcfg.publicKey), owner: X.launcher }); await tryInit("I15c.other-launcher-cfg", E.badRecord, "a launcher cfg that the record does not name", { verify: { launcherCfg: k, oracleCfg: l.relay.publicKey, legs: [l.feed] } }); }
  await edited(l.market.publicKey, (b) => eve.publicKey.toBuffer().copy(b, C.MktOff.oracleAuth), () => tryInit("I16a.market-oracle", E.badRecord, "a market with another oracle key"));
  await edited(l.market.publicKey, (b) => { b[4] = 1; }, () => tryInit("I16b.market-winds-down", E.badRecord, "a market that winds down"));
  await edited(l.relay.publicKey, () => {}, () => tryInit("I17a.relay-owner", E.badRecord, "a relay cfg of another program"), { owner: X.adapter });
  await send([FR.setHalt(X.relayProg, { cfg: l.relay.publicKey, guardian: X.boss.publicKey, halt: true })], [X.boss]); await tryInit("I17b.relay-halted", E.badRecord, "a halted relay");
  await send([FR.setHalt(X.relayProg, { cfg: l.relay.publicKey, guardian: X.boss.publicKey, halt: false })], [X.boss]);
  await X.post(l, 100_000_000n, 61n); await tryInit("I17c.source-old", E.badRecord, "a source price of 61 seconds ago");
  await X.post(l, 103_000_000n); await tryInit("I17d.mark-far", E.badRecord, "a mark 3% away from the source");
  { const k = Keypair.generate().publicKey; await K.setAccount(k, { data: await data(l.feed), owner: X.pythOwner }); await tryInit("I17e.other-source", E.badRecord, "another source account", { verify: { launcherCfg: X.lcfg.publicKey, oracleCfg: l.relay.publicKey, legs: [k] } }); }
  await X.crank(l);
  // G: accounts without lamports vanish at the end of the transaction (#392)
  {
    // a new account that the same transaction only allocates and assigns has no lamports
    const bare = (k: PublicKey, size: number, owner: PublicKey) => [SystemProgram.allocate({ accountPubkey: k, space: size }), SystemProgram.assign({ accountPubkey: k, programId: owner })];
    const p = await Tranche.parts(X, l); await refused("G1.cfg", [...bare(p.a.cfg, BT.BT_CFG_SIZE, X.bt), p.create[1], p.ix], p.signers, NO_LAMPORTS, "a cfg without lamports");
    const q = await Tranche.parts(X, l); await refused("G2.receipt", [q.create[0], ...bare(q.a.imReceipt, C.MODULE_INS_RECEIPT_SIZE, X.im), q.ix], q.signers, NO_LAMPORTS, "an InsuranceModule receipt without lamports");
  }
  const good = await Tranche.parts(X, l);
  await lands("I18.init", [...good.create, good.ix], good.signers, "InitTranche on a verified market"); const t = good.t, c = (await t.state()).c;
  check("I19.contents", c.version === BT.BT_VERSION && c.juniorOwner.equals(creator.publicKey) && c.pool.equals(l.pool) && c.imReceipt.equals(t.im.publicKey) && c.record.equals(l.record.publicKey) && c.sv + c.jv + c.claim + c.jclaim + c.seniorShares === 0n && c.exitWindow === 20n, "the cfg holds the bound accounts and empty books");
  await refused("I20.once", [good.ix], good.signers, USED, "InitTranche again on the same cfg");
  // a deposit receipt that vanishes would take the staker's shares along
  await t.junior(40n * U);
  { const k = Keypair.generate(), d = await t.seniorParts(alice, 10n * U), ix = swap(d.ix, 1, k.publicKey, { signer: true });
    await refused("G3.senior-receipt", [SystemProgram.allocate({ accountPubkey: k.publicKey, space: BT.BT_REC_SIZE }), SystemProgram.assign({ accountPubkey: k.publicKey, programId: X.bt }), ix], [alice, k], NO_LAMPORTS, "a staker receipt without lamports"); }
}

// ---------------------------------------------------------------- D, S, E, A, X: money in, gains, money out
async function money() {
  const l = await X.launch(creator); await X.activate(l); const t = await Tranche.make(X, l); let s = await t.state();
  await refused("D1.junior-owner-only", [await t.juniorIx(40n * U, { owner: eve.publicKey })], t.sign(eve), E.notJuniorOwner, "a stranger as junior");
  { const d = await t.seniorParts(alice, 10n * U); await refused("D2.no-junior-no-senior", d.ixs, d.signers, E.ratioBreached, "a staker before the creator"); }
  await refused("D3.min-deposit", [await t.juniorIx(999n)], t.sign(creator), E.belowMin, "less than the least deposit");
  await t.junior(40n * U); s = await t.state();
  eq("D4a.junior", s.c.jv, 40n * U - DEAD, "the junior is credited with the deposit less the module's 1000 dead shares"); eq("D4b.jclaim", s.c.jclaim, s.c.jv, "and its claim");
  // the staker path of the client
  const ids = { percProg: X.core, imProg: X.im, launcherProg: X.launcher }, q = await BT.quoteStakerDeposit(conn, X.bt, t.cfg.publicKey, ids);
  check("D5a.client-verifies", q.problems.length === 0, `verifyTranche: ${q.problems.join("; ") || "no problem"}`);
  const other = await BT.verifyTranche(conn, X.bt, t.cfg.publicKey, { ...ids, launcherProg: X.adapter }); check("D5b.client-refuses-other-ids", other.length > 0, `with another launcher: ${other.join("; ")}`);
  await edited(l.market.publicKey, (b) => b.writeBigUInt64LE(b.readBigUInt64LE(8) + 1n, 8), async () => { const p = await BT.verifyTranche(conn, X.bt, t.cfg.publicKey, ids); check("D5c.client-sees-another-market-instance", p.length > 0, p.join("; ")); });
  const ra = fresh(X.bt, BT.BT_REC_SIZE), dep = BT.stakerDeposit(t.e, q, { receipt: ra.key, freshReceipt: true, owner: alice.publicKey, sourceToken: await tokenAccount(X.W.mint, alice.publicKey, 60n * U), amount: 60n * U });
  await lands("D6.staker-path", [ra.ix, dep.ix], [ra.kp, alice], "the deposit made by the client from its quote"); t.receipts.push({ key: ra.key, owner: alice });
  s = await t.state(); eq("D6b.sv", s.c.sv, 60n * U, "senior value"); eq("D6c.shares", (await t.rec(ra.key)).shares, 60n * U - DEAD, "Alice's shares, less the 1000 dead ones"); eq("D6d.quote", dep.mint.shares, 60n * U - DEAD, "shares of the quote");
  const rb = await t.senior(bob, 40n * U); eq("D7.bob", (await t.rec(rb)).shares, 40n * U, "Bob's shares at price 1");
  { const d = await t.seniorParts(eve, 100n * U); await refused("D8.cushion", d.ixs, d.signers, E.ratioBreached, "a deposit that leaves less than 20% junior"); }
  { const d = await t.seniorParts(eve, 1n * U, { minJunior: 40n * U }); await refused("D9.min-junior", d.ixs, d.signers, E.juniorBelowMin, "less junior than the staker asked for"); }
  { const d = await t.seniorParts(eve, 1n * U, { minShares: U + 1n }); await refused("D10.min-shares", d.ixs, d.signers, E.minSharesNotMet, "fewer shares than asked for"); }
  { const d = await t.seniorParts(eve, 1n * U); await refused("D11.short-data", [d.ixs[0], new TransactionInstruction({ ...d.ix, data: d.ix.data.subarray(0, 17) })], d.signers, BAD_IX, "the short form without minJunior"); }
  { const d = await t.seniorParts(eve, U, { receipt: rb }); await refused("D12.others-receipt", d.ixs, d.signers, E.notOwner, "a deposit into Bob's receipt by Eve"); }
  { const d = await t.seniorParts(bob, U, { receipt: rb }); await lands("D13.top-up", d.ixs, d.signers, "Bob adds to his own receipt"); eq("D13b.shares", (await t.rec(rb)).shares, 41n * U, "his shares"); }
  { const f = fresh(X.bt, BT.BT_REC_SIZE); await send([f.ix], [f.kp]); const d = await t.seniorParts(eve, U, { receipt: f.key }); await refused("D14.fresh-receipt-signs", d.ixs, d.signers, NO_SIG, "a new receipt that does not sign"); }
  await sound("D15.sound", t);

  // S: a gain (the buffer grows): stakers 40%, creator 60%; anybody may sync
  s = await t.state(); const before = s.c; await donate(l, 10n * U); await sync(t); s = await t.state(); const gain = s.V - before.sv - before.jv;
  eq("S1a.senior-gain", s.c.sv - before.sv, (gain * 4000n) / 10_000n, "40% of the gain to the stakers"); eq("S1b.junior-gain", s.c.jv - before.jv, gain - (gain * 4000n) / 10_000n, "the rest to the creator"); near("S1c.gain", gain, 10n * U, 100n, "the gain of the tranche");
  await sound("S2.sound", t);
  { const p = await t.seniorParts(eve, 1_001n); await refused("D16.price-guard", p.ixs, p.signers, E.priceGuard, "a deposit that would lose over 1 bp to rounding"); }

  // A: every account of the money ops, replaced
  { const d = await t.seniorParts(eve, U), names = ["cfg", "receipt", "owner", "source", "staging", "tranchePda", "imReceipt", "pool", "dex", "market", "mint", "vault", "token", "im", "core"];
    await send([d.ixs[0]], [d.signers.find((k) => k.publicKey.equals(d.receipt))!]);
    const l2 = await X.launch(creator); await X.activate(l2); const t2 = await Tranche.make(X, l2); await t2.junior(40n * U); const e2 = t2.e;
    const alt: [number, PublicKey, number | string][] = [[0, e2.cfg, E.pinMismatch], [4, e2.staging, E.pinMismatch], [5, t2.pda, E.badPda], [6, e2.imReceipt, E.pinMismatch], [7, e2.pool, E.pinMismatch], [8, X.lcfg.publicKey, E.pinMismatch], [9, e2.market, E.pinMismatch], [10, X.bt, E.pinMismatch], [13, X.adapter, E.progMismatch], [14, X.adapter, E.progMismatch]];
    for (const [at, k, code] of alt) await refused(`A1.${names[at]}`, [swap(d.ix, at, k)], d.signers, code, `DepositSenior with another ${names[at]}`);
    const to = await dest(alice.publicKey); await send([t.request(ra.key, alice, U)], [alice]); await K.goTo((await t.rec(ra.key)).unlock); const c = t.complete(ra.key, alice, to);
    for (const [at, k, code] of alt) { const o = await run([swap(c, at, k)], [alice]); check(`A2.${names[at]}`, !o.ok && o.code === code, `CompleteExit with another ${names[at]}: ${say(o)}`); }
    { const o = await run([swap(c, 4, ra.key)], [alice]); check("A3.duplicate", !o.ok && o.code === ALIAS, `the same account twice: ${say(o)}`); }
    await send([BT.cancelExit(X.bt, t.cfg.publicKey, { receipt: ra.key, owner: alice.publicKey })], [alice]);
    // an account of one tranche in another one
    await refused("A4.receipt-of-another-tranche", [t2.request(ra.key, alice, U)], [alice], E.pinMismatch, "Alice's receipt in the other tranche");
  }

  // E: exits
  await refused("E1.not-the-owner", [t.request(ra.key, eve, U)], [eve], E.notOwner, "RequestExit by a stranger");
  await refused("E2.owner-signs", [swap(t.request(ra.key, alice, U), 2, alice.publicKey, { signer: false })], [], NO_SIG, "the owner does not sign");
  await refused("E3.too-many", [t.request(ra.key, alice, 60n * U)], [alice], E.insufficient, "more shares than held"); await refused("E4.none", [t.request(ra.key, alice, 0n)], [alice], E.badParams, "no shares");
  const to = await dest(alice.publicKey); await refused("E5.no-request", [t.complete(ra.key, alice, to)], [alice], E.nothingPending, "CompleteExit without a request");
  s = await t.state(); await send([t.request(ra.key, alice, 10n * U)], [alice]); let rq = await t.rec(ra.key);
  eq("E6a.cap", rq.capVal, (10n * U * s.c.claim) / s.c.seniorShares, "the ticket's highest payout is the claim of its shares"); check("E6b.timer", rq.unlock >= (await K.slotNow()) - 20n + 80n, `unlock ${rq.unlock}`);
  await refused("E7.too-early", [t.complete(ra.key, alice, to)], [alice], E.timerActive, "before the delay is over"); await refused("E8.second-request", [t.request(ra.key, alice, U)], [alice], E.exitPending, "a second request while one is live");
  // a gain after the request is not paid to the ticket; the rest stays with the stakers
  await donate(l, 20n * U); await K.goTo(rq.unlock);
  await refused("E9.complete-by-another", [t.complete(ra.key, eve, await dest(eve.publicKey))], [eve], E.notOwner, "CompleteExit by a stranger");
  { const p = BT.exitPayout(await t.payout(), rq); await lands("E10.complete", [t.complete(ra.key, alice, to)], [alice], "CompleteExit in the window"); eq("E10b.paid", await balance(to), p.paid, "paid what the client worked out"); near("E10c.cap", await balance(to), rq.capVal, 2n, "at most the cap, although the pool gained after the request"); }
  await sound("E11.sound", t); eq("E12.staging-empty", await balance(t.staging), 0n, "nothing is left in transit");
  // a missed window
  await send([t.request(ra.key, alice, 5n * U)], [alice]); rq = await t.rec(ra.key); await K.goTo(rq.unlock + 21n); const shares = rq.shares;
  await refused("E13.expired", [t.complete(ra.key, alice, to)], [alice], E.ticketExpired, "after the window"); eq("E13b.shares-kept", (await t.rec(ra.key)).shares, shares, "the shares are still Alice's");
  await lands("E14.new-request", [t.request(ra.key, alice, 5n * U)], [alice], "a new request replaces the expired one");
  // an exit worth 1 atom, less than one share of the module: refused, and the ticket and the shares stay
  await send([BT.cancelExit(X.bt, t.cfg.publicKey, { receipt: ra.key, owner: alice.publicKey })], [alice]); await send([t.request(ra.key, alice, 1n)], [alice]); rq = await t.rec(ra.key); await K.goTo(rq.unlock);
  await refused("E14b.dust", [t.complete(ra.key, alice, to)], [alice], E.dustExit, "an exit of 1 atom that would pay nothing"); eq("E14c.ticket-stays", (await t.rec(ra.key)).pending, 1n, "the ticket");
  await refused("E15.cancel-by-another", [BT.cancelExit(X.bt, t.cfg.publicKey, { receipt: ra.key, owner: eve.publicKey })], [eve], E.notOwner, "CancelExit by a stranger");
  await lands("E16.cancel", [BT.cancelExit(X.bt, t.cfg.publicKey, { receipt: ra.key, owner: alice.publicKey })], [alice], "CancelExit"); await refused("E17.cancel-twice", [BT.cancelExit(X.bt, t.cfg.publicKey, { receipt: ra.key, owner: alice.publicKey })], [alice], E.nothingPending, "again");
  await refused("E18.close-with-shares", [BT.closeReceipt(X.bt, { receipt: ra.key, owner: alice.publicKey })], [alice], E.insufficient, "CloseReceipt while it holds shares");

  // X: strangers and the tranche's one receipt in the module; every op of the module asks the owner to sign, and the owner is an address of this program
  const im = t.im.publicKey, own = { ...X.W.V, pool: l.pool, receipt: im, market: l.market.publicKey, percolatorProgram: X.core }, evTok = await tokenAccount(X.W.mint, eve.publicKey, 100n * U);
  const ops: [string, (owner: PublicKey) => TransactionInstruction][] = [["deposit", (o) => C.insDeposit(X.im, { ...own, owner: o, sourceToken: evTok, amount: U, minShares: 0n })], ["withdraw", (o) => C.insWithdraw(X.im, { ...own, owner: o, destToken: evTok, shares: U, minPayout: 1n, poolKind: 1 })],
    ["request", (o) => C.insRequestWithdraw(X.im, { pool: l.pool, receipt: im, owner: o, market: l.market.publicKey, shares: U })], ["cancel", (o) => C.insCancelWithdraw(X.im, { receipt: im, owner: o })], ["forfeit", (o) => C.insForfeit(X.im, { pool: l.pool, receipt: im, owner: o, market: l.market.publicKey })], ["close", (o) => C.insCloseReceipt(X.im, { receipt: im, owner: o })]];
  for (const [n, f] of ops) {
    await refused(`X1.${n}-as-eve`, [f(eve.publicKey)], [eve], CORE_OWNER, `the module's ${n} on the tranche's receipt by a stranger`);
    const ix = f(t.pda); await refused(`X2.${n}-in-its-name`, [new TransactionInstruction({ ...ix, keys: ix.keys.map((k) => ({ ...k, isSigner: false })) })], [], NO_SIG, `${n} with the tranche's address, not signed`);
  }
  await refused("X3.core-withdraw", [C.withdrawBuffer(X.core, { ...X.W.V, market: l.market.publicKey, auth: eve.publicKey, destToken: evTok, amount: U })], [eve], 102, "Core's WithdrawBuffer by a stranger");
  // a stranger as a direct depositor of the module: in and out at once, before and after everything else, and the tranche's value does not fall
  s = await t.state(); const v0 = s.V, rec = fresh(X.im, C.MODULE_INS_RECEIPT_SIZE), dirIn = C.insDeposit(X.im, { ...own, receipt: rec.key, owner: eve.publicKey, sourceToken: evTok, amount: 50n * U, minShares: 1n, freshReceipt: true });
  await lands("X4.direct-deposit", [rec.ix, dirIn], [rec.kp, eve], "Eve deposits into the module directly"); const ev = C.parseModuleInsReceipt(await data(rec.key)); await sync(t); s = await t.state(); check("X4b.value", s.V >= v0 && s.V - v0 <= 2n, `the tranche's value ${v0} -> ${s.V}`);
  await lands("X5.direct-exit", [C.insWithdraw(X.im, { ...own, receipt: rec.key, owner: eve.publicKey, destToken: evTok, shares: ev.shares, minPayout: 1n, poolKind: 1 })], [eve], "and takes it out"); await sync(t); s = await t.state(); check("X5b.value", s.V >= v0 && s.V - v0 <= 4n, `the tranche's value ${v0} -> ${s.V}`);
  check("X5c.eve-gained-nothing", (await balance(evTok)) <= 100n * U, `Eve has ${await balance(evTok)} of ${100n * U}`);
  // money sent to the transit account is not paid out and does not block
  await send([createTransferInstruction(evTok, t.staging, eve.publicKey, 777n)], [eve]);
  { const p0 = await t.payout(), got = await exit(t, rb, bob, 11n * U); check("X6.gift-to-transit", got <= (11n * U * (p0.led.sv + 100n)) / p0.seniorShares && got > 11n * U, `Bob's exit paid ${got}`); eq("X6b.gift-stays", await balance(t.staging), 777n, "the gift stays in the transit account"); }
  await sound("X7.sound", t);

  // J: the creator's release on a flat market with stakers in
  s = await t.state(); const jto = await dest(creator.publicKey);
  await refused("J1.no-notice", [t.withdraw(jto, U)], [creator], E.noticeRequired, "JuniorWithdraw without a notice"); await refused("J2.notice-by-another", [t.notice(U, eve.publicKey)], [eve], E.notJuniorOwner, "a notice by a stranger");
  await lands("J3.notice", [t.notice(5n * U)], [creator], "a notice of 5"); let c = (await t.state()).c; check("J3b.unlock", c.jPending === 5n * U && c.jUnlock > 0n, `usable from ${c.jUnlock}`);
  { const d = await t.seniorParts(eve, U, { minJunior: s.c.jv }); await refused("J4.staker-sees-less", d.ixs, d.signers, E.juniorBelowMin, "a staker who counted on all of the junior"); }
  await refused("J5.too-early", [t.withdraw(jto, 5n * U)], [creator], E.noticeRequired, "before the notice is usable"); await K.goTo(c.jUnlock);
  { const d = await t.seniorParts(eve, U); await refused("J6.no-deposit-while-usable", d.ixs, d.signers, E.releaseWindow, "a staker while the release is usable"); }
  await refused("J7.more-than-announced", [t.withdraw(jto, 5n * U + 1n)], [creator], E.noticeRequired, "more than announced"); await refused("J8.by-another", [t.withdraw(await dest(eve.publicKey), U, eve.publicKey)], [eve], E.notJuniorOwner, "JuniorWithdraw by a stranger");
  await lands("J9.release", [t.withdraw(jto, 5n * U)], [creator], "the announced release"); near("J9b.paid", await balance(jto), 5n * U, 2n, "paid"); await refused("J10.used-up", [t.withdraw(jto, U)], [creator], E.noticeRequired, "again"); await sound("J11.sound", t);
  await send([t.notice(60n * U)], [creator]); c = (await t.state()).c; await K.goTo(c.jUnlock); s = await t.state();
  { const least = (s.c.sv * 2000n + 9_999n) / 10_000n, free = s.c.jv - least; await refused("J12.cushion", [t.withdraw(jto, free + 100n)], [creator], E.ratioBreached, `more than the cushion lets go (junior ${s.c.jv}, needed ${least})`); }
  await K.goTo(c.jUnlock + 101n); await refused("J13.expired", [t.withdraw(jto, U)], [creator], E.noticeRequired, "after the notice has expired");
  await lands("J14.withdraw-notice", [t.notice(0n)], [creator], "the notice is taken back");
  { const d = await t.seniorParts(eve, 2n * U); await lands("J15.deposits-again", d.ixs, d.signers, "a staker deposits again"); t.receipts.push({ key: d.receipt, owner: eve }); }
  // dust: an exit worth less than the module can pay is refused and the ticket stays
  await sound("J16.sound", t);
  // the last staker leaves; then the creator with a notice
  for (const r of t.receipts) { const h = (await t.rec(r.key)).shares; if (h > 0n) await exit(t, r.key, r.owner, h); await lands(`E19.close-${t.receipts.indexOf(r)}`, [BT.closeReceipt(X.bt, { receipt: r.key, owner: r.owner.publicKey })], [r.owner], "CloseReceipt after the last share"); }
  s = await t.state(); eq("E20.only-dead-shares", s.c.seniorShares, DEAD, "senior shares left"); check("E21.stakers-out-junior-whole", s.c.sv + s.c.jv === s.V, `sv ${s.c.sv}, jv ${s.c.jv}`); await books("E22.books");
}

// ---------------------------------------------------------------- L: real losses: junior first, then the stakers
async function losses() {
  const l = await X.launch(creator); await X.activate(l); const t = await Tranche.make(X, l); await t.junior(40n * U); const ra = await t.senior(alice, 60n * U), rb = await t.senior(bob, 40n * U);
  const maker = await X.W.trader(100_000n * U); traderKeys.push(maker.pfl);
  // another buyer who stays: a side whose last position is closed by the buffer takes no new contracts until the other side's dead legs are cleared
  const base = await X.W.trader(100_000n * U); traderKeys.push(base.pfl); await X.crank(l); await X.trade(base, maker, l, 200n * U);
  const victim = async (money: bigint, qty: bigint) => { await X.crank(l); const v = await X.W.trader(money); traderKeys.push(v.pfl); await X.trade(v, maker, l, qty); return v; };
  let s = await t.state(); const s0 = s; const v1 = await victim(52n * U, 5n * U);
  // the junior is locked while a position is open, also with a notice
  await send([t.notice(5n * U)], [creator]); const c0 = (await t.state()).c; await K.goTo(c0.jUnlock); const jto = await dest(creator.publicKey);
  await refused("L1.junior-locked", [t.withdraw(jto, U)], [creator], E.juniorLocked, "JuniorWithdraw while a position is open and stakers are in"); await send([t.notice(0n)], [creator]);
  // Alice's ticket from before the loss
  await X.moveTo(l, 85n * U); await send([t.request(ra, alice, 10n * U)], [alice]); const rq = await t.rec(ra);
  const o1 = await X.liquidate(v1); check("L2.liquidation", o1.ok, `Core closes the broke position: ${say(o1)}`); s = await t.state(); const loss1 = s0.m.buffer - s.m.buffer; check("L2b.charge", loss1 > 5n * U && loss1 < 40n * U, `the buffer paid ${loss1}`);
  await sync(t); s = await t.state(); eq("L3a.stakers-whole", s.c.sv, s0.c.sv, "the stakers' value after the loss"); eq("L3b.junior-pays", s0.c.jv - s.c.jv, s0.V - s.V, "the junior bears all of it"); near("L3c.size", s0.c.jv - s.c.jv, loss1, 200n, "the junior's loss (the module's 1000 dead shares bear their part)");
  await K.goTo(rq.unlock); const to = await dest(alice.publicKey); await lands("L4.exit-with-open-positions", [t.complete(ra, alice, to)], [alice], "a staker leaves while positions are open"); near("L4b.paid", await balance(to), 10n * U, 2n, "paid in full");
  { const d = await t.seniorParts(eve, 100n * U); await refused("L5.cushion-after-loss", d.ixs, d.signers, E.ratioBreached, "a deposit that the smaller junior does not cover"); }
  // the second loss is larger than the junior
  s = await t.state(); const s1 = s, v2 = await victim(44n * U, 5n * U), v3 = await victim(44n * U, 5n * U); await X.moveTo(l, 70n * U); const o2 = await X.liquidate(v2), o3 = await X.liquidate(v3); check("L6.liquidations", o2.ok && o3.ok, `${say(o2)}, ${say(o3)}`);
  await sync(t); s = await t.state(); eq("L7a.junior-gone", s.c.jv, 0n, "the junior after a loss above it"); eq("L7b.stakers-pay-the-rest", s1.c.sv - s.c.sv, s1.V - s.V - s1.c.jv, "the stakers bear only what the junior could not"); check("L7c.stakers-lost", s.c.sv < s1.c.sv && s.c.sv > 0n, `senior ${s1.c.sv} -> ${s.c.sv}, claim ${s.c.claim}`); await sound("L8.sound", t);
  { const d = await t.seniorParts(eve, U); await refused("L9.deficit", d.ixs, d.signers, E.deficitOpen, "a new staker while the old ones have an open deficit"); }
  // Bob leaves with his part of what is there; his missing part does not go to him later
  { const st = await t.payout(), p = BT.exitPayout(st, { pending: 20n * U, capVal: 10n ** 12n }), got = await exit(t, rb, bob, 20n * U); eq("L10.exit-after-loss", got, p.paid, "paid the live value"); check("L10b.less-than-put-in", got < 20n * U, `${got} for 20000000 shares`); }
  // below par one share of the module is worth less than an atom, so burning one would pay 0: refused too
  { await send([t.request(ra, alice, 3n)], [alice]); const q = await t.rec(ra); await K.goTo(q.unlock); const p = BT.exitPayout(await t.payout(), q); check("L10c.model", p.debit === 1n && p.ims >= 1n && p.paid === 0n, `debit ${p.debit}, module shares ${p.ims}, paid ${p.paid}`);
    await refused("L10d.dust-below-par", [t.complete(ra, alice, to)], [alice], E.dustExit, "an exit of 1 atom that the module pays with 0"); await send([BT.cancelExit(X.bt, t.cfg.publicKey, { receipt: ra, owner: alice.publicKey })], [alice]); }
  // money comes back: first the stakers' deficit, then the junior's
  s = await t.state(); const def = s.c.claim - s.c.sv; await donate(l, def + 5n * U); await sync(t); const s2 = await t.state(); near("L11a.stakers-first", s2.c.sv, s.c.claim, 0n, "the stakers' deficit is filled first"); check("L11b.then-junior", s2.c.jv > 4n * U && s2.c.jv <= 5n * U, `the rest ${s2.c.jv} to the junior`); await sound("L12.sound", t); await books("L13.books");
  // everything lost: Core winds the market down, deposits stop, and shares worth nothing can still leave
  const v4 = await victim(400n * U, 50n * U); await X.moveTo(l, 58n * U); const o4 = await X.liquidate(v4); check("L14.wipe-out", o4.ok, say(o4)); s = await t.state(); eq("L14b.buffer", s.m.buffer, 0n, "the buffer"); check("L14c.winds-down", s.m.status === 1 || (s.m as any).statusName === "WindDown", `status ${s.m.status}`);
  await sync(t); s = await t.state(); eq("L15.nothing-left", s.c.sv + s.c.jv, 0n, "the tranche's value"); { const d = await t.seniorParts(eve, U); const o = await run(d.ixs, d.signers); check("L16.no-deposit-any-more", !o.ok && o.code === BAD_STATUS, `a deposit into the emptied market: ${say(o)}`); }
  { const h = (await t.rec(rb)).shares, got = await exit(t, rb, bob, h); eq("L17.exit-of-nothing", got, 0n, "Bob's last exit"); await lands("L18.close", [BT.closeReceipt(X.bt, { receipt: rb, owner: bob.publicKey })], [bob], "and the receipt closes"); }
  // money that comes later goes to those who are still in
  await donate(l, 7n * U); await sync(t); s = await t.state(); check("L19.late-money", s.c.sv > 0n && s.c.sv + s.c.jv === s.V, `sv ${s.c.sv}, jv ${s.c.jv}`); await books("L20.books");
}

// ---------------------------------------------------------------- F: the market is resolved
async function final() {
  const l = await X.launch(creator); await X.activate(l);
  // money that was in the buffer before the first deposit belongs to nobody and takes its part of a later loss
  await donate(l, 30n * U); const t = await Tranche.make(X, l); await t.junior(40n * U); let s = await t.state(); eq("F0.first-deposit-with-money-there", s.c.jv, 40n * U - DEAD, "the junior is credited with its own money only");
  const ra = await t.senior(alice, 60n * U); await K.goTo(s.m.lastOracleSlot + 1501n);
  await lands("F1.exit-request-with-an-old-price", [t.request(ra, alice, 10n * U)], [alice], "a request when the oracle is long silent");
  await lands("F2.wind-down", [C.startWindDown(X.core, { market: l.market.publicKey })], [], "anybody starts the wind-down"); { const d = await t.seniorParts(bob, U), o = await run(d.ixs, d.signers); check("F3.no-deposit", !o.ok && o.code === BAD_STATUS, `a deposit in a market that winds down: ${say(o)}`); }
  await K.goTo((await t.rec(ra)).unlock); const to = await dest(alice.publicKey); await lands("F4.exit-while-winding-down", [t.complete(ra, alice, to)], [alice], "CompleteExit in WINDDOWN"); near("F4b.paid", await balance(to), 10n * U, 2n, "paid");
  const jto = await dest(creator.publicKey); await refused("F5.still-needs-notice", [t.withdraw(jto, U)], [creator], E.noticeRequired, "the creator before the market is resolved");
  const held = (await t.state()).m.buffer; await lands("F6.resolve", [C.resolveMarket(X.core, { market: l.market.publicKey })], [], "ResolveMarket"); s = await t.state(); eq("F6b.buffer-stays", s.m.buffer, held, "Core leaves the buffer to the pool's key"); check("F6c.value", s.V >= s.c.sv + s.c.jv, `live value ${s.V}`);
  await lands("F7.junior-free", [t.withdraw(jto, s.c.jv)], [creator], "the creator takes all of the junior without a notice"); near("F7b.paid", await balance(jto), s.c.jv, 2n, "paid"); await refused("F8.not-the-stakers-money", [t.withdraw(jto, U)], [creator], E.insufficient, "more than the junior");
  { const h = (await t.rec(ra)).shares, got = await exit(t, ra, alice, h); near("F9.last-staker", got, h, 3n, "Alice's rest"); } s = await t.state(); check("F10.dead-shares", s.c.seniorShares === DEAD, `shares ${s.c.seniorShares}, sv ${s.c.sv}`);
  if (s.c.sv + s.c.jv >= 2n) { const j2 = await dest(creator.publicKey); await lands("F11.rest-to-the-creator", [t.withdraw(j2, s.c.sv + s.c.jv - 1n)], [creator], "the dead shares' value goes to the creator"); }
  const o = await run([C.closeMarket(X.core, { market: l.market.publicKey, rentTo: creator.publicKey })]); s = await t.state(); check("F12.market-stays-open", !o.ok && s.m.buffer > 0n, `CloseMarket with ${s.m.buffer} in the buffer: ${say(o)}`); await books("F13.books");
}

// ---------------------------------------------------------------- R: random calls against the client's model
async function random() {
  const SEED0 = Number(process.env.SEED ?? 20261224); let seed = SEED0; const rnd = () => { seed = (Math.imul(seed, 1103515245) + 12345) >>> 0; return (seed >>> 8) / 2 ** 24; }, pick = (n: number) => Math.floor(rnd() * n), big = (lo: bigint, hi: bigint) => lo + (BigInt(Math.floor(rnd() * 2 ** 40)) * (hi - lo)) / 2n ** 40n;
  const l = await X.launch(creator); await X.activate(l); const t = await Tranche.make(X, l, { seniorGainBps: 3333n, juniorMinBps: 1000n, exitDelay: 20n, exitWindow: 5n }); await t.junior(big(30n * U, 90n * U));
  const who = [alice, bob, eve], n = Number(process.env.RANDOM ?? 160); let paidBad = 0, booksBad = 0, worst = 0n, dear = 0n, done = { deposit: 0, exit: 0, gain: 0, loss: 0, refused: 0 }; const notes: string[] = [];
  for (let i = 0; i < n; i++) {
    const s = await t.state(), k = pick(10), st = await t.payout(), led = BT.settle(st.hasSenior, st.gBps, st.led, s.V);
    if (k < 4) {
      const w = who[pick(3)], amount = pick(8) === 0 ? big(1_000n, 20_000n) : big(1_000n, 40n * U), own = t.receipts.find((r) => r.owner === w), q = BT.mintQuote((await BT.quoteStakerDeposit(conn, X.bt, t.cfg.publicKey, { percProg: X.core, imProg: X.im, launcherProg: X.launcher })).books, amount), had = own ? (await t.rec(own.key)).shares : 0n;
      const p = await t.seniorParts(w, amount, { receipt: own?.key, minShares: q.minShares }), o = await run(p.ixs, p.signers); if (o.ok && !own) t.receipts.push({ key: p.receipt, owner: w });
      if (o.ok) { done.deposit++; const got = (await t.rec(p.receipt)).shares - had, full = BT.mintQuote({ ...q.books, pool: undefined }, amount).shares, short = full - got, price = s.m.buffer / (s.pool.totalShares || 1n);
        if (short > worst) worst = short; if (price > dear) dear = price; if (process.env.TRACE) console.log(`#${i} deposit ${amount}: ${got} shares, quote ${q.shares}, ${full} with no pool rounding; a pool share is worth ${price} atoms, a senior share ${led.sv}/${s.c.seniorShares}`);
        if (q.refusal !== null || got !== q.shares) { paidBad++; notes.push(`#${i} deposit ${amount}: ${got} shares, quote ${q.shares} ${q.refusal}`); } }
      else { done.refused++; if (q.refusal === null || (q.refusal === "pool-rounding" && o.code !== E.minSharesNotMet)) { paidBad++; notes.push(`#${i} deposit ${amount} refused ${say(o)}, quote ${q.refusal}`); } }
    } else if (k < 7 && t.receipts.length) {
      const r = t.receipts[pick(t.receipts.length)], h = (await t.rec(r.key)).shares; if (h === 0n) continue; const x = pick(3) === 0 ? h : big(1n, h) || 1n;
      await send([t.request(r.key, r.owner, x)], [r.owner]); if (pick(3) === 0) await change(); const rq = await t.rec(r.key); await K.goTo(rq.unlock); const p = BT.exitPayout(await t.payout(), rq), to = await dest(r.owner.publicKey), o = await run([t.complete(r.key, r.owner, to)], [r.owner]);
      if (o.ok) { done.exit++; if ((await balance(to)) !== p.paid || p.paid > rq.capVal) { paidBad++; notes.push(`#${i} exit ${x}: ${await balance(to)}, model ${p.paid}, cap ${rq.capVal}`); } } else { done.refused++; if (!(o.code === E.dustExit && p.paid === 0n)) { paidBad++; notes.push(`#${i} exit ${x} refused ${say(o)}`); } }
    } else await change();
    const e = await t.state(); if (e.c.sv + e.c.jv > e.V) { await sync(t); } const f = await t.state(); let sum = 0n; for (const r of t.receipts) sum += (await t.rec(r.key)).shares;
    if ((f.c.seniorShares !== 0n && f.c.seniorShares !== sum + DEAD) || f.c.claim < f.c.sv || f.c.jclaim < f.c.jv || f.c.sv + f.c.jv > f.V) { booksBad++; notes.push(`#${i} books sv ${f.c.sv} jv ${f.c.jv} V ${f.V} shares ${f.c.seniorShares} receipts ${sum}`); }
  }
  /** a gain, or a loss written into the market (buffer to pool, so that the books still add up); then the sync must match the model */
  async function change() {
    const gain = pick(2) === 0, s = await t.state(); if (gain) { done.gain++; await donate(l, big(1n, pick(3) === 0 ? 30n * U : 6n * U)); }
    else { done.loss++; const a = big(1n, s.m.buffer / (pick(6) === 0 ? 2n : 15n)), b = await data(l.market.publicKey); b.writeBigUInt64LE(s.m.buffer - a, C.MktOff.buffer); b.writeBigUInt64LE(s.m.realizedPool + a, C.MktOff.realizedPool); await K.setAccount(l.market.publicKey, { data: b, owner: X.core }); }
    const st = await t.payout(), V = (await t.state()).V, m = BT.settle(st.hasSenior, st.gBps, st.led, V); await sync(t); const c = (await t.state()).c;
    if (c.sv !== m.sv || c.jv !== m.jv || c.claim !== m.claim || c.jclaim !== m.jclaim) { booksBad++; notes.push(`sync sv ${c.sv}/${m.sv} jv ${c.jv}/${m.jv} claim ${c.claim}/${m.claim} jclaim ${c.jclaim}/${m.jclaim}`); }
  }
  check("R1.payouts", paidBad === 0, `seed ${SEED0}, ${n} random calls (${JSON.stringify(done)}): every deposit and exit exactly as the client says; the pool's rounding cost a deposit at most ${worst} shares, a pool share was worth up to ${dear} atoms${paidBad ? `; ${paidBad} not: ${notes.slice(0, 6).join(" | ")}` : ""}`); check("R2.books", booksBad === 0, `every sync as the model says, shares add up${booksBad ? `; ${booksBad} not: ${notes.slice(0, 6).join(" | ")}` : ""}`);
  check("R3.both-ways", done.exit > 9 && done.deposit > 9 && done.gain > 9 && done.loss > 9, "the run had deposits, exits, gains and losses"); await books("R4.books");
}

async function main() {
  X = await LaunchWorld.make(); [creator, alice, bob, eve] = [await wallet(), await wallet(), await wallet(), await wallet()]; await K.fund(creator.publicKey, 20_000_000_000);
  await pins(); if (on("I")) await init(); if (on("M")) await money(); if (on("L")) await losses(); if (on("F")) await final(); if (on("R")) await random();
  K.finish("btranche-rw-e2e");
}
main().catch((e) => { console.error(e); process.exit(1); });
