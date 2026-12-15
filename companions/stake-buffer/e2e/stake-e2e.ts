/**
 * stake-buffer e2e (spec stake-buffer-pool.md): "stake as first loss" = Toly's InsuranceModule buffer pool (kind 1), UNMODIFIED Core d8dee78,
 * on a local surfpool simnet. No companion program of ours is involved: market = Toly's CreateMarket with bufferAuth = pool PDA
 * (as _ub-deploy.ts BUFFER_AUTH=module does), InitPool in the birth transaction.
 *
 * Env: SOLANA_RPC_URL, V2_MANIFEST (Toly deploy manifest), HOME (isolated; funder = $HOME/.config/solana/id.json = test-USDC mint authority),
 *      OUT_JSON, STAKE_MUTANT=wallet-auth|no-delay (RED variants), STAKE_DELAY (default 300 slots).
 * Exit 1 on any failed assertion.
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import {
  deriveDexVault, initPortfolio, depositCollateral, trade, updateOracle, createMarket, liquidate, depositBuffer, withdrawBuffer, type MarketParams,
} from "../../../work/percolator-cli-local/src/lean/instructions.js";
import { parseDex, parseMarket, parsePortfolio } from "../../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE } from "../../../work/percolator-cli-local/src/lean/constants.js";
import { LEAN_CODE } from "../../../work/percolator-cli-local/src/lean/abi.js";
import { maxAllowedMove } from "../../../work/percolator-cli-local/src/lean/oracle-clamp.js";
import {
  stakePool, stakeInitPool, stake, requestUnstake, unstake, closeStakeReceipt, readStake, parseInsPool, parseModuleInsReceipt, insShareValue, insPoolView,
  insDepositMint, insQueuedWithdrawPayout, STAKE_RECEIPT_SIZE, STAKE_DEAD_SHARES, type StakeCfg,
} from "../client/stake.js";
import { checkInsPoolInvariants } from "../../../work/percolator-cli-local/src/lean/insurance-module.js";

const MUTANT = process.env.STAKE_MUTANT ?? "";
const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc), IM = new PublicKey(mani.insuranceModule);
const [VAULT] = deriveDexVault(P, DEX);
const V = { dex: DEX, mint: MINT, vault: VAULT };
const DELAY = MUTANT === "no-delay" ? 0n : BigInt(process.env.STAKE_DELAY ?? "300");
const CFG: StakeCfg = { im: IM, percolator: P, v: V, cooldown: 0n, delay: DELAY };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
const sleep = (ms: number) => new Promise((r) => setTimeout(r, ms));
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  return sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
}
const errCode = (e: any) => { const msg = `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`; const m = /custom program error: 0x([0-9a-f]+)/i.exec(msg); return { code: m ? parseInt(m[1], 16) : null, msg }; };
/** expect the transaction to fail with custom program error `code` (top-level or CPI'd program). code null = any failure. */
async function expectFail(id: string, ixs: TransactionInstruction[], signers: Keypair[], code: number | null, why: string) {
  try { await send(ixs, signers); check(id, false, `${why}: LANDED, expected ${code ?? "a refusal"}`); }
  catch (e: any) { const { code: got, msg } = errCode(e); check(id, code === null ? true : got === code, `${why}: refused with ${got ?? "non-custom error: " + msg.slice(0, 120)} (want ${code ?? "any"})`); }
}
const rentFor = (n: number) => conn.getMinimumBalanceForRentExemption(n);
async function newProgAcct(owner: PublicKey, size: number) {
  const kp = Keypair.generate();
  return { kp, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await rentFor(size), space: size, programId: owner }) };
}
/** Dex-level 5-bucket conservation: SPL vault == V == C+I+R+F+B */
async function conservation(id: string) {
  const d = parseDex(await acct(DEX)); const spl = await tokBal(VAULT);
  const sum = d.totalCapital + d.totalInsurance + d.totalResidual + d.totalRewards + d.totalBuffer;
  check(id, spl === d.vaultBalance && sum === d.vaultBalance, `SPL ${spl} == V ${d.vaultBalance} == C+I+R+F+B ${sum} (B=${d.totalBuffer})`);
  return d;
}
async function waitSlot(target: bigint) { for (;;) { const s = BigInt(await conn.getSlot("confirmed")); if (s >= target) return s; await sleep(400); } }

// ---------------------------------------------------------------- actors
const oracle = Keypair.generate();   // test-keypair oracleAuth (spec: "move the test-keypair oracle")
const alice = Keypair.generate(), bob = Keypair.generate();           // stakers
const carol = Keypair.generate(), dave = Keypair.generate();           // carol long (winner), dave short (goes bankrupt)
const donor = Keypair.generate(), stranger = Keypair.generate(), liqr = Keypair.generate();
const tokFor = (owner: PublicKey) => createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" });

// market parameters: IM 6% / MM 5% / maxMove 0.8% per update, no trade fee (no reward recipient needed), no funding, no fronting, no insurance
const PRICE0 = 100_000_000n;
const params = (bufferAuth: PublicKey): MarketParams => ({ initPrice: PRICE0, imBps: 600n, mmBps: 500n, liqFeeBps: 20n, tradeFeeBps: 0n, maxMoveBps: 80n, maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1_000_000n, bufferAuth });
type Birth = { mkt: Keypair; pool: PublicKey; ixs: TransactionInstruction[]; signers: Keypair[] };
async function birth(opts: { bufferAuth?: PublicKey; initPool?: boolean } = {}): Promise<Birth> {
  const mkt = await newProgAcct(P, MARKET_SIZE);
  const [pool] = stakePool(CFG, mkt.kp.publicKey);
  const auth = opts.bufferAuth ?? (MUTANT === "wallet-auth" ? stranger.publicKey : pool);
  const ixs = [mkt.ix, createMarket(P, { dex: DEX, market: mkt.kp.publicKey, mint: MINT, oracleAuth: oracle.publicKey, params: params(auth) })];
  if (opts.initPool !== false) ixs.push(stakeInitPool(CFG, { payer: funder.publicKey, market: mkt.kp.publicKey }));
  return { mkt: mkt.kp, pool, ixs, signers: [mkt.kp] };
}
/** push the oracle to `target` with the largest step Core accepts (clamp mirror: oracle-clamp.ts), one update per slot */
async function pushTo(market: PublicKey, target: bigint) {
  for (let guard = 0; guard < 200; guard++) {
    const m = parseMarket(await acct(market));
    if (m.markPrice === target) return;
    const slot = BigInt(await conn.getSlot("confirmed"));
    const allowed = maxAllowedMove(m.markPrice, m.maxMoveBps, slot - m.lastOracleSlot);
    const diff = target > m.markPrice ? target - m.markPrice : m.markPrice - target;
    const step = diff < allowed ? diff : allowed;
    const next = target > m.markPrice ? m.markPrice + step : m.markPrice - step;
    try { await send([updateOracle(P, { market, oracleAuth: oracle.publicKey, price: next })], [oracle]); }
    catch (e: any) { const { code } = errCode(e); if (code === 104 || code === 126 || code === null) { await sleep(450); continue; } throw e; }
  }
  throw new Error(`pushTo: did not reach ${target}`);
}
const U = (n: bigint) => (Number(n) / 1e6).toFixed(6);
const nowStake = async (market: PublicKey, receipt: PublicKey) => readStake(conn, CFG, market, receipt);

async function main() {
  console.log(`stake-buffer e2e: RPC ${RPC} core ${P.toBase58()} dex ${DEX.toBase58()} IM ${IM.toBase58()} delay ${DELAY} mutant '${MUTANT}'`);

  // ---------------- C0: Core ELF on chain == Toly's certified bytes (this lane changes no Core code)
  {
    const prog = await acct(P); const pd = new PublicKey(prog.subarray(4, 36)); const pdd = await acct(pd);
    const want = LEAN_CODE.percolator; const elf = pdd.subarray(45, 45 + want.len);
    const sha = crypto.createHash("sha256").update(elf).digest("hex");
    check("C0.core-hash", sha === want.sha256 && pdd.subarray(45 + want.len).every((x) => x === 0), `on-chain Core sha256(${want.len} B) ${sha.slice(0, 16)}… ${sha === want.sha256 ? "==" : "!="} certified ${want.sha256.slice(0, 16)}…`);
    const im = await acct(IM); const imd = await acct(new PublicKey(im.subarray(4, 36)));
    const wantIm = LEAN_CODE.insurance_module;
    check("C0.im-hash", crypto.createHash("sha256").update(imd.subarray(45, 45 + wantIm.len)).digest("hex") === wantIm.sha256, `InsuranceModule ELF == certified ${wantIm.sha256.slice(0, 16)}…`);
  }
  await conservation("C1.conservation-start");

  const aliceTok0 = await tokFor(alice.publicKey); await mintTo(conn, funder, MINT, aliceTok0, funder, 100_000_000n, [], { commitment: "confirmed" });
  // ---------------- R0: wrong-pin refusals at pool creation (IM handleInitPool: market bufferAuth must equal the pool PDA, IErr.authMismatch 506)
  {
    const t = await birth({ bufferAuth: stranger.publicKey, initPool: false });
    await send(t.ixs, t.signers);
    await expectFail("R0.initpool-auth-not-pool", [stakeInitPool(CFG, { payer: funder.publicKey, market: t.mkt.publicKey })], [], 506, "market bufferAuth = a wallet: IM InitPool refuses (authMismatch)");
    { const r0 = await newProgAcct(IM, STAKE_RECEIPT_SIZE);
      await expectFail("R0.deposit-no-pool", [r0.ix, stake(CFG, { market: t.mkt.publicKey, receipt: r0.kp.publicKey, owner: alice.publicKey, sourceToken: aliceTok0, amount: 5_000_000n, freshReceipt: true })], [r0.kp, alice], null, "Deposit into the pool PDA of that market (could never be created: System-owned, no data)"); }
    const t2 = await birth({ bufferAuth: stakePool({ ...CFG, delay: CFG.delay + 1n }, Keypair.generate().publicKey)[0], initPool: false });
    await send(t2.ixs, t2.signers);
    await expectFail("R0.initpool-wrong-delay", [stakeInitPool(CFG, { payer: funder.publicKey, market: t2.mkt.publicKey })], [], 506, "bufferAuth = pool of another market/delay: InitPool refuses");
  }

  // ---------------- M0: birth = Toly's CreateMarket (bufferAuth = pool PDA) + IM InitPool in ONE transaction
  const B = await birth();
  const MKT = B.mkt.publicKey, POOL = B.pool;
  try { await send(B.ixs, B.signers); } catch (e: any) { check("M0.birth", false, `birth transaction refused: ${errCode(e).msg.slice(0, 160)}`); throw e; }
  const m0 = parseMarket(await acct(MKT)), p0 = parseInsPool(await acct(POOL));
  check("M0.birth", m0.bufferAuth !== null && m0.bufferAuth.equals(POOL) && m0.insuranceAuth === null && m0.statusName === "Active" && m0.buffer === 0n,
    `market ${MKT.toBase58()} id ${m0.marketId}: bufferAuth = pool PDA ${POOL.toBase58().slice(0, 8)}…, insuranceAuth 0, buffer 0, Active`);
  check("M0.pool", p0.poolKind === 1 && p0.market.equals(MKT) && p0.marketId === m0.marketId && p0.dex.equals(DEX) && p0.percolatorProgram.equals(P) && p0.cooldownSlots === 0n && p0.withdrawDelaySlots === 300n && p0.totalShares === 0n,
    `pool kind ${p0.poolKind} bound to market id ${p0.marketId}, cooldown ${p0.cooldownSlots}, withdrawDelay ${p0.withdrawDelaySlots} (product default 300), shares ${p0.totalShares}`);

  // token accounts + funding
  const aliceTok = await tokFor(alice.publicKey), bobTok = await tokFor(bob.publicKey), carolTok = await tokFor(carol.publicKey), daveTok = await tokFor(dave.publicKey);
  const donorTok = await tokFor(donor.publicKey), strangerTok = await tokFor(stranger.publicKey), liqTok = await tokFor(liqr.publicKey);
  for (const t of [aliceTok, bobTok, carolTok, daveTok, donorTok]) await mintTo(conn, funder, MINT, t, funder, 1_000_000_000n, [], { commitment: "confirmed" });

  // ---------------- R1: nobody but the pool PDA can take the buffer out (Core op 25 -> 102); first deposit floor
  await expectFail("R1.core-op25-by-stranger", [withdrawBuffer(P, V, { market: MKT, bufferAuth: stranger.publicKey, destToken: strangerTok, amount: 1n })], [stranger], 102, "Core WithdrawBuffer signed by a wallet (not the pool PDA)");
  await expectFail("R1.core-op25-by-funder", [withdrawBuffer(P, V, { market: MKT, bufferAuth: funder.publicKey, destToken: strangerTok, amount: 1n })], [], 102, "Core WithdrawBuffer signed by the market creator/funder wallet");
  const aliceRec = await newProgAcct(IM, STAKE_RECEIPT_SIZE), bobRec = await newProgAcct(IM, STAKE_RECEIPT_SIZE);
  await expectFail("R1.first-deposit-dust", [aliceRec.ix, stake(CFG, { market: MKT, receipt: aliceRec.kp.publicKey, owner: alice.publicKey, sourceToken: aliceTok, amount: 1_000n, freshReceipt: true })], [aliceRec.kp, alice], 103, "first deposit must exceed the 1000 dead shares");

  // ---------------- S: two stakers take first loss
  const STAKE_A = 50_000_000n, STAKE_B = 30_000_000n;
  await send([aliceRec.ix, stake(CFG, { market: MKT, receipt: aliceRec.kp.publicKey, owner: alice.publicKey, sourceToken: aliceTok, amount: STAKE_A, freshReceipt: true })], [aliceRec.kp, alice]);
  const sA = await nowStake(MKT, aliceRec.kp.publicKey);
  check("S1.alice-staked", sA.buffer === STAKE_A && sA.pool.totalShares === STAKE_A && sA.receipt.shares === STAKE_A - STAKE_DEAD_SHARES && sA.cash === STAKE_A - STAKE_DEAD_SHARES,
    `alice staked ${U(STAKE_A)}: Market.buffer ${sA.buffer}, totalShares ${sA.pool.totalShares} (dead ${STAKE_DEAD_SHARES}), alice shares ${sA.receipt.shares}, cash ${sA.cash}`);
  const predB = insDepositMint(sA.pool.totalShares, insPoolView(1, { insurance: 0n, insFronted: 0n, buffer: sA.buffer }), STAKE_B);
  await send([bobRec.ix, stake(CFG, { market: MKT, receipt: bobRec.kp.publicKey, owner: bob.publicKey, sourceToken: bobTok, amount: STAKE_B, freshReceipt: true })], [bobRec.kp, bob]);
  const sB = await nowStake(MKT, bobRec.kp.publicKey);
  check("S2.bob-staked", predB.ok && sB.receipt.shares === (predB as any).minted && sB.buffer === STAKE_A + STAKE_B && sB.pool.totalShares === (predB as any).newTotalShares,
    `bob staked ${U(STAKE_B)}: minted ${sB.receipt.shares} (predicted ${(predB as any).minted}), buffer ${sB.buffer}, totalShares ${sB.pool.totalShares}`);
  const totalShares = sB.pool.totalShares;
  { const ra = parseModuleInsReceipt(await acct(aliceRec.kp.publicKey)), rb = parseModuleInsReceipt(await acct(bobRec.kp.publicKey)), pl = parseInsPool(await acct(POOL));
    const inv = checkInsPoolInvariants(pl, [ra, rb]);
    check("S3.pool-invariants", inv.ok && inv.deadShares === STAKE_DEAD_SHARES, `Σreceipt ${inv.receiptShares} + dead ${inv.deadShares} == totalShares ${pl.totalShares}: ${inv.ok ? "ok" : inv.problems.join("; ")}`); }
  await conservation("S4.conservation-after-stakes");
  const depositBuf = (await acct(MKT)) && parseMarket(await acct(MKT)).buffer;
  check("S5.dex-buffer", parseDex(await acct(DEX)).totalBuffer >= depositBuf, `Dex.totalBuffer ${parseDex(await acct(DEX)).totalBuffer} >= this market's buffer ${depositBuf}`);

  // ---------------- Q: exit queue: withdraw refused without a matured request
  if (DELAY > 0n) {
    await expectFail("Q0.withdraw-without-request", [unstake(CFG, { market: MKT, receipt: aliceRec.kp.publicKey, owner: alice.publicKey, destToken: aliceTok, burnShares: 1n })], [alice], 511, "Withdraw with no queued request (withdrawNotRequested)");
  }
  await send([requestUnstake(CFG, { market: MKT, receipt: bobRec.kp.publicKey, owner: bob.publicKey, shares: sB.receipt.shares })], [bob]);
  const reqSlot = BigInt(await conn.getSlot("confirmed"));
  await send([requestUnstake(CFG, { market: MKT, receipt: aliceRec.kp.publicKey, owner: alice.publicKey, shares: sA.receipt.shares })], [alice]);
  const qB = parseModuleInsReceipt(await acct(bobRec.kp.publicKey)), qA = parseModuleInsReceipt(await acct(aliceRec.kp.publicKey));
  check("Q1.request", qB.pendingWithdrawShares === sB.receipt.shares && qB.exitCapPayout === STAKE_B && qB.withdrawUnlockSlot >= reqSlot + DELAY - 3n && qB.withdrawUnlockSlot <= reqSlot + DELAY + 40n && qB.shares === sB.receipt.shares,
    `bob queued ${qB.pendingWithdrawShares} shares: exitCap ${qB.exitCapPayout} (== stake ${STAKE_B}), unlock slot ${qB.withdrawUnlockSlot} (~ request ${reqSlot} + ${DELAY}); nothing burned (shares ${qB.shares})`);
  await expectFail("Q2.withdraw-before-delay", [unstake(CFG, { market: MKT, receipt: bobRec.kp.publicKey, owner: bob.publicKey, destToken: bobTok, burnShares: qB.pendingWithdrawShares })], [bob], 513, "Withdraw before the delay matured (withdrawTimerActive)");
  await expectFail("Q3.withdraw-wrong-owner", [unstake(CFG, { market: MKT, receipt: bobRec.kp.publicKey, owner: stranger.publicKey, destToken: strangerTok, burnShares: 1n })], [stranger], 111, "a stranger signs as owner of bob's receipt (ownerMismatch)");

  // ---------------- Y: yield = donation raises cash per share (launcher Distribute does exactly Core op 24 with depositor = split PDA)
  const DON = 4_000_000n;
  const y0 = await nowStake(MKT, aliceRec.kp.publicKey), y0b = parseDex(await acct(DEX)).totalBuffer;
  await send([depositBuffer(P, V, { market: MKT, depositor: donor.publicKey, sourceToken: donorTok, amount: DON })], [donor]);
  const y1 = await nowStake(MKT, aliceRec.kp.publicKey), y1b = parseDex(await acct(DEX)).totalBuffer;
  const wantY = (y0.receipt.shares * (y0.buffer + DON)) / totalShares;
  check("Y1.donation-yield", y1.buffer === y0.buffer + DON && y1.pool.totalShares === y0.pool.totalShares && y1.cash === wantY && y1.cash >= y0.cash && y1b - y0b === DON,
    `donation ${DON}: buffer ${y0.buffer} -> ${y1.buffer}, shares const ${y1.pool.totalShares}, alice cash ${y0.cash} -> ${y1.cash} (+${y1.cash - y0.cash}; want floor(s*(B+d)/T) = ${wantY}), Dex.B +${y1b - y0b}`);
  check("Y2.cash-per-share-nondecreasing", y1.cash * y0.pool.totalShares >= y0.cash * y1.pool.totalShares && y1.buffer * y0.pool.totalShares >= y0.buffer * y1.pool.totalShares, "cross-multiplied: cash1/T1 >= cash0/T0 (staying staker never worse off on a donation)");
  await conservation("Y3.conservation-after-donation");

  // ---------------- T: trade: carol long / dave short 10 units at $100 (IM 6% => dave posts $65 for a $1000 notional)
  const pC = await newProgAcct(P, PORTFOLIO_SIZE), pD = await newProgAcct(P, PORTFOLIO_SIZE);
  await send([pC.ix, initPortfolio(P, { dex: DEX, portfolio: pC.kp.publicKey, owner: carol.publicKey }), pD.ix, initPortfolio(P, { dex: DEX, portfolio: pD.kp.publicKey, owner: dave.publicKey })], [pC.kp, carol, pD.kp, dave]);
  const DAVE_CAP = 65_000_000n, CAROL_CAP = 200_000_000n, QTY = 10_000_000n;
  await send([depositCollateral(P, V, { portfolio: pC.kp.publicKey, depositor: carol.publicKey, sourceToken: carolTok, amount: CAROL_CAP }), depositCollateral(P, V, { portfolio: pD.kp.publicKey, depositor: dave.publicKey, sourceToken: daveTok, amount: DAVE_CAP })], [carol, dave]);
  await send([trade(P, { dex: DEX, market: MKT, longPortfolio: pC.kp.publicKey, longOwner: carol.publicKey, shortPortfolio: pD.kp.publicKey, shortOwner: dave.publicKey, mode: TRADE_MODE.OPEN, qty: QTY })], [carol, dave]);
  const mT = parseMarket(await acct(MKT));
  check("T1.opened", mT.oiLong === QTY && mT.oiShort === QTY && mT.buffer === y1.buffer, `carol long / dave short ${QTY} @ ${mT.markPrice}; buffer untouched ${mT.buffer}`);
  await conservation("T2.conservation-after-trade");

  // ---------------- L: bankruptcy. Oracle (test keypair) walks +9% inside Core's clamp while nobody liquidates; dave (equity $65) loses $90
  const PRICE1 = 109_000_000n;
  await pushTo(MKT, PRICE1);
  const mP = parseMarket(await acct(MKT));
  const daveLoss = (QTY * (PRICE1 - PRICE0)) / 1_000_000n, daveEq = DAVE_CAP;   // no fee, no funding: equity = capital (free + locked)
  const expectedSf = daveLoss > daveEq ? daveLoss - daveEq : 0n;
  check("L0.oracle-moved", mP.markPrice === PRICE1 && mP.statusName === "Active", `oracle walked ${mP.markPrice === PRICE1 ? "to" : "NOT to"} ${PRICE1} (clamped, one update per slot); dave loss ${U(daveLoss)} vs equity ${U(daveEq)} => expected shortfall ${U(expectedSf)}`);
  const pre = { m: parseMarket(await acct(MKT)), d: parseDex(await acct(DEX)), a: await nowStake(MKT, aliceRec.kp.publicKey), b: await nowStake(MKT, bobRec.kp.publicKey), liq: await tokBal(liqTok) };
  await send([liquidate(P, V, { market: MKT, portfolio: pD.kp.publicKey, liquidatorToken: liqTok, mode: 0 })], []);
  const post = { m: parseMarket(await acct(MKT)), d: parseDex(await acct(DEX)), a: await nowStake(MKT, aliceRec.kp.publicKey), b: await nowStake(MKT, bobRec.kp.publicKey), liq: await tokBal(liqTok) };
  const debit = pre.m.buffer - post.m.buffer, cum = (post.m.cumBadDebtPaid - pre.m.cumBadDebtPaid) & ((1n << 64n) - 1n);
  const wantDebit = expectedSf < pre.m.buffer ? expectedSf : pre.m.buffer;
  check("L1.buffer-debited-by-shortfall", debit === wantDebit && cum === debit && pre.d.totalBuffer - post.d.totalBuffer === debit && post.m.statusName === "Active",
    `liquidate(mode 0) dave: Market.buffer ${pre.m.buffer} -> ${post.m.buffer} (debit ${debit}, want min(shortfall ${expectedSf}, buffer)), cumBadDebtPaid +${cum}, Dex.B -${pre.d.totalBuffer - post.d.totalBuffer}, status ${post.m.statusName}, liquidator fee ${post.liq - pre.liq}`);
  // pro-rata: every share lost the same fraction: cash' = floor(s*B'/T)
  const wantA = (pre.a.receipt.shares * post.m.buffer) / totalShares, wantB = (pre.b.receipt.shares * post.m.buffer) / totalShares;
  check("L2.pro-rata-loss", post.a.cash === wantA && post.b.cash === wantB && post.a.pool.totalShares === pre.a.pool.totalShares,
    `alice cash ${pre.a.cash} -> ${post.a.cash} (lost ${pre.a.cash - post.a.cash}), bob cash ${pre.b.cash} -> ${post.b.cash} (lost ${pre.b.cash - post.b.cash}); shares unchanged; loss shares ${((Number(pre.a.cash - post.a.cash) / Number(debit)) * 100).toFixed(2)}% / ${((Number(pre.b.cash - post.b.cash) / Number(debit)) * 100).toFixed(2)}% of the ${debit} debit (stakes ${U(STAKE_A)} / ${U(STAKE_B)})`);
  check("L3.loss-bounded", (pre.a.cash - post.a.cash) + (pre.b.cash - post.b.cash) <= debit && post.a.cash + post.b.cash <= post.m.buffer, `Σ staker loss ${(pre.a.cash - post.a.cash) + (pre.b.cash - post.b.cash)} <= debit ${debit} (rest = dead shares' share); Σ staker cash ${post.a.cash + post.b.cash} <= buffer ${post.m.buffer}`);
  await conservation("L4.conservation-after-bad-debt");
  check("L5.winner-paid", post.m.realizedPool >= pre.m.realizedPool, `realizedPool ${pre.m.realizedPool} -> ${post.m.realizedPool} (Core pays the winner from loser capital + buffer charge)`);

  // ---------------- X: the queued exits take the loss; payout = min(live, request cap)
  const unlockB = parseModuleInsReceipt(await acct(bobRec.kp.publicKey)).withdrawUnlockSlot, unlockA = parseModuleInsReceipt(await acct(aliceRec.kp.publicKey)).withdrawUnlockSlot;
  const nowSlot = BigInt(await conn.getSlot("confirmed"));
  console.log(`waiting for the withdraw delay: now ${nowSlot}, unlock bob ${unlockB} alice ${unlockA}`);
  await waitSlot((unlockA > unlockB ? unlockA : unlockB) + 1n);
  for (const [name, who, rec, tok, stakeAmt, id] of [["bob", bob, bobRec, bobTok, STAKE_B, "X1"], ["alice", alice, aliceRec, aliceTok, STAKE_A, "X2"]] as const) {
    const r = parseModuleInsReceipt(await acct(rec.kp.publicKey)), pl = parseInsPool(await acct(POOL)), mk = parseMarket(await acct(MKT));
    const pred = insQueuedWithdrawPayout(pl, r, r.pendingWithdrawShares, mk.buffer);
    const before = await tokBal(tok), bufBefore = mk.buffer;
    await send([unstake(CFG, { market: MKT, receipt: rec.kp.publicKey, owner: who.publicKey, destToken: tok, burnShares: r.pendingWithdrawShares })], [who]);
    const got = (await tokBal(tok)) - before, after = parseMarket(await acct(MKT));
    check(`${id}.${name}-queued-exit-takes-loss`, got === pred.payout && got < stakeAmt && got === (r.pendingWithdrawShares * bufBefore) / pl.totalShares && bufBefore - after.buffer === got,
      `${name} exit: paid ${got} == min(live ${pred.live}, cap ${r.exitCapPayout}-pro-rata) of stake ${stakeAmt}; bad debt cost ${stakeAmt - got}; Market.buffer -${bufBefore - after.buffer}`);
    await conservation(`${id}.conservation-after-${name}-exit`);
  }
  await send([closeStakeReceipt(CFG, { receipt: bobRec.kp.publicKey, owner: bob.publicKey }), closeStakeReceipt(CFG, { receipt: aliceRec.kp.publicKey, owner: alice.publicKey })], [bob, alice]);
  { const pl = parseInsPool(await acct(POOL)), mk = parseMarket(await acct(MKT));
    check("X3.only-dead-shares-left", pl.totalShares === STAKE_DEAD_SHARES, `pool shares ${pl.totalShares} == dead ${STAKE_DEAD_SHARES}; ${mk.buffer} atoms of buffer belong to the dead shares forever (IM:149)`); }

  // ---------------- E: buffer exhaustion on a second market: stakers lose at most their stake; the market winds down (K:810-813)
  {
    const E = await birth(); await send(E.ixs, E.signers);
    const EM = E.mkt.publicKey, eRec = await newProgAcct(IM, STAKE_RECEIPT_SIZE), ESTAKE = 10_000_000n;
    await send([eRec.ix, stake(CFG, { market: EM, receipt: eRec.kp.publicKey, owner: alice.publicKey, sourceToken: aliceTok, amount: ESTAKE, freshReceipt: true })], [eRec.kp, alice]);
    const eC = await newProgAcct(P, PORTFOLIO_SIZE), eD = await newProgAcct(P, PORTFOLIO_SIZE);
    await send([eC.ix, initPortfolio(P, { dex: DEX, portfolio: eC.kp.publicKey, owner: carol.publicKey }), eD.ix, initPortfolio(P, { dex: DEX, portfolio: eD.kp.publicKey, owner: dave.publicKey })], [eC.kp, carol, eD.kp, dave]);
    await send([depositCollateral(P, V, { portfolio: eC.kp.publicKey, depositor: carol.publicKey, sourceToken: carolTok, amount: CAROL_CAP }), depositCollateral(P, V, { portfolio: eD.kp.publicKey, depositor: dave.publicKey, sourceToken: daveTok, amount: DAVE_CAP })], [carol, dave]);
    await send([trade(P, { dex: DEX, market: EM, longPortfolio: eC.kp.publicKey, longOwner: carol.publicKey, shortPortfolio: eD.kp.publicKey, shortOwner: dave.publicKey, mode: TRADE_MODE.OPEN, qty: QTY })], [carol, dave]);
    await pushTo(EM, PRICE1);
    const e0 = parseMarket(await acct(EM));
    await send([liquidate(P, V, { market: EM, portfolio: eD.kp.publicKey, liquidatorToken: liqTok, mode: 0 })], []);
    const e1 = parseMarket(await acct(EM)), es = await nowStake(EM, eRec.kp.publicKey);
    const cumE = (e1.cumBadDebtPaid - e0.cumBadDebtPaid) & ((1n << 64n) - 1n);
    check("E1.buffer-exhausted", e0.buffer === ESTAKE && e1.buffer === 0n && cumE === ESTAKE && es.cash === 0n && es.receipt.shares === ESTAKE - STAKE_DEAD_SHARES,
      `buffer ${e0.buffer} -> ${e1.buffer}, cumBadDebtPaid +${cumE} (== buffer: charge = min(shortfall ${expectedSf}, buffer)), staker cash ${es.cash} of stake ${ESTAKE} (max loss = stake)`);
    check("E2.market-winds-down", e1.statusName === "WindDown", `empty buffer + shortfall => market status ${e1.statusName} (Core K:810-813)`);
    { const r3 = await newProgAcct(IM, STAKE_RECEIPT_SIZE);
      await expectFail("E3.deposit-after-wind-down", [r3.ix, stake(CFG, { market: EM, receipt: r3.kp.publicKey, owner: bob.publicKey, sourceToken: bobTok, amount: 5_000_000n, freshReceipt: true })], [r3.kp, bob], 101, "new stake refused on a non-ACTIVE market (IM requires STATUS_ACTIVE: invalidStatus)"); }
    await conservation("E4.conservation-after-exhaustion");
  }

  const failed = rows.filter((x) => !x.ok).length;
  const res = { im: IM.toBase58(), market: MKT.toBase58(), pool: POOL.toBase58(), mutant: MUTANT, rows, passed: rows.length - failed, failed };
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(res, null, 1));
  console.log(`\nSTAKE E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nSTAKE E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
