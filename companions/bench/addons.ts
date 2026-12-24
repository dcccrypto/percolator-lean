/**
 * BufferTranche (junior and staker deposits, exit request, exit completion, junior release) and PositionCustody (wrap a position as an NFT,
 * trade and withdraw through it, unwrap) on the certified files. Steps follow e2e/btranche-rw-e2e.ts and e2e/custody-rw-e2e.ts.
 */
import { Keypair, PublicKey, SystemProgram } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, MINT_SIZE, ACCOUNT_SIZE, createInitializeMint2Instruction, createInitializeAccount3Instruction } from "@solana/spl-token";
import { World, U } from "../e2e/rw/world.js";
import * as core from "../core2/index.js";
import * as BT from "../client/btranche.js";
import * as V from "../client/custody.js";
import { measure, rows, type Row } from "./kit.js";
import { LaunchWorld } from "./launch.js";
import { total } from "./launch.js";

const PARAMS: BT.TrParams = { seniorGainBps: 4000n, juniorMinBps: 2000n, exitDelay: 80n, exitMode: 0n, minDeposit: 1000n, exitWindow: 20n };

export function tranchePath(w: World, X: LaunchWorld) {
  const bt = X.bt!, creator = Keypair.generate(); w.sol(creator.publicKey);
  const l = X.launch(creator, null, "market for the tranche");
  w.must([BT.initPins(bt, { authority: w.admin.publicKey, percProg: w.core, imProg: X.im, launcherProg: X.launcher })], [w.admin]);
  const acc = (k: Keypair, owner: PublicKey, size: number, payer = creator.publicKey) => core.createProgramAccount({ payer, account: k.publicKey, programId: owner, space: size, lamports: w.rent(size) });
  const cfg = Keypair.generate(), im = Keypair.generate(), [pda] = BT.deriveTranchePda(bt, cfg.publicKey), staging = w.tokenAccount(pda);
  const env: BT.TrEnv = { prog: bt, cfg: cfg.publicKey, staging, imReceipt: im.publicKey, pool: l.pool, dex: w.dex, market: l.market.publicKey, mint: w.mint, dexVault: w.vault, tokenProgram: TOKEN_PROGRAM_ID, imProg: X.im, percProg: w.core };
  X.keeperCrank(l, "tranche market");
  measure(w, "tranche: create (InitTranche)", "new tranche", [acc(cfg, bt, BT.BT_CFG_SIZE), acc(im, X.im, core.MODULE_INS_RECEIPT_SIZE), BT.initTranche({ prog: bt, cfg: cfg.publicKey, percProg: w.core, imProg: X.im, pool: l.pool, market: l.market.publicKey, dex: w.dex, mint: w.mint,
    launcherProg: X.launcher, record: l.record.publicKey, juniorOwner: creator.publicKey, staging, imReceipt: im.publicKey, tokenProgram: TOKEN_PROGRAM_ID, params: PARAMS, verify: { launcherCfg: X.lcfg.publicKey, oracleCfg: l.relay.publicKey, legs: [l.feed] } })], [cfg, im, creator], creator);
  // the creator's own (junior) money first, then stakers
  const jtok = w.tokenAccount(creator.publicKey, 100_000n * U);
  measure(w, "tranche: junior deposit", "first deposit", [BT.depositJunior(env, { owner: creator.publicKey, sourceToken: jtok, amount: 20_000n * U, imReceiptSigner: true })], [creator, im], creator);
  measure(w, "tranche: junior deposit", "later deposit", [BT.depositJunior(env, { owner: creator.publicKey, sourceToken: jtok, amount: 5_000n * U })], [creator], creator);
  const stakers: { kp: Keypair; rec: Keypair; tok: PublicKey }[] = [];
  for (let i = 0; i < 4; i++) {
    const kp = Keypair.generate(), rec = Keypair.generate(); w.sol(kp.publicKey); const tok = w.tokenAccount(kp.publicKey, 10_000n * U); stakers.push({ kp, rec, tok });
    measure(w, "tranche: staker deposit (new receipt)", i === 0 ? "first staker" : `staker ${i + 1}`, [acc(rec, bt, BT.BT_REC_SIZE, kp.publicKey),
      BT.depositSenior(env, { receipt: rec.publicKey, freshReceipt: true, owner: kp.publicKey, sourceToken: tok, amount: 1_000n * U, minShares: 0n, minJunior: 0n })], [kp, rec], kp);
  }
  measure(w, "tranche: staker deposit (existing receipt)", "second deposit", [BT.depositSenior(env, { receipt: stakers[0].rec.publicKey, freshReceipt: false, owner: stakers[0].kp.publicKey, sourceToken: stakers[0].tok, amount: 500n * U, minShares: 0n, minJunior: 0n })], [stakers[0].kp], stakers[0].kp);
  // fees and a price move land in the buffer: a sync
  const t1 = w.user(50_000n * U), t2 = w.user(50_000n * U); w.p2p(l.m, t1, t2, 300n * U);
  measure(w, "tranche: sync", "after trades", [BT.sync(env)], [], creator);
  // exit: request, wait the delay, complete
  const s = stakers[1], shares = BT.parseTrReceipt(w.data(s.rec.publicKey)).shares;
  measure(w, "tranche: request exit", "full receipt", [BT.requestExit(env, { receipt: s.rec.publicKey, owner: s.kp.publicKey, shares })], [s.kp], s.kp);
  w.slot(BT.parseTrReceipt(w.data(s.rec.publicKey)).unlock);
  const dest = w.tokenAccount(s.kp.publicKey);
  measure(w, "tranche: finish exit (CompleteExit)", "after the delay", [BT.completeExitUnsafe(env, { receipt: s.rec.publicKey, owner: s.kp.publicKey, destToken: dest })], [s.kp], s.kp);
  measure(w, "tranche: close receipt", "empty receipt", [BT.closeReceipt(bt, { receipt: s.rec.publicKey, owner: s.kp.publicKey })], [s.kp], s.kp);
  // the junior's release: the traders close, then notice, wait, withdraw
  w.p2p(l.m, t2, t1, 300n * U);
  measure(w, "tranche: junior release notice", "notice", [BT.juniorNotice(bt, cfg.publicKey, { owner: creator.publicKey, amount: 1_000n * U })], [creator], creator);
  const c = BT.parseTrCfg(w.data(cfg.publicKey)); w.slot(w.now() + 2n * PARAMS.exitDelay + 2n * PARAMS.exitWindow + 5n);
  X.keeperCrank(l, "tranche market, later");
  const jdest = w.tokenAccount(creator.publicKey);
  measure(w, "tranche: junior release (JuniorWithdraw)", "after the notice", [BT.juniorWithdrawUnsafe(env, { owner: creator.publicKey, destToken: jdest, amount: 1_000n * U })], [creator], creator);
  void c;
}

export function custodyPath(w: World, X: LaunchWorld, propFile: string) {
  const CP = X.custody!;
  w.must([V.initConfig(CP, { authority: w.admin.publicKey, percolator: w.core, dex: w.dex })], [w.admin]);
  const ms = [w.market(), w.market()];
  const holder = Keypair.generate(); w.sol(holder.publicKey);
  const other = w.user(100_000n * U);
  const wrap = (state: string, tag: Row[] | null) => {
    const rec = Keypair.generate(), pfl = Keypair.generate(), nft = Keypair.generate(), tok = Keypair.generate(), [pda, bump] = V.deriveCustodyPda(CP, rec.publicKey);
    const mk = (k: Keypair, size: number, owner: PublicKey) => SystemProgram.createAccount({ fromPubkey: holder.publicKey, newAccountPubkey: k.publicKey, lamports: w.rent(size), space: size, programId: owner });
    const a = measure(w, "custody wrap, step 1 of 2: record + NFT mint + NFT account", state, [mk(rec, V.CUSTODY_REC_SIZE, CP), mk(nft, MINT_SIZE, TOKEN_PROGRAM_ID), createInitializeMint2Instruction(nft.publicKey, 0, pda, pda, TOKEN_PROGRAM_ID),
      mk(tok, ACCOUNT_SIZE, TOKEN_PROGRAM_ID), createInitializeAccount3Instruction(tok.publicKey, nft.publicKey, holder.publicKey, TOKEN_PROGRAM_ID)], [rec, nft, tok], holder);
    const b = measure(w, "custody wrap, step 2 of 2: trading account + Open", state, [mk(pfl, core.PORTFOLIO_SIZE, w.core),
      V.open(CP, { rec: rec.publicKey, opener: holder.publicKey, percolator: w.core, custodyPda: pda, dex: w.dex, portfolio: pfl.publicKey, nftMint: nft.publicKey, openerTok: tok.publicKey, tokenProgram: TOKEN_PROGRAM_ID, bump })], [rec, pfl], holder);
    if (tag) tag.push(a.row, b.row);
    return { rec: rec.publicKey, pfl: pfl.publicKey, nft: nft.publicKey, tok: tok.publicKey, pda };
  };
  const parts: Row[] = []; const p1 = wrap("first position", parts); total("custody wrap (2 transactions)", "first position", parts);
  const p2 = wrap("second position", null);
  const h = (p: typeof p1): V.Holder => ({ rec: p.rec, holder: holder.publicKey, holderTok: p.tok, percolator: w.core, custodyPda: p.pda });
  // money in (a plain Core deposit by anybody), a trade through the wrapper, money out, unwrap
  const src = w.tokenAccount(holder.publicKey, 10_000n * U);
  w.must([w.depositIx(p1.pfl, holder, src, 2_000n * U)], [holder], holder);
  const orders = (pf: PublicKey, q: bigint) => core.passedMarkets([w.P(pf), w.P(other.pfl)], [{ market: ms[0].key, marketId: ms[0].id }]).map((x) => (x.market.equals(ms[0].key) ? { market: x.market, qty: q } : { market: x.market, qty: 0n }));
  const refresh = (pf: PublicKey) => (w.P(pf).legs.length ? [w.refreshIx(pf)] : []);
  const trade = (side: 0 | 1, q: bigint) => [...refresh(p1.pfl), ...refresh(other.pfl), V.trade(CP, h(p1), { dex: w.dex, custodyPortfolio: p1.pfl, otherPortfolio: other.pfl, otherOwner: other.key, side, orders: orders(p1.pfl, q) })];
  measure(w, "custody trade (two signers)", "open", trade(V.SIDE.CUSTODY_LONG, 10n * U), [holder, other.kp], holder);
  w.wait(2n); w.tick(ms[0], w.M(ms[0]).markPrice + w.M(ms[0]).markPrice / 500n);
  measure(w, "custody trade (two signers)", "close", trade(V.SIDE.CUSTODY_SHORT, 10n * U), [holder, other.kp], holder);
  const dest = w.tokenAccount(holder.publicKey);
  const out = (pf: typeof p1, amount: bigint) => [...refresh(pf.pfl), V.withdraw(CP, h(pf), { dex: w.dex, portfolio: pf.pfl, destTok: dest, mint: w.mint, vault: w.vault, amount, markets: core.openMarketsOf(w.P(pf.pfl)).map((x) => x.market) })];
  measure(w, "custody withdraw", "no open position", out(p1, 500n * U), [holder], holder);
  const left = w.P(p1.pfl).capital;
  measure(w, "custody withdraw", "everything", out(p1, left), [holder], holder);
  measure(w, "custody unwrap (Close)", "empty position", [V.close(CP, h(p1), { portfolio: p1.pfl, nftMint: p1.nft })], [holder], holder);
  void p2;
}
