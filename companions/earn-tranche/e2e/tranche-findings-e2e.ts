/**
 * earn-tranche FINDINGS e2e (council lean-earn-r1): every finding is a row that states the SAFE behaviour.
 * ABI=1 runs it on the reviewed ELF c5aae797 (fail-first: the finding rows must go RED there), ABI=2 on the fixed v2 ELF
 * (GREEN). Same stack as tranche-e2e.ts: Toly's unmodified Lean programs on a local surfpool, his PercolatorVault.
 * The reviewers' attack rows (ATK1-ATK5, risk R1-R3) are regressions here: F1 (burn freeze), F2 (lockup), F5 (slot hold).
 * Env: as tranche-e2e.ts, plus ABI (1|2) and FAKE_PV (a second deployment of Toly's PercolatorVault ELF, for F6).
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { Keypair, PublicKey, SystemProgram, TransactionInstruction } from "@solana/web3.js";
import {
  TOKEN_PROGRAM_ID, createBurnInstruction, createTransferInstruction, createApproveInstruction, createInitializeAccount3Instruction,
} from "@solana/spl-token";
import { parsePvVault, parseDex, pvInitVault, deriveVaultAuthority, PV_VAULT_SIZE, PORTFOLIO_SIZE } from "../../../work/percolator-cli-local/src/lean/index.js";
import { LEAN_CODE } from "../../../work/percolator-cli-local/src/lean/abi.js";
import { U } from "../../../work/percolator-cli-local/scripts/_lean-lib.js";
import {
  conn, mani, P, DEX, MINT, TP, PV, VAULT, DEXV, funder, rows, check, acct, tokBal, supply, say, send, customOf, expectFail, cuRows,
  closed, near, mkUser, shareAta, waitSlot, goto,
} from "./lib.js";
import {
  ABI, ELF_V, isV2, makeTranche, initIxs, snap, cfgOf, depositIxs, doDeposit, requestIxs, launchIxs, closeIx, completeIxs, cancelIxs, syncIxs,
  unlockOf, parseTicketAny, TERR, Class, model, type Tranche, type User,
} from "./ops.js";
import * as v2 from "../client/tranche.js";

const D = (x: number) => BigInt(Math.round(x * 1e6));
async function expectLand(id: string, ixs: TransactionInstruction[], signers: Keypair[], why: string): Promise<boolean> {
  try { await send(ixs, signers); check(id, true, `${why}: landed`); return true; }
  catch (e: any) { check(id, false, `${why}: REFUSED with ${customOf(e) ?? String(e?.message ?? e).slice(0, 160)}`); return false; }
}
async function tryLand(ixs: TransactionInstruction[], signers: Keypair[]): Promise<string> {
  try { await send(ixs, signers); return "landed"; } catch (e: any) { return `refused ${customOf(e) ?? String(e?.message ?? e).slice(0, 80)}`; }
}
async function conservation(id: string) {
  const d = parseDex((await acct(DEX))!); const spl = await tokBal(DEXV);
  const sum = d.totalCapital + d.totalInsurance + d.totalResidual + d.totalRewards + d.totalBuffer;
  check(id, spl === d.vaultBalance && sum === d.vaultBalance, `SPL ${spl} == V ${d.vaultBalance} == C+I+R+F+B ${sum}`);
}
/** v2: the class ledger equals the live count (supply + dead + pending); v1: supply + dead == shares */
async function ledgerOk(t: Tranche) {
  const s = await snap(t), c = s.cfg;
  return s.sSupply + c.seniorDead + c.pendSenior === c.seniorShares && s.jSupply + c.juniorDead + c.pendJunior === c.juniorShares;
}
const P0 = { target: 3000n, minBps: 1000n, wd: 300n, window: 150n };

async function main() {
  console.log(`tranche FINDINGS e2e ABI ${ABI}: RPC core ${P.toBase58()} PV ${PV.toBase58()} vault ${VAULT.toBase58()} tranche ${TP.toBase58()}`);
  {
    const prog = await acct(P); const pdd = await acct(new PublicKey(prog.subarray(4, 36)));
    const want = LEAN_CODE.percolator; const sha = crypto.createHash("sha256").update(pdd.subarray(45, 45 + want.len)).digest("hex");
    check("C0.core-hash", sha === want.sha256, `on-chain Core programdata sha256 ${sha.slice(0, 16)}… ${sha === want.sha256 ? "==" : "!="} certified (d8dee78)`);
    const vprog = await acct(PV); const vpd = await acct(new PublicKey(vprog.subarray(4, 36))); const vw = LEAN_CODE.percolator_vault;
    check("C0.vault-hash", crypto.createHash("sha256").update(vpd.subarray(45, 45 + vw.len)).digest("hex") === vw.sha256, `on-chain PercolatorVault == certified ${vw.sha256.slice(0, 16)}…`);
  }
  await conservation("C1.conservation-start");
  const v0 = parsePvVault((await acct(VAULT))!);
  say(`PV vault: lockup ${v0.lockupSlots}, withdrawDelay ${v0.withdrawDelaySlots}`);
  const stranger = await mkUser(0n);

  // ---------------- P (v2): the pins singleton (council #6). Only the upgrade authority (funder deployed the program).
  if (isV2) {
    await expectFail("P0.init-pins-by-stranger", [v2.initPins(TP, { authority: stranger.kp.publicKey, percolator: P, pvProgram: PV })], [stranger.kp], TERR.notUpgradeAuth, "InitPins signed by a stranger");
    await send([v2.initPins(TP, { authority: funder.publicKey, percolator: P, pvProgram: PV })], []);
    const pins = v2.parsePins((await acct(v2.derivePins(TP)[0]))!);
    check("P1.init-pins", !!pins && pins.percolator.equals(P) && pins.pvProgram.equals(PV), `pins PDA ${v2.derivePins(TP)[0].toBase58().slice(0, 8)}…: Core ${P.toBase58().slice(0, 8)}…, PV ${PV.toBase58().slice(0, 8)}…`);
    let landed = true; try { await send([v2.initPins(TP, { authority: funder.publicKey, percolator: P, pvProgram: stranger.kp.publicKey })], []); } catch { landed = false; }
    check("P2.re-pin-refused", !landed && v2.parsePins((await acct(v2.derivePins(TP)[0]))!)!.pvProgram.equals(PV), `second InitPins ${landed ? "LANDED" : "refused"}; pins unchanged`);
  }

  // ---------------- F6: a tranche over a PercolatorVault deployment that is not Toly's pinned one must be refused
  if (process.env.FAKE_PV) {
    const FPV = new PublicKey(process.env.FAKE_PV);
    const vKp = Keypair.generate(), lpKp = Keypair.generate(), feeKp = Keypair.generate(), [vAuth] = deriveVaultAuthority(FPV, vKp.publicKey);
    const rent = (n: number) => conn.getMinimumBalanceForRentExemption(n);
    await send([
      SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: vKp.publicKey, lamports: await rent(PV_VAULT_SIZE), space: PV_VAULT_SIZE, programId: FPV }),
      SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: lpKp.publicKey, lamports: await rent(PORTFOLIO_SIZE), space: PORTFOLIO_SIZE, programId: P }),
      SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: feeKp.publicKey, lamports: await rent(165), space: 165, programId: TOKEN_PROGRAM_ID }),
      createInitializeAccount3Instruction(feeKp.publicKey, MINT, vAuth),
      pvInitVault(FPV, { vault: vKp.publicKey, payer: funder.publicKey, dex: DEX, vaultPortfolio: lpKp.publicKey, vaultFeeTok: feeKp.publicKey, percolatorProgram: P,
        matcherProgram: new PublicKey(mani.ammVault.matcherProgram), lockupSlots: 0n, depositCap: 0n, minDeposit: 1_000_000n,
        allowedMarketIds: ["BTC", "ETH"].map((s) => BigInt(mani.markets[s].marketId)), withdrawDelaySlots: 300n })], [vKp, lpKp, feeKp], 600_000);
    say(`fake PV ${FPV.toBase58()} (Toly's PV ELF at another address): vault ${vKp.publicKey.toBase58().slice(0, 8)}… initialised`);
    const ft = await makeTranche("fake", P0, { init: false, pvProg: FPV, vault: vKp.publicKey, pfl: lpKp.publicKey });
    await expectFail("F6.init-over-unpinned-pv-refused", await initIxs(ft, P0), [ft.cfgKp, ft.receiptKp], TERR.badPins ?? 1103,
      "InitTranche whose pvProg is a second PercolatorVault deployment (creator-supplied, not Toly's pinned id)");
  } else check("F6.init-over-unpinned-pv-refused", false, "FAKE_PV not deployed by the harness");

  const alice = await mkUser(1_000_000_000n), bob = await mkUser(1_000_000_000n), carol = await mkUser(1_000_000_000n), mallory = await mkUser(100_000_000n), dave = await mkUser(1_000_000_000n);

  // ---------------- F1: an external SPL Burn must never freeze a class (council #1, attacker ATK4/ATK5)
  {
    const B = await makeTranche("B", P0);
    const bJ = await shareAta(bob.kp, B.jMint), aS = await shareAta(alice.kp, B.sMint), mJ = await shareAta(mallory.kp, B.jMint), mS = await shareAta(mallory.kp, B.sMint);
    await doDeposit(B, bob, bJ, Class.junior, D(10)); await doDeposit(B, alice, aS, Class.senior, D(20));
    await doDeposit(B, mallory, mJ, Class.junior, D(1)); await doDeposit(B, mallory, mS, Class.senior, D(1));
    const b0 = await snap(B);
    await send([createBurnInstruction(mJ, B.jMint, mallory.kp.publicKey, 1n), createBurnInstruction(mS, B.sMint, mallory.kp.publicKey, 1n)], [mallory.kp]);
    say(`mallory burned 1 junior + 1 senior share unit with plain SPL Burns: junior supply ${b0.jSupply} -> ${await supply(B.jMint)}`);
    const tJ = Keypair.generate(), tS = Keypair.generate();
    { const t = await requestIxs(B, bob, bJ, tJ, Class.junior, 1_000_000n); await expectLand("F1.junior-exit-after-burn", t.ixs, t.signers, "bob's junior RequestExit after a stranger burned 1 junior unit"); }
    { const d = await depositIxs(B, bob, bJ, Class.junior, D(1)); await expectLand("F1.junior-deposit-after-burn", d.ixs, d.signers, "junior deposit after the burn"); }
    { const t = await requestIxs(B, alice, aS, tS, Class.senior, 1_000_000n); await expectLand("F1.senior-exit-after-burn", t.ixs, t.signers, "alice's senior RequestExit after a stranger burned 1 senior unit"); }
    const b1 = await snap(B);
    check("F1.burn-is-donation", (await ledgerOk(B)) && b1.cfg.juniorShares === b1.jSupply + b1.cfg.juniorDead + b1.cfg.pendJunior,
      `class count = live supply + dead + pending: junior ${b1.jSupply}+${b1.cfg.juniorDead}+${b1.cfg.pendJunior} == ${b1.cfg.juniorShares}, senior ${b1.sSupply}+${b1.cfg.seniorDead}+${b1.cfg.pendSenior} == ${b1.cfg.seniorShares}`);
    if (isV2) {
      await expectLand("F1.cancel-after-burn", [...await cancelIxs(B, tJ.publicKey, bob, bJ, Class.junior), ...await cancelIxs(B, tS.publicKey, alice, aS, Class.senior)], [bob.kp, alice.kp], "both tickets cancelled (shares re-minted 1:1)");
      check("F1.ledger-after-cancel", await ledgerOk(B), "ledger == live count after the cancels");
    }
  }

  // ---------------- F5 + F2 on tranche A: the exit queue cannot be held, and no deposit can keep a matured exit shut
  const A = await makeTranche("A", P0);
  const bJ = await shareAta(bob.kp, A.jMint), aS = await shareAta(alice.kp, A.sMint), cS = await shareAta(carol.kp, A.sMint), mJ = await shareAta(mallory.kp, A.jMint);
  await doDeposit(A, bob, bJ, Class.junior, D(20)); await doDeposit(A, alice, aS, Class.senior, D(50)); await doDeposit(A, carol, cS, Class.senior, D(10));
  await doDeposit(A, mallory, mJ, Class.junior, D(2));
  const tC = Keypair.generate(), tC2 = Keypair.generate(), tB = Keypair.generate(), tA = Keypair.generate();
  const cHalf = (await tokBal(cS)) / 2n;
  { const t = await requestIxs(A, carol, cS, tC, Class.senior, cHalf); await send(t.ixs, t.signers); }
  const reqSlot = BigInt(await conn.getSlot("confirmed"));
  let bobTicket = false, aliceTicket = false;
  { const t = await requestIxs(A, bob, bJ, tB, Class.junior, 2_000_000n); bobTicket = await expectLand("F5.second-ticket-while-one-open", t.ixs, t.signers, "bob queues an exit while carol's ticket is open (ATK2: v1 allowed one ticket per tranche)"); }
  { // carol cancels and re-requests in ONE transaction (the slot-hold attack): another holder must still be able to exit
    const t = await requestIxs(A, carol, cS, tC2, Class.senior, cHalf);
    const c = await cancelIxs(A, tC.publicKey, carol, cS, Class.senior);
    say(`carol cancel + re-request in one tx: ${await tryLand([...c, ...t.ixs], t.signers)}`);
    const ta = await requestIxs(A, alice, aS, tA, Class.senior, D(5));
    aliceTicket = await expectLand("F5.queue-not-held-by-cancel-rerequest", ta.ixs, ta.signers, "alice queues an exit after carol's cancel + re-request in one transaction");
  }
  const carolTicket = (await acct(tC2.publicKey)) && parseTicketAny((await acct(tC2.publicKey))!) ? tC2 : tC;

  // F (all live seniors exit, for F4) and D (junior ticket across a loss, for F3): request now so every ticket matures together
  const F = await makeTranche("F", P0);
  const dJF = await shareAta(dave.kp, F.jMint), cSF = await shareAta(carol.kp, F.sMint);
  await doDeposit(F, dave, dJF, Class.junior, D(20)); await doDeposit(F, carol, cSF, Class.senior, D(10));
  const tF = Keypair.generate();
  { const t = await requestIxs(F, carol, cSF, tF, Class.senior, await tokBal(cSF)); await send(t.ixs, t.signers); }
  const Dt = await makeTranche("D", P0);
  const dJD = await shareAta(dave.kp, Dt.jMint), aSD = await shareAta(alice.kp, Dt.sMint);
  await doDeposit(Dt, dave, dJD, Class.junior, D(20)); await doDeposit(Dt, alice, aSD, Class.senior, D(50));
  const tD = Keypair.generate();
  const dShares = ((await tokBal(dJD)) * 7n) / 10n;   // 70% of the junior: within the 10% cover (v1 request cover and v2 free cover)
  { const t = await requestIxs(Dt, dave, dJD, tD, Class.junior, dShares); await send(t.ixs, t.signers); }
  const dReq = parseTicketAny((await acct(tD.publicKey))!)!;
  say(`D: dave's junior ticket ${dShares} shares, claim ${U(dReq.claim)}`);
  if (isV2) {
    for (const t of [A, F, Dt]) await send(await launchIxs(t), []);
    const ca = await cfgOf(A);
    const launchSlot = BigInt(parseInt((await acct(A.cfg)).readBigUInt64LE(456).toString()));
    check("F2.batch-launched", ca.batchActive === 1n && ca.batchEligible === ca.openTickets && ca.openTickets === 3n && ca.batchUnlock >= launchSlot + 300n,
      `A: one batch for ${ca.openTickets} tickets (eligible ${ca.batchEligible}), launched at ${launchSlot}, unlock ${ca.batchUnlock} (>= launch + max(PV delay, wd) = +300)`);
    { const tl = Keypair.generate(), t = await requestIxs(A, bob, bJ, tl, Class.junior, 1_000_000n); await send(t.ixs, t.signers);
      await expectFail("F2.late-ticket-not-eligible", await completeIxs(A, tl.publicKey, bob.kp.publicKey, bob.usdc, Class.junior), [], TERR.notEligible, "a ticket requested after the launch rides in the NEXT batch");
      await send(await cancelIxs(A, tl.publicKey, bob, bJ, Class.junior), [bob.kp]); }
    await expectFail("F2.complete-before-unlock", await completeIxs(A, carolTicket.publicKey, carol.kp.publicKey, carol.usdc, Class.senior), [], TERR.delayActive, "CompleteExit before the batch unlock (E5)");
    await expectFail("F2.close-while-tickets-pending", [closeIx(A)], [], TERR.batchOpen, "CloseBatch before every eligible ticket is done and before U + W");
    { const d = await depositIxs(A, mallory, mJ, Class.junior, D(1)); await expectLand("F2.deposit-in-window", d.ixs, d.signers, "deposit early in the batch (slot + lockup < U) lands"); }
  }
  const unlock = await unlockOf(A, carolTicket.publicKey);
  await waitSlot(unlock + 2n, `A exits unlock ${unlock}`);
  // the attack: a stranger's $1 deposit right after the exits matured (ATK1, risk R2)
  { const d = await depositIxs(A, mallory, mJ, Class.junior, D(1)); const r = await tryLand(d.ixs, d.signers); say(`mallory's $1 deposit after maturity: ${r}`);
    if (isV2) check("F2.deposit-at-maturity-refused", r === `refused ${TERR.depositWindow}`, `a deposit within PV's lockup of the batch unlock is refused (${r})`); }
  let carolPaid = 0n;
  { const u0 = await tokBal(carol.usdc);
    let ok = false, landSlot = 0n;
    try { const sig = await send(await completeIxs(A, carolTicket.publicKey, carol.kp.publicKey, carol.usdc, Class.senior), []); ok = true;
      landSlot = BigInt((await conn.getTransaction(sig, { commitment: "confirmed", maxSupportedTransactionVersion: 0 }))?.slot ?? 0);
      check("F2.complete-after-stranger-deposit", true, "carol's matured exit right after a stranger's deposit (ATK1): landed");
    } catch (e: any) { check("F2.complete-after-stranger-deposit", false, `carol's matured exit right after a stranger's deposit (ATK1): REFUSED with ${customOf(e) ?? String(e?.message ?? e).slice(0, 160)}`); }
    carolPaid = (await tokBal(carol.usdc)) - u0;
    // council r2 #6: the bound is checked at the slot the completion LANDED in (the transaction's own slot), no harness slack
    const M = 300n + 1n, bound = reqSlot + 2n * M + 150n + 1n;
    check("F2.exit-time-bounded", ok && landSlot > 0n && landSlot <= bound, `carol requested at ${reqSlot}, paid ${U(carolPaid)} in the transaction of slot ${landSlot} (bound r + 2M + W + 1 = ${bound}, no slack)`); }
  { const d = await depositIxs(A, mallory, mJ, Class.junior, D(1)); say(`mallory deposits again: ${await tryLand(d.ixs, d.signers)}`); }
  if (bobTicket) await expectLand("F2.second-exit-after-redeposit", await completeIxs(A, tB.publicKey, bob.kp.publicKey, bob.usdc, Class.junior), [], "bob's exit of the same batch after the stranger re-deposited (ATK3)");
  else check("F2.second-exit-after-redeposit", false, "bob could not queue an exit at all (F5)");
  if (aliceTicket) await expectLand("F2.third-exit", await completeIxs(A, tA.publicKey, alice.kp.publicKey, alice.usdc, Class.senior), [], "alice's exit of the same batch");
  if (isV2) {
    const ca = await cfgOf(A);
    check("F2.batch-drained", ca.batchEligible === 0n && ca.openTickets === 0n && ca.pendSenior === 0n && ca.pendJunior === 0n, `eligible ${ca.batchEligible}, open ${ca.openTickets}, pending ${ca.pendSenior}/${ca.pendJunior}`);
    { const d = await depositIxs(A, mallory, mJ, Class.junior, D(1));
      await expectLand("F2.close-then-deposit", [closeIx(A), ...d.ixs], d.signers, "a depositor closes the drained batch and deposits in one transaction"); }
    check("F2.ledger", await ledgerOk(A), "ledger == live count");
  }

  // ---------------- F8: nobody can deposit with someone else's tokens (council #8: the shared staging account)
  if (isV2) {
    await send([createApproveInstruction(alice.usdc, A.pda, alice.kp.publicKey, D(1))], [alice.kp]);   // a lingering approval
    const d = await depositIxs(A, mallory, mJ, Class.junior, D(1), { noFunding: true, fromTok: alice.usdc });
    await expectFail("F8.no-foreign-token-claim", d.ixs, d.signers, TERR.badDestination, "mallory's Deposit pulling from alice's token account (alice approved the PDA)");
  } else {
    await send([createTransferInstruction(dave.usdc, A.trTok, dave.kp.publicKey, D(1))], [dave.kp]);    // a stray transfer into the staging account
    const d = await depositIxs(A, mallory, mJ, Class.junior, D(1), { noFunding: true });
    await expectFail("F8.no-foreign-token-claim", d.ixs, d.signers, TERR.navMismatch, "mallory's Deposit without a transfer, claiming dave's stray 1 USDC in the staging account");
  }

  // ---------------- F: carol's senior exit (all live senior shares) completes; then only dead senior shares remain
  {
    await waitSlot((await unlockOf(F, tF.publicKey)) + 2n, "F exit unlock");
    const ok = await expectLand("F4.senior-all-exit", await completeIxs(F, tF.publicKey, carol.kp.publicKey, carol.usdc, Class.senior), [], "carol exits all her live senior shares of F");
    if (isV2 && ok) await send([closeIx(F)], []);
    const f = await snap(F);
    say(`F after the senior exit: senior supply ${f.sSupply}, shares ${f.cfg.seniorShares} (dead ${f.cfg.seniorDead}), claim ${U(f.cfg.seniorClaim)}`);
  }
  // E: a tiny senior next to a large junior
  const E = await makeTranche("E", { ...P0, minBps: 0n });
  const dJE = await shareAta(dave.kp, E.jMint), mSE = await shareAta(mallory.kp, E.sMint);
  await doDeposit(E, dave, dJE, Class.junior, D(100)); await doDeposit(E, mallory, mSE, Class.senior, 2_000n);

  // ---------------- F4: a real vault GAIN (council #4): pro-rata bump; no bump to dead-only seniors
  for (const t of [E, F]) await send(await syncIxs(t), []);
  const e0 = await snap(E), f0 = await snap(F);
  goto("-3.0", "+3.0", "F4");
  for (const t of [E, F]) await send(await syncIxs(t), []);
  const e1 = await snap(E), f1 = await snap(F);
  { const gain = e1.nav > e0.cfg.hwNav ? e1.nav - e0.cfg.hwNav : 0n, bump = e1.cfg.seniorClaim - e0.cfg.seniorClaim;
    check("F4.gain-seen", gain > 0n, `E NAV ${U(e0.nav)} -> ${U(e1.nav)} (gain above hw ${U(gain)})`);
    check("F4.small-senior-bump-prorata", bump * e0.cfg.hwNav <= gain * e0.cfg.seniorClaim + e0.cfg.hwNav,
      `E: senior claim ${e0.cfg.seniorClaim} atoms of NAV ${U(e0.cfg.hwNav)}; gain ${U(gain)}: bump ${bump} atoms (pro-rata cap ${gain * e0.cfg.seniorClaim / (e0.cfg.hwNav || 1n)})`);
    check("F4.junior-gets-prorata", (gain - bump) * e0.cfg.hwNav + e0.cfg.hwNav >= gain * (e0.cfg.hwNav - e0.cfg.seniorClaim),
      `E: the junior keeps ${U(gain - bump)} of the ${U(gain)} gain (>= its pro-rata share)`); }
  check("F4.dead-only-no-bump", f1.nav > f0.cfg.hwNav && f1.cfg.seniorClaim === f0.cfg.seniorClaim,
    `F (live senior supply ${f1.sSupply}): NAV ${U(f0.nav)} -> ${U(f1.nav)} > hw ${U(f0.cfg.hwNav)}; senior claim ${f0.cfg.seniorClaim} -> ${f1.cfg.seniorClaim}`);

  // ---------------- F3: a junior exit ticket keeps junior-first exposure through a loss; seniors stay whole (council #3)
  {
    await send(await syncIxs(Dt), []);
    const d0 = await snap(Dt);
    goto("+7.0", "-7.0", "F3");
    await send(await syncIxs(Dt), []);
    const d1 = await snap(Dt);
    // the waterfall value of the ticket's shares at the loss, with the ticket counted in its class (v2 semantics; computed
    // from the raw PV state for both ABIs): NAV over ALL receipt shares, junior = NAV - min(NAV, C)
    const navAll = model.pvValue(d1.recSh, d1.cap, d1.totSh), vjAll = model.juniorVal(navAll, d1.cfg.seniorClaim);
    const jTot = isV2 ? d1.cfg.juniorShares : d1.cfg.juniorShares + dShares;
    const fair = model.exit(dShares, jTot, vjAll);
    say(`D after the loss: NAV(all) ${U(navAll)}, claim ${U(d1.cfg.seniorClaim)}, junior(all) ${U(vjAll)}; ticket's waterfall share ${U(fair)} (claim ${U(dReq.claim)})`);
    await waitSlot((await unlockOf(Dt, tD.publicKey)) + 2n, "D exit unlock");
    const u0 = await tokBal(dave.usdc);
    // v4 (council r3 #2): a ticket paid below its claim (here the loss took 36% of it) is settled by its owner, not a stranger
    const own4 = isV2 && ELF_V >= 4;
    await expectLand("F3.junior-ticket-completes", await completeIxs(Dt, tD.publicKey, dave.kp.publicKey, dave.usdc, Class.junior, own4 ? { ownerSigns: true } : {}), own4 ? [dave.kp] : [], "dave's junior ticket after the loss");
    const paid = (await tokBal(dave.usdc)) - u0, d2 = await snap(Dt);
    check("F3.junior-ticket-paid-le-waterfall-share", paid <= fair + fair / 1000n + 2n,
      `dave paid ${U(paid)} <= his junior class share ${U(fair)} after the loss (v1 paid PV pro-rata: the loss moved to the seniors)`);
    check("F3.seniors-whole", d2.cfg.seniorClaim === d0.cfg.seniorClaim && d2.vs === d0.cfg.seniorClaim,
      `senior claim ${U(d0.cfg.seniorClaim)} -> ${U(d2.cfg.seniorClaim)}, senior value ${U(d2.vs)} after the junior ticket was paid (junior left ${U(d2.vj)})`);
  }
  await conservation("Z.conservation-end");
}
main().then(async () => {
  const bad = rows.filter((r) => !r.ok);
  fs.writeFileSync(process.env.OUT_JSON ?? "/tmp/tranche-findings.json", JSON.stringify({ abi: ABI, rows, failed: bad.length, cuRows }, null, 1));
  console.log(`\nABI ${ABI}: ${rows.length - bad.length} ok, ${bad.length} failed`);
  process.exit(bad.length ? 1 : 0);
}).catch((e) => { console.error("FATAL", e); fs.writeFileSync(process.env.OUT_JSON ?? "/tmp/tranche-findings.json", JSON.stringify({ abi: ABI, rows, fatal: String(e?.message ?? e) }, null, 1)); console.log(`\nABI ${ABI}: ${rows.filter((r) => r.ok).length} ok, ${rows.filter((r) => !r.ok).length} failed + FATAL`); process.exit(1); });
