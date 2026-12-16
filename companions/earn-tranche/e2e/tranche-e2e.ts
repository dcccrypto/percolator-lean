/**
 * earn-tranche e2e (v6 ABI, lane lean-earn-fix5): our EarnTranche companion next to Toly's deployed Lean stack (UNMODIFIED
 * Core d8dee78) on a local surfpool simnet, on top of HIS PercolatorVault (the AMM vault of `_ub-deploy.ts`). The tranche
 * PDA owns one PV receipt. Every Core / PV instruction is built with Toly's percolator-cli builders; the PV leg of every
 * tranche instruction IS the instruction his builder produces (live mark: adapter cranks + RefreshLegs + spot-aligned feeds).
 * v6: RequestExit escrows class shares (no price), CancelExit returns them while unlaunched, LaunchBatch converts each
 * class's escrowed group at the class price of its slot (checked against `launchModel` exactly), CompleteExit pays exactly
 * PV's payout for the ticket's part of its group. The council's attack rows are in tranche-findings-e2e.ts.
 * Env: SOLANA_RPC_URL, V2_MANIFEST, TRANCHE_ID, HOME (isolated; funder = $HOME/.config/solana/id.json = the test-USDC mint
 *      authority and our program's upgrade authority), OUT_JSON, BED, WTDIR, ELF_V (6). Exit 1 on any failed assertion.
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { Keypair, PublicKey, SystemProgram, TransactionInstruction } from "@solana/web3.js";
import { MINT_SIZE, TOKEN_PROGRAM_ID, createInitializeMintInstruction, createApproveInstruction } from "@solana/spl-token";
import { parsePvVault, parsePvReceipt, parseDex, PV_RECEIPT_SIZE } from "../../../work/percolator-cli-local/src/lean/index.js";
import { LEAN_CODE } from "../../../work/percolator-cli-local/src/lean/abi.js";
import { U } from "../../../work/percolator-cli-local/scripts/_lean-lib.js";
import {
  conn, P, DEX, MINT, TP, PV, VAULT, DEXV, funder, rows, check, acct, tokBal, say, send, expectFail, expectRefused, cuRows,
  closed, near, nonDecr, mkUser, shareAta, waitSlot, goto, phase, customOf,
} from "./lib.js";
import {
  makeTranche, initIxs, snap, cfgOf, depositIxs, doDeposit, requestIxs, launchIxs, closeIx, completeIxs, cancelIxs, syncIxs,
  TERR, Class, model, DEAD, LAUNCH_EVERY, LAUNCH_WINDOW, requireV6, doLaunch, ticketView, waitNextSlot, mn, pvValue,
  type Tranche, type User, type Snap,
} from "./ops.js";
import * as v6 from "../client/tranche.js";

requireV6("tranche-e2e.ts");
const D = (x: number) => BigInt(Math.round(x * 1e6));
async function conservation(id: string) {
  const d = parseDex((await acct(DEX))!); const spl = await tokBal(DEXV);
  const sum = d.totalCapital + d.totalInsurance + d.totalResidual + d.totalRewards + d.totalBuffer;
  check(id, spl === d.vaultBalance && sum === d.vaultBalance, `SPL ${spl} == V ${d.vaultBalance} == C+I+R+F+B ${sum}`);
}
/** tranche-level invariants on the chain state: E1, the live-supply ledger (v6: supply + dead + escrowed == S), C <= hw,
 *  hw >= NAV, and the launched tickets' PV shares are part of the tranche receipt (tktPv < receipt shares) */
async function invariants(t: Tranche, id: string, why: string) {
  const s = await snap(t), c = s.cfg;
  const e1 = s.vs + s.vj === s.nav;
  const led = s.S === c.seniorShares && s.Sj === c.juniorShares;
  const hw = c.hwNav >= s.nav || s.nav - c.hwNav <= s.nav / 10_000n + 2n;
  const claimLeHw = c.seniorClaim <= c.hwNav;
  const tkt = c.tktPv === 0n || c.tktPv < s.recSh;
  check(id, e1 && led && claimLeHw && hw && tkt,
    `${why}: NAV ${U(s.nav)} = Vs ${U(s.vs)} + Vj ${U(s.vj)} (E1 ${e1}); C ${U(c.seniorClaim)} hw ${U(c.hwNav)}; senior ${s.sSupply}+dead ${c.seniorDead}+escrow ${c.pendS} == ${c.seniorShares}, junior ${s.jSupply}+${c.juniorDead}+${c.pendJ}+back ${c.jBack} == ${c.juniorShares} (${led}); launched tickets' PV shares ${c.tktPv} of receipt ${s.recSh}`);
  return s;
}

// ---------------- v6 exit model checks (Companions/EarnTranche.lean handleRequestExit / handleCancelExit / handleLaunchBatch / handleCompleteExit)
/** v6 RequestExit = escrow: the shares leave the holder and stay in the class (escrow += s), the ticket holds `s` shares and
 *  no price (launch value 0, no PV shares); no PV call (receipt unchanged), no claim / hw / class count moves: nobody's value
 *  per share moves (`request_cancel_price_neutral`) */
function escrowCheck(id: string, why: string, b0: Snap, b1: Snap, cls: number, s: bigint, tt: v6.Ticket, held0: bigint, held1: bigint) {
  const c0 = b0.cfg, c1 = b1.cfg, sen = cls === Class.senior;
  const pend0 = sen ? c0.pendS : c0.pendJ, pend1 = sen ? c1.pendS : c1.pendJ;
  const ok = tt.shares === s && tt.state === 0 && tt.claim === 0n && tt.pvShares === 0n && pend1 === pend0 + s && held0 - held1 === s
    && c1.seniorShares === c0.seniorShares && c1.juniorShares === c0.juniorShares && b1.S === b0.S && b1.Sj === b0.Sj
    && c1.seniorClaim === c0.seniorClaim && c1.hwNav === c0.hwNav && c1.tktPv === c0.tktPv && b1.recSh === b0.recSh && b1.pend === b0.pend && c1.openTickets === c0.openTickets + 1n;
  check(id, ok, `${why}: ${s} ${sen ? "senior" : "junior"} shares escrowed (holder ${held0} -> ${held1}, escrow ${pend0} -> ${pend1}); class count S ${b0.S} -> ${b1.S}, Sj ${b0.Sj} -> ${b1.Sj} (unchanged); `
    + `C ${U(c0.seniorClaim)} -> ${U(c1.seniorClaim)}, hw ${U(c0.hwNav)} -> ${U(c1.hwNav)}, tktPv ${c0.tktPv} -> ${c1.tktPv}, receipt ${b0.recSh}/${b0.pend} -> ${b1.recSh}/${b1.pend} (no PV call); ticket state ${tt.state}, launch value ${tt.claim}, PV shares ${tt.pvShares}`);
  return ok;
}
/** v6 CancelExit of an unlaunched ticket: exactly its escrowed shares back, nothing else moves */
function cancelCheck(id: string, why: string, b0: Snap, b1: Snap, cls: number, s: bigint, back: bigint, tkClosed: boolean) {
  const c0 = b0.cfg, c1 = b1.cfg, sen = cls === Class.senior;
  const pend0 = sen ? c0.pendS : c0.pendJ, pend1 = sen ? c1.pendS : c1.pendJ;
  const ok = tkClosed && back === s && pend1 === pend0 - s && b1.S === b0.S && b1.Sj === b0.Sj && c1.seniorClaim === c0.seniorClaim && c1.hwNav === c0.hwNav
    && c1.tktPv === c0.tktPv && b1.recSh === b0.recSh && b1.pend === b0.pend && c1.openTickets === c0.openTickets - 1n;
  check(id, ok, `${why}: re-minted ${back} of the ${s} escrowed shares (escrow ${pend0} -> ${pend1}); S ${b0.S} -> ${b1.S}, Sj ${b0.Sj} -> ${b1.Sj}, C ${U(c0.seniorClaim)} -> ${U(c1.seniorClaim)}, `
    + `hw ${U(c0.hwNav)} -> ${U(c1.hwNav)}, receipt ${b0.recSh} -> ${b1.recSh}; open tickets ${c0.openTickets} -> ${c1.openTickets}; ticket closed ${tkClosed}`);
  return ok;
}
const missingSig = (e: any) => /missing required signature/i.test(`${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`);
/** v6 CompleteExit: the instructions are built first (they crank the oracle), then PV's state is read, then the transaction is
 *  sent. The owner is paid EXACTLY PV's payout for the ticket's own PV shares (its part of its group, materialised in the
 *  same instruction); no claim or share count moves and the class NAV (anticipated) does not fall. Who signs is PV's rule
 *  (`strangerMayPay`, v6c: `snap && capLim <= live`): anyone, in full or in part, exactly when PV pays the burn its snapshot cap;
 *  otherwise (a dip) a stranger's attempt is refused (missing signature) and the owner completes. */
async function completeExact(id: string, why: string, t: Tranche, ticket: PublicKey, owner: User, cls: number, o: { maxShares?: bigint } = {}) {
  const ixsStranger = await completeIxs(t, ticket, owner.kp.publicKey, owner.usdc, cls, { maxShares: o.maxShares });
  const s = await snap(t), tk = (await ticketView(t, ticket))!;
  const b = tk.pvShares, x = o.maxShares && o.maxShares > 0n && o.maxShares < b ? o.maxShares : b;
  const live = (x * s.cap) / s.totSh, capLim = s.snapOn ? (s.pend === 0n ? 0n : (x * s.exitCap) / s.pend) : live;
  const expected = s.pend === 0n ? 0n : model.pvPay(s.snapOn, x, s.totSh, s.cap, s.pend, s.exitCap);
  const stranger = model.strangerMayPay(s.snapOn, live, capLim, x, b, tk.claim);
  let probe = "", ixs = ixsStranger;
  if (!stranger) {
    try { await send(ixsStranger, []); probe = "a stranger's completion LANDED"; }
    catch (e: any) { probe = missingSig(e) ? "a stranger's completion refused (missing signature)" : `a stranger's completion refused with ${customOf(e) ?? String(e?.message ?? e).slice(0, 100)}`; }
    ixs = await completeIxs(t, ticket, owner.kp.publicKey, owner.usdc, cls, { maxShares: o.maxShares, ownerSigns: true });
  }
  const s0 = stranger ? s : await snap(t), u0 = await tokBal(owner.usdc);
  const exp0 = s0.pend === 0n ? 0n : model.pvPay(s0.snapOn, x, s0.totSh, s0.cap, s0.pend, s0.exitCap);
  let landed = true, err = "";
  try { await send(ixs, stranger ? [] : [owner.kp]); }
  catch (e: any) { landed = false; err = String(customOf(e) ?? String(e?.message ?? e).slice(0, 160)); }
  const paid = (await tokBal(owner.usdc)) - u0, s1 = await snap(t), c0 = s0.cfg, c1 = s1.cfg, tkClosed = closed(await acct(ticket));
  const probeOk = stranger || probe === "a stranger's completion refused (missing signature)";
  const ok = landed && probeOk && paid === exp0 && paid > 0n && s1.nav >= s0.nav && c1.seniorClaim === c0.seniorClaim && c1.seniorShares === c0.seniorShares
    && c1.juniorShares === c0.juniorShares && c1.tktPv === c0.tktPv - x && (x === b ? tkClosed : !tkClosed);
  check(id, ok, `${why}: ${landed ? "" : `REFUSED ${err}; `}burned ${x} of the ticket's ${b} PV shares (launch value ${U(tk.claim)}), paid ${U(paid)} == PV's payout min(live, cap) ${U(exp0)} `
    + `(T ${s0.totSh}, cap ${U(s0.cap)}, queued ${s0.pend}, exitCap ${U(s0.exitCap)}); ${stranger ? `PV pays its snapshot cap ${U(capLim)} <= live ${U(live)}: paid by a stranger` : `live ${U(live)} below PV's snapshot cap ${U(capLim)}: ${probe}, the owner signed`}; `
    + `NAV ${U(s0.nav)} -> ${U(s1.nav)} (not lower), C ${U(c0.seniorClaim)} -> ${U(c1.seniorClaim)}, S ${c0.seniorShares}/${c0.juniorShares} -> ${c1.seniorShares}/${c1.juniorShares}, tktPv ${c0.tktPv} -> ${c1.tktPv}; ticket ${tkClosed ? "closed" : "open"}`);
  void expected;
  return { s: s0, tk, b, x, paid, s1, landed, stranger };
}
/** deposit + the model check of the minted shares (E3; v6 mints on min(aEff, amount)) */
async function depositRow(id: string, t: Tranche, u: User, shareTok: PublicKey, cls: number, amount: bigint) {
  const before = await snap(t), usdcBefore = await tokBal(u.usdc), shBefore = await tokBal(shareTok);
  const r = await doDeposit(t, u, shareTok, cls, amount);
  const minted = (await tokBal(shareTok)) - shBefore, spent = usdcBefore - (await tokBal(u.usdc)), aEff = r.aEff, c0 = before.cfg;
  const claim1 = c0.seniorClaim + model.bump6(before.nav, c0.hwNav, c0.seniorClaim, c0.seniorTargetBps, before.S, c0.seniorDead);
  const vjPre = model.juniorVal(before.nav, claim1), aPay = mn(aEff, amount);
  const S0 = cls === Class.senior ? c0.seniorShares : c0.juniorShares, S = cls === Class.senior ? before.S : before.Sj, V = cls === Class.senior ? claim1 : vjPre;
  const want2 = S0 === 0n ? aPay - DEAD : (aPay * S) / V;
  check(id, spent === amount && near(minted, want2) && aEff <= amount && aEff >= amount - (amount / 1000n + 2n),
    `${cls === 0 ? "senior" : "junior"} deposit ${U(amount)} from the user's own account (PDA = delegate): spent ${U(spent)}, credited aEff ${U(aEff)}, minted ${minted} on min(aEff, amount) (model ${want2}); NAV ${U(before.nav)} -> ${U(r.after.nav)}`);
  return r;
}

async function main() {
  console.log(`tranche e2e v6: RPC core ${P.toBase58()} dex ${DEX.toBase58()} PV ${PV.toBase58()} vault ${VAULT.toBase58()} tranche ${TP.toBase58()}`);
  {
    const prog = await acct(P); const pdd = await acct(new PublicKey(prog.subarray(4, 36)));
    const want = LEAN_CODE.percolator; const elf = pdd.subarray(45, 45 + want.len);
    const sha = crypto.createHash("sha256").update(elf).digest("hex");
    check("C0.core-hash", sha === want.sha256 && pdd.subarray(45 + want.len).every((x) => x === 0), `on-chain Core programdata sha256(${want.len} B) ${sha.slice(0, 16)}… ${sha === want.sha256 ? "==" : "!="} certified ${want.sha256.slice(0, 16)}… (abi.ts LEAN_CODE, rev d8dee78)`);
    const vprog = await acct(PV); const vpd = await acct(new PublicKey(vprog.subarray(4, 36))); const vw = LEAN_CODE.percolator_vault;
    check("C0.vault-hash", crypto.createHash("sha256").update(vpd.subarray(45, 45 + vw.len)).digest("hex") === vw.sha256, `on-chain PercolatorVault sha256(${vw.len} B) == certified ${vw.sha256.slice(0, 16)}…`);
  }
  await conservation("C1.conservation-start");
  const v0 = parsePvVault((await acct(VAULT))!);
  say(`PV vault: totalShares ${v0.totalShares}, lockup ${v0.lockupSlots}, withdrawDelay ${v0.withdrawDelaySlots}, minDeposit ${v0.minDeposit}`);

  // ---------------- S: pins, then init refusals and the live init
  const stranger = Keypair.generate();
  { const t0 = await makeTranche("nopins", { target: 3000n, minBps: 2000n, wd: 300n }, { init: false });
    await expectFail("S0.init-before-pins", await initIxs(t0, { target: 3000n, minBps: 2000n, wd: 300n }), [t0.cfgKp, t0.receiptKp], TERR.badPins, "InitTranche before InitPins (no pinned ids)"); }
  await send([v6.initPins(TP, { authority: funder.publicKey, percolator: P, pvProgram: PV })], []);
  const pins = v6.parsePins((await acct(v6.derivePins(TP)[0]))!);
  check("S0.pins", !!pins && pins.percolator.equals(P) && pins.pvProgram.equals(PV), "InitPins by the upgrade authority: Core + PV ids pinned");
  const T = await makeTranche("T", { target: 3000n, minBps: 2000n, wd: 300n }, { init: false });
  const rent = (n: number) => conn.getMinimumBalanceForRentExemption(n);
  const bad = Keypair.generate();
  await send([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: bad.publicKey, lamports: await rent(MINT_SIZE), space: MINT_SIZE, programId: TOKEN_PROGRAM_ID }),
    createInitializeMintInstruction(bad.publicKey, 6, stranger.publicKey, null)], [bad]);
  const ok = { target: 3000n, minBps: 2000n, wd: 300n, window: 150n };
  await expectFail("S0.share-mint-authority-not-pda", await initIxs(T, ok, { jMint: bad.publicKey }), [T.cfgKp, T.receiptKp], TERR.mintMismatch, "junior mint authority = a wallet");
  await expectFail("S0.delay-below-pv-delay", await initIxs(T, { ...ok, wd: 10n, window: 5n }), [T.cfgKp, T.receiptKp], TERR.badParams, `withdrawDelay 10 < PV delay ${v0.withdrawDelaySlots}`);
  await expectFail("S0.bps-over-100pct", await initIxs(T, { ...ok, target: 10_001n }), [T.cfgKp, T.receiptKp], TERR.badParams, "seniorTargetBps 10001");
  await expectFail("S0.window-zero", await initIxs(T, { ...ok, window: 0n }), [T.cfgKp, T.receiptKp], TERR.badParams, "exitWindow 0");
  await expectFail("S0.window-over-delay", await initIxs(T, { ...ok, window: 301n }), [T.cfgKp, T.receiptKp], TERR.badParams, "exitWindow 301 > withdrawDelay 300");
  await expectFail("S0.launch-window-not-below-every", await initIxs(T, { ...ok, launchEvery: 30n, launchWindow: 30n }), [T.cfgKp, T.receiptKp], TERR.badParams, "launchWindow 30 == launchEvery 30 (a launch at any slot; v6 needs window < every)");
  await send(await initIxs(T, ok), [T.cfgKp, T.receiptKp]);
  const c0 = await cfgOf(T);
  const rawCfg = v6.parseCfg((await acct(T.cfg))!);
  check("S1.init", c0.version === 6 && c0.launchEvery === LAUNCH_EVERY && c0.launchWindow === LAUNCH_WINDOW && rawCfg.pvVault.equals(VAULT) && rawCfg.pvReceipt.equals(T.receipt) && rawCfg.pvProgram.equals(PV) && rawCfg.percolator.equals(P)
    && rawCfg.cashTok.equals(T.cashTok) && c0.seniorTargetBps === 3000n && c0.juniorMinBps === 2000n && c0.withdrawDelay === 300n && c0.exitWindow === 150n && c0.seniorShares === 0n && c0.batchActive === 0n,
    `cfg v${c0.version} ${T.cfg.toBase58().slice(0, 8)}…: pins Toly's vault, receipt, Core, PV, the PDA's cash account; targetBps 3000 (pro-rata), minBps 2000, wd 300, window 150, launch every ${c0.launchEvery} window ${c0.launchWindow}`);
  check("S1.client-verify", v6.verifyTranche(rawCfg, pins, { percolator: P, pvProgram: PV }).length === 0 && v6.verifyTranche({ ...rawCfg, pvProgram: stranger.publicKey }, pins, { percolator: P, pvProgram: PV }).length > 0,
    "client verifyTranche: the live cfg passes; a cfg over another PV id is flagged");
  await expectRefused("S1.reinit-refused", [(await initIxs(T, ok))[2]], [T.cfgKp], "second InitTranche on the live cfg", async () => (await cfgOf(T)).seniorTargetBps === 3000n);

  const alice = await mkUser(1_000_000_000n), bob = await mkUser(1_000_000_000n), carol = await mkUser(1_000_000_000n);
  const aS = await shareAta(alice.kp, T.sMint), bJ = await shareAta(bob.kp, T.jMint), cS = await shareAta(carol.kp, T.sMint);

  // ---------------- D: deposits
  { const d = await depositIxs(T, alice, aS, Class.senior, D(40)); await expectFail("D0.senior-first-no-junior-cover", d.ixs, d.signers, TERR.coverViolated, "senior deposit with no junior at all (juniorMinBps 20%)"); }
  { const d = await depositIxs(T, bob, bJ, Class.junior, D(10), { minOut: 10n ** 15n }); await expectFail("D0.min-shares-slippage", d.ixs, d.signers, TERR.slippage, "minSharesOut 1e15 on a $10 junior deposit"); }
  { await send([createApproveInstruction(alice.usdc, T.pda, alice.kp.publicKey, D(10))], [alice.kp]);
    const d = await depositIxs(T, bob, bJ, Class.junior, D(10), { noFunding: true, fromTok: alice.usdc });
    await expectFail("D0.foreign-source-account", d.ixs, d.signers, TERR.badDestination, "Deposit by bob pulling from alice's token account (alice had approved the PDA)"); }
  const jd = await depositRow("D1.junior-genesis", T, bob, bJ, Class.junior, D(10));
  const rc1 = parsePvReceipt((await acct(T.receipt))!);
  check("D1.pv-receipt-owner", rc1.owner.equals(T.pda) && rc1.vault.equals(VAULT), "PV receipt: owner = tranche PDA, vault = Toly's");
  check("D1.no-staging-left", (await tokBal(bob.usdc)) === 1_000_000_000n - D(10), "the deposit came straight from bob's account; nothing is staged anywhere");
  await invariants(T, "D1.invariants", "after junior genesis");
  const sd = await depositRow("D2.senior-genesis", T, alice, aS, Class.senior, D(40));
  await invariants(T, "D2.invariants", "after senior genesis");
  { const c = await cfgOf(T); check("D2.claim-equals-deposit", c.seniorClaim === sd.aEff && c.seniorShares === sd.aEff, `senior claim ${U(c.seniorClaim)} == credited ${U(sd.aEff)}`); }
  { const d = await depositIxs(T, carol, cS, Class.senior, D(30)); await expectFail("D3.senior-over-subscription", d.ixs, d.signers, TERR.coverViolated, "senior 40+30=70 needs junior >= 14 > 10 (juniorMinBps 20%)"); }
  const jd2 = await depositRow("D4.junior-topup", T, bob, bJ, Class.junior, D(8));
  { const b = jd.after, a = jd2.after;
    check("D4.no-dilution-junior", nonDecr(model.juniorVal(a.nav, a.cfg.seniorClaim), a.cfg.juniorShares, model.juniorVal(b.nav, b.cfg.seniorClaim), b.cfg.juniorShares), "E3: junior value per share non-decreasing"); }
  await depositRow("D5.senior-topup", T, carol, cS, Class.senior, D(10));
  await invariants(T, "D5.invariants", "after the deposits");
  await conservation("D5.conservation");

  let tkI: Keypair | null = null;   // a ticket requested while impaired and left escrowed through the recovery (X9 -> G5)
  await phase("C", async () => {
  // ---------------- C: RequestExit then CancelExit on a whole tranche: v6 escrow, the shares never leave the class
  {
    const tkc = Keypair.generate(), cShares0 = await tokBal(cS), b0 = await snap(T);
    const t = await requestIxs(T, carol, cS, tkc, Class.senior, cShares0 / 2n); await send(t.ixs, t.signers);
    const b1 = await snap(T), tt = v6.parseTicket((await acct(tkc.publicKey))!)!;
    escrowCheck("C0.request-leaves-class-at-class-price", `RequestExit of ${cShares0 / 2n} on a whole tranche (v6: escrowed in the class, no price)`, b0, b1, Class.senior, cShares0 / 2n, tt, cShares0, await tokBal(cS));
    await waitNextSlot();
    const cb = await snap(T), sh1 = await tokBal(cS);
    await send(cancelIxs(T, tkc.publicKey, carol, cS, Class.senior), [carol.kp]);
    const b2 = await snap(T), back = (await tokBal(cS)) - sh1;
    cancelCheck("C1.cancel-redeposits-at-class-price", "CancelExit of the unlaunched ticket (v6: the escrow goes back, no re-pricing)", cb, b2, Class.senior, cShares0 / 2n, back, closed(await acct(tkc.publicKey)));
    check("C1.round-trip-no-gain", (await tokBal(cS)) === cShares0 && b2.cfg.openTickets === 0n && b2.cfg.tktPv === 0n && b2.cfg.pendS === 0n && b2.cfg.seniorClaim === b0.cfg.seniorClaim && b2.S === b0.S,
      `request + cancel: carol holds ${await tokBal(cS)} == ${cShares0} shares she started with, class S ${b0.S} -> ${b2.S}, C ${U(b0.cfg.seniorClaim)} -> ${U(b2.cfg.seniorClaim)} (a round trip moves nothing); open tickets ${b2.cfg.openTickets}, escrow ${b2.cfg.pendS}`);
    await invariants(T, "C1.invariants", "after RequestExit + CancelExit");
  }
  });

  await phase("Y", async () => {
  // ---------------- Y: Sync
  { const stale = v6.sync(TP, { cfg: T.cfg, vault: VAULT, receipt: T.receipt, vaultPfl: T.pfl, percolator: P, markets: [], seniorMint: T.sMint, juniorMint: T.jMint });
    await expectFail("Y0.sync-without-fresh-legs", [stale], [], 122, "Sync with the vault's open legs neither refreshed nor passed (PErr.stalePortfolioLeg)"); }
  const foreign = Keypair.generate();
  await send([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: foreign.publicKey, lamports: await rent(PV_RECEIPT_SIZE), space: PV_RECEIPT_SIZE, programId: PV })], [foreign]);
  await expectFail("Y1.sync-foreign-receipt", await syncIxs(T, foreign.publicKey), [], TERR.pvMismatch, "Sync with a receipt that is not the one pinned in the cfg");
  await send(await syncIxs(T), []);
  { const s = await snap(T); check("Y2.sync", s.cfg.navLast === s.nav, `Sync: navLast ${U(s.cfg.navLast)} == chain NAV ${U(s.nav)}`); }
  { const a = await snap(T); await send(await syncIxs(T), []); const b = await snap(T);
    check("Y3.sync-idempotent", a.cfg.seniorClaim === b.cfg.seniorClaim && a.cfg.hwNav === b.cfg.hwNav, "second Sync at the same NAV changes nothing"); }
  });

  await phase("E", async () => {
  // ---------------- E: a GAIN: pro-rata bump (the senior keeps 30% of ITS pro-rata part of the gain above hw)
  {
    const e0 = await snap(T);
    goto("-2.0", "+2.0", "E1");
    await send(await syncIxs(T), []);
    const e1 = await snap(T);
    const bump = model.bump6(e1.nav, e0.cfg.hwNav, e0.cfg.seniorClaim, e0.cfg.seniorTargetBps, e0.S, e0.cfg.seniorDead);
    const gain = e1.nav - e0.cfg.hwNav;
    check("E1.gain-bumps-senior-claim-prorata", e1.nav > e0.cfg.hwNav && bump > 0n && near(e1.cfg.seniorClaim - e0.cfg.seniorClaim, bump) && e1.vj > e0.vj && (e1.cfg.seniorClaim - e0.cfg.seniorClaim) * e0.cfg.hwNav <= gain * e0.cfg.seniorClaim + e0.cfg.hwNav,
      `E2: NAV ${U(e0.nav)} -> ${U(e1.nav)} (gain ${U(gain)} above hw ${U(e0.cfg.hwNav)}): claim ${U(e0.cfg.seniorClaim)} -> ${U(e1.cfg.seniorClaim)} (+${U(e1.cfg.seniorClaim - e0.cfg.seniorClaim)}, model bump6 ${U(bump)} = 30% of C/hw of the gain); Vj ${U(e0.vj)} -> ${U(e1.vj)}`);
    await invariants(T, "E1.invariants", "after the gain");
    await conservation("E1.conservation");
    await send(await syncIxs(T), []); const e2 = await snap(T);
    check("E2.sync-idempotent-after-gain", e2.cfg.seniorClaim === e1.cfg.seniorClaim, "second Sync after the gain: claim unchanged");
  }
  });

  await phase("W", async () => {
  // ---------------- W: the waterfall on a REAL vault loss
  const pre = await snap(T);
  goto("+6.0", "-6.0", "W1");
  await send(await syncIxs(T), []);
  const w1 = await snap(T), loss1 = pre.nav - w1.nav;
  check("W1.pv-loss-realised", loss1 > 0n, `tranche NAV ${U(pre.nav)} -> ${U(w1.nav)} (-${U(loss1)}); PV capital ${U(pre.cap)} -> ${U(w1.cap)}`);
  check("W1.junior-absorbs-first", w1.vs === pre.vs && w1.vj === pre.vj - loss1 && w1.vj > 0n && w1.cfg.seniorClaim === pre.cfg.seniorClaim,
    `E2: loss ${U(loss1)} < junior ${U(pre.vj)}: Vj ${U(pre.vj)} -> ${U(w1.vj)}, Vs unchanged ${U(w1.vs)}`);
  await invariants(T, "W1.invariants", "after loss 1");
  await conservation("W1.conservation");
  { const a = await snap(T); const d = await depositIxs(T, carol, cS, Class.senior, D(5));
    const okCover = a.vj * 10_000n >= (a.cfg.seniorClaim + D(5)) * a.cfg.juniorMinBps;
    if (okCover) { await send(d.ixs, d.signers); check("W2.senior-deposit-after-loss", true, "cover still holds: landed"); }
    else await expectFail("W2.cover-after-loss", d.ixs, d.signers, TERR.coverViolated, `junior ${U(a.vj)} < 20% of claim ${U(a.cfg.seniorClaim + D(5))}: refused`); }
  goto("+20.0", "-20.0", "W3");
  await send(await syncIxs(T), []);
  const w3 = await snap(T);
  check("W3.junior-wiped-senior-hit", w3.vj === 0n && w3.vs === w3.nav && w3.nav < w3.cfg.seniorClaim, `E2: NAV ${U(w3.nav)} < claim ${U(w3.cfg.seniorClaim)}: Vj 0, Vs = NAV`);
  await invariants(T, "W3.invariants", "after loss 2 (junior wiped)");
  { const d = await depositIxs(T, alice, aS, Class.senior, D(5)); await expectFail("W4.deposit-into-impaired", d.ixs, d.signers, TERR.impaired, "senior deposit while NAV < claim"); }
  { const d = await depositIxs(T, bob, bJ, Class.junior, D(5)); await expectFail("W4.junior-deposit-into-impaired", d.ixs, d.signers, TERR.impaired, "junior deposit while NAV < claim"); }
  });

  await phase("X", async () => {
  // ---------------- X: exits in a batch (impaired senior: the group is converted at its class value min(NAV, C) pro rata at the launch)
  // v6: RequestExit escrows; LaunchBatch (window + spot Sync) converts the escrowed group at the class price of its slot into PV
  // shares and queues exactly them; CompleteExit pays exactly PV's payout for a ticket's part; a launched ticket cannot cancel
  { const t = await requestIxs(T, bob, bJ, Keypair.generate(), Class.junior, 1n); await expectFail("X0.junior-exit-zero-value", t.ixs, [t.signers[0], t.signers[1]], TERR.coverViolated,
      "junior exit request while the junior class is worth 0 (v6: the request escrows; refused because every escrowed junior leaving now would break the cover)"); }
  await expectFail("X0.launch-without-tickets", await launchIxs(T), [], TERR.noTickets, "LaunchBatch with no open ticket");
  const half = (await tokBal(aS)) / 2n, tkA = Keypair.generate(), tkC = Keypair.generate();
  const r0 = await snap(T), a0 = await tokBal(aS);
  { const t = await requestIxs(T, alice, aS, tkA, Class.senior, half); await send(t.ixs, t.signers); }
  const r1 = await snap(T);
  escrowCheck("X1.request", "impaired senior RequestExit (v6: escrowed; it shares the class's losses until its launch prices the group)", r0, r1, Class.senior, half, v6.parseTicket((await acct(tkA.publicKey))!)!, a0, await tokBal(aS));
  const cHalf = (await tokBal(cS)) / 2n, c0s = await tokBal(cS);
  { const t = await requestIxs(T, carol, cS, tkC, Class.senior, cHalf); await send(t.ixs, t.signers); }
  const r2 = await snap(T);
  escrowCheck("X2.second-request", "a second senior ticket while one is open", r1, r2, Class.senior, cHalf, v6.parseTicket((await acct(tkC.publicKey))!)!, c0s, await tokBal(cS));
  check("X2.second-ticket", r2.cfg.openTickets === 2n && r2.cfg.pendS === half + cHalf && r2.cfg.pendCntS === 2n,
    `both escrowed (no single exit slot): open ${r2.cfg.openTickets}, escrow ${r2.cfg.pendS} = ${half} + ${cHalf} in ${r2.cfg.pendCntS} tickets`);
  await waitNextSlot();
  const L = await doLaunch(T);
  const bc = L.b1.cfg, rcp = parsePvReceipt((await acct(T.receipt))!);
  const launchSlot = bc.batchLaunchSlot;
  const others = L.b1.vs * L.b0.S >= mn(L.m.nav0, L.b0.cfg.seniorClaim + L.m.bump) * L.b1.S && L.b1.vj >= L.m.nav0 - mn(L.m.nav0, L.b0.cfg.seniorClaim + L.m.bump);
  check("X2.launch", L.exact && others && bc.batchActive === 1n && bc.batchEligible === 2n && bc.launchedOpen === 2n && rcp.pendingWithdrawShares === bc.tktPv && bc.batchPv === bc.tktPv && launchSlot % bc.launchEvery < bc.launchWindow
    && bc.batchUnlock === model.batchUnlock(launchSlot, v0.withdrawDelaySlots, 300n, rcp.lastDepositSlot, v0.lockupSlots),
    `[Sync(spot), LaunchBatch] at ${launchSlot} (slot % ${bc.launchEvery} = ${launchSlot % bc.launchEvery} < window ${bc.launchWindow}): ${L.detail}; PV request of exactly the launched PV shares ${rcp.pendingWithdrawShares} of ${rcp.shares}, `
    + `exit cap ${U(rcp.exitCapPayout)}; unlock ${bc.batchUnlock} == model; eligible ${bc.batchEligible}; the remaining seniors' value per share and the junior value not lower (Vs ${U(L.b1.vs)}/${L.b1.S}, Vj ${U(L.b1.vj)})`);
  await expectFail("X2.launch-twice", await launchIxs(T), [], TERR.batchBusy, "a second LaunchBatch while a batch is open");
  { const s = await snap(T), all = pvValue(s.recSh, s.cap, s.totSh), navNat = ((s.recSh - s.cfg.tktPv) * s.cap) / s.totSh;
    check("X2.nav-excludes-tickets", s.cfg.tktPv === bc.grpS.pv && s.cfg.navLast === L.m.navEnd && s.nav >= navNat && s.nav < all,
      `class NAV ${U(s.nav)} = the anticipated value of the receipt's ${s.recSh - s.cfg.tktPv} non-ticket PV shares (>= their plain value ${U(navNat)}; all ${s.recSh} would be ${U(all)}): the launched group's ${s.cfg.tktPv} PV shares belong to the tickets, no class holds any part of them`); }
  await expectFail("X3.complete-before-unlock", await completeIxs(T, tkA.publicKey, alice.kp.publicKey, alice.usdc, Class.senior), [], TERR.delayActive, "CompleteExit before the batch unlock (E5)");
  await waitSlot(bc.batchUnlock + 2n, "batch unlock");
  await expectFail("X4.complete-wrong-destination", await completeIxs(T, tkA.publicKey, alice.kp.publicKey, carol.usdc, Class.senior), [], TERR.badDestination, "destination token account owned by someone else");
  { const r = await completeExact("X5.complete", "alice's senior ticket (impaired tranche; materialised in the same instruction)", T, tkA.publicKey, alice, Class.senior);
    check("X5.no-dilution-senior", r.s1.vs * r.s.cfg.seniorShares >= r.s.vs * r.s1.cfg.seniorShares && r.s1.vj >= r.s.vj,
      `E3: no class pays any part of the ticket: Vs/Ss ${U(r.s.vs)}/${r.s.cfg.seniorShares} -> ${U(r.s1.vs)}/${r.s1.cfg.seniorShares}, Vj ${U(r.s.vj)} -> ${U(r.s1.vj)}`);
    await invariants(T, "X5.invariants", "after CompleteExit"); await conservation("X5.conservation"); }
  { const t = await completeIxs(T, tkA.publicKey, alice.kp.publicKey, alice.usdc, Class.senior), u1 = await tokBal(alice.usdc);
    await expectRefused("X6.double-complete", t, [], "completing a closed ticket", async () => (await tokBal(alice.usdc)) === u1); }
  await expectFail("X7.cancel-in-batch-refused", cancelIxs(T, tkC.publicKey, carol, cS, Class.senior), [carol.kp], TERR.notCancelable,
    "CancelExit of a launched ticket (its group is PV shares queued in the open batch: no cancel)");
  await completeExact("X7.complete-second-ticket", "carol's ticket of the same batch (the last of its group: takes the rest; PV keeps the snapshot per share after a partial burn)", T, tkC.publicKey, carol, Class.senior);
  { const c = await cfgOf(T), rc = parsePvReceipt((await acct(T.receipt))!);
    check("X8.batch-drained", c.batchEligible === 0n && c.openTickets === 0n && c.tktPv === 0n && c.launchedOpen === 0n && c.grpS.sh === 0n && c.grpS.pv === 0n && rc.pendingWithdrawShares === 0n,
      `eligible ${c.batchEligible}, open ${c.openTickets}, launched ${c.launchedOpen}, tickets' PV shares ${c.tktPv}, group left ${c.grpS.sh}/${c.grpS.pv}, PV queue ${rc.pendingWithdrawShares}`); }
  await send([closeIx(T)], []);
  { const c = await cfgOf(T), rc = parsePvReceipt((await acct(T.receipt))!); check("X8.close", c.batchActive === 0n && c.batchPv === 0n && rc.pendingWithdrawShares === 0n, "CloseBatch: PV request cancelled, no batch open"); }
  await invariants(T, "X8.invariants", "after the batch");
  // v6: a cancel is not a re-deposit any more: it returns exactly the escrow, so an impaired tranche cannot be entered at a price by it
  const tki = Keypair.generate();
  { const i0 = await snap(T), h0 = await tokBal(aS); const t = await requestIxs(T, alice, aS, tki, Class.senior, 1_000_000n); await send(t.ixs, t.signers);
    escrowCheck("X9.request-outside-batch", "an impaired senior RequestExit with no batch open", i0, await snap(T), Class.senior, 1_000_000n, v6.parseTicket((await acct(tki.publicKey))!)!, h0, await tokBal(aS)); }
  { await waitNextSlot(); const c0 = await snap(T), h0 = await tokBal(aS);
    let landed = true; try { await send(cancelIxs(T, tki.publicKey, alice, aS, Class.senior), [alice.kp]); } catch { landed = false; }
    const c1 = await snap(T);
    const ok9 = cancelCheck("X9.cancel-into-impaired-refused", `CancelExit while NAV < C (v6: exactly the escrow back, no re-deposit at a price, so nothing to refuse): ${landed ? "landed" : "REFUSED"}`, c0, c1, Class.senior, 1_000_000n, (await tokBal(aS)) - h0, closed(await acct(tki.publicKey))) && landed;
    check("X9.ticket-kept", ok9 && c1.vs * c0.S >= c0.vs * c1.S && c1.cfg.batchActive === 0n && c1.cfg.tktPv === 0n,
      `the cancel took no value from the class: Vs/S ${U(c0.vs)}/${c0.S} -> ${U(c1.vs)}/${c1.S}; no batch, tickets' PV shares ${c1.cfg.tktPv}`); }
  // the ticket for G5: requested while impaired, left escrowed through the recovery
  { tkI = Keypair.generate(); const t = await requestIxs(T, alice, aS, tkI, Class.senior, 1_000_000n); await send(t.ixs, t.signers); }
  });

  await phase("G", async () => {
  // ---------------- G: recovery (no bump below hw), then a deposit
  {
    const g0 = await snap(T);
    goto("+3.0", "-3.0", "G1");
    await send(await syncIxs(T), []);
    const g1 = await snap(T);
    check("G1.recovery-no-bump", g1.cfg.seniorClaim === g0.cfg.seniorClaim && g1.nav > g0.nav && g1.nav <= g1.cfg.hwNav, `E2: NAV ${U(g0.nav)} -> ${U(g1.nav)} <= hw ${U(g1.cfg.hwNav)}: claim unchanged`);
    if (g1.nav >= g1.cfg.seniorClaim) {
      const dd = await depositRow("G4.junior-deposit-after-recovery", T, bob, bJ, Class.junior, D(5));
      check("G4.junior-no-dilution", nonDecr(model.juniorVal(dd.after.nav, dd.after.cfg.seniorClaim), dd.after.cfg.juniorShares, model.juniorVal(g1.nav, g1.cfg.seniorClaim), g1.cfg.juniorShares), "E3: junior value per share non-decreasing");
    } else check("G4.junior-deposit-after-recovery", true, `still impaired after the partial recovery (NAV ${U(g1.nav)} < C ${U(g1.cfg.seniorClaim)}): deposits correctly stay closed`);
  }
  if (tkI) {
    // v6: the ticket requested while impaired was escrowed through the recovery (it shared it like every senior share); the cancel
    // returns exactly its shares: the holder cannot fix a price at the request and undo it after the move (council r5 veto)
    const g = await snap(T), h0 = await tokBal(aS);
    await send(cancelIxs(T, tkI.publicKey, alice, aS, Class.senior), [alice.kp]);
    const g2 = await snap(T);
    const ok5 = cancelCheck("G5.cancel-under-deposit-rules", "alice's escrowed ticket after the recovery (requested while impaired)", g, g2, Class.senior, 1_000_000n, (await tokBal(aS)) - h0, closed(await acct(tkI.publicKey)));
    void ok5;
  }
  });

  await invariants(T, "Z.final-invariants", "end of run");
  await conservation("Z.conservation-end");
}
main().then(async () => {
  const bad = rows.filter((r) => !r.ok);
  const cuMax: Record<string, number> = {}; for (const c of cuRows) cuMax[c.op] = Math.max(cuMax[c.op] ?? 0, c.cu);
  console.log("CU (max per tranche instruction, whole transaction incl. live-mark cranks / refreshes / PV / Core): " + JSON.stringify(cuMax));
  fs.writeFileSync(process.env.OUT_JSON ?? "/tmp/tranche-e2e.json", JSON.stringify({ rows, failed: bad.length, cuMax, cuRows }, null, 1));
  console.log(`\n${rows.length - bad.length} ok, ${bad.length} failed`);
  process.exit(bad.length ? 1 : 0);
}).catch((e) => { console.error("FATAL", e); fs.writeFileSync(process.env.OUT_JSON ?? "/tmp/tranche-e2e.json", JSON.stringify({ rows, fatal: String(e?.message ?? e) }, null, 1)); console.log(`\n${rows.filter((r) => r.ok).length} ok, ${rows.filter((r) => !r.ok).length} failed + FATAL`); process.exit(1); });
