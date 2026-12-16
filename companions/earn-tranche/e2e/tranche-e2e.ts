/**
 * earn-tranche e2e (v2 ABI): our EarnTranche companion next to Toly's deployed Lean stack (UNMODIFIED Core d8dee78) on a
 * local surfpool simnet, on top of HIS PercolatorVault (the AMM vault of `_ub-deploy.ts`). The tranche PDA owns one PV
 * receipt. Every Core / PV instruction is built with Toly's percolator-cli builders; the PV leg of every tranche
 * instruction IS the instruction his builder produces (live mark: adapter cranks + RefreshLegs + spot-aligned feeds).
 * The council's attack rows are in tranche-findings-e2e.ts (run on both the reviewed ELF and this one).
 * Env: SOLANA_RPC_URL, V2_MANIFEST, TRANCHE_ID, HOME (isolated; funder = $HOME/.config/solana/id.json = the test-USDC mint
 *      authority and our program's upgrade authority), OUT_JSON, BED, WTDIR. Exit 1 on any failed assertion.
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { Keypair, PublicKey, SystemProgram } from "@solana/web3.js";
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
  TERR, Class, model, DEAD, isV5, LAUNCH_EVERY, LAUNCH_WINDOW, type Tranche, type User, type Snap,
} from "./ops.js";
import * as v2 from "../client/tranche.js";

if (process.env.ABI && process.env.ABI !== "2") { console.error("tranche-e2e.ts is the v2 e2e (ABI=2)"); process.exit(2); }
const D = (x: number) => BigInt(Math.round(x * 1e6));
async function conservation(id: string) {
  const d = parseDex((await acct(DEX))!); const spl = await tokBal(DEXV);
  const sum = d.totalCapital + d.totalInsurance + d.totalResidual + d.totalRewards + d.totalBuffer;
  check(id, spl === d.vaultBalance && sum === d.vaultBalance, `SPL ${spl} == V ${d.vaultBalance} == C+I+R+F+B ${sum}`);
}
/** class shares held by open tickets: v3/v4 keep them in the class (cfg pendSenior / pendJunior); v5 has none (those
 *  offsets are tktPv / batchPv there: a ticket holds PV shares, not class shares) */
const pS = (c: { pendSenior: bigint }) => (isV5 ? 0n : c.pendSenior);
const pJ = (c: { pendJunior: bigint }) => (isV5 ? 0n : c.pendJunior);
const mx = (a: bigint, b: bigint) => (a > b ? a : b);
/** tranche-level invariants on the chain state: E1, the live-supply ledger (supply + dead + pending == S; v5: supply + dead == S),
 *  C <= hw, hw >= NAV; v5 also: the open tickets' PV shares are part of the tranche receipt (tktPv < receipt shares) */
async function invariants(t: Tranche, id: string, why: string) {
  const s = await snap(t), c = s.cfg;
  const e1 = s.vs + s.vj === s.nav;
  const led = s.sSupply + c.seniorDead + pS(c) === c.seniorShares && s.jSupply + c.juniorDead + pJ(c) === c.juniorShares;
  const hw = c.hwNav >= s.nav || s.nav - c.hwNav <= s.nav / 10_000n + 2n;
  const claimLeHw = c.seniorClaim <= c.hwNav;
  const tkt = !isV5 || c.tktPv === 0n || c.tktPv < s.recSh;
  check(id, e1 && led && claimLeHw && hw && tkt,
    `${why}: NAV ${U(s.nav)} = Vs ${U(s.vs)} + Vj ${U(s.vj)} (E1 ${e1}); C ${U(c.seniorClaim)} hw ${U(c.hwNav)}; senior ${s.sSupply}+dead ${c.seniorDead}+pend ${pS(c)} == ${c.seniorShares}, junior ${s.jSupply}+${c.juniorDead}+${pJ(c)} == ${c.juniorShares} (${led})${isV5 ? `; tickets' PV shares ${c.tktPv} of receipt ${s.recSh}` : ""}`);
  return s;
}

// ---------------- v5 exit model checks (Companions/EarnTranche.lean handleRequestExit / handleCancelExit / handleCompleteExit)
/** v5 RequestExit from the chain state just before (`b0`) and just after (`b1`). RequestExit makes no PV CPI, so b1's PV
 *  price (cap, T) and receipt shares are exactly the ones the program read; the pre-request NAV is navNat(R, tktPv0, cap, T). */
function reqModel(b0: Snap, b1: Snap, cls: number, s: bigint) {
  const c0 = b0.cfg, sen = cls === Class.senior;
  const S0 = sen ? b0.sSupply + c0.seniorDead : b0.jSupply + c0.juniorDead;   // classMint: S = live supply + dead
  const navPre = model.nav5(b1.recSh, c0.tktPv, b1.cap, b1.totSh);
  const claim1 = c0.seniorClaim + model.bump3(navPre, c0.hwNav, c0.seniorClaim, c0.seniorTargetBps, sen ? S0 : c0.seniorShares, c0.seniorDead, 0n);
  const vsPre = model.seniorVal(navPre, claim1), vjPre = navPre - vsPre;
  const v = sen ? model.sExitVal(s, S0, navPre, claim1) : model.jExitVal(s, S0, navPre, claim1);
  const b = model.pvShares(v, b1.totSh, b1.cap);
  const claimAfter = sen ? claim1 - model.sExitClaim(s, S0, claim1) : claim1;
  const hwAfter = mx(navPre, c0.hwNav) - (navPre - b1.nav);
  return { S0, navPre, claim1, vsPre, vjPre, v, b, claimAfter, hwAfter };
}
/** the request left the class at the class price, exactly; the NAV fell by at most the ticket's value; every other holder
 *  of the class keeps its value per share and the other class keeps its value (`sreq_others` / `jreq_others`) */
function reqCheck(id: string, why: string, b0: Snap, b1: Snap, cls: number, s: bigint, tt: v2.Ticket) {
  const m = reqModel(b0, b1, cls, s), c1 = b1.cfg, sen = cls === Class.senior, S1 = sen ? c1.seniorShares : c1.juniorShares;
  const exact = tt.shares === s && tt.claim === m.v && tt.pvShares === m.b && c1.tktPv === b0.cfg.tktPv + m.b && S1 === m.S0 - s
    && c1.seniorClaim === m.claimAfter && c1.hwNav === m.hwAfter;
  const drop = m.navPre - b1.nav, bounded = b1.nav <= m.navPre && drop <= m.v;
  const others = sen ? b1.vs * m.S0 >= m.vsPre * S1 && b1.vj >= m.vjPre : b1.vs === m.vsPre && b1.vj * m.S0 >= m.vjPre * S1;
  check(id, m.v > 0n && exact && bounded && others,
    `${why}: ${s} ${sen ? "senior" : "junior"} shares left the class (S ${m.S0} -> ${S1}) at the class price: ticket value ${U(tt.claim)} (model ${U(m.v)}), PV shares ${tt.pvShares} (model floor(v*T/cap) ${m.b}), tktPv ${b0.cfg.tktPv} -> ${c1.tktPv}; `
    + `C ${U(m.claim1)} -> ${U(c1.seniorClaim)} (model ${U(m.claimAfter)}), hw ${U(c1.hwNav)} (model ${U(m.hwAfter)}); NAV ${U(m.navPre)} -> ${U(b1.nav)} (-${U(drop)} <= v); `
    + `others: Vs ${U(m.vsPre)}/${sen ? m.S0 : "-"} -> ${U(b1.vs)}${sen ? "/" + S1 : ""}, Vj ${U(m.vjPre)} -> ${U(b1.vj)} (${others ? "none lower" : "LOWER"})`);
  return m;
}
/** v5 CancelExit = a re-deposit of the ticket's `pv` PV shares at the class price (after a Sync), under the deposit rules.
 *  No PV CPI either, so b1's PV price is the one the program read. */
function cancelCheck(id: string, why: string, b0: Snap, b1: Snap, cls: number, pv: bigint, minted: bigint, tkClosed: boolean) {
  const c0 = b0.cfg, c1 = b1.cfg, sen = cls === Class.senior;
  const S0 = sen ? b0.sSupply + c0.seniorDead : b0.jSupply + c0.juniorDead;
  const navPre = model.nav5(b1.recSh, c0.tktPv, b1.cap, b1.totSh), navPost = model.nav5(b1.recSh, c0.tktPv - pv, b1.cap, b1.totSh);
  const claimS = c0.seniorClaim + model.bump3(navPre, c0.hwNav, c0.seniorClaim, c0.seniorTargetBps, sen ? S0 : c0.seniorShares, c0.seniorDead, 0n);
  const aEff = navPost - navPre, vsPre = model.seniorVal(navPre, claimS), vjPre = navPre - vsPre;
  const m = sen ? model.mint(aEff, S0, claimS) : model.mint(aEff, S0, vjPre);
  const S1 = sen ? c1.seniorShares : c1.juniorShares;
  const exact = tkClosed && minted === m && m > 0n && c1.tktPv === c0.tktPv - pv && b1.nav === navPost && S1 === S0 + m
    && c1.seniorClaim === (sen ? claimS + aEff : claimS) && c1.hwNav === mx(navPre, c0.hwNav) + aEff;
  const others = sen ? b1.vj === vjPre && b1.vs * S0 >= vsPre * S1 : b1.vs === vsPre && b1.vj * S0 >= vjPre * S1;
  check(id, exact && others,
    `${why}: the ticket's ${pv} PV shares (value ${U(aEff)}) re-deposited at the class price: minted ${minted} (model floor(a*S/V) ${m}), S ${S0} -> ${S1}, C ${U(claimS)} -> ${U(c1.seniorClaim)}, `
    + `NAV ${U(navPre)} -> ${U(b1.nav)}, tktPv ${c0.tktPv} -> ${c1.tktPv}; ticket closed ${tkClosed}; others: Vs ${U(vsPre)} -> ${U(b1.vs)}, Vj ${U(vjPre)} -> ${U(b1.vj)} (${others ? "none lower per share" : "LOWER"})`);
}
/** PV's payout for the ticket's own PV shares, from the PV state read just before the completion (`pvPayNat`, PV:894-905) */
async function payPlan(t: Tranche, ticket: PublicKey, maxPay = 0n) {
  const s = await snap(t), tk = v2.parseTicket((await acct(ticket))!)!, snapOn = parsePvVault((await acct(t.vault))!).withdrawDelaySlots > 0n;
  const b = tk.pvShares, x = maxPay > 0n && maxPay < b ? maxPay : b;
  const live = (x * s.cap) / s.totSh, capLim = snapOn ? (s.pend === 0n ? 0n : (x * s.exitCap) / s.pend) : live;
  const expected = s.pend === 0n ? 0n : model.pvPay(snapOn, x, s.totSh, s.cap, s.pend, s.exitCap);
  return { s, tk, b, x, live, capLim, expected, snapOn, stranger: model.strangerMayPay(snapOn, live, capLim, x, b, tk.claim) };
}
const missingSig = (e: any) => /missing required signature/i.test(`${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`);
/** v5 CompleteExit: the owner is paid EXACTLY PV's payout for the ticket's own PV shares; no class value, claim or share count moves
 *  and the tranche NAV does not fall. Who signs is PV's rule (`strangerMayPay`): a stranger only at PV's snapshot cap and in full;
 *  otherwise the stranger is refused (missing signature) and the owner completes. */
async function completeExact(id: string, why: string, t: Tranche, ticket: PublicKey, owner: User, cls: number, o: { maxPay?: bigint } = {}) {
  const p = await payPlan(t, ticket, o.maxPay ?? 0n);
  let probe = "";
  if (!p.stranger) {
    try { await send(await completeIxs(t, ticket, owner.kp.publicKey, owner.usdc, cls, { maxPay: o.maxPay }), []); probe = "a stranger's completion LANDED"; }
    catch (e: any) { probe = missingSig(e) ? "a stranger's completion refused (missing signature)" : `a stranger's completion refused with ${customOf(e) ?? String(e?.message ?? e).slice(0, 100)}`; }
  }
  const u0 = await tokBal(owner.usdc);
  let landed = true, err = "";
  try { await send(await completeIxs(t, ticket, owner.kp.publicKey, owner.usdc, cls, { maxPay: o.maxPay, ownerSigns: !p.stranger }), p.stranger ? [] : [owner.kp]); }
  catch (e: any) { landed = false; err = String(customOf(e) ?? String(e?.message ?? e).slice(0, 160)); }
  const paid = (await tokBal(owner.usdc)) - u0, s1 = await snap(t), c0 = p.s.cfg, c1 = s1.cfg, tkClosed = closed(await acct(ticket));
  const probeOk = p.stranger || probe === "a stranger's completion refused (missing signature)";
  const ok = landed && probeOk && paid === p.expected && paid > 0n && s1.nav >= p.s.nav && c1.seniorClaim === c0.seniorClaim && c1.seniorShares === c0.seniorShares
    && c1.juniorShares === c0.juniorShares && c1.tktPv === c0.tktPv - p.x && (p.x === p.b ? tkClosed : !tkClosed);
  check(id, ok, `${why}: ${landed ? "" : `REFUSED ${err}; `}burned ${p.x} of the ticket's ${p.b} PV shares, paid ${U(paid)} == PV's payout min(live ${U(p.live)}, cap ${U(p.capLim)}) ${U(p.expected)} `
    + `(T ${p.s.totSh}, cap ${U(p.s.cap)}, queued ${p.s.pend}, exitCap ${U(p.s.exitCap)}); ${p.stranger ? `at the snapshot cap, in full, cap >= request value ${U(p.tk.claim)}: paid by a stranger` : `below the snapshot cap, the cap below the request value ${U(p.tk.claim)}, or partial: ${probe}, the owner signed`}; `
    + `NAV ${U(p.s.nav)} -> ${U(s1.nav)} (not lower), C ${U(c0.seniorClaim)} -> ${U(c1.seniorClaim)}, S ${c0.seniorShares}/${c0.juniorShares} -> ${c1.seniorShares}/${c1.juniorShares}, tktPv ${c0.tktPv} -> ${c1.tktPv}; ticket ${tkClosed ? "closed" : "open"}`);
  return { ...p, paid, s1, landed };
}
/** deposit + the model check of the minted shares (E3) */
async function depositRow(id: string, t: Tranche, u: User, shareTok: PublicKey, cls: number, amount: bigint) {
  const before = await snap(t), usdcBefore = await tokBal(u.usdc), shBefore = await tokBal(shareTok);
  const r = await doDeposit(t, u, shareTok, cls, amount);
  const minted = (await tokBal(shareTok)) - shBefore, spent = usdcBefore - (await tokBal(u.usdc)), aEff = r.aEff, c0 = before.cfg;
  const claim1 = c0.seniorClaim + model.bump3(before.nav, c0.hwNav, c0.seniorClaim, c0.seniorTargetBps, c0.seniorShares, c0.seniorDead, pS(c0));
  const vjPre = model.juniorVal(before.nav, claim1);
  const S = cls === Class.senior ? c0.seniorShares : c0.juniorShares, V = cls === Class.senior ? claim1 : vjPre;
  const want = S === 0n ? aEff - DEAD : model.mint(aEff, S, V);
  check(id, spent === amount && near(minted, want) && aEff <= amount && aEff >= amount - (amount / 1000n + 2n),
    `${cls === 0 ? "senior" : "junior"} deposit ${U(amount)} from the user's own account (PDA = delegate): spent ${U(spent)}, credited aEff ${U(aEff)}, minted ${minted} (model ${want}); NAV ${U(before.nav)} -> ${U(r.after.nav)}`);
  return r;
}

async function main() {
  console.log(`tranche e2e v2: RPC core ${P.toBase58()} dex ${DEX.toBase58()} PV ${PV.toBase58()} vault ${VAULT.toBase58()} tranche ${TP.toBase58()}`);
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
  await send([v2.initPins(TP, { authority: funder.publicKey, percolator: P, pvProgram: PV })], []);
  const pins = v2.parsePins((await acct(v2.derivePins(TP)[0]))!);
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
  await send(await initIxs(T, ok), [T.cfgKp, T.receiptKp]);
  const c0 = await cfgOf(T);
  const rawCfg = v2.parseCfg((await acct(T.cfg))!);
  check("S1.init", c0.version === (isV5 ? 5 : 3) && (!isV5 || (c0.launchEvery === LAUNCH_EVERY && c0.launchWindow === LAUNCH_WINDOW)) && rawCfg.pvVault.equals(VAULT) && rawCfg.pvReceipt.equals(T.receipt) && rawCfg.pvProgram.equals(PV) && rawCfg.percolator.equals(P)
    && c0.seniorTargetBps === 3000n && c0.juniorMinBps === 2000n && c0.withdrawDelay === 300n && c0.exitWindow === 150n && c0.seniorShares === 0n && c0.batchActive === 0n,
    `cfg v${c0.version} ${T.cfg.toBase58().slice(0, 8)}…: pins Toly's vault, receipt, Core, PV; targetBps 3000 (pro-rata), minBps 2000, wd 300, window 150${isV5 ? `, launch every ${c0.launchEvery} window ${c0.launchWindow}` : ""}`);
  check("S1.client-verify", v2.verifyTranche(rawCfg, pins, { percolator: P, pvProgram: PV }).length === 0 && v2.verifyTranche({ ...rawCfg, pvProgram: stranger.publicKey }, pins, { percolator: P, pvProgram: PV }).length > 0,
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

  let tkI: Keypair | null = null;   // v5: a ticket left open through the recovery (X9 -> G5)
  await phase("C", async () => {
  // ---------------- C: RequestExit then CancelExit on a whole tranche: the shares never left the class
  {
    const tkc = Keypair.generate(), cShares0 = await tokBal(cS), b0 = await snap(T);
    const t = await requestIxs(T, carol, cS, tkc, Class.senior, cShares0 / 2n); await send(t.ixs, t.signers);
    const b1 = await snap(T), tt = v2.parseTicket((await acct(tkc.publicKey))!)!;
    if (isV5) {
      // v5: RequestExit IS the exit (the v3/v4 "shares stay in the class, pending" rule is gone): carol's shares leave the class at the class price
      reqCheck("C0.request-leaves-class-at-class-price", `RequestExit of ${cShares0 / 2n} on a whole tranche`, b0, b1, Class.senior, cShares0 / 2n, tt);
      const cb = await snap(T), sh1 = await tokBal(cS);
      await send(await cancelIxs(T, tkc.publicKey, carol, cS, Class.senior), [carol.kp]);
      const b2 = await snap(T), back = (await tokBal(cS)) - sh1;
      cancelCheck("C1.cancel-redeposits-at-class-price", "CancelExit (no batch open)", cb, b2, Class.senior, tt.pvShares, back, closed(await acct(tkc.publicKey)));
      check("C1.round-trip-no-gain", (await tokBal(cS)) <= cShares0 && b2.cfg.openTickets === 0n && b2.cfg.tktPv === 0n,
        `request + cancel: carol holds ${await tokBal(cS)} <= ${cShares0} shares she started with (a round trip cannot take value from the class); open tickets ${b2.cfg.openTickets}, tickets' PV shares ${b2.cfg.tktPv}`);
    } else {
    check("C0.request-keeps-class", b1.cfg.seniorShares === b0.cfg.seniorShares && b1.cfg.pendSenior === cShares0 / 2n && b1.nav === b0.nav && b1.pend === 0n && tt.claim === model.exit(cShares0 / 2n, b0.cfg.seniorShares, b0.vs),
      `RequestExit of ${cShares0 / 2n}: class S unchanged ${b1.cfg.seniorShares}, pending ${b1.cfg.pendSenior}, NAV unchanged, no PV request; claim ${U(tt.claim)} (model ${U(model.exit(cShares0 / 2n, b0.cfg.seniorShares, b0.vs))})`);
    await send(await cancelIxs(T, tkc.publicKey, carol, cS, Class.senior), [carol.kp]);
    const b2 = await snap(T);
    check("C1.cancel", closed(await acct(tkc.publicKey)) && (await tokBal(cS)) === cShares0 && b2.cfg.pendSenior === 0n && b2.cfg.openTickets === 0n && b2.nav === b0.nav,
      `CancelExit: re-minted 1:1 (${cShares0} shares back), pending 0, NAV ${U(b0.nav)} -> ${U(b2.nav)}; ticket closed`);
    }
    await invariants(T, "C1.invariants", "after RequestExit + CancelExit");
  }

  });

  await phase("Y", async () => {
  // ---------------- Y: Sync
  { const stale = v2.sync(TP, { cfg: T.cfg, vault: VAULT, receipt: T.receipt, vaultPfl: T.pfl, percolator: P, markets: [], seniorMint: T.sMint, juniorMint: T.jMint });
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
    const bump = model.bump3(e1.nav, e0.cfg.hwNav, e0.cfg.seniorClaim, e0.cfg.seniorTargetBps, e0.cfg.seniorShares, e0.cfg.seniorDead, pS(e0.cfg));
    const gain = e1.nav - e0.cfg.hwNav;
    check("E1.gain-bumps-senior-claim-prorata", e1.nav > e0.cfg.hwNav && bump > 0n && near(e1.cfg.seniorClaim - e0.cfg.seniorClaim, bump) && e1.vj > e0.vj && (e1.cfg.seniorClaim - e0.cfg.seniorClaim) * e0.cfg.hwNav <= gain * e0.cfg.seniorClaim + e0.cfg.hwNav,
      `E2: NAV ${U(e0.nav)} -> ${U(e1.nav)} (gain ${U(gain)} above hw ${U(e0.cfg.hwNav)}): claim ${U(e0.cfg.seniorClaim)} -> ${U(e1.cfg.seniorClaim)} (+${U(e1.cfg.seniorClaim - e0.cfg.seniorClaim)}, model ${U(bump)} = 30% of C_free/hw, C_free = C on the free live senior shares); Vj ${U(e0.vj)} -> ${U(e1.vj)}`);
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
  // ---------------- X: exits in a batch (impaired senior: paid its class value, the loss shared pro rata among seniors)
  if (isV5) {
  // v5: RequestExit IS the exit (shares leave the class at the class price into the ticket's own PV shares); LaunchBatch queues
  // exactly the tickets' PV shares in a launch window; CompleteExit pays exactly PV's payout for them; CancelExit is a re-deposit
  { const t = await requestIxs(T, bob, bJ, Keypair.generate(), Class.junior, 1n); await expectFail("X0.junior-exit-zero-value", t.ixs, [t.signers[0], t.signers[1]], TERR.exitTooSmall, "junior exit at junior value 0 pays 0"); }
  await expectFail("X0.launch-without-tickets", await launchIxs(T), [], TERR.noTickets, "LaunchBatch with no open ticket");
  const half = (await tokBal(aS)) / 2n, tkA = Keypair.generate(), tkC = Keypair.generate();
  const r0 = await snap(T);
  { const t = await requestIxs(T, alice, aS, tkA, Class.senior, half); await send(t.ixs, t.signers); }
  const r1 = await snap(T), tka = v2.parseTicket((await acct(tkA.publicKey))!)!;
  reqCheck("X1.request", `impaired senior RequestExit (value min(NAV, C) pro rata: the loss is shared by every senior)`, r0, r1, Class.senior, half, tka);
  const cHalf = (await tokBal(cS)) / 2n;
  { const t = await requestIxs(T, carol, cS, tkC, Class.senior, cHalf); await send(t.ixs, t.signers); }
  const r2 = await snap(T), tkc = v2.parseTicket((await acct(tkC.publicKey))!)!;
  reqCheck("X2.second-request", "a second senior ticket while one is open", r1, r2, Class.senior, cHalf, tkc);
  check("X2.second-ticket", r2.cfg.openTickets === 2n && r2.cfg.tktPv === tka.pvShares + tkc.pvShares,
    `both queued (no single exit slot): open ${r2.cfg.openTickets}; the tickets' PV shares ${r2.cfg.tktPv} = ${tka.pvShares} + ${tkc.pvShares}`);
  await send(await launchIxs(T), []);
  const bc = await cfgOf(T), rcp = parsePvReceipt((await acct(T.receipt))!), lq = await snap(T);
  const launchSlot = v2.parseCfg((await acct(T.cfg))!).batchLaunchSlot, wantReq = bc.tktPv < rcp.shares ? bc.tktPv : rcp.shares - 1n;
  check("X2.launch", bc.batchActive === 1n && bc.batchEligible === 2n && bc.batchPv === wantReq && rcp.pendingWithdrawShares === wantReq && launchSlot % bc.launchEvery < bc.launchWindow
    && bc.batchUnlock === model.batchUnlock(launchSlot, v0.withdrawDelaySlots, 300n, rcp.lastDepositSlot, v0.lockupSlots),
    `LaunchBatch at ${launchSlot} (slot % ${bc.launchEvery} = ${launchSlot % bc.launchEvery} < window ${bc.launchWindow}): PV request of exactly the tickets' PV shares ${rcp.pendingWithdrawShares} (min(tktPv ${bc.tktPv}, R-1) = ${wantReq}) of ${rcp.shares}; the classes' shares are not queued; PV exit cap ${U(rcp.exitCapPayout)} (live value ${U(model.pvValue(wantReq, lq.cap, lq.totSh))}); unlock ${bc.batchUnlock} == model; eligible ${bc.batchEligible}`);
  await expectFail("X2.launch-twice", await launchIxs(T), [], TERR.batchBusy, "a second LaunchBatch while a batch is open");
  { const s = await snap(T), all = model.pvValue(s.recSh, s.cap, s.totSh);
    check("X2.nav-excludes-tickets", s.cfg.tktPv === tka.pvShares + tkc.pvShares && s.nav === model.pvValue(s.recSh - s.cfg.tktPv, s.cap, s.totSh) && s.nav < all,
      `pool NAV ${U(s.nav)} = the receipt's ${s.recSh - s.cfg.tktPv} non-ticket PV shares only (all ${s.recSh} would be ${U(all)}): the queued shares belong to the tickets, no class holds any part of them`); }
  await expectFail("X3.complete-before-unlock", await completeIxs(T, tkA.publicKey, alice.kp.publicKey, alice.usdc, Class.senior), [], TERR.delayActive, "CompleteExit before the batch unlock (E5)");
  await waitSlot(bc.batchUnlock + 2n, "batch unlock");
  await expectFail("X4.complete-wrong-destination", await completeIxs(T, tkA.publicKey, alice.kp.publicKey, carol.usdc, Class.senior), [], TERR.badDestination, "destination token account owned by someone else");
  { const r = await completeExact("X5.complete", "alice's senior ticket (impaired tranche)", T, tkA.publicKey, alice, Class.senior);
    check("X5.no-dilution-senior", r.s1.vs * r.s.cfg.seniorShares >= r.s.vs * r.s1.cfg.seniorShares && r.s1.vj >= r.s.vj,
      `E3: no class pays any part of the ticket: Vs/Ss ${U(r.s.vs)}/${r.s.cfg.seniorShares} -> ${U(r.s1.vs)}/${r.s1.cfg.seniorShares}, Vj ${U(r.s.vj)} -> ${U(r.s1.vj)}`);
    await invariants(T, "X5.invariants", "after CompleteExit"); await conservation("X5.conservation"); }
  { const t = await completeIxs(T, tkA.publicKey, alice.kp.publicKey, alice.usdc, Class.senior), u1 = await tokBal(alice.usdc);
    await expectRefused("X6.double-complete", t, [], "completing a closed ticket", async () => (await tokBal(alice.usdc)) === u1); }
  await expectFail("X7.cancel-in-batch-refused", await cancelIxs(T, tkC.publicKey, carol, cS, Class.senior), [carol.kp], TERR.notCancelable,
    "CancelExit of a ticket whose PV shares are queued in the open batch (v5: no cancel out of PV's queue)");
  await completeExact("X7.complete-second-ticket", "carol's ticket of the same batch (PV keeps the snapshot per share after a partial burn)", T, tkC.publicKey, carol, Class.senior);
  { const c = await cfgOf(T), rc = parsePvReceipt((await acct(T.receipt))!);
    check("X8.batch-drained", c.batchEligible === 0n && c.openTickets === 0n && c.tktPv === 0n && rc.pendingWithdrawShares === 0n,
      `eligible ${c.batchEligible}, open ${c.openTickets}, tickets' PV shares ${c.tktPv}, PV queue ${rc.pendingWithdrawShares}`); }
  await send([closeIx(T)], []);
  { const c = await cfgOf(T), rc = parsePvReceipt((await acct(T.receipt))!); check("X8.close", c.batchActive === 0n && c.batchPv === 0n && rc.pendingWithdrawShares === 0n, "CloseBatch: PV request cancelled, no batch open"); }
  await invariants(T, "X8.invariants", "after the batch");
  // CancelExit is a re-deposit under the deposit rules: refused while the tranche is impaired (the ticket keeps its PV shares)
  const tki = Keypair.generate(); tkI = tki;
  { const i0 = await snap(T); const t = await requestIxs(T, alice, aS, tki, Class.senior, 1_000_000n); await send(t.ixs, t.signers);
    reqCheck("X9.request-outside-batch", "an impaired senior RequestExit with no batch open", i0, await snap(T), Class.senior, 1_000_000n, v2.parseTicket((await acct(tki.publicKey))!)!); }
  { const c0 = await cfgOf(T);
    await expectFail("X9.cancel-into-impaired-refused", await cancelIxs(T, tki.publicKey, alice, aS, Class.senior), [alice.kp], TERR.impaired, "CancelExit (a re-deposit at the class price) while NAV < C, like any deposit");
    const c1 = await cfgOf(T); check("X9.ticket-kept", !closed(await acct(tki.publicKey)) && c1.tktPv === c0.tktPv && c1.openTickets === 1n, `the refused cancel changed nothing: ticket open, tickets' PV shares ${c1.tktPv}`); }
  } else {
  { const t = await requestIxs(T, bob, bJ, Keypair.generate(), Class.junior, 1n); await expectFail("X0.junior-exit-zero-value", t.ixs, [t.signers[0], t.signers[1]], TERR.exitTooSmall, "junior exit at junior value 0 pays 0"); }
  await expectFail("X0.launch-without-tickets", await launchIxs(T), [], TERR.noTickets, "LaunchBatch with no open ticket");
  const half = (await tokBal(aS)) / 2n, tkA = Keypair.generate(), tkC = Keypair.generate();
  const r0 = await snap(T);
  { const t = await requestIxs(T, alice, aS, tkA, Class.senior, half); await send(t.ixs, t.signers); }
  const tka = v2.parseTicket((await acct(tkA.publicKey))!)!;
  check("X1.request", near(tka.claim, model.exit(half, r0.cfg.seniorShares, r0.vs)) && tka.shares === half, `senior ticket of ${half} shares: claim ${U(tka.claim)} (model ${U(model.exit(half, r0.cfg.seniorShares, r0.vs))})`);
  { const t = await requestIxs(T, carol, cS, tkC, Class.senior, (await tokBal(cS)) / 2n); await send(t.ixs, t.signers); }
  check("X2.second-ticket", (await cfgOf(T)).openTickets === 2n, "a second ticket while one is open: both queued (v2: no single exit slot)");
  await send(await launchIxs(T), []);
  const bc = await cfgOf(T), rcp = parsePvReceipt((await acct(T.receipt))!);
  const launchSlot = v2.parseCfg((await acct(T.cfg))!).batchLaunchSlot;
  const lq = await snap(T), wantReq = model.batchReq(bc.openClaim, lq.totSh, lq.cap, 2n, rcp.shares);
  check("X2.launch", bc.batchActive === 1n && bc.batchEligible === 2n && near(rcp.pendingWithdrawShares, wantReq) && rcp.pendingWithdrawShares < rcp.shares - 1n && bc.batchUnlock === model.batchUnlock(launchSlot, v0.withdrawDelaySlots, 300n, rcp.lastDepositSlot, v0.lockupSlots),
    `LaunchBatch at ${launchSlot}: PV request of ${rcp.pendingWithdrawShares} (model ceil(Σq ${U(bc.openClaim)} * T / cap) * 1.25 + 4 = ${wantReq}) of ${rcp.shares} receipt shares; unlock ${bc.batchUnlock} == model; eligible ${bc.batchEligible}`);
  await expectFail("X2.launch-twice", await launchIxs(T), [], TERR.batchBusy, "a second LaunchBatch while a batch is open");
  { const s = await snap(T); check("X2.nav-includes-batch", s.nav === model.pvValue(s.recSh, s.cap, s.totSh), "pool NAV still counts the batch's PV shares (the tickets are still in their class)"); }
  await expectFail("X3.complete-before-unlock", await completeIxs(T, tkA.publicKey, alice.kp.publicKey, alice.usdc, Class.senior), [], TERR.delayActive, "CompleteExit before the batch unlock (E5)");
  await waitSlot(bc.batchUnlock + 2n, "batch unlock");
  await expectFail("X4.complete-wrong-destination", await completeIxs(T, tkA.publicKey, alice.kp.publicKey, carol.usdc, Class.senior), [], TERR.badDestination, "destination token account owned by someone else");
  { const ub = await tokBal(alice.usdc), s0 = await snap(T);
    await send(await completeIxs(T, tkA.publicKey, alice.kp.publicKey, alice.usdc, Class.senior), []);
    const paid = (await tokBal(alice.usdc)) - ub, s1 = await snap(T);
    const live = model.exit(half, s0.cfg.seniorShares, s0.vs), target = model.target3(tka.claim, half, s0.cfg.seniorShares, s0.vs, s0.cfg.snapSS, s0.cfg.snapSV), delta = s0.nav - s1.nav;
    check("X5.complete", paid > 0n && near(paid, target) && closed(await acct(tkA.publicKey)) && near(s0.cfg.seniorClaim - s1.cfg.seniorClaim, paid) && s1.cfg.seniorClaim + paid >= s0.cfg.seniorClaim && s1.vj === s0.vj,
      `paid ${U(paid)} ~ target min(claim ${U(tka.claim)}, live ${U(live)}, launch share) ${U(target)}; pool NAV -${U(delta)}, claim ${U(s0.cfg.seniorClaim)} -> ${U(s1.cfg.seniorClaim)} (-target), junior value unchanged ${U(s1.vj)}; ticket closed`);
    check("X5.no-dilution-senior", nonDecr(s1.vs, s1.cfg.seniorShares, s0.vs, s0.cfg.seniorShares), `E3: Vs/Ss ${U(s0.vs)}/${s0.cfg.seniorShares} -> ${U(s1.vs)}/${s1.cfg.seniorShares}`);
    await invariants(T, "X5.invariants", "after CompleteExit"); await conservation("X5.conservation"); }
  { const t = await completeIxs(T, tkA.publicKey, alice.kp.publicKey, alice.usdc, Class.senior), u1 = await tokBal(alice.usdc);
    await expectRefused("X6.double-complete", t, [], "completing a closed ticket", async () => (await tokBal(alice.usdc)) === u1); }
  { const sh0 = await tokBal(cS);
    await send(await cancelIxs(T, tkC.publicKey, carol, cS, Class.senior), [carol.kp]);
    check("X7.cancel-in-impaired", (await tokBal(cS)) > sh0 && closed(await acct(tkC.publicKey)), "CancelExit while impaired: shares re-minted 1:1 (v2: no repricing, always allowed)"); }
  { const c = await cfgOf(T); check("X8.batch-drained", c.batchEligible === 0n && c.openTickets === 0n, `eligible ${c.batchEligible}, open ${c.openTickets}`); }
  await send([closeIx(T)], []);
  { const c = await cfgOf(T), rc = parsePvReceipt((await acct(T.receipt))!); check("X8.close", c.batchActive === 0n && rc.pendingWithdrawShares === 0n, "CloseBatch: PV request cancelled, no batch open"); }
  await invariants(T, "X8.invariants", "after the batch");
  }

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
  if (isV5 && tkI) {
    // v5 cancel = a re-deposit of the ticket's PV shares at the class price, under the deposit rules (whole tranche 1006, junior cover 1007)
    const tki = tkI, g = await snap(T), pv = v2.parseTicket((await acct(tki.publicKey))!)!.pvShares;
    const a = model.nav5(g.recSh, g.cfg.tktPv - pv, g.cap, g.totSh) - g.nav, claim2 = g.cfg.seniorClaim + a;
    const want = g.nav < g.cfg.seniorClaim ? TERR.impaired : g.vj * 10_000n < claim2 * g.cfg.juniorMinBps ? TERR.coverViolated : 0;
    if (want) await expectFail("G5.cancel-under-deposit-rules", await cancelIxs(T, tki.publicKey, alice, aS, Class.senior), [alice.kp], want,
      `alice's open ticket (${U(a)} of PV value) after the recovery: NAV ${U(g.nav)}, C ${U(g.cfg.seniorClaim)}, Vj ${U(g.vj)}: a senior re-deposit is refused like a deposit`);
    else { const sh0 = await tokBal(aS); await send(await cancelIxs(T, tki.publicKey, alice, aS, Class.senior), [alice.kp]);
      cancelCheck("G5.cancel-under-deposit-rules", "alice's open ticket after the recovery (whole, cover holds)", g, await snap(T), Class.senior, pv, (await tokBal(aS)) - sh0, closed(await acct(tki.publicKey))); }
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
