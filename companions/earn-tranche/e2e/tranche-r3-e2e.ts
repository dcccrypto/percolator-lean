/**
 * earn-tranche r3 FINDINGS e2e (council lean-earn-r3). Every row states the SAFE behaviour. Each finding has its OWN tranche
 * (own cfg, mints, PV receipt) and every group runs in a `phase`, so a RED row never makes another row fail. Runs on the
 * reviewed v3 ELF 2fb62936 (fail-first evidence in the r3 run logs); ported to the v6 ABI (lane lean-earn-fix5): a request
 * escrows class shares (a cancel returns exactly them), the scheduled launch converts each class's escrowed group at the
 * class price of its slot (rows *.launch-exact check it against the program's model to the atom).
 *   C   (#1)  cancelling a senior ticket after a gain: the free seniors keep the whole bump (C1), the canceller gets back at
 *             most its claim (C1), nothing is burned when nothing was gained (Cn)
 *   W   (#2,#3) a junior ticket whose class is wiped by a loss before the batch launch and recovers by the unlock:
 *             the PV request is sized from the live value, not from the claim (W.sizing); a zero target is not closed
 *             for 0, by a stranger or by the owner (W.zero-*); the ticket rolls into the next batch and is paid (W.rolled)
 *   L3  (#2)  a launch snapshot taken in a dip (value below the claim): a stranger cannot settle the ticket below its claim,
 *             the owner can (L3.*)
 *   U1  (#7)  an owner partial that would burn every share does not close the ticket short (U1.*)
 *   RB  (v6)  a launched ticket nobody completes rides the next batch: CloseBatch only after U + exitWindow, the next launch
 *             only once its group is materialised (permissionless), then it completes there at PV's exact payout. v6c: a
 *             close at expiry is refused while the open queue forfeits (1115), so RB launches at the end and its batch
 *             expires after a loss (no forfeit); FB is the forfeit case: launched in the loss, expired after the gain:
 *             CloseBatch 1115, strangers complete (in part too) at PV's cap, then the drained batch closes
 *   JP  (v6c) a junior group whose full launch would break the cover (a loss after the request) launches partly:
 *             l = floor((vj - need) * Sj / vj) of its shares (exact model), the rest owed back (jBack, still junior class
 *             shares); CompleteExit refuses the ticket until op 11 minted the rest back (1111); then it is paid exactly
 * Price path (Toly's bed driver): 0 -> gain (-3/+3) [C rows, W/L3/U1/RB/FB setup] -> 0 (loss) [launch W/L3/U1/FB] -> gain
 * [unlock; launch RB] -> 0 (loss) [RB expiry].
 */
import fs from "node:fs";
import { Keypair, PublicKey } from "@solana/web3.js";
import { U } from "../../../work/percolator-cli-local/scripts/_lean-lib.js";
import { parseDex } from "../../../work/percolator-cli-local/src/lean/index.js";
import {
  conn, P, PV, TP, DEX, DEXV, VAULT, funder, rows, check, acct, tokBal, say, send, customOf, mkUser, shareAta, waitSlot, goto, phase, cuRows, supply, pfl,
} from "./lib.js";
import { ELF_V, makeTranche, snap, cfgOf, doDeposit, requestIxs, launchIxs, completeIxs, syncIxs, cancelIxs, closeIx, parseTicketAny, Class, model, TERR, requireV6, ticketView, doLaunch, waitNextSlot, materializeIx, type Tranche, type Snap } from "./ops.js";
import { parsePvVault, parsePvReceipt } from "../../../work/percolator-cli-local/src/lean/index.js";
import * as v2 from "../client/tranche.js";

requireV6("tranche-r3-e2e.ts");
const isV5 = true;
type Launch = Awaited<ReturnType<typeof doLaunch>>;

const D = (x: number) => BigInt(Math.round(x * 1e6));
const P0 = { target: 3000n, minBps: 1000n, wd: 300n, window: 150n };
const PNC = { ...P0, minBps: 0n };
const SLACK = 2n;
async function tryLand(ixs: any[], signers: Keypair[]): Promise<string> {
  try { await send(ixs, signers, 1_400_000, false); return "landed"; } catch (e: any) { return `refused ${customOf(e) ?? String(e?.message ?? e).slice(0, 100)}`; }
}
const open_ = async (k: PublicKey) => { const b = await acct(k); return !!b && !!parseTicketAny(b); };
const tk = async (k: PublicKey) => parseTicketAny((await acct(k))!)!;
/** a ticket as the program sees it (a launched ticket's part of its group, materialised or not) */
const tv = async (t: Tranche, k: PublicKey) => (await ticketView(t, k))!;
const inBand = (paid: bigint, want: bigint) => paid + want / 100_000n + 2n >= want && paid <= want + SLACK;
/** v6: PV's state right before a completion and PV's exact payout for burning `x` of the ticket's OWN PV shares (its part of
 *  its group) (`model.pvPay` = min(floor(x*cap/T), floor(x*exitCap/pending)), PV:894-905), plus who may pay
 *  (`model.strangerMayPay`, v6c: `snap && capLim <= live`, in full or in part). */
async function pvQuote(t: Tranche, ticket: PublicKey, maxShares = 0n) {
  const tt = await tv(t, ticket), v = parsePvVault((await acct(t.vault))!), rc = parsePvReceipt((await acct(t.receipt))!), p = await pfl(t.pfl);
  const cap = p.capital + p.totalLockedMm, T = v.totalShares, P = rc.pendingWithdrawShares, E = rc.exitCapPayout, snap = v.withdrawDelaySlots > 0n;
  const b = tt.pvShares, x = maxShares > 0n && maxShares < b ? maxShares : b;
  const live = (x * cap) / T, capLim = snap ? (P === 0n ? 0n : (x * E) / P) : live;
  return { b, x, T, cap, P, E, snap, live, capLim, want: model.pvPay(snap, x, T, cap, P, E), stranger: model.strangerMayPay(snap, live, capLim, x, b, tt.claim) };
}
/** v6 CompleteExit of `x` (= `maxShares`, or the whole ticket) of the ticket's PV shares. The instructions are built first (they crank the
 *  oracle), then PV's state is read, then the transaction is sent: by a stranger, by the owner, or ("auto") by a stranger exactly when
 *  `strangerMayPay` holds. `exact`: the owner received EXACTLY PV's payout `model.pvPay` on the PV state read just before the send ("pre");
 *  anything else is a MISMATCH (the detail also shows PV's formula on the state at the CPI reconstructed from the post-state, for diagnosis). */
async function complete5(t: Tranche, ticket: PublicKey, owner: { kp: Keypair; usdc: PublicKey }, cls: number, o: { maxShares?: bigint; who?: "stranger" | "owner" | "auto" } = {}) {
  const ixs = await completeIxs(t, ticket, owner.kp.publicKey, owner.usdc, cls, o.maxShares ? { maxShares: o.maxShares } : {});
  const q = await pvQuote(t, ticket, o.maxShares ?? 0n), who = o.who ?? "auto";
  const signs = who === "owner" || (who === "auto" && !q.stranger);
  const last = ixs[ixs.length - 1]; last.keys[2] = { ...last.keys[2], isSigner: signs };
  const u0 = await tokBal(owner.usdc), c0 = await cfgOf(t);
  let landed = true, code: number | null = null, msg = "landed", sigRefused = false;
  try { await send(ixs, signs ? [owner.kp] : []); } catch (e: any) {
    landed = false; code = customOf(e); const full = `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`;
    sigRefused = code === null && /missing required signature/i.test(full); msg = `refused ${code ?? (sigRefused ? "MissingRequiredSignature" : full.slice(0, 160))}`;
  }
  const paid = (await tokBal(owner.usdc)) - u0, c1 = await cfgOf(t);
  const v1 = parsePvVault((await acct(t.vault))!), p1 = await pfl(t.pfl), cap1 = p1.capital + p1.totalLockedMm;
  const wantCpi = model.pvPay(q.snap, q.x, v1.totalShares + q.x, cap1 + paid, q.P, q.E);
  const how = !landed ? "-" : paid === q.want ? "pre" : "MISMATCH";
  const exact = landed && how === "pre" && paid > 0n;
  const isOpen = !!(await acct(ticket)) && !!parseTicketAny((await acct(ticket))!);
  const txt = `${signs ? "owner-signed" : "stranger"} ${msg}: burn ${q.x}/${q.b} PV shares, paid ${paid} (PV pays min(live ${q.live}, cap ${q.capLim}) = ${q.want}${how === "MISMATCH" ? `; PV's formula at the CPI ${wantCpi}, cap ${q.cap} -> ${cap1} + paid` : ""}; ${how})`;
  return { landed, code, msg, sigRefused, paid, q, signs, exact, how, open: isOpen, c0, c1, txt };
}
/** value of `shares` senior shares of `t` right now (floor(vs * shares / S)) */
const seniorValue = async (t: Tranche, shares: bigint) => { const s = await snap(t); return (s.vs * shares) / s.cfg.seniorShares; };

async function main() {
  console.log(`tranche r3 FINDINGS e2e (ELF_V ${ELF_V}): core ${P.toBase58()} PV ${PV.toBase58()} vault ${VAULT.toBase58()} tranche ${TP.toBase58()}`);
  await send([v2.initPins(TP, { authority: funder.publicKey, percolator: P, pvProgram: PV })], []);
  const v0 = parsePvVault((await acct(VAULT))!);
  say(`PV vault: lockup ${v0.lockupSlots}, withdrawDelay ${v0.withdrawDelaySlots}`);
  const dave = await mkUser(D(2000)), carol = await mkUser(D(2000)), erin = await mkUser(D(500)), mallory = await mkUser(D(200)), alice = await mkUser(D(2000));
  const g: Record<string, any> = {};
  const near = (a: bigint, b: bigint) => (a > b ? a - b : b - a) <= b / 1000n + 2n;

  // ---------------- setup at price 0: C0 (control, no ticket), C1 (carol's ticket), Cn (no gain)
  const C0 = await makeTranche("C0", P0), C1 = await makeTranche("C1", P0), Cn = await makeTranche("Cn", P0);
  for (const t of [C0, C1]) await phase(`${t.name}.setup`, async () => {
    const dJ = await shareAta(dave.kp, t.jMint), mS = await shareAta(mallory.kp, t.sMint), cS = await shareAta(carol.kp, t.sMint);
    await doDeposit(t, dave, dJ, Class.junior, D(20)); await doDeposit(t, mallory, mS, Class.senior, D(30)); await doDeposit(t, carol, cS, Class.senior, D(30));
    g[t.name] = { mS, cS, mShares: await tokBal(mS), cShares: await tokBal(cS) };
  });
  await phase("C1.request", async () => {
    const t = Keypair.generate(), r = await requestIxs(C1, carol, g.C1.cS, t, Class.senior, g.C1.cShares); await send(r.ixs, r.signers);
    g.C1.t = t; g.C1.tk = await tk(t.publicKey);
  });
  await phase("Cn", async () => {
    const dJ = await shareAta(dave.kp, Cn.jMint), cS = await shareAta(carol.kp, Cn.sMint);
    await doDeposit(Cn, dave, dJ, Class.junior, D(20)); await doDeposit(Cn, carol, cS, Class.senior, D(30));
    const sh = await tokBal(cS), t = Keypair.generate(), r = await requestIxs(Cn, carol, cS, t, Class.senior, sh); await send(r.ixs, r.signers);
    const s1 = await snap(Cn), tt = await tk(t.publicKey);
    await waitNextSlot();
    await send(cancelIxs(Cn, t.publicKey, carol, cS, Class.senior), [carol.kp]);
    const s2 = await snap(Cn), back = await tokBal(cS);
    // v6: the escrow goes back exactly (nothing was priced); nobody else moves
    check("Cn.no-gain-cancel-is-1to1", back === sh && tt.shares === sh && s2.S === s1.S && s2.cfg.seniorShares === s1.cfg.seniorShares && s2.cfg.seniorClaim === s1.cfg.seniorClaim && s2.cfg.pendS === 0n && !(await open_(t.publicKey)),
      `nothing gained while the ticket waited: carol gets back ${back} of ${sh} shares (exactly her escrow), class count ${s1.S} -> ${s2.S}, claim ${U(s1.cfg.seniorClaim)} -> ${U(s2.cfg.seniorClaim)}, escrow ${s1.cfg.pendS} -> ${s2.cfg.pendS}`);
  });

  // ---------------- round 1: a gain, then the cancel
  goto("-3.0", "+3.0", "R3-gain");
  await phase("C1", async () => {
    const a0 = await snap(C0), a1 = await snap(C1);
    await send(await syncIxs(C0), []); await send(await syncIxs(C1), []);
    const b0 = await snap(C0), b1 = await snap(C1);
    const bump0 = b0.cfg.seniorClaim - a0.cfg.seniorClaim, bump1 = b1.cfg.seniorClaim - a1.cfg.seniorClaim;
    const m0 = model.bump6(b0.nav, a0.cfg.hwNav, a0.cfg.seniorClaim, a0.cfg.seniorTargetBps, a0.S, a0.cfg.seniorDead), m1 = model.bump6(b1.nav, a1.cfg.hwNav, a1.cfg.seniorClaim, a1.cfg.seniorTargetBps, a1.S, a1.cfg.seniorDead);
    // v6: carol's escrowed shares are still senior class shares (live; bump6 counts them): the escrowed tranche bumps like the control
    check("C1.gain-bumps", bump0 > 0n && bump1 > 0n && bump0 === m0 && bump1 === m1 && near(bump1, bump0),
      `bump with no ticket (control) ${bump0} atoms (model ${m0}); with carol's escrowed ticket ${bump1} atoms (model ${m1}: the escrow is a live senior share until a launch)`);
    await waitNextSlot();
    await send(cancelIxs(C1, g.C1.t.publicKey, carol, g.C1.cS, Class.senior), [carol.kp]);
    const c1 = await snap(C1), back = await tokBal(g.C1.cS);
    const mVal1 = (c1.vs * g.C1.mShares) / c1.S, mVal0 = (b0.vs * g.C0.mShares) / b0.S;
    const cVal = (c1.vs * back) / c1.S, cVal0 = (b0.vs * g.C0.cShares) / b0.S;
    check("C1.free-senior-keeps-full-bump", mVal1 + 20_000n >= mVal0,
      `mallory (30 USDC free senior) holds ${U(mVal1)} after carol's ticket was cancelled, ${U(mVal0)} in the control tranche with no ticket (${mVal0 - mVal1} atoms apart; the bump is ${bump0})`);
    // v6: the cancel returns exactly the escrow: carol ends where holding would have left her (the control's carol), never above
    check("C1.canceller-not-above-claim", back === g.C1.cShares && c1.cfg.seniorClaim === b1.cfg.seniorClaim && c1.S === b1.S && cVal <= cVal0 + cVal0 / 1000n + 2n,
      `carol's ${g.C1.cShares} escrowed shares come back exactly (${back}); claim ${U(b1.cfg.seniorClaim)} -> ${U(c1.cfg.seniorClaim)}, S ${b1.S} -> ${c1.S} (unchanged by the cancel); she holds ${U(cVal)}, the control's carol (never requested) ${U(cVal0)}`);
    check("C1.class-count-is-ledger", c1.cfg.seniorShares === c1.S && c1.cfg.pendS === 0n,
      `class count ${c1.cfg.seniorShares} == supply ${c1.sSupply} + dead ${c1.cfg.seniorDead} + escrow ${c1.cfg.pendS}`);
  });

  // ---------------- setup at the gain price: W (wiped junior), L3 (dip), U1 (partial rounding)
  const W = await makeTranche("W", PNC), L3 = await makeTranche("L3", PNC), U1 = C0, RB = await makeTranche("RB", P0), FB = await makeTranche("FB", P0), JP = await makeTranche("JP", P0);
  await phase("W.setup", async () => {
    const eJ = await shareAta(erin.kp, W.jMint), aS = await shareAta(alice.kp, W.sMint);
    await doDeposit(W, erin, eJ, Class.junior, D(3)); await doDeposit(W, alice, aS, Class.senior, D(300));
    const sh = await tokBal(eJ), t = Keypair.generate(), r = await requestIxs(W, erin, eJ, t, Class.junior, sh); await send(r.ixs, r.signers);
    const s = await snap(W); g.W = { t, sh, q: (sh * s.vj) / s.Sj };   // v6: the escrow's junior value at the request (no price fixed)
  });
  await phase("L3.setup", async () => {
    const dJ = await shareAta(dave.kp, L3.jMint), eJ = await shareAta(erin.kp, L3.jMint), aS = await shareAta(alice.kp, L3.sMint);
    await doDeposit(L3, dave, dJ, Class.junior, D(20)); await doDeposit(L3, erin, eJ, Class.junior, D(10)); await doDeposit(L3, alice, aS, Class.senior, D(30));
    const sh = await tokBal(eJ), t = Keypair.generate(), r = await requestIxs(L3, erin, eJ, t, Class.junior, sh); await send(r.ixs, r.signers);
    const s = await snap(L3); g.L3 = { t, sh, q: (sh * s.vj) / s.Sj };
  });
  await phase("U1.setup", async () => {
    // C0 (control above) after the gain: the senior class pays more than 1 atom per share, so a ticket's claim q exceeds its shares
    await send(await syncIxs(U1), []);
    const half = g.C0.cShares / 2n, s0 = await snap(U1), t = Keypair.generate(), r = await requestIxs(U1, carol, g.C0.cS, t, Class.senior, half); await send(r.ixs, r.signers);
    g.U1 = { t, tk: await tk(t.publicKey) };
    const val = (half * s0.vs) / s0.S;   // v6: the escrow's senior value (the launch fixes the price)
    check("U1.setup-claim-above-shares", val > g.U1.tk.shares, `ticket: ${g.U1.tk.shares} shares escrowed, worth ${val} atoms at the senior class price (per-share value above 1 after the gain bump)`);
  });
  await phase("RB.setup", async () => {
    const dJ = await shareAta(dave.kp, RB.jMint), cS = await shareAta(carol.kp, RB.sMint);
    await doDeposit(RB, dave, dJ, Class.junior, D(20)); await doDeposit(RB, carol, cS, Class.senior, D(30));
    const t = Keypair.generate(), r = await requestIxs(RB, carol, cS, t, Class.senior, (await tokBal(cS)) / 2n); await send(r.ixs, r.signers);
    g.RB = { t };
  });
  await phase("FB.setup", async () => {
    const dJ = await shareAta(dave.kp, FB.jMint), cS = await shareAta(carol.kp, FB.sMint);
    await doDeposit(FB, dave, dJ, Class.junior, D(20)); await doDeposit(FB, carol, cS, Class.senior, D(30));
    const t = Keypair.generate(), r = await requestIxs(FB, carol, cS, t, Class.senior, (await tokBal(cS)) / 2n); await send(r.ixs, r.signers);
    g.FB = { t };
  });
  await phase("JP.setup", async () => {
    // cover need ceil(30 * 10%) = 3 USDC; juniors 3.2 (dave) + 2.0 (erin): erin's request keeps the cover now (3.2 >= 3), but a
    // loss of more than ~1% of the NAV before the launch leaves room for only part of her group (below ~6% none)
    const dJ = await shareAta(dave.kp, JP.jMint), eJ = await shareAta(erin.kp, JP.jMint), cS = await shareAta(carol.kp, JP.sMint);
    await doDeposit(JP, dave, dJ, Class.junior, D(3.2)); await doDeposit(JP, erin, eJ, Class.junior, D(2)); await doDeposit(JP, carol, cS, Class.senior, D(30));
    const sh = await tokBal(eJ), t = Keypair.generate(), r = await requestIxs(JP, erin, eJ, t, Class.junior, sh); await send(r.ixs, r.signers);
    g.JP = { t, sh, eJ };
  });

  // ---------------- round 2: a loss before the launches
  goto("0.0", "0.0", "R3-loss");
  await phase("W.launch", async () => {
    await send(await syncIxs(W), []);
    const s = await snap(W); g.Wpre = s;
    check("W.wiped", s.vj < g.W.q / 10n, `the vault lost: junior value ${U(s.vj)} (erin's escrow was worth ${U(g.W.q)} at the request; v6: it shares the class's losses until its launch), senior value ${U(s.vs)}`);
    const L: Launch = await doLaunch(W); g.WL = L;
    const s2 = L.b1;
    g.W.launched1 = L.m.jq > 0n;
    // v6: the escrowed group is converted at the live junior price of the launch slot (never from a claim): a wiped class converts
    // to its live value; a value that buys no PV share is not converted at all (the escrow waits for the next launch)
    check("W.batch-request-sized-to-live-value", L.exact && L.m.jv === (g.W.sh * (L.m.nav0 - (L.m.nav0 < L.m.C ? L.m.nav0 : L.m.C))) / L.b0.Sj
      && (L.m.jq > 0n ? s2.pend === L.m.jq && s2.cfg.tktPv === L.m.jq : s2.pend === 0n && s2.cfg.tktPv === 0n && s2.cfg.batchActive === 0n && s2.cfg.pendJ === g.W.sh),
      `a junior escrow of a wiped class (worth ${U(g.W.q)} at the request): ${L.detail}; ${L.m.jq > 0n ? `queued exactly the group's ${L.m.jq} PV shares (value ${U(L.m.jv)})` : `junior value ${U(L.m.jv)} buys no PV share: nothing converted or queued, the escrow (${s2.cfg.pendJ} shares) waits for the next launch`}`);
  });
  await phase("L3.launch", async () => {
    const L: Launch = await doLaunch(L3);
    const sL = L.b1, t0 = await tv(L3, g.L3.t.publicKey);
    // v6: the ticket's launch value is its part of the group at the junior price of the launch (a dip); PV's snapshot (exitCap) of
    // exactly its PV shares (L3's only ticket)
    const l0 = sL.exitCap; g.L3.l0 = l0; g.L3.v = t0.claim;
    check("L3.dip-at-launch", L.exact && t0.launched && l0 < g.L3.q && t0.claim < g.L3.q && sL.pend === t0.pvShares,
      `junior escrow worth ${U(g.L3.q)} at the request; launched in the dip at ${U(t0.claim)} (${L.detail}); PV's snapshot of its ${sL.pend} PV shares ${U(l0)}`);
  });
  await phase("U1.launch", async () => { const L: Launch = await doLaunch(U1); g.U1.E = L.b1.exitCap; check("U1.launch-exact", L.exact, L.detail); });
  await phase("JP.launch", async () => {
    const L: Launch = await doLaunch(JP), c1 = L.b1.cfg, t0 = await tv(JP, g.JP.t.publicKey);
    const need = model.ceilBps(c1.seniorClaim, c1.juniorMinBps), back = L.m.jp - L.m.jl;
    g.JP.E = L.b1.exitCap; g.JP.back = back;
    // v6c launchJunior (V6C-CHANGES 3): the whole group breaks the cover, so l of its p shares launch; jBack += p - l; S_j = supply + dead + pendJ + jBack
    check("JP.partial-launch-exact", L.exact && L.m.jl > 0n && L.m.jl < L.m.jp && c1.grpJFill === L.m.jl && c1.jBack === back && L.b1.vj >= need
      && L.b1.Sj === c1.juniorShares && t0.launched && t0.part === L.m.jl && t0.back === back,
      `${L.detail}; erin's ${g.JP.sh} escrowed shares: ${L.m.jl} launched, ${back} owed back (the ticket view: part ${t0.part}, back ${t0.back}); junior value left ${U(L.b1.vj)} >= cover ${U(need)}; S_j ${L.b1.Sj} (incl. jBack ${c1.jBack}) == cfg ${c1.juniorShares}`);
  });
  await phase("FB.launch", async () => { const L: Launch = await doLaunch(FB); g.FB.E = L.b1.exitCap; check("FB.launch-exact", L.exact && L.m.sq > 0n, L.detail); });
  goto("-3.0", "+3.0", "R3-recover");
  const unlock = (await Promise.all([W, L3, U1, FB, JP].map(async (t) => { try { return (await cfgOf(t)).batchUnlock; } catch { return 0n; } }))).reduce((a, b) => (a > b ? a : b), 0n);
  await waitSlot(unlock + 2n, "round-2 unlocks");

  await phase("W.zero", async () => {
    await send(await syncIxs(W), []);
    const q = g.W.q as bigint, e0 = await tokBal(erin.usdc);
    if (!g.W.launched1) {
      // v6: the wiped escrow was not converted (its value bought no PV share): it is no ticket of any batch, nobody can close it for 0
      const r1 = await tryLand(await completeIxs(W, g.W.t.publicKey, erin.kp.publicKey, erin.usdc, Class.junior), []);
      const r2 = await tryLand(await completeIxs(W, g.W.t.publicKey, erin.kp.publicKey, erin.usdc, Class.junior, { ownerSigns: true }), [erin.kp]);
      const t1 = await tv(W, g.W.t.publicKey);
      check("W.zero-target-not-closed-by-a-stranger", r1 === `refused ${TERR.notEligible}` && r2 === `refused ${TERR.notEligible}` && !t1.launched && t1.shares === g.W.sh && (await tokBal(erin.usdc)) === e0,
        `the junior class was wiped at the launch (worth ${U(g.Wpre.vj)}): erin's escrow was not converted at 0; a stranger's CompleteExit: ${r1}, the owner's: ${r2}; the ticket still escrows ${t1.shares} shares, 0 paid (request-time value ${U(q)})`);
      return;
    }
    const t1 = await tv(W, g.W.t.publicKey), q1 = await pvQuote(W, g.W.t.publicKey);
    g.W.q1 = q1;
    say(`W at the unlock: the ticket's ${t1.pvShares} PV shares: live ${U(q1.live)}, PV's batch-1 cap ${U(q1.capLim)} (launch value ${U(t1.claim)})`);
    const low = q1.capLim + t1.claim / t1.pvShares + 3n < t1.claim;
    check("W.zero-target-not-closed-by-a-stranger", q1.want > 0n && (!low || !q1.stranger),
      `the junior class was wiped (worth ${U(g.Wpre.vj)} at the launch) and erin's escrow was converted at that value: ${t1.pvShares} PV shares (launch value ${U(t1.claim)}); PV would pay ${U(q1.want)} for them (live ${U(q1.live)}, cap ${U(q1.capLim)}; a stranger ${q1.stranger ? "may complete only at that cap" : "may not complete"}), never 0`);
  });
  await phase("L3", async () => {
    await send(await syncIxs(L3), []);
    // the ticket's value is fixed at its launch (the launch value, here in a dip, recovered by the unlock). v6c (`strangerMayPay` =
    // snap && capLim <= live, handleCompleteExit): an outsider may complete, in part too, only when PV pays the burn its snapshot cap,
    // the most those PV shares will ever be paid; so no outsider settles the ticket below what PV owes for it (in a dip: owner only)
    const t0 = await tv(L3, g.L3.t.publicKey), e0 = await tokBal(erin.usdc);
    const sp = await complete5(L3, g.L3.t.publicKey, erin, Class.junior, { who: "stranger", maxShares: t0.pvShares / 2n });
    const okP = sp.q.stranger ? sp.landed && sp.exact && sp.paid === sp.q.capLim && sp.open : !sp.landed && sp.sigRefused && sp.open;
    check("L3.outsider-cannot-settle-below-claim", okP,
      `launch value ${U(t0.claim)} (escrow worth ${U(g.L3.q)} at the request), PV's launch snapshot ${U(g.L3.l0)}: a stranger's partial of ${sp.q.x} of ${t0.pvShares} PV shares (PV pays min(live ${U(sp.q.live)}, cap ${U(sp.q.capLim)})): ${sp.q.stranger ? `allowed (PV pays its cap), paid ${sp.paid}, want exactly the cap ${sp.q.capLim}` : `a dip: ${sp.msg}`}; ticket ${sp.open ? "still open" : "closed"}`);
    const r = await complete5(L3, g.L3.t.publicKey, erin, Class.junior);
    const tot = (await tokBal(erin.usdc)) - e0, capped = (!sp.landed || sp.q.capLim <= sp.q.live) && r.q.capLim <= r.q.live;
    check("L3.owner-settles-at-launch-value", r.landed && r.exact && !r.open && tot === sp.paid + r.paid && (capped ? tot === g.L3.l0 : tot <= g.L3.l0),
      `erin is paid exactly the launch snapshot of her PV shares (${g.L3.l0}${capped ? "" : ", or less: live below the cap"}): ${sp.landed ? `the stranger's partial ${sp.paid} + ` : ""}${r.txt}; ${tot} in total; ticket ${r.open ? "still open" : "closed"}`);
  });
  await phase("U1", async () => {
    // an owner partial that leaves the smallest remainder PV still pays for (k shares): the ticket is not closed short, then the rest completes
    const t = g.U1.t.publicKey, tt = await tv(U1, t), q0 = await pvQuote(U1, t), b = tt.pvShares;
    const ceil = (a: bigint, d: bigint) => (a + d - 1n) / d;
    const k = [1n, ceil(q0.T, q0.cap), q0.E === 0n ? 1n : ceil(q0.P, q0.E)].reduce((a, c) => (a > c ? a : c));
    const r1 = await complete5(U1, t, carol, Class.senior, { maxShares: b - k, who: "owner" }), rest = r1.open ? await tk(t) as v2.Ticket : null;
    check("U1.partial-never-closes-ticket-short", r1.landed && r1.exact && r1.q.x === b - k && rest !== null && rest.pvShares === k && rest.paid === r1.paid && r1.c0.tktPv - r1.c1.tktPv === b - k,
      `owner partial of ${b - k} of the ticket's ${b} PV shares (leaves ${k}): ${r1.txt}; ticket ${rest ? `still open with ${rest.pvShares} PV shares` : "CLOSED short"}; tktPv ${r1.c0.tktPv} -> ${r1.c1.tktPv}`);
    if (!rest) return;
    const r2 = await complete5(U1, t, carol, Class.senior), capped = r1.q.capLim <= r1.q.live && r2.q.capLim <= r2.q.live, tot = r1.paid + r2.paid;
    check("U1.rest-completes", r2.landed && r2.exact && !r2.open && (capped ? tot === g.U1.E : tot <= g.U1.E),
      `the rest (${k} PV shares) completes (${r2.signs ? "owner" : "permissionless at PV's cap"}): ${r2.txt}; carol received ${tot} in total = PV's launch snapshot ${g.U1.E} of the ticket's shares${capped ? "" : " (or less: live below the cap)"}`);
  });
  await phase("JP", async () => {
    const t = g.JP.t.publicKey, e0 = await tokBal(erin.usdc), j0 = await tokBal(g.JP.eJ);
    const r0 = await tryLand(await completeIxs(JP, t, erin.kp.publicKey, erin.usdc, Class.junior, { ownerSigns: true, noMaterialize: true }), [erin.kp]);
    const t0 = await tv(JP, t);
    check("JP.complete-needs-materialize", r0 === `refused ${TERR.groupOpen}` && t0.state === 0 && (await tokBal(erin.usdc)) === e0,
      `CompleteExit (owner-signed) of the partly launched junior ticket before op 11: ${r0} (want ${TERR.groupOpen}); ticket still escrowed, nothing paid`);
    const s0 = await snap(JP), m = await tryLand([materializeIx(JP, t, erin.kp.publicKey)], []), s1 = await snap(JP), t1 = await tv(JP, t), j1 = await tokBal(g.JP.eJ);
    check("JP.materialize-mints-back", m === "landed" && t1.state === 1 && t1.back === 0n && j1 - j0 === g.JP.back && s1.cfg.jBack === 0n && s1.cfg.grpJFill === 0n
      && s1.Sj === s0.Sj && s1.cfg.juniorShares === s0.cfg.juniorShares && t1.pvShares === t0.pvShares && t1.claim === t0.claim,
      `op 11 (no signer): ${m}; erin's junior balance ${j0} -> ${j1} (+${j1 - j0}, owed back ${g.JP.back}); jBack ${s0.cfg.jBack} -> ${s1.cfg.jBack}; S_j ${s0.Sj} -> ${s1.Sj} (class count unchanged: the back shares were junior class shares already); ticket state ${t1.state}, ${t1.pvShares} PV shares, launch value ${U(t1.claim)}`);
    const r = await complete5(JP, t, erin, Class.junior);
    check("JP.partial-ticket-paid", r.landed && r.exact && !r.open && r.q.b === t0.pvShares && (r.q.capLim <= r.q.live ? r.paid === g.JP.E : r.paid <= g.JP.E),
      `the launched part (${t0.pvShares} PV shares) is paid exactly PV's payout: ${r.txt}; PV's launch snapshot ${U(g.JP.E)}`);
  });
  await phase("FB", async () => {
    // v6c (handleCloseBatch, 1115): FB's batch launched in the loss and expires after the gain, so PV's snapshot cap of the open
    // queue is below its live value (the queue forfeits). A close at expiry would hand that forfeit back to the unpaid ticket: it
    // is refused, and anyone may complete the ticket at PV's cap instead (`strangerMayPay`, in part too); then the drained batch closes
    const t = g.FB.t.publicKey, c = await cfgOf(FB), t0 = await tv(FB, t);
    await waitSlot(c.batchUnlock + c.exitWindow + 2n, "FB batch window over");
    const s0 = await snap(FB), live0 = s0.totSh === 0n ? 0n : (s0.pend * s0.cap) / s0.totSh, forfeit = s0.pend > 0n && s0.snapOn && s0.exitCap < live0;
    const cl = await tryLand([closeIx(FB)], []), cc = await cfgOf(FB);
    check("FB.close-at-expiry-refused-while-forfeit", forfeit && cl === `refused ${TERR.forfeitOpen}` && cc.batchActive === 1n && cc.tktPv === t0.pvShares && (await open_(t)),
      `after U + exitWindow, PV's snapshot cap of the open queue ${U(s0.exitCap)} < its live value ${U(live0)} (${s0.pend} PV shares: the queue forfeits ${U(live0 - s0.exitCap)}): CloseBatch ${cl} (want ${TERR.forfeitOpen}); batch still active, the ticket keeps its ${cc.tktPv} PV shares`);
    const x = t0.pvShares / 2n, a0 = await tokBal(carol.usdc);
    const r1 = await complete5(FB, t, carol, Class.senior, { maxShares: x, who: "stranger" });
    check("FB.stranger-partial-at-cap", r1.q.stranger && r1.landed && r1.exact && r1.paid === r1.q.capLim && r1.open,
      `a stranger completes ${x} of the ticket's ${t0.pvShares} PV shares at PV's cap: ${r1.txt}; ticket ${r1.open ? "still open" : "closed"}`);
    const r2 = await complete5(FB, t, carol, Class.senior, { who: "stranger" });
    const tot = (await tokBal(carol.usdc)) - a0;
    check("FB.strangers-complete", r2.q.stranger && r2.landed && r2.exact && !r2.open && tot === r1.paid + r2.paid && tot === g.FB.E,
      `a stranger completes the rest: ${r2.txt}; carol received ${tot} in total == PV's launch snapshot of the ticket's shares ${g.FB.E} (the cap: nothing forfeited back to her, nothing taken)`);
    const cl2 = await tryLand([closeIx(FB)], []), c2 = await cfgOf(FB);
    check("FB.close-after-drained", cl2 === "landed" && c2.batchActive === 0n && c2.tktPv === 0n && c2.launchedOpen === 0n,
      `the drained batch closes: ${cl2}; batchActive ${c2.batchActive}, tktPv ${c2.tktPv}, launched open ${c2.launchedOpen}`);
  });
  await phase("W.roll", async () => {
    // erin's ticket rides the next launch (v6: if the wiped escrow was not converted, the next launch after the recovery converts it;
    // if it was, the batch expires, the group is materialised and the ticket rides the next batch) and is paid exactly PV's payout
    if (!(await open_(g.W.t.publicKey))) { check("W.rolled-ticket-paid", false, "the ticket was closed in the first batch: nothing to roll"); return; }
    if (g.W.launched1) {
      const c = await cfgOf(W);
      await waitSlot(c.batchUnlock + c.exitWindow + 2n, "W batch window over");
      await send([closeIx(W)], []);
      await send([materializeIx(W, g.W.t.publicKey, erin.kp.publicKey)], []);
    }
    const L: Launch = await doLaunch(W), c2 = L.b1.cfg, t1 = await tv(W, g.W.t.publicKey);
    await waitSlot(c2.batchUnlock + 2n, "W batch 2 unlock");
    await send(await syncIxs(W), []);
    const r = await complete5(W, g.W.t.publicKey, erin, Class.junior);
    const was = g.W.launched1 ? (g.W.q1?.want ?? 0n) : 0n;
    check("W.rolled-ticket-paid", L.exact && t1.launched && r.landed && r.exact && !r.open && r.q.b === t1.pvShares && r.paid > was && r.paid > 0n,
      `the ticket rode the next launch (after the recovery: ${L.detail}) with ${t1.pvShares} PV shares (launch value ${U(t1.claim)}): ${r.txt}; batch 1 would have paid ${U(was)}; the escrow was worth ${U(g.W.q)} at the request`);
  });

  await phase("RB", async () => {
    // a launched ticket nobody completes in its batch: the batch can only be closed after U + exitWindow; the next launch needs its
    // group materialised (permissionless); then the ticket rides the next batch with its PV shares and completes there. v6c: the
    // close at expiry needs a queue that does not forfeit (1115 otherwise, see FB), so RB launches at the gain and expires after a loss
    const L0: Launch = await doLaunch(RB); check("RB.launch-exact", L0.exact && L0.m.sq > 0n, L0.detail);
    const early = await tryLand([closeIx(RB)], []);   // CloseBatch while its ticket is pending and long before U + exitWindow
    goto("0.0", "0.0", "R3-RB-loss");
    const t = g.RB.t.publicKey, c = await cfgOf(RB), t0 = await tv(RB, t);
    await waitSlot(c.batchUnlock + c.exitWindow + 2n, "RB batch window over");
    await send(await syncIxs(RB), []);
    const s0 = await snap(RB), live0 = s0.totSh === 0n ? 0n : (s0.pend * s0.cap) / s0.totSh, forfeit = s0.pend > 0n && s0.snapOn && s0.exitCap < live0;
    const cl = await tryLand([closeIx(RB)], []), cc = await cfgOf(RB);
    check("RB.close-only-after-expiry", early === `refused ${TERR.batchOpen}` && !forfeit && cl === "landed" && cc.batchActive === 0n && cc.tktPv === t0.pvShares && cc.launchedOpen === 1n && (await open_(t)),
      `CloseBatch before U + W: ${early}; after (PV's snapshot cap ${U(s0.exitCap)} >= live ${U(live0)} of the ${s0.pend} queued PV shares: no forfeit): ${cl}; the unfinished ticket keeps its ${cc.tktPv} PV shares (launched ${cc.launchedOpen}), still open`);
    const l1 = await tryLand(await launchIxs(RB), []);
    const m = await tryLand([materializeIx(RB, t, carol.kp.publicKey)], []), t1 = await tk(t);
    const L: Launch = await doLaunch(RB), c2 = L.b1.cfg;
    check("RB.rides-next-batch", l1 === `refused ${TERR.groupOpen}` && m === "landed" && t1.state === 1 && t1.pvShares === t0.pvShares && t1.claim === t0.claim && L.exact && c2.batchActive === 1n && L.b1.pend === t0.pvShares && c2.batchEligible === 1n,
      `the next LaunchBatch before the group is materialised: ${l1}; Materialize (no signer): ${m}, state ${t1.state}, ${t1.pvShares} PV shares, launch value ${U(t1.claim)}; the launch: ${L.detail}; PV queue ${L.b1.pend} = the riding ticket's shares, eligible ${c2.batchEligible}`);
    await waitSlot(c2.batchUnlock + 2n, "RB batch 2 unlock");
    const r = await complete5(RB, t, carol, Class.senior);
    check("RB.completes-in-next-batch", r.landed && r.exact && !r.open && r.q.b === t0.pvShares,
      `the riding ticket completes in batch 2 (PV snapshot ${U(L.b1.exitCap)}): ${r.txt}; launch value ${U(t0.claim)}`);
  });

  {
    const d = parseDex((await acct(DEX))!); const spl = await tokBal(DEXV);
    const sum = d.totalCapital + d.totalInsurance + d.totalResidual + d.totalRewards + d.totalBuffer;
    check("Z.conservation-end", spl === d.vaultBalance && sum === d.vaultBalance, `SPL ${spl} == V ${d.vaultBalance} == C+I+R+F+B ${sum}`);
  }
}
main().then(() => {
  const bad = rows.filter((r) => !r.ok);
  fs.writeFileSync(process.env.OUT_JSON ?? "/tmp/tranche-r3.json", JSON.stringify({ elf: ELF_V, rows, failed: bad.length, cuRows }, null, 1));
  console.log(`\nR3 ELF_V ${ELF_V}: ${rows.length - bad.length} ok, ${bad.length} failed`);
  process.exit(bad.length ? 1 : 0);
}).catch((e) => { console.error("FATAL", e); fs.writeFileSync(process.env.OUT_JSON ?? "/tmp/tranche-r3.json", JSON.stringify({ elf: ELF_V, rows, fatal: String(e?.message ?? e) }, null, 1)); process.exit(1); });
