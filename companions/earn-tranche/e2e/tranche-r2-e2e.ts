/**
 * earn-tranche r2 FINDINGS e2e (council lean-earn-r2). Every row states the SAFE behaviour. Each finding has its OWN
 * tranche (own cfg, mints, PV receipt), and each group runs in a `phase` wrapper, so a RED row can never make another
 * row fail. Runs on the reviewed v2 ELF d01e5d3a with ELF_V=2 (fail-first) and on v3 (GREEN); same client (the v3 ABI
 * only adds optional fields, plus the share mints on Sync / LaunchBatch, which ELF_V=2 leaves out).
 *   G  (#1, VETO)  a vault GAIN while the batch is open: the exiter is paid its claim (senior G1, junior G2)
 *   B  (#2)        a gain while every live senior is ticketed: no bump, nothing stranded on dead shares (B1);
 *                  a dust free senior next to ticketed seniors gets no windfall (B2)
 *   Q  (#3)        a dust ticket queues dust in PV, not the whole receipt
 *   P  (#4)        partial completion: owner only; pays maxPay and keeps the rest of the ticket open
 *   L  (design)    a LOSS during the batch: the senior is paid its claim, the junior absorbs it (L1);
 *                  upside frozen at the launch, downside live, exactly as PV does for the tranche (L2)
 * Price path (Toly's bed driver): 0 -> gain (-3/+3) [round 1] -> 0 (loss) [L1] -> gain (-3/+3) [L2].
 */
import fs from "node:fs";
import { Keypair, PublicKey } from "@solana/web3.js";
import { parsePvVault, parsePvReceipt, parseDex, pvRequestVaultAmmExit } from "../../../work/percolator-cli-local/src/lean/index.js";
import { U } from "../../../work/percolator-cli-local/scripts/_lean-lib.js";
import {
  conn, P, PV, TP, DEX, DEXV, VAULT, LP, CTX, funder, rows, check, acct, tokBal, say, send, customOf, mkUser, shareAta, waitSlot, goto, phase, cuRows, pfl,
} from "./lib.js";
import { ELF_V, isV5, makeTranche, snap, cfgOf, doDeposit, requestIxs, launchIxs, completeIxs, syncIxs, parseTicketAny, Class, model, type Tranche } from "./ops.js";
import * as v2 from "../client/tranche.js";

const D = (x: number) => BigInt(Math.round(x * 1e6));
const P0 = { target: 3000n, minBps: 1000n, wd: 300n, window: 150n };
const PNC = { ...P0, minBps: 0n };
const SLACK = 2n; // PV pays at most one PV share (~1 atom) above the target: the ceil burn at the binding price
async function tryLand(ixs: any[], signers: Keypair[]): Promise<string> {
  try { await send(ixs, signers, 1_400_000, false); return "landed"; } catch (e: any) { return `refused ${customOf(e) ?? String(e?.message ?? e).slice(0, 100)}`; }
}
const open_ = async (k: PublicKey) => { const b = await acct(k); return !!b && !!parseTicketAny(b); };
const tk = async (k: PublicKey) => parseTicketAny((await acct(k))!)!;
/** complete and return what the owner received (0n and a FAIL row if it did not land) */
async function complete(id: string, t: Tranche, ticket: PublicKey, owner: { kp: Keypair; usdc: PublicKey }, cls: number, ownerSigns = false) {
  const u0 = await tokBal(owner.usdc);
  try { await send(await completeIxs(t, ticket, owner.kp.publicKey, owner.usdc, cls, ownerSigns ? { ownerSigns: true } : {}), ownerSigns ? [owner.kp] : []); }
  catch (e: any) { check(`${id}.complete-lands`, false, `CompleteExit refused with ${customOf(e) ?? String(e?.message ?? e).slice(0, 160)}`); return -1n; }
  return (await tokBal(owner.usdc)) - u0;
}
/** paid == want up to the ceil-burn excess (<= 1 PV share) and 0.001% + 2 atoms of drift between the request / launch
 *  snapshots and the slot the program priced (the veto shortfall was 4.6%) */
const inBand = (paid: bigint, want: bigint) => paid + want / 100_000n + 2n >= want && paid <= want + SLACK;
/** v5: PV's state right before a completion and PV's exact payout for burning `x` of the ticket's OWN PV shares
 *  (`model.pvPay` = min(floor(x*cap/T), floor(x*exitCap/pending)), PV:894-905), plus who may pay (`model.strangerMayPay`). */
async function pvQuote(t: Tranche, ticket: PublicKey, maxShares = 0n) {
  const tt = parseTicketAny((await acct(ticket))!)!, v = parsePvVault((await acct(t.vault))!), rc = parsePvReceipt((await acct(t.receipt))!), p = await pfl(t.pfl);
  const cap = p.capital + p.totalLockedMm, T = v.totalShares, P = rc.pendingWithdrawShares, E = rc.exitCapPayout, snap = v.withdrawDelaySlots > 0n;
  const b = tt.pvShares, x = maxShares > 0n && maxShares < b ? maxShares : b;
  const live = (x * cap) / T, capLim = snap ? (P === 0n ? 0n : (x * E) / P) : live;
  return { b, x, T, cap, P, E, snap, live, capLim, want: model.pvPay(snap, x, T, cap, P, E), stranger: model.strangerMayPay(snap, live, capLim, x, b, tt.claim) };
}
/** v5 CompleteExit of `x` (= `maxShares`, or the whole ticket) of the ticket's PV shares. The instructions are built first (they crank the
 *  oracle), then PV's state is read, then the transaction is sent: by a stranger, by the owner, or ("auto") by a stranger exactly when
 *  `strangerMayPay` holds. `exact`: the owner received EXACTLY PV's payout `model.pvPay` on the PV state read just before the send ("pre");
 *  anything else is a MISMATCH (the detail also shows PV's formula on the state at the CPI reconstructed from the post-state, for diagnosis). */
async function complete5(t: Tranche, ticket: PublicKey, owner: { kp: Keypair; usdc: PublicKey }, cls: number, o: { maxShares?: bigint; who?: "stranger" | "owner" | "auto" } = {}) {
  const ixs = await completeIxs(t, ticket, owner.kp.publicKey, owner.usdc, cls, o.maxShares ? { maxPay: o.maxShares } : {});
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

async function main() {
  console.log(`tranche r2 FINDINGS e2e (ELF_V ${ELF_V}): core ${P.toBase58()} PV ${PV.toBase58()} vault ${VAULT.toBase58()} tranche ${TP.toBase58()}`);
  await send([v2.initPins(TP, { authority: funder.publicKey, percolator: P, pvProgram: PV })], []);
  const v0 = parsePvVault((await acct(VAULT))!);
  say(`PV vault: lockup ${v0.lockupSlots}, withdrawDelay ${v0.withdrawDelaySlots}`);
  const dave = await mkUser(D(2000)), carol = await mkUser(D(2000)), bob = await mkUser(D(500)), erin = await mkUser(D(500));
  const alice = await mkUser(D(2000)), mallory = await mkUser(D(10)), stranger = await mkUser(0n);

  // ---------------- setup at price 0 (every group in its own tranche)
  const G1 = await makeTranche("G1", P0), G2 = await makeTranche("G2", PNC), B1 = await makeTranche("B1", P0), B2 = await makeTranche("B2", P0);
  const Q1 = await makeTranche("Q1", P0), P1 = await makeTranche("P1", P0), L1 = await makeTranche("L1", P0);
  const g: Record<string, any> = {};
  await phase("G1.setup", async () => {
    const dJ = await shareAta(dave.kp, G1.jMint), bS = await shareAta(bob.kp, G1.sMint), cS = await shareAta(carol.kp, G1.sMint);
    await doDeposit(G1, dave, dJ, Class.junior, D(20)); await doDeposit(G1, bob, bS, Class.senior, D(10)); await doDeposit(G1, carol, cS, Class.senior, D(50));
    const sh = await tokBal(cS), sb = await snap(G1);
    const t = Keypair.generate(), r = await requestIxs(G1, carol, cS, t, Class.senior, sh); await send(r.ixs, r.signers);
    const s = await snap(G1); g.G1 = { t, q: (await tk(t.publicKey)).claim, perShare0: [s.cfg.seniorClaim, s.cfg.seniorShares], req: { sh, C0: sb.cfg.seniorClaim, S0: sb.cfg.seniorShares, C1: s.cfg.seniorClaim, S1: s.cfg.seniorShares } };
  });
  await phase("G2.setup", async () => {
    const dJ = await shareAta(dave.kp, G2.jMint), eJ = await shareAta(erin.kp, G2.jMint), aS = await shareAta(alice.kp, G2.sMint);
    await doDeposit(G2, dave, dJ, Class.junior, D(20)); await doDeposit(G2, erin, eJ, Class.junior, D(5)); await doDeposit(G2, alice, aS, Class.senior, D(30));
    const t = Keypair.generate(), r = await requestIxs(G2, erin, eJ, t, Class.junior, await tokBal(eJ)); await send(r.ixs, r.signers);
    g.G2 = { t, q: (await tk(t.publicKey)).claim };
  });
  await phase("B1.setup", async () => {
    const dJ = await shareAta(dave.kp, B1.jMint), cS = await shareAta(carol.kp, B1.sMint);
    await doDeposit(B1, dave, dJ, Class.junior, D(20)); await doDeposit(B1, carol, cS, Class.senior, D(50));
    await send(await syncIxs(B1), []);
    const s0 = await snap(B1), deadVal0 = (s0.cfg.seniorClaim * s0.cfg.seniorDead) / s0.cfg.seniorShares;
    const t = Keypair.generate(), r = await requestIxs(B1, carol, cS, t, Class.senior, await tokBal(cS)); await send(r.ixs, r.signers);
    g.B1 = { t, q: (await tk(t.publicKey)).claim, deadVal0 };
  });
  await phase("B2.setup", async () => {
    const dJ = await shareAta(dave.kp, B2.jMint), cS = await shareAta(carol.kp, B2.sMint), mS = await shareAta(mallory.kp, B2.sMint);
    await doDeposit(B2, dave, dJ, Class.junior, D(10)); await doDeposit(B2, carol, cS, Class.senior, D(30)); await doDeposit(B2, mallory, mS, Class.senior, D(1));
    const t = Keypair.generate(), r = await requestIxs(B2, carol, cS, t, Class.senior, await tokBal(cS)); await send(r.ixs, r.signers);
    g.B2 = { t, q: (await tk(t.publicKey)).claim, mS, mShares: await tokBal(mS) };
  });
  await phase("Q1.setup", async () => {
    const dJ = await shareAta(dave.kp, Q1.jMint), aS = await shareAta(alice.kp, Q1.sMint), mJ = await shareAta(mallory.kp, Q1.jMint);
    await doDeposit(Q1, dave, dJ, Class.junior, D(100)); await doDeposit(Q1, alice, aS, Class.senior, D(300)); await doDeposit(Q1, mallory, mJ, Class.junior, D(0.05));
    const t = Keypair.generate(), r = await requestIxs(Q1, mallory, mJ, t, Class.junior, await tokBal(mJ)); await send(r.ixs, r.signers);
    g.Q1 = { t, q: (await tk(t.publicKey)).claim };
  });
  await phase("P1.setup", async () => {
    const dJ = await shareAta(dave.kp, P1.jMint), aS = await shareAta(alice.kp, P1.sMint);
    await doDeposit(P1, dave, dJ, Class.junior, D(20)); await doDeposit(P1, alice, aS, Class.senior, D(40));
    const quarter = (await tokBal(aS)) / 4n, t1 = Keypair.generate(), t2 = Keypair.generate();
    { const r = await requestIxs(P1, alice, aS, t1, Class.senior, quarter); await send(r.ixs, r.signers); }
    { const r = await requestIxs(P1, alice, aS, t2, Class.senior, 2n * quarter); await send(r.ixs, r.signers); }
    g.P1 = { t1, t2 };
  });
  await phase("L1.setup", async () => {
    const dJ = await shareAta(dave.kp, L1.jMint), cS = await shareAta(carol.kp, L1.sMint);
    await doDeposit(L1, dave, dJ, Class.junior, D(20)); await doDeposit(L1, carol, cS, Class.senior, D(30));
    const t = Keypair.generate(), r = await requestIxs(L1, carol, cS, t, Class.senior, await tokBal(cS)); await send(r.ixs, r.signers);
    g.L1 = { t, q: (await tk(t.publicKey)).claim };
  });

  // ---------------- round 1: launch, then a vault GAIN while the batches are open
  const R1 = [G1, G2, B1, B2, Q1, P1];
  for (const t of R1) await phase(`${t.name}.launch`, async () => { await send(await launchIxs(t), []); });
  await phase("Q1", async () => {
    const s = await snap(Q1), need = (g.Q1.q * s.totSh + s.cap - 1n) / s.cap;
    if (isV5) {
      const b = (await tk(g.Q1.t.publicKey)).pvShares, want = s.cfg.tktPv < s.recSh ? s.cfg.tktPv : s.recSh - 1n;
      check("Q1.batch-request-sized-to-tickets", s.pend > 0n && s.cfg.tktPv === b && s.pend === want && s.cfg.batchPv === s.pend && s.pend <= 2n * need + 4n,
        `one dust junior ticket (value ${U(g.Q1.q)}, its own ${b} PV shares): the batch queued exactly the tickets' PV shares, ${s.pend} (= min(tktPv ${s.cfg.tktPv}, R-1)) of ${s.recSh} receipt shares; the classes' shares keep earning PV reward slots (PV:878-889)`);
    } else
    check("Q1.batch-request-sized-to-tickets", s.pend > 0n && s.pend <= 2n * need + 4n,
      `one dust junior ticket (claim ${U(g.Q1.q)} ~ ${need} PV shares): the batch queued ${s.pend} of ${s.recSh} receipt shares (= ${U((s.pend * s.cap) / s.totSh)}); the rest keeps earning PV reward slots (PV:878-889)`);
    const ammArgs = { vault: VAULT, vaultPortfolio: LP, matcherProgram: v0.matcherProgram, matcherCtx: CTX };
    const r7 = await tryLand([pvRequestVaultAmmExit(PV, ammArgs)], []);
    check("Q1.dust-ticket-cannot-force-amm-exit", r7 !== "landed", `a stranger's PV op 7 RequestVaultAmmExit after the dust ticket's batch: ${r7}`);
  });
  for (const t of [B1, B2]) await phase(`${t.name}.presync`, async () => { await send(await syncIxs(t), []); g[`${t.name}pre`] = await snap(t); });
  goto("-3.0", "+3.0", "R2-gain");
  await phase("B1", async () => {
    const s0 = g.B1pre, s1 = (await send(await syncIxs(B1), []), await snap(B1));
    const gain = s1.nav > s0.cfg.hwNav ? s1.nav - s0.cfg.hwNav : 0n, bump = s1.cfg.seniorClaim - s0.cfg.seniorClaim;
    check("B1.gain-seen", gain > 0n, `NAV ${U(s0.nav)} -> ${U(s1.nav)}, gain above hw ${gain}`);
    check("B1.no-bump-all-ticketed", bump === 0n, isV5
      ? `every live senior share left the class with carol's request (live supply ${s1.sSupply}, class count ${s1.cfg.seniorShares} = dead ${s1.cfg.seniorDead}): bump ${bump} atoms`
      : `every live senior share is in carol's ticket (live supply ${s1.sSupply}, pending ${s1.cfg.pendSenior}): bump ${bump} atoms`);
  });
  await phase("B2", async () => {
    const s0 = g.B2pre, s1 = (await send(await syncIxs(B2), []), await snap(B2));
    const gain = s1.nav > s0.cfg.hwNav ? s1.nav - s0.cfg.hwNav : 0n, bump = s1.cfg.seniorClaim - s0.cfg.seniorClaim;
    const pendS = isV5 ? 0n : s0.cfg.pendSenior; // v5: a ticket's shares left the class at the request; the class holds only live + dead shares
    const cFree = (s0.cfg.seniorClaim * (s0.cfg.seniorShares - s0.cfg.seniorDead - pendS)) / s0.cfg.seniorShares;
    const cap = s0.cfg.hwNav === 0n ? 0n : ((gain * cFree) / s0.cfg.hwNav * 3000n) / 10_000n;
    check("B2.bump-only-free-seniors", gain > 0n && bump <= cap + 2n,
      `gain ${gain}: bump ${bump} atoms vs the free seniors' cap ${cap} (free claim ${U(cFree)} of C ${U(s0.cfg.seniorClaim)}; ${isV5 ? "carol's ticketed shares left the class at her request" : `${U(s0.cfg.pendSenior)} shares ticketed`})`);
  });
  const unlock1 = (await Promise.all(R1.map(async (t) => { try { return (await cfgOf(t)).batchUnlock; } catch { return 0n; } }))).reduce((a, b) => (a > b ? a : b), 0n);
  await waitSlot(unlock1 + 2n, "round-1 unlocks");

  if (isV5) await phase("G1", async () => {
    await send(await syncIxs(G1), []);
    const s0 = await snap(G1), r = await complete5(G1, g.G1.t.publicKey, carol, Class.senior, { who: "stranger" }), s1 = await snap(G1);
    const q = g.G1.q, rq = g.G1.req;
    check("G1.gain-exit-paid-in-full", r.landed && r.exact && !r.signs && r.q.capLim <= r.q.live && inBand(r.paid, q) && !r.open,
      `vault GAINED while carol's senior ticket waited: a stranger completes it at PV's snapshot cap (live ${r.q.live} >= cap ${r.q.capLim}): ${r.txt}; request value ${q} (${r.paid >= q ? "+" : "-"}${r.paid >= q ? r.paid - q : q - r.paid} atoms)`);
    const drop = rq.C0 - rq.C1, pro = (rq.sh * rq.C0) / rq.S0;
    check("G1.class-charged-target", drop <= pro && rq.C1 * rq.S0 >= rq.C0 * rq.S1 && s1.cfg.seniorClaim === s0.cfg.seniorClaim && s1.cfg.seniorShares === s0.cfg.seniorShares && s1.nav >= s0.nav,
      `the senior class is charged once, at the request: claim ${U(rq.C0)} -> ${U(rq.C1)} (-${U(drop)} <= carol's pro-rata ${U(pro)}; per-share claim kept); the completion charges no class: claim ${U(s0.cfg.seniorClaim)} -> ${U(s1.cfg.seniorClaim)}, count ${s0.cfg.seniorShares} -> ${s1.cfg.seniorShares}, NAV ${U(s0.nav)} -> ${U(s1.nav)}`);
    const [c0, ss0] = g.G1.perShare0;
    check("G1.stayer-not-diluted", s1.cfg.seniorClaim * ss0 >= c0 * s1.cfg.seniorShares && s1.vs === s1.cfg.seniorClaim,
      `bob's senior claim per share ${U(c0)}/${ss0} -> ${U(s1.cfg.seniorClaim)}/${s1.cfg.seniorShares}; senior whole (Vs == C)`);
    check("G1.junior-bears-forfeit", s1.vj >= s0.vj && s1.cfg.juniorShares === s0.cfg.juniorShares && s1.vj > 0n,
      `junior ${U(s0.vj)} -> ${U(s1.vj)}: pays no part of the ticket (the ticket is paid from its own PV shares; PV's forfeit live - cap = ${r.q.live - r.q.capLim} stays in PV)`);
  });
  else await phase("G1", async () => {
    await send(await syncIxs(G1), []);
    const s0 = await snap(G1), paid = await complete("G1", G1, g.G1.t.publicKey, carol, Class.senior), s1 = await snap(G1);
    if (paid < 0n) return;
    check("G1.gain-exit-paid-in-full", inBand(paid, g.G1.q),
      `vault GAINED while carol's senior ticket waited: paid ${paid} for claim ${g.G1.q} (${paid >= g.G1.q ? "+" : "-"}${paid >= g.G1.q ? paid - g.G1.q : g.G1.q - paid} atoms)`);
    check("G1.class-charged-target", inBand(s0.cfg.seniorClaim - s1.cfg.seniorClaim, g.G1.q) && s0.cfg.seniorClaim - s1.cfg.seniorClaim <= g.G1.q,
      `senior claim ${U(s0.cfg.seniorClaim)} -> ${U(s1.cfg.seniorClaim)} (-${U(s0.cfg.seniorClaim - s1.cfg.seniorClaim)}, claim ${U(g.G1.q)}); pool NAV -${U(s0.nav - s1.nav)} (PV's forfeit on the burned shares stays with the junior)`);
    const [c0, ss0] = g.G1.perShare0;
    check("G1.stayer-not-diluted", s1.cfg.seniorClaim * ss0 >= c0 * s1.cfg.seniorShares && s1.vs === s1.cfg.seniorClaim,
      `bob's senior claim per share ${U(c0)}/${ss0} -> ${U(s1.cfg.seniorClaim)}/${s1.cfg.seniorShares}; senior whole (Vs == C)`);
    check("G1.junior-bears-forfeit", s1.vj + (s0.nav - s1.nav) >= s0.vj + g.G1.q - g.G1.q / 100_000n - 2n && s1.vj > 0n,
      `junior ${U(s0.vj)} -> ${U(s1.vj)}: pays PV's forfeit ${U(s0.nav - s1.nav - (paid < g.G1.q ? paid : g.G1.q))} out of the gain it received on the ticketed shares`);
  });
  if (isV5) await phase("G2", async () => {
    await send(await syncIxs(G2), []);
    const s0 = await snap(G2), r = await complete5(G2, g.G2.t.publicKey, erin, Class.junior, { who: "stranger" }), s1 = await snap(G2);
    check("G2.gain-junior-exit-paid-in-full", r.landed && r.exact && !r.signs && r.q.capLim <= r.q.live && inBand(r.paid, g.G2.q) && !r.open,
      `vault GAINED while erin's junior ticket waited: ${r.txt}; request value ${g.G2.q}`);
    check("G2.seniors-untouched", s1.cfg.seniorClaim === s0.cfg.seniorClaim && s1.vs === s1.cfg.seniorClaim && s1.nav >= s0.nav,
      `senior claim ${U(s0.cfg.seniorClaim)} -> ${U(s1.cfg.seniorClaim)}, senior value ${U(s1.vs)}, NAV ${U(s0.nav)} -> ${U(s1.nav)}`);
  });
  else await phase("G2", async () => {
    await send(await syncIxs(G2), []);
    const s0 = await snap(G2), paid = await complete("G2", G2, g.G2.t.publicKey, erin, Class.junior), s1 = await snap(G2);
    if (paid < 0n) return;
    check("G2.gain-junior-exit-paid-in-full", inBand(paid, g.G2.q), `vault GAINED while erin's junior ticket waited: paid ${paid} for claim ${g.G2.q}`);
    check("G2.seniors-untouched", s1.cfg.seniorClaim >= s0.cfg.seniorClaim && s1.cfg.seniorClaim - s0.cfg.seniorClaim <= s0.cfg.seniorClaim / 100_000n + 2n && s1.vs === s1.cfg.seniorClaim, `senior claim ${U(s0.cfg.seniorClaim)} -> ${U(s1.cfg.seniorClaim)}, senior value ${U(s1.vs)}`);
  });
  await phase("B1.exit", async () => {
    let paid: bigint;
    if (isV5) {
      const r = await complete5(B1, g.B1.t.publicKey, carol, Class.senior); paid = r.paid;
      check("B1.paid-in-full", r.landed && r.exact && inBand(paid, g.B1.q) && !r.open, `${r.txt}; request value ${g.B1.q}`);
      if (!r.landed) return;
    } else {
      paid = await complete("B1", B1, g.B1.t.publicKey, carol, Class.senior);
      if (paid < 0n) return;
      check("B1.paid-in-full", inBand(paid, g.B1.q), `carol paid ${paid} for claim ${g.B1.q}`);
    }
    const s1 = await snap(B1);
    check("B1.residual-claim-is-dead-value", s1.cfg.seniorClaim <= g.B1.deadVal0 + 2n,
      `after the only live senior left, the dead senior shares hold ${s1.cfg.seniorClaim} atoms (their value before: ${g.B1.deadVal0}); stranded ${s1.cfg.seniorClaim - g.B1.deadVal0}`);
  });
  await phase("B2.exit", async () => {
    if (isV5) { const r = await complete5(B2, g.B2.t.publicKey, carol, Class.senior); if (!r.landed || !r.exact) { check("B2.complete-lands", false, r.txt); return; } }
    else { const paid = await complete("B2", B2, g.B2.t.publicKey, carol, Class.senior); if (paid < 0n) return; }
    const s1 = await snap(B2);
    const mVal = (s1.vs * g.B2.mShares) / s1.cfg.seniorShares;
    check("B2.dust-senior-no-windfall", mVal <= (D(1) * 110n) / 100n,
      `mallory (1 USDC free senior next to carol's 30 USDC ticket) holds ${U(mVal)} after the gain and carol's exit (v2 bumped the ticketed claim and handed it to her)`);
  });
  if (isV5) await phase("Q1.exit", async () => {
    const r = await complete5(Q1, g.Q1.t.publicKey, mallory, Class.junior);
    check("Q1.dust-ticket-paid", r.landed && r.exact && inBand(r.paid, g.Q1.q) && !r.open, `the dust ticket is paid from its own small queue: ${r.txt}; request value ${g.Q1.q}`);
  });
  else await phase("Q1.exit", async () => {
    const paid = await complete("Q1", Q1, g.Q1.t.publicKey, mallory, Class.junior);
    if (paid >= 0n) check("Q1.dust-ticket-paid", inBand(paid, g.Q1.q), `the dust ticket is paid ${paid} for claim ${g.Q1.q} from its small queue`);
  });
  if (isV5) {
    // v5: a partial is in the ticket's own PV shares (maxShares); only the owner times a partial (PV lets only a receipt's owner time a withdrawal)
    await phase("P1.stranger", async () => {
      const t1 = g.P1.t1.publicKey, tt = await tk(t1), a0 = await tokBal(alice.usdc), c0 = await cfgOf(P1);
      const r = await complete5(P1, t1, alice, Class.senior, { maxShares: tt.pvShares / 2n, who: "stranger" });
      const t1b = (await open_(t1)) ? await tk(t1) : null, c1 = await cfgOf(P1);
      check("P1.partial-needs-owner", !r.landed && r.sigRefused && t1b !== null && t1b.pvShares === tt.pvShares && (await tokBal(alice.usdc)) === a0 && c1.tktPv === c0.tktPv,
        `a stranger's CompleteExit of ${tt.pvShares / 2n} of the ticket's ${tt.pvShares} PV shares (owner not signing): ${r.msg}; ticket ${t1b ? `still open with ${t1b.pvShares} PV shares` : "CLOSED"}, ${(await tokBal(alice.usdc)) - a0} paid`);
    });
    await phase("P1.owner", async () => {
      const t2 = g.P1.t2.publicKey, tt = await tk(t2), x = tt.pvShares / 3n;
      const r1 = await complete5(P1, t2, alice, Class.senior, { maxShares: x, who: "owner" }), rest = r1.open ? v2.parseTicket((await acct(t2))!) : null;
      check("P1.owner-partial", r1.landed && r1.exact && r1.q.x === x && rest !== null && rest.pvShares === tt.pvShares - x && rest.paid === r1.paid && rest.claim === tt.claim - (tt.claim * x) / tt.pvShares && r1.c0.tktPv - r1.c1.tktPv === x,
        `alice burns ${x} of her ticket's ${tt.pvShares} PV shares now (PV's per-withdraw exit gate): ${r1.txt}; ticket ${rest ? `open with ${rest.pvShares} PV shares, paid so far ${rest.paid}, request value ${tt.claim} -> ${rest.claim} (pro rata)` : "CLOSED"}; tktPv ${r1.c0.tktPv} -> ${r1.c1.tktPv}`);
      if (!rest) return;
      const r2 = await complete5(P1, t2, alice, Class.senior);
      check("P1.rest-completes", r2.landed && r2.exact && !r2.open && inBand(r1.paid + r2.paid, tt.claim),
        `the rest of the ticket completes (${r2.signs ? "owner" : "permissionless at PV's cap"}): ${r2.txt}; alice received ${r1.paid + r2.paid} in total for the request value ${tt.claim}`);
    });
    await phase("P1.cleanup", async () => { if (await open_(g.P1.t1.publicKey)) await complete5(P1, g.P1.t1.publicKey, alice, Class.senior, { who: "owner" }); });
  } else {
  await phase("P1.stranger", async () => {
    const t1 = g.P1.t1.publicKey, tt = await tk(t1), a0 = await tokBal(alice.usdc);
    const r = await tryLand(await completeIxs(P1, t1, alice.kp.publicKey, alice.usdc, Class.senior, { maxPay: tt.claim / 2n }), []);
    check("P1.partial-needs-owner", r !== "landed" && (await open_(t1)) && (await tokBal(alice.usdc)) === a0,
      `a stranger's CompleteExit with maxPay ${U(tt.claim / 2n)} (owner not signing): ${r}; ticket ${(await open_(t1)) ? "still open" : "CLOSED"}`);
  });
  await phase("P1.owner", async () => {
    const t2 = g.P1.t2.publicKey, tt = await tk(t2), x = tt.claim / 3n, a0 = await tokBal(alice.usdc);
    let r = "landed"; try { await send(await completeIxs(P1, t2, alice.kp.publicKey, alice.usdc, Class.senior, { maxPay: x, ownerSigns: true }), [alice.kp]); } catch (e: any) { r = `refused ${customOf(e) ?? String(e?.message ?? e).slice(0, 100)}`; }
    const paid1 = (await tokBal(alice.usdc)) - a0, still = await open_(t2), rest = still ? await tk(t2) : null;
    const usedOk = rest !== null && rest.shares < tt.shares && rest.shares >= tt.shares - (tt.shares * x + tt.claim - 1n) / tt.claim - 1n;
    check("P1.owner-partial", r === "landed" && inBand(paid1, x) && still && usedOk && rest!.claim <= tt.claim - x + 1n,
      `alice takes ${U(x)} of her ${U(tt.claim)} ticket now (PV's per-withdraw exit gate): ${r}, paid ${paid1}; ticket ${still ? `open with ${rest!.shares}/${tt.shares} shares, claim ${U(rest!.claim)}` : "CLOSED"}`);
    if (still) {
      const a1 = await tokBal(alice.usdc), cl = rest!.claim;
      const paid2 = await complete("P1.rest", P1, t2, alice, Class.senior);
      check("P1.rest-completes", paid2 >= 0n && inBand(paid2, cl) && !(await open_(t2)), `the rest of the ticket completes (permissionless): paid ${paid2} for the remaining claim ${cl}`);
      void a1;
    }
  });
  await phase("P1.cleanup", async () => { if (await open_(g.P1.t1.publicKey)) await complete("P1.t1", P1, g.P1.t1.publicKey, alice, Class.senior); });
  }

  // ---------------- round 2: L1 rides a LOSS during its batch; L2's ticket sees a loss before its launch and a gain during it
  const L2 = await makeTranche("L2", PNC);
  await phase("L2.setup", async () => {
    const dJ = await shareAta(dave.kp, L2.jMint), eJ = await shareAta(erin.kp, L2.jMint), aS = await shareAta(alice.kp, L2.sMint);
    await doDeposit(L2, dave, dJ, Class.junior, D(20)); await doDeposit(L2, erin, eJ, Class.junior, D(10)); await doDeposit(L2, alice, aS, Class.senior, D(30));
    const t = Keypair.generate(), r = await requestIxs(L2, erin, eJ, t, Class.junior, await tokBal(eJ)); await send(r.ixs, r.signers);
    g.L2 = { t, q: (await tk(t.publicKey)).claim };
  });
  await phase("L1.launch", async () => { await send(await launchIxs(L1), []); g.L1pre = await snap(L1); });
  goto("0.0", "0.0", "R2-loss");
  if (isV5) await phase("L1", async () => {
    await waitSlot((await cfgOf(L1)).batchUnlock + 2n, "L1 unlock");
    await send(await syncIxs(L1), []); // refresh the legs so the pool NAV shows the loss before the exit
    const s0 = await snap(L1), t1 = g.L1.t.publicKey, c0 = await tokBal(carol.usdc);
    // a ticket whose PV value fell below PV's snapshot cap: a stranger may not time its payout (PV lets only a receipt's owner do that)
    const rs = await complete5(L1, t1, carol, Class.senior, { who: "stranger" });
    const strangerOk = !rs.landed && rs.sigRefused && (await open_(t1)) && (await tokBal(carol.usdc)) === c0;
    const r = await complete5(L1, t1, carol, Class.senior, { who: "owner" }), s1 = await snap(L1);
    check("L1.loss-during-batch-senior-paid-claim", strangerOk && rs.q.live < rs.q.capLim && r.landed && r.exact && r.paid === r.q.live && !r.open && s0.nav < g.L1pre.nav,
      `vault LOST while carol's ticket waited (NAV ${U(g.L1pre.nav)} -> ${U(s0.nav)}): her ticket is her own PV shares, worth ${rs.q.live} live < PV's snapshot cap ${rs.q.capLim}; a stranger: ${rs.msg}; the owner: ${r.txt}; request value ${g.L1.q} (the ticket bears its own PV shares' move, no class pays or receives any of it)`);
    check("L1.junior-absorbed", s1.vs === s1.cfg.seniorClaim && s1.vj < g.L1pre.vj && s1.nav >= s0.nav && s1.cfg.seniorClaim === s0.cfg.seniorClaim,
      `the class's own loss: junior ${U(g.L1pre.vj)} -> ${U(s1.vj)}, senior whole (Vs == C ${U(s1.cfg.seniorClaim)}); the completion moved no class value (NAV ${U(s0.nav)} -> ${U(s1.nav)})`);
  });
  else await phase("L1", async () => {
    await waitSlot((await cfgOf(L1)).batchUnlock + 2n, "L1 unlock");
    await send(await syncIxs(L1), []); // refresh the legs so the pool NAV shows the loss before the exit
    const s0 = await snap(L1), paid = await complete("L1", L1, g.L1.t.publicKey, carol, Class.senior), s1 = await snap(L1);
    if (paid < 0n) return;
    check("L1.loss-during-batch-senior-paid-claim", inBand(paid, g.L1.q) && s0.nav < g.L1pre.nav,
      `vault LOST while carol's ticket waited (NAV ${U(g.L1pre.nav)} -> ${U(s0.nav)}): paid ${paid} for claim ${g.L1.q} (the junior absorbs the loss; the queue's 25% buffer covered the live-price burn)`);
    check("L1.junior-absorbed", s1.vs === s1.cfg.seniorClaim && s1.vj < g.L1pre.vj, `junior ${U(g.L1pre.vj)} -> ${U(s1.vj)}, senior whole`);
  });
  if (isV5) await phase("L2", async () => {
    await send(await launchIxs(L2), []);
    // the batch's PV snapshot right after the launch: PV's exitCap for exactly the ticket's own PV shares (L2's only ticket)
    const sL = await snap(L2), t0 = await tk(g.L2.t.publicKey), l0 = sL.exitCap;
    const launchOk = sL.pend === t0.pvShares;
    goto("-3.0", "+3.0", "R2-gain-2");
    await waitSlot((await cfgOf(L2)).batchUnlock + 2n, "L2 unlock");
    await send(await syncIxs(L2), []);
    const r = await complete5(L2, g.L2.t.publicKey, erin, Class.junior);
    check("L2.upside-frozen-at-launch", launchOk && l0 < t0.claim && r.q.live > r.q.capLim && r.landed && r.exact && r.paid === r.q.capLim && r.paid === l0 && !r.open,
      `erin's junior ticket: value ${U(t0.claim)} at request, PV snapshot ${U(l0)} at the scheduled launch (after a loss; ${sL.pend} queued = its ${t0.pvShares} PV shares), live ${U(r.q.live)} at completion (after a gain): ${r.txt} = PV's launch snapshot (PV freezes the batch's upside)`);
  });
  else await phase("L2", async () => {
    await send(await launchIxs(L2), []);
    // the launch value from the chain right after the launch (legs refreshed by the launch), not from v3 cfg fields
    const sL = await snap(L2), t0 = await tk(g.L2.t.publicKey), l0 = (t0.shares * sL.vj) / sL.cfg.juniorShares;
    goto("-3.0", "+3.0", "R2-gain-2");
    await waitSlot((await cfgOf(L2)).batchUnlock + 2n, "L2 unlock");
    await send(await syncIxs(L2), []);
    const s0 = await snap(L2), live = (t0.shares * s0.vj) / s0.cfg.juniorShares;
    // v4 (council r3 #2): a ticket below its claim (the launch value) is settled by its owner, not by a stranger
    const paid = await complete("L2", L2, g.L2.t.publicKey, erin, Class.junior, ELF_V >= 4);
    if (paid < 0n) return;
    const want = model.target3(t0.claim, t0.shares, s0.cfg.juniorShares, s0.vj, sL.cfg.juniorShares, sL.vj);
    check("L2.upside-frozen-at-launch", l0 < t0.claim && live > l0 && inBand(paid, want) && want === l0,
      `erin's junior ticket: claim ${U(t0.claim)} at request, ${U(l0)} at the launch (after a loss), ${U(live)} live at completion (after a gain): paid ${paid} = the launch value (PV freezes the batch's upside the same way)`);
  });

  {
    const d = parseDex((await acct(DEX))!); const spl = await tokBal(DEXV);
    const sum = d.totalCapital + d.totalInsurance + d.totalResidual + d.totalRewards + d.totalBuffer;
    check("Z.conservation-end", spl === d.vaultBalance && sum === d.vaultBalance, `SPL ${spl} == V ${d.vaultBalance} == C+I+R+F+B ${sum}`);
  }
}
main().then(() => {
  const bad = rows.filter((r) => !r.ok);
  fs.writeFileSync(process.env.OUT_JSON ?? "/tmp/tranche-r2.json", JSON.stringify({ elf: ELF_V, rows, failed: bad.length, cuRows }, null, 1));
  console.log(`\nR2 ELF_V ${ELF_V}: ${rows.length - bad.length} ok, ${bad.length} failed`);
  process.exit(bad.length ? 1 : 0);
}).catch((e) => { console.error("FATAL", e); fs.writeFileSync(process.env.OUT_JSON ?? "/tmp/tranche-r2.json", JSON.stringify({ elf: ELF_V, rows, fatal: String(e?.message ?? e) }, null, 1)); process.exit(1); });
