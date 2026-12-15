/**
 * earn-tranche r3 FINDINGS e2e (council lean-earn-r3). Every row states the SAFE behaviour. Each finding has its OWN tranche
 * (own cfg, mints, PV receipt) and every group runs in a `phase`, so a RED row never makes another row fail. Runs on the
 * reviewed v3 ELF 2fb62936 (fail-first, ELF_V=3: same client, ABI unchanged) and on v4 (GREEN).
 *   C   (#1)  cancelling a senior ticket after a gain: the free seniors keep the whole bump (C1), the canceller gets back at
 *             most its claim (C1), nothing is burned when nothing was gained (Cn)
 *   W   (#2,#3) a junior ticket whose class is wiped by a loss before the batch launch and recovers by the unlock:
 *             the PV request is sized from the live value, not from the claim (W.sizing); a zero target is not closed
 *             for 0, by a stranger or by the owner (W.zero-*); the ticket rolls into the next batch and is paid (W.rolled)
 *   L3  (#2)  a launch snapshot taken in a dip (value below the claim): a stranger cannot settle the ticket below its claim,
 *             the owner can (L3.*)
 *   U1  (#7)  an owner partial that would burn every share does not close the ticket short (U1.*)
 * Price path (Toly's bed driver): 0 -> gain (-3/+3) [C rows, W/L3/U1 setup] -> 0 (loss) [launch W/L3] -> gain [unlock].
 */
import fs from "node:fs";
import { Keypair, PublicKey } from "@solana/web3.js";
import { U } from "../../../work/percolator-cli-local/scripts/_lean-lib.js";
import { parseDex } from "../../../work/percolator-cli-local/src/lean/index.js";
import {
  conn, P, PV, TP, DEX, DEXV, VAULT, funder, rows, check, acct, tokBal, say, send, customOf, mkUser, shareAta, waitSlot, goto, phase, cuRows, supply,
} from "./lib.js";
import { ELF_V, makeTranche, snap, cfgOf, doDeposit, requestIxs, launchIxs, completeIxs, syncIxs, cancelIxs, closeIx, parseTicketAny, Class, model, type Tranche } from "./ops.js";
import { parsePvVault } from "../../../work/percolator-cli-local/src/lean/index.js";
import * as v2 from "../client/tranche.js";

const D = (x: number) => BigInt(Math.round(x * 1e6));
const P0 = { target: 3000n, minBps: 1000n, wd: 300n, window: 150n };
const PNC = { ...P0, minBps: 0n };
const SLACK = 2n;
async function tryLand(ixs: any[], signers: Keypair[]): Promise<string> {
  try { await send(ixs, signers, 1_400_000, false); return "landed"; } catch (e: any) { return `refused ${customOf(e) ?? String(e?.message ?? e).slice(0, 100)}`; }
}
const open_ = async (k: PublicKey) => { const b = await acct(k); return !!b && !!parseTicketAny(b); };
const tk = async (k: PublicKey) => parseTicketAny((await acct(k))!)!;
const inBand = (paid: bigint, want: bigint) => paid + want / 100_000n + 2n >= want && paid <= want + SLACK;
/** value of `shares` senior shares of `t` right now (floor(vs * shares / S)) */
const seniorValue = async (t: Tranche, shares: bigint) => { const s = await snap(t); return (s.vs * shares) / s.cfg.seniorShares; };

async function main() {
  console.log(`tranche r3 FINDINGS e2e (ELF_V ${ELF_V}): core ${P.toBase58()} PV ${PV.toBase58()} vault ${VAULT.toBase58()} tranche ${TP.toBase58()}`);
  await send([v2.initPins(TP, { authority: funder.publicKey, percolator: P, pvProgram: PV })], []);
  const v0 = parsePvVault((await acct(VAULT))!);
  say(`PV vault: lockup ${v0.lockupSlots}, withdrawDelay ${v0.withdrawDelaySlots}`);
  const dave = await mkUser(D(2000)), carol = await mkUser(D(2000)), erin = await mkUser(D(500)), mallory = await mkUser(D(200)), alice = await mkUser(D(2000));
  const g: Record<string, any> = {};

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
    await send(await cancelIxs(Cn, t.publicKey, carol, cS, Class.senior), [carol.kp]);
    const s2 = await snap(Cn), back = await tokBal(cS);
    check("Cn.no-gain-cancel-is-1to1", back === sh && back === tt.shares && s2.cfg.seniorShares === s1.cfg.seniorShares,
      `nothing gained while the ticket waited: carol gets back ${back} of ${sh} shares, class count ${s1.cfg.seniorShares} -> ${s2.cfg.seniorShares}`);
  });

  // ---------------- round 1: a gain, then the cancel
  goto("-3.0", "+3.0", "R3-gain");
  await phase("C1", async () => {
    const a0 = await snap(C0), a1 = await snap(C1);
    await send(await syncIxs(C0), []); await send(await syncIxs(C1), []);
    const b0 = await snap(C0), b1 = await snap(C1);
    const bump0 = b0.cfg.seniorClaim - a0.cfg.seniorClaim, bump1 = b1.cfg.seniorClaim - a1.cfg.seniorClaim;
    check("C1.gain-bumps", bump0 > 0n && bump1 > 0n && bump1 < bump0, `bump with no ticket (control) ${bump0} atoms; with carol's ticket (free seniors only) ${bump1} atoms`);
    await send(await cancelIxs(C1, g.C1.t.publicKey, carol, g.C1.cS, Class.senior), [carol.kp]);
    const c1 = await snap(C1), back = await tokBal(g.C1.cS);
    const mVal1 = (c1.vs * g.C1.mShares) / c1.cfg.seniorShares, mVal0 = (b0.vs * g.C0.mShares) / b0.cfg.seniorShares;
    const cVal = (c1.vs * back) / c1.cfg.seniorShares, q = g.C1.tk.claim;
    check("C1.free-senior-keeps-full-bump", mVal1 + 20_000n >= mVal0,
      `mallory (30 USDC free senior) holds ${U(mVal1)} after carol's ticket was cancelled, ${U(mVal0)} in the control tranche with no ticket (${mVal0 - mVal1} atoms apart; the bump is ${bump0})`);
    check("C1.canceller-not-above-claim", cVal <= q + 2n && cVal + 3n >= q,
      `carol's ticket claim ${U(q)}: her ${back}/${g.C1.cShares} re-minted shares are worth ${U(cVal)} (at most the claim; the rest of the ticket's bump share left the class)`);
    check("C1.class-count-is-ledger", c1.cfg.seniorShares === c1.sSupply + c1.cfg.seniorDead + c1.cfg.pendSenior,
      `class count ${c1.cfg.seniorShares} == supply ${c1.sSupply} + dead ${c1.cfg.seniorDead} + pending ${c1.cfg.pendSenior}`);
  });

  // ---------------- setup at the gain price: W (wiped junior), L3 (dip), U1 (partial rounding)
  const W = await makeTranche("W", PNC), L3 = await makeTranche("L3", PNC), U1 = C0;
  await phase("W.setup", async () => {
    const eJ = await shareAta(erin.kp, W.jMint), aS = await shareAta(alice.kp, W.sMint);
    await doDeposit(W, erin, eJ, Class.junior, D(3)); await doDeposit(W, alice, aS, Class.senior, D(300));
    const t = Keypair.generate(), r = await requestIxs(W, erin, eJ, t, Class.junior, await tokBal(eJ)); await send(r.ixs, r.signers);
    g.W = { t, tk: await tk(t.publicKey) };
  });
  await phase("L3.setup", async () => {
    const dJ = await shareAta(dave.kp, L3.jMint), eJ = await shareAta(erin.kp, L3.jMint), aS = await shareAta(alice.kp, L3.sMint);
    await doDeposit(L3, dave, dJ, Class.junior, D(20)); await doDeposit(L3, erin, eJ, Class.junior, D(10)); await doDeposit(L3, alice, aS, Class.senior, D(30));
    const t = Keypair.generate(), r = await requestIxs(L3, erin, eJ, t, Class.junior, await tokBal(eJ)); await send(r.ixs, r.signers);
    g.L3 = { t, tk: await tk(t.publicKey) };
  });
  await phase("U1.setup", async () => {
    // C0 (control above) after the gain: the senior class pays more than 1 atom per share, so a ticket's claim q exceeds its shares
    await send(await syncIxs(U1), []);
    const half = g.C0.cShares / 2n, t = Keypair.generate(), r = await requestIxs(U1, carol, g.C0.cS, t, Class.senior, half); await send(r.ixs, r.signers);
    g.U1 = { t, tk: await tk(t.publicKey) };
    check("U1.setup-claim-above-shares", g.U1.tk.claim > g.U1.tk.shares, `ticket: ${g.U1.tk.shares} shares, claim ${g.U1.tk.claim} atoms (senior per-share value above 1 after the gain bump)`);
  });

  // ---------------- round 2: a loss before the launches
  goto("0.0", "0.0", "R3-loss");
  await phase("W.launch", async () => {
    await send(await syncIxs(W), []);
    const s = await snap(W); g.Wpre = s;
    check("W.wiped", s.vj < g.W.tk.claim / 10n, `the vault lost: junior value ${U(s.vj)} (claim ${U(g.W.tk.claim)}), senior value ${U(s.vs)}`);
    await send(await launchIxs(W), []);
    const s2 = await snap(W), needQ = (g.W.tk.claim * s2.totSh + s2.cap - 1n) / s2.cap;
    g.W.launched = s2;
    check("W.batch-request-sized-to-live-value", s2.pend * 10n < needQ,
      `a wiped junior ticket (claim ${U(g.W.tk.claim)} ~ ${needQ} PV shares at the claim): the batch queued ${s2.pend} of ${s2.recSh} receipt shares (v3 sized it from the claim and queued ${needQ + needQ / 4n}+)`);
  });
  await phase("L3.launch", async () => {
    await send(await launchIxs(L3), []);
    const sL = await snap(L3), t0 = await tk(g.L3.t.publicKey), l0 = (t0.shares * sL.vj) / sL.cfg.juniorShares;
    g.L3.l0 = l0;
    check("L3.dip-at-launch", l0 < t0.claim, `junior ticket claim ${U(t0.claim)}; value at the launch (after the loss) ${U(l0)}`);
  });
  await phase("U1.launch", async () => { await send(await launchIxs(U1), []); });
  goto("-3.0", "+3.0", "R3-recover");
  const unlock = (await Promise.all([W, L3, U1].map(async (t) => { try { return (await cfgOf(t)).batchUnlock; } catch { return 0n; } }))).reduce((a, b) => (a > b ? a : b), 0n);
  await waitSlot(unlock + 2n, "round-2 unlocks");

  await phase("W.zero", async () => {
    await send(await syncIxs(W), []);
    const s1 = await snap(W), t0 = g.W.tk, e0 = await tokBal(erin.usdc);
    const live = (t0.shares * s1.vj) / s1.cfg.juniorShares;
    say(`W at the unlock: junior live value of the ticket ${U(live)} (claim ${U(t0.claim)}), launch value 0`);
    const r1 = await tryLand(await completeIxs(W, g.W.t.publicKey, erin.kp.publicKey, erin.usdc, Class.junior), []);
    check("W.zero-target-not-closed-by-a-stranger", r1 !== "landed" && (await open_(g.W.t.publicKey)) && (await tokBal(erin.usdc)) === e0,
      `recovered by the unlock (live ${U(live)} of claim ${U(t0.claim)}) but the launch snapshot was ${U(g.Wpre.vj)}: a stranger's CompleteExit: ${r1}; ticket ${(await open_(g.W.t.publicKey)) ? "still open" : "CLOSED"}, owner received ${(await tokBal(erin.usdc)) - e0}`);
    const r2 = await tryLand(await completeIxs(W, g.W.t.publicKey, erin.kp.publicKey, erin.usdc, Class.junior, { ownerSigns: true }), [erin.kp]);
    check("W.zero-target-not-closed-by-the-owner", r2 !== "landed" && (await open_(g.W.t.publicKey)) && (await tokBal(erin.usdc)) === e0,
      `the owner signing for a 0 target: ${r2}; ticket ${(await open_(g.W.t.publicKey)) ? "still open (rolls into the next batch)" : "CLOSED for 0"}`);
  });
  await phase("W.roll", async () => {
    if (!(await open_(g.W.t.publicKey))) { check("W.rolled-ticket-paid", false, "the ticket was closed in the first batch (paid 0): nothing to roll"); return; }
    const c = await cfgOf(W);
    await waitSlot(c.batchUnlock + c.exitWindow + 2n, "W batch window over");
    await send([closeIx(W)], []);
    await send(await launchIxs(W), []);
    const c2 = await cfgOf(W);
    await waitSlot(c2.batchUnlock + 2n, "W batch 2 unlock");
    await send(await syncIxs(W), []);
    const e0 = await tokBal(erin.usdc), t0 = g.W.tk;
    let r = "landed"; try { await send(await completeIxs(W, g.W.t.publicKey, erin.kp.publicKey, erin.usdc, Class.junior, { ownerSigns: true }), [erin.kp]); } catch (e: any) { r = `refused ${customOf(e) ?? String(e?.message ?? e).slice(0, 100)}`; }
    const paid = (await tokBal(erin.usdc)) - e0;
    check("W.rolled-ticket-paid", r === "landed" && paid + t0.claim / 200n >= t0.claim && !(await open_(g.W.t.publicKey)),
      `the ticket rolled into the next batch (launched after the recovery) and is paid ${paid} of its claim ${t0.claim}: ${r}`);
  });
  await phase("L3", async () => {
    await send(await syncIxs(L3), []);
    const t0 = await tk(g.L3.t.publicKey), e0 = await tokBal(erin.usdc);
    const r1 = await tryLand(await completeIxs(L3, g.L3.t.publicKey, erin.kp.publicKey, erin.usdc, Class.junior), []);
    check("L3.outsider-cannot-settle-below-claim", r1 !== "landed" && (await open_(g.L3.t.publicKey)) && (await tokBal(erin.usdc)) === e0,
      `claim ${U(t0.claim)}, launch value ${U(g.L3.l0)}: a stranger's CompleteExit: ${r1}; ticket ${(await open_(g.L3.t.publicKey)) ? "still open" : "settled by the stranger"}`);
    let r2 = "landed"; try { await send(await completeIxs(L3, g.L3.t.publicKey, erin.kp.publicKey, erin.usdc, Class.junior, { ownerSigns: true }), [erin.kp]); } catch (e: any) { r2 = `refused ${customOf(e) ?? String(e?.message ?? e).slice(0, 100)}`; }
    const paid = (await tokBal(erin.usdc)) - e0;
    check("L3.owner-settles-at-launch-value", r2 === "landed" && inBand(paid, g.L3.l0) && !(await open_(g.L3.t.publicKey)),
      `the owner signing: ${r2}, paid ${paid} (the launch value ${g.L3.l0})`);
  });
  await phase("U1", async () => {
    const t = g.U1.t.publicKey, tt = await tk(t), c0 = await tokBal(carol.usdc);
    const r = await tryLand(await completeIxs(U1, t, carol.kp.publicKey, carol.usdc, Class.senior, { maxPay: tt.claim - 1n, ownerSigns: true }), [carol.kp]);
    const still = await open_(t), paid = (await tokBal(carol.usdc)) - c0;
    check("U1.partial-never-closes-ticket-short", still,
      `owner partial of ${tt.claim - 1n} on a ${tt.claim} claim (${tt.shares} shares, so ceil(shares * pay / target) = ${tt.shares}): ${r}, paid ${paid}; ticket ${still ? "still open" : `CLOSED for ${tt.claim - paid} atoms less than its claim`}`);
    if (still) {
      const p2 = await tokBal(carol.usdc);
      try { await send(await completeIxs(U1, t, carol.kp.publicKey, carol.usdc, Class.senior), []); } catch (e: any) { check("U1.rest-completes", false, `refused ${customOf(e) ?? String(e?.message ?? e).slice(0, 100)}`); return; }
      const paid2 = (await tokBal(carol.usdc)) - p2;
      check("U1.rest-completes", inBand(paid2, tt.claim) && !(await open_(t)), `the whole ticket then completes (permissionless): paid ${paid2} of claim ${tt.claim}`);
    }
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
