/**
 * earn-tranche council lean-earn-r4 rows, ported to exit design v6 (lane lean-earn-fix5, seat B; v5 version in git HEAD).
 * Every row states the SAFE behaviour; every scenario step is also checked by the counterfactual per-holder oracle of
 * flat6x.ts `step` (own op: the actor's change = fair value 0 within N, every other holder 0 within N; permissionless
 * ops: nobody beyond N; market moves and CloseBatch: every holder = the model prediction within N_MKT = 1 atom; refused
 * ops: values and cfg bytes exactly unchanged). Flat PercolatorVault v6 bed (flat6.ts): exact PV prices, no drift.
 * Runs on the v6 ELF only (ELF_V=6). Rows whose v6 expectation differs from v5 are listed in PORT-B.md.
 *  K  (r4 #1, CRITICAL) a senior ticket cancelled while the senior class is impaired loses the senior's value to others.
 *  J  (r4 #2, HIGH)     a JIT senior deposit after a gain while a senior ticket is pending takes others' value.
 *  M  (r4 #3)           a junior deposit in the middle of a batch pays for the queued tickets' forfeits.
 *  G  (r4 #4)           LaunchBatch time (the PV snapshot) is chosen by an outsider: launches only in fixed windows.
 *  N                    cancelling a ticket whose PV shares are queued in the open batch is refused (1108).
 *  Y  (r4 #5)           a cancel after an unsynced gain does not share the free seniors' bump.
 *  S/X (r4 #5, R6)      a stranger cannot complete below the snapshot cap; the owner is paid exactly PV's payout.
 *  L  (r3 #2)           a launch snapshot in a dip then a recovery: no stranger settles a ticket below its value;
 *                       v6c: no expiry close while the queue forfeits (1115), a ticket unpaid in a dip rides the next batch.
 *  Z  (R6, delay 0)     a PV with withdraw delay 0: the owner completes at live value exactly; a stranger cannot.
 *  DF (v6d, dust freeze) a ticket worth < 1 atom under PV's snapshot (capLim 0) then a gain: v6c froze the batch (complete
 *                       1016, close 1115, every later launch 1010); v6d lets anyone burn the whole dust ticket for 0.
 */
import fs from "node:fs";
import { conn, P, PV, TP, rows, check, tokBal, mkUser, say } from "./lib.js";
import { ensurePins, D, MU, fmt } from "./flat.js";
import * as F6 from "./flat6.js";
import * as X from "./flat6x.js";
import * as v6 from "../client/tranche.js";
import type { H } from "./flat.js";

const ELF = Number(process.env.ELF_V ?? "6");
const TERR = v6.TERR;
const Class = v6.Class;
const st = X.newStats();
const sigErr = (code: string) => /MissingRequiredSignature|missing required signature/i.test(code);
async function bed(names: string[], o: { pvd?: bigint } = {}) {
  const b = await F6.makeBed6(o); const hs = await F6.holders(b, names);
  return { b, hs, st, seq: b.cfg.toBase58().slice(0, 4) } as X.Ctx;
}
const dep = (x: X.Ctx, h: H, cls: number, amt: number, id?: string) => X.dep(x, h, cls, D(amt), id);

async function main() {
  console.log(`tranche r4 rows (v6 port) ELF_V ${ELF}: core ${P.toBase58()} PV ${PV.toBase58()} tranche ${TP.toBase58()}`);
  const stranger = await mkUser(0n); void stranger;
  await ensurePins();

  // ---------------- K (r4 #1): impaired senior request / cancel
  {
    const x = await bed(["A", "B", "C"]); const [A, B, C] = x.hs;
    await dep(x, A, Class.junior, 400); await dep(x, B, Class.senior, 600); await dep(x, C, Class.senior, 600);
    const l = await X.market(x, -40, "K0.loss-junior-first");
    check("K0b.senior-impaired", l.v1.nav < l.v1.C, `after the loss NAV ${l.v1.nav} < senior claim ${l.v1.C} (junior wiped)`);
    const sb = await tokBal(B.tok[Class.senior]), half = sb / 2n;
    const r = await X.req(x, B, Class.senior, half, "K1.impaired-request-no-transfer");
    if (r.tk) {
      const c = await X.cancel(x, B, r.tk, "K2.impaired-cancel-no-transfer");
      const sb1 = await tokBal(B.tok[Class.senior]);
      // v6: the cancel returns exactly the escrow (toggle_noop_S), so it cannot move value while impaired either
      check("K2b.impaired-cancel-refused-1006", c.landed && sb1 === sb, `v6: cancel while impaired ${c.landed ? "landed" : "refused " + c.code}; B senior shares ${sb} -> ${sb1} (exact escrow back, no price)`);
      await X.market(x, 70, "K3.recovery-gain");
      const r2 = await X.req(x, B, Class.senior, half, "K4a.restored-request-no-transfer");
      if (r2.tk) await X.cancel(x, B, r2.tk, "K4.restored-cancel-no-transfer");
      else check("K4.restored-cancel-no-transfer", false, `request after the recovery refused ${r2.code}`);
    } else check("K1.impaired-request-no-transfer", false, `request refused ${r.code}`);
  }

  // ---------------- J (r4 #2): JIT senior deposit after a gain while a senior ticket is pending
  {
    const x = await bed(["A", "B", "C", "Z"]); const [A, B, C, Z] = x.hs;
    await dep(x, A, Class.junior, 400); await dep(x, B, Class.senior, 600); await dep(x, C, Class.senior, 600);
    const r = await X.req(x, B, Class.senior, (await tokBal(B.tok[Class.senior])) / 2n, "J1.request-no-transfer");
    await X.market(x, 10, "J2.gain-pro-rata");
    await dep(x, Z, Class.senior, 300, "J3.jit-senior-deposit-no-transfer");
    await X.launch(x, "J4.launch-no-transfer");
    if (r.tk) {
      const c = await X.complete(x, B, r.tk, "owner", "J5.complete-no-transfer");
      check("X1.owner-paid-exact-pv-payout", c.landed && c.paid === c.want, `paid ${c.paid} == PV payout ${c.want} (live ${c.live})`);
    }
    await X.sync(x, "J6.sync-after-no-transfer");
  }

  // ---------------- Y (r4 #5): a cancel right after an UNSYNCED gain above the high-water mark (v6: the escrow comes
  // back exactly; the escrowed seniors were live senior shares all along, so they share the bump like any senior)
  {
    const x = await bed(["A", "B", "C"]); const [A, B, C] = x.hs;
    await dep(x, A, Class.junior, 400); await dep(x, B, Class.senior, 600); await dep(x, C, Class.senior, 600);
    const r = await X.req(x, B, Class.senior, (await tokBal(B.tok[Class.senior])) / 3n, "Y1.request-no-transfer");
    const g = await X.market(x, 8, "Y2.unsynced-gain", false);
    check("Y2b.gain-above-high-water", g.v1.C > g.r1.cfg.seniorClaim, `the synced claim ${g.v1.C} > stored ${g.r1.cfg.seniorClaim}: a bump is pending (NAV ${g.v1.nav} > hw ${g.r1.cfg.hwNav})`);
    if (r.tk) {
      const c = await X.cancel(x, B, r.tk, "Y3.cancel-after-unsynced-gain-no-transfer");
      check("Y3b.cancel-after-unsynced-gain-landed", c.landed, `cancel after an unsynced gain ${c.landed ? "landed" : "refused " + c.code}`);
    }
  }

  // ---------------- M (r4 #3): a junior deposit in the middle of a batch
  {
    const x = await bed(["A", "B", "D", "E"]); const [A, B, Dh, E] = x.hs;
    await dep(x, A, Class.junior, 400); await dep(x, B, Class.senior, 600); await dep(x, Dh, Class.junior, 300);
    const r = await X.req(x, Dh, Class.junior, await tokBal(Dh.tok[Class.junior]), "M1.junior-request-no-transfer");
    await X.waitNextSlot();
    await X.launch(x, "M2.launch-no-transfer");
    await X.market(x, 10, "M3.gain-during-batch");
    const e0 = (await X.readRaw(x.b, x.hs)), e0v = X.valuate(e0, x.hs.map((h) => h.name)).vals.get("E")!;
    await dep(x, E, Class.junior, 300, "M4.mid-batch-junior-deposit-no-transfer");
    if (r.tk) {
      const c = await X.complete(x, Dh, r.tk, "stranger", "M5.complete-no-transfer");
      check("X2.stranger-paid-exact-at-cap", c.landed && c.paid === c.want && c.want < c.live, `stranger completes in full at the snapshot cap: paid ${c.paid} == PV payout ${c.want} < live ${c.live} (forfeit ${c.live - c.paid})`);
    }
    const e1v = X.valuate(await X.readRaw(x.b, x.hs), x.hs.map((h) => h.name)).vals.get("E")!;
    check("M6.mid-batch-depositor-paid-no-forfeit", e1v - e0v >= -3n * MU && e1v - e0v <= 3n * MU, `E's value (cash + shares) ${fmt(e0v)} -> ${fmt(e1v)} across the deposit and the batch completion (E paid nothing for D's forfeit and took none of it)`);
  }

  // ---------------- G / N / S (r4 #4, #5): launch windows, cancel while queued, the stranger rule below the cap
  {
    const x = await bed(["A", "B", "C"]); const [A, B, C] = x.hs;
    await dep(x, A, Class.junior, 400); await dep(x, B, Class.senior, 600); await dep(x, C, Class.senior, 400);
    const r = await X.req(x, B, Class.senior, (await tokBal(B.tok[Class.senior])) / 3n, "G0.request-no-transfer");
    for (let i = 0; i < 400; i++) { const s = BigInt(await conn.getSlot("confirmed")) % F6.LE; if (s >= F6.LW && s + 4n <= F6.LE) break; await new Promise((z) => setTimeout(z, 120)); }
    const g1 = await X.launch(x, "G1.launch-outside-window-no-transfer", true);
    check("G1b.launch-outside-window-refused-1107", !g1.landed && g1.code === String(TERR.launchWindow), `[Sync(spot), LaunchBatch] at slot % ${F6.LE} >= ${F6.LW}: ${g1.landed ? "LANDED (an outsider picked the snapshot slot)" : "refused " + g1.code} (want 1107)`);
    if (!g1.landed) {
      const g2 = await X.launch(x, "G2.launch-in-window");
      const c = g2.r1.cfg, want = c.tktPv < g2.r1.R ? c.tktPv : g2.r1.R - 1n;
      check("G2b.batch-queues-only-ticket-shares", g2.landed && g2.r1.pend === want && c.pvQueued === c.tktPv && c.pendS === 0n,
        `PV pending ${g2.r1.pend} == the launched tickets' PV shares ${c.tktPv} (receipt ${g2.r1.R}, pvQueued ${c.pvQueued}, escrow left ${c.pendS}): the classes' own PV shares are never queued`);
    }
    if (r.tk) {
      const n = await X.cancel(x, B, r.tk, "N1.cancel-queued-no-transfer");
      check("N1b.cancel-queued-refused-1108", !n.landed && n.code === String(TERR.notCancelable), `cancel of a ticket queued in the open batch: ${n.landed ? "LANDED" : "refused " + n.code} (want 1108)`);
      if (r.tk.open) {
        await X.market(x, -5, "S0.dip-after-launch");
        const s = await X.complete(x, B, r.tk, "stranger", "S1.stranger-below-cap-no-transfer");
        check("S1b.stranger-below-cap-refused", !s.landed && sigErr(s.code), `stranger completes below the snapshot cap (live ${s.live} < cap): ${s.landed ? "LANDED" : "refused (" + s.code.slice(0, 50) + ")"}`);
        if (r.tk.open) {
          const o = await X.complete(x, B, r.tk, "owner", "S2.owner-completes-no-transfer");
          check("X3.owner-paid-exact-below-cap", o.landed && o.paid === o.want, `owner completes in the dip: paid ${o.paid} == PV payout ${o.want} (live ${o.live})`);
        }
      }
    }
  }

  // ---------------- L (r3 #2 / adaptB): requests, a dip BEFORE the launch, the launch (v6 prices the group at the dip:
  // forward pricing, O3), a recovery. v6c (spec v6 "Who may pay a ticket", earn-tranche.md:126): anyone may pay a ticket
  // exactly when PV pays its snapshot cap, which is never below the launch value here. v6c (earn-tranche.md:127,
  // V6C-CHANGES.md:4): CloseBatch at expiry is refused 1115 while the queue forfeits (the class prices already hold that
  // forfeit; v6 handed it back to the unpaid ticket, 18.87 USDC in the v6 run); a stranger pays the second ticket at the
  // cap, then the close lands with no transfer. The roll-over path (earn-tranche.md:130: an unpaid ticket in a DIP at
  // expiry rides the next batch) is then exercised with a third ticket: dip during the batch, close lands, relaunch, a
  // stranger pays at the new snapshot, >= its new launch value.
  {
    const x = await bed(["A", "B", "C"]); const [A, B, C] = x.hs;
    await dep(x, A, Class.junior, 400); await dep(x, B, Class.senior, 600); await dep(x, C, Class.senior, 400);
    const r = await X.req(x, B, Class.senior, (await tokBal(B.tok[Class.senior])) / 3n, "L0.request-no-transfer");
    const r2 = await X.req(x, C, Class.senior, (await tokBal(C.tok[Class.senior])) / 3n, "L0c.second-request-no-transfer");
    await X.market(x, -6, "L1.dip-before-launch");
    await X.launch(x, "L2.launch-in-the-dip");
    await X.market(x, 12, "L3.recovery-during-batch");
    if (r.tk && r2.tk) {
      const s1 = await X.complete(x, B, r.tk, "stranger", "L4.stranger-below-request-value-no-transfer");
      check("L4b.stranger-below-request-value-refused", s1.landed && s1.stranger && s1.paid === s1.want && s1.want <= s1.live && s1.paid + s1.launchVal / (s1.x || 1n) + 3n >= s1.launchVal,
        `v6c (earn-tranche.md:126): a stranger pays only PV's snapshot cap: ${s1.landed ? "completes" : "refused " + s1.code}, paid ${s1.paid} == PV payout ${s1.want} <= live ${s1.live}, and >= launch value ${s1.launchVal} - one PV share - 3 (no outsider settles a ticket below its launch value)`);
      if (!r2.tk.open) check("L7b.rolled-ticket-paid-at-least-request-value", false, "the second ticket was already gone");
      else {
        const c = await F6.cfgOf(x.b); await F6.waitSlot(c.batchUnlock + c.exitWindow + 1n);
        const cl = await X.close(x, "L5.batch-expires-ticket-back-to-live");
        check("L5a.expiry-close-refused-while-queue-forfeits", !cl.landed && cl.code === String(TERR.forfeitOpen),
          `v6c (earn-tranche.md:127): CloseBatch at expiry with the unpaid ticket's PV payout above the snapshot cap: ${cl.landed ? "LANDED (forfeit handed back to the ticket)" : "refused " + cl.code} (want ${TERR.forfeitOpen}); exitCap ${cl.r1.E}, pending ${cl.r1.pend}, live ${cl.r1.T === 0n ? 0n : (cl.r1.pend * cl.r1.cap) / cl.r1.T}`);
        const s3 = await X.complete(x, C, r2.tk, "stranger", "L5c.stranger-pays-forfeiting-ticket-at-cap-no-transfer");
        check("L5d.forfeiting-ticket-paid-cap-at-least-launch-value", s3.landed && s3.stranger && s3.paid === s3.want && s3.want <= s3.live && s3.paid + s3.launchVal / (s3.x || 1n) + 3n >= s3.launchVal,
          `stranger pays C at the cap: paid ${s3.paid} == PV payout ${s3.want} <= live ${s3.live}, >= launch value ${s3.launchVal} - one PV share - 3`);
        const d0 = st.disclosed.length;
        const cl2 = await X.close(x, "L5e.close-after-queue-paid-no-transfer");
        const moved = st.disclosed.slice(d0).reduce((a, v) => (v > a ? v : a), 0n);
        check("L5b.expired-batch-closed", cl2.landed && cl2.r1.cfg.batchActive === 0n && cl2.r1.pend === 0n && moved <= 1n,
          `close after the queue is paid ${cl2.landed ? "landed" : cl2.code}; pending ${cl2.r1.pend}; value moved by the close ${fmt(moved)} USDC (bound 1 atom)`);
        // roll-over path: a ticket unpaid in a DIP at expiry rides the next batch (earn-tranche.md:130)
        await X.materializeAll(x);
        const r3 = await X.req(x, C, Class.senior, (await tokBal(C.tok[Class.senior])) / 3n, "L6a.third-request-no-transfer");
        await X.launch(x, "L6b.launch");
        const cap6 = (await X.readRaw(x.b, x.hs)).cap;
        await X.market(x, -8, "L6c.dip-during-batch");
        const cap7 = (await X.readRaw(x.b, x.hs)).cap;
        const c2 = await F6.cfgOf(x.b); await F6.waitSlot(c2.batchUnlock + c2.exitWindow + 1n);
        const d1 = st.disclosed.length;
        const cl3 = await X.close(x, "L6d.expiry-close-in-dip-ticket-rides-next-batch");
        const moved3 = st.disclosed.slice(d1).reduce((a, v) => (v > a ? v : a), 0n);
        check("L6e.expiry-close-in-dip-lands", cl3.landed && cl3.r1.cfg.batchActive === 0n && cl3.r1.pend === 0n && moved3 <= 1n,
          `no forfeit in a dip: CloseBatch ${cl3.landed ? "landed" : "refused " + cl3.code}; pending ${cl3.r1.pend}; value moved ${fmt(moved3)} USDC (bound 1 atom)`);
        await X.materializeAll(x);
        await X.launch(x, "L6.relaunch");
        if (!r3.tk?.open) check("L7b.rolled-ticket-paid-at-least-request-value", false, "the third ticket was already gone");
        else {
          const s2 = await X.complete(x, C, r3.tk, "stranger", "L7.stranger-at-new-snapshot-no-transfer");
          // v6c restated (earn-tranche.md:126 drops v6's launch-value condition; :130 + D1: a launched senior ticket is a PV
          // position, an unpaid ticket in a dip rides the next batch): paid exactly PV's payout at the new snapshot (= live
          // within the snapshot floor), and the ticket keeps its launch value moved by the dip only:
          // paid >= launchVal * cap_after_dip / cap_before_dip - one PV share - 3
          const dipFloor = (s2.launchVal * cap7) / cap6;
          check("L7b.rolled-ticket-paid-at-least-request-value", s2.landed && s2.stranger && s2.paid === s2.want && s2.live - s2.want <= 1n && s2.paid + s2.launchVal / (s2.x || 1n) + 3n >= dipFloor,
            `next batch: stranger completes, paid ${s2.paid} == PV payout ${s2.want} (live ${s2.live}) >= launch value ${s2.launchVal} x dip ${cap7}/${cap6} = ${dipFloor} - one PV share - 3`);
        }
      }
    }
  }

  // ---------------- DF (v6d, PORT-B v6c SUSPECTED PROGRAM BUG): the dust freeze. PV share price < 1 atom after a loss, a
  // 1-share senior ticket launched alone (q >= 1 PV share, exitCap floor(q*cap/T) = 0), a gain (live >= 1 > exitCap: the
  // queue "forfeits"). Spec: EarnTranche.lean CompleteExit `completeGateU snap live capLim (x == b)` (kernel
  // `batch_resolvable`); PV allows a zero-payout burn (Issue #59, PV:1342). On v6c: DF1 1016, DF2 1115, DF3 1010.
  {
    const x = await bed(["A", "B", "D"]); const [A, B, Dh] = x.hs;
    await dep(x, A, Class.junior, 400); await dep(x, B, Class.senior, 600); await dep(x, Dh, Class.senior, 1);
    await X.market(x, -10, "DFs0.loss-pv-share-below-one-atom");
    const rd = await X.req(x, Dh, Class.senior, 1n, "DFs1.dust-request-no-transfer");
    await X.waitNextSlot();
    const l1 = await X.launch(x, "DFs2.dust-launch-no-transfer");
    const ra = await X.readRaw(x.b, x.hs);
    check("DFpre.dust-ticket-capLim-0", l1.landed && ra.pend > 0n && ra.E === 0n && ra.cap < ra.T,
      `launch ${l1.landed ? "landed" : l1.code}: queue ${ra.pend} PV shares, exitCap ${ra.E} (want 0), PV price ${ra.cap}/${ra.T} < 1 atom per share`);
    await X.market(x, 12, "DFs3.gain-live-above-snapshot");
    const rb = await X.readRaw(x.b, x.hs), liveB = rb.T === 0n ? 0n : (rb.pend * rb.cap) / rb.T;
    check("DFpre.queue-forfeits", X.queueForfeits(rb), `after the gain: live ${liveB} > exitCap ${rb.E} (CloseBatch's 1115 condition)`);
    if (rd.tk) {
      const pend0 = (await X.readRaw(x.b, x.hs)).pend;
      const s1 = await X.complete(x, Dh, rd.tk, "stranger", "DFs4.stranger-burns-dust-ticket-no-transfer");
      const r1 = await X.readRaw(x.b, x.hs);
      check("DF1.stranger-burns-dust-ticket-for-0", s1.landed && s1.paid === 0n && s1.want === 0n && !rd.tk.open && r1.pend < pend0,
        `stranger completes the whole dust ticket: ${s1.landed ? "landed" : "refused " + s1.code} (v6c: 1016); paid ${s1.paid} (want 0), ticket ${rd.tk.open ? "OPEN" : "closed"}, PV pend ${pend0} -> ${r1.pend}`);
      const cf = await F6.cfgOf(x.b); if (cf.batchActive === 1n) await F6.waitSlot(cf.batchUnlock + cf.exitWindow + 1n);
      const rq = await X.req(x, B, Class.senior, (await tokBal(B.tok[Class.senior])) / 4n, "DFs5.other-holder-request-no-transfer");
      const c2 = await X.close(x, "DFs6.close-no-transfer");
      check("DF2.close-lands-after-dust-burn", c2.landed && c2.r1.cfg.batchActive === 0n, `CloseBatch ${c2.landed ? "landed" : "refused " + c2.code} (v6c: 1115); batchActive ${c2.r1.cfg.batchActive}`);
      await X.materializeAll(x);
      const l2 = await X.launch(x, "DFs7.other-holder-launch-no-transfer");
      check("DF3.other-holder-launch-lands", !!rq.tk && l2.landed && l2.r1.cfg.batchActive === 1n && l2.r1.cfg.pendS === 0n, `B's exit launch ${l2.landed ? "landed" : "refused " + l2.code} (v6c: 1010); pendS ${l2.r0.cfg.pendS} -> ${l2.r1.cfg.pendS}`);
      // the dust resolution itself: from before the burn to after the close (B's escrow request in between is exact; the
      // relaunch is checked by its own oracle step DFs7)
      const moves = x.hs.map((h) => [h.name, c2.v1.vals.get(h.name)! - s1.v0.vals.get(h.name)!] as const), worst = moves.reduce((a, [, d]) => (d < 0n ? -d : d) > a ? (d < 0n ? -d : d) : a, 0n);
      check("DF4.dust-resolution-moves-nobody", s1.landed && c2.landed && l2.landed && worst <= MU,
        `burn ${s1.landed ? "ok" : s1.code}, close ${c2.landed ? "ok" : c2.code}, launch ${l2.landed ? "ok" : l2.code}; value change from before the burn to after the close: ${moves.map(([n, d]) => `${n} ${fmt(d)}`).join(" ")} USDC (bound 1 atom)`);
    } else check("DF1.stranger-burns-dust-ticket-for-0", false, `dust request refused ${rd.code}`);
  }

  // ---------------- Z (R6): PV withdraw delay 0
  {
    const x = await bed(["A", "B"], { pvd: 0n }); const [A, B] = x.hs;
    await dep(x, A, Class.junior, 400); await dep(x, B, Class.senior, 600);
    const r = await X.req(x, B, Class.senior, (await tokBal(B.tok[Class.senior])) / 4n, "Z1.delay0-request-no-transfer");
    await X.waitNextSlot();
    await X.launch(x, "Z2.delay0-launch");
    if (r.tk) {
      const s = await X.complete(x, B, r.tk, "stranger", "Z3.delay0-stranger-no-transfer");
      check("Z3b.delay0-stranger-refused", !s.landed && sigErr(s.code), `PV delay 0 (no snapshot cap): stranger ${s.landed ? "LANDED" : "refused (" + s.code.slice(0, 50) + ")"}`);
      if (r.tk.open) {
        const o = await X.complete(x, B, r.tk, "owner", "Z4.delay0-owner-completes-no-transfer");
        check("Z4b.delay0-paid-live-exact", o.landed && o.paid === o.want && o.want === o.live, `paid ${o.paid} == live ${o.live} (PV delay 0 pays live)`);
      }
    }
  }
  check("R4.no-transfer-all-steps", st.viol === 0, `${st.steps} checked steps, ${st.viol} with a deviation from the counterfactual oracle; max |err| per kind (USDC) ${JSON.stringify(Object.fromEntries(Object.entries(st.maxErr).map(([k, v]) => [k, fmt(v)])))}; max N ${fmt(st.nMax)}`);
  say(`landed ${JSON.stringify(st.ops)} refused ${JSON.stringify(st.refused)} forfeits (atoms) ${st.forfeits.join(",")} disclosed close transfers (USDC) ${st.disclosed.map(fmt).join(",")}; sensitivity ${JSON.stringify(st.sens)}`);
}
main().then(() => {
  const bad = rows.filter((r) => !r.ok);
  fs.writeFileSync(process.env.OUT_JSON ?? "/tmp/tranche-r4.json", JSON.stringify({ elf: ELF, rows, failed: bad.length, stats: { ...st, maxErr: Object.fromEntries(Object.entries(st.maxErr).map(([k, v]) => [k, String(v)])), forfeits: st.forfeits.map(String), disclosed: st.disclosed.map(String), nMax: String(st.nMax) } }, null, 1));
  console.log(`\nELF_V ${ELF}: ${rows.length - bad.length} ok, ${bad.length} failed`);
  process.exit(bad.length ? 1 : 0);
}).catch((e) => { console.error("FATAL", e); fs.writeFileSync(process.env.OUT_JSON ?? "/tmp/tranche-r4.json", JSON.stringify({ elf: ELF, rows, fatal: String(e?.message ?? e) }, null, 1)); console.log(`\nELF_V ${ELF}: ${rows.filter((r) => r.ok).length} ok, ${rows.filter((r) => !r.ok).length} failed + FATAL`); process.exit(1); });
