/**
 * earn-tranche council lean-earn-r4 rows (lane lean-earn-fix4). Every row states the SAFE behaviour; each scenario step is
 * also checked with the per-holder no-transfer rule of flat.ts `step` (each holder's value changes only by their own
 * actions and their waterfall share of gains / losses). Flat PercolatorVault bed (flat.ts): exact PV prices, no drift.
 * RED run: the reviewed ELF dd0d61c1 (build/earn_tranche_r4_reviewed.so, ELF_V=4); GREEN: v5 (ELF_V=5).
 *  K  (r4 #1, CRITICAL) a senior ticket cancelled while the senior class is impaired loses the senior's value to others.
 *  J  (r4 #2, HIGH)     a JIT senior deposit after a gain while a senior ticket is pending takes others' value.
 *  M  (r4 #3)           a junior deposit in the middle of a batch pays for the queued tickets' forfeits.
 *  G  (r4 #4)           LaunchBatch time (the PV snapshot) is chosen by an outsider: v5 launches only in fixed windows.
 *  N                    cancelling a ticket whose PV shares are queued in the open batch is refused (1108).
 *  Y  (r4 #5)           CancelExit syncs first: a cancel after an unsynced gain does not share the free seniors' bump.
 *  S/X (r4 #5, R6)      a stranger cannot complete below the snapshot cap; the owner is paid exactly PV's payout.
 *  L  (r3 #2)           a launch snapshot in a dip then a recovery: no stranger settles a ticket below its request value.
 *  Z  (R6, delay 0)     a PV with withdraw delay 0: the owner completes at live value exactly; a stranger cannot.
 */
import fs from "node:fs";
import { Keypair, SystemProgram } from "@solana/web3.js";
import { conn, funder, TP, P, PV, rows, check, tokBal, acct, mkUser, shareAta, cuRows, say } from "./lib.js";
import { ELF_V, isV5, Class, model } from "./ops.js";
import * as v2 from "../client/tranche.js";
import {
  D, MU, LE, LW, makeBed, world, step, tryTx, waitWindow, waitSlotN, moveCap, rent, depositIxs, requestIx, cancelIx, launchIx, completeIx, closeIx, syncIx,
  type Bed, type H, type Tk, type Stats, ensurePins,
} from "./flat.js";

const TERR = v2.TERR as Record<string, number>;
const st: Stats = { ops: {}, refused: {}, viol: 0, steps: 0 };
async function holders(b: Bed, names: string[], usdc = 5000) {
  const hs: H[] = [];
  for (const name of names) { const u = await mkUser(D(usdc)); hs.push({ name, kp: u.kp, usdc: u.usdc, tok: [await shareAta(u.kp, b.sMint), await shareAta(u.kp, b.jMint)], tickets: [] }); }
  return hs;
}
const cn = (cls: number) => (cls === Class.senior ? "senior" : "junior");
async function dep(b: Bed, hs: H[], h: H, cls: number, amt: number, id?: string) {
  return step(b, hs, st, "deposit", h, async () => {
    const w = await world(b, hs), empty = (cls === Class.senior ? w.S : w.Sj) === 0n;
    const t = await tryTx(depositIxs(b, h, cls, D(amt)), b.first ? [h.kp, b.receiptKp] : [h.kp]); if (t.landed) b.first = false;
    return { landed: t.landed, detail: `${cn(cls)} deposit ${amt} ${t.code}`, code: t.code, slack: empty ? 2000n : 0n };
  }, b.cfg.toBase58().slice(0, 4), id);
}
async function req(b: Bed, hs: H[], h: H, cls: number, shares: bigint, id?: string) {
  const tk = Keypair.generate(); let ticket: Tk | null = null;
  const r = await step(b, hs, st, "request", h, async () => {
    const t = await tryTx([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: tk.publicKey, lamports: await rent(v2.TICKET_SIZE), space: v2.TICKET_SIZE, programId: TP }),
      requestIx(b, h, tk.publicKey, cls, shares)], [h.kp, tk]);
    if (t.landed) { ticket = { kp: tk, cls, open: true }; h.tickets.push(ticket); }
    return { landed: t.landed, detail: `${cn(cls)} request ${shares} shares ${t.code}`, code: t.code };
  }, b.cfg.toBase58().slice(0, 4), id);
  return { ...r, ticket: ticket as Tk | null };
}
async function cancel(b: Bed, hs: H[], h: H, t: Tk, id?: string) {
  return step(b, hs, st, "cancel", h, async () => { const x = await tryTx([cancelIx(b, t.kp.publicKey, h, t.cls)], [h.kp]); if (x.landed) t.open = false; return { landed: x.landed, detail: `cancel ${x.code}`, code: x.code }; }, b.cfg.toBase58().slice(0, 4), id);
}
async function market(b: Bed, hs: H[], pct: number, id?: string, sync = true) {
  const w = await world(b, hs), g = (w.cap * BigInt(Math.round(pct * 100))) / 10_000n;
  return step(b, hs, st, g >= 0n ? "gain" : "loss", null, async () => {
    await moveCap(b, g); const x = sync ? await tryTx([syncIx(b)], []) : { landed: false, code: "not run" };
    return { landed: true, detail: `vault ${pct > 0 ? "+" : ""}${pct}% (${g}) sync ${x.landed ? "ok" : x.code}`, gain: g };
  }, b.cfg.toBase58().slice(0, 4), id);
}
async function launch(b: Bed, hs: H[], id?: string, anySlot = false) {
  if (!anySlot) await waitWindow(b);
  return step(b, hs, st, "launch", null, async () => { const x = await tryTx([launchIx(b)], []); return { landed: x.landed, detail: `launch ${x.code}`, code: x.code }; }, b.cfg.toBase58().slice(0, 4), id);
}
/** complete a ticket after the unlock; returns paid and PV's payout read just before */
async function complete(b: Bed, hs: H[], h: H, t: Tk, by: "owner" | Keypair, id?: string) {
  const c = v2.parseCfg((await acct(b.cfg))!); await waitSlotN(c.batchUnlock);
  let paid = 0n, want = 0n, live = 0n;
  const r = await step(b, hs, st, "complete", h, async () => {
    const w = await world(b, hs), tk = v2.parseTicket((await acct(t.kp.publicKey))!)!;
    live = w.T === 0n ? 0n : (tk.pvShares * w.cap) / w.T; want = model.pvPay(b.pvd > 0n, tk.pvShares, w.T, w.cap, w.pend, w.exitCap);
    const u0 = await tokBal(h.usdc);
    const x = await tryTx([completeIx(b, t.kp.publicKey, h, t.cls, by === "owner")], by === "owner" ? [h.kp] : []); // a stranger: the funder (any fee payer), no owner signature
    paid = (await tokBal(h.usdc)) - u0;
    const tb = await acct(t.kp.publicKey); if (!tb || !v2.parseTicket(tb)) t.open = false;
    return { landed: x.landed, detail: `${by === "owner" ? "owner" : "stranger"} completes: paid ${paid}, PV payout ${want}, live ${live} ${x.code}`, forfeit: live > paid ? live - paid : 0n, code: x.code };
  }, b.cfg.toBase58().slice(0, 4), id);
  return { ...r, paid, want, live };
}
const sigErr = (code: string) => /MissingRequiredSignature|missing required signature/i.test(code);

async function main() {
  console.log(`tranche r4 rows ELF_V ${ELF_V}: core ${P.toBase58()} PV ${PV.toBase58()} tranche ${TP.toBase58()}`);
  const stranger = await mkUser(0n);
  await ensurePins();

  // ---------------- K (r4 #1): impaired senior cancel
  {
    const b = await makeBed(); const hs = await holders(b, ["A", "B", "C"]); const [A, B, C] = hs;
    await dep(b, hs, A, Class.junior, 400); await dep(b, hs, B, Class.senior, 600); await dep(b, hs, C, Class.senior, 600);
    const l = await market(b, hs, -40, "K0.loss-junior-first");
    check("K0b.senior-impaired", l.w1.nav < l.w1.C, `after the loss NAV ${l.w1.nav} < senior claim ${l.w1.C} (junior wiped)`);
    const half = (await tokBal(B.tok[Class.senior])) / 2n;
    const r = await req(b, hs, B, Class.senior, half, "K1.impaired-request-no-transfer");
    if (r.ticket) {
      const c = await cancel(b, hs, B, r.ticket, "K2.impaired-cancel-no-transfer");
      if (isV5) check("K2b.impaired-cancel-refused-1006", !c.landed && c.code === String(TERR.impaired ?? 1006), `cancel while the senior class is impaired: ${c.landed ? "LANDED" : "refused " + c.code} (want 1006; the ticket keeps its PV value)`);
      else check("K2b.impaired-cancel-refused-1006", !c.landed, `cancel while impaired ${c.landed ? "LANDED (re-minted at the claim basis)" : "refused " + c.code}`);
      await market(b, hs, 70, "K3.recovery-gain");
      if (r.ticket.open) await cancel(b, hs, B, r.ticket, "K4.restored-cancel-no-transfer");
      else check("K4.restored-cancel-no-transfer", false, "the ticket was already gone");
    } else check("K1.impaired-request-no-transfer", false, `request refused ${r.code}`);
  }

  // ---------------- J (r4 #2): JIT senior deposit after a gain while a senior ticket is pending
  {
    const b = await makeBed(); const hs = await holders(b, ["A", "B", "C", "Z"]); const [A, B, C, Z] = hs;
    await dep(b, hs, A, Class.junior, 400); await dep(b, hs, B, Class.senior, 600); await dep(b, hs, C, Class.senior, 600);
    const r = await req(b, hs, B, Class.senior, (await tokBal(B.tok[Class.senior])) / 2n, "J1.request-no-transfer");
    await market(b, hs, 10, "J2.gain-pro-rata");
    await dep(b, hs, Z, Class.senior, 300, "J3.jit-senior-deposit-no-transfer");
    await launch(b, hs, "J4.launch-no-transfer");
    if (r.ticket) {
      const c = await complete(b, hs, B, r.ticket, "owner", "J5.complete-no-transfer");
      check("X1.owner-paid-exact-pv-payout", c.landed && (!isV5 || c.paid === c.want), `paid ${c.paid} == PV payout ${c.want} (live ${c.live})`);
    }
    await step(b, hs, st, "sync", null, async () => { const x = await tryTx([syncIx(b)], []); return { landed: x.landed, detail: `sync ${x.code}` }; }, "J", "J6.sync-after-no-transfer");
  }

  // ---------------- Y (r4 #5): CancelExit syncs first; a cancel right after an UNSYNCED gain above the high-water mark
  // re-enters at the synced class price (without the Sync it would buy at the stale claim and share the free seniors' bump)
  {
    const b = await makeBed(); const hs = await holders(b, ["A", "B", "C"]); const [A, B, C] = hs;
    await dep(b, hs, A, Class.junior, 400); await dep(b, hs, B, Class.senior, 600); await dep(b, hs, C, Class.senior, 600);
    const r = await req(b, hs, B, Class.senior, (await tokBal(B.tok[Class.senior])) / 3n, "Y1.request-no-transfer");
    const g = await market(b, hs, 8, "Y2.unsynced-gain", false);
    check("Y2b.gain-above-high-water", g.w1.C > g.w0.cfg.seniorClaim, `the synced claim ${g.w1.C} > stored ${g.w0.cfg.seniorClaim}: a bump is pending (NAV ${g.w1.nav} > hw ${g.w1.cfg.hwNav})`);
    if (r.ticket) {
      const c = await cancel(b, hs, B, r.ticket, "Y3.cancel-after-unsynced-gain-no-transfer");
      check("Y3b.cancel-after-unsynced-gain-landed", c.landed, `cancel after an unsynced gain ${c.landed ? "landed" : "refused " + c.code}`);
    }
  }

  // ---------------- M (r4 #3): a junior deposit in the middle of a batch
  {
    const b = await makeBed(); const hs = await holders(b, ["A", "B", "D", "E"]); const [A, B, Dh, E] = hs;
    await dep(b, hs, A, Class.junior, 400); await dep(b, hs, B, Class.senior, 600); await dep(b, hs, Dh, Class.junior, 300);
    const r = await req(b, hs, Dh, Class.junior, await tokBal(Dh.tok[Class.junior]), "M1.junior-request-no-transfer");
    await launch(b, hs, "M2.launch-no-transfer");
    await market(b, hs, 10, "M3.gain-during-batch");
    const e0 = (await world(b, hs)).vals.get("E")!;
    await dep(b, hs, E, Class.junior, 300, "M4.mid-batch-junior-deposit-no-transfer");
    if (r.ticket) {
      const c = await complete(b, hs, Dh, r.ticket, isV5 ? stranger.kp : "owner", "M5.complete-no-transfer");
      if (isV5) check("X2.stranger-paid-exact-at-cap", c.landed && c.paid === c.want, `stranger completes in full at the snapshot cap: paid ${c.paid} == PV payout ${c.want} <= live ${c.live}`);
    }
    const e1 = (await world(b, hs)).vals.get("E")!;
    check("M6.mid-batch-depositor-paid-no-forfeit", e1 - e0 >= -3n * MU, `E's value (cash + shares) ${e0 / MU} -> ${e1 / MU} atoms across the deposit and the batch completion (E paid nothing for D's forfeit)`);
  }

  // ---------------- G / N / S (r4 #4, #5): launch windows, cancel while queued, the stranger rule below the cap
  {
    const b = await makeBed(); const hs = await holders(b, ["A", "B", "C"]); const [A, B, C] = hs;
    await dep(b, hs, A, Class.junior, 400); await dep(b, hs, B, Class.senior, 600); await dep(b, hs, C, Class.senior, 400);
    const r = await req(b, hs, B, Class.senior, (await tokBal(B.tok[Class.senior])) / 3n, "G0.request-no-transfer");
    if (isV5) {
      for (let i = 0; i < 400; i++) { const s = BigInt(await conn.getSlot("confirmed")) % LE; if (s >= LW && s + 4n <= LE) break; await new Promise((z) => setTimeout(z, 120)); }
    }
    const g1 = await launch(b, hs, "G1.launch-outside-window-no-transfer", true);
    check("G1b.launch-outside-window-refused-1107", !g1.landed && g1.code === String(TERR.launchWindow ?? 1107), `LaunchBatch at slot % ${LE} >= ${LW}: ${g1.landed ? "LANDED (an outsider picked the snapshot slot)" : "refused " + g1.code} (want 1107)`);
    if (!g1.landed) {
      const g2 = await launch(b, hs, "G2.launch-in-window");
      const want = g2.w1.cfg.tktPv < g2.w1.R ? g2.w1.cfg.tktPv : g2.w1.R - 1n;
      if (isV5) check("G2b.batch-queues-only-ticket-shares", g2.landed && g2.w1.pend === want, `PV pending ${g2.w1.pend} == the open tickets' PV shares ${g2.w1.cfg.tktPv} (receipt ${g2.w1.R}): the classes' own PV shares are never queued`);
    }
    if (r.ticket) {
      const n = await cancel(b, hs, B, r.ticket, "N1.cancel-queued-no-transfer");
      check("N1b.cancel-queued-refused-1108", !n.landed && n.code === String(TERR.notCancelable ?? 1108), `cancel of a ticket queued in the open batch: ${n.landed ? "LANDED" : "refused " + n.code} (want 1108)`);
      if (r.ticket.open) {
        await market(b, hs, -5, "S0.dip-after-launch");
        const s = await complete(b, hs, B, r.ticket, stranger.kp, "S1.stranger-below-cap-no-transfer");
        check("S1b.stranger-below-cap-refused", !s.landed && sigErr(s.code), `stranger completes below the snapshot cap: ${s.landed ? "LANDED" : "refused (" + s.code.slice(0, 50) + ")"}`);
        if (r.ticket.open) {
          const o = await complete(b, hs, B, r.ticket, "owner", "S2.owner-completes-no-transfer");
          check("X3.owner-paid-exact-below-cap", o.landed && (!isV5 || o.paid === o.want), `owner completes in the dip: paid ${o.paid} == PV payout ${o.want} (live ${o.live})`);
        }
      }
    }
  }

  // ---------------- L (r3 #2 / adaptB): a launch snapshot taken in a dip, then a recovery: no stranger settles the ticket
  // below its request value; the batch expires, the ticket rides the next batch and is paid at the new snapshot
  {
    const b = await makeBed(); const hs = await holders(b, ["A", "B", "C"]); const [A, B, C] = hs;
    await dep(b, hs, A, Class.junior, 400); await dep(b, hs, B, Class.senior, 600); await dep(b, hs, C, Class.senior, 400);
    const r = await req(b, hs, B, Class.senior, (await tokBal(B.tok[Class.senior])) / 3n, "L0.request-no-transfer");
    await market(b, hs, -6, "L1.dip-before-launch");
    await launch(b, hs, "L2.launch-in-the-dip");
    await market(b, hs, 12, "L3.recovery-during-batch");
    if (r.ticket) {
      const tk0 = v2.parseTicket((await acct(r.ticket.kp.publicKey))!)!;
      const s1 = await complete(b, hs, B, r.ticket, stranger.kp, "L4.stranger-below-request-value-no-transfer");
      check("L4b.stranger-below-request-value-refused", !s1.landed && sigErr(s1.code) && s1.want < tk0.claim,
        `snapshot pays ${s1.want} < request value ${tk0.claim} (live ${s1.live}): stranger ${s1.landed ? "LANDED (settled the ticket below its request value)" : "refused (" + s1.code.slice(0, 40) + ")"}`);
      if (!r.ticket.open) { check("L7b.rolled-ticket-paid-at-least-request-value", false, "the ticket was already settled (by the stranger) in the dip batch"); }
      else {
      const c = v2.parseCfg((await acct(b.cfg))!); await waitSlotN(c.batchUnlock + c.exitWindow + 1n);
      await step(b, hs, st, "close", null, async () => { const x = await tryTx([closeIx(b)], []); return { landed: x.landed, detail: `close after expiry ${x.code}` }; }, "L", "L5.batch-expires-ticket-back-to-live");
      await launch(b, hs, "L6.relaunch");
      const s2 = await complete(b, hs, B, r.ticket, stranger.kp, "L7.stranger-at-new-snapshot-no-transfer");
      check("L7b.rolled-ticket-paid-at-least-request-value", s2.landed && (!isV5 || s2.paid === s2.want) && s2.paid + 3n >= tk0.claim,
        `next batch: stranger completes, paid ${s2.paid} (PV payout ${s2.want}) >= request value ${tk0.claim} - rounding`);
      }
    }
  }

  // ---------------- Z (R6): PV withdraw delay 0
  {
    const b = await makeBed({ pvd: 0n }); const hs = await holders(b, ["A", "B"]); const [A, B] = hs;
    await dep(b, hs, A, Class.junior, 400); await dep(b, hs, B, Class.senior, 600);
    const r = await req(b, hs, B, Class.senior, (await tokBal(B.tok[Class.senior])) / 4n, "Z1.delay0-request-no-transfer");
    await launch(b, hs, "Z2.delay0-launch");
    if (r.ticket) {
      const s = await complete(b, hs, B, r.ticket, stranger.kp, "Z3.delay0-stranger-no-transfer");
      if (isV5) check("Z3b.delay0-stranger-refused", !s.landed && sigErr(s.code), `PV delay 0 (no snapshot cap): stranger ${s.landed ? "LANDED" : "refused (" + s.code.slice(0, 50) + ")"}`);
      if (r.ticket.open) {
        const o = await complete(b, hs, B, r.ticket, "owner", "Z4.delay0-owner-completes-no-transfer");
        check("Z4b.delay0-paid-live-exact", o.landed && (!isV5 || (o.paid === o.want && o.want === o.live)), `paid ${o.paid} == live ${o.live} (PV delay 0 pays live)`);
      }
    }
  }
  check("R4.no-transfer-all-steps", st.viol === 0, `${st.steps} checked steps, ${st.viol} with a transfer between holders`);
}
main().then(() => {
  const bad = rows.filter((r) => !r.ok);
  fs.writeFileSync(process.env.OUT_JSON ?? "/tmp/tranche-r4.json", JSON.stringify({ elf: ELF_V, rows, failed: bad.length, cuRows }, null, 1));
  console.log(`\nELF_V ${ELF_V}: ${rows.length - bad.length} ok, ${bad.length} failed`);
  process.exit(bad.length ? 1 : 0);
}).catch((e) => { console.error("FATAL", e); fs.writeFileSync(process.env.OUT_JSON ?? "/tmp/tranche-r4.json", JSON.stringify({ elf: ELF_V, rows, fatal: String(e?.message ?? e) }, null, 1)); console.log(`\nELF_V ${ELF_V}: ${rows.filter((r) => r.ok).length} ok, ${rows.filter((r) => !r.ok).length} failed + FATAL`); process.exit(1); });
