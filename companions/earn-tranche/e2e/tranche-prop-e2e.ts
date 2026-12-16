/**
 * earn-tranche PER-HOLDER PROPERTY e2e (lane lean-earn-fix4, council lean-earn-r4 brief): for EVERY op of a seeded random
 * sequence (deposit, request, cancel, launch batch, complete, close batch, gain, loss), each holder's value changes only
 * by their own actions and their pro-rata (waterfall) share of gains / losses: no transfers between holders.
 *
 * Bed: Toly's unmodified stack on a local surfpool (e2e-tranche.sh). The tranche sits on a FLAT PercolatorVault created
 * here on Toly's pinned PV program (no legs, lockup 0, PV withdraw delay PVD), so the PV price moves only by the ops and
 * by the gain / loss fixture (surfnet_setAccount on the vault Portfolio's capital, with the Dex totals and the SPL vault
 * moved by the same amount so Toly's conservation V == SPL == C+I+R+F+B keeps holding).
 *
 * Holder value V_h (micro-atoms, exact up to 1e-6 atom) = USDC cash + class shares at the class price + open tickets.
 *   v5: NAV = floor((R - tktPv) * cap / T); senior price min(NAV,C)/S, junior (NAV-min)/Sj, S = supply + dead; a ticket =
 *       its own PV shares b at PV's price, capped by PV's batch snapshot when queued: min(b*cap/T, b*exitCap/pending).
 *   v4 (RED run on the reviewed ELF dd0d61c1, ELF_V=4): v4's own valuation: NAV = all receipt shares at live, class
 *       counts include the pending ticket shares, a ticket = min(claim q, shares * class price).
 * Step rules (tolerances are rounding dust only: ATOM = 1 atom; PRICE = one share's price in atoms, rounded up):
 *   own op of holder a (deposit / request / cancel / complete of a's ticket):
 *     every other holder h: -ATOM <= dV_h <= 2 ATOM + PRICE  (complete: <= the PV forfeit left by the burn + ATOM)
 *     a: dV_a <= ATOM (no gain at others' cost) and dV_a >= -(2 ATOM + 2 PRICE) (no loss beyond rounding)
 *   launch / close (permissionless): every holder |dV| <= ATOM, except close may raise a capped ticket back to live
 *   gain g > 0 (+ Sync): every dV_h >= -ATOM, sum dV_h <= g + ATOM; loss: every dV_h <= ATOM, sum dV_h >= -g - ATOM,
 *     and while the junior value stays > 0 after a loss no senior holder's class value moves (junior first)
 *   a refused op: every V_h unchanged exactly
 * Env: PROP_SEED (default 1), PROP_N (ops per sequence, default 60), PROP_SEQS (sequences, default 2), ELF_V (5 | 4).
 */
import fs from "node:fs";
import { Keypair, SystemProgram } from "@solana/web3.js";
import { conn, funder, TP, P, PV, rows, check, tokBal, acct, mkUser, shareAta, cuRows } from "./lib.js";
import { ELF_V, isV5, Class, model } from "./ops.js";
import * as v2 from "../client/tranche.js";
import { D, PVD, rng, makeBed, world, step, tryTx, waitWindow, waitSlotN, moveCap, rent, depositIxs, requestIx, cancelIx, launchIx, completeIx, closeIx, syncIx, type H, type Tk, type Stats, ensurePins } from "./flat.js";

// ---------------------------------------------------------------- one random sequence
async function sequence(seed: number, n: number, st: Stats) {
  const R = rng(seed), seqId = `s${seed}`;
  const b = await makeBed();
  const hs: H[] = [];
  for (const name of ["A", "B", "C", "D"]) {
    const u = await mkUser(D(5000));
    hs.push({ name, kp: u.kp, usdc: u.usdc, tok: [await shareAta(u.kp, b.sMint), await shareAta(u.kp, b.jMint)], tickets: [] });
  }
  const stranger = await mkUser(0n);
  // seed liquidity (also checked steps): junior first, then senior within the cover
  await step(b, hs, st, "deposit", hs[0], async () => { const t = await tryTx(depositIxs(b, hs[0], Class.junior, D(400)), [hs[0].kp, b.receiptKp]); if (t.landed) b.first = false; return { landed: t.landed, detail: `junior 400 ${t.code}`, slack: 2000n }; }, seqId);
  await step(b, hs, st, "deposit", hs[1], async () => { const t = await tryTx(depositIxs(b, hs[1], Class.senior, D(600)), [hs[1].kp]); return { landed: t.landed, detail: `senior 600 ${t.code}`, slack: 2000n }; }, seqId);
  if (b.first) throw new Error("seed deposit refused");

  for (let i = 0; i < n; i++) {
    const w = await world(b, hs);
    const openT = hs.flatMap((h) => h.tickets.filter((t) => t.open).map((t) => ({ h, t })));
    const r = R.f();
    if (r < 0.22) {                                          // deposit
      const h = R.pick(hs), cls = R.f() < 0.5 ? Class.senior : Class.junior, amt = D(R.int(1, 120));
      await step(b, hs, st, "deposit", h, async () => { const t = await tryTx(depositIxs(b, h, cls, amt), [h.kp]); return { landed: t.landed, detail: `${cls === Class.senior ? "senior" : "junior"} ${Number(amt) / 1e6} ${t.code}` }; }, seqId);
    } else if (r < 0.44) {                                   // request a random part of a holding
      const cands = hs.flatMap((h) => [Class.senior, Class.junior].map((cls) => ({ h, cls })));
      const c = R.pick(cands), bal = await tokBal(c.h.tok[c.cls]);
      if (bal === 0n) { i--; continue; }
      const sh = R.f() < 0.25 ? bal : (bal * BigInt(R.int(5, 90))) / 100n;
      if (sh === 0n) { i--; continue; }
      const tk = Keypair.generate();
      await step(b, hs, st, "request", c.h, async () => {
        const t = await tryTx([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: tk.publicKey, lamports: await rent(v2.TICKET_SIZE), space: v2.TICKET_SIZE, programId: TP }),
          requestIx(b, c.h, tk.publicKey, c.cls, sh)], [c.h.kp, tk]);
        if (t.landed) c.h.tickets.push({ kp: tk, cls: c.cls, open: true });
        return { landed: t.landed, detail: `${c.cls === Class.senior ? "senior" : "junior"} ${sh} shares ${t.code}` };
      }, seqId);
    } else if (r < 0.50) {                                   // cancel
      if (!openT.length) { i--; continue; }
      const { h, t } = R.pick(openT);
      await step(b, hs, st, "cancel", h, async () => { const x = await tryTx([cancelIx(b, t.kp.publicKey, h, t.cls)], [h.kp]); if (x.landed) t.open = false; return { landed: x.landed, detail: `ticket ${t.kp.publicKey.toBase58().slice(0, 6)} ${x.code}` }; }, seqId);
    } else if (r < 0.64) {                                   // launch
      if (w.cfg.batchActive === 1n || !openT.length) { i--; continue; }
      await waitWindow(b);
      await step(b, hs, st, "launch", null, async () => { const x = await tryTx([launchIx(b)], []); return { landed: x.landed, detail: `${openT.length} open tickets ${x.code}` }; }, seqId);
    } else if (r < 0.82) {                                   // complete one eligible ticket (wait for the unlock)
      if (w.cfg.batchActive !== 1n) { i--; continue; }
      const elig: { h: H; t: Tk; no: bigint; pv: bigint; cl: bigint }[] = [];
      for (const o of openT) { const tk = v2.parseTicket((await acct(o.t.kp.publicKey))!); if (tk && tk.ticketNo <= w.cfg.batchLaunchSeq) elig.push({ ...o, no: tk.ticketNo, pv: tk.pvShares, cl: tk.claim }); }
      if (!elig.length) { i--; continue; }
      await waitSlotN(w.cfg.batchUnlock);
      const e = R.pick(elig);
      await step(b, hs, st, "complete", e.h, async () => {
        const w2 = await world(b, hs);
        const live = w2.T === 0n ? 0n : (e.pv * w2.cap) / w2.T, capLim = w2.pend === 0n ? live : (e.pv * w2.exitCap) / w2.pend;
        const strangerOk = isV5 ? model.strangerMayPay(PVD > 0n, live, capLim, e.pv, e.pv, e.cl) : false;
        const useStranger = strangerOk && R.f() < 0.6;
        const u0 = await tokBal(e.h.usdc);
        const x = await tryTx([completeIx(b, e.t.kp.publicKey, e.h, e.t.cls, !useStranger)], useStranger ? [] : [e.h.kp]);
        const paid = (await tokBal(e.h.usdc)) - u0, want = isV5 ? model.pvPay(PVD > 0n, e.pv, w2.T, w2.cap, w2.pend, w2.exitCap) : paid;
        if (x.landed && isV5 && paid !== want) check(`PROP.${seqId}.exact-pay.${st.steps + 1}`, false, `${e.h.name} paid ${paid} != PV payout ${want}`);
        { const tb = await acct(e.t.kp.publicKey); if (!tb || !v2.parseTicket(tb)) e.t.open = false; }
        return { landed: x.landed, detail: `${useStranger ? "stranger" : "owner"} pays ${paid} (PV payout ${want}, live ${live}) ${x.code}`, forfeit: live > paid ? live - paid : 0n };
      }, seqId);
    } else if (r < 0.87) {                                   // close
      if (w.cfg.batchActive !== 1n) { i--; continue; }
      if (w.cfg.batchEligible !== 0n) await waitSlotN(w.cfg.batchUnlock + w.cfg.exitWindow + 1n);
      await step(b, hs, st, "close", null, async () => { const x = await tryTx([closeIx(b)], []); return { landed: x.landed, detail: `eligible ${w.cfg.batchEligible} ${x.code}` }; }, seqId);
    } else {                                                 // a vault gain or loss, then a permissionless Sync
      const gain = R.f() < 0.5, cap = w.cap;
      const g = gain ? (cap * BigInt(R.int(1, 12))) / 100n : -((cap * BigInt(R.int(1, 30))) / 100n);
      await step(b, hs, st, gain ? "gain" : "loss", null, async () => {
        await moveCap(b, g);
        const x = await tryTx([syncIx(b)], []);
        // the holders' part of the move: their share of the PV shares the tranche holds (dead PV shares and other receipts take the rest)
        return { landed: true, detail: `cap ${cap} ${g > 0n ? "+" : ""}${g} (sync ${x.landed ? "ok" : x.code})`, gain: g };
      }, seqId);
    }
  }
  // the end: everyone's tickets that can still be paid are paid; the ledger is consistent
  const wE = await world(b, hs);
  check(`PROP.${seqId}.ledger`, wE.R >= wE.cfg.tktPv || !isV5, `receipt shares ${wE.R} >= ticket PV shares ${wE.cfg.tktPv}`);
}

async function main() {
  console.log(`tranche PROPERTY e2e ELF_V ${ELF_V}: core ${P.toBase58()} PV ${PV.toBase58()} tranche ${TP.toBase58()}`);
  const seed0 = Number(process.env.PROP_SEED ?? "1"), n = Number(process.env.PROP_N ?? "60"), seqs = Number(process.env.PROP_SEQS ?? "2");
  const st: Stats = { ops: {}, refused: {}, viol: 0, steps: 0 };
  await ensurePins();
  for (let k = 0; k < seqs; k++) {
    const before = st.viol, steps0 = st.steps;
    await sequence(seed0 + k, n, st);
    check(`PROP.seq${seed0 + k}`, st.viol === before, `seed ${seed0 + k}: ${st.steps - steps0} checked steps, ${st.viol - before} with a transfer between holders`);
  }
  check("PROP.coverage", (st.ops.deposit ?? 0) > 0 && (st.ops.request ?? 0) > 0 && (st.ops.complete ?? 0) > 0 && (st.ops.launch ?? 0) > 0 && ((st.ops.gain ?? 0) + (st.ops.loss ?? 0)) > 0,
    `landed ${JSON.stringify(st.ops)} refused ${JSON.stringify(st.refused)}`);
}
main().then(() => {
  const bad = rows.filter((r) => !r.ok);
  fs.writeFileSync(process.env.OUT_JSON ?? "/tmp/tranche-prop.json", JSON.stringify({ elf: ELF_V, rows, failed: bad.length, cuRows }, null, 1));
  console.log(`\nELF_V ${ELF_V}: ${rows.length - bad.length} ok, ${bad.length} failed`);
  process.exit(bad.length ? 1 : 0);
}).catch((e) => { console.error("FATAL", e); fs.writeFileSync(process.env.OUT_JSON ?? "/tmp/tranche-prop.json", JSON.stringify({ elf: ELF_V, rows, fatal: String(e?.message ?? e) }, null, 1)); console.log(`\nELF_V ${ELF_V}: ${rows.filter((r) => r.ok).length} ok, ${rows.filter((r) => !r.ok).length} failed + FATAL`); process.exit(1); });
