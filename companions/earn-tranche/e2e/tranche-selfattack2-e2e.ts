/**
 * Self-attack round 2 (fresh adversary) on the v6c EarnTranche ELF. Each row states the SAFE outcome, so a FAIL row
 * means the attack worked (BROKE). Rows:
 *  SA2.D1  A6/A5 dust-ticket batch deadlock (solo): with PV's share price < 1 atom, Mallory launches a 1-PV-share senior
 *          ticket (PV snapshot exitCap = 0). After a gain (price >= 1) nobody can complete it (expected 0, 1016) and
 *          CloseBatch at expiry is refused (1115: exitCap 0 < live 1). No launch (1010), no deposit (1100) for anyone.
 *  SA2.D2  the same with honest batch mates: Alice (300) + 4 Mallory 1-share tickets; after Alice is paid the 4 dust
 *          tickets share exitCap_rem < 4, each capLim rounds to 0.
 *  SA2.J1r regression of self-attack J1 (junior squat via own senior deposit).
 *  SA2.X2  regression of X1 under v6c (sweep only before final): hidden stray Op 9 account, claims after the deadline.
 *  SA2.PJ  partial junior launch: pro-rata fill and value neutrality of launch + materialise order.
 *  SA2.CB  CloseBatch 1115 while the queue forfeits, strangers complete in parts, then close.
 *  SA2.P*  PROP: per-op neutrality oracle: no permissionless op by Mallory lowers an honest holder's value by more than N.
 */
import fs from "node:fs";
import { Keypair, SystemProgram } from "@solana/web3.js";
import { createInitializeAccount3Instruction, TOKEN_PROGRAM_ID } from "@solana/spl-token";
import { conn, funder, MINT, rows, check, tokBal, acct, patchAccount, say } from "./lib.js";
import * as F5 from "./flat.js";
import * as F6 from "./flat6.js";
import * as v6c from "../client/tranche.js";
import type { H, Tk } from "./flat.js";

const { D, MU, fmt, tryTx, rent, rng, mn } = F5;
const { makeBed6, dep, newTicket, launch, cfgOf, world6, materializeIx, claimIx, sweepIx, cancelIx, syncIx, completeIx, closeIx, waitSlot, holders } = F6;
const Class = { senior: 0, junior: 1 };
const code = (x: { landed: boolean; code: string }) => (x.landed ? "landed" : x.code);
const out: Record<string, string> = {};
const J = (o: any) => JSON.stringify(o, (_, v) => (typeof v === "bigint" ? v.toString() : v));
const abs = (x: bigint) => (x < 0n ? -x : x);
async function slot() { return BigInt(await conn.getSlot("confirmed")); }
async function waitNextSlot() { const s = await slot(); for (let i = 0; i < 100 && (await slot()) <= s; i++) await new Promise((r) => setTimeout(r, 100)); }
async function rec(b: any) { const r = (await acct(b.receipt))!; return { sh: r.readBigUInt64LE(72), pend: r.readBigUInt64LE(88), ecap: r.readBigUInt64LE(120) }; }
async function pvPrice(b: any) { const w = await world6(b, []); return { cap: w.cap, T: w.T }; }
/** move PV capital so that cap/T becomes num/den (approximately) */
async function setPrice(b: any, num: bigint, den: bigint) { const p = await pvPrice(b); const target = (p.T * num) / den; await F6.moveCap(b, target - p.cap); await tryTx([syncIx(b)], []); }

// ---------------------------------------------------------------- SA2.D1: solo dust ticket deadlocks the batch
async function rowD1() {
  const b = await makeBed6(); const hs = await holders(b, ["Carol", "Bob", "Alice", "Mallory"]); const [Carol, Bob, Alice, Mallory] = hs;
  await dep(b, Bob, Class.junior, D(400)); await dep(b, Carol, Class.senior, D(1000)); await dep(b, Alice, Class.senior, D(300)); await dep(b, Mallory, Class.senior, D(5));
  await setPrice(b, 94n, 100n); // PV share price 0.94 atom (any PV that ever lost money)
  const w = await world6(b, hs); const vs = mn(w.nav, w.C), ss = w.cfg.seniorShares;
  const s = (ss + vs - 1n) / vs; // smallest s with floor(s*vs/ss) >= 1 -> v = 1 atom -> q = floor(T/cap) = 1 PV share
  const q = await newTicket(b, Mallory, Class.senior, s);
  await waitNextSlot(); const l = await launch(b); const c0 = await cfgOf(b); const r0 = await rec(b);
  await setPrice(b, 103n, 100n); // the vault gains: PV price 1.03
  await waitSlot(c0.batchUnlock + 1n);
  const own = await tryTx([completeIx(b, q.tk!.kp.publicKey, Mallory, Class.senior, true)], [Mallory.kp]);
  const str = await tryTx([completeIx(b, q.tk!.kp.publicKey, Mallory, Class.senior, false)], []);
  await waitSlot(c0.batchUnlock + F6.XW + 2n);
  const cl = await tryTx([closeIx(b)], []);
  const qa = await newTicket(b, Alice, Class.senior, await tokBal(Alice.tok[Class.senior]));
  await waitNextSlot(); const la = await launch(b);
  const da = await dep(b, Carol, Class.senior, D(10));
  const c1 = await cfgOf(b);
  // the lock lifts only if PV's price falls back under 1 atom/share
  await setPrice(b, 97n, 100n); const cl2 = await tryTx([closeIx(b)], []);
  out["SA2.D1"] = J({ s, launch: code(l), tktPv: c0.tktPv, pend: r0.pend, exitCap: r0.ecap, ownerComplete: code(own), strangerComplete: code(str), closeAtExpiry: code(cl),
    aliceRequest: code(qa), nextLaunch: code(la), carolDeposit: code(da), batchActive: c1.batchActive, closeAfterDip: code(cl2) });
  console.log(`SA2.D1: ${out["SA2.D1"]}`);
  check("SA2.D1.dust-ticket-cannot-freeze-the-tranche", l.landed && (own.landed || str.landed || cl.landed || la.landed), out["SA2.D1"]);
}

// ---------------------------------------------------------------- SA2.D2: dust tickets next to an honest ticket
async function rowD2() {
  const b = await makeBed6(); const hs = await holders(b, ["Carol", "Bob", "Alice", "Mallory"]); const [Carol, Bob, Alice, Mallory] = hs;
  await dep(b, Bob, Class.junior, D(1000)); await dep(b, Carol, Class.senior, D(1000)); await dep(b, Alice, Class.senior, D(300)); await dep(b, Mallory, Class.senior, D(5));
  await setPrice(b, 73n, 100n);
  const dust: any[] = []; for (let i = 0; i < 4; i++) dust.push(await newTicket(b, Mallory, Class.senior, 1n));
  const qa = await newTicket(b, Alice, Class.senior, await tokBal(Alice.tok[Class.senior]));
  await waitNextSlot(); const l = await launch(b); const c0 = await cfgOf(b); const r0 = await rec(b);
  for (const d of dust) await tryTx([materializeIx(b, d.tk!.kp.publicKey, Mallory)], []);
  await tryTx([materializeIx(b, qa.tk!.kp.publicKey, Alice)], []);
  const xs = []; for (const d of dust) { const t = await acct(d.tk!.kp.publicKey); xs.push(t && t.length ? v6c.parseTicket(t)?.pvShares ?? -1n : -1n); }
  await setPrice(b, 105n, 100n);
  await waitSlot(c0.batchUnlock + 1n);
  const preA = await tokBal(Alice.usdc);
  const ca = await tryTx([completeIx(b, qa.tk!.kp.publicKey, Alice, Class.senior, false)], []);
  const paidA = (await tokBal(Alice.usdc)) - preA; const r1 = await rec(b);
  const dc: string[] = []; for (const d of dust) dc.push(code(await tryTx([completeIx(b, d.tk!.kp.publicKey, Mallory, Class.senior, true)], [Mallory.kp])));
  await waitSlot(c0.batchUnlock + F6.XW + 2n);
  const cl = await tryTx([closeIx(b)], []);
  await waitNextSlot(); const la = await launch(b);
  out["SA2.D2"] = J({ launch: code(l), tktPv: c0.tktPv, pend0: r0.pend, exitCap0: r0.ecap, dustX: xs, aliceStrangerComplete: code(ca), paidA, pendRem: r1.pend, exitCapRem: r1.ecap,
    dustCompletes: dc, closeAtExpiry: code(cl), nextLaunch: code(la) });
  console.log(`SA2.D2: ${out["SA2.D2"]}`);
  check("SA2.D2.dust-batchmates-cannot-freeze-the-tranche", l.landed && ca.landed && (dc.includes("landed") || cl.landed), out["SA2.D2"]);
}

// ---------------------------------------------------------------- SA2.J1r: regression of J1
async function rowJ1r() {
  const b = await makeBed6(); const hs = await holders(b, ["Carol", "Alice", "Mallory"]); const [Carol, Alice, Mallory] = hs;
  await dep(b, Alice, Class.junior, D(100)); await dep(b, Mallory, Class.junior, D(300)); await dep(b, Carol, Class.senior, D(1600));
  const ms = await tokBal(Mallory.tok[Class.junior]); const mq = await newTicket(b, Mallory, Class.junior, (ms * 230n) / 300n);
  const sd = await dep(b, Mallory, Class.senior, D(150));
  const sdc = await dep(b, Carol, Class.senior, D(150));
  await waitNextSlot();
  const a1 = await newTicket(b, Alice, Class.junior, D(5));
  await waitNextSlot(); const l1 = await launch(b); const c1 = await cfgOf(b);
  out["SA2.J1r"] = J({ mallory: code(mq), malSeniorDep: code(sd), carolSeniorDep: code(sdc), aliceReq5: code(a1), launch: code(l1), jSkip: c1.jSkipSeq, grpSeqJ: c1.grpSeqJ, tktPv: c1.tktPv, pendJ: c1.pendJ });
  console.log(`SA2.J1r: ${out["SA2.J1r"]}`);
  check("SA2.J1r.squat-deposit-refused-and-alice-launches", mq.landed && !sd.landed && a1.landed && l1.landed && c1.pendJ === 0n, out["SA2.J1r"]);
}

// ---------------------------------------------------------------- SA2.X2: Op 9 hidden stray, v6c sweep-before-final
async function rowX2() {
  const res: Record<string, any> = {};
  for (const mode of ["control", "attack"]) {
    const b = await makeBed6(); const hs = await holders(b, ["Carol", "Bob", "Alice", "Mallory"]); const [Carol, Bob, Alice, Mallory] = hs;
    await dep(b, Bob, Class.junior, D(400)); await dep(b, Carol, Class.senior, D(800)); await dep(b, Alice, Class.senior, D(600)); await dep(b, Mallory, Class.senior, D(200));
    const qa = await newTicket(b, Alice, Class.senior, await tokBal(Alice.tok[Class.senior]));
    const qm = await newTicket(b, Mallory, Class.senior, await tokBal(Mallory.tok[Class.senior]));
    await waitNextSlot(); const l = await launch(b); const c0 = await cfgOf(b);
    await waitSlot(c0.batchUnlock + 1n);
    const r = await rec(b); const pend = r.pend, ecap = r.ecap;
    const w = await world6(b, hs); const live = (pend * w.cap) / w.T, pay = live < ecap ? live : ecap;
    const stray = Keypair.generate();
    await tryTx([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: stray.publicKey, lamports: await rent(165), space: 165, programId: TOKEN_PROGRAM_ID }),
      createInitializeAccount3Instruction(stray.publicKey, MINT, b.pda)], [stray]);
    await patchAccount(b.receipt, (x) => { x.writeBigUInt64LE(x.readBigUInt64LE(72) - pend, 72); x.writeBigUInt64LE(0n, 88); x.writeBigUInt64LE(0n, 120); });
    await patchAccount(b.vault, (x) => { x.writeBigUInt64LE(x.readBigUInt64LE(152) - pend, 152); const tp = x.readBigUInt64LE(296); x.writeBigUInt64LE(tp >= pend ? tp - pend : 0n, 296); });
    await F6.moveCap(b, -pay);
    await patchAccount(stray.publicKey, (x) => { x.writeBigUInt64LE(x.readBigUInt64LE(64) + pay, 64); });
    const s = await tryTx([syncIx(b)], []); const c1 = await cfgOf(b);
    const ta = v6c.parseTicket((await acct(qa.tk!.kp.publicKey))!)!;
    let sw0 = "-";
    if (mode === "control") sw0 = code(await tryTx([sweepIx(b, stray.publicKey)], []));
    await waitSlot(c1.extSlot + F6.WD + F6.XW + 2n);
    const preA = await tokBal(Alice.usdc), preM = await tokBal(Mallory.usdc);
    const ca = await tryTx([claimIx(b, qa.tk!.kp.publicKey, Alice)], []);
    const sw = await tryTx([sweepIx(b, stray.publicKey)], []);
    const cm = await tryTx([claimIx(b, qm.tk!.kp.publicKey, Mallory)], []);
    const pA = (await tokBal(Alice.usdc)) - preA, pM = (await tokBal(Mallory.usdc)) - preM;
    const xa = ta.state === 1 ? ta.pvShares : v6c.model.mat(ta.shares, c0.grpS.sh, c0.grpS.pv);
    const strayLeft = await tokBal(stray.publicKey);
    res[mode] = { launch: code(l), sync: code(s), ext: c1.extActive, pay, pend, xa, fairA: (pay * xa) / pend, sweepEarly: sw0, claimA: code(ca), sweepLate: code(sw), claimM: code(cm), pA, pM, strayLeft };
    out[`SA2.X2.${mode}`] = J(res[mode]); console.log(`SA2.X2 ${mode}: ${out[`SA2.X2.${mode}`]}`);
  }
  const c = res.control, a = res.attack;
  check("SA2.X2a.control-swept-in-window-pays-pro-rata", abs(c.pA - c.fairA) <= 2n && c.strayLeft === 0n, out["SA2.X2.control"]);
  check("SA2.X2b.attack-no-theft-by-claim-order", a.pM <= (a.pay - a.fairA) + 2n, out["SA2.X2.attack"]);
  check("SA2.X2c.attack-hidden-stray-cash-still-reaches-holders", abs(a.pA - a.fairA) <= 2n, out["SA2.X2.attack"]);
}

// ---------------------------------------------------------------- SA2.PJ: partial junior launch, pro-rata and neutral
async function rowPJ() {
  const b = await makeBed6(); const hs = await holders(b, ["Carol", "Alice", "Mallory"]); const [Carol, Alice, Mallory] = hs;
  await dep(b, Alice, Class.junior, D(100)); await dep(b, Mallory, Class.junior, D(300)); await dep(b, Carol, Class.senior, D(1600));
  const qa = await newTicket(b, Alice, Class.junior, D(60));
  const qm = await newTicket(b, Mallory, Class.junior, D(170));
  const w = await world6(b, hs); await F6.moveCap(b, -(w.cap * 2n) / 100n); await tryTx([syncIx(b)], []); // a 2% loss: the group no longer fits whole
  const w0 = await world6(b, hs);
  await waitNextSlot(); const l = await launch(b); const c0 = await cfgOf(b);
  const early = await tryTx([completeIx(b, qa.tk!.kp.publicKey, Alice, Class.junior, true)], [Alice.kp]);
  const mm = await tryTx([materializeIx(b, qm.tk!.kp.publicKey, Mallory)], []);
  const ma = await tryTx([materializeIx(b, qa.tk!.kp.publicKey, Alice)], []);
  const w1 = await world6(b, hs); const c1 = await cfgOf(b);
  const tA = v6c.parseTicket((await acct(qa.tk!.kp.publicKey))!), tM = v6c.parseTicket((await acct(qm.tk!.kp.publicKey))!);
  const fillA = tA ? D(60) - 0n : 0n; void fillA;
  const dA = w1.vals.get("Alice")! - w0.vals.get("Alice")!, dM = w1.vals.get("Mallory")! - w0.vals.get("Mallory")!, dC = w1.vals.get("Carol")! - w0.vals.get("Carol")!;
  const unit = (w0.Sj === 0n ? 0n : (w0.nav - mn(w0.nav, w0.C)) / w0.Sj + 1n) + (w0.T === 0n ? 0n : w0.cap / w0.T + 1n);
  const tol = 3n * unit * MU;
  out["SA2.PJ"] = J({ launch: code(l), fill: c0.grpJFill, grpSh: c0.grpJ.sh, grpPv: c0.grpJ.pv, jBack0: c0.jBack, jBack1: c1.jBack, completeBeforeMat: code(early), matM: code(mm), matA: code(ma),
    alice: tA ? { x: tA.pvShares, v: tA.claim } : "closed", mallory: tM ? { x: tM.pvShares, v: tM.claim } : "closed", dA: fmt(dA), dM: fmt(dM), dC: fmt(dC), tol: fmt(tol) });
  console.log(`SA2.PJ: ${out["SA2.PJ"]}`);
  const ratioOk = tA && tM ? abs(tA.pvShares * 170n - tM.pvShares * 60n) <= 170n + 60n : false;
  check("SA2.PJ.partial-launch-pro-rata-and-neutral", l.landed && c0.grpJFill > 0n && c0.grpJFill < c0.grpJ.sh && ratioOk && dA >= -tol && dC >= -tol && c1.jBack === 0n, out["SA2.PJ"]);
}

// ---------------------------------------------------------------- SA2.CB: 1115 while the queue forfeits, strangers in parts
async function rowCB() {
  const b = await makeBed6(); const hs = await holders(b, ["Carol", "Bob", "Alice"]); const [Carol, Bob, Alice] = hs;
  await dep(b, Bob, Class.junior, D(400)); await dep(b, Carol, Class.senior, D(800)); await dep(b, Alice, Class.senior, D(300));
  const qa = await newTicket(b, Alice, Class.senior, await tokBal(Alice.tok[Class.senior]));
  await waitNextSlot(); const l = await launch(b); const c0 = await cfgOf(b); const r0 = await rec(b);
  const w = await world6(b, hs); await F6.moveCap(b, (w.cap * 5n) / 100n); await tryTx([syncIx(b)], []);
  await waitSlot(c0.batchUnlock + F6.XW + 2n);
  const cl1 = await tryTx([closeIx(b)], []);
  const pre = await tokBal(Alice.usdc);
  const p1 = await tryTx([completeIx(b, qa.tk!.kp.publicKey, Alice, Class.senior, false, r0.pend / 3n)], []);
  const p2 = await tryTx([completeIx(b, qa.tk!.kp.publicKey, Alice, Class.senior, false, r0.pend / 3n)], []);
  const p3 = await tryTx([completeIx(b, qa.tk!.kp.publicKey, Alice, Class.senior, false)], []);
  const paid = (await tokBal(Alice.usdc)) - pre;
  const cl2 = await tryTx([closeIx(b)], []);
  out["SA2.CB"] = J({ launch: code(l), pend: r0.pend, exitCap: r0.ecap, closeForfeit: code(cl1), part1: code(p1), part2: code(p2), rest: code(p3), paid, closeAfter: code(cl2) });
  console.log(`SA2.CB: ${out["SA2.CB"]}`);
  check("SA2.CB.forfeit-close-refused-then-paid-at-cap-in-parts", cl1.code === "1115" && p1.landed && p2.landed && p3.landed && paid >= r0.ecap - 2n && paid <= r0.ecap && cl2.landed, out["SA2.CB"]);
}

// ---------------------------------------------------------------- SA2.P: per-op neutrality oracle
async function rowP(seed: number, nOps: number) {
  const r = rng(seed);
  const b = await makeBed6(); const hs = await holders(b, ["Carol", "Alice", "Bob", "Mallory"]); const [Carol, Alice, Bob, Mallory] = hs;
  await dep(b, Bob, Class.junior, D(300)); await dep(b, Alice, Class.junior, D(200)); await dep(b, Carol, Class.senior, D(1500)); await dep(b, Mallory, Class.junior, D(200)); await dep(b, Mallory, Class.senior, D(300));
  await newTicket(b, Alice, Class.junior, (await tokBal(Alice.tok[Class.junior])) / 4n);
  const honest = ["Alice", "Bob", "Carol"]; const ops: string[] = []; let worst = 0n, worstOp = "", bad = 0;
  for (let i = 0; i < nOps; i++) {
    if (i === 3) { const w = await world6(b, hs); await F6.moveCap(b, (w.cap * 3n) / 100n); await tryTx([syncIx(b)], []); ops.push("MOVE+3%"); }
    if (i === 6) { const w = await world6(b, hs); await F6.moveCap(b, -(w.cap * 4n) / 100n); await tryTx([syncIx(b)], []); ops.push("MOVE-4%"); }
    if (i === 5) { const q = await newTicket(b, Carol, Class.senior, (await tokBal(Carol.tok[Class.senior])) / 5n); ops.push(`honestReqS:${code(q)}`); }
    const w0 = await world6(b, hs);
    const k = r.int(0, 8), frac = BigInt(r.int(1, 9)), amt = r.int(5, 120);
    let nm = "", x: any = { landed: false, code: "skip" };
    if (k === 0) { nm = `depS${amt}`; x = await dep(b, Mallory, Class.senior, D(amt)); }
    else if (k === 1) { nm = `depJ${amt}`; x = await dep(b, Mallory, Class.junior, D(amt)); }
    else if (k === 2 || k === 3) { const cls = k === 2 ? 0 : 1; const bal = await tokBal(Mallory.tok[cls]); nm = `req${cls ? "J" : "S"}${frac}/10`; if (bal > 10n) x = await newTicket(b, Mallory, cls, (bal * frac) / 10n); }
    else if (k === 4) { nm = "cancel"; const t = Mallory.tickets.find((y) => y.open); if (t) { await waitNextSlot(); x = await tryTx([cancelIx(b, t.kp.publicKey, Mallory, t.cls)], [Mallory.kp]); if (x.landed) t.open = false; } }
    else if (k === 5) { nm = "materializeAll"; for (const h of hs) for (const t of h.tickets.filter((y) => y.open)) { const y = await tryTx([materializeIx(b, t.kp.publicKey, h)], []); if (y.landed) x = y; } }
    else if (k === 6) { nm = "launch"; await waitNextSlot(); x = await launch(b); }
    else if (k === 7) {
      nm = "completeAll+close"; const c = await cfgOf(b);
      if (c.batchActive === 1n) {
        await waitSlot(c.batchUnlock + 1n);
        const w0b = await world6(b, hs); // waiting is not Mallory's op; re-base
        for (const n of honest) w0.vals.set(n, w0b.vals.get(n)!);
        for (const h of hs) for (const t of h.tickets.filter((y) => y.open)) { await tryTx([materializeIx(b, t.kp.publicKey, h)], []); const y = await tryTx([completeIx(b, t.kp.publicKey, h, t.cls, false)], []); if (y.landed) x = y; }
        const z = await tryTx([closeIx(b)], []); nm += `(close ${code(z)})`;
      }
    } else { nm = "sync"; x = await tryTx([syncIx(b)], []); }
    const w1 = await world6(b, hs);
    const unit = mn(w0.nav, w0.C) / (w0.S === 0n ? 1n : w0.S) + (w0.nav - mn(w0.nav, w0.C)) / (w0.Sj === 0n ? 1n : w0.Sj) + (w0.T === 0n ? 0n : w0.cap / w0.T) + 3n;
    const tol = 2n * unit * MU;
    for (const n of honest) { const d = w1.vals.get(n)! - w0.vals.get(n)!; if (-d > worst) { worst = -d; worstOp = `${nm}:${n}`; } if (d < -tol) bad++; }
    ops.push(`${nm}:${code(x)}`);
  }
  out[`SA2.P${seed}`] = `ops [${ops.join(", ")}]; worst honest drop ${fmt(worst)} at ${worstOp}; violations ${bad}`;
  console.log(`SA2.P${seed}: ${out[`SA2.P${seed}`]}`);
  check(`SA2.P${seed}.no-stranger-op-lowers-an-honest-value`, bad === 0, out[`SA2.P${seed}`]);
}

async function main() {
  console.log(`self-attack round 2 rows, tranche v6c`);
  await F5.ensurePins();
  const steps: [string, () => Promise<void>][] = [["D1", rowD1], ["D2", rowD2], ["J1r", rowJ1r], ["X2", rowX2], ["PJ", rowPJ], ["CB", rowCB], ["P21", () => rowP(21, 12)], ["P22", () => rowP(22, 12)]];
  const only = process.env.ONLY ? new RegExp(process.env.ONLY) : null;
  for (const [n, f] of steps) { if (only && !only.test(n)) continue; try { await f(); } catch (e: any) { check(`SA2.${n}.row-ran`, false, `exception ${e?.message ?? e}`); } }
}
main().then(() => {
  const bad = rows.filter((r) => !r.ok);
  fs.writeFileSync(process.env.OUT_JSON ?? "/tmp/tranche-sa2.json", J({ rows, out, failed: bad.length }));
  console.log(`\nself-attack-2: ${rows.length - bad.length} ok, ${bad.length} failed`);
  process.exit(bad.length ? 1 : 0);
}).catch((e) => { console.error("FATAL", e); process.exit(2); });
