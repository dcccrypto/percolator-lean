/**
 * Self-attack rows (fresh adversary) on the v6 EarnTranche ELF. Each row is phrased as the SAFE expectation, so a FAIL
 * row = the attack worked (BROKE). Rows:
 *  SA.J1  A6/A1 junior squat: Mallory escrows junior shares up to the cover limit, then a senior deposit (his own) makes
 *         the whole junior group fail cover at the launch; the group is skipped every window and Alice (honest junior)
 *         cannot even request. Control: same deposits, Mallory does not escrow -> Alice's exit lands and launches.
 *  SA.X1  A3/A4 settled-batch claim race (upstream Op 9 fixture, as the r5 V6.OP9 row): the settle pays a stray
 *         PDA-owned account; after the sweep deadline Mallory claims Alice's ticket first (0 credited -> 0 paid, closed),
 *         then sweeps and claims his own ticket last.
 *  SA.M1  A5 materialisation order: Mallory orders Materialize so a small ticket rounds to 0 PV shares and is closed.
 *  SA.P*  PROP: control vs attack beds; honest Alice (junior, exits 1/4) and Carol (senior) follow one script, the same
 *         market moves and launches at the same points; in the attack bed Mallory interleaves random permissionless ops
 *         (deposit, request, cancel, materialize, sync). Alice's / Carol's value change must match within N.
 */
import fs from "node:fs";
import { Keypair, SystemProgram } from "@solana/web3.js";
import { createInitializeAccount3Instruction, TOKEN_PROGRAM_ID } from "@solana/spl-token";
import { conn, funder, MINT, rows, check, tokBal, mkUser, shareAta, acct, patchAccount, say } from "./lib.js";
import * as F5 from "./flat.js";
import * as F6 from "./flat6.js";
import * as v6c from "../client/tranche.js";
import type { H, Tk } from "./flat.js";

const { D, MU, fmt, tryTx, rent, rng } = F5;
const { makeBed6, dep, newTicket, launch, cfgOf, world6, materializeIx, claimIx, sweepIx, cancelIx, syncIx, waitSlot } = F6;
const Class = { senior: 0, junior: 1 };
const code = (x: { landed: boolean; code: string }) => (x.landed ? "landed" : x.code);
const out: Record<string, string> = {};
async function waitNextSlot() { const s = await conn.getSlot("confirmed"); for (let i = 0; i < 100 && (await conn.getSlot("confirmed")) <= s; i++) await new Promise((r) => setTimeout(r, 100)); }
async function holders(b: any, names: string[], usdc = 5000) {
  const hs: H[] = [];
  for (const name of names) { const u = await mkUser(D(usdc)); hs.push({ name, kp: u.kp, usdc: u.usdc, tok: [await shareAta(u.kp, b.sMint), await shareAta(u.kp, b.jMint)], tickets: [] }); }
  return hs;
}
async function market(b: any, hs: H[], pct: number) {
  const w = await world6(b, hs); const g = (w.cap * BigInt(Math.round(pct * 100))) / 10_000n;
  await F6.moveCap(b, g); const x = await tryTx([syncIx(b)], []); if (!x.landed) say(`sync after move: ${x.code}`); return g;
}
const abs = (x: bigint) => (x < 0n ? -x : x);

// ---------------------------------------------------------------- SA.J1: junior squat locks other juniors' exits
async function rowJ1() {
  const res: Record<string, any> = {};
  for (const mode of ["control", "attack"]) {
    const attack = mode === "attack";
    const b = await makeBed6(); const hs = await holders(b, ["Carol", "Alice", "Mallory"]); const [Carol, Alice, Mallory] = hs;
    await dep(b, Alice, Class.junior, D(100)); await dep(b, Mallory, Class.junior, D(300)); await dep(b, Carol, Class.senior, D(1600));
    // NAV 2000, C 1600, Vj 400, cover 10% -> need 160, junior exit capacity 240
    let mq: any = null;
    if (attack) { const ms = await tokBal(Mallory.tok[Class.junior]); mq = await newTicket(b, Mallory, Class.junior, (ms * 230n) / 300n); }
    // Mallory's senior deposit: C 1750, need 175; the cover holds now (Vj 400), not after a 230 junior exit
    const sd = await dep(b, Mallory, Class.senior, D(150));
    const w0 = await world6(b, hs);
    await waitNextSlot();
    const l1 = await launch(b); const c1 = await cfgOf(b);
    await waitNextSlot();
    const ab = await tokBal(Alice.tok[Class.junior]);
    const qa = await newTicket(b, Alice, Class.junior, ab / 2n);
    const qa1 = qa.landed ? null : await newTicket(b, Alice, Class.junior, 1n);
    await waitNextSlot();
    const l2 = await launch(b); const c2 = await cfgOf(b);
    await market(b, hs, 5);
    const w1 = await world6(b, hs);
    res[mode] = { mq: mq ? code(mq) : "-", sd: code(sd), l1: code(l1), skip1: c1.jSkipSeq, pendJ1: c1.pendJ, qa: code(qa), qa1: qa1 ? code(qa1) : "-", l2: code(l2), pendJ2: c2.pendJ, tkt2: c2.tktPv,
      dM: w1.vals.get("Mallory")! - w0.vals.get("Mallory")!, dA: w1.vals.get("Alice")! - w0.vals.get("Alice")! };
    out[`SA.J1.${mode}`] = JSON.stringify(res[mode], (_, v) => (typeof v === "bigint" ? v.toString() : v));
    console.log(`SA.J1 ${mode}: ${out[`SA.J1.${mode}`]}`);
  }
  const a = res.attack, c = res.control;
  check("SA.J1a.control-alice-junior-exit-lands", c.qa === "landed" && c.l2 === "landed" && c.tkt2 > 0n, `control: Alice request ${c.qa}; launch ${c.l2} tktPv ${c.tkt2}`);
  check("SA.J1b.attack-alice-can-still-request-her-exit", a.qa === "landed" || a.qa1 === "landed",
    `attack: Mallory escrow ${a.mq}, Mallory senior dep ${a.sd}; launch1 ${a.l1} jSkipSeq ${a.skip1} pendJ ${a.pendJ1}; Alice request half ${a.qa}, 1 share ${a.qa1}; launch2 ${a.l2} pendJ ${a.pendJ2} tktPv ${a.tkt2}`);
  check("SA.J1c.squatter-pays-for-the-escrow", abs((a.dM as bigint) - (c.dM as bigint)) > 2n * MU || a.mq !== "landed",
    `Mallory dV over a +5% move: attack (escrowed) ${fmt(a.dM)} vs control (held) ${fmt(c.dM)}: the escrow keeps full junior exposure`);
}

// ---------------------------------------------------------------- SA.X1: claim race after a late sweep (Op 9 fixture)
async function rowX1() {
  const b = await makeBed6(); const hs = await holders(b, ["Carol", "Bob", "Alice", "Mallory"]); const [Carol, Bob, Alice, Mallory] = hs;
  await dep(b, Bob, Class.junior, D(400)); await dep(b, Carol, Class.senior, D(800)); await dep(b, Alice, Class.senior, D(600)); await dep(b, Mallory, Class.senior, D(200));
  const qa = await newTicket(b, Alice, Class.senior, await tokBal(Alice.tok[Class.senior]));
  const qm = await newTicket(b, Mallory, Class.senior, await tokBal(Mallory.tok[Class.senior]));
  await waitNextSlot(); const l = await launch(b);
  const c0 = await cfgOf(b);
  await waitSlot(c0.batchUnlock + 1n);
  const rb = (await acct(b.receipt))!; const pend = rb.readBigUInt64LE(88), ecap = rb.readBigUInt64LE(120);
  const w = await world6(b, hs); const live = (pend * w.cap) / w.T, pay = live < ecap ? live : ecap;
  const stray = Keypair.generate();
  await tryTx([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: stray.publicKey, lamports: await rent(165), space: 165, programId: TOKEN_PROGRAM_ID }),
    createInitializeAccount3Instruction(stray.publicKey, MINT, b.pda)], [stray]);
  await patchAccount(b.receipt, (x) => { x.writeBigUInt64LE(x.readBigUInt64LE(72) - pend, 72); x.writeBigUInt64LE(0n, 88); x.writeBigUInt64LE(0n, 120); });
  await patchAccount(b.vault, (x) => { x.writeBigUInt64LE(x.readBigUInt64LE(152) - pend, 152); const tp = x.readBigUInt64LE(296); x.writeBigUInt64LE(tp >= pend ? tp - pend : 0n, 296); });
  await F6.moveCap(b, -pay);
  await patchAccount(stray.publicKey, (x) => { x.writeBigUInt64LE(x.readBigUInt64LE(64) + pay, 64); });
  const s = await tryTx([syncIx(b)], []); const c1 = await cfgOf(b);
  const ta = v6c.parseTicket((await acct(qa.tk!.kp.publicKey))!)!; const tm = v6c.parseTicket((await acct(qm.tk!.kp.publicKey))!)!;
  // nobody sweeps for withdrawDelay slots; then Mallory claims Alice's ticket (permissionless), sweeps, claims his own
  await waitSlot(c1.extSlot + F6.WD + 2n);
  const preA = await tokBal(Alice.usdc), preM = await tokBal(Mallory.usdc);
  const ca = await tryTx([claimIx(b, qa.tk!.kp.publicKey, Alice)], []);
  const sw = await tryTx([sweepIx(b, stray.publicKey)], []);
  const cm = await tryTx([claimIx(b, qm.tk!.kp.publicKey, Mallory)], []);
  const pA = (await tokBal(Alice.usdc)) - preA, pM = (await tokBal(Mallory.usdc)) - preM;
  // fair: pro rata to the materialised PV shares (Alice ~3/4)
  const c2 = await cfgOf(b);
  const xa = ta.state === 1 ? ta.pvShares : v6c.model.mat(ta.shares, c0.grpS.sh, c0.grpS.pv);
  const fairA = (pay * xa) / pend;
  out["SA.X1"] = `launch ${code(l)} sync ${code(s)} ext ${c1.extActive} extSlot ${c1.extSlot} cap ${c1.extCap}; pay ${pay} pend ${pend} xA ${xa}; claimAlice ${code(ca)} sweep ${code(sw)} claimMallory ${code(cm)}; paid Alice ${pA} (fair ${fairA}) Mallory ${pM}; ext after ${c2.extActive}`;
  console.log(`SA.X1: ${out["SA.X1"]}`);
  check("SA.X1.settled-claim-order-cannot-shift-cash", l.landed && s.landed && abs(pA - fairA) <= 2n, out["SA.X1"]);
  void tm;
}

// ---------------------------------------------------------------- SA.M1: materialise order / dust
async function rowM1() {
  const b = await makeBed6(); const hs = await holders(b, ["Carol", "Bob", "Alice", "Mallory"]); const [Carol, Bob, Alice, Mallory] = hs;
  await dep(b, Bob, Class.junior, D(400)); await dep(b, Carol, Class.senior, D(800)); await dep(b, Alice, Class.senior, D(10)); await dep(b, Mallory, Class.senior, D(500));
  await F6.moveCap(b, D(37)); await tryTx([syncIx(b)], []); // make the class / PV share prices non-integral
  const qa = await newTicket(b, Alice, Class.senior, 1n);
  const qm = await newTicket(b, Mallory, Class.senior, await tokBal(Mallory.tok[Class.senior]));
  const w0 = await world6(b, hs);
  await waitNextSlot(); const l = await launch(b); const c0 = await cfgOf(b);
  const m1 = await tryTx([materializeIx(b, qa.tk!.kp.publicKey, Alice)], []);
  const ta = await acct(qa.tk!.kp.publicKey); const tA = ta && ta.length ? v6c.parseTicket(ta) : null;
  const m2 = await tryTx([materializeIx(b, qm.tk!.kp.publicKey, Mallory)], []);
  const w1 = await world6(b, hs);
  const dA = w1.vals.get("Alice")! - w0.vals.get("Alice")!;
  out["SA.M1"] = `launch ${code(l)} grpS ${c0.grpS.sh}/${c0.grpS.pv}/${c0.grpS.val}; mat Alice ${code(m1)} -> ${tA ? `x ${tA.pvShares} v ${tA.claim}` : "closed"}; mat Mallory ${code(m2)}; Alice dV ${fmt(dA)}; ${F6.deltas(w0, w1, hs)}`;
  console.log(`SA.M1: ${out["SA.M1"]}`);
  check("SA.M1.materialise-order-loses-at-most-one-pv-share", dA >= -(w1.T === 0n ? 0n : (w1.cap * MU) / w1.T + 2n * MU), out["SA.M1"]);
}

// ---------------------------------------------------------------- SA.P: stranger-op differential property
async function rowP(seed: number, nOps: number) {
  const res: Record<string, Map<string, bigint>> = {}; let log = "";
  let maxUnit = 0n;
  for (const mode of ["control", "attack"]) {
    const attack = mode === "attack"; const r = rng(seed);
    const b = await makeBed6(); const hs = await holders(b, ["Carol", "Alice", "Bob", "Mallory"]); const [Carol, Alice, Bob, Mallory] = hs;
    await dep(b, Bob, Class.junior, D(300)); await dep(b, Alice, Class.junior, D(200)); await dep(b, Carol, Class.senior, D(1500)); await dep(b, Mallory, Class.junior, D(200)); await dep(b, Mallory, Class.senior, D(300));
    const w0 = await world6(b, hs);
    const qa = await newTicket(b, Alice, Class.junior, (await tokBal(Alice.tok[Class.junior])) / 4n);
    const mt: Tk[] = []; const ops: string[] = [];
    const moves = [3, -4];
    for (let i = 0; i < nOps; i++) {
      const k = r.int(0, 5), frac = BigInt(r.int(1, 9)), amt = r.int(5, 120);
      if (attack) {
        let x: any = { landed: false, code: "skip" }, nm = "";
        if (k === 0) { nm = `depS ${amt}`; x = await dep(b, Mallory, Class.senior, D(amt)); }
        else if (k === 1) { nm = `depJ ${amt}`; x = await dep(b, Mallory, Class.junior, D(amt)); }
        else if (k === 2 || k === 3) { const cls = k === 2 ? Class.senior : Class.junior; const bal = await tokBal(Mallory.tok[cls]); nm = `req${cls ? "J" : "S"} ${frac}/10`;
          if (bal > 10n) { const q = await newTicket(b, Mallory, cls, (bal * frac) / 10n); x = q; if (q.tk) mt.push(q.tk); } }
        else if (k === 4) { const t = mt.find((y) => y.open); nm = "cancel"; if (t) { await waitNextSlot(); x = await tryTx([cancelIx(b, t.kp.publicKey, Mallory, t.cls)], [Mallory.kp]); if (x.landed) t.open = false; } }
        else { nm = "materialize+sync"; for (const h of hs) for (const t of h.tickets.filter((y) => y.open)) await tryTx([materializeIx(b, t.kp.publicKey, h)], []); x = await tryTx([syncIx(b)], []); }
        ops.push(`${nm}:${code(x)}`);
      }
      if (i === 1 || i === 3) await market(b, hs, moves[i === 1 ? 0 : 1]);
      if (i === 2) { await waitNextSlot(); const l = await launch(b); ops.push(`LAUNCH:${code(l)}`); }
    }
    await waitNextSlot(); const lf = await launch(b); ops.push(`LAUNCH:${code(lf)}`);
    const w1 = await world6(b, hs);
    const unit = (v: bigint, s: bigint) => (s === 0n ? 0n : v / s + 1n);
    const u = F5.mx(unit(F5.mn(w1.nav, w1.C), w1.S), unit(w1.nav - F5.mn(w1.nav, w1.C), w1.Sj), w1.T === 0n ? 0n : w1.cap / w1.T + 1n); if (u > maxUnit) maxUnit = u;
    res[mode] = new Map(["Alice", "Carol", "Bob"].map((n) => [n, w1.vals.get(n)! - w0.vals.get(n)!]));
    const ta = await acct(qa.tk!.kp.publicKey); const tA = ta && ta.length ? v6c.parseTicket(ta) : null; const cf = await cfgOf(b);
    const st = tA ? (v6c.isLaunched(cf, tA) ? "launched" : "escrowed") : "closed";
    log += `${mode}: Alice ticket ${st}; ops [${ops.join(", ")}]; dV ${["Alice", "Carol", "Bob"].map((n) => `${n} ${fmt(res[mode].get(n)!)}`).join(" ")} | `;
  }
  // N: 2 atoms + one class-price unit per stranger op that can round (each Mallory deposit / launch floors once per class)
  const tol = 2n * MU + BigInt(nOps + 2) * maxUnit * MU;
  const diffs = ["Alice", "Carol", "Bob"].map((n) => ({ n, d: res.attack.get(n)! - res.control.get(n)! }));
  out[`SA.P${seed}`] = log + `diffs ${diffs.map((x) => `${x.n} ${fmt(x.d)}`).join(" ")} tol ${fmt(tol)}`;
  console.log(`SA.P${seed}: ${out[`SA.P${seed}`]}`);
  check(`SA.P${seed}.honest-values-independent-of-stranger-ops`, diffs.every((x) => abs(x.d) <= tol), out[`SA.P${seed}`]);
}

async function main() {
  console.log(`self-attack rows, tranche v6`);
  await F5.ensurePins();
  const steps: [string, () => Promise<void>][] = [["J1", rowJ1], ["X1", rowX1], ["M1", rowM1], ["P11", () => rowP(11, 6)], ["P12", () => rowP(12, 6)], ["P13", () => rowP(13, 6)]];
  for (const [n, f] of steps) { try { await f(); } catch (e: any) { check(`SA.${n}.row-ran`, false, `exception ${e?.message ?? e}`); } }
}
main().then(() => {
  const bad = rows.filter((r) => !r.ok);
  fs.writeFileSync(process.env.OUT_JSON ?? "/tmp/tranche-sa.json", JSON.stringify({ rows, out, failed: bad.length }, (_, v) => (typeof v === "bigint" ? v.toString() : v), 1));
  console.log(`\nself-attack: ${rows.length - bad.length} ok, ${bad.length} failed`);
  process.exit(bad.length ? 1 : 0);
}).catch((e) => { console.error("FATAL", e); process.exit(2); });
