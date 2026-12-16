/**
 * Council lean-earn-r5 rows (v6 fix lane lean-earn-fix5). ONE scenario code path, two ABIs: ELF_V=5 drives the reviewed
 * ELF f2bd50d2 with the v5 client (fail-first: these rows must be RED there), ELF_V=6 drives the v6 ELF (GREEN).
 * Every economic row compares two identical beds, CONTROL and ATTACK, and requires EQUALITY of the other holders' value
 * changes (within 2 atoms + one class-price unit of rounding): the safe behaviour is that a holder's value does not
 * depend on another holder's request / cancel / deposit timing.
 *  TL1  junior Alice: request -> 10% loss -> cancel (r5 veto attack); Bob (junior) and Carol (senior) vs control.
 *  TG1  senior Alice: request -> 10% gain -> cancel (r5 veto attack); Bob (junior) vs control.
 *  X6a  a senior group launched while impaired moves no value (launch at min(NAV, claim), r4 K).
 *  PD1  an owner partial may not leave a 1-share dust ticket (1016); PD2 a 2-share rest lands.
 *  ID1  identity: closed ticket replay / close-and-re-create in one tx refused; re-created later = new unlaunched ticket.
 *  TA1  create + request + cancel in ONE transaction is refused and leaves Alice's shares unchanged.
 *  O3a  junior Alice requests, 10% loss, then the scheduled launch: Carol (senior) and Bob (junior) vs control where
 *       Alice requested only after the loss (r5 O3: a pending exit must share a loss that lands before its launch).
 *  D3b  the same with an outside PV LP (aEff > amount): the depositor is minted on what she paid (aPay = min).
 *  D3a  with a PV withdraw delay: Dan's senior exit is launched, PV gains 10% (the batch forfeit), Eve deposits junior
 *       mid-batch, Dan's ticket is paid: Bob (incumbent junior) and Carol vs control without Eve (r5 #3: Eve takes none
 *       of the forfeit).
 * v6-only rows (ELF_V=6; the v5 ABI has no such instruction or state) are prefixed V6.
 */
import fs from "node:fs";
import { Keypair, PublicKey, SystemProgram } from "@solana/web3.js";
import { AuthorityType, createInitializeAccount3Instruction, createInitializeMintInstruction, createSetAuthorityInstruction, MINT_SIZE, TOKEN_PROGRAM_ID } from "@solana/spl-token";
import { PV_RECEIPT_SIZE, pvDeposit } from "../../../work/percolator-cli-local/src/lean/index.js";
import { conn, funder, TP, MINT, P, DEX, VA, rows, check, tokBal, mkUser, shareAta, acct, patchAccount, say } from "./lib.js";
import * as F5 from "./flat.js";
import * as F6 from "./flat6.js";
import * as v5c from "../client/tranche-v5.js";
import * as v6c from "../client/tranche.js";
import type { H, Tk } from "./flat.js";

const ELF = Number(process.env.ELF_V ?? "6"), V6 = ELF >= 6;
/** ONLY=<regex>: run only the blocks whose tag matches (mutant runs); unset = every block */
const want = (tag: string) => !process.env.ONLY || new RegExp(`^(${process.env.ONLY})$`).test(tag);
const { D, MU, fmt, tryTx, rent } = F5;
const Class = { senior: 0, junior: 1 };
const A2 = 2n * MU;

// ---------------------------------------------------------------- one adapter per ABI
interface Ad {
  bed(o?: { pvd?: bigint }): Promise<any>;
  dep(b: any, h: H, cls: number, amt: number): Promise<void>;
  req(b: any, h: H, cls: number, shares: bigint): Promise<{ landed: boolean; code: string; tk: Tk | null }>;
  cancel(b: any, h: H, t: Tk): Promise<{ landed: boolean; code: string }>;
  launch(b: any): Promise<{ landed: boolean; code: string }>;
  complete(b: any, h: H, t: Tk, ownerSigns: boolean): Promise<{ landed: boolean; code: string }>;
  vals(b: any, hs: H[]): Promise<Map<string, bigint>>;
  price(b: any, hs: H[]): Promise<bigint>;
  unlock(b: any): Promise<bigint>;
}
const ad5: Ad = {
  bed: (o) => F5.makeBed(o ?? {}),
  async dep(b, h, cls, amt) { const t = await tryTx(F5.depositIxs(b, h, cls, D(amt)), b.first ? [h.kp, b.receiptKp] : [h.kp]); if (!t.landed) throw new Error(`deposit ${h.name} ${t.code}`); b.first = false; },
  async req(b, h, cls, shares) {
    const kp = Keypair.generate();
    const t = await tryTx([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await rent(v5c.TICKET_SIZE), space: v5c.TICKET_SIZE, programId: TP }),
      F5.requestIx(b, h, kp.publicKey, cls, shares)], [h.kp, kp]);
    if (!t.landed) return { ...t, tk: null }; const tk: Tk = { kp, cls, open: true }; h.tickets.push(tk); return { ...t, tk };
  },
  async cancel(b, h, t) { const x = await tryTx([F5.cancelIx(b, t.kp.publicKey, h, t.cls)], [h.kp]); if (x.landed) t.open = false; return x; },
  async launch(b) { await F5.waitWindow(b); return tryTx([F5.launchIx(b)], []); },
  async complete(b, h, t, os) { return tryTx([F5.completeIx(b, t.kp.publicKey, h, t.cls, os)], os ? [h.kp] : []); },
  async vals(b, hs) { return (await F5.world(b, hs)).vals; },
  async price(b, hs) { const w = await F5.world(b, hs); return F5.mx(w.sPrice, w.jPrice, w.pvPrice) + 1n; },
  async unlock(b) { return v5c.parseCfg((await acct(b.cfg))!).batchUnlock; },
};
const ad6: Ad = {
  bed: (o) => F6.makeBed6(o ?? {}),
  async dep(b, h, cls, amt) { const t = await F6.dep(b, h, cls, D(amt)); if (!t.landed) throw new Error(`deposit ${h.name} ${t.code}`); },
  req: (b, h, cls, shares) => F6.newTicket(b, h, cls, shares),
  async cancel(b, h, t) { await waitNextSlot(); const x = await tryTx([F6.cancelIx(b, t.kp.publicKey, h, t.cls)], [h.kp]); if (x.landed) t.open = false; return x; },
  launch: (b) => F6.launch(b),
  async complete(b, h, t, os) { return tryTx([F6.completeIx(b, t.kp.publicKey, h, t.cls, os)], os ? [h.kp] : []); },
  async vals(b, hs) { return (await F6.world6(b, hs)).vals; },
  async price(b, hs) { const w = await F6.world6(b, hs); const p = (v: bigint, s: bigint) => (s === 0n ? 0n : v / s + 1n);
    return F5.mx(p(F5.mn(w.nav, w.C), w.S), p(w.nav - F5.mn(w.nav, w.C), w.Sj), w.T === 0n ? 0n : w.cap / w.T + 1n) + 1n; },
  async unlock(b) { return (await F6.cfgOf(b)).batchUnlock; },
};
const ad = V6 ? ad6 : ad5;
async function waitNextSlot() { const s = await conn.getSlot("confirmed"); for (let i = 0; i < 100 && (await conn.getSlot("confirmed")) <= s; i++) await new Promise((r) => setTimeout(r, 100)); }
async function holders(b: any, names: string[], usdc = 5000) {
  const hs: H[] = [];
  for (const name of names) { const u = await mkUser(D(usdc)); hs.push({ name, kp: u.kp, usdc: u.usdc, tok: [await shareAta(u.kp, b.sMint), await shareAta(u.kp, b.jMint)], tickets: [] }); }
  return hs;
}
const syncTx = (b: any) => tryTx([V6 ? F6.syncIx(b) : F5.syncIx(b)], []);
async function market(b: any, hs: H[], pct: number) {
  const w = V6 ? await F6.world6(b, hs) : await F5.world(b, hs); const g = (w.cap * BigInt(Math.round(pct * 100))) / 10_000n;
  await F5.moveCap(b, g); const x = await syncTx(b); if (!x.landed) say(`sync after move: ${x.code}`); return g;
}
const dv = (a: Map<string, bigint>, b: Map<string, bigint>, n: string) => b.get(n)! - a.get(n)!;
const eq = (x: bigint, y: bigint, tol: bigint) => (x > y ? x - y : y - x) <= tol;
const out: Record<string, string> = {};

/** run `body` in a control and an attack bed and compare the named holders' value changes */
async function pair(id: string, names: string[], watch: string[], setup: (b: any, hs: H[]) => Promise<void>,
  body: (b: any, hs: H[], attack: boolean) => Promise<string>, o: { pvd?: bigint; tolAtoms?: bigint } = {}) {
  const res: Record<string, Map<string, bigint>> = {}; let tol = (o.tolAtoms ?? 2n) * MU;
  for (const mode of ["control", "attack"]) {
    const b = await ad.bed(o); const hs = await holders(b, names);
    await setup(b, hs);
    const v0 = await ad.vals(b, hs); const note = await body(b, hs, mode === "attack"); const v1 = await ad.vals(b, hs);
    res[mode] = new Map(names.map((n) => [n, dv(v0, v1, n)]));
    const p = await ad.price(b, hs); if (p * MU + A2 > tol) tol = p * MU + A2;
    out[`${id}.${mode}`] = `${note}; dV ${names.map((n) => `${n} ${fmt(res[mode].get(n)!)}`).join(" ")}`;
    console.log(`${id} ${mode}: ${out[`${id}.${mode}`]}`);
  }
  const diffs = watch.map((n) => ({ n, d: res.attack.get(n)! - res.control.get(n)! }));
  const ok = diffs.every((x) => eq(x.d, 0n, tol));
  return { ok, detail: diffs.map((x) => `${x.n} control ${fmt(res.control.get(x.n)!)} attack ${fmt(res.attack.get(x.n)!)} (diff ${fmt(x.d)})`).join("; ") + ` tol ${fmt(tol)}` };
}

async function main() {
  console.log(`r5 rows ELF_V ${ELF} tranche ${TP.toBase58()}`);
  await F5.ensurePins();

  // ---------------- TL1: junior toggles out around a 10% loss
  if (want("TL")) {
    const r = await pair("TL", ["Carol", "Bob", "Alice"], ["Bob", "Carol", "Alice"],
      async (b, [Carol, Bob, Alice]) => { await ad.dep(b, Bob, Class.junior, 200); await ad.dep(b, Alice, Class.junior, 200); await ad.dep(b, Carol, Class.senior, 1600); },
      async (b, hs, attack) => {
        const Alice = hs[2]; let tk: Tk | null = null, note = "";
        if (attack) { const q = await ad.req(b, Alice, Class.junior, await tokBal(Alice.tok[Class.junior])); tk = q.tk; note += `request ${q.landed ? "ok" : q.code}`; }
        await market(b, hs, -10);
        if (tk) { const c = await ad.cancel(b, Alice, tk); note += ` cancel ${c.landed ? "ok" : c.code}`; }
        return note || "hold";
      });
    check("TL1.junior-loss-share-independent-of-others-toggle", r.ok, r.detail);
  }
  // ---------------- TG1: senior toggles out around a 10% gain
  if (want("TG")) {
    const r = await pair("TG", ["Carol", "Bob", "Alice"], ["Bob", "Carol", "Alice"],
      async (b, [Carol, Bob, Alice]) => { await ad.dep(b, Bob, Class.junior, 400); await ad.dep(b, Carol, Class.senior, 800); await ad.dep(b, Alice, Class.senior, 800); },
      async (b, hs, attack) => {
        const Alice = hs[2]; let tk: Tk | null = null, note = "";
        if (attack) { const q = await ad.req(b, Alice, Class.senior, await tokBal(Alice.tok[Class.senior])); tk = q.tk; note += `request ${q.landed ? "ok" : q.code}`; }
        await market(b, hs, 10);
        if (tk) { const c = await ad.cancel(b, Alice, tk); note += ` cancel ${c.landed ? "ok" : c.code}`; }
        return note || "hold";
      });
    check("TG1.junior-gain-share-independent-of-senior-toggle", r.ok, r.detail);
  }
  // ---------------- TA1: request + cancel in one transaction
  if (want("TA")) {
    const b = await ad.bed(); const hs = await holders(b, ["Carol", "Bob", "Alice"]); const [Carol, Bob, Alice] = hs;
    await ad.dep(b, Bob, Class.junior, 400); await ad.dep(b, Carol, Class.senior, 800); await ad.dep(b, Alice, Class.senior, 800);
    const tk = Keypair.generate(), sh = await tokBal(Alice.tok[Class.senior]);
    const reqIx = V6 ? F6.requestIx(b, Alice, tk.publicKey, Class.senior, sh) : F5.requestIx(b, Alice, tk.publicKey, Class.senior, sh);
    const canIx = V6 ? F6.cancelIx(b, tk.publicKey, Alice, Class.senior) : F5.cancelIx(b, tk.publicKey, Alice, Class.senior);
    const x = await tryTx([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: tk.publicKey, lamports: await rent(v6c.TICKET_SIZE), space: v6c.TICKET_SIZE, programId: TP }), reqIx, canIx], [Alice.kp, tk]);
    const sh1 = await tokBal(Alice.tok[Class.senior]);
    check("TA1.no-zero-latency-class-exit-and-reentry", !x.landed && sh1 === sh, `create+RequestExit+CancelExit in ONE tx ${x.landed ? "LANDED" : "refused " + x.code}; Alice senior shares ${sh} -> ${sh1}`);
  }
  // ---------------- O3a: a pending junior exit shares a loss that lands before its launch
  if (want("O3")) {
    const r = await pair("O3", ["Carol", "Bob", "Alice"], ["Carol", "Bob"],
      async (b, [Carol, Bob, Alice]) => { await ad.dep(b, Bob, Class.junior, 400); await ad.dep(b, Alice, Class.junior, 400); await ad.dep(b, Carol, Class.senior, 1200); },
      async (b, hs, attack) => {
        const Alice = hs[2]; let note = "";
        const half = (await tokBal(Alice.tok[Class.junior])) / 2n;
        if (attack) { const q = await ad.req(b, Alice, Class.junior, half); note += `request-before-loss ${q.landed ? "ok" : q.code}`; }
        await market(b, hs, -10);
        await waitNextSlot();
        if (!attack) { const q = await ad.req(b, Alice, Class.junior, half); note += `request-after-loss ${q.landed ? "ok" : q.code}`; }
        const l = await ad.launch(b); note += ` launch ${l.landed ? "ok" : l.code}`;
        return note;
      });
    check("O3a.pending-exit-shares-a-loss-before-launch", r.ok, r.detail);
  }
  // ---------------- D3a: a mid-batch depositor takes none of the batch forfeit
  if (want("D3")) {
    const r = await pair("D3", ["Carol", "Bob", "Dan", "Eve"], ["Carol", "Bob"],
      async (b, [Carol, Bob, Dan]) => { await ad.dep(b, Bob, Class.junior, 400); await ad.dep(b, Carol, Class.senior, 800); await ad.dep(b, Dan, Class.senior, 800); },
      async (b, hs, attack) => {
        const [, , Dan, Eve] = hs; let note = "";
        const q = await ad.req(b, Dan, Class.senior, await tokBal(Dan.tok[Class.senior])); note += `Dan request ${q.landed ? "ok" : q.code}`;
        await waitNextSlot();
        const l = await ad.launch(b); note += ` launch ${l.landed ? "ok" : l.code}`;
        await market(b, hs, 10);
        if (attack) { await ad.dep(b, Eve, Class.junior, 300); note += " Eve deposits 300 junior mid-batch"; }
        await F6.waitSlot((await ad.unlock(b)) + 1n);
        const c = await ad.complete(b, Dan, q.tk!, true); note += ` Dan complete ${c.landed ? "ok" : c.code}`;
        return note;
      }, { pvd: 6n, tolAtoms: 20n });
    // N = 20 atoms: PV's deposit floor + the class mint floor + PV's payout floors on a 300 USDC deposit (v5 moved 22.78 USDC)
    check("D3a.mid-batch-depositor-takes-none-of-the-forfeit", r.ok, r.detail);
    // D3b (v6, aPay = min(aEff, amount)): with an OUTSIDE PercolatorVault LP (Olga) sharing the forfeit, a mid-batch deposit
    // adds more anticipated class NAV than it pays (aEff > amount). The depositor is minted on what she paid, never more;
    // the incumbents keep the rest (none of them falls).
    if (V6) {
      const b = await F6.makeBed6({ pvd: 6n }); const hs = await holders(b, ["Carol", "Bob", "Dan", "Eve", "Olga"]); const [Carol, Bob, Dan, Eve, Olga] = hs;
      await ad.dep(b, Bob, Class.junior, 400); await ad.dep(b, Carol, Class.senior, 800); await ad.dep(b, Dan, Class.senior, 800);
      const oR = Keypair.generate();
      const od = await tryTx([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: oR.publicKey, lamports: await rent(PV_RECEIPT_SIZE), space: PV_RECEIPT_SIZE, programId: b.pvProg }),
        pvDeposit(b.pvProg, VA, { vault: b.vault, receipt: oR.publicKey, owner: Olga.kp.publicKey, vaultPortfolio: b.pfl, percolatorProgram: P, openLegMarkets: [] as PublicKey[], sourceToken: Olga.usdc, amount: D(2000), receiptSigner: true })],
        [Olga.kp, oR]);
      const q = await ad.req(b, Dan, Class.senior, await tokBal(Dan.tok[Class.senior]));
      await waitNextSlot();
      const l = await ad.launch(b);
      await market(b, hs, 10);
      const w0 = await F6.world6(b, hs);
      const e0 = await tokBal(Eve.usdc), j0 = await tokBal(Eve.tok[Class.junior]);
      await ad.dep(b, Eve, Class.junior, 300);
      const paidIn = e0 - (await tokBal(Eve.usdc)), m = (await tokBal(Eve.tok[Class.junior])) - j0;
      const w1 = await F6.world6(b, hs);
      // her minted shares at the junior price just BEFORE her deposit (Vj0/Sj0): at most what she paid (+ 2 atoms of floors)
      const vj0 = w0.nav - w0.C, mintedAt0 = (m * vj0) / w0.Sj;
      const tol = 2n;
      check("D3b.depositor-minted-on-what-she-paid-with-outside-pv-lp", od.landed && q.landed && l.landed && paidIn === D(300) && mintedAt0 <= paidIn + tol
        && [Carol, Bob].every((h) => w1.vals.get(h.name)! - w0.vals.get(h.name)! >= -tol * MU),
        `Olga PV deposit ${od.landed ? "ok" : od.code}; Dan request ${q.landed ? "ok" : q.code}; launch ${l.landed ? "ok" : l.code}; Eve paid ${paidIn} atoms, minted ${m} junior shares = ${mintedAt0} atoms at the pre-deposit junior price (<= paid + ${tol}); deltas (incl. her pro-rata part of the outside LP's forfeit, kept by the class): ${F6.deltas(w0, w1, hs)}`);
    }
  }
  if (V6) { await v6Rows(); if (want("OP9g")) await op9gRow(); if (want("EX")) await exRow(); if (want("ID")) await idRow(); if (want("PD")) await pdRow(); if (want("X6")) await x6Row(); await nRows(); }
}

// ---------------------------------------------------------------- v6-only rows
async function v6Rows() {
  const { makeBed6, dep, newTicket, launch, cfgOf, world6, completeIx, materializeIx, claimIx, sweepIx, cancelIx, syncIx, launchIx, waitWindow6, waitSlot } = F6;
  const code = (x: { landed: boolean; code: string }) => (x.landed ? "landed" : x.code);
  // X1: a senior and a junior exit still land, paid exactly PV's payout; cancel after launch is refused
  if (want("X1")) {
    const b = await makeBed6(); const hs = await holders(b, ["Carol", "Bob", "Alice"]); const [Carol, Bob, Alice] = hs;
    await dep(b, Bob, Class.junior, D(400)); await dep(b, Carol, Class.senior, D(800)); await dep(b, Alice, Class.senior, D(800));
    const qs = await newTicket(b, Alice, Class.senior, (await tokBal(Alice.tok[Class.senior])) / 2n);
    const qj = await newTicket(b, Bob, Class.junior, (await tokBal(Bob.tok[Class.junior])) / 4n);
    const w0 = await world6(b, hs);
    await waitNextSlot();
    const l = await launch(b);
    const c0 = await cfgOf(b);
    check("V6.X1a.launch-converts-both-groups-at-the-launch-price", l.landed && c0.pendS === 0n && c0.pendJ === 0n && c0.tktPv > 0n && c0.batchActive === 1n && c0.pvQueued === c0.tktPv,
      `launch ${code(l)}; pendS ${c0.pendS} pendJ ${c0.pendJ} tktPv ${c0.tktPv} pvQueued ${c0.pvQueued} grpS ${c0.grpS.sh}/${c0.grpS.pv}/${c0.grpS.val} grpJ ${c0.grpJ.sh}/${c0.grpJ.pv}/${c0.grpJ.val}`);
    const w1 = await world6(b, hs);
    check("V6.X1b.launch-moves-no-value-between-holders", hs.every((h) => eq(w1.vals.get(h.name)! - w0.vals.get(h.name)!, 0n, 3n * MU)), F6.deltas(w0, w1, hs));
    const cx = await tryTx([cancelIx(b, qs.tk!.kp.publicKey, Alice, Class.senior)], [Alice.kp]);
    check("V6.X1c.launched-ticket-cannot-cancel", !cx.landed && cx.code === "1108", `cancel after launch: ${code(cx)}`);
    await waitSlot(c0.batchUnlock + 1n);
    for (const [h, q] of [[Alice, qs], [Bob, qj]] as [H, typeof qs][]) {
      const pre = await tokBal(h.usdc);
      const x = await tryTx([completeIx(b, q.tk!.kp.publicKey, h, q.tk!.cls, true)], [h.kp]);
      const paid = (await tokBal(h.usdc)) - pre;
      check(`V6.X1d.${h.name}-exit-lands`, x.landed && paid > 0n && !(await acct(q.tk!.kp.publicKey))?.length, `complete ${code(x)} paid ${paid}`);
    }
    const c1 = await cfgOf(b);
    const cl = await tryTx([F6.closeIx(b)], []);
    check("V6.X1e.batch-closes-after-all-paid", cl.landed && (await cfgOf(b)).batchActive === 0n && c1.tktPv === 0n, `close ${code(cl)} tktPv ${c1.tktPv} launchedOpen ${c1.launchedOpen}`);
  }
  // X2: launch guards: outside the window (1107), no spot-aligned sync this slot (1114), previous group not materialised (1111)
  if (want("X2")) {
    const b = await makeBed6(); const hs = await holders(b, ["Carol", "Bob", "Alice"]); const [Carol, Bob, Alice] = hs;
    await dep(b, Bob, Class.junior, D(400)); await dep(b, Carol, Class.senior, D(800)); await dep(b, Alice, Class.senior, D(800));
    await newTicket(b, Alice, Class.senior, 100_000_000n);
    const q2 = await newTicket(b, Carol, Class.senior, 5_000_000n);
    for (let i = 0; i < 400; i++) { const s = BigInt(await conn.getSlot("confirmed")); if (s % F6.LE >= F6.LW + 1n && s % F6.LE < F6.LE - 3n) break; await new Promise((r) => setTimeout(r, 100)); }
    const out1 = await tryTx([syncIx(b), launchIx(b)], []);
    check("V6.X2a.launch-outside-window-refused", !out1.landed && out1.code === "1107", code(out1));
    await waitWindow6();
    const out2 = await tryTx([syncIx(b, false), launchIx(b)], []);
    check("V6.X2b.launch-without-spot-sync-refused", !out2.landed && out2.code === "1114", code(out2));
    const l = await launch(b);
    await waitSlot((await cfgOf(b)).batchUnlock + F6.XW + 2n);
    const cl = await tryTx([F6.closeIx(b)], []); if (!cl.landed) say(`close ${cl.code}`);
    await newTicket(b, Bob, Class.junior, 1_000_000n);
    await waitNextSlot();
    const l2 = await launch(b);
    check("V6.X2c.launch-with-unmaterialised-group-refused", l.landed && !l2.landed && l2.code === "1111", `first ${code(l)} second ${code(l2)}`);
    const m = await tryTx([materializeIx(b, q2.tk!.kp.publicKey, Carol)], []);
    const t2 = v6c.parseTicket((await acct(q2.tk!.kp.publicKey))!)!;
    check("V6.X2d.materialize-is-permissionless-and-exact", m.landed && t2.state === 1 && t2.pvShares > 0n, `materialize ${code(m)} state ${t2.state} x ${t2.pvShares} v ${t2.claim}`);
    const m2 = await tryTx([materializeIx(b, q2.tk!.kp.publicKey, Carol)], []);
    check("V6.X2e.materialize-twice-refused", !m2.landed && m2.code === "1101", `second materialize ${code(m2)}`);
  }
  // X4: junior exits under the cover: refused at the request if it breaks the cover now (1007); a group the cover
  // cannot take at the launch waits (the launch lands, nothing queued) and only then may cancel (1108 before)
  if (want("X4")) {
    const b = await makeBed6(); const hs = await holders(b, ["Carol", "Bob"]); const [Carol, Bob] = hs;
    await dep(b, Bob, Class.junior, D(400)); await dep(b, Carol, Class.senior, D(1600));
    const jb = await tokBal(Bob.tok[Class.junior]);
    const big = await newTicket(b, Bob, Class.junior, (jb * 3n) / 4n);
    check("V6.X4a.junior-request-breaking-cover-refused", !big.landed && big.code === "1007", `request 3/4 of the junior class: ${code(big)}`);
    const q = await newTicket(b, Bob, Class.junior, jb / 2n);
    await waitNextSlot();
    const c0 = await tryTx([cancelIx(b, q.tk!.kp.publicKey, Bob, Class.junior)], [Bob.kp]);
    check("V6.X4b.junior-cancel-before-a-skip-refused", q.landed && !c0.landed && c0.code === "1108", `request ${code(q)}; cancel ${code(c0)}`);
    // a loss that leaves no junior room at all (Vj 150 < need 160): the whole group waits
    await F6.moveCap(b, -D(250)); await tryTx([syncIx(b)], []);
    const l = await launch(b); const c1 = await cfgOf(b);
    check("V6.X4c.launch-skips-uncovered-juniors", l.landed && c1.pendJ === jb / 2n && c1.tktPv === 0n && c1.batchActive === 0n && c1.jSkipSeq >= 1n,
      `launch ${code(l)} pendJ ${c1.pendJ} tktPv ${c1.tktPv} jSkipSeq ${c1.jSkipSeq}`);
    const w0 = await world6(b, hs);
    const c2 = await tryTx([cancelIx(b, q.tk!.kp.publicKey, Bob, Class.junior)], [Bob.kp]); const w1 = await world6(b, hs);
    check("V6.X4d.skipped-junior-may-cancel-exactly", c2.landed && (await tokBal(Bob.tok[Class.junior])) === jb && hs.every((h) => eq(w1.vals.get(h.name)! - w0.vals.get(h.name)!, 0n, A2)),
      `cancel ${code(c2)}; Bob junior shares ${await tokBal(Bob.tok[Class.junior])} (had ${jb}); ${F6.deltas(w0, w1, hs)}`);
  }
  // X5 (v6b, self-attack J1): a junior group larger than the cover room launches the room, pro rata; each ticket's rest
  // goes back to its holder at Materialize; nobody else's value moves
  if (want("X5")) {
    const b = await makeBed6(); const hs = await holders(b, ["Carol", "Bob"]); const [Carol, Bob] = hs;
    await dep(b, Bob, Class.junior, D(400)); await dep(b, Carol, Class.senior, D(1600));
    const jb = await tokBal(Bob.tok[Class.junior]);
    const q = await newTicket(b, Bob, Class.junior, jb / 2n);
    await F6.moveCap(b, -D(200)); await tryTx([syncIx(b)], []);
    const w0 = await world6(b, hs);
    await waitNextSlot(); const l = await launch(b); const c1 = await cfgOf(b); const w1 = await world6(b, hs);
    check("V6.X5a.junior-group-launches-the-cover-room", l.landed && c1.pendJ === 0n && c1.grpJFill > 0n && c1.grpJFill < jb / 2n && c1.jBack === jb / 2n - c1.grpJFill && c1.tktPv > 0n,
      `launch ${code(l)} pendJ ${c1.pendJ} launched ${c1.grpJFill} of ${jb / 2n} back ${c1.jBack} tktPv ${c1.tktPv}`);
    const early = await tryTx([completeIx(b, q.tk!.kp.publicKey, Bob, Class.junior, true)], [Bob.kp]);
    check("V6.X5e.complete-before-the-rest-is-minted-refused", !early.landed && early.code === "1111", `complete before op 11: ${code(early)}`);
    const before = await tokBal(Bob.tok[Class.junior]);
    const m = await tryTx([materializeIx(b, q.tk!.kp.publicKey, Bob)], []);
    const t1 = v6c.parseTicket((await acct(q.tk!.kp.publicKey))!)!; const c2 = await cfgOf(b); const w2 = await world6(b, hs);
    const got = (await tokBal(Bob.tok[Class.junior])) - before;
    check("V6.X5b.rest-minted-back-exactly", m.landed && got === c1.jBack && c2.jBack === 0n && t1.back === 0n && t1.pvShares > 0n,
      `materialize ${code(m)}; Bob got back ${got} shares (owed ${c1.jBack}); ticket PV shares ${t1.pvShares}`);
    check("V6.X5c.partial-launch-moves-no-value", hs.every((h) => eq(w1.vals.get(h.name)! - w0.vals.get(h.name)!, 0n, A2) && eq(w2.vals.get(h.name)! - w0.vals.get(h.name)!, 0n, A2)),
      `launch: ${F6.deltas(w0, w1, hs)}; materialize: ${F6.deltas(w0, w2, hs)}`);
    await waitSlot(c1.batchUnlock + 1n);
    const pre = await tokBal(Bob.usdc); const x = await tryTx([completeIx(b, q.tk!.kp.publicKey, Bob, Class.junior, true)], [Bob.kp]);
    check("V6.X5d.launched-part-exit-lands", x.landed && (await tokBal(Bob.usdc)) > pre, `complete ${code(x)} paid ${(await tokBal(Bob.usdc)) - pre}`);
  }
  // J1 (self-attack): Mallory escrows junior exits up to the cover, then a senior deposit would take that room so the whole
  // group (and every later junior request) is stuck; the deposit is refused (1007) and the group launches
  if (want("J1")) {
    const b = await makeBed6(); const hs = await holders(b, ["Carol", "Alice", "Mallory"]); const [Carol, Alice, Mallory] = hs;
    await dep(b, Alice, Class.junior, D(100)); await dep(b, Mallory, Class.junior, D(300)); await dep(b, Carol, Class.senior, D(1600));
    const mj = await tokBal(Mallory.tok[Class.junior]);
    const qm = await newTicket(b, Mallory, Class.junior, (mj * 230n) / 300n);
    const sd = await F6.dep(b, Mallory, Class.senior, D(150));
    check("V6.J1a.senior-deposit-into-escrowed-junior-room-refused", qm.landed && !sd.landed && sd.code === "1007", `Mallory request ${code(qm)}; Mallory senior deposit ${code(sd)}`);
    await waitNextSlot(); const l = await launch(b); const c1 = await cfgOf(b);
    const qa = await newTicket(b, Alice, Class.junior, 1_000_000n);
    check("V6.J1b.group-launches-and-others-may-request", l.landed && c1.pendJ === 0n && c1.tktPv > 0n && qa.landed, `launch ${code(l)} tktPv ${c1.tktPv}; Alice request ${code(qa)}`);
  }
  // X3: fail closed on an unknown receipt deviation (1109)
  if (want("X3")) {
    const b = await makeBed6(); const hs = await holders(b, ["Carol", "Bob"]); const [Carol, Bob] = hs;
    await dep(b, Bob, Class.junior, D(400)); await dep(b, Carol, Class.senior, D(800));
    await patchAccount(b.receipt, (x) => { x.writeBigUInt64LE(x.readBigUInt64LE(72) - 5n, 72); });
    const s = await tryTx([syncIx(b)], []);
    check("V6.X3.unknown-receipt-deviation-fails-closed", !s.landed && s.code === "1109", `sync after a foreign receipt change: ${code(s)}`);
  }
  // OP9: upstream Op 9 (fixture on d8dee78 PV: the receipt state Op 9 leaves + its payout to a stray PDA-owned account)
  if (want("OP9")) {
    const b = await makeBed6(); const hs = await holders(b, ["Carol", "Bob", "Alice", "Dan"]); const [Carol, Bob, Alice, Dan] = hs;
    await dep(b, Bob, Class.junior, D(400)); await dep(b, Carol, Class.senior, D(800)); await dep(b, Alice, Class.senior, D(600)); await dep(b, Dan, Class.senior, D(200));
    const qa = await newTicket(b, Alice, Class.senior, await tokBal(Alice.tok[Class.senior]));
    const qd = await newTicket(b, Dan, Class.senior, await tokBal(Dan.tok[Class.senior]));
    await waitNextSlot(); const l = await launch(b);
    const c0 = await cfgOf(b); const w0 = await world6(b, hs);
    await waitSlot(c0.batchUnlock + 1n);
    // Op 9 (923371e PV:Op 9): burn ALL pending, pay min(live, exitCap) to an attacker-chosen quote account owned by the PDA
    const rb = (await acct(b.receipt))!; const pend = rb.readBigUInt64LE(88), ecap = rb.readBigUInt64LE(120);
    const w = await world6(b, hs); const live = (pend * w.cap) / w.T, pay = live < ecap ? live : ecap;
    const stray = Keypair.generate();
    await F5.tryTx([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: stray.publicKey, lamports: await rent(165), space: 165, programId: TOKEN_PROGRAM_ID }),
      createInitializeAccount3Instruction(stray.publicKey, MINT, b.pda)], [stray]);
    // the state Op 9 leaves: receipt shares -= pending, pending = 0, exitCap = 0; vault totals; PV capital and the Dex SPL vault pay `pay` into the stray account
    await patchAccount(b.receipt, (x) => { x.writeBigUInt64LE(x.readBigUInt64LE(72) - pend, 72); x.writeBigUInt64LE(0n, 88); x.writeBigUInt64LE(0n, 120); });
    await patchAccount(b.vault, (x) => { x.writeBigUInt64LE(x.readBigUInt64LE(152) - pend, 152); const tp = x.readBigUInt64LE(296); x.writeBigUInt64LE(tp >= pend ? tp - pend : 0n, 296); });
    await F5.moveCap(b, -pay);
    await patchAccount(stray.publicKey, (x) => { x.writeBigUInt64LE(x.readBigUInt64LE(64) + pay, 64); });
    const s = await tryTx([syncIx(b)], []); const c1 = await cfgOf(b);
    check("V6.OP9a.settle-by-others-reconciled", l.landed && s.landed && c1.extActive === 1n && c1.tktPv === 0n && c1.extSharesRem === pend && c1.batchActive === 0n,
      `launch ${code(l)} sync ${code(s)}; pend ${pend} exitCap ${ecap} pay ${pay}; ext ${c1.extActive} open ${c1.extOpen} shares ${c1.extSharesRem} cap ${c1.extCap}`);
    const cx = await tryTx([completeIx(b, qa.tk!.kp.publicKey, Alice, Class.senior, true)], [Alice.kp]);
    check("V6.OP9b.complete-refused-while-settled", !cx.landed && cx.code === "1110", code(cx));
    const qc = await newTicket(b, Carol, Class.senior, 1_000_000n); await waitNextSlot();
    const lx = await launch(b);
    check("V6.N7.launch-refused-while-settled", qc.landed && !lx.landed && lx.code === "1110", `Carol request ${code(qc)}; launch ${code(lx)}`);
    const ccx = await tryTx([cancelIx(b, qc.tk!.kp.publicKey, Carol, Class.senior)], [Carol.kp]); if (!ccx.landed) say(`Carol cancel ${ccx.code}`);
    const early = await tryTx([claimIx(b, qa.tk!.kp.publicKey, Alice)], []);
    const sw = await tryTx([sweepIx(b, stray.publicKey)], []); const c2 = await cfgOf(b);
    check("V6.OP9c.claim-before-final-refused-then-sweep-finalises", !early.landed && early.code === "1112" && sw.landed && c2.extActive === 2n && c2.extCash === pay && (await tokBal(stray.publicKey)) === 0n,
      `claim early ${code(early)}; sweep ${code(sw)} ext ${c2.extActive} cash ${c2.extCash} stray left ${await tokBal(stray.publicKey)}`);
    const paid: bigint[] = [];
    for (const [h, q] of [[Alice, qa], [Dan, qd]] as [H, typeof qa][]) { const pre = await tokBal(h.usdc); const x = await tryTx([claimIx(b, q.tk!.kp.publicKey, h)], []); paid.push((await tokBal(h.usdc)) - pre); if (!x.landed) say(`claim ${h.name} ${x.code}`); }
    const c3 = await cfgOf(b); const w3 = await world6(b, hs);
    check("V6.OP9d.tickets-paid-the-whole-settle-pro-rata", paid[0] + paid[1] === pay && c3.extActive === 0n && (await tokBal(b.cashTok)) === 0n,
      `paid Alice ${paid[0]} Dan ${paid[1]} sum ${paid[0] + paid[1]} == settle ${pay}; ext ${c3.extActive} cash left ${await tokBal(b.cashTok)}`);
    check("V6.OP9e.classes-unhurt-by-settle", ["Carol", "Bob"].every((n) => w3.vals.get(n)! - w0.vals.get(n)! >= -A2), F6.deltas(w0, w3, hs));
    const l2 = await launch(b);
    check("V6.OP9f.launches-resume-after-claims", !l2.landed && l2.code === "1105", `next launch (no tickets, so nothing to launch) ${code(l2)}`);
  }
}

// OP9g (self-review of v6a): an external settle paid to a stray PDA-owned account that nobody sweeps. The cash must not
// be redistributable after claims start: no claim before the sweep window (withdrawDelay + exitWindow) is over, and no
// sweep once final, so a stranger who claims the others' tickets at 0 and then sweeps cannot take the batch's cash.
async function op9gRow() {
  const { makeBed6, dep, newTicket, launch, cfgOf, world6, claimIx, sweepIx, waitSlot } = F6;
  const code = (x: { landed: boolean; code: string }) => (x.landed ? "landed" : x.code);
  const b = await makeBed6(); const hs = await holders(b, ["Carol", "Bob", "Alice", "Dan"]); const [Carol, Bob, Alice, Dan] = hs;
  await dep(b, Bob, Class.junior, D(400)); await dep(b, Carol, Class.senior, D(800)); await dep(b, Alice, Class.senior, D(600)); await dep(b, Dan, Class.senior, D(200));
  const qa = await newTicket(b, Alice, Class.senior, await tokBal(Alice.tok[Class.senior]));
  const qd = await newTicket(b, Dan, Class.senior, await tokBal(Dan.tok[Class.senior]));
  await waitNextSlot(); const l = await launch(b); const c0 = await cfgOf(b);
  await waitSlot(c0.batchUnlock + 1n);
  const rb = (await acct(b.receipt))!; const pend = rb.readBigUInt64LE(88), ecap = rb.readBigUInt64LE(120);
  const w = await world6(b, hs); const live = (pend * w.cap) / w.T, pay = live < ecap ? live : ecap;
  const stray = Keypair.generate();
  await F5.tryTx([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: stray.publicKey, lamports: await rent(165), space: 165, programId: TOKEN_PROGRAM_ID }),
    createInitializeAccount3Instruction(stray.publicKey, MINT, b.pda)], [stray]);
  await patchAccount(b.receipt, (x) => { x.writeBigUInt64LE(x.readBigUInt64LE(72) - pend, 72); x.writeBigUInt64LE(0n, 88); x.writeBigUInt64LE(0n, 120); });
  await patchAccount(b.vault, (x) => { x.writeBigUInt64LE(x.readBigUInt64LE(152) - pend, 152); const tp = x.readBigUInt64LE(296); x.writeBigUInt64LE(tp >= pend ? tp - pend : 0n, 296); });
  await F5.moveCap(b, -pay);
  await patchAccount(stray.publicKey, (x) => { x.writeBigUInt64LE(x.readBigUInt64LE(64) + pay, 64); });
  const s = await tryTx([F6.syncIx(b)], []); const c1 = await cfgOf(b);
  // inside the window (withdrawDelay passed, exitWindow not): still not final
  await waitSlot(c1.extSlot + F6.WD + 2n);
  const early = await tryTx([claimIx(b, qa.tk!.kp.publicKey, Alice)], []);
  check("V6.OP9g1.no-claim-inside-the-sweep-window", s.landed && c1.extActive === 1n && !early.landed && early.code === "1112", `sync ${code(s)} ext ${c1.extActive}; claim at extSlot+WD+2: ${code(early)}`);
  // after the window, nobody swept: the attacker (Dan) claims Alice's ticket (she is paid her share of the cash in: 0),
  // then tries to sweep and claim his own ticket for all of it
  await waitSlot(c1.extSlot + F6.WD + F6.XW + 2n);
  const preA = await tokBal(Alice.usdc), preD = await tokBal(Dan.usdc);
  const ca = await tryTx([claimIx(b, qa.tk!.kp.publicKey, Alice)], []);
  const sw = await tryTx([sweepIx(b, stray.publicKey)], []);
  const cd = await tryTx([claimIx(b, qd.tk!.kp.publicKey, Dan)], []);
  const gotA = (await tokBal(Alice.usdc)) - preA, gotD = (await tokBal(Dan.usdc)) - preD;
  check("V6.OP9g2.no-sweep-after-final-no-theft", l.landed && ca.landed && !sw.landed && sw.code === "1113" && cd.landed && gotA === 0n && gotD === 0n,
    `claim Alice ${code(ca)} paid ${gotA}; sweep ${code(sw)}; claim Dan ${code(cd)} paid ${gotD} (settle ${pay} left in the stray account: the residual when nobody sweeps in the window)`);
}

// EX (PORT-B observation 1): a launched exit whose batch gains past its PV snapshot must not get that forfeit back by
// letting the batch expire. At expiry a close is refused while the queue forfeits (1115); anyone may pay the ticket at
// PV's cap, in parts too (PV's exit gate); then the close lands and Bob / Carol keep the forfeit their prices held.
async function exRow() {
  const { makeBed6, dep, newTicket, launch, cfgOf, world6, completeIx, closeIx, waitSlot } = F6;
  const code = (x: { landed: boolean; code: string }) => (x.landed ? "landed" : x.code);
  const b = await makeBed6({ pvd: 6n }); const hs = await holders(b, ["Carol", "Bob", "Alice"]); const [Carol, Bob, Alice] = hs;
  await dep(b, Bob, Class.junior, D(400)); await dep(b, Carol, Class.senior, D(800)); await dep(b, Alice, Class.senior, D(400));
  const q = await newTicket(b, Alice, Class.senior, await tokBal(Alice.tok[Class.senior]));
  await waitNextSlot(); const l = await launch(b); const c0 = await cfgOf(b);
  await market(b, hs, 10);
  await waitSlot(c0.batchUnlock + F6.XW + 2n);
  const w0 = await world6(b, hs);
  const cl1 = await tryTx([closeIx(b)], []);
  check("V6.EX1.expiry-close-refused-while-forfeit", q.landed && l.landed && !cl1.landed && cl1.code === "1115", `launch ${code(l)}; close at expiry with a 10% gain past the snapshot: ${code(cl1)}`);
  const t0 = v6c.parseTicket((await acct(q.tk!.kp.publicKey))!);
  const pre = await tokBal(Alice.usdc);
  const p1 = await tryTx([completeIx(b, q.tk!.kp.publicKey, Alice, Class.senior, false, t0 && t0.pvShares > 0n ? t0.pvShares / 2n : c0.grpS.pv / 2n)], []);
  const p2 = await tryTx([completeIx(b, q.tk!.kp.publicKey, Alice, Class.senior, false)], []);
  const paid = (await tokBal(Alice.usdc)) - pre;
  check("V6.EX2.stranger-pays-at-the-cap-in-parts", p1.landed && p2.landed && paid > 0n && !(await acct(q.tk!.kp.publicKey))?.length, `stranger partial ${code(p1)}, rest ${code(p2)}; Alice paid ${paid}`);
  const cl2 = await tryTx([closeIx(b)], []); const w1 = await world6(b, hs);
  check("V6.EX3.close-lands-classes-keep-the-forfeit", cl2.landed && ["Carol", "Bob"].every((n) => w1.vals.get(n)! - w0.vals.get(n)! >= -A2),
    `close ${code(cl2)}; ${F6.deltas(w0, w1, [Carol, Bob])}`);
}

// ---------------------------------------------------------------- v6 guard rows (one per new guard; each kills a named mutant)
// X6 (r4 K / ClaimPrice): a senior group launched while the seniors are impaired (junior wiped, NAV < senior claim) is
// converted at the impaired price min(NAV, claim) per share, so the launch moves no value between seniors.
async function x6Row() {
  const { makeBed6, dep, newTicket, launch, cfgOf, world6 } = F6;
  const code = (x: { landed: boolean; code: string }) => (x.landed ? "landed" : x.code);
  const b = await makeBed6(); const hs = await holders(b, ["Carol", "Bob", "Alice"]); const [Carol, Bob, Alice] = hs;
  await dep(b, Bob, Class.junior, D(400)); await dep(b, Carol, Class.senior, D(800)); await dep(b, Alice, Class.senior, D(800));
  await market(b, hs, -40);
  const c0 = await cfgOf(b); const w00 = await world6(b, hs);
  await newTicket(b, Alice, Class.senior, (await tokBal(Alice.tok[Class.senior])) / 2n);
  const w0 = await world6(b, hs);
  await waitNextSlot();
  const l = await launch(b);
  const w1 = await world6(b, hs);
  check("V6.X6a.impaired-senior-launch-moves-no-value", l.landed && w00.nav < c0.seniorClaim && hs.every((h) => eq(w1.vals.get(h.name)! - w0.vals.get(h.name)!, 0n, 3n * MU)),
    `impaired: nav ${w00.nav} < claim ${c0.seniorClaim}; launch ${code(l)}; ${F6.deltas(w0, w1, hs)}`);
}

// PD (v5 guard kept in v6: CompleteExit :2804): an owner partial must leave a remainder worth >= 1 atom, else 1016.
// Needs PV's share price < 1 atom (a 10% loss), so that 1 PV share is worth 0.
async function pdRow() {
  const { makeBed6, dep, newTicket, launch, cfgOf, completeIx, materializeIx, waitSlot } = F6;
  const code = (x: { landed: boolean; code: string }) => (x.landed ? "landed" : x.code);
  const b = await makeBed6(); const hs = await holders(b, ["Carol", "Bob", "Alice"]); const [Carol, Bob, Alice] = hs;
  await dep(b, Bob, Class.junior, D(400)); await dep(b, Carol, Class.senior, D(800)); await dep(b, Alice, Class.senior, D(800));
  await market(b, hs, -10);
  const q = await newTicket(b, Alice, Class.senior, 100_000_000n); const K = q.tk!.kp.publicKey;
  await waitNextSlot();
  const l = await launch(b); const c0 = await cfgOf(b);
  await waitSlot(c0.batchUnlock + 1n);
  const m = await tryTx([materializeIx(b, K, Alice)], []);
  const b0 = v6c.parseTicket((await acct(K))!)!.pvShares;
  const pre = await tokBal(Alice.usdc);
  const x = await tryTx([completeIx(b, K, Alice, Class.senior, true, b0 - 1n)], [Alice.kp]);
  check("PD1.owner-partial-may-not-leave-a-dust-ticket", l.landed && m.landed && b0 > 2n && !x.landed && x.code === "1016" && (await tokBal(Alice.usdc)) === pre,
    `launch ${code(l)} materialize ${code(m)} pvShares ${b0}; partial leaving 1 share (worth 0 at a PV price < 1): ${code(x)}`);
  const y = await tryTx([completeIx(b, K, Alice, Class.senior, true, b0 - 2n)], [Alice.kp]);
  const t1 = v6c.parseTicket((await acct(K))!);
  check("PD2.partial-leaving-a-worthwhile-rest-lands", y.landed && t1?.pvShares === 2n, `partial leaving 2 shares: ${code(y)} rest ${t1?.pvShares}`);
}

// ID (checklist 11, identity): a ticket is a keypair account. Once closed it is tombstoned (MAGIC_CLOSED, 0 lamports)
// for the rest of the transaction, and a later re-creation at the same address is a NEW ticket (fresh ticketNo, unlaunched).
async function idRow() {
  const { makeBed6, dep, newTicket, launch, cfgOf, world6, completeIx, materializeIx, cancelIx, requestIx, waitSlot } = F6;
  const code = (x: { landed: boolean; code: string }) => (x.landed ? "landed" : x.code);
  const b = await makeBed6(); const hs = await holders(b, ["Carol", "Bob", "Alice"]); const [Carol, Bob, Alice] = hs;
  await dep(b, Bob, Class.junior, D(400)); await dep(b, Carol, Class.senior, D(800)); await dep(b, Alice, Class.senior, D(800));
  const q = await newTicket(b, Alice, Class.senior, 100_000_000n); const K = q.tk!.kp;
  const tno0 = v6c.parseTicket((await acct(K.publicKey))!)!.ticketNo;
  await waitNextSlot();
  const l = await launch(b); const c0 = await cfgOf(b);
  await waitSlot(c0.batchUnlock + 1n);
  const w0 = await world6(b, hs); const pre0 = await tokBal(Alice.usdc);
  // ID1a: complete + complete again in ONE tx: the second sees the tombstone (invalidMagic 100), nothing lands
  const a = await tryTx([completeIx(b, K.publicKey, Alice, Class.senior, true), completeIx(b, K.publicKey, Alice, Class.senior, true)], [Alice.kp]);
  check("ID1a.closed-ticket-replay-in-same-tx-refused", l.landed && !a.landed && a.code === "100" && (await tokBal(Alice.usdc)) === pre0,
    `launch ${code(l)}; complete x2 in one tx: ${code(a)}; Alice paid ${(await tokBal(Alice.usdc)) - pre0}`);
  // ID1b: complete + re-create the same keypair in ONE tx: refused (the account still exists, owned by the program)
  const bb = await tryTx([completeIx(b, K.publicKey, Alice, Class.senior, true),
    SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: K.publicKey, lamports: await rent(v6c.TICKET_SIZE), space: v6c.TICKET_SIZE, programId: TP }),
    requestIx(b, Alice, K.publicKey, Class.senior, 1_000_000n)], [Alice.kp, K]);
  check("ID1b.close-and-recreate-in-same-tx-refused", !bb.landed && (await tokBal(Alice.usdc)) === pre0, `complete + re-create in one tx: ${code(bb)}`);
  // the real exit, then the account is gone
  const c = await tryTx([completeIx(b, K.publicKey, Alice, Class.senior, true)], [Alice.kp]);
  const paid = (await tokBal(Alice.usdc)) - pre0;
  const gone = !(await acct(K.publicKey))?.length;
  // ID1c: a later tx re-creates the same address: a fresh, unlaunched ticket with a new ticketNo; complete / materialize 1101
  await waitNextSlot();
  const w1 = await world6(b, hs);
  const r = await tryTx([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: K.publicKey, lamports: await rent(v6c.TICKET_SIZE), space: v6c.TICKET_SIZE, programId: TP }),
    requestIx(b, Alice, K.publicKey, Class.senior, 50_000_000n)], [Alice.kp, K]);
  const t2 = r.landed ? v6c.parseTicket((await acct(K.publicKey))!)! : null;
  const c2 = await tryTx([completeIx(b, K.publicKey, Alice, Class.senior, true)], [Alice.kp]);
  const m2 = await tryTx([materializeIx(b, K.publicKey, Alice)], []);
  check("ID1c.recreated-ticket-is-new-and-unlaunched", c.landed && paid > 0n && gone && r.landed && !!t2 && t2.ticketNo > tno0 && t2.state === 0 && t2.shares === 50_000_000n
    && !c2.landed && c2.code === "1101" && !m2.landed && m2.code === "1101",
    `exit ${code(c)} paid ${paid} gone ${gone}; re-create ${code(r)} ticketNo ${tno0} -> ${t2?.ticketNo} state ${t2?.state} shares ${t2?.shares}; complete ${code(c2)} materialize ${code(m2)}`);
  // ID1d: nobody else's value moved across the re-creation, and Alice can cancel it (in a later slot) for exactly her escrow
  const w2 = await world6(b, hs);
  await waitNextSlot();
  const sh0 = await tokBal(Alice.tok[Class.senior]);
  const x = await tryTx([cancelIx(b, K.publicKey, Alice, Class.senior)], [Alice.kp]);
  const back = (await tokBal(Alice.tok[Class.senior])) - sh0;
  const w3 = await world6(b, hs); // (world6 does not value an unlaunched escrow as its holder's: compare after the cancel)
  check("ID1d.recreate-moves-no-value-and-cancels-exactly", hs.every((h) => w2.vals.get(h.name)! === w1.vals.get(h.name)! || h === Alice)
    && hs.every((h) => eq(w3.vals.get(h.name)! - w1.vals.get(h.name)!, 0n, 3n * MU)) && x.landed && back === 50_000_000n,
    `request: ${F6.deltas(w1, w2, hs)}; request+cancel: ${F6.deltas(w1, w3, hs)}; cancel ${code(x)} returned ${back}; (exit vs w0: ${F6.deltas(w0, w1, hs)})`);
}

async function nRows() {
  const { makeBed6, dep, newTicket, launch, cfgOf, materializeIx, claimIx, sweepIx, syncIx } = F6;
  const code = (x: { landed: boolean; code: string }) => (x.landed ? "landed" : x.code);
  // a second tranche on an existing bed's vault, InitTranche with overrides (fresh cfg, mints, receipt)
  async function initWith(b: any, o: { launchEvery?: bigint; launchWindow?: bigint; cashTok?: PublicKey }) {
    const cfgKp = Keypair.generate(), [pda, bump] = v6c.deriveTranchePda(TP, cfgKp.publicKey);
    const sKp = Keypair.generate(), jKp = Keypair.generate(), rKp = Keypair.generate();
    for (const m of [sKp, jKp]) await F5.tryTx([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: m.publicKey, lamports: await rent(MINT_SIZE), space: MINT_SIZE, programId: TOKEN_PROGRAM_ID }),
      createInitializeMintInstruction(m.publicKey, 6, pda, null)], [m]);
    let cashTok = o.cashTok;
    if (!cashTok) { const k = Keypair.generate(); cashTok = k.publicKey;
      await F5.tryTx([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: k.publicKey, lamports: await rent(165), space: 165, programId: TOKEN_PROGRAM_ID }),
        createInitializeAccount3Instruction(k.publicKey, MINT, pda)], [k]); }
    return { pda, x: await tryTx([
      SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: cfgKp.publicKey, lamports: await rent(v6c.TRANCHE_CFG_SIZE), space: v6c.TRANCHE_CFG_SIZE, programId: TP }),
      SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: rKp.publicKey, lamports: await rent(PV_RECEIPT_SIZE), space: PV_RECEIPT_SIZE, programId: b.pvProg }),
      v6c.initTranche(TP, { cfg: cfgKp.publicKey, percolator: P, dex: DEX, quoteMint: MINT, pvProgram: b.pvProg, pvVault: b.vault, pvReceipt: rKp.publicKey, seniorMint: sKp.publicKey, juniorMint: jKp.publicKey,
        pda, pvPortfolio: b.pfl, bump, seniorTargetBps: 3000n, juniorMinBps: 1000n, withdrawDelay: F6.WD, exitWindow: F6.XW, launchEvery: o.launchEvery ?? F6.LE, launchWindow: o.launchWindow ?? F6.LW, cashTok })],
      [cfgKp, rKp]) };
  }
  if (want("N12")) {
    const b = await makeBed6();
    const ok = await initWith(b, {});
    const w = await initWith(b, { launchEvery: 16n, launchWindow: 16n });
    check("V6.N1.init-launch-window-must-be-shorter-than-period", ok.x.landed && !w.x.landed && w.x.code === "1005", `control init ${code(ok.x)}; window == every: ${code(w.x)}`);
    // a cash account created by an attacker with a close authority kept, then handed to the PDA (SetAuthority keeps it)
    const k = Keypair.generate();
    await F5.tryTx([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: k.publicKey, lamports: await rent(165), space: 165, programId: TOKEN_PROGRAM_ID }),
      createInitializeAccount3Instruction(k.publicKey, MINT, funder.publicKey),
      createSetAuthorityInstruction(k.publicKey, funder.publicKey, AuthorityType.CloseAccount, funder.publicKey)], [k]);
    const c = await initWithOwner(b, k.publicKey);
    check("V6.N2.init-cash-account-with-close-authority-refused", !c.landed && c.code === "1013", `cash account with a close authority: ${code(c)}`);
  }
  // the PDA of a cfg is fixed before init, so the attacker's account can be handed to it first
  async function initWithOwner(b: any, tok: PublicKey) {
    const cfgKp = Keypair.generate(), [pda, bump] = v6c.deriveTranchePda(TP, cfgKp.publicKey);
    await F5.tryTx([createSetAuthorityInstruction(tok, funder.publicKey, AuthorityType.AccountOwner, pda)], []);
    const sKp = Keypair.generate(), jKp = Keypair.generate(), rKp = Keypair.generate();
    for (const m of [sKp, jKp]) await F5.tryTx([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: m.publicKey, lamports: await rent(MINT_SIZE), space: MINT_SIZE, programId: TOKEN_PROGRAM_ID }),
      createInitializeMintInstruction(m.publicKey, 6, pda, null)], [m]);
    return tryTx([
      SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: cfgKp.publicKey, lamports: await rent(v6c.TRANCHE_CFG_SIZE), space: v6c.TRANCHE_CFG_SIZE, programId: TP }),
      SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: rKp.publicKey, lamports: await rent(PV_RECEIPT_SIZE), space: PV_RECEIPT_SIZE, programId: b.pvProg }),
      v6c.initTranche(TP, { cfg: cfgKp.publicKey, percolator: P, dex: DEX, quoteMint: MINT, pvProgram: b.pvProg, pvVault: b.vault, pvReceipt: rKp.publicKey, seniorMint: sKp.publicKey, juniorMint: jKp.publicKey,
        pda, pvPortfolio: b.pfl, bump, seniorTargetBps: 3000n, juniorMinBps: 1000n, withdrawDelay: F6.WD, exitWindow: F6.XW, launchEvery: F6.LE, launchWindow: F6.LW, cashTok: tok })],
      [cfgKp, rKp]);
  }
  // N3-N6: Materialize before the launch; Sweep / ClaimSettled with no settled batch; Sweep from the cash account itself
  if (want("N36")) {
    const b = await makeBed6(); const hs = await holders(b, ["Carol", "Bob"]); const [Carol, Bob] = hs;
    await dep(b, Bob, Class.junior, D(400)); await dep(b, Carol, Class.senior, D(800));
    const q = await newTicket(b, Carol, Class.senior, 1_000_000n);
    const m = await tryTx([materializeIx(b, q.tk!.kp.publicKey, Carol)], []);
    check("V6.N3.materialize-unlaunched-refused", q.landed && !m.landed && m.code === "1101", `materialize before launch: ${code(m)}`);
    const k = Keypair.generate();
    await F5.tryTx([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: k.publicKey, lamports: await rent(165), space: 165, programId: TOKEN_PROGRAM_ID }),
      createInitializeAccount3Instruction(k.publicKey, MINT, b.pda)], [k]);
    const sw = await tryTx([sweepIx(b, k.publicKey)], []);
    check("V6.N5.sweep-without-settle-refused", !sw.landed && sw.code === "1113", `sweep: ${code(sw)}`);
    const sc = await tryTx([sweepIx(b, b.cashTok)], []);
    check("V6.N4.sweep-from-cash-account-refused", !sc.landed && sc.code === "109", `sweep cashTok -> cashTok: ${code(sc)} (aliased accounts)`);
    await waitNextSlot(); const l = await launch(b);
    const cl = await tryTx([claimIx(b, q.tk!.kp.publicKey, Carol)], []);
    check("V6.N6.claim-without-settle-refused", l.landed && !cl.landed && cl.code === "1113", `launch ${code(l)}; claim: ${code(cl)}`);
  }
  // N8: the bump is the seniors' bps share of their pro-rata gain on the WHOLE claim (dead shares counted once, r5 LOW)
  if (want("N8")) {
    const b = await makeBed6(); const hs = await holders(b, ["Carol", "Bob"]); const [Carol, Bob] = hs;
    await dep(b, Bob, Class.junior, D(100)); await dep(b, Carol, Class.senior, 4000n);
    await tryTx([syncIx(b)], []); const c0 = await cfgOf(b);
    await F6.moveCap(b, D(10)); const s = await tryTx([syncIx(b)], []); const c1 = await cfgOf(b);
    const want = v6c.model.bump6(c1.hwNav, c0.hwNav, c0.seniorClaim, c0.seniorTargetBps, c0.seniorShares, c0.seniorDead);
    check("V6.N8.bump-exact-with-a-small-live-senior", s.landed && c0.seniorShares > c0.seniorDead && want > 0n && c1.seniorClaim - c0.seniorClaim === want,
      `ss ${c0.seniorShares} sd ${c0.seniorDead} C ${c0.seniorClaim} hw ${c0.hwNav} -> ${c1.hwNav}; bump ${c1.seniorClaim - c0.seniorClaim} want ${want}`);
  }
  // N9: no bump when only the dead senior shares are left (every live senior launched)
  if (want("N9")) {
    const b = await makeBed6(); const hs = await holders(b, ["Bob", "Alice"]); const [Bob, Alice] = hs;
    await dep(b, Bob, Class.junior, D(400)); await dep(b, Alice, Class.senior, D(800));
    const q = await newTicket(b, Alice, Class.senior, await tokBal(Alice.tok[Class.senior])); await waitNextSlot();
    const l = await launch(b); const c0 = await cfgOf(b);
    await F6.moveCap(b, D(100)); const s = await tryTx([syncIx(b)], []); const c1 = await cfgOf(b);
    check("V6.N9.no-bump-with-only-dead-seniors", q.landed && l.landed && s.landed && c0.seniorShares === c0.seniorDead && c1.hwNav > c0.hwNav && c1.seniorClaim === c0.seniorClaim,
      `ss ${c0.seniorShares} sd ${c0.seniorDead}; hw ${c0.hwNav} -> ${c1.hwNav}; claim ${c0.seniorClaim} -> ${c1.seniorClaim}`);
  }
}

main().then(() => {
  const bad = rows.filter((r) => !r.ok);
  fs.writeFileSync(process.env.OUT_JSON ?? "/tmp/tranche-r5.json", JSON.stringify({ elf: ELF, rows, out, failed: bad.length }, null, 1));
  console.log(`\nELF_V ${ELF}: ${rows.length - bad.length} ok, ${bad.length} failed`);
  process.exit(bad.length ? 1 : 0);
}).catch((e) => { console.error("FATAL", e); process.exit(2); });
