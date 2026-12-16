/**
 * Council lean-earn-r7 rows (lane lean-earn-fix7, PROD-023): the two r7 veto scenarios and the A4 variant, on the leg
 * bed of tranche-r6-e2e.ts (a patched closed leg holds posPnl X; `realise` moves X into capital and clears it).
 * Each scenario must be REFUSED (1114) while posPnl is unrealised. After the posPnl is realised, the same launch must
 * land and move no value. Ported from the council seats' own files (seats/risk-evidence/risk-r7-outsider-e2e.ts,
 * seats/attacker-evidence/tranche-attacker-r7-e2e.ts), with the row expectations inverted to "refused".
 *  V1  Risk veto 1: an outside LP (Dave) deposits 6000 straight into PV. Alice requests all her senior shares. posPnl 400.
 *      V1a: Sync(spot)+LaunchBatch refused 1114 in an early and in the window's last slot (v6e: lands in the last slot).
 *      V1b-d: after the posPnl is realised the launch lands, Alice is paid her launch value, Dave gets no more than his
 *      pro-rata share of the posPnl, and the tranche holders keep the tranche's pro-rata part.
 *  V2  Attacker veto 2: Alice requests half her senior shares. posPnl 100. V2a: refused 1114 in the last slot x6
 *      (v6e: the asymmetric launch lands). V2b-c: the attacker's later steps (a 1 USDC dip, expiry CloseBatch, the
 *      posPnl realised, relaunch) on the launch that does land (after realising): Alice is paid at most her launch value.
 *  V3  Self-attack A3' (posPnl appearing AFTER a symmetric launch): launch; posPnl X appears on the leg; 1 USDC dip;
 *      expiry CloseBatch; X realised; relaunch; Alice completes. V3a: Alice is paid at most her ticket's PV shares'
 *      value at that time (she rides only her own PV shares). Numbers are printed (disclosed in SELF-ATTACK.md).
 *  G4  survivor udepositmono on real state: a 1-atom deposit that adds no tranche NAV is refused 1015 (G4a), a 10 USDC one lands (G4b).
 *  V4  A4 (council r7 #7): the state a symmetric Sync(spot) of slot s leaves (spotSlot = s; fixture, see the block),
 *      then posPnl appears (leg patch), then LaunchBatch alone in s. V4a: refused 1114 (v6f LaunchBatch posPnl check;
 *      v6d and v6e land). V4b control: the same sequence with no posPnl lands.
 */
import fs from "node:fs";
import { Keypair, SystemProgram } from "@solana/web3.js";
import { conn, TP, P, VA, funder, rows, check, tokBal, acct, patchAccount, say } from "./lib.js";
import { parsePvVault, parsePvReceipt, pvDeposit, PV_RECEIPT_SIZE } from "../../../work/percolator-cli-local/src/lean/index.js";
import * as F5 from "./flat.js";
import * as F6 from "./flat6.js";
import * as v6c from "../client/tranche.js";
import type { H } from "./flat.js";

const want = (tag: string) => !process.env.ONLY || new RegExp(`^(${process.env.ONLY})$`).test(tag);
const { D, MU, fmt, tryTx } = F5;
const Class = { senior: 0, junior: 1 };
const out: Record<string, string> = {};
const code = (x: { landed: boolean; code: string }) => (x.landed ? "landed" : x.code);

const CFG_SPOTSLOT = 720;
const LEG0 = 144, LEG_ACTIVE = 0, LEG_SIDE = 1, LEG_POSPNL = 64, PFL_LEGCOUNT = 4;
async function setLeg(b: F6.Bed6, posPnl: bigint) {
  await patchAccount(b.pfl, (x) => {
    x[LEG0 + LEG_ACTIVE] = posPnl > 0n ? 1 : 0; x[LEG0 + LEG_SIDE] = 0; x.writeBigUInt64LE(posPnl, LEG0 + LEG_POSPNL); x[PFL_LEGCOUNT] = posPnl > 0n ? 1 : 0;
  });
}
async function realise(b: F6.Bed6, X: bigint) { await F6.moveCap(b, X); await setLeg(b, 0n); }
async function slotNow() { return BigInt(await conn.getSlot("processed")); }
async function launchAt(b: F6.Bed6, pos: bigint, periods: number): Promise<{ landed: boolean; code: string; tries: string[]; codes: string[] }> {
  const tries: string[] = [], codes: string[] = [], prev = (pos + F6.LE - 1n) % F6.LE;
  for (let p = 0; p < periods; p++) {
    for (let i = 0; i < 2000; i++) { if ((await slotNow()) % F6.LE === prev) break; await new Promise((r) => setTimeout(r, 30)); }
    for (let i = 0; i < 2000; i++) { if ((await slotNow()) % F6.LE !== prev) break; await new Promise((r) => setTimeout(r, 10)); }
    const s0 = await slotNow();
    if (s0 % F6.LE !== pos) { tries.push(`missed(${s0 % F6.LE})`); continue; }
    const t = await tryTx([F6.syncIx(b), F6.launchIx(b)], []);
    tries.push(`${s0 % F6.LE}..${(await slotNow()) % F6.LE}:${code(t)}`); codes.push(code(t));
    if (t.landed) return { ...t, tries, codes };
  }
  return { landed: false, code: codes.length ? codes[codes.length - 1] : "none", tries, codes };
}
const all1114 = (r: { codes: string[] }) => r.codes.length > 0 && r.codes.every((c) => c === "1114");
async function bed(pvd: bigint) {
  const b = await F6.makeBed6({ pvd }); const hs = await F6.holders(b, ["Carol", "Bob", "Alice"]); const [Carol, Bob, Alice] = hs;
  for (const [h, c, a] of [[Bob, Class.junior, 400], [Carol, Class.senior, 800], [Alice, Class.senior, 800]] as [H, number, number][]) {
    const t = await F6.dep(b, h, c, D(a)); if (!t.landed) throw new Error(`deposit ${h.name} ${t.code}`);
  }
  return { b, hs, Carol, Bob, Alice };
}
async function pvState(b: F6.Bed6, rcpt: any) {
  const v = parsePvVault((await acct(b.vault))!), pf = (await acct(b.pfl))!, cap = pf.readBigUInt64LE(88) + pf.readBigUInt64LE(16);
  const dr = parsePvReceipt((await acct(rcpt))!);
  return { T: v.totalShares, cap, dSh: dr.shares, dVal: (dr.shares * cap * MU) / v.totalShares };
}
/** the attacker's tail (r7 veto 2 steps 2-4) on a launched batch: 1 USDC realised dip, stranger complete, expiry
 *  CloseBatch, optional posPnl realised, relaunch, owner complete. Returns what Alice was paid. */
async function attackTail(b: F6.Bed6, tk: Keypair, Alice: H, realiseX: bigint) {
  const c1 = await F6.cfgOf(b);
  await F6.moveCap(b, -D(1));
  await F6.waitSlot(c1.batchUnlock + 1n);
  const sp = await tryTx([F6.completeIx(b, tk.publicKey, Alice, Class.senior, false)], []);
  await F6.waitSlot(c1.batchUnlock + F6.XW + 2n);
  const cl = await tryTx([F6.closeIx(b)], []);
  if (realiseX > 0n) await realise(b, realiseX);
  const l2 = await F6.launch(b);
  const c2 = await F6.cfgOf(b);
  await F6.waitSlot(c2.batchUnlock + 1n);
  const pv = await pvState(b, b.receipt);
  const x = v6c.parseTicket((await acct(tk.publicKey))!)!.pvShares;
  const pvVal = (x * pv.cap) / pv.T;
  const pre = await tokBal(Alice.usdc);
  const cx = await tryTx([F6.completeIx(b, tk.publicKey, Alice, Class.senior, true)], [Alice.kp]);
  const paid = (await tokBal(Alice.usdc)) - pre;
  return { sp, cl, l2, cx, paid, pvVal, x };
}
const X1 = D(400), X2 = D(100);

async function main() {
  console.log(`r7 rows tranche ${TP.toBase58()} LE ${F6.LE} LW ${F6.LW}`);
  await F5.ensurePins();
  const last = F6.LW - 1n;

  if (want("V1")) {
    const { b, hs, Alice, Bob, Carol } = await bed(F6.PVD);
    const [Dave] = await F6.holders(b, ["Dave"], 7000);
    const rk = Keypair.generate();
    const dd = await tryTx([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: rk.publicKey, lamports: await F5.rent(PV_RECEIPT_SIZE), space: PV_RECEIPT_SIZE, programId: b.pvProg }),
      pvDeposit(b.pvProg, VA, { vault: b.vault, receipt: rk.publicKey, owner: Dave.kp.publicKey, vaultPortfolio: b.pfl, percolatorProgram: P, openLegMarkets: [], sourceToken: Dave.usdc, amount: D(6000), receiptSigner: true })], [Dave.kp, rk]);
    const qa = await F6.newTicket(b, Alice, Class.senior, await tokBal(Alice.tok[Class.senior]));
    if (!dd.landed || !qa.landed) throw new Error(`V1 setup: outsider deposit ${code(dd)}, request ${code(qa)}`);
    await setLeg(b, X1);
    const w0 = await F6.world6(b, hs), p0 = await pvState(b, rk.publicKey);
    say(`V1 pre: T ${p0.T} cap ${p0.cap} R ${w0.R} Dave ${p0.dSh} sh; claim ${w0.C} nav ${w0.nav}; posPnl ${fmt(X1 * MU)}`);
    const e = await launchAt(b, 1n, 2);
    const l = await launchAt(b, last, 6);
    check("V1a.outsider-bed-launch-refused-while-posPnl-unrealised", !e.landed && all1114(e) && !l.landed && all1114(l),
      `slot%LE 1 [${e.tries.join(" ")}]; last slot [${l.tries.join(" ")}]`);
    // the rest runs on whichever launch lands (on v6e the asymmetric one, as in the Risk seat's repro)
    if (!l.landed) await realise(b, X1);
    const l2 = l.landed ? l : await F6.launch(b);
    const c0 = await F6.cfgOf(b);
    await tryTx([F6.materializeIx(b, qa.tk!.kp.publicKey, Alice)], []);
    const tk = v6c.parseTicket((await acct(qa.tk!.kp.publicKey))!)!;
    if (l.landed) await realise(b, X1);
    await F6.waitSlot(c0.batchUnlock + 1n);
    const pre = await tokBal(Alice.usdc);
    const x = await tryTx([F6.completeIx(b, qa.tk!.kp.publicKey, Alice, Class.senior, true)], [Alice.kp]);
    const paid = (await tokBal(Alice.usdc)) - pre;
    await tryTx([F6.syncIx(b, false)], []);
    const w2 = await F6.world6(b, hs), p2 = await pvState(b, rk.publicKey);
    // value from before the posPnl was realised to the end: Dave's PV value; the tranche holders' value (cash, shares, tickets)
    const dGain = p2.dVal - p0.dVal, dFair = (X1 * MU * p0.dSh) / p0.T, trFair = (X1 * MU * (p0.T - p0.dSh)) / p0.T;
    const hGain = hs.reduce((a, h) => a + (w2.vals.get(h.name)! - w0.vals.get(h.name)!), 0n); // vals include cash
    check("V1b.after-realising-the-launch-lands-and-pays-the-claim", l2.landed && x.landed && paid <= tk.claim && tk.claim - paid <= 2n && tk.claim * 10000n >= tk.shares * 9999n,
      `launch ${code(l2)}; Alice ${tk.shares} senior shares, launch value ${tk.claim}, paid ${paid} (complete ${code(x)})`);
    check("V1c.outsider-gets-no-more-than-pro-rata-of-posPnl", dGain - dFair <= 2n * MU, `Dave +${fmt(dGain)} vs pro-rata ${fmt(dFair)}: excess ${fmt(dGain - dFair)}`);
    // tolerance: PV's dead shares and the classes' dead shares take their pro-rata part (no holder owns them): <= 0.001%
    check("V1d.tranche-holders-keep-the-tranche-part", trFair - hGain <= 3n * MU + trFair / 100000n,
      `tranche part ${fmt(trFair)}; holders +${fmt(hGain)} (Bob ${fmt(w2.vals.get("Bob")! - w0.vals.get("Bob")!)}, Carol ${fmt(w2.vals.get("Carol")! - w0.vals.get("Carol")!)}, Alice incl. cash); short ${fmt(trFair - hGain)}`);
    out.V1 = `Dave excess ${fmt(dGain - dFair)}; holders ${fmt(hGain)} of ${fmt(trFair)}; Alice paid ${paid}/${tk.claim}`;
  }

  if (want("V2")) {
    const { b, hs, Alice } = await bed(F6.PVD);
    const qa = await F6.newTicket(b, Alice, Class.senior, (await tokBal(Alice.tok[Class.senior])) / 2n);
    if (!qa.landed) throw new Error(`V2 request ${qa.code}`);
    const tkA = qa.tk!;
    await setLeg(b, X2);
    const w0 = await F6.world6(b, hs);
    const l1 = await launchAt(b, last, 6);
    check("V2a.asym-launch-refused-in-the-last-slot", !l1.landed && all1114(l1), `posPnl ${fmt(X2 * MU)}, last slot [${l1.tries.join(" ")}]`);
    if (!l1.landed) { await realise(b, X2); const l = await F6.launch(b); if (!l.landed) say(`V2 realised launch ${code(l)}`); }
    await tryTx([F6.materializeIx(b, tkA.kp.publicKey, Alice)], []);
    const launchVal = v6c.parseTicket((await acct(tkA.kp.publicKey))!)!.claim;
    const t = await attackTail(b, tkA.kp, Alice, l1.landed ? X2 : 0n);
    const w1 = await F6.world6(b, hs);
    check("V2b.attacker-tail-steps-run", t.cl.landed && t.l2.landed && t.cx.landed, `stranger in dip ${code(t.sp)}; expiry close ${code(t.cl)}; relaunch ${code(t.l2)}; complete ${code(t.cx)}`);
    check("V2c.exiter-paid-at-most-the-launch-value", t.cx.landed && t.paid <= launchVal,
      `Alice paid ${t.paid} vs launch value ${launchVal}: over ${t.paid - launchVal} atoms`);
    say(`V2 deltas: ${F6.deltas(w0, w1, hs)} (posPnl ${fmt(X2 * MU)} minus a 1 USDC dip)`);
    out.V2 = `paid ${t.paid} launch ${launchVal}`;
  }

  if (want("V3")) {
    const { b, hs, Alice } = await bed(F6.PVD);
    const qa = await F6.newTicket(b, Alice, Class.senior, (await tokBal(Alice.tok[Class.senior])) / 2n);
    if (!qa.landed) throw new Error(`V3 request ${qa.code}`);
    const l = await F6.launch(b);
    await tryTx([F6.materializeIx(b, qa.tk!.kp.publicKey, Alice)], []);
    const launchVal = v6c.parseTicket((await acct(qa.tk!.kp.publicKey))!)!.claim;
    const w0 = await F6.world6(b, hs);
    await setLeg(b, X2); // posPnl appears after the symmetric launch
    const t = await attackTail(b, qa.tk!.kp, Alice, X2);
    const w1 = await F6.world6(b, hs);
    check("V3a.exiter-paid-at-most-her-pv-shares-value", l.landed && t.cx.landed && t.paid <= t.pvVal,
      `launch ${code(l)}; close ${code(t.cl)}; relaunch ${code(t.l2)}; Alice paid ${t.paid} vs PV value of her ${t.x} PV shares ${t.pvVal}; launch value ${launchVal}`);
    say(`V3 (A3') deltas after the launch: ${F6.deltas(w0, w1, hs)}; Alice cash ${fmt(t.paid * MU)} for a launch value of ${fmt(launchVal * MU)}`);
    out.V3 = `paid ${t.paid} pvVal ${t.pvVal} launch ${launchVal}; ${F6.deltas(w0, w1, hs)}`;
  }

  if (want("V4")) {
    const { b, Alice } = await bed(F6.PVD);
    const qa = await F6.newTicket(b, Alice, Class.senior, (await tokBal(Alice.tok[Class.senior])) / 2n);
    if (!qa.landed) throw new Error(`V4 request ${qa.code}`);
    // the state a SYMMETRIC Sync(spot) of slot s leaves: spotSlot = s (744 = v6e's spotAsym stays 0). Two confirmed
    // transactions do not fit in one surfpool slot, so the Sync's write is the fixture; posPnl then appears (leg patch)
    // and LaunchBatch is sent alone in s. Only tries answered inside s count.
    const run = async (posPnl: bigint, n: number) => {
      const tries: string[] = [], codes: string[] = [];
      for (let k = 0; k < 12 && codes.length < n; k++) {
        await F6.waitWindow6();
        let target = (await slotNow()) + 3n; while (target % F6.LE >= F6.LW - 1n) target++;
        await patchAccount(b.cfg, (x) => { x.writeBigUInt64LE(target, CFG_SPOTSLOT); x.writeBigUInt64LE(0n, 744); });
        await setLeg(b, posPnl);
        for (let i = 0; i < 2000; i++) { if ((await slotNow()) >= target) break; await new Promise((r) => setTimeout(r, 10)); }
        const s1 = await slotNow();
        const t = s1 === target ? await tryTx([F6.launchIx(b)], []) : null;
        if (!t) { tries.push(`miss(${s1 - target})`); continue; }
        tries.push(`${target % F6.LE}:${code(t)}`); codes.push(code(t));
        if (t.landed) break;
      }
      await setLeg(b, 0n);
      return { tries, codes };
    };
    const a = await run(X2, 3);
    check("V4a.launch-alone-after-a-sym-spot-sync-refused-when-posPnl-appears", a.codes.length > 0 && a.codes.every((c) => c === "1114"),
      `spotSlot = s as a symmetric Sync(spot) of s leaves it, then posPnl ${fmt(X2 * MU)}, then LaunchBatch alone in s: [${a.tries.join(" ")}]`);
    const c = await run(0n, 1);
    check("V4b.control-same-sequence-without-posPnl-lands", c.codes.includes("landed"), `[${c.tries.join(" ")}]`);
  }
  if (want("G4")) {
    // G4 (council r7 #4): Deposit's `navPost > navPre` guard (survivor udepositmono) on real state: an outside LP holds 75%
    // of PV and the vault has a realised 5% loss (PV share price 0.95 atom). A 1-atom deposit mints floor(1*T/cap) = 1 PV
    // share, but floor((R+1)*(cap+1)/(T+1)) = floor(R*cap/T): the tranche NAV does not rise, so no class share can be paid.
    const { b, hs, Bob } = await bed(F6.PVD);
    const [Dave] = await F6.holders(b, ["Dave"], 7000);
    const rk = Keypair.generate();
    const dd = await tryTx([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: rk.publicKey, lamports: await F5.rent(PV_RECEIPT_SIZE), space: PV_RECEIPT_SIZE, programId: b.pvProg }),
      pvDeposit(b.pvProg, VA, { vault: b.vault, receipt: rk.publicKey, owner: Dave.kp.publicKey, vaultPortfolio: b.pfl, percolatorProgram: P, openLegMarkets: [], sourceToken: Dave.usdc, amount: D(6000), receiptSigner: true })], [Dave.kp, rk]);
    if (!dd.landed) throw new Error(`G4 outsider deposit ${code(dd)}`);
    await F6.moveCap(b, -D(400));
    const w0 = await F6.world6(b, hs), u0 = await tokBal(Bob.usdc), j0 = await tokBal(Bob.tok[Class.junior]);
    const pv = await pvState(b, b.receipt);
    const m = (1n * pv.T) / pv.cap, pre = (w0.R * pv.cap) / pv.T, post = ((w0.R + m) * (pv.cap + 1n)) / (pv.T + m);
    const d1 = await F6.dep(b, Bob, Class.junior, 1n);
    const u1 = await tokBal(Bob.usdc), j1 = await tokBal(Bob.tok[Class.junior]);
    check("G4a.one-atom-deposit-that-adds-no-NAV-refused", !d1.landed && d1.code === "1015" && u1 === u0 && j1 === j0,
      `T ${pv.T} cap ${pv.cap} R ${w0.R}: PV mints ${m}, NAV ${pre} -> ${post}; deposit 1 atom: ${code(d1)}; Bob USDC ${u1 - u0}, junior shares ${j1 - j0}`);
    const d2 = await F6.dep(b, Bob, Class.junior, D(10));
    check("G4b.control-10-usdc-deposit-lands", d2.landed && (await tokBal(Bob.tok[Class.junior])) > j0, `deposit 10 USDC: ${code(d2)}`);
  }
}

main().then(() => {
  const bad = rows.filter((r) => !r.ok);
  fs.writeFileSync(process.env.OUT_JSON ?? "/tmp/tranche-r7.json", JSON.stringify({ rows, out, failed: bad.length }, null, 1));
  console.log(`\nr7: ${rows.length - bad.length} ok, ${bad.length} failed`);
  process.exit(bad.length ? 1 : 0);
}).catch((e) => { console.error("FATAL", e); process.exit(2); });
