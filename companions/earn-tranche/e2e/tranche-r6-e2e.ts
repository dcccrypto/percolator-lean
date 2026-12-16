/**
 * Council lean-earn-r6 rows (lane lean-earn-fix6): the posPnl launch gate (finding 1) on a LEG BED.
 * Leg bed = the flat6 bed plus a patched CLOSED leg (active = 1, side = FLAT, posPnl = X) in the vault Portfolio. Toly's
 * PV sums posPnl over every active leg and checks freshness only for non-flat sides (PV-d8dee78:714-735), so PV and the
 * tranche see `navDep = totCap + X > totCap` with no market accounts. This is the state of a closed winning leg whose
 * posPnl is not yet realised (the loser has not paid in). Realising it (`realise`) moves X into the Portfolio capital,
 * the Dex totals and the SPL vault (the flat.ts `moveCap` fixture), then clears the leg. Fixture, like `moveCap`.
 *  LP0  the fixture: PV refuses a deposit (Issue #121 rule) while the leg holds posPnl; Sync without spot lands.
 *  LP1  PV delay 6 (snapshot): Sync(spot)+LaunchBatch with posPnl > 0 is refused 1114 in an early window slot (LP1b),
 *       lands in the window's LAST slot (LP1a; RED on the r6-reviewed ELF 2b2933ab: 1114 there), moves no value (LP1c),
 *       and after the posPnl is realised each exiter is paid at most its launch value while the stayers keep the posPnl
 *       (LP1d/LP1e; theorem `snap_paid_le_launch`).
 *  LP3  PV delay 6, seniors impaired at PV's withdrawal NAV only because of the unrealised posPnl (a realised loss of
 *       500, posPnl +500; claim 1600): the last-slot exception is refused (LP3a, 1114; self-attack v6e: it would price
 *       the seniors as impaired), and once the posPnl is realised the launch prices Alice's senior ticket at the claim
 *       (LP3c). LP3b: LaunchBatch re-checks `nav >= claim` on an asymmetric spot sync of the same slot (fixture: cfg
 *       spotSlot / spotAsym patched as such a Sync leaves them, then LaunchBatch alone in that slot: 1114). LP3d: Sync(spot)
 *       alone in the last slot is refused 1114 by Sync's own `nav >= claim` term.
 *  LP2  PV delay 0 (no snapshot): refused 1114 in an early and in the last window slot (LP2a; every slot: theorem `posGate_nosnap`; the exact residual: no time
 *       bound while posPnl is unrealised); a senior may still cancel (LP2b, escrow back exactly), a junior may not
 *       without a skip (LP2c, 1108); once the posPnl is realised the launch lands (LP2d).
 */
import fs from "node:fs";
import { conn, TP, rows, check, tokBal, acct, patchAccount, say } from "./lib.js";
import * as F5 from "./flat.js";
import * as F6 from "./flat6.js";
import * as v6c from "../client/tranche.js";
import type { H } from "./flat.js";

const want = (tag: string) => !process.env.ONLY || new RegExp(`^(${process.env.ONLY})$`).test(tag);
const { D, MU, fmt, tryTx } = F5;
const Class = { senior: 0, junior: 1 };
const out: Record<string, string> = {};
const code = (x: { landed: boolean; code: string }) => (x.landed ? "landed" : x.code);
const eq = (x: bigint, y: bigint, tol: bigint) => (x > y ? x - y : y - x) <= tol;

// Portfolio layout (Toly's Layout.lean): header 144 B, legs of 104 B; leg: active @0, side @1, posPnl @64; legCount @4
const CFG_SPOTSLOT = 720, CFG_SPOTASYM = 744;
const LEG0 = 144, LEG_ACTIVE = 0, LEG_SIDE = 1, LEG_POSPNL = 64, PFL_LEGCOUNT = 4;
async function setLeg(b: F6.Bed6, posPnl: bigint) {
  await patchAccount(b.pfl, (x) => {
    x[LEG0 + LEG_ACTIVE] = posPnl > 0n ? 1 : 0; x[LEG0 + LEG_SIDE] = 0; x.writeBigUInt64LE(posPnl, LEG0 + LEG_POSPNL); x[PFL_LEGCOUNT] = posPnl > 0n ? 1 : 0;
  });
}
/** the loser pays in: X moves into capital (with the Dex totals and the SPL vault), the closed leg is cleared */
async function realise(b: F6.Bed6, X: bigint) { await F6.moveCap(b, X); await setLeg(b, 0n); }

async function holders(b: F6.Bed6, names: string[], usdc = 5000) { return F6.holders(b, names, usdc); }
async function slotNow() { return BigInt(await conn.getSlot("processed")); }
/** Sync(spot)+LaunchBatch sent as soon as `slot % LE == pos` (from the slot before), once per launch period, for
 *  `periods` periods or until it lands. Every try is recorded as `<slot%LE at send>..<slot%LE after>:<result>`. */
async function launchAt(b: F6.Bed6, pos: bigint, periods: number, syncOnly = false): Promise<{ landed: boolean; code: string; tries: string[]; codes: string[] }> {
  const tries: string[] = [], codes: string[] = [], prev = (pos + F6.LE - 1n) % F6.LE;
  for (let p = 0; p < periods; p++) {
    for (let i = 0; i < 2000; i++) { if ((await slotNow()) % F6.LE === prev) break; await new Promise((r) => setTimeout(r, 30)); }
    for (let i = 0; i < 2000; i++) { if ((await slotNow()) % F6.LE !== prev) break; await new Promise((r) => setTimeout(r, 10)); }
    const s0 = await slotNow();
    if (s0 % F6.LE !== pos) { tries.push(`missed(${s0 % F6.LE})`); continue; }
    const t = await tryTx(syncOnly ? [F6.syncIx(b)] : [F6.syncIx(b), F6.launchIx(b)], []);
    tries.push(`${s0 % F6.LE}..${(await slotNow()) % F6.LE}:${code(t)}`); codes.push(code(t));
    if (t.landed) return { ...t, tries, codes };
  }
  return { landed: false, code: codes.length ? codes[codes.length - 1] : "none", tries, codes };
}
const all1114 = (r: { codes: string[] }) => r.codes.length > 0 && r.codes.every((c) => c === "1114");
async function setup(pvd: bigint) {
  const b = await F6.makeBed6({ pvd }); const hs = await holders(b, ["Carol", "Bob", "Alice"]); const [Carol, Bob, Alice] = hs;
  for (const [h, c, a] of [[Bob, Class.junior, 400], [Carol, Class.senior, 800], [Alice, Class.senior, 800]] as [H, number, number][]) {
    const t = await F6.dep(b, h, c, D(a)); if (!t.landed) throw new Error(`deposit ${h.name} ${t.code}`);
  }
  const qa = await F6.newTicket(b, Alice, Class.senior, (await tokBal(Alice.tok[Class.senior])) / 2n);
  const qb = await F6.newTicket(b, Bob, Class.junior, (await tokBal(Bob.tok[Class.junior])) / 4n);
  if (!qa.landed || !qb.landed) throw new Error(`requests ${qa.code} ${qb.code}`);
  return { b, hs, Carol, Bob, Alice, qa: qa.tk!, qb: qb.tk! };
}
const X = D(100); // 100 USDC of unrealised posPnl on a 2000 USDC vault

async function main() {
  console.log(`r6 rows tranche ${TP.toBase58()} LE ${F6.LE} LW ${F6.LW}`);
  await F5.ensurePins();
  const last = F6.LW - 1n;

  if (want("LP0")) {
    const { b, Carol } = await setup(F6.PVD);
    await setLeg(b, X);
    const d = await F6.dep(b, Carol, Class.senior, D(10));
    const s = await tryTx([F6.syncIx(b, false)], []);
    check("LP0.fixture-pv-sees-the-posPnl", !d.landed && s.landed, `deposit with posPnl ${fmt(X * MU)}: ${code(d)} (PV Issue #121 rule); Sync without spot: ${code(s)}`);
  }

  if (want("LP1")) {
    const { b, hs, Carol, Bob, Alice, qa, qb } = await setup(F6.PVD);
    await setLeg(b, X);
    // LP1b: an early window slot (not the last) with posPnl > 0
    const e = await launchAt(b, 1n, 3);
    check("LP1b.snapshot-early-window-slot-refused", !e.landed && all1114(e), `slot%LE 1: [${e.tries.join(" ")}]`);
    const w0 = await F6.world6(b, hs);
    const l = await launchAt(b, last, 6);
    const c0 = await F6.cfgOf(b);
    check("LP1a.snapshot-last-window-slot-launches-with-posPnl", l.landed && c0.batchActive === 1n && c0.pendS === 0n && c0.pendJ === 0n && c0.tktPv > 0n && c0.batchLaunchSlot % F6.LE === last,
      `slot%LE ${last}: ${code(l)} [${l.tries.join(" ")}]; batchActive ${c0.batchActive} tktPv ${c0.tktPv} launch slot%LE ${c0.batchLaunchSlot % F6.LE}`);
    if (!l.landed) { out.LP1 = `launch ${l.code}`; } else {
      const w1 = await F6.world6(b, hs);
      check("LP1c.posPnl-launch-moves-no-value-between-holders", hs.every((h) => eq(w1.vals.get(h.name)! - w0.vals.get(h.name)!, 0n, 3n * MU)), F6.deltas(w0, w1, hs));
      const launchVal: Record<string, bigint> = {}, xs: Record<string, bigint> = {}, tShares: Record<string, bigint> = {};
      for (const [h, q] of [[Alice, qa], [Bob, qb]] as [H, typeof qa][]) {
        const m = await tryTx([F6.materializeIx(b, q.kp.publicKey, h)], []);
        const tk = v6c.parseTicket((await acct(q.kp.publicKey))!)!;
        launchVal[h.name] = tk.claim; xs[h.name] = tk.pvShares; tShares[h.name] = tk.shares;
        if (!m.landed) say(`materialize ${h.name} ${m.code}`);
      }
      // the posPnl is realised after the launch: PV's live value of the queue rises above its snapshot cap
      const w1m = await F6.world6(b, hs);
      await realise(b, X);
      const w2 = await F6.world6(b, hs);
      await F6.waitSlot(c0.batchUnlock + 1n);
      const paid: Record<string, bigint> = {}, ok: Record<string, boolean> = {};
      for (const [h, q] of [[Alice, qa], [Bob, qb]] as [H, typeof qa][]) {
        const pre = await tokBal(h.usdc);
        const x = await tryTx([F6.completeIx(b, q.kp.publicKey, h, q.cls, true)], [h.kp]);
        paid[h.name] = (await tokBal(h.usdc)) - pre; ok[h.name] = x.landed;
        if (!x.landed) say(`complete ${h.name} ${x.code}`);
      }
      check("LP1d.exiters-paid-at-most-the-launch-value", ["Alice", "Bob"].every((n) => ok[n] && paid[n] > 0n && paid[n] <= launchVal[n]),
        `Alice paid ${paid.Alice} <= launch value ${launchVal.Alice} (x ${xs.Alice}); Bob paid ${paid.Bob} <= launch value ${launchVal.Bob} (x ${xs.Bob})`);
      // who got the realised posPnl: the class holders (Carol, and Alice's and Bob's remaining shares), not the tickets
      const gain = hs.reduce((a, h) => a + (w2.vals.get(h.name)! - w1m.vals.get(h.name)!), 0n);
      const tGain = hs.reduce((a, h) => a + (w2.parts.get(h.name)!.tv - w1m.parts.get(h.name)!.tv), 0n);
      const own = (X * MU * w2.R) / w2.T;
      check("LP1e.stayers-keep-the-posPnl", tGain <= 2n * MU && eq(gain, own, 2n * MU + own / 10000n),
        `realised ${fmt(X * MU)}: tranche part ${fmt(own)}; holders +${fmt(gain)} (tickets ${fmt(tGain)}); Carol +${fmt(w2.vals.get("Carol")! - w1m.vals.get("Carol")!)}`);
      // the exiters' forfeit: their ticket shares at the per-share class gain the stayers got (no value moves at launch)
      const sS = await tokBal(Carol.tok[Class.senior]), sJ = await tokBal(Bob.tok[Class.junior]);
      const perS = (w2.parts.get("Carol")!.sv - w1m.parts.get("Carol")!.sv) / (sS === 0n ? 1n : sS), perJ = (w2.parts.get("Bob")!.jv - w1m.parts.get("Bob")!.jv) / (sJ === 0n ? 1n : sJ);
      const fA = perS * tShares.Alice, fB = perJ * tShares.Bob;
      say(`LP1 forfeit: Alice ${fmt(fA)} USDC (${tShares.Alice} senior shares), Bob ${fmt(fB)} USDC (${tShares.Bob} junior shares) of the ${fmt(X * MU)} posPnl; deltas ${F6.deltas(w1m, w2, hs)}`);
      out.LP1forfeit = `Alice ${fmt(fA)} Bob ${fmt(fB)}`;
      out.LP1 = `paid A ${paid.Alice}/${launchVal.Alice} B ${paid.Bob}/${launchVal.Bob}; gain ${fmt(gain)} tickets ${fmt(tGain)}`;
    }
  }

  if (want("LP3")) {
    const { b, Alice, qa } = await setup(F6.PVD);
    const L = D(500);
    await F6.moveCap(b, -L); await setLeg(b, L);   // realised loss 500, unrealised gain 500: nav 1500 < claim 1600 < true 2000
    const c0 = await F6.cfgOf(b), w0 = await F6.world6(b, []);
    const e = await launchAt(b, last, 3);
    check("LP3a.impaired-looking-seniors-no-last-slot-exception", !e.landed && all1114(e) && w0.nav < c0.seniorClaim,
      `nav ${w0.nav} < claim ${c0.seniorClaim}, posPnl ${L}: last slot [${e.tries.join(" ")}]`);
    // LP3d: Sync(spot) alone in the last slot is refused too (Sync's own `nav >= claim` term, not only LaunchBatch's re-check)
    const so = await launchAt(b, last, 3, true);
    check("LP3d.sync-alone-refused-on-impaired-looking-seniors", !so.landed && all1114(so), `Sync(spot) alone, last slot: [${so.tries.join(" ")}]`);
    // LP3b: the state a Sync(spot) of slot s leaves with posPnl > 0 (spotSlot = s, spotAsym = 1), then LaunchBatch alone in s
    const tries: string[] = []; let landed = false;
    for (let p = 0; p < 4 && !landed; p++) {
      let s0 = await slotNow(); let target = s0 + 3n; while (target % F6.LE !== last) target++;
      await patchAccount(b.cfg, (x) => { x.writeBigUInt64LE(target, CFG_SPOTSLOT); x.writeBigUInt64LE(1n, CFG_SPOTASYM); });
      for (let i = 0; i < 2000; i++) { if ((await slotNow()) >= target) break; await new Promise((r) => setTimeout(r, 10)); }
      const sNow = await slotNow();
      const t = await tryTx([F6.launchIx(b)], []); tries.push(`${sNow - target}:${code(t)}`); landed = t.landed;
    }
    check("LP3b.launch-rechecks-unimpaired-on-an-asymmetric-sync", !landed && tries.every((t) => t.endsWith(":1114")), `LaunchBatch alone at the patched spot slot: [${tries.join(" ")}]`);
    await patchAccount(b.cfg, (x) => { x.writeBigUInt64LE(0n, CFG_SPOTSLOT); x.writeBigUInt64LE(0n, CFG_SPOTASYM); });
    await realise(b, L);
    const l = await F6.launch(b);
    await tryTx([F6.materializeIx(b, qa.kp.publicKey, Alice)], []);
    const tk = v6c.parseTicket((await acct(qa.kp.publicKey))!)!;
    check("LP3c.after-realising-the-senior-ticket-is-priced-at-the-claim", l.landed && tk.claim * 10000n >= tk.shares * 9999n, `launch ${code(l)}; Alice ${tk.shares} senior shares launched at value ${tk.claim}`);
  }

  if (want("LP2")) {
    const { b, Alice, Bob, qa, qb } = await setup(0n);
    await setLeg(b, X);
    const e = await launchAt(b, 1n, 2);
    const l = await launchAt(b, last, 4);
    check("LP2a.no-snapshot-refused-early-and-last-window-slot", !e.landed && all1114(e) && !l.landed && all1114(l),
      `PV delay 0, posPnl ${fmt(X * MU)}: slot%LE 1 ${code(e)} [${e.tries.join(" ")}]; last slot ${code(l)} [${l.tries.join(" ")}]`);
    const sh0 = await tokBal(Alice.tok[Class.senior]), esc = v6c.parseTicket((await acct(qa.kp.publicKey))!)!.shares;
    const ca = await tryTx([F6.cancelIx(b, qa.kp.publicKey, Alice, Class.senior)], [Alice.kp]);
    const sh1 = await tokBal(Alice.tok[Class.senior]);
    check("LP2b.senior-may-cancel-while-stalled", ca.landed && sh1 - sh0 === esc, `cancel ${code(ca)}; shares back ${sh1 - sh0} == escrow ${esc}`);
    const cb = await tryTx([F6.cancelIx(b, qb.kp.publicKey, Bob, Class.junior)], [Bob.kp]);
    check("LP2c.junior-may-not-cancel-without-a-skip", !cb.landed && cb.code === "1108", `junior cancel ${code(cb)}`);
    await realise(b, X);
    const l2 = await F6.launch(b);
    const c = await F6.cfgOf(b);
    check("LP2d.launch-lands-once-the-posPnl-is-realised", l2.landed && c.batchActive === 1n && c.pendJ === 0n, `launch ${code(l2)} batchActive ${c.batchActive} pendJ ${c.pendJ} tktPv ${c.tktPv}`);
  }
}

main().then(() => {
  const bad = rows.filter((r) => !r.ok);
  fs.writeFileSync(process.env.OUT_JSON ?? "/tmp/tranche-r6.json", JSON.stringify({ rows, out, failed: bad.length }, null, 1));
  console.log(`\nr6: ${rows.length - bad.length} ok, ${bad.length} failed`);
  process.exit(bad.length ? 1 : 0);
}).catch((e) => { console.error("FATAL", e); process.exit(2); });
