/**
 * Council lean-earn-r6 finding 2 (G8), lane lean-earn-fix6: CORRUPTED-STATE rows for two fail-closed assertions that no
 * honest state reaches (so no economic row can kill their mutants). Each row patches ONE ledger word so the assertion's
 * condition is true, then requires the assertion's OWN error code and no value moved. A mutant without the assertion
 * fails later with another code (PV's, or an arithmetic one) or pays: the row turns RED. These rows show the guard is
 * live code with the stated code; they do NOT show the state is reachable (it is not, by the invariants named per row).
 *  CS1  CompleteExit `pend > 0 && x <= pend` (1106): honest invariant pvQueued == tktPv >= x while a batch is open
 *       (recordPvState after every PV CPI, checkPvState 1109). Fixture: receipt pending and cfg.pvQueued = x - 1.
 *       Without the guard PV refuses the burn itself (PV-d8dee78:892-897, withdrawExceedsRequest 513).
 *  CS2  ClaimSettled `x <= extSharesRem` (1011): honest invariant extSharesRem = sum of the open settled tickets' x.
 *       Fixture: cfg.extSharesRem = x - 1 after a final external settle.
 */
import fs from "node:fs";
import { Keypair, SystemProgram } from "@solana/web3.js";
import { createInitializeAccount3Instruction, TOKEN_PROGRAM_ID } from "@solana/spl-token";
import { TP, MINT, funder, rows, check, tokBal, acct, patchAccount } from "./lib.js";
import * as F5 from "./flat.js";
import * as F6 from "./flat6.js";
import * as v6c from "../client/tranche.js";

const want = (tag: string) => !process.env.ONLY || new RegExp(`^(${process.env.ONLY})$`).test(tag);
const { D, tryTx, rent } = F5;
const Class = { senior: 0, junior: 1 };
const code = (x: { landed: boolean; code: string }) => (x.landed ? "landed" : x.code);
const CFG_PVQUEUED = 608, CFG_EXTSHREM = 640, REC_SHARES = 72, REC_PEND = 88, REC_ECAP = 120, V_TOTSH = 152, V_TOTPEND = 296, TOK_AMOUNT = 64;

async function bed() {
  const b = await F6.makeBed6(); const hs = await F6.holders(b, ["Carol", "Bob", "Alice", "Dan"]); const [Carol, Bob, Alice, Dan] = hs;
  for (const [h, c, a] of [[Bob, Class.junior, 400], [Carol, Class.senior, 800], [Alice, Class.senior, 600], [Dan, Class.senior, 200]] as const) {
    const t = await F6.dep(b, h, c, D(a)); if (!t.landed) throw new Error(`deposit ${h.name} ${t.code}`);
  }
  const qa = await F6.newTicket(b, Alice, Class.senior, await tokBal(Alice.tok[Class.senior]));
  const qd = await F6.newTicket(b, Dan, Class.senior, await tokBal(Dan.tok[Class.senior]));
  const l = await F6.launch(b); if (!l.landed) throw new Error(`launch ${l.code}`);
  const c0 = await F6.cfgOf(b);
  for (const [h, q] of [[Alice, qa], [Dan, qd]] as const) await tryTx([F6.materializeIx(b, q.tk!.kp.publicKey, h)], []);
  await F6.waitSlot(c0.batchUnlock + 1n);
  return { b, hs, Alice, Dan, qa: qa.tk!, qd: qd.tk! };
}

async function main() {
  console.log(`r6x corrupted-state rows tranche ${TP.toBase58()}`);
  await F5.ensurePins();
  if (want("CS1")) {
    const { b, Alice, qa } = await bed();
    const x = v6c.parseTicket((await acct(qa.kp.publicKey))!)!.pvShares;
    await patchAccount(b.receipt, (r) => r.writeBigUInt64LE(x - 1n, REC_PEND));
    await patchAccount(b.cfg, (c) => c.writeBigUInt64LE(x - 1n, CFG_PVQUEUED));
    const pre = await tokBal(Alice.usdc);
    const t = await tryTx([F6.completeIx(b, qa.kp.publicKey, Alice, Class.senior, true)], [Alice.kp]);
    const got = (await tokBal(Alice.usdc)) - pre;
    check("CS1.complete-over-the-queue-fails-closed-1106", !t.landed && t.code === "1106" && got === 0n, `ticket x ${x}, receipt pending patched to ${x - 1n}: ${code(t)}; Alice +${got}`);
  }
  if (want("CS2")) {
    const { b, Alice, Dan, qa } = await bed();
    // the upstream Op 9 fixture of the r5 suite (OP9g): the whole queue burned, min(live, exitCap) paid to a PDA-owned
    // account, then swept into cashTok, so the settled ledger is final
    const rb = (await acct(b.receipt))!; const pend = rb.readBigUInt64LE(REC_PEND), ecap = rb.readBigUInt64LE(REC_ECAP);
    const w = await F6.world6(b, [Alice, Dan]); const live = (pend * w.cap) / w.T, pay = live < ecap ? live : ecap;
    const stray = Keypair.generate();
    await tryTx([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: stray.publicKey, lamports: await rent(165), space: 165, programId: TOKEN_PROGRAM_ID }),
      createInitializeAccount3Instruction(stray.publicKey, MINT, b.pda)], [stray]);
    await patchAccount(b.receipt, (r) => { r.writeBigUInt64LE(r.readBigUInt64LE(REC_SHARES) - pend, REC_SHARES); r.writeBigUInt64LE(0n, REC_PEND); r.writeBigUInt64LE(0n, REC_ECAP); });
    await patchAccount(b.vault, (v) => { v.writeBigUInt64LE(v.readBigUInt64LE(V_TOTSH) - pend, V_TOTSH); const tp = v.readBigUInt64LE(V_TOTPEND); v.writeBigUInt64LE(tp >= pend ? tp - pend : 0n, V_TOTPEND); });
    await F5.moveCap(b as any, -pay);
    await patchAccount(stray.publicKey, (s) => s.writeBigUInt64LE(s.readBigUInt64LE(TOK_AMOUNT) + pay, TOK_AMOUNT));
    const s = await tryTx([F6.syncIx(b)], []);
    const sw = await tryTx([F6.sweepIx(b, stray.publicKey)], []);
    let c1 = await F6.cfgOf(b);
    if (c1.extActive !== 2n) { await F6.waitSlot(c1.extSlot + F6.WD + F6.XW + 2n); await tryTx([F6.syncIx(b, false)], []); c1 = await F6.cfgOf(b); }
    const x = v6c.parseTicket((await acct(qa.kp.publicKey))!)!.pvShares;
    await patchAccount(b.cfg, (c) => c.writeBigUInt64LE(x - 1n, CFG_EXTSHREM));
    const pre = await tokBal(Alice.usdc);
    const t = await tryTx([F6.claimIx(b, qa.kp.publicKey, Alice)], []);
    const got = (await tokBal(Alice.usdc)) - pre;
    const c2 = await F6.cfgOf(b);
    check("CS2.claim-over-the-settled-shares-fails-closed-1011", s.landed && sw.landed && !t.landed && t.code === "1011" && got === 0n,
      `sync ${code(s)} sweep ${code(sw)} ext ${c1.extActive} (final ${c2.extActive}); ticket x ${x}, extSharesRem patched to ${x - 1n}: ${code(t)}; Alice +${got}`);
  }
}

main().then(() => {
  const bad = rows.filter((r) => !r.ok);
  fs.writeFileSync(process.env.OUT_JSON ?? "/tmp/tranche-r6x.json", JSON.stringify({ rows, failed: bad.length }, null, 1));
  console.log(`\nr6x: ${rows.length - bad.length} ok, ${bad.length} failed`);
  process.exit(bad.length ? 1 : 0);
}).catch((e) => { console.error("FATAL", e); process.exit(2); });
