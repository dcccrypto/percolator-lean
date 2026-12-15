/**
 * earn-tranche GATE e2e (council lean-earn-r3 #4): PV's per-withdraw exit gate (PercolatorVault.lean:1342-1345,
 * `postIm == 0 || postIm <= postEq / 5`) refuses a large ticket in one piece, and the owner's partial path completes it.
 * Own simnet and own tranche: ONE tranche holds the bulk of the vault, so withdrawing it all would leave the vault's
 * initial margin above 1/5 of its equity. The margin is a SIMNET FIXTURE (surfnet_setAccount on the vault portfolio's
 * totalIm): real taker fills cannot raise it, the AMM caps its inventory at 110% of its cross leg (error 602).
 *   GT.gate-line            the numbers: equity, IM, the largest single payout the gate lets through
 *   GT.gate-refuses-full    a stranger's full CompleteExit is refused by PV (error 510); nothing moved
 *   GT.owner-partial        the owner takes part of the ticket now (maxPay): it lands, is paid, the ticket stays open
 *   GT.gate-bounds-rest     the remainder in one piece is refused by the gate again
 *   GT.rest-completes       the margin falls back, the gate clears, the rest completes: the owner got the whole claim
 */
import fs from "node:fs";
import { Keypair, PublicKey } from "@solana/web3.js";
import { U } from "../../../work/percolator-cli-local/scripts/_lean-lib.js";
import { parseDex, parsePvVault } from "../../../work/percolator-cli-local/src/lean/index.js";
import {
  P, PV, TP, DEX, DEXV, VAULT, LP, funder, rows, check, acct, tokBal, say, send, customOf, mkUser, shareAta, waitSlot, phase, cuRows, pfl, patchAccount,
} from "./lib.js";
import { ELF_V, makeTranche, snap, cfgOf, doDeposit, requestIxs, launchIxs, completeIxs, syncIxs, parseTicketAny, Class } from "./ops.js";
import * as v2 from "../client/tranche.js";

const D = (x: number) => BigInt(Math.round(x * 1e6));
const PNC = { target: 3000n, minBps: 0n, wd: 300n, window: 150n };
const GATE_REFUSES = 510; // PercolatorVault VErr.imCapExceeded
const tk = async (k: PublicKey) => parseTicketAny((await acct(k))!)!;
const open_ = async (k: PublicKey) => { const b = await acct(k); return !!b && !!parseTicketAny(b); };
const vault = async () => { const p = await pfl(LP); return { eq: p.capital + p.totalLockedMm, im: p.totalIm }; };
async function attempt(ixs: any[], signers: Keypair[]): Promise<{ ok: boolean; code: number | null; msg: string }> {
  try { await send(ixs, signers, 1_400_000, false); return { ok: true, code: null, msg: "landed" }; }
  catch (e: any) { return { ok: false, code: customOf(e), msg: `refused ${customOf(e) ?? String(e?.message ?? e).slice(0, 120)}` }; }
}

async function main() {
  console.log(`tranche GATE e2e (ELF_V ${ELF_V}): core ${P.toBase58()} PV ${PV.toBase58()} vault ${VAULT.toBase58()} tranche ${TP.toBase58()}`);
  await send([v2.initPins(TP, { authority: funder.publicKey, percolator: P, pvProgram: PV })], []);
  const alice = await mkUser(D(2300));
  const G = await makeTranche("GT", PNC);
  const g: Record<string, any> = {};
  const v00 = await vault();
  say(`vault before the tranche: equity ${U(v00.eq)}, IM ${U(v00.im)} (${Number((v00.im * 10_000n) / v00.eq) / 100}%)`);
  await phase("GT.setup", async () => {
    const aS = await shareAta(alice.kp, G.sMint);
    await doDeposit(G, alice, aS, Class.senior, D(2000));
    const t = Keypair.generate(), r = await requestIxs(G, alice, aS, t, Class.senior, await tokBal(aS)); await send(r.ixs, r.signers);
    g.t = t; g.tk = await tk(t.publicKey);
  });
  // The vault's initial margin. Real fills cannot raise it here: the AMM caps its inventory at 110% of its cross leg
  // (error 602 invCapExceeded for any taker that adds to the vault's side; the entry cap is 609). So the margin is set by a
  // simnet account write (`surfnet_setAccount` on the vault portfolio's totalIm, portfolio offset 104), to the 12% of equity
  // the vault would carry after an adverse price move, which is above PV's 1/5 exit gate for a withdraw of most of the
  // vault's equity. PV's gate and our program then run for real on that state.
  await phase("GT.raise-im", async () => {
    const v = await vault();
    g.im0 = v.im;
    const target = (v.eq - (g.tk.claim * 6n) / 10n) / 5n; // gate line = equity - 5*IM = 0.6 * claim
    await patchAccount(LP, (b) => b.writeBigUInt64LE(target, 104));
    const v2 = await vault();
    say(`vault IM ${U(v.im)} -> ${U(v2.im)} (${Number((v2.im * 10_000n) / v2.eq) / 100}% of equity ${U(v2.eq)})`);
    check("GT.fixture-im-set", v2.im === target, `vault portfolio totalIm ${U(v.im)} -> ${U(v2.im)} by a simnet account write`);
  });
  await phase("GT.launch", async () => {
    await send(await launchIxs(G), []);
    await waitSlot((await cfgOf(G)).batchUnlock + 2n, "GT unlock");
    await send(await syncIxs(G), []);
    const v = await vault(), tt = await tk(g.t.publicKey), line = v.eq > 5n * v.im ? v.eq - 5n * v.im : 0n;
    g.line = line; g.tt = tt;
    check("GT.gate-line", line < tt.claim && line > tt.claim / 20n,
      `vault equity ${U(v.eq)}, IM ${U(v.im)}: PV lets at most ${U(line)} through in one withdraw (equity - 5*IM); alice's ticket is worth ${U(tt.claim)} (${tt.shares} shares)`);
  });
  const owner = alice;
  await phase("GT.refuses", async () => {
    const t = g.t.publicKey, a0 = await tokBal(owner.usdc), c0 = await snap(G);
    const r = await attempt(await completeIxs(G, t, owner.kp.publicKey, owner.usdc, Class.senior), []);
    const c1 = await snap(G);
    check("GT.gate-refuses-full", !r.ok && r.code === GATE_REFUSES && (await open_(t)) && (await tokBal(owner.usdc)) === a0 && c1.cfg.seniorShares === c0.cfg.seniorShares && c1.recSh === c0.recSh,
      `a stranger's CompleteExit of the whole ticket (${U(g.tt.claim)}): ${r.msg} (PV imCapExceeded = ${GATE_REFUSES}); the ticket is still open, ${await tokBal(owner.usdc) - a0} paid, receipt shares ${c0.recSh} -> ${c1.recSh}`);
  });
  const inBand = (paid: bigint, want: bigint) => paid + want / 100_000n + 2n >= want && paid <= want + 2n;
  await phase("GT.partial", async () => {
    const t = g.t.publicKey, tt = await tk(t), a0 = await tokBal(owner.usdc);
    const v = await vault(), line = v.eq > 5n * v.im ? v.eq - 5n * v.im : 0n;
    const x = (line * 8n) / 10n < (tt.claim * 4n) / 10n ? (line * 8n) / 10n : (tt.claim * 4n) / 10n;
    const r = await attempt(await completeIxs(G, t, owner.kp.publicKey, owner.usdc, Class.senior, { maxPay: x, ownerSigns: true }), [owner.kp]);
    const paid = (await tokBal(owner.usdc)) - a0, still = await open_(t), rest = still ? await tk(t) : null;
    check("GT.owner-partial", r.ok && inBand(paid, x) && still && rest!.shares < tt.shares,
      `PV's gate lets ${U(line)} through at once: the owner takes ${U(x)} of the ${U(tt.claim)} ticket: ${r.msg}, paid ${paid}; ticket ${still ? `open with ${rest!.shares}/${tt.shares} shares, claim ${U(rest!.claim)}` : "CLOSED"}`);
    g.paid1 = paid;
  });
  await phase("GT.partials", async () => {
    // keep taking what the gate allows (80% of the room) until the room is below 5% of the original claim
    const t = g.t.publicKey; let n = 0, got = 0n;
    for (; n < 6; n++) {
      if (!(await open_(t))) break;
      const tt = await tk(t), v = await vault(), line = v.eq > 5n * v.im ? v.eq - 5n * v.im : 0n;
      if (line < g.tt.claim / 20n) break;
      const x = (line * 8n) / 10n < tt.claim - 1n ? (line * 8n) / 10n : tt.claim - 1n, a0 = await tokBal(owner.usdc);
      const r = await attempt(await completeIxs(G, t, owner.kp.publicKey, owner.usdc, Class.senior, { maxPay: x, ownerSigns: true }), [owner.kp]);
      if (!r.ok) { say(`partial ${n} refused: ${r.msg}`); break; }
      got += (await tokBal(owner.usdc)) - a0;
    }
    g.paid2 = got;
    say(`further partials: ${n} landed, ${got} paid`);
  });
  await phase("GT.rest", async () => {
    const t = g.t.publicKey;
    if (!(await open_(t))) { check("GT.rest-completes", true, "the partials already paid the whole ticket"); return; }
    const tt = await tk(t), a0 = await tokBal(owner.usdc);
    const r1 = await attempt(await completeIxs(G, t, owner.kp.publicKey, owner.usdc, Class.senior), []);
    check("GT.gate-bounds-rest", !r1.ok && r1.code === GATE_REFUSES && (await open_(t)),
      `the rest of the ticket (claim ${U(tt.claim)}) in one withdraw: ${r1.msg}; ticket ${(await open_(t)) ? "still open" : "CLOSED"}`);
    await patchAccount(LP, (b) => b.writeBigUInt64LE(g.im0, 104)); // the margin falls back (a taker closing, a price move back)
    const v = await vault(); say(`vault after the margin fell back: equity ${U(v.eq)}, IM ${U(v.im)}`);
    await send(await syncIxs(G), []);
    const r2 = await attempt(await completeIxs(G, t, owner.kp.publicKey, owner.usdc, Class.senior), []);
    const paid = (await tokBal(owner.usdc)) - a0, total = (await tokBal(owner.usdc)) - (a0 - g.paid1 - g.paid2);
    check("GT.rest-completes", r2.ok && inBand(paid, tt.claim) && !(await open_(t)),
      `the gate has room again: the rest completes (${r2.msg}), paid ${paid} of ${tt.claim}; alice received ${U(g.paid1 + g.paid2 + paid)} in total of the ${U(g.tt.claim)} claim`);
    void total;
  });
  {
    const d = parseDex((await acct(DEX))!); const spl = await tokBal(DEXV);
    const sum = d.totalCapital + d.totalInsurance + d.totalResidual + d.totalRewards + d.totalBuffer;
    check("Z.conservation-end", spl === d.vaultBalance && sum === d.vaultBalance, `SPL ${spl} == V ${d.vaultBalance} == C+I+R+F+B ${sum}`);
  }
}
main().then(() => {
  const bad = rows.filter((r) => !r.ok);
  fs.writeFileSync(process.env.OUT_JSON ?? "/tmp/tranche-gate.json", JSON.stringify({ elf: ELF_V, rows, failed: bad.length, cuRows }, null, 1));
  console.log(`\nGATE ELF_V ${ELF_V}: ${rows.length - bad.length} ok, ${bad.length} failed`);
  process.exit(bad.length ? 1 : 0);
}).catch((e) => { console.error("FATAL", e); fs.writeFileSync(process.env.OUT_JSON ?? "/tmp/tranche-gate.json", JSON.stringify({ elf: ELF_V, rows, fatal: String(e?.message ?? e) }, null, 1)); process.exit(1); });
