/**
 * earn-tranche GATE e2e (council lean-earn-r3 #4): PV's per-withdraw exit gate (PercolatorVault.lean:1342-1345,
 * `postIm == 0 || postIm <= postEq / 5`) refuses a large ticket in one piece, and the owner's partial path completes it.
 * Ported to the v6 ABI (lane lean-earn-fix5): the ticket is escrowed at the request and converted at the scheduled launch;
 * its value is its part of the launched group (the launch value). Own simnet and own tranche: ONE tranche holds the bulk of the vault, so withdrawing it all would leave the vault's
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
import { parseDex, parsePvVault, parsePvReceipt } from "../../../work/percolator-cli-local/src/lean/index.js";
import {
  P, PV, TP, DEX, DEXV, VAULT, LP, funder, rows, check, acct, tokBal, say, send, customOf, mkUser, shareAta, waitSlot, phase, cuRows, pfl, patchAccount,
} from "./lib.js";
import { ELF_V, makeTranche, snap, cfgOf, doDeposit, requestIxs, launchIxs, completeIxs, syncIxs, parseTicketAny, Class, model, requireV6, ticketView, doLaunch, type Tranche } from "./ops.js";
import * as v2 from "../client/tranche.js";

requireV6("tranche-gate-e2e.ts");
const isV5 = true;

const D = (x: number) => BigInt(Math.round(x * 1e6));
const PNC = { target: 3000n, minBps: 0n, wd: 300n, window: 150n };
const GATE_REFUSES = 510; // PercolatorVault VErr.imCapExceeded
const tk = async (k: PublicKey) => parseTicketAny((await acct(k))!)!;
/** a ticket as the program sees it (a launched ticket's part of its group, materialised or not) */
const tv = async (t: Tranche, k: PublicKey) => (await ticketView(t, k))!;
const open_ = async (k: PublicKey) => { const b = await acct(k); return !!b && !!parseTicketAny(b); };
const vault = async () => { const p = await pfl(LP); return { eq: p.capital + p.totalLockedMm, im: p.totalIm }; };
/** v5: PV's state right before a completion and PV's exact payout for burning `x` of the ticket's OWN PV shares
 *  (`model.pvPay` = min(floor(x*cap/T), floor(x*exitCap/pending)), PV:894-905), plus who may pay (`model.strangerMayPay`). */
async function pvQuote(t: Tranche, ticket: PublicKey, maxShares = 0n) {
  const tt = await tv(t, ticket), v = parsePvVault((await acct(t.vault))!), rc = parsePvReceipt((await acct(t.receipt))!), p = await pfl(t.pfl);
  const cap = p.capital + p.totalLockedMm, T = v.totalShares, P = rc.pendingWithdrawShares, E = rc.exitCapPayout, snap = v.withdrawDelaySlots > 0n;
  const b = tt.pvShares, x = maxShares > 0n && maxShares < b ? maxShares : b;
  const live = (x * cap) / T, capLim = snap ? (P === 0n ? 0n : (x * E) / P) : live;
  return { b, x, T, cap, P, E, snap, live, capLim, want: model.pvPay(snap, x, T, cap, P, E), stranger: model.strangerMayPay(snap, live, capLim, x, b, tt.claim) };
}
/** v5 CompleteExit of `x` (= `maxShares`, or the whole ticket) of the ticket's PV shares. The instructions are built first (they crank the
 *  oracle), then PV's state is read, then the transaction is sent: by a stranger, by the owner, or ("auto") by a stranger exactly when
 *  `strangerMayPay` holds. `exact`: the owner received EXACTLY PV's payout `model.pvPay` on the PV state read just before the send ("pre");
 *  anything else is a MISMATCH (the detail also shows PV's formula on the state at the CPI reconstructed from the post-state, for diagnosis). */
async function complete5(t: Tranche, ticket: PublicKey, owner: { kp: Keypair; usdc: PublicKey }, cls: number, o: { maxShares?: bigint; who?: "stranger" | "owner" | "auto" } = {}) {
  const ixs = await completeIxs(t, ticket, owner.kp.publicKey, owner.usdc, cls, o.maxShares ? { maxShares: o.maxShares } : {});
  const q = await pvQuote(t, ticket, o.maxShares ?? 0n), who = o.who ?? "auto";
  const signs = who === "owner" || (who === "auto" && !q.stranger);
  const last = ixs[ixs.length - 1]; last.keys[2] = { ...last.keys[2], isSigner: signs };
  const u0 = await tokBal(owner.usdc), c0 = await cfgOf(t);
  let landed = true, code: number | null = null, msg = "landed", sigRefused = false;
  try { await send(ixs, signs ? [owner.kp] : []); } catch (e: any) {
    landed = false; code = customOf(e); const full = `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`;
    sigRefused = code === null && /missing required signature/i.test(full); msg = `refused ${code ?? (sigRefused ? "MissingRequiredSignature" : full.slice(0, 160))}`;
  }
  const paid = (await tokBal(owner.usdc)) - u0, c1 = await cfgOf(t);
  const v1 = parsePvVault((await acct(t.vault))!), p1 = await pfl(t.pfl), cap1 = p1.capital + p1.totalLockedMm;
  const wantCpi = model.pvPay(q.snap, q.x, v1.totalShares + q.x, cap1 + paid, q.P, q.E);
  const how = !landed ? "-" : paid === q.want ? "pre" : "MISMATCH";
  const exact = landed && how === "pre" && paid > 0n;
  const isOpen = !!(await acct(ticket)) && !!parseTicketAny((await acct(ticket))!);
  const txt = `${signs ? "owner-signed" : "stranger"} ${msg}: burn ${q.x}/${q.b} PV shares, paid ${paid} (PV pays min(live ${q.live}, cap ${q.capLim}) = ${q.want}${how === "MISMATCH" ? `; PV's formula at the CPI ${wantCpi}, cap ${q.cap} -> ${cap1} + paid` : ""}; ${how})`;
  return { landed, code, msg, sigRefused, paid, q, signs, exact, how, open: isOpen, c0, c1, txt };
}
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
    const sh = await tokBal(aS), t = Keypair.generate(), r = await requestIxs(G, alice, aS, t, Class.senior, sh); await send(r.ixs, r.signers);
    const s = await snap(G); g.t = t; g.tk = await tk(t.publicKey); g.val = (sh * s.vs) / s.S;   // v6: the escrow's senior value (the launch prices it)
  });
  // The vault's initial margin. Real fills cannot raise it here: the AMM caps its inventory at 110% of its cross leg
  // (error 602 invCapExceeded for any taker that adds to the vault's side; the entry cap is 609). So the margin is set by a
  // simnet account write (`surfnet_setAccount` on the vault portfolio's totalIm, portfolio offset 104), to the 12% of equity
  // the vault would carry after an adverse price move, which is above PV's 1/5 exit gate for a withdraw of most of the
  // vault's equity. PV's gate and our program then run for real on that state.
  await phase("GT.raise-im", async () => {
    const v = await vault();
    g.im0 = v.im;
    const target = (v.eq - (g.val * 6n) / 10n) / 5n; // gate line = equity - 5*IM = 0.6 * the ticket's value
    await patchAccount(LP, (b) => b.writeBigUInt64LE(target, 104));
    const v2 = await vault();
    say(`vault IM ${U(v.im)} -> ${U(v2.im)} (${Number((v2.im * 10_000n) / v2.eq) / 100}% of equity ${U(v2.eq)})`);
    check("GT.fixture-im-set", v2.im === target, `vault portfolio totalIm ${U(v.im)} -> ${U(v2.im)} by a simnet account write`);
  });
  await phase("GT.launch", async () => {
    const L = await doLaunch(G);
    check("GT.launch-exact", L.exact && L.m.sq > 0n, `[Sync(spot), LaunchBatch] with the margin fixture in place: ${L.detail}`);
    await waitSlot((await cfgOf(G)).batchUnlock + 2n, "GT unlock");
    await send(await syncIxs(G), []);
    const v = await vault(), tt = await tv(G, g.t.publicKey), line = v.eq > 5n * v.im ? v.eq - 5n * v.im : 0n;
    g.line = line; g.tt = tt; if (isV5) { const sL = await snap(G); g.E0 = sL.exitCap; g.P0 = sL.pend; }
    check("GT.gate-line", line < tt.claim && line > tt.claim / 20n,
      `vault equity ${U(v.eq)}, IM ${U(v.im)}: PV lets at most ${U(line)} through in one withdraw (equity - 5*IM); alice's ticket is worth ${U(tt.claim)} at its launch (${tt.shares} shares escrowed, ${tt.pvShares} PV shares)`);
  });
  const owner = alice;
  if (isV5) {
    // v5: the ticket holds its own PV shares; a partial burns maxShares of them and pays exactly PV's payout for those shares
    g.pays = [] as bigint[]; g.exact = [] as string[]; g.capped = true;
    await phase("GT.refuses", async () => {
      const t = g.t.publicKey, c0 = await snap(G);
      const r = await complete5(G, t, owner, Class.senior), c1 = await snap(G), t1 = await tv(G, t);
      check("GT.gate-refuses-full", !r.landed && r.code === GATE_REFUSES && r.open && r.paid === 0n && t1.pvShares === (g.tt as v2.Ticket).pvShares && c1.recSh === c0.recSh && c1.cfg.tktPv === c0.cfg.tktPv && c1.cfg.seniorShares === c0.cfg.seniorShares,
        `a ${r.signs ? "owner-signed" : "stranger's"} CompleteExit of the whole ticket (${r.q.b} PV shares, PV pays ${U(r.q.want)}): ${r.msg} (PV imCapExceeded = ${GATE_REFUSES}); the ticket is still open with ${t1.pvShares} PV shares, ${r.paid} paid, receipt shares ${c0.recSh} -> ${c1.recSh}`);
    });
    const sharesFor = async (atoms: bigint) => { const v = parsePvVault((await acct(G.vault))!), p = await pfl(G.pfl); return (atoms * v.totalShares) / (p.capital + p.totalLockedMm); };
    await phase("GT.partial", async () => {
      const t = g.t.publicKey, tt = await tv(G, t);
      const v = await vault(), line = v.eq > 5n * v.im ? v.eq - 5n * v.im : 0n;
      const xa = await sharesFor((line * 8n) / 10n), xb = (tt.pvShares * 4n) / 10n, x = xa < xb ? xa : xb;
      const r = await complete5(G, t, owner, Class.senior, { maxShares: x, who: "owner" }), rest = r.open ? await tk(t) as v2.Ticket : null;
      check("GT.owner-partial", r.landed && r.exact && r.q.x === x && rest !== null && rest.pvShares === tt.pvShares - x && rest.paid === r.paid,
        `PV's gate lets ${U(line)} through at once: the owner burns ${x} of the ticket's ${tt.pvShares} PV shares: ${r.txt}; ticket ${rest ? `open with ${rest.pvShares} PV shares` : "CLOSED"}`);
      g.pays.push(r.paid); g.exact.push(r.how); g.capped &&= r.q.capLim <= r.q.live; g.paid1 = r.paid;
    });
    await phase("GT.partials", async () => {
      // keep taking what the gate allows (80% of the room) until the room is below 5% of the original ticket value
      const t = g.t.publicKey; let n = 0, got = 0n, allExact = true; const txts: string[] = [];
      for (; n < 6; n++) {
        if (!(await open_(t))) break;
        const tt = await tv(G, t), v = await vault(), line = v.eq > 5n * v.im ? v.eq - 5n * v.im : 0n;
        if (line < g.tt.claim / 20n) break;
        const xa = await sharesFor((line * 8n) / 10n), x = xa < tt.pvShares - 1n ? xa : tt.pvShares - 1n;
        const r = await complete5(G, t, owner, Class.senior, { maxShares: x, who: "owner" });
        if (!r.landed) { say(`partial ${n} refused: ${r.msg}`); break; }
        got += r.paid; g.pays.push(r.paid); g.exact.push(r.how); g.capped &&= r.q.capLim <= r.q.live; allExact &&= r.exact; txts.push(r.txt);
      }
      g.paid2 = got;
      say(`further partials: ${n} landed, ${got} paid`);
      check("GT.owner-partials-exact", n > 0 && allExact, `${n} further owner partials within the gate, each paid exactly PV's payout for its burn: ${txts.join(" | ")}`);
    });
    await phase("GT.rest", async () => {
      const t = g.t.publicKey;
      if (!(await open_(t))) { check("GT.rest-completes", true, "the partials already paid the whole ticket"); return; }
      const tt = await tv(G, t);
      const r1 = await complete5(G, t, owner, Class.senior);
      check("GT.gate-bounds-rest", !r1.landed && r1.code === GATE_REFUSES && r1.open,
        `the rest of the ticket (${tt.pvShares} PV shares, PV pays ${U(r1.q.want)}) in one withdraw: ${r1.msg}; ticket ${r1.open ? "still open" : "CLOSED"}`);
      await patchAccount(LP, (b) => b.writeBigUInt64LE(g.im0, 104)); // the margin falls back (a taker closing, a price move back)
      const v = await vault(); say(`vault after the margin fell back: equity ${U(v.eq)}, IM ${U(v.im)}`);
      await send(await syncIxs(G), []);
      const r2 = await complete5(G, t, owner, Class.senior), tot = (g.pays as bigint[]).reduce((a, b) => a + b, 0n) + r2.paid;
      const allExact = (g.exact as string[]).every((h) => h !== "MISMATCH" && h !== "-");
      const capped = g.capped && r2.q.capLim <= r2.q.live; // PV paid its cap every time: the payouts add up to exactly PV's launch snapshot
      check("GT.rest-completes", r2.landed && r2.exact && !r2.open && allExact && (capped ? tot === g.E0 : tot <= g.E0),
        `the gate has room again: the rest completes: ${r2.txt}; alice received ${U(tot)} in ${g.pays.length + 1} payouts, each exactly PV's (${[...g.exact, r2.how].join(",")}); ${capped ? "=" : "<="} PV's launch snapshot of her ${g.P0} PV shares ${U(g.E0)} (launch value ${U(g.tt.claim)})`);
    });
  }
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
