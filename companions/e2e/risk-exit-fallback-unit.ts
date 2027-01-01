/**
 * Unit (no chain) for client/risk-exit-fallback.ts (PROD-019 option 3). Run: tsx e2e/risk-exit-fallback-unit.ts (exit 1 on any failure).
 * A fake chain: the holder's leg `leg`, and an LP that carries at most `cap` units of hand-off (Core 107 above it). `opp` units of
 * opposite-side LP position (another holder's hand-off) are netted first at no cost (Core mode 1).
 */
import { Keypair, TransactionInstruction } from "@solana/web3.js";
import { exitWithSplitFallback, splitLadder, isHandOffRefusal, ExitDeps, SendResult } from "../client/risk-exit-fallback.js";

let failed = 0;
const check = (id: string, ok: boolean, detail: string) => { if (!ok) failed++; console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const MAXQ = (1n << 64n) - 1n;
const ix = (tag: bigint) => new TransactionInstruction({ programId: Keypair.generate().publicKey, keys: [], data: Buffer.from(tag.toString(16)) });
function fake(leg0: bigint, o: { cap: bigint; opp?: bigint; otherCode?: number; landMax?: bigint }) {
  let leg = leg0; let opp = o.opp ?? 0n; let lpTaken = 0n; const sent: bigint[] = [];
  const qtyOf = new Map<TransactionInstruction, bigint>();
  const deps: ExitDeps = {
    legQty: async () => leg,
    build: async (qty) => { if (leg === 0n) return { ixs: [], steps: [] }; const q = qty === MAXQ || qty > leg ? leg : qty; const i = ix(q); qtyOf.set(i, q); return { ixs: [i], steps: [{ op: "trade" }] }; },
    send: async (ixs): Promise<SendResult> => {
      const q = qtyOf.get(ixs[0])!; sent.push(q); if (o.otherCode !== undefined) return { landed: false, code: o.otherCode };
      const net = q < opp ? q : opp, rest = q - net;           // netted against the opposite LP leg: free
      if (lpTaken + rest > o.cap) return { landed: false, code: 107 };
      if (o.landMax !== undefined && q > o.landMax) { leg -= o.landMax; return { landed: true, code: null }; } // lands but only part of the leg goes
      opp -= net; lpTaken += rest; leg -= q; return { landed: true, code: null };
    },
  };
  return { deps, sent, left: () => leg, setOpp: (x: bigint) => { opp = x; } };
}
(async () => {
  { const f = fake(20n, { cap: 100n }); const r = await exitWithSplitFallback(f.deps);
    check("U1.full-lands-no-fallback", r.flat && f.sent.length === 1 && f.sent[0] === 20n, `one full close, no split (sent ${f.sent})`); }
  { const f = fake(20n, { cap: 18n }); const r1 = await exitWithSplitFallback(f.deps); f.setOpp(18n); const r2 = await exitWithSplitFallback(f.deps);
    check("U2.split-escape", !r1.flat && r1.remaining === 2n && f.sent[0] === 20n && f.sent[1] === 18n && r2.flat, `full 20 refused 107, 18 lands, 2 left; once the opposite holder's hand-off nets it the rest exits (sent ${f.sent})`); }
  { const f = fake(20n, { cap: 18n }); const r = await exitWithSplitFallback(f.deps);
    check("U3.lp-capacity-bound-partial", !r.flat && r.stop === "refused" && r.remaining === 2n && f.left() === 2n, `no opposite holder: ${r.remaining} left after the LP carries 18, stop "${r.stop}" (waits for the opposite side)`); }
  { const f = fake(20n, { cap: 100n, otherCode: 1029 }); const r = await exitWithSplitFallback(f.deps);
    check("U4.other-refusal-not-retried", !r.flat && r.stop === "other" && f.sent.length === 1, `a non-107/108 refusal is returned as is (sent ${f.sent.length})`); }
  { const f = fake(0n, { cap: 100n }); const r = await exitWithSplitFallback(f.deps);
    check("U5.flat-is-noop", r.flat && f.sent.length === 0, "a flat holder sends nothing"); }
  { const f = fake(20n, { cap: 0n }); const r = await exitWithSplitFallback(f.deps);
    check("U6.bounded-attempts", !r.flat && f.sent.length <= 1 + 5 * 5, `a hopeless LP stops after ${f.sent.length} sends`); }
  { const f = fake(20n, { cap: 100n, landMax: 12n }); const r = await exitWithSplitFallback(f.deps);
    check("U10.landed-close-with-rest-continues", r.flat && r.stop === "flat" && f.left() === 0n && f.sent.length === 2, `a landed full close that leaves a rest is repeated until flat (sent ${f.sent}, left ${f.left()}, stop ${r.stop}, flat ${r.flat})`); }
  { // a cut side: 10,000 raw units worth 100 contracts; the program cuts every order to 100, and the LP can carry 60
    let worth = 100n; const sent: bigint[] = [];
    const deps: ExitDeps = { legQty: async () => worth * 100n, worthQty: async () => worth, build: async (qty) => ({ ixs: [ix(qty > worth ? worth : qty)], steps: [{ op: "trade" }] }),
      send: async (ixs) => { const q = BigInt("0x" + ixs[0].data.toString()); sent.push(q); if (q > 60n) return { landed: false, code: 107 }; worth -= q; return { landed: true, code: null }; } };
    const r = await exitWithSplitFallback(deps);
    check("U11.cut-side-pieces-are-contracts", r.flat && sent[1] === 90n && sent[2] === 50n, `pieces of what the leg is worth (sent ${sent}, flat ${r.flat})`); }
  check("U7.ladder", splitLadder(20n).join() === "18,10,5,2", `ladder(20) = ${splitLadder(20n)}`);
  check("U8.ladder-small", splitLadder(1n).length === 0 && splitLadder(2n).join() === "1", `ladder(1) = [${splitLadder(1n)}], ladder(2) = [${splitLadder(2n)}]`);
  check("U9.codes", isHandOffRefusal(107) && isHandOffRefusal(108) && !isHandOffRefusal(1029) && !isHandOffRefusal(null), "only 107 / 108 are handled");
  console.log(failed ? `\nEXIT FALLBACK UNIT: ${failed} FAILED` : "\nEXIT FALLBACK UNIT: all ok"); process.exit(failed ? 1 : 0);
})();
