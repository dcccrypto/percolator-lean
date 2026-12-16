/** Self-attack run 2, offline. NEW file. Compares client legRefreshOutcome with REAL Core settleAndRefreshLeg outputs produced by
 *  work2/CoreRefreshDiff.lean (Lean evaluation of Toly's d8dee78 kernel). Arg 1: the core-refresh.txt path. */
import fs from "node:fs";
import * as C from "../client/custody.js";
const lines = fs.readFileSync(process.argv[2], "utf8").trim().split("\n");
let n = 0, err = 0, agree = 0, dis = 0, paidCases = 0, pendCases = 0, lossCases = 0, gainCases = 0, satCases = 0, frontCases = 0; const ex: string[] = [];
const errCodes = new Map<string, number>();
for (const ln of lines) {
  const f = ln.split(" "); const [status, bps] = [Number(f[0]), Number(f[1])];
  const [R, I, P, Fr] = f.slice(2, 6).map(BigInt); const side = Number(f[6]); const [rawB, entryK, k, pp] = f.slice(7, 11).map(BigInt);
  const tag = f[12]; n++;
  if (tag === "err") { err++; errCodes.set(f[13], (errCodes.get(f[13]) ?? 0) + 1); continue; }
  const ppAfter = BigInt(f[13]), Pafter = BigInt(f[15]);
  const m = Buffer.alloc(464); m[4] = status; m.writeUInt16LE(bps, 6); m.writeBigUInt64LE(R, 176); m.writeBigUInt64LE(I, 184); m.writeBigUInt64LE(P, 192); m.writeBigUInt64LE(Fr, 360);
  m.writeBigUInt64LE(side === 1 ? k : 0n, 256); m.writeBigUInt64LE(side === 2 ? k : 0n, 264);
  // the client's own side -> K-offset mapping (legViews): side 1 reads 256, else 264
  const kClient = m.readBigUInt64LE(side === 1 ? 256 : 264);
  const o = C.legRefreshOutcome(side, rawB, entryK, kClient, pp, m);
  const corePaid = ppAfter === 0n; const coreClaim = ppAfter;
  if (k > entryK) gainCases++; else if (entryK > k) lossCases++;
  if (corePaid && pp + (k > entryK ? 1n : 0n) > 0n) paidCases++; else if (!corePaid) pendCases++;
  if (bps > 0 && R < Pafter) frontCases++;
  if ((rawB * (k > entryK ? k - entryK : 0n)) / (C.POS_SCALE * C.K_SCALE) > C.U64_MAX - (pp > P ? pp : P)) satCases++;
  // client: paidNow <=> Core leaves 0; if not paid, claimAfterRefresh == Core's posPnl after; P+ after: paid -> P' - claim, else P'
  const pOk = o.paidNow ? (Pafter === o.totalPosPnl - (o.claim)) : Pafter === o.totalPosPnl;
  const ok = o.paidNow === corePaid && (corePaid || o.claim === coreClaim) && pOk;
  if (ok) agree++; else { dis++; if (ex.length < 5) ex.push(`${ln} | client paidNow ${o.paidNow} claim ${o.claim} P' ${o.totalPosPnl}`); }
}
console.log(`states ${n}: Core error ${err} (codes ${[...errCodes].map(([c, v]) => `${c}x${v}`).join(", ")}), compared ${n - err}: agree ${agree}, disagree ${dis}`);
console.log(`coverage: gain ${gainCases}, loss ${lossCases}, Core paid (non-trivial) ${paidCases}, Core pending ${pendCases}, front-branch states ${frontCases}, gain-saturation states ${satCases}`);
for (const e of ex) console.log("DISAGREE " + e);
