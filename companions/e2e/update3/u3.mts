/** u3.mts new|old PROGRAM : what does the reward program say to op 5 without accounts? The new one knows the op and misses its accounts, the one of before says 123 (no such op). Sends nothing, needs no key.
 *  env: RPC_URL, AUTH (pays in the question only), PL (companions folder). Exit: 0 as wanted | 1 not | 6 no answer */
import { createRequire } from "node:module";
const { PublicKey, Transaction, TransactionInstruction } = createRequire(`${process.env.PL}/package.json`)("@solana/web3.js"), [want, id] = process.argv.slice(2);
const t = new Transaction({ recentBlockhash: "11111111111111111111111111111111", feePayer: new PublicKey(process.env.AUTH!) }).add(new TransactionInstruction({ programId: new PublicKey(id), keys: [], data: Buffer.from([5]) }));
const params = [t.serialize({ requireAllSignatures: false, verifySignatures: false }).toString("base64"), { encoding: "base64", sigVerify: false, replaceRecentBlockhash: true, commitment: "confirmed" }];
let v: any, why = ""; for (let i = 0; i < 8 && !v; i++) try { const r: any = await (await fetch(process.env.RPC_URL!, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "simulateTransaction", params }), signal: AbortSignal.timeout(30_000) })).json(); v = r.result?.value; why = JSON.stringify(r.error); if (!v) throw 0; } catch { await new Promise((r) => setTimeout(r, 1_500)); }
if (!v) { console.log(`no answer (${why})`); process.exit(6); }
const e = v.err?.InstructionError?.[1], ran = (v.logs ?? []).some((l: string) => l.startsWith(`Program ${id} failed`)), old = e?.Custom === 123, known = !old && (e === "NotEnoughAccountKeys" || e === "InvalidArgument");
console.log(`op 5 without accounts: ${JSON.stringify(e ?? v.err)}`); process.exit(ran && (want === "new" ? known : old) ? 0 : 1);
