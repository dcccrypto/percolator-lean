/** Browser-safety + RC v8 client rows (lane lean-integration-owner, w1): no chain, no ELF. Usage: tsx e2e/client-browser-safe-unit.ts (exit 0 = all rows ok)
 *  B1 no client file imports node:* ; B2 no Buffer BigInt read in launcher.ts / custody.ts that the app's vendoring regex mis-rewrites;
 *  V1 portfolioSnapshot == node:crypto sha256 over fixed vectors; V2 the DataView reads == Buffer reads; L1/L2/L3 assertDialAuthority on 464/552-byte and bad buffers. */
import { readFileSync, readdirSync } from "node:fs";
import { createHash } from "node:crypto";
import { fileURLToPath } from "node:url";
import { dirname, join } from "node:path";
import { Keypair } from "@solana/web3.js";
import { portfolioSnapshot, PORTFOLIO_BYTES } from "../client/custody.js";
import { assertDialAuthority } from "../client/ltv.js";

const root = join(dirname(fileURLToPath(import.meta.url)), "..");
let fails = 0;
const check = (id: string, ok: boolean, d: string) => { if (!ok) fails++; console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${d}`); };
const strip = (s: string) => s.replace(/\/\*[\s\S]*?\*\//g, "").replace(/^\s*\/\/.*$/gm, "");

// B1: the sources that ship to the browser (non-mutant client files)
const files = readdirSync(join(root, "client")).filter(f => f.endsWith(".ts") && !f.includes("_mut_")).map(f => join("client", f));
for (const d of ["earn-tranche/client", "stake-buffer/client"]) { try { for (const f of readdirSync(join(root, d))) if (f.endsWith(".ts")) files.push(join(d, f)); } catch {} }
const nodeImp = files.filter(f => /from\s+["']node:|require\(["']node:/.test(strip(readFileSync(join(root, f), "utf8"))));
check("B1.no-node-imports", nodeImp.length === 0, nodeImp.length ? `node:* imported by ${nodeImp.join(", ")}` : `${files.length} client files, none import node:*`);

// B2: signed reads and chained ix.data reads (the vendoring regex rewrites `x.readBigUInt64LE(o)` -> `readU64LE(x, o)` and breaks `ix.data.`)
const bad: string[] = [];
for (const f of ["client/launcher.ts", "client/custody.ts"]) {
  const src = strip(readFileSync(join(root, f), "utf8"));
  if (/\.readBigInt64LE\(/.test(src)) bad.push(`${f}: .readBigInt64LE`);
  if (/\.\w+\.readBigU?Int64(LE|BE)\(/.test(src)) bad.push(`${f}: chained .x.readBig*`);
}
check("B2.no-buffer-bigint-hazards", bad.length === 0, bad.length ? bad.join("; ") : "none");

// V1: hash equality on fixed vectors
let v1 = true;
for (const seed of [0, 1, 0xab]) {
  const pf = Keypair.fromSeed(new Uint8Array(32).fill(seed)).publicKey, data = Buffer.alloc(PORTFOLIO_BYTES); for (let i = 0; i < data.length; i++) data[i] = (i * 31 + seed) & 255;
  const want = createHash("sha256").update(pf.toBuffer()).update(data).digest();
  v1 = v1 && Buffer.compare(want, portfolioSnapshot(pf, data)) === 0;
}
check("V1.sha256-equals-node-crypto", v1, "3 fixed vectors");

// V2: the DataView read used by the clients equals the Buffer reads (incl. a subarray with nonzero byteOffset and negative i64)
const base = Buffer.alloc(40); base.writeBigInt64LE(-123456789012345n, 9); base.writeBigUInt64LE(0xfedcba9876543210n, 17);
const sub = base.subarray(8), dv = new DataView(sub.buffer, sub.byteOffset, sub.byteLength);
check("V2.dataview-equals-buffer", dv.getBigInt64(1, true) === sub.readBigInt64LE(1) && dv.getBigUint64(9, true) === sub.readBigUInt64LE(9) && dv.getBigInt64(1, true) === -123456789012345n, "i64/u64 LE on subarray");

// L: assertDialAuthority
const auth = Keypair.generate().publicKey, other = Keypair.generate().publicKey;
const rc = (len: number, magic = 0x43524c50) => { const b = Buffer.alloc(len); b.writeUInt32LE(magic, 0); auth.toBuffer().copy(b, 136); return b; };
const throws = (f: () => void) => { try { f(); return null; } catch (e: any) { return String(e.message); } };
const root_ = (d: typeof auth) => ({ dialAuth: d } as any);
for (const len of [464, 504, 536, 552]) {
  const e = throws(() => assertDialAuthority(rc(len), root_(auth)));
  check(`L1.accepts-${len}B-matching-riskAuth`, e === null, e ?? "ok");
}
const e2 = throws(() => assertDialAuthority(rc(552), root_(other)));
check("L2.552B-mismatch-names-dial-authority", !!e2 && /dial authority/.test(e2), e2 ?? "no throw");
check("L3.wrong-magic-rejected", /not a RiskCfg/.test(throws(() => assertDialAuthority(rc(552, 0x12345678), root_(auth))) ?? ""), "magic");
check("L3.too-short-rejected", /not a RiskCfg/.test(throws(() => assertDialAuthority(rc(199), root_(auth))) ?? ""), "199 bytes");
console.log(fails ? `FAILED ${fails}` : "ALL OK"); process.exit(fails ? 1 : 0);
