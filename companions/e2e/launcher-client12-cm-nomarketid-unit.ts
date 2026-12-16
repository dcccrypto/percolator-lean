/**
 * Client unit rows (lane lean-launcher-fix12, council lean-launcher-r12 #1): `marketIdentity` / `isOurMarket`'s identity binding on synthetic
 * accounts, one row per field read by `marketIdentity` (the identity rule is stated once, Launcher.lean `identityU`): owner, size / magic, dex,
 * marketId, oracleAuth (adapter and relay class), missing inputs; the intact identity answers null. No cluster. Run: $TSX e2e/launcher-client12-unit.ts (exit 0 = all rows ok)
 */
import { Keypair, PublicKey } from "@solana/web3.js";
import { marketIdentity, parseMarketRecord, LAUNCHER_CFG_SIZE_V7, MARKET_RECORD_SIZE } from "../client/launcher_mut_nomarketid.js";

const rows: { id: string; ok: boolean }[] = [];
const check = (id: string, ok: boolean, d: string) => { rows.push({ id, ok }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${d}`); };
const CORE = Keypair.generate().publicKey, DEX = Keypair.generate().publicKey, OA = Keypair.generate().publicKey, FR = Keypair.generate().publicKey;
const cfg = Buffer.alloc(LAUNCHER_CFG_SIZE_V7); cfg.writeUInt32LE(0x46434c50, 0); CORE.toBuffer().copy(cfg, 8); DEX.toBuffer().copy(cfg, 40); OA.toBuffer().copy(cfg, 168); FR.toBuffer().copy(cfg, 376);
function mk(cls: 0 | 1) {
  const adapterCfg = Keypair.generate().publicKey; const [auth, bump] = PublicKey.findProgramAddressSync([Buffer.from(cls ? "frly" : "orac"), adapterCfg.toBuffer()], cls ? FR : OA);
  const r = Buffer.alloc(MARKET_RECORD_SIZE); r.writeUInt32LE(0x524d4c50, 0); r[5] = cls ? 2 : 1; r[6] = cls; r[7] = bump; r.writeBigUInt64LE(7n, 104); adapterCfg.toBuffer().copy(r, 176);
  const m = Buffer.alloc(464); m.writeUInt32LE(0x50544b4d, 0); m.writeBigUInt64LE(7n, 8); DEX.toBuffer().copy(m, 16); auth.toBuffer().copy(m, 48);
  return { rec: parseMarketRecord(r), m, r };
}
for (const cls of [0, 1] as const) {
  const c = `class ${cls}`; const { rec, m } = mk(cls);
  check(`U0.${cls}.intact`, marketIdentity(rec, m, CORE, cfg) === null, `${c}: the recorded instance: ${marketIdentity(rec, m, CORE, cfg) ?? "null"} (want null)`);
  const w = (f: (b: Buffer) => void) => { const b = Buffer.from(m); f(b); return marketIdentity(rec, b, CORE, cfg); };
  const cases: [string, string | null][] = [
    ["owner", marketIdentity(rec, m, Keypair.generate().publicKey, cfg)], ["size", marketIdentity(rec, m.subarray(0, 400), CORE, cfg)],
    ["magic", w((b) => b.writeUInt32LE(0, 0))], ["dex", w((b) => Keypair.generate().publicKey.toBuffer().copy(b, 16))],
    ["marketId", w((b) => b.writeBigUInt64LE(8n, 8))], ["oracleAuth", w((b) => Keypair.generate().publicKey.toBuffer().copy(b, 48))],
    ["bump", marketIdentity({ ...rec, oracleBump: (rec.oracleBump + 1) & 255 } as any, m, CORE, cfg)],
    ["class", marketIdentity({ ...rec, oracleClass: 1 - cls } as any, m, CORE, cfg)],
    ["no-owner", marketIdentity(rec, m, undefined, cfg)], ["no-cfg", marketIdentity(rec, m, CORE, undefined)],
  ];
  for (const [k, v] of cases) check(`U1.${cls}.${k}`, typeof v === "string", `${c}: ${k} broken: ${v ?? "null"} (want a reason: not ours)`);
}
const failed = rows.filter((x) => !x.ok).length;
console.log(`\nLAUNCHER CLIENT12 UNIT: ${rows.length - failed} ok / ${failed} failed`); process.exit(failed ? 1 : 0);
