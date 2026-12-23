/**
 * Client unit rows (lane lean-launcher-fix9, council lean-launcher-r9 #4): `oracleSpotChecked` for a HALTED relay cfg (FeedRelay
 * CfgOff.halt @7 = 1) with a fresh in-band source: the revised client returns a string, the halt-byte message (as Launcher.lean
 * `relayReadInto` reads a halted relay as unreadable); the r9-reviewed
 * client (e2e/legacy/launcher-client-r9.ts) returned the price. CLIENT rows only: no chain, no ELF. Usage: tsx launcher-client9-unit.ts [r9]
 */
import { Keypair, PublicKey } from "@solana/web3.js";
import * as clientNew from "../client/launcher.js";
import * as clientR9 from "./legacy/launcher-client-r9.js";
const OLD = process.argv[2] === "r9"; const CL: any = OLD ? clientR9 : clientNew;
const rows: { id: string; ok: boolean }[] = [];
const check = (id: string, ok: boolean, d: string) => { rows.push({ id, ok }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${d}`); };
const src = Keypair.generate().publicKey, owner = Keypair.generate().publicKey, fid = Buffer.alloc(32, 7);
const cfg = Buffer.alloc(352); cfg[5] = 1; src.toBuffer().copy(cfg, 72); owner.toBuffer().copy(cfg, 104); fid.copy(cfg, 136); cfg.writeBigUInt64LE(60n, 200); cfg.writeBigUInt64LE(50n, 208);
const curTs = 1_800_000_000n, curSlot = 1000n;
const pyth = Buffer.alloc(134); pyth.writeBigUInt64LE(0xcdf47e9d6323f122n, 0); pyth[40] = 1; fid.copy(pyth, 41);
pyth.writeBigInt64LE(10_000_000_000n, 73); pyth.writeBigUInt64LE(4_000_000n, 81); pyth.writeInt32LE(-8, 89); pyth.writeBigInt64LE(curTs, 93); pyth.writeBigUInt64LE(curSlot - 1n, 125);
const feeds = [{ key: src, owner, data: pyth }];
const live = CL.oracleSpotChecked(1, cfg, feeds, curTs, curSlot);
check("CU0.relay-unhalted-source-readable", live === 100_000_000n, `relay cfg halt 0, fresh source: oracleSpotChecked ${live} (want 100000000)`);
const halted = Buffer.from(cfg); halted[7] = 1;
const h = CL.oracleSpotChecked(1, halted, feeds, curTs, curSlot);
check("CU1.relay-halted-unreadable", typeof h === "string", `relay cfg halt 1, fresh in-band source: oracleSpotChecked ${typeof h === "string" ? `"${h}"` : h} (want unreadable)`);
const f = rows.filter((r) => !r.ok).length; console.log(`\nLAUNCHER CLIENT9 UNIT (${OLD ? "r9-reviewed client" : "revised client"}): ${rows.length - f} ok / ${f} failed`); process.exit(f ? 1 : 0);
