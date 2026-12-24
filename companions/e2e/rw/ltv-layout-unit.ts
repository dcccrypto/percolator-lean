/** The vault's copy of the FeedRelay layout (namespace `Relay`) equals the relay's own source. RELAY_LEAN names that source; default: this tree's. */
import { readFileSync } from "node:fs";
import { check, report } from "./world.js";
const here = new URL("../../Companions/", import.meta.url).pathname, src = (f: string) => readFileSync(f, "utf8");
const defs = (t: string) => new Map([...t.matchAll(/^\s*def (\w+)\s*:\s*UInt\d+\s*:=\s*(0x[0-9A-Fa-f]+|[\d_]+)/gm)].map((m) => [m[1], BigInt(m[2].replaceAll("_", ""))]));
const ns = (t: string, n: string) => { const i = t.indexOf(`namespace ${n}\n`), j = t.indexOf(`end ${n}\n`, i); if (i < 0 || j < 0) throw new Error(`no namespace ${n}`); return defs(t.slice(i, j)); };
const mine = ns(src(`${here}LongTailVault.lean`), "Relay"), text = src(process.env.RELAY_LEAN ?? `${here}FeedRelay.lean`), off = ns(text, "CfgOff"), top = defs(text.slice(0, text.indexOf("namespace CfgOff\n")));
const named: Record<string, bigint | undefined> = { MAGIC: top.get("MAGIC_FRLY"), TAG: top.get("TAG_FRLY"), VERSION: top.get("RELAY_VERSION"), SOURCE_PYTH: 1n };
check("LAY.count", mine.size === 17, `${mine.size}`); for (const [k, v] of mine) { const w = k in named ? named[k] : off.get(k); check(`LAY.${k}`, w === v, `vault ${v}, relay ${w}`); }
check("LAY.only-pyth", /def relayAcceptsType[^\n]*\n?[^\n]*(== 1|== SOURCE_PYTH|PYTH)/.test(text), "relayAcceptsType");
report();
