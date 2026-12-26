/** Counts, without a key and without signing anything, how often `silent.ts` would have stopped openings: MARKETS (a server's markets file), RPC, EVERY ms, SLOTS. One JSON line whenever something waits, one a minute else. */
import fs from "node:fs";
import { Connection, PublicKey } from "@solana/web3.js";
import { Undone, type Look } from "./undone.js";
const conn = new Connection(process.env.RPC!, "processed"), every = Number(process.env.EVERY ?? 8000), most = BigInt(process.env.SLOTS ?? 100), out = (x: any) => console.log(JSON.stringify({ at: new Date().toISOString(), ...x }));
const u = new Undone(conn, most, (...x) => out({ log: x.join(" ") })), sources = new Map<string, PublicKey>(); let n = 0; const peaks = new Map<string, number>(), counts: Record<string, number> = {}; const steps = [27, 45, 60, 100, 150, 300], over = new Set<string>();
for (;;) {
  try {
    const list = JSON.parse(fs.readFileSync(process.env.MARKETS!, "utf8")), pk = (s: string) => new PublicKey(s), fresh = list.filter((x: any) => !sources.has(x.pool.cfg));
    for (let i = 0; i < fresh.length; i += 100) (await conn.getMultipleAccountsInfo(fresh.slice(i, i + 100).map((x: any) => pk(x.relayCfg)))).forEach((a, j) => a && sources.set(fresh[i + j].pool.cfg, new PublicKey(a.data.subarray(72, 104))));
    const looks: Look[] = list.filter((x: any) => sources.has(x.pool.cfg)).map((x: any) => ({ id: x.pool.cfg, pool: Object.fromEntries(Object.entries(x.pool).map(([k, v]) => [k, pk(v as string)])) as any, relayCfg: pk(x.relayCfg), relayRoot: pk(x.relayRoot), source: sources.get(x.pool.cfg)! }));
    await u.look(looks, Date.now()); const late: any[] = [];
    for (const l of looks) for (const w of u.state(l.id).undone.work) { late.push(w); const k = w.what.split("/")[0]; peaks.set(k, Math.max(peaks.get(k) ?? 0, w.slots)); for (const t of steps) { const n = `${w.what}/${t}`; if (w.slots <= t) over.delete(n); else if (!over.has(n)) { over.add(n); counts[`${k}>${t}`] = (counts[`${k}>${t}`] ?? 0) + 1; } } }
    if (late.length || n % Math.ceil(60_000 / every) === 0) out({ pools: looks.length, seats: looks.reduce((a, l) => a + u.state(l.id).seats, 0), whole: looks.filter((l) => u.state(l.id).whole).length, late: late.slice(0, 6), counts, peaks: Object.fromEntries(peaks) }); n++;
  } catch (e: any) { out({ error: e.message }); }
  await new Promise((r) => setTimeout(r, every));
}
