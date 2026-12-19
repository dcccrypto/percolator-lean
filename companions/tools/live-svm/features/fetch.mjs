#!/usr/bin/env node
// Read-only: fetch which Agave feature gates are active on a cluster.
// Usage: fetch-live-features.mjs <mainnet|devnet> <feature-ids.txt> <out.txt>
// Output lines: "<feature id> <activation slot>" for active gates, then a header comment with slot + time.
import fs from "node:fs";
const [net, idsFile, out] = process.argv.slice(2);
const url = { mainnet: "https://api.mainnet-beta.solana.com", devnet: "https://api.devnet.solana.com" }[net] ?? (net.startsWith("http://127.0.0.1") ? net : undefined);
if (!url) { console.error("net must be mainnet|devnet"); process.exit(2); }
const ids = fs.readFileSync(idsFile, "utf8").split(/\s+/).filter(Boolean);
async function rpc(method, params) {
  for (let i = 0; i < 5; i++) {
    try {
      const r = await fetch(url, { method: "POST", headers: { "content-type": "application/json" },
        body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) });
      const j = await r.json();
      if (j.error) throw new Error(JSON.stringify(j.error));
      return j.result;
    } catch (e) { if (i === 4) throw e; await new Promise(r => setTimeout(r, 1500 * (i + 1))); }
  }
}
const FEATURE_OWNER = "Feature111111111111111111111111111111111111";
const slot = await rpc("getSlot", [{ commitment: "finalized" }]);
const active = [], inactive = [];
for (let i = 0; i < ids.length; i += 100) {
  const chunk = ids.slice(i, i + 100);
  const res = await rpc("getMultipleAccounts", [chunk, { encoding: "base64", commitment: "finalized" }]);
  res.value.forEach((a, k) => {
    if (!a || a.owner !== FEATURE_OWNER) { inactive.push(chunk[k]); return; }
    const d = Buffer.from(a.data[0], "base64");
    if (d[0] === 1) active.push([chunk[k], d.readBigUInt64LE(1)]);
    else inactive.push(chunk[k]); // pending activation
  });
}
const hdr = `# ${net} active feature gates, fetched ${new Date().toISOString()} at finalized slot ${slot}; ids from agave-feature-set 4.3.2 (${ids.length}); ${active.length} active\n`;
fs.writeFileSync(out, hdr + active.map(([k, s]) => `${k} ${s}`).join("\n") + "\n");
console.log(`${net}: slot ${slot}, active ${active.length}, inactive ${inactive.length}`);
for (const g of ["7VgiehxNxu53KdxgLspGQY8myE6f7UokaWa4jsGcaSz", "CR3dVN2Yoo95Y96kLSTaziWDAQT2MNEpiWh5cqVq2pNE"]) {
  const h = active.find(([k]) => k === g); console.log(`  ${g}: ${h ? "active at " + h[1] : "INACTIVE"}`);
}
