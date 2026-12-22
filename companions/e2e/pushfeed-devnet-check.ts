/**
 * PushFeed devnet check (read only): for a setup manifest (e2e/pushfeed-devnet-setup.ts OUT), print root, set and feed state and exit 1 on any
 * mismatch (owner, magics via the parsers, set keys = manifest pushers, feed set = manifest set, feed policyHash = manifest policyHash).
 * Usage: SOLANA_RPC_URL=... tsx e2e/pushfeed-devnet-check.ts MANIFEST
 */
import fs from "node:fs";
import { Connection, PublicKey } from "@solana/web3.js";
import * as pf from "../client/pushfeed.js";

async function main() {
  const m = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
  const c = new Connection(process.env.SOLANA_RPC_URL ?? "https://api.devnet.solana.com", "confirmed");
  let bad = 0;
  const check = (ok: boolean, what: string) => { if (!ok) { bad++; console.log(`MISMATCH ${what}`); } };
  const big = (o: any) => JSON.stringify(o, (_k, v) => (typeof v === "bigint" ? Number(v) : v));
  const slot = await c.getSlot("confirmed");
  const r = await c.getAccountInfo(new PublicKey(m.root));
  check(!!r && r.owner.toBase58() === m.program, "root owner");
  const root = pf.parseRoot(Buffer.from(r!.data));
  console.log(`slot ${slot} root ${m.root} sets ${root.setCount} feeds ${root.feedCount} delay ${root.addDelaySlots}`);
  for (const [n, s] of Object.entries<any>(m.sets ?? {})) {
    const a = await c.getAccountInfo(new PublicKey(s.address));
    check(!!a && a.owner.toBase58() === m.program, `set ${n} owner`);
    const p = pf.parseSet(Buffer.from(a!.data));
    const live = p.keys.filter((k: any) => k.live).map((k: any) => new PublicKey(k.key).toBase58());
    check(live.join() === s.pushers.join(), `set ${n} keys`);
    console.log(`set ${n} ${s.address} nLive ${p.nLive} params ${big(p.params)}`);
  }
  for (const [n, f] of Object.entries<any>(m.feeds ?? {})) {
    const a = await c.getAccountInfo(new PublicKey(f.address));
    check(!!a && a.owner.toBase58() === m.program, `feed ${n} owner`);
    const p = pf.parseFeed(Buffer.from(a!.data));
    check(new PublicKey(p.set).toBase58() === m.sets[f.set].address, `feed ${n} set`);
    check(Buffer.from(p.policyHash).toString("hex") === f.policyHash, `feed ${n} policyHash`);
    console.log(`feed ${n} ${f.address} price ${p.price} conf ${p.conf} publishSlot ${p.publishSlot} age ${slot - Number(p.publishSlot)} paused ${p.paused} aggCount ${p.aggCount}`);
  }
  if (bad) process.exit(1);
}
main().catch((e) => { console.error(String(e?.stack ?? e).slice(0, 1500)); process.exit(2); });
