/**
 * PushFeed devnet setup (idempotent): InitRoot, one set per class, one feed per market. The program must already be deployed (solana program
 * deploy, upgrade authority = the funder). Devnet only: refuses any RPC whose genesis is not devnet's.
 *
 * Env: SOLANA_RPC_URL, PUSHFEED_ID, FUNDER (key file; = upgrade authority, pays), KEYS_DIR (admin.json, guardian.json, pauser0.json, pauser1.json,
 *      pusher-<i>.json, feed-<market>.json are created here if missing; never printed),
 *      MARKETS (json file: [{name, set, policyTemplate (path to a pusher policy without "feed")}]), POLICY_OUT (dir: final pusher policies),
 *      SETS (json file: {<name>: {k, maxAgeSlots, maxAgeSecs, maxFutureSecs, bandBps, confCapBps, pushers: [i, ...]}}), OUT (manifest json).
 * Output OUT: {program, root, admin, guardian, pausers, sets: {name: {address, pushers: [pubkey]}}, feeds: {market: {address, set, policyHash}}}.
 */
import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, sendAndConfirmTransaction } from "@solana/web3.js";
import * as pf from "../client/pushfeed.js";

const DEVNET_GENESIS = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";
const need = (n: string) => { const v = process.env[n]; if (!v) { console.error(`${n} is required`); process.exit(2); } return v; };
const conn = new Connection(need("SOLANA_RPC_URL"), "confirmed");
const PROG = new PublicKey(need("PUSHFEED_ID"));
const loadKey = (f: string) => Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(f, "utf8"))));
const KEYS = need("KEYS_DIR");
function keyFile(name: string): Keypair {
  const f = path.join(KEYS, `${name}.json`);
  if (!fs.existsSync(f)) { const k = Keypair.generate(); fs.writeFileSync(f, JSON.stringify(Array.from(k.secretKey)), { mode: 0o600 }); }
  return loadKey(f);
}
/** RFC 8785 JCS for JSON without floats: sorted keys (UTF-16 order = JS sort), no whitespace, ECMAScript number/string serialisation. */
export const jcs = (v: any): string =>
  Array.isArray(v) ? `[${v.map(jcs).join(",")}]`
  : v !== null && typeof v === "object" ? `{${Object.keys(v).sort().map((k) => `${JSON.stringify(k)}:${jcs(v[k])}`).join(",")}}`
  : JSON.stringify(v);
export const policyHash = (policy: any): Buffer => crypto.createHash("sha256").update(Buffer.from(jcs(policy), "utf8")).digest();
const send = (ixs: any[], signers: Keypair[]) => sendAndConfirmTransaction(conn, new Transaction().add(...ixs), signers, { commitment: "confirmed" });

async function main() {
  if ((await conn.getGenesisHash()) !== DEVNET_GENESIS) throw new Error("refusing: RPC is not devnet");
  const funder = loadKey(need("FUNDER"));
  fs.mkdirSync(KEYS, { recursive: true, mode: 0o700 });
  const admin = keyFile("admin"), guardian = keyFile("guardian"), pauser0 = keyFile("pauser0"), pauser1 = keyFile("pauser1");
  const outF = need("OUT");
  const out: any = fs.existsSync(outF) ? JSON.parse(fs.readFileSync(outF, "utf8")) : { sets: {}, feeds: {} };
  out.program = PROG.toBase58();
  const [root] = pf.deriveRoot(PROG);
  out.root = root.toBase58(); out.admin = admin.publicKey.toBase58(); out.guardian = guardian.publicKey.toBase58();
  out.pausers = [pauser0.publicKey.toBase58(), pauser1.publicKey.toBase58()];
  // fees for the admin (it signs InitSet / InitFeed; the funder pays rent)
  if ((await conn.getBalance(admin.publicKey)) < 50_000_000) await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: admin.publicKey, lamports: 100_000_000 })], [funder]);

  if (!(await conn.getAccountInfo(root))) {
    await send([pf.initRoot(PROG, { authority: funder.publicKey, admin: admin.publicKey, guardian: guardian.publicKey, pauser0: pauser0.publicKey, pauser1: pauser1.publicKey, addDelaySlots: 216_000n })], [funder]);
    console.log(`root ${root.toBase58()} created`);
  }
  const sets = JSON.parse(fs.readFileSync(need("SETS"), "utf8"));
  for (const [name, s] of Object.entries<any>(sets)) {
    if (out.sets[name]) continue;
    const pushers = (s.pushers as number[]).map((i) => keyFile(`pusher-${i}`));
    for (const p of pushers) if ((await conn.getBalance(p.publicKey)) < 200_000_000) await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: p.publicKey, lamports: 500_000_000 })], [funder]);
    const set = Keypair.generate();
    const lam = await conn.getMinimumBalanceForRentExemption(pf.SET_SIZE);
    await send([
      SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: set.publicKey, lamports: lam, space: pf.SET_SIZE, programId: PROG }),
      pf.initSet(PROG, { set: set.publicKey, admin: admin.publicKey, keys: pushers.map((p) => p.publicKey), params: {
        k: BigInt(s.k), maxAgeSlots: BigInt(s.maxAgeSlots), maxAgeSecs: BigInt(s.maxAgeSecs), maxFutureSecs: BigInt(s.maxFutureSecs), bandBps: BigInt(s.bandBps), confCapBps: BigInt(s.confCapBps) } }),
    ], [funder, set, admin]);
    out.sets[name] = { address: set.publicKey.toBase58(), pushers: pushers.map((p) => p.publicKey.toBase58()), pusherKeyFiles: (s.pushers as number[]).map((i) => path.join(KEYS, `pusher-${i}.json`)) };
    fs.writeFileSync(outF, JSON.stringify(out, null, 2));
    console.log(`set ${name} ${set.publicKey.toBase58()} (${pushers.length} keys, k=${s.k})`);
  }
  const markets = JSON.parse(fs.readFileSync(need("MARKETS"), "utf8"));
  const polOut = need("POLICY_OUT");
  fs.mkdirSync(polOut, { recursive: true });
  for (const m of markets) {
    if (out.feeds[m.name]) continue;
    const setPk = new PublicKey(out.sets[m.set].address);
    // the feed address is part of the policy, so the keypair comes first, then the hash (kept in KEYS_DIR: a rerun reuses it)
    const feed = keyFile(`feed-${m.name}`);
    const policy = { ...JSON.parse(fs.readFileSync(m.policyTemplate, "utf8")), feed: feed.publicKey.toBase58() };
    if (policy.market !== m.name) throw new Error(`policy ${m.policyTemplate}: market ${policy.market} != ${m.name}`);
    const h = policyHash(policy);
    if (!(await conn.getAccountInfo(feed.publicKey))) {
      const lam = await conn.getMinimumBalanceForRentExemption(pf.FEED_SIZE);
      await send([
        SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: feed.publicKey, lamports: lam, space: pf.FEED_SIZE, programId: PROG }),
        pf.initFeed(PROG, { feed: feed.publicKey, set: setPk, admin: admin.publicKey, unitExp: policy.unitExp ?? -6, policyHash: h }),
      ], [funder, feed, admin]);
    }
    const onchain = pf.parseFeed(Buffer.from((await conn.getAccountInfo(feed.publicKey))!.data));
    if (Buffer.compare(Buffer.from(onchain.policyHash), h) !== 0) throw new Error(`feed ${m.name}: on-chain policyHash differs from the policy (rerun with the original template)`);
    fs.writeFileSync(path.join(polOut, `${m.name}.json`), JSON.stringify(policy, null, 2));
    out.feeds[m.name] = { address: feed.publicKey.toBase58(), set: m.set, policyHash: h.toString("hex") };
    fs.writeFileSync(outF, JSON.stringify(out, null, 2));
    console.log(`feed ${m.name} ${feed.publicKey.toBase58()}`);
  }
  fs.writeFileSync(outF, JSON.stringify(out, null, 2));
}
main().catch((e) => { console.error(String(e?.stack ?? e).slice(0, 2000)); process.exit(1); });
