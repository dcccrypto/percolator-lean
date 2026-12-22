/**
 * finish-market.ts: complete the wind-down of ONE market that nobody owns the keys for any more (a drill market left halfway). Every step is
 * permissionless; the funder only pays fees. Devnet or local only.
 *   Op 14 StartWindDown (when oracle age > maxStaleness), Op 13 ClearDeadLeg for every portfolio with a leg on the market, Op 16 ResolveMarket,
 *   Op 17 ClaimResolved for portfolios that still hold the slot, then SetHalt(0) through ops/tools/halt-relay.mjs if the relay is still halted.
 * Env: NET, STACK_MANIFEST, EVIDENCE_DIR, OPS_DIR, RPC_FILE, TARGET_MARKET, DEVNET_FUNDER, DEVNET_PROTOCOL_OWNER
 */
import fs from "node:fs";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { Connection, Keypair, PublicKey } from "@solana/web3.js";
const HOME = process.env.HOME!, NET = process.env.NET ?? "devnet";
if (NET !== "devnet" && NET !== "local") throw new Error("devnet or local only");
const manifest = JSON.parse(fs.readFileSync(process.env.STACK_MANIFEST!, "utf8"));
const RPC = fs.readFileSync(process.env.RPC_FILE!, "utf8").trim().split(/[\s,]+/)[0];
if (/mainnet/i.test(RPC)) throw new Error("refusing mainnet");
const sdk: any = await import(process.env.SDK_SRC ?? `${HOME}/leanmig/work/percolator-sdk-lean/lean/src/index.ts`);
const { buildLegacyTx, parseMarket, parsePortfolio, customErrorCode } = sdk;
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(process.env.DEVNET_FUNDER!, "utf8"))));
const conn = new Connection(RPC, "confirmed");
const P = new PublicKey(manifest.programs.percolator.id), MKT = new PublicKey(process.env.TARGET_MARKET!);
// The market belongs to ONE Dex (the plain singleton or the Launcher-gated one). Using the wrong one makes Op 16 fail 127 dexMismatch (soak-ops 22 Dec: 9 gated markets stayed in WindDown).
// TARGET_DEX overrides; otherwise the Dex whose 32 bytes appear in the market account.
const DEXES = [manifest.singletons.dex, manifest.singletons.launcherGated?.dex].filter(Boolean).map((k: string) => new PublicKey(k));
const marketRaw = Buffer.from((await new Connection(RPC, "confirmed").getAccountInfo(MKT, "confirmed"))!.data);
const DEX = process.env.TARGET_DEX ? new PublicKey(process.env.TARGET_DEX) : (DEXES.find((d: PublicKey) => marketRaw.includes(d.toBuffer())) ?? DEXES[0]);
const EVID = process.env.EVIDENCE_DIR!; fs.mkdirSync(EVID, { recursive: true });
const out = path.join(EVID, "finish-market.log");
const log = (s: string) => { const l = `[${new Date().toISOString().slice(11, 19)}] ${s}`; console.log(l); fs.appendFileSync(out, l + "\n"); };
const sleep = (ms: number) => new Promise((r) => setTimeout(r, ms));
async function send(label: string, ixs: any[]) {
  const { blockhash, lastValidBlockHeight } = await conn.getLatestBlockhash("confirmed");
  const tx = buildLegacyTx(ixs, { payer: funder.publicKey, blockhash, computeUnits: 1_400_000 }); tx.sign(funder);
  const sig = await conn.sendRawTransaction(tx.serialize(), { preflightCommitment: "confirmed" });
  await conn.confirmTransaction({ signature: sig, blockhash, lastValidBlockHeight }, "confirmed");
  log(`${label}: ${sig.slice(0, 16)}...`); return sig;
}
const mkt = async () => parseMarket(Buffer.from((await conn.getAccountInfo(MKT, "confirmed"))!.data));
const slot = async () => BigInt(await conn.getSlot("confirmed"));
let m = await mkt();
log(`dex ${DEX.toBase58().slice(0, 8)} market ${m.marketId} status ${m.statusName} OI ${m.oiLong}/${m.oiShort} activeLegs ${m.activeLegs} maxStaleness ${m.maxStaleness}`);
if (m.statusName === "Active") {
  // a deployed keeper keeps cranking every un-halted relay: halt first (guardian), then let the mark age out
  const h = spawnSync(process.execPath, [path.join(process.env.OPS_DIR!, "tools/halt-relay.mjs"), "--manifest", process.env.STACK_MANIFEST!, "--rpc-file", process.env.RPC_FILE!, "--cluster", NET === "devnet" ? "devnet" : "localnet", "--market", MKT.toBase58(), "--send", "--keypair", process.env.DEVNET_PROTOCOL_OWNER!], { encoding: "utf8" });
  log(`halt exit ${h.status}: ${(h.stdout.split("\n").filter(Boolean).pop() ?? h.stderr).slice(0, 120)}`);
  for (;;) { m = await mkt(); if ((await slot()) - m.lastOracleSlot > m.maxStaleness) break; await sleep(2000); }
  await send("Op 14 StartWindDown", [sdk.startWindDown(P, { market: MKT })]); m = await mkt(); log(`status ${m.statusName}`);
}
const accs = await conn.getProgramAccounts(P, { filters: [{ dataSize: 976 }, { memcmp: { offset: 24, bytes: DEX.toBase58() } }], commitment: "confirmed" });
const held: { key: PublicKey; others: PublicKey[] }[] = [];
for (const a of accs) { let p; try { p = parsePortfolio(Buffer.from(a.account.data)); } catch { continue; } const here = p.legs.filter((l: any) => l.market.equals(MKT)); if (here.length) held.push({ key: a.pubkey, others: p.legs.filter((l: any) => !l.market.equals(MKT)).map((l: any) => l.market) }); }
log(`${held.length} portfolios hold a leg slot on the market`);
if (m.statusName === "WindDown") for (const h of held) { try { await send(`Op 13 ClearDeadLeg ${h.key.toBase58().slice(0, 8)}`, [sdk.clearDeadLeg(P, { dex: DEX, market: MKT, portfolio: h.key, otherMarkets: h.others })]); } catch (e: any) { log(`Op 13 ${h.key.toBase58().slice(0, 8)} failed: ${String(e.message).split("\n")[0].slice(0, 160)}`); } }
m = await mkt(); log(`OI ${m.oiLong}/${m.oiShort} activeLegs ${m.activeLegs}`);
if (m.statusName === "WindDown") { await send("Op 16 ResolveMarket", [sdk.resolveMarket(P, { dex: DEX, market: MKT })]); m = await mkt(); log(`status ${m.statusName}`); }
if (m.statusName === "Resolved") for (const h of held) { try { await send(`Op 17 ClaimResolved ${h.key.toBase58().slice(0, 8)}`, [sdk.claimResolved(P, { dex: DEX, market: MKT, portfolio: h.key })]); } catch (e: any) { log(`Op 17 ${h.key.toBase58().slice(0, 8)}: ${String(e.message).split("\n")[0].slice(0, 120)} (125 legNotFound = already cleared)`); } }
const un = spawnSync(process.execPath, [path.join(process.env.OPS_DIR!, "tools/halt-relay.mjs"), "--manifest", process.env.STACK_MANIFEST!, "--rpc-file", process.env.RPC_FILE!, "--cluster", NET === "devnet" ? "devnet" : "localnet", "--market", MKT.toBase58(), "--unhalt", "--send", "--keypair", process.env.DEVNET_PROTOCOL_OWNER!], { encoding: "utf8" });
log(`unhalt exit ${un.status}: ${(un.stdout.split("\n").filter(Boolean).pop() ?? un.stderr).slice(0, 200)}`);
m = await mkt(); log(`final: status ${m.statusName} OI ${m.oiLong}/${m.oiShort} activeLegs ${m.activeLegs}`);
