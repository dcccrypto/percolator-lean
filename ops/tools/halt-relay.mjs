#!/usr/bin/env node
// halt-relay: flip the FeedRelay halt bit (op 2 SetHalt) on one, several or all relays of a deployment. DRY-RUN BY DEFAULT.
//
// What the lever does (companions/docs/feed-relay-spec.md, "Purpose" 1 and "Invariants (halt gate)"): while halt = 1 the relay
// refuses Push/Crank (961 halted), the Core mark ages, after the market's maxStaleness opens/liquidations are refused (reduce-only:
// closes still work) and anyone may run Core Op 14 StartWindDown. SetHalt(0) before maxStaleness resumes trading. Only the cfg's
// `guardian` (the Launcher's protocolOwner; a Squads vault on mainnet) can sign it. This tool never asks for, stores or prints keys.
//
//   node ops/tools/halt-relay.mjs --manifest M.json --rpc URL --cluster devnet|mainnet-beta|localnet
//        (--cfg RELAYCFG ... | --market MARKET ... | --all)  [--unhalt]  [--keypair guardian.json]
//        [--send]  [--emit-unsigned FILE]  [--i-have-approval]
//
//   default            build + SIMULATE the transaction(s); send nothing; exit 0 when the simulation succeeds.
//   --send             really send. Requires --keypair of the guardian (or use --emit-unsigned for a Squads proposal).
//   --cluster          REQUIRED and checked against the RPC's genesis hash (and the manifest's genesisHash when it has one).
//   mainnet-beta       refused unless BOTH --i-have-approval AND env PERCOLATOR_MAINNET_HALT_APPROVED=yes are set. This lane never runs it on mainnet.
//   --emit-unsigned F  write the unsigned message + instruction (program, accounts, data) as JSON for a multisig proposal; sends nothing.
// Exit codes: 0 ok, 2 simulation/send failed, 3 refused (guard), 64 usage.
import fs from "node:fs";
import { isMain } from "../lib/ismain.mjs";
import { parseArgs } from "node:util";
import { RpcClient, READ_ONLY_METHODS } from "../lib/rpc.mjs";
import { loadManifest } from "../monitor/config.mjs";
import { parseRelayCfg, RelayOff, RELAY_CFG_SIZE, MktOff, MARKET_SIZE, parseMarket } from "../lib/layout.mjs";
import { loadKeypair, compileMessage, serializeTx } from "../lib/tx.mjs";
import { b58decode } from "../lib/base58.mjs";

export const GENESIS = {
  "mainnet-beta": "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d",
  devnet: "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG",
  testnet: "4uhcVJyU9pJkvQyS88uRDiswHXSCkY3zQawwpjk2NsNY",
};
export const MAINNET_ENV = "PERCOLATOR_MAINNET_HALT_APPROVED";
const MAX_PER_TX = 10;

/** SetHalt (FeedRelay op 2): accounts cfg(W), guardian(S); data [2, halt u8]. Mirrors companions/client/feedrelay.ts setHalt. */
export function setHaltIx(relayProgram, cfg, guardian, halt) {
  return { programId: relayProgram, keys: [{ pubkey: cfg, isSigner: false, isWritable: true }, { pubkey: guardian, isSigner: true, isWritable: false }], data: Buffer.from([2, halt ? 1 : 0]) };
}

const isLoopback = (u) => { try { const h = new URL(u).hostname; return h === "127.0.0.1" || h === "localhost" || h === "[::1]" || h === "::1"; } catch { return false; } };

export async function run(argv, env = process.env, deps = {}) {
  const out = [], say = (o) => out.push(o);
  const log = deps.log ?? ((o) => console.log(JSON.stringify(o)));
  let args;
  try {
    args = parseArgs({ args: argv, options: {
      manifest: { type: "string" }, rpc: { type: "string", multiple: true }, "rpc-file": { type: "string" }, cluster: { type: "string" },
      cfg: { type: "string", multiple: true }, market: { type: "string", multiple: true }, all: { type: "boolean" }, unhalt: { type: "boolean" },
      keypair: { type: "string" }, send: { type: "boolean" }, "emit-unsigned": { type: "string" }, "i-have-approval": { type: "boolean" }, help: { type: "boolean", short: "h" },
    } }).values;
  } catch (e) { return { code: 64, error: e.message }; }
  if (args.help) return { code: 0, help: true };
  const refuse = (why) => ({ code: 3, refused: why });
  if (!args.manifest || !args.cluster) return { code: 64, error: "--manifest and --cluster are required" };
  if (!args.cfg?.length && !args.market?.length && !args.all) return { code: 64, error: "name the relay(s): --cfg, --market or --all" };
  if (!["devnet", "testnet", "mainnet-beta", "localnet"].includes(args.cluster)) return { code: 64, error: `unknown --cluster ${args.cluster}` };
  const send = args.send === true;
  const halt = !args.unhalt;
  const cfg = loadManifest(args.manifest);
  if (!cfg.relayPid) return refuse("manifest has no programs.feed_relay.id");
  let urls = args.rpc ?? [];
  if (args["rpc-file"]) urls = urls.concat(fs.readFileSync(args["rpc-file"], "utf8").split(/[\s,]+/).filter(Boolean));
  if (!urls.length && env.MONITOR_RPC_URL) urls = env.MONITOR_RPC_URL.split(",").map((s) => s.trim()).filter(Boolean);
  if (!urls.length) return { code: 64, error: "no RPC url (--rpc, --rpc-file or MONITOR_RPC_URL)" };
  const rpc = deps.rpc ?? new RpcClient(urls, { allow: new Set([...READ_ONLY_METHODS, "sendTransaction"]) });

  // ---- cluster guard: the genesis hash decides what the endpoint is, --cluster must agree with it and with the manifest
  const genesis = await rpc.call("getGenesisHash");
  const derived = Object.entries(GENESIS).find(([, g]) => g === genesis)?.[0] ?? "localnet";
  const want = args.cluster === "localnet" ? genesis : GENESIS[args.cluster];
  if (genesis !== want) return refuse(`--cluster ${args.cluster} but the RPC's genesis hash is ${genesis} (${derived}): wrong cluster`);
  if (derived !== args.cluster) return refuse(`--cluster ${args.cluster} but the RPC is ${derived}`);
  if (derived === "localnet" && !(deps.allowNonLoopback || urls.every(isLoopback))) return refuse("--cluster localnet but the RPC url is not a loopback address");
  if (cfg.genesisHash && cfg.genesisHash !== genesis) return refuse(`manifest genesisHash ${cfg.genesisHash} != RPC genesis ${genesis}: the manifest is for another cluster`);
  const isMainnet = derived === "mainnet-beta";
  if (isMainnet) {
    if (!args["i-have-approval"] || env[MAINNET_ENV] !== "yes") return refuse(`mainnet-beta needs BOTH --i-have-approval and ${MAINNET_ENV}=yes. Khubair's approval is required; this tool is never run on mainnet by the agent lanes.`);
  }

  // ---- signer
  let signer = null;
  if (args.keypair) { try { signer = loadKeypair(args.keypair); } catch (e) { return { code: 64, error: `keypair: ${e.message}` }; } }
  if (send && !signer) return refuse("--send needs --keypair of the guardian (or use --emit-unsigned for a multisig proposal)");
  if (send && args["emit-unsigned"]) return refuse("--send and --emit-unsigned are exclusive");

  // ---- resolve relay cfgs
  const wanted = new Map(); // cfg pubkey -> parsed
  const addCfg = (pubkey, data, owner) => {
    if (owner !== cfg.relayPid) throw new Error(`${pubkey} is owned by ${owner}, not the FeedRelay program ${cfg.relayPid}`);
    wanted.set(pubkey, parseRelayCfg(data));
  };
  try {
    for (const k of args.cfg ?? []) { const { account } = await rpc.getAccount(k); if (!account) throw new Error(`relay cfg ${k} does not exist`); addCfg(k, account.data, account.owner); }
    const all = (await rpc.getProgramAccounts(cfg.relayPid, { dataSize: RELAY_CFG_SIZE })).accounts;
    for (const m of args.market ?? []) { const a = all.find((x) => x.data.subarray(RelayOff.market, RelayOff.market + 32).equals(b58decode(m))); if (!a) throw new Error(`no relay cfg for market ${m}`); addCfg(a.pubkey, a.data, a.owner); }
    if (args.all) {
      const mine = new Set();
      for (const { dex } of cfg.dexes) for (const m of (await rpc.getProgramAccounts(cfg.corePid, { dataSize: MARKET_SIZE, memcmp: [{ offset: MktOff.dex, bytes: dex }] })).accounts) { parseMarket(m.data); mine.add(m.pubkey); }
      for (const a of all) { const c = parseRelayCfg(a.data); if (mine.has(c.market)) addCfg(a.pubkey, a.data, a.owner); }
    }
  } catch (e) { return refuse(`could not resolve relay cfgs: ${e.message}`); }
  if (!wanted.size) return refuse("no relay cfg matched");
  const guardians = new Set([...wanted.values()].map((c) => c.guardian));
  if (guardians.size !== 1) return refuse(`the selected relays have ${guardians.size} different guardians (${[...guardians].join(", ")}); halt them in separate runs`);
  const guardian = [...guardians][0];
  if (signer && signer.publicKey !== guardian) return refuse(`--keypair is ${signer.publicKey} but the relays' guardian is ${guardian}: SetHalt would fail 962 notGuardian`);
  const todo = [...wanted].filter(([, c]) => c.halt !== (halt ? 1 : 0));
  const skipped = [...wanted].filter(([, c]) => c.halt === (halt ? 1 : 0)).map(([k]) => k);
  say({ event: "plan", cluster: derived, action: halt ? "HALT" : "UNHALT", mode: send ? "SEND" : args["emit-unsigned"] ? "EMIT-UNSIGNED" : "DRY-RUN (simulate only)", guardian, relays: todo.map(([k, c]) => ({ cfg: k, market: c.market, marketId: String(c.marketId), haltNow: c.halt })), alreadyInState: skipped });
  if (!todo.length) { say({ event: "noop", reason: `every selected relay already has halt=${halt ? 1 : 0}` }); return { code: 0, out }; }

  // ---- build transactions
  const bh = (await rpc.call("getLatestBlockhash", [{ commitment: "confirmed" }])).value;
  const chunks = []; for (let i = 0; i < todo.length; i += MAX_PER_TX) chunks.push(todo.slice(i, i + MAX_PER_TX));
  const txs = chunks.map((ch) => {
    const instructions = ch.map(([k]) => setHaltIx(cfg.relayPid, k, guardian, halt));
    const { message, signers } = compileMessage({ payer: guardian, blockhash: bh.blockhash, instructions });
    return { ch, instructions, message, signers };
  });
  if (args["emit-unsigned"]) {
    fs.writeFileSync(args["emit-unsigned"], JSON.stringify({ note: "unsigned SetHalt for a multisig proposal; the guardian must sign; blockhash expires in ~1-2 min: rebuild the transaction in your multisig UI from `instructions`", cluster: derived, guardian, instructions: txs.flatMap((t) => t.instructions.map((ix) => ({ programId: ix.programId, keys: ix.keys, dataHex: ix.data.toString("hex") }))), messageBase64: txs.map((t) => t.message.toString("base64")) }, null, 1));
    say({ event: "emitted", file: args["emit-unsigned"], transactions: txs.length });
    return { code: 0, out };
  }

  // ---- simulate (always), then send when asked
  let failed = false;
  for (const [n, t] of txs.entries()) {
    const raw = serializeTx(t.message, t.signers, signer ? { [signer.publicKey]: signer } : {});
    const sim = await rpc.call("simulateTransaction", [raw.toString("base64"), { encoding: "base64", sigVerify: false, replaceRecentBlockhash: true, commitment: "confirmed" }]);
    const ok = !sim.value.err;
    say({ event: "simulate", tx: n, relays: t.ch.length, ok, err: sim.value.err ?? null, unitsConsumed: sim.value.unitsConsumed ?? null, logsTail: (sim.value.logs ?? []).slice(-4) });
    if (!ok) { failed = true; continue; }
    if (!send) continue;
    const sig = await rpc.call("sendTransaction", [raw.toString("base64"), { encoding: "base64", skipPreflight: false, preflightCommitment: "confirmed" }]);
    say({ event: "sent", tx: n, signature: sig });
    let st = null;
    for (let i = 0; i < 60 && !st; i++) { const r = await rpc.call("getSignatureStatuses", [[sig]]); const v = r.value[0]; if (v && (v.confirmationStatus === "confirmed" || v.confirmationStatus === "finalized")) st = v; else await new Promise((r2) => setTimeout(r2, deps.pollMs ?? 1000)); }
    if (!st || st.err) { say({ event: "send-failed", tx: n, signature: sig, status: st }); failed = true; continue; }
    for (const [k] of t.ch) {
      const { account } = await rpc.getAccount(k, { commitment: "confirmed" }); const now = parseRelayCfg(account.data);
      const verified = now.halt === (halt ? 1 : 0);
      say({ event: "verified", cfg: k, halt: now.halt, ok: verified }); if (!verified) failed = true;
    }
  }
  say({ event: "done", ok: !failed, sent: send });
  void log;
  return { code: failed ? 2 : 0, out };
}

if (isMain(import.meta.url)) {
  const r = await run(process.argv.slice(2));
  if (r.help) console.log(fs.readFileSync(new URL(import.meta.url), "utf8").split("\n").filter((l) => l.startsWith("//")).map((l) => l.slice(3)).join("\n"));
  for (const o of r.out ?? []) console.log(JSON.stringify(o));
  if (r.error) console.error(`usage error: ${r.error}`);
  if (r.refused) console.error(`REFUSED: ${r.refused}`);
  process.exit(r.code);
}
