#!/usr/bin/env node
// halt-relay: flip the FeedRelay halt bit (op 2 SetHalt) on one, several or all relays of a deployment. DRY-RUN BY DEFAULT.
//
// What the lever does (companions/docs/feed-relay-spec.md, "Purpose" 1 and "Invariants (halt gate)"): while halt = 1 the relay
// refuses Push/Crank (961 halted), so the Core mark FREEZES. It does NOT make the market reduce-only: Core never reads the halt bit.
// Until the oracle age exceeds the market's maxStaleness (Kernels.lean checkOracleFresh: age <= maxStaleness) opens, closes and
// liquidations all keep working at the frozen mark. Only after age > maxStaleness are opens and liquidations refused (106 oracleStale;
// closes still work) and anyone may run Core Op 14 StartWindDown. SetHalt(0) before then resumes cranking. Only the cfg's
// `guardian` (the Launcher's protocolOwner; a Squads vault on mainnet) can sign it. This tool never asks for, stores or prints keys.
//
//   node ops/tools/halt-relay.mjs --manifest M.json --rpc URL --cluster devnet|mainnet-beta|localnet
//        (--cfg RELAYCFG ... | --market MARKET ... | --all)  [--unhalt]  [--guardian PUBKEY]
//        [--send --keypair guardian.json]  [--emit-unsigned FILE]  [--i-have-approval]
//
//   default            build + SIMULATE the transaction(s) UNSIGNED (zero signatures: nothing broadcastable ever leaves the host); send nothing;
//                      exit 0 when the simulation succeeds. No key is read. --guardian PUBKEY (optional) checks that the relays' guardian is that key.
//   --send             really send. Requires --keypair of the guardian (or use --emit-unsigned for a Squads proposal). --keypair is refused
//                      without --send (usage error 64): the secret key is read only when a send was asked for, and only the --send payload is signed.
//   --cluster          REQUIRED and checked against the RPC's genesis hash (and the manifest's genesisHash when it has one).
//   one endpoint       the tool picks ONE RPC url (the first that answers), pins the whole run to it (no failover), checks its genesis hash and
//                      checks it again right before every sendTransaction. The other urls of the list are never used.
//   mainnet-beta       refused unless BOTH --i-have-approval AND env PERCOLATOR_MAINNET_HALT_APPROVED=yes are set. This lane never runs it on mainnet.
//   --emit-unsigned F  simulate first (refuse and write nothing when it fails), then write the unsigned message + instruction (program, accounts,
//                      data) as JSON for a multisig proposal; sends nothing.
//   relay selection    every selected cfg must be the ONLY cfg of its market, carry the market's marketId and (mode 1) be the market's oracleAuth PDA
//                      ["frly", cfg, pdaBump]; zero or several cfgs for one market are refused.
//   every relay is sent  SetHalt is idempotent (FeedRelay.lean handleSetHalt checks only the cfg and the guardian, then writes cfg.halt), so the tool sends SetHalt(h) to EVERY selected
//                      relay, whatever halt bit one read showed (a lagging node can show an old bit). Dry run and --emit-unsigned simulate/write all of them too. With --send every selected
//                      relay is then verified by a fresh read (confirmed commitment, cfg read within 30 slots of the Clock, Clock within 120 s of this host; a few retries): exit 0 and
//                      `done ok: true` only when ALL of them show the requested halt bit; otherwise exit 2 with `notVerified` listing the cfgs (check them on a second endpoint; if --all failed part-way, re-run with --cfg for the cfgs in notVerified, max 10 per run).
//                      Each chunk (10 relays) gets a fresh blockhash and its own send-failed record (with its cfgs); a throwing send or confirmation poll is recorded per chunk and the loop goes on, so the verify always runs (a refused genesis re-check or an error outside the chunk loop stops the run before it).
// Exit codes: 0 ok, 2 simulation/send/RPC failed (or a malformed simulate answer, or a relay not verified in the requested state after the send), 3 refused (guard), 64 usage.
import fs from "node:fs";
import { isMain } from "../lib/ismain.mjs";
import { parseArgs } from "node:util";
import { RpcClient, READ_ONLY_METHODS, redactUrl } from "../lib/rpc.mjs";
import { loadManifest } from "../monitor/config.mjs";
import { parseRelayCfg, RelayOff, RELAY_CFG_SIZE, MktOff, MARKET_SIZE, parseMarket, SEED_RELAY_PDA, STATUS } from "../lib/layout.mjs";
import { loadKeypair, compileMessage, serializeTx } from "../lib/tx.mjs";
import { b58decode, isPubkey, pubkeyBytes } from "../lib/base58.mjs";
import { createProgramAddress } from "../lib/pda.mjs";
import { GENESIS, isLoopback } from "../lib/genesis.mjs";
import * as rwAccounts from "../monitor/rewrite/vendor/accounts.mjs";
import * as rwConst from "../monitor/rewrite/vendor/constants.mjs";

export { GENESIS };
export const MAINNET_ENV = "PERCOLATOR_MAINNET_HALT_APPROVED";
const MAX_PER_TX = 10;
const CONFIRM_LAG_SLOTS = 30n, CONFIRM_CLOCK_SEC = 120n, VERIFY_TRIES = 5; // the verifying read after a send (see the end of run)

/** Core's market account, by the manifest's coreRules. The relay cfg and SetHalt are the same under both. */
const OLD_CORE = { size: MARKET_SIZE, dexAt: MktOff.dex, active: STATUS.ACTIVE, market: parseMarket };
const REWRITE_CORE = {
  size: rwConst.MARKET_SIZE, dexAt: rwConst.MktOff.dex, active: rwConst.STATUS.ACTIVE,
  market: (d) => { const p = rwAccounts.parseMarket(d); return { status: p.status, marketId: p.marketId, oracleAuth: p.oracleAuth.toBase58() }; },
};
const coreLayout = (cfg) => (cfg.coreRules === "rewrite-v1" ? REWRITE_CORE : OLD_CORE);

/** SetHalt (FeedRelay op 2): accounts cfg(W), guardian(S); data [2, halt u8]. Mirrors companions/client/feedrelay.ts setHalt. */
export function setHaltIx(relayProgram, cfg, guardian, halt) {
  return { programId: relayProgram, keys: [{ pubkey: cfg, isSigner: false, isWritable: true }, { pubkey: guardian, isSigner: true, isWritable: false }], data: Buffer.from([2, halt ? 1 : 0]) };
}


export async function run(argv, env = process.env, deps = {}) {
  // every event is handed to deps.emit AS IT HAPPENS (the CLI writes it to stdout synchronously): an operator who hits Ctrl-C during the
  // confirmation poll must already have seen the plan and the signature of a transaction that was sent. `out` keeps the list for callers/tests.
  const out = [], say = (o) => { out.push(o); deps.emit?.(o); };
  let args;
  try {
    args = parseArgs({ args: argv, options: {
      manifest: { type: "string" }, rpc: { type: "string", multiple: true }, "rpc-file": { type: "string" }, cluster: { type: "string" },
      cfg: { type: "string", multiple: true }, market: { type: "string", multiple: true }, all: { type: "boolean" }, unhalt: { type: "boolean" },
      keypair: { type: "string" }, guardian: { type: "string" }, send: { type: "boolean" }, "emit-unsigned": { type: "string" }, "i-have-approval": { type: "boolean" }, help: { type: "boolean", short: "h" },
    } }).values;
  } catch (e) { return { code: 64, error: e.message }; }
  if (args.help) return { code: 0, help: true };
  const refuse = (why) => ({ code: 3, refused: why });
  if (!args.manifest || !args.cluster) return { code: 64, error: "--manifest and --cluster are required" };
  if (!args.cfg?.length && !args.market?.length && !args.all) return { code: 64, error: "name the relay(s): --cfg, --market or --all" };
  if (!["devnet", "testnet", "mainnet-beta", "localnet"].includes(args.cluster)) return { code: 64, error: `unknown --cluster ${args.cluster}` };
  const send = args.send === true;
  const halt = !args.unhalt;
  // the secret key is only ever read for a real send; a dry run / proposal never signs anything
  if (args.keypair && !send) return { code: 64, error: "--keypair is only accepted together with --send (a dry run and --emit-unsigned never sign: the secret key is not read). To check the signer in a dry run use --guardian PUBKEY" };
  if (args.guardian !== undefined && !isPubkey(args.guardian)) return { code: 64, error: "--guardian must be a base58 public key" };
  if (send && args["emit-unsigned"]) return refuse("--send and --emit-unsigned are exclusive");
  const cfg = loadManifest(args.manifest);
  // --all selects relays through the manifest's Dex list: a Dex entry that is present but invalid would silently drop that Dex's relays
  if (args.all && cfg.configErrors.length) return refuse(`--all uses the manifest's Dex list, which has ${cfg.configErrors.length} bad entr${cfg.configErrors.length === 1 ? "y" : "ies"}: ${cfg.configErrors.map((e) => `${e.subject}: ${e.reason}`).join("; ").slice(0, 300)}. Fix the manifest (or name the relays with --market / --cfg); nothing was halted`);
  if (!cfg.relayPid) return refuse("manifest has no programs.feed_relay.id");
  let urls = args.rpc ?? [];
  if (args["rpc-file"]) urls = urls.concat(fs.readFileSync(args["rpc-file"], "utf8").split(/[\s,]+/).filter(Boolean));
  if (!urls.length && env.MONITOR_RPC_URL) urls = env.MONITOR_RPC_URL.split(",").map((s) => s.trim()).filter(Boolean);
  if (!urls.length) return { code: 64, error: "no RPC url (--rpc, --rpc-file or MONITOR_RPC_URL)" };
  const allow = new Set([...READ_ONLY_METHODS, "sendTransaction"]);
  const makeRpc = deps.makeRpc ?? ((u) => new RpcClient([u], { allow, ...(deps.rpcOpts ?? {}) })); // one client per url: no failover inside a client

  try {
    // ---- ONE endpoint for the whole run: the first url that answers getGenesisHash. No failover afterwards (a failover could land
    // on another cluster after the genesis check and bypass the mainnet guard).
    let rpc, pinned, genesis, lastErr;
    if (deps.rpc) { rpc = deps.rpc; pinned = urls[0]; genesis = await rpc.call("getGenesisHash"); }
    else {
      for (const u of urls) {
        try { const c = makeRpc(u); genesis = await c.call("getGenesisHash"); rpc = c; pinned = u; break; } catch (e) { lastErr = e; }
      }
      if (!rpc) return { code: 2, out, failed: `no RPC endpoint answered getGenesisHash: ${lastErr?.message ?? "no url"}` };
    }

    // ---- cluster guard: the genesis hash decides what the endpoint is, --cluster must agree with it and with the manifest
    const derived = Object.entries(GENESIS).find(([, g]) => g === genesis)?.[0] ?? "localnet";
    const want = args.cluster === "localnet" ? genesis : GENESIS[args.cluster];
    if (genesis !== want) return refuse(`--cluster ${args.cluster} but the RPC's genesis hash is ${genesis} (${derived}): wrong cluster`);
    if (derived !== args.cluster) return refuse(`--cluster ${args.cluster} but the RPC is ${derived}`);
    if (derived === "localnet" && !(deps.allowNonLoopback || isLoopback(pinned))) return refuse("--cluster localnet but the RPC url is not a loopback address");
    if (cfg.genesisHash && cfg.genesisHash !== genesis) return refuse(`manifest genesisHash ${cfg.genesisHash} != RPC genesis ${genesis}: the manifest is for another cluster`);
    const isMainnet = derived === "mainnet-beta";
    if (isMainnet) {
      if (!args["i-have-approval"] || env[MAINNET_ENV] !== "yes") return refuse(`mainnet-beta needs BOTH --i-have-approval and ${MAINNET_ENV}=yes. Khubair's approval is required; this tool is never run on mainnet by the agent lanes.`);
    }

    // ---- signer (secret key only for --send)
    let signer = null;
    if (send) {
      if (!args.keypair) return refuse("--send needs --keypair of the guardian (or use --emit-unsigned for a multisig proposal)");
      try { signer = loadKeypair(args.keypair); } catch (e) { return { code: 64, error: `keypair: ${e.message}` }; }
      if (args.guardian && args.guardian !== signer.publicKey) return refuse(`--guardian ${args.guardian} is not the --keypair's public key ${signer.publicKey}`);
    }

    // ---- resolve relay cfgs
    const wanted = new Map(); // cfg pubkey -> parsed
    const L = coreLayout(cfg);
    // guard failures (refuse, exit 3) are tagged; anything else thrown in here is an RPC failure of the pinned endpoint (exit 2)
    const guard = (m) => Object.assign(new Error(m), { guard: true });
    const parsed = (f, d) => { try { return f(d); } catch (e) { throw guard(e.message); } };
    const addCfg = (pubkey, data, owner) => {
      if (owner !== cfg.relayPid) throw guard(`${pubkey} is owned by ${owner}, not the FeedRelay program ${cfg.relayPid}`);
      wanted.set(pubkey, parsed(parseRelayCfg, data));
    };
    let allCfgs; const mineActive = []; // --all: the ACTIVE markets of the manifest's Dexes (to name the ones no relay covers)
    try {
      for (const k of args.cfg ?? []) { const { account } = await rpc.getAccount(k); if (!account) throw guard(`relay cfg ${k} does not exist`); addCfg(k, account.data, account.owner); }
      allCfgs = (await rpc.getProgramAccounts(cfg.relayPid, { dataSize: RELAY_CFG_SIZE })).accounts;
      for (const m of args.market ?? []) {
        const hits = allCfgs.filter((x) => x.data.subarray(RelayOff.market, RelayOff.market + 32).equals(b58decode(m)));
        if (hits.length !== 1) throw guard(hits.length ? `${hits.length} relay cfgs name market ${m} (${hits.map((h) => h.pubkey).join(", ")}): refusing to choose` : `no relay cfg for market ${m}`);
        addCfg(hits[0].pubkey, hits[0].data, hits[0].owner);
      }
      if (args.all) {
        const mine = new Set();
        for (const { dex } of cfg.dexes) for (const m of (await rpc.getProgramAccounts(cfg.corePid, { dataSize: L.size, memcmp: [{ offset: L.dexAt, bytes: dex }] })).accounts) { const pm = parsed(L.market, m.data); mine.add(m.pubkey); if (pm.status === L.active) mineActive.push(m.pubkey); }
        for (const a of allCfgs) { const c = parsed(parseRelayCfg, a.data); if (mine.has(c.market)) addCfg(a.pubkey, a.data, a.owner); }
      }
      // every selected cfg: the only cfg of its market, same marketId, and the market's oracleAuth is PDA(["frly", cfg, pdaBump]) of the relay program
      const parsedAll = allCfgs.map((a) => ({ pubkey: a.pubkey, ...parsed(parseRelayCfg, a.data) }));
      const links = [...wanted].filter(([, c]) => c.mode === 1);
      const mkts = links.length ? (await rpc.getMultiple([...new Set(links.map(([, c]) => c.market))])).accounts : [];
      const mktOf = new Map([...new Set(links.map(([, c]) => c.market))].map((k, i) => [k, mkts[i]]));
      for (const [k, c] of wanted) {
        const same = parsedAll.filter((x) => x.market === c.market && c.mode === 1);
        if (same.length > 1) throw guard(`${same.length} relay cfgs name market ${c.market} (${same.map((x) => x.pubkey).join(", ")}): refusing to choose`);
        if (c.mode !== 1) continue;
        const ma = mktOf.get(c.market);
        if (!ma) throw guard(`relay ${k}: its market ${c.market} does not exist`);
        if (ma.owner !== cfg.corePid) throw guard(`relay ${k}: market ${c.market} is owned by ${ma.owner}, not the Core program ${cfg.corePid}`);
        const m = parsed(L.market, ma.data);
        if (m.marketId !== c.marketId) throw guard(`relay ${k}: marketId ${c.marketId} != market ${c.market} marketId ${m.marketId}`);
        const pda = createProgramAddress([Buffer.from(SEED_RELAY_PDA), pubkeyBytes(k), Buffer.from([c.pdaBump])], cfg.relayPid);
        if (m.oracleAuth !== pda) throw guard(`relay ${k}: market ${c.market} oracleAuth ${m.oracleAuth} is not the relay PDA ${pda} (["frly", cfg, bump ${c.pdaBump}]): this cfg does not drive that market`);
      }
    } catch (e) { if (!e.guard) throw e; return refuse(`could not resolve relay cfgs: ${e.message}`); }
    if (!wanted.size) return refuse("no relay cfg matched");
    const guardians = new Set([...wanted.values()].map((c) => c.guardian));
    if (guardians.size !== 1) return refuse(`the selected relays have ${guardians.size} different guardians (${[...guardians].join(", ")}); halt them in separate runs`);
    const guardian = [...guardians][0];
    if (signer && signer.publicKey !== guardian) return refuse(`--keypair is ${signer.publicKey} but the relays' guardian is ${guardian}: SetHalt would fail 962 notGuardian`);
    if (args.guardian && args.guardian !== guardian) return refuse(`--guardian ${args.guardian} but the relays' guardian is ${guardian}: SetHalt would fail 962 notGuardian`);
    // SetHalt is idempotent: EVERY selected relay is sent, whatever the first read showed (a lagging node can show an old halt bit)
    const todo = [...wanted];
    const skipped = [...wanted].filter(([, c]) => c.halt === (halt ? 1 : 0)).map(([k]) => k);
    say({ event: "plan", cluster: derived, action: halt ? "HALT" : "UNHALT", mode: send ? "SEND" : args["emit-unsigned"] ? "EMIT-UNSIGNED (simulated first)" : "DRY-RUN (simulate only, unsigned)", rpcHost: redactUrl(pinned), guardian, relays: todo.map(([k, c]) => ({ cfg: k, market: c.market, marketId: String(c.marketId), haltNow: c.halt })), alreadyInState: skipped, alreadyInStateNote: "these looked already in state on the first read; SetHalt is idempotent, so they are sent too and verified afterwards", ...(args.all ? { notCovered: mineActive.filter((mk) => !allCfgs.some((a) => a.data.subarray(RelayOff.market, RelayOff.market + 32).equals(b58decode(mk)))), notCoveredNote: "ACTIVE markets of the manifest's Dexes with no FeedRelay cfg of this relay program: a halt cannot freeze them (RB-4, RB-5)" } : {}) });
    // ---- build transactions
    const bh = (await rpc.read("getLatestBlockhash", [{ commitment: "confirmed" }])).value;
    const chunks = []; for (let i = 0; i < todo.length; i += MAX_PER_TX) chunks.push(todo.slice(i, i + MAX_PER_TX));
    const txs = chunks.map((ch) => {
      const instructions = ch.map(([k]) => setHaltIx(cfg.relayPid, k, guardian, halt));
      const { message, signers } = compileMessage({ payer: guardian, blockhash: bh.blockhash, instructions });
      return { ch, instructions, message, signers };
    });

    // ---- simulate EVERYTHING first, always UNSIGNED (zero signatures + sigVerify:false): the RPC never sees a broadcastable transaction
    let failed = false;
    for (const [n, t] of txs.entries()) {
      const raw = serializeTx(t.message, t.signers, {});
      const sim = await rpc.read("simulateTransaction", [raw.toString("base64"), { encoding: "base64", sigVerify: false, replaceRecentBlockhash: true, commitment: "confirmed" }]);
      // an answer with no `value` object carrying `err` (a node or proxy that dropped the context wrapper, or answered `{}`) says nothing about the simulation: failure, never success
      const v = sim.value, wellFormed = v !== null && typeof v === "object" && !Array.isArray(v) && "err" in v && sim.slot !== null && sim.slot !== undefined;
      const ok = wellFormed && !v.err;
      say({ event: "simulate", tx: n, relays: t.ch.length, ok, err: wellFormed ? v.err ?? null : "malformed simulateTransaction answer (no context.slot or no value.err)", unitsConsumed: wellFormed ? v.unitsConsumed ?? null : null, logsTail: wellFormed ? (v.logs ?? []).slice(-4) : [] });
      if (!ok) failed = true;
    }
    if (failed) { say({ event: "done", ok: false, sent: false, note: "simulation failed: nothing was sent or written" }); return { code: 2, out }; }

    if (args["emit-unsigned"]) {
      fs.writeFileSync(args["emit-unsigned"], JSON.stringify({ note: "unsigned SetHalt for a multisig proposal (simulated OK before writing); the guardian must sign; blockhash expires in ~1-2 min: rebuild the transaction in your multisig UI from `instructions`", cluster: derived, guardian, instructions: txs.flatMap((t) => t.instructions.map((ix) => ({ programId: ix.programId, keys: ix.keys, dataHex: ix.data.toString("hex") }))), messageBase64: txs.map((t) => t.message.toString("base64")) }, null, 1));
      say({ event: "emitted", file: args["emit-unsigned"], transactions: txs.length });
      return { code: 0, out };
    }

    // ---- send (only with --send): the pinned endpoint's genesis is checked again right before every sendTransaction
    for (const [n, t] of txs.entries()) {
      if (!send) continue;
      const g2 = await rpc.call("getGenesisHash");
      if (g2 !== genesis) { say({ event: "done", ok: false, sent: n > 0 }); return { ...refuse(`the endpoint's genesis hash changed from ${genesis} to ${g2} during the run: nothing more was sent`), out }; }
      const cfgsOf = t.ch.map(([k]) => k);
      let sig;
      try {
        // a fresh blockhash per chunk: the first chunks' confirmation waits (up to 60 s each) must not expire the later ones
        const fbh = (await rpc.read("getLatestBlockhash", [{ commitment: "confirmed" }])).value;
        const { message, signers } = compileMessage({ payer: guardian, blockhash: fbh.blockhash, instructions: t.instructions });
        const raw = serializeTx(message, signers, { [signer.publicKey]: signer });
        say({ event: "sending", tx: n, relays: t.ch.length, cfgs: cfgsOf, note: "signed SetHalt is being sent now; if this process is interrupted after this line, check the relay cfgs before doing anything else" });
        sig = await rpc.call("sendTransaction", [raw.toString("base64"), { encoding: "base64", skipPreflight: false, preflightCommitment: "confirmed" }]);
      } catch (e) { say({ event: "send-failed", tx: n, cfgs: cfgsOf, error: String(e.message).slice(0, 300), status: null }); failed = true; continue; }
      say({ event: "sent", tx: n, cfgs: cfgsOf, signature: sig });
      say({ event: "confirming", tx: n, signature: sig, note: "waiting up to 60 s for confirmation; the transaction is already sent, Ctrl-C does not cancel it" });
      let st = null;
      try {
      for (let i = 0; i < 60 && !st; i++) { const r = await rpc.read("getSignatureStatuses", [[sig]]); const v = r.value[0]; if (v && (v.confirmationStatus === "confirmed" || v.confirmationStatus === "finalized")) st = v; else await new Promise((r2) => setTimeout(r2, deps.pollMs ?? 1000)); }
      } catch (e) { say({ event: "send-failed", tx: n, cfgs: cfgsOf, signature: sig, error: `confirmation poll failed: ${String(e.message).slice(0, 300)}`, status: null }); failed = true; continue; }
      if (!st || st.err) { say({ event: "send-failed", tx: n, cfgs: cfgsOf, signature: sig, status: st }); failed = true; continue; }
    }
    // ---- verify EVERY selected relay with a fresh read (not only the ones whose transaction was sent in this loop)
    const notVerified = [];
    if (send) {
      const want = halt ? 1 : 0; let pending = [...wanted.keys()]; const why = new Map(), nowOf = new Map();
      for (let i = 0; i < VERIFY_TRIES && pending.length; i++) {
        if (i) await new Promise((r2) => setTimeout(r2, deps.pollMs ?? 1000));
        const clk = await rpc.getClock(), nowS = BigInt(Math.floor((deps.nowMs ?? Date.now()) / 1000)), skew = nowS - clk.unixTimestamp, next = [];
        for (const k of pending) {
          const r = await rpc.getAccount(k, { commitment: "confirmed" }), now = r.account ? parseRelayCfg(r.account.data) : null, w = [];
          nowOf.set(k, now ? now.halt : null);
          if (!now || now.halt !== want) w.push(now ? `halt=${now.halt}, not ${want}` : "cfg missing");
          if (r.slot === null || r.slot === undefined || clk.slot - r.slot > CONFIRM_LAG_SLOTS) w.push(`read at slot ${r.slot ?? "unknown"}, behind the Clock slot ${clk.slot}`);
          if (skew > CONFIRM_CLOCK_SEC || skew < -CONFIRM_CLOCK_SEC) w.push(`the node's Clock (slot ${clk.slot}) is ${skew}s from this host's wall clock`);
          if (w.length) { why.set(k, w.join("; ")); next.push(k); } else say({ event: "verified", cfg: k, halt: now.halt, ok: true });
        }
        pending = next;
      }
      for (const k of pending) { say({ event: "verified", cfg: k, halt: nowOf.get(k) ?? null, ok: false, why: why.get(k) }); notVerified.push(k); }
      if (notVerified.length) failed = true;
    }
    say({ event: "done", ok: !failed, sent: send, ...(notVerified.length ? { notVerified } : {}) });
    return { code: failed ? 2 : 0, out, ...(notVerified.length ? { failed: `${notVerified.length} relay(s) NOT verified in halt=${halt ? 1 : 0}: ${notVerified.join(", ")}. SetHalt was sent to all selected relays; check these cfgs on a second endpoint before relying on the halt` } : {}) };
  } catch (e) {
    return { code: 2, out, failed: `RPC or tool error (nothing further was sent): ${String(e.message).slice(0, 300)}` };
  }
}

// stdout is written synchronously (fs.writeSync) so nothing is lost when the process is killed right after a line was produced
const emitSync = (o) => { const line = `${JSON.stringify(o)}\n`; try { fs.writeSync(1, line); } catch { process.stdout.write(line); } };
if (isMain(import.meta.url)) {
  const r = await run(process.argv.slice(2), process.env, { emit: emitSync });
  if (r.help) console.log(fs.readFileSync(new URL(import.meta.url), "utf8").split("\n").filter((l) => l.startsWith("//")).map((l) => l.slice(3)).join("\n"));
  if (r.error) console.error(`usage error: ${r.error}`);
  if (r.refused) console.error(`REFUSED: ${r.refused}`);
  if (r.failed) console.error(`FAILED: ${r.failed}`);
  process.exit(r.code);
}
