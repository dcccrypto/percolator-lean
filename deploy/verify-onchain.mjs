#!/usr/bin/env node
// verify-onchain.mjs: READ-ONLY after-deploy verification against the certified bytes. No keys, no sends.
//   node deploy/verify-onchain.mjs --rpc URL [--rpc2 URL2] --release deploy/release.json
//        (--program-id-map ids.json | --devnet-ids)
//        (--expect-authority-from plan.json | --expect-authority <pubkey|none> | --no-authority-check) [--only a,b]
//        [--allow-zero-tail] [--cluster mainnet-beta|devnet|localnet] [--json OUT] [--commitment finalized|confirmed] [--retry-secs N]
//        [--max-slot-skew N] [--prior-authority KEY] [--rpc-timeout-ms N] [--rpc-retries N]
// --cluster is REQUIRED unless every RPC is on loopback; an unknown name is refused; the RPC genesis hash is always printed.
// An authority flag is REQUIRED: --no-authority-check is the explicit opt-out and prints AUTHORITY NOT CHECKED next to the PASS.
// --retry-secs N: re-run the whole check every 3 s, but ONLY while the state is "not visible yet": an account is still MISSING (a
//   just-landed deploy is not `finalized` yet) or the ONLY difference is the upgrade authority AND the observed authority is the
//   one given with --prior-authority (a just-landed set-upgrade-authority is not `finalized` yet, so the node still shows the old
//   holder). A difference in bytes, length, loader, owner, executable flag or PDA, or an authority that is not --prior-authority, is
//   final at once: never retried. Every read is recorded (printed when there was more than one, and written to --json).
//   A pass that follows a failing read needs two passing reads in a row, with context slots that never go backwards per RPC and are
//   strictly newer than every failing read of that RPC; a pass from an older (lagging) node does not count, it is "not yet".
//   1 RPC can still lie on a single read; --rpc2 (an independent provider on a different host) is the cover.
// --prior-authority KEY: the authority that is being replaced (the deployer, in the plan's step n.6). Only this value is retried.
// --rpc-timeout-ms N: per-call HTTP timeout (default 15000). --rpc-retries N: retries of a failed call (default 6, 1-6 s backoff).
// On exit 2 (RPC error, timeout, genesis mismatch) --json is still written: the reads so far plus an `error` field.
// Exit 0 = every checked program matches (and at least one was checked), 1 = any difference or 0 programs checked, 2 = usage / RPC error.
import { writeFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { LOADER_V3, PROGRAMDATA_HEADER, PROGRAM_ACCT_LEN, GENESIS_HASH as GENESIS, CLUSTER_NAMES, isLoopbackUrl, sha256hex, programDataAddress, parseProgramAccount, parseProgramData, loadJson, makeRpc, DEFAULT_RPC_TIMEOUT_MS, releaseSet, isPubkey, isMain } from './lib/common.mjs';

export const COMMITMENTS = ['finalized', 'confirmed']; // `processed` is not a state a release record may rest on
export const DEFAULT_MAX_SLOT_SKEW = 300; // slots (~2 min): two RPCs read one after the other may differ by this much, no more

/** Endpoint policy (pure): returns an error string or null. Runs BEFORE any RPC call. */
export function endpointPolicy({ cluster, urls }) {
  if (cluster != null && !CLUSTER_NAMES.includes(cluster)) return `unknown --cluster ${JSON.stringify(cluster)} (want ${CLUSTER_NAMES.join('|')})`;
  const remote = urls.filter((u) => !isLoopbackUrl(u));
  if (cluster == null && remote.length) return `--cluster is required: the RPC host of ${remote.length > 1 ? 'some RPCs are' : 'the RPC is'} not loopback, so the genesis hash must be checked (--cluster ${CLUSTER_NAMES.filter((c) => c !== 'localnet').join('|')})`;
  if (cluster === 'localnet' && remote.length) return '--cluster localnet needs every RPC on loopback (127.0.0.1 / localhost / ::1)';
  // two RPC flags on one remote host are one provider: "2 RPCs agree" would then be a single provider agreeing with itself (loopback twice is the rehearsal)
  const hosts = remote.map((u) => { try { return new URL(u).hostname.toLowerCase(); } catch { return null; } }).filter(Boolean);
  if (hosts.length > 1 && new Set(hosts).size < hosts.length) return '--rpc and --rpc2 are on the same host: the second RPC must be an independent provider (a different host)';
  return null;
}

/** Read and check the genesis hash of every RPC. Always returns the hashes; error is set on a mismatch. */
export async function genesisGate(rpcs, cluster) {
  const lines = []; let error = null;
  for (const [i, r] of rpcs.entries()) {
    const g = await r.getGenesisHash();
    const known = Object.entries(GENESIS).find(([, h]) => h === g)?.[0] ?? null;
    let verdict;
    if (cluster === 'mainnet-beta' || cluster === 'devnet') {
      if (g !== GENESIS[cluster]) { error ??= `rpc${i + 1} genesis ${g} is not ${cluster} (${GENESIS[cluster]})`; verdict = `NOT ${cluster}`; } else verdict = `${cluster}: OK`;
    } else if (cluster === 'localnet') {
      if (known) { error ??= `rpc${i + 1} genesis ${g} is ${known}, but --cluster localnet`; verdict = `IS ${known}, NOT localnet`; } else verdict = 'localnet: OK (not a public cluster)';
    } else verdict = `loopback RPC, no --cluster: genesis not compared${known ? ` (this is ${known})` : ''}`;
    lines.push(`rpc${i + 1} genesis ${g} (${verdict})`);
  }
  return { lines, error };
}

/**
 * Verify one program on one RPC. Returns { ok, diffs[], facts }.
 * expectAuthority: undefined = do not check, null = must be burned (None), string = must equal.
 * priorAuthority: the holder being replaced; an authority-only difference whose observed authority is exactly this key is retryable (not finalized yet), any other is final.
 */
export async function verifyProgram(rpc, p, programId, { expectAuthority, priorAuthority = null, allowZeroTail = false, commitment = 'finalized' }) {
  const diffs = [];
  const facts = { name: p.name, programId };
  const D = (m) => diffs.push(m);
  let authDiffs = 0; // authority-only differences (and only while the holder is still priorAuthority) are the one non-missing state that can be "not finalized yet"
  const A = (m) => { authDiffs++; diffs.push(m); };
  const { slot, account: acct } = await rpc.getAccount(programId, commitment);
  facts.slot = slot;
  if (!acct) { D(`program account ${programId} does not exist`); return { ok: false, retryable: true, diffs, facts }; }
  if (acct.owner !== LOADER_V3) D(`program owner is ${acct.owner}, want upgradeable loader v3 ${LOADER_V3}`);
  if (!acct.executable) D('program account is not executable');
  if (acct.data.length !== PROGRAM_ACCT_LEN) D(`program account data is ${acct.data.length} B, want ${PROGRAM_ACCT_LEN}`);
  const pa = parseProgramAccount(acct.data);
  if (!pa.ok) { D(pa.why); return { ok: false, diffs, facts }; }
  const derived = programDataAddress(programId);
  if (pa.programDataAddress !== derived) D(`programdata address in the program account ${pa.programDataAddress} != derived PDA ${derived}`);
  facts.programData = pa.programDataAddress;
  const { slot: pdSlot, account: pd } = await rpc.getAccount(pa.programDataAddress, commitment);
  facts.pdSlot = pdSlot;
  // retryable = the ONLY problem is an account that is not visible yet (a just-landed deploy); anything else wrong in present bytes is final
  if (!pd) { D(`programdata account ${pa.programDataAddress} does not exist`); return { ok: false, retryable: diffs.length === 1, diffs, facts }; }
  if (pd.owner !== LOADER_V3) D(`programdata owner is ${pd.owner}, want ${LOADER_V3}`);
  const st = parseProgramData(pd.data);
  if (!st.ok) { D(st.why); return { ok: false, diffs, facts }; }
  facts.authority = st.authority; facts.lastDeploySlot = st.slot.toString();
  // an honest node cannot serve a state deployed at slot S from a context before S: that is a stale or lying RPC
  if (BigInt(pdSlot) < st.slot) D(`RPC context slot ${pdSlot} is before the programdata last-deploy slot ${st.slot} (stale or inconsistent RPC)`);
  const elf = st.elf;
  facts.elfLen = elf.length;
  let hashed = elf;
  if (elf.length !== p.len) {
    if (!allowZeroTail) D(`ELF length ${elf.length} != certified ${p.len} (zero tail needs --allow-zero-tail)`);
    else if (elf.length < p.len) D(`ELF length ${elf.length} < certified ${p.len}`);
    else {
      const tail = elf.subarray(p.len);
      if (tail.some((b) => b !== 0)) D(`bytes after the certified length ${p.len} are not all zero`);
      hashed = elf.subarray(0, p.len);
      facts.zeroTail = elf.length - p.len;
    }
  }
  const h = sha256hex(hashed);
  facts.sha256 = h;
  if (h !== p.sha256) D(`sha256 ${h} != certified ${p.sha256}`);
  if (expectAuthority !== undefined) {
    if (expectAuthority === null && st.authority !== null) A(`upgrade authority is ${st.authority}, want None (burned)`);
    else if (expectAuthority !== null && st.authority !== expectAuthority) A(`upgrade authority is ${st.authority === null ? 'None (burned)' : st.authority}, want ${expectAuthority}`);
  }
  return { ok: diffs.length === 0, retryable: diffs.length > 0 && authDiffs === diffs.length && priorAuthority != null && st.authority === priorAuthority, diffs, facts };
}

/** Resolve the expected authority of one program from plan.json (final authority of the plan). */
export function expectedFromPlan(plan, name) {
  const q = plan.programs.find((x) => x.name === name);
  if (!q) throw new Error(`plan.json has no program ${name}`);
  const a = q.authority;
  if (a.kind === 'burn') return null;
  if (a.kind === 'unset' || a.target === 'UNSET' || !isPubkey(a.target)) throw new Error(`plan.json authority for ${name} is not concrete (${a.policy})`);
  return a.target;
}

/**
 * Verify all programs on every rpc; the RPCs must agree on facts (sha256, authority, length, programdata, last deploy slot)
 * and their context slots must be within maxSlotSkew of each other.
 * An authority expectation is mandatory: pass plan, expectAuthority (null = burned), or noAuthorityCheck: true explicitly.
 */
export async function verifyAll({ rpcs, release, ids, plan = null, expectAuthority, priorAuthority = null, noAuthorityCheck = false, only = null, allowZeroTail = false, commitment = 'finalized', maxSlotSkew = DEFAULT_MAX_SLOT_SKEW }) {
  const results = [];
  let programs = releaseSet(release);
  if (only) {
    if (only.length === 0) throw new Error('--only is empty: nothing would be checked');
    const missing = only.filter((n) => !programs.some((p) => p.name === n));
    if (missing.length) throw new Error(`--only names not in the release set: ${missing.join(',')}`);
    programs = programs.filter((p) => only.includes(p.name));
  }
  if (!plan && expectAuthority === undefined && !noAuthorityCheck) throw new Error('no authority expectation: pass a plan, an expected authority, or noAuthorityCheck explicitly');
  if (rpcs.length === 0) throw new Error('no RPC');
  for (const p of programs) {
    const programId = ids[p.name];
    if (!programId || !isPubkey(programId)) { results.push({ name: p.name, ok: false, retryable: false, authorityChecked: !noAuthorityCheck, perRpc: [], diffs: [`no program id for ${p.name} in the id map`] }); continue; }
    let exp = expectAuthority;
    if (plan) exp = expectedFromPlan(plan, p.name);
    const perRpc = [];
    for (const rpc of rpcs) perRpc.push(await verifyProgram(rpc, p, programId, { expectAuthority: noAuthorityCheck ? undefined : exp, priorAuthority, allowZeroTail, commitment }));
    const diffs = [];
    perRpc.forEach((r, i) => r.diffs.forEach((d) => diffs.push(`rpc${i + 1}: ${d}`)));
    if (perRpc.length > 1) {
      const key = (r) => JSON.stringify([r.facts.sha256 ?? null, r.facts.authority ?? null, r.facts.elfLen ?? null, r.facts.programData ?? null, r.facts.lastDeploySlot ?? null]);
      const k0 = key(perRpc[0]);
      perRpc.forEach((r, i) => { if (i > 0 && key(r) !== k0) diffs.push(`RPC DISAGREEMENT: rpc1 ${k0} vs rpc${i + 1} ${key(r)}`); });
      const slots = perRpc.flatMap((r) => [r.facts.slot, r.facts.pdSlot]).filter((x) => x != null);
      if (slots.length && Math.max(...slots) - Math.min(...slots) > maxSlotSkew) diffs.push(`RPC SLOT SKEW: context slots ${perRpc.map((r, i) => `rpc${i + 1}=${r.facts.pdSlot ?? r.facts.slot}`).join(' ')} differ by more than ${maxSlotSkew} (one RPC is stale)`);
    }
    // retryable = missing account and/or prior-holder authority-only differences on some RPC, nothing else wrong; any other failure is final
    const retryable = perRpc.some((r) => r.retryable) && perRpc.every((r) => r.ok || r.retryable);
    results.push({ name: p.name, programId, ok: diffs.length === 0, retryable: diffs.length > 0 && retryable, authorityChecked: !noAuthorityCheck, diffs, perRpc: perRpc.map((r) => ({ ...r.facts, ok: r.ok, retryable: !!r.retryable, diffs: r.diffs })) });
  }
  return results;
}

/**
 * Record one read of every program and judge it against the reads before it (state is per run, per program, per RPC).
 * A read whose context slot is OLDER than any earlier read of that RPC (lagging or load-balanced node), or not newer than an
 * earlier FAILING read of that RPC, cannot make a program pass: it is turned into a retryable "not yet". A failing read raises the
 * failing mark, a later pass must be strictly newer. Mutates and returns results; adds results[].reads (every read so far).
 */
export function annotateReads(results, state, { round, tMs }) {
  for (const r of results) {
    const st = (state[r.name] ??= { hw: [], failMax: [], reads: [] });
    const notes = [];
    r.perRpc.forEach((f, i) => {
      if (f.slot == null) return;
      const lo = Math.min(f.slot, f.pdSlot ?? f.slot), hi = Math.max(f.slot, f.pdSlot ?? f.slot);
      if (st.hw[i] != null && lo < st.hw[i]) notes.push(`rpc${i + 1}: context slot ${lo} is OLDER than an earlier read of this run (slot ${st.hw[i]}): a lagging or load-balanced node, this read does not count`);
      else if (st.failMax[i] != null && lo <= st.failMax[i]) notes.push(`rpc${i + 1}: context slot ${lo} is not newer than the failing read at slot ${st.failMax[i]}: contradicting reads, this read does not count`);
      st.hw[i] = Math.max(st.hw[i] ?? -Infinity, hi);
      if (f.ok === false) st.failMax[i] = Math.max(st.failMax[i] ?? -Infinity, hi);
    });
    if (notes.length) { if (r.ok) r.retryable = true; r.ok = false; r.diffs.push(...notes); }
    st.reads.push({ round, tMs, ok: r.ok, retryable: !!r.retryable, diffs: [...r.diffs], rpcs: r.perRpc.map((f) => ({ slot: f.slot, pdSlot: f.pdSlot, authority: f.authority, sha256: f.sha256, elfLen: f.elfLen, ok: f.ok, diffs: f.diffs })) });
    r.reads = st.reads;
  }
  return results;
}

/**
 * Re-run verifyAll while the ONLY failures are "not visible yet" (missing account; or authority-only difference where the observed
 * authority is args.priorAuthority; or a read that does not count because its context slot is older than an earlier read), until
 * the deadline. Any other failure is final: no retry (a flapping RPC must not be able to "win" a pass). After any failing read a
 * PASS needs two consecutive passing reads (annotateReads has judged slots), and no earlier failing read may be as new as them.
 * Every read is kept in results[].reads. now/sleep/onRead are injectable.
 */
export async function verifyWithRetry(args, { retrySecs = 0, intervalMs = 3000, now = () => Date.now(), sleep = (ms) => new Promise((r) => setTimeout(r, ms)), onRead = null } = {}) {
  const start = now(), deadline = start + retrySecs * 1000;
  const state = {};
  let round = 0, failed = false, streak = 0;
  for (;;) {
    round++;
    const results = annotateReads(await verifyAll(args), state, { round, tMs: now() - start });
    if (onRead) onRead(results, round);
    const bad = results.filter((r) => !r.ok);
    if (bad.length === 0) {
      if (!failed || ++streak >= 2) return results; // first-read pass, or a pass reproduced by the next read
      await sleep(intervalMs);
      continue;
    }
    failed = true; streak = 0;
    if (bad.some((r) => !r.retryable) || now() >= deadline) return results;
    await sleep(intervalMs);
  }
}

/** Every read of a retried run, one line per program per read (the failing ones are the evidence a later pass must not erase). */
export function renderReads(results) {
  const L = [];
  for (const r of results) {
    if (!r.reads || r.reads.length < 2) continue;
    for (const x of r.reads) {
      const rp = x.rpcs.map((f, i) => `rpc${i + 1}@${f.pdSlot ?? f.slot ?? '-'} auth=${f.authority === null ? 'None' : f.authority ?? '-'}`).join(' ');
      L.push(`  read ${x.round} +${(x.tMs / 1000).toFixed(0)}s ${r.name} ${x.ok ? 'pass' : 'FAIL'} ${rp}${x.diffs.length ? ` :: ${x.diffs.join(' | ')}` : ''}`);
    }
  }
  return L.length ? ['READS (every read of this run; a PASS needs two passing reads in a row at non-decreasing slots, newer than every failing read):', ...L].join('\n') : '';
}

export function renderResults(results) {
  const L = [];
  L.push('program              id                                           sha256(8)  len      authority                                    result');
  for (const r of results) {
    const f = r.perRpc[0] ?? {};
    L.push(`${r.name.padEnd(20)} ${(r.programId ?? '-').padEnd(44)} ${(f.sha256 ?? '-').slice(0, 8).padEnd(10)} ${String(f.elfLen ?? '-').padEnd(8)} ${(f.authority === null ? 'None(burned)' : f.authority ?? '-').padEnd(44)} ${r.ok ? (r.authorityChecked === false ? 'PASS (AUTHORITY NOT CHECKED)' : 'PASS') : 'FAIL'}`);
    for (const d of r.diffs) L.push(`    DIFF ${d}`);
  }
  return L.join('\n');
}

async function main(argv) {
  const o = { rpcs: [], release: null, idmap: null, devnetIds: false, planPath: null, expect: undefined, noAuth: false, prior: null, only: null, zero: false, cluster: null, json: null, commitment: 'finalized', retry: 0, skew: DEFAULT_MAX_SLOT_SKEW, timeoutMs: DEFAULT_RPC_TIMEOUT_MS, rpcRetries: 6 };
  const usage = (m) => { console.error(m); process.exit(2); };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    const v = () => { if (i + 1 >= argv.length) usage(`missing value for ${a}`); return argv[++i]; };
    switch (a) {
      case '--rpc': o.rpcs[0] = v(); break;
      case '--rpc2': o.rpcs[1] = v(); break;
      case '--release': o.release = resolve(v()); break;
      case '--program-id-map': o.idmap = resolve(v()); break;
      case '--devnet-ids': o.devnetIds = true; break;
      case '--expect-authority-from': o.planPath = resolve(v()); break;
      case '--expect-authority': { const x = v(); o.expect = x === 'none' ? null : x; break; }
      case '--no-authority-check': o.noAuth = true; break;
      case '--prior-authority': o.prior = v(); break;
      case '--only': { o.only = v().split(',').map((x) => x.trim()).filter(Boolean); if (o.only.length === 0) usage('--only is empty: name at least one program'); break; }
      case '--allow-zero-tail': o.zero = true; break;
      case '--cluster': o.cluster = v(); break;
      case '--json': o.json = resolve(v()); break;
      case '--commitment': o.commitment = v(); break;
      case '--retry-secs': o.retry = Number(v()); break;
      case '--max-slot-skew': o.skew = Number(v()); break;
      case '--rpc-timeout-ms': o.timeoutMs = Number(v()); break;
      case '--rpc-retries': o.rpcRetries = Number(v()); break;
      default: usage(`unknown argument ${a}`);
    }
  }
  if (!o.rpcs[0] || !o.release) usage('usage: verify-onchain.mjs --rpc URL --release release.json (--program-id-map ids.json | --devnet-ids) (--expect-authority-from plan.json | --expect-authority KEY|none | --no-authority-check) [...]');
  if (!o.idmap && !o.devnetIds) usage('need --program-id-map or --devnet-ids');
  if (o.rpcs.length === 2 && !o.rpcs[1]) usage('--rpc2 needs a URL');
  const nAuth = (o.planPath ? 1 : 0) + (o.expect !== undefined ? 1 : 0) + (o.noAuth ? 1 : 0);
  if (nAuth === 0) usage('an authority flag is required: --expect-authority-from plan.json | --expect-authority <pubkey|none> | --no-authority-check (prints AUTHORITY NOT CHECKED)');
  if (nAuth > 1) usage('--expect-authority-from, --expect-authority and --no-authority-check are exclusive');
  if (o.expect != null && !isPubkey(o.expect)) usage('--expect-authority must be a base58 key or "none"');
  if (o.prior != null && !isPubkey(o.prior)) usage('--prior-authority must be a base58 key');
  if (o.prior != null && o.noAuth) usage('--prior-authority needs an authority expectation (not --no-authority-check)');
  if (!COMMITMENTS.includes(o.commitment)) usage(`--commitment must be ${COMMITMENTS.join('|')} (got ${JSON.stringify(o.commitment)})`);
  if (!Number.isFinite(o.retry) || o.retry < 0) usage('--retry-secs must be a number >= 0');
  if (!Number.isFinite(o.skew) || o.skew < 0) usage('--max-slot-skew must be a number >= 0');
  if (!Number.isFinite(o.timeoutMs) || o.timeoutMs <= 0) usage('--rpc-timeout-ms must be a number > 0');
  if (!Number.isInteger(o.rpcRetries) || o.rpcRetries < 0) usage('--rpc-retries must be an integer >= 0');
  const policyErr = endpointPolicy({ cluster: o.cluster, urls: o.rpcs });
  if (policyErr) usage(`verify-onchain: ${policyErr}`);
  let release, ids, plan = null;
  try {
    release = loadJson(o.release);
    ids = o.idmap ? loadJson(o.idmap) : Object.fromEntries(release.programs.filter((p) => p.devnetId).map((p) => [p.name, p.devnetId]));
    if (o.planPath) plan = loadJson(o.planPath);
  } catch (e) { console.error(e.message); process.exit(2); }
  const rpcs = o.rpcs.map((u) => makeRpc(u, { timeoutMs: o.timeoutMs, retries: o.rpcRetries }));
  // what was asked for (the release record shows what was checked, not only what was seen)
  const header = { schema: 'percolator-lean-verify/1', rpcCount: rpcs.length, cluster: o.cluster, commitment: o.commitment, authorityChecked: !o.noAuth, expectAuthority: o.noAuth ? 'unchecked' : o.planPath ? `plan:${o.planPath}` : o.expect === null ? 'none' : o.expect, only: o.only, allowZeroTail: o.zero, maxSlotSkew: o.skew, retrySecs: o.retry, rpcTimeoutMs: o.timeoutMs, priorAuthority: o.prior };
  let genesisLines = [], lastResults = [];
  try {
    const gate = await genesisGate(rpcs, o.cluster);
    genesisLines = gate.lines;
    for (const l of gate.lines) console.log(l);
    if (gate.error) throw new Error(gate.error);
    console.log(`commitment ${o.commitment}${o.cluster ? `, cluster ${o.cluster}` : ''}`);
    const results = await verifyWithRetry({ rpcs, release, ids, plan, expectAuthority: o.expect, priorAuthority: o.prior, noAuthorityCheck: o.noAuth, only: o.only, allowZeroTail: o.zero, commitment: o.commitment, maxSlotSkew: o.skew }, { retrySecs: o.retry, onRead: (res) => { lastResults = res; } });
    console.log(renderResults(results));
    const readLog = renderReads(results);
    if (readLog) console.log(`\n${readLog}`);
    if (o.json) writeFileSync(o.json, JSON.stringify({ ...header, genesis: genesisLines, results }, null, 1) + '\n');
    if (results.length === 0) { console.log('\nverify-onchain: FAIL: 0 programs were checked (empty release set)'); process.exit(1); }
    const bad = results.filter((r) => !r.ok).length;
    console.log(`\nverify-onchain: ${results.length - bad}/${results.length} PASS${rpcs.length > 1 ? (bad ? ' (2 RPCs)' : ' (2 RPCs agree)') : ' (1 RPC: use --rpc2 for the release record)'}${o.noAuth ? ' -- AUTHORITY NOT CHECKED' : ''}`);
    process.exit(bad ? 1 : 0);
  } catch (e) {
    console.error(`verify-onchain: ${e.message}`);
    // exit 2 keeps the evidence: every read made before the error, and the error itself
    if (o.json) { try { writeFileSync(o.json, JSON.stringify({ ...header, genesis: genesisLines, results: lastResults, error: e.message }, null, 1) + '\n'); } catch (w) { console.error(`verify-onchain: cannot write ${o.json}: ${w.message}`); } }
    process.exit(2);
  }
}
if (isMain(import.meta.url)) main(process.argv.slice(2));
