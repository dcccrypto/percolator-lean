#!/usr/bin/env node
// verify-onchain.mjs: READ-ONLY after-deploy verification against the certified bytes. No keys, no sends.
//   node deploy/verify-onchain.mjs --rpc URL [--rpc2 URL2] --release deploy/release.json
//        (--program-id-map ids.json | --devnet-ids)
//        (--expect-authority-from plan.json | --expect-authority <pubkey|none> | --no-authority-check) [--only a,b]
//        [--allow-zero-tail] [--cluster mainnet-beta|devnet|localnet] [--json OUT] [--commitment finalized|confirmed] [--retry-secs N]
//        [--max-slot-skew N]
// --cluster is REQUIRED unless every RPC is on loopback; an unknown name is refused; the RPC genesis hash is always printed.
// An authority flag is REQUIRED: --no-authority-check is the explicit opt-out and prints AUTHORITY NOT CHECKED next to the PASS.
// --retry-secs N: re-run the whole check every 3 s, but ONLY while the state is "not visible yet": an account is still MISSING (a
//   just-landed deploy is not `finalized` yet) or the ONLY difference is the upgrade authority (a just-landed set-upgrade-authority
//   is not `finalized` yet). A difference in bytes, length, loader, owner, executable flag or PDA is final: never retried.
//   A pass that follows failed reads must be reproduced by one more read (3 s later), whose result stands.
//   1 RPC can still lie; --rpc2 (an independent provider) is the cover.
// Exit 0 = every checked program matches (and at least one was checked), 1 = any difference or 0 programs checked, 2 = usage / RPC error.
import { writeFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { LOADER_V3, PROGRAMDATA_HEADER, PROGRAM_ACCT_LEN, GENESIS_HASH as GENESIS, CLUSTER_NAMES, isLoopbackUrl, sha256hex, programDataAddress, parseProgramAccount, parseProgramData, loadJson, makeRpc, releaseSet, isPubkey } from './lib/common.mjs';

export const COMMITMENTS = ['finalized', 'confirmed']; // `processed` is not a state a release record may rest on
export const DEFAULT_MAX_SLOT_SKEW = 300; // slots (~2 min): two RPCs read one after the other may differ by this much, no more

/** Endpoint policy (pure): returns an error string or null. Runs BEFORE any RPC call. */
export function endpointPolicy({ cluster, urls }) {
  if (cluster != null && !CLUSTER_NAMES.includes(cluster)) return `unknown --cluster ${JSON.stringify(cluster)} (want ${CLUSTER_NAMES.join('|')})`;
  const remote = urls.filter((u) => !isLoopbackUrl(u));
  if (cluster == null && remote.length) return `--cluster is required: the RPC host of ${remote.length > 1 ? 'some RPCs are' : 'the RPC is'} not loopback, so the genesis hash must be checked (--cluster ${CLUSTER_NAMES.filter((c) => c !== 'localnet').join('|')})`;
  if (cluster === 'localnet' && remote.length) return '--cluster localnet needs every RPC on loopback (127.0.0.1 / localhost / ::1)';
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
 */
export async function verifyProgram(rpc, p, programId, { expectAuthority, allowZeroTail = false, commitment = 'finalized' }) {
  const diffs = [];
  const facts = { name: p.name, programId };
  const D = (m) => diffs.push(m);
  let authDiffs = 0; // authority-only differences are the one non-missing state that can be "not finalized yet"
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
  return { ok: diffs.length === 0, retryable: diffs.length > 0 && authDiffs === diffs.length, diffs, facts };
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
export async function verifyAll({ rpcs, release, ids, plan = null, expectAuthority, noAuthorityCheck = false, only = null, allowZeroTail = false, commitment = 'finalized', maxSlotSkew = DEFAULT_MAX_SLOT_SKEW }) {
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
    for (const rpc of rpcs) perRpc.push(await verifyProgram(rpc, p, programId, { expectAuthority: noAuthorityCheck ? undefined : exp, allowZeroTail, commitment }));
    const diffs = [];
    perRpc.forEach((r, i) => r.diffs.forEach((d) => diffs.push(`rpc${i + 1}: ${d}`)));
    if (perRpc.length > 1) {
      const key = (r) => JSON.stringify([r.facts.sha256 ?? null, r.facts.authority ?? null, r.facts.elfLen ?? null, r.facts.programData ?? null, r.facts.lastDeploySlot ?? null]);
      const k0 = key(perRpc[0]);
      perRpc.forEach((r, i) => { if (i > 0 && key(r) !== k0) diffs.push(`RPC DISAGREEMENT: rpc1 ${k0} vs rpc${i + 1} ${key(r)}`); });
      const slots = perRpc.flatMap((r) => [r.facts.slot, r.facts.pdSlot]).filter((x) => x != null);
      if (slots.length && Math.max(...slots) - Math.min(...slots) > maxSlotSkew) diffs.push(`RPC SLOT SKEW: context slots ${perRpc.map((r, i) => `rpc${i + 1}=${r.facts.pdSlot ?? r.facts.slot}`).join(' ')} differ by more than ${maxSlotSkew} (one RPC is stale)`);
    }
    // retryable = missing account and/or authority-only differences on some RPC, nothing else wrong; any other failure is final
    const retryable = perRpc.some((r) => r.retryable) && perRpc.every((r) => r.ok || r.retryable);
    results.push({ name: p.name, programId, ok: diffs.length === 0, retryable: diffs.length > 0 && retryable, authorityChecked: !noAuthorityCheck, diffs, perRpc: perRpc.map((r) => r.facts) });
  }
  return results;
}

/**
 * Re-run verifyAll while the ONLY failures are "not visible yet" (missing account, or authority-only difference), until the deadline.
 * Any other failure is final: no retry (a flapping RPC must not be able to "win" a pass). A pass that follows failed reads is
 * confirmed by one more read whose result stands. now/sleep are injectable for tests.
 */
export async function verifyWithRetry(args, { retrySecs = 0, intervalMs = 3000, now = () => Date.now(), sleep = (ms) => new Promise((r) => setTimeout(r, ms)) } = {}) {
  const deadline = now() + retrySecs * 1000;
  let retried = false;
  for (;;) {
    const results = await verifyAll(args);
    const bad = results.filter((r) => !r.ok);
    if (bad.length === 0) {
      if (!retried) return results;
      await sleep(intervalMs); // a pass after failures: one more read must agree, and ITS result stands
      return verifyAll(args);
    }
    if (bad.some((r) => !r.retryable) || now() >= deadline) return results;
    retried = true;
    await sleep(intervalMs);
  }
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
  const o = { rpcs: [], release: null, idmap: null, devnetIds: false, planPath: null, expect: undefined, noAuth: false, only: null, zero: false, cluster: null, json: null, commitment: 'finalized', retry: 0, skew: DEFAULT_MAX_SLOT_SKEW };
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
      case '--only': { o.only = v().split(',').map((x) => x.trim()).filter(Boolean); if (o.only.length === 0) usage('--only is empty: name at least one program'); break; }
      case '--allow-zero-tail': o.zero = true; break;
      case '--cluster': o.cluster = v(); break;
      case '--json': o.json = resolve(v()); break;
      case '--commitment': o.commitment = v(); break;
      case '--retry-secs': o.retry = Number(v()); break;
      case '--max-slot-skew': o.skew = Number(v()); break;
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
  if (!COMMITMENTS.includes(o.commitment)) usage(`--commitment must be ${COMMITMENTS.join('|')} (got ${JSON.stringify(o.commitment)})`);
  if (!Number.isFinite(o.retry) || o.retry < 0) usage('--retry-secs must be a number >= 0');
  if (!Number.isFinite(o.skew) || o.skew < 0) usage('--max-slot-skew must be a number >= 0');
  const policyErr = endpointPolicy({ cluster: o.cluster, urls: o.rpcs });
  if (policyErr) usage(`verify-onchain: ${policyErr}`);
  let release, ids, plan = null;
  try {
    release = loadJson(o.release);
    ids = o.idmap ? loadJson(o.idmap) : Object.fromEntries(release.programs.filter((p) => p.devnetId).map((p) => [p.name, p.devnetId]));
    if (o.planPath) plan = loadJson(o.planPath);
  } catch (e) { console.error(e.message); process.exit(2); }
  const rpcs = o.rpcs.map((u) => makeRpc(u));
  try {
    const gate = await genesisGate(rpcs, o.cluster);
    for (const l of gate.lines) console.log(l);
    if (gate.error) { console.error(`verify-onchain: ${gate.error}`); process.exit(2); }
    console.log(`commitment ${o.commitment}${o.cluster ? `, cluster ${o.cluster}` : ''}`);
    const results = await verifyWithRetry({ rpcs, release, ids, plan, expectAuthority: o.expect, noAuthorityCheck: o.noAuth, only: o.only, allowZeroTail: o.zero, commitment: o.commitment, maxSlotSkew: o.skew }, { retrySecs: o.retry });
    console.log(renderResults(results));
    if (o.json) writeFileSync(o.json, JSON.stringify({ schema: 'percolator-lean-verify/1', rpcCount: rpcs.length, cluster: o.cluster, genesis: gate.lines, commitment: o.commitment, authorityChecked: !o.noAuth, results }, null, 1) + '\n');
    if (results.length === 0) { console.log('\nverify-onchain: FAIL: 0 programs were checked (empty release set)'); process.exit(1); }
    const bad = results.filter((r) => !r.ok).length;
    console.log(`\nverify-onchain: ${results.length - bad}/${results.length} PASS${rpcs.length > 1 ? (bad ? ' (2 RPCs)' : ' (2 RPCs agree)') : ' (1 RPC: use --rpc2 for the release record)'}${o.noAuth ? ' -- AUTHORITY NOT CHECKED' : ''}`);
    process.exit(bad ? 1 : 0);
  } catch (e) { console.error(`verify-onchain: ${e.message}`); process.exit(2); }
}
if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) main(process.argv.slice(2));
