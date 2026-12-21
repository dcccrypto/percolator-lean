#!/usr/bin/env node
// verify-onchain.mjs: READ-ONLY after-deploy verification against the certified bytes. No keys, no sends.
//   node deploy/verify-onchain.mjs --rpc URL [--rpc2 URL2] --release deploy/release.json
//        (--program-id-map ids.json | --devnet-ids)
//        [--expect-authority-from plan.json | --expect-authority <pubkey|none>] [--only a,b]
//        [--allow-zero-tail] [--cluster mainnet-beta|devnet|localnet] [--json OUT] [--commitment finalized] [--retry-secs N]
// --retry-secs N: re-run the whole check every 3 s until it passes or N seconds pass (a just-landed deploy is not `finalized` yet).
// Exit 0 = every checked program matches, 1 = any difference, 2 = usage / RPC error.
import { writeFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { LOADER_V3, PROGRAMDATA_HEADER, PROGRAM_ACCT_LEN, sha256hex, programDataAddress, parseProgramAccount, parseProgramData, loadJson, makeRpc, releaseSet, isPubkey } from './lib/common.mjs';

const GENESIS = { 'mainnet-beta': '5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d', devnet: 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG' };

/**
 * Verify one program on one RPC. Returns { ok, diffs[], facts }.
 * expectAuthority: undefined = do not check, null = must be burned (None), string = must equal.
 */
export async function verifyProgram(rpc, p, programId, { expectAuthority, allowZeroTail = false, commitment = 'finalized' }) {
  const diffs = [];
  const facts = { name: p.name, programId };
  const D = (m) => diffs.push(m);
  const { slot, account: acct } = await rpc.getAccount(programId, commitment);
  facts.slot = slot;
  if (!acct) { D(`program account ${programId} does not exist`); return { ok: false, diffs, facts }; }
  if (acct.owner !== LOADER_V3) D(`program owner is ${acct.owner}, want upgradeable loader v3 ${LOADER_V3}`);
  if (!acct.executable) D('program account is not executable');
  if (acct.data.length !== PROGRAM_ACCT_LEN) D(`program account data is ${acct.data.length} B, want ${PROGRAM_ACCT_LEN}`);
  const pa = parseProgramAccount(acct.data);
  if (!pa.ok) { D(pa.why); return { ok: false, diffs, facts }; }
  const derived = programDataAddress(programId);
  if (pa.programDataAddress !== derived) D(`programdata address in the program account ${pa.programDataAddress} != derived PDA ${derived}`);
  facts.programData = pa.programDataAddress;
  const { account: pd } = await rpc.getAccount(pa.programDataAddress, commitment);
  if (!pd) { D(`programdata account ${pa.programDataAddress} does not exist`); return { ok: false, diffs, facts }; }
  if (pd.owner !== LOADER_V3) D(`programdata owner is ${pd.owner}, want ${LOADER_V3}`);
  const st = parseProgramData(pd.data);
  if (!st.ok) { D(st.why); return { ok: false, diffs, facts }; }
  facts.authority = st.authority; facts.lastDeploySlot = st.slot.toString();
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
    if (expectAuthority === null && st.authority !== null) D(`upgrade authority is ${st.authority}, want None (burned)`);
    else if (expectAuthority !== null && st.authority !== expectAuthority) D(`upgrade authority is ${st.authority === null ? 'None (burned)' : st.authority}, want ${expectAuthority}`);
  }
  return { ok: diffs.length === 0, diffs, facts };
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

/** Verify all programs on every rpc; the RPCs must agree on facts (sha256, authority, length). */
export async function verifyAll({ rpcs, release, ids, plan = null, expectAuthority, only = null, allowZeroTail = false, commitment = 'finalized' }) {
  const results = [];
  let programs = releaseSet(release);
  if (only) {
    const missing = only.filter((n) => !programs.some((p) => p.name === n));
    if (missing.length) throw new Error(`--only names not in the release set: ${missing.join(',')}`);
    programs = programs.filter((p) => only.includes(p.name));
  }
  for (const p of programs) {
    const programId = ids[p.name];
    if (!programId || !isPubkey(programId)) { results.push({ name: p.name, ok: false, perRpc: [], diffs: [`no program id for ${p.name} in the id map`] }); continue; }
    let exp = expectAuthority;
    if (plan) exp = expectedFromPlan(plan, p.name);
    const perRpc = [];
    for (const rpc of rpcs) perRpc.push(await verifyProgram(rpc, p, programId, { expectAuthority: exp, allowZeroTail, commitment }));
    const diffs = [];
    perRpc.forEach((r, i) => r.diffs.forEach((d) => diffs.push(`rpc${i + 1}: ${d}`)));
    if (perRpc.length > 1) {
      const key = (r) => JSON.stringify([r.facts.sha256 ?? null, r.facts.authority ?? null, r.facts.elfLen ?? null, r.facts.programData ?? null]);
      const k0 = key(perRpc[0]);
      perRpc.forEach((r, i) => { if (i > 0 && key(r) !== k0) diffs.push(`RPC DISAGREEMENT: rpc1 ${k0} vs rpc${i + 1} ${key(r)}`); });
    }
    results.push({ name: p.name, programId, ok: diffs.length === 0, diffs, perRpc: perRpc.map((r) => r.facts) });
  }
  return results;
}

/** Re-run verifyAll until all pass or the deadline passes. now/sleep are injectable for tests. */
export async function verifyWithRetry(args, { retrySecs = 0, intervalMs = 3000, now = () => Date.now(), sleep = (ms) => new Promise((r) => setTimeout(r, ms)) } = {}) {
  const deadline = now() + retrySecs * 1000;
  for (;;) {
    const results = await verifyAll(args);
    if (results.every((r) => r.ok) || now() >= deadline) return results;
    await sleep(intervalMs);
  }
}

export function renderResults(results) {
  const L = [];
  L.push('program              id                                           sha256(8)  len      authority                                    result');
  for (const r of results) {
    const f = r.perRpc[0] ?? {};
    L.push(`${r.name.padEnd(20)} ${(r.programId ?? '-').padEnd(44)} ${(f.sha256 ?? '-').slice(0, 8).padEnd(10)} ${String(f.elfLen ?? '-').padEnd(8)} ${(f.authority === null ? 'None(burned)' : f.authority ?? '-').padEnd(44)} ${r.ok ? 'PASS' : 'FAIL'}`);
    for (const d of r.diffs) L.push(`    DIFF ${d}`);
  }
  return L.join('\n');
}

async function main(argv) {
  const o = { rpcs: [], release: null, idmap: null, devnetIds: false, planPath: null, expect: undefined, only: null, zero: false, cluster: null, json: null, commitment: 'finalized', retry: 0 };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    const v = () => { if (i + 1 >= argv.length) { console.error(`missing value for ${a}`); process.exit(2); } return argv[++i]; };
    switch (a) {
      case '--rpc': o.rpcs[0] = v(); break;
      case '--rpc2': o.rpcs[1] = v(); break;
      case '--release': o.release = resolve(v()); break;
      case '--program-id-map': o.idmap = resolve(v()); break;
      case '--devnet-ids': o.devnetIds = true; break;
      case '--expect-authority-from': o.planPath = resolve(v()); break;
      case '--expect-authority': { const x = v(); o.expect = x === 'none' ? null : x; break; }
      case '--only': o.only = v().split(',').filter(Boolean); break;
      case '--allow-zero-tail': o.zero = true; break;
      case '--cluster': o.cluster = v(); break;
      case '--json': o.json = resolve(v()); break;
      case '--commitment': o.commitment = v(); break;
      case '--retry-secs': o.retry = Number(v()); break;
      default: console.error(`unknown argument ${a}`); process.exit(2);
    }
  }
  if (!o.rpcs[0] || !o.release) { console.error('usage: verify-onchain.mjs --rpc URL --release release.json (--program-id-map ids.json | --devnet-ids) [...]'); process.exit(2); }
  if (!o.idmap && !o.devnetIds) { console.error('need --program-id-map or --devnet-ids'); process.exit(2); }
  if (o.planPath && o.expect !== undefined) { console.error('--expect-authority-from and --expect-authority are exclusive'); process.exit(2); }
  if (o.expect != null && !isPubkey(o.expect)) { console.error('--expect-authority must be a base58 key or "none"'); process.exit(2); }
  let release, ids, plan = null;
  try {
    release = loadJson(o.release);
    ids = o.idmap ? loadJson(o.idmap) : Object.fromEntries(release.programs.filter((p) => p.devnetId).map((p) => [p.name, p.devnetId]));
    if (o.planPath) plan = loadJson(o.planPath);
  } catch (e) { console.error(e.message); process.exit(2); }
  const rpcs = o.rpcs.map((u) => makeRpc(u));
  try {
    if (o.cluster && GENESIS[o.cluster]) for (const [i, r] of rpcs.entries()) { const g = await r.getGenesisHash(); if (g !== GENESIS[o.cluster]) { console.error(`rpc${i + 1} genesis ${g} is not ${o.cluster} (${GENESIS[o.cluster]})`); process.exit(2); } }
    const results = await verifyWithRetry({ rpcs, release, ids, plan, expectAuthority: o.expect, only: o.only, allowZeroTail: o.zero, commitment: o.commitment }, { retrySecs: o.retry });
    console.log(renderResults(results));
    if (o.json) writeFileSync(o.json, JSON.stringify({ schema: 'percolator-lean-verify/1', rpcCount: rpcs.length, results }, null, 1) + '\n');
    const bad = results.filter((r) => !r.ok).length;
    console.log(`\nverify-onchain: ${results.length - bad}/${results.length} PASS${rpcs.length > 1 ? ' (2 RPCs agree)' : ' (1 RPC: use --rpc2 for the release record)'}`);
    process.exit(bad ? 1 : 0);
  } catch (e) { console.error(`verify-onchain: ${e.message}`); process.exit(2); }
}
if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) main(process.argv.slice(2));
