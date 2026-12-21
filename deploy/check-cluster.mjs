#!/usr/bin/env node
// check-cluster.mjs: READ-ONLY pre-flight against an RPC (getGenesisHash, getVersion, getAccountInfo only; no keys).
//   node deploy/check-cluster.mjs --rpc URL --cluster mainnet-beta|devnet|localnet [--elf-dir DIR --release release.json]
// Fails (exit 1) if: genesis hash is not the named cluster, the upgradeable loader is missing, or the SBPFv3 feature is not active
// while any certified ELF needs it (ELF header e_flags = 3). Prints the Rent parameters so they can be compared with the plan.
import { existsSync, readFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { LOADER_V3, makeRpc, loadJson, releaseSet, rentExempt } from './lib/common.mjs';

export const GENESIS = { 'mainnet-beta': '5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d', devnet: 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG' };
// SIMD-0178/0179/0189 "enable deployment and execution of SBPFv3 programs" (id as used by the Lean e2e: surfpool -f <id>; active on devnet from slot 461M, on the local agave 4.4.2 validator from slot 0)
export const FEATURE_SBPF_V3 = '5cC3foj77CWun58pC51ebHFUWavHWKarWyR5UUik7dnC';
export const sbpfVersionOfElf = (b) => (b.length >= 52 && b[0] === 0x7f && b[1] === 0x45 ? b.readUInt32LE(48) : null);

export async function checkCluster(rpc, { cluster, elfs = [] }) {
  const out = { errors: [], facts: {} };
  const E = (m) => out.errors.push(m);
  const g = await rpc.getGenesisHash();
  out.facts.genesis = g;
  if (GENESIS[cluster] && g !== GENESIS[cluster]) E(`genesis ${g} is not ${cluster} (${GENESIS[cluster]})`);
  if (!GENESIS[cluster] && cluster !== 'localnet') E(`unknown cluster ${cluster}`);
  if (cluster === 'localnet' && Object.values(GENESIS).includes(g)) E('cluster says localnet but the RPC is a public cluster');
  try { out.facts.version = (await rpc.call('getVersion', []))['solana-core']; } catch (e) { E(`getVersion: ${e.message}`); }
  const loader = await rpc.getAccount(LOADER_V3);
  if (!loader.account || !loader.account.executable) E('upgradeable loader v3 account missing or not executable');
  const f = await rpc.getAccount(FEATURE_SBPF_V3);
  const active = !!f.account && f.account.data.length >= 9 && f.account.data[0] === 1;
  out.facts.sbpfV3Active = active;
  if (active) out.facts.sbpfV3Slot = f.account.data.readBigUInt64LE(1).toString();
  const need = elfs.filter((x) => x.version === 3);
  out.facts.elfsNeedingV3 = need.map((x) => x.name);
  for (const x of elfs) if (x.version == null) E(`${x.name}: not an ELF`); else if (x.version > 3) E(`${x.name}: SBPF version ${x.version} unknown to this tool`);
  if (need.length && !active) E(`SBPFv3 feature ${FEATURE_SBPF_V3} is NOT active on this cluster but ${need.length} certified ELF(s) are SBPFv3: the final deploy step would fail`);
  const rent = await rpc.getRent();
  out.facts.rent = { lamportsPerByteYear: rent.lamportsPerByteYear.toString(), exemptionThreshold: rent.exemptionThreshold, rentExempt0: rentExempt(0, rent).toString() };
  return out;
}

async function main(argv) {
  const o = { rpc: null, cluster: null, elfDir: null, release: resolve(fileURLToPath(new URL('release.json', import.meta.url))) };
  for (let i = 0; i < argv.length; i++) {
    const v = () => argv[++i];
    if (argv[i] === '--rpc') o.rpc = v(); else if (argv[i] === '--cluster') o.cluster = v(); else if (argv[i] === '--elf-dir') o.elfDir = resolve(v()); else if (argv[i] === '--release') o.release = resolve(v());
    else { console.error(`unknown argument ${argv[i]}`); process.exit(2); }
  }
  if (!o.rpc || !o.cluster) { console.error('usage: check-cluster.mjs --rpc URL --cluster mainnet-beta|devnet|localnet [--elf-dir DIR]'); process.exit(2); }
  const elfs = [];
  if (o.elfDir) for (const p of releaseSet(loadJson(o.release))) { const f = join(o.elfDir, p.elf); elfs.push({ name: p.name, version: existsSync(f) ? sbpfVersionOfElf(readFileSync(f)) : null }); }
  try {
    const r = await checkCluster(makeRpc(o.rpc), { cluster: o.cluster, elfs });
    console.log(JSON.stringify(r.facts));
    if (r.errors.length) { for (const e of r.errors) console.error(`FAIL ${e}`); process.exit(1); }
    console.log(`check-cluster: OK (${o.cluster}, SBPFv3 ${r.facts.sbpfV3Active ? 'active' : 'inactive'})`);
  } catch (e) { console.error(`check-cluster: ${e.message}`); process.exit(2); }
}
if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) main(process.argv.slice(2));
