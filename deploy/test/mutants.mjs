// Hand mutants of verify-onchain.mjs, plan.mjs, check-release.mjs, compare-built.mjs and lib/common.mjs. Each must be killed (the node:test suite must FAIL on it).
// usage: node deploy/test/mutants.mjs   (exit 0 only if every mutant is killed and every pattern matched exactly once)
import { spawnSync } from 'node:child_process';
import { cpSync, mkdtempSync, mkdirSync, readFileSync, rmSync, writeFileSync, existsSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const D = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const REPO = resolve(D, '..');
export const MUTANTS = [
  ['M01 verify: skip loader-owner check', 'verify-onchain.mjs', "if (acct.owner !== LOADER_V3) D(", "if (false) D("],
  ['M02 verify: skip executable check', 'verify-onchain.mjs', "if (!acct.executable) D(", "if (false) D("],
  ['M03 verify: skip sha256 comparison', 'verify-onchain.mjs', "if (h !== p.sha256) D(", "if (false) D("],
  ['M04 verify: accept a non-zero tail', 'verify-onchain.mjs', "if (tail.some((b) => b !== 0)) D(", "if (false) D("],
  ['M05 verify: ignore exact length unless flag (always allow tail)', 'verify-onchain.mjs', "if (!allowZeroTail) D(`ELF length", "if (false) D(`ELF length"],
  ['M06 verify: skip authority equality', 'verify-onchain.mjs', "else if (expectAuthority !== null && st.authority !== expectAuthority)", "else if (false)"],
  ['M07 verify: burned check removed', 'verify-onchain.mjs', "if (expectAuthority === null && st.authority !== null) A(", "if (false) A("],
  ['M08 verify: skip derived programdata PDA check', 'verify-onchain.mjs', "if (pa.programDataAddress !== derived) D(", "if (false) D("],
  ['M09 verify: 2-RPC disagreement ignored', 'verify-onchain.mjs', "if (i > 0 && key(r) !== k0)", "if (false)"],
  ['M10 verify: short ELF accepted with the flag', 'verify-onchain.mjs', "else if (elf.length < p.len) D(", "else if (false) D("],
  ['M11 verify: missing id map entry passes', 'verify-onchain.mjs', "results.push({ name: p.name, ok: false, retryable: false, authorityChecked", "results.push({ name: p.name, ok: true, retryable: false, authorityChecked"],
  ['M12 plan: buffer rent not refunded', 'plan.mjs', "const net = gross - refund;", "const net = gross;"],
  ['M13 plan: one extra write tx', 'plan.mjs', "const writes = writeTxCount(len, chunk);", "const writes = writeTxCount(len, chunk) + 1;"],
  ['M14 plan: UNSET authority allowed in final plan', 'plan.mjs', "if (final) issues.push(`${p.name}: authority is UNSET`);", "if (false) issues.push(`${p.name}: authority is UNSET`);"],
  ['M15 plan: peak balance never tracked', 'plan.mjs', "if (need > deployerNeed) deployerNeed = need;", "if (false) deployerNeed = need;"],
  ['M16 plan: burn without --final', 'plan.mjs', "cmd: `${base} --final`", "cmd: `${base}`"],
  ['M17 plan: canary is the largest program', 'plan.mjs', ".sort((a, b) => a.len - b.len)[0]", ".sort((a, b) => b.len - a.len)[0]"],
  ['M18 plan: margin 20% -> 2%', 'plan.mjs', "(deployerNeed * BigInt(marginPct)) / 100n", "(deployerNeed * BigInt(marginPct)) / 1000n"],
  ['M19 plan: pending decision does not refuse', 'plan.mjs', "if (final && p.pendingDecision) issues.push(", "if (false) issues.push("],
  ['M20 plan: squads vault signer check flag dropped', 'plan.mjs', " --skip-new-upgrade-authority-signer-check`, desc: `hand the upgrade authority to the Squads vault", "`, desc: `hand the upgrade authority to the Squads vault"],
  ['M21 plan: no buffer hash check step before deploy', 'plan.mjs', "test \"$(shasum -a 256 ${PH.elfDir}/dump-${p.elf} | cut -d' ' -f1)\" = \"${p.sha256}\"", "true"],
  ['M22 plan: priority fee ignored', 'plan.mjs', "(priority > 0n ? priorityFee(limit, priority) : 0n)", "0n"],
  // review round 1: the reviewer's R1-R5 (patterns follow the fixed code, same mutation) ...
  ['R1 verify: --cluster genesis check removed', 'verify-onchain.mjs', "if (g !== GENESIS[cluster]) { error ??=", "if (false) { error ??="],
  ['R2 plan: pre-burn verify step no longer checks the authority', 'plan.mjs', "--only ${n} --expect-authority ${PH.deployerPub}${zt} --retry-secs 90", "--only ${n}${zt} --retry-secs 90"],
  ['R3 rpc: commitment ignored (always processed)', 'lib/common.mjs', "{ encoding: 'base64', commitment }", "{ encoding: 'base64', commitment: 'processed' }"],
  ['R4 verify: retry stops when ANY program passes', 'verify-onchain.mjs', "if (bad.some((r) => !r.retryable) || now() >= deadline) return results;", "if (results.some((r) => r.ok) || now() >= deadline) return results;"],
  ['R5 plan: post-flight always passes --allow-zero-tail', 'plan.mjs', "--cluster ${cluster}${zeroTail ? ' --allow-zero-tail' : ''}", "--cluster ${cluster} --allow-zero-tail"],
  // ... and mutants of each new guard
  ['M23 verify: unknown --cluster accepted', 'verify-onchain.mjs', "if (cluster != null && !CLUSTER_NAMES.includes(cluster)) return", "if (false) return"],
  ['M24 verify: remote RPC without --cluster accepted', 'verify-onchain.mjs', "if (cluster == null && remote.length) return", "if (false) return"],
  ['M25 verify: localnet accepted on a remote host', 'verify-onchain.mjs', "if (cluster === 'localnet' && remote.length) return", "if (false) return"],
  ['M26 verify: localnet cluster claiming a public genesis accepted', 'verify-onchain.mjs', "if (known) { error ??=", "if (false) { error ??="],
  ['M27 verify: 0 programs checked exits 0', 'verify-onchain.mjs', "if (results.length === 0) {", "if (false) {"],
  ['M28 verify: empty --only accepted by verifyAll', 'verify-onchain.mjs', "if (only.length === 0) throw new Error('--only is empty", "if (false) throw new Error('--only is empty"],
  ['M29 verify: authority flag not required', 'verify-onchain.mjs', "if (nAuth === 0) usage(", "if (false) usage("],
  ['M30 verify: --no-authority-check does not print AUTHORITY NOT CHECKED beside the PASS', 'verify-onchain.mjs', "r.authorityChecked === false ? 'PASS (AUTHORITY NOT CHECKED)' : 'PASS'", "'PASS'"],
  ['M31 verify: retry also on present-bytes failures', 'verify-onchain.mjs', "if (bad.some((r) => !r.retryable) || now() >= deadline) return results;", "if (now() >= deadline) return results;"],
  ['M54 verify: a pass after failed reads is not re-confirmed', 'verify-onchain.mjs', "if (!retried) return results;", "if (true) return results;"],
  ['M55 verify: authority-only differences are never retried (a just-landed set-upgrade-authority is not finalized yet)', 'verify-onchain.mjs', "retryable: diffs.length > 0 && authDiffs === diffs.length", "retryable: false"],
  ['M56 verify: every difference is retried when authority is involved', 'verify-onchain.mjs', "retryable: diffs.length > 0 && authDiffs === diffs.length", "retryable: diffs.length > 0 && authDiffs > 0"],
  ['M32 verify: programdata-missing is always retryable', 'verify-onchain.mjs', "retryable: diffs.length === 1, diffs, facts }", "retryable: true, diffs, facts }"],
  ['M33 verify: context slot before the deploy slot accepted', 'verify-onchain.mjs', "if (BigInt(pdSlot) < st.slot) D(", "if (false) D("],
  ['M34 verify: 2-RPC slot skew ignored', 'verify-onchain.mjs', "> maxSlotSkew) diffs.push(", "> Infinity) diffs.push("],
  ['M35 verify: unchecked --commitment value', 'verify-onchain.mjs', "if (!COMMITMENTS.includes(o.commitment)) usage(", "if (false) usage("],
  ['M36 verify: NaN --retry-secs accepted', 'verify-onchain.mjs', "if (!Number.isFinite(o.retry) || o.retry < 0) usage(", "if (false) usage("],
  ['M37 verify: authority expectation not required in verifyAll', 'verify-onchain.mjs', "if (!plan && expectAuthority === undefined && !noAuthorityCheck) throw", "if (false) throw"],
  ['M38 plan: --rpc2 dropped from the pre-burn verify', 'plan.mjs', " --rpc2 ${PH.rpc2} --cluster ${params.cluster} --release", " --cluster ${params.cluster} --release"],
  ['M39 plan: verify-authority step without --cluster', 'plan.mjs', "--rpc ${PH.rpc} --cluster ${params.cluster} --release ${PH.release} --program-id-map ${PH.ids} --only ${n} --expect-authority ${finalAuthExpect}", "--rpc ${PH.rpc} --release ${PH.release} --program-id-map ${PH.ids} --only ${n} --expect-authority ${finalAuthExpect}"],
  ['M40 plan: post-flight verify with a placeholder cluster', 'plan.mjs', "--cluster ${cluster}${zeroTail", "--cluster <CLUSTER>${zeroTail"],
  ['M41 plan: keep: authority change unchecked (skip flag back)', 'plan.mjs', "&& ${base} --new-upgrade-authority ${PH.keepKp}`", "&& ${base} --new-upgrade-authority ${PH.keepKp} --skip-new-upgrade-authority-signer-check`"],
  ['M42 plan: keep: keypair pubkey not tested', 'plan.mjs', "`test \"$(solana-keygen pubkey ${PH.keepKp})\" = \"${want}\" && ${base}", "`${base}"],
  ['M43 check-release: on-curve squads target accepted', 'check-release.mjs', "&& isOnCurve(b58decode(pa.target))) E(", "&& false) E("],
  ['M44 check-release: non-plain elf name accepted', 'check-release.mjs', "if (typeof p.elf !== 'string' || !ELF_NAME_RE.test(p.elf)) E(", "if (false) E("],
  ['M45 check-release: dirty pin accepted', 'check-release.mjs', "if (pinGit.dirty) errs.push(", "if (false) errs.push("],
  ['M46 check-release: pin HEAD not compared with coreRev', 'check-release.mjs', "else if (!pinGit.head.startsWith(rel.coreRev)) errs.push(", "else if (false) errs.push("],
  ['M47 check-release: pin git state not required with a pin index', 'check-release.mjs', "if (!pinGit) return ['pin git state not supplied'];", "if (!pinGit) return [];"],
  ['M48 compare-built: unknown names accepted', 'compare-built.mjs', "if (bad.length) throw new Error(`--only names not in the release set", "if (false) throw new Error(`--only names not in the release set"],
  ['M49 compare-built: 0 rows exits 0', 'compare-built.mjs', "if (rows.length === 0) {", "if (false) {"],
  ['M50 compare-built: --use-built label dropped', 'compare-built.mjs', "if (o.mode === 'use-built') console.log(", "if (false) console.log("],
  ['M51 build-certified: pin check skipped before a rebuild', 'build-certified.sh', "--pin-git-only --pin-dir \"$PIN_DIR\" ||", "--pin-git-only --pin-dir \"$PIN_DIR\" || true ||"],
  ['M53 compare-built: emit-build-spec accepts programs outside the release set', 'compare-built.mjs', "const p = releaseSet(rel).find((x) => x.name === o.spec);", "const p = rel.programs.find((x) => x.name === o.spec);"],
];

function stage() {
  const T = mkdtempSync(join(tmpdir(), 'mutants-'));
  cpSync(D, join(T, 'deploy'), { recursive: true, filter: (s) => !/\/(rehearsal|build-out|node_modules)(\/|$)/.test(s) });
  for (const f of ['companions/ci', 'companions/earn-tranche/ci']) {
    mkdirSync(join(T, f), { recursive: true });
    for (const n of ['elf-hashes.txt', 'betagate-elf-hashes.txt', 'btranche-elf-hashes.txt', 'custody-elf-hashes.txt', 'feedrelay-elf-hashes.txt', 'ltv-elf-hashes.txt', 'risk-elf-hashes.txt', 'check-elf.sh']) {
      const s = join(REPO, f, n); if (existsSync(s)) cpSync(s, join(T, f, n));
    }
  }
  return T;
}
const runTests = (T) => spawnSync('node', ['--test', ...['verify', 'plan', 'common', 'release', 'cli', 'cluster', 'guards'].map((n) => join(T, 'deploy/test', `${n}.test.mjs`))], { encoding: 'utf8', timeout: 180000 });

const base = stage();
const b = runTests(base);
if (b.status !== 0) { console.error('baseline test suite fails on the unmutated tree; fix tests first'); console.error(b.stdout.slice(-2000)); process.exit(2); }
rmSync(base, { recursive: true });
let survived = 0, bad = 0;
for (const [name, file, from, to] of MUTANTS) {
  const T = stage(); const f = join(T, 'deploy', file); const src = readFileSync(f, 'utf8');
  const n = src.split(from).length - 1;
  if (n !== 1) { console.log(`PATTERN ${n}x  ${name}`); bad++; rmSync(T, { recursive: true }); continue; }
  writeFileSync(f, src.replace(from, () => to));
  const r = runTests(T);
  const killed = r.status !== 0;
  console.log(`${killed ? 'KILLED  ' : 'SURVIVED'} ${name}`);
  if (!killed) survived++;
  rmSync(T, { recursive: true });
}
console.log(`\nmutants: ${MUTANTS.length - survived - bad} killed, ${survived} survived, ${bad} pattern errors (of ${MUTANTS.length})`);
process.exit(survived || bad ? 1 : 0);
