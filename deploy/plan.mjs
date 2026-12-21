#!/usr/bin/env node
// plan.mjs: DRY-RUN deploy planner. Never signs, never sends, never reads a key. Emits plan.json + PLAN.md.
//   node deploy/plan.mjs --cluster mainnet-beta|devnet|localnet [--release deploy/release.json]
//        [--rent-source offline|rpc] [--rpc URL] [--sol-usd N] [--priority-fee-microlamports N]
//        [--margin-pct N] [--out DIR] [--final-plan] [--lamports-per-byte-year N --exemption-threshold X]
//        [--separate-buffer-authority] [--cu-write N --cu-create N --cu-deploy N]
// Loader: BPF upgradeable loader v3 (see PLAN.md "Loader choice").
import { mkdirSync, writeFileSync } from 'node:fs';
import { dirname, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import {
  LAMPORTS_PER_SOL, SIG_FEE_LAMPORTS, RENT_HISTORIC, RENT_DEVNET_21DEC2026, rentExempt, bufferAccountLen, programDataAccountLen,
  PROGRAM_ACCT_LEN, writeChunkSize, writeTxCount, loadJson, parseAuthority, releaseSet, makeRpc,
} from './lib/common.mjs';

const HERE = dirname(fileURLToPath(import.meta.url));
export const GENESIS = { 'mainnet-beta': '5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d', devnet: 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG', localnet: null };
export const CLUSTERS = Object.keys(GENESIS);
// Compute-unit LIMITS the CLI sets per transaction kind (it simulates and uses the consumed CU as the limit); priority fee =
// ceil(limit * price / 1e6). Measured on a local agave 4.4.2 validator (rehearsal/rehearsal-localnet.log section 4); ASSUMED equal on mainnet.
// set-upgrade-authority has no priority-fee flag: that tx always costs the 5000 lamport base fee.
export const DEFAULT_CU = { create: 2820, write: 2670, deploy: 2970 };
export const PH = {
  rpc: '<RPC_URL>', rpc2: '<SECOND_RPC_URL>', keepKp: '<KEEP_KEY_KEYPAIR>', pinDir: '<PIN_DIR>', deployer: '<DEPLOYER_KEYPAIR>', deployerPub: '<DEPLOYER_PUBKEY>', elfDir: '<ELF_DIR>',
  vault: '<SQUADS_VAULT>', ids: '<IDS_JSON>', planJson: '<PLAN_JSON>', release: '<RELEASE_JSON>',
  programKp: (n) => `<PROGRAM_KEYPAIR:${n}>`, bufferKp: (n) => `<BUFFER_KEYPAIR:${n}>`, programId: (n) => `<PROGRAM_ID:${n}>`, buffer: (n) => `<BUFFER:${n}>`,
};

const sol = (l) => (Number(l) / 1e9).toFixed(6);
const usd = (l, px) => (px ? ` (~$${((Number(l) / 1e9) * px).toFixed(2)})` : '');
const ceilDiv = (a, b) => (a + b - 1n) / b;

export function priorityFee(cuLimit, microLamportsPerCu) {
  return ceilDiv(BigInt(cuLimit) * BigInt(microLamportsPerCu), 1_000_000n);
}

/** Resolve the authority that the plan will apply for one program. */
export function effectiveAuthority(p, { final }) {
  const planned = parseAuthority(p.authority.policy);
  const issues = [];
  let auth = p.authority, source = 'planned';
  if (planned.kind === 'unset') {
    if (final) issues.push(`${p.name}: authority is UNSET`);
    auth = p.recommendedAuthority; source = 'recommended (DRAFT)';
  }
  const pa = parseAuthority(auth.policy);
  if ((pa.kind === 'squads' || pa.kind === 'keep') && pa.target === 'UNSET') {
    if (final) issues.push(`${p.name}: ${pa.kind} target is UNSET`);
  }
  if (pa.kind === 'squads' && final && (auth.timelockHours == null)) issues.push(`${p.name}: squads timelockHours is not set`);
  if (final && p.pendingDecision) issues.push(`${p.name}: pending decision: ${p.pendingDecision}`);
  return { policy: auth.policy, kind: pa.kind, target: pa.target, timelockHours: auth.timelockHours ?? null, source, issues };
}

export function maxLenOf(p) {
  const m = p.maxLen != null ? p.maxLen : Math.ceil(p.len * (p.maxLenFactor ?? 1));
  return Math.max(m, p.len);
}

/** Per-program numbers. rentFn(dataLen) -> BigInt lamports. */
export function programCosts(p, { rentFn, priority = 0n, chunk, cu = DEFAULT_CU }) {
  const len = p.len, maxLen = maxLenOf(p);
  const sizes = { buffer: bufferAccountLen(len), program: PROGRAM_ACCT_LEN, programData: programDataAccountLen(maxLen) };
  const rent = { buffer: rentFn(sizes.buffer), program: rentFn(sizes.program), programData: rentFn(sizes.programData) };
  const writes = writeTxCount(len, chunk);
  const pf = (limit) => (priority > 0n ? priorityFee(limit, priority) : 0n);
  // signatures: create buffer = payer + buffer kp (2); each write = 1; deploy = payer + program kp (2); authority change = 1
  const fees = {
    createBuffer: 2n * SIG_FEE_LAMPORTS + pf(cu.create),
    writes: BigInt(writes) * (SIG_FEE_LAMPORTS + pf(cu.write)),
    deploy: 2n * SIG_FEE_LAMPORTS + pf(cu.deploy),
    authority: SIG_FEE_LAMPORTS, // no --with-compute-unit-price on set-upgrade-authority
  };
  const feeTotal = fees.createBuffer + fees.writes + fees.deploy + fees.authority;
  const refund = rent.buffer;
  const gross = rent.buffer + rent.program + rent.programData + feeTotal; // paid out
  const net = gross - refund; // program + programdata rent + fees (buffer rent returns to the payer on deploy)
  const peak = rent.buffer + rent.program + rent.programData; // locked at the deploy tx, before the refund
  return { len, maxLen, sizes, rent, writes, txCount: 1 + writes + 1 + 1, fees, feeTotal, refund, gross, net, peak };
}

function authorityStep(name, eff) {
  const id = PH.programId(name);
  const base = `solana program set-upgrade-authority ${id} --upgrade-authority ${PH.deployer} --keypair ${PH.deployer} -u ${PH.rpc}`;
  if (eff.kind === 'burn') return { cmd: `${base} --final`, desc: 'BURN: the program becomes immutable. IRREVERSIBLE.' };
  const tgt = eff.target === 'UNSET' ? PH.vault : eff.target;
  if (eff.kind === 'squads') return { cmd: `${base} --new-upgrade-authority ${tgt} --skip-new-upgrade-authority-signer-check`, desc: `hand the upgrade authority to the Squads vault ${tgt === PH.vault ? '(address UNSET: Squads VAULT PDA, not the multisig account)' : tgt}` };
  if (eff.kind === 'keep') {
    // CHECKED variant: the new authority's keypair must sign, so a typo or a wrong key fails the transaction instead of stranding the program.
    // The pubkey of the keypair must also equal the key named in release.json (explicit test before the tx).
    const want = eff.target === 'UNSET' ? '<KEEP_KEY_PUBKEY>' : eff.target;
    return { cmd: `test "$(solana-keygen pubkey ${PH.keepKp})" = "${want}" && ${base} --new-upgrade-authority ${PH.keepKp}`, desc: `move the authority to the named key ${want}; CHECKED: that key's keypair (${PH.keepKp}) must sign the transaction` };
  }
  throw new Error(`no authority step for kind ${eff.kind}`);
}

/** Ordered steps for one program. Every command is text with placeholders only. */
export function programSteps(p, eff, costs, params) {
  const n = p.name, elf = `${PH.elfDir}/${p.elf}`, pr = params.priority > 0n ? ` --with-compute-unit-price ${params.priority}` : '';
  const net = `-u ${PH.rpc} --keypair ${PH.deployer}`;
  const auth = authorityStep(n, eff);
  const closeBuf = `solana program close ${PH.buffer(n)} --recipient ${PH.deployerPub} --authority ${PH.deployer} ${net}`;
  const zt = costs.maxLen > p.len ? ' --allow-zero-tail' : ''; // maxLen > len leaves a zero tail in programdata
  const finalAuthExpect = eff.kind === 'burn' ? 'none' : (eff.target === 'UNSET' ? '<SQUADS_VAULT>' : eff.target);
  return [
    { id: `${n}.1`, phase: 'write-buffer', program: n, chain: true,
      cmd: `solana program write-buffer ${elf} --buffer ${PH.bufferKp(n)} --buffer-authority ${PH.deployer} ${net}${pr} --use-rpc`,
      note: `${costs.writes} write txs of ${params.chunk} B; buffer rent ${sol(costs.rent.buffer)} SOL is refunded at deploy`,
      rollbackCmd: closeBuf,
      abort: `Safe to abort: nothing is deployed. Interrupted writes: re-run the SAME command (same buffer keypair) to resume, or reclaim the buffer rent with: ${closeBuf}` },
    { id: `${n}.2`, phase: 'verify-buffer', program: n, chain: false, readOnly: true,
      cmd: `solana program dump ${PH.buffer(n)} ${PH.elfDir}/dump-${p.elf} -u ${PH.rpc} && test "$(shasum -a 256 ${PH.elfDir}/dump-${p.elf} | cut -d' ' -f1)" = "${p.sha256}"`,
      note: `buffer bytes must hash to the certified ${p.sha256.slice(0, 16)} (${p.len} B) BEFORE deploy`,
      abort: `Hash differs: STOP. Do not deploy. Close the buffer (command in step ${n}.1) and investigate the ELF directory and the RPC.` },
    { id: `${n}.3`, phase: 'deploy', program: n, chain: true,
      cmd: `solana program deploy --buffer ${PH.bufferKp(n)} --program-id ${PH.programKp(n)} --max-len ${costs.maxLen} --upgrade-authority ${PH.deployer} ${net}${pr}`,
      note: `creates program (${sol(costs.rent.program)} SOL) + programdata (${costs.sizes.programData} B, ${sol(costs.rent.programData)} SOL); buffer closed and refunded`,
      abort: `Failed before landing: buffer is intact, retry this step. If the tx may have landed: check with solana program show ${PH.programId(n)} -u ${PH.rpc} before retrying. Once it landed, re-running ONLY this step fails with "Buffer account ... not found" (harmless). But do NOT re-run from step ${n}.1: a fresh write-buffer followed by this deploy command performs an UPGRADE of the live program (same bytes, but it spends fees and needs the authority); the bytes gate in step ${n}.2 is what makes that harmless. Do not close a landed program: a closed program id can never be reused.` },
    { id: `${n}.4`, phase: 'verify-bytes', program: n, chain: false, readOnly: true,
      cmd: `node deploy/verify-onchain.mjs --rpc ${PH.rpc} --rpc2 ${PH.rpc2} --cluster ${params.cluster} --release ${PH.release} --program-id-map ${PH.ids} --only ${n} --expect-authority ${PH.deployerPub}${zt} --retry-secs 90`,
      note: 'on-chain ELF == certified ELF on BOTH RPCs, authority is still the deployer (hot-key window is open until the next step)',
      abort: `Mismatch: do NOT burn or hand over. The deployer still holds the authority: upgrade the program from a fresh buffer of the certified ELF (solana program deploy --program-id ${PH.programKp(n)} --buffer <new buffer> ...), or stop the whole procedure.` },
    { id: `${n}.5`, phase: 'authority', program: n, chain: true, irreversible: eff.kind === 'burn',
      cmd: auth.cmd, note: auth.desc,
      abort: eff.kind === 'burn'
        ? `Irreversible once confirmed: do NOT run this step unless step ${n}.4 passed (it reads BOTH RPCs: rpc1 and rpc2 must be independent providers). If the tx errored, re-run it; if unsure whether it landed, read the authority with verify-onchain (--cluster ${params.cluster} --expect-authority none) first.`
        : `If the tx errored, re-run it (still under the deployer). If it landed with a WRONG address the program is stranded under that address: check the vault address with the Squads UI before this step, and use verify (step 6) right after.` },
    { id: `${n}.6`, phase: 'verify-authority', program: n, chain: false, readOnly: true,
      cmd: `node deploy/verify-onchain.mjs --rpc ${PH.rpc} --cluster ${params.cluster} --release ${PH.release} --program-id-map ${PH.ids} --only ${n} --expect-authority ${finalAuthExpect}${zt} --retry-secs 90`,
      note: `authority is now ${finalAuthExpect === 'none' ? 'None (burned)' : finalAuthExpect}`,
      abort: 'Authority differs from the plan: STOP the procedure; do not start the next program. Record the on-chain value and escalate to the signers.' },
  ];
}

/** Proposal table: options per program role with consequences and a recommendation (data comes from release.json). */
export function proposal(rel) {
  const set = releaseSet(rel);
  const rows = set.map((p) => ({
    name: p.name, role: p.role,
    recommended: p.recommendedAuthority,
    notes: p.notes ?? null,
    pendingDecision: p.pendingDecision ?? null,
  }));
  return {
    rows,
    options: [
      { id: 'burn', label: 'Burn (set-upgrade-authority --final)', consequence: 'Immutable: no one can change the bytes, including us. A bug means a new program id and a migration of every account that pins the old id (companions pin Core and each other by id at init: all dependants must be re-initialised against the new id). Core has no in-place upgrade path to rely on. Strongest trust story; zero patch capability.' },
      { id: 'squads-2of2', label: 'Squads vault, 2-of-2, no timelock', consequence: 'Fast patch path, but any 2 signers can swap the bytes instantly: users cannot react. Loss of one key (2-of-2) means no more upgrades; a compromise of both means instant theft. Needs the signer set decided.' },
      { id: 'squads-timelock', label: 'Squads vault with a timelock (24h or >= 72h)', consequence: 'Patchable, and every upgrade is visible on-chain before it can execute: users get an exit window of the timelock length. The timelock is a property of the Squads multisig, not of a program: different timelocks per program need different multisigs/vaults. 24h is shorter than a weekend, 72h or more covers it; but a 72h timelock also delays an emergency fix by 72h (mitigate with in-protocol pause levers, if any).' },
    ],
    recommendation: [
      'Beta (Jan 2027): put EVERY program under ONE Squads v4 multisig vault, 2-of-3 (or more) signers on separate hardware wallets, timelock >= 72h; do not burn anything on day one.',
      'Reason: this is the first mainnet exposure of certified bytes against real oracles and wallets; an irreversible burn removes the only fix for an integration bug that proofs do not cover (the proofs cover the program model, not the account set you pass or the cluster).',
      'After the beta soak (a fixed period, e.g. 4 to 8 weeks without upgrade, plus the external audit closed): burn Core (six programs) and the funds-holding companions; keep BetaGate upgradable until it is retired (it is a beta-only gate).',
      'LongTailVault and RiskController membership follows the open RC decision (A/B/C): the plan refuses --final-plan while it is open.',
    ],
    openDecisions: [
      'Timelock: 24h vs >= 72h (one number per multisig).',
      'Signer set and threshold (who, how many, which hardware).',
      'Squads vault addresses: UNSET until the multisig exists. The vault PDA is the authority, not the multisig account.',
      'Burn vs Squads per program, and when (day one vs after soak).',
      'RC decision (A/B/C): decides whether long_tail_vault and risk_controller are in the release set.',
      'Mainnet program ids: generated offline (random or vanity); the plan only has placeholders.',
    ],
  };
}

export function buildPlan(rel, opts) {
  const { cluster, final = false, solUsd = null, priority = 0n, marginPct = 20, rentSource = 'offline', rent = RENT_HISTORIC, rentFn: rentFnIn = null, rentNote, separateBufferAuthority = false, cu = DEFAULT_CU } = opts;
  if (!CLUSTERS.includes(cluster)) throw new Error(`cluster must be one of ${CLUSTERS.join('|')}`);
  const chunk = writeChunkSize({ priority: priority > 0n, separateBufferAuthority });
  const rentFn = rentFnIn ?? ((len) => rentExempt(len, rent));
  const set = releaseSet(rel);
  if (set.length === 0) throw new Error('release set is empty');
  const refusals = [];
  // canary first: smallest program, then the rest in release.json order
  const canary = [...set].sort((a, b) => a.len - b.len)[0];
  const ordered = [canary, ...set.filter((p) => p !== canary)];
  const programs = [];
  let running = 0n, deployerNeed = 0n;
  const params = { priority, chunk, cluster };
  for (const p of ordered) {
    const eff = effectiveAuthority(p, { final });
    refusals.push(...eff.issues);
    const costs = programCosts(p, { rentFn, priority, chunk, cu });
    const steps = programSteps(p, eff, costs, params);
    // balance needed before this program starts: all net spent so far + this program's peak lock + its fees
    const need = running + costs.peak + costs.feeTotal;
    if (need > deployerNeed) deployerNeed = need;
    running += costs.net;
    programs.push({ name: p.name, role: p.role, elf: p.elf, sha256: p.sha256, len: p.len, canary: p === canary, devnetId: p.devnetId ?? null, authority: { policy: eff.policy, kind: eff.kind, target: eff.target, timelockHours: eff.timelockHours, source: eff.source }, costs, steps });
  }
  if (final) {
    for (const p of rel.programs.filter((x) => !x.inReleaseSet && x.pendingDecision)) refusals.push(`${p.name}: excluded from the release set but has a pending decision: ${p.pendingDecision}`);
  }
  const total = (f) => programs.reduce((a, q) => a + f(q.costs), 0n);
  const totals = { rentProgram: total((c) => c.rent.program), rentProgramData: total((c) => c.rent.programData), rentBufferRefunded: total((c) => c.refund), fees: total((c) => c.feeTotal), net: total((c) => c.net), gross: total((c) => c.gross) };
  const margin = (deployerNeed * BigInt(marginPct)) / 100n;
  const requirement = { peakLamports: deployerNeed, marginPct, marginLamports: margin, requiredLamports: deployerNeed + margin };
  const pre = preflightSteps(rel, cluster, requirement);
  const post = postflightSteps(ordered, programs.some((q) => q.costs.maxLen > q.len), cluster);
  const keygen = keygenSteps(ordered);
  return { schema: 'percolator-lean-plan/1', cluster, genesisHash: GENESIS[cluster], loader: rel.loader, final, draft: !final, params: { rentSource, rent: { lamportsPerByteYear: rent.lamportsPerByteYear, exemptionThreshold: rent.exemptionThreshold }, rentNote: rentNote ?? null, solUsd, priorityMicroLamports: priority, chunkBytes: chunk, separateBufferAuthority, cu, marginPct }, programs, totals, requirement, preflight: pre, keygen, postflight: post, proposal: proposal(rel), refusals };
}

function preflightSteps(rel, cluster, req) {
  const g = GENESIS[cluster];
  const s = [
    { id: 'pre.1', cmd: 'node --version && solana --version', note: 'Node >= 20; the solana CLI must be agave >= 4.x (4.4.2 rehearsed). CLI 3.1.15 REJECTS the certified SBPFv3 ELFs client-side (it does not know the v3 feature id); do not work around it with --skip-feature-verify.' },
    { id: 'pre.2', cmd: `node deploy/check-release.mjs --pin-dir ${PH.pinDir} && deploy/build-certified.sh --use-built <ELF_DIR>`, note: 'release.json agrees with the repo hash files AND with the Core pin (<PIN_DIR> must be the a653dcf checkout, clean: checked); every ELF in <ELF_DIR> is byte-identical to the certified hash. --use-built is a WEAKER guarantee than a rebuild: it hashes files, nothing is rebuilt' },
    { id: 'pre.3', cmd: `node deploy/check-cluster.mjs --rpc ${PH.rpc} --cluster ${cluster} --elf-dir <ELF_DIR>`, note: g ? `RPC is really ${cluster} (genesis ${g}), the upgradeable loader exists, and the SBPFv3 feature is ACTIVE (the certified ELFs need it); prints the Rent parameters` : 'localnet: loader exists, SBPFv3 feature active', readOnly: true },
    { id: 'pre.4', cmd: `solana rent 0 -u ${PH.rpc}  # and: node deploy/plan.mjs --cluster ${cluster} --rent-source rpc --rpc ${PH.rpc}`, note: 'rent parameters are cluster state: re-run the planner with --rent-source rpc on the day', readOnly: true },
    { id: 'pre.5', cmd: `solana balance ${PH.deployerPub} -u ${PH.rpc}`, note: `deployer needs >= ${sol(req.requiredLamports)} SOL (peak ${sol(req.peakLamports)} + ${req.marginPct}% margin)`, readOnly: true },
  ];
  return s;
}
function keygenSteps(ordered) {
  const cmds = ordered.map((p) => `solana-keygen new --no-bip39-passphrase --silent --outfile ${PH.programKp(p.name)}   # or: solana-keygen grind --starts-with <PREFIX>:1`);
  const bufs = ordered.map((p) => `solana-keygen new --no-bip39-passphrase --silent --outfile ${PH.bufferKp(p.name)}`);
  return [
    { id: 'key.1', offline: true, note: 'OFFLINE, on the signing machine. Program-id keypairs: one per program (random, or vanity via grind). Back them up before any deploy; losing one means the program can never be re-deployed at that id.', cmds },
    { id: 'key.2', offline: true, note: 'Buffer keypairs (one per program, so an interrupted write can be resumed or closed).', cmds: bufs },
    { id: 'key.3', offline: true, note: 'Write <IDS_JSON> (name -> program id; public keys only) from the program keypairs; every verify step reads it.', cmds: [`node deploy/make-ids.mjs --out ${PH.ids} ${ordered.map((p) => `${p.name}=${PH.programKp(p.name)}`).join(' ')}`] },
  ];
}
function postflightSteps(ordered, zeroTail, cluster) {
  return [
    { id: 'post.1', cmd: `node deploy/verify-onchain.mjs --rpc ${PH.rpc} --rpc2 <SECOND_RPC_URL> --release ${PH.release} --program-id-map ${PH.ids} --expect-authority-from ${PH.planJson} --cluster ${cluster}${zeroTail ? ' --allow-zero-tail' : ''}`, note: `2-RPC verify of everything: bytes, loader, executable, authority. Both RPCs must agree. Keep the output with the release record.${zeroTail ? ' --allow-zero-tail is present because some program has maxLen > len: only an all-zero tail is accepted.' : ''}`, readOnly: true },
    { id: 'post.2', cmd: ordered.map((q) => `solana program show ${PH.programId(q.name)} -u ${PH.rpc}`).join(' && '), note: 'human cross-check: owner, programdata address, authority, last deploy slot, data length of every program', readOnly: true },
    { id: 'post.3', cmd: 'archive plan.json, verify output, ids.json, program keypair public keys; keep program keypairs offline', note: 'program-id keypairs have no further on-chain use unless the program is closed' },
  ];
}

// ---------------- rendering ----------------
export function renderMarkdown(plan) {
  const px = plan.params.solUsd;
  const L = [];
  const P = (s = '') => L.push(s);
  P(`# Deploy plan (${plan.final ? 'FINAL' : 'DRAFT'}): ${plan.cluster}`);
  P();
  P('DRY RUN. Nothing in this file was executed. Commands contain placeholders only (`<...>`); no key material is ever read by the planner.');
  if (plan.draft) P('\n**DRAFT**: authority policy not final (UNSET programs use the recommendation); not usable for a deploy. Re-run with `--final-plan` once every decision is made.');
  if (plan.refusals.length) { P('\n**final plan REFUSED**:'); for (const r of plan.refusals) P(`- ${r}`); }
  P();
  P('## Parameters');
  P(`- cluster ${plan.cluster}${plan.genesisHash ? ` (genesis ${plan.genesisHash})` : ''}; loader BPF upgradeable v3 (\`${plan.loader}\`)`);
  P(`- rent source ${plan.params.rentSource}: ${plan.params.rent.lamportsPerByteYear} lamports/byte-year x threshold ${plan.params.rent.exemptionThreshold} (account overhead 128 B)${plan.params.rentNote ? ` -- ${plan.params.rentNote}` : ''}`);
  P(`- priority fee ${plan.params.priorityMicroLamports} micro-lamports/CU; write chunk ${plan.params.chunkBytes} B/tx; CU limits create/write/deploy = ${plan.params.cu.create}/${plan.params.cu.write}/${plan.params.cu.deploy} (set-upgrade-authority carries no priority fee)`);
  P(`- SOL/USD ${px ?? 'not given'}`);
  P();
  P('## Costs per program (SOL)');
  P();
  P('| # | program | role | ELF B | maxLen | writes | txs | rent program | rent programdata | buffer rent (refunded) | fees | net |');
  P('|---|---|---|---|---|---|---|---|---|---|---|---|');
  plan.programs.forEach((q, i) => { const c = q.costs; P(`| ${i + 1} | ${q.name}${q.canary ? ' (canary)' : ''} | ${q.role} | ${c.len} | ${c.maxLen} | ${c.writes} | ${c.txCount} | ${sol(c.rent.program)} | ${sol(c.rent.programData)} | ${sol(c.rent.buffer)} | ${sol(c.feeTotal)} | ${sol(c.net)} |`); });
  const t = plan.totals;
  P(`| | **total** | | | | | | ${sol(t.rentProgram)} | ${sol(t.rentProgramData)} | ${sol(t.rentBufferRefunded)} | ${sol(t.fees)} | **${sol(t.net)}**${usd(t.net, px)} |`);
  P();
  P(`Net = program rent + programdata rent + fees (buffer rent returns to the payer when the deploy lands). Programdata rent is permanently locked while the program exists.`);
  P(`**Deployer balance required: ${sol(plan.requirement.requiredLamports)} SOL**${usd(plan.requirement.requiredLamports, px)} = peak ${sol(plan.requirement.peakLamports)} + ${plan.requirement.marginPct}% margin ${sol(plan.requirement.marginLamports)}.`);
  P();
  P('## Order and why');
  P('1. Offline key generation (below). 2. Pre-flight. 3. The smallest program first as a canary (full write, dump-hash, deploy, verify, authority, verify), then the rest one at a time. 4. Each program is taken to its final authority BEFORE the next one starts, so at most one program is under the hot deployer key at any time. 5. 2-RPC verify of everything.');
  P();
  P('## Offline steps (signing machine, no network)');
  for (const k of plan.keygen) { P(`\n**${k.id}** ${k.note}\n`); P('```sh'); for (const c of k.cmds) P(c); P('```'); }
  P();
  P('## Pre-flight');
  P('```sh');
  for (const s of plan.preflight) P(`# ${s.id}: ${s.note}\n${s.cmd}`);
  P('```');
  for (const q of plan.programs) {
    P();
    P(`## ${q.canary ? 'Canary: ' : ''}${q.name} (${q.role}) -- ${q.sha256.slice(0, 16)}, ${q.len} B, authority: \`${q.authority.policy}\`${q.authority.timelockHours != null ? ` timelock ${q.authority.timelockHours}h` : ''} [${q.authority.source}]`);
    for (const s of q.steps) {
      P(`\n**${s.id} ${s.phase}**${s.irreversible ? ' (IRREVERSIBLE)' : ''}: ${s.note}`);
      P('```sh'); P(s.cmd); P('```');
      P(`Abort / rollback: ${s.abort}`);
    }
    if (q.authority.kind === 'squads') {
      P(`\nSquads side (prose, not a command): after ${q.name}.5 the vault is the upgrade authority. A future upgrade is: write the new ELF to a buffer, \`solana program set-buffer-authority <BUFFER> --new-buffer-authority <SQUADS_VAULT>\`, create a "program upgrade" proposal in Squads naming ${PH.programId(q.name)}, buffer and spill address, members approve to threshold, wait the timelock (${q.authority.timelockHours ?? 'UNSET'}h), execute.`);
    }
  }
  P();
  P('## Post-flight');
  P('```sh');
  for (const s of plan.postflight) P(`# ${s.id}: ${s.note}\n${s.cmd}`);
  P('```');
  P();
  P('## Loader choice');
  P('BPF upgradeable loader v3 (`BPFLoaderUpgradeab1e...`). Loader v4 exists in the runtime but its CLI/tooling path (`solana program-v4`) is still labelled unstable in the pinned CLI, Squads program-upgrade proposals and explorers target v3, and verifiers (verify-onchain, solana-verify, explorers) read v3 ProgramData. v3 costs one extra account (programdata); v4 would save that rent. Decision: keep v3; revisit after the beta.');
  P();
  P('## PROPOSAL for the owner (authority per program)');
  P();
  P('| option | consequence |'); P('|---|---|');
  for (const o of plan.proposal.options) P(`| ${o.label} | ${o.consequence} |`);
  P();
  P('Recommendation:'); for (const r of plan.proposal.recommendation) P(`- ${r}`);
  P();
  P('| program | role | recommended | planned | notes / pending |'); P('|---|---|---|---|---|');
  for (const q of plan.programs) {
    const r = plan.proposal.rows.find((x) => x.name === q.name);
    P(`| ${q.name} | ${q.role} | ${r.recommended.policy}, timelock ${r.recommended.timelockHours ?? 'UNSET'}h | ${q.authority.source.startsWith('planned') ? q.authority.policy : 'UNSET'} | ${[r.notes, r.pendingDecision && `PENDING: ${r.pendingDecision}`].filter(Boolean).join('; ') || ''} |`);
  }
  P();
  P('Open decisions:'); for (const d of plan.proposal.openDecisions) P(`- ${d}`);
  return L.join('\n') + '\n';
}

const bigintJson = (k, v) => (typeof v === 'bigint' ? v.toString() : v);

async function main(argv) {
  const o = { cluster: null, release: resolve(HERE, 'release.json'), rentSource: 'offline', solUsd: null, priority: 0n, out: 'plan-out', final: false, marginPct: 20, rpc: null, sepAuth: false, cu: { ...DEFAULT_CU }, lpb: null, thr: null };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    const v = () => { if (i + 1 >= argv.length) { console.error(`missing value for ${a}`); process.exit(2); } return argv[++i]; };
    switch (a) {
      case '--cluster': o.cluster = v(); break;
      case '--release': o.release = resolve(v()); break;
      case '--rent-source': o.rentSource = v(); break;
      case '--rpc': o.rpc = v(); break;
      case '--sol-usd': o.solUsd = Number(v()); break;
      case '--priority-fee-microlamports': o.priority = BigInt(v()); break;
      case '--margin-pct': o.marginPct = Number(v()); break;
      case '--out': o.out = v(); break;
      case '--final-plan': o.final = true; break;
      case '--separate-buffer-authority': o.sepAuth = true; break;
      case '--lamports-per-byte-year': o.lpb = BigInt(v()); break;
      case '--exemption-threshold': o.thr = Number(v()); break;
      case '--cu-write': o.cu.write = Number(v()); break;
      case '--cu-create': o.cu.create = Number(v()); break;
      case '--cu-deploy': o.cu.deploy = Number(v()); break;
      default: console.error(`unknown argument ${a}`); process.exit(2);
    }
  }
  if (!CLUSTERS.includes(o.cluster)) { console.error(`--cluster must be one of ${CLUSTERS.join('|')}`); process.exit(2); }
  if (!['offline', 'rpc'].includes(o.rentSource)) { console.error('--rent-source must be offline|rpc'); process.exit(2); }
  if (o.solUsd != null && !(o.solUsd > 0)) { console.error('--sol-usd must be > 0'); process.exit(2); }
  let rel;
  try { rel = loadJson(o.release); } catch (e) { console.error(e.message); process.exit(2); }
  let rent = o.cluster === 'devnet' ? RENT_DEVNET_21DEC2026 : RENT_HISTORIC;
  let rentNote = o.cluster === 'mainnet-beta' ? 'ASSUMED historic mainnet value; re-run with --rent-source rpc on the day' : o.cluster === 'devnet' ? 'devnet Rent sysvar as read 21 Dec 2026' : 'localnet default (historic); pass --rent-source rpc';
  if (o.lpb != null || o.thr != null) { rent = { lamportsPerByteYear: o.lpb ?? rent.lamportsPerByteYear, exemptionThreshold: o.thr ?? rent.exemptionThreshold }; rentNote = 'from flags'; }
  let rentFn = null;
  if (o.rentSource === 'rpc') {
    if (!o.rpc) { console.error('--rent-source rpc needs --rpc URL (read-only getMinimumBalanceForRentExemption / Rent sysvar)'); process.exit(2); }
    const rpc = makeRpc(o.rpc);
    try {
      rent = await rpc.getRent();
      const lens = new Set();
      for (const p of releaseSet(rel)) { lens.add(bufferAccountLen(p.len)); lens.add(PROGRAM_ACCT_LEN); lens.add(programDataAccountLen(maxLenOf(p))); }
      const m = new Map();
      for (const l of lens) m.set(l, await rpc.getMinRent(l));
      rentFn = (l) => { if (!m.has(l)) throw new Error(`no rpc rent for ${l}`); return m.get(l); };
      // consistency: the formula must reproduce the RPC numbers (guards against silent parameter drift)
      for (const [l, r] of m) if (rentExempt(l, rent) !== r) throw new Error(`rent formula disagrees with RPC for ${l} B: ${rentExempt(l, rent)} vs ${r}`);
      rentNote = 'read from the RPC (Rent sysvar + getMinimumBalanceForRentExemption)';
    } catch (e) { console.error(`rent via rpc failed: ${e.message}`); process.exit(2); }
  }
  const plan = buildPlan(rel, { cluster: o.cluster, final: o.final, solUsd: o.solUsd, priority: o.priority, marginPct: o.marginPct, rentSource: o.rentSource, rent, rentFn, rentNote, separateBufferAuthority: o.sepAuth, cu: o.cu });
  mkdirSync(resolve(o.out), { recursive: true });
  const md = renderMarkdown(plan);
  if (o.final && plan.refusals.length) {
    console.error(`plan: --final-plan REFUSED (${plan.refusals.length}):`);
    for (const r of plan.refusals) console.error(`  - ${r}`);
    process.exit(1);
  }
  writeFileSync(resolve(o.out, 'plan.json'), JSON.stringify(plan, bigintJson, 1) + '\n');
  writeFileSync(resolve(o.out, 'PLAN.md'), md);
  const t = plan.totals;
  console.log(`plan: ${plan.programs.length} programs, net ${sol(t.net)} SOL${usd(t.net, plan.params.solUsd)}, deployer needs ${sol(plan.requirement.requiredLamports)} SOL; ${plan.final ? 'FINAL' : 'DRAFT'} -> ${resolve(o.out)}/{plan.json,PLAN.md}`);
}
if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) main(process.argv.slice(2)).catch((e) => { console.error(e.stack ?? e.message); process.exit(2); });
