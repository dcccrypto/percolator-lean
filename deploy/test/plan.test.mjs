import test from 'node:test';
import assert from 'node:assert/strict';
import { buildPlan, renderMarkdown, programCosts, priorityFee, effectiveAuthority, maxLenOf, PH, DEFAULT_CU } from '../plan.mjs';
import { LOADER_V3, rentExempt, writeChunkSize, RENT_HISTORIC, RENT_DEVNET_21DEC2026 } from '../lib/common.mjs';
import { fakeElf, fixtureRelease, VAULT, AUTH } from './helpers.mjs';

const rel = () => fixtureRelease([fakeElf(30000, 1), fakeElf(2000, 2)]);
const planOf = (r, o = {}) => buildPlan(r, { cluster: 'mainnet-beta', ...o });

test('priority fee: ceil(cu * price / 1e6)', () => {
  assert.equal(priorityFee(200000, 1), 1n);
  assert.equal(priorityFee(3000, 1000), 3n);
  assert.equal(priorityFee(3000, 333), 1n);
  assert.equal(priorityFee(1, 1), 1n);
});
test('program costs: rent from the offline formula, buffer rent refunded, fee arithmetic', () => {
  const p = { name: 'x', len: 5000, maxLenFactor: 1 };
  const chunk = writeChunkSize();
  const c = programCosts(p, { rentFn: (l) => rentExempt(l), priority: 0n, chunk });
  assert.equal(c.rent.buffer, rentExempt(5037)); assert.equal(c.rent.program, rentExempt(36)); assert.equal(c.rent.programData, rentExempt(5045));
  assert.equal(c.writes, 5); // ceil(5000 / 1012)
  assert.equal(c.fees.createBuffer, 10000n); assert.equal(c.fees.writes, 25000n); assert.equal(c.fees.deploy, 10000n); assert.equal(c.fees.authority, 5000n);
  assert.equal(c.feeTotal, 50000n);
  assert.equal(c.net, c.rent.program + c.rent.programData + 50000n);
  assert.equal(c.gross - c.refund, c.net);
  assert.equal(c.peak, c.rent.buffer + c.rent.program + c.rent.programData);
  assert.equal(c.txCount, 1 + 5 + 1 + 1);
});
test('priority fee raises fees by the exact amount and shrinks the chunk (more txs)', () => {
  const p = { name: 'x', len: 20000, maxLenFactor: 1 };
  const a = programCosts(p, { rentFn: (l) => rentExempt(l), priority: 0n, chunk: writeChunkSize() });
  const b = programCosts(p, { rentFn: (l) => rentExempt(l), priority: 100000n, chunk: writeChunkSize({ priority: true }), cu: DEFAULT_CU });
  assert.equal(a.writes, 20); assert.equal(b.writes, 21); // 20000/1012 -> 20 ; 20000/968 -> 21
  const extra = priorityFee(DEFAULT_CU.create, 100000n) + 21n * priorityFee(DEFAULT_CU.write, 100000n) + priorityFee(DEFAULT_CU.deploy, 100000n);
  assert.equal(b.feeTotal - (2n * 5000n + 21n * 5000n + 2n * 5000n + 5000n), extra);
});
test('maxLen: factor and explicit, never below len', () => {
  assert.equal(maxLenOf({ len: 100, maxLenFactor: 1.5 }), 150);
  assert.equal(maxLenOf({ len: 100, maxLenFactor: 1, maxLen: 400 }), 400);
  assert.equal(maxLenOf({ len: 100, maxLen: 50 }), 100);
  const c = programCosts({ name: 'x', len: 100, maxLenFactor: 2 }, { rentFn: (l) => rentExempt(l), chunk: 1012 });
  assert.equal(c.sizes.programData, 245);
});
test('plan totals are the sum of per-program values; requirement covers peak + margin', () => {
  const plan = planOf(rel(), { marginPct: 20 });
  const sum = (f) => plan.programs.reduce((a, q) => a + f(q.costs), 0n);
  assert.equal(plan.totals.net, sum((c) => c.net));
  assert.equal(plan.totals.fees, sum((c) => c.feeTotal));
  assert.equal(plan.requirement.requiredLamports, plan.requirement.peakLamports + plan.requirement.peakLamports * 20n / 100n);
  assert.ok(plan.requirement.peakLamports >= plan.programs[0].costs.peak);
  assert.ok(plan.requirement.peakLamports < plan.totals.gross);
});
test('canary is the smallest program and goes first; each program ends with its authority step before the next starts', () => {
  const plan = planOf(rel());
  assert.equal(plan.programs[0].name, 'beta'); assert.equal(plan.programs[0].canary, true);
  const flat = plan.programs.flatMap((q) => q.steps.map((s) => s.program));
  for (let i = 1; i < flat.length; i++) if (flat[i] !== flat[i - 1]) assert.ok(flat.slice(i).every((n) => n !== flat[i - 1]), 'programs must not interleave');
  const phases = plan.programs[0].steps.map((s) => s.phase);
  assert.deepEqual(phases, ['write-buffer', 'verify-buffer', 'deploy', 'verify-bytes', 'authority', 'verify-authority']);
});
test('rendering uses placeholders only and never a real-looking key', () => {
  const md = renderMarkdown(planOf(rel(), { solUsd: 150, priority: 5000n }));
  for (const ph of ['<DEPLOYER_KEYPAIR>', '<PROGRAM_KEYPAIR:alpha>', '<BUFFER_KEYPAIR:beta>', '<PROGRAM_ID:alpha>', '<SQUADS_VAULT>', '<RPC_URL>', '<ELF_DIR>', '<DEPLOYER_PUBKEY>']) assert.ok(md.includes(ph), ph);
  assert.ok(!/[1-9A-HJ-NP-Za-km-z]{43,44}/.test(md.replace(/[0-9a-f]{64}/g, '').replaceAll(LOADER_V3, '').replaceAll('5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d', '')), 'no base58 key-looking string');
  assert.match(md, /--with-compute-unit-price 5000/);
  assert.match(md, /DRAFT/);
  assert.match(md, /\$/);
});
test('authority commands: burn --final; squads with skip-signer-check; keep', () => {
  const r = rel();
  r.programs[0].authority = { policy: 'burn', timelockHours: null };
  r.programs[1].authority = { policy: `squads:${VAULT}`, timelockHours: 72 };
  const plan = planOf(r, { final: true });
  assert.equal(plan.refusals.length, 0);
  const cmd = (n, ph) => plan.programs.find((q) => q.name === n).steps.find((s) => s.phase === ph).cmd;
  assert.match(cmd('alpha', 'authority'), /set-upgrade-authority <PROGRAM_ID:alpha> .* --final$/);
  assert.match(cmd('beta', 'authority'), new RegExp(`--new-upgrade-authority ${VAULT} --skip-new-upgrade-authority-signer-check`));
  assert.match(cmd('alpha', 'verify-authority'), /--expect-authority none/);
  assert.match(cmd('beta', 'verify-authority'), new RegExp(`--expect-authority ${VAULT}`));
  assert.match(plan.programs.find((q) => q.name === 'alpha').steps.find((s) => s.phase === 'authority').abort, /Irreversible/);
  const keep = rel(); keep.programs[0].authority = { policy: `keep:${AUTH}`, timelockHours: null }; keep.programs[1].authority = { policy: 'burn', timelockHours: null };
  assert.match(planOf(keep, { final: true }).programs.find((q) => q.name === 'alpha').steps[4].cmd, new RegExp(`--new-upgrade-authority ${AUTH}`));
});
test('--final-plan is refused while any placeholder is UNSET or a decision is pending', () => {
  const r = rel();
  assert.ok(planOf(r, { final: true }).refusals.some((x) => /authority is UNSET/.test(x)));
  r.programs[0].authority = { policy: 'squads:UNSET', timelockHours: 72 }; r.programs[1].authority = { policy: 'burn', timelockHours: null };
  assert.ok(planOf(r, { final: true }).refusals.some((x) => /target is UNSET/.test(x)));
  r.programs[0].authority = { policy: `squads:${VAULT}`, timelockHours: null };
  assert.ok(planOf(r, { final: true }).refusals.some((x) => /timelockHours is not set/.test(x)));
  r.programs[0].authority = { policy: `squads:${VAULT}`, timelockHours: 72 };
  assert.equal(planOf(r, { final: true }).refusals.length, 0);
  r.programs[1].pendingDecision = 'RC open';
  assert.ok(planOf(r, { final: true }).refusals.some((x) => /pending decision/.test(x)));
  // a draft never refuses
  assert.equal(planOf(rel()).final, false);
});
test('draft plan with UNSET authority falls back to the recommendation and says so', () => {
  const q = planOf(rel()).programs[0];
  assert.equal(q.authority.source, 'recommended (DRAFT)'); assert.equal(q.authority.kind, 'squads');
  assert.match(q.steps[4].cmd, /<SQUADS_VAULT>/);
});
test('programs outside the release set are not planned', () => {
  const r = rel(); r.programs[0].inReleaseSet = false;
  assert.deepEqual(planOf(r).programs.map((q) => q.name), ['beta']);
  const e = rel(); e.programs.forEach((p) => { p.inReleaseSet = false; });
  assert.throws(() => planOf(e), /release set is empty/);
});
test('devnet rent params change the totals; bad cluster rejected', () => {
  const a = planOf(rel(), { rent: RENT_HISTORIC }), b = planOf(rel(), { cluster: 'devnet', rent: RENT_DEVNET_21DEC2026 });
  assert.ok(b.totals.net < a.totals.net);
  assert.throws(() => planOf(rel(), { cluster: 'moon' }), /cluster must be/);
  assert.equal(b.genesisHash, 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG');
});
test('effectiveAuthority issues list', () => {
  const e = effectiveAuthority({ name: 'p', authority: { policy: 'UNSET', timelockHours: null }, recommendedAuthority: { policy: 'squads:UNSET', timelockHours: 72 } }, { final: true });
  assert.equal(e.issues.length, 2);
});
test('rollback command for an interrupted buffer uses the CLI flags that exist (--authority, --recipient) and the placeholders only', () => {
  const s = planOf(rel()).programs[0].steps[0];
  assert.match(s.rollbackCmd, /^solana program close <BUFFER:beta> --recipient <DEPLOYER_PUBKEY> --authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR>$/);
  assert.ok(s.abort.includes(s.rollbackCmd));
});
test('the buffer hash gate is part of the plan: dump, shasum, compare against the certified sha256, before deploy', () => {
  const q = planOf(rel()).programs[0];
  const gate = q.steps.find((s) => s.phase === 'verify-buffer');
  assert.match(gate.cmd, /solana program dump <BUFFER:beta> /);
  assert.match(gate.cmd, /test "\$\(shasum -a 256 .*\)" = "[0-9a-f]{64}"/);
  assert.ok(gate.cmd.includes(q.sha256));
  assert.ok(q.steps.findIndex((s) => s.phase === 'verify-buffer') < q.steps.findIndex((s) => s.phase === 'deploy'));
});
