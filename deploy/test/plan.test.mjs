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
  const kc = planOf(keep, { final: true }).programs.find((q) => q.name === 'alpha').steps[4].cmd;
  // keep: uses the CHECKED variant: the new authority's keypair signs (no --skip-new-upgrade-authority-signer-check), and its pubkey is tested first
  assert.ok(kc.includes(`test "$(solana-keygen pubkey <KEEP_KEY_KEYPAIR>)" = "${AUTH}" && solana program set-upgrade-authority`), kc);
  assert.match(kc, /--new-upgrade-authority <KEEP_KEY_KEYPAIR>$/);
  assert.doesNotMatch(kc, /skip-new-upgrade-authority-signer-check/);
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

// ---------------- review round 1 ----------------
const verifyCmds = (plan) => [...plan.programs.flatMap((q) => q.steps.map((s) => ({ id: s.id, cmd: s.cmd }))), ...plan.postflight.map((s) => ({ id: s.id, cmd: s.cmd }))].filter((x) => x.cmd.includes('verify-onchain.mjs'));
test('every verify-onchain command in the plan carries the real --cluster, an authority flag, and no placeholder cluster', () => {
  for (const cluster of ['mainnet-beta', 'devnet', 'localnet']) {
    const plan = planOf(rel(), { cluster });
    const cmds = verifyCmds(plan);
    assert.equal(cmds.length, 2 * 2 + 1, 'two verify steps per program + post.1');
    for (const { id, cmd } of cmds) {
      assert.match(cmd, new RegExp(` --cluster ${cluster}( |$)`), `${id}: ${cmd}`);
      assert.match(cmd, /--expect-authority(-from)? \S+/, id);
      assert.doesNotMatch(cmd, /<CLUSTER>/);
    }
    assert.ok(!JSON.stringify(plan, (k, v) => (typeof v === 'bigint' ? v.toString() : v)).includes('<CLUSTER>'));
    assert.ok(!renderMarkdown(plan).includes('<CLUSTER>'));
  }
});
test('pre-burn verify (step 4) reads BOTH RPCs, checks the deployer authority, and the burn text points at it', () => {
  const r = rel(); r.programs[0].authority = { policy: 'burn', timelockHours: null }; r.programs[1].authority = { policy: `squads:${VAULT}`, timelockHours: 72 };
  const plan = planOf(r, { final: true });
  for (const q of plan.programs) {
    const s4 = q.steps.find((s) => s.phase === 'verify-bytes');
    assert.match(s4.cmd, /--rpc <RPC_URL> --rpc2 <SECOND_RPC_URL> --cluster mainnet-beta /);
    assert.match(s4.cmd, /--expect-authority <DEPLOYER_PUBKEY>(?: --allow-zero-tail)? --retry-secs 90$/);
    assert.ok(q.steps.findIndex((s) => s === s4) < q.steps.findIndex((s) => s.phase === 'authority'));
  }
  const burn = plan.programs.find((q) => q.name === 'alpha').steps.find((s) => s.phase === 'authority');
  assert.match(burn.abort, new RegExp('step alpha\\.4 passed \\(it reads BOTH RPCs'));
  // the post-burn / post-handover check is a single-RPC read (post.1 does the 2-RPC record)
  assert.ok(!plan.programs[0].steps.find((s) => s.phase === 'verify-authority').cmd.includes('--rpc2'));
});
test('authority verify (step 6) names the deployer as the prior holder (the only authority it may retry); steps 4 and post.1 never do', () => {
  const r = rel(); r.programs[0].authority = { policy: 'burn', timelockHours: null }; r.programs[1].authority = { policy: `squads:${VAULT}`, timelockHours: 72 };
  const plan = planOf(r, { final: true });
  for (const q of plan.programs) {
    const s6 = q.steps.find((s) => s.phase === 'verify-authority');
    assert.match(s6.cmd, /--expect-authority \S+ --prior-authority <DEPLOYER_PUBKEY>(?: --allow-zero-tail)? --retry-secs 90$/, s6.cmd);
    for (const s of q.steps.filter((x) => x.phase !== 'verify-authority')) assert.ok(!s.cmd.includes('--prior-authority'), s.cmd);
  }
  assert.ok(!plan.postflight.some((s) => s.cmd.includes('--prior-authority') || s.cmd.includes('--retry-secs')));
});
test('--allow-zero-tail appears only where maxLen > len (post.1 and that program\'s verify steps), never otherwise', () => {
  const none = planOf(rel());
  for (const { id, cmd } of verifyCmds(none)) assert.ok(!cmd.includes('--allow-zero-tail'), id);
  const r = rel(); r.programs[0].maxLenFactor = 1.5; // alpha only
  const some = planOf(r);
  for (const { id, cmd } of verifyCmds(some)) {
    const want = id === 'post.1' || id.startsWith('alpha.');
    assert.equal(cmd.includes('--allow-zero-tail'), want, `${id}: ${cmd}`);
  }
  assert.match(some.postflight[0].note, /--allow-zero-tail is present because/);
  assert.doesNotMatch(none.postflight[0].note, /--allow-zero-tail is present/);
});
test('abort text of the deploy step: a re-run from the write-buffer step turns the deploy into an UPGRADE; a re-run of the deploy step alone fails harmlessly', () => {
  const a = planOf(rel()).programs[0].steps.find((s) => s.phase === 'deploy').abort;
  assert.match(a, /do NOT re-run from step beta\.1/i); assert.match(a, /UPGRADE/); assert.match(a, /Buffer account .* not found/);
  assert.doesNotMatch(a, /a second deploy to the same id fails harmlessly/);
});
test('squads: targets keep the signer-check skip (a PDA cannot sign); keep: targets do not', () => {
  const r = rel(); r.programs[0].authority = { policy: `squads:${VAULT}`, timelockHours: 72 }; r.programs[1].authority = { policy: `keep:${AUTH}`, timelockHours: null };
  const plan = planOf(r, { final: true });
  const c = (n) => plan.programs.find((q) => q.name === n).steps.find((s) => s.phase === 'authority').cmd;
  assert.match(c('alpha'), /--skip-new-upgrade-authority-signer-check/);
  assert.doesNotMatch(c('beta'), /--skip-new-upgrade-authority-signer-check/);
});
test('pre.2 checks the Core pin and says --use-built is the weaker guarantee', () => {
  const p = planOf(rel()).preflight.find((s) => s.id === 'pre.2');
  assert.match(p.cmd, /check-release\.mjs --pin-dir <PIN_DIR> && /); assert.match(p.note, /WEAKER guarantee/);
});
