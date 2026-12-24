// chain.mjs OP ARGS : every chain read and every transaction of upgrade.sh, over plain HTTP (no websocket).
//   elf ID OUT              ELF bytes of a program or buffer -> OUT; prints "deploySlot capacity authority"
//   upgrade PROGRAM BUFFER  put the buffer in at the program
//   status | expect 304|320 | can-shrink | armed MATCHER | grow | shrink     (env VID = vault program): the vault accounts
//   settle                  finish what a stopped run left open
// Exit: 9 the account is there but is no program or buffer | 0 ok | 1 the chain says no (another size) | 3 refused: new vault fields in use | 4 one of our vaults is missing | 5 an AMM exit runs on one of our vaults
//       6 no fresh answer | 7 a transaction keeps failing or its fate is unknown | 8 no such account | 2 usage
// Fresh: each landed transaction of ours puts its slot into WORK/floor.d, and no answer from before the highest one is ever used. A transaction is
// written to WORK/pending.d before it is sent; the next call first finds out whether it landed, or waits until it no longer can.
// One step at a time: RUN is the running step's mark in WORK/lock/pid. It is looked at after a transaction is written down and before every send. So a
// process that a stopped step left behind either sees the mark of the next step and sends nothing, or the next step sees its transaction and waits for it.
// env: RPC_URL WORK KEY (keypair file; read here, never printed) WEB3 (path to @solana/web3.js) VAULTS (our vaults, default vaults.txt)
//      LEAVE_USED=yes : a rollback may leave vaults behind that are not ours and already use the new fields. READ_WAIT: seconds to wait for a fresh answer (300)
import { createRequire } from 'node:module'; import fs from 'node:fs';
const w3 = createRequire(import.meta.url)(process.env.WEB3); const [op, a1, a2] = process.argv.slice(2); const { RPC_URL, WORK } = process.env;
const LOADER = new w3.PublicKey('BPFLoaderUpgradeab1e11111111111111111111111'); const key = s => new w3.PublicKey(s); const nap = ms => new Promise(r => setTimeout(r, ms));
const end = (code, msg) => { console.log(msg); process.exit(code); }; const WAIT = Number(process.env.READ_WAIT || 300) * 1000; const RUN = process.env.RUN;
const mine = () => { try { if (!RUN || fs.readFileSync(`${WORK}/lock/pid`, 'utf8').trim() !== RUN) return false; process.kill(Number(RUN.split(' ')[0]), 0); return true; } catch { return false; } };
const must = () => { if (!mine()) end(7, 'the step that started this was stopped, or another one has started: nothing more is sent'); };
const FLOOR = `${WORK}/floor.d`, PEND = `${WORK}/pending.d`; if (WORK) for (const d of [FLOOR, PEND, `${WORK}/tmp`]) fs.mkdirSync(d, { recursive: true });
// one file per slot and per signature: two processes can neither lower the floor nor lose each other's transaction
const floor = () => Math.max(0, ...fs.readdirSync(FLOOR).map(Number)); const raise = s => fs.writeFileSync(`${FLOOR}/${s}`, '');
const put = (f, s) => { const t = `${WORK}/tmp/w-${process.pid}`; fs.writeFileSync(t, s); fs.renameSync(t, f); }; const note = (sig, o) => put(`${PEND}/${sig}`, JSON.stringify(o)); const drop = sig => fs.rmSync(`${PEND}/${sig}`, { force: true });
const call = async (method, params) => { const r = await fetch(RPC_URL, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params }), signal: AbortSignal.timeout(45000) });
  const j = await r.json(); if (j.error || j.result === undefined) throw new Error(JSON.stringify(j.error ?? j).slice(0, 120)); return j.result; };
const ask = async (method, params, good = () => true) => { const t0 = Date.now(); let why = '';
  for (;;) { try { const v = await call(method, params()); if (good(v)) return v; why = 'the answer is older than our last transaction'; } catch (e) { why = String(e.message); }
    if (Date.now() - t0 > WAIT) end(6, `no fresh answer from the RPC (${method}: ${why})`); await nap(2000); } };
// account data, never from before the floor
const read = async (method, id) => (await ask(method, () => [id, { commitment: 'confirmed', encoding: 'base64', withContext: true, minContextSlot: floor() }], v => v?.context?.slot >= floor() && v.value !== undefined)).value;
const bytes = a => Buffer.from(a.data[0], 'base64'); const epoch = () => ask('getEpochInfo', () => [{ commitment: 'confirmed' }], v => v.absoluteSlot > 0);
// has the transaction landed? waits until that is certain. resend: it is our own, send it again until then
const settle = async (p, resend) => {
  for (let n = 0; ; n++) {
    if (!resend && !fs.existsSync(`${PEND}/${p.sig}`)) return null;   // the process that wrote it down has finished with it
    if (resend && n % 4 === 0) { must(); await call('sendTransaction', [resend, { encoding: 'base64', skipPreflight: true, maxRetries: 0 }]).catch(() => {}); }
    const st = async () => (await call('getSignatureStatuses', [[p.sig]]).catch(() => null))?.value?.[0];
    const s = await st(); if (s && ['confirmed', 'finalized'].includes(s.confirmationStatus)) { raise(s.slot); drop(p.sig); return { landed: true, err: s.err, sig: p.sig }; }
    // past its last block it cannot land any more. If it did land and this node does not know yet, every later read is from after that slot and shows it
    if (n % 6 === 5) { const e = await epoch(); if (e.blockHeight > p.last) { raise(e.absoluteSlot); const s2 = await st(); if (!(s2 && s2.confirmationStatus === 'processed')) { drop(p.sig); return { landed: !!s2, err: s2?.err ?? null, sig: p.sig }; } } }
    await nap(1500); } };
let kp; const signer = () => (kp ??= w3.Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(process.env.KEY, 'utf8')))));
// sends until it landed; an error on chain is returned, not hidden
const send = async (ixs, what) => { for (let t = 0; t < 6; t++) {
  const b = await ask('getLatestBlockhash', () => [{ commitment: 'confirmed' }], v => v.value?.blockhash); must();
  const tx = new w3.Transaction({ blockhash: b.value.blockhash, lastValidBlockHeight: b.value.lastValidBlockHeight, feePayer: signer().publicKey }).add(w3.ComputeBudgetProgram.setComputeUnitPrice({ microLamports: 1000 }), ...ixs); tx.sign(signer());
  const bs58 = createRequire(process.env.WEB3 + '/package.json')('bs58'); const p = { what, sig: (bs58.default ?? bs58).encode(tx.signature), last: b.value.lastValidBlockHeight };
  note(p.sig, p); if (!mine()) { drop(p.sig); must(); } const r = await settle(p, tx.serialize().toString('base64')); if (r.landed) { console.log(`tx ${what} ${r.sig}${r.err ? ' failed: ' + JSON.stringify(r.err) : ''}`); return r.err; } console.log(`tx ${what}: did not land, sending a new one`); }
  end(7, `${what}: did not land`); };
if (!WORK || !RPC_URL) end(2, 'WORK and RPC_URL'); for (const f of fs.readdirSync(PEND)) { let p; try { p = JSON.parse(fs.readFileSync(`${PEND}/${f}`, 'utf8')); } catch (e) { if (e.code === 'ENOENT') continue; throw e; } await settle(p); } if (op === 'settle') process.exit(0);
if (op === 'elf') { let a = await read('getAccountInfo', a1); if (!a) end(8, `no account ${a1}`); let d = bytes(a);
  if (a.owner === LOADER.toBase58() && d.length >= 36 && d.readUInt32LE(0) === 2) { a = await read('getAccountInfo', new w3.PublicKey(d.subarray(4, 36)).toBase58()); if (!a) end(8, `program ${a1} is closed`); d = bytes(a); }
  const kind = d.length >= 37 && a.owner === LOADER.toBase58() ? d.readUInt32LE(0) : -1; if (kind !== 1 && kind !== 3) end(9, `${a1} is not a program or buffer`); const o = kind === 3 ? 12 : 4;
  put(a2, d.subarray(kind === 3 ? 45 : 37)); end(0, `${kind === 3 ? d.readBigUInt64LE(4) : 0} ${d.length - (kind === 3 ? 45 : 37)} ${d[o] ? new w3.PublicKey(d.subarray(o + 1, o + 33)).toBase58() : 'none'}`); }
if (op === 'upgrade') { const [data] = w3.PublicKey.findProgramAddressSync([key(a1).toBuffer()], LOADER); const m = (pubkey, isWritable, isSigner = false) => ({ pubkey, isWritable, isSigner }); let err;
  for (let t = 0; t < 6; t++) { // refused in the slot of the last deploy or extension: the instruction is safe to repeat, the buffer is gone once it worked
    err = await send([new w3.TransactionInstruction({ programId: LOADER, data: Buffer.from([3, 0, 0, 0]), keys: [m(data, true), m(key(a1), true), m(key(a2), true), m(signer().publicKey, true), m(w3.SYSVAR_RENT_PUBKEY, false), m(w3.SYSVAR_CLOCK_PUBKEY, false), m(signer().publicKey, false, true)] })], 'upgrade');
    if (!err) process.exit(0); await nap(1500); } end(7, `upgrade keeps failing: ${JSON.stringify(err)}`); }
// makes a program's account longer. The loader has two instructions for it, and which one a cluster takes depends on a feature (off on devnet on 23 Dec 2026): the old one (6) first, then the new one (9, signed by the authority)
if (op === 'extend') { const [data] = w3.PublicKey.findProgramAddressSync([key(a1).toBuffer()], LOADER), m = (pubkey, isWritable, isSigner = false) => ({ pubkey, isWritable, isSigner }), me = signer().publicKey, sys = m(w3.SystemProgram.programId, false); let err;
  const more = Buffer.alloc(8); more.writeUInt32LE(Number(a2), 4); const len = async () => { const a = await read('getAccountInfo', data.toBase58()); if (!a) end(8, `no program ${a1}`); return bytes(a).length; }, before = await len();
  for (let t = 0; t < 6; t++) { const d = Buffer.from(more), chk = t % 2 === 1; d.writeUInt32LE(chk ? 9 : 6, 0);
    err = await send([new w3.TransactionInstruction({ programId: LOADER, data: d, keys: chk ? [m(data, true), m(key(a1), true), m(me, false, true), sys, m(me, true, true)] : [m(data, true), m(key(a1), true), sys, m(me, true, true)] })], 'extend');
    if (!err || (await len()) > before) process.exit(0); await nap(1500); } end(7, `extend keeps failing: ${JSON.stringify(err)}`); }
// ---- vault accounts
const VID = process.env.VID; if (!VID) end(2, 'unknown op, or VID is not set');
const list = async () => (await read('getProgramAccounts', VID)).map(x => ({ id: x.pubkey, lamports: x.account.lamports, d: bytes(x.account) })).filter(v => v.d.length >= 304 && v.d.length <= 320 && v.d.subarray(0, 4).toString() === 'PVLT');
const pins = fs.readFileSync(process.env.VAULTS || new URL('vaults.txt', import.meta.url), 'utf8').split('\n').filter(Boolean); const isPin = v => pins.includes(v.id);
const see = async () => { const l = await list(); const gone = pins.filter(p => !l.some(v => v.id === p)); if (!pins.length || gone.length) end(4, `STOP: the RPC does not show ${gone.length} of our ${pins.length} vaults`); return l; };
const uses = v => v.d.length === 320 && v.d.subarray(304).some(b => b); const left = v => process.env.LEAVE_USED === 'yes' && uses(v) && !isPin(v);
const all = await see(); console.log(`vaults: ${all.length} (${all.filter(v => v.d.length === 304).length} at 304 B, ${all.filter(v => v.d.length === 320).length} at 320 B)`);
const busy = l => l.filter(v => uses(v) && !left(v)); const used = l => `STOP: ${busy(l).length} vaults already use the new fields (${busy(l).filter(isPin).length} of ours)`;
if (op === 'status') end(0, `vaults using the new fields: ${all.filter(uses).length}`);
if (op === 'expect') { if (!['304', '320'].includes(a1)) end(2, 'expect 304|320'); const bad = all.filter(v => v.d.length !== Number(a1) && !left(v)); end(bad.length ? 1 : 0, bad.length ? `STOP: ${bad.length} vaults are not ${a1} B` : `all vaults are ${a1} B`); }
if (op === 'can-shrink') end(busy(all).length ? 3 : 0, busy(all).length ? `${used(all)}. If none is ours, LEAVE_USED=yes goes back without them; they stay unusable on the old program` : 'vaults can shrink');
if (op === 'armed') { // two ways, because an RPC that leaves accounts out of a program scan must not hide an exit of ours: the scan, and for our vaults vault -> portfolio -> matcher context, read one by one
  const many = async ids => { const r = await read('getMultipleAccounts', ids); if (r.length !== ids.length) end(6, 'the RPC did not answer for every account'); return r; }, k32 = (d, o) => new w3.PublicKey(d.subarray(o, o + 32)).toBase58();
  const mine_ = all.filter(isPin), pf = await many(mine_.map(v => k32(v.d, 72))), mc = pf.map((a, i) => { const d = a && bytes(a); if (!d || a.owner !== k32(mine_[i].d, 8) || d.length < 144 || d.subarray(0, 4).toString() !== 'PFLO') end(4, `STOP: the RPC does not show the portfolio of our vault ${mine_[i].id}`); return d.subarray(112, 144).some(b => b) ? k32(d, 112) : null; });
  const ids = [...new Set(mc.filter(Boolean))], got = ids.length ? await many(ids) : [], runs = new Set(ids.filter((id, i) => { const d = got[i] && bytes(got[i]); if (!d || got[i].owner !== a1 || d.length < 336 || d.subarray(0, 4).toString() !== 'MRET') end(4, `STOP: the RPC does not show the matcher context ${id} of one of our vaults`); return d.readBigUInt64LE(320) !== 0n; }));
  const direct = new Set(mine_.filter((v, i) => runs.has(mc[i])).map(v => v.id));
  // the matcher context of a vault names the vault's portfolio at byte 80 (only the portfolio's owner can request an exit in it); exitRequestSlot is at byte 320 in both versions
  const ctx = (await read('getProgramAccounts', a1)).map(x => bytes(x.account)).filter(d => d.length >= 336 && d.subarray(0, 4).toString() === 'MRET' && d.readBigUInt64LE(320) !== 0n);
  const hit = all.filter(v => direct.has(v.id) || ctx.some(d => d.subarray(80, 112).equals(v.d.subarray(72, 104)))), ours = hit.filter(isPin), old = ours.filter(v => !uses(v)).length; // the old program leaves the new fields empty: judged vault by vault
  end(old ? 5 : ours.length ? 3 : 0, `AMM exits running: ${ours.length} of our vaults (${old} started on the old program), ${hit.length - ours.length} others`); }
if (op !== 'grow' && op !== 'shrink') end(2, `unknown op ${op}`);
const shrink = op === 'shrink', to = shrink ? 304 : 320; if (shrink && busy(all).length) end(3, used(all));
const todo = all.filter(v => v.d.length !== to && !left(v)); if (!todo.length) end(0, 'nothing to do');
const rent = await ask('getMinimumBalanceForRentExemption', () => [to], v => v > 0);
for (let i = 0; i < todo.length; i += 12) { const b = todo.slice(i, i + 12), ixs = [];
  if (!shrink) for (const v of b) if (rent > v.lamports) ixs.push(w3.SystemProgram.transfer({ fromPubkey: signer().publicKey, toPubkey: key(v.id), lamports: rent - v.lamports }));
  ixs.push(new w3.TransactionInstruction({ programId: key(VID), data: Buffer.from([shrink ? 1 : 0]), keys: [{ pubkey: signer().publicKey, isSigner: true, isWritable: false }, ...b.map(v => ({ pubkey: key(v.id), isSigner: false, isWritable: true }))] }));
  let err = 1; for (let t = 0; t < 8 && err; t++) { err = await send(ixs, op); if (err?.InstructionError?.[1]?.Custom === 4) end(3, 'STOP: refused on chain, a vault uses the new fields'); if (err) await nap(1500); } // not callable in the slot it was deployed in; safe to repeat
  if (err) end(7, `${op} keeps failing: ${JSON.stringify(err)}`); }
const after = await see(); const old = new Map(all.map(v => [v.id, v.d])); const bad = after.filter(v => (v.d.length !== to && !left(v)) || (old.has(v.id) && !v.d.subarray(0, 304).equals(old.get(v.id).subarray(0, 304))));
end(bad.length ? 1 : 0, `after: ${after.length} vaults, ${bad.length} wrong`);
