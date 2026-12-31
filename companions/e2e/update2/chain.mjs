// chain.mjs OP ARGS : every chain read and every loader transaction of update1.sh, over plain HTTP (no websocket). From the upgrade kit of 23 Dec, without its vault part.
//   elf ID OUT              bytes of a program or buffer -> OUT; prints "deploySlot capacity authority"
//   upgrade PROGRAM BUFFER  put the buffer in at the program        extend PROGRAM BYTES    make its account longer
//   sim PROGRAM BUFFER      what the loader would say to that upgrade, signed by nobody and sent nowhere (env AUTH)
//   settle                  finish what a stopped run left open
// Exit: 0 ok | 1 the loader would refuse | 6 no fresh answer | 7 a transaction keeps failing or its fate is unknown | 8 no such account | 2 usage
// Fresh: each landed transaction of ours puts its slot into WORK/floor.d, and no answer from before the highest one is ever used. A transaction is
// written to WORK/pending.d before it is sent; the next call first finds out whether it landed, or waits until it no longer can.
// One step at a time: RUN is the running step's mark in WORK/lock/pid, looked at after a transaction is written down and before every send. So what a
// stopped step left behind either sees the mark of the next step and sends nothing, or the next step sees its transaction and waits for it.
// env: RPC_URL WORK KEY (keypair file; read here, never printed) WEB3 (path to @solana/web3.js) READ_WAIT: seconds to wait for a fresh answer (300)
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
  if (a.owner === LOADER.toBase58() && d.readUInt32LE(0) === 2) { a = await read('getAccountInfo', new w3.PublicKey(d.subarray(4, 36)).toBase58()); if (!a) end(8, `program ${a1} is closed`); d = bytes(a); }
  const kind = d.length >= 37 && a.owner === LOADER.toBase58() ? d.readUInt32LE(0) : -1; if (kind !== 1 && kind !== 3) end(8, `${a1} is not a program or buffer`); const o = kind === 3 ? 12 : 4;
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
// the same upgrade, asked only: no signature, nothing sent. A program has to be in already for that long, so the slot rule is not what answers
if (op === 'sim') { const [data] = w3.PublicKey.findProgramAddressSync([key(a1).toBuffer()], LOADER), me = key(process.env.AUTH), m = (pubkey, isWritable, isSigner = false) => ({ pubkey, isWritable, isSigner });
  const tx = new w3.Transaction({ recentBlockhash: '11111111111111111111111111111111', feePayer: me }).add(new w3.TransactionInstruction({ programId: LOADER, data: Buffer.from([3, 0, 0, 0]), keys: [m(data, true), m(key(a1), true), m(key(a2), true), m(me, true), m(w3.SYSVAR_RENT_PUBKEY, false), m(w3.SYSVAR_CLOCK_PUBKEY, false), m(me, false, true)] }));
  const v = (await ask('simulateTransaction', () => [tx.serialize({ requireAllSignatures: false, verifySignatures: false }).toString('base64'), { encoding: 'base64', sigVerify: false, replaceRecentBlockhash: true, commitment: 'confirmed', minContextSlot: floor() }], (x) => !!x?.value)).value;
  end(v.err ? 1 : 0, v.err ? `refused: ${JSON.stringify(v.err)} ${(v.logs ?? []).slice(-2).join(' | ')}` : 'the loader takes it'); }
end(2, `unknown op ${op}`);
