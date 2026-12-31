// chain.mjs OP ARGS : every chain read and every loader transaction of put.sh, over plain HTTP (no websocket). From update1-devnet-1231/kit; new here: deploy, simdeploy, asks.
//   elf ID OUT              bytes of a program or buffer -> OUT; prints "deploySlot capacity authority"
//   deploy BUFFER SIZE      the first deploy at the address of PKEY (keypair file) out of the buffer, room for SIZE bytes, upgrade key = KEY. One transaction: all of it or nothing
//   simdeploy BUFFER SIZE   what the loader would say to that, signed by nobody and sent nowhere (env AUTH, PROGRAM)
//   asks PROGRAM            does the program at that address run? An empty call, simulated only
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
const send = async (ixs, what, more = []) => { for (let t = 0; t < 6; t++) {
  const b = await ask('getLatestBlockhash', () => [{ commitment: 'confirmed' }], v => v.value?.blockhash); must();
  const tx = new w3.Transaction({ blockhash: b.value.blockhash, lastValidBlockHeight: b.value.lastValidBlockHeight, feePayer: signer().publicKey }).add(w3.ComputeBudgetProgram.setComputeUnitPrice({ microLamports: 1000 }), ...ixs); tx.sign(signer(), ...more);
  const bs58 = createRequire(process.env.WEB3 + '/package.json')('bs58'); const p = { what, sig: (bs58.default ?? bs58).encode(tx.signature), last: b.value.lastValidBlockHeight };
  note(p.sig, p); if (!mine()) { drop(p.sig); must(); } const r = await settle(p, tx.serialize().toString('base64')); if (r.landed) { console.log(`tx ${what} ${r.sig}${r.err ? ' failed: ' + JSON.stringify(r.err) : ''}`); return r.err; } console.log(`tx ${what}: did not land, sending a new one`); }
  end(7, `${what}: did not land`); };
if (!WORK || !RPC_URL) end(2, 'WORK and RPC_URL'); for (const f of fs.readdirSync(PEND)) { let p; try { p = JSON.parse(fs.readFileSync(`${PEND}/${f}`, 'utf8')); } catch (e) { if (e.code === 'ENOENT') continue; throw e; } await settle(p); } if (op === 'settle') process.exit(0);
if (op === 'elf') { let a = await read('getAccountInfo', a1); if (!a) end(8, `no account ${a1}`); let d = bytes(a);
  if (a.owner === LOADER.toBase58() && d.readUInt32LE(0) === 2) { a = await read('getAccountInfo', new w3.PublicKey(d.subarray(4, 36)).toBase58()); if (!a) end(8, `program ${a1} is closed`); d = bytes(a); }
  const kind = d.length >= 37 && a.owner === LOADER.toBase58() ? d.readUInt32LE(0) : -1; if (kind !== 1 && kind !== 3) end(8, `${a1} is not a program or buffer`); const o = kind === 3 ? 12 : 4;
  put(a2, d.subarray(kind === 3 ? 45 : 37)); end(0, `${kind === 3 ? d.readBigUInt64LE(4) : 0} ${d.length - (kind === 3 ? 45 : 37)} ${d[o] ? new w3.PublicKey(d.subarray(o + 1, o + 33)).toBase58() : 'none'}`); }
// The address may hold some SOL already (anybody can send it some once it is public), and then CreateAccount is refused; topping up, Allocate and Assign do the same and work in both cases
const m = (pubkey, isWritable, isSigner = false) => ({ pubkey, isWritable, isSigner });
const first = async (me, prog, buf, size) => { const have = await read('getAccountInfo', prog.toBase58()); if (have && have.owner !== w3.SystemProgram.programId.toBase58()) end(9, `${prog.toBase58()} is taken: owner ${have.owner}`);
  const rent = await ask('getMinimumBalanceForRentExemption', () => [36], (v) => Number.isInteger(v)), miss = rent - (have?.lamports ?? 0), [data] = w3.PublicKey.findProgramAddressSync([prog.toBuffer()], LOADER), d = Buffer.alloc(12); d.writeUInt32LE(2, 0); d.writeBigUInt64LE(BigInt(size), 4);
  return [...(miss > 0 ? [w3.SystemProgram.transfer({ fromPubkey: me, toPubkey: prog, lamports: miss })] : []), w3.SystemProgram.allocate({ accountPubkey: prog, space: 36 }), w3.SystemProgram.assign({ accountPubkey: prog, programId: LOADER }),
    new w3.TransactionInstruction({ programId: LOADER, data: d, keys: [m(me, true, true), m(data, true), m(prog, true), m(key(buf), true), m(w3.SYSVAR_RENT_PUBKEY, false), m(w3.SYSVAR_CLOCK_PUBKEY, false), m(w3.SystemProgram.programId, false), m(me, false, true)] })]; };
const simulate = async (me, ixs) => { const tx = new w3.Transaction({ recentBlockhash: '11111111111111111111111111111111', feePayer: me }).add(...ixs);
  return (await ask('simulateTransaction', () => [tx.serialize({ requireAllSignatures: false, verifySignatures: false }).toString('base64'), { encoding: 'base64', sigVerify: false, replaceRecentBlockhash: true, commitment: 'confirmed', minContextSlot: floor() }], (x) => !!x?.value)).value; };
if (op === 'deploy') { const pk = w3.Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(process.env.PKEY, 'utf8')))); if (pk.publicKey.toBase58() !== process.env.PROGRAM) end(2, 'PKEY is not the key of PROGRAM');
  const err = await send(await first(signer().publicKey, pk.publicKey, a1, a2), 'deploy', [pk]); end(err ? 1 : 0, err ? `refused: ${JSON.stringify(err)}` : 'deployed'); }
if (op === 'simdeploy') { const v = await simulate(key(process.env.AUTH), await first(key(process.env.AUTH), key(process.env.PROGRAM), a1, a2)); end(v.err ? 1 : 0, v.err ? `refused: ${JSON.stringify(v.err)} ${(v.logs ?? []).slice(-2).join(' | ')}` : 'the loader takes it'); }
if (op === 'asks') { const v = await simulate(key(process.env.AUTH), [new w3.TransactionInstruction({ programId: key(a1), data: Buffer.alloc(0), keys: [] })]), ran = (v.logs ?? []).some((l) => l.startsWith(`Program ${a1} consumed`)); end(ran ? 0 : 1, `${ran ? 'it runs' : 'it does not run'}: an empty call answers ${JSON.stringify(v.err)}`); }
end(2, `unknown op ${op}`);
