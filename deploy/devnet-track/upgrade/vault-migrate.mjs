// vault-migrate.mjs grow|shrink|status VAULT_PROGRAM : resize every vault account in one transaction (needs vault_grow.so live at VAULT_PROGRAM).
// env: RPC_URL, KEY (authority keypair file; read here, never printed), WEB3 (path to @solana/web3.js)
import { createRequire } from 'node:module'; import fs from 'node:fs';
const w3 = createRequire(import.meta.url)(process.env.WEB3);
const [op, prog] = process.argv.slice(2); const pid = new w3.PublicKey(prog);
const c = new w3.Connection(process.env.RPC_URL, { commitment: 'confirmed', disableRetryOnRateLimit: false });
const list = async () => (await c.getProgramAccounts(pid, { commitment: 'confirmed' })).filter(a => a.account.data.length >= 304 && a.account.data.length <= 320 && a.account.data.subarray(0, 4).toString() === 'PVLT');
const from = op === 'shrink' ? 320 : 304, to = op === 'shrink' ? 304 : 320;
const all = await list(); const n = l => all.filter(a => a.account.data.length === l).length;
console.log(`vaults: ${all.length} (${n(304)} at 304 B, ${n(320)} at 320 B)`);
const used = all.filter(a => a.account.data.length === 320 && a.account.data.subarray(304).some(b => b)).length;
if (op === 'status') { console.log(`vaults using the new fields: ${used}`); process.exit(0); }
if (op === 'can-shrink') { console.log(used ? `STOP: ${used} vaults already use the new fields` : 'vaults can shrink'); process.exit(used ? 3 : 0); }
if (op !== 'grow' && op !== 'shrink') { console.error('grow|shrink|status'); process.exit(2); }
const todo = all.filter(a => a.account.data.length === from);
if (!todo.length) { console.log('nothing to do'); process.exit(0); }
if (op === 'shrink' && todo.some(a => a.account.data.subarray(304).some(b => b))) { console.error('STOP: a vault already uses the new fields; rolling back would lose them. Fix forward.'); process.exit(3); }
const kp = w3.Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(process.env.KEY, 'utf8'))));
const rent = await c.getMinimumBalanceForRentExemption(to); const before = new Map(todo.map(a => [a.pubkey.toBase58(), a.account.data]));
for (let i = 0; i < todo.length; i += 12) {
  const b = todo.slice(i, i + 12); const tx = new w3.Transaction().add(w3.ComputeBudgetProgram.setComputeUnitPrice({ microLamports: 1000 }));
  if (op === 'grow') for (const a of b) if (rent > a.account.lamports) tx.add(w3.SystemProgram.transfer({ fromPubkey: kp.publicKey, toPubkey: a.pubkey, lamports: rent - a.account.lamports }));
  tx.add(new w3.TransactionInstruction({ programId: pid, data: Buffer.from([op === 'shrink' ? 1 : 0]), keys: [{ pubkey: kp.publicKey, isSigner: true, isWritable: false }, ...b.map(a => ({ pubkey: a.pubkey, isSigner: false, isWritable: true }))] }));
  let ok = false;
  for (let t = 0; t < 8 && !ok; t++) { // a program is not callable in the slot it was upgraded in; the instruction is safe to repeat
    try { console.log('tx', await w3.sendAndConfirmTransaction(c, tx, [kp], { commitment: 'confirmed' })); ok = true; } catch (e) { console.log(`try ${t + 1}: ${String(e.message).split('\n')[0].slice(0, 160)}`); await new Promise(r => setTimeout(r, 1500)); }
  }
  if (!ok) process.exit(1);
}
// the transactions are confirmed; a lagging RPC node may still show the old accounts, so read again for up to 3 minutes
for (let t = 0; ; t++) {
  const after = await list(); const bad = after.filter(a => a.account.data.length !== to || (before.has(a.pubkey.toBase58()) && !a.account.data.subarray(0, 304).equals(before.get(a.pubkey.toBase58()).subarray(0, 304))));
  if (!bad.length && after.length === all.length) { console.log(`after: ${after.length} vaults, 0 wrong`); process.exit(0); }
  if (t === 60) { console.log(`after: ${after.length} vaults, ${bad.length} wrong`); process.exit(1); }
  await new Promise(r => setTimeout(r, 3000));
}
