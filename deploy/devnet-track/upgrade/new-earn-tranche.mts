// new-earn-tranche.mts : after the cutover, make one Earn tranche that takes deposits: a vault without a withdraw delay and a tranche on it.
// The tranches from before the upgrade sit on vaults with a delay; the new EarnTranche keeps their exits open and refuses deposits (1116).
// Run: node new-earn-tranche.mjs (one file with everything in it; source new-earn-tranche.mts, made by bin/bundle-tranche.sh)     env: RPC_URL KEY MANIFEST (stack manifest) CLUSTER=devnet|local
// Optional: DELAY (slots from a withdrawal request to the payout, 750 = 5 min), LAUNCH_EVERY 750 and LAUNCH_WINDOW 600 (deposits are taken in the first 600 slots of every 750, the rest is free for withdrawals), SENIOR_BPS 3000, JUNIOR_MIN_BPS 1000
// EXIT_WINDOW 750 is only checked by the program (1 to DELAY): these tranches have no batches
// Never on mainnet (genesis check). Plain HTTP. A failed run leaves at most some empty accounts; run it again.
import fs from 'node:fs'; import { ComputeBudgetProgram, Keypair, PublicKey, SystemProgram, Transaction, type TransactionInstruction } from '@solana/web3.js';
import { MINT_SIZE, TOKEN_PROGRAM_ID, createAssociatedTokenAccountIdempotentInstruction, createInitializeAccount3Instruction, createInitializeMintInstruction, getAssociatedTokenAddressSync } from '@solana/spl-token';
// two clients, put in by bin/bundle-tranche.sh: the keeper's Lean library and the add-on's own client
import * as lib from 'lean-lib'; import * as t from 'tranche-client';
const E = process.env, URL_ = E.RPC_URL!, n = (k: string, d: number) => BigInt(E[k] ?? d);
const rpc = async (method: string, params: unknown[] = []): Promise<any> => { for (let i = 0; ; i++) { try { const r: any = await (await fetch(URL_, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params }) })).json();
  if (r.error) throw new Error(JSON.stringify(r.error).slice(0, 300)); return r.result; } catch (e) { if (i >= 8 || method === 'sendTransaction') throw e; await new Promise((r) => setTimeout(r, 2000)); } } };
const g = await rpc('getGenesisHash'), DEV = 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG', MAIN = '5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d';
if (g === MAIN || (E.CLUSTER !== 'local' && g !== DEV) || (E.CLUSTER === 'local' && !URL_.startsWith('http://127.0.0.1:'))) throw new Error(`wrong cluster ${g}`);
const m = JSON.parse(fs.readFileSync(E.MANIFEST!, 'utf8')), id = (k: string) => new PublicKey(m.programs[k].id), kp = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(E.KEY!, 'utf8'))));
const P = id('percolator'), PV = id('percolator_vault'), TP = id('earn_tranche'), MATCH = id('oracle_amm_matcher'), DEX = new PublicKey(m.dex), MINT = new PublicKey(m.mint?.address ?? m.mint);
const rent = async (s: number): Promise<number> => rpc('getMinimumBalanceForRentExemption', [s]);
const acct = async (k: PublicKey) => { const v = (await rpc('getAccountInfo', [k.toBase58(), { encoding: 'base64', commitment: 'confirmed' }])).value; return v ? Buffer.from(v.data[0], 'base64') : null; };
async function send(name: string, ixs: TransactionInstruction[], signers: Keypair[]) {
  const b = await rpc('getLatestBlockhash', [{ commitment: 'confirmed' }]), tx = new Transaction({ blockhash: b.value.blockhash, lastValidBlockHeight: b.value.lastValidBlockHeight, feePayer: kp.publicKey }).add(ComputeBudgetProgram.setComputeUnitLimit({ units: 600_000 }), ...ixs);
  tx.sign(kp, ...signers); const raw = tx.serialize().toString('base64'), sig = await rpc('sendTransaction', [raw, { encoding: 'base64', preflightCommitment: 'confirmed' }]);
  for (let i = 0; i < 60; i++) { await new Promise((r) => setTimeout(r, 1500)); const s = (await rpc('getSignatureStatuses', [[sig]])).value[0]; if (s?.err) throw new Error(`${name}: ${JSON.stringify(s.err)}`); if (['confirmed', 'finalized'].includes(s?.confirmationStatus)) { console.log(`ok ${name} ${sig}`); return; } if (i % 5 === 4) await rpc('sendTransaction', [raw, { encoding: 'base64', skipPreflight: true }]).catch(() => {}); }
  throw new Error(`${name}: not confirmed (${sig})`);
}
const mk = (k: Keypair, space: number, lamports: number, programId: PublicKey) => SystemProgram.createAccount({ fromPubkey: kp.publicKey, newAccountPubkey: k.publicKey, lamports, space, programId });
// the vault program must be the new one: only it makes 320-byte vaults
const vault = Keypair.generate(), pfl = Keypair.generate(), fee = Keypair.generate(), size = lib.PV_VAULT_SIZE_V2, [auth] = lib.deriveVaultAuthority(PV, vault.publicKey), ids = (E.MARKET_IDS ?? '1,2').split(',').map(BigInt);
await send('vault', [mk(vault, size, await rent(size), PV), mk(pfl, lib.PV_PORTFOLIO_SIZE, await rent(lib.PV_PORTFOLIO_SIZE), P), mk(fee, 165, await rent(165), TOKEN_PROGRAM_ID), createInitializeAccount3Instruction(fee.publicKey, MINT, auth),
  lib.pvInitVault(PV, { vault: vault.publicKey, payer: kp.publicKey, dex: DEX, vaultPortfolio: pfl.publicKey, vaultFeeTok: fee.publicKey, percolatorProgram: P, matcherProgram: MATCH, lockupSlots: 0n, depositCap: 0n, minDeposit: 1_000_000n, allowedMarketIds: ids, withdrawDelaySlots: 0n })], [vault, pfl, fee]);
const cfg = Keypair.generate(), receipt = Keypair.generate(), s = Keypair.generate(), j = Keypair.generate(), [pda, bump] = t.deriveTranchePda(TP, cfg.publicKey), cash = getAssociatedTokenAddressSync(MINT, pda, true), r = await rent(MINT_SIZE);
await send('share mints', [mk(s, MINT_SIZE, r, TOKEN_PROGRAM_ID), createInitializeMintInstruction(s.publicKey, 6, pda, null), mk(j, MINT_SIZE, r, TOKEN_PROGRAM_ID), createInitializeMintInstruction(j.publicKey, 6, pda, null), createAssociatedTokenAccountIdempotentInstruction(kp.publicKey, cash, pda, MINT)], [s, j]);
await send('tranche', [mk(cfg, t.TRANCHE_CFG_SIZE, await rent(t.TRANCHE_CFG_SIZE), TP), mk(receipt, lib.PV_RECEIPT_SIZE, await rent(lib.PV_RECEIPT_SIZE), PV),
  t.initTranche(TP, { cfg: cfg.publicKey, percolator: P, dex: DEX, quoteMint: MINT, pvProgram: PV, pvVault: vault.publicKey, pvReceipt: receipt.publicKey, seniorMint: s.publicKey, juniorMint: j.publicKey, pda, pvPortfolio: pfl.publicKey, bump,
    seniorTargetBps: n('SENIOR_BPS', 3000), juniorMinBps: n('JUNIOR_MIN_BPS', 1000), withdrawDelay: n('DELAY', 750), exitWindow: n('EXIT_WINDOW', 750), launchEvery: n('LAUNCH_EVERY', 750), launchWindow: n('LAUNCH_WINDOW', 600), cashTok: cash })], [cfg, receipt]);
const c = t.parseCfg((await acct(cfg.publicKey))!), v = lib.parsePvVault((await acct(vault.publicKey))!); if (v.withdrawDelaySlots !== 0n) throw new Error('the vault has a delay');
console.log(JSON.stringify({ tranche: cfg.publicKey.toBase58(), vault: vault.publicKey.toBase58(), seniorMint: s.publicKey.toBase58(), juniorMint: j.publicKey.toBase58(), withdrawDelay: String(c.withdrawDelay ?? ''), exitWindow: String(c.exitWindow ?? '') }));
// the first deposit into a vault receipt needs the receipt's own signature: make it here (a junior deposit), or no user could ever start
for (;;) { const at = BigInt(await rpc('getSlot', [{ commitment: 'confirmed' }])) % c.launchEvery; if (at + 20n < c.launchWindow) break; console.log(`deposits open again in ${c.launchEvery - at} slots`); await new Promise((ok) => setTimeout(ok, 5000)); } // outside: 1100
const usdc = getAssociatedTokenAddressSync(MINT, kp.publicKey), amount = n('SEED', 2_000_000), jt = getAssociatedTokenAddressSync(j.publicKey, kp.publicKey);
await send('first deposit (junior)', [createAssociatedTokenAccountIdempotentInstruction(kp.publicKey, jt, kp.publicKey, j.publicKey), ...t.deposit(TP, { cfg: cfg.publicKey, user: kp.publicKey, userTok: usdc, shareMint: j.publicKey, userShareTok: jt, pvProgram: PV, pda, cls: t.Class.junior, amount,
  pvIx: lib.pvDeposit(PV, { dex: DEX, mint: MINT, vault: lib.deriveDexVault(P, DEX)[0] }, { vault: vault.publicKey, receipt: receipt.publicKey, owner: pda, vaultPortfolio: pfl.publicKey, percolatorProgram: P, openLegMarkets: [], sourceToken: usdc, amount, receiptSigner: true }) })], [receipt]);
