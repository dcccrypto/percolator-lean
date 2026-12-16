/**
 * Custody findings7 (lane lean-custody-fix7, council lean-custody-r7 #1): what "exit" means for Close, as GREEN rows on the head ELF.
 * Adapted from the r7 attacker seat's rows AT1a/AT1b (seats/attacker-evidence/custody-attacker7-e2e.ts), plus the Core-alone
 * baseline AT1c and the standalone-Withdraw row AT1d. A row is "ok" when the STATED behaviour holds (the griefing rows are ok when
 * the grief works exactly as disclosed). These rows measure quote units only; the holder also pays the base fee of each griefed
 * attempt, which find8:ATK8a measures (3 griefed attempts, 15000 lamports):
 *  AT1a  an outsider's 1-unit Core Deposit before the holder's [Withdraw(capital), Close] makes Close fail 119 (nonzeroState), 4 of 4.
 *  AT1b  the retry with the exact capital lands; the holder receives its own capital plus the griefer's units (quote units;
 *        the SOL fees of the 4 failed attempts are not counted here).
 *  AT1c  Core alone: an owner's [Withdraw(capital), CloseAccount] on a plain Core portfolio fails 119 the same way; exact retry lands.
 *  AT1d  after an outsider's deposit, the holder's Withdraw on its own lands (exit is not blocked), then [Withdraw(rest), Close] lands.
 * Env: as custody-e2e.ts + CUSTODY_CLIENT (module path, default ../client/custody.js).
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, MINT_SIZE, ACCOUNT_SIZE, createAccount as createTokAccount, mintTo, getAccount,
  createInitializeMint2Instruction, createInitializeAccount3Instruction } from "@solana/spl-token";
import { deriveDexVault, initPortfolio, depositCollateral, withdrawCollateral, closeAccount } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { PORTFOLIO_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { CUSTODY_REC_SIZE, deriveCustodyPda, deriveCfgPda, Holder } from "../client/custody.js";

const RPC = process.env.SOLANA_RPC_URL!; const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const CP = new PublicKey(process.env.CUSTODY_ID!);
const CLIENT = process.env.CUSTODY_CLIENT || "../client/custody.js";
const [VAULT] = deriveDexVault(P, DEX); const V = { dex: DEX, mint: MINT, vault: VAULT };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const send = (ixs: TransactionInstruction[], s: Keypair[]) => sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...s.filter((k) => !k.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
const rent = (n: number) => conn.getMinimumBalanceForRentExemption(n);
const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
const errText = (e: any) => `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`.replace(/\s+/g, " ");
const customCode = (e: any) => { const m = /custom program error: 0x([0-9a-f]+)/i.exec(errText(e)); return m ? parseInt(m[1], 16) : null; };
const why = (e: any) => e ? `refused ${customCode(e) ?? errText(e).slice(0, 110)}` : "LANDED";
async function newAcct(owner: PublicKey, size: number) { const kp = Keypair.generate();
  return { kp, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await rent(size), space: size, programId: owner }) }; }
type Row = { id: string; ok: boolean; detail: string }; const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
async function attempt(ixs: TransactionInstruction[], s: Keypair[]) { try { await send(ixs, s); return null; } catch (e: any) { return e; } }
const capitalOf = async (pfl: PublicKey) => (await conn.getAccountInfo(pfl, "confirmed"))!.data.readBigUInt64LE(88);
const NONZERO_STATE = 119;

const [CFG] = deriveCfgPda(CP);
type Pos = { rec: PublicKey; pfl: PublicKey; nft: PublicKey; tok: PublicKey; pda: PublicKey };

async function main() {
  const C: any = await import(CLIENT);
  console.log(`custody findings7 e2e: core ${P.toBase58()} custody ${CP.toBase58()} client ${CLIENT}`);
  const alice = Keypair.generate(), griefer = Keypair.generate();
  for (const k of [alice, griefer]) await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: k.publicKey, lamports: 500_000_000 })], []);
  await send([C.initConfig(CP, { authority: funder.publicKey, percolator: P, dex: DEX })], []);
  const aliceTok = await createTokAccount(conn, funder, MINT, alice.publicKey, Keypair.generate(), { commitment: "confirmed" });
  const griefTok = await createTokAccount(conn, funder, MINT, griefer.publicKey, Keypair.generate(), { commitment: "confirmed" });
  await mintTo(conn, funder, MINT, aliceTok, funder, 1_000_000_000n, [], { commitment: "confirmed" });
  await mintTo(conn, funder, MINT, griefTok, funder, 1_000_000n, [], { commitment: "confirmed" });
  const grief = (pfl: PublicKey) => send([depositCollateral(P, V, { portfolio: pfl, depositor: griefer.publicKey, sourceToken: griefTok, amount: 1n })], [griefer]);
  const fund = (pfl: PublicKey, amount: bigint) => send([depositCollateral(P, V, { portfolio: pfl, depositor: alice.publicKey, sourceToken: aliceTok, amount })], [alice]);
  async function openPos(): Promise<Pos> {
    const rec = await newAcct(CP, CUSTODY_REC_SIZE), pfl = await newAcct(P, PORTFOLIO_SIZE), nft = Keypair.generate(), tok = Keypair.generate();
    const [pda, bump] = deriveCustodyPda(CP, rec.kp.publicKey);
    await send([rec.ix, pfl.ix,
      SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: nft.publicKey, lamports: await rent(MINT_SIZE), space: MINT_SIZE, programId: TOKEN_PROGRAM_ID }),
      createInitializeMint2Instruction(nft.publicKey, 0, pda, pda, TOKEN_PROGRAM_ID),
      SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: tok.publicKey, lamports: await rent(ACCOUNT_SIZE), space: ACCOUNT_SIZE, programId: TOKEN_PROGRAM_ID }),
      createInitializeAccount3Instruction(tok.publicKey, nft.publicKey, alice.publicKey, TOKEN_PROGRAM_ID)], [rec.kp, pfl.kp, nft, tok]);
    await send([C.open(CP, { rec: rec.kp.publicKey, opener: alice.publicKey, percolator: P, custodyPda: pda, dex: DEX, portfolio: pfl.kp.publicKey,
      nftMint: nft.publicKey, openerTok: tok.publicKey, tokenProgram: TOKEN_PROGRAM_ID, bump, cfg: CFG })], [rec.kp, alice]);
    const pos = { rec: rec.kp.publicKey, pfl: pfl.kp.publicKey, nft: nft.publicKey, tok: tok.publicKey, pda };
    await fund(pos.pfl, 100_000_000n); return pos;   // capital 100 USDC, no legs
  }
  const H = (pos: Pos): Holder => ({ rec: pos.rec, holder: alice.publicKey, holderTok: pos.tok, percolator: P, custodyPda: pos.pda });
  const wd = (pos: Pos, amt: bigint) => C.withdraw(CP, H(pos), { dex: DEX, portfolio: pos.pfl, destTok: aliceTok, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID, amount: amt, markets: [] });
  const cl = (pos: Pos) => C.close(CP, H(pos), { portfolio: pos.pfl, nftMint: pos.nft, tokenProgram: TOKEN_PROGRAM_ID });
  const recOpen = async (pos: Pos) => (await conn.getAccountInfo(pos.rec, "confirmed")) !== null;

  // ===== AT1a / AT1b: custody Close vs an outsider's 1-unit deposit (4 tries, then the exact-amount retry)
  {
    const pos = await openPos(); const a0 = await tokBal(aliceTok);
    const codes: (number | null)[] = []; let allOpen = true, tries = 0;
    for (let i = 0; i < 4; i++) {
      await grief(pos.pfl); tries++;
      const e = await attempt([wd(pos, 100_000_000n + BigInt(i)), cl(pos)], [alice]);   // the holder signed for the capital it saw
      codes.push(e ? customCode(e) : -1); allOpen = allOpen && (await recOpen(pos));
    }
    check("AT1a.close-griefed-by-outsider-1-unit-deposit", codes.every((c) => c === NONZERO_STATE) && allOpen,
      `outsider deposits 1 unit before each of the holder's [Withdraw(capital seen), Close]: codes [${codes.join(", ")}] (want ${NONZERO_STATE} x4; -1 = landed); record still open ${allOpen}`);
    const cap = await capitalOf(pos.pfl);
    const e2 = await attempt([wd(pos, cap), cl(pos)], [alice]);
    const got = (await tokBal(aliceTok)) - a0;
    check("AT1b.close-lands-with-exact-capital-holder-gets-all-units", e2 === null && !(await recOpen(pos)) && cap === 100_000_000n + BigInt(tries) && got === cap,
      `holder re-reads capital ${cap} and retries [Withdraw(${cap}), Close]: ${why(e2)}; record closed ${!(await recOpen(pos))}; holder received ${got} (own 100000000 + griefer's ${tries})`);
  }
  // ===== AT1c: Core alone (no custody): the same grief on a plain Core portfolio owned by alice
  {
    const pfl = await newAcct(P, PORTFOLIO_SIZE);
    await send([pfl.ix, initPortfolio(P, { dex: DEX, portfolio: pfl.kp.publicKey, owner: alice.publicKey })], [pfl.kp, alice]);
    await fund(pfl.kp.publicKey, 100_000_000n); const a0 = await tokBal(aliceTok);
    const cw = (amt: bigint) => withdrawCollateral(P, V, { portfolio: pfl.kp.publicKey, owner: alice.publicKey, destToken: aliceTok, amount: amt });
    const cc = closeAccount(P, { account: pfl.kp.publicKey, authority: alice.publicKey, destination: alice.publicKey });
    await grief(pfl.kp.publicKey);
    const e1 = await attempt([cw(100_000_000n), cc], [alice]);
    const open1 = (await conn.getAccountInfo(pfl.kp.publicKey, "confirmed")) !== null;
    const cap = await capitalOf(pfl.kp.publicKey);
    const e2 = await attempt([cw(cap), cc], [alice]);
    const got = (await tokBal(aliceTok)) - a0;
    check("AT1c.core-alone-same-grief-same-code", customCode(e1) === NONZERO_STATE && open1 && e2 === null && got === 100_000_001n,
      `plain Core portfolio: outsider deposits 1; owner [Withdraw 100 USDC, CloseAccount]: ${why(e1)} (account still open ${open1}); exact retry [Withdraw(${cap}), CloseAccount]: ${why(e2)}; owner received ${got}`);
  }
  // ===== AT1d: Withdraw on its own still lands after an outsider's deposit; then [Withdraw(rest), Close] lands
  {
    const pos = await openPos(); const a0 = await tokBal(aliceTok);
    await grief(pos.pfl);
    const ew = await attempt([wd(pos, 100_000_000n)], [alice]);
    const rest = await capitalOf(pos.pfl);
    const ec = await attempt([wd(pos, rest), cl(pos)], [alice]);
    const got = (await tokBal(aliceTok)) - a0;
    check("AT1d.withdraw-alone-lands-after-outsider-deposit", ew === null && rest === 1n && ec === null && !(await recOpen(pos)) && got === 100_000_001n,
      `outsider deposits 1; holder Withdraw(100 USDC) alone: ${why(ew)}; capital left ${rest}; [Withdraw(${rest}), Close]: ${why(ec)}; holder received ${got}`);
  }
  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ client: CLIENT, custody: CP.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nCUSTODY FINDINGS7 E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nCUSTODY FINDINGS7 E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
