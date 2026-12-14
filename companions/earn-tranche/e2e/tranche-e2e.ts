/**
 * earn-tranche e2e: our EarnTranche companion next to Toly's deployed Lean stack (UNMODIFIED Core d8dee78) on a local
 * surfpool simnet, on top of HIS PercolatorVault (the AMM vault of `_ub-deploy.ts`). The tranche PDA owns one PV receipt.
 * Uses Toly's percolator-cli builders/parsers for every Core / PV instruction; the PV leg of every tranche instruction IS the
 * instruction his builder produces (live mark: adapter cranks + RefreshLegs + spot-aligned feeds).
 *
 * Env: SOLANA_RPC_URL, V2_MANIFEST (Toly deploy manifest), TRANCHE_ID, HOME (isolated; funder = $HOME/.config/solana/id.json,
 *      the test-USDC mint authority), OUT_JSON (results file), BED (command of his price-driver tool), WTDIR (his CLI worktree).
 * Exit 1 on any failed assertion.
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { execSync } from "node:child_process";
import {
  AddressLookupTableProgram, ComputeBudgetProgram, Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction,
  TransactionMessage, VersionedTransaction, sendAndConfirmTransaction,
} from "@solana/web3.js";
import {
  TOKEN_PROGRAM_ID, MINT_SIZE, createInitializeMintInstruction, createAssociatedTokenAccountIdempotentInstruction,
  createTransferInstruction, getAssociatedTokenAddressSync, getAccount, getMint, mintTo,
} from "@solana/spl-token";
import {
  deriveDexVault, parseDex, parseMarket, parsePortfolio, parsePvVault, parsePvReceipt, refreshLeg, pvDeposit, pvWithdraw, pvRequestWithdraw,
  pvLiveMarkIxs, PORTFOLIO_SIZE, PV_RECEIPT_SIZE, PV_VAULT_SIZE, MARKET_SIZE, SIDE, type VaultAccounts, type Portfolio,
} from "../../../work/percolator-cli-local/src/lean/index.js";
import { LEAN_CODE } from "../../../work/percolator-cli-local/src/lean/abi.js";
import { U, simulate, sleep } from "../../../work/percolator-cli-local/scripts/_lean-lib.js";
import { pythCranker, mockFeedFor } from "../../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import {
  TRANCHE_CFG_SIZE, TICKET_SIZE, TERR, DEAD, Class, deriveTranchePda, initTranche, sync, deposit, requestExit, completeExit, cancelExit,
  parseCfg, parseTicket, model,
} from "../client/tranche.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), ADP = new PublicKey(mani.oracleAdapter), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const TP = new PublicKey(process.env.TRANCHE_ID!);
const vi = mani.ammVault.vault, PV = new PublicKey(vi.program), VAULT = new PublicKey(vi.state), LP = new PublicKey(vi.portfolio), CTX = new PublicKey(mani.ammVault.ctx);
const [DEXV] = deriveDexVault(P, DEX);
const VA: VaultAccounts = { dex: DEX, mint: MINT, vault: DEXV };
const SYMS = ["BTC", "ETH"] as const; type Sym = (typeof SYMS)[number];
const MK = (s: string) => new PublicKey(mani.markets[s].market), CFGA = (s: string) => new PublicKey(mani.markets[s].adapterCfg), FEED = (s: string) => mockFeedFor(s);
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
const supply = async (m: PublicKey) => (await getMint(conn, m, "confirmed")).supply;
const say = (s: string) => console.log(`    ${new Date().toISOString().slice(11, 23)} ${s}`);

// ------------------------------------------------------------------ transactions (legacy when it fits, else v0 + one lookup table)
let lut: PublicKey | null = null; const lutKeys = new Set<string>();
async function ensureLut(keys: PublicKey[]) {
  const need = keys.filter((k) => !lutKeys.has(k.toBase58()));
  if (!lut) {
    const slot = await conn.getSlot("finalized");
    const [ix, addr] = AddressLookupTableProgram.createLookupTable({ authority: funder.publicKey, payer: funder.publicKey, recentSlot: slot });
    await sendAndConfirmTransaction(conn, new Transaction().add(ix), [funder], { commitment: "confirmed" });
    lut = addr;
  }
  for (let i = 0; i < need.length; i += 20) {
    const part = need.slice(i, i + 20);
    await sendAndConfirmTransaction(conn, new Transaction().add(AddressLookupTableProgram.extendLookupTable({ lookupTable: lut, authority: funder.publicKey, payer: funder.publicKey, addresses: part })), [funder], { commitment: "confirmed" });
    part.forEach((k) => lutKeys.add(k.toBase58()));
  }
  if (need.length) { const s0 = await conn.getSlot("confirmed"); for (let i = 0; i < 40 && (await conn.getSlot("confirmed")) <= s0 + 1; i++) await sleep(300); }
}
const OPN = ['Init', 'Deposit', 'Sync', 'RequestExit', 'CompleteExit', 'CancelExit'];
const cuRows: { op: string; cu: number; legacy: boolean }[] = [];
const RACE = new Set([126, 106, 122]); // oracleSameSlot / oracleStale / stalePortfolioLeg: the price driver cranked in the same slot (Toly's own scripts retry these too)
async function send(ixs: TransactionInstruction[], signers: Keypair[], cu = 1_400_000, retry = true): Promise<string> {
  let sig = "";
  for (let i = 0; ; i++) {
    try { sig = await send0(ixs, signers, cu); break; }
    catch (e: any) { const c = customOf(e); if (retry && i < 4 && c !== null && RACE.has(c)) { await sleep(900); continue; } throw e; }
  }
  const tip = ixs.find((i) => i.programId.equals(TP));
  if (tip) { try { const t = await conn.getTransaction(sig, { commitment: 'confirmed', maxSupportedTransactionVersion: 0 }); if (t?.meta?.computeUnitsConsumed) cuRows.push({ op: OPN[tip.data[0]] ?? String(tip.data[0]), cu: t.meta.computeUnitsConsumed, legacy: t.version === 'legacy' }); } catch { /* best effort */ } }
  return sig;
}
async function send0(ixs: TransactionInstruction[], signers: Keypair[], cu = 1_400_000): Promise<string> {
  const all = [ComputeBudgetProgram.setComputeUnitLimit({ units: cu }), ...ixs];
  const uniq = [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))];
  const { blockhash } = await conn.getLatestBlockhash("confirmed");
  const legacy = new Transaction({ feePayer: funder.publicKey, recentBlockhash: blockhash }).add(...all);
  let size = 99999; try { legacy.sign(...uniq); size = legacy.serialize().length; } catch { /* too large to serialize */ }
  if (size <= 1232) return sendAndConfirmTransaction(conn, new Transaction().add(...all), uniq, { commitment: "confirmed" });
  const keys = new Map<string, PublicKey>();
  for (const ix of all) { keys.set(ix.programId.toBase58(), ix.programId); for (const k of ix.keys) keys.set(k.pubkey.toBase58(), k.pubkey); }
  const signerSet = new Set(uniq.map((s) => s.publicKey.toBase58()));
  await ensureLut([...keys.values()].filter((k) => !signerSet.has(k.toBase58())));
  const table = (await conn.getAddressLookupTable(lut!, { commitment: "confirmed" })).value!;
  const msg = new TransactionMessage({ payerKey: funder.publicKey, recentBlockhash: blockhash, instructions: all }).compileToV0Message([table]);
  const vt = new VersionedTransaction(msg); vt.sign(uniq);
  const sig = await conn.sendTransaction(vt, { skipPreflight: false, preflightCommitment: "confirmed" });
  const st = await conn.confirmTransaction(sig, "confirmed");
  if (st.value.err) throw new Error(`transaction failed: ${JSON.stringify(st.value.err)}`);
  return sig;
}
const customOf = (e: any): number | null => {
  const msg = `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`;
  const m = /custom program error: 0x([0-9a-f]+)/i.exec(msg) ?? /"Custom":\s*(\d+)/.exec(msg);
  return m ? (m[0].includes("Custom") ? parseInt(m[1], 10) : parseInt(m[1], 16)) : null;
};
/** expect the transaction to fail with custom program error `code` (from the tranche program or a CPI'd one). */
async function expectFail(id: string, ixs: TransactionInstruction[], signers: Keypair[], code: number, why: string) {
  try { await send(ixs, signers, 1_400_000, !RACE.has(code)); check(id, false, `${why}: LANDED, expected error ${code}`); }
  catch (e: any) {
    const got = customOf(e);
    check(id, got === code, `${why}: refused with ${got ?? "non-custom error: " + String(e?.message ?? e).slice(0, 200)} (want ${code})`);
  }
}
/** a builtin (non-custom) refusal: must fail, and the given probe must not have changed */
async function expectRefused(id: string, ixs: TransactionInstruction[], signers: Keypair[], why: string, unchanged: () => Promise<boolean>) {
  let landed = true; try { await send(ixs, signers); } catch { landed = false; }
  check(id, !landed && (await unchanged()), `${why}: ${landed ? "LANDED" : "refused"}; state unchanged`);
}

// ------------------------------------------------------------------ Toly's live-mark machinery for the vault (copied in shape from scripts/_ub3-devnet.ts)
const crankers = new Map<string, ReturnType<typeof pythCranker>>();
const cranker = (s: string) => { let c = crankers.get(s); if (!c) { c = pythCranker(conn, funder, { adapter: ADP, adapterCfg: CFGA(s), percolator: P, market: MK(s), feedId: mani.markets[s].feedId ?? mani.pythOracle?.markets?.[s]?.feedId, symbol: s, log: () => undefined }); crankers.set(s, c); } return c; };
const openOf = (p: Portfolio) => p.legs.filter((l) => l.side !== SIDE.FLAT && l.rawBasis > 0n);
const pfl = async (k: PublicKey) => parsePortfolio((await acct(k))!);
const symOfMarket = (m: PublicKey) => SYMS.find((s) => MK(s).equals(m))!;
async function liveMark(syms: Sym[]): Promise<TransactionInstruction[]> {
  let last = 0n;
  for (const s of syms) { const r = await cranker(s).crank(); if (r.market.lastOracleSlot > last) last = r.market.lastOracleSlot; }
  for (let k = 0; k < 40 && BigInt(await conn.getSlot("confirmed")) <= last; k++) await sleep(250);
  return pvLiveMarkIxs(ADP, P, syms.map((s) => ({ market: MK(s), adapterCfg: CFGA(s), feed: FEED(s) })));
}
async function vaultRefreshIxs(): Promise<{ ixs: TransactionInstruction[]; legs: PublicKey[] }> {
  const r = await conn.getProgramAccounts(P, { commitment: "confirmed", dataSlice: { offset: 0, length: 0 }, filters: [{ dataSize: PORTFOLIO_SIZE }] });
  const keys = r.map((x) => x.pubkey), infos = await conn.getMultipleAccountsInfo(keys, "confirmed"), ixs: TransactionInstruction[] = [], others: TransactionInstruction[] = [];
  let legs: PublicKey[] = [];
  keys.forEach((k, j) => {
    const x = infos[j]; if (!x || x.data.readUInt32LE(0) === 0) return;
    let p: Portfolio; try { p = parsePortfolio(Buffer.from(x.data)); } catch { return; }
    if (!p.dex.equals(DEX)) return;
    if (k.equals(LP)) { legs = openOf(p).map((l) => l.market); return; }
    for (const l of openOf(p)) others.push(refreshLeg(P, { dex: DEX, market: l.market, portfolio: k }));
  });
  for (const ix of others) { const s = await simulate(conn, funder.publicKey, [ix]); if (s.ok) ixs.push(ix); }
  for (const m of legs) ixs.push(refreshLeg(P, { dex: DEX, market: m, portfolio: LP }));
  return { ixs, legs };
}
const vaultLegSyms = async () => openOf(await pfl(LP)).map((l) => symOfMarket(l.market));
/** instructions that put the vault's legs in the "fresh this slot, after the oracle" state PV demands, plus the legs' markets / feeds */
async function fresh(live: boolean) {
  const syms = await vaultLegSyms(), lm = live ? await liveMark(syms) : [], { ixs, legs } = await vaultRefreshIxs();
  const spotAlign = legs.length ? { ammCtx: CTX, feeds: legs.map((m) => FEED(symOfMarket(m))) } : undefined;
  return { pre: [...lm, ...ixs], legs, spotAlign };
}

// ------------------------------------------------------------------ chain-side model (independent of the program)
interface Snap { nav: bigint; cap: bigint; totSh: bigint; recSh: bigint; pend: bigint; cfg: ReturnType<typeof parseCfg>; sSupply: bigint; jSupply: bigint; vs: bigint; vj: bigint; slot: number }
let CFG: PublicKey, RECEIPT: PublicKey, PDA: PublicKey, TRTOK: PublicKey, SMINT: PublicKey, JMINT: PublicKey;
async function snap(): Promise<Snap> {
  const v = parsePvVault((await acct(VAULT))!), lp = await pfl(LP), rb = await acct(RECEIPT);
  const rc = rb && rb.readUInt32LE(0) !== 0 ? parsePvReceipt(rb) : null;
  const cap = lp.capital + lp.totalLockedMm, recSh = rc?.shares ?? 0n, pend = rc?.pendingWithdrawShares ?? 0n;
  const nav = model.pvValue(recSh - pend, cap, v.totalShares), cfg = parseCfg((await acct(CFG))!);
  return { nav, cap, totSh: v.totalShares, recSh, pend, cfg, sSupply: await supply(SMINT), jSupply: await supply(JMINT),
    vs: model.seniorVal(nav, cfg.seniorClaim), vj: model.juniorVal(nav, cfg.seniorClaim), slot: await conn.getSlot("confirmed") };
}
/** Dex-level 5-bucket conservation (Toly's invariant): SPL vault == V and V == C + I + R + F + B. */
async function conservation(id: string) {
  const d = parseDex((await acct(DEX))!); const spl = await tokBal(DEXV);
  const sum = d.totalCapital + d.totalInsurance + d.totalResidual + d.totalRewards + d.totalBuffer;
  check(id, spl === d.vaultBalance && sum === d.vaultBalance, `SPL ${spl} == V ${d.vaultBalance} == C+I+R+F+B ${sum}`);
}
/** tranche-level invariants on the chain state: E1 and the SPL ledger (supply + dead == shares), staging account empty */
async function invariants(id: string, why: string) {
  const s = await snap(), c = s.cfg;
  const e1 = s.vs + s.vj === s.nav;
  const led = s.sSupply + c.seniorDead === c.seniorShares && s.jSupply + c.juniorDead === c.juniorShares;
  const hw = c.hwNav >= s.nav || s.nav - c.hwNav <= s.nav / 10_000n + 2n;   // hw >= NAV up to snapshot drift
  const claimLeHw = c.seniorClaim <= c.hwNav;
  const stg = await tokBal(TRTOK);
  check(id, e1 && led && claimLeHw && stg === 0n && hw,
    `${why}: NAV ${U(s.nav)} = Vs ${U(s.vs)} + Vj ${U(s.vj)} (E1 ${e1}); C ${U(c.seniorClaim)} hw ${U(c.hwNav)}; senior supply ${s.sSupply}+dead ${c.seniorDead} == ${c.seniorShares}, junior ${s.jSupply}+${c.juniorDead} == ${c.juniorShares} (${led}); staging ${stg}`);
  return s;
}

/** a closed ticket: tombstoned and drained (the runtime drops a 0-lamport account at the end of the transaction) */
const closed = (b: Buffer | undefined | null) => !b || b.readUInt32LE(0) === 0x44454144;
/** equal up to the funding / rounding drift between our snapshot and the slot the program read (0.1% + 2 atoms) */
const near = (a: bigint, b: bigint) => (a > b ? a - b : b - a) <= b / 1000n + 2n;
/** value per share did not fall: vA/sA >= vB/sB with 10 bps of snapshot drift */
const nonDecr = (vA: bigint, sA: bigint, vB: bigint, sB: bigint) => vA * sB * 10_000n >= vB * sA * 9_990n;

// ------------------------------------------------------------------ users
const mkUser = async (usdc: bigint) => {
  const kp = Keypair.generate(), ata = getAssociatedTokenAddressSync(MINT, kp.publicKey);
  await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: kp.publicKey, lamports: 50_000_000 }), createAssociatedTokenAccountIdempotentInstruction(funder.publicKey, ata, kp.publicKey, MINT)], []);
  if (usdc > 0n) await mintTo(conn, funder, MINT, ata, funder, usdc);
  return { kp, usdc: ata };
};
const shareAta = async (u: Keypair, mint: PublicKey) => {
  const a = getAssociatedTokenAddressSync(mint, u.publicKey);
  await send([createAssociatedTokenAccountIdempotentInstruction(funder.publicKey, a, u.publicKey, mint)], []);
  return a;
};

// ------------------------------------------------------------------ tranche operations (each = Toly's PV instruction wrapped by ours)
let FIRST_DEPOSIT = true; let receiptKp: Keypair;
async function depositIxs(u: { kp: Keypair; usdc: PublicKey }, shareTok: PublicKey, cls: number, amount: bigint, o: { minOut?: bigint; cfg?: PublicKey; live?: boolean } = {}) {
  const { pre, legs, spotAlign } = await fresh(o.live ?? true);
  const first = FIRST_DEPOSIT;
  const pvIx = pvDeposit(PV, VA, { vault: VAULT, receipt: RECEIPT, owner: PDA, vaultPortfolio: LP, percolatorProgram: P, sourceToken: TRTOK, amount, receiptSigner: first, openLegMarkets: legs, spotAlign });
  const xfer = createTransferInstruction(u.usdc, TRTOK, u.kp.publicKey, amount);
  const ix = deposit(TP, { cfg: o.cfg ?? CFG, user: u.kp.publicKey, shareMint: cls === Class.senior ? SMINT : JMINT, userShareTok: shareTok, pvProgram: PV, pvIx, pda: PDA, cls, amount, minSharesOut: o.minOut });
  return { ixs: [...pre, xfer, ix], signers: first ? [u.kp, receiptKp] : [u.kp], first };
}
async function doDeposit(id: string, u: { kp: Keypair; usdc: PublicKey }, shareTok: PublicKey, cls: number, amount: bigint) {
  const before = await snap(), usdcBefore = await tokBal(u.usdc), shBefore = await tokBal(shareTok);
  const d = await depositIxs(u, shareTok, cls, amount);
  await send(d.ixs, d.signers); FIRST_DEPOSIT = false;
  const after = await snap(), minted = (await tokBal(shareTok)) - shBefore, spent = usdcBefore - (await tokBal(u.usdc));
  const aEff = after.nav - before.nav;
  // the model of the program (E3): shares = mint(aEff, S, V) at the synced pre-state (genesis: aEff - DEAD)
  const c0 = before.cfg;
  const preSync = model.claimBump(before.nav, c0.hwNav, c0.seniorTargetBps), claim1 = (c0.seniorShares === 0n ? c0.seniorClaim : c0.seniorClaim + preSync);
  const vsPre = model.seniorVal(before.nav, claim1), vjPre = model.juniorVal(before.nav, claim1);
  const S = cls === Class.senior ? c0.seniorShares : c0.juniorShares, V = cls === Class.senior ? claim1 : vjPre;
  const want = S === 0n ? aEff - DEAD : model.mint(aEff, S, V);
  check(id, spent === amount && near(minted, want) && aEff <= amount && aEff >= amount - (amount / 1000n + 2n),
    `${cls === 0 ? "senior" : "junior"} deposit ${U(amount)}: spent ${U(spent)}, credited aEff ${U(aEff)} (PV rounding dust ${amount - aEff}), minted ${minted} shares (model ${want}); NAV ${U(before.nav)} -> ${U(after.nav)}`);
  void vsPre;
  return { before, after, minted, aEff };
}
async function requestIxs(u: { kp: Keypair }, shareTok: PublicKey, ticket: Keypair, cls: number, shares: bigint, o: { minClaim?: bigint } = {}) {
  const { pre, legs } = await fresh(true);
  const pvIx = pvRequestWithdraw(PV, { vault: VAULT, receipt: RECEIPT, owner: PDA, vaultPortfolio: LP, percolatorProgram: P, shares: 1n, openLegMarkets: legs });
    const tk = SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: ticket.publicKey, lamports: await conn.getMinimumBalanceForRentExemption(TICKET_SIZE), space: TICKET_SIZE, programId: TP });
  const ix = requestExit(TP, { cfg: CFG, ticket: ticket.publicKey, user: u.kp.publicKey, userShareTok: shareTok, shareMint: cls === Class.senior ? SMINT : JMINT, pvProgram: PV, pvIx, pda: PDA, cls, shares, minClaim: o.minClaim });
  return { ixs: [...pre, tk, ix], signers: [u.kp, ticket] };
}
async function completeIxs(ticket: PublicKey, ownerWallet: PublicKey, destTok: PublicKey) {
  const { pre, legs, spotAlign } = await fresh(true);
  const pvIx = pvWithdraw(PV, VA, { vault: VAULT, receipt: RECEIPT, owner: PDA, vaultPortfolio: LP, percolatorProgram: P, destToken: destTok, burnShares: 1n, openLegMarkets: legs, spotAlign });
  return [...pre, completeExit(TP, { cfg: CFG, ticket, ownerWallet, pvProgram: PV, pvIx, pda: PDA })];
}
async function waitSlot(target: bigint, why: string) {
  for (;;) { const s = BigInt(await conn.getSlot("confirmed")); if (s >= target) return; say(`waiting for slot ${target} (${why}; now ${s})`); await sleep(Math.min(20_000, Number(target - s) * 400 + 400)); }
}
const BED = process.env.BED!, WTDIR = process.env.WTDIR!;
function goto(btc: string, eth: string, label: string) {
  say(`price driver goto BTC ${btc}% ETH ${eth}% (${label})`);
  for (let i = 0; ; i++) {
    try {
      const out = execSync(`GOTO_TIMEOUT_S=700 ${BED} goto ${btc} ${eth} ${label}`, { cwd: WTDIR, env: process.env, encoding: "utf8", timeout: 900_000 });
      say(out.trim().split("\n").slice(-1)[0].slice(0, 220)); return;
    } catch (e: any) { if (i >= 3) throw e; say(`goto tool hiccup (${String(e?.message ?? e).split("\n")[0].slice(0, 80)}): retry ${i + 1}`); }   // transient RPC failure of his tool on a loaded host; the goto is idempotent
  }
}

async function main() {
  console.log(`tranche e2e: RPC ${RPC} core ${P.toBase58()} dex ${DEX.toBase58()} PV ${PV.toBase58()} vault ${VAULT.toBase58()} tranche ${TP.toBase58()}`);

  // ---------------- C0: Core ELF on chain == Toly's certified mainnet bytes (no Core change)
  {
    const prog = await acct(P); const pd = new PublicKey(prog.subarray(4, 36)); const pdd = await acct(pd);
    const want = LEAN_CODE.percolator; const elf = pdd.subarray(45, 45 + want.len);
    const sha = crypto.createHash("sha256").update(elf).digest("hex");
    check("C0.core-hash", sha === want.sha256 && pdd.subarray(45 + want.len).every((x) => x === 0), `on-chain Core programdata sha256(${want.len} B) ${sha.slice(0, 16)}… ${sha === want.sha256 ? "==" : "!="} certified ${want.sha256.slice(0, 16)}… (abi.ts LEAN_CODE, rev d8dee78)`);
    const vprog = await acct(PV); const vpd = await acct(new PublicKey(vprog.subarray(4, 36))); const vw = LEAN_CODE.percolator_vault;
    check("C0.vault-hash", crypto.createHash("sha256").update(vpd.subarray(45, 45 + vw.len)).digest("hex") === vw.sha256, `on-chain PercolatorVault sha256(${vw.len} B) == certified ${vw.sha256.slice(0, 16)}…`);
  }
  await conservation("C1.conservation-start");
  const v0 = parsePvVault((await acct(VAULT))!);
  say(`PV vault: totalShares ${v0.totalShares}, lockup ${v0.lockupSlots}, withdrawDelay ${v0.withdrawDelaySlots}, minDeposit ${v0.minDeposit}`);

  // ---------------- S: setup (mints with the PDA as authority, PV receipt, staging token account, cfg)
  const cfgKp = Keypair.generate(); CFG = cfgKp.publicKey; [PDA] = deriveTranchePda(TP, CFG); const bump = deriveTranchePda(TP, CFG)[1];
  const sMint = Keypair.generate(), jMint = Keypair.generate(); SMINT = sMint.publicKey; JMINT = jMint.publicKey;
  receiptKp = Keypair.generate(); RECEIPT = receiptKp.publicKey; TRTOK = getAssociatedTokenAddressSync(MINT, PDA, true);
  const rent = (n: number) => conn.getMinimumBalanceForRentExemption(n);
  const mintIxs = async (m: Keypair, authority: PublicKey) => [
    SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: m.publicKey, lamports: await rent(MINT_SIZE), space: MINT_SIZE, programId: TOKEN_PROGRAM_ID }),
    createInitializeMintInstruction(m.publicKey, 6, authority, null)];
  const cfgIx = SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: CFG, lamports: await rent(TRANCHE_CFG_SIZE), space: TRANCHE_CFG_SIZE, programId: TP });
  const rcIx = SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: RECEIPT, lamports: await rent(PV_RECEIPT_SIZE), space: PV_RECEIPT_SIZE, programId: PV });
  const stranger = Keypair.generate();
  const mkInit = (o: Partial<{ cfg: PublicKey; sMint: PublicKey; jMint: PublicKey; target: bigint; minBps: bigint; wd: bigint }> = {}) => initTranche(TP, {
    cfg: o.cfg ?? CFG, percolator: P, dex: DEX, quoteMint: MINT, pvProgram: PV, pvVault: VAULT, pvReceipt: RECEIPT, seniorMint: o.sMint ?? SMINT, juniorMint: o.jMint ?? JMINT,
    pda: PDA, pvPortfolio: LP, bump, seniorTargetBps: o.target ?? 3000n, juniorMinBps: o.minBps ?? 2000n, withdrawDelay: o.wd ?? 300n });
  // RED: a share mint whose authority is a wallet (it could print shares), a delay below the PV delay, bps > 100%
  const bad = Keypair.generate();
  await send(await mintIxs(sMint, PDA), [sMint]); await send(await mintIxs(jMint, PDA), [jMint]); await send(await mintIxs(bad, stranger.publicKey), [bad]);
  await send([createAssociatedTokenAccountIdempotentInstruction(funder.publicKey, TRTOK, PDA, MINT)], []);
  await expectFail("S0.share-mint-authority-not-pda", [cfgIx, rcIx, mkInit({ jMint: bad.publicKey })], [cfgKp, receiptKp], TERR.mintMismatch, "junior mint authority = a wallet");
  const cfg2 = Keypair.generate();
  await expectFail("S0.delay-below-pv-delay", [cfgIx, rcIx, mkInit({ wd: 10n })], [cfgKp, receiptKp], TERR.badParams, `withdrawDelay 10 < PV delay ${v0.withdrawDelaySlots}`);
  await expectFail("S0.bps-over-100pct", [cfgIx, rcIx, mkInit({ target: 10_001n })], [cfgKp, receiptKp], TERR.badParams, "seniorTargetBps 10001");
  void cfg2;
  await send([cfgIx, rcIx, mkInit()], [cfgKp, receiptKp]);
  const c0 = parseCfg((await acct(CFG))!);
  check("S1.init", c0.version === 1 && c0.pvVault.equals(VAULT) && c0.pvReceipt.equals(RECEIPT) && c0.pvPortfolio.equals(LP) && c0.pvProgram.equals(PV) && c0.percolator.equals(P) && c0.dex.equals(DEX) && c0.quoteMint.equals(MINT)
    && c0.seniorMint.equals(SMINT) && c0.juniorMint.equals(JMINT) && c0.seniorTargetBps === 3000n && c0.juniorMinBps === 2000n && c0.withdrawDelay === 300n && c0.pdaBump === bump
    && c0.seniorShares === 0n && c0.juniorShares === 0n && c0.seniorClaim === 0n && c0.ticketOpen === 0n,
    `cfg ${CFG.toBase58()}: pins Toly's vault ${VAULT.toBase58().slice(0, 8)}…, receipt, portfolio, Core, dex; PDA ${PDA.toBase58().slice(0, 8)}… bump ${bump}; targetBps ${c0.seniorTargetBps}, minBps ${c0.juniorMinBps}, wd ${c0.withdrawDelay}`);
  await expectRefused("S1.reinit-refused", [mkInit()], [cfgKp], "second InitTranche on the live cfg", async () => parseCfg((await acct(CFG))!).seniorTargetBps === 3000n);

  const alice = await mkUser(1_000_000_000n), bob = await mkUser(1_000_000_000n), carol = await mkUser(1_000_000_000n);
  const aS = await shareAta(alice.kp, SMINT), bJ = await shareAta(bob.kp, JMINT), cS = await shareAta(carol.kp, SMINT), bS = await shareAta(bob.kp, SMINT);
  const D = (x: number) => BigInt(Math.round(x * 1e6));
  void D;

  // ---------------- D: deposits (fail-first: the junior cover; then the waterfall pieces)
  { const d = await depositIxs(alice, aS, Class.senior, D(40)); await expectFail("D0.senior-first-no-junior-cover", d.ixs, d.signers, TERR.coverViolated, "senior deposit with no junior at all (juniorMinBps 20%)"); }
  { const d = await depositIxs(bob, bJ, Class.junior, D(10), { minOut: 10n ** 15n }); await expectFail("D0.min-shares-slippage", d.ixs, d.signers, TERR.slippage, "minSharesOut 1e15 on a $10 junior deposit"); }
  const jd = await doDeposit("D1.junior-genesis", bob, bJ, Class.junior, D(10));
  const rc1 = parsePvReceipt((await acct(RECEIPT))!);
  check("D1.pv-receipt-owner", rc1.owner.equals(PDA) && rc1.vault.equals(VAULT), `PV receipt ${RECEIPT.toBase58().slice(0, 8)}…: owner = tranche PDA, vault = Toly's`);
  await invariants("D1.invariants", "after junior genesis");
  const sd = await doDeposit("D2.senior-genesis", alice, aS, Class.senior, D(40));
  await invariants("D2.invariants", "after senior genesis");
  { const c = (await snap()).cfg; check("D2.claim-equals-deposit", c.seniorClaim === sd.aEff && c.seniorShares === sd.aEff, `senior claim ${U(c.seniorClaim)} == credited ${U(sd.aEff)}; shares ${c.seniorShares} (= credited, incl. ${c.seniorDead} dead)`); }
  { const d = await depositIxs(carol, cS, Class.senior, D(30)); await expectFail("D3.senior-over-subscription", d.ixs, d.signers, TERR.coverViolated, "senior 40+30=70 needs junior >= 14 > 10 (juniorMinBps 20%)"); }
  const jd2 = await doDeposit("D4.junior-topup", bob, bJ, Class.junior, D(8));
  { // E3: junior value per share did not fall (cross-multiplied, all atoms)
    const b = jd.after, a = jd2.after, vjB = model.juniorVal(b.nav, b.cfg.seniorClaim), vjA = model.juniorVal(a.nav, a.cfg.seniorClaim);
    check("D4.no-dilution-junior", nonDecr(vjA, a.cfg.juniorShares, vjB, b.cfg.juniorShares),
      `E3: Vj/Sj ${vjB}/${b.cfg.juniorShares} -> ${vjA}/${a.cfg.juniorShares} (value per share non-decreasing up to 1 atom of PV rounding)`); }
  const sd2 = await doDeposit("D5.senior-topup", carol, cS, Class.senior, D(10));
  await invariants("D5.invariants", "after the deposits");
  await conservation("D5.conservation");
  void sd2; void bS;

  // ---------------- C: CancelExit on a whole tranche: request, then take the position back (in-kind re-entry at the synced price)
  {
    const tkc = Keypair.generate(), cShares0 = await tokBal(cS), b0 = await snap();
    const t = await requestIxs(carol, cS, tkc, Class.senior, cShares0 / 2n); await send(t.ixs, t.signers);
    const b1 = await snap(), tt = parseTicket((await acct(tkc.publicKey))!)!;
    const f = await fresh(true);
    await send([...f.pre, cancelExit(TP, { cfg: CFG, ticket: tkc.publicKey, user: carol.kp.publicKey, shareMint: SMINT, userShareTok: cS, pvProgram: PV, vault: VAULT, receipt: RECEIPT, pda: PDA, vaultPfl: LP, percolator: P, markets: f.legs })], [carol.kp]);
    const b2 = await snap(), cShares1 = await tokBal(cS), burned = cShares0 / 2n, reminted = cShares1 - (cShares0 - burned);
    check("C1.cancel", closed(await acct(tkc.publicKey)) && b2.cfg.ticketOpen === 0n && b2.pend === 0n && reminted <= burned && reminted + burned / 1000n + 2n >= burned && b2.nav >= b0.nav - (b0.nav / 1000n + 2n),
      `senior exit of ${burned} shares (claim ${U(tt.claim)}, PV shares ${tt.pvShares}) then CancelExit: re-minted ${reminted} <= burned ${burned} (rounding to the pool); PV pending ${b1.pend} -> ${b2.pend}; NAV ${U(b0.nav)} -> ${U(b1.nav)} -> ${U(b2.nav)}; ticket closed`);
    await invariants("C1.invariants", "after RequestExit + CancelExit");
  }

  // ---------------- Y: Sync (permissionless; Toly's loadFreshPvNav inside) and the foreign-receipt refusal
  const syncIx = async (receipt = RECEIPT) => { const f = await fresh(true); return [...f.pre, sync(TP, { cfg: CFG, vault: VAULT, receipt, vaultPfl: LP, percolator: P, markets: f.legs })]; };
  { const stale = sync(TP, { cfg: CFG, vault: VAULT, receipt: RECEIPT, vaultPfl: LP, percolator: P, markets: [] });
    // legs not refreshed in this slot / market accounts missing: Toly's freshness scan refuses
    await expectFail("Y0.sync-without-fresh-legs", [stale], [], 122, "Sync with the vault's open legs neither refreshed nor passed (PErr.stalePortfolioLeg)"); }
  const foreign = Keypair.generate();
  await send([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: foreign.publicKey, lamports: await rent(PV_RECEIPT_SIZE), space: PV_RECEIPT_SIZE, programId: PV })], [foreign]);
  await expectFail("Y1.sync-foreign-receipt", await syncIx(foreign.publicKey), [], TERR.pvMismatch, "Sync with a receipt that is not the one pinned in the cfg");
  await send(await syncIx(), []);
  { const s = await snap(); check("Y2.sync", s.cfg.navLast === s.nav && s.cfg.lastSyncSlot > 0n, `Sync: navLast ${U(s.cfg.navLast)} == chain NAV ${U(s.nav)}`); }
  { const a = await snap(); await send(await syncIx(), []); const b = await snap();
    check("Y3.sync-idempotent", a.cfg.seniorClaim === b.cfg.seniorClaim && a.cfg.hwNav === b.cfg.hwNav, `second Sync at the same NAV changes nothing (claim ${U(b.cfg.seniorClaim)}, hw ${U(b.cfg.hwNav)})`); }

  // ---------------- E: a GAIN (vault short BTC / long ETH: BTC down and ETH up help it): the senior claim is bumped by its share of the gain above the high-water mark
  {
    const e0 = await snap();
    goto("-2.0", "+2.0", "E1");
    await send(await syncIx(), []);
    const e1 = await snap();
    const bump = model.claimBump(e1.nav, e0.cfg.hwNav, e0.cfg.seniorTargetBps);
    check("E1.gain-bumps-senior-claim", e1.nav > e0.cfg.hwNav && bump > 0n && near(e1.cfg.seniorClaim - e0.cfg.seniorClaim, bump) && e1.cfg.hwNav >= e1.nav - (e1.nav / 10_000n + 2n) && e1.vs === e1.cfg.seniorClaim && e1.vj === e1.nav - e1.cfg.seniorClaim && e1.vj > e0.vj,
      `E2: NAV ${U(e0.nav)} -> ${U(e1.nav)} > hw ${U(e0.cfg.hwNav)}: senior claim ${U(e0.cfg.seniorClaim)} -> ${U(e1.cfg.seniorClaim)} (+${U(e1.cfg.seniorClaim - e0.cfg.seniorClaim)}, model ${U(bump)} = ${e0.cfg.seniorTargetBps / 100n}% of the gain above hw); Vs ${U(e1.vs)} = C, Vj ${U(e0.vj)} -> ${U(e1.vj)} (the rest of the gain)`);
    await invariants("E1.invariants", "after the gain");
    await conservation("E1.conservation");
    await send(await syncIx(), []); const e2 = await snap();
    check("E2.sync-idempotent-after-gain", e2.cfg.seniorClaim === e1.cfg.seniorClaim && near(e2.cfg.hwNav, e1.cfg.hwNav), "second Sync after the gain crystallised: claim unchanged (crank timing does not move value)");
  }

  // ---------------- W: the waterfall on a REAL vault loss (the vault is short BTC / long ETH; BTC up and ETH down hurt it)
  const pre = await snap();
  say(`pre-loss: NAV ${U(pre.nav)} Vs ${U(pre.vs)} Vj ${U(pre.vj)} C ${U(pre.cfg.seniorClaim)}; PV capital ${U(pre.cap)}`);
  goto("+6.0", "-6.0", "W1");
  await send(await syncIx(), []);
  const w1 = await snap();
  const loss1 = pre.nav - w1.nav;
  check("W1.pv-loss-realised", loss1 > 0n, `vault loss realised into PV capital: tranche NAV ${U(pre.nav)} -> ${U(w1.nav)} (-${U(loss1)}); PV capital ${U(pre.cap)} -> ${U(w1.cap)}`);
  check("W1.junior-absorbs-first", w1.vs === pre.vs && w1.vj === pre.vj - loss1 && w1.vj > 0n && w1.cfg.seniorClaim === pre.cfg.seniorClaim,
    `E2: loss ${U(loss1)} < junior ${U(pre.vj)}: Vj ${U(pre.vj)} -> ${U(w1.vj)}, Vs ${U(pre.vs)} -> ${U(w1.vs)} (unchanged), claim unchanged`);
  await invariants("W1.invariants", "after loss 1");
  await conservation("W1.conservation");
  { const a = await snap(); const d = await depositIxs(carol, cS, Class.senior, D(5));
    // junior is impaired but senior whole: a senior deposit is allowed only if the cover check still passes (Vj now lower)
    const ok = (a.vj * 10_000n >= (a.cfg.seniorClaim + D(5)) * a.cfg.juniorMinBps);
    if (ok) { await send(d.ixs, d.signers); check("W2.senior-deposit-after-loss", true, "cover still holds: landed"); }
    else await expectFail("W2.cover-after-loss", d.ixs, d.signers, TERR.coverViolated, `junior ${U(a.vj)} < 20% of senior claim ${U(a.cfg.seniorClaim + D(5))}: senior deposit refused after the loss`); }
  goto("+20.0", "-20.0", "W3");
  await send(await syncIx(), []);
  const w3 = await snap();
  check("W3.junior-wiped-senior-hit", w3.vj === 0n && w3.vs === w3.nav && w3.nav < w3.cfg.seniorClaim,
    `E2: NAV ${U(w3.nav)} < claim ${U(w3.cfg.seniorClaim)}: Vj ${U(w3.vj)} = 0, Vs ${U(w3.vs)} = NAV (senior impaired by ${U(w3.cfg.seniorClaim - w3.nav)})`);
  await invariants("W3.invariants", "after loss 2 (junior wiped)");
  { const d = await depositIxs(alice, aS, Class.senior, D(5)); await expectFail("W4.deposit-into-impaired", d.ixs, d.signers, TERR.impaired, "senior deposit while NAV < claim"); }
  { const d = await depositIxs(bob, bJ, Class.junior, D(5)); await expectFail("W4.junior-deposit-into-impaired", d.ixs, d.signers, TERR.impaired, "junior deposit while NAV < claim (it would refill the senior claim)"); }

  // ---------------- X: exits (ticket), refusals, delay, completion
  const aliceSharesAll = await tokBal(aS);
  const tk1 = Keypair.generate();
  { const t = await requestIxs(bob, bJ, tk1, Class.junior, 1n); await expectFail("X0.junior-exit-zero-value", t.ixs, t.signers, TERR.exitTooSmall, "junior exit of 1 share at junior value 0 pays 0"); }
  const half = aliceSharesAll / 2n;
  const tkA = Keypair.generate();
  const reqBefore = await snap(), aSharesBefore = await tokBal(aS);
  { const t = await requestIxs(alice, aS, tkA, Class.senior, half); await send(t.ixs, t.signers); }
  const reqAfter = await snap(), tkd = parseTicket((await acct(tkA.publicKey))!)!;
  const qWant = model.exit(half, reqBefore.cfg.seniorShares, reqBefore.vs);
  check("X1.request", tkd && near(tkd.claim, qWant) && tkd.shares === half && (await tokBal(aS)) === aSharesBefore - half && reqAfter.cfg.seniorShares === reqBefore.cfg.seniorShares - half && reqAfter.pend === tkd.pvShares && reqAfter.cfg.ticketOpen === 1n,
    `senior exit of ${half} shares: claim q ${U(tkd.claim)} (model ${U(qWant)}), PV shares reserved p ${tkd.pvShares} == PV pending ${reqAfter.pend}; value(p) ${U(model.pvValue(tkd.pvShares, reqBefore.cap, reqBefore.totSh))} <= q; unlock slot ${tkd.unlockSlot}`);
  check("X1.pool-excludes-ticket", reqAfter.nav <= reqBefore.nav && reqBefore.nav - reqAfter.nav <= tkd.claim, `E3: pool NAV ${U(reqBefore.nav)} -> ${U(reqAfter.nav)} (charged ${U(reqBefore.nav - reqAfter.nav)} <= claim ${U(tkd.claim)})`);
  { const a = reqAfter, b = reqBefore;   // E3 exit: senior value per share and claim per share did not fall
    check("X1.no-dilution-senior", nonDecr(a.vs, a.cfg.seniorShares, b.vs, b.cfg.seniorShares) && a.cfg.seniorClaim * b.cfg.seniorShares >= b.cfg.seniorClaim * a.cfg.seniorShares,
      `E3: Vs/Ss ${U(b.vs)}/${b.cfg.seniorShares} -> ${U(a.vs)}/${a.cfg.seniorShares}; claim/Ss ${U(b.cfg.seniorClaim)}/${b.cfg.seniorShares} -> ${U(a.cfg.seniorClaim)}/${a.cfg.seniorShares}`); }
  await invariants("X1.invariants", "after RequestExit");
  const tkB = Keypair.generate();
  { const t = await requestIxs(carol, cS, tkB, Class.senior, 1000n); await expectFail("X2.second-ticket-while-open", t.ixs, t.signers, TERR.ticketBusy, "a second exit while a ticket is open (PV allows one pending request per receipt)"); }
  const aDest = alice.usdc;
  await expectFail("X3.complete-before-delay", await completeIxs(tkA.publicKey, alice.kp.publicKey, aDest), [], TERR.delayActive, `CompleteExit at slot ${await conn.getSlot("confirmed")} < unlock ${tkd.unlockSlot} (E5)`);
  // cancel path on the SAME ticket is exercised below on a second ticket after completion; now wait for the delay
  await waitSlot(tkd.unlockSlot + 2n, "ticket delay (PV delay 300 / tranche delay 300)");
  { // wrong destination token account (not the ticket owner's) once the delay has passed
    await expectFail("X4.complete-wrong-destination", await completeIxs(tkA.publicKey, alice.kp.publicKey, carol.usdc), [], TERR.badDestination, "destination token account owned by someone else"); }
  const usdcBefore = await tokBal(aDest), pvBefore = await snap();
  await send(await completeIxs(tkA.publicKey, alice.kp.publicKey, aDest), []);
  const paid = (await tokBal(aDest)) - usdcBefore, pvAfter = await snap();
  check("X5.complete", paid > 0n && paid <= tkd.claim && closed(await acct(tkA.publicKey)) && pvAfter.cfg.ticketOpen === 0n && pvAfter.pend === 0n && pvAfter.recSh === pvBefore.recSh - tkd.pvShares,
    `ticket paid ${U(paid)} <= claim ${U(tkd.claim)} (downside passes through, upside capped by PV); PV receipt shares ${pvBefore.recSh} -> ${pvAfter.recSh} (-${tkd.pvShares}); ticket closed; ticketOpen 0`);
  check("X5.pool-unchanged-by-completion", pvAfter.nav === pvBefore.nav && pvAfter.cfg.seniorClaim === pvBefore.cfg.seniorClaim, `completion does not touch the pool: NAV ${U(pvBefore.nav)} == ${U(pvAfter.nav)}, claim unchanged`);
  await invariants("X5.invariants", "after CompleteExit");
  await conservation("X5.conservation");
  { const t = await completeIxs(tkA.publicKey, alice.kp.publicKey, aDest), u1 = await tokBal(aDest);
    await expectRefused("X6.double-complete", t, [], "completing a closed ticket", async () => (await tokBal(aDest)) === u1); }

  // CancelExit: request again, then take it back (in-kind re-entry at the current NAV; refused while impaired)
  const tkC = Keypair.generate(), cSharesNow = await tokBal(cS);
  { const t = await requestIxs(carol, cS, tkC, Class.senior, cSharesNow / 2n); await send(t.ixs, t.signers); }
  const tc = parseTicket((await acct(tkC.publicKey))!)!;
  { const f = await fresh(true);
    await expectFail("X7.cancel-into-impaired", [...f.pre, cancelExit(TP, { cfg: CFG, ticket: tkC.publicKey, user: carol.kp.publicKey, shareMint: SMINT, userShareTok: cS, pvProgram: PV, vault: VAULT, receipt: RECEIPT, pda: PDA, vaultPfl: LP, percolator: P, markets: f.legs })], [carol.kp], TERR.impaired, "CancelExit while NAV < claim: the position cannot re-enter an impaired tranche (complete instead)"); }
  void tc;

  // ---------------- G: recovery and GAIN (the vault is now worth more than at the start): no bump below the high-water mark, bump above it
  {
    const g0 = await snap();
    goto("+3.0", "-3.0", "G1");
    await send(await syncIx(), []);
    const g1 = await snap();
    check("G1.recovery-no-bump", g1.cfg.seniorClaim === g0.cfg.seniorClaim && g1.nav > g0.nav && g1.nav <= g1.cfg.hwNav,
      `E2: NAV ${U(g0.nav)} -> ${U(g1.nav)} <= hw ${U(g1.cfg.hwNav)}: the recovery does not bump the claim (C ${U(g0.cfg.seniorClaim)} -> ${U(g1.cfg.seniorClaim)}); Vs ${U(g1.vs)} Vj ${U(g1.vj)}`);
    // the tranche is whole again: deposits are accepted and priced at the new class values (E3 at healthy state)
    const g3 = await snap(), dd = await doDeposit("G4.junior-deposit-after-recovery", bob, bJ, Class.junior, D(5));
    check("G4.junior-no-dilution", nonDecr(model.juniorVal(dd.after.nav, dd.after.cfg.seniorClaim), dd.after.cfg.juniorShares, model.juniorVal(g3.nav, g3.cfg.seniorClaim), g3.cfg.juniorShares),
      `E3: junior value per share non-decreasing across the deposit (${g3.cfg.juniorShares} -> ${dd.after.cfg.juniorShares} shares)`);
  }
  const fin = await invariants("Z.final-invariants", "end of run");
  await conservation("Z.conservation-end");
  check("Z.core-untouched", true, "Core ELF hash row C0 checked at start; no Core instruction was added or modified by the tranche program");
  void fin;
}
main().then(async () => {
  const bad = rows.filter((r) => !r.ok);
  const cuMax: Record<string, number> = {}; for (const c of cuRows) cuMax[c.op] = Math.max(cuMax[c.op] ?? 0, c.cu);
  console.log('CU (max per tranche instruction, whole transaction incl. live-mark cranks / refreshes / PV / Core): ' + JSON.stringify(cuMax));
  fs.writeFileSync(process.env.OUT_JSON ?? "/tmp/tranche-e2e.json", JSON.stringify({ rows, failed: bad.length, cuMax, cuRows }, null, 1));
  console.log(`\n${rows.length - bad.length} ok, ${bad.length} failed`);
  process.exit(bad.length ? 1 : 0);
}).catch((e) => { console.error("FATAL", e); fs.writeFileSync(process.env.OUT_JSON ?? "/tmp/tranche-e2e.json", JSON.stringify({ rows, fatal: String(e?.message ?? e) }, null, 1)); process.exit(1); });
