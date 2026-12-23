/**
 * launcher alias rows (lane checklist-launcher, PROD-052 item 4): every `requireNonDup` of every Launcher handler. A handler reads its accounts in
 * order and refuses an account that is a duplicate stub of an earlier one (PErr.aliasedAccounts, 109) before it checks any state. Each row
 * sends the handler's instruction with n distinct accounts except position i, which repeats position i-1, and expects 109 (simulated, nothing
 * lands). Position 0 (the launcher cfg) cannot be a duplicate: the first account of an instruction is always serialised in full.
 * Control rows: the same instruction with n distinct accounts is NOT refused with 109 (the row discriminates).
 * Handlers: Op 0 InitLauncher (11 accounts), 1 LaunchMarket (12), 2 Distribute (14), 3 Activate (8), 4 BindVault (7), 5 RegisterFeed (4),
 * 6 RetireFeed (3), 7 Unverify (6), 8 RefreshFeed (4), 9 UnverifyMark (6). LaunchMarket's gate accounts (positions 9-11) are guarded only when the cfg names a BetaGate: not covered here. Position names are the `AccountView` names in Companions/Launcher.lean.
 * Env as launcher-e2e.ts (SOLANA_RPC_URL, LAUNCHER_ID, HOME, OUT_JSON).
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, Transaction, TransactionInstruction } from "@solana/web3.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const LP = new PublicKey(process.env.LAUNCHER_ID!);
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const ALIASED = 109; // PErr.aliasedAccounts (Percolator/Layout.lean)

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };

/** opcode, handler name, account names in the handler's order, number of leading accounts whose duplicate stub is refused on every cfg (LaunchMarket's gate trio is guarded only when the cfg names a BetaGate: not tested here), instruction data bytes after the opcode */
const HANDLERS: { op: number; name: string; accounts: string[]; data: number; guarded?: number }[] = [
  { op: 0, name: "InitLauncher", data: 300, accounts: ["cfg", "percProg", "dex", "protocolOwner", "imProg", "oaProg", "pvProg", "launcherProg", "programData", "authority", "registry"] },
  { op: 1, name: "LaunchMarket", data: 300, guarded: 9, accounts: ["cfg", "mrec", "creator", "percProg", "dex", "mkt", "mint", "oracleAuth", "splitPda", "gateProg", "gateCfg", "permit"] },
  { op: 2, name: "Distribute", data: 8, accounts: ["cfg", "mrec", "percProg", "dex", "mkt", "splitPda", "mint", "dexVault", "protocolTok", "creatorTok", "tokProg", "bufTok", "lpPfl", "pvVault"] },
  { op: 3, name: "Activate", data: 8, accounts: ["cfg", "mrec", "mkt", "adp", "bufPool", "reg", "bFeed", "qFeed"] },
  { op: 4, name: "BindVault", data: 8, accounts: ["cfg", "mrec", "mkt", "pv", "lpPfl", "binder", "seedRec"] },
  { op: 5, name: "RegisterFeed", data: 16, accounts: ["cfg", "reg", "owner", "feed"] },
  { op: 6, name: "RetireFeed", data: 8, accounts: ["cfg", "reg", "owner"] },
  { op: 7, name: "Unverify", data: 8, accounts: ["cfg", "mrec", "adp", "reg", "f0", "f1"] },
  { op: 8, name: "RefreshFeed", data: 8, accounts: ["cfg", "reg", "owner", "feed"] },
  { op: 9, name: "UnverifyMark", data: 8, accounts: ["cfg", "mrec", "mkt", "oc", "f0", "f1"] },
];

/** simulate; returns the custom program error code, or null when it did not fail with a custom error (landed or another error kind) */
async function sim(op: number, data: number, keys: PublicKey[]): Promise<{ code: number | null; err: string }> {
  const d = Buffer.alloc(data + 1); d[0] = op; // zero payload after the opcode: the alias guards come before any field is read
  const ix = new TransactionInstruction({ programId: LP, keys: keys.map((pubkey) => ({ pubkey, isSigner: false, isWritable: true })), data: d });
  const r = await conn.simulateTransaction(new Transaction().add(ix), [funder]);
  const err: any = r.value.err;
  const code = typeof err?.InstructionError?.[1]?.Custom === "number" ? (err.InstructionError[1].Custom as number) : null;
  return { code, err: JSON.stringify(err).slice(0, 120) };
}

async function main() {
  console.log(`launcher alias e2e: RPC ${RPC} launcher ${LP.toBase58()}`);
  for (const h of HANDLERS) {
    const mk = () => h.accounts.map(() => Keypair.generate().publicKey);
    const c = await sim(h.op, h.data, mk());
    check(`A${h.op}.${h.name}.control-distinct`, c.code !== ALIASED, `${h.accounts.length} distinct accounts: ${c.code === null ? "not a custom error (" + c.err + ")" : "refused " + c.code} (must not be ${ALIASED})`);
    for (let i = 1; i < (h.guarded ?? h.accounts.length); i++) {
      const keys = mk(); keys[i] = keys[i - 1];
      const r = await sim(h.op, h.data, keys);
      check(`A${h.op}.${h.name}.dup-${h.accounts[i]}`, r.code === ALIASED, `position ${i} (${h.accounts[i]}) repeats ${h.accounts[i - 1]}: ${r.code === null ? "not a custom error (" + r.err + ")" : "refused " + r.code} (want ${ALIASED})`);
    }
  }
  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(rows, null, 1));
  console.log(`\nLAUNCHER ALIAS E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e); console.log(`\nLAUNCHER ALIAS E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
