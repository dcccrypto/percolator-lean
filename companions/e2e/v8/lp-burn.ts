/**
 * v8h (option B) test helper: reach "the LP sits at its stress lock" on a book whose holder records are open. Option B refuses the LpWithdraw
 * that the v8c / v8f suites used for that step (RErr.recordsOpen 1036), and every row after it (the exit routes at the edge of the lock, the
 * OSC / R9S / FUND hand-offs) needs exactly that state. The state is reachable on B by sizing the deposit or by LP losses; here it is made
 * after the opens by an OFF-PROTOCOL capital burn that keeps the conservation law (CHEAT, `surfnet_setAccount`): the LP portfolio's capital,
 * the Dex's totalCapital and vaultBalance and the SPL vault's amount all fall by the same amount, as after a withdrawal whose tokens vanish.
 * Never used outside the local simnet. Rows that use it say CHEAT and first assert that the real withdrawal is refused 1036.
 */
import { Connection, PublicKey } from "@solana/web3.js";

export async function burnLpCapital(conn: Connection, rpc: string, a: { portfolio: PublicKey; dex: PublicKey; vault: PublicKey }, amount: bigint) {
  const set = async (k: PublicKey, mut: (d: Buffer) => void) => {
    const inf = await conn.getAccountInfo(k, "confirmed"); if (!inf) throw new Error(`burn: no account ${k.toBase58()}`);
    const d = Buffer.from(inf.data); mut(d);
    const r = await fetch(rpc, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
      params: [k.toBase58(), { lamports: inf.lamports, data: d.toString("hex"), owner: inf.owner.toBase58(), executable: false }] }) });
    const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`);
  };
  const sub = (d: Buffer, off: number) => { const v = d.readBigUInt64LE(off); if (v < amount) throw new Error(`burn: ${v} < ${amount} at ${off}`); d.writeBigUInt64LE(v - amount, off); };
  await set(a.portfolio, (d) => sub(d, 88));   // PflOff.capital
  await set(a.dex, (d) => { sub(d, 88); sub(d, 96); }); // DexOff.vaultBalance, DexOff.totalCapital
  await set(a.vault, (d) => sub(d, 64));       // SPL token account amount
}
