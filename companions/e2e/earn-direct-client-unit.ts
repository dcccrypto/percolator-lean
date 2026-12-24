// client/earn-direct.ts against client/earn-direct.vectors.txt (written by the Rust driver that runs the program's tests). Offline.
import { readFileSync } from "node:fs";
import { Keypair, PublicKey, TransactionInstruction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID } from "@solana/spl-token";
import * as ed from "../client/earn-direct";

const rows = readFileSync(new URL("../client/earn-direct.vectors.txt", import.meta.url), "utf8").split("\n").filter((l) => l && !l.startsWith("#"));
let ok = 0, bad = 0;
const check = (name: string, got: unknown, want: unknown) => {
  if (String(got) === String(want)) ok++; else { bad++; console.log(`FAIL ${name}\n  got  ${got}\n  want ${want}`); }
};
const R: Record<string, PublicKey> = {};
for (const n of ["cfg", "percolator", "dex", "quoteMint", "pvProgram", "vault", "receipt", "seniorMint", "juniorMint", "vaultPfl", "ticket", "user", "userTok", "userShareTok", "vaultAuth", "dexVault", "authority", "program", "market", "ammCtx", "feed"])
  R[n] = Keypair.generate().publicKey;
R.tokenProgram = TOKEN_PROGRAM_ID;
R.system = PublicKey.default;
R.pda = ed.deriveEdPda(R.program, R.cfg)[0];
R.pins = ed.deriveEdPins(R.program)[0];
R.programData = PublicKey.findProgramAddressSync([R.program.toBuffer()], new PublicKey("BPFLoaderUpgradeab1e11111111111111111111111"))[0];
const m = (s: string) => s.split(",").map((e) => { const [n, ...f] = e.split(":"); return { pubkey: R[n], isWritable: f.includes("w"), isSigner: f.includes("s") }; });
// upstream's builders sign with the depositor / owner; the client has to take that signature off
const pv = (list: string) => new TransactionInstruction({ programId: R.pvProgram, data: Buffer.alloc(0), keys: m(list) });
const pvDeposit = pv("vault:w,receipt:w,pda:s,userTok:w,dex:w,vaultPfl:w,quoteMint,dexVault:w,tokenProgram,percolator,market,ammCtx,feed");
const pvWithdraw = pv("vault:w,receipt:w,pda:w:s,userTok:w,dex:w,vaultPfl:w,vaultAuth,quoteMint,dexVault:w,tokenProgram,percolator,market,ammCtx,feed");
const params = { seniorTargetBps: 3001n, juniorMinBps: 1002n, withdrawDelay: 4503n, juniorNotice: 216_004n, depositEvery: 36_005n, depositWindow: 9_006n };
const [approve, deposit] = ed.edDeposit(R.program, { ...R, pvIx: pvDeposit, shareMint: R.seniorMint, cls: 0, amount: 1_234_567n, minSharesOut: 89n, maxBelowMarkBps: 90n } as any);
const built: Record<string, TransactionInstruction> = {
  initPins: ed.edInitPins(R.program, R as any),
  initTranche: ed.edInitTranche(R.program, { ...R, ...params } as any),
  sync: ed.edSync(R.program, { ...R, extra: [R.market, R.ammCtx, R.feed] } as any),
  approve, deposit,
  requestExit: ed.edRequestExit(R.program, { ...R, shareMint: R.seniorMint, cls: 0, shares: 777n } as any),
  cancelExit: ed.edCancelExit(R.program, { ...R, shareMint: R.seniorMint } as any),
  exit: ed.edExit(R.program, { ...R, owner: R.user, pvIx: pvWithdraw, shares: 555n, minOut: 444n } as any),
};
let ixs = 0, quotes = 0;
for (const l of rows) {
  const f = l.split(" ");
  if (f[0] === "ix") {
    ixs++;
    const ix = built[f[1]], data = Buffer.from(ix.data);
    if (f[1].startsWith("init")) data[1] = 0; // the bump
    check(`${f[1]} program`, ix.programId.toBase58(), (f[1] === "approve" ? R.tokenProgram : R.program).toBase58());
    check(`${f[1]} data`, data.toString("hex"), f[2]);
    check(`${f[1]} accounts`, ix.keys.map((k) => (Object.entries(R).find(([, v]) => v.equals(k.pubkey))?.[0] ?? "?") + (k.isWritable ? ":w" : "") + (k.isSigner ? ":s" : "")).join(","), f[3]);
  } else if (f[0] === "quote") {
    quotes++;
    const [r, t, cap, c, mc, mt, s, j, bps, min, cls, q] = f.slice(1, 13).map(BigInt), [nav, claim, value, paid, held, below, dShares, dValue] = f.slice(14);
    const cfg = { seniorShares: s, juniorShares: j, seniorDead: 1_000n, juniorDead: 1_000n, seniorClaim: c, markCap: mc, markShares: mt, seniorTargetBps: bps, juniorMinBps: min, withdrawDelay: 6n, juniorNotice: 44n } as any;
    const v = { shares: r, totalShares: t, paidCapital: cap }, x = ed.edValues(cfg, v), e = ed.edExitQuote(cfg, v, { cls: Number(cls), shares: q, requestSlot: 100n });
    check(l, [x.nav, x.claim, e.value, e.paid, e.coverHeld].join(" "), [nav, claim, value, paid, held].join(" "));
    check("below the mark", ed.edBelowMarkBps(cfg, v), BigInt(below));
    const dq = ed.edDepositQuote(cfg, v, { cls: Number(cls), amount: q });
    check("deposit", [dq.shares, dq.value, dq.belowMarkBps].join(" "), [dShares, dValue, cls === 0n ? below : 0].join(" "));
    check("slots", [e.readySlot, e.freeSlot].join(" "), cls === 0n ? "106 106" : "106 144");
  } else check("row kind", f[0], "ix or quote");
}
check("8 instructions", ixs, 8);
check("200 quotes", quotes, 200);
check("a vault that lost everything", ed.edBelowMarkBps({ markCap: 10n, markShares: 10n }, { shares: 5n, totalShares: 10n, paidCapital: 0n }), (1n << 64n) - 1n);
check("good parameters", ed.edParamProblems(params, 0n).length, 0);
check("bad parameters", ed.edParamProblems({ seniorTargetBps: 10_001n, juniorMinBps: 0n, withdrawDelay: 150n, juniorNotice: 1n, depositEvery: 1_512_001n, depositWindow: 0n }, 150n).length, 5);
console.log(`EARN DIRECT CLIENT UNIT: ${ok} ok / ${bad} failed`);
process.exit(bad ? 1 : 0);
