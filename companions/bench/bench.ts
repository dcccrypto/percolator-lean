/**
 * bench/: what every user and keeper action of the launch stack costs, on the certified program files, in LiteSVM.
 *   CORE_ELFS = folder with percolator.so, propamm.so, insurance_module.so, oracle_adapter.so (and reward_module.so)
 *   ELFS      = folder with launcher.so, feed_relay.so, buffer_tranche.so, position_custody.so (and risk_controller.so, long_tail_vault.so)
 *   BENCH_OUT = where table.md, table.tsv, rows.json and summary.json go (default bench/out)
 *   BENCH_BASELINE = the baseline file (default bench/baseline.json)
 *   --check          fail (exit 1) when an action grows by more than 5 % against bench/baseline.json
 *   --write-baseline write bench/baseline.json from this run
 */
import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import { World } from "../e2e/rw/world.js";
import { deterministicKeys, rows, summarise, LAMPORTS_PER_SIGNATURE, type Summary } from "./kit.js";
import { addPropAmm, userPath, distress, endOfMarket } from "./core.js";
import { LaunchWorld, launchPath } from "./launch.js";
import { tranchePath, custodyPath } from "./addons.js";

const CORE = process.env.CORE_ELFS ?? "", ADDONS = process.env.ELFS ?? "";
const OUT = process.env.BENCH_OUT ?? path.join(process.cwd(), "bench/out"), BASELINE = process.env.BENCH_BASELINE ?? path.join(process.cwd(), "bench/baseline.json");
const GROWTH = 0.05;
const t0 = Date.now();
const fresh = () => new World();

// ---------------------------------------------------------------- run
// every scenario draws its keys from its own seed: a scenario that gets one more transaction does not move the keys (and so the PDA search cost) of the others
const scenario = (name: string, f: (w: World) => void) => { deterministicKeys(`percolator-bench-1224/${name}`); f(fresh()); };
scenario("user-path", (w) => userPath(w, addPropAmm(w, `${CORE}/propamm.so`)));
for (const k of [1, 4]) scenario(`distress-${k}`, (w) => distress(w, addPropAmm(w, `${CORE}/propamm.so`), k));
scenario("end-of-market", (w) => endOfMarket(w, addPropAmm(w, `${CORE}/propamm.so`)));
scenario("launch", (w) => launchPath(w, CORE, ADDONS));
scenario("tranche-custody", (w) => { const X = LaunchWorld.make(w, CORE, ADDONS, { bt: true, custody: true }); tranchePath(w, X); custodyPath(w, X, `${CORE}/propamm.so`); });
const seconds = (Date.now() - t0) / 1000;

// ---------------------------------------------------------------- outputs
const sum = summarise();
const sol = (l: number) => (l / 1e9).toFixed(7).replace(/0+$/, "").replace(/\.$/, ".0");
const programs = ["percolator", "propamm", "oracle_adapter", "insurance_module", "reward_module"].map((n) => [n, CORE] as const)
  .concat(["launcher", "feed_relay", "buffer_tranche", "position_custody", "risk_controller", "long_tail_vault"].map((n) => [n, ADDONS] as const))
  .filter(([n, d]) => fs.existsSync(`${d}/${n}.so`)).map(([n, d]) => {
    const b = fs.readFileSync(`${d}/${n}.so`);
    // an upgradeable program: the ProgramData account holds 45 bytes of header and the file (rent only; the buffer used while deploying costs the same again, refundable)
    return { name: n, bytes: b.length, sha256: crypto.createHash("sha256").update(b).digest("hex"), rentLamports: Number(fresh().svm.minimumBalanceForRentExemption(BigInt(b.length + 45))) };
  });

// keeper actions per slot: what the block and one hot account allow. The network figures are assumptions (see README).
const NET = { slotMs: Number(process.env.BENCH_SLOT_MS ?? 200), blockCu: Number(process.env.BENCH_BLOCK_CU ?? 50_000_000), accountCu: Number(process.env.BENCH_ACCOUNT_CU ?? 12_000_000) };
const keeperActions = ["crank one market (FeedRelay)", "price post (UpdateOracle)", "refresh, 1 market", "refresh, 8 markets", "take over", "close broken account (Liquidate)", "distribute fees (Launcher.Distribute)", "tranche: sync", "clear dead leg"];
const capacity = keeperActions.map((a) => sum.find((s) => s.action === a)).filter((s): s is Summary => !!s).map((s) => {
  const perBlock = Math.floor(NET.blockCu / s.cuWorst), perAccount = Math.floor(NET.accountCu / s.cuWorst), slotsPerSecond = 1000 / NET.slotMs;
  return { action: s.action, cuWorst: s.cuWorst, perBlockAllMarkets: perBlock, perBlockOneMarket: perAccount, perSecondAllMarkets: Math.floor(perBlock * slotsPerSecond), perSecondOneMarket: Math.floor(perAccount * slotsPerSecond) };
});

const table = [
  `# Cost of every action (LiteSVM, certified files; ${new Date().toISOString().slice(0, 10)}; run took ${seconds.toFixed(0)} s)`, "",
  "| Action | CU median | CU worst | Tx bytes (worst) | Signatures | Accounts | Rent locked (SOL) | Rent returned (SOL) | Base fee (SOL) | States run |", "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
  ...sum.map((s) => `| ${s.action} | ${s.cuMedian} | ${s.cuWorst} | ${s.bytesWorst} | ${s.sigs} | ${s.accounts} | ${s.rentNew ? sol(s.rentNew) : "-"} | ${s.rentFreed ? sol(s.rentFreed) : "-"} | ${sol(s.fee)} | ${s.n} |`), "",
  `Base fee = ${LAMPORTS_PER_SIGNATURE} lamports x signatures; no priority fee. Tx bytes include the compute-limit instruction; the limit is 1232. Rent at the rate of the LiteSVM in use (see README).`, "",
  "## Programs", "", "| Program | Bytes | sha256 (first 12) | Rent of its ProgramData (SOL) |", "|---|---:|---|---:|",
  ...programs.map((p) => `| ${p.name} | ${p.bytes} | ${p.sha256.slice(0, 12)} | ${sol(p.rentLamports)} |`), "",
  `## Keeper actions per slot (assumes ${NET.blockCu / 1e6}M CU per ${NET.slotMs} ms slot and ${NET.accountCu / 1e6}M CU per writable account per slot; ASSUMED, see README)`, "",
  "| Action | CU worst | Per slot, all markets | Per slot, one market account | Per second, all markets | Per second, one market account |", "|---|---:|---:|---:|---:|---:|",
  ...capacity.map((c) => `| ${c.action} | ${c.cuWorst} | ${c.perBlockAllMarkets} | ${c.perBlockOneMarket} | ${c.perSecondAllMarkets} | ${c.perSecondOneMarket} |`), "",
  "Core takes one price update per market per slot, so one market is cranked at most " + (1000 / NET.slotMs) + " times a second whatever the CU allow.", "",
].join("\n");
fs.mkdirSync(OUT, { recursive: true });
fs.writeFileSync(path.join(OUT, "table.md"), table);
fs.writeFileSync(path.join(OUT, "table.tsv"), ["action\tn\tcu_median\tcu_worst\tcu_best\ttx_bytes_worst\tsigs\taccounts\tinstructions\trent_locked_lamports\trent_returned_lamports\tbase_fee_lamports",
  ...sum.map((s) => [s.action, s.n, s.cuMedian, s.cuWorst, s.cuBest, s.bytesWorst, s.sigs, s.accounts, s.ixs, s.rentNew, s.rentFreed, s.fee].join("\t"))].join("\n") + "\n");
fs.writeFileSync(path.join(OUT, "rows.json"), JSON.stringify({ rows, capacity, programs, net: NET }, null, 1));
const current = { elfs: Object.fromEntries(programs.map((p) => [p.name, p.sha256])), actions: Object.fromEntries(sum.map((s) => [s.action, { cuMedian: s.cuMedian, cuWorst: s.cuWorst, bytesWorst: s.bytesWorst, sigs: s.sigs, accounts: s.accounts }])) };
fs.writeFileSync(path.join(OUT, "summary.json"), JSON.stringify(current, null, 1) + "\n");
console.log(table);
console.log(`${rows.length} transactions measured in ${seconds.toFixed(1)} s`);

// ---------------------------------------------------------------- baseline
if (process.argv.includes("--write-baseline")) { fs.writeFileSync(BASELINE, JSON.stringify(current, null, 1) + "\n"); console.log(`wrote ${BASELINE}`); }
if (process.argv.includes("--check")) {
  const base = JSON.parse(fs.readFileSync(BASELINE, "utf8")) as typeof current;
  const bad: string[] = [], better: string[] = [], added = Object.keys(current.actions).filter((a) => !(a in base.actions));
  for (const [a, b] of Object.entries(base.actions)) {
    const c = (current.actions as Record<string, typeof b>)[a];
    if (!c) { bad.push(`${a}: no longer measured (renamed or removed: update the baseline on purpose)`); continue; }
    for (const m of ["cuMedian", "cuWorst", "bytesWorst", "sigs", "accounts"] as const) {
      if (c[m] > b[m] * (1 + GROWTH)) bad.push(`${a}: ${m} ${b[m]} -> ${c[m]} (+${(((c[m] - b[m]) / b[m]) * 100).toFixed(1)} %)`);
      else if (c[m] < b[m] * (1 - GROWTH)) better.push(`${a}: ${m} ${b[m]} -> ${c[m]} (${(((c[m] - b[m]) / b[m]) * 100).toFixed(1)} %)`);
    }
  }
  const moved = Object.entries(base.elfs).filter(([n, h]) => current.elfs[n] && current.elfs[n] !== h).map(([n]) => n);
  if (moved.length) console.log(`programs that differ from the baseline's files: ${moved.join(", ")}`);
  if (added.length) console.log(`not in the baseline yet: ${added.join("; ")}`);
  if (better.length) console.log(`cheaper than the baseline by more than 5 % (update it with --write-baseline):\n  ${better.join("\n  ")}`);
  if (bad.length) { console.log(`FAIL: ${bad.length} measurement(s) grew by more than ${GROWTH * 100} %:\n  ${bad.join("\n  ")}`); process.exit(1); }
  console.log(`OK: no action grew by more than ${GROWTH * 100} % against bench/baseline.json (${Object.keys(base.actions).length} actions)`);
}
