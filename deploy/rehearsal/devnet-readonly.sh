#!/bin/bash
# READ-ONLY checks against public devnet (getAccountInfo / getMinimumBalanceForRentExemption only; no keys, no writes).
# Usage: deploy/rehearsal/devnet-readonly.sh [RPC_URL]   (default https://api.devnet.solana.com)
set -uo pipefail
cd "$(dirname "$0")/../.."
RPC=${1:-https://api.devnet.solana.com}
echo "## verify all 14 release programs at their devnet ids (release.json devnetId)"
node deploy/verify-onchain.mjs --rpc "$RPC" --release deploy/release.json --devnet-ids --cluster devnet --no-authority-check; echo "exit $?"
echo
echo "## negative control: the retired legacy RiskController id (dddc00ba) checked against the v8c release hash"
T=$(mktemp -d); node -e '
const r=JSON.parse(require("fs").readFileSync("deploy/release.json"));
require("fs").writeFileSync(process.argv[1]+"/ids.json",JSON.stringify({risk_controller:r.retired[0].devnetId}))' "$T"
node deploy/verify-onchain.mjs --rpc "$RPC" --release deploy/release.json --program-id-map "$T/ids.json" --only risk_controller --cluster devnet --no-authority-check; echo "exit $?"
rm -rf "$T"
echo
echo "## plan.mjs --cluster devnet --rent-source rpc: formula vs getMinimumBalanceForRentExemption (plan aborts if they disagree)"
node deploy/plan.mjs --cluster devnet --rent-source rpc --rpc "$RPC" --out "${TMPDIR:-/tmp}/plan-devnet-rpc" ; echo "exit $?"
echo
echo "## plan rent figure vs the lamports actually held by the deployed devnet programdata / program accounts (betagate, launcher)"
node --input-type=module -e '
import { makeRpc, rentExempt, RENT_DEVNET_21DEC2026, programDataAddress, PROGRAMDATA_HEADER } from "./deploy/lib/common.mjs";
import { readFileSync } from "node:fs";
const rel = JSON.parse(readFileSync("deploy/release.json")); const rpc = makeRpc(process.argv[1]);
for (const n of ["betagate", "launcher"]) {
  const p = rel.programs.find((x) => x.name === n);
  const pda = programDataAddress(p.devnetId);
  const pd = (await rpc.getAccount(pda)).account, pr = (await rpc.getAccount(p.devnetId)).account;
  console.log(n, "programdata held", pd.lamports, "plan", rentExempt(pd.data.length, RENT_DEVNET_21DEC2026), "len", pd.data.length, "(= 45 + len:", pd.data.length === PROGRAMDATA_HEADER + p.len, ")", "| program acct held", pr.lamports, "plan", rentExempt(36, RENT_DEVNET_21DEC2026));
}' "$RPC"; echo "exit $?"
