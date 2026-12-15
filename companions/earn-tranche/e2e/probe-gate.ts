// probe: PV vault portfolio equity / IM at several prices (to design the exit-gate row)
import { pfl, LP, goto, say, acct, VAULT, send } from "./lib.js";
import { parsePvVault } from "../../../work/percolator-cli-local/src/lean/index.js";
const show = async (l: string) => { const p = await pfl(LP); const eq = p.capital + p.totalLockedMm; const v = parsePvVault((await acct(VAULT))!);
  say(`${l}: capital ${p.capital} lockedMm ${p.totalLockedMm} equity ${eq} totalIm ${p.totalIm} totalMm ${p.totalMm} IM/eq ${eq ? Number(p.totalIm * 10000n / eq) / 100 : 0}% legs ${p.legs.filter((x: any) => x.rawBasis > 0n).length} pvShares ${v.totalShares} delay ${v.withdrawDelaySlots} lockup ${v.lockupSlots}`); };
(async () => {
  await show("price0");
  goto("-3.0", "+3.0", "probe-gain"); await show("gain");
  goto("0.0", "0.0", "probe-flat"); await show("flat");
  goto("-30.0", "+30.0", "probe-big"); await show("big");
  process.exit(0);
})().catch((e) => { console.error(e); process.exit(1); });
