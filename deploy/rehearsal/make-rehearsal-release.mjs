// Derive a 3-program rehearsal release from deploy/release.json: BetaGate (burn), Launcher (Squads stand-in), oracle_adapter (Core, maxLen 1.25x -> zero tail).
// usage: node make-rehearsal-release.mjs <release.json> <vault-pubkey> <out.json>
import { readFileSync, writeFileSync } from 'node:fs';
const [rel, vault, out] = process.argv.slice(2);
const r = JSON.parse(readFileSync(rel, 'utf8'));
const keep = { betagate: { policy: 'burn', timelockHours: null }, launcher: { policy: `squads:${vault}`, timelockHours: 72 }, oracle_adapter: { policy: `squads:${vault}`, timelockHours: 72 } };
r.programs = r.programs.filter((p) => keep[p.name]).map((p) => ({ ...p, authority: keep[p.name], pendingDecision: undefined, maxLenFactor: p.name === 'oracle_adapter' ? 1.25 : 1 }));
r.retired = [];
writeFileSync(out, JSON.stringify(r, null, 2) + '\n');
