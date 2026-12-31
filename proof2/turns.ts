// The rule of the helper's rounds of payouts (percolator-oracle-keeper, src/lean/saver/helper.ts), from its own text, through awaitproof's formulas.
//   node turns.ts <awaitproof> <helper.ts> <out folder> [mutant]
// What orders the line is translated. The rest is written in Machine.lean by hand, and here it is checked that the text still says it: each piece has to be there exactly as often as it says.
import fs from 'node:fs'; import path from 'node:path'; import { pathToFileURL } from 'node:url';
const [tool, helper, out, mutant = ''] = process.argv.slice(2), { formulas } = await import(pathToFileURL(path.resolve(tool, 'tool/formulas.ts')).href);
let text = fs.readFileSync(helper, 'utf8');
const times = (s: string) => text.split(s).length - 1, there = (s: string, n = 1) => { if (times(s) !== n) throw new Error(`there ${times(s)} times, not ${n}: ${s}`); return s; }, change = (from: string, to: string) => { there(from); text = text.split(from).join(to); };
const READY = 'const ready = [...waits].filter(([k, { slot }]) => slot >= (this.due.get(`pay:${k}`)?.sent ?? -Infinity) + SEEN_SLOTS && cfgs.get(this.records.get(k)!.cfg.toBase58()) !== null)';
const FORGET = 'for (const k of this.unpaid.keys()) if (!waits.has(k)) this.unpaid.delete(k);', OTHERS = '{ this.had.set(k, this.now); continue; }', KEPT = 'return id.startsWith("pay:") && this.unpaid.has(id.slice(4));';
const MUTANTS: Record<string, () => void> = {
  size: () => change('last(k) - last(l) || Number(', 'Number('), // the largest first, whatever was before
  forget: () => change(FORGET, FORGET.replace('this.unpaid.delete(k);', '{ this.unpaid.delete(k); this.had.delete(k); }')),
  others: () => change(OTHERS, 'continue;'),
  kept: () => change(KEPT, 'return false;'),
  newest: () => change('tried(k) < tried(other)', 'tried(k) > tried(other)'),
  gone: () => change(READY, 'const ready = [...waits]'),
  fewer: () => change('line.slice(i, i + 25)', 'line.slice(i, i + 24)'),
};
if (mutant) (MUTANTS[mutant] ?? (() => { throw new Error(`no mutant ${mutant}`); }))();
const cut = (from: string, to: string) => { there(from); const rest = text.split(from)[1], i = rest.indexOf(to); if (i < 0) throw new Error(`no end: ${to}`); return rest.slice(0, i); };

// (-1, for a market without a time, is written 0 here: the clock is later than that)
// the line: by when each had its place last, and of those with the same, the larger first. The differences are written as comparisons (the tool takes no difference of two numbers); their signs are the same
const line = cut('line = ready.sort(([k, a], [l, b]) => ', '), vain = '), bySize = 'Number(b.pool.m.rewardAccrued - a.pool.m.rewardAccrued)';
if (line !== `last(k) - last(l) || ${bySize}` && line !== bySize) throw new Error('line: ' + line);
const size = 'a.fees < b.fees ? 1 : a.fees > b.fees ? -1 : 0', byLast = line === bySize ? size : `a.last < b.last ? -1 : a.last > b.last ? 1 : ${size}`;
there('const last = (k: string) => this.had.get(k) ?? -1,'); there('vain = (k: string) => Number(this.unpaid.has(k)); line.push(...line.splice(25).sort(([k], [l]) => vain(k) - vain(l))); if (!line.length) return;');
const older = cut('if (other === undefined || ', ') makes.set(at, k);'); if (!/^tried\(k\) [<>] tried\(other\)$/.test(older)) throw new Error('older: ' + older); there('tried = (k: string) => this.unpaid.get(k) ?? -1;');
// the first 25, and on while there are places and the next was not tried in vain; who can not be paid has had a place; 25 have one
const piece = cut('plans.push(...(await look(line.slice(i, i + ', '))));'); there('for (let i = 0; plans.length < 25 && i < line.length && (!i || !this.unpaid.has(line[i][0])); i += 25) try { plans.push('); there('} catch (e) { if (!i) throw e;'); there('plans.splice(25);');
there('for (const [k] of due) if (!found.some((p) => p.k === k)) this.place(k);'); there('private place(k: string): void { this.unpaid.set(k, this.now); this.had.set(k, this.now); }'); there('protected override tried(jobs: readonly Job[]): void { for (const j of jobs) if (j.kind === "pay") this.place(j.market); }');
there('for (const { k, him } of plans) if (him.once) { const at = him.at.toBase58(), other = makes.get(at);'); const others = times(OTHERS) === 1; there(`if (him.once) { if (makes.get(him.at.toBase58()) !== k) ${others ? OTHERS : 'continue;'} this.unpaid.set(k, this.now); const tries = `); there('if (!this.due.has(`pay:${k}`)) this.due.set(`pay:${k}`, { since: this.slot, first: null, sent: -Infinity, tries });');
const ready = times(READY) === 1; if (!ready) there('const ready = [...waits];');
const forget = times(FORGET) === 0; there(forget ? FORGET.replace('this.unpaid.delete(k);', '{ this.unpaid.delete(k); this.had.delete(k); }') : FORGET);
const kept = times(KEPT) === 1; if (!kept) there('protected override kept(id: string): boolean { return false; }');
// nothing else touches the two maps
there('this.had.', (others ? 3 : 2) + (forget ? 1 : 0)); there('this.unpaid.', 7 + (kept ? 1 : 0));

fs.mkdirSync(out, { recursive: true });
fs.writeFileSync(path.join(out, 'Line.src.ts'), `// Written by turns.ts out of src/lean/saver/helper.ts
export interface Wait { k: bigint; last: bigint; tried: bigint; fees: bigint }
export const byLast = (a: Wait, b: Wait) => (${byLast});
const vain = (a: Wait) => (a.tried === 0n ? 0n : 1n);
export const byVain = (a: Wait, b: Wait) => (vain(a) < vain(b) ? -1 : vain(a) > vain(b) ? 1 : 0);
export const older = (k: Wait, other: Wait) => ${older.replace(/tried\((\w+)\)/g, '$1.tried')};
`);
const conf = path.join(out, 'Line.json');
fs.writeFileSync(conf, JSON.stringify({ root: '.', file: 'Line.src.ts', functions: ['byLast', 'byVain', 'older'], namespace: 'Turns', out: 'Line.lean', imports: ['Turns.Records'], records: { Wait: 'Turns.Wait' }, from: 'saver/helper.ts, by turns.ts' }));
const { lean, report } = formulas(conf); fs.writeFileSync(path.join(out, 'Line.lean'), lean); console.log(report.join('; ').slice(0, 400));
fs.writeFileSync(path.join(out, 'Text.lean'), `/-! Written by turns.ts: what the text of helper.ts says beside the order of the line. -/
namespace Turns
/-- so many are looked at in one piece -/
def PIECE : Nat := ${Number(piece)}
/-- is it forgotten when a market last had a place, once its fees no longer wait? -/
def FORGET : Bool := ${forget}
/-- of several markets that would make the same account one does: did the others have a place too? -/
def OTHERS : Bool := ${others}
/-- is only who could be sent now in line? -/
def READY : Bool := ${ready}
/-- does the number of sends stay while the fees wait and there is no place? -/
def KEPT : Bool := ${kept}
end Turns
`);
