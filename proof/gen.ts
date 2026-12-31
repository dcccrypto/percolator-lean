// The rules of our order servers and robots that a wrong number or two calls at once could break, from their own files, through awaitproof's formulas.
//   node gen.ts <awaitproof> <rules.ts> <strike.ts> <out folder> [mutant]
// The tool can't take the text as it is. Every rule is cut out by what stands around it (exactly once), and changed only in the places listed, each of which has to be there.
import fs from 'node:fs'; import path from 'node:path'; import { pathToFileURL } from 'node:url';
const [tool, rulesFile, strikeFile, out, mutant = ''] = process.argv.slice(2), { formulas } = await import(pathToFileURL(path.resolve(tool, 'tool/formulas.ts')).href);
let rules = fs.readFileSync(rulesFile, 'utf8'), server = fs.readFileSync(path.join(path.dirname(rulesFile), 'server.ts'), 'utf8'), strike = fs.readFileSync(strikeFile, 'utf8');
const once = (text: string, from: string, to: string, times = 1) => { const n = text.split(from).length - 1; if (n !== times) throw new Error(`there ${n} times, not ${times}: ${from}`); return text.split(from).join(to); };
// what the proof has to notice: each of these makes the claims false
const MUTANTS: Record<string, () => void> = {
  after: () => { rules = once(rules, 'y.o.madeSlot > x.o.lastSlot', 'y.o.madeSlot >= x.o.lastSlot'); },
  live: () => { rules = once(rules, 'g.seen + ord.FRESH_SLOTS >= slot', 'g.seen + ord.FRESH_SLOTS > slot'); },
  before: () => { rules = once(rules, '? { s: e.s, out: e.out } : e.before;', '? { s: e.s, out: e.out } : undefined;'); },
  start: () => { rules = once(rules, 's.o.madeSlot <= this.startSlot', 's.o.madeSlot < this.startSlot - 1n'); },
  since: () => { server = once(server, 'const START = ord.FRESH_SLOTS + 4n, since', 'const START = ord.FRESH_SLOTS + 3n, since'); },
  kept: () => { rules = once(rules, 'if (b) { b.gave ||= gave; return true; }', 'if (b) { return true; }'); },
  strike: () => { strike = once(strike, 'out < 3', 'out < 2'); },
  seen: () => { rules = once(rules, 'other.seen < mine.seen ? other.seen : mine.seen', 'mine.seen'); },
};
if (mutant) (MUTANTS[mutant] ?? (() => { throw new Error(`no mutant ${mutant}`); }))();
const cut = (text: string, from: string, to: string) => { const [, rest, more] = text.split(from); if (rest === undefined || more !== undefined) throw new Error(`not there once: ${from}`); const i = rest.indexOf(to); if (i < 0) throw new Error(`no end: ${to}`); return rest.slice(0, i); };
const change = (text: string, ...c: [string, string, number?][]) => c.reduce((t, [a, b, n]) => once(t, a, b, n), text);

const after = cut(rules, 'export const after = (y: Signed, x: Signed) => ', ';');
const live = change(cut(rules, 'private live(e: Held, slot: bigint, now: number) { return ', '; }'), ['e.out.some((g) => ', '!e.out.every((g) => !('], ['ord.FRESH_SLOTS', 'FRESH_SLOTS']) + ')'; // "one of them" is "not: none of them"
const alive = change(cut(rules, 'private alive(e: Entry, slot: bigint, now: number) { return ', '; }'), ['!e.dead', 'e.dead === 0n'], ['this.live(e,', 'live(e.held,']);
const blocks = cut(rules, 'private blocks(e: Entry, s: Signed, slot: bigint, now: number): Signed | undefined {', '\n  }');
const [shares, itself, before] = (() => { const m = /^\s*const shares = \(x: Signed\) => (.*?); if \((.*?)\) return e\.s; return (.*) \? e\.before\.s : undefined;$/.exec(blocks); if (!m) throw new Error('blocks: not as it was'); return m.slice(1); })();
const stands = change(cut(rules, 'const r = this.blocks(e, s, slot, arrived) ?? (', ' ? e.s : undefined); if (r) throw new No("number"'), ['after(e.s, s)', 'after(e.held.s, s)'], ['this.alive(', 'alive(']);
const next = change(cut(rules, 'this.refuse(e.s, OVER); before = ', ';'), ['this.live(e,', 'live(e.held,'], ['? { s: e.s, out: e.out } :', '? [e.held] :'], ...(mutant === 'before' ? [[': undefined', ': []'] as [string, string]] : []));
const form = cut(rules, '  form(s: Signed, slot: bigint, ahead = AHEAD) {\n', '\n  }').split('\n').filter((l) => !l.includes('s.o.resting')).map((l) => { const m = /^\s*if \((.*)\) throw new No\("\w+", "[^"]*"\);/.exec(l); if (!m) throw new Error('form: ' + l); return `  if (${m[1].replace('this.startSlot', 'startSlot')}) return false;`; });
if (form.length !== 5) throw new Error('form: another number of rules');
const never = cut(rules, '  never(s: Signed) { ', ' }\n'); if (never !== 'const e = this.open.get(idOf(s.o)); if (e && same(e.s, s)) return !!e.dead && !e.gave; const b = this.buried.get(whole(s)); return !!b && !b.gave;') throw new Error('never: not as it was');
// what `bury` does with one that is there already; 0 and 1 stand for false and true
const kept = cut(rules, 'b = this.buried.get(k); if (b) { ', 'return true; }').trim(); if (kept !== '' && kept !== 'b.gave ||= gave;') throw new Error('bury: not as it was');
const cleanOpen = cut(rules, 'new No("over", "no price came in time")); if (', ') this.open.delete(id)'), cleanBuried = cut(rules, 'for (const [k, b] of this.buried) if (', ') { this.buried.delete(k)');
const start = change(cut(server, 'const START = ', ', since = '), ['ord.FRESH_SLOTS', 'FRESH_SLOTS']); if (!server.includes('return answered > slot + START ? answered : slot + START; };')) throw new Error('since: not as it was');
const consts = Object.fromEntries((['AHEAD', 'LEFT'] as const).map((n) => [n, cut(rules, `export const ${n} = `, ';')]));
const keep = cut(rules, 'export const KEEP_MS = ', ','), liveMs = cut(rules, 'LIVE_MS = ', ';');

const number = `// Written by gen.ts out of orders-server/rules.ts
export interface Order { name: bigint; madeSlot: bigint; lastSlot: bigint }
export interface Signed { o: Order }
export interface Given { tx: bigint; seen: bigint; at: bigint }
export interface Held { s: Signed; out: readonly Given[] }
export interface Entry { held: Held; dead: bigint; gave: bigint; arrived: bigint; before: readonly Held[] }
export interface Buried { s: Signed; gave: bigint; at: bigint }
const FRESH_SLOTS = 10n, AHEAD = ${consts.AHEAD}, LEFT = ${consts.LEFT}, LIVE_MS = ${liveMs}n, KEEP_MS = ${keep}n;
export const same = (x: Signed, y: Signed) => x.o.name === y.o.name && x.o.madeSlot === y.o.madeSlot && x.o.lastSlot === y.o.lastSlot;
export const after = (y: Signed, x: Signed) => ${after};
export const live = (e: Held, slot: bigint, now: bigint) => ${live};
export const alive = (e: Entry, slot: bigint, now: bigint) => ${alive};
export const shares = (s: Signed, x: Signed) => ${shares};
export const blocks = (e: Entry, s: Signed, slot: bigint, now: bigint) => {
  if (${change(itself, ['this.alive(', 'alive('], ['shares(e.s)', 'shares(s, e.held.s)'])}) return true;
  return !e.before.every((b) => !(${change(before, ['e.before && ', ''], ['this.live(e.before,', 'live(b,'], ['shares(e.before.s)', 'shares(s, b.s)'])}));
};
export const stands = (e: Entry, s: Signed, slot: bigint, arrived: bigint) => blocks(e, s, slot, arrived) || (${stands});
export const next = (e: Entry, slot: bigint, arrived: bigint) => ${next};
export const form = (startSlot: bigint, s: Signed, slot: bigint, ahead: bigint) => {
${form.join('\n')}
  return true;
};
export const formTake = (startSlot: bigint, s: Signed, slot: bigint) => form(startSlot, s, slot, AHEAD);
export const formCome = (startSlot: bigint, s: Signed, slot: bigint) => form(startSlot, s, slot, FRESH_SLOTS);
export const since = (slot: bigint) => slot + (${start});
export const known = (v: readonly Buried[], s: Signed) => !v.every((b) => !same(b.s, s));
export const neverOpen = (e: Entry) => e.dead !== 0n && e.gave === 0n;
export const neverBuried = (v: readonly Buried[], s: Signed) => { const b = v.find((b) => same(b.s, s)); if (!b) return false; return b.gave === 0n; };
export const keptGave = (was: bigint, gave: bigint) => ${kept ? '(was !== 0n ? was : gave)' : '(was)'};
export const openOver = (e: Entry, slot: bigint, now: bigint) => ${change(cleanOpen, ['e.s.o.', 'e.held.s.o.'])};
export const buriedStays = (v: readonly Buried[], slot: bigint, now: bigint) => v.filter((b) => !(${change(cleanBuried, ['b.last', 'b.s.o.lastSlot'])}));
export const notFell = (v: readonly Given[], tx: bigint) => v.filter((g) => g.tx !== tx);
`;
// strike: whole numbers for any finite ones, since they are only compared; \`far\` for Infinity; the turn \`out\` written three times; no answer (undefined) is a throw
if (!/^ {2}let lo = -Infinity, hi = Infinity;\n {2}for \(let out = 0; out < [23]; out\+\+\) \{ const rest = said\.flatMap\(\(x, i\) => \(i === out \? \[\] : x\)\); if \(!rest\.length\) return undefined; lo = Math\.max\(lo, Math\.min\(\.\.\.rest\)\); hi = Math\.min\(hi, Math\.max\(\.\.\.rest\)\); \}\n {2}return \{ lo, hi \};$/m.test(strike)) throw new Error('strike: not as it was');
const turns = strike.includes('out < 3') ? 3 : 2, last = turns;
const price = `// Written by gen.ts out of price/strike.ts
export type Words = readonly bigint[];
export const least = (v: Words, far: bigint) => v.reduce((m, x) => (x < m ? x : m), far);
export const most = (v: Words, far: bigint) => v.reduce((m, x) => (x > m ? x : m), -far);
export const strike = (a: Words, b: Words, c: Words, far: bigint) => {
  const lo0 = -far, hi0 = far;
${[['b', 'c'], ['a', 'c'], ['a', 'b']].slice(0, turns).map(([x, y], i) => `  const rest${i + 1} = [${x}, ${y}].flatMap((x) => x);\n  if (rest${i + 1}.length === 0) throw new Error("nobody is left");\n  const low${i + 1} = least(rest${i + 1}, far), high${i + 1} = most(rest${i + 1}, far), lo${i + 1} = low${i + 1} > lo${i} ? low${i + 1} : lo${i}, hi${i + 1} = high${i + 1} < hi${i} ? high${i + 1} : hi${i};`).join('\n')}
  return { lo: lo${last}, hi: hi${last} };
};
`;
const termsBody = cut(rules, 'opens_ = !o.reduceOnly): Words | undefined {\n', '\n}').replace(/ \/\/ .*$/, ''), sign = 'if (f.seen > e.pxSlot + (strict ? 0n : 2n) || f.seen + ord.FRESH_SLOTS < me.slot + 1n || f.seen < e.s.o.madeSlot'; cut(rules, sign, ' ||');
const words = `// Written by gen.ts out of orders-server/rules.ts
export interface Order { madeSlot: bigint }
export interface Words { seen: bigint; cap: bigint }
const FRESH_SLOTS = 10n;
export const terms = (o: Order, mine: Words, other: Words, slot: bigint, opens_: boolean) => {
${change(termsBody, ['ord.FRESH_SLOTS', 'FRESH_SLOTS'], ['  return ', '  if ('], [' ? { seen, cap } : undefined;', ') return { seen, cap };\n  throw new Error("nothing");'])}
};
/** what \`coSign\` asks of the slot and the limit */
export const signs = (seen: bigint, cap: bigint, o: Order, pxSlot: bigint, slot: bigint, limit: bigint, opens_: boolean, strict: boolean) =>
  !(cap > limit) && !(opens_ && cap * 2n < limit) && !(${change(sign.slice(4), ['f.seen', 'seen', 3], ['e.pxSlot', 'pxSlot'], ['ord.FRESH_SLOTS', 'FRESH_SLOTS'], ['me.slot', 'slot'], ['e.s.o.', 'o.'])});
`;
for (const [n, l] of [['CAP', 'if (f.cap > me.cap) throw'], ['HALF', 'if (opens(e.s.o, me.pos) && f.cap * 2n < me.cap) throw']]) if (rules.split(l).length !== 2) throw new Error(`coSign: ${n} not as it was`);

fs.mkdirSync(out, { recursive: true });
const write = (name: string, text: string, records: string[], functions: string[]) => {
  fs.writeFileSync(path.join(out, `${name}.src.ts`), text); const conf = path.join(out, `${name}.json`);
  fs.writeFileSync(conf, JSON.stringify({ root: '.', file: `${name}.src.ts`, functions, namespace: `Ours.${name}`, out: `${name}.lean`, imports: ['Ours.Records'], records: Object.fromEntries(records.map((r) => [r, `Ours.${name === 'Words' ? 'W' : ''}${r}`])), from: name === 'Strike' ? 'price/strike.ts, by gen.ts' : 'orders-server/rules.ts, by gen.ts' }));
  const { lean, report } = formulas(conf); fs.writeFileSync(path.join(out, `${name}.lean`), lean); console.log(name, report.join('; ').slice(0, 300));
};
write('Number', number, ['Order', 'Signed', 'Given', 'Held', 'Entry', 'Buried'], ['same', 'after', 'live', 'alive', 'shares', 'blocks', 'stands', 'next', 'form', 'formTake', 'formCome', 'since', 'known', 'neverOpen', 'neverBuried', 'keptGave', 'openOver', 'buriedStays', 'notFell']);
write('Strike', price, [], ['least', 'most', 'strike']);
write('Words', words, ['Order', 'Words'], ['terms', 'signs']);
