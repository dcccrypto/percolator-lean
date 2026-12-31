// The whole of `claim` in our faucet (percolator-launch, app/app/api/lean/faucet/core.ts), through awaitproof:  node faucet.ts <awaitproof> <percolator-launch> [mutant]  writes Faucet/After.lean.
// The tool can't take the text as it is, so it is changed in the places listed here, each of which has to be there exactly once (or as often as it says).
import fs from 'node:fs'; import path from 'node:path'; import { pathToFileURL } from 'node:url';
const [tool, launch, mutant = ''] = process.argv.slice(2), load = (f: string) => import(pathToFileURL(path.resolve(tool, 'tool', f)).href);
const ts = (await load('node_modules/typescript/lib/typescript.js')).default, { Refused, translate } = await load('overlapping.ts');
const name = 'After', repo = path.resolve(launch), app = path.join(repo, 'app'), F = 'app/api/lean/faucet/core.ts';
let live = fs.readFileSync(path.join(app, F), 'utf8');
// what the proof has to notice: tickets that can't be read let a claim through
if (mutant === 'unread') { const a = 'if (opts.durable && !slot) {'; if (live.split(a).length !== 2) throw new Error('not there once: ' + a); live = live.replace(a, 'if (opts.durable && !slot && w === "") {'); } else if (mutant) throw new Error(`no mutant ${mutant}`);
const slotCall = /const slot = opts\.durable \? await takeSlot\(([^)]*)\) : null;/.exec(live)?.[0] ?? '';
const CHANGES: [why: string, from: string, to: string, times?: number][] = [
  ['the chain is given to a function that gives back the handler', `export async function claim(
  conn: Connection, key: Keypair, walletStr: string, mintStr: string,
  send: (conn: Connection, tx: Transaction, key: Keypair) => Promise<string>, now = Date.now(),
  opts: { durable?: boolean; ip?: string | null } = {},
): Promise<FaucetResult> {`, `declare function asRead<T>(x: T): T;
export interface Chain { look(): Promise<void>; send(wallet: string, slot: Slot | null, tx: Transaction): Promise<string> }
export function claim(o: { chain: Chain }) { const read = async <T,>(x: T): Promise<T> => { await o.chain.look(); const seen = asRead(x); return seen; }; const one = async (
  conn: Connection, key: Keypair, walletStr: string, mintStr: string, now: number,
  opts: { ip?: string | null },
): Promise<FaucetResult> => {`],
  ['the route always asks for the shared limits', 'opts.durable', 'true', live.split('opts.durable').length - 2],
  ['`takeSlot` reads the tickets: its answer goes through `read`, which changes nothing, so that the Lean side can say what it can be and the tool follows what is done with it', slotCall, slotCall.replace('const slot = opts.durable ? ', 'const looked = ').replace(' : null;', ', slot = await read(looked);')],
  ['the one place that sends says for whom and with which tickets', 'signature = await send(conn, tx, key); break;', 'signature = await o.chain.send(w, slot, tx);'],
  ['the tool takes no `finally`; this one takes a mark out of a set in memory, and whatever is read of that set the translated text lets be anything', '  } finally { open.delete(w); }', '  }'],
  ['one try: a next try is like a next claim, and there can be any number of those', 'for (let tries = 1; ; tries++) {', 'const tries = 1 as number; {'],
];
let text = live;
for (const [why, from, to, times = 1] of [CHANGES[2], ...CHANGES.filter((_, i) => i !== 2)]) { const n = from ? text.split(from).length - 1 : 0; if (n !== times) throw new Error(`${why}: there ${n} times, not ${times}`); text = text.split(from).join(to); }
text = text.trimEnd().replace(/\}$/, '};\nreturn async (conn: Connection, key: Keypair, walletStr: string, mintStr: string, now: number, opts: { ip?: string | null }) => one(conn, key, walletStr, mintStr, now, opts);\n}\n');
// TypeScript has to accept the changed text: that is what says that no refusal ("wallet", "hour", "caller") reaches the sending
const conf = ts.parseJsonConfigFileContent(ts.readConfigFile(path.join(app, 'tsconfig.json'), ts.sys.readFile).config, ts.sys, app), host = ts.createCompilerHost(conf.options), real = host.getSourceFile.bind(host), at = path.join(app, F);
host.getSourceFile = (f: string, v: any, ...r: any[]) => (path.resolve(f) === at ? ts.createSourceFile(f, text, v, true) : (real as any)(f, v, ...r));
const program = ts.createProgram([at], { ...conf.options, noEmit: true, incremental: false }, host), errors = ts.getPreEmitDiagnostics(program, program.getSourceFile(at)!);
if (errors.length) { console.error(ts.formatDiagnostics(errors, { getCurrentDirectory: () => app, getCanonicalFileName: (f) => f, getNewLine: () => '\n' })); process.exit(1); }
fs.writeFileSync(path.join(import.meta.dirname, 'Faucet', `${name}.core.ts.txt`), text);
const settings = path.join(import.meta.dirname, `${name}.json`);
fs.writeFileSync(settings, JSON.stringify({ root: path.relative(import.meta.dirname, app), files: [F], wholeProgram: ['app/api/lean/faucet'], entry: { file: F, function: 'claim' }, namespace: `Faucet.${name}`, out: `Faucet/${name}.lean`, import: 'Faucet.Chain', types: {}, options: {}, effects: { 'o.chain.look': 'look', 'o.chain.send': `send${name}` }, effectArgs: { 'o.chain.send': [0, 1] }, guarded: {}, owner: [], paid: {}, runsOnce: {}, known: { asRead: { lean: 'takeSlot o', type: 'Val', fields: {} } }, quiet: [] }, null, 1));
try { const { lean, report } = translate(settings, (f) => (f === F ? text : undefined)); fs.writeFileSync(path.join(import.meta.dirname, 'Faucet', `${name}.lean`), lean); console.log(name + ': ' + report.join('\n  ')); }
catch (e) { if (!(e instanceof Refused)) throw e; console.error('REFUSED ' + e.message); process.exit(1); }
