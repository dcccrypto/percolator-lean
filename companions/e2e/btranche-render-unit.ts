/**
 * RENDER CHECK of the BufferTranche client text (lane beta/bt-text, council lean-buffertranche-r13 MED-1 / LOW-2). No chain, no network.
 * The prose lock (ci/btranche_claims.py) reads the client SOURCE: it proves that every string literal is registered and that each REQUIRED
 * disclosure occurs inside some literal. It does not run the client, so a literal that is never shown (the line is dropped, spliced out or
 * overwritten before `return lines`) and text built without a literal (String.fromCharCode, a decoded blob, a concatenation of pieces without a letter)
 * pass it. This file runs the real exported functions that build user-facing text over scenarios and asserts, on what they RENDER:
 *   (a) every client entry of ci/btranche-required.txt appears in the rendered output of each scenario that must show it
 *       (and the two allowFreeze entries do not appear in the scenarios of the other case);
 *   (b) every rendered line equals a string / template literal of the text-building functions of client/btranche.ts (fmtUnits, trancheDisclosure,
 *       mintLines, depositSenior, stakerDeposit) filled with values, and that literal's text is a registered `str` row of ci/btranche-prose.tsv.
 *       No unregistered text may be rendered. The values that fill a `${...}` hole are restricted: numbers, the refusal names of `mintQuote`, the
 *       nested literals of the hole's own expression, and (for the `problems.join` of stakerDeposit) the caller's own problem strings.
 *   (c) the top-level literals of trancheDisclosure and mintLines are each rendered by at least one scenario (a literal that no scenario reaches is listed);
 *   (d) r16: the staker path's deposit words (minJunior, minShares) equal an independent model of the program's rule on every v7 scenario.
 * r16 (pre-review F1): each scenario is rendered over a grid of slot / gate / pool / gain-split / share-count inputs (see GRID). Only those inputs are
 * checked: text or words that depend on an input outside the grid are not (the CODE rows of the prose lock make any client code edit a lock diff).
 * Paths are relative to this file, so ci/check-btranche-client-unit.sh can run it on a patched temp copy (the P1 negative tests).
 * Run: $TSX e2e/btranche-render-unit.ts   (exit 0 = all rows ok)
 */
import * as fs from "node:fs";
import * as path from "node:path";
import * as ts from "typescript";
import { Keypair } from "@solana/web3.js";
import { stakerQuoteOf, stakerDeposit, depositSenior, mintQuote, mintLines, GATE, type TrEnv, type MintBooks, type PoolState } from "../client/btranche.js";

const HERE = path.dirname(path.resolve(process.argv[1]));
const CLIENT = path.join(HERE, "..", "client", "btranche.ts");
const LOCK = path.join(HERE, "..", "ci", "btranche-prose.tsv");
const REQUIRED = path.join(HERE, "..", "ci", "btranche-required.txt");
const rows: { id: string; ok: boolean }[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const norm = (s: string) => s.replace(/\s+/g, " ").trim();
const coll = (s: string) => s.replace(/\s+/g, " ");

// ---------------------------------------------------------------- the literals of the text-building functions, as matchers
const TEXT_FUNCS = ["fmtUnits", "trancheDisclosure", "mintLines", "depositSenior", "stakerDeposit"];
const COVERED_FUNCS = ["trancheDisclosure", "mintLines"];
const src = fs.readFileSync(CLIENT, "utf8");
const sf = ts.createSourceFile("btranche.ts", src, ts.ScriptTarget.ES2022, true);
const REFUSALS = "zero-shares|wiped-out|deficit-open|price-guard|below-dead-shares|junior-cushion|market-not-active|below-min-deposit|pool-rounding";
const VAL = "-?[0-9]+(?:\\.[0-9]+)?(?: atoms)?";
const esc = (s: string) => coll(s).replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
const isLit = (n: ts.Node): n is ts.StringLiteral | ts.NoSubstitutionTemplateLiteral | ts.TemplateExpression => ts.isStringLiteral(n) || ts.isNoSubstitutionTemplateLiteral(n) || ts.isTemplateExpression(n);
function pat(n: ts.Node, fn: ts.FunctionDeclaration): string {
  if (ts.isParenthesizedExpression(n) || ts.isAsExpression(n) || ts.isNonNullExpression(n)) return pat(n.expression, fn);
  if (ts.isStringLiteral(n) || ts.isNoSubstitutionTemplateLiteral(n)) return esc(n.text);
  if (ts.isTemplateExpression(n)) return esc(n.head.text) + n.templateSpans.map((s) => `(?:${pat(s.expression, fn)})${esc(s.literal.text)}`).join("");
  if (ts.isConditionalExpression(n)) return `(?:${pat(n.whenTrue, fn)}|${pat(n.whenFalse, fn)})`;
  if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.PlusToken && (isLit(n.left) || isLit(n.right) || ts.isParenthesizedExpression(n.left) || ts.isParenthesizedExpression(n.right) || ts.isBinaryExpression(n.left)))
    return pat(n.left, fn) + pat(n.right, fn);
  const t = n.getText();
  if (/\.refusal$/.test(t)) return REFUSALS;
  if (/problems\.join\(/.test(t)) return ".+";
  if (ts.isIdentifier(n)) {   // a local const whose initializer is made of literals (mintLines: `price`)
    let init: ts.Expression | undefined;
    const walk = (x: ts.Node) => { if (ts.isVariableDeclaration(x) && ts.isIdentifier(x.name) && x.name.text === t && x.initializer) init = x.initializer; ts.forEachChild(x, walk); };
    walk(fn);
    if (init && (isLit(init) || ts.isConditionalExpression(init))) return pat(init, fn);
  }
  return VAL;
}
const inConst = (n: ts.Node) => { for (let x = n.parent; x && !ts.isFunctionDeclaration(x) && !ts.isBlock(x); x = x.parent) if (ts.isVariableDeclaration(x)) return !(x.initializer && ts.isArrayLiteralExpression(x.initializer)); return false; };
interface Lit { fn: string; line: number; raw: string; re: RegExp; top: boolean }   // top: not the initializer of a local const (those are rendered through a hole of another literal)
const lits: Lit[] = [];
for (const st of sf.statements) {
  if (!ts.isFunctionDeclaration(st) || !st.name || !TEXT_FUNCS.includes(st.name.text) || !st.body) continue;
  const fn = st;
  const visit = (n: ts.Node) => {
    if (isLit(n)) {
      const t = n.getText();
      const parentEq = ts.isBinaryExpression(n.parent) && [ts.SyntaxKind.EqualsEqualsEqualsToken, ts.SyntaxKind.ExclamationEqualsEqualsToken, ts.SyntaxKind.EqualsEqualsToken, ts.SyntaxKind.ExclamationEqualsToken].includes(n.parent.operatorToken.kind);
      const raw = norm(t.slice(1, -1).replace(/\\\n/g, ""));
      if (/[A-Za-z]/.test(raw) && !parentEq)
        lits.push({ fn: fn.name!.text, line: sf.getLineAndCharacterOfPosition(n.getStart()).line + 1, raw, re: new RegExp(`^${pat(n, fn)}$`), top: !inConst(n) });
      return;   // nested literals of a `${...}` hole belong to the outer literal's pattern
    }
    ts.forEachChild(n, visit);
  };
  ts.forEachChild(fn.body, visit);
}
const lockRows = new Set(fs.readFileSync(LOCK, "utf8").split("\n").map((l) => l.split("\t")).filter((p) => p.length === 4 && p[0] === "client/btranche.ts" && p[1] === "str").map((p) => p[3]));
const unregistered = lits.filter((l) => !lockRows.has(l.raw));
check("r0.literals-registered", lits.length > 20 && unregistered.length === 0,
  `${lits.length} text literals in ${TEXT_FUNCS.join(", ")}; ${unregistered.length} are not a str row of ci/btranche-prose.tsv${unregistered.length ? ": " + unregistered.map((l) => `:${l.line} ${l.raw.slice(0, 50)}`).join(" | ") : ""}`);

// ---------------------------------------------------------------- scenarios: real exports, synthetic readTranche views
const k = () => Keypair.generate().publicKey;
const D = 40n, W = 10n;
const cfgKey = k();
const env: TrEnv = { prog: k(), cfg: cfgKey, staging: k(), imReceipt: k(), pool: k(), dex: k(), market: k(), mint: k(), dexVault: k(), tokenProgram: k(), imProg: k(), percProg: k() };
type VO = { version?: number; jv?: bigint; jPending?: bigint; jUnlock?: bigint; sv?: bigint; claim?: bigint; seniorShares?: bigint; now?: bigint; allowFreeze?: number | null; decimals?: number | null; exitMode?: bigint;
  gate?: number; foreignShares?: bigint; seniorGainBps?: bigint; V?: bigint; poolState?: PoolState };
function view(o: VO = {}) {
  const cfg = { version: o.version ?? 7, jv: o.jv ?? 39_999_000n, jPending: o.jPending ?? 0n, jUnlock: o.jUnlock ?? 0n, sv: o.sv ?? 100_000_000n, seniorShares: o.seniorShares ?? 100_000_000n,
    exitDelay: D, exitWindow: W, exitMode: o.exitMode ?? 0n, juniorMinBps: 2000n, seniorGainBps: o.seniorGainBps ?? 8000n } as any;
  cfg.claim = o.claim ?? cfg.sv; cfg.jclaim = cfg.jv;
  const V = o.V ?? cfg.sv + cfg.jv, poolState = o.poolState ?? { imShares: V, totalShares: V + 1_000n, buffer: V + 1_000n };   // a pool share is worth 1 atom
  return { cfg, V, poolState, foreignShares: o.foreignShares ?? 7n, now: o.now ?? 1_000n, gate: o.gate ?? GATE.flat, allowFreeze: o.allowFreeze, decimals: o.decimals === undefined ? 6 : o.decimals } as any;
}
const quote = (o: VO) => stakerQuoteOf(cfgKey, view(o), []);
const NOTICE = { jPending: 9_999_000n, jUnlock: 1_090n };
// r16 (pre-review F1): every base scenario is rendered over a GRID of the inputs the text does not otherwise depend on, so a line dropped or added only
// on another slot, gate, pool size, gain split or share count is seen: gate flat / open / final; the slot (and the notice's jUnlock with it, so a
// notice stays usable / expired) shifted by 0, 380 000 000 (a real cluster slot) and 2^62; direct IM shares 0 / 7 / 10^12; seniorGainBps 0 / 8000 /
// 10000; senior shares as given / 1000 (dead shares only) / 1001. 243 variants per base scenario. Inputs outside the grid are not checked.
const GRID = { gate: [GATE.flat, GATE.open, GATE.final], off: [0n, 380_000_000n, 2n ** 62n], fs: [0n, 7n, 10n ** 12n], sgb: [0n, 8000n, 10000n], ss: [undefined, 1000n, 1001n] };
interface Sc { lines: string[]; version: number; af: number | null | undefined; notice: boolean; base: string; o: VO }
const sc: Record<string, Sc> = {};
const variants = (o: VO): [string, VO][] => {
  const out: [string, VO][] = [];
  for (const gate of GRID.gate) for (const off of GRID.off) for (const fs of GRID.fs) for (const sgb of GRID.sgb) for (const ss of GRID.ss)
    out.push([`|g${gate}|o${off}|f${fs}|s${sgb}|ss${ss ?? "-"}`, { ...o, gate, foreignShares: fs, seniorGainBps: sgb, seniorShares: ss ?? o.seniorShares, now: (o.now ?? 1_000n) + off,
      jUnlock: o.jUnlock === undefined ? undefined : o.jUnlock + off }]);
  return out;
};
const add = (name: string, o: VO) => { for (const [suf, ov] of variants(o)) { const q = quote(ov); sc[name + suf] = { lines: q.disclosure, version: q.version, af: o.allowFreeze, notice: (o.jPending ?? 0n) > 0n, base: name, o: ov }; } };
add("v7-af1", { allowFreeze: 1 });
// r16d (council lean-checklist-buffertranche-r1 F5): books that differ from the buffer (a charged loss of 25 no operation has settled); named v7x so the v7 deposit-word model (V = sv + jv) skips it
add("v7x-unsynced", { allowFreeze: 1, V: 115_000_000n });
add("v7-af0", { allowFreeze: 0 });
add("v7-af-unread", { allowFreeze: undefined });
add("v7-af-null", { allowFreeze: null });
add("v7-af1-notice", { allowFreeze: 1, ...NOTICE, now: 1_000n });
add("v7-af0-notice-usable", { allowFreeze: 0, ...NOTICE, now: 1_100n });
add("v7-af1-notice-expired", { allowFreeze: 1, ...NOTICE, now: 1_141n });
add("v7-dec9", { allowFreeze: 1, decimals: 9, jv: 39_999_000_000n, sv: 100_000_000_000n });
add("v7-dec0", { allowFreeze: 1, decimals: 0, jv: 39n, sv: 100n });
add("v7-dec-unread", { allowFreeze: 1, decimals: null });
add("v6-af1", { version: 6, allowFreeze: 1 });
add("v6-af0-notice", { version: 6, allowFreeze: 0, ...NOTICE });
add("v5-af1", { version: 5, allowFreeze: 1 });
add("v5-af1-notice", { version: 5, allowFreeze: 1, ...NOTICE });
add("v4-live", { version: 4, allowFreeze: 1 });
add("v4-strict", { version: 4, allowFreeze: 1, exitMode: 1n });
const v7 = Object.keys(sc).filter((s) => s.startsWith("v7-"));

// mintLines over every refusal and the reseed
const DEAR: PoolState = { imShares: 139n, totalShares: 14_999n, buffer: 149_990_000n };   // a pool share is worth 10000 atoms
const books = (sv: bigint, claim: bigint, jv: bigint, ss: bigint, dec: number | null = 6): MintBooks => ({ L: { sv, claim, jv, jclaim: jv }, seniorShares: ss, decimals: dec });
const mlCases: [string, MintBooks, bigint][] = [
  ["ok", books(100_000_000n, 100_000_000n, 39_999_000n, 100_000_000n), 60_000_000n],
  ["ok-dec-unread", books(100_000_000n, 100_000_000n, 39_999_000n, 100_000_000n, null), 60_000_000n],
  ["reseed", books(0n, 0n, 39_999_000n, 0n), 5_000_000n],
  ["below-dead-shares", books(0n, 0n, 39_999_000n, 0n), 500n],
  ["wiped-out", books(0n, 0n, 39_999_000n, 5_000n), 1_000_000n],
  ["deficit-open", books(900_000_000n, 1_000_000_000n, 39_999_000n, 1_000_000_000n), 50_000_000n],
  ["zero-shares", books(1_000_000_000n, 1_000_000_000n, 39_999_000n, 1_001n), 1n],
  ["price-guard", books(1_000_000_000_000n, 1_000_000_000_000n, 400_000_000_000n, 1_001n), 1_990_000_000n],
  ["pool-rounding", { ...books(100_000_000n, 100_000_000n, 39_999_000n, 100_000_000n), pool: DEAR }, 1_009_999n],
  ["market-not-active", { ...books(100_000_000n, 100_000_000n, 39_999_000n, 100_000_000n), open: false }, 1_000_000n],
  ["below-min-deposit", { ...books(100_000_000n, 100_000_000n, 39_999_000n, 100_000_000n), minDeposit: 1_000n }, 999n],
];
const mlLines: Record<string, string[]> = {};
for (const [n, b, c] of mlCases) mlLines[n] = mintLines(mintQuote(b, c), c);
for (const [n, b, c] of mlCases.filter(([n]) => n === "pool-rounding" || n === "deficit-open")) mlLines[`own-${n}`] = mintLines(mintQuote(b, c), c, 1n);
check("r1.mintLines-refusals-reached", ["below-dead-shares", "wiped-out", "deficit-open", "zero-shares", "price-guard", "pool-rounding", "market-not-active", "below-min-deposit"].every((r) => mlLines[r][0].includes(`(${r})`)) && mlLines.reseed[1].includes("1000 dead shares") && mlLines.ok.length === 2,
  "mintLines scenarios reach the eight refusals, the reseed line and the plain line");

// error texts of the staker path (thrown, shown by the app)
const errs: string[] = [];
const msg = (f: () => unknown) => { try { f(); errs.push("NO THROW"); } catch (e) { errs.push(String((e as Error).message)); } };
const a0 = { receipt: k(), freshReceipt: true, owner: k(), sourceToken: k(), amount: 1_000_000n };
const q7 = quote({ allowFreeze: 1 });
msg(() => stakerDeposit(env, stakerQuoteOf(cfgKey, view(), ["pins.imProg != expected"]), a0));
msg(() => stakerDeposit({ ...env, cfg: k() }, q7, a0));
msg(() => stakerDeposit(env, { ...q7, disclosure: [] }, a0));
msg(() => stakerDeposit(env, quote({ ...NOTICE, now: 1_100n }), a0));
msg(() => stakerDeposit(env, q7, { ...a0, slippageBps: 10_000n }));
msg(() => stakerDeposit(env, stakerQuoteOf(cfgKey, view({ seniorShares: 1_001n, sv: 1_000_000_000_000n, jv: 400_000_000_000n }), []), { ...a0, amount: 1_990_000_000n }));
msg(() => stakerDeposit(env, stakerQuoteOf(cfgKey, view({ sv: 0n, claim: 0n, seniorShares: 5_000n }), []), a0));
msg(() => stakerDeposit(env, stakerQuoteOf(cfgKey, view({ sv: 900_000_000n, claim: 1_000_000_000n, seniorShares: 1_000_000_000n }), []), a0));
msg(() => stakerDeposit(env, quote({ poolState: DEAR }), { ...a0, amount: 1_009_999n }));
msg(() => depositSenior(env, a0 as any));
msg(() => depositSenior(env, { ...a0, minJunior: 0n } as any));
check("r2.error-texts-reached", errs.length === 11 && !errs.includes("NO THROW"), `${errs.length} thrown texts of stakerDeposit / depositSenior`);

// ---------------------------------------------------------------- (b) every rendered line is a registered literal filled with values
const rendered: { where: string; line: string }[] = [];
for (const [n, s] of Object.entries(sc)) for (const l of s.lines) rendered.push({ where: n, line: l });
for (const [n, ls] of Object.entries(mlLines)) for (const l of ls) rendered.push({ where: "mintLines:" + n, line: l });
for (const e of errs) rendered.push({ where: "error", line: e });
const hit = new Set<Lit>();
const unmatched = rendered.filter(({ line }) => { const m = lits.filter((l) => l.re.test(coll(line))); m.forEach((x) => hit.add(x)); return m.length === 0; });
check("r3.every-rendered-line-is-registered", rendered.length > 100 && unmatched.length === 0,
  `${rendered.length} rendered lines (${Object.keys(sc).length} disclosure scenarios = ${new Set(Object.values(sc).map((x) => x.base)).size} base x ${variants({}).length} grid, ${mlCases.length} mintLines cases, ${errs.length} errors); ${unmatched.length} match no registered literal${unmatched.length ? ": " + unmatched.map((u) => `[${u.where}] ${u.line.slice(0, 90)}`).join(" | ") : ""}`);

// (a) REQUIRED entries are shown where they must be
const req = fs.readFileSync(REQUIRED, "utf8").split("\n").filter((l) => l.trim() && !l.startsWith("#"));
const clientReq = req.filter((l) => !l.startsWith("design:")), designReq = req.filter((l) => l.startsWith("design:"));
const ALL_V7 = new Set(["on a dex created with allowFreeze 1", "the quote-token issuer can freeze or move the tokens", "which can be a loss as well as a delay", "the tranche's staging account",
  "docs/btranche-design.md section 8.1 (EXIT-LIVENESS)", "docs/btranche-design.md section 7.1 (JUNIOR-RELEASE)", "Core charges to the buffer is taken from the junior first", "not a promise that no staker loses anything",
  "ANY single open position", "whole life", "plus 1 atom", "last stakers to stay can lose everything", "A gets 50 (fair 30)", "B keeps 10 (fair 30)", "Direct InsuranceModule",
  "goes to the creator once the market is final", "stays after announced releases:", "Residual (inherited from the InsuranceModule delayed exits)",
  "a deposit that is not a re-seed is refused (1090) when the shares it mints would be worth more than 1 bp", "sets minShares from a live quote",
  "These are the values the tranche has stored", "the smaller of two amounts, each rounded down to the atom", "divided by the senior shares, after the settle of that request", "read them there, do not work them out from past losses and gains", "Exit refusals that move no value",
  "less than one InsuranceModule share's value plus 1 atom", "Core closes a market only when its buffer is 0", "for a buffer of 1 atom", "If you miss that window the ticket expires (1080) and you keep the shares", "An amount of 0 is not one of those refusals",
  "burns the shares in the ticket and pays 0", "refuses to build a completion that would pay 0", "The check does not see a loss or another change that lands after that read, and another client may not make it", "with 1081 when it is above 0 and below the recorded senior claim",
  "upgrade authority", "priced at the value Core has charged", "seniorGainBps", "1000 atoms", "Do not count on fee income: a stranger can, in one transaction,",
  "is also refused (1069) when the junior that stays would be less than", "Core winds the market down when a charge empties the buffer of an ACTIVE market, a step that is final", "the deposit is a re-seed if the senior value is 0, and otherwise it is priced at the value left to the dead shares"]);
// entries that hold for every version of the cfg, so for the v4 - v6 scenarios as well
const ALL_VERSIONS = new Set(["Direct InsuranceModule", "stays after announced releases:", "Residual (inherited from the InsuranceModule delayed exits)", "Core charges to the buffer is taken from the junior first",
  "not a promise that no staker loses anything", "ANY single open position", "whole life", "plus 1 atom", "last stakers to stay can lose everything", "A gets 50 (fair 30)", "B keeps 10 (fair 30)",
  "docs/btranche-design.md section 7.1 (JUNIOR-RELEASE)", "upgrade authority", "priced at the value Core has charged", "seniorGainBps", "1000 atoms", "Do not count on fee income: a stranger can, in one transaction,",
  "These are the values the tranche has stored", "the smaller of two amounts, each rounded down to the atom", "divided by the senior shares, after the settle of that request", "read them there, do not work them out from past losses and gains", "Exit refusals that move no value",
  "less than one InsuranceModule share's value plus 1 atom", "Core closes a market only when its buffer is 0", "An amount of 0 is not one of those refusals", "burns the shares in the ticket and pays 0", "refuses to build a completion that would pay 0", "The check does not see a loss or another change that lands after that read, and another client may not make it"]);
const SPECIAL: Record<string, { in: string[]; notIn: string[] }> = {
  "The stored books do not match the buffer now": { in: Object.keys(sc).filter((s) => sc[s].base === "v7x-unsynced"), notIn: Object.keys(sc).filter((s) => sc[s].base !== "v7x-unsynced") },
  "created with allowFreeze 1: the issuer powers above": { in: v7.filter((s) => sc[s].af === 1), notIn: v7.filter((s) => sc[s].af !== 1) },
  "created with allowFreeze 0: Core admits a quote mint with no freeze authority": { in: v7.filter((s) => sc[s].af === 0), notIn: v7.filter((s) => sc[s].af !== 0) },
  "the last to withdraw from that vault": { in: v7.filter((s) => sc[s].af === 1), notIn: [] },
  "a market that is not final, a notice": { in: Object.keys(sc).filter((s) => !s.startsWith("v5") && !s.startsWith("v4") && !sc[s].notice), notIn: Object.keys(sc).filter((s) => sc[s].notice) },
  "usable only from slot": { in: Object.keys(sc).filter((s) => ["v7-af1-notice", "v7-af0-notice-usable", "v7-af1-notice-expired", "v6-af0-notice"].includes(sc[s].base)), notIn: v7.filter((s) => !sc[s].notice) },
};
const unmapped: string[] = [], missing: string[] = [], wrongWay: string[] = [];
const text = (s: string) => coll(sc[s].lines.join(" "));
for (const e of clientReq) {
  const sp = SPECIAL[e];
  const must = sp ? sp.in : ALL_V7.has(e) ? [...v7, ...(ALL_VERSIONS.has(e) ? Object.keys(sc).filter((s) => !s.startsWith("v7-")) : [])] : null;
  if (!must) { unmapped.push(e); continue; }
  if (must.length === 0) missing.push(`${e} (no scenario)`);
  for (const s of must) if (!text(s).includes(coll(e))) missing.push(`${e} @ ${s}`);
  if (sp) for (const s of sp.notIn) if (text(s).includes(coll(e))) wrongWay.push(`${e} @ ${s}`);
}
check("r4.required-entries-are-shown", clientReq.length >= 25 && unmapped.length === 0 && missing.length === 0 && wrongWay.length === 0,
  `${clientReq.length} client entries of ci/btranche-required.txt, each in the rendered output of its scenarios; not shown: ${missing.length ? missing.join(" | ") : "none"}; shown the wrong way round: ${wrongWay.length ? wrongWay.join(" | ") : "none"}; no scenario registered for: ${unmapped.length ? unmapped.join(" | ") : "none"}`);
// the design: entries are text of docs/btranche-design.md, not of any exported client function: listed, and checked present in the doc
const doc = fs.readFileSync(path.join(HERE, "..", "docs", "btranche-design.md"), "utf8");
const designMissing = designReq.filter((l) => !coll(doc).includes(coll(l.slice("design:".length).trim())));
check("r5.design-entries-listed", designMissing.length === 0, `${designReq.length} entries cannot be reached from an exported client function (they are text of docs/btranche-design.md, rule 5 of the lock checks them there); all present in the doc: ${designMissing.length === 0}`);

// (c) coverage: every top-level literal of trancheDisclosure / mintLines is rendered by some scenario
const never = lits.filter((l) => COVERED_FUNCS.includes(l.fn) && l.top && !hit.has(l));
check("r6.every-disclosure-literal-rendered", never.length === 0, `${lits.filter((l) => COVERED_FUNCS.includes(l.fn) && l.top).length} literals of ${COVERED_FUNCS.join(", ")}; never rendered by any scenario: ${never.length ? never.map((l) => `:${l.line} ${l.raw.slice(0, 60)}`).join(" | ") : "none"}`);

// (d) r16 (pre-review F1, P5 / P6): the staker path's deposit words equal an INDEPENDENT model of the program's rule on every v7 grid scenario that
// is not inside a usable release window. word 17 (minJunior) = jv - min(jPending, jv); word 9 (minShares, caller passes none) = the quoted shares less
// 50 bps (at least 1), where the quoted shares are: re-seed (senior value 0 and at most the 1000 dead shares) credit - 1000; else floor(credit * ss / sv)
// with the 1 bp guard; a deposit the model says the program refuses must throw. In these views V = sv + jv, so the program's settle changes nothing.
const AMOUNTS = [60_000_000n, 1_990_000_000n, 1_000n];
// r16b (council r14 finding 5): the books also take every branch of the rule, not only the priced one: re-seed (ss 0 / 1000, a stale claim is reset),
// below the dead shares, wiped-out (ss > 1000, sv 0), open deficit (ss > 1000, claim > sv), and the forgiven deficit (ss <= 1000, claim > sv: priced)
// r16c (council r15 finding 1): + the cushion (1069, every branch): refused when (sv + credit) * juniorMinBps > kept * 10000; book "cushion": the
// reachable books after a loss beyond the junior, restored to the claim (sv == claim, jv 0)
const BOOKS: [string, { sv: bigint; seniorShares: bigint; claim: bigint; jv?: bigint }][] = [
  ["reseed-empty", { sv: 0n, seniorShares: 0n, claim: 0n }], ["reseed-dead", { sv: 0n, seniorShares: 1_000n, claim: 0n }], ["reseed-dead-claim", { sv: 0n, seniorShares: 1_000n, claim: 5n }],
  ["wiped", { sv: 0n, seniorShares: 2_000n, claim: 1_000_000n }], ["deficit", { sv: 900_000_000n, seniorShares: 1_000_000_000n, claim: 1_000_000_000n }],
  ["forgiven", { sv: 5_000_000n, seniorShares: 1_000n, claim: 10_000_000n }], ["cushion", { sv: 1_000_000_000n, seniorShares: 1_000_000_000n, claim: 1_000_000_000n, jv: 0n }]];
let nInv = 0, nLand = 0, nRef = 0; const badInv: string[] = []; const br: Record<string, number> = {};
const r7 = (n: string, o: VO) => {
  const v = view(o), q = stakerQuoteOf(cfgKey, v, []);
  if (q.depositsBlocked) return;
  const c = v.cfg, ss: bigint = c.seniorShares, sv: bigint = c.sv, kept: bigint = c.jv - (c.jPending < c.jv ? c.jPending : c.jv);
  for (const amt of AMOUNTS) {
    let shares = 0n, refused = false, b: string;
    if (ss <= 1000n && sv === 0n) { b = "reseed"; if (amt > 1000n) shares = amt - 1000n; else { refused = true; b = "below-dead"; } }
    else if (sv === 0n) { b = "wiped"; refused = true; }
    else if (ss > 1000n && c.claim > sv) { b = "deficit"; refused = true; }
    else { b = ss <= 1000n && c.claim > sv ? "forgiven" : "priced"; shares = (amt * ss) / sv; refused = shares === 0n || !(amt * ss * 9999n <= shares * sv * 10000n); if (refused) b += "-refused"; }
    if (!refused && (sv + amt) * c.juniorMinBps > kept * 10_000n) { b = "cushion"; refused = true; }
    br[b] = (br[b] ?? 0) + 1;
    const floor = (shares * 9950n) / 10000n, wantMin = shares > 0n && floor === 0n ? 1n : floor;
    let ix: { data: Buffer } | null = null, thrownMsg = "";
    try { ix = stakerDeposit(env, q, { receipt: k(), freshReceipt: true, owner: k(), sourceToken: k(), amount: amt }).ix; } catch (e) { thrownMsg = String((e as Error).message); }
    nInv++; if (refused) nRef++; else nLand++;
    if (refused) { if (ix) badInv.push(`${n} amt ${amt}: model refuses (${b}), client built a deposit`); continue; }
    if (!ix) { badInv.push(`${n} amt ${amt}: model lands ${shares} shares (${b}), client threw: ${thrownMsg.slice(0, 80)}`); continue; }
    const w1 = ix.data.readBigUInt64LE(1), w9 = ix.data.readBigUInt64LE(9), w17 = ix.data.readBigUInt64LE(17);
    if (ix.data.length !== 25 || ix.data[0] !== 1 || w1 !== amt || w9 !== wantMin || w17 !== kept)
      badInv.push(`${n} amt ${amt} (${b}): words [${ix.data[0]}, ${w1}, ${w9}, ${w17}], want [1, ${amt}, ${wantMin}, ${kept}]`);
  }
};
for (const [n, s] of Object.entries(sc)) if (n.startsWith("v7-")) r7(n, s.o);
for (const [n, s] of Object.entries(sc)) if (n.startsWith("v7-") && n.includes("|f7|s8000|ss-")) for (const [bn, bo] of BOOKS) r7(`${n}|${bn}`, { ...s.o, ...bo });
const BRANCHES = ["priced", "priced-refused", "reseed", "below-dead", "wiped", "deficit", "forgiven", "cushion"];
check("r7.deposit-words-match-model", nInv > 5000 && nLand > 1000 && nRef > 1000 && BRANCHES.every((b) => (br[b] ?? 0) > 0) && badInv.length === 0,
  `${nInv} staker-path deposits over the v7 grid and ${BOOKS.length} branch books (${nLand} built, ${nRef} refused by the model; branches ${BRANCHES.map((b) => `${b} ${br[b] ?? 0}`).join(", ")}); ${badInv.length} differ from the model${badInv.length ? ": " + badInv.slice(0, 4).join(" | ") : ""}`);

const failed = rows.filter((x) => !x.ok).length;
console.log(`\nBTRANCHE RENDER UNIT: ${rows.length - failed} ok / ${failed} failed`);
process.exit(failed ? 1 : 0);
