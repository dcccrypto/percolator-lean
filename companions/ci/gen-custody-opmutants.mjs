// Checklist item 4 (Khubair 21 Dec 2026): the mutant set of the custody client is GENERATED from the source, for every money-path branch,
// and every mutant is killed before a review. Reviewers do not choose mutants.
//
// Reads client/custody.ts with the TypeScript parser (no hand-picked anchors), and for every function in FUNCS writes one mutant file
// client/custody_mut_op<NNNN>.ts per edit below, plus a manifest (tab separated: name, function, line, operator, original -> replacement).
//   branch forcing   each `if` / `?:` condition replaced by true and by false (both arms of every branch)
//   relational       > >= < <= === !== == != each replaced by its neighbours / its negation
//   logical          && <-> ||; each operand alone (a clause dropped); ?? replaced by its left / right operand
//   arithmetic       + - * / % & | << >> each replaced by a different operator
//   unary / literal  `!` removed; true <-> false; each numeric / bigint literal +1, -1 (0 -> 1); 1024 also /2 and x2
//   statement        a bare `return;` deleted; a `throw` replaced by nothing is NOT generated (the code after it is not meant to run)
// The code of ComputeBudget handling in checkSaleTransaction is already covered by the cbop* family of make-client-mutants-custody.sh
// (the same operator set, finer: regions below are skipped here so the two families do not overlap).
// Usage: node ci/gen-custody-opmutants.mjs [outdir=client] [manifest=/tmp/custody-opmutants.tsv]
import ts from "typescript";
import fs from "node:fs";
import path from "node:path";

const root = path.resolve(path.dirname(new URL(import.meta.url).pathname), "..");
const outdir = path.resolve(process.argv[2] ?? path.join(root, "client"));
const manifest = process.argv[3] ?? "/tmp/custody-opmutants.tsv";
const file = path.join(root, "client/custody.ts");
const src = fs.readFileSync(file, "utf8");
const sf = ts.createSourceFile(file, src, ts.ScriptTarget.ES2022, true, ts.ScriptKind.TS);

// money-path functions of the buyer-side client: what decides a sale's fee and value statements, the coverage mirror, the position
// value and the commitments. Out of scope (listed, not mutated): the instruction builders open / initConfig / transfer / withdraw / trade /
// twm / setMatcher / close and PDA derivations, which only lay out bytes for the program (the program's own guards are the program mutants, and
// the e2e suites exercise each builder against the real ELF).
export const FUNCS = ["marketBacking", "legRefreshOutcome", "corePaysNow", "legsOf", "lazyLegPnl", "legViews", "positionValue", "unbackedClaims",
  "saleCommit", "giftCommit", "isGiftCommit", "encodeTransfer", "parseTransfer", "portfolioSnapshot", "agaveFee", "checkSaleTransaction",
  "activeLegs", "verifyPosition", "snapshotPosition", "readPositionState", "messageOf", "parseCustodyRec", "parseCustodyCfg"];
// regions already covered by cbop*: skipped here
const SKIP = [["    if (p.equals(ComputeBudgetProgram.programId)) {", "      return;\n    }\n"], ["  // heap size and loaded-accounts limit Agave rejects", "  if (cbRej.length) bad.push("]]
  .map(([a, b]) => { const i = src.indexOf(a), j = src.indexOf(b, i) + b.length; if (i < 0 || j < b.length) throw new Error("skip region anchor " + a); return [i, j]; });
const skipped = (a, b) => SKIP.some(([i, j]) => a >= i && b <= j);

const fnNodes = [];
for (const st of sf.statements) {
  let name = null, node = st;
  if (ts.isFunctionDeclaration(st) && st.name) name = st.name.text;
  else if (ts.isVariableStatement(st)) { const d = st.declarationList.declarations[0]; if (d && ts.isIdentifier(d.name) && d.initializer && (ts.isArrowFunction(d.initializer) || ts.isFunctionExpression(d.initializer))) name = d.name.text; }
  if (name && FUNCS.includes(name)) fnNodes.push([name, node]);
}
const missing = FUNCS.filter((f) => !fnNodes.some(([n]) => n === f));
if (missing.length) { console.error("FUNCS not found in client/custody.ts: " + missing.join(" ")); process.exit(1); }

const edits = []; // [fn, a, b, replacement, op]
const REL = { ">": [">=", "<"], ">=": [">", "<="], "<": ["<=", ">"], "<=": ["<", ">="], "===": ["!=="], "!==": ["==="], "==": ["!="], "!=": ["=="] };
const ARI = { "+": ["-"], "-": ["+"], "*": ["/", "+"], "/": ["*"], "%": ["*"], "&": ["|"], "|": ["&"], "<<": [">>"], ">>": ["<<"] };
const LOG = { "&&": ["||"], "||": ["&&"] };
const kindOp = (n) => ts.SyntaxKind[n.operatorToken.kind];
function visit(fn, n) {
  const s = n.getStart(sf), e = n.getEnd();
  const add = (a, b, rep, op) => { if (!skipped(a, b)) edits.push([fn, a, b, rep, op]); };
  if (ts.isIfStatement(n)) { const c = n.expression; add(c.getStart(sf), c.getEnd(), "true", "if->true"); add(c.getStart(sf), c.getEnd(), "false", "if->false"); }
  if (ts.isConditionalExpression(n)) { const c = n.condition; add(c.getStart(sf), c.getEnd(), "true", "?:->true"); add(c.getStart(sf), c.getEnd(), "false", "?:->false"); }
  if (ts.isBinaryExpression(n)) {
    const t = n.operatorToken.getText(sf), a = n.operatorToken.getStart(sf), b = n.operatorToken.getEnd();
    for (const r of (REL[t] ?? [])) add(a, b, r, "rel " + t + "->" + r);
    for (const r of (ARI[t] ?? [])) add(a, b, r, "ari " + t + "->" + r);
    for (const r of (LOG[t] ?? [])) add(a, b, r, "log " + t + "->" + r);
    if (t === "&&" || t === "||" || t === "??") {   // a clause dropped: the whole expression becomes one operand
      add(s, e, "(" + n.left.getText(sf) + ")", "drop-right " + t); add(s, e, "(" + n.right.getText(sf) + ")", "drop-left " + t);
    }
  }
  if (ts.isPrefixUnaryExpression(n) && n.operator === ts.SyntaxKind.ExclamationToken) add(s, s + 1, "", "!-removed");
  if (n.kind === ts.SyntaxKind.TrueKeyword) add(s, e, "false", "true->false");
  if (n.kind === ts.SyntaxKind.FalseKeyword) add(s, e, "true", "false->true");
  if (ts.isNumericLiteral(n) || ts.isBigIntLiteral(n)) {
    const t = n.getText(sf), big = t.endsWith("n"); const body = t.replace(/_/g, "").replace(/n$/, "");
    if (/^\d+$/.test(body)) {
      const v = BigInt(body), x = big ? "n" : ""; const reps = new Set([v + 1n]); if (v > 0n) reps.add(v - 1n); if (v === 1024n) { reps.add(512n); reps.add(2048n); }
      // a literal that is only a type-level index or an array index is still a branch of the layout: all literals are mutated
      for (const r of reps) add(s, e, r.toString() + x, "lit " + t + "->" + r + x);
    }
  }
  if (ts.isReturnStatement(n) && !n.expression) add(s, e, ";", "return;-deleted");
  ts.forEachChild(n, (c) => visit(fn, c));
}
for (const [fn, node] of fnNodes) visit(fn, node);

// de-duplicate (the same text range and replacement from two rules)
const seen = new Set(); const uniq = [];
for (const e of edits) { const k = e[1] + ":" + e[2] + ":" + e[3]; if (!seen.has(k)) { seen.add(k); uniq.push(e); } }
uniq.sort((x, y) => x[1] - y[1] || x[2] - y[2] || (x[3] < y[3] ? -1 : 1));
for (const f of fs.readdirSync(outdir)) if (/^custody_mut_op\d+\.ts$/.test(f)) fs.unlinkSync(path.join(outdir, f));
const rows = [];
// an edit that does not parse is not a mutant (it would be "killed" by a load error): dropped and counted
let unparsable = 0;
const parses = (text) => ts.createSourceFile("m.ts", text, ts.ScriptTarget.ES2022, false, ts.ScriptKind.TS).parseDiagnostics.length === 0;
const good = uniq.filter(([fn, a, b, rep]) => { const ok = parses(src.slice(0, a) + rep + src.slice(b)); if (!ok) unparsable++; return ok; });
uniq.length = 0; uniq.push(...good);
good.forEach(([fn, a, b, rep, op], i) => {
  const name = "op" + String(i).padStart(4, "0");
  fs.writeFileSync(path.join(outdir, `custody_mut_${name}.ts`), src.slice(0, a) + rep + src.slice(b));
  const line = sf.getLineAndCharacterOfPosition(a).line + 1;
  rows.push([name, fn, line, op, src.slice(a, b).replace(/\s+/g, " ").slice(0, 60) + " => " + rep.replace(/\s+/g, " ").slice(0, 60)].join("\t"));
});
fs.writeFileSync(manifest, rows.join("\n") + "\n");
const byFn = {}; for (const e of uniq) byFn[e[0]] = (byFn[e[0]] ?? 0) + 1;
console.log(`gen-custody-opmutants: ${unparsable} edits dropped (do not parse); ${uniq.length} mutants in ${fnNodes.length} functions: ` + Object.entries(byFn).map(([k, v]) => k + " " + v).join(", "));
