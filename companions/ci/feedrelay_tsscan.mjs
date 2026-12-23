// Ground truth for the FeedRelay prose lock (ci/check-funding-claims.py `crosscheck`; a copy of ci/btranche_tsscan.mjs so the two locks do not share a file): what the real TypeScript scanner and parser see in a file.
// usage: node ci/feedrelay_tsscan.mjs <path to typescript/lib/typescript.js> <ts file>   -> JSON on stdout
// Output: {"items":[{k,line,text,...}]} where k is
//   "str"  a string literal, or a TOP-LEVEL template literal (no-substitution, or with `${}` holes): text = the raw source between the quotes
//   "rx"   a regular-expression literal: text = the source `/body/flags`
//   "lc"   a `//` comment (text after the slashes), "bc" a block comment: one entry per physical line, text = that line's piece, open = the block is
//          still open at the end of that line
// Strings, regexes and comments INSIDE a top-level template are part of that template's raw text (the Python lexer does the same) and are not listed.
import { createRequire } from "node:module";
import { readFileSync } from "node:fs";
import { resolve } from "node:path";
const ts = createRequire(import.meta.url)(resolve(process.argv[2]));
const file = process.argv[3];
const text = readFileSync(file, "utf8");
const sf = ts.createSourceFile(file, text, ts.ScriptTarget.Latest, true, ts.ScriptKind.TS);
const lineOf = (pos) => sf.getLineAndCharacterOfPosition(pos).line + 1;
const items = [], tmpl = [];   // tmpl: [start, end) of every top-level template literal
const inTmpl = (p) => tmpl.some(([a, b]) => p >= a && p < b);
const S = ts.SyntaxKind;
function trivia(from, to) {
  if (to <= from) return;
  const sc = ts.createScanner(ts.ScriptTarget.Latest, false, ts.LanguageVariant.Standard, text.slice(from, to));
  for (let t = sc.scan(); t !== S.EndOfFileToken; t = sc.scan()) {
    const a = from + sc.getTokenPos(), b = from + sc.getTextPos();
    if (t !== S.SingleLineCommentTrivia && t !== S.MultiLineCommentTrivia) continue;
    if (inTmpl(a)) continue;
    if (t === S.SingleLineCommentTrivia) { items.push({ k: "lc", line: lineOf(a), text: text.slice(a + 2, b) }); continue; }
    const body = text.slice(a + 2, b - 2).split("\n"); // `/*` and `*/`; an unterminated comment cannot parse and is not in a green file
    body.forEach((piece, i) => items.push({ k: "bc", line: lineOf(a) + i, text: piece, open: i < body.length - 1 }));
  }
}
(function pre(n) {   // the template ranges are needed before the comments and strings inside them are seen
  if (n.kind >= S.FirstJSDocNode && n.kind <= S.LastJSDocNode) return;
  if ((n.kind === S.NoSubstitutionTemplateLiteral || n.kind === S.TemplateExpression) && !inTmpl(n.getStart(sf))) { tmpl.push([n.getStart(sf), n.end]); return; }
  n.getChildren(sf).forEach(pre);
})(sf);
const top = new Set(tmpl.map(([a]) => a));
function visit(n) {
  if (n.kind >= S.FirstJSDocNode && n.kind <= S.LastJSDocNode) return;   // JSDoc: its text is trivia, listed once from the token trivia
  const a = n.getStart(sf), b = n.end;
  if (top.has(a) && (n.kind === S.NoSubstitutionTemplateLiteral || n.kind === S.TemplateExpression)) items.push({ k: "str", line: lineOf(a), text: text.slice(a + 1, b - 1) });
  else if (n.kind === S.StringLiteral && !inTmpl(a)) items.push({ k: "str", line: lineOf(a), text: text.slice(a + 1, b - 1) });
  else if (n.kind === S.RegularExpressionLiteral && !inTmpl(a)) items.push({ k: "rx", line: lineOf(a), text: text.slice(a, b) });
  const kids = n.getChildren(sf);
  if (kids.length === 0) trivia(n.pos, a);
  else for (const c of kids) visit(c);
}
visit(sf);
const diag = sf.parseDiagnostics.map((d) => ts.flattenDiagnosticMessageText(d.messageText, "\n"));
process.stdout.write(JSON.stringify({ ts: ts.version, parseErrors: diag, items }));
