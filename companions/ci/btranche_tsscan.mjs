// Ground truth for the BufferTranche prose lock (ci/btranche_claims.py, `crosscheck`): what the real TypeScript scanner and parser see in a file.
// usage: node ci/btranche_tsscan.mjs <path to typescript/lib/typescript.js> <ts file>   -> JSON on stdout
// Output: {"items":[{k,line,text,...}]} where k is
//   "str"  a string literal, or a TOP-LEVEL template literal (no-substitution, or with `${}` holes): text = the raw source between the quotes
//   "rx"   a regular-expression literal: text = the source `/body/flags`
//   "lc"   a `//` comment (text after the slashes), "bc" a block comment: one entry per physical line, text = that line's piece, open = the block is
//          still open at the end of that line
// Strings, regexes and comments INSIDE a top-level template are part of that template's raw text (the Python lexer does the same) and are not listed.
// "decls" (r16): one {name, line, sha, n} per top-level statement, the sha256 of its comment-free token text (the CODE rows of the lock).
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
// r16 (pre-review F1, the r13 MED-1 class gated on an input): CODE rows. One entry per top-level statement of the file: its name and the sha256 of its
// tokens (comments and whitespace dropped, tokens joined by one space), so a code edit, with or without a new literal, changes a row.
// r16c (council r15 #2): a token that has a line break before it (in the whitespace or comments since the previous token) is hashed with a "\n" prefix,
// so a line break that changes automatic semicolon insertion (`return out;` -> `return` + newline + `out;`) changes the row; so does any other change of
// line breaks between tokens (a reformat needs a regen). Line breaks inside a token (a template's raw text) are part of that token's text.
import { createHash } from "node:crypto";
const declName = (st) => {
  const nm = (n) => (n && n.name && ts.isIdentifier(n.name) ? n.name.text : "?");
  if (ts.isFunctionDeclaration(st)) return `function ${nm(st)}`;
  if (ts.isClassDeclaration(st)) return `class ${nm(st)}`;
  if (ts.isInterfaceDeclaration(st)) return `interface ${nm(st)}`;
  if (ts.isTypeAliasDeclaration(st)) return `type ${nm(st)}`;
  if (ts.isEnumDeclaration(st)) return `enum ${nm(st)}`;
  if (ts.isVariableStatement(st)) return `const ${st.declarationList.declarations.map((d) => (ts.isIdentifier(d.name) ? d.name.text : d.name.getText(sf))).join(",")}`;
  if (ts.isImportDeclaration(st)) return `import ${st.moduleSpecifier.getText(sf)}`;
  return `stmt ${S[st.kind]}`;
};
let prevEnd = -1;
const leaves = (n, out) => {   // the parser's own tokens (template heads/middles/tails and regexes as the parser read them); JSDoc is trivia
  if (n.kind >= S.FirstJSDocNode && n.kind <= S.LastJSDocNode) return out;
  const kids = n.getChildren(sf);
  if (kids.length === 0) { if (n.kind !== S.EndOfFileToken) { const a = n.getStart(sf);
    const lb = prevEnd >= 0 && /[\n\r\u2028\u2029]/.test(text.slice(prevEnd, a));
    out.push((lb ? "\n" : "") + text.slice(a, n.end)); prevEnd = n.end; } }
  else for (const c of kids) leaves(c, out);
  return out;
};
const decls = sf.statements.map((st) => {
  prevEnd = -1;   // a statement's first token: the line break before it is not part of the statement
  const toks = leaves(st, []);
  return { name: declName(st), line: lineOf(st.getStart(sf)), sha: createHash("sha256").update(toks.join(" ")).digest("hex"), n: toks.length };
});
const diag = sf.parseDiagnostics.map((d) => ts.flattenDiagnosticMessageText(d.messageText, "\n"));
process.stdout.write(JSON.stringify({ ts: ts.version, parseErrors: diag, items, decls }));
