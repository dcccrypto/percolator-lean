// FeedRelay spec reader (r19): the Markdown of docs/feed-relay-spec.md is read by markdown-it (a CommonMark 0.31.2 parser with the GFM table,
// strikethrough and linkify extensions), pinned EXACTLY in companions/package.json and package-lock.json. This script prints the parser's
// own token stream as JSON; ci/check-funding-claims.py allow-lists the node types and reads headings, the allow-list section, table rows and
// code blocks from it, so the checker never guesses how a Markdown renderer reads a line.
// usage: node feedrelay_mdscan.mjs <path to node_modules/markdown-it> <spec file or - for stdin>
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { join } from "node:path";
const [, , mdDir, file] = process.argv;
const pkg = JSON.parse(readFileSync(join(mdDir, "package.json"), "utf8"));
const MarkdownIt = (await import(pathToFileURL(join(mdDir, "index.mjs")).href)).default;
// html:true so raw HTML is PARSED (html_block / html_inline tokens, which the checker refuses) instead of being shown as text;
// links stay link tokens (the checker accepts one only when its visible text IS its target, as for a GFM autolink); commonmark preset + table + strikethrough = the GFM block / inline set.
const md = new MarkdownIt("commonmark", { html: true, linkify: false, typographer: false }).enable(["table", "strikethrough"]);
// text_join (a core rule) merges the parser's `text_special` tokens (backslash escapes, HTML entities) back into `text`; switched off, they stay visible so the checker can refuse them
md.core.ruler.disable(["text_join"]);
const src = readFileSync(file === "-" ? 0 : file, "utf8");
const env = {};
const toks = md.parse(src, env);
const slim = (t) => ({ type: t.type, tag: t.tag, level: t.level, map: t.map, markup: t.markup, info: t.info, content: t.content, attrs: t.attrs, nesting: t.nesting,
  children: t.children ? t.children.map(slim) : null });
process.stdout.write(JSON.stringify({ version: pkg.version, references: Object.keys(env.references || {}), tokens: toks.map(slim) }));
