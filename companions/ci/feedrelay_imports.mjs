// The module specifiers a TypeScript file imports (the real TypeScript pre-processor, pinned in package.json), one per line, in source order, unique.
// usage: node ci/feedrelay_imports.mjs <path to typescript/lib/typescript.js> <ts file>
import { createRequire } from "node:module";
import { readFileSync } from "node:fs";
import { resolve } from "node:path";
const ts = createRequire(import.meta.url)(resolve(process.argv[2]));
const info = ts.preProcessFile(readFileSync(process.argv[3], "utf8"), true, true);
const seen = new Set();
for (const f of info.importedFiles) if (!seen.has(f.fileName)) { seen.add(f.fileName); console.log(f.fileName); }
