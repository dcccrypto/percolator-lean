#!/bin/bash
# bundle-tranche.sh : upgrade/new-earn-tranche.mts and its clients into the single file upgrade/new-earn-tranche.mjs
D=$(cd "$(dirname "$0")/.." && pwd); K=$D/clients/keeper-r2; ES=$(find $K/node_modules/.pnpm -path "*esbuild/bin/esbuild" | head -1)
NODE_PATH=$K/node_modules $ES $D/upgrade/new-earn-tranche.mts --bundle --minify --platform=node --format=esm --target=node20 --log-level=warning --outfile=$D/upgrade/new-earn-tranche.mjs \
 "--alias:lean-lib=$K/src/lean/vendor/percolator-cli/lean/index.ts" "--alias:tranche-client=$D/w/comp/companions/earn-tranche/client/tranche.ts" "--banner:js=import { createRequire as __cr } from 'node:module'; import { fileURLToPath as __fp } from 'node:url'; const require = __cr(import.meta.url), __filename = __fp(import.meta.url), __dirname = __fp(new URL('.', import.meta.url));"
