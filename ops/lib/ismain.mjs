import fs from "node:fs";
import { pathToFileURL } from "node:url";
/** true when `metaUrl` is the entry script (robust against symlinked paths such as macOS /var -> /private/var). */
export const isMain = (metaUrl) => { try { return !!process.argv[1] && metaUrl === pathToFileURL(fs.realpathSync(process.argv[1])).href; } catch { return false; } };
