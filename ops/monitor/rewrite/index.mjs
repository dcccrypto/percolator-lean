// The checks for coreRules "rewrite-v1". Integrity (program bytes and upgrade authority against the manifest) does not depend on the Core's layout.
import { checkConservation } from "./conservation.mjs";
import { checkFreshness } from "./freshness.mjs";
import { checkState } from "./state.mjs";
import { checkKeeper } from "./keeper.mjs";
import { checkIntegrity } from "../checks/integrity.mjs";

export const REWRITE_CHECKS = { conservation: checkConservation, freshness: checkFreshness, state: checkState, integrity: checkIntegrity, keeper: checkKeeper };
