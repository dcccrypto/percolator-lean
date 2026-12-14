# feed-relay (companion index)

The FeedRelay companion follows the reference layout (one Lean file per program under `Companions/`), so its files live in the shared package, not in this directory:

| what | path (under ~/leanmig/companions) |
|---|---|
| program (Lean, theorems, runtime) | `Companions/FeedRelay.lean` (module `Companions.FeedRelay`) |
| TS client (builders + parsers) | `client/feedrelay.ts` |
| build + certify ELF (lean-svm 4adb202, `--certify`) | `build-feedrelay.sh` -> `build/percolator_feed_relay.so` |
| RED mutants | `make-variants-feedrelay.sh` -> `build/feedrelay_*.so` |
| e2e harness (own port 19299) | `e2e/e2e-feedrelay.sh`, scenario `e2e/feedrelay-e2e.ts` |
| logs / evidence | `logs/elf-feedrelay-*.log`, `logs/axioms-feedrelay.log`, `e2e/out/feedrelay-*/` |
| spec (contract) | ~/orch-lab/kb/lean/specs/feed-relay.md |
| result | ~/leanmig/lanes/lean-co-feed-relay/RESULT.md |
