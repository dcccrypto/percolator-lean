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

## Fix round for council lean-feedrelay-r1 (14 Dec 2026)

Lane `lean-feedrelay-fix`: ELF `build/percolator_feed_relay.so` (new sha in the lane RESULT), reviewed ELF kept as `build/reviewed-feedrelay-2ecefa40.so` for RED runs.
New cfg fields (mode 1): `fundCarry` u64 @336, `carrySign` u8 @344 (offsets of every older field unchanged). New mutants: `nocarry nocapgate noinitbound nomingate nodeadband nodecay nocarrydir` (`make-variants-feedrelay.sh`, `e2e/red-feedrelay.sh`).
Result: ~/leanmig/lanes/lean-feedrelay-fix/RESULT.md.
