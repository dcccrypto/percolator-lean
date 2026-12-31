# BetaGate (lane lean-co-beta-gate)

Creator allowlist + launch caps for the launcher path, a companion over the rewritten Core. Spec: `~/orch-lab/kb/lean/specs/beta-gate.md`.
The tree follows the reference layout (one Lean file per program); this directory only holds the launcher-integration material.

| what | where |
|---|---|
| program | `Companions/BetaGate.lean`; CI builds and certifies `beta_gate.so` and compares it with `ci/rw-elfs.sha256` |
| one permit address for a creator | `Companions/BetaGateVerify.lean` (theorems about `requirePermitPda`, the check that `GrantPermit` calls) |
| suite on the rewritten Core | `e2e/litesvm/betagate.ts` (CI job `suites (programs)`) |
| client | `client/betagate.ts` |
| launcher hook of the old launcher (today's `Companions/Launcher.lean` has it) | `beta-gate/launcher-gate-hook.patch` (v3 @ ea35ca1), `launcher-gate-hook.v2.patch` (v2 @ 3b8ac89) |
| frozen launcher bases the hook was generated against | `beta-gate/base/` |
| generated hooked launchers + mutants | `Companions/Variants/{GateLauncher*,Bg*}.lean`, `make-betagate-variants.sh` |
| e2e on the old Core, not run any more. Its ELF (`5ea86b11`, in `ci/betagate-elf-hashes.txt` and `deploy/release.json`) is from the source before the one-permit check: commit 77e8b3906, with `build-betagate.sh` on the old Core; it does not build from this tree | `e2e/e2e-betagate.sh`, `e2e/betagate-e2e.ts`, `e2e/run-betagate-batch.sh` (GREEN x2 + RED x7), evidence `e2e/out/betagate-*` |
| lane report | `~/leanmig/lanes/lean-co-beta-gate/RESULT.md` |
