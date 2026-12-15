# BetaGate (lane lean-co-beta-gate)

Creator allowlist + launch caps for the launcher path, a companion over unmodified Core (d8dee78). Spec: `~/orch-lab/kb/lean/specs/beta-gate.md`.
The tree follows the reference layout (one Lean file per program); this directory only holds the launcher-integration material.

| what | where |
|---|---|
| program | `Companions/BetaGate.lean` (ELF `build/percolator_betagate.so`, built by `build-betagate.sh`) |
| client | `client/betagate.ts` |
| launcher hook (patch to apply to `Companions/Launcher.lean`) | `beta-gate/launcher-gate-hook.patch` (v3 @ ea35ca1), `launcher-gate-hook.v2.patch` (v2 @ 3b8ac89) |
| frozen launcher bases the hook was generated against | `beta-gate/base/` |
| generated hooked launchers + mutants | `Companions/Variants/{GateLauncher*,Bg*}.lean`, `make-betagate-variants.sh` |
| e2e | `e2e/e2e-betagate.sh`, `e2e/betagate-e2e.ts`, `e2e/run-betagate-batch.sh` (GREEN x2 + RED x7), evidence `e2e/out/betagate-*` |
| lane report | `~/leanmig/lanes/lean-co-beta-gate/RESULT.md` |
