# Registers and scripts in this folder that CI does not run

They describe programs from before the rewritten Core (July to December 2026) and name functions, lines and hashes that are gone. They are kept as a record, not as evidence.

- `launcher-claims.tsv`, `launcher_claims.py`, `check-launcher-claims.sh`, `check-launcher-mutants.sh`: Launcher with LP shares (`lpShareNat`, `planLpPay`, `BindVault`), which this Launcher does not have.
- `check-feedrelay-elf.sh`, `check-identity-rule.sh`, `check-identity-mutants.sh`, `check-custody-mutants.sh`, `check-rc-initauth-native.lean`, `check-launcher-identity-native.lean`.
- `axioms.sh`: replaced by `axioms-rw.lean`, which walks every constant.

What is evidence for the programs of today: `.github/workflows/companions.yml` (certified builds against `rw-elfs.sha256`, proofs without `sorry` and with standard axioms, suites) and the mutants of `e2e/rw/mutants.py` (run by hand, all of them, on the head that is merged; the results are with its review).
No handler of Launcher or FeedRelay has a proof. Their theorems are about arithmetic and address derivation; the handlers are tested.
