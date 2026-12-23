# Sourced by the companion e2e harnesses before step [1]. Names the Core set from the pins file that the step [1] gate checks, and never
# from the caller's env. PINS_ABI unset: the CLI abi.ts (Toly's d8dee78 build + lean-svm 4adb202), pins rev d8dee78 (make-pins.mjs default).
# PINS_ABI set (e2e-on-core.sh, e2e-launcher-rc.sh): the `since` field of its six LEAN_CODE lines. e2e-on-core.sh writes the CORE_SRC commit
# there, and the e2e-launcher-rc.sh mix writes a653dcf on the Core line and d8dee78 on the other five. Exports CORE_LABEL (step [1] and the C0
# rows) and PINS_REV (make-pins.mjs writes it as the pins file's rev).
unset PINS_REV
if [ -z "${PINS_ABI:-}" ]; then CORE_LABEL="d8dee78 + lean-svm 4adb202"
else
  _since() { sed -nE "s/^  $1: \{ len: [0-9_]+, sha256: \"[0-9a-f]{64}\", since: \"([0-9a-z]+)\".*/\1/p" "$PINS_ABI" | head -1; }
  _c=$(_since percolator); _f=$(for _p in oracle_adapter reward_module insurance_module oracle_amm_matcher percolator_vault; do _since $_p; done | sort -u | paste -sd/ -)
  [ -n "$_c" ] && [ -n "$_f" ] || { echo "core-label: no since field in the six LEAN_CODE lines of $PINS_ABI"; exit 2; }
  if [ "$_c" = "$_f" ]; then CORE_LABEL=$_c; PINS_REV=$_c; else CORE_LABEL="$_c Core + $_f five"; PINS_REV="$_c+$_f"; fi
  export PINS_REV
fi
export CORE_LABEL
