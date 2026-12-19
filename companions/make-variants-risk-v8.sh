#!/bin/bash
# Test-only mutants of Companions/RiskController.lean v8 (lane lean-risk-v8) for fail-first (RED) evidence (local simnet only, never
# deployed elsewhere). Each removes or weakens ONE v8 check; the rows of e2e/v8/risk-v8-e2e.ts it must turn RED:
#  Rc8NoRxGate     = post-fill gate without the receivers' gate (1037)                          -> BASE3
#  Rc8NoLpLock     = post-fill gate without the LP lock (1035)                                  -> LOCK1
#  Rc8NoLpwLock    = LpWithdraw (LP) without the LP lock (only W <= N)                          -> LOCK3
#  Rc8NoRxWdGate   = LpWithdraw (receiver) without the receiver gate                            -> LPW3
#  v8b: Rc8NoStress  = LP lock back to the v8 pad formula (bookReq + pad at the live mark)      -> LOCK2c
#       Rc8NoStressLoss = stress lock without the loss term ⌈W·up/1e6⌉                         -> LOCK2c
#       Rc8LossW     = loss term on W instead of L* (self-attack r3 OSC)                     -> OSC8.7
#       Rc8NoHeld    = receiver withdraw ignores rxHeld (holder top-ups withdrawable, r10c #4)  -> TOPD5
#       Rc8NoTopUp   = Split never deposits the receiver top-up                                -> TOPD3
#       Rc8NoDebt    = top-up without the receiver's settle debt (r10c #3)                     -> TOPD3
#       Rc8PadMin    = PAD_MIN 100 (proof-killed: padOk_bounds)
#  Rc8SplitAnyCase = Split without `exitCase = 5`                                               -> SPLIT3
#  Rc8SplitUnc     = Split without the record coverage check                                    -> SPLITUNC1
#  Rc8DrainCase5   = Drain also sends in case 5 (|q − c| = 1)                                   -> DRAIN1
#  Rc8NoRxSWdGate  = LpWithdraw (RX_S) without the receiver gate                              -> LPW5
#  Rc8DrainNoLock  = Drain hand-off without the LP-lock post-check (1035)                       -> DRLOCK5
#  Rc8SplitNoRxGate = Split without the post-Split receiver check (self-attack A6, 1037)          -> RXG2
#  Rc8Flags4       = Trade flags bit 2 admitted again (also proof-killed: ExitV7.flags_admitted)      -> BASE2 (ELF needs the theorem dropped)
#  proof-killed (Companions/RiskControllerV8Link.lean re-checked against the variant fails; ci/check-risk-mutants.sh):
#  Rc8CaseNo5      = exitCase without case 5 (|q − c| = 1 sent as mode 1)                       -> exitCase_toNat / route_of_case
#  Rc8SplitJ       = splitJ = q − c + 1                                                         -> splitJ_toNat
#  v8f (council r13 #1, SetDials σ):
#       Rc8DialsNoLock = a σ raise lands with no lock check (9caf1d01 behaviour)               -> SD.5 / SD.6 / SD.6b / SD.8 / SDC.5 / SDC.6
#       Rc8DialsOldPad = the raise's lock check runs at the OLD σ (store after the check)     -> SD.5
#       Rc8DialsLe     = `oldPad <= pad`: the same σ also needs the accounts                   -> SD.4
#  v8d (LOW-1, closed bound market; rows of e2e/v8/ltv-rcv8-close-e2e.ts, docs/risk-spec-2.11.md "Closed market (v8d)"):
#       Rc8dNoClosed   = no closed branch (v8c behaviour)                                      -> RX5b / RC2 / RC4 / RC5 / RS1 / RS2 / RR2 / RF.*
#       Rc8dKeyOnly    = closed whenever the key matches (no identity facts)                   -> RLC2
#       Rc8dNoKey      = closed rule without the cfg-key check                                 -> RSUB1 / RSUB2 / RC1
#       Rc8dNoOwner / Rc8dNoSize / Rc8dNoMagic / Rc8dNoDex = one identity fact dropped         -> RF.owner / RF.size / RF.magic / RF.dex
#       Rc8dNoMid      = marketId not compared                                                  -> RR2 / RF.marketid
#       Rc8dBindNoDex  = checkBoundMkt without the dex binding                                  -> RF.dex-crank-refused
#       Rc8dNoHeld     = closed branch ignores rxHeld                                           -> RC3
#  v8d (PROD-030, the LpWithdraw anchor budget; rows of e2e/v8/rc-ratchet-e2e.ts, docs/risk-spec-2.11.md "The anchor"):
#       Rc8dRNoBudget   = LpWithdraw without the budget (v8c behaviour)                         -> PRW2.*, PRW2t, PRW3, PRKD2, PRKM2, PWT1, PDO2, PUP2, PRO1, PSD1
#       Rc8dRNoMinE     = a lock check overwrites the code (both anchorNext theorems dropped)   -> PDO2 (Rc8dRNoMin: proof-killed, anchorNext_le_code)
#       Rc8dRNoSpendE   = an admitted withdrawal does not spend the code (wdNext_spend weakened) -> PRW2.0 (Rc8dRNoSpend: proof-killed, wdNext_spend)
#       Rc8dRNoCap      = no 48-bit cap on the stored code                                      -> proof-killed (capCode_le)
#       Rc8dRNoClear    = records at zero keep the code                                         -> PRKM4a
#       Rc8dRNoFinal    = the budget also applies on a RESOLVED / TOMBSTONED market             -> PRV1
#       Rc8dRUpgFree    = a cfg with no code (v8c, upgraded in place) stays unbounded           -> PUP1 / PUP2
#       Rc8dRUpgRefuse  = a cfg with no code refuses every LpWithdraw under open records        -> PUP1
#       Rc8dRNoWritable = no explicit writable check (the runtime then refuses the write)       -> PRO1
#       Rc8dRDialsNoTouch = a σ raise does not lower the code                                   -> PSD1
#       Rc8dRFillNoTouch  = fills store no code (the first withdrawal anchors at its own check) -> PWT1
#       Rc8dRPadNoMask  = σ read with the code bits                                             -> PRW1 and every later lock check
# Usage: ./make-variants-risk-v8.sh [names...]   GEN_ONLY=1: write the .lean variants only. ELFs: build/risk_<v>.so (direct lean-svm build,
# no --certify: test-only), log logs/elf-risk-v8-variants.log
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
mkdir -p Companions/Variants build logs
python3 - <<'PY'
src=open('Companions/RiskController.lean').read()
def variant(name, pairs):
    s=src.replace('namespace Companions.RiskController',f'namespace Companions.Variants.{name}').replace('end Companions.RiskController',f'end Companions.Variants.{name}')
    for old,new in pairs:
        assert s.count(old)>=1, (name, old[:70]); s=s.replace(old,new,1)
    open(f'Companions/Variants/{name}.lean','w').write(s)
variant('Rc8NoRxGate', [("  SolanaM.require (← rxCovers mData rxLData mid true) RErr.rxIm\n  SolanaM.require (← rxCovers mData rxSData mid false) RErr.rxIm\n","  -- (mutant: no receivers' gate)\n")])
variant('Rc8NoLpLock', [("  SolanaM.require (hc != 0) RErr.lpLock\n  -- v8d (PROD-030): the anchor code takes","  -- (mutant: no LP lock on fills)\n  -- v8d (PROD-030): the anchor code takes")])
variant('Rc8NoLpwLock', [("    SolanaM.require (hc != 0) RErr.oiLock\n","    -- (mutant: no LP lock on LpWithdraw)\n")])
variant('Rc8NoRxWdGate', [("    SolanaM.require (← rxWdOk mData (AccountView.dataPtr rxL) mid (← loadU64 cData CfgOff.rxHeldL) true) RErr.rxIm\n","    -- (mutant: no RX_L gate on withdraw)\n")])
variant('Rc8SplitAnyCase', [("  SolanaM.require (exitCase lpOpp q c == 5) RErr.splitFirst\n","  -- (mutant: Split in any case)\n")])
variant('Rc8SplitUnc', [("  SolanaM.require (burn != 0 && rM != 0 && rL == hL && burn <= rM) RErr.recMismatch","  SolanaM.require (burn != 0) RErr.recMismatch -- (mutant: uncovered Split)")])
variant('Rc8DrainCase5', [("  let qty ← if ec == 0 || ec == 3 then pure q","  let qty ← if ec == 0 || ec == 3 || ec == 5 then pure q -- (mutant)")])
variant('Rc8SplitNoRxGate', [("  SolanaM.require (← rxCovers mData (AccountView.dataPtr rxP) mid hL) RErr.rxIm\n","  -- (mutant: no post-Split receiver check)\n")])
variant('Rc8NoRxSWdGate', [("    SolanaM.require (← rxWdOk mData (AccountView.dataPtr rxS) mid (← loadU64 cData CfgOff.rxHeldS) false) RErr.rxIm\n","    -- (mutant: no RX_S gate on withdraw)\n")])
# v8b (lane lean-risk-v8b)
variant('Rc8NoStress', [("  let req ← stressReq mData (if wL < wS then wS else wL) (if lL < lS then lS else lL) pad\n",
  "  let reqL ← bookReq mData true wL pad\n  let reqS ← bookReq mData false wS pad\n  let req := if reqL < reqS then reqS else reqL -- (mutant: v8 pad lock)\n")])
variant('Rc8NoStressLoss', [("  return (if w == 0 then 0 else satAdd imf loss)","  return (if w == 0 then 0 else imf + 0 * loss) -- (mutant: no loss term)")])
variant('Rc8LossW', [("(if lL < lS then lS else lL) pad","(if wL < wS then wS else wL) pad -- (mutant: v8b-1 loss on W)")])
variant('Rc8NoHeld', [("  return satAdd req held <= (← freshEquity mData rxData mid)","  return req + 0 * held <= (← freshEquity mData rxData mid) -- (mutant: top-ups withdrawable)")])
variant('Rc8NoTopUp', [("    if topUp > 0 then\n      cpiDeposit","    if topUp > 0 && false then -- (mutant: no RC top-up)\n      cpiDeposit")])
variant('Rc8NoDebt', [("  let tot := satAdd need (← settleNet mData pflData mid)","  let tot := satAdd need (0 * (← settleNet mData pflData mid)) -- (mutant: settle debt dropped)")])
variant('Rc8PadMin', [("def PAD_MIN    : UInt64 := 2000","def PAD_MIN    : UInt64 := 100 -- (mutant: v8 pad floor)")])
variant('Rc8DrainNoLock', [("    SolanaM.require (← lpCovers cData mData lpData mid lL lM (← loadU64 cData CfgOff.rcLong) (← loadU64 cData CfgOff.rcShort)\n      rxLe rxSe) RErr.lpLock\n","    -- (mutant: no LP lock on Drain hand-offs)\n")])
variant('Rc8Flags4', [("def flagsOk (flags : UInt8) : Bool := (flags &&& 0xFE) == 0","def flagsOk (flags : UInt8) : Bool := (flags &&& 0xFA) == 0 -- (mutant: bit 2 admitted)")])
# the ELF of the same mutant (ExitV7.flags_admitted no longer holds: dropped so the module compiles)
variant('Rc8Flags4E', [("def flagsOk (flags : UInt8) : Bool := (flags &&& 0xFE) == 0","def flagsOk (flags : UInt8) : Bool := (flags &&& 0xFA) == 0 -- (mutant: bit 2 admitted)"),
  ("/-- v8 flags: only reduce-only (bit 0) is admitted. -/\ntheorem flags_admitted : flagsOk 0 = true ∧ flagsOk 1 = true ∧ flagsOk 2 = false ∧ flagsOk 4 = false ∧\n    flagsOk 5 = false := by decide","-- (mutant: flags_admitted dropped)")])
# v8f (council r13 #1): the SetDials σ-raise lock check; rows of e2e/v8/risk-fund-e2e.ts section SD / SDC
variant('Rc8DialsNoLock', [("    if oldPad < pad then\n      SolanaM.require (n >= 6) RErr.lpLock\n","    if false then -- (mutant: no lock check on a σ raise)\n      SolanaM.require (n >= 6) RErr.lpLock\n")])
variant('Rc8DialsOldPad', [("    storeU64 cData CfgOff.padBps (packWord (oldW >>> 16) pad)\n",""),
  ("      anchorTouch cData hc\n  log64 EVT_DIALS","      anchorTouch cData hc\n    storeU64 cData CfgOff.padBps (packWord ((← loadU64 cData CfgOff.padBps) >>> 16) pad) -- (mutant: the raise is checked at the OLD σ)\n  log64 EVT_DIALS")])
variant('Rc8DialsLe', [("    if oldPad < pad then\n","    if oldPad <= pad then -- (mutant: the same σ also needs the accounts)\n")])
# v8d (LOW-1): the closed-market branch of LpWithdraw and the dex binding of checkBoundMkt; rows of e2e/v8/ltv-rcv8-close-e2e.ts
variant('Rc8dNoClosed', [("  let closed ← boundMktClosed mkt cData\n","  let closed := false -- (mutant: no closed branch)\n")])
variant('Rc8dKeyOnly', [("  if !(← pubkeyEq (AccountView.ownerPtr mkt) (cData + CfgOff.percProg)) then return true\n  if (← AccountView.dataLen mkt) != Market.size then return true\n  let mData := AccountView.dataPtr mkt\n  if (← loadU32 mData 0) != MAGIC_MARKET then return true\n  if !(← pubkeyEq (mData + Market.dexOff) (cData + CfgOff.dex)) then return true\n  return (← Market.get_marketId mData) != (← loadU64 cData CfgOff.marketId)\n","  return true -- (mutant: closed whenever the key matches)\n")])
variant('Rc8dNoKey', [("  if !(← pubkeyEq (AccountView.keyPtr mkt) (cData + CfgOff.market)) then return false\n","  -- (mutant: closed rule at any key)\n")])
variant('Rc8dNoOwner', [("  if !(← pubkeyEq (AccountView.ownerPtr mkt) (cData + CfgOff.percProg)) then return true\n","  -- (mutant: owner not checked)\n")])
variant('Rc8dNoSize', [("  if (← AccountView.dataLen mkt) != Market.size then return true\n","  -- (mutant: size not checked)\n")])
variant('Rc8dNoMagic', [("  if (← loadU32 mData 0) != MAGIC_MARKET then return true\n","  -- (mutant: magic not checked)\n")])
variant('Rc8dNoDex', [("  if !(← pubkeyEq (mData + Market.dexOff) (cData + CfgOff.dex)) then return true\n","  -- (mutant: dex not checked)\n")])
variant('Rc8dNoMid', [("  return (← Market.get_marketId mData) != (← loadU64 cData CfgOff.marketId)\n","  return false -- (mutant: marketId not compared)\n")])
variant('Rc8dBindNoDex', [("  requireKeyEq (AccountView.dataPtr mkt + Market.dexOff) (cData + CfgOff.dex) RErr.bindMismatch\n","  -- (mutant: checkBoundMkt without dex)\n")])
variant('Rc8dNoHeld', [("  SolanaM.require (held <= (← lpEquity (AccountView.dataPtr pfl))) RErr.rxIm\n","  let _ := held -- (mutant: closed branch ignores rxHeld)\n")])
# v8d (PROD-030): the LpWithdraw anchor budget; rows of e2e/v8/rc-ratchet-e2e.ts (docs/risk-spec-2.11.md "The anchor")
ANC_THM_MIN=("/-- With records open and a code stored, a lock check never raises the code. -/\ntheorem anchorNext_le_code (opn code hc : UInt64) (hc0 : code ≠ 0) : anchorNext opn code hc ≤ code := by\n  unfold anchorNext; split\n  · exact UInt64.zero_le\n  · rename_i h0; simp only [beq_iff_eq, hc0, ↓reduceIte]; split\n    · rename_i h; exact UInt64.le_of_lt h\n    · exact UInt64.le_refl _\n\n/-- ... and never stores more than its own headroom code. -/\ntheorem anchorNext_le_hc (opn code hc : UInt64) : anchorNext opn code hc ≤ hc := by\n  have hcap := (capCode_le hc).1\n  unfold anchorNext; split\n  · exact UInt64.zero_le\n  · split\n    · exact hcap\n    · split\n      · exact hcap\n      · rename_i h; exact UInt64.le_trans (UInt64.not_lt.mp h) hcap\n\n","-- (mutant: anchorNext_le_code / anchorNext_le_hc dropped)\n")
ANC_MIN=("  if opn == 0 then 0 else if code == 0 then capCode hc else if capCode hc < code then capCode hc else code","  if opn == 0 then 0 else capCode hc + 0 * code -- (mutant: a lock check overwrites the code)")
WD_THM=("/-- An admitted withdrawal under a stored code spends exactly its amount, without wrapping. -/\ntheorem wdNext_spend","/-- (mutant: wdNext_spend dropped) -/\ntheorem wdNext_spend_dropped")
WD_SPEND=("def wdNext (code amount hc : UInt64) : UInt64 := if code == 0 then capCode hc else code - amount","def wdNext (code amount hc : UInt64) : UInt64 := if code == 0 then capCode hc else code + 0 * amount -- (mutant: no spend)")
variant('Rc8dRNoBudget', [("    if (rcLraw ||| rcSraw) != 0 && st != STATUS_RESOLVED && st != STATUS_TOMBSTONED then\n","    if false && st == st then -- (mutant: no anchor budget on LpWithdraw)\n")])
variant('Rc8dRNoMin', [ANC_MIN])
variant('Rc8dRNoMinE', [ANC_MIN, ANC_THM_MIN])
variant('Rc8dRNoSpend', [WD_SPEND])
variant('Rc8dRNoSpendE', [WD_SPEND, ("    amount < code ∧ (wdNext code amount hc).toNat + amount.toNat = code.toNat := by\n  have hl : amount < code := by simpa [wdOk, hc0] using h\n  refine ⟨hl, ?_⟩\n  simp only [wdNext, beq_iff_eq, hc0, ↓reduceIte]\n  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hl)]\n  have := UInt64.lt_iff_toNat_lt.mp hl; omega\n","    amount < code := by simpa [wdOk, hc0] using h -- (mutant: the spend half dropped)\n")])
variant('Rc8dRNoCap', [("def capCode (hc : UInt64) : UInt64 := if hc > CODE_MAX then CODE_MAX else hc","def capCode (hc : UInt64) : UInt64 := hc -- (mutant: no 48-bit cap)")])
variant('Rc8dRNoClear', [("  if (l2 ||| s2) == 0 then\n    storeU64 cData CfgOff.padBps ((← loadU64 cData CfgOff.padBps) &&& PAD_MASK)\n","  -- (mutant: records at zero keep the code)\n")])
variant('Rc8dRNoFinal', [("    if (rcLraw ||| rcSraw) != 0 && st != STATUS_RESOLVED && st != STATUS_TOMBSTONED then\n","    if (rcLraw ||| rcSraw) != 0 && st == st then -- (mutant: no final-status exception)\n")])
variant('Rc8dRUpgFree', [("def wdNext (code amount hc : UInt64) : UInt64 := if code == 0 then capCode hc else code - amount","def wdNext (code amount hc : UInt64) : UInt64 := if code == 0 then 0 * hc else code - amount -- (mutant: a cfg with no code stays unbounded)")])
variant('Rc8dRUpgRefuse', [("def wdOk (code amount : UInt64) : Bool := code == 0 || amount < code","def wdOk (code amount : UInt64) : Bool := amount < code -- (mutant: a cfg with no code refuses)")])
variant('Rc8dRNoWritable', [("      SolanaM.require (← AccountView.isWritable rcfg) RErr.oiLock\n","      -- (mutant: no writable check, the runtime refuses the write instead)\n")])
variant('Rc8dRDialsNoTouch', [("      SolanaM.require (hc != 0) RErr.lpLock\n      anchorTouch cData hc\n","      SolanaM.require (hc != 0) RErr.lpLock\n      -- (mutant: a σ raise keeps the code)\n")])
variant('Rc8dRFillNoTouch', [("  -- v8d (PROD-030): the anchor code takes this check's headroom (or keeps a smaller stored one)\n  anchorTouch cData hc\n","  -- (mutant: fills store no code)\n")])
variant('Rc8dRPadNoMask', [("  let pad := (← loadU64 cData CfgOff.padBps) &&& PAD_MASK\n","  let pad ← loadU64 cData CfgOff.padBps -- (mutant: σ read with the code bits)\n")])
variant('Rc8CaseNo5', [("  else if c + 2 <= q then 4\n  else 5","  else if c + 2 <= q then 4\n  else 3 -- (mutant: no case 5)")])
variant('Rc8SplitJ', [("def splitJ (q c : UInt64) : UInt64 := if c >= 4 then q + 2 - c else q","def splitJ (q c : UInt64) : UInt64 := if c >= 4 then q + 1 - c else q -- (mutant)")])
PY
[ "${GEN_ONLY:-0}" = 1 ] && exit 0
: > logs/elf-risk-v8-variants.log
D=${PIN_DIR:-$HOME/leanmig/src/percolator-lean-a653dcf}; LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
for v in ${@:-Rc8NoRxGate Rc8NoLpLock Rc8NoLpwLock Rc8NoRxWdGate Rc8SplitAnyCase Rc8SplitUnc Rc8DrainCase5 Rc8Flags4E Rc8NoRxSWdGate Rc8DrainNoLock Rc8SplitNoRxGate Rc8NoStress Rc8NoStressLoss Rc8LossW Rc8NoHeld Rc8NoTopUp Rc8NoDebt Rc8dNoClosed Rc8dKeyOnly Rc8dNoKey Rc8dNoOwner Rc8dNoSize Rc8dNoMagic Rc8dNoDex Rc8dNoMid Rc8dBindNoDex Rc8dNoHeld Rc8dRNoBudget Rc8dRNoMinE Rc8dRNoSpendE Rc8dRNoClear Rc8dRNoFinal Rc8dRUpgFree Rc8dRUpgRefuse Rc8dRNoWritable Rc8dRDialsNoTouch Rc8dRFillNoTouch Rc8dRPadNoMask}; do
  n=risk_$(echo ${v#Rc} | tr A-Z a-z)
  { lake build Companions.Variants.$v 2>&1 | grep -E "error" || true; \
    LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" "$LSB" build Companions.Variants.$v Companions.Variants.$v.entrypoint -o build/$n.so 2>&1 | tail -2; } >> logs/elf-risk-v8-variants.log
done
grep -E "error" logs/elf-risk-v8-variants.log || true
shasum -a 256 build/risk_8*.so
