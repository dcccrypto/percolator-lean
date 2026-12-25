#!/bin/bash
# Test-only mutants of Companions/LongTailVault.lean for fail-first (RED) evidence (never deployed outside the local simnet):
#  LtvSeniorFirst = seniors charged first: senior value := V - juniorNet (not min(V, C))   -> R1 / W3c / R7 price rows go RED
#  LtvNoCover     = no junior-cover check on senior deposits                                -> S3.junior-cover-floor lands (RED)
#  LtvNoJrFloor   = no floor check on junior withdrawals                                    -> J3.breaks-the-floor lands / wrong code (RED)
#  LtvNoCooldown  = redemption cooldown removed                                             -> R4.exec-before-cooldown lands (RED)
#  LtvNoFresh     = LP freshness requirement removed                                        -> W2.stale-lp-refused lands (RED)
#  LtvNoOutside   = RC27-3 closed-vault rule removed                                        -> O1.outsider-refused lands (RED)
#  LtvNoOwner     = junior-owner check removed on junior withdrawals                        -> J3.not-the-junior-owner lands (RED)
#  LtvNoImpaired  = impaired vaults accept senior deposits at the old claim                 -> W5.impaired-no-senior-deposits lands (RED)
#  LtvNoMinJunior = junior residual minimum ($500 or zero) removed on withdrawals          -> J3.min-junior-residual lands (RED)
#  LtvNoWorseOf   = payout ignores the request-time value                                   -> R12.worse-of-uses-request-value goes RED
#  LtvNoLpAuthPin = InitVault does not check that the RC's lpAuth is our PDA                -> I0.rc-lpauth-is-not-our-pda lands (RED)
# v2 (lane lean-ltv-fix, council lean-ltv-r1), run with TEST=ltv-findings-e2e.ts:
#  LtvNoRootPin     = InitVault does not pin percProg / rcProg to the root                  -> P2 / P3 land (RED)
#  LtvNoUpgradeAuth = InitRoot without the upgrade-authority check                          -> P1 lands (RED)
#  LtvNoRelayPin    = InitVault does not require the smoothed FeedRelay oracle              -> O1 / O2 land (RED)
#  LtvNoPostOracle  = v1 freshness (lastRefreshSlot only, no market context)                -> F1 lands (RED)
#  LtvNoOracleAge   = no oracle-age check with an open LP                                   -> F3 / F4 land (RED)
#  LtvDeadFloor     = floor on the full claim incl. the dead shares (v1)                    -> B1 / B5 refused (RED)
#  LtvNoImCushion   = junior withdrawal ignores the LP's Core IM                            -> I1 lands (RED)
# v3 (lane lean-ltv-fix2, council lean-ltv-r2), run with TEST=ltv-findings2-e2e.ts:
#  LtvNoSrcOwner  = InitVault does not check the relay's source owner against the root allowlist  -> S1 lands (RED)
#  LtvNoGuardian  = InitVault does not check the relay guardian against the root's                -> S2 lands (RED)
#  LtvNoSrcAge    = no canonical bound on the relay's maxSourceAge                                -> S3 lands (RED)
#  LtvNoSrcConf   = no canonical bound on the relay's maxConfBps                                  -> S4 lands (RED)
#  LtvNoDialAuth  = InitVault does not pin the RC's riskAuth to the root's dialAuth               -> S5 lands (RED)
# v4 (lane lean-feedrelay-fix6, council lean-feedrelay-r6 #5), killed by ci/check-ltv-relay-native.lean and ci/check-identity-rule.lean:
#  LtvNoRelayVer       = checkRelayOracle accepts any relay cfg version                         -> native V2 / V4 cases, term check
#  LtvRelaySwitchboard = checkRelayOracle accepts a Switchboard relay again (the v3 set)        -> native SB case, term check
# v5 (lane lean-ltv-fix3, council lean-ltv-r3), run with TEST=ltv-findings3-e2e.ts, fixture RC (make-rc-exitlane-fixture.sh), LTV_EXIT_LANE=1:
#  LtvNoExitLane     = seniors take the records gate (gate 0) even on a lane root              -> K1 refused 1029 (RED)
#  LtvCfgNoLane      = InitVault books cfg.exitLane = 0 whatever the root says                  -> K1 refused 1029, K1c books (RED)
#  LtvOutsideAnyRc   = allowOutside accepted on a root without the exit lane (no 1125)          -> K4 lands (RED)
#  LtvJrExitLane     = the junior always takes the exit lane (gate 1)                           -> K2 lands, K10e gate 1 (RED)
#  LtvJrAlwaysRecords = the junior never takes the lane (no live senior left)                   -> K2c refused 1029 (RED)
#  LtvNoStaleGate    = stale / non-ACTIVE exits land with the junior below IM (first mover)     -> K6 / K6b land (RED)
#  LtvStaleAlwaysHold = every stale exit waits, also when the junior covers IM                  -> findings2 E1 refused (RED)
#  LtvDepNoLane      = a legacy cfg (exitLane 0, allowOutside 1) takes outside deposits          -> K4d lands (RED)
#  LtvNoStatusStale  = markStale ignores the market status (age only)                           -> K6b lands (RED)
#  LtvNoAgeStale     = markStale ignores the oracle age (status only)                           -> K6 lands (RED)
#  LtvRcfgExact      = InitVault requires the RC v3 cfg size (464 B) again                       -> K9 refused (RED)
#  LtvNoHdrMin       = no RC cfg length check (header read past a short account)                -> K9b wrong error (RED)
#  LtvNoFwd          = the RC extras are not forwarded (always 11 accounts)                     -> K10a / K10e count 11 (RED)
#  LtvNoExtraCap     = ExecRedeem accepts any account count >= 15                                -> K10b lands (RED)
#  LtvJrNoExtraCap   = WithdrawJunior accepts any account count >= 14                            -> K10d lands (RED)
#  LtvRootLaneAny    = InitRoot accepts any exitLane byte                                       -> K0b lands (RED)
#  LtvRootShortData  = InitRoot accepts the 168 B v4 data (lane byte read past the data)        -> K0c (RED)
#  LtvNoSlot2        = the relay source owner is matched against allowlist slots 0 / 1 only     -> K8a refused 1120 (RED)
# v6 (lane lean-ltv-fix4, council lean-ltv-r4 veto A6, PROD-017 creator-only), run with TEST=ltv-findings4-e2e.ts (RC fixture, lane 0):
#  LtvRootLaneOk  = InitRoot accepts exitLane = 1 again (no 1127)                             -> L1 / L1s land (RED)
#  LtvVaultLaneOk = InitVault accepts a root carrying exitLane = 1 (no 1127)                   -> L2 / L2b land (RED)
#  LtvLaneConstOn = EXIT_LANE_ON := true (a legacy cfg carrying exitLane = 1 takes the lane again)  -> L9 / L9b / L9c (RED)
#  LtvSrLaneOn    = ExecRedeem reads cfg.exitLane without EXIT_LANE_ON (senior lane payout)         -> L9b (RED)
#  LtvJrLaneOn    = WithdrawJunior reads cfg.exitLane without EXIT_LANE_ON (junior strips the LP)  -> L9 (RED)
#  LtvDepLaneOn   = DepositSenior reads cfg.exitLane without EXIT_LANE_ON (outside money)           -> L9c (RED)
#  LtvLaneOn      = TEST-ONLY dormant-path build: both v6 refusals, the 1127 constant and EXIT_LANE_ON removed; its ELF is b1d0b280 byte for byte
#                   (the r4-reviewed v5 ELF), so the v5 lane evidence (lane lean-ltv-fix3) covers the dormant exit-lane code verbatim
# v7 (lane ltv-rcv8, council lean-ltv-r6 veto A2, PROD-027), run with TEST=v8/ltv-rcv8-e2e.ts (RC v8c 54f02ed6), SCEN=S12,RW,RL,RS,DUST:
#  LtvNoRcLock      = both creator-side withdrawal paths skip the records lock                    -> RW1 / RW2.* / RW3 / RT* / S121 / RL5-7 / DUST2 (RED)
#  LtvLockJrOnly    = only WithdrawJunior is locked (ExecRedeem is not)                           -> RL5 / RL7 (RED)
#  LtvLockSrOnly    = only ExecRedeem is locked (WithdrawJunior is not)                           -> RW1 / RL6 / S121 (RED)
#  LtvLockNoFinal   = no RESOLVED / TOMBSTONED exception                                          -> RL10.resolved / RL10.tombstoned (RED)
#  LtvLockWinddownOk = WINDDOWN counts as final                                                   -> RL9 (RED)
#  LtvLockLongOnly  = only rcLong is read (rcShort ignored)                                       -> RSS1 (RED)
#  LtvLockShortOnly = only rcShort is read (rcLong ignored)                                       -> RSL1 (RED)
#  LtvNoRcVerInit   = InitVault does not check the RC version byte                                -> RL1.* (RED)
#  LtvNoRcVerWd     = withdrawals do not check the RC version byte                                -> RL8 (RED)
#  LtvOldHdrMin     = RC cfg length check back at 200 B                                           -> RL2 / RL2b (RED)
# v7 LOW-1 (joint with RC v8d), run with TEST=v8/ltv-rcv8-close-e2e.ts on the v8d RC: the lock reads a closed bound market as RESOLVED
#  LtvNoClosed      = the v7 r7 lock (owner / size required: a closed market refuses)             -> RX5b / RS2 / RF.owner / RF.size (RED)
#  LtvClosedAlways  = every market read as closed (lock never applies)                           -> RF0 (RED)
#  LtvCloseNoOwner / LtvCloseNoSize / LtvCloseNoMagic / LtvCloseNoDex / LtvCloseNoMid = one identity fact dropped -> RF.owner / .size / .magic / .dex / .marketid (RED)
# Usage: ./make-variants-ltv.sh   (builds build/ltv_<variant>.so, logs/elf-ltv-variants.log)
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
mkdir -p Companions/Variants build logs
python3 - <<'PY'
src=open('Companions/LongTailVault.lean').read()
def variant(name, pairs):
    s=src.replace('namespace Companions.LongTailVault',f'namespace Companions.Variants.{name}').replace('end Companions.LongTailVault',f'end Companions.Variants.{name}')
    for old,new in pairs:
        assert old in s, (name, old[:70]); s=s.replace(old,new)
    open(f'Companions/Variants/{name}.lean','w').write(s)
variant('LtvSeniorFirst', [
 ("  let val ← mulDiv64 sh (minU64 v c) s\n","  let jn ← loadU64 cData CfgOff.juniorNet\n  let val ← mulDiv64 sh (if v > jn then v - jn else 0) s\n"),
 ("  let nowVal ← mulDiv64 sh (minU64 v c) s\n","  let jn ← loadU64 cData CfgOff.juniorNet\n  let nowVal ← mulDiv64 sh (if v > jn then v - jn else 0) s\n")])
variant('LtvNoCover', [("  SolanaM.require (depCoverU v c need) LErr.juniorCover\n","  -- (mutant: junior cover not required)\n")])
variant('LtvNoJrFloor', [("  SolanaM.require (jrCoverOk j a need) LErr.juniorCover\n","  SolanaM.require (a <= j) LErr.juniorCover -- (mutant: junior floor not required)\n")])
variant('LtvNoCooldown', [("  SolanaM.require (now >= (← loadU64 hData ShOff.reqSlot) + (← loadU64 cData CfgOff.cooldown)) LErr.cooldown\n","  -- (mutant: no cooldown)\n")])
variant('LtvNoFresh', [("  Core.Kernels.checkAllLegsFreshLoop lpData ctx now 0 true\n","  pure ()\n")])
variant('LtvNoOutside', [("  SolanaM.require (allow == 1 || isJr) LErr.outsideClosed\n","  -- (mutant: closed-vault rule removed)\n")])
variant('LtvNoOwner', [("  requireKeyEq (AccountView.keyPtr jr) (cData + CfgOff.juniorOwner) LErr.unauthorized\n  requireRcRecordsClosed rcProg rcfg percProg mkt -- v7 (PROD-027)\n  let a ← loadU64 ix.ptr 8\n","  requireRcRecordsClosed rcProg rcfg percProg mkt -- v7 (PROD-027)\n  let a ← loadU64 ix.ptr 8\n")])
variant('LtvNoImpaired', [("  SolanaM.require (depSolventU v c) LErr.impaired\n","  -- (mutant: impaired deposits allowed)\n")])
variant('LtvNoMinJunior', [("  SolanaM.require (jrResidualOk j2 (← loadU64 cData CfgOff.minJunior)) LErr.minJunior\n","  -- (mutant: no junior residual minimum)\n")])
variant('LtvNoWorseOf', [("  let pay := minU64 reqVal nowVal\n","  let pay := nowVal\n  let _ := reqVal\n")])
variant('LtvNoLpAuthPin', [("  requireKeyEq (rData + 168) (AccountView.keyPtr ltvPda)   LErr.bindMismatch\n","  -- (mutant: RC lpAuth not pinned to our PDA)\n")])
variant('LtvNoRootPin', [("  requireKeyEq (AccountView.keyPtr percProg) (rt + RootOff.percProg) LErr.progMismatch\n  requireKeyEq (AccountView.keyPtr rcProg)   (rt + RootOff.rcProg)   LErr.progMismatch\n","  -- (mutant: program ids not pinned)\n")])
variant('LtvNoUpgradeAuth', [("  requireUpgradeAuthority selfProg progData authority progId\n","  -- (mutant: anyone may write the root)\n")])
variant('LtvNoRelayPin', [("  requireFunded relay; checkRelayOracle rt relay mkt mData\n","  requireFunded relay; -- (mutant: any oracle)\n")])
variant('LtvNoPostOracle', [("  Core.Kernels.checkAllLegsFreshLoop lpData ctx now 0 true\n","  Core.Kernels.checkAllLegsFreshLoop lpData 0 now 0 false -- (mutant: v1 freshness)\n")])
variant('LtvNoOracleAge', [("  if needOracle && isOpen then\n","  if needOracle && isOpen && false then\n")])
variant('LtvDeadFloor', [("  let fl ← floorNeed live (← loadU64 cData CfgOff.floorBps)\n","  let fl ← floorNeed c (← loadU64 cData CfgOff.floorBps) -- (mutant: v1 floor incl. dead claim)\n")])
variant('LtvNoImCushion', [("  let need ← checkedAdd64 fl (← PortfolioHeader.get_totalIm lpData)\n","  let need := fl -- (mutant: no IM cushion)\n")])
variant('LtvNoSrcOwner', [("  SolanaM.require (ok0 || ok1 || ok2) LErr.badSource\n","  let _ := ok0 || ok1 || ok2 -- (mutant: source owner not on the allowlist is accepted)\n")])
variant('LtvNoGuardian', [("  requireKeyEq (rData + FeedRelay.CfgOff.guardian) (rt + RootOff.oracleGuardian) LErr.badGuardian\n","  -- (mutant: any relay guardian)\n")])
variant('LtvNoSrcAge', [("  SolanaM.require (age >= 1 && age <= CANON_MAX_AGE_SECS) LErr.badTerms   -- v4: Pyth only (publish-time seconds)\n","  let _ := age -- (mutant: any source age)\n")])
variant('LtvNoRelayVer', [("  SolanaM.require ((← loadU8 rData FeedRelay.CfgOff.version) == FeedRelay.RELAY_VERSION) LErr.badRelayVer\n","  -- (mutant: any relay cfg version)\n")])
variant('LtvRelaySwitchboard', [("  SolanaM.require (FeedRelay.relayAcceptsType sType) LErr.badSource\n","  SolanaM.require (sType == OracleAdapter.FEED_PYTH_V2 || sType == OracleAdapter.FEED_SWITCHBOARD) LErr.badSource -- (mutant: the v3 set)\n")])
variant('LtvNoSrcConf', [("  SolanaM.require ((← loadU64 rData FeedRelay.CfgOff.maxConfBps) <= CANON_MAX_CONF_BPS) LErr.badTerms\n","  -- (mutant: any source confidence)\n")])
variant('LtvNoDialAuth', [("  requireKeyEq (rData + 136) (rt + RootOff.dialAuth)       LErr.badDialAuth\n","  -- (mutant: any RC dial authority)\n")])
# ---- v5 (r3)
variant('LtvNoExitLane', [("  let gate : UInt8 := if EXIT_LANE_ON && (← loadU8 cData CfgOff.exitLane) == 1 then GATE_EXIT_LANE else GATE_RECORDS\n","  let gate : UInt8 := GATE_RECORDS -- (mutant: seniors on the records gate)\n")])
variant('LtvCfgNoLane', [("  storeU8  cData CfgOff.exitLane lane\n","  storeU8  cData CfgOff.exitLane 0 -- (mutant: lane never booked)\n")])
variant('LtvOutsideAnyRc', [("  SolanaM.require (allow == 0 || lane == 1) LErr.noExitLane\n","  -- (mutant: outside money without an exit lane)\n")])
variant('LtvJrExitLane', [("  let jGate : UInt8 := if EXIT_LANE_ON && (← loadU8 cData CfgOff.exitLane) == 1 && live == 0 then GATE_EXIT_LANE else GATE_RECORDS\n","  let jGate : UInt8 := GATE_EXIT_LANE -- (mutant: junior always on the lane)\n")])
variant('LtvJrAlwaysRecords', [("  let jGate : UInt8 := if EXIT_LANE_ON && (← loadU8 cData CfgOff.exitLane) == 1 && live == 0 then GATE_EXIT_LANE else GATE_RECORDS\n","  let jGate : UInt8 := GATE_RECORDS -- (mutant: junior never on the lane)\n")])
variant('LtvNoStaleGate', [("  SolanaM.require (!stale || staleValU v imNow >= minU64 v c) LErr.staleHold\n","  let _ := (stale, imNow) -- (mutant: no stale gate)\n")])
variant('LtvStaleAlwaysHold', [("  SolanaM.require (!stale || staleValU v imNow >= minU64 v c) LErr.staleHold\n","  SolanaM.require (!stale) LErr.staleHold -- (mutant: every stale exit waits)\n  let _ := imNow\n")])
variant('LtvDepNoLane', [("  SolanaM.require (isJr || (EXIT_LANE_ON && (← loadU8 cData CfgOff.exitLane) == 1)) LErr.noExitLane\n","  -- (mutant: legacy cfgs take outside money)\n")])
variant('LtvNoStatusStale', [("  return age > maxStale || st != STATUS_ACTIVE\n","  let _ := st\n  return age > maxStale -- (mutant: status ignored)\n")])
variant('LtvNoAgeStale', [("  return age > maxStale || st != STATUS_ACTIVE\n","  let _ := (age, maxStale)\n  return st != STATUS_ACTIVE -- (mutant: age ignored)\n")])
variant('LtvRcfgExact', [("  SolanaM.require ((← AccountView.dataLen rcfg) >= RC_HDR_MIN) Err.invalidAccountData\n","  SolanaM.require ((← AccountView.dataLen rcfg) == 464) Err.invalidAccountData -- (mutant: v4 exact size)\n")])
variant('LtvNoHdrMin', [("  SolanaM.require ((← AccountView.dataLen rcfg) >= RC_HDR_MIN) Err.invalidAccountData\n","  -- (mutant: no RC cfg length check)\n")])
variant('LtvNoFwd', [("  let rc ← if nx >= 2 then do\n","  let rc ← if nx >= 99 then do\n"),("    else if nx >= 1 then do\n      writeInstruction buf (AccountView.keyPtr rcProg) metas 12","    else if nx >= 99 then do\n      writeInstruction buf (AccountView.keyPtr rcProg) metas 12")])
variant('LtvNoExtraCap', [("  SolanaM.require (n >= 15 && n <= 17) Err.invalidInstructionData\n","  SolanaM.require (n >= 15) Err.invalidInstructionData -- (mutant: any extras)\n")])
variant('LtvJrNoExtraCap', [("  SolanaM.require (n >= 14 && n <= 16 && ix.len >= 16) Err.invalidInstructionData\n","  SolanaM.require (n >= 14 && ix.len >= 16) Err.invalidInstructionData -- (mutant: any extras)\n")])
variant('LtvRootLaneAny', [("  SolanaM.require (lane <= 1) LErr.badParams\n","  -- (mutant: any exitLane byte)\n")])
variant('LtvRootShortData', [("  SolanaM.require (n >= 7 && ix.len >= 176) Err.invalidInstructionData\n","  SolanaM.require (n >= 7 && ix.len >= 168) Err.invalidInstructionData -- (mutant: v4 length)\n")])
variant('LtvNoSlot2', [("  SolanaM.require (ok0 || ok1 || ok2) LErr.badSource\n","  SolanaM.require (ok0 || ok1) LErr.badSource -- (mutant: slot 2 ignored)\n  let _ := ok2\n")])
# ---- v6 (r4, PROD-017)
RG=("  -- v6 (council lean-ltv-r4 veto A6, PROD-017): the exit lane is off for the creator-only beta; the byte stays in the layout (always 0)\n"
    "  SolanaM.require (lane == 0) LErr.laneOff\n")
VG=("  -- v6 (council lean-ltv-r4 veto A6, PROD-017): creator-only beta: no vault on a root that declares the exit lane (also a root written by\n"
    "  -- an older ELF), so cfg.exitLane is always 0 below and every withdrawal of this vault takes the RC's records gate\n"
    "  SolanaM.require (lane == 0) LErr.laneOff\n")
variant('LtvRootLaneOk', [(RG,"  -- (mutant: InitRoot accepts exitLane = 1)\n")])
variant('LtvVaultLaneOk', [(VG,"  -- (mutant: InitVault accepts a lane root)\n")])
LD="  def laneOff        : UInt64 := 1127 -- v6 (council lean-ltv-r4 veto A6, PROD-017): the exit lane is off for the creator-only beta (InitRoot exitLane = 1, InitVault on such a root)\n"
DEFB=("/-- v6 (PROD-017, self-attack 4 A4): the exit lane is OFF in this build. Every use of `cfg.exitLane` is conjoined with this constant, so\n"
      "    a cfg that already carries exitLane = 1 (written by the v5 ELF at the same program id before an in-place upgrade) is treated as 0:\n"
      "    gate 0 for every withdrawal and no outside deposits. The dormant v5 branches stay in the source for the joint LTV + RC v8 round. -/\n"
      "def EXIT_LANE_ON : Bool := false\n")
variant('LtvLaneOn', [(RG,""),(VG,""),(LD,""),(DEFB,""),("  let gate : UInt8 := if EXIT_LANE_ON && (← loadU8 cData CfgOff.exitLane) == 1 then GATE_EXIT_LANE else GATE_RECORDS\n","  let gate : UInt8 := if (← loadU8 cData CfgOff.exitLane) == 1 then GATE_EXIT_LANE else GATE_RECORDS\n"),("  let jGate : UInt8 := if EXIT_LANE_ON && (← loadU8 cData CfgOff.exitLane) == 1 && live == 0 then GATE_EXIT_LANE else GATE_RECORDS\n","  let jGate : UInt8 := if (← loadU8 cData CfgOff.exitLane) == 1 && live == 0 then GATE_EXIT_LANE else GATE_RECORDS\n"),("  SolanaM.require (isJr || (EXIT_LANE_ON && (← loadU8 cData CfgOff.exitLane) == 1)) LErr.noExitLane\n","  SolanaM.require (isJr || (← loadU8 cData CfgOff.exitLane) == 1) LErr.noExitLane\n")])
variant('LtvLaneConstOn', [("def EXIT_LANE_ON : Bool := false\n","def EXIT_LANE_ON : Bool := true -- (mutant: exit lane on)\n")])
variant('LtvSrLaneOn', [("  let gate : UInt8 := if EXIT_LANE_ON && (← loadU8 cData CfgOff.exitLane) == 1 then GATE_EXIT_LANE else GATE_RECORDS\n","  let gate : UInt8 := if (← loadU8 cData CfgOff.exitLane) == 1 then GATE_EXIT_LANE else GATE_RECORDS\n")])
variant('LtvJrLaneOn', [("  let jGate : UInt8 := if EXIT_LANE_ON && (← loadU8 cData CfgOff.exitLane) == 1 && live == 0 then GATE_EXIT_LANE else GATE_RECORDS\n","  let jGate : UInt8 := if (← loadU8 cData CfgOff.exitLane) == 1 && live == 0 then GATE_EXIT_LANE else GATE_RECORDS\n")])
variant('LtvDepLaneOn', [("  SolanaM.require (isJr || (EXIT_LANE_ON && (← loadU8 cData CfgOff.exitLane) == 1)) LErr.noExitLane\n","  SolanaM.require (isJr || (← loadU8 cData CfgOff.exitLane) == 1) LErr.noExitLane\n")])
# ---- v7 (PROD-027)
LK="  requireRcRecordsClosed rcProg rcfg percProg mkt -- v7 (PROD-027)\n"
variant('LtvNoRcLock', [(LK,"  -- (mutant: no creator lock)\n")])
variant('LtvLockJrOnly', [("  checkHolder holder cfg owner progId\n"+LK,"  checkHolder holder cfg owner progId\n")])
variant('LtvLockSrOnly', [("  requireKeyEq (AccountView.keyPtr jr) (cData + CfgOff.juniorOwner) LErr.unauthorized\n"+LK,"  requireKeyEq (AccountView.keyPtr jr) (cData + CfgOff.juniorOwner) LErr.unauthorized\n")])
LR="  SolanaM.require (rcLockOk l s st) LErr.rcRecordsOpen\n"
variant('LtvLockNoFinal', [(LR,"  SolanaM.require (l == 0 && s == 0) LErr.rcRecordsOpen -- (mutant: no final-market exception)\n  let _ := st\n")])
variant('LtvLockWinddownOk', [(LR,"  SolanaM.require (rcLockOk l s st || st == STATUS_WINDDOWN) LErr.rcRecordsOpen -- (mutant: WINDDOWN is final)\n")])
variant('LtvLockLongOnly', [(LR,"  SolanaM.require (rcLockOk l 0 st) LErr.rcRecordsOpen -- (mutant: rcShort ignored)\n  let _ := s\n")])
variant('LtvLockShortOnly', [(LR,"  SolanaM.require (rcLockOk 0 s st) LErr.rcRecordsOpen -- (mutant: rcLong ignored)\n  let _ := l\n")])
VI="  SolanaM.require ((← loadU32 rData 0) == MAGIC_RCFG) PErr.invalidMagic\n  SolanaM.require ((← loadU8 rData RC_VERSION_OFF) == RC_VERSION) LErr.rcVersion\n"
variant('LtvNoRcVerInit', [(VI,"  SolanaM.require ((← loadU32 rData 0) == MAGIC_RCFG) PErr.invalidMagic\n")])
VW="  let rData := AccountView.dataPtr rcfg\n  SolanaM.require ((← loadU8 rData RC_VERSION_OFF) == RC_VERSION) LErr.rcVersion\n  let l ←"
variant('LtvNoRcVerWd', [(VW,"  let rData := AccountView.dataPtr rcfg\n  let l ←")])
variant('LtvOldHdrMin', [("(← AccountView.dataLen rcfg) >= RC_HDR_MIN)","(← AccountView.dataLen rcfg) >= 200)")])
# ---- v7 LOW-1 (joint with RC v8d)
BS="  let st ← boundMktStatus percProg mkt rData\n"
variant('LtvNoClosed', [(BS,"  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner\n  SolanaM.require ((← AccountView.dataLen mkt) == Market.size) Err.invalidAccountData\n  let st ← loadU8 (AccountView.dataPtr mkt) Market.statusOff -- (mutant: v7 r7 lock)\n")])
variant('LtvClosedAlways', [(BS,"  let st := lockStatus false 0 -- (mutant: every market read as closed)\n")])
variant('LtvCloseNoOwner', [("  if !(← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) then return lockStatus false 0\n","  -- (mutant: owner not checked)\n")])
variant('LtvCloseNoSize', [("  if (← AccountView.dataLen mkt) != Market.size then return lockStatus false 0\n","  -- (mutant: size not checked)\n")])
variant('LtvCloseNoMagic', [("  if (← loadU32 mData 0) != MAGIC_MARKET then return lockStatus false 0\n","  -- (mutant: magic not checked)\n")])
variant('LtvCloseNoDex', [("  if !(← pubkeyEq (mData + Market.dexOff) (rData + RC_DEX_OFF)) then return lockStatus false 0\n","  -- (mutant: dex not checked)\n")])
variant('LtvCloseNoMid', [("  if (← Market.get_marketId mData) != (← loadU64 rData RC_MARKETID_OFF) then return lockStatus false 0\n","  -- (mutant: marketId not compared)\n")])
PY
[ "${GEN_ONLY:-0}" = 1 ] && exit 0   # GEN_ONLY=1: write Companions/Variants/Ltv*.lean only (no ELF builds)
if [ -z "${ONLY:-}" ]; then : > logs/elf-ltv-variants.log; fi
for v in ${ONLY:-LtvSeniorFirst LtvNoCover LtvNoJrFloor LtvNoCooldown LtvNoFresh LtvNoOutside LtvNoOwner LtvNoImpaired LtvNoMinJunior LtvNoWorseOf LtvNoLpAuthPin LtvNoRootPin LtvNoUpgradeAuth LtvNoRelayPin LtvNoPostOracle LtvNoOracleAge LtvDeadFloor LtvNoImCushion LtvNoSrcOwner LtvNoGuardian LtvNoSrcAge LtvNoSrcConf LtvNoDialAuth LtvNoExitLane LtvCfgNoLane LtvOutsideAnyRc LtvJrExitLane LtvNoStaleGate LtvStaleAlwaysHold LtvDepNoLane LtvJrAlwaysRecords LtvNoStatusStale LtvNoAgeStale LtvRcfgExact LtvNoHdrMin LtvNoFwd LtvNoExtraCap LtvJrNoExtraCap LtvRootLaneAny LtvRootShortData LtvNoSlot2 LtvNoRcLock LtvLockJrOnly LtvLockSrOnly LtvLockNoFinal LtvLockWinddownOk LtvLockLongOnly LtvLockShortOnly LtvNoRcVerInit LtvNoRcVerWd LtvOldHdrMin LtvNoClosed LtvClosedAlways LtvCloseNoOwner LtvCloseNoSize LtvCloseNoMagic LtvCloseNoDex LtvCloseNoMid}; do
  n=ltv_$(echo ${v#Ltv} | tr A-Z a-z)
  ./build-ltv.sh Companions.Variants.$v $n 2>&1 | grep -v "^info\|Replayed\|^ℹ\|^trace" >> logs/elf-ltv-variants.log
done
shasum -a 256 build/ltv_*.so build/long_tail_vault.so
