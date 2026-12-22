#!/bin/bash
# Test-only mutants of Companions/PositionCustody.lean for fail-first (RED) evidence (these scripts deploy them to the local simnet only):
#  CustNoHolder  = N1 removed: no holder gate on Withdraw/Trade/TWM/SetMatcher/Close  -> the non-holder / transferred-NFT rows go RED
#  CustNoLock    = N3 removed: mint authority is not revoked at Open (supply can grow)   -> O1b.nft-supply-locked / O2a-O2c rows go RED
#  CustNoPda     = N2 removed at Open: the owner PDA is not verified and may sign       -> O0g.pda-is-a-wallet-that-signs lands (RED)
#  CustNoPflBind = portfolio != rec.portfolio is not checked                             -> T3e.portfolio-not-the-records rows go RED
#  v2 (council lean-custody-r1):
#  CustNoXferClear = Transfer does not clear the Core matcher binding                    -> X0i.binding-cleared-on-sale, F1b-F1d go RED
#  CustNoFreeze    = Open does not freeze the NFT account (gate accepts any state)       -> X0a-X0d (plain SPL transfer / burn / approve / owner change), F1a, F3a go RED
#  CustNoPin       = Open does not check percProg/dex against the cfg pins               -> O0h/O0i (foreign dex / unpinned core), F2a/F2b go RED
#  CustNoUpgAuth   = InitConfig does not check the upgrade authority                     -> CF0a.non-upgrade-authority-cannot-pin goes RED
#  v3 (council lean-custody-r2):
#  CustNoDestSigner = Op 7 does not require destOwner to sign                            -> findings2 D1/D2 RED
#  CustNoDestOwnerKey = Op 7 does not tie destOwner to destTok's token owner             -> findings2 D3 RED
#  CustNoInitCanon  = InitConfig accepts a non-canonical cfg address / bump              -> findings2 C0 RED
#  CustNoOpenCanon  = Open accepts any program-owned PCCF account as cfg                 -> findings2 C1 RED
#  CustNoCfgChecks  = checkCfg without the owner / size / magic checks                   -> findings2 C6-C8 RED (C2-C4 are also refused by the canonical-address check, so they do not catch it)
#  CustNoFreshDelegate  = checkFreshNftTokAcct without the delegate check (close-authority check kept) -> findings2 D4, D6 RED
#  CustNoFreshCloseAuth = checkFreshNftTokAcct without the close-authority check (delegate check kept) -> findings2 D5 RED
#  CustNoCloseTok   = Close does not close the NFT token account (rent stays)            -> findings F3c, main K6 RED
#  CustNoCloseThaw  = Close does not thaw before the burn                                -> main K rows RED (burn of a frozen account refused)
#  v4 (council lean-custody-r3, lane lean-custody-fix3; the v3 field guard and its CustNoGuard mutant are gone):
#  CustNoSnapshot   = Op 7 does not compare the portfolio hash with the committed snapshot -> findings3 V1/V2/T1, findings2 G1/G2/G5a/G5b RED
#  CustNoSnapLen    = Op 7 accepts the bare [7] and skips every v4 check for it         -> findings3 T2, findings2 G2b RED
#  CustNoDeadline   = Op 7 does not check the deadline slot                            -> findings3 E1 RED
#  CustNoLastIx     = Op 7 need not be the last instruction (no Instructions-sysvar check) -> findings3 W4/E2 RED
#  v5 (council lean-custody-r4, lane lean-custody-fix4):
#  CustNoTopLevel   = Op 7 need not be the running top-level instruction itself (wrapper CPI allowed) -> findings4 W5/W5b RED
#  CustNoLegMkt     = checkLegValue does not tie the market account to the leg's market key  -> findings4 M3 RED
#  CustNoStatus     = checkLegValue does not compare the market status with the committed one -> findings4 M5 RED
#  CustNoValueBound = checkSaleValue does not compare the K-drop cost with maxValueDrop      -> findings4 M1 RED
#  v6 (council lean-custody-r5, lane lean-custody-fix5):
#  CustNoMarkBound  = checkLegValue does not bound the mark move by maxMarkMove              -> findings5 K1a RED (a K-neutral mark step lands)
#  v7 (council lean-custody-r6, lane lean-custody-fix6):
#  CustMarkUpOnly   = only upward mark moves bounded                                        -> findings6 Kd1 RED (findings5 K1a too)
#  CustMarkDownOnly = only downward mark moves bounded                                      -> findings6 Ku1 RED
#  CustGiftNoVd     = gift mode without maxValueDrop = 2^64-1                               -> findings6 G3b RED
#  CustGiftNoMm     = gift mode without maxMarkMove = 2^64-1                                -> findings6 G3a RED
#  CustGiftNoZero   = gift mode without the zero snapshot                                   -> findings6 G4 RED
#  CustGiftNoLen    = gift mode for any data length                                         -> findings6 G5 RED
#  CustNoGift       = no gift mode (v6 behaviour)                                           -> findings6 G1/G1b RED
#  CustNoSatMul     = a leg cost beyond u64 fails mulDiv64Ceil (generic overflow error)     -> findings6 O1/O2 RED
#  CustNoSatAdd     = the K-drop sum uses checkedAdd64 (generic overflow error)             -> findings6 O3/O4 RED
#  v7.2 (council lean-custody-r8 #1, lane lean-custody-fix8: rows that fail when the all-legs / summed-cost property is removed):
#  CustFirstLegOnly = checkLegValue checks status / mark / K only for the FIRST commitment (later legs counted, not checked) -> findings8 RS1 RED (lands; RS2-RS6 then fail 982: the NFT has moved)
#  CustPerLegMax    = the K-drop total is the per-leg MAX, not the saturating sum             -> findings8 RS1 RED (lands; RS2-RS6 then fail 982 as above)
#  v7.3 (council lean-custody-r9 #3 / #6, lane lean-custody-fix9: rows at the wrap boundary and past slots 0-1):
#  CustWrapAdd      = the K-drop sum is a plain wrapping add (no satAdd64)                    -> findings9 W1 RED (lands; W2 then fails 982: the NFT has moved)
#  CustLoop7        = the leg loop walks slots 0-6 only (slot 7 not checked or counted)       -> findings9 LG0-LG7 rows on slot 7 / 8 legs RED (987, not 997; LG7 refused)
#  CustCursorAll    = the market cursor also advances on an inactive slot                    -> findings9 GP1-GP3 RED (the leg after the gap reads the wrong account)
#  (the 989 matcher read-back still has no mutant of its own: in every run here the pinned real Core's Op 22 cleared it, so removing only the
#   read-back is behaviour-equivalent on chain; it is covered by `requireMatcherCleared_zero` / `transfer_clears_binding`.)
# Usage: ./make-variants-custody.sh   (builds build/custody_<variant>.so, logs/elf-custody-variants.log); ONLY="CustA CustB" builds those only (sources: all)
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
D=$HOME/leanmig/src/percolator-lean-a653dcf; LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
mkdir -p Companions/Variants build logs
python3 - <<'PY'
import re
src=open('Companions/PositionCustody.lean').read()
def variant(name, pairs, regex=()):
    s=src.replace('namespace Companions.PositionCustody',f'namespace Companions.Variants.{name}').replace('end Companions.PositionCustody',f'end Companions.Variants.{name}')
    for old,new in pairs:
        assert old in s, (name, old[:70]); s=s.replace(old,new)
    for pat,new in regex:
        s,n=re.subn(pat,new,s,flags=re.M); assert n>0,(name,pat)
    open(f'Companions/Variants/{name}.lean','w').write(s)
variant('CustNoHolder', [("  SolanaM.require (holderGate mintEq ownerEq (← loadU64 tData 64) (← loadU8 tData 108)) CErr.notHolder\n","  -- (mutant: holder gate removed)\n")])
variant('CustNoLock', [("  cpiRevokeMintAuth tokProg nftMint custPda (AccountView.keyPtr crec) bump\n  checkFinalNftMint nftMint openerTok custPda\n","  -- (mutant: mint authority not revoked)\n")])
variant('CustNoPda', [("""  SolanaM.require (!(← AccountView.isSigner custPda)) CErr.badPda
  verifyPda3 TAG_CUST (AccountView.keyPtr crec) bump progId (AccountView.keyPtr custPda) CErr.badPda
  -- NFT mint""","""  -- (mutant: custody PDA not verified)
  -- NFT mint""")])
variant('CustNoPflBind', [], regex=[(r'^.*CErr\.pflMismatch.*\n','  -- (mutant: portfolio pin removed)\n')])
# v2 mutants (council lean-custody-r1 fixes)
variant('CustNoXferClear', [("  cpiClearMatcher percProg pfl custPda (AccountView.keyPtr crec) bump\n  requireMatcherCleared pfl\n  cpiFreezeThaw tokProg holderTok nftMint custPda 11","  -- (mutant: Transfer keeps the matcher binding; v4: clear and read-back both removed)\n  cpiFreezeThaw tokProg holderTok nftMint custPda 11")])
variant('CustNoFreeze', [("  cpiFreezeThaw tokProg openerTok nftMint custPda 10 (AccountView.keyPtr crec) bump\n","  -- (mutant: NFT account not frozen at Open)\n"),
  ("  SolanaM.require ((← loadU64 t 64) == 1 && (← loadU8 t 108) == TOK_FROZEN) CErr.birthMismatch\n","  -- (mutant)\n"),
  ("(← loadU64 tData 64) (← loadU8 tData 108)) CErr.notHolder","(← loadU64 tData 64) 2) CErr.notHolder")])
variant('CustNoPin', [("  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) CErr.progMismatch\n  requireKeyEq (AccountView.keyPtr dex) (cData + CfgOff.dex) CErr.dexMismatch\n","  -- (mutant: Core/Dex pins not checked)\n")])
variant('CustNoUpgAuth', [("  SolanaM.require (← keyAtEq (pdData + 13) (AccountView.keyPtr authority)) CErr.notUpgradeAuth\n","  -- (mutant: upgrade authority not checked)\n")])
# v3 mutants (council lean-custody-r2 fixes)
variant('CustNoDestSigner', [("  SolanaM.require (← AccountView.isSigner destOwner) Err.missingRequiredSignature\n","  -- (mutant: destOwner need not sign)\n")])
variant('CustNoDestOwnerKey', [("  requireKeyEq (AccountView.dataPtr destTok + 32) (AccountView.keyPtr destOwner) CErr.badTokenAcct\n","  -- (mutant: destOwner not tied to destTok)\n")])
variant('CustNoInitCanon', [("  requireCanonicalCfgBump cfg progId bump -- repin: was `SolanaM.require ((← requireCanonicalCfg cfg progId) == bump) CErr.badCfg`\n","  -- (mutant: InitConfig takes any bump)\n")])
variant('CustNoOpenCanon', [("  let _ ← requireCanonicalCfg cfg progId\n","  -- (mutant: cfg address not checked at Open)\n")])
variant('CustNoCfgChecks', [("  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) CErr.badCfg\n  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) CErr.badCfg\n  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) CfgOff.magic) == MAGIC_CCFG) CErr.badCfg\n","  -- (mutant: cfg owner / size / magic not checked)\n")])
variant('CustNoFreshDelegate', [("  SolanaM.require ((← loadU32 tData 72) == 0 && (← loadU8 tData 129) == 0) CErr.badTokenAcct -- delegate / close auth None\n","  SolanaM.require ((← loadU8 tData 129) == 0) CErr.badTokenAcct -- (mutant: delegate allowed)\n")])
variant('CustNoFreshCloseAuth', [("  SolanaM.require ((← loadU32 tData 72) == 0 && (← loadU8 tData 129) == 0) CErr.badTokenAcct -- delegate / close auth None\n","  SolanaM.require ((← loadU32 tData 72) == 0) CErr.badTokenAcct -- (mutant: close authority allowed)\n")])
# v4 mutants (council lean-custody-r3 fixes)
variant('CustNoSnapshot', [("  checkSaleSnapshot pfl (ix.ptr + 1)\n","  -- (mutant: snapshot not compared)\n")])
V5BLOCK = ("  SolanaM.require (xferLenOk ix.len) CErr.badParams\n  let nLegs := (ix.len - XFER_BASE_LEN) / XFER_LEG_LEN\n"
  "  SolanaM.require (n >= 11 + nLegs) Err.invalidInstructionData\n  requireLastInstruction ixSysvar\n  requireTopLevelSelf ixSysvar progId ix\n"
  "  requireBeforeDeadline ix\n  checkSaleCommit pfl percProg ixSysvar ix nLegs\n")
variant('CustNoSnapLen', [(V5BLOCK, "  if ix.len != 1 then  -- (mutant: the bare [7] skips the commitment)\n" + "".join("  " + l + "\n" for l in V5BLOCK.splitlines()))])
variant('CustNoDeadline', [("  requireBeforeDeadline ix\n","  -- (mutant: deadline not checked)\n")])
variant('CustNoLastIx', [("  requireLastInstruction ixSysvar\n","  -- (mutant: Op 7 need not be last)\n")])
# v5 mutants (council lean-custody-r4 fixes)
variant('CustNoTopLevel', [("  requireTopLevelSelf ixSysvar progId ix\n","  -- (mutant: Op 7 may be CPI'd by a wrapper)\n")])
variant('CustNoLegMkt', [("  SolanaM.require (← pubkeyEq (AccountView.keyPtr mkt) (lp + LegOff.market)) CErr.legMarketMismatch\n","  -- (mutant: market account not tied to the leg)\n")])
variant('CustNoStatus', [("  SolanaM.require ((← loadU8 md MktOff.status) == (← loadU8 c 8)) CErr.valueDrift\n","  -- (mutant: market status not compared)\n")])
variant('CustNoValueBound', [("  SolanaM.require ((← loadU64 acc 8) <= (← loadU64 ix.ptr 41)) CErr.valueDrift\n","  -- (mutant: K-drop cost not bounded)\n")])
variant('CustNoMarkBound', [("  checkMarkBound md c acc\n","  -- (mutant: mark move not bounded)\n")])
# v7 mutants (council lean-custody-r6, lane lean-custody-fix6)
MB = "  SolanaM.require (markWithin markNow markC (← loadU64 acc 16)) CErr.valueDrift\n"
variant('CustMarkUpOnly', [(MB, "  SolanaM.require (markNow <= markC || markNow - markC <= (← loadU64 acc 16)) CErr.valueDrift -- (mutant: only upward moves bounded)\n")])
variant('CustMarkDownOnly', [(MB, "  SolanaM.require (markC <= markNow || markC - markNow <= (← loadU64 acc 16)) CErr.valueDrift -- (mutant: only downward moves bounded)\n")])
GM = "  len == XFER_BASE_LEN && s0 == 0 && s1 == 0 && s2 == 0 && s3 == 0 && maxDrop == U64_MAX && maxMark == U64_MAX\n"
variant('CustGiftNoVd', [(GM, "  len == XFER_BASE_LEN && s0 == 0 && s1 == 0 && s2 == 0 && s3 == 0 && maxMark == U64_MAX -- (mutant: maxValueDrop not required unbounded)\n")])
variant('CustGiftNoMm', [(GM, "  len == XFER_BASE_LEN && s0 == 0 && s1 == 0 && s2 == 0 && s3 == 0 && maxDrop == U64_MAX -- (mutant: maxMarkMove not required unbounded)\n")])
variant('CustGiftNoZero', [(GM, "  len == XFER_BASE_LEN && maxDrop == U64_MAX && maxMark == U64_MAX -- (mutant: snapshot need not be zero)\n")])
variant('CustGiftNoLen', [(GM, "  s0 == 0 && s1 == 0 && s2 == 0 && s3 == 0 && maxDrop == U64_MAX && maxMark == U64_MAX -- (mutant: any length)\n")])
variant('CustNoGift', [("  if (← isGift ix) then return\n", "  -- (mutant: no gift mode)\n")])
variant('CustNoSatMul', [("    let l ← if mulHi64 rb (kc - kNow) < POS_SCALE * K_SCALE - 1 then mulDiv64CeilC rb (kc - kNow) (POS_SCALE * K_SCALE) else pure U64_MAX -- repin: was mulDiv64Ceil\n",
  "    let l ← mulDiv64CeilC rb (kc - kNow) (POS_SCALE * K_SCALE) -- (mutant: per-leg cost not saturated)\n")])
variant('CustNoSatAdd', [("    storeU64 acc 8 (satAdd64 (← loadU64 acc 8) l)\n", "    storeU64 acc 8 (← checkedAdd64 (← loadU64 acc 8) l) -- (mutant: sum not saturated)\n")])
variant('CustNoCloseTok', [("  cpiCloseTokAcct tokProg holderTok holder holder\n","  -- (mutant: NFT token account not closed)\n")])
variant('CustNoCloseThaw', [("  cpiFreezeThaw tokProg holderTok nftMint custPda 11 (AccountView.keyPtr crec) bump\n  tokenBurn tokProg holderTok nftMint holder 1\n","  tokenBurn tokProg holderTok nftMint holder 1\n")])
variant('CustFirstLegOnly', [("  SolanaM.require (j < nLegs) CErr.badParams\n  requireNonDup mkt\n",
  "  SolanaM.require (j < nLegs) CErr.badParams\n  if j > 0 then\n    storeU64 acc 0 (j + 1) -- (mutant: legs after the first are counted, not checked)\n    return\n  requireNonDup mkt\n")])
variant('CustPerLegMax', [("    storeU64 acc 8 (satAdd64 (← loadU64 acc 8) l)\n",
  "    let cur ← loadU64 acc 8\n    storeU64 acc 8 (if l > cur then l else cur) -- (mutant: per-leg max, not the sum)\n")])
variant('CustWrapAdd', [("    storeU64 acc 8 (satAdd64 (← loadU64 acc 8) l)\n", "    storeU64 acc 8 ((← loadU64 acc 8) + l) -- (mutant: wrapping sum)\n")])
variant('CustLoop7', [("  if _h : i < 8 then\n", "  if _h : i < 7 then -- (mutant: slot 7 never walked)\n"), ("  have hlt : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp _h\n", "  have hlt : i.toNat < 7 := UInt64.lt_iff_toNat_lt.mp _h\n")])
variant('CustCursorAll', [("    let next ← if active && used < nLegs then AccountView.nextCursor cur else pure cur\n", "    let next ← if used < nLegs then AccountView.nextCursor cur else pure cur -- (mutant: cursor advances on inactive slots)\n")])
PY
VL=logs/elf-custody-variants${ONLY:+-only}.log; : > $VL
for v in ${ONLY:-CustNoHolder CustNoLock CustNoPda CustNoPflBind CustNoXferClear CustNoFreeze CustNoPin CustNoUpgAuth CustNoDestSigner CustNoDestOwnerKey CustNoInitCanon CustNoOpenCanon CustNoCfgChecks CustNoFreshDelegate CustNoFreshCloseAuth CustNoCloseTok CustNoCloseThaw CustNoSnapshot CustNoSnapLen CustNoDeadline CustNoLastIx CustNoTopLevel CustNoLegMkt CustNoStatus CustNoValueBound CustNoMarkBound CustMarkUpOnly CustMarkDownOnly CustGiftNoVd CustGiftNoMm CustGiftNoZero CustGiftNoLen CustNoGift CustNoSatMul CustNoSatAdd CustFirstLegOnly CustPerLegMax CustWrapAdd CustLoop7 CustCursorAll}; do
  n=custody_$(echo ${v#Cust} | tr A-Z a-z)
  ./build-custody.sh Companions.Variants.$v $n 2>&1 | grep -v "^info\|Replayed\|^ℹ\|^trace" >> $VL
done
shasum -a 256 build/custody_*.so build/position_custody.so
