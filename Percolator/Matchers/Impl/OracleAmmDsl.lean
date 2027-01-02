import Percolator.Matchers.Impl.OracleAmmBase
import LeanSVM.Svm.Decl
import LeanSVM.Verify.DslPostStage

/-!
# Percolator.Matchers.Impl.OracleAmmDsl

Declarative `LeanSVM.Svm` DSL handlers compiled into `Percolator.OracleAmmMatcher`:

* Op 3 `RequestAmmExit` and Op 4 `CancelAmmExit` are `VerifiedHandlerEv` (silent, CPI-free,
  single target `ctx`): every guard is a declared `AccountSpec` or `Query` check and every write is
  a declared word.
* Op 2 `OracleAmmQuote` is a `VerifiedPostStage`. Its prefix (guards, quote math, reward counters
  and EWMA state updates) stays hand-written `SolanaM`. Only the `MatcherReturn` header is a
  declared write batch.

Account-meta, dup-account and arity checks are done by `Input.parseStrict3` in
`Percolator.OracleAmmMatcher`. Op 0 `InitOracleAmm` is not declarative: it walks a variable number
of account triples (`3 + 3 * nMkts` accounts). No `Percolator.Core` imports.
-/
set_option autoImplicit false

namespace Percolator.OracleAmmMatcher.Dsl

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI Percolator Percolator.OracleAdapter
open Percolator.OracleAmmMatcher
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslPostStage

/-! ### 1. Exit authorization shared by Ops 3 and 4 -/

/-- Writable, program-owned `ctx`. Its exact size (`AmmOff.size`) is the first check of `exitAuth`. -/
@[inline] def ctxSpec {ι : Type} : AccountSpec ι := { writable := true, owner := .program }

/-- Accounts `0 ctx (W)`, `1 lpPfl (R)`, `2 lpOwner (S)`: `lpPfl` is the Portfolio the AMM pins,
    owned by the pinned Percolator program, and `lpOwner` signs as its owner. -/
@[inline] def exitAuth {l : Nat} : Query (Fin 3) l Unit := do
  Query.check ((← Query.size 0) == AmmOff.size) Err.invalidAccountData
  Query.check ((← Query.tag 0 AmmOff.magic) == MAGIC_MRET) PErr.invalidMagic
  Query.check (← Query.same (.account 1) (.field 0 AmmOff.lpPfl)) AErr.badPortfolio
  Query.check (← Query.same (.owner 1) (.field 0 AmmOff.percolatorProg)) AErr.badPortfolio
  Query.check ((← Query.size 1) == PflOff.size) AErr.badPortfolio
  Query.check ((← Query.tag 1 PflOff.magic) == MAGIC_PORTFOLIO) AErr.badPortfolio
  Query.check (← Query.signer 2) Err.missingRequiredSignature
  Query.check (← Query.same (.account 2) (.field 1 PflOff.owner)) PErr.ownerMismatch

/-! ### 2. Op 3 (`RequestAmmExit`) -/

/-- Words of `ctx` read by Op 3 before the clock. -/
structure RequestRead where
  cooldown : UInt64
  lastRew  : UInt64
  oldSlots : UInt64

/-- Op 3: freeze the reward counters and set the unlock slot `curSlot + cooldownSlots`. -/
@[inline] def requestExitHandler : VerifiedHandlerEv (Fin 3) 0 RequestRead UInt64 where
  target  := 0
  specs   := [(0, ctxSpec)]
  read    := do
    exitAuth
    Query.check ((← Query.byte 0 AmmOff.paused) == 0) AErr.paused
    Query.check ((← Query.word 0 AmmOff.exitRequestSlot) == 0) AErr.exitAlreadyPending
    return ⟨← Query.word 0 AmmOff.cooldownSlots, ← Query.word 0 AmmOff.lastRewardSlot,
      ← Query.word 0 AmmOff.cumActiveSlots⟩
  compute := fun r slot => LeanSVM.Verify.DslArith.checkedAdd slot r.cooldown
  fields  := fun r slot unl =>
    let dt := if slot > r.lastRew then slot - r.lastRew else 0
    LeanSVM.Writes.put AmmOff.cumActiveSlots (ammSatAdd64 r.oldSlots dt) <|
    LeanSVM.Writes.put AmmOff.exitRequestSlot slot <|
    LeanSVM.Writes.put AmmOff.exitUnlockSlot unl <|
    LeanSVM.Writes.put AmmOff.lastRewardSlot slot .nil

/-! ### 3. Op 4 (`CancelAmmExit`) -/

/-- Op 4: clear a pending exit and restart the quoting period. -/
@[inline] def cancelExitHandler : VerifiedHandlerEv (Fin 3) 0 Unit Unit where
  target  := 0
  specs   := [(0, ctxSpec)]
  read    := do
    exitAuth
    Query.check ((← Query.word 0 AmmOff.exitRequestSlot) != 0) AErr.exitNotPending
  compute := fun _ _ => Pure.pure ()
  fields  := fun _ slot _ =>
    LeanSVM.Writes.put AmmOff.exitRequestSlot 0 <|
    LeanSVM.Writes.put AmmOff.exitUnlockSlot 0 <|
    LeanSVM.Writes.put AmmOff.startSlot slot <|
    LeanSVM.Writes.put AmmOff.lastRewardSlot slot .nil

/-! ### 4. Op 2 (`OracleAmmQuote`) -/

/-- Quote computed by the prefix, returned in the `MatcherReturn` header of `ctx`. -/
structure QuoteOut where
  reqSeq    : UInt64
  execPrice : UInt64
  fillQty   : UInt64

/-- Quote math and state updates of Op 2, everything before the return header is written. -/
@[inline] def quoteStage
    (d sPtr fData : Ptr) (feedAcc : AccountView)
    (mid maxQty markP maxMove mSlot nAllowed : UInt64)
    (mode takerIsLong isRamping : UInt8) : SolanaM (UInt64 × UInt64) := do
  let ammSlot ← findPflLegSlotLoop fData mid 0
  let ammSide ←
    if ammSlot < MAX_LEGS then
      loadU8 (fData + PflOff.headerSize + ammSlot * PflOff.legStride) LegOff.side
    else pure SIDE_FLAT
  let ammInv ←
    if ammSlot < MAX_LEGS then
      loadU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride) LegOff.rawBasis
    else pure 0
  -- Issue #59: the entry-cap inputs are read here, at quote entry, before any other step.
  let lpIm ← loadU64 fData PflOff.totalIm
  let slotImBps := (← loadU16 sPtr AmmSlotOff.imBps).toUInt64
  let slotMinMm ← loadU64 sPtr AmmSlotOff.minMm
  let lpEquity ← checkedAdd64 (← loadU64 fData PflOff.capital) (← loadU64 fData PflOff.totalLockedMm)

  -- Parse & validate the EXACT pinned live Pyth V2 / Chainlink / Switchboard / Custom oracle feed for `mSlot`!
  let (curSlot, curTs) ← getClockSlotAndTs
  let feedType   ← loadU8  sPtr AmmSlotOff.feedType
  let flags      ← loadU8  sPtr AmmSlotOff.flags
  let maxFeedAge ← loadU64 sPtr AmmSlotOff.maxFeedAge
  let maxConfBps ← loadU64 sPtr AmmSlotOff.maxConfBps
  let (feedP, feedC) ← parseOracleFeed feedAcc
    (sPtr + AmmSlotOff.feedAccount) (sPtr + AmmSlotOff.feedOwner) (sPtr + AmmSlotOff.feedId)
    feedType ((flags &&& 1) != 0) false maxFeedAge curSlot curTs
  let maxC ← mulDiv64 feedP maxConfBps BPS_DEN
  SolanaM.require (feedC <= maxC) OErr.feedWideConf

  let isBuying : Bool := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
  let isReducing : Bool :=
    (isBuying && ammSide == SIDE_LONG && ammInv > 0) ||
    (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)

  let maxFill  ← loadU64 sPtr AmmSlotOff.maxFillQty
  let maxInv   ← loadU64 sPtr AmmSlotOff.maxInvQty
  let maxSkew  ← loadU64 d AmmOff.maxSkewBps
  let confMult ← loadU64 d AmmOff.confMultBps
  let confPad  ← if feedC > 0 && confMult > 0 then mulDiv64Ceil feedC confMult BPS_DEN else pure 0
  let maxMoveDelta ← mulDiv64 markP maxMove BPS_DEN
  let markHi ← checkedAdd64 markP maxMoveDelta
  let markLo := if markP > maxMoveDelta then markP - maxMoveDelta else 1

  -- Adaptive EV+ EWMA Update #1: Decay prior realized-vol & signed Glosten-Milgrom flow EWMAs by elapsed slots,
  -- AND apply ONLY authenticated taker flow observed directly from Percolator-owned `lpPfl` inventory delta!
  -- Direct unauthenticated `Op 2` calls with 0 real fill see `authMag == 0` -> ZERO synthetic VPIN spoofing!
  let decaySlots := (← loadU16 d AmmOff.ewmaDecaySlots).toUInt64
  let prevP      ← loadU64 sPtr AmmSlotOff.lastFeedPrice
  -- Active-leg freshness check: prevent pre-refresh stale `lpEquity`/`rawBasis`/`lockedMm` after an oracle move
  -- from bypassing `maxUtilBps` or distorting `corrGroup` cross-beta skew!
  -- Issue #56 #2: the old calm same-price skip (`markP == prevP && feedP == prevP`) is REMOVED: a stale traded leg
  -- can hide pre-refresh `lpEquity`/`lockedMm`, so the active leg must ALWAYS be refreshed in `curSlot`
  -- (and, when Core flags a same-slot oracle (`isRamping` bit 2), refreshed AFTER that oracle: `postOracle == 1`).
  if ammSlot < MAX_LEGS && ammSide != SIDE_FLAT then
    let legPtr  := fData + PflOff.headerSize + ammSlot * PflOff.legStride
    let legSlot ← loadU64 legPtr LegOff.lastRefreshSlot
    let legBank ← loadU8  legPtr LegOff.bankruptMark
    SolanaM.require (legBank == 0 && legSlot == curSlot) AErr.stalePortfolio
    SolanaM.require ((isRamping &&& 4) == 0 || (← loadU8 legPtr LegOff.postOracle) == 1) AErr.stalePortfolio
  let prevSlot   ← loadU64 sPtr AmmSlotOff.lastQuoteSlot
  let prevVol    := (← loadU32 sPtr AmmSlotOff.volEwmaBps).toUInt64
  let prevFlow0  := (← loadU32 sPtr AmmSlotOff.flowEwmaBiased).toUInt64
  let prevFlow   := if prevFlow0 == 0 && prevSlot == 0 then FLOW_ZERO else prevFlow0
  let prevInv    ← loadU64 sPtr AmmSlotOff.lastAmmInv
  let prevSide   ← loadU8  sPtr AmmSlotOff.lastAmmSide
  let authMag    := ammAuthFlowMag prevSide ammSide prevInv ammInv
  let authIsBuy  := ammAuthFlowIsBuy prevSide ammSide prevInv ammInv
  let dt         := if curSlot > prevSlot then curSlot - prevSlot else 0
  let curVol ←
    if decaySlots > 0 then do
      let decVol ←
        if dt >= decaySlots then pure 0
        else mulDiv64Ceil prevVol (decaySlots - dt) decaySlots
      let instVol ←
        -- F-05 / C-6: before the first real fill (`prevSlot == 0`) a direct/Trade-#1 quote (`authMag == 0`) has no
        -- jump reference (the Init seed may be arbitrarily old and would wedge opens), from Trade #2 on it does.
        -- Issue #56 #1: after a full calm decay window with no authenticated fill (`authMag == 0`) the stale reference
        -- drift is NOT a jump (live flash crashes stay shielded by worst-of-two + `basisPad` + `confPad`).
        if prevP > 0 && (authMag > 0 || (prevSlot != 0 && dt < decaySlots)) then do
          let dP := if feedP > prevP then feedP - prevP else prevP - feedP
          let rawV ← mulDiv64 dP (BPS_DEN * VOL_SUB_SCALE) prevP
          pure (if rawV < BPS_DEN * VOL_SUB_SCALE then rawV else BPS_DEN * VOL_SUB_SCALE)
        else pure 0
      -- Hawkes / Ornstein-Uhlenbeck pure ceiling time-decay jump accumulation (exact integer
      -- sampling-frequency super-additivity: `dt = 1` spam can NEVER strip `volEwmaBps` via rounding!):
      let v1 := decVol + instVol
      pure (if v1 < BPS_DEN * VOL_SUB_SCALE then v1 else BPS_DEN * VOL_SUB_SCALE)
    else pure 0
  let curFlow ←
    if decaySlots > 0 then do
      let decFlow ←
        if dt >= decaySlots then
          pure FLOW_ZERO
        else if prevFlow >= FLOW_ZERO then do
          let mag := prevFlow - FLOW_ZERO
          let decMag ← mulDiv64Ceil mag (decaySlots - dt) decaySlots
          pure (FLOW_ZERO + decMag)
        else do
          let mag := FLOW_ZERO - prevFlow
          let decMag ← mulDiv64Ceil mag (decaySlots - dt) decaySlots
          pure (FLOW_ZERO - decMag)
      if authMag > 0 then do
        let effAuth := if authMag < maxInv then authMag else maxInv
        let flowStep ← mulDiv64 effAuth FLOW_ZERO maxInv
        if authIsBuy then
          pure (if flowStep <= FLOW_MAX && decFlow <= FLOW_MAX - flowStep then decFlow + flowStep else FLOW_MAX)
        else
          pure (if decFlow >= flowStep then decFlow - flowStep else 0)
      else pure decFlow
    else pure FLOW_ZERO

  let rawFill := if maxQty < maxFill then maxQty else maxFill
  let fillQty := if isReducing && rawFill > ammInv then ammInv else rawFill
  let execPrice ←
    if isReducing then do
      -- Always-on inventory reduction (even during ramps or pause!): capped at `ammInv` so it never flips!
      -- Reject `mode == 4` (netted flip) while ADL is active (bit 1, where `rawBasis > effectiveQty` could flip a
      -- paused Liquidation Vault or ramping AMM into `mode = 0`!) and while the mark is stale or winding down (bit 0).
      SolanaM.require (mode == 1 || mode == 4) PErr.invalidParams
      SolanaM.require (mode == 1 || (isRamping &&& 3) == 0) AErr.paused
      SolanaM.require (fillQty > 0) PErr.invalidParams
      -- C-3: after ADL `rawBasis` overstates effective exposure (`rawSide > oiSide`), the matcher cannot see
      -- `oi*`, so neutralize the raw-inflated inventory rebate while ADL is active. Bit 0: a mark that no longer moves
      -- earns no rebate either.
      let effInvR := if ammInv < maxInv then ammInv else maxInv
      let rawSkew ← mulDiv64 effInvR maxSkew maxInv
      let skewBps := if (isRamping &&& 3) != 0 then 0 else if rawSkew < maxSkew then rawSkew else maxSkew
      let redSp   ← loadU64 d AmmOff.reduceSpreadBps
      if isBuying then do
        let refP ← checkedAdd64 (if markP > feedP then markP else feedP) confPad
        let rawExec ←
          if skewBps >= redSp then do
            let reb := skewBps - redSp
            let dlt ← mulDiv64 refP reb BPS_DEN
            pure (if refP > dlt then refP - dlt else 1)
          else do
            let net := redSp - skewBps
            let dlt ← mulDiv64Ceil refP net BPS_DEN
            checkedAdd64 refP dlt
        if mode == 1 then
          pure rawExec
        else do
          SolanaM.require (rawExec <= markHi) AErr.oracleDiverged
          pure (if rawExec < markLo then markLo else rawExec)
      else do
        let lo := if markP < feedP then markP else feedP
        let refP := if lo > confPad then lo - confPad else 1
        let rawExec ←
          if skewBps >= redSp then do
            let reb := skewBps - redSp
            let dlt ← mulDiv64 refP reb BPS_DEN
            checkedAdd64 refP dlt
          else do
            let net := redSp - skewBps
            let dlt ← mulDiv64Ceil refP net BPS_DEN
            pure (if refP > dlt then refP - dlt else 1)
        if mode == 1 then
          pure rawExec
        else do
          SolanaM.require (rawExec >= markLo) AErr.oracleDiverged
          pure (if rawExec > markHi then markHi else rawExec)
    else do
      -- Inventory-increasing fill: strictly gated on !paused, per-market maxInvQty,
      -- portfolio-wide split utilization `postNot <= (lpEquity * maxUtilBps / 10_000) / nAllowed`,
      -- AND the Issue #59 portfolio-wide IM entry cap `totalIm + max(linearIm, minMm) <= lpEquity / 10`!
      -- Pre-set exit cooldown: once `curSlot >= exitUnlockSlot`, inventory-increasing quotes fail closed
      -- (reducing quotes stay ALWAYS-ON).
      requireAmmExitOpen d curSlot
      SolanaM.require ((← loadU8 d AmmOff.paused) == 0) AErr.paused
      let postInv ← checkedAdd64 ammInv fillQty
      SolanaM.require (postInv <= maxInv) AErr.invCapExceeded
      let maxUtil ← loadU64 d AmmOff.maxUtilBps
      if maxUtil > 0 then
        let refNotP := if markP > feedP then markP else feedP
        let postNot ← mulDiv64Ceil postInv refNotP POS_SCALE
        let maxNotTotal ← mulDiv64 lpEquity maxUtil BPS_DEN
        let maxNotSlot  := maxNotTotal / nAllowed
        SolanaM.require (postNot <= maxNotSlot) AErr.utilCapExceeded
      -- Issue #59: `10%` IM entry cap (strictly inside `WithdrawVault`'s `20%` exit gate).
      requireAmmImEntryCap lpIm slotImBps slotMinMm fillQty (if markP > feedP then markP else feedP) lpEquity

      -- Base + linear Avellaneda-Stoikov skew + linear impact + quadratic GLFT tail impact!
      let effInvI := if ammInv < maxInv then ammInv else maxInv
      let rawSkew ← mulDiv64 effInvI maxSkew maxInv
      let skewBps := if rawSkew < maxSkew then rawSkew else maxSkew
      let baseSp  ← loadU64 d AmmOff.baseSpreadBps
      let impBps  ← loadU64 d AmmOff.impactBps
      let imp     ← mulDiv64 postInv impBps maxInv
      let quadBps := (← loadU16 d AmmOff.quadImpactBps).toUInt64
      let quadImp ←
        if quadBps > 0 then do
          let uRaw ← mulDiv64 postInv BPS_DEN maxInv
          let u := if uRaw < BPS_DEN then uRaw else BPS_DEN
          let uSq ← mulDiv64 u u BPS_DEN
          mulDiv64 uSq quadBps BPS_DEN
        else pure 0

      -- EV+ Algo #1: Cross-Asset Correlated-Beta Skew (e.g. BTC + ETH sharing `corrGroup = 1`)!
      let crossMax := (← loadU16 d AmmOff.crossBetaBps).toUInt64
      let grp      ← loadU8 sPtr AmmSlotOff.corrGroup
      let adjBase ←
        if crossMax > 0 && grp != 0 && lpEquity > 0 then do
          let grpL ← sumCorrGroupMmSideLoop d fData mSlot nAllowed grp SIDE_LONG 0 0
          let grpS ← sumCorrGroupMmSideLoop d fData mSlot nAllowed grp SIDE_SHORT 0 0
          if grpL != grpS then do
            let netMm := if grpL > grpS then grpL - grpS else grpS - grpL
            let refMm := if lpEquity >= 20 then lpEquity / 20 else 1 -- 5% lockedMm = ~1x notional full scale
            let rawC  ← mulDiv64 netMm crossMax refMm
            let cBps  := if rawC < crossMax then rawC else crossMax
            let grpIsLong := grpL > grpS
            -- Taker buys -> AMM goes Short (hedges Long group, amplifies Short group!)
            -- Taker sells -> AMM goes Long (amplifies Long group, hedges Short group!)
            let isCrossHedge := (isBuying && grpIsLong) || (!isBuying && !grpIsLong)
            if isCrossHedge then
              pure (if baseSp > cBps then baseSp - cBps else 0)
            else
              checkedAdd64 baseSp cBps
          else pure baseSp
        else pure baseSp

      -- EV+ Algo #2: Realized-Vol EWMA + Glosten-Milgrom Toxic-Flow (VPIN) additive surcharge!
      let toxMax  := (← loadU16 d AmmOff.toxicFlowMaxBps).toUInt64
      let volMult := (← loadU16 d AmmOff.volMultBps).toUInt64
      let volPad ←
        if decaySlots > 0 && volMult > 0 && curVol > 0 then do
          let vp ← mulDiv64 curVol volMult (BPS_DEN * VOL_SUB_SCALE)
          pure (if toxMax > 0 && vp > toxMax then toxMax else vp)
        else pure 0
      let toxicPad ←
        if decaySlots > 0 && toxMax > 0 then do
          let hitMag :=
            if isBuying then (if curFlow > FLOW_ZERO then curFlow - FLOW_ZERO else 0)
            else (if curFlow < FLOW_ZERO then FLOW_ZERO - curFlow else 0)
          let tp ← mulDiv64 hitMag toxMax FLOW_ZERO
          pure (if tp < toxMax then tp else toxMax)
        else pure 0

      -- EV+ Algo #4: Convex Mark-vs-Spot Basis-Lag Surcharge (kills clamped-oracle LVR)!
      let basMult := (← loadU16 d AmmOff.basisSurchargeBps).toUInt64
      let basisPad ←
        if basMult > 0 && feedP > 0 then do
          let gap := if markP > feedP then markP - feedP else feedP - markP
          let bBps ← mulDiv64 gap BPS_DEN feedP
          let bp ← mulDiv64 bBps basMult BPS_DEN
          pure (if bp < BPS_DEN then bp else BPS_DEN)
        else pure 0

      -- Automatic Fee-On-Top Quoting: ALWAYS add `Market.tradeFeeBps` (read immutably from `mkt_i` at Init!)
      -- on top of inventory-increasing quotes so the vault's NET flat-price EV after paying core open fees is >= 0!
      let mktFeeBps := (← loadU16 sPtr AmmSlotOff.tradeFeeBps).toUInt64
      let edge0 ← checkedAdd64 (← checkedAdd64 adjBase skewBps) (← checkedAdd64 imp quadImp)
      let edge1 ← checkedAdd64 (← checkedAdd64 volPad toxicPad) (← checkedAdd64 basisPad mktFeeBps)
      let edgeBps ← checkedAdd64 edge0 edge1
      if isBuying then do
        let refP ← checkedAdd64 (if markP > feedP then markP else feedP) confPad
        let dlt  ← mulDiv64Ceil refP edgeBps BPS_DEN
        let ask  ← checkedAdd64 refP dlt
        -- Issue #14 Finding 1 fix: fail closed (`AErr.oracleDiverged`) if `ask > markHi` on
        -- non-reduce-only fills (`mode != 1`), instead of silently clamping `ask` down to `markHi`
        -- and stripping `edgeBps`/`mktFeeBps`! Reduce-only exits (`mode == 1`) stay unbanded so
        -- traders can always exit at the live feed price during fast moves.
        if mode != 1 then
          SolanaM.require (ask <= markHi) AErr.oracleDiverged
        pure ask
      else do
        let lo := if markP < feedP then markP else feedP
        -- Issue #14 Finding 1 hardened clean-room fix: fail closed (`AErr.oracleDiverged`) if
        -- `lo <= confPad`, `refP <= dlt` (prevents `bid = 1` floor-underflow when `markLo == 1`!),
        -- or (`mode != 1` and `bid < markLo`) instead of silently clamping `bid` up to `markLo` / `1`!
        SolanaM.require (lo > confPad) AErr.oracleDiverged
        let refP := lo - confPad
        let dlt  ← mulDiv64Ceil refP edgeBps BPS_DEN
        SolanaM.require (refP > dlt) AErr.oracleDiverged
        let bid  := refP - dlt
        if mode != 1 then
          SolanaM.require (bid >= markLo) AErr.oracleDiverged
        pure bid

  -- `lastAmmInv`/`lastAmmSide` are persisted on EVERY authenticated fill (any `ewmaDecaySlots`), so
  -- `authMag` fires once per real inventory change and can never be re-spoofed by repeated unchanged quotes.
  -- While ADL is active `rawBasis` moves in raw units and the ratio is not in the request: the counters stand still.
  updateAmmRewardCounters d (if (isRamping &&& 2) != 0 then 0 else authMag) feedP lpEquity curSlot
  SolanaM.require (execPrice > 0 && execPrice <= MAX_PRICE) PErr.invalidParams

  -- Adaptive EV+ EWMA Update #2: Persist authenticated `lpPfl` inventory & Hawkes/VPIN state
  -- ONLY when a REAL Percolator fill changed `lpPfl` (`authMag > 0`)!
  -- Direct unauthenticated `Op 2` calls (`authMag == 0`) NEVER mutate persistent Hawkes vol / slot / VPIN state!
  persistAmmInvLegacy sPtr decaySlots authMag ammInv ammSide
  if decaySlots > 0 && authMag > 0 then
    storeU64 sPtr AmmSlotOff.lastFeedPrice  feedP
    storeU64 sPtr AmmSlotOff.lastQuoteSlot  curSlot
    storeU32 sPtr AmmSlotOff.volEwmaBps     curVol.toUInt32
    storeU32 sPtr AmmSlotOff.flowEwmaBiased curFlow.toUInt32
    storeU64 sPtr AmmSlotOff.lastAmmInv     ammInv
    storeU8  sPtr AmmSlotOff.lastAmmSide    ammSide
  else if decaySlots > 0 && prevSlot == 0 then
    -- Before the first real fill, ONLY re-sync the price reference (no vol/slot/flow writes): Trade #1 stores its
    -- feed price so Trade #2 sees the full Trade #1 -> Trade #2 jump as `instVol`.
    storeU64 sPtr AmmSlotOff.lastFeedPrice  feedP
  else if decaySlots > 0 && dt >= decaySlots then
    -- Issue #56 #1: after a full calm window `curVol == 0 && curFlow == FLOW_ZERO` (the exact fully-decayed state),
    -- so an unauthenticated quote may safely re-sync the price/slot reference, a flat AMM never stays bricked.
    storeU64 sPtr AmmSlotOff.lastFeedPrice  feedP
    storeU64 sPtr AmmSlotOff.lastQuoteSlot  curSlot
    storeU32 sPtr AmmSlotOff.volEwmaBps     0
    storeU32 sPtr AmmSlotOff.flowEwmaBiased FLOW_ZERO.toUInt32
  return (execPrice, fillQty)

/-- Op 2 guards on `[ctx (W), feedAcc (R), lpPfl (R)]`, then `quoteStage`. -/
@[inline] def quotePrefix (p : Query.Cursor (Fin 3)) : SolanaM QuoteOut := do
  let ctx := p.slot 0
  let feedAcc := p.slot 1
  let lpPfl := p.slot 2
  let ix := p.ix
  let progId := p.pid
  SolanaM.require (ix.len >= 80) Err.invalidInstructionData
  SolanaM.require (← AccountView.isWritable ctx) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ctx) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen ctx) == AmmOff.size) Err.invalidAccountData
  let d := AccountView.dataPtr ctx
  SolanaM.require ((← loadU32 d AmmOff.magic) == MAGIC_MRET) PErr.invalidMagic

  let k := (← loadU8 ix.ptr 1).toUInt64
  SolanaM.require (k == 1) PErr.invalidParams
  let reqSeq ← loadU64 ix.ptr 24

  let oPtr := ix.ptr + 32
  let mode        ← loadU8  oPtr 0
  let takerIsLong ← loadU8  oPtr 1
  let isRamping   ← loadU8  oPtr 2
  let mid         ← loadU64 oPtr 8
  let maxQty      ← loadU64 oPtr 16
  let markP       ← loadU64 oPtr 32
  let maxMove     ← loadU64 oPtr 40
  SolanaM.require ((mode == 0 || mode == 1 || mode == 4) && maxQty > 0 && markP > 0) PErr.invalidParams

  -- Look up `mid` in the immutable `allowedMarkets[0..allowedCount-1]` allowlist!
  let nAllowed := (← loadU8 d AmmOff.allowedCount).toUInt64
  SolanaM.require (nAllowed >= 1 && nAllowed <= MAX_LEGS) AErr.marketMismatch
  let mSlot ← findAmmMarketSlotLoop d mid 0 nAllowed
  SolanaM.require (mSlot < nAllowed) AErr.marketMismatch
  let sPtr := d + AmmOff.slotsBase + mSlot * AmmOff.slotStride

  -- Validate live `lpPfl` (Percolator-owned read-only Portfolio) bound to THIS `ctx`!
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr lpPfl) (d + AmmOff.percolatorProg)) AErr.badPortfolio
  SolanaM.require ((← AccountView.dataLen lpPfl) == PflOff.size) AErr.badPortfolio
  let fData := AccountView.dataPtr lpPfl
  SolanaM.require ((← loadU32 fData PflOff.magic) == MAGIC_PORTFOLIO) AErr.badPortfolio
  SolanaM.require (← pubkeyEq (fData + PflOff.dex) (d + AmmOff.dex)) PErr.dexMismatch
  SolanaM.require (← pubkeyEq (fData + PflOff.matcherCtx) (AccountView.keyPtr ctx)) AErr.badPortfolio
  SolanaM.require (← pubkeyEq (AccountView.keyPtr lpPfl) (d + AmmOff.lpPfl)) AErr.badPortfolio
  let (execPrice, fillQty) ← quoteStage d sPtr fData feedAcc mid maxQty markP maxMove mSlot nAllowed mode
    takerIsLong isRamping
  return ⟨reqSeq, execPrice, fillQty⟩

/-- Op 2: the guarded prefix, then the `MatcherReturn` header `(execPrice, fillQty, magic, status, seq)`.
    Word `0` holds `magic` in its low half and `status = 0` in its high half. -/
@[inline] def quoteHandler : VerifiedPostStage (Fin 3) 0 QuoteOut Unit Unit :=
  VerifiedPostStageN.mk1 quotePrefix 0
    (read := fun _ => Pure.pure ())
    (compute := fun _ _ _ => Pure.pure ())
    (fields := fun q _ _ _ =>
      LeanSVM.Writes.put AmmOff.quotesBase q.execPrice <|
      LeanSVM.Writes.put (AmmOff.quotesBase + 8) q.fillQty <|
      LeanSVM.Writes.put AmmOff.magic MAGIC_MRET.toUInt64 <|
      LeanSVM.Writes.put AmmOff.seq q.reqSeq .nil)

end Percolator.OracleAmmMatcher.Dsl
