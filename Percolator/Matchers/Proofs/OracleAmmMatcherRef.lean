import Percolator.Matchers.Impl.OracleAmmBase

/-!
# Percolator.Matchers.Proofs.OracleAmmMatcherRef

Hand-written `SolanaM` reference bodies of Ops 2, 3 and 4. The deployed program runs the
declarative handlers of `Percolator.Matchers.Impl.OracleAmmDsl`, which
`Percolator.Matchers.Proofs.OracleAmmMatcherDslEq` proves equal to these bodies. Proofs that
walk the instruction step by step use these.
-/

namespace Percolator.OracleAmmMatcher

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator
open Percolator.OracleAdapter

/-- Inner EV+ GLFT / Avellaneda-Stoikov + Glosten-Milgrom quoting body invoked after
    `handleOracleAmmQuote` validates allowlist membership (`mSlot < nAllowed`) and `lpPfl.matcherCtx == ctx`. -/
@[inline] def oracleAmmQuoteBody
    (d sPtr fData : Ptr) (feedAcc : AccountView)
    (reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64)
    (mode takerIsLong isRamping : UInt8) : SolanaM Unit := do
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

  storeU64 d AmmOff.quotesBase       execPrice
  storeU64 d (AmmOff.quotesBase + 8) fillQty
  storeU32 d AmmOff.magic  MAGIC_MRET
  storeU32 d AmmOff.status 0
  storeU64 d AmmOff.seq    reqSeq

/-- Op 2 (`OracleAmmQuote`): Adaptive multi-market GLFT / Avellaneda-Stoikov + Glosten-Milgrom
    quoting CPI invoked by `percolator::TradeWithMatcher` with `[ctx (W), feedAcc (R), lpPfl (R)]` (`k == 1`). -/
def handleOracleAmmQuoteRef (input : Ptr) : SolanaM Unit := do
  let (ctx, feedAcc, lpPfl, ix, progId) ← parseStrict3 input PErr.aliasedAccounts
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
  oracleAmmQuoteBody d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping

/-- Shared auth for `RequestAmmExit` / `CancelAmmExit`: `ctx` is the AMM (W), `lpPfl` is the pinned LP Portfolio
    and `lpOwner` signed as `lpPfl.owner`. Returns the `ctx` data pointer. -/
@[noinline] def checkAmmExitAuth (ctx lpPfl lpOwner : AccountView) (progId : Ptr) : SolanaM Ptr := do
  SolanaM.require (← AccountView.isWritable ctx) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ctx) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.lamports ctx) != 0) Err.accountNotRentExempt
  SolanaM.require ((← AccountView.dataLen ctx) == AmmOff.size) Err.invalidAccountData
  let d := AccountView.dataPtr ctx
  SolanaM.require ((← loadU32 d AmmOff.magic) == MAGIC_MRET) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (AccountView.keyPtr lpPfl) (d + AmmOff.lpPfl)) AErr.badPortfolio
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr lpPfl) (d + AmmOff.percolatorProg)) AErr.badPortfolio
  SolanaM.require ((← AccountView.dataLen lpPfl) == PflOff.size) AErr.badPortfolio
  let fData := AccountView.dataPtr lpPfl
  SolanaM.require ((← loadU32 fData PflOff.magic) == MAGIC_PORTFOLIO) AErr.badPortfolio
  SolanaM.require (← AccountView.isSigner lpOwner) Err.missingRequiredSignature
  SolanaM.require (← pubkeyEq (AccountView.keyPtr lpOwner) (fData + PflOff.owner)) PErr.ownerMismatch
  return d

/-- Op 3 (`RequestAmmExit`): `lpPfl.owner` starts the pre-set exit cooldown. Reward counters freeze, quotes stay
    live until `exitUnlockSlot = curSlot + cooldownSlots`, after which only inventory-reducing quotes remain.
    Accounts (3): `0. ctx (W)`, `1. lpPfl (R)`, `2. lpOwner (S)`. Ix data (`>= 1` B): `[3]`. -/
def handleRequestAmmExitRef (input : Ptr) : SolanaM Unit := do
  let (ctx, lpPfl, lpOwner, _, progId) ← parseStrict3 input PErr.aliasedAccounts
  let d ← checkAmmExitAuth ctx lpPfl lpOwner progId
  SolanaM.require ((← loadU8 d AmmOff.paused) == 0) AErr.paused
  SolanaM.require ((← loadU64 d AmmOff.exitRequestSlot) == 0) AErr.exitAlreadyPending
  let cd ← loadU64 d AmmOff.cooldownSlots
  let lastRew ← loadU64 d AmmOff.lastRewardSlot
  let oldSlots ← loadU64 d AmmOff.cumActiveSlots
  let curSlot ← getClockSlot
  let unl ← checkedAdd64 curSlot cd
  let dtRew := if curSlot > lastRew then curSlot - lastRew else 0
  storeU64 d AmmOff.cumActiveSlots (ammSatAdd64 oldSlots dtRew)
  storeU64 d AmmOff.exitRequestSlot curSlot
  storeU64 d AmmOff.exitUnlockSlot unl
  storeU64 d AmmOff.lastRewardSlot curSlot

/-- Op 4 (`CancelAmmExit`): `lpPfl.owner` cancels a pending exit, the quoting period restarts (`startSlot := curSlot`).
    Accounts (3): `0. ctx (W)`, `1. lpPfl (R)`, `2. lpOwner (S)`. Ix data (`>= 1` B): `[4]`. -/
def handleCancelAmmExitRef (input : Ptr) : SolanaM Unit := do
  let (ctx, lpPfl, lpOwner, _, progId) ← parseStrict3 input PErr.aliasedAccounts
  let d ← checkAmmExitAuth ctx lpPfl lpOwner progId
  SolanaM.require ((← loadU64 d AmmOff.exitRequestSlot) != 0) AErr.exitNotPending
  let curSlot ← getClockSlot
  storeU64 d AmmOff.exitRequestSlot 0
  storeU64 d AmmOff.exitUnlockSlot 0
  storeU64 d AmmOff.startSlot curSlot
  storeU64 d AmmOff.lastRewardSlot curSlot

end Percolator.OracleAmmMatcher
