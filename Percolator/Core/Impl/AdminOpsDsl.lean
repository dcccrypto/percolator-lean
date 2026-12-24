import Percolator.Core.Impl.Core

/-!
# Percolator.Core.Impl.AdminOpsDsl

Declarative `#128` DSL (`VerifiedHandlerEv`, `VerifiedHandlerNEv`, `DeclEvent.silent`,
`DslBranch`, `DslArith`, `DslLoop`) specifications compiled directly into `Percolator.Core`:
- `updateOracleHandler` (Op 4 `IxOp.updateOracle`)
- `claimPayoutHandler` (Op 17 `IxOp.claimResolved`)
- `clearDeadLegHeaderQuery`, `clearDeadLegCloseHandler` (Op 13 `IxOp.clearDeadLeg`)
-/
namespace Percolator.Core.Impl

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslBranch LeanSVM.Verify.DslArith
open LeanSVM.Verify.DslLoop LeanSVM.Verify.DslMultiWrite
open Percolator

/-- Pure linear decay for `Market.premiumEwma` (legacy zero word denotes neutral `PREM_ZERO`). -/
@[inline] def oraclePremiumPure (empty : Bool) (cfg dt stored : UInt64) : UInt64 :=
  let slots := (cfg >>> 48) &&& 0xFFFF
  if empty then PREM_ZERO
  else if slots == 0 || dt == 0 then stored
  else if dt >= slots || stored == 0 then PREM_ZERO
  else if stored >= PREM_ZERO then PREM_ZERO + (stored - PREM_ZERO) * (slots - dt) / slots
  else PREM_ZERO - (PREM_ZERO - stored) * (slots - dt) / slots

/-- Decoded inputs for Op 4 (`IxOp.updateOracle`): `(ix, core, book, k/premium)`. -/
abbrev OracleRead :=
  (UInt64 × UInt8 × UInt64) × (UInt64 × UInt64 × UInt64 × UInt64) ×
  (UInt64 × UInt64 × UInt64 × UInt64) × (UInt64 × UInt64 × UInt64)

/-- Pure `Scalar` specification for Op 4 (`IxOp.updateOracle`) price/funding/side-pay step. `fK` is in K units
    (`K_SCALE = 10_000` per price atom): funding is rounded once, below 1/10,000 of an atom per update, so it
    does not depend on how often the market is cranked. -/
def oracleCompute : OracleRead → UInt64 → Scalar (UInt64 × UInt64 × UInt64)
  | ((newP, fSign, fK), (lastS, oldP, rawMax, fCfg), (oiL, oiS, rL, rS), (kL, kS, prem)), curS => do
    Scalar.require (curS > lastS) PErr.oracleSameSlot
    Scalar.require (newP > 0 && newP <= MAX_PRICE) PErr.invalidParams
    let diff := if newP >= oldP then newP - oldP else oldP - newP
    let diffK ← checkedMul diff K_SCALE Err.arithmeticOverflow
    let isEmpty := oiL == 0 && oiS == 0 && rL == 0 && rS == 0
    condScalar isEmpty (Scalar.require (fSign == 0 && fK == 0) PErr.oracleClamp) do
      let moveDen := if curS == lastS + 1 && rawMax > 1 then 2 * BPS_DEN else BPS_DEN -- one slot after the last update: half of the full step
      let maxA ← Scalar.mulDiv oldP rawMax moveDen
      Scalar.require (diff <= maxA) PErr.oracleClamp
      condScalar (fCfg == 0) (Scalar.require (fSign == 0 && fK == 0) PErr.oracleClamp) do
        let maxK ← checkedMul maxA K_SCALE Err.arithmeticOverflow
        let remB := maxK - diffK
        let dt := curS - lastS
        let dtC := if dt < SLOTS_PER_8H * 10 then dt else SLOTS_PER_8H * 10
        let maxFD ← condScalar (dtC == 0 || remB == 0) (Scalar.pure 0)
          (Scalar.mulDiv oldP (((fCfg >>> 32) &&& 0xFFFF) * 100 * dtC) FUND_DEN_K)
        Scalar.require (fSign <= 1 && fK <= (if maxFD < remB then maxFD else remB)) PErr.oracleClamp
    let maxOi := if oiL > oiS then oiL else oiS
    condScalar (maxOi > 0) (do
      Scalar.require ((← mulDivCeil maxOi newP POS_SCALE) <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded) (Scalar.pure ())
    let netLong : Bool :=
      if newP > oldP then fK == 0 || fSign != 0 || diffK >= fK
      else if oldP > newP then fK != 0 && fSign != 0 && diffK < fK else fSign != 0
    let dK : UInt64 :=
      if newP > oldP then
        if fK == 0 then diffK else if fSign != 0 then diffK + fK else if diffK >= fK then diffK - fK else fK - diffK
      else if oldP > newP then
        if fK == 0 then diffK else if fSign == 0 then diffK + fK else if diffK >= fK then diffK - fK else fK - diffK
      else fK
    let oiW := if netLong then oiL else oiS
    let rW := if netLong then rL else rS
    let oiLs := if netLong then oiS else oiL
    let rLs := if netLong then rS else rL
    let g ← condScalar (dK == 0) (Scalar.pure 0)
      (condScalar (rW == 0 || oiW >= rW) (Scalar.pure dK) (Scalar.mulDiv oiW dK rW))
    let l ← condScalar (dK == 0) (Scalar.pure 0)
      (condScalar (rLs == 0) (Scalar.pure dK) (mulDivCeil oiLs dK rLs))
    let kL' ← condScalar netLong (Scalar.add kL g) (Scalar.sub kL l)
    let kS' ← condScalar netLong (Scalar.sub kS l) (Scalar.add kS g)
    return (kL', kS', oraclePremiumPure isEmpty fCfg (curS - lastS) prem)

/-- Op 4 (`IxOp.updateOracle`): oracle-signed price/funding step with per-slot rate limit,
    clamp + funding cap, notional check, net side pay, and `premiumEwma` decay. -/
@[inline] def updateOracleHandler : VerifiedHandlerEv (Fin 2) 18 OracleRead (UInt64 × UInt64 × UInt64) where
  target := 0
  specs  := [(0, marketSpec), (1, signerSpec)]
  read   := do
    Query.check ((← Query.size 0) == Market.size) Err.invalidAccountData
    Query.check ((← Query.byte 0 Market.statusOff) == STATUS_ACTIVE) PErr.invalidStatus
    Query.check (← Query.same (.field 0 Market.oracleAuthOff) (.account 1)) PErr.unauthorized
    let ix ← Query.pure (← Query.arg 1, ((← Query.arg 9) &&& 0xFF).toUInt8, ← Query.arg 10)
    let core ← Query.pure (← Query.word 0 Market.lastOracleSlotOff, ← Query.word 0 Market.markPriceOff,
      ← Query.word 0 Market.maxMoveBpsOff, ← Query.word 0 Market.fundingCfgOff)
    let book ← Query.pure (← Query.word 0 Market.oiLongOff, ← Query.word 0 Market.oiShortOff,
      ← Query.word 0 Market.rawBasisLongOff, ← Query.word 0 Market.rawBasisShortOff)
    let ks ← Query.pure (← Query.word 0 Market.kLongOff, ← Query.word 0 Market.kShortOff,
      ← Query.word 0 Market.premiumEwmaOff)
    Query.pure (ix, core, book, ks)
  compute := oracleCompute
  fields := fun ((newP, _, _), _, _, _) curS (kL', kS', prem') =>
    LeanSVM.Writes.nil |>.put Market.kLongOff kL' |>.put Market.kShortOff kS'
      |>.put Market.premiumEwmaOff prem' |>.put Market.markPriceOff newP |>.put Market.lastOracleSlotOff curS

/-- Shared `AccountSpec` for a writable program-owned `Dex` account. -/
@[inline] def adminDexSpec {ι : Type} : AccountSpec ι :=
  { writable := true
    owner    := .program
    minSize  := Dex.size
    tag      := some (Dex.magicOff, MAGIC_DEX)
    errTag   := PErr.invalidMagic }

/-- Match active leg slot `i` (`0..7`) against market id `mid` in account slot `2` (`pfl`). -/
@[inline] def matchLegAt (mid : UInt64) (i : UInt64) : Query (Fin 3) 1 Bool := do
  let act ← Query.byte 2 (PflOff.headerSize + i * Leg.size + Leg.activeOff)
  Query.branch (act != 0)
    (do
      let lmid ← Query.word 2 (PflOff.headerSize + i * Leg.size + Leg.marketIdOff)
      Query.pure (lmid == mid))
    (Query.pure false)

/-- Explicit 8-slot leg lookup (zero `List.finRange` elaboration overhead). -/
@[inline] def findLegIdx3 (mid : UInt64) : Query (Fin 3) 1 UInt64 :=
  findMapList (matchLegAt mid) id (queryFail PErr.legNotFound) [0, 1, 2, 3, 4, 5, 6, 7]

/-- Decoded inputs for Op 17 (`IxOp.claimResolved`): `(lb, posPnl, resNum, resDen)` and
    `(rPool, totPnl, dRes, dCap, pCap)`. -/
abbrev ClaimRead :=
  (UInt64 × UInt64 × UInt64 × UInt64) × (UInt64 × UInt64 × UInt64 × UInt64 × UInt64)

/-- Pure `Scalar` specification for Op 17 (`IxOp.claimResolved`) pro-rata payout step. -/
def claimCompute : ClaimRead → UInt64 → Scalar (UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
  | ((_, posPnl, resNum, resDen), (rPool, totPnl, dRes, dCap, pCap)), _ => do
    let pay ← condScalar (resDen == 0 || posPnl == 0) (Scalar.pure 0) (Scalar.mulDiv posPnl resNum resDen)
    let rPool' ← Scalar.sub rPool pay
    let dRes' ← Scalar.sub dRes pay
    let pCap' ← Scalar.add pCap pay
    let dCap' ← Scalar.add dCap pay
    let totPnl' ← Scalar.sub totPnl posPnl
    return (rPool', dRes', pCap', dCap', totPnl')

/-- Op 17 (`IxOp.claimResolved`) core payout transition across `(dex, mkt, pfl)`
    followed by shared `freeLegIfEmpty` + `sweepResolvedDust`. -/
@[inline] def claimPayoutHandler :
    VerifiedHandlerNEv 3 (Fin 3) 1 ClaimRead (UInt64 × UInt64 × UInt64 × UInt64 × UInt64) where
  targets  := id
  specs    := [(0, adminDexSpec), (1, marketSpec), (2, portfolioSpec)]
  distinct := [(0, 1), (0, 2), (1, 2)]
  errAlias := PErr.aliasedAccounts
  read     := do
    Query.check ((← Query.size 0) == Dex.size) Err.invalidAccountData
    Query.check ((← Query.size 1) == Market.size) Err.invalidAccountData
    Query.check ((← Query.size 2) == PflOff.size) Err.invalidAccountData
    Query.check (← Query.same (.field 1 Market.dexOff) (.account 0)) PErr.dexMismatch
    Query.check (← Query.same (.field 2 PortfolioHeader.dexOff) (.account 0)) PErr.dexMismatch
    Query.check ((← Query.byte 1 Market.statusOff) == STATUS_RESOLVED) PErr.invalidStatus
    let mid ← Query.word 1 Market.marketIdOff
    let slotIdx ← findLegIdx3 mid
    let lb := slotIdx * Leg.size
    Query.check (← Query.same (.field 2 (lb + (PflOff.headerSize + Leg.marketOff))) (.account 1)) PErr.marketMismatch
    Query.check ((← Query.byte 2 (lb + (PflOff.headerSize + Leg.sideOff))) == SIDE_FLAT) PErr.nonzeroOi
    Query.check ((← Query.word 2 (lb + (PflOff.headerSize + Leg.rawBasisOff))) == 0) PErr.nonzeroOi
    let a ← Query.pure (lb, ← Query.word 2 (lb + (PflOff.headerSize + Leg.posPnlOff)),
      ← Query.word 1 Market.resolvedNumOff, ← Query.word 1 Market.resolvedDenOff)
    let b ← Query.pure (← Query.word 1 Market.realizedPoolOff, ← Query.word 1 Market.totalPosPnlOff,
      ← Query.word 0 Dex.totalResidualOff, ← Query.word 0 Dex.totalCapitalOff,
      ← Query.word 2 PortfolioHeader.capitalOff)
    Query.pure (a, b)
  compute  := claimCompute
  fields   := fun i ((lb, _, _, _), _) _ (rPool', dRes', pCap', dCap', totPnl') =>
    match i with
    | ⟨0, _⟩ => LeanSVM.Writes.nil |>.put Dex.totalResidualOff dRes' |>.put Dex.totalCapitalOff dCap'
    | ⟨1, _⟩ => LeanSVM.Writes.nil |>.put Market.realizedPoolOff rPool' |>.put Market.totalPosPnlOff totPnl'
    | ⟨2, _⟩ => LeanSVM.Writes.nil |>.put PortfolioHeader.capitalOff pCap'
      |>.put (lb + (PflOff.headerSize + Leg.posPnlOff)) 0

/-- Match active leg slot `i` (`0..7`) against market id `mid` in account slot `1` (`pfl`). -/
@[inline] def matchLegAt2 (mid : UInt64) (i : UInt64) : Query (Fin 2) 0 Bool := do
  let act ← Query.byte 1 (PflOff.headerSize + i * Leg.size + Leg.activeOff)
  Query.branch (act != 0)
    (do
      let lmid ← Query.word 1 (PflOff.headerSize + i * Leg.size + Leg.marketIdOff)
      Query.pure (lmid == mid))
    (Query.pure false)

/-- Explicit 8-slot leg lookup in a 2-account `(mkt, pfl)` cursor. -/
@[inline] def findLegIdx2 (mid : UInt64) : Query (Fin 2) 0 UInt64 :=
  findMapList (matchLegAt2 mid) id (queryFail PErr.legNotFound) [0, 1, 2, 3, 4, 5, 6, 7]

/-- Op 13 (`IxOp.clearDeadLeg`) header over `(dex, mkt, pfl)`: writable flags, ownership, exact
    sizes, magics, DEX linkage, and a non-resolved status, which it returns. -/
@[inline] def clearDeadLegHeaderQuery : Query (Fin 3) 0 UInt8 := do
  Query.check (← Query.writable 0) Err.invalidAccountData
  Query.check (← Query.writable 1) Err.invalidAccountData
  Query.check (← Query.writable 2) Err.invalidAccountData
  Query.check (← Query.same (.owner 0) .program) Err.illegalOwner
  Query.check ((← Query.size 0) == Dex.size) Err.invalidAccountData
  Query.check ((← Query.tag 0 Dex.magicOff) == MAGIC_DEX) PErr.invalidMagic
  Query.check (← Query.same (.owner 1) .program) Err.illegalOwner
  Query.check ((← Query.size 1) == Market.size) Err.invalidAccountData
  Query.check ((← Query.tag 1 Market.magicOff) == MAGIC_MARKET) PErr.invalidMagic
  Query.check (← Query.same (.owner 2) .program) Err.illegalOwner
  Query.check ((← Query.size 2) == PflOff.size) Err.invalidAccountData
  Query.check ((← Query.tag 2 PortfolioHeader.magicOff) == MAGIC_PORTFOLIO) PErr.invalidMagic
  Query.check (← Query.same (.field 1 Market.dexOff) (.account 0)) PErr.dexMismatch
  Query.check (← Query.same (.field 2 PortfolioHeader.dexOff) (.account 0)) PErr.dexMismatch
  let st ← Query.byte 1 Market.statusOff
  Query.check (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
  return st

/-- Op 13 (`IxOp.clearDeadLeg`) open-leg guard over `(mkt, pfl)` at matched `slotIdx`: checks
    `leg.market == mkt` and `side != SIDE_FLAT && rawBasis > 0`. -/
@[inline] def clearDeadLegOpenQuery (slotIdx : UInt64) : Query (Fin 2) 0 Unit := do
  let lb := slotIdx * Leg.size
  Query.check (← Query.same (.field 1 (lb + (PflOff.headerSize + Leg.marketOff))) (.account 0))
    PErr.marketMismatch
  let side ← Query.byte 1 (lb + (PflOff.headerSize + Leg.sideOff))
  let rawB ← Query.word 1 (lb + (PflOff.headerSize + Leg.rawBasisOff))
  Query.check (side != SIDE_FLAT && rawB > 0) PErr.invalidSide

/-- Decoded inputs for Op 13 (`IxOp.clearDeadLeg`) close step:
    `(isLong, lb, w0, rawB)` and `(oi, raw, actLegs)`. -/
abbrev ClearCloseRead := (Bool × UInt64 × UInt64 × UInt64) × (UInt64 × UInt64 × UInt64)

/-- Pure `Scalar` specification for Op 13 (`IxOp.clearDeadLeg`) single-side close + leg flatten.
    The `stU64` parameter carries the market status captured prior to `settleAndRefreshLeg`. -/
def clearCloseCompute : ClearCloseRead → UInt64 → Scalar (UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
  | ((_, _, w0, rawB), (oi, raw, actLegs)), stU64 => do
    let isWd := stU64 == STATUS_WINDDOWN.toUInt64
    let needDiv := if !isWd then (raw != 0 && oi < raw) else (oi != 0 && raw != 0 && rawB != raw)
    let divVal ← condScalar needDiv (Scalar.mulDiv rawB oi raw) (Scalar.pure 0)
    let cap := if raw == 0 then 0 else if oi >= raw then rawB else divVal
    Scalar.require (isWd || oi == 0 || cap == 0) PErr.nonzeroOi
    let r' ← Scalar.sub raw rawB
    let oiRed := if oi == 0 || raw == 0 then 0 else if rawB == raw then oi else divVal
    let oi' ← Scalar.sub oi (if isWd then oiRed else 0)
    let adl' ← condScalar (r' == 0 || r' <= oi') (Scalar.pure ADL_ONE) (Scalar.mulDiv ADL_ONE oi' r')
    let actLegs' ← Scalar.sub actLegs 1
    let shift : UInt64 := Leg.sideOff * 8
    let mask : UInt64 := ~~~((0xFF : UInt64) <<< shift)
    let w0' := (w0 &&& mask) ||| (SIDE_FLAT.toUInt64 <<< shift)
    return (oi', r', adl', actLegs', w0')

/-- Op 13 (`IxOp.clearDeadLeg`) declarative close transition over `(mkt, pfl)`:
    closes the dead side (`ACTIVE` zero-OI/zero-cap or `WINDDOWN` pro-rata), decrements
    `Market.activeLegs`, and flattens `Leg.side` (word 0 byte 1) + `Leg.rawBasis := 0`. -/
@[inline] def clearDeadLegCloseHandler :
    VerifiedHandlerNEv 2 (Fin 2) 0 ClearCloseRead (UInt64 × UInt64 × UInt64 × UInt64 × UInt64) where
  targets  := id
  specs    := []
  distinct := []
  errAlias := PErr.aliasedAccounts
  read     := do
    let mid ← Query.word 0 Market.marketIdOff
    let slotIdx ← findLegIdx2 mid
    let lb := slotIdx * Leg.size
    let side ← Query.byte 1 (lb + (PflOff.headerSize + Leg.sideOff))
    let w0 ← Query.word 1 (lb + (PflOff.headerSize + Leg.activeOff))
    let rawB ← Query.word 1 (lb + (PflOff.headerSize + Leg.rawBasisOff))
    let isLong := side == SIDE_LONG
    let oiOff  := if isLong then Market.oiLongOff else Market.oiShortOff
    let rawOff := if isLong then Market.rawBasisLongOff else Market.rawBasisShortOff
    let oi ← Query.word 0 oiOff
    let raw ← Query.word 0 rawOff
    let actLegs ← Query.word 0 Market.activeLegsOff
    Query.pure ((isLong, lb, w0, rawB), (oi, raw, actLegs))
  compute  := clearCloseCompute
  fields   := fun i ((isLong, lb, _, _), _) _ (oi', r', adl', actLegs', w0') =>
    match i with
    | ⟨0, _⟩ =>
      let oiOff  := if isLong then Market.oiLongOff else Market.oiShortOff
      let rawOff := if isLong then Market.rawBasisLongOff else Market.rawBasisShortOff
      let adlOff := if isLong then Market.adlLongOff else Market.adlShortOff
      LeanSVM.Writes.nil |>.put oiOff oi' |>.put rawOff r' |>.put adlOff adl' |>.put Market.activeLegsOff actLegs'
    | ⟨1, _⟩ =>
      LeanSVM.Writes.nil |>.put (lb + (PflOff.headerSize + Leg.activeOff)) w0'
        |>.put (lb + (PflOff.headerSize + Leg.rawBasisOff)) 0

end Percolator.Core.Impl
