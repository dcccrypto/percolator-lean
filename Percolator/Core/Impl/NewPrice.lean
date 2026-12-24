import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.DslBranch
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.HandlerForm
import Percolator.Records

/-! Core Op 4: the price key of a market gives the price. -/
set_option autoImplicit false

namespace Percolator.Core.Impl
open Percolator

/-- The remembered premium goes back to neutral in a straight line. -/
@[inline] def oraclePremiumPure (empty : Bool) (cfg dt stored : UInt64) : UInt64 :=
  let slots := (cfg >>> 48) &&& 0xFFFF
  if empty then PREM_ZERO
  else if slots == 0 || dt == 0 then stored
  else if dt >= slots || stored == 0 then PREM_ZERO
  else if stored >= PREM_ZERO then PREM_ZERO + (stored - PREM_ZERO) * (slots - dt) / slots
  else PREM_ZERO - (PREM_ZERO - stored) * (slots - dt) / slots

end Percolator.Core.Impl

namespace Percolator.Core.Impl.NewPrice
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBranch
open LeanSVM.Verify.DslArith LeanSVM.Verify.VerifiedHandler
open Percolator Percolator.Core.Impl
open Percolator.Rec (Market)

accounts Oracle := mkt, oracle

/-- What Op 4 reads. -/
structure Seen where
  price : UInt64
  side : UInt8
  (funding last old maxMove cfg : UInt64)
  (oiLong oiShort rawLong rawShort kLong kShort premium : UInt64)

/-- What Op 4 computes. -/
structure Moved where
  (kLong kShort premium : UInt64)

/-- Nobody holds anything. -/
@[inline] def Seen.empty (s : Seen) : Bool := s.oiLong == 0 && s.oiShort == 0 && s.rawLong == 0 && s.rawShort == 0

/-- With positions the price moves at most by the budget, and the funding takes from what is left of it. -/
@[inline] def withinBudget (s : Seen) (now diff : UInt64) : Query.Scalar Unit :=
  condScalar s.empty (Scalar.require (s.side == 0 && s.funding == 0) PErr.oracleClamp) do
    let step := if now == s.last + 1 && s.maxMove > 1 then s.maxMove >>> 1 else s.maxMove
    let budget ← Scalar.mulDiv s.old step BPS_DEN
    Scalar.require (diff <= budget) PErr.oracleClamp
    condScalar (s.cfg == 0) (Scalar.require (s.side == 0 && s.funding == 0) PErr.oracleClamp) do
      -- funding is in index units, `K_SCALE` of them to a price unit
      let most ← checkedMul budget K_SCALE Err.arithmeticOverflow
      let left := most - diff * K_SCALE
      let dt := now - s.last
      let counted := if dt < SLOTS_PER_8H * 10 then dt else SLOTS_PER_8H * 10
      let cap ← Scalar.mulDiv s.old (((s.cfg >>> 32) &&& 0xFFFF) * 100 * counted * K_SCALE)
        (POS_SCALE * SLOTS_PER_8H)
      Scalar.require (s.side <= 1 && s.funding <= (if cap < left then cap else left)) PErr.oracleClamp

/-- The index of a side that wins: rounded down, and never more than one full step per unit. -/
@[inline] def up (step oi raw : UInt64) : Query.Scalar UInt64 :=
  condScalar (raw == 0 || oi >= raw) (Scalar.pure step) (Scalar.mulDiv oi step raw)

/-- The index of a side that pays: rounded up. -/
@[inline] def down (step oi raw : UInt64) : Query.Scalar UInt64 :=
  condScalar (raw == 0) (Scalar.pure step) (mulDivCeil oi step raw)

/-- Op 4. `step` is what a long position of one coin wins or loses, in index units: the price change, and the
funding. -/
@[inline] def move (s : Seen) (now : UInt64) : Query.Scalar Moved := do
  Scalar.require (now > s.last) PErr.oracleSameSlot
  Scalar.require (s.price > 0 && s.price <= MAX_PRICE) PErr.invalidParams
  let rises := s.price >= s.old
  let diff := if rises then s.price - s.old else s.old - s.price
  withinBudget s now diff
  let moved ← checkedMul diff K_SCALE Err.arithmeticOverflow
  let largest := if s.oiLong > s.oiShort then s.oiLong else s.oiShort
  Scalar.require ((← mulDivCeil largest s.price POS_SCALE) <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
  let shortsPay := s.side != 0
  let longsWin := if rises == shortsPay then rises else if rises then moved >= s.funding else s.funding > moved
  let step := if rises == shortsPay then moved + s.funding
    else if moved >= s.funding then moved - s.funding else s.funding - moved
  let premium := oraclePremiumPure s.empty s.cfg (now - s.last) s.premium
  condScalar longsWin
    (do
      let kLong ← Scalar.add s.kLong (← up step s.oiLong s.rawLong)
      let kShort ← Scalar.sub s.kShort (← down step s.oiShort s.rawShort)
      return ⟨kLong, kShort, premium⟩)
    (do
      let kLong ← Scalar.sub s.kLong (← down step s.oiLong s.rawLong)
      let kShort ← Scalar.add s.kShort (← up step s.oiShort s.rawShort)
      return ⟨kLong, kShort, premium⟩)

open Oracle in
/-- Op 4. -/
@[inline] def newPrice (_ : UInt64) : Handler 1 (Fin Oracle.count) 18 Seen Moved where
  targets := fun _ => mkt
  specs := [(mkt, Market.account { writable := true }), (oracle, { signer := true })]
  errAlias := PErr.aliasedAccounts
  read := do
    check ((← ixLen) == 18) Err.invalidInstructionData
    check ((← Market.q.status mkt) == STATUS_ACTIVE) PErr.invalidStatus
    check (← same (Market.q.oracleAuth mkt) (.account oracle)) PErr.unauthorized
    return { price := ← arg 1, side := ← argByteAt 9, funding := ← arg 10
             last := ← Market.q.lastOracleSlot mkt, old := ← Market.q.markPrice mkt
             maxMove := ← Market.q.maxMoveBps mkt, cfg := ← Market.q.fundingCfg mkt
             oiLong := ← Market.q.oiLong mkt, oiShort := ← Market.q.oiShort mkt
             rawLong := ← Market.q.rawBasisLong mkt, rawShort := ← Market.q.rawBasisShort mkt
             kLong := ← Market.q.kLong mkt, kShort := ← Market.q.kShort mkt
             premium := ← Market.q.premiumEwma mkt }
  compute := move
  fields := fun _ s now m => Market.set
    [.kLong m.kLong, .kShort m.kShort, .premiumEwma m.premium, .markPrice s.price, .lastOracleSlot now]
  event := fun s now _ => ⟨4, now, s.price, 0, 0⟩

def priceEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly newPrice LeanSVM.getClockSlot 1 input

end Percolator.Core.Impl.NewPrice
