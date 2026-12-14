/- #3 RED/GREEN: closes at a low mark / large C·λ. OLD = runtime nCap/dynImr/utilFee verbatim from the reviewed
   source (companions ba68722 = percolator-lean#2 a21fc9b9), NEW = Companions.RiskController (this fix).
   handleTrade OLD ran nCap + utilFee on EVERY fill (close: opening = 0, usersEst = usersPre). -/
import Companions.RiskController
open LeanSVM LeanSVM.Input LeanSVM.Math Percolator

namespace Old
def ceilDiv (a b : UInt64) : UInt64 := (a + b - 1) / b

/-- Runtime `nCapN` (u64, 128-bit intermediates). -/
def nCap (c lam price : UInt64) : SolanaM UInt64 := do
  if price == 0 then return 0
  let x ← mulDiv64 c lam BPS_DEN
  mulDiv64 x POS_SCALE price

/-- Runtime `baseImrN`; `l ≥ 100` is a cfg invariant. -/
def baseImr (engineImr l : UInt64) : UInt64 :=
  let x := ceilDiv 1000000 l
  if x < engineImr then engineImr else x

/-- Runtime `dynImrN` (caller: `0 < n`, `users ≤ n`, `kink < 1e4`, `base ≤ 1e4`). -/
def dynImr (users n base kink : UInt64) : SolanaM UInt64 := do
  let lhs ← checkedMul64 users BPS_DEN
  let rhs ← checkedMul64 kink n
  if lhs <= rhs then return base
  let den ← checkedMul64 n (BPS_DEN - kink)
  let extra ← mulDiv64Ceil (BPS_DEN - base) (lhs - rhs) den
  let v ← checkedAdd64 base extra
  return (if v < BPS_DEN then v else BPS_DEN)

/-- Runtime `utilFeeN`. -/
def utilFee (users n kink maxFee : UInt64) : SolanaM UInt64 := do
  if n == 0 || maxFee == 0 then return 0
  let lhs ← checkedMul64 users BPS_DEN
  let rhs ← checkedMul64 kink n
  if lhs <= rhs then return 0
  let den ← checkedMul64 n (BPS_DEN - kink)
  let f ← mulDiv64Ceil maxFee (lhs - rhs) den
  return (if f < maxFee then f else maxFee)

end Old

def st0 : SvmState := { mem := fun _ => 0 }
def show64 (m : SolanaM UInt64) : String :=
  match m st0 with
  | .ok v _ => s!"ok {v}"
  | .err c _ => s!"ERR {c}"
open Companions.RiskController in
def newClose (c lam mark usersPre : UInt64) : SolanaM UInt64 := do
  -- NEW handleTrade on a close: opening = 0 -> no util fee computed; post-fill LP gate needs only nCap
  let n ← nCap c lam mark
  let _ ← (pure 0 : SolanaM UInt64)
  return n
-- Case A (council risk seat): C = $100k, lambda 1x, kink 50%, utilMax 500, mark 27 (E6)
#eval s!"OLD-A nCap   {show64 (Old.nCap 100000000000 10000 27)}"
#eval s!"OLD-A close  {show64 (do let n ← Old.nCap 100000000000 10000 27; Old.utilFee 1000000 n 5000 500)}"
#eval s!"NEW-A close  {show64 (newClose 100000000000 10000 27 1000000)}"
#eval s!"NEW-A utilFee(open) {show64 (do let n ← Companions.RiskController.nCap 100000000000 10000 27; Companions.RiskController.utilFee 3000000000000000 n 5000 500)}"
#eval s!"NEW-A dynImr(open)  {show64 (do let n ← Companions.RiskController.nCap 100000000000 10000 27; Companions.RiskController.dynImr 3000000000000000 n 2000 5000)}"
-- Case B: lambda 10x, mark 270
#eval s!"OLD-B close  {show64 (do let n ← Old.nCap 100000000000 100000 270; Old.utilFee 1000000 n 5000 500)}"
#eval s!"NEW-B close  {show64 (newClose 100000000000 100000 270 1000000)}"
-- Case C: nCap itself overflowing u64 in OLD (C = $10M, lambda 10x, mark 1)
#eval s!"OLD-C nCap   {show64 (Old.nCap 10000000000000 100000 1)}"
#eval s!"NEW-C nCap   {show64 (Companions.RiskController.nCap 10000000000000 100000 1)}"
#eval s!"NEW-C utilFee(users>n) {show64 (Companions.RiskController.utilFee 0xFFFFFFFFFFFFFFFF 1000000000000000000 5000 500)}"
-- exactness below the scaling threshold: NEW == OLD == Nat model
#eval s!"EQ small: old {show64 (Old.utilFee 85000000 100000000 5000 200)} new {show64 (Companions.RiskController.utilFee 85000000 100000000 5000 200)} model {Companions.RiskController.utilFeeN 85000000 100000000 5000 200}"
#eval s!"EQ small dyn: old {show64 (Old.dynImr 85000000 100000000 2000 5000)} new {show64 (Companions.RiskController.dynImr 85000000 100000000 2000 5000)} model {Companions.RiskController.dynImrN 85000000 100000000 2000 5000}"
