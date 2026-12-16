import Companions.RiskControllerExit
open LeanSVM Percolator Percolator.Core.Kernels
namespace UpR8S
def u (n : Nat) : UInt64 := n.toUInt64
def mD : UInt64 := 0x300000000
def fL : UInt64 := 0x400000000
def fS : UInt64 := 0x500000000
def sB : UInt64 := 0x600000000
def setup (oiL rML rL oiS rMS rS : Nat) : SolanaM Unit := do
  Market.set_oiLong mD (u oiL); Market.set_oiShort mD (u oiS)
  Market.set_rawBasisLong mD (u rML); Market.set_rawBasisShort mD (u rMS)
  storeU64 mD Market.activeLegsOff 2
  Leg.set_side (legPtrAt fL 0) SIDE_LONG; Leg.set_rawBasis (legPtrAt fL 0) (u rL)
  Leg.set_side (legPtrAt fS 0) SIDE_SHORT; Leg.set_rawBasis (legPtrAt fS 0) (u rS)
  storeU64 sB 0 (u oiL); storeU64 sB 8 (u oiS); storeU64 sB 16 (u rML); storeU64 sB 24 (u rMS)
  storeU64 sB 32 1; storeU64 sB 40 (u rL); storeU64 sB 48 2; storeU64 sB 56 (u rS)
-- Core mode-1 raw path (tradeCore K:1012-1036): sideCapAndRedU64 on both legs then bilateralReduceCore K:900-934
def core (qty : Nat) : SolanaM (List UInt64) := do
  let redL ← sideCapAndRedU64 (← Market.get_oiLong mD) (← Market.get_rawBasisLong mD) (← Leg.get_rawBasis (legPtrAt fL 0)) (u qty)
  let redS ← sideCapAndRedU64 (← Market.get_oiShort mD) (← Market.get_rawBasisShort mD) (← Leg.get_rawBasis (legPtrAt fS 0)) (u qty)
  bilateralReduceCore mD fL fS 0 0 (u qty) redL redS 0 true
  return [← Market.get_oiLong mD, ← Market.get_oiShort mD, ← Market.get_rawBasisLong mD, ← Market.get_rawBasisShort mD,
          ← Leg.get_rawBasis (legPtrAt fL 0), ← Leg.get_rawBasis (legPtrAt fS 0)]
def rc (qty : Nat) : SolanaM (Bool × List UInt64) := do
  let ok ← Companions.RiskController.simM1 sB 0 1 (u qty)
  return (ok, [← loadU64 sB 0, ← loadU64 sB 8, ← loadU64 sB 16, ← loadU64 sB 24, ← loadU64 sB 40, ← loadU64 sB 56])
def lcg (x : Nat) : Nat := (x * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
def pick (x : Nat) (l : List Nat) : Nat := l.getD ((x / 65536) % l.length) 0
def raws : List Nat := [1000, 1003, 2000, 7919, 1000003, 1000000007, 3000000000000]
def sideOf (x r : Nat) : Nat := pick x [r, r - 1, r / 2, r / 3 + 1, r / 1000 + 1, r / 999 + 2, 1]
def legOf (x r : Nat) : Nat := min r (max 1 (pick x [1, 2, 999, 1000, 1001, r / 3, r / 2, r - 1, r, r - 1000]))
#eval do
  let mut seed := 20261215
  let mut n := 0; let mut agreeOk := 0; let mut agreeRef := 0; let mut bad := 0; let mut ex : List String := []
  let mut capQ := 0
  for _ in [0:40000] do
    seed := lcg seed; let rML := pick seed raws
    seed := lcg seed; let oiL := sideOf seed rML
    seed := lcg seed; let rMS := pick seed raws
    seed := lcg seed; let oiS := sideOf seed rMS
    seed := lcg seed; let rL := legOf seed rML
    seed := lcg seed; let rS := legOf seed rMS
    -- close caps (Core legCloseCapU64 formula) to aim qty at the edges
    let cL := if oiL == rML then min rL oiL else min (rL * oiL / rML) oiL
    let cS := if oiS == rMS then min rS oiS else min (rS * oiS / rMS) oiS
    seed := lcg seed
    let c := min cL cS
    let q := pick seed [1, 2, c - 1, c, c + 1, c / 2, cL, cS, 3]
    if q == 0 then continue
    let s0 := match setup oiL rML rL oiS rMS rS SvmState.empty with | .ok _ s => s | .err _ s => s
    let a := match core q s0 with | .ok v _ => some v | .err _ _ => none
    let b := match rc q s0 with | .ok (ok, v) _ => (if ok then some v else none) | .err _ _ => none
    n := n + 1
    if c == q then capQ := capQ + 1
    if a == b then
      if a.isSome then agreeOk := agreeOk + 1 else agreeRef := agreeRef + 1
    else
      bad := bad + 1
      if ex.length < 6 then ex := ex ++ [s!"oiL={oiL} rML={rML} rL={rL} oiS={oiS} rMS={rMS} rS={rS} q={q}: core={a} rc={b}"]
  IO.println s!"simM1 vs Core bilateralReduceCore: cases={n} (q=min cap: {capQ}) both-land={agreeOk} both-refuse={agreeRef} mismatches={bad}"
  for e in ex do IO.println s!"  e.g. {e}"
end UpR8S
