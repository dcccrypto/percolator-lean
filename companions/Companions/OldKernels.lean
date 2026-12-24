import LeanSVM
import Percolator.Layout
import Companions.CoreCompat

/-!
# Small readers of Core accounts for our add-ons

The rewritten Core has no `Kernels` any more. These are the few helpers that RiskController and LongTailVault still need, written
against the records of the rewritten Core (`Percolator/Records.lean`, offsets by `CoreCompat`). Every number is the one that Core
computes itself; the place in Core is named at each definition.
-/
namespace Companions.OldKernels

open LeanSVM
open LeanSVM.Math
open Percolator

/-- 32 zero bytes: "nobody". -/
def pubkeyIsZero (p : Ptr) : SolanaM Bool := do
  let w0 ← loadU64 p 0
  let w1 ← loadU64 p 8
  let w2 ← loadU64 p 16
  let w3 ← loadU64 p 24
  return (w0 ||| w1 ||| w2 ||| w3) == 0

def getClockSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidAccountData
  loadU64 buf 0

/-- Where place `idx` of a portfolio starts (`Rec.Portfolio.placeOff`). -/
@[inline] def legPtrAt (pflData idx : UInt64) : Ptr := pflData + PflOff.headerSize + idx * LegOff.size

/-- First place at or after `idx` that is in use for market `mid`, else `MAX_LEGS` (Core `ClearPosition.findPlace`). -/
def findLegLoop (pflData mid idx : UInt64) : SolanaM UInt64 := do
  if h : idx >= MAX_LEGS then
    return MAX_LEGS
  else
    let lp := legPtrAt pflData idx
    let act ← loadU8 lp LegOff.active
    if act != 0 then
      let lmid ← loadU64 lp LegOff.marketId
      if lmid == mid then return idx
    findLegLoop pflData mid (idx + 1)
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  have hlt : idx.toNat < MAX_LEGS.toNat := by
    have : ¬ (idx >= MAX_LEGS) := h
    exact Nat.lt_of_not_ge (fun hge => this (UInt64.le_iff_toNat_le.mpr hge))
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hmax : MAX_LEGS.toNat = 8 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by
    rw [UInt64.toNat_add, h1]
    exact Nat.mod_eq_of_lt (by omega)
  change (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]
  omega

/-- High 64 bits of a 64 x 64 bit product. -/
@[inline] def mulHi64 (a b : UInt64) : UInt64 :=
  let m : UInt64 := 0xFFFFFFFF
  let aLo := a &&& m
  let aHi := a >>> 32
  let bLo := b &&& m
  let bHi := b >>> 32
  let p0 := aLo * bLo
  let p1 := aLo * bHi
  let p2 := aHi * bLo
  let p3 := aHi * bHi
  let mid := (p0 >>> 32) + (p1 &&& m) + (p2 &&& m)
  p3 + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32)

/-- `a * b / denom` rounded up, or the largest number if it does not fit (Core `Settle.shareUp`). -/
def mulDiv64CeilSat (a b denom : UInt64) : SolanaM UInt64 := do
  if mulHi64 a b >= denom then return 0xFFFFFFFFFFFFFFFF
  let q ← mulDiv64 a b denom
  if q == 0xFFFFFFFFFFFFFFFF then return 0xFFFFFFFFFFFFFFFF
  if (a ||| b) <= 0xFFFFFFFF then
    if (a * b) % denom == 0 then return q else return q + 1
  else
    if q * denom == a * b then return q else return q + 1

/-- Contracts that `units` of a side stand for, rounded up (Core `Settle.contractsOf`; 0 on a side without units). -/
@[inline] def effQtyCeil (units contracts sideUnits : UInt64) : SolanaM UInt64 := do
  if sideUnits == 0 then return 0
  else if contracts >= sideUnits then return units
  else mulDiv64Ceil units contracts sideUnits

/-- Contracts that a position of `units` can trade away, rounded down (Core `TradeFill.worth`; 0 on a side without units). -/
@[inline] def worth (units contracts sideUnits : UInt64) : SolanaM UInt64 := do
  if sideUnits == 0 then return 0
  else if contracts >= sideUnits then return units
  else mulDiv64 units contracts sideUnits

/-- The extra margin on a side that was cut (Core `Settle.marginFor`). -/
@[inline] def adlDustMargin (eff contracts sideUnits : UInt64) : UInt64 :=
  if sideUnits == 0 || contracts >= sideUnits || eff == 0 then 0
  else (eff - 1) / 2_000_000 + 1

end Companions.OldKernels
