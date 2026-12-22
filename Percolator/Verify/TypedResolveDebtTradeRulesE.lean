import Percolator.Verify.TypedResolveDebtTradeRulesE0
import Percolator.Verify.TypedResolveDebtTradeRulesD
/-! Main module `TypedResolveDebtTradeRulesE` (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtTradeRulesE
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs TypedTradeWire3 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open TypedPoolBucketTradeRules TypedOiLeRawBase TypedOiLeRawTradeRules
open TypedResolveFrontedDebt TypedPnlSolvent
open TypedResolveDebtBase TypedResolveDebtKernelsA TypedResolveDebtKernels
open TypedResolveDebtLegOps TypedResolveDebtLegKernels TypedResolveDebtDmp
open TypedResolveDebtRawDeltaA TypedResolveDebtRawDelta
open TypedResolveDebtTradeRules TypedResolveDebtTradeRulesB
open TypedResolveDebtTradeRulesC TypedResolveDebtTradeRulesD
open Percolator.Verify.TypedResolveDebtTradeRulesE0
export Percolator.Verify.TypedResolveDebtTradeRulesE0 (bilat_commit_debt)
theorem mktWrite6_debt {d m pL pS : Ptr} {oiL oiS rL rS adlL adlS : UInt64} {α : Type}
    {k : SolanaM α} {r : α} {s t : SvmState} (qf : QuadFrame d m pL pS)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
      Market.set_oiLong m oiL
      Market.set_oiShort m oiS
      Market.set_rawBasisLong m rL
      Market.set_rawBasisShort m rS
      Market.set_adlLong m adlL
      Market.set_adlShort m adlS
      k) s = .ok r t) :
    ∃ u, k u = .ok r t ∧ u.stackSp = s.stackSp ∧
      Market.read u m = { Market.read s m with
        oiLong := oiL, oiShort := oiS, rawBasisLong := rL,
        rawBasisShort := rS, adlLong := adlL, adlShort := adlS } ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read u (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read u (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) := by
  have vd := qf.pfL.vd
  have vm := qf.pfL.vm
  have dm := qf.pfL.dm
  svm_symexec h 6
  have fr : SymExec.SymFrame (inSpan m Market.size) s s₆ := by svm_frame_close
  have mem := fr.to_memStackOr hHi
  exact ⟨s₆, h, UInt64.toNat_inj.mp (Nat.le_antisymm hstack.2 hstack.1), by svm_struct_update,
    legs_eq_of_memStackOr_avoid qf.pfL mem fun x hm hp => not_inSpan_of_spansDisjoint qf.pfL.mp hp hm,
    legs_eq_of_memStackOr_avoid qf.pfS mem fun x hm hp => not_inSpan_of_spansDisjoint qf.pfS.mp hp hm⟩

private theorem bilat_prefix {m pL pS slotL slotS qty redL redS cur : UInt64} {req : Bool} {s t : SvmState}
    (room : StackRoom s 32) (h : bilateralReduceCore m pL pS slotL slotS qty redL redS cur req s = .ok () t) :
    ∃ u adlL' adlS' redL' redS',
      SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 32 ∧
      (s.readU64 (m + Market.rawBasisLongOff) ≥ redL' ∧ s.readU64 (m + Market.rawBasisShortOff) ≥ redS') ∧
      (s.readU64 (legPtrAt pL slotL + Leg.rawBasisOff) ≥ redL' ∧
        s.readU64 (legPtrAt pS slotS + Leg.rawBasisOff) ≥ redS') ∧
      (s.readU64 (m + Market.oiLongOff) - qty ≤ s.readU64 (m + Market.rawBasisLongOff) - redL' ∧
        s.readU64 (m + Market.oiShortOff) - qty ≤ s.readU64 (m + Market.rawBasisShortOff) - redS') ∧
      TypedKernelInvPfl.reductionTail m pL pS slotL slotS redL' redS' cur
        (s.readU64 (m + Market.oiLongOff) - qty) (s.readU64 (m + Market.oiShortOff) - qty)
        (s.readU64 (m + Market.rawBasisLongOff) - redL') (s.readU64 (m + Market.rawBasisShortOff) - redS')
        adlL' adlS' u = .ok () t := by
  obtain ⟨u, oiL, oiS, rL, rS, adlL, adlS, x', y', fr, -, -, tail, facts⟩ :=
    TypedKernelInvPfl.reduction_prefix room h
  obtain ⟨rfl, rfl, rfl, rfl, hL, hS, -, -, hlL, hlS, hmL, hmS⟩ := facts
  exact ⟨u, adlL, adlS, x', y', fr.toSymFrame, fr.stack, ⟨hmL, hmS⟩, ⟨hlL, hlS⟩, ⟨hL, hS⟩, tail⟩

theorem bilat_debt_step {pid : Pubkey} {c : AccountDb} {mk : Pubkey} {d m pL pS : Ptr}
    {slotL slotS qty redL redS cur : UInt64} {req : Bool} {s t : SvmState}
    (qf : QuadFrame d m pL pS) (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8) (room : StackRoom s 112)
    (hActL : (Leg.read s (legPtrAt pL slotL)).active ≠ 0)
    (hMkL : (Leg.read s (legPtrAt pL slotL)).market = mk)
    (hSideL : (Leg.read s (legPtrAt pL slotL)).side = SIDE_LONG)
    (hSetL : (Leg.read s (legPtrAt pL slotL)).entryK =
      Percolator.Core.Kernels.Specs.kSideOf (Market.read s m) SIDE_LONG)
    (hActS : (Leg.read s (legPtrAt pS slotS)).active ≠ 0)
    (hMkS : (Leg.read s (legPtrAt pS slotS)).market = mk)
    (hSideS : (Leg.read s (legPtrAt pS slotS)).side = SIDE_SHORT)
    (hSetS : (Leg.read s (legPtrAt pS slotS)).entryK =
      Percolator.Core.Kernels.Specs.kSideOf (Market.read s m) SIDE_SHORT)
    (hNotRes : (Market.read s m).status ≠ STATUS_RESOLVED)
    (h : bilateralReduceCore m pL pS slotL slotS qty redL redS cur req s = .ok () t) :
    StackStep s t 112 ∧ TradeDebtStep pid c mk m pL pS s t := by
  have hHi := room.2
  obtain ⟨u, adlL', adlS', redL', redS', fr0, st0, hGeM, hGeLeg, hOiLe, tail⟩ :=
    bilat_prefix ⟨by
      have := room.1
      omega, hHi⟩ h
  have step0 : TradeDebtStep pid c mk m pL pS s u := stack_debt_step qf hHi fr0
  have mem0 := fr0.to_memStackOr hHi
  have hM0 : Market.read u m = Market.read s m := mkt_eq_of_memStackOr_avoid qf.pfL mem0 fun _ hf => hf.elim
  have hL0 := legs_eq_of_memStackOr_avoid qf.pfL mem0 fun _ hf => hf.elim
  have hS0 := legs_eq_of_memStackOr_avoid qf.pfS mem0 fun _ hf => hf.elim
  have hSpF0 : u.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans fr0.spLe hHi
  unfold TypedKernelInvPfl.reductionTail at tail
  obtain ⟨s1, tail, hSp1, hM1, hL01, hS01⟩ := mktWrite6_debt qf hSpF0 tail
  obtain ⟨_, s2, hDbL, hDbS⟩ := (bind_ok_iff ..).mp tail
  have hRoomU : StackRoom u 80 := ⟨by
      have := room.1
      have := st0.1
      omega,
    hSpF0⟩
  have hB := bilat_commit_debt (pid := pid) (c := c) (mk := mk) qf hiL hiS hRoomU
    (by
      rw [hM0]
      rfl)
    (by
      rw [hM0]
      rfl)
    (by
      rw [hM0]
      have hGe := UInt64.le_iff_toNat_le.mp hGeM.1
      rw [u64_sub_toNat_noWrap hGe]
      change (s.readU64 (m + Market.rawBasisLongOff)).toNat - redL'.toNat + redL'.toNat =
        (s.readU64 (m + Market.rawBasisLongOff)).toNat
      omega)
    (by
      rw [hM0]
      have hGe := UInt64.le_iff_toNat_le.mp hGeM.2
      rw [u64_sub_toNat_noWrap hGe]
      change (s.readU64 (m + Market.rawBasisShortOff)).toNat - redS'.toNat + redS'.toNat =
        (s.readU64 (m + Market.rawBasisShortOff)).toNat
      omega)
    (UInt64.le_iff_toNat_le.mp hOiLe.1) (UInt64.le_iff_toNat_le.mp hOiLe.2)
    (by
      rw [hL0 slotL hiL]
      exact UInt64.le_iff_toNat_le.mp hGeLeg.1)
    (by
      rw [hS0 slotS hiS]
      exact UInt64.le_iff_toNat_le.mp hGeLeg.2)
    (hL0 slotL hiL ▸ hActL) (hL0 slotL hiL ▸ hMkL) (hL0 slotL hiL ▸ hSideL)
    (by
      rw [hL0 slotL hiL, hM0]
      exact hSetL)
    (hS0 slotS hiS ▸ hActS) (hS0 slotS hiS ▸ hMkS) (hS0 slotS hiS ▸ hSideS)
    (by
      rw [hS0 slotS hiS, hM0]
      exact hSetS)
    (hM0 ▸ hNotRes) hM1 hSp1 hL01 hS01 hDbL hDbS
  exact ⟨KernelSpecs.stackStep_mono (st0.trans hB.1) (by omega), step0.trans hB.2⟩

#print axioms bilat_debt_step

end Percolator.Verify.TypedResolveDebtTradeRulesE

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtTradeRulesE."
