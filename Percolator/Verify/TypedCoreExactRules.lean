import Percolator.Verify.TypedLiqMode1
import Percolator.Verify.TypedTradeWire3
import LeanSVM.Verify.StructUpdateAuto
import LeanSVM.Verify.Hygiene
/-!
# Exact rules for the compiled Core handlers

The specifications cover side-pay rounding, market creation, oracle updates, liquidation fees and ADL,
and the argument and price checks on ordinary and matcher trades. Each rule starts from a successful
handler execution or identifies the compiled error path.
-/
open Lean Meta Elab Tactic
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.SymExec
open Percolator Percolator.Core.SimpleOps Percolator.TypedAccounts
namespace Percolator.Verify.TypedCoreExactRules
open SvmPeel (PureOp)
open TypedTradeWire3 (kernelClock_iff)
open MathAuto (checkedMul64_lift mulDiv64_lift)
open WireAuto.CpiBufAuto
set_option hygiene false in
local macro "peel " h:ident " with " v:rcasesPat st:rcasesPat run:rcasesPat : tactic =>
  `(tactic| obtain ⟨$v, $st, $run, $h⟩ := (bind_ok_iff ..).mp $h)
/-! ## Section F-11: exact `applySidePay` -/
/-- Exact winner credit in k-units for `deltaK` (K units): `⌊oiW·deltaK / rW⌋` unless `rW = 0 ∨ rW ≤ oiW`. -/
def gainK (oiW rW dK : Nat) : Nat := if rW = 0 ∨ rW ≤ oiW then dK else oiW * dK / rW
/-- Exact loser debit in k-units for `deltaK`: `⌈oiL·deltaK / rL⌉` unless `rL = 0`. -/
def lossK (oiL rL dK : Nat) : Nat := if rL = 0 then dK else (oiL * dK + rL - 1) / rL
private theorem ca_keep {m : Ptr} {s t : SvmState} (hv : SpanValid m Market.size)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (fr : SymFrame (fun _ => False) s t) :
    Market.read t m = Market.read s m := Market.read_eq_of_memStackOr hv (fr.to_memStackOr hi) fun _ _ => id
private theorem sidePayAmount (winner : Bool) {m oi raw dk result : UInt64} {s t : SvmState}
    (hv : SpanValid m Market.size) (hLo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (if winner then winnerGainK oi raw dk else if raw == 0 then pure dk else mulDiv64Ceil oi dk raw)
      s = .ok result t) : Market.read t m = Market.read s m ∧ t.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    s.stackSp.toNat ≤ t.stackSp.toNat + 8 ∧
    result.toNat = (if winner then gainK else lossK) oi.toNat raw.toNat dk.toNat := by
  cases winner
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, winnerGainK] at h ⊢
    svm_symexec +split h
    all_goals
      subst hret
      simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, UInt64.toNat_zero] at hc
      first
      | subst hpost
        exact ⟨rfl, hHi, by omega, ite_eq_left hc |>.symm⟩
      | unfold MathSpecs.StackStep at hstack
        exact ⟨by svm_frame_close, by omega, by omega, hmulDiv_2.trans (ite_eq_right hc).symm⟩
section SidePay
variable (mData delta : UInt64) (s s' : SvmState) (hv : SpanValid mData Market.size)
    (hLo : 24 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hZ : delta ≠ 0)
include hv hLo hHi hZ
set_option hygiene false in
local macro "SidePayFacts " kw:ident kl:ident ow:ident ol:ident rw:ident rl:ident restored:term : term =>
  `(let pre := Market.read s mData
    let post := Market.read s' mData
    let dK := delta.toNat
    dK < 2 ^ 64 ∧ (post.$kw).toNat = (pre.$kw).toNat + gainK (pre.$ow).toNat (pre.$rw).toNat dK ∧
    (pre.$kw).toNat + gainK (pre.$ow).toNat (pre.$rw).toNat dK < 2 ^ 64 ∧
    (post.$kl).toNat = (pre.$kl).toNat - lossK (pre.$ol).toNat (pre.$rl).toNat dK ∧
    lossK (pre.$ol).toNat (pre.$rl).toNat dK ≤ (pre.$kl).toNat ∧
    $restored = pre ∧
    s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 16)
set_option quotPrecheck false in
set_option hygiene false in
local notation "LongSidePay" => SidePayFacts kLong kShort oiLong oiShort rawBasisLong rawBasisShort
  ({ post with kLong := pre.kLong, kShort := pre.kShort })
set_option quotPrecheck false in
set_option hygiene false in
local notation "ShortSidePay" => SidePayFacts kShort kLong oiShort oiLong rawBasisShort rawBasisLong
  ({ post with kShort := pre.kShort, kLong := pre.kLong })
private theorem sidePayExact (winLong : Bool) (h : applySidePay mData winLong delta s = .ok () s') :
    if winLong then LongSidePay else ShortSidePay := by
  cases winLong
  all_goals
    unfold applySidePay at h
    simp only [show (delta == 0) = false by simpa using hZ, Bool.false_eq_true, ↓reduceIte] at h
    svm_peel_body h
    peel h with gain s1 hGain
    have ⟨hR1, hHi1, hBack1, hGv⟩ := sidePayAmount true hv (by omega) hHi hGain
    peel h with _ s2 hAdd
    obtain ⟨hA2, -, -, hAddLt, -⟩ := by
      first
      | exact Market.read_after_add_kLong mData gain _ s1 s2 hv hAdd
      | exact Market.read_after_add_kShort mData gain _ s1 s2 hv hAdd
    have hSp2 := congrArg UInt64.toNat (Percolator.Core.Kernels.Specs.kAddU64AtErr_sp hAdd)
    rw [hR1] at hA2 hAddLt
    obtain ⟨loss, s3, hLossRun, h⟩ := KernelSpecs.do_if_val_jp_ok h
    obtain ⟨hR3, hHi3, hBk3, hLv⟩ := sidePayAmount false hv (by omega) (by omega) hLossRun
    obtain ⟨_, s4, hSub, hRet⟩ := (bind_ok_iff ..).mp h
    obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp hRet
    obtain ⟨hSubEq, -, -, hSubLe, -⟩ := by
      first
      | exact Market.read_after_sub_kShort mData loss _ _ s3 s' hv hSub
      | exact Market.read_after_sub_kLong mData loss _ _ s3 s' hv hSub
    have hSp' := congrArg UInt64.toNat (Percolator.Core.Kernels.Specs.kSubU64At_sp hSub)
    rw [hR3, hA2] at hSubEq hSubLe
    simp only at hSubEq hSubLe
    simp only [Bool.false_eq_true, ↓reduceIte] at hGv hLv
    refine ⟨UInt64.toNat_lt _, ?_, ?_, ?_, ?_, ?_, by omega, by omega⟩
    · simp only [hSubEq, MathAuto.toNat_add_eq hAddLt, hGv]
    · rwa [← hGv]
    · simp only [hSubEq, MathAuto.toNat_sub_eq hSubLe, hLv]
    · rwa [← hLv]
    · rw [hSubEq]
/-- Exact effect of `applySidePay` when the long side wins. -/
theorem applySidePay_long_exact (h : applySidePay mData true delta s = .ok () s') : LongSidePay :=
  sidePayExact mData delta s s' hv hLo hHi hZ true h
/-- Exact effect of `applySidePay` when the short side wins. -/
theorem applySidePay_short_exact (h : applySidePay mData false delta s = .ok () s') : ShortSidePay :=
  sidePayExact mData delta s s' hv hLo hHi hZ false h
end SidePay
private theorem roundtrip {k kC kD oi raw oiC rawC : UInt64} {d : Nat}
    (hC : kC.toNat = k.toNat + gainK oi.toNat raw.toNat d)
    (hD : kD.toNat = kC.toNat - lossK oiC.toNat rawC.toNat d)
    (hO : oiC = oi) (hR : rawC = raw) (hOi : oi = raw) (hr : 0 < raw.toNat) : kD = k := by
  subst oiC rawC oi
  simp only [gainK, Nat.le_refl, or_true, ↓reduceIte] at hC
  rw [lossK, ite_eq_right (Nat.ne_of_gt hr), Nat.mul_comm raw.toNat d,
    ← MathAuto.ceilDiv_eq, MathAuto.ceilDiv_mul_self d _ hr] at hD
  exact UInt64.toNat_inj.mp (by omega)
local notation "RoundingBounds(" oi "," r "," d "," k "," kC "," kD ")" =>
  oi * d ≤ (k - kD) * r ∧ (k - kD) * r < oi * d + r ∧ kD ≤ k ∧ (kC - k) * r ≤ oi * d ∧ k ≤ kC
private theorem sidePay_reduced (oi r d k kC kD : Nat) (hpos : 0 < oi) (hred : oi ≤ r)
    (hKC : kC = k + gainK oi r d) (hKD : kD = k - lossK oi r d) (hLe : lossK oi r d ≤ k) :
    RoundingBounds(oi, r, d, k, kC, kD) := by
  have hL : lossK oi r d = (oi * d + r - 1) / r := ite_eq_right (by omega)
  have hG : gainK oi r d * r ≤ oi * d := by
    unfold gainK
    split
    · exact Nat.le_of_eq (by rw [show oi = r by omega, Nat.mul_comm])
    · exact Nat.div_mul_le_self _ _
  have e1 : k - kD = lossK oi r d := by omega
  have e2 : kC - k = gainK oi r d := by omega
  rw [e1, e2, hL] at *
  exact ⟨MathAuto.le_ceilDiv_mul _ r (by omega), MathAuto.ceilDiv_mul_lt _ r (by omega), by omega, hG, by omega⟩
/-- **F-11 (unreduced round trip, long side).** On a long side with `oiLong = rawBasisLong > 0`, a long
credit of `Δ` followed by a long debit of `Δ` (two compiled `applySidePay` executions) restores
`kLong` exactly. -/
theorem compiled_applySidePay_unreduced_roundtrip (mData delta : UInt64) (s s1 s2 : SvmState)
    (hv : SpanValid mData Market.size) (hLo : 40 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hZ : delta ≠ 0)
    (hOi : (Market.read s mData).oiLong = (Market.read s mData).rawBasisLong)
    (hPos : 0 < (Market.read s mData).rawBasisLong.toNat) (hCredit : applySidePay mData true delta s = .ok () s1)
    (hDebit : applySidePay mData false delta s1 = .ok () s2) :
    (Market.read s2 mData).kLong = (Market.read s mData).kLong := by
  obtain ⟨_, credit, _, _, _, frame, room, back⟩ :=
    applySidePay_long_exact mData delta s s1 hv (by omega) hHi hZ hCredit
  obtain ⟨_, _, _, debit, _⟩ := applySidePay_short_exact mData delta s1 s2 hv (by omega) room hZ hDebit
  exact roundtrip credit debit (congrArg Market.oiLong frame :) (congrArg Market.rawBasisLong frame :) hOi hPos
/-- **F-11 (reduced-side bounds, long side).** On a long side with `0 < oiLong ≤ rawBasisLong`, a long debit
of `Δ` charges `c` k-units with `oi·ΔK ≤ c·raw < oi·ΔK + raw` (at least the exact economic delta
`oi·ΔK/raw`, at most one extra k-unit), and a long credit pays `g` k-units with `g·raw ≤ oi·ΔK`
(never more than the exact economic delta). -/
theorem compiled_applySidePay_reduced_bound (mData delta : UInt64) (s sC sD : SvmState)
    (hv : SpanValid mData Market.size) (hLo : 24 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hZ : delta ≠ 0) (hOiPos : 0 < (Market.read s mData).oiLong.toNat)
    (hRed : (Market.read s mData).oiLong.toNat ≤ (Market.read s mData).rawBasisLong.toNat)
    (hCredit : applySidePay mData true delta s = .ok () sC) (hDebit : applySidePay mData false delta s = .ok () sD) :
    RoundingBounds((Market.read s mData).oiLong.toNat, (Market.read s mData).rawBasisLong.toNat,
      delta.toNat, (Market.read s mData).kLong.toNat,
      (Market.read sC mData).kLong.toNat, (Market.read sD mData).kLong.toNat) := by
  obtain ⟨-, hKC, -, -, -, -, -, -⟩ := applySidePay_long_exact mData delta s sC hv hLo hHi hZ hCredit
  obtain ⟨-, -, -, hKD, hLeD, -, -, -⟩ := applySidePay_short_exact mData delta s sD hv hLo hHi hZ hDebit
  exact sidePay_reduced _ _ _ _ _ _ hOiPos hRed hKC hKD hLeD
/-- **F-11 (unreduced round trip, short side).** On a short side with `oiShort = rawBasisShort > 0`, a long
credit of `Δ` followed by a short debit of `Δ` (two compiled `applySidePay` executions) restores
`kShort` exactly. -/
theorem compiled_applySidePay_unreduced_roundtrip_short (mData delta : UInt64) (s s1 s2 : SvmState)
    (hv : SpanValid mData Market.size) (hLo : 40 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hZ : delta ≠ 0)
    (hOi : (Market.read s mData).oiShort = (Market.read s mData).rawBasisShort)
    (hPos : 0 < (Market.read s mData).rawBasisShort.toNat) (hCredit : applySidePay mData false delta s = .ok () s1)
    (hDebit : applySidePay mData true delta s1 = .ok () s2) :
    (Market.read s2 mData).kShort = (Market.read s mData).kShort := by
  obtain ⟨_, credit, _, _, _, frame, room, back⟩ :=
    applySidePay_short_exact mData delta s s1 hv (by omega) hHi hZ hCredit
  obtain ⟨_, _, _, debit, _⟩ := applySidePay_long_exact mData delta s1 s2 hv (by omega) room hZ hDebit
  exact roundtrip credit debit (congrArg Market.oiShort frame :) (congrArg Market.rawBasisShort frame :) hOi hPos
/-- **F-11 (reduced-side bounds, short side).** On a short side with `0 < oiShort ≤ rawBasisShort`, a short debit
of `Δ` charges `c` k-units with `oi·ΔK ≤ c·raw < oi·ΔK + raw` (at least the exact economic delta
`oi·ΔK/raw`, at most one extra k-unit), and a short credit pays `g` k-units with `g·raw ≤ oi·ΔK`
(never more than the exact economic delta). -/
theorem compiled_applySidePay_reduced_bound_short (mData delta : UInt64) (s sC sD : SvmState)
    (hv : SpanValid mData Market.size) (hLo : 24 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hZ : delta ≠ 0) (hOiPos : 0 < (Market.read s mData).oiShort.toNat)
    (hRed : (Market.read s mData).oiShort.toNat ≤ (Market.read s mData).rawBasisShort.toNat)
    (hCredit : applySidePay mData false delta s = .ok () sC) (hDebit : applySidePay mData true delta s = .ok () sD) :
    RoundingBounds((Market.read s mData).oiShort.toNat, (Market.read s mData).rawBasisShort.toNat,
      delta.toNat, (Market.read s mData).kShort.toNat,
      (Market.read sC mData).kShort.toNat, (Market.read sD mData).kShort.toNat) := by
  obtain ⟨-, hKC, -, -, -, -, -, -⟩ := applySidePay_short_exact mData delta s sC hv hLo hHi hZ hCredit
  obtain ⟨-, -, -, hKD, hLeD, -, -, -⟩ := applySidePay_long_exact mData delta s sD hv hLo hHi hZ hDebit
  exact sidePay_reduced _ _ _ _ _ _ hOiPos hRed hKC hKD hLeD
/-! ## Section F-09a: `handleCreateMarket` birth rules -/
/-- `k5MoveBps = 5·m + ⌈12·m² / 10⁴⌉`, exactly as `handleCreateMarket` computes it. -/
def k5MoveBps (m : Nat) : Nat := 5 * m + (m * m * 12 + 9999) / 10000
/-- `liqAtP5 = f + ⌈f · k5MoveBps m / 10⁴⌉` for `m = maxMoveBps`, `f = liqFeeBps`. -/
def liqAtP5 (m f : Nat) : Nat := f + (f * k5MoveBps m + 9999) / 10000
open Lean in
local elab "simplePrivate% " id:ident : term => pure (mkConst (mkPrivateNameCore `Percolator.Core.SimpleOps
    (`Percolator.Core.SimpleOps ++ id.getId)))
private theorem pubkeyCopy_written {dst src : Ptr} {s t : SvmState}
    (h : pubkeyCopy dst src s = .ok () t) : ∃ k, t = writePubkey s dst k := by
  unfold pubkeyCopy rawLoadU64 rawStoreU64 at h
  simp only [Bind.bind, SolanaM.bind] at h
  cases h
  exact ⟨⟨_, _, _, _⟩, rfl⟩
private theorem birthClock {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (Percolator.Core.Kernels.getClockSlot >>= f) s = .ok r t) :
    ∃ u, MemStackOr s u (fun _ => False) ∧ MathSpecs.StackStep s u 40 ∧ f s.slot u = .ok r t := by
  obtain ⟨value, u, clock, next⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, stack, mem, _⟩ := TypedTradeWire3.getClockSlot_stepB ⟨hLo, hHi⟩ clock
  exact ⟨u, TypedTradeWire3.MemBelowBoundOr.to_memStackOr hHi mem, stack, next⟩
private theorem createMarket_tail {mData ixPtr ixLen fundingCfg : UInt64} {sA s' : SvmState}
    (hv : SpanValid mData Market.size) (h : (do
      if ixLen >= 113 then Market.copy_rewardRecipient mData (ixPtr + 81)
      Market.set_fundingCfg mData fundingCfg
      Market.set_premiumEwma mData PREM_ZERO
      if ixLen >= 155 then Market.copy_insuranceAuth mData (ixPtr + 123)
      if ixLen >= 187 then Market.copy_bufferAuth mData (ixPtr + 155)) sA = .ok () s') :
    ∃ v1 v3 v4, Market.read s' mData = { Market.read sA mData with
          rewardRecipient := v1, fundingCfg := fundingCfg, premiumEwma := PREM_ZERO,
          insuranceAuth := v3, bufferAuth := v4 } := by
  svm_symexec +split h
  all_goals exact ⟨readPubkey s' (mData + Market.rewardRecipientOff), readPubkey s' (mData + Market.insuranceAuthOff),
    readPubkey s' (mData + Market.bufferAuthOff), by svm_field_eq⟩
private theorem k5_toNat (m : UInt64) (hm : m.toNat ≤ 1500) :
    (5 * m + (m * m * 12 + 9999) / 10000).toNat = k5MoveBps m.toNat := by
  have hmm : m.toNat * m.toNat ≤ 2250000 := Nat.mul_le_mul hm hm
  simp only [k5MoveBps]
  svm_u64_arith
private theorem liq_toNat (m f : UInt64) (hm : m.toNat ≤ 1500) (hf : f.toNat ≤ 10000) :
    (f + (f * (5 * m + (m * m * 12 + 9999) / 10000) + 9999) / 10000).toNat = liqAtP5 m.toNat f.toNat := by
  have hkb : k5MoveBps m.toNat ≤ 10200 := by
    have := Nat.mul_le_mul hm hm
    unfold k5MoveBps
    omega
  have hfk := Nat.mul_le_mul hf hkb
  rw [liqAtP5, ← k5_toNat m hm] at *
  generalize 5 * m + (m * m * 12 + 9999) / 10000 = k at *
  svm_u64_arith
private theorem tradeSplit {c : Prop} [Decidable c] {a : SolanaM Unit} {b : SolanaM Bool}
    {cc : Bool → SolanaM Unit} {β : Type} {jp : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (ha : PureM a) (hb : PureM b) (hcc : ∀ z, PureM (cc z))
    (h : (if c then (a >>= fun _ => b >>= fun z => cc z >>= fun r => jp r) else jp ()) s = .ok r s') :
    (c → a s = .ok () s ∧ ∃ z, b s = .ok z s ∧ cc z s = .ok () s) ∧ jp () s = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨ha', h⟩ := bind_pureM_unit_ok ha h
    obtain ⟨z, hz, h⟩ := bind_pureM_ok hb h
    obtain ⟨hcz, h⟩ := bind_pureM_unit_ok (hcc z) h
    exact ⟨fun _ => ⟨ha', z, hz, hcz⟩, h⟩
  · simp only [hc, ↓reduceIte] at h
    exact ⟨fun h' => absurd h' hc, h⟩
/-- Every birth-checked parameter written to a freshly created market (`Op 2`). All value links are
to the instruction bytes (`ix.ptr + off`) read in the pre-execution state `s`. -/
def BirthRules (s : SvmState) (ix : LeanSVM.ByteSlice) (m : Market) : Prop := m.markPrice = s.readU64 (ix.ptr + 1) ∧
  m.imBps = s.readU64 (ix.ptr + 9) ∧ m.mmBps = s.readU64 (ix.ptr + 17) ∧
  m.liqFeeBps = s.readU64 (ix.ptr + 25) ∧ m.tradeFeeBps = s.readU64 (ix.ptr + 33) ∧
  m.maxMoveBps = s.readU64 (ix.ptr + 41) ∧ m.maxOi = s.readU64 (ix.ptr + 49) ∧
  m.maxStaleness = s.readU64 (ix.ptr + 65) ∧ m.minMm = s.readU64 (ix.ptr + 73) ∧
  m.maxFrontBps = (if ix.len ≥ 123 then s.readU16 (ix.ptr + 121) else 0) ∧
  m.fundingCfg = (if ix.len ≥ 121 then s.readU64 (ix.ptr + 113) else 0) ∧
  0 < m.minMm.toNat ∧ m.maxFrontBps.toNat ≤ BPS_DEN.toNat ∧
  0 < m.markPrice.toNat ∧ m.markPrice.toNat ≤ MAX_PRICE.toNat ∧
  1 ≤ m.maxStaleness.toNat ∧ m.maxStaleness.toNat ≤ MAX_STALENESS.toNat ∧
  0 < m.mmBps.toNat ∧ m.mmBps.toNat < m.imBps.toNat ∧ m.imBps.toNat ≤ BPS_DEN.toNat ∧
  m.liqFeeBps.toNat ≤ m.mmBps.toNat ∧ m.maxMoveBps.toNat ≤ 1500 ∧
  k5MoveBps m.maxMoveBps.toNat + liqAtP5 m.maxMoveBps.toNat m.liqFeeBps.toNat ≤ m.mmBps.toNat ∧
  m.mmBps.toNat + m.maxMoveBps.toNat ≤ m.imBps.toNat ∧
  m.tradeFeeBps.toNat ≤ 1000 ∧ (0 < m.tradeFeeBps.toNat → 113 ≤ ix.len.toNat) ∧
  0 < m.maxOi.toNat ∧ m.maxOi.toNat ≤ MAX_OI.toNat ∧ m.magic = MAGIC_MARKET ∧ m.status = STATUS_ACTIVE ∧
  m.adlLong = ADL_ONE ∧ m.adlShort = ADL_ONE ∧ m.kLong = K_ZERO ∧ m.kShort = K_ZERO ∧
  m.oiLong = 0 ∧ m.oiShort = 0 ∧ m.rawBasisLong = 0 ∧ m.rawBasisShort = 0 ∧
  m.totalPosPnl = 0 ∧ m.insurance = 0 ∧ m.insFronted = 0 ∧ m.buffer = 0 ∧ m.premiumEwma = PREM_ZERO
/-- **F-09 (birth rules).** A successful compiled `handleCreateMarket` writes a market whose every
risk parameter equals its instruction bytes and satisfies every birth check, starting at
`ADL_ONE`/`STATUS_ACTIVE` with zero OI, raw basis, PnL, insurance, fronted and buffer. -/
theorem handleCreateMarket_birth_rules (input : Ptr) (s s' : SvmState)
    (hLo : 400 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCreateMarket input s = .ok () s') :
    ∃ (dex mkt mint oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Lifecycle.CreateMarketAccs.unpack input s = .ok (dex, mkt, mint, oracleAuth, ix, progId) s ∧
      (SpanValid (AccountView.dataPtr mkt) Market.size →
        BirthRules s ix (Market.read s' (AccountView.dataPtr mkt))) := by
  unfold handleCreateMarket at h
  obtain ⟨⟨dex, mkt, mint, oracleAuth, ix, progId⟩, hU, h⟩ :=
    bind_pureM_ok (PureM.bind (PeelFrameAuto.instUnpack4 input _).pureM fun _ => PureM.pure _) h
  refine ⟨dex, mkt, mint, oracleAuth, ix, progId, hU, fun hv => ?_⟩
  svm_symexec h using [simplePrivate% checkFreshAccount]
  iterate 2 replace h := TypedTradeAndLiqSpecs.conditionalRead h rfl rfl
  svm_symexec h
  obtain ⟨hTr, h⟩ := tradeSplit (PureM.require _ _) (PeelFrameAuto.pureM_pubkeyIsZero _) (fun z => PureM.require _ _) h
  svm_symexec h
  obtain ⟨_, h⟩ := bind_pureM_unit_ok (PureM.ite _ (fun _ => PureM.require _ _) fun _ => PureM.pure _) h
  svm_symexec h using [zeroWordsRun, birthClock]
  obtain ⟨v1, v3, v4, tailRead⟩ := createMarket_tail hv h
  obtain ⟨dk, _⟩ := pubkeyCopy_written hcopy
  obtain ⟨ok, _⟩ := pubkeyCopy_written hcopy_1
  have readMarket := (show Market.read s₂₄ mkt.dataPtr = _ from by svm_struct_update)
  rw [tailRead, readMarket]
  have hB10000 : BPS_DEN.toNat = 10000 := rfl
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt16.toNat_toUInt64, UInt64.reduceToNat, hB10000]
    at hreq_1 hreq_2 hreq_3 hreq_4 hreq_5 hreq_6 hreq_7 hreq_8
  have hk5 := k5_toNat (s.readU64 (ix.ptr + 41)) (by omega)
  have hlq := liq_toNat (s.readU64 (ix.ptr + 41)) (s.readU64 (ix.ptr + 25)) (by omega) (by omega)
  rw [MathAuto.toNat_add_eq hadd, MathAuto.toNat_add_eq hadd_1, hk5, hlq] at hreq_7
  have hTrade : 0 < (s.readU64 (ix.ptr + 33)).toNat → 113 ≤ ix.len.toNat := fun hpos => by
    simpa [UInt64.le_iff_toNat_le] using (require_ok_iff ..).mp (hTr (UInt64.lt_iff_toNat_lt.mpr hpos)).1
  dsimp only [BirthRules]
  and_intros
  all_goals first | rfl | assumption | omega
/-! ## Section F-09b: `handleUpdateOracle` funding, snap and `k` direction -/
/-- The compiled `(netLong, netDelta)` of `handleUpdateOracle` (price move combined with funding), in K units. -/
def oracleNet (newPrice oldPrice diffK : UInt64) (fundSign : UInt8) (fundK : UInt64) : Bool × UInt64 :=
  if newPrice > oldPrice then
    if fundK == 0 then (true, diffK)
    else if fundSign != 0 then (true, diffK + fundK)
    else if diffK >= fundK then (true, diffK - fundK)
    else (false, fundK - diffK)
  else if oldPrice > newPrice then
    if fundK == 0 then (false, diffK)
    else if fundSign == 0 then (false, diffK + fundK)
    else if diffK >= fundK then (false, diffK - fundK)
    else (true, fundK - diffK)
  else
    (fundSign != 0, fundK)
/-- Exact `kLong`/`kShort` effect of the single combined `applySidePay` call of `handleUpdateOracle`:
nothing moves when `netDelta = 0` and otherwise the net winner side gains `gainK` and the loser side
is debited `lossK`. -/
def KUpdate (pre : Market) (netLong : Bool) (netDelta kL kS : UInt64) : Prop :=
  (netDelta = 0 → kL = pre.kLong ∧ kS = pre.kShort) ∧ (netDelta ≠ 0 → netLong = true → kL.toNat = pre.kLong.toNat +
        gainK pre.oiLong.toNat pre.rawBasisLong.toNat netDelta.toNat ∧
      kS.toNat = pre.kShort.toNat - lossK pre.oiShort.toNat pre.rawBasisShort.toNat netDelta.toNat ∧
      lossK pre.oiShort.toNat pre.rawBasisShort.toNat netDelta.toNat ≤ pre.kShort.toNat) ∧
  (netDelta ≠ 0 → netLong = false → kS.toNat = pre.kShort.toNat +
        gainK pre.oiShort.toNat pre.rawBasisShort.toNat netDelta.toNat ∧
      kL.toNat = pre.kLong.toNat - lossK pre.oiLong.toNat pre.rawBasisLong.toNat netDelta.toNat ∧
      lossK pre.oiLong.toNat pre.rawBasisLong.toNat netDelta.toNat ≤ pre.kLong.toNat)
private def orcPrice (mData : Ptr) (newPrice oldPrice diff : UInt64) (fundSign : UInt8)
    (fundE6 curSlot dt : UInt64) (empty : Bool) : SolanaM Unit := do
  let (netLong, netDelta) : Bool × UInt64 := oracleNet newPrice oldPrice diff fundSign fundE6
  if netDelta > 0 then
    applySidePay mData netLong netDelta
  let cfg ← Market.get_fundingCfg mData
  let prem ← Market.get_premiumEwma mData
  Market.set_premiumEwma mData (oraclePremium empty cfg dt prem)
  Market.set_markPrice mData newPrice
  Market.set_lastOracleSlot mData curSlot
private def orcJoin (mData : Ptr) (newPrice oldPrice diff : UInt64) (fundSign : UInt8)
    (fundE6 oiL oiS curSlot dt : UInt64) (empty : Bool) : SolanaM Unit := do
  let maxOiCur := if oiL > oiS then oiL else oiS
  if maxOiCur > 0 then
    let curNot ← mulDiv64Ceil maxOiCur newPrice POS_SCALE
    SolanaM.require (decide (curNot ≤ MAX_MKT_NOTIONAL)) PErr.oiLimitExceeded
  orcPrice mData newPrice oldPrice diff fundSign fundE6 curSlot dt empty
private def OraclePriceUpdate (pre post : Market) (newPrice slot dt : UInt64)
    (empty : Bool) (net : Bool × UInt64) : Prop :=
  ∃ kL kS, post = { pre with
      kLong := kL, kShort := kS, markPrice := newPrice, lastOracleSlot := slot
      premiumEwma := oraclePremium empty pre.fundingCfg dt pre.premiumEwma } ∧
    KUpdate pre net.1 net.2 kL kS

private theorem ca_price (mData newPrice oldPrice diff : UInt64) (fundSign : UInt8) (fundE6 curSlot dt : UInt64)
    (empty : Bool) (s s' : SvmState) (hv : SpanValid mData Market.size) (hLo : 40 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : orcPrice mData newPrice oldPrice diff fundSign fundE6 curSlot dt empty s = .ok () s') :
    OraclePriceUpdate (Market.read s mData) (Market.read s' mData) newPrice curSlot dt empty
      (oracleNet newPrice oldPrice diff fundSign fundE6) := by
  unfold OraclePriceUpdate orcPrice at *
  generalize oracleNet newPrice oldPrice diff fundSign fundE6 = net at h ⊢
  obtain ⟨netLong, netDelta⟩ := net
  obtain ⟨s1, hSide, h⟩ := KernelSpecs.do_if_jp_ok h
  svm_symexec h
  have hS : Market.read s' mData = { Market.read s1 mData with
      markPrice := newPrice, lastOracleSlot := curSlot
      premiumEwma := oraclePremium empty (Market.read s1 mData).fundingCfg dt (Market.read s1 mData).premiumEwma } := by
    svm_struct_update
  split at hSide
  · rename_i hn
    have hZ : netDelta ≠ 0 := fun hz => by simp [hz] at hn
    have pay := sidePayExact mData netDelta s s1 hv (by omega) hHi hZ netLong hSide
    cases netLong
    all_goals
      obtain ⟨_, hGain, _, hLoss, hLe, hFrame, _, _⟩ := pay
      refine ⟨(Market.read s1 mData).kLong, (Market.read s1 mData).kShort, ?_,
        fun hz => absurd hz hZ, by simp_all, by simp_all⟩
      rw [hS, ← hFrame]
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hSide
    have hz := Percolator.Core.Kernels.Specs.u64_eq_zero_of_not_pos ‹_›
    exact ⟨_, _, hS, fun _ => ⟨rfl, rfl⟩, fun h0 => absurd hz h0, fun h0 => absurd hz h0⟩
private theorem ca_join (mData newPrice oldPrice diff : UInt64) (fundSign : UInt8) (fundE6 oiL oiS curSlot dt : UInt64)
    (empty : Bool) (s s' : SvmState) (hv : SpanValid mData Market.size) (hLo : 48 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : orcJoin mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot dt empty s = .ok () s') :
    OraclePriceUpdate (Market.read s mData) (Market.read s' mData) newPrice curSlot dt empty
      (oracleNet newPrice oldPrice diff fundSign fundE6) := by
  unfold orcJoin at h
  svm_symexec +split h
  · have hR : Market.read s₁ mData = Market.read s mData := by svm_frame_close
    unfold MathSpecs.StackStep at hstack
    rw [← hR]
    exact ca_price _ _ _ _ _ _ _ _ _ _ _ hv (by omega) (by omega) h
  · exact ca_price _ _ _ _ _ _ _ _ _ _ _ hv (by omega) hHi h
/-- Every funding / snap / `k`-direction fact of a successful oracle step (`Op 4`), in terms of the
pre-state market `pre`, the post-state market `post` and the instruction bytes. -/
def OracleRules (s : SvmState) (ix : LeanSVM.ByteSlice) (pre post : Market) : Prop :=
  let price := s.readU64 (ix.ptr + 1)
  let sign := s.readU8 (ix.ptr + 9)
  let funding := s.readU64 (ix.ptr + 10)
  let diff := if price ≥ pre.markPrice then price - pre.markPrice else pre.markPrice - price
  let empty := pre.oiLong = 0 ∧ pre.oiShort = 0 ∧ pre.rawBasisLong = 0 ∧ pre.rawBasisShort = 0
  let net := oracleNet price pre.markPrice (diff * K_SCALE) sign funding
  let premium := oraclePremium
    (pre.oiLong == 0 && pre.oiShort == 0 && pre.rawBasisLong == 0 && pre.rawBasisShort == 0)
    pre.fundingCfg (s.slot - pre.lastOracleSlot) pre.premiumEwma
  let fundingRateCap := pre.markPrice.toNat *
      (((pre.fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 *
        min (s.slot - pre.lastOracleSlot).toNat 720000) /
      FUND_DEN_K.toNat
  pre.lastOracleSlot < s.slot ∧ 0 < price.toNat ∧ price ≤ MAX_PRICE ∧
    post.markPrice = price ∧ post.lastOracleSlot = s.slot ∧
    (empty → sign = 0 ∧ funding = 0) ∧ (pre.fundingCfg = 0 → sign = 0 ∧ funding = 0) ∧
    (diff.toNat * K_SCALE.toNat < 2 ^ 64 ∧ (¬ empty → diff.toNat * K_SCALE.toNat + funding.toNat ≤ pre.markPrice.toNat *
      (if s.slot == pre.lastOracleSlot + 1 ∧ pre.maxMoveBps > 1 then pre.maxMoveBps >>> 1
        else pre.maxMoveBps).toNat / BPS_DEN.toNat * K_SCALE.toNat ∧ (pre.fundingCfg ≠ 0 → sign ≤ 1))) ∧
    (¬ empty ∧ pre.fundingCfg ≠ 0 → funding.toNat ≤ fundingRateCap) ∧
    KUpdate pre net.1 net.2 post.kLong post.kShort ∧
    { post with
      kLong := pre.kLong, kShort := pre.kShort, markPrice := pre.markPrice, lastOracleSlot := pre.lastOracleSlot } =
        { pre with premiumEwma := premium }

private theorem fundingNumerator_toNat (cfg dt : UInt64) (hdt : dt.toNat ≤ 720000) :
    (((cfg >>> 32) &&& 0xFFFF) * 100 * dt).toNat =
      ((cfg >>> 32) &&& 0xFFFF).toNat * 100 * dt.toNat := by
  have hmask : ((cfg >>> 32) &&& 0xFFFF).toNat ≤ 65535 := UInt64.toNat_and .. ▸ Nat.and_le_right
  have hm1 : (((cfg >>> 32) &&& 0xFFFF) * 100).toNat = ((cfg >>> 32) &&& 0xFFFF).toNat * 100 :=
    MathAuto.toNat_mul_eq (by
      rw [show (100 : UInt64).toNat = 100 from rfl]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 100 hmask) (by decide))
  rw [MathAuto.toNat_mul_eq (by
    rw [hm1]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right 100 hmask) hdt) (by decide)), hm1]

private theorem fundingDtCap_toNat (dt : UInt64) :
    (if dt < SLOTS_PER_8H * 10 then dt else SLOTS_PER_8H * 10).toNat = min dt.toNat 720000 := by
  have hc : (SLOTS_PER_8H * 10 : UInt64).toNat = 720000 := rfl
  split
  · next h => exact (Nat.min_eq_left (Nat.le_of_lt (hc ▸ UInt64.lt_iff_toNat_lt.mp h))).symm
  · next h =>
    have : 720000 ≤ dt.toNat := Nat.le_of_not_lt fun hlt => h (UInt64.lt_iff_toNat_lt.mpr (hc ▸ hlt))
    exact hc.symm ▸ (Nat.min_eq_right this).symm

private theorem fundingZero_of_le_if_zero {fund cap : UInt64}
    (h : fund ≤ if 0 < cap then 0 else cap) : fund.toNat = 0 := by
  rw [UInt64.le_iff_toNat_le] at h
  split at h
  · exact Nat.eq_zero_of_le_zero h
  · next hnot =>
    have : ¬ 0 < cap.toNat := fun hlt => hnot (UInt64.lt_iff_toNat_lt.mpr hlt)
    omega

private theorem ite_lt_le_right (a b : UInt64) : (if a < b then a else b) ≤ b := by
  split
  · next h => exact UInt64.le_of_lt h
  · exact UInt64.le_refl _

private theorem oracle_rate_bound {cfg dt maxFundDelta remBudget fund oldPrice : UInt64}
    (hRate : maxFundDelta.toNat = oldPrice.toNat *
      (((cfg >>> 32) &&& 0xFFFF) * 100 * if dt < SLOTS_PER_8H * 10 then dt else SLOTS_PER_8H * 10).toNat /
      FUND_DEN_K.toNat)
    (hLe : fund ≤ if maxFundDelta < remBudget then maxFundDelta else remBudget) :
    fund.toNat ≤ oldPrice.toNat * (((cfg >>> 32) &&& 0xFFFF).toNat * 100 * min dt.toNat 720000) /
      FUND_DEN_K.toNat := by
  have hdt : (if dt < SLOTS_PER_8H * 10 then dt else SLOTS_PER_8H * 10).toNat ≤ 720000 :=
    fundingDtCap_toNat dt ▸ Nat.min_le_right _ _
  have hL : (if maxFundDelta < remBudget then maxFundDelta else remBudget) ≤ maxFundDelta := by
    split
    · exact UInt64.le_refl _
    · next hn => exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt fun h => hn (UInt64.lt_iff_toNat_lt.mpr h))
  have hf := UInt64.le_iff_toNat_le.mp (UInt64.le_trans hLe hL)
  rw [hRate, fundingNumerator_toNat cfg _ hdt, fundingDtCap_toNat] at hf
  exact hf

/-- **F-09 (oracle funding & snap).** A successful compiled `handleUpdateOracle` caps price move plus
funding (in K units) by the clamp, forces zero funding when funding is disabled or the market is empty, snaps the
mark to `newPrice`, and moves `kLong`/`kShort` exactly as the single combined `applySidePay` does. -/
theorem handleUpdateOracle_funding_and_snap (input : Ptr) (s s' : SvmState)
    (hLo : 400 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hNe : s.stackSp - 40 ≠ 0)
    (h : handleUpdateOracle input s = .ok () s') :
    ∃ (mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Lifecycle.UpdateOracleAccs.unpack input s = .ok (mkt, oracleAuth, ix, progId) s ∧
      (SpanValid (AccountView.dataPtr mkt) Market.size → SpanValid ix.ptr ix.len →
        OracleRules s ix (Market.read s (AccountView.dataPtr mkt)) (Market.read s' (AccountView.dataPtr mkt))) := by
  have _ := hNe
  unfold handleUpdateOracle at h
  obtain ⟨⟨mkt, oracleAuth, ix, progId⟩, hUn, h⟩ :=
    bind_pureM_ok (PureM.bind (PeelFrameAuto.instUnpack2 input _).pureM fun _ => PureM.pure _) h
  refine ⟨mkt, oracleAuth, ix, progId, hUn, fun hv hix => ?_⟩
  svm_symexec h using [birthClock]
  unfold MathSpecs.StackStep at hstack
  have hR : Market.read s₁ mkt.dataPtr = Market.read s mkt.dataPtr := by svm_frame_close
  have e1 : s₁.readU64 (ix.ptr + 1) = s.readU64 (ix.ptr + 1) := by svm_frame_close
  have e9 : s₁.readU8 (ix.ptr + 9) = s.readU8 (ix.ptr + 9) := by svm_frame_close
  have e10 : s₁.readU64 (ix.ptr + 10) = s.readU64 (ix.ptr + 10) := by svm_frame_close
  dsimp only [OracleRules]
  rw [← hR, ← e1, ← e9, ← e10]
  rcases (DoStep.do_ite_ok_iff ..).mp h with ⟨hE, h⟩ | ⟨hE, h⟩
  · obtain ⟨hz, h⟩ := bind_require_ok h
    simp only [Bool.and_eq_true, beq_iff_eq] at hz hE
    obtain ⟨kL, kS, hP, hK⟩ := ca_join _ _ _ _ _ _ _ _ _ _ _ _ _ hv (by omega) (by omega) h
    rw [hP]
    exact ⟨hreq_2, UInt64.lt_iff_toNat_lt.mp hreq_3.1, hreq_3.2, rfl, rfl, fun _ => hz, fun _ => hz,
      ⟨hmul, fun hn => absurd ⟨hE.1.1.1, hE.1.1.2, hE.1.2, hE.2⟩ hn⟩,
      fun hr => absurd ⟨hE.1.1.1, hE.1.1.2, hE.1.2, hE.2⟩ hr.1, hK, rfl⟩
  · generalize joinEq : (if (if (_ : UInt64) > _ then _ else _) > (0 : UInt64) then _ else _ : SolanaM Unit) = tail at h
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hE
    have clockRange := hstack
    clear hreq hreq_1 hstack
    let pre := Market.read s₁ mkt.dataPtr
    let price := s₁.readU64 (ix.ptr + 1)
    let diff := if price ≥ pre.markPrice then price - pre.markPrice else pre.markPrice - price
    have hHi1 : s₁.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
    have hdiffK : diff.toNat * K_SCALE.toNat < 2 ^ 64 := hmul
    svm_symexec +split h
    all_goals
      unfold MathSpecs.StackStep at hstack
      have hF := congrArg Market.fundingCfg (ca_keep hv hHi1 hF₁)
      rw [← joinEq] at h
      obtain ⟨kL, kS, hP, hK⟩ := ca_join _ _ _ _ _ _ _ _ _ _ _ _ _ hv (by omega) (by omega) h
      rw [ca_keep hv hHi1 hframe] at hP hK
      rw [hP]
      have hd := UInt64.le_iff_toNat_le.mp hreq
      change diff.toNat ≤ maxAllowed.toNat at hd
      have hdK : diff.toNat * K_SCALE.toNat ≤ maxAllowed.toNat * K_SCALE.toNat := Nat.mul_le_mul_right _ hd
      have hcap : (s₁.readU64 (ix.ptr + 10)).toNat ≤
          maxAllowed.toNat * K_SCALE.toNat - diff.toNat * K_SCALE.toNat := by
        first
        | simp only [hreq_1.2, UInt64.toNat_zero, Nat.zero_le]
        | have hma : (maxAllowed * K_SCALE).toNat = maxAllowed.toNat * K_SCALE.toNat :=
            MathAuto.toNat_mul_eq hmul_1
          have hmd : (diff * K_SCALE).toNat = diff.toNat * K_SCALE.toNat := MathAuto.toNat_mul_eq hdiffK
          have hdK' : (diff * K_SCALE).toNat ≤ (maxAllowed * K_SCALE).toNat := by rw [hma, hmd]; exact hdK
          rw [← hma, ← hmd, ← MathAuto.toNat_sub_eq hdK']
          exact UInt64.le_iff_toNat_le.mp (UInt64.le_trans hreq_1.2 (ite_lt_le_right ..))
      rw [show s₁.readU64 (mkt.dataPtr + Market.maxMoveBpsOff) = pre.maxMoveBps from rfl] at hmulDiv_2
      simp only [beq_iff_eq] at hmulDiv_2 ⊢
      refine ⟨hreq_2, UInt64.lt_iff_toNat_lt.mp hreq_3.1, hreq_3.2, trivial, trivial, fun hz => (hE hz).elim,
        ?_, ⟨hdiffK, fun _ => ⟨?_, ?_⟩⟩, ?_, hK, rfl⟩
      all_goals first
        | exact fun _ => hreq_1
        | exact fun h0 => absurd (hF.trans h0) hc
        | exact fun h0 => absurd (hF.symm.trans hc) h0
        | exact fun _ => hreq_1.1
        | exact fun _ => by
            have hcfg : s₁₁.readU64 (mkt.dataPtr + Market.fundingCfgOff) = pre.fundingCfg := hF
            rw [hcfg] at hmulDiv_2_1
            exact oracle_rate_bound hmulDiv_2_1 hreq_1.2
        | change diff.toNat * K_SCALE.toNat + _ ≤ _
          exact Nat.le_trans (by omega : diff.toNat * K_SCALE.toNat + _ ≤ maxAllowed.toNat * K_SCALE.toNat)
            (Nat.le_of_eq (congrArg (· * K_SCALE.toNat) hmulDiv_2))
        | exact fun _ => by
            have hfund : (s₁.readU64 (ix.ptr + 10)).toNat = 0 := by
              first
              | simp [hreq_1.2]
              | exact fundingZero_of_le_if_zero hreq_1.2
            exact Nat.le_trans (by omega) (Nat.zero_le _)
/-! ## Section F-08: compiled `handleLiquidate` -/
section Liquidation
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Verify.TypedLiqPhases
  Percolator.Verify.TypedLiqMode1 LeanSVM.Verify.MathSpecs
/-- The exact compiled liquidation fee:
`min ⌊⌈closeEff · mark / POS_SCALE⌉ · liqFeeBps / BPS_DEN⌋ (freeCap + lockedMm)`. -/
def liqFeeExact (closeEff mark feeBps avail : Nat) : Nat :=
  min (((closeEff * mark + POS_SCALE.toNat - 1) / POS_SCALE.toNat * feeBps) / BPS_DEN.toNat) avail
private theorem cb_sEff {m : Ptr} {side : UInt8} {raw r : UInt64} {s t : SvmState} (room : StackRoom s 8)
    (run : sideEffQty m side raw s = .ok r t) :
    sideEffQty m side raw s = .ok r t ∧ SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  refine ⟨run, AccountFrameAuto.StepFrame.iff_symFrame.mp ?_⟩
  svm_symexec +split run using [sideEffQty, effQtyCeil]
  all_goals first | exact .of_eq hpost _ _ | svm_step_compose
private theorem cb_postFresh (dex mkt victim liqTok mint vault tokProg : AccountView) (lp : Ptr)
    (posPnl rawClose remRaw freeCap legLock legMm shortfall : UInt64) (mode side : UInt8)
    (tail : SolanaM Unit) {s0 sPost : SvmState} (hSp : StackRoom s0 64)
    (hvm : SpanValid (AccountView.dataPtr mkt) Market.size)
    (h : liqPostFresh dex mkt victim liqTok mint vault tokProg lp posPnl rawClose remRaw freeCap legLock
      legMm shortfall mode side tail s0 = .ok () sPost) :
    (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat) ∧
    (mode = 1 ∨ 0 < shortfall.toNat) ∧ ∃ (liqFee closeEff : UInt64) (sE sFeeIn sFee : SvmState),
      sideEffQty (AccountView.dataPtr mkt) side rawClose s0 = .ok closeEff sE ∧
      liqFee.toNat = liqFeeExact closeEff.toNat (Market.read s0 (AccountView.dataPtr mkt)).markPrice.toNat
        (Market.read s0 (AccountView.dataPtr mkt)).liqFeeBps.toNat (freeCap.toNat + legLock.toNat) ∧
      StepOK s0 sFeeIn 56 ∧ liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim) lp freeCap legLock liqFee
        tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn = .ok () sFee ∧ tail sFee = .ok () sPost := by
  unfold liqPostFresh at h
  svm_symexec +split h using [cb_sEff, effQtyCeil, TypedKernelInvPfl.closeCap_frame, margin_frame]
  all_goals
    have same : Market.read s0₂ mkt.dataPtr = Market.read s0 mkt.dataPtr := by svm_frame_close
    have hb : s0₂.readU64 (mkt.dataPtr + Market.liqFeeBpsOff) = _ := congrArg Market.liqFeeBps same
    rw [liqFeeThen_eq] at h
    obtain ⟨_, sFee, hBlock, hTail⟩ := (bind_ok_iff ..).mp h
    have e := MathAuto.toNat_add_eq hadd
    have e1 := MathAuto.toNat_add_eq hadd_1
    refine ⟨hreq.imp u64_pos_iff.mp fun h => ?_, hreq_1.imp_right u64_pos_iff.mp, _, closeEff, s0₁, _, sFee,
      hsideEffQty, (minU_toNat _ _).trans ?_, ?_, hBlock, hTail⟩
    · have := UInt64.lt_iff_toNat_lt.mp h
      omega
    · rw [liqFeeExact, hmulDiv_2_1, hb, hmulDiv_2, e]
      rfl
    · exact ⟨hstack.mono (by omega), hframe.to_memStackOr hSp.2, hframe.slotEq⟩
/-- The deterministic prefix of `handleLiquidate` up to the victim settle: every value (`mode`, `curSlot`,
`mid`, `slotIdx`, `shortfall`) and state (`sIn` after the clock read, `sSettle` after the settle) is named by
the execution equation of the compiled step that produces it. -/
def LiqSettled (input : Ptr) (s : SvmState)
    (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
    (mode side : UInt8) (slotIdx curSlot mid shortfall : UInt64) (sIn sSettle : SvmState) : Prop :=
  Percolator.Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
    .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s ∧
  loadOptU8 slice.ptr slice.len 1 s = .ok mode s ∧ Percolator.Core.Kernels.getClockSlot s = .ok curSlot sIn ∧
  Market.get_marketId (AccountView.dataPtr mkt) sIn = .ok mid sIn ∧
  findLegLoop (AccountView.dataPtr victim) mid 0 sIn = .ok slotIdx sIn ∧
  Leg.get_side (legPtrAt (AccountView.dataPtr victim) slotIdx) sIn = .ok side sIn ∧
  settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
    slotIdx curSlot (mode == 0) sIn = .ok shortfall sSettle
/-- The prefix of `handleLiquidate` up to the end of the freshness loop (`LiqPrefix` without its fee/tail
conjunct): the compiled states `sIn` (after the clock read), `sSettle` (after the victim settle) and
`sFresh` (after the freshness loop) are named by their execution equations. -/
def LiqHead (input : Ptr) (s : SvmState)
    (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
    (mode side : UInt8) (n rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
    (sIn sSettle sD4 sFresh : SvmState) : Prop :=
  LiqSettled input s dex mkt victim liqTok mint vault tokProg slice pid mode side slotIdx curSlot mid
    shortfall sIn sSettle ∧
  Input.numAccounts input s = .ok n s ∧ checkDMP dex mkt victim pid s = .ok () s ∧
  Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s ∧
  PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s ∧
  checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s ∧
  requireKeyNe (AccountView.keyPtr liqTok) (AccountView.keyPtr vault) PErr.aliasedAccounts s = .ok () s ∧
  mode ≤ 1 ∧ slotIdx.toNat < 8 ∧ side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ curSlot = s.slot ∧ Stk s sIn 40 ∧
  Stk sSettle sD4 48 ∧ StackRoom sD4 192 ∧
  checkAllLegsFreshLoop (AccountView.dataPtr victim) freshCtx curSlot 0 false sD4 = .ok () sFresh ∧
  Stk sSettle sFresh (48 + 192) ∧ StackStep s sFresh 336 ∧
  LiqKeeps (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim) s sFresh
/-- Everything `liq_prefix_state_ext` adds to `LiqHead`: the unhealthy-victim trigger and the exact fee,
all read at the compiled states `sSettle` (settled leg) and `sFresh` (after the freshness loop). -/
def LiqExtras (dex mkt victim liqTok mint vault tokProg : AccountView) (pid : Ptr) (mode side : UInt8)
    (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64) (sSettle sFresh sPost : SvmState) : Prop :=
  let leg := Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)
  let capital := (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
  let market := Market.read sFresh (AccountView.dataPtr mkt)
  let rawClose := liqRawClose shortfall capital leg.lockedMm reqQty rawB
  (0 < shortfall.toNat ∨ capital.toNat + leg.lockedMm.toNat + leg.posPnl.toNat < leg.cachedMm.toNat) ∧
  (mode = 1 ∨ 0 < shortfall.toNat) ∧ ∃ (liqFee closeEff : UInt64) (sE sFeeIn sFee : SvmState),
    sideEffQty (AccountView.dataPtr mkt) side rawClose sFresh = .ok closeEff sE ∧
    liqFee.toNat = liqFeeExact closeEff.toNat market.markPrice.toNat market.liqFeeBps.toNat
      (capital.toNat + leg.lockedMm.toNat) ∧
    StepOK sFresh sFeeIn 56 ∧ liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim)
      (legPtrAt (AccountView.dataPtr victim) slotIdx)
      capital leg.lockedMm liqFee
      tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn = .ok () sFee ∧
    liqTail dex mkt victim tokProg pid n shortfall mode side rawClose curSlot mid freshCtx slotIdx sFee = .ok () sPost
section Victim
variable {input : Ptr} {s sPost : SvmState} (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr),
      Percolator.Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
        .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s → checkDMP dex mkt victim pid s = .ok () s →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim))
include hSp hPF

/-- **F-08 / Cx6 (trigger and exact fee).** A successful compiled `handleLiquidate` (on valid accounts,
`hPF`) saw an unhealthy victim leg at the compiled settled state `sSettle` and charges exactly
`liqFeeExact`. The fee is the amount of the vault-signed SPL transfer in `liqFeeBlock`. The victim's side
also had strictly positive open interest in the entry market state (`#56 #10`: dead legs are rejected). -/
theorem handleLiquidate_trigger_and_exact_fee
    (h : Percolator.Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
      (sIn sSettle sD4 sFresh : SvmState),
      LiqHead input s dex mkt victim liqTok mint vault tokProg slice pid mode side n rawB slotIdx
        curSlot mid shortfall freshCtx sIn sSettle sD4 sFresh ∧
      LiqExtras dex mkt victim liqTok mint vault tokProg pid mode side n reqQty rawB slotIdx curSlot mid
        shortfall freshCtx sSettle sFresh sPost ∧
      0 < (if side = SIDE_LONG then (Market.read s (AccountView.dataPtr mkt)).oiLong
        else (Market.read s (AccountView.dataPtr mkt)).oiShort).toNat := by
  unfold Percolator.Core.TradeAndLiqOps.handleLiquidate at h
  obtain ⟨accounts, hParse, h⟩ := bind_pureM_ok (liqUnpack_pure input) h
  rcases accounts with ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid⟩
  dsimp only at h
  obtain ⟨n, hn, h⟩ := bind_pureM_ok (PureM.numAccounts input) h
  obtain ⟨mode, hmode, h⟩ := bind_pureM_ok (loadOptU8_pure _ _ _) h
  obtain ⟨hMode, h⟩ := bind_require_ok h
  obtain ⟨reqQty, hq, h⟩ := bind_pureM_ok (loadOptU64_pure _ _ _) h
  obtain ⟨u0, hDMP, h⟩ := bind_pureM_ok (checkDMP_pure _ _ _ _) h
  have pf := hPF dex mkt victim liqTok mint vault tokProg slice pid hParse hDMP
  obtain ⟨u1, hMD, h⟩ := bind_pureM_ok (requireDexM_pure _ _ _) h
  obtain ⟨u2, hPD, h⟩ := bind_pureM_ok (requireDexP_pure _ _ _) h
  obtain ⟨u3, hVM, h⟩ := bind_pureM_ok (vaultMint_pure _ _ _ _) h
  obtain ⟨u4, hKN, h⟩ := bind_pureM_ok (PureM.requireKeyNe _ _ _) h
  replace h := bind_loadU8_ok h
  obtain ⟨hActive, h⟩ := bind_require_ok h
  peel h with curSlot sIn hClock
  obtain ⟨cm, cs, cr⟩ := getClockSlot_stk (hSp.mono (by omega)) hClock
  have hIn : Stk s sIn 40 := ⟨cm, cs⟩
  obtain ⟨u5, hOr, h⟩ := bind_pureM_ok (oracleFresh_pure _ _) h
  obtain ⟨mid, hMid, h⟩ := bind_pureM_ok (PureM.loadU64 _ _) h
  obtain ⟨slotIdx, hLoc, h⟩ := bind_pureM_ok (findLegLoop_pureM _ _ _) h
  obtain ⟨hIndex, h⟩ := bind_require_ok h
  obtain ⟨u6, hLM, h⟩ := bind_pureM_ok (legRequireMarket_pure _ _ _) h
  obtain ⟨side, hSide, h⟩ := bind_pureM_ok (PureM.loadU8 _ _) h
  obtain ⟨rawB, hRaw, h⟩ := bind_pureM_ok (PureM.loadU64 _ _) h
  obtain ⟨hOpen, h⟩ := bind_require_ok h
  obtain ⟨oiV, hOiV, h⟩ := bind_pureM_ok (PureM.loadU64 _ _) h
  obtain ⟨hLive, h⟩ := bind_require_ok h
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIndex)
  peel h with shortfall sSettle hSettle
  obtain ⟨hKS, hStS⟩ := settle_keeps pf hi curSlot (mode == 0) (cs.room_after (hSp.mono (by omega))) hSettle
  have hSpS : StackRoom sSettle 1952 := (cs.trans hStS).room_after (hSp.mono (by omega))
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hOpen
  svm_symexec +split h
  all_goals
    have hSetup : Stk sSettle sSettle₈ 48 := ⟨by svm_frame_close, hstack⟩
    have hSpD : StackRoom sSettle₈ 192 := StackStep.room_after (need := 192) (k := 48) (hSpS.mono (by omega)) hstack
    peel h with u13 sFresh hFresh
    obtain ⟨hlm, hls⟩ := checkAllLegsFreshLoop_stack _ _ _ 0 false (by simpa using hSpD) hFresh
    have hFr : Stk sSettle sFresh (48 + 192) := hSetup.trans ⟨hlm, by simpa using hls⟩
    have hStAll : StackStep s sFresh 336 := StackStep.mono' (hIn.2.trans (hStS.trans hFr.2)) (by omega)
    have hSpF : StackRoom sFresh 64 := StackStep.room_after (need := 64) (k := 336) (hSp.mono (by omega)) hStAll
    refine ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
      curSlot, mid, shortfall, freshCtx, sIn, sSettle, sSettle₈, sFresh, ?_, ?_, ?_⟩
    · exact ⟨⟨hParse, hmode, hClock, hMid, hLoc, hSide, hSettle⟩, hn, hDMP, hMD, hPD, hVM, hKN,
        of_decide_eq_true hMode, hi, hOpen.1, UInt64.lt_iff_toNat_lt.mp hOpen.2, cr, hIn,
        hSetup, hSpD, hFresh, hFr, hStAll, (LiqKeeps.of_stk pf hIn).trans (hKS.trans (LiqKeeps.of_stk pf hFr))⟩
    · exact cb_postFresh dex mkt victim liqTok mint vault tokProg _ _ _ _ _ _ _ _ _ _
        (liqTail dex mkt victim tokProg pid n shortfall mode side _ curSlot mid freshCtx slotIdx) hSpF pf.vm h
    · rw [← Market.read_eq_of_memStackOr pf.vm hIn.1 (fun _ _ h => h)]
      have hV := ((loadU64_ok_iff ..).mp hOiV).1
      have hPos := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLive)
      by_cases hl : side = SIDE_LONG
      all_goals
        simp only [hl, beq_iff_eq, ↓reduceIte] at hV ⊢
        rwa [hV] at hPos
/-- **F-08 / Cx6 (healthy victims are rejected).** If the compiled prefix of `handleLiquidate` reaches
the settled state `sSettle` with `shortfall = 0` and `eq = freeCap + lockedMm + posPnl ≥ cachedMm`
(a healthy leg), then `handleLiquidate` returns an error. -/
theorem handleLiquidate_rejects_healthy_victim
    {dex mkt victim liqTok mint vault tokProg : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    {mode side : UInt8} {slotIdx curSlot mid shortfall : UInt64} {sIn sSettle : SvmState}
    (hSet : LiqSettled input s dex mkt victim liqTok mint vault tokProg slice pid mode side slotIdx curSlot
      mid shortfall sIn sSettle) (hZero : shortfall = 0)
    (hHealthy : (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).cachedMm.toNat ≤
      (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital.toNat +
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm.toNat +
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).posPnl.toNat) :
    ∃ (code : UInt64) (st : SvmState), Percolator.Core.TradeAndLiqOps.handleLiquidate input s = .err code st := by
  cases hres : Percolator.Core.TradeAndLiqOps.handleLiquidate input s with
  | err c st => exact ⟨c, st, rfl⟩
  | ok u sPost =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨⟨hU', hMo', hCl', hMid', hFi', hSi', hSe'⟩, _⟩, hExt, -⟩ := handleLiquidate_trigger_and_exact_fee hSp hPF hres
    obtain ⟨hU, hMo, hCl, hMid, hFi, hSi, hSe⟩ := hSet
    have := hExt.1
    grind only [SvmStep.ok.injEq, Prod.mk.injEq, UInt64.toNat_zero]
omit hSp hPF
open Percolator.Verify.TypedKernelInvPfl
/-- `ADL_MIN` healthy-leg invariant on one side. -/
def HealthyLeg (raw oi : UInt64) : Prop :=
  (raw = 0 ∧ oi = 0) ∨ (0 < raw.toNat ∧ ADL_MIN.toNat ≤ oi.toNat * ADL_ONE.toNat / raw.toNat)
/-- Active-market arm: the liquidated side's leg is healthy, and if any liquidated-side basis remains both sides are. -/
def ActArm (side : UInt8) (M' : Market) : Prop :=
  (if side == SIDE_LONG then HealthyLeg M'.rawBasisLong M'.oiLong else HealthyLeg M'.rawBasisShort M'.oiShort) ∧
  (0 < (if side == SIDE_LONG then M'.rawBasisLong else M'.rawBasisShort).toNat →
    HealthyLeg M'.rawBasisLong M'.oiLong ∧ HealthyLeg M'.rawBasisShort M'.oiShort)
/-- Wind-down arm: status `WINDDOWN`, only the liquidated side's `rawBasis` dropped (by `rawClose`), the
opposite side's `oi` / `rawBasis` / `adl` untouched. -/
def WdArm (side : UInt8) (rawClose : UInt64) (M M' : Market) : Prop := M'.status = STATUS_WINDDOWN ∧
  (if side == SIDE_LONG then
    M'.oiShort = M.oiShort ∧ M'.rawBasisShort = M.rawBasisShort ∧ M'.adlShort = M.adlShort ∧
      M'.rawBasisLong = M.rawBasisLong - rawClose
   else
    M'.oiLong = M.oiLong ∧ M'.rawBasisLong = M.rawBasisLong ∧ M'.adlLong = M.adlLong ∧
      M'.rawBasisShort = M.rawBasisShort - rawClose)
/-- Post-state shape of the mode-0 ADL / wind-down tail, relative to the market `M` at tail entry. -/
def LiqTailPost (side : UInt8) (rawClose : UInt64) (M M' : Market) : Prop :=
  WdArm side rawClose M M' ∨ (M.status ≠ STATUS_WINDDOWN ∧ M'.status = M.status ∧ ActArm side M')
/-- Exact value of the compiled `deriveAdlU64 oi raw` (`ADL_ONE` when `raw = 0 ∨ raw ≤ oi`, else
`floor(ADL_ONE * oi / raw)`). -/
def adlOfNat (oi raw : UInt64) : Nat :=
  if raw = 0 ∨ raw ≤ oi then 1000000000 else 1000000000 * oi.toNat / raw.toNat
/-- The exact compiled ADL-floor guard `belowFloor` of the active-market ADL body, on the market's
`oiLong` / `oiShort` / `rawBasisLong` / `rawBasisShort`, with `effProp` the proportional-OI quantity:
`eff = min effProp minOi` and either the equality edge `eff = minOi ∧ sameSideRem > 0`, or
`eff < minOi` with a surviving side (`rL' > 0` / `rS' > 0`) whose derived ADL falls below `ADL_MIN`. -/
def AdlGuardVals (oiL oiS rBL rBS : UInt64) (side : UInt8) (rawClose effProp : UInt64) : Prop :=
  let mn := if oiL < oiS then oiL else oiS
  let eff := if effProp < mn then effProp else mn
  let rL := rBL - (if side = SIDE_LONG then rawClose else 0)
  let rS := rBS - (if side = SIDE_SHORT then rawClose else 0)
  (eff = mn ∧ 0 < (if side = SIDE_LONG then rL else rS)) ∨
    (eff < mn ∧ ((0 < rL ∧ adlOfNat (mn - eff) rL < ADL_MIN.toNat) ∨
      (0 < rS ∧ adlOfNat (mn - eff) rS < ADL_MIN.toNat)))
/-- `AdlGuardVals` on a market record. -/
def AdlFloorGuard (M : Market) (side : UInt8) (rawClose effProp : UInt64) : Prop :=
  AdlGuardVals M.oiLong M.oiShort M.rawBasisLong M.rawBasisShort side rawClose effProp
private theorem cb_adl {oi raw r : UInt64} {s s' : SvmState} (room : StackRoom s 8)
    (h : deriveAdlU64 oi raw s = .ok r s') :
    r.toNat = (if raw = 0 ∨ raw ≤ oi then 1000000000 else 1000000000 * oi.toNat / raw.toNat) ∧
    StackStep s s' 8 ∧ MemStackOr s s' (fun _ => False) :=
  have h' := deriveAdlU64_spec room h
  ⟨h'.1, h'.2.2.1, h'.2.2.2.1⟩
private theorem cb_poi {a b c r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : proportionalOiForRawU64 a b c s = .ok r s') : StackStep s s' 8 ∧ MemStackOr s s' (fun _ => False) :=
  ⟨(proportionalOiForRawU64_spec hSp h).2.1, (proportionalOiForRawU64_spec hSp h).2.2.1⟩
private theorem cb_close {m : Ptr} {raw : UInt64} {side : UInt8} {s t : SvmState}
    (hv : SpanValid m Market.size) (room : StackRoom s 16) (status : (Market.read s m).status = STATUS_WINDDOWN)
    (h : (if side == SIDE_LONG then
      closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff raw true
    else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff raw true) s = .ok () t) :
    WdArm side raw (Market.read s m) (Market.read t m) ∧ StackStep s t 16 := by
  have run : closeSingleLegSide m (InvMkt.sOi (side == SIDE_LONG)) (InvMkt.sRaw (side == SIDE_LONG))
      (InvMkt.sAdl (side == SIDE_LONG)) raw true s = .ok () t := by
    split at h
    all_goals simp only [InvMkt.sOi, InvMkt.sRaw, InvMkt.sAdl, *, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨oi, adl, _, read, _, stack⟩ := InvMkt.closeSide_effect _ hv room run
  refine ⟨?_, stack⟩
  rw [read]
  unfold WdArm InvMkt.closedSide
  split
  all_goals exact ⟨status, rfl, rfl, rfl, rfl⟩
private theorem cb_healthy {oi mn eff raw a : UInt64} (hmn : mn.toNat ≤ oi.toNat) (hEff : eff.toNat ≤ mn.toNat)
    (hle : oi - eff ≤ raw)
    (ha : a.toNat = if raw = 0 ∨ raw ≤ mn - eff then 1000000000 else 1000000000 * (mn - eff).toNat / raw.toNat)
    (hchk : eff < mn → raw > 0 → ¬ a < ADL_MIN) (hlt : 0 < raw.toNat → eff < mn) : HealthyLeg raw (oi - eff) := by
  have e1 := MathAuto.toNat_sub_eq (Nat.le_trans hEff hmn)
  have e2 := MathAuto.toNat_sub_eq hEff
  have h2 := UInt64.le_iff_toNat_le.mp hle
  rcases Nat.eq_zero_or_pos raw.toNat with hr | hr
  · exact Or.inl ⟨UInt64.toNat_inj.mp hr, UInt64.toNat_inj.mp (show (oi - eff).toNat = 0 by omega)⟩
  · refine Or.inr ⟨hr, ?_⟩
    have hA := Nat.le_of_not_lt (mt UInt64.lt_iff_toNat_lt.mpr (hchk (hlt hr) (u64_pos_iff.mpr hr)))
    change 1000000 ≤ (oi - eff).toNat * 1000000000 / raw.toNat
    change 1000000 ≤ a.toNat at hA
    split at ha
    · have := UInt64.le_iff_toNat_le.mp ((‹_ ∨ _›).resolve_left (fun h0 => by simp [h0] at hr))
      exact (Nat.le_div_iff_mul_le hr).mpr (by omega)
    · exact Nat.le_trans (ha ▸ hA) (Nat.div_le_div_right (by omega))
private theorem cb_act_spec {m : Ptr} (hv : SpanValid m Market.size) (side : UInt8) (rawClose : UInt64)
    {s1 s' : SvmState} (hSp : StackRoom s1 48) (h : adlActive m side rawClose s1 = .ok () s') :
    ∃ effProp : UInt64, effProp.toNat =
      (let oi := if side = SIDE_LONG then (Market.read s1 m).oiLong else (Market.read s1 m).oiShort
       let raw := if side = SIDE_LONG then (Market.read s1 m).rawBasisLong else (Market.read s1 m).rawBasisShort
       if oi = 0 ∨ raw = 0 then 0 else if oi = raw then min rawClose.toNat oi.toNat
         else Percolator.Core.Kernels.Specs.propClampNat rawClose.toNat oi.toNat raw.toNat oi.toNat) ∧
      (AdlFloorGuard (Market.read s1 m) side rawClose effProp →
        WdArm side rawClose (Market.read s1 m) (Market.read s' m)) ∧
      (¬ AdlFloorGuard (Market.read s1 m) side rawClose effProp →
        (Market.read s' m).status = (Market.read s1 m).status ∧ ActArm side (Market.read s' m)) ∧
      StackStep s1 s' 40 := by
  unfold adlActive at h
  svm_symexec +split h using [cb_adl, cb_poi]
  rotate_right
  · simp only [beq_iff_eq] at hs1₆ hs1₇
    refine ⟨a, (proportionalOiForRawU64_spec (hSp.mono (by omega)) hproportionalOiForRawU64).1, ?_⟩
    have hnG : ¬ AdlFloorGuard (Market.read s1 m) side rawClose a := by
      simp only [UInt64.lt_iff_toNat_lt, hderiveAdlU64_1, hderiveAdlU64_1_1] at hc
      exact hc
    generalize s1.readU64 (m + Market.oiLongOff) = oiL at *
    generalize s1.readU64 (m + Market.oiShortOff) = oiS at *
    generalize hmn : (if oiL < oiS then oiL else oiS) = mn at *
    generalize heff : (if a < mn then a else mn) = eff at *
    generalize s1.readU64 (m + Market.rawBasisLongOff) - (if side = SIDE_LONG then rawClose else 0) = rL at *
    generalize s1.readU64 (m + Market.rawBasisShortOff) - (if side = SIDE_SHORT then rawClose else 0) = rS at *
    obtain ⟨hst, hL, hS, hRL, hRS⟩ : (Market.read s' m).status = (Market.read s1 m).status ∧
        (Market.read s' m).oiLong = oiL - eff ∧ (Market.read s' m).oiShort = oiS - eff ∧
        (Market.read s' m).rawBasisLong = rL ∧ (Market.read s' m).rawBasisShort = rS := by svm_pres_close
    have e1 : mn.toNat = min oiL.toNat oiS.toNat := hmn ▸ minU_toNat oiL oiS
    have e2 : eff.toNat = min a.toNat mn.toNat := heff ▸ minU_toNat a mn
    have HL := cb_healthy (oi := oiL) (by omega) (by omega) hreq.1 hderiveAdlU64_1
      (fun h1 h2 h3 => hc (Or.inr ⟨h1, Or.inl ⟨h2, h3⟩⟩))
    have HS := cb_healthy (oi := oiS) (by omega) (by omega) hreq.2 hderiveAdlU64_1_1
      (fun h1 h2 h3 => hc (Or.inr ⟨h1, Or.inr ⟨h2, h3⟩⟩))
    have hsame : 0 < (if side = SIDE_LONG then rL else rS).toNat → eff < mn := fun hp =>
      UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_le_of_ne (by omega) fun he =>
        hc (Or.inl ⟨UInt64.toNat_inj.mp he, u64_pos_iff.mpr hp⟩))
    refine ⟨fun hG => absurd hG hnG, fun _ => ⟨hst, ?_⟩, hstack⟩
    rw [ActArm, hL, hS, hRL, hRS]
    by_cases hSL : side = SIDE_LONG
    all_goals
      simp only [hSL, beq_iff_eq, ↓reduceIte] at hsame ⊢
      first
      | exact ⟨HL hsame, fun hp => ⟨HL hsame, HS fun _ => hsame hp⟩⟩
      | exact ⟨HS hsame, fun hp => ⟨HL fun _ => hsame hp, HS hsame⟩⟩
  all_goals
    refine ⟨a, (proportionalOiForRawU64_spec (hSp.mono (by omega)) hproportionalOiForRawU64).1, ?_⟩
    have hG : AdlFloorGuard (Market.read s1 m) side rawClose a := by
      simp only [UInt64.lt_iff_toNat_lt, hderiveAdlU64_1, hderiveAdlU64_1_1] at hc
      exact hc
    have hW : Market.read s1₄ m = {Market.read s1 m with status := STATUS_WINDDOWN} := by svm_pres_close
    obtain ⟨hWd, hk⟩ := cb_close (side := side) (t := s') hv
      (StackStep.room_after (need := 16) (hSp.mono (by omega)) hstack) (by rw [hW]) (by simpa [hc_1] using h)
    rw [hW] at hWd
    exact ⟨fun _ => hWd, fun hn => absurd hG hn, hstack.trans hk⟩
private theorem cb_dfTail {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    {rawClose curSlot : UInt64} {s s' : SvmState} (hSp : StackRoom s 40)
    (h : (do debitLegRaw m p slotIdx rawClose curSlot
             freeLegIfEmpty p slotIdx : SolanaM Unit) s = .ok () s') {side : UInt8} {raw : UInt64} {M : Market}
    (post : LiqTailPost side raw M (Market.read s m)) : LiqTailPost side raw M (Market.read s' m) := by
  obtain ⟨u, s1, hk1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨-, -, ⟨a, hM1⟩, -⟩ := debitLegRaw_preserves_inv pf hi s s1 hSp hk1
  rw [((freeLegIfEmpty_preserves_lockedMm pf hi s1 s' h2).2.2.2.1).trans hM1]
  exact post
private theorem cb_mode0 {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (side : UInt8) (rawClose curSlot : UInt64) {s s' : SvmState} (hSp : StackRoom s 128)
    (h : mode0Phase m p slotIdx side rawClose curSlot s = .ok () s') :
    LiqTailPost side rawClose (Market.read s m) (Market.read s' m) := by
  unfold mode0Phase at h
  replace h := HandlerStepAuto.step_get (Market.get_status_ok_iff _) h
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨winddown, h⟩ | ⟨active, h⟩
  · obtain ⟨_, mid, close, tail⟩ := KernelSpecs.do_if_val_jp_ok h
    have ⟨post, stack⟩ := cb_close pf.vm (hSp.mono (by decide)) (beq_iff_eq.mp winddown) close
    exact cb_dfTail pf hi (stack.room_after (hSp.mono (by decide))) tail (Or.inl post)
  · peel h with _ mid run
    obtain ⟨e, -, hWd, hA, stack⟩ := cb_act_spec pf.vm side rawClose (hSp.mono (by decide)) run
    refine cb_dfTail pf hi (stack.room_after (hSp.mono (by decide))) h ?_
    by_cases hG : AdlFloorGuard (Market.read s m) side rawClose e
    · exact Or.inl (hWd hG)
    · exact Or.inr ⟨fun e => active (beq_iff_eq.mpr e), hA hG⟩
include hSp hPF
/-- **Issue #46 (compiled `handleLiquidate`, mode 0): the ADL floor is never violated on a live market.**
For a successful compiled `handleLiquidate` with `mode = 0`, let `M` be the market at the tail entry `sFee`
(after the vault-signed fee CPI) and `M'` the market at `sPost`. Then, with `rawClose` the exact compiled close
quantity (`liqRawClose`), either
* `WdArm`: the market is `STATUS_WINDDOWN` and **only the liquidated leg** was closed (`closeSingleLegSide`,
  `rawBasis` of the liquidated side dropped by exactly `rawClose`. The opposite side's `oi` / `rawBasis` / `adl`
  are untouched — nothing is snapped to `0`), or
* `ActArm` (market not wound down, `status' = status`): the liquidated side satisfies the `ADL_MIN` healthy-leg
  invariant (`rawBasis = 0 ∧ oi = 0`, or `rawBasis > 0 ∧ oi · ADL_ONE / rawBasis ≥ ADL_MIN`), so a healthy
  same-side leg is never zeroed or made dead. Whenever any liquidated-side `rawBasis` remains, **both** sides
  satisfy the invariant.
The second conjunct specialises this to `M.status = STATUS_ACTIVE` (`status' = STATUS_ACTIVE`).
Scope (honest): the opposite side is *not* guarded when the liquidation drains the liquidated side completely
(`eff = minOi ∧ sameSideRem = 0`): the compiled code then stores `oiOpp − minOi` with `rawOpp` untouched, which can
leave `rawOpp > 0 ∧ oiOpp = 0` (the designed full-ADL path to a dead leg, cleared by Op 13). The stack premise
`StackRoom sFee 128` and the tail-entry status `M.status = STATUS_ACTIVE` are premises because the fee CPI is
opaque here. `ADL_ONE = 10⁹` is the ADL scale (`Layout.lean`). -/
theorem handleLiquidate_active_preserves_adl_min_or_winddown
    (h : Percolator.Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx rawClose : UInt64)
      (sIn sSettle sD4 sFresh sFee : SvmState),
      LiqHead input s dex mkt victim liqTok mint vault tokProg slice pid mode side n rawB slotIdx
        curSlot mid shortfall freshCtx sIn sSettle sD4 sFresh ∧
      rawClose = liqRawClose shortfall (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm reqQty rawB ∧
      liqTail dex mkt victim tokProg pid n shortfall mode side rawClose curSlot mid freshCtx slotIdx sFee =
        .ok () sPost ∧ (mode = 0 → StackRoom sFee 128 →
        LiqTailPost side rawClose (Market.read sFee (AccountView.dataPtr mkt))
          (Market.read sPost (AccountView.dataPtr mkt)) ∧
        ((Market.read sFee (AccountView.dataPtr mkt)).status = STATUS_ACTIVE →
          WdArm side rawClose (Market.read sFee (AccountView.dataPtr mkt))
            (Market.read sPost (AccountView.dataPtr mkt)) ∨
          ((Market.read sPost (AccountView.dataPtr mkt)).status = STATUS_ACTIVE ∧
            ActArm side (Market.read sPost (AccountView.dataPtr mkt))))) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hHead,
    ⟨-, -, _, _, _, _, sFee, -, -, -, -, hTail⟩, -⟩ := handleLiquidate_trigger_and_exact_fee hSp hPF h
  obtain ⟨⟨hU, -⟩, -, hDMP, -, -, -, -, -, hi, -⟩ := id hHead
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sFee, hHead, rfl, hTail, ?_⟩
  intro hm0 hRoom
  subst hm0
  rw [liqTail_mode0 _ _ _ _ _ _ _ 0 _ _ _ _ _ _ (by decide)] at hTail
  have hP := cb_mode0 (hPF _ _ _ _ _ _ _ _ _ hU hDMP) hi _ _ _ hRoom hTail
  exact ⟨hP, fun ha => hP.imp id fun h => ⟨h.2.1.trans ha, h.2.2⟩⟩
/-! ### Op 12 anti-selective liquidation: siblings are fresh -/
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Verify.TypedLiqMode1 LeanSVM.Verify.MathSpecs
  Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedKernelInvPfl
/-- **F-08 (Op 12 anti-selective liquidation).** On a successful compiled `handleLiquidate` over
valid accounts, every *other* open leg `j ≠ slotIdx` of the victim's portfolio — read from the
**pre-execution** memory `s` — was refreshed in the current slot: `lastRefreshSlot = curSlot`.
(The freshness loop ran on the post-settle state `sD4`, so the sibling bytes are carried back to `s`
through the stack-only prefix, the settle's `Wall` footprint and the stack-only setup.) -/
theorem op12_anti_selective_sibling_fresh
    (h : Percolator.Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode side : UInt8) (n rawB slotIdx curSlot mid shortfall freshCtx : UInt64) (sIn sSettle sD4 sFresh : SvmState),
      LiqHead input s dex mkt victim liqTok mint vault tokProg slice pid mode side n rawB slotIdx
        curSlot mid shortfall freshCtx sIn sSettle sD4 sFresh ∧ ∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx →
        (Leg.read s (legPtrAt (AccountView.dataPtr victim) j)).active ≠ 0 →
        (Leg.read s (legPtrAt (AccountView.dataPtr victim) j)).side ≠ SIDE_FLAT →
        (Leg.read s (legPtrAt (AccountView.dataPtr victim) j)).lastRefreshSlot = curSlot := by
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, -, rawB, slotIdx, curSlot, mid,
    shortfall, freshCtx, sIn, sSettle, sD4, sFresh, hHead, -⟩ := handleLiquidate_trigger_and_exact_fee hSp hPF h
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hHead, fun j hj hne => ?_⟩
  obtain ⟨⟨hU, -, -, -, -, -, hSe⟩, -, hDMP, -, -, -, -, -, hi, -, -, -, hIn, hSetup, hRoomD4, hFreshEq, -⟩ := hHead
  have pf := hPF dex mkt victim liqTok mint vault tokProg slice pid hU hDMP
  obtain ⟨_, _, _, _, c, -⟩ := Percolator.Verify.TypedTradeWire1.o10_core pf hi curSlot (mode == 0) sIn sSettle
    shortfall rfl rfl rfl rfl (StackStep.room_after (need := 40 + 8 + 8) (hSp.mono (by omega)) hIn.2) hSe
  have e := (Leg.read_eq_of_memStackOr (pf.leg hj).vl hSetup.1 fun _ _ h => h).trans
    ((Ctx.other_leg pf hi hj (Ne.symm hne) c).trans (Leg.read_eq_of_memStackOr (pf.leg hj).vl hIn.1 fun _ _ h => h))
  rw [← e]
  exact TypedTradeAndLiqSpecs.checkAllLegsFreshLoop_snapshot (portfolio_frame pf.vp) hRoomD4 hFreshEq j hj
end Victim
end Liquidation
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedKernelInvPfl LeanSVM.Verify.MathSpecs
open Percolator.Verify.TypedLiqMode1
/-! ## Section F-12: Op 23 (`TradeWithMatcher`) and Op 11 (`Trade`) -/
/-- Per-leg facts of the Op 23 settlement loop, read at the loop's visit state `s`:
the instruction bytes `(mode, takerIsLong, maxQty, limitPrice)` of leg `i`, the economic direction
`buy` derived from them, and the matcher's returned `(execPrice, fillQty)`. -/
def MatcherLegFacts (s : SvmState) (ctx : Ptr) (i : UInt64) : Prop :=
  let ix := s.readU64 (ctx + 0)
  let off := 2 + i * 18
  let mode := s.readU8 (ix + off)
  let takerIsLong := s.readU8 (ix + (off + 1))
  let maxQty := s.readU64 (ix + (off + 2))
  let limit := s.readU64 (ix + (off + 10))
  let buy : UInt8 := if (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0) then 1 else 0
  let quote := s.readU64 (ctx + 16) + 16 + i * 16
  let price := s.readU64 (quote + 0)
  let qty := s.readU64 (quote + 8)
  0 < price.toNat ∧ price ≤ MAX_PRICE ∧ 0 < qty.toNat ∧ qty ≤ maxQty ∧
    (limit ≠ 0 → buy ≠ 0 → price ≤ limit) ∧ (limit ≠ 0 → buy = 0 → limit ≤ price)
/-- The statement of one loop step (see `settleMatcherOffersLoop_leg_step`). -/
def MatcherLoopStep (dData takerData lpData ctx : Ptr) (i : UInt64) (s post : SvmState) : Prop :=
  ((i < MAX_LEGS ∧ i < s.readU64 (ctx + 24)) → MatcherLegFacts s ctx i ∧ ∃ sNext : SvmState,
        (let argsBuf := s.readU64 (ctx + 32)
         let ixPtr := s.readU64 (ctx + 0)
         let mode := s.readU8 (ixPtr + (2 + i * 18))
         let takerIsLong := s.readU8 (ixPtr + (2 + i * 18 + 1))
         let limitPrice := s.readU64 (ixPtr + (2 + i * 18 + 10))
         let mkt := s.readU64 (s.readU64 (ctx + 8) + i * 8)
         let execPrice := s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 0)
         let fillQty := s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 8)
         let sA := ((((s.writeU64 (argsBuf + 0) (AccountView.keyPtr mkt)).writeU64 (argsBuf + 8)
           mode.toUInt64).writeU8 (argsBuf + 9) (if limitPrice != 0 then 1 else 0)).writeU64
           (argsBuf + 16) fillQty).writeU64 (argsBuf + 24) execPrice
         (mode = 4 ∧ tradeNettedCore dData (AccountView.dataPtr mkt)
            (if takerIsLong != 0 then takerData else lpData)
            (if takerIsLong != 0 then lpData else takerData) argsBuf sA = .ok () sNext) ∨
         (mode ≠ 4 ∧ tradeCore dData (AccountView.dataPtr mkt)
            (if takerIsLong != 0 then takerData else lpData)
            (if takerIsLong != 0 then lpData else takerData) argsBuf sA = .ok () sNext)) ∧
        settleMatcherOffersLoop dData takerData lpData ctx (i + 1) sNext = .ok () post) ∧
    (¬ (i < MAX_LEGS ∧ i < s.readU64 (ctx + 24)) → post = s)
/-- **One step of the Op 23 settlement loop.** If the loop runs from visit state `s` and leg `i` is
inside the loop guard, then leg `i`'s matcher quote satisfies `MatcherLegFacts`, and `tradeCore`
(`tradeNettedCore` for `mode = 4`) is called on the exact argument buffer
`[mktKey, mode, allowWideClose = (limitPrice ≠ 0), qty = fillQty, execPrice]`. The rest of the loop
runs from the state that call produced. -/
theorem settleMatcherOffersLoop_leg_step {dData takerData lpData ctx : Ptr} {i : UInt64} {s post : SvmState}
    (h : settleMatcherOffersLoop dData takerData lpData ctx i s = .ok () post) :
    MatcherLoopStep dData takerData lpData ctx i s post := by
  unfold MatcherLoopStep
  rw [settleMatcherOffersLoop] at h
  svm_symexec +split h using [TypedTradeAndLiqSpecs.matcherLeg_valid]
  rotate_left 2
  · exact ⟨fun hh => absurd hh.2 hc_1, fun _ => hpost⟩
  · exact ⟨fun hh => absurd hh.1 hc, fun _ => hpost⟩
  all_goals
    obtain ⟨⟨⟩, sN, hT, hN⟩ := (bind_ok_iff ..).mp h
    subst_vars
    refine ⟨fun _ => ⟨⟨UInt64.lt_iff_toNat_lt.mp hvalidateMatcherLeg_3, hvalidateMatcherLeg_4,
      UInt64.lt_iff_toNat_lt.mp hvalidateMatcherLeg_5, hvalidateMatcherLeg_6, by simpa using hvalidateMatcherLeg_7,
      by simpa using hvalidateMatcherLeg_8⟩, sN, ?_, hN⟩, fun hn => absurd ⟨hc, hc_1⟩ hn⟩
    first | exact Or.inl ⟨hc_2, hT⟩ | exact Or.inr ⟨hc_2, hT⟩
private theorem cc_twmUnpack {input : Ptr} {β : Type} {f : _ → SolanaM β} {s s' : SvmState} {r : β}
    (h : (Percolator.Core.TradeAndLiqOps.TradeWithMatcherPrefixAccs.unpack input >>= f) s = .ok r s') :
    ∃ n, Percolator.Core.TradeAndLiqOps.TradeWithMatcherPrefixAccs.unpack input s = .ok n s ∧ f n s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := ⟨PureM.bind (PeelFrameAuto.instUnpack6 input _).pureM fun _ => PureM.pure _⟩) h
private theorem cc_clock {β : Type} {f : UInt64 → SolanaM β} {s s' : SvmState} {r : β}
    (h : (Percolator.Core.Kernels.getClockSlot >>= f) s = .ok r s') : (LeanSVM.getClockSlot >>= f) s = .ok r s' := by
  obtain ⟨v, t, h1, h2⟩ := (bind_ok_iff ..).mp h
  exact (bind_ok_iff ..).mpr ⟨v, t, (kernelClock_iff v s t).mp h1, h2⟩
private theorem cc_prep {β : Type} {a b i : Ptr} {f : Ptr → SolanaM β} {s s' : SvmState} {r : β}
    (h : (prepMatcherOffersLoop a b i >>= f) s = .ok r s') :
    ∃ x t, prepMatcherOffersLoop a b i s = .ok x t ∧ f x t = .ok r s' := (bind_ok_iff ..).mp h
/-- **F-12 (Op 23 binds `limit` and `buy`).** A successful compiled `handleTradeWithMatcher` unpacks its
accounts, bounds `k` by the instruction byte, validates the matcher header (`afterCpi`, the state after the
matcher CPI, is tied through `validateMatcherHeader`), writes the settlement context
`ctxBuf = s.stackSp − 40 − 64 − 416 − 56` (`+0 = ix.ptr`, `+16 = matcher data`, `+24 = k`) and runs the
loop from `settlePre`. Because `settlePre.readU64 (ctxBuf + 24) = k ≥ 1`, leg `0` runs, and
`MatcherLoopStep` (proved by `settleMatcherOffersLoop_leg_step` for *every* visit state of the loop)
gives, per leg, the instruction-byte-derived `buy` direction, `execPrice` respecting `limitPrice`
(`buy → execPrice ≤ limitPrice`, `¬buy → execPrice ≥ limitPrice`, when `limitPrice ≠ 0`),
`0 < fillQty ≤ maxQty`, `0 < execPrice ≤ MAX_PRICE`, and the exact `tradeCore` argument buffer. -/
theorem handleTradeWithMatcher_binds_limit_and_buy {input : Ptr} {s post : SvmState}
    (hLo : 700 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hNe : s.stackSp - 40 ≠ 0)
    (h : handleTradeWithMatcher input s = .ok () post) :
    ∃ (dex taker owner lp prog mctx : AccountView) (n first : UInt64) (ix : LeanSVM.ByteSlice)
      (pid : Ptr) (oix : LeanSVM.ByteSlice) (oprog : Ptr) (k : UInt64) (ctxBuf : Ptr)
      (afterCpi hdrSt settlePre : SvmState), Input.parseIxOnly input s = .ok (n, first, ix, pid) s ∧
      k = (s.readU8 (ix.ptr + 1)).toUInt64 ∧ 1 ≤ k ∧ k ≤ MAX_LEGS ∧
      Percolator.Core.TradeAndLiqOps.TradeWithMatcherPrefixAccs.unpack input s =
        .ok (dex, taker, owner, lp, prog, mctx, oix, oprog) s ∧ validateMatcherHeader (AccountView.dataPtr mctx)
        (s.readU64 (AccountView.dataPtr mctx + MatcherRetHeader.seqOff) + 1) afterCpi = .ok () hdrSt ∧
      ctxBuf = s.stackSp - 40 - 64 - 416 - 56 ∧ settlePre.readU64 (ctxBuf + 0) = ix.ptr ∧
      settlePre.readU64 (ctxBuf + 16) = AccountView.dataPtr mctx ∧
      settlePre.readU64 (ctxBuf + 24) = k ∧ (0 : UInt64) < settlePre.readU64 (ctxBuf + 24) ∧
      MatcherLoopStep (AccountView.dataPtr dex) (AccountView.dataPtr taker) (AccountView.dataPtr lp)
        ctxBuf 0 settlePre post ∧ settleMatcherOffersLoop (AccountView.dataPtr dex) (AccountView.dataPtr taker)
        (AccountView.dataPtr lp) ctxBuf 0 settlePre = .ok () post := by
  unfold handleTradeWithMatcher at h
  svm_symexec +split h using [cc_twmUnpack, Percolator.Core.Kernels.pubkeyIsZero, cc_clock, cc_prep,
    LeanSVM.Verify.isNonDupAcc]
  all_goals
    peel h with _ afterCpi hCpi
    peel h with _ hdrSt hHeader
    iterate 8 peel h with _ _ _
    svm_symexec h
    obtain ⟨-, hSpCk, -⟩ := getClockSlot_ok_spec _ s _ (by omega) hNe hgetClockSlot
    have hCtx : ctxBuf = s.stackSp - 40 - 64 - 416 - 56 := by simp only [*, withStackSp_stackSp]
    have hNW : ctxBuf.toNat + 40 ≤ 2 ^ 64 := hCtx ▸ by u64_arith
    have rb : w₅.readU64 (ctxBuf + 24) = (s.readU8 (ix.ptr + 1)).toUInt64 := by svm_frame_close
    refine ⟨_, _, _, _, _, _, n, _, ix, progId, _, _, _, ctxBuf, afterCpi, hdrSt, w₅, hparse, rfl, hreq_1.1, hreq_1.2,
      hunpack, hHeader, hCtx, ?_, ?_, rb, rb ▸ UInt64.lt_of_lt_of_le (by decide) hreq_1.1,
      settleMatcherOffersLoop_leg_step h, h⟩
    all_goals svm_frame_close
/-- Exact compiled trade-fee formula (`computeMarginReq`): `⌈⌈qty·mark / POS_SCALE⌉ · bps / BPS_DEN⌉`
(and `0` for a zero quantity). -/
theorem computeMarginReq_exact (effQty markPrice bps r : UInt64) (s s' : SvmState)
    (hsp : 16 ≤ s.stackSp.toNat) (h : computeMarginReq effQty markPrice bps s = .ok r s') : (effQty = 0 ∧ r = 0) ∨
    (effQty ≠ 0 ∧ r.toNat = (((effQty.toNat * markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * bps.toNat +
        BPS_DEN.toNat - 1) / BPS_DEN.toNat) := by
  unfold computeMarginReq at h
  svm_symexec +split h
  · exact Or.inl ⟨hc, hret⟩
  · exact Or.inr ⟨hc, by rw [hret, hmulDiv_2_1, hmulDiv_2]⟩
/-- Exact compiled spread clamp (`applyExecSpread` with `clampSpread = true`): a successful call with a
non-zero `execPrice ≠ markPrice` satisfies `|execPrice − markP| ≤ ⌊markP · (imBps − mmBps) / BPS_DEN⌋`,
with `markP`, `imBps`, `mmBps` read from the market at the call state `s`. -/
theorem applyExecSpread_clamp_band (mData fL fS qty execPrice : UInt64) (s s' : SvmState) (hsp : 8 ≤ s.stackSp.toNat)
    (h : applyExecSpread mData fL fS qty execPrice true s = .ok () s') :
    execPrice = 0 ∨ execPrice = (Market.read s mData).markPrice ∨
    (if execPrice > (Market.read s mData).markPrice then execPrice - (Market.read s mData).markPrice
      else (Market.read s mData).markPrice - execPrice).toNat ≤ (Market.read s mData).markPrice.toNat *
        ((Market.read s mData).imBps - (Market.read s mData).mmBps).toNat / BPS_DEN.toNat := by
  unfold applyExecSpread at h
  svm_symexec +split h 8
  · exact Or.inl hc
  · exact Or.inr (Or.inl hc_1)
  · exact Or.inr (Or.inr (hmulDiv_2 ▸ UInt64.le_iff_toNat_le.mp hreq))
private theorem cc_tradeUnpack {input : Ptr} {β : Type} {f : _ → SolanaM β} {s s' : SvmState} {r : β}
    (h : (Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack input >>= f) s = .ok r s') :
    ∃ n, Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack input s = .ok n s ∧ f n s = .ok r s' := by
  refine SvmPeel.bind_pureM_ok (hm := ⟨?_⟩) h
  unfold Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack
  exact PureM.bind (PureM.parse6 input) fun ⟨_, _, _, _, _, _, _, _⟩ => (PureOp.instBind (m := requireNonDup _ _)).pureM
/-- **F-12 (Op 11, argument wiring only — no band, no fee bound).** A successful compiled `handleTrade` reads
`mode`, `qty`
and `execPrice` from the instruction bytes (`execPrice = 0` when the instruction is shorter than 18 bytes,
which disables the spread), rejects `execPrice > MAX_PRICE`, and calls `tradeCore`
(`tradeNettedCore` for `mode = 4`) on an argument buffer carrying `allowWideClose = 1`,
`qty` and `execPrice`. Hence `applyExecSpread` is invoked with `clampSpread = false` in mode 1
(`allowWideClose ≠ 0`), and with the default clamp (`applyExecSpread_clamp_band`) in the open and
hand-off arms. The fee is `computeMarginReq` (`computeMarginReq_exact`). This theorem itself states only the
argument buffer wiring and the dispatch to `tradeCore` / `tradeNettedCore`. The band and fee facts are the
separate theorems named above. -/
theorem handleTrade_arg_wiring {input : Ptr} {s post : SvmState}
    (hLo : 128 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleTrade input s = .ok () post) :
    ∃ (dex mkt pflL ownerL pflS ownerS : AccountView) (ix : LeanSVM.ByteSlice) (pid args : Ptr) (sA : SvmState),
      Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack input s =
        .ok (dex, mkt, pflL, ownerL, pflS, ownerS, ix, pid) s ∧ 10 ≤ ix.len.toNat ∧ args = s.stackSp - 8 - 40 - 40 ∧
      (if ix.len ≥ 18 then s.readU64 (ix.ptr + 10) else 0) ≤ MAX_PRICE ∧
      sA.stackSp = args ∧ sA.readU8 (args + 8) = s.readU8 (ix.ptr + 1) ∧
      sA.readU8 (args + 9) = 1 ∧ sA.readU64 (args + 16) = s.readU64 (ix.ptr + 2) ∧
      sA.readU64 (args + 24) = (if ix.len ≥ 18 then s.readU64 (ix.ptr + 10) else 0) ∧ ((s.readU8 (ix.ptr + 1) = 4 ∧
          tradeNettedCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL)
            (AccountView.dataPtr pflS) args sA = .ok () post) ∨ (s.readU8 (ix.ptr + 1) ≠ 4 ∧
          tradeCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL)
            (AccountView.dataPtr pflS) args sA = .ok () post)) := by
  unfold handleTrade at h
  svm_symexec +split h using [cc_tradeUnpack]
  all_goals
    have hB : args = s.stackSp - 8 - 40 - 40 := by simp only [*, writeU64_stackSp, withStackSp_stackSp]
    have hNW : args.toNat + 40 ≤ 2 ^ 64 := hB ▸ by u64_arith
    have hM : s₁₁.readU8 (args + 8) = s.readU8 (ix.ptr + 1) := by
      simp [hs₁₁, SvmState.readU8, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
        UInt64.add_assoc]
    refine ⟨_, _, _, _, _, _, _, _, args, s₁₅, hunpack, UInt64.le_iff_toNat_le.mp hreq, hB,
      by simpa only [hc, ↓reduceIte] using hreq_1, by simp only [*, writeU64_stackSp, writeU8_stackSp,
        withStackSp_stackSp], hM ▸ by svm_frame_close, by svm_frame_close, by svm_frame_close, ?_, ?_⟩
    · simp only [hc, ↓reduceIte]
      svm_frame_close
    · first | exact Or.inl ⟨hc_2, h⟩ | exact Or.inr ⟨hc_2, h⟩
/-! ### `tradeCore` open arm (`mode = 0`): the exec-price spread clamp -/
/-- The open-arm (`mode = 0`) spread facts of `tradeCore`, in terms of the compiled chain: the clock read,
the two leg allocations, the two settles (named by their execution equations), then the exec-price spread
step `applyExecSpread` (default clamp) on the market at the call state `s15`: either `execPrice = 0`
(no spread), `execPrice = markP`, or `|execPrice − markP| ≤ ⌊markP · (imBps − mmBps) / BPS_DEN⌋`. -/
def Mode0Spread (d m pL pS args : Ptr) (s : SvmState) : Prop :=
  ∃ (curSlot : UInt64) (sCk s12 s13 s14 s15 sS' : SvmState) (slotL slotS r1 r2 : UInt64),
    Percolator.Core.Kernels.getClockSlot s = .ok curSlot sCk ∧
    findOrAllocLegSlot pL (s.readU64 (args + TradeArgs.mktKeyOff)) (Market.read sCk m).marketId sCk = .ok slotL s12 ∧
    findOrAllocLegSlot pS (s.readU64 (args + TradeArgs.mktKeyOff)) (Market.read sCk m).marketId s12 = .ok slotS s13 ∧
    settleAndRefreshLeg d m pL slotL curSlot false s13 = .ok r1 s14 ∧
    settleAndRefreshLeg d m pS slotS curSlot false s14 = .ok r2 s15 ∧ StackRoom s15 16 ∧
    applyExecSpread m pL pS (s.readU64 (args + TradeArgs.qtyOff))
      (s.readU64 (args + TradeArgs.execPriceOff)) true s15 = .ok () sS' ∧
    (s.readU64 (args + TradeArgs.execPriceOff) = 0 ∨
      s.readU64 (args + TradeArgs.execPriceOff) = (Market.read s15 m).markPrice ∨
      (if s.readU64 (args + TradeArgs.execPriceOff) > (Market.read s15 m).markPrice then
          s.readU64 (args + TradeArgs.execPriceOff) - (Market.read s15 m).markPrice
        else (Market.read s15 m).markPrice - s.readU64 (args + TradeArgs.execPriceOff)).toNat ≤
        (Market.read s15 m).markPrice.toNat *
          ((Market.read s15 m).imBps - (Market.read s15 m).mmBps).toNat / BPS_DEN.toNat)
/-- **F-12 (open arm of `tradeCore`).** For a successful compiled `tradeCore` with `mode = 0` on valid
accounts, the exec-price spread step is the default-clamped `applyExecSpread` on the market at the
call state `sS` (after both legs were allocated and settled): either `execPrice = 0` (no spread),
`execPrice = markP`, or `|execPrice − markP| ≤ ⌊markP · (imBps − mmBps) / BPS_DEN⌋`. -/
theorem tradeCore_mode0_spread_band {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS)
    {s s' : SvmState} (hSp : StackRoom s 800) (hMode : s.readU8 (args + TradeArgs.modeOff) = 0)
    (h : tradeCore d m pL pS args s = .ok () s') : Mode0Spread d m pL pS args s := by
  unfold Mode0Spread
  unfold tradeCore at h
  svm_symexec h using [cc_clock, checkOracleFresh]
  peel h with slotL s12 hAllocL
  obtain ⟨hiL, -, -, -, -, -, sp12, -⟩ := findOrAllocLegSlot_pres qf.pfL _ _ hAllocL
  peel h with slotS s13 hAllocS
  obtain ⟨hiS, -, -, -, -, -, sp13, -⟩ := findOrAllocLegSlot_pres qf.pfS _ _ hAllocS
  have hSp13 := InvMkt.sr_of_sp (InvMkt.sr_of_sp (hstack.room_after (need := 760) hSp) sp12) sp13
  svm_symexec h
  peel h with r1 s14 hSetL
  have frL := settleAndRefreshLeg_frame qf.pfL hiL (hSp13.mono (by omega)) hSetL
  have hSp14 := frL.stack.room_after (need := 704) hSp13
  peel h with r2 s15 hSetS
  have frS := settleAndRefreshLeg_frame qf.pfS hiS (hSp14.mono (by omega)) hSetS
  have hRoom : StackRoom s15 16 := frS.stack.room_after (hSp14.mono (by decide))
  peel h with ⟨⟩ s16 hSpr
  exact ⟨_, _, s12, s13, s14, s15, s16, slotL, slotS, r1, r2, (kernelClock_iff _ _ _).mpr hgetClockSlot, hAllocL,
    hAllocS, hSetL, hSetS, hRoom, hSpr,
    applyExecSpread_clamp_band _ _ _ _ _ _ _ (Nat.le_trans (by decide) hRoom.1) hSpr⟩
/-- **F-12 (Op 11, open arm end-to-end).** The arguments used by the selected Core call to produce
`post` carry the instruction mode, quantity, and execution price. In mode `0`, `Mode0Spread` identifies
the successful `applyExecSpread` call on that execution prefix and gives the price band at its call state. -/
theorem handleTrade_open_arm_spread_band {input : Ptr} {s post : SvmState}
    (hLo : 1000 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hQF : ∀ (dex mkt pflL ownerL pflS ownerS : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack input s =
        .ok (dex, mkt, pflL, ownerL, pflS, ownerS, ix, pid) s →
      QuadFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL)
        (AccountView.dataPtr pflS)) (h : Percolator.Core.TradeAndLiqOps.handleTrade input s = .ok () post) :
    ∃ (dex mkt pflL ownerL pflS ownerS : AccountView) (ix : LeanSVM.ByteSlice) (pid args : Ptr) (sA : SvmState),
      Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack input s =
        .ok (dex, mkt, pflL, ownerL, pflS, ownerS, ix, pid) s ∧
      args = s.stackSp - 8 - 40 - 40 ∧
      sA.readU8 (args + TradeArgs.modeOff) = s.readU8 (ix.ptr + 1) ∧
      sA.readU64 (args + TradeArgs.qtyOff) = s.readU64 (ix.ptr + 2) ∧
      sA.readU64 (args + TradeArgs.execPriceOff) = (if ix.len ≥ 18 then s.readU64 (ix.ptr + 10) else 0) ∧
      ((s.readU8 (ix.ptr + 1) = 4 ∧
          tradeNettedCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL)
            (AccountView.dataPtr pflS) args sA = .ok () post) ∨
        (s.readU8 (ix.ptr + 1) ≠ 4 ∧
          tradeCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL)
            (AccountView.dataPtr pflS) args sA = .ok () post)) ∧
      (s.readU8 (ix.ptr + 1) = 0 →
        Mode0Spread (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL)
          (AccountView.dataPtr pflS) args sA) := by
  obtain ⟨_, _, _, _, _, _, _, _, args, sA, hU, -, hargs, -, hSpA, hM8, -, hQty, hPrice, hCore⟩ :=
    handleTrade_arg_wiring (by omega) hHi h
  refine ⟨_, _, _, _, _, _, _, _, args, sA, hU, hargs, hM8, hQty, hPrice, hCore, fun hmode => ?_⟩
  have hSp800 : StackRoom sA 800 := ⟨hSpA ▸ hargs ▸ by u64_arith, hSpA ▸ hargs ▸ by u64_arith⟩
  rcases hCore with ⟨h4, -⟩ | ⟨-, hTC⟩
  · exact absurd (hmode.symm.trans h4) (by decide)
  · exact tradeCore_mode0_spread_band (hQF _ _ _ _ _ _ _ _ hU) hSp800 (hM8.trans hmode) hTC
section P05
open Percolator.Verify.TypedLiqPhases
/-- **P0.5 (compiled ADL body): wind-down iff the exact ADL-floor guard.** For a successful compiled
active-market ADL body `adlActive m side rawClose` entered on a `STATUS_ACTIVE` market `M`, there is the exact
proportional-OI quantity `effProp` (compiled `proportionalOiForRawU64`) such that the market ends in
`STATUS_WINDDOWN` **if and only if** the compiled guard `AdlFloorGuard` holds, i.e.
`(eff = minOi ∧ sameSideRem > 0) ∨ (eff < minOi ∧ (rL' > 0 ∧ adlL < ADL_MIN ∨ rS' > 0 ∧ adlS < ADL_MIN))`.
When it holds, only the liquidated leg was closed (`WdArm`). Otherwise the market is still `STATUS_ACTIVE` and
the `ADL_MIN` healthy-leg invariant `ActArm` holds. -/
theorem adlActive_winddown_iff_adl_guard {m : Ptr} (hv : SpanValid m Market.size) (side : UInt8)
    (rawClose : UInt64) {s1 s' : SvmState} (hSp : StackRoom s1 48)
    (hAct : (Market.read s1 m).status = STATUS_ACTIVE) (h : adlActive m side rawClose s1 = .ok () s') :
    ∃ effProp : UInt64, effProp.toNat =
      (let oi := if side = SIDE_LONG then (Market.read s1 m).oiLong else (Market.read s1 m).oiShort
       let raw := if side = SIDE_LONG then (Market.read s1 m).rawBasisLong else (Market.read s1 m).rawBasisShort
       if oi = 0 ∨ raw = 0 then 0 else if oi = raw then min rawClose.toNat oi.toNat
         else Percolator.Core.Kernels.Specs.propClampNat rawClose.toNat oi.toNat raw.toNat oi.toNat) ∧
      ((Market.read s' m).status = STATUS_WINDDOWN ↔ AdlFloorGuard (Market.read s1 m) side rawClose effProp) ∧
      (AdlFloorGuard (Market.read s1 m) side rawClose effProp →
        WdArm side rawClose (Market.read s1 m) (Market.read s' m)) ∧
      (¬ AdlFloorGuard (Market.read s1 m) side rawClose effProp →
        (Market.read s' m).status = STATUS_ACTIVE ∧ ActArm side (Market.read s' m)) := by
  obtain ⟨e, he, hWd, hA, -⟩ := cb_act_spec hv side rawClose hSp h
  have hne : STATUS_ACTIVE ≠ STATUS_WINDDOWN := by decide
  refine ⟨e, he, ⟨fun hw => Classical.byContradiction fun hn => hne ((hAct ▸ (hA hn).1).symm.trans hw),
    fun g => (hWd g).1⟩, hWd, fun hn => ⟨(hA hn).1.trans hAct, (hA hn).2⟩⟩
/-- **P0.5 (compiled mode-0 phase): wind-down iff the exact ADL-floor guard.** For a successful compiled
`mode0Phase` (ADL body, then debit and free of the victim leg) entered on a `STATUS_ACTIVE` market `M`, there
is the exact proportional-OI quantity `effProp` such that the market ends in `STATUS_WINDDOWN` **if and only
if** `AdlFloorGuard M side rawClose effProp` — the compiled `belowFloor` test, covering both the
`eff = minOi ∧ sameSideRem > 0` equality edge and the `< ADL_MIN` ratio check on either surviving side. When it
holds, only the liquidated leg is closed (`WdArm`: `closeSingleLegSide`, opposite side untouched). Otherwise
the market stays `STATUS_ACTIVE` and the `ADL_MIN` healthy-leg invariant `ActArm` holds. -/
theorem mode0_winddown_iff_adl_guard {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (side : UInt8) (rawClose curSlot : UInt64) {s s' : SvmState}
    (hSp : StackRoom s 128) (hAct : (Market.read s m).status = STATUS_ACTIVE)
    (h : mode0Phase m p slotIdx side rawClose curSlot s = .ok () s') :
    ∃ effProp : UInt64, effProp.toNat =
      (let oi := if side = SIDE_LONG then (Market.read s m).oiLong else (Market.read s m).oiShort
       let raw := if side = SIDE_LONG then (Market.read s m).rawBasisLong else (Market.read s m).rawBasisShort
       if oi = 0 ∨ raw = 0 then 0 else if oi = raw then min rawClose.toNat oi.toNat
         else Percolator.Core.Kernels.Specs.propClampNat rawClose.toNat oi.toNat raw.toNat oi.toNat) ∧
      ((Market.read s' m).status = STATUS_WINDDOWN ↔ AdlFloorGuard (Market.read s m) side rawClose effProp) ∧
      (AdlFloorGuard (Market.read s m) side rawClose effProp →
        WdArm side rawClose (Market.read s m) (Market.read s' m)) ∧
      (¬ AdlFloorGuard (Market.read s m) side rawClose effProp →
        (Market.read s' m).status = STATUS_ACTIVE ∧ ActArm side (Market.read s' m)) := by
  unfold mode0Phase at h
  replace h := HandlerStepAuto.step_get (Market.get_status_ok_iff _) h
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨winddown, h⟩ | ⟨-, h⟩
  · exact absurd (hAct.symm.trans (beq_iff_eq.mp winddown)) (by decide)
  · peel h with _ mid run
    obtain ⟨_, -, -, -, hSt⟩ := cb_act_spec pf.vm side rawClose (hSp.mono (by decide)) run
    obtain ⟨u, s1, hk1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨-, -, ⟨a, hM1⟩, -⟩ := debitLegRaw_preserves_inv pf hi mid s1
      (hSt.room_after (hSp.mono (by decide))) hk1
    have hM : Market.read s' m = {Market.read mid m with activeLegs := a} :=
      ((freeLegIfEmpty_preserves_lockedMm pf hi s1 s' h2).2.2.2.1).trans hM1
    rw [hM]
    exact adlActive_winddown_iff_adl_guard pf.vm side rawClose (hSp.mono (by decide)) hAct run
end P05
end Percolator.Verify.TypedCoreExactRules
/-! Hygiene (no unconstrained existentials, strictly standard axioms) for this file's namespace. -/
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCoreExactRules."
