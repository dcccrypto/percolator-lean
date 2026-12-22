import Percolator.Core.Proofs.LiquidateDslHelpers
import Percolator.Core.Proofs.TradeOpenGuards
import Percolator.Verify.AbstractTradeAndLiqSpecs
import Percolator.Verify.AbstractKernelSpecs
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Core.Proofs.LiquidateDslPreFacts

Oracle freshness, `liqLegMmNat` equivalence, and exact SPL token custody flow (`LiqSplMem` →
`liqSplFlow`) for Op 12 (`IxOp.liquidate`, `Impl.handleLiquidateDsl`).
-/
namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Math
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.MathSpecs (StackStep StackRoom)
open LeanSVM.Verify.SymExec
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs
  (PFrame Ctx legLayout marginAdlFloorNat marginReqNat adlDustNat)
open Percolator.Verify.AbstractVaultSpecs (TokenEffectGen tok_commit VaultTokenFields)
open Percolator.Core.Proofs.LiqHelpers

/-! ### 1. Oracle Freshness & Pure Nat Helpers -/

theorem checkOracleFresh_nat {mData curSlot : UInt64} {s t : SvmState}
    (h : checkOracleFresh mData curSlot s = .ok () t) :
    t = s ∧
    curSlot.toNat - (Market.read s mData).lastOracleSlot.toNat ≤
      (Market.read s mData).maxStaleness.toNat := by
  unfold checkOracleFresh at h
  obtain ⟨lastSlot, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hLast, hS1⟩ := (loadU64_ok_iff ..).mp h1
  subst s1
  obtain ⟨maxStale, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hMax, hS2⟩ := (loadU64_ok_iff ..).mp h2
  subst s2
  obtain ⟨hReq, hEq⟩ := (require_ok_iff ..).mp h
  refine ⟨hEq, ?_⟩
  have hLe : (if curSlot ≥ lastSlot then curSlot - lastSlot else 0) ≤ maxStale := by
    simpa using hReq
  have hLeNat := UInt64.le_iff_toNat_le.mp hLe
  change curSlot.toNat - (s.readU64 (mData + Market.lastOracleSlotOff)).toNat ≤
    (s.readU64 (mData + Market.maxStalenessOff)).toNat
  rw [← hLast, ← hMax]
  by_cases hGe : lastSlot ≤ curSlot
  · simp only [ge_iff_le, hGe, ↓reduceIte] at hLeNat
    rwa [UInt64.toNat_sub_of_le _ _ hGe] at hLeNat
  · have hLt : curSlot.toNat < lastSlot.toNat := by
      have : ¬ (lastSlot.toNat ≤ curSlot.toNat) := fun hle => hGe (UInt64.le_iff_toNat_le.mpr hle)
      omega
    omega

theorem ceilDiv_eq_div_pos {num den : Nat} (hd : 0 < den) :
    ceilDiv num den = (num + den - 1) / den := by
  unfold ceilDiv
  by_cases h0 : num = 0
  · subst h0
    simp only [true_or, ↓reduceIte, Nat.zero_add]
    exact (Nat.div_eq_of_lt (by omega)).symm
  · have hNe : ¬ (num = 0 ∨ den = 0) := by omega
    simp only [hNe, ↓reduceIte]

theorem liqLegMmNat_eq_marginAdlFloor (m : Market) (side : UInt8) (rawB : UInt64)
    (hSide : side ≠ SIDE_FLAT) (hRaw : 0 < rawB) :
    let eff := liqEffQtyCeilNat m side rawB
    let oi := if side = SIDE_LONG then m.oiLong.toNat else m.oiShort.toNat
    let raw := if side = SIDE_LONG then m.rawBasisLong.toNat else m.rawBasisShort.toNat
    let m0 := marginAdlFloorNat eff oi raw m.markPrice.toNat m.mmBps.toNat m.minMm.toNat
    liqLegMmNat m side rawB = if m0 < m.minMm.toNat then m.minMm.toNat else m0 := by
  dsimp only
  unfold liqLegMmNat marginAdlFloorNat marginReqNat adlDustNat
  have hRawPos : 0 < rawB.toNat := UInt64.lt_iff_toNat_lt.mp hRaw
  let eff := liqEffQtyCeilNat m side rawB
  let oi := if side = SIDE_LONG then m.oiLong.toNat else m.oiShort.toNat
  let raw := if side = SIDE_LONG then m.rawBasisLong.toNat else m.rawBasisShort.toNat
  by_cases hE0 : eff = 0
  · simp only [eff] at hE0
    simp only [hSide, hRawPos, hE0, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    have hZ : Nat.max 0 m.minMm.toNat = m.minMm.toNat := Nat.max_eq_right (Nat.zero_le _)
    rw [hZ]
    by_cases hMin : 0 < m.minMm.toNat
    · simp [hMin]
    · have : m.minMm.toNat = 0 := by omega
      simp [this]
  · simp only [eff] at hE0
    simp only [hE0, ↓reduceIte]
    have hPs : 0 < POS_SCALE.toNat := by decide
    have hBd : 0 < BPS_DEN.toNat := by decide
    rw [ceilDiv_eq_div_pos hPs, ceilDiv_eq_div_pos hBd]
    have hDust : (if raw = 0 ∨ oi ≥ raw then 0 else (eff - 1) / 2_000_000 + 1) =
        (if raw = 0 ∨ raw ≤ oi ∨ False then 0 else (eff - 1) / 2_000_000 + 1) := by
      simp [ge_iff_le]
    have hNotEq :
        (eff * m.markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat =
          (eff * m.markPrice.toNat + 1000000 - 1) / 1000000 := rfl
    have hReqEq :
        ((eff * m.markPrice.toNat + 1000000 - 1) / 1000000 * m.mmBps.toNat + BPS_DEN.toNat - 1) /
          BPS_DEN.toNat =
        ((eff * m.markPrice.toNat + 1000000 - 1) / 1000000 * m.mmBps.toNat + 10000 - 1) / 10000 := rfl
    simp only [eff, oi, raw] at hDust hNotEq hReqEq ⊢
    rw [hNotEq, hReqEq, hDust]
    simp only [hSide, hRawPos, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    have hMaxEq (x : Nat) :
        (x.max m.minMm.toNat).max m.minMm.toNat =
          if max m.minMm.toNat x < m.minMm.toNat then m.minMm.toNat else max m.minMm.toNat x := by
      have h1 : x.max m.minMm.toNat = max m.minMm.toNat x := Nat.max_comm _ _
      have h2 : m.minMm.toNat ≤ max m.minMm.toNat x := Nat.le_max_left _ _
      rw [h1, ite_eq_right (Nat.not_lt.mpr h2)]
      exact Nat.max_eq_left h2
    exact hMaxEq _

/-! ### 2. Exact SPL Token Custody Flow (`LiqSplMem` → `liqSplFlow`) -/

/-- Memory-level SPL token transfer invariant between `b.sPre` and post-fee state `sM`
    (covering both `fee = 0` no-CPI and `0 < fee` signed SPL v1 transfer). -/
def LiqSplMem {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid 7) (fee : UInt64) (sM : SvmState) : Prop :=
  (fee = 0 ∧ ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → b.inDirtySlots [5, 3] x → sM.mem x = b.sPre.mem x) ∨
  (0 < fee ∧ ∃ sF, TokenEffectGen b 5 3 4 5 fee sF sM)

private theorem splAmount_zero_of_data_size_zero {a : ChainAcct} (h : a.data.size = 0) :
    a.splAmount = 0 := by
  have hEmp : a.data = ByteArray.empty := by
    cases hD : a.data with
    | mk arr =>
      have hSz : arr.size = 0 := by
        simpa [hD, ByteArray.size] using h
      exact congrArg ByteArray.mk (Array.eq_empty_of_size_eq_zero hSz)
  unfold ChainAcct.splAmount
  rw [hEmp]
  rfl

theorem liqSplFlow_of_mem {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {fee : UInt64} {sM sPost : SvmState}
    (b : TxSlotBundle c ms sg ix pid 7) (bN : TxSlotBundle c ms sg ix pid n)
    (nd7 : ∀ i : Fin 7, b.nonDup i = true)
    (hVaultLive : VaultLive c ms)
    (hSplM : LiqSplMem b fee sM)
    (hTailNoSpl : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → b.inDirtySlots [5, 3] x →
      sPost.mem x = sM.mem x)
    (l : List Nat) (hl : ∀ j ∈ l, j < n) (hNo53 : 5 ∉ l ∧ 3 ∉ l)
    (hNdKeys : (ms.map TxAccMeta.key).Nodup)
    (hFrameNo53 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ bN.inDirtySlots l x → ¬ b.inDirtySlots [5, 3] x → sPost.mem x = bN.sPre.mem x) :
    liqSplFlow c (commitTx c ms sg sPost) (b.key 5) (b.key 3) fee := by
  rcases hSplM with ⟨hF0, hUnchM⟩ | ⟨hFPos, sF, eff⟩
  · subst hF0
    have hFrameAll : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ bN.inDirtySlots l x → sPost.mem x = bN.sPre.mem x := by
      intro x hLo hNotL
      by_cases hIn53 : b.inDirtySlots [5, 3] x
      · exact (hTailNoSpl x hLo hIn53).trans (hUnchM x hLo hIn53)
      · exact hFrameNo53 x hLo hNotL hIn53
    have hNeSlot : ∀ (target : Fin 7), target.val ∈ ([5, 3] : List Nat) →
        ∀ i : Fin n, i.val ∈ l → b.key target ≠ bN.key i := by
      intro target ht i hi hEq
      have hTlt : target.val < ms.length := Nat.lt_of_lt_of_le target.isLt b.hLen
      have hIlt : i.val < ms.length := Nat.lt_of_lt_of_le i.isLt bN.hLen
      have hMapEq : (ms.map TxAccMeta.key)[target.val]'(by simpa) =
          (ms.map TxAccMeta.key)[i.val]'(by simpa) := by
        simpa [TxSlotBundle.key, TxSlotBundle.accMeta] using hEq
      have hIdxEq : target.val = i.val := Classical.byContradiction fun hNe => by
        have hPw := List.pairwise_iff_getElem.mp hNdKeys
        rcases Nat.lt_or_gt_of_ne hNe with hLt | hGt
        · exact hPw target.val i.val (by simpa) (by simpa) hLt hMapEq
        · exact hPw i.val target.val (by simpa) (by simpa) hGt hMapEq.symm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with h5 | h3
      · exact hNo53.1 (h5 ▸ hIdxEq ▸ hi)
      · exact hNo53.2 (h3 ▸ hIdxEq ▸ hi)
    have hO5 := Percolator.Verify.PromiseCoreWaveHandlersLiqFee.others hVaultLive.1 hl hFrameAll
      (hNeSlot 5 (by decide))
    have hO3 := Percolator.Verify.PromiseCoreWaveHandlersLiqFee.others hVaultLive.1 hl hFrameAll
      (hNeSlot 3 (by decide))
    have hAmtKeep (k : Pubkey)
        (hO : (∀ a, c.accts k = some a → (commitTx c ms sg sPost).accts k = some a) ∧
              (c.accts k = none → ∀ a, (commitTx c ms sg sPost).accts k = some a →
                a.owner = Pubkey.zero ∧ a.data.size = 0)) :
        ((commitTx c ms sg sPost).acctOrEmpty k).splAmount = (c.acctOrEmpty k).splAmount := by
      unfold Chain.acctOrEmpty
      cases hPre : c.accts k with
      | some a =>
        rw [hO.1 a hPre]
      | none =>
        cases hPost : (commitTx c ms sg sPost).accts k with
        | none => rfl
        | some a' =>
          have hZ := (hO.2 hPre a' hPost).2
          exact (splAmount_zero_of_data_size_zero hZ).trans
            (splAmount_zero_of_data_size_zero
              (a := { key := k, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty }) rfl).symm
    exact ⟨fun h0 => absurd h0 (by decide),
      fun _ => ⟨hO5.1, hO3.1, hAmtKeep (b.key 5) hO5, hAmtKeep (b.key 3) hO3⟩⟩
  · have hSame (i : Fin 7) (hi : i.val ∈ ([5, 3] : List Nat)) (hSz : (b.acct i).data.size = 165) :
        AccMemUnchanged sPost sM (b.slotPtr i.val) 253 := by
      intro x hx
      have hInfo := b.slot_info (nd7 i)
      have hILo := hInfo.1
      have hIHi := hInfo.2.1
      unfold inSpan at hx
      refine hTailNoSpl x (by omega) ⟨i, hi, nd7 i, ?_⟩
      unfold inSlotFull inSpanNat
      have : (253 : UInt64).toNat = 253 := rfl
      exact ⟨by omega, by omega⟩
    obtain ⟨srcLive, dstLive⟩ := eff.funding ⟨hVaultLive.1, hVaultLive.2⟩
    obtain ⟨s', hsc, -, -, -, -, -, -, -, hsa, -, -, -⟩ :=
      tok_commit b (nd7 5) eff.srcSize eff.srcWritable srcLive
        eff.spl.srcLen (eff.spl.srcOwner.trans eff.srcOwner.symm)
        (eff.spl.srcMint.trans eff.mintKey) eff.srcMintPre
        (eff.spl.srcOwnerKept.trans (congrArg VaultTokenFields.wallet eff.srcRead))
        eff.spl.srcState (hSame 5 (by decide) eff.srcSize)
    obtain ⟨d', hdc, -, -, -, -, -, -, -, hda, -, -, -⟩ :=
      tok_commit b (nd7 3) eff.dstSize eff.dstWritable dstLive
        eff.spl.dstLen (eff.spl.dstOwner.trans eff.dstOwner.symm)
        (eff.spl.dstMint.trans eff.mintKey) eff.dstMintPre
        (eff.spl.dstOwnerKept.trans (congrArg VaultTokenFields.wallet eff.dstRead))
        eff.spl.dstState (hSame 3 (by decide) eff.dstSize)
    obtain ⟨_, funded, noOverflow, debit, credit⟩ :=
      eff.spl.effect.2.resolve_left (eff.distinct ∘ And.left)
    rw [show splBalance sF (b.slotPtr (5 : Fin 7).val) = (b.acct 5).splAmount from
      congrArg VaultTokenFields.amount eff.srcRead] at funded debit
    rw [show splBalance sF (b.slotPtr (3 : Fin 7).val) = (b.acct 3).splAmount from
      congrArg VaultTokenFields.amount eff.dstRead] at noOverflow credit
    exact ⟨fun _ => ⟨⟨s', hsc, funded, hsa.trans debit⟩, ⟨d', hdc, noOverflow, hda.trans credit⟩⟩,
      fun h0 => absurd (h0 ▸ hFPos) (by decide)⟩

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
