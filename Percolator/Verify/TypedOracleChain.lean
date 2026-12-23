import Percolator.Verify.TypedDepositStep
import Percolator.Verify.TypedOutageExit
import LeanSVM.Verify.Hygiene

/-!
Constructive compiled `Core.dispatch` Op 4 (`UpdateOracle`) at the `AccountDb` /
`ProgramAgaveStep` level for an upward price move (`newPrice > markPrice`) on a balanced,
zero-funding active market (`oiLong = rawBasisLong > 0`, `oiShort = rawBasisShort > 0`,
`fundingCfg = 0`).
-/

namespace Percolator.Verify.TypedOracleChain

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedOutageExit
open Percolator.Verify.TypedDepositStep (slot_dataSpan)

/-- Canonical Op 4 (`UpdateOracle`) instruction bytes: `[4, newPrice:u64, 0, 0:u64]`. -/
def updateOracleIx (newPrice : UInt64) : ByteArray :=
  ⟨#[IxOp.updateOracle, newPrice.toUInt8, (newPrice >>> 8).toUInt8, (newPrice >>> 16).toUInt8,
    (newPrice >>> 24).toUInt8, (newPrice >>> 32).toUInt8, (newPrice >>> 40).toUInt8,
    (newPrice >>> 48).toUInt8, (newPrice >>> 56).toUInt8, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
@[simp] theorem updateOracleIx_size (newPrice : UInt64) : (updateOracleIx newPrice).size = 18 := rfl
@[simp] theorem updateOracleIx_op (newPrice : UInt64) :
    byteArrayRead (updateOracleIx newPrice) 0 = IxOp.updateOracle := rfl
@[simp] theorem updateOracleIx_price (newPrice : UInt64) :
    byteArrayReadU64 (updateOracleIx newPrice) 1 = newPrice := withdrawIx_amount newPrice
@[simp] theorem updateOracleIx_fundSign (newPrice : UInt64) :
    byteArrayRead (updateOracleIx newPrice) 9 = 0 := rfl
@[simp] theorem updateOracleIx_fundK (newPrice : UInt64) :
    byteArrayReadU64 (updateOracleIx newPrice) 10 = 0 := withdrawIx_amount 0
/-- Canonical Op 4 account list `[mkt, oracleAuth]`. -/
def updateOracleMetas (mktKey authKey : Pubkey) : List TxAccMeta :=
  [⟨mktKey, true⟩, ⟨authKey, false⟩]

/-- Constructive compiled `Core.dispatch` Op 4 (`UpdateOracle`) on `AccountDb` for an upward
mark-price move (`newPrice > M.markPrice`, zero funding, balanced `oi = rawBasis > 0`):
advances `kLong` by `(newPrice - markPrice) * K_SCALE`, decreases `kShort` by the same amount,
sets `markPrice := newPrice` and `lastOracleSlot := c.slot`, and leaves `realizedPool` and all
other accounts unchanged. -/
theorem op4_updateOracle_up_constructive (c : Chain) (pid mktKey authKey : Pubkey)
    (m : ChainAcct) (newPrice : UInt64)
    (bounds : AgaveTxBounds c (updateOracleMetas mktKey authKey) [authKey] (updateOracleIx newPrice))
    (distinct : mktKey ≠ authKey) (hm : c.accts mktKey = some m)
    (owner : m.owner = pid) (size : m.data.size = Market.size.toNat)
    (magic : (Market.readBytes m.data).magic = MAGIC_MARKET)
    (active : (Market.readBytes m.data).status = STATUS_ACTIVE)
    (auth : (Market.readBytes m.data).oracleAuth = authKey)
    (slotGt : (Market.readBytes m.data).lastOracleSlot < c.slot)
    (priceUp : (Market.readBytes m.data).markPrice < newPrice)
    (priceCap : newPrice ≤ MAX_PRICE)
    (balL : 0 < (Market.readBytes m.data).oiLong.toNat ∧
      (Market.readBytes m.data).oiLong = (Market.readBytes m.data).rawBasisLong)
    (balS : 0 < (Market.readBytes m.data).oiShort.toNat ∧
      (Market.readBytes m.data).oiShort = (Market.readBytes m.data).rawBasisShort)
    (noFund : (Market.readBytes m.data).fundingCfg = 0)
    (clampOk : let M := Market.readBytes m.data
      let moveDen := if c.slot == M.lastOracleSlot + 1 && M.maxMoveBps > 1
        then 2 * BPS_DEN else BPS_DEN
      M.markPrice.toNat * M.maxMoveBps.toNat / moveDen.toNat < 2 ^ 64 ∧
      (newPrice - M.markPrice).toNat ≤ M.markPrice.toNat * M.maxMoveBps.toNat / moveDen.toNat)
    (notOk : let M := Market.readBytes m.data
      let maxOi := if M.oiLong > M.oiShort then M.oiLong else M.oiShort
      (maxOi.toNat * newPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat)
    (kFits : let M := Market.readBytes m.data
      let diff := newPrice - M.markPrice
      diff.toNat * K_SCALE.toNat < 2 ^ 64 ∧
      M.kLong.toNat + diff.toNat * K_SCALE.toNat < 2 ^ 64 ∧
      diff.toNat * K_SCALE.toNat ≤ M.kShort.toNat ∧
      M.oiShort.toNat * (diff.toNat * K_SCALE.toNat) / M.rawBasisShort.toNat < 2 ^ 64) :
    let metas := updateOracleMetas mktKey authKey
    let M := Market.readBytes m.data
    let deltaK := (newPrice - M.markPrice) * K_SCALE
    ∃ t, Core.dispatch ACC_MEM_LO
        (serializeTx c metas [authKey] (updateOracleIx newPrice) pid) = .ok () t ∧
      (∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
        (matcherIxGuard : ByteArray → Prop),
        allowedSigners authKey ∧ ¬ isOffCurve authKey →
        ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
          matcherIxGuard c (commitTx c metas [authKey] t) [authKey]) ∧
      let post := commitTx c metas [authKey] t
      (∃ m', post.accts mktKey = some m' ∧ m'.owner = pid ∧ m'.data.size = m.data.size ∧
        Market.readBytes m'.data = { M with
          kLong := M.kLong + deltaK
          kShort := M.kShort - deltaK
          markPrice := newPrice
          lastOracleSlot := c.slot }) ∧
      ∀ k, k ≠ mktKey → post.accts k = c.accts k := by
  let metas := updateOracleMetas mktKey authKey
  let M := Market.readBytes m.data
  let diff := newPrice - M.markPrice
  let deltaK := diff * K_SCALE
  let b : TxSlotBundle c metas [authKey] (updateOracleIx newPrice) pid 2 :=
    AgaveConstructiveStep.ofBounds bounds (by simp [metas, updateOracleMetas, distinct])
  have nd (i : Fin 2) : b.nonDup i = true := rfl
  have am := slot_acct b (i := 0) hm
  have ms : Market.size.toNat ≤ (b.acct 0).data.size := am ▸ Nat.le_of_eq size.symm
  have wr0 : metaIsWritable metas (b.key 0) = true :=
    metaIsWritable_of_getElem metas (by decide : 0 < 2) rfl
  have preM : M = Market.read b.sPre (b.dataPtr 0) :=
    (am ▸ (slotFacts b (by decide) (nd 0)).readStruct (svm_codec Market) ms).symm
  have mSpan : SpanValid (b.dataPtr 0) Market.size := slot_dataSpan b (nd 0) ms
  have hSig1 : b.sPre.readU8 (b.slotPtr 1 + ABI.accIsSignerOffset) ≠ 0 :=
    ((slot_basic b (nd 1)).2.2.2.2.2.2.1).mpr (List.mem_singleton.mpr rfl)
  obtain ⟨clk, hClk, hClkFr, hClkSp⟩ := clock_sample b
  have hM_clk : Market.read clk (b.dataPtr 0) = M :=
    (Market.read_eq_of_memStackOr mSpan hClkFr (by simp)).trans preM.symm
  have hDiffPos : 0 < diff.toNat := by
    have hlt := UInt64.lt_iff_toNat_lt.mp priceUp
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt priceUp)]
    omega
  have hPricePos : 0 < newPrice.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) (UInt64.lt_iff_toNat_lt.mp priceUp)
  have hNotEmpty : (M.oiLong == 0 && M.oiShort == 0 && M.rawBasisLong == 0 && M.rawBasisShort == 0) = false := by
    have hNz : M.oiLong ≠ 0 := fun h => Nat.lt_irrefl 0 (by simpa [M, h] using balL.1)
    simp [hNz]
  let moveDen := if c.slot == M.lastOracleSlot + 1 && M.maxMoveBps > 1
    then 2 * BPS_DEN else BPS_DEN
  obtain ⟨maxAll, s1, hMaxRun, hMaxVal, -, hMaxSt, hMaxMem, -⟩ := mulDiv64_succeeds_full
    M.markPrice M.maxMoveBps moveDen clk (by dsimp only [moveDen]; split <;> decide) clampOk.1 ⟨hClkSp ▸ by decide, hClkSp ▸ by decide⟩
  have hFr1 : MemStackOr clk s1 (fun _ => False) := memStackOr_false_of_stack hMaxMem
  have hDiffLe : diff ≤ maxAll := UInt64.le_iff_toNat_le.mpr (hMaxVal.symm ▸ clampOk.2)
  let maxOi := if M.oiLong > M.oiShort then M.oiLong else M.oiShort
  have hMaxOiPos : maxOi > 0 := by
    by_cases hgt : M.oiLong > M.oiShort
    · simpa [maxOi, hgt, UInt64.lt_iff_toNat_lt] using balL.1
    · simpa [maxOi, hgt, UInt64.lt_iff_toNat_lt] using balS.1
  have hNotFit : (maxOi.toNat * newPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt notOk (by decide)
  have hRoom1 : StackRoom s1 8 := hMaxSt.room_after (need := 8) ⟨hClkSp ▸ by decide, hClkSp ▸ by decide⟩
  obtain ⟨curNot, s2, hNotRun, hNotVal, -, hNotSt, hNotMem, -⟩ := mulDiv64Ceil_succeeds_full
    maxOi newPrice POS_SCALE s1 (by decide) hNotFit hRoom1
  have hFr2 : MemStackOr clk s2 (fun _ => False) := hFr1.trans_same (memStackOr_false_of_stack hNotMem)
  have hNotLe : curNot ≤ MAX_MKT_NOTIONAL := UInt64.le_iff_toNat_le.mpr (hNotVal.symm ▸ notOk)
  have hM_s2 : Market.read s2 (b.dataPtr 0) = M :=
    (Market.read_eq_of_memStackOr mSpan hFr2 (by simp)).trans hM_clk
  have hDeltaKVal : deltaK.toNat = diff.toNat * K_SCALE.toNat := by
    change (diff * K_SCALE).toNat = _
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt kFits.1]
  have hRoom2 : StackRoom s2 8 := hNotSt.room_after (need := 8) (hMaxSt.room_after (need := 16)
    ⟨hClkSp ▸ by decide, hClkSp ▸ by decide⟩)
  obtain ⟨_, s3, hAddKL⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := b.dataPtr 0)
    (off := Market.kLongOff) (delta := deltaK) (s := s2) (by
      rw [show s2.readU64 (b.dataPtr 0 + Market.kLongOff) = (Market.read s2 (b.dataPtr 0)).kLong from rfl,
        hM_s2, hDeltaKVal]
      exact kFits.2.1)
  obtain ⟨r3, -, -, -, w3⟩ := Market.read_after_add_kLong _ _ _ _ _ mSpan hAddKL
  have hSp3 : s3.stackSp = s2.stackSp := ((addU64AtErr_ok_iff ..).mp hAddKL).2.2.2 ▸ rfl
  have hRShortNz : M.rawBasisShort ≠ 0 := by
    intro h
    have h1 : 0 < M.oiShort.toNat := balS.1
    have h2 : M.oiShort = M.rawBasisShort := balS.2
    rw [h2, h] at h1
    exact Nat.lt_irrefl 0 h1
  have hLossCeil : ceilMulDiv M.oiShort.toNat deltaK.toNat M.rawBasisShort.toNat = deltaK.toNat := by
    unfold ceilMulDiv ceilDiv
    have hPos : 0 < M.oiShort.toNat := balS.1
    have hEqS : M.oiShort = M.rawBasisShort := balS.2
    rw [← hEqS]
    have hEq : M.oiShort.toNat * deltaK.toNat + M.oiShort.toNat - 1 =
        (M.oiShort.toNat - 1) + deltaK.toNat * M.oiShort.toNat := by
      have hC := Nat.mul_comm M.oiShort.toNat deltaK.toNat
      omega
    rw [hEq, Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  obtain ⟨loss, s4, hLossRun, hLossVal, -, -, hLossMem, -⟩ := mulDiv64Ceil_succeeds_full
    M.oiShort deltaK M.rawBasisShort s3 hRShortNz (hLossCeil.symm ▸ UInt64.toNat_lt deltaK)
    (hRoom2.of_sp_eq hSp3)
  have hLossEq : loss = deltaK := UInt64.toNat_inj.mp (hLossVal.trans hLossCeil)
  have hM_s4 : Market.read s4 (b.dataPtr 0) = { M with kLong := M.kLong + deltaK } :=
    (Market.read_eq_of_memStackOr mSpan (memStackOr_false_of_stack hLossMem) (by simp)).trans
      (r3.trans (hM_s2 ▸ rfl))
  obtain ⟨_, s5, hSubKS⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := b.dataPtr 0)
    (off := Market.kShortOff) (delta := loss) (s := s4) (by
      rw [show s4.readU64 (b.dataPtr 0 + Market.kShortOff) = (Market.read s4 (b.dataPtr 0)).kShort from rfl,
        hM_s4, hLossEq, hDeltaKVal]
      exact kFits.2.2.1)
  obtain ⟨r5, -, -, -, w5⟩ := Market.read_after_sub_kShort _ _ _ _ _ _ mSpan hSubKS
  let s6 := s5.writeU64 (b.dataPtr 0 + Market.premiumEwmaOff) M.premiumEwma
  let s7 := s6.writeU64 (b.dataPtr 0 + Market.markPriceOff) newPrice
  let t := s7.writeU64 (b.dataPtr 0 + Market.lastOracleSlotOff) c.slot
  obtain ⟨r6, w6⟩ := Market.read_after_set_premiumEwma (b.dataPtr 0) M.premiumEwma s5 s6 mSpan rfl
  obtain ⟨r7, w7⟩ := Market.read_after_set_markPrice (b.dataPtr 0) newPrice s6 s7 mSpan rfl
  obtain ⟨rt, wt⟩ := Market.read_after_set_lastOracleSlot (b.dataPtr 0) c.slot s7 t mSpan rfl
  have hMt : Market.read t (b.dataPtr 0) =
      { M with kLong := M.kLong + deltaK, kShort := M.kShort - deltaK,
               markPrice := newPrice, lastOracleSlot := c.slot } := by
    rw [rt, r7, r6, r5, hM_s4, hLossEq]
  have hDeltaPos : 0 < deltaK.toNat := hDeltaKVal ▸ Nat.mul_pos hDiffPos (by decide)
  have hDeltaNe : deltaK ≠ 0 := fun h => by
    simp [h] at hDeltaPos
  have hSidePay : Core.SimpleOps.applySidePay (b.dataPtr 0) true deltaK s2 = .ok () s5 := by
    unfold Core.SimpleOps.applySidePay Core.SimpleOps.winnerGainK
    rw [ite_eq_right (by simp [hDeltaNe])]
    refine bind_step (fieldRun Market.oiLong hM_s2) (bind_step (fieldRun Market.rawBasisLong hM_s2)
      (bind_step (fieldRun Market.oiShort hM_s2) (bind_step (fieldRun Market.rawBasisShort hM_s2) ?_)))
    have hGeL : M.oiLong ≥ M.rawBasisLong := by
      have hEqL : M.oiLong = M.rawBasisLong := balL.2
      rw [hEqL]
      exact UInt64.le_refl _
    rw [ite_eq_left (by simp [hGeL])]
    refine bind_step rfl (bind_step hAddKL ?_)
    rw [ite_eq_right (by simp [hRShortNz])]
    exact bind_step hLossRun (bind_step hSubKS rfl)
  have hRun : Core.SimpleOps.handleUpdateOracle ACC_MEM_LO b.sPre = .ok () t := by
    unfold Core.SimpleOps.handleUpdateOracle
    refine bind_step (bind_step (fwd_unpack2 b PErr.aliasedAccounts (by decide) (fun j _ => nd j)).run rfl) ?_
    dsimp only
    have hIxLen18 : ((ixSlice b).len ≥ 18) := by
      rw [show (ixSlice b).len = 18 from rfl]
      decide
    refine bind_step (guard (decide_eq_true hIxLen18)) (bind_step ((requireSigner_ok_iff ..).mpr ⟨hSig1, rfl⟩)
      (bind_step (writable b (i := 0) (nd 0) wr0)
        (bind_step (owned_magic b (i := 0) (nd 0) hm owner size (by decide) magic) ?_)))
    refine bind_step ((Market.get_status_ok_iff ..).mpr ⟨(congrArg Market.status preM.symm).symm, rfl⟩)
      (bind_step (guard (beq_iff_eq.mpr active)) ?_)
    refine bind_step ((Market.require_oracleAuth_ok_iff ..).mpr
      ⟨(congrArg Market.oracleAuth preM.symm).trans (auth.trans (slot_basic b (nd 1)).2.2.2.1.symm), rfl⟩) ?_
    refine bind_step hClk (bind_step (fieldRun Market.lastOracleSlot hM_clk)
      (bind_step (guard (decide_eq_true slotGt)) ?_))
    have hIxSp : SpanValid (ixSlice b).ptr 18 := b.ixSpanValid
    have hIxP : loadU64 (ixSlice b).ptr 1 clk = .ok newPrice clk := by
      have hU := hClkFr.readU64_outside hIxSp (off := 1) (by decide) (by simp)
      exact (loadU64_ok_iff ..).mpr
        ⟨(hU.trans ((readIxWord b 1 (by simp [updateOracleIx_size])).trans (updateOracleIx_price newPrice))).symm, rfl⟩
    have hIxS : loadU8 (ixSlice b).ptr 9 clk = .ok 0 clk := by
      have hU := hClkFr.readU8_outside hIxSp (off := 9) (by decide) (by simp)
      exact (loadU8_ok_iff ..).mpr
        ⟨(hU.trans ((readIxByte b 9 (by simp)).trans (updateOracleIx_fundSign newPrice))).symm, rfl⟩
    have hIxF : loadU64 (ixSlice b).ptr 10 clk = .ok 0 clk := by
      have hU := hClkFr.readU64_outside hIxSp (off := 10) (by decide) (by simp)
      exact (loadU64_ok_iff ..).mpr
        ⟨(hU.trans ((readIxWord b 10 (by simp)).trans (updateOracleIx_fundK newPrice))).symm, rfl⟩
    refine bind_step hIxP (bind_step hIxS (bind_step hIxF ?_))
    refine bind_step (guard (by simp [UInt64.lt_iff_toNat_lt, hPricePos, priceCap])) ?_
    have hGe : newPrice ≥ M.markPrice := UInt64.le_of_lt priceUp
    refine bind_step (fieldRun Market.markPrice hM_clk) ?_
    simp only [hGe, ↓reduceIte]
    refine bind_step (checkedMul64_succeeds diff K_SCALE clk kFits.1) (bind_step (fieldRun Market.oiLong hM_clk)
      (bind_step (fieldRun Market.oiShort hM_clk) (bind_step (fieldRun Market.rawBasisLong hM_clk)
        (bind_step (fieldRun Market.rawBasisShort hM_clk) ?_))))
    simp only [hNotEmpty, Bool.false_eq_true, ↓reduceIte]
    refine bind_step (fieldRun Market.maxMoveBps hM_clk) (bind_step hMaxRun
      (bind_step (guard (decide_eq_true hDiffLe)) (bind_step (fieldRun Market.fundingCfg
        ((Market.read_eq_of_memStackOr mSpan hFr1 (by simp)).trans hM_clk)) ?_)))
    rw [ite_eq_left (beq_iff_eq.mpr noFund)]
    refine bind_step (guard (by decide : ((0 : UInt8) == 0 && (0 : UInt64) == 0) = true)) ?_
    rw [ite_eq_left hMaxOiPos]
    refine bind_step hNotRun (bind_step (guard (decide_eq_true hNotLe)) ?_)
    have hUp : newPrice > M.markPrice := priceUp
    have hDeltaGt : deltaK > 0 := UInt64.lt_iff_toNat_lt.mpr hDeltaPos
    simp only [hUp, beq_self_eq_true, ↓reduceIte]
    rw [ite_eq_left hDeltaGt]
    have hM_s5 : Market.read s5 (b.dataPtr 0) = { M with kLong := M.kLong + deltaK, kShort := M.kShort - deltaK } := by
      rw [r5, hM_s4, hLossEq]
    have hPremEq : Core.SimpleOps.oraclePremium false 0 (c.slot - M.lastOracleSlot) M.premiumEwma = M.premiumEwma := by
      unfold Core.SimpleOps.oraclePremium
      rfl
    have hSet6 : Market.set_premiumEwma (b.dataPtr 0) M.premiumEwma s5 = .ok () s6 := rfl
    have hSet7 : Market.set_markPrice (b.dataPtr 0) newPrice s6 = .ok () s7 := rfl
    have hSetT : Market.set_lastOracleSlot (b.dataPtr 0) c.slot s7 = .ok () t := rfl
    refine bind_step hSidePay (bind_step (fieldRun Market.fundingCfg hM_s5)
      (bind_step (fieldRun Market.premiumEwma hM_s5) ?_))
    change (do
      Market.set_premiumEwma (b.dataPtr 0)
        (Core.SimpleOps.oraclePremium false M.fundingCfg (c.slot - M.lastOracleSlot) M.premiumEwma)
      Market.set_markPrice (b.dataPtr 0) newPrice
      Market.set_lastOracleSlot (b.dataPtr 0) c.slot) s5 = .ok () t
    rw [noFund, hPremEq]
    exact bind_step hSet6 (bind_step hSet7 hSetT)
  have hDisp : Core.dispatch ACC_MEM_LO b.sPre = .ok () t := by
    rw [TxSlotBundle.sPre, route_serialized bounds (by simp [updateOracleIx_size]), updateOracleIx_op]
    exact hRun
  have hDirty : MemStackOr b.sPre t (dirtyData b [0]) := by
    have sub (x : Ptr) : inSpan (b.dataPtr 0) Market.size x → dirtyData b [(0 : Fin 2)] x :=
      in_dirtyData_base (i := (0 : Fin 2)) (by simp) (nd 0) (Nat.le_trans ms (Nat.le_add_right ..))
    have sf {sa sb : SvmState} {off wd : UInt64} (fit : off.toNat + wd.toNat ≤ Market.size.toNat)
        (hw : StructMemWrites (b.dataPtr 0) [⟨off, wd⟩] sa sb) : MemStackOr sa sb (dirtyData b [0]) :=
      MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => by
        cases List.mem_singleton.mp hg
        exact sub _ (mSpan.inSpan_sub fit hx)) hw
    exact (hClkFr.weaken fun _ h => h.elim).trans_same
      ((hFr2.weaken fun _ h => h.elim).trans_same
        ((sf (by decide) w3).trans_same
          (((memStackOr_false_of_stack hLossMem).weaken fun _ h => h.elim).trans_same
            ((sf (by decide) w5).trans_same
              ((sf (by decide) w6).trans_same
                ((sf (by decide) w7).trans_same
                  (sf (by decide) wt)))))))
  obtain ⟨m', hm', mOwn, mSz, _, mRead⟩ :=
    Market.readBytes_commitTx b rfl hDirty (nd 0) hm (Nat.le_of_eq size.symm) wr0
  refine ⟨t, hDisp, fun _ _ _ _ _ h => agaveStep_of_dispatch_ok bounds hDisp (by simpa using h),
    ⟨m', hm', mOwn.trans owner, am ▸ mSz, mRead.trans hMt⟩, fun k hk =>
      commitTx_not_writable_eq _ _ _ _ (by simp [updateOracleMetas, metaIsWritable, beq_false_of_ne (Ne.symm hk)])⟩

#print axioms op4_updateOracle_up_constructive

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOracleChain."

end Percolator.Verify.TypedOracleChain
