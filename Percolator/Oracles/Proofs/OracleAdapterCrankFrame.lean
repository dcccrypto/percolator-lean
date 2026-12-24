import Percolator.Oracles.Proofs.OraclesCpiBound
import Percolator.Oracles.Proofs.OracleAdapterCrank

/-!
# Percolator.Oracles.Proofs.OracleAdapterCrankFrame

Compact helper leaf for `OracleAdapterCrankPost`:
- `adapterImmutableEq_of_bytes`: proves `AdapterImmutableEq` from byte agreement on `[0, 296) ∪ [304, 312)`.
- `adapterSingleLegBound_of_step`: proves `AdapterSingleLegBound` for both Custom and Pyth V2 feeds.
- `adapterCrank_slot0_post_and_frame`: proves the complete `AdapterLive c ms →` crank post-state
  (`AdapterImmutableEq`, pass-through byte-equality, hybrid `lastValidBaseSlot`/`lastBaseId`) and
  non-`{adp, mkt}` account frame over `commitTx`.
-/
namespace Percolator.Oracles.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.SymExec LeanSVM.Math LeanSVM.AccountView
open Percolator Percolator.OracleAdapter Percolator.Oracles.Audit

private theorem byteArrayReadU32_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h : ∀ k, k < 4 → byteArrayRead a (off + k) = byteArrayRead b (off + k)) :
    byteArrayReadU32 a off = byteArrayReadU32 b off := by
  unfold byteArrayReadU32
  have h0 := h 0 (by decide)
  rw [Nat.add_zero] at h0
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

private theorem byteArrayReadU64_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h : ∀ k, k < 8 → byteArrayRead a (off + k) = byteArrayRead b (off + k)) :
    byteArrayReadU64 a off = byteArrayReadU64 b off := by
  have hLo : byteArrayReadU32 a off = byteArrayReadU32 b off :=
    byteArrayReadU32_eq_of_bytes fun k hk => h k (by omega)
  have hHi : byteArrayReadU32 a (off + 4) = byteArrayReadU32 b (off + 4) :=
    byteArrayReadU32_eq_of_bytes fun k hk => by
      have := h (4 + k) (by omega)
      rw [← Nat.add_assoc] at this
      exact this
  unfold byteArrayReadU64
  rw [hLo, hHi]

private theorem byteArrayReadPubkey_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h : ∀ k, k < 32 → byteArrayRead a (off + k) = byteArrayRead b (off + k)) :
    byteArrayReadPubkey a off = byteArrayReadPubkey b off := by
  unfold byteArrayReadPubkey
  congr 1
  · exact byteArrayReadU64_eq_of_bytes fun k hk => h k (by omega)
  · exact byteArrayReadU64_eq_of_bytes fun k hk => by
      have := h (8 + k) (by omega)
      rwa [← Nat.add_assoc] at this
  · exact byteArrayReadU64_eq_of_bytes fun k hk => by
      have := h (16 + k) (by omega)
      rwa [← Nat.add_assoc] at this
  · exact byteArrayReadU64_eq_of_bytes fun k hk => by
      have := h (24 + k) (by omega)
      rwa [← Nat.add_assoc] at this

theorem adapterImmutableEq_of_bytes {d1 d0 : ByteArray}
    (h1 : ∀ off, off < 296 → byteArrayRead d1 off = byteArrayRead d0 off)
    (h2 : ∀ off, 304 ≤ off → off < 312 → byteArrayRead d1 off = byteArrayRead d0 off) :
    AdapterImmutableEq (readAdapter d1) (readAdapter d0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact byteArrayReadU32_eq_of_bytes fun k hk => h1 _ (by
      rw [show AdpOff.magic.toNat = 0 from rfl]
      omega)
  · exact h1 4 (by decide)
  · exact h1 5 (by decide)
  · exact h1 6 (by decide)
  · exact h1 7 (by decide)
  · exact byteArrayReadPubkey_eq_of_bytes fun k hk => h1 _ (by
      rw [show AdpOff.percProg.toNat = 8 from rfl]
      omega)
  · exact byteArrayReadPubkey_eq_of_bytes fun k hk => h1 _ (by
      rw [show AdpOff.market.toNat = 40 from rfl]
      omega)
  · exact byteArrayReadPubkey_eq_of_bytes fun k hk => h1 _ (by
      rw [show AdpOff.feedAccount.toNat = 72 from rfl]
      omega)
  · exact byteArrayReadU64_eq_of_bytes fun k hk => h1 _ (by
      rw [show AdpOff.maxFeedAge.toNat = 104 from rfl]
      omega)
  · exact byteArrayReadU64_eq_of_bytes fun k hk => h1 _ (by
      rw [show AdpOff.maxConfBps.toNat = 112 from rfl]
      omega)
  · exact byteArrayReadU64_eq_of_bytes fun k hk => h1 _ (by
      rw [show AdpOff.fundingBpsPerStep.toNat = 120 from rfl]
      omega)
  · exact byteArrayReadPubkey_eq_of_bytes fun k hk => h1 _ (by
      rw [show AdpOff.feedOwner.toNat = 128 from rfl]
      omega)
  · exact byteArrayReadPubkey_eq_of_bytes fun k hk => h1 _ (by
      rw [show AdpOff.feedId.toNat = 160 from rfl]
      omega)
  · exact byteArrayReadU64_eq_of_bytes fun k hk => h1 _ (by
      rw [show AdpOff.ewmaAlphaBps.toNat = 288 from rfl]
      omega)
  · exact byteArrayReadU64_eq_of_bytes fun k hk => h2 _ (by
      rw [show AdpOff.ewmaMaxDevBps.toNat = 304 from rfl]
      omega) (by
      rw [show AdpOff.ewmaMaxDevBps.toNat = 304 from rfl]
      omega)

theorem byteArray_eq_of_reads {a b : ByteArray} (hSz : a.size = b.size)
    (hB : ∀ i, i < a.size → byteArrayRead a i = byteArrayRead b i) : a = b := by
  cases a with
  | mk da =>
    cases b with
    | mk db =>
      congr 1
      apply Array.ext
      · exact hSz
      · intro i hia hib
        have h1 := hB i hia
        unfold byteArrayRead at h1
        simp only [ByteArray.size, hia, hib] at h1
        exact h1

theorem ewmaClampFeedU64_bounds (prevEwma feedP maxDevBps : UInt64) :
    min prevEwma.toNat feedP.toNat ≤ (ewmaClampFeedU64 prevEwma feedP maxDevBps).toNat ∧
    (ewmaClampFeedU64 prevEwma feedP maxDevBps).toNat ≤ max prevEwma.toNat feedP.toNat := by
  unfold ewmaClampFeedU64
  dsimp only
  split
  · split
    · rename_i hGt
      have hGtN : prevEwma.toNat < feedP.toNat := UInt64.lt_iff_toNat_lt.mp hGt
      have hSub : (feedP - prevEwma).toNat = feedP.toNat - prevEwma.toNat :=
        UInt64.toNat_sub_of_le feedP prevEwma (UInt64.le_iff_toNat_le.mpr (by omega))
      split
      · rename_i hD
        have hDN : (UInt64.ofNat ((prevEwma.toNat * maxDevBps.toNat + BPS_DEN.toNat - 1) /
            BPS_DEN.toNat)).toNat < feedP.toNat - prevEwma.toNat := by
          have := UInt64.lt_iff_toNat_lt.mp hD
          omega
        have hAdd : (prevEwma + UInt64.ofNat ((prevEwma.toNat * maxDevBps.toNat + BPS_DEN.toNat - 1) /
            BPS_DEN.toNat)).toNat =
            prevEwma.toNat + (UInt64.ofNat ((prevEwma.toNat * maxDevBps.toNat + BPS_DEN.toNat - 1) /
            BPS_DEN.toNat)).toNat :=
          u64_add_toNat_noWrap (by
            have := feedP.toNat_lt
            omega)
        omega
      · omega
    · rename_i hNGt
      have hLeN : feedP.toNat ≤ prevEwma.toNat := by
        have := mt UInt64.lt_iff_toNat_lt.mpr hNGt
        omega
      have hSub : (prevEwma - feedP).toNat = prevEwma.toNat - feedP.toNat :=
        UInt64.toNat_sub_of_le prevEwma feedP (UInt64.le_iff_toNat_le.mpr hLeN)
      split
      · rename_i hD
        have hDN : (UInt64.ofNat ((prevEwma.toNat * maxDevBps.toNat + BPS_DEN.toNat - 1) /
            BPS_DEN.toNat)).toNat < prevEwma.toNat - feedP.toNat := by
          have := UInt64.lt_iff_toNat_lt.mp hD
          omega
        have hPrevGt : prevEwma > UInt64.ofNat ((prevEwma.toNat * maxDevBps.toNat + BPS_DEN.toNat - 1) /
            BPS_DEN.toNat) := UInt64.lt_iff_toNat_lt.mpr (by omega)
        simp only [hPrevGt, ↓reduceIte]
        have hSub2 : (prevEwma - UInt64.ofNat ((prevEwma.toNat * maxDevBps.toNat + BPS_DEN.toNat - 1) /
            BPS_DEN.toNat)).toNat =
            prevEwma.toNat - (UInt64.ofNat ((prevEwma.toNat * maxDevBps.toNat + BPS_DEN.toNat - 1) /
            BPS_DEN.toNat)).toNat :=
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
        omega
      · omega
  · omega

theorem adapterSingleLegBound_of_step
    {a0 : AdapterView} {oldP feedPrice rawMaxMove rawFundBps mktFundCfg prem curSlot lastSlot maxStale
      newP fundK feedP : UInt64} {fundSign : UInt8} {isEmpty : Bool} {s s' : SvmState}
    (hStep : crankStepAndFunding oldP feedPrice rawMaxMove rawFundBps mktFundCfg prem
      curSlot lastSlot maxStale isEmpty s = .ok (newP, fundSign, fundK) s')
    (hPass : a0.ewmaAlphaBps = 0 → feedPrice = feedP)
    (hEwma : 0 < a0.ewmaAlphaBps →
      feedPrice = ewmaBlendU64 a0.ewmaPrice
        (ewmaClampFeedU64 a0.ewmaPrice feedP a0.ewmaMaxDevBps) a0.ewmaAlphaBps)
    (hFPos : 0 < feedP) (hFMax : feedP ≤ MAX_PRICE) :
    let moveDen :=
      if curSlot == lastSlot + 1 && rawMaxMove > 1 then 2 * BPS_DEN else BPS_DEN
    AdapterSingleLegBound a0 oldP rawMaxMove moveDen feedP newP fundK isEmpty := by
  have hStepEq := (crankStepAndFunding_ok hStep).2.2.2
  dsimp only [AdapterSingleLegBound] at hStepEq ⊢
  refine ⟨fun hAlpha0 => ?_, fun hAlphaPos => ?_⟩
  · have hEq : newP = crankStepPriceU64 oldP feedP
        (UInt64.ofNat (oldP.toNat *
          rawMaxMove.toNat /
          (if curSlot == lastSlot + 1 && rawMaxMove > 1 then 2 * BPS_DEN else BPS_DEN).toNat -
          (fundK.toNat + 9_999) / 10_000)) isEmpty := by
      rw [← hPass hAlpha0]
      exact hStepEq
    refine ⟨hEq, fun hOld1 hNW => ?_⟩
    rw [hEq]
    exact crankStepPriceU64_bounds hOld1 hFPos (by
      have hOldLt := oldP.toNat_lt
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega)
  · have hBlEq := hEwma hAlphaPos
    have hEq : newP = crankStepPriceU64 oldP
        (ewmaBlendU64 a0.ewmaPrice (ewmaClampFeedU64 a0.ewmaPrice feedP a0.ewmaMaxDevBps)
          a0.ewmaAlphaBps)
        (UInt64.ofNat (oldP.toNat *
          rawMaxMove.toNat /
          (if curSlot == lastSlot + 1 && rawMaxMove > 1 then 2 * BPS_DEN else BPS_DEN).toNat -
          (fundK.toNat + 9_999) / 10_000)) isEmpty := by
      rw [← hBlEq]
      exact hStepEq
    refine ⟨hEq, fun hPrev0 => ?_, fun hPrevPos hPrevMax => ?_⟩
    · have hCap0 : ewmaClampFeedU64 a0.ewmaPrice feedP a0.ewmaMaxDevBps = feedP := by
        unfold ewmaClampFeedU64
        simp [hPrev0]
      have hB0 : ewmaBlendU64 a0.ewmaPrice
          (ewmaClampFeedU64 a0.ewmaPrice feedP a0.ewmaMaxDevBps) a0.ewmaAlphaBps = feedP := by
        rw [hCap0, hPrev0]
        unfold ewmaBlendU64
        simp
      have hEq0 : newP = crankStepPriceU64 oldP feedP
          (UInt64.ofNat (oldP.toNat *
            rawMaxMove.toNat /
            (if curSlot == lastSlot + 1 && rawMaxMove > 1 then 2 * BPS_DEN else BPS_DEN).toNat -
          (fundK.toNat + 9_999) / 10_000)) isEmpty := by
        rw [hEq, hB0]
      refine ⟨hB0, hEq0, fun hOld1 hNW => ?_⟩
      rw [hEq0]
      exact crankStepPriceU64_bounds hOld1 hFPos (by
        have hOldLt := oldP.toNat_lt
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega)
    · have hCapB := ewmaClampFeedU64_bounds a0.ewmaPrice feedP a0.ewmaMaxDevBps
      have hCapMax : ewmaClampFeedU64 a0.ewmaPrice feedP a0.ewmaMaxDevBps ≤ MAX_PRICE :=
        UInt64.le_iff_toNat_le.mpr (by
          have h1 := UInt64.le_iff_toNat_le.mp hPrevMax
          have h2 := UInt64.le_iff_toNat_le.mp hFMax
          omega)
      have hBnd := ewmaBlendU64_bounds a0.ewmaPrice
        (ewmaClampFeedU64 a0.ewmaPrice feedP a0.ewmaMaxDevBps) a0.ewmaAlphaBps
        hPrevMax hCapMax hPrevPos
      refine ⟨hCapB.1, hCapB.2, hBnd.1, hBnd.2, fun hEmp => ?_⟩
      rw [hEq, hEmp]
      simp only [crankStepPriceU64, ↓reduceIte]
      omega

private theorem readU64_byteArray_of_mem {d : ByteArray} {p0 : AccountView} {post : SvmState}
    {off : Nat} (hOff : off + 8 ≤ d.size) (hP0 : p0.toNat + 88 + off + 8 ≤ 2 ^ 64)
    (hD0 : (dataPtr p0).toNat = p0.toNat + 88)
    (hRead : ∀ i, i < d.size → byteArrayRead d i = post.mem (dataPtr p0 + UInt64.ofNat i)) :
    byteArrayReadU64 d off = post.readU64 (dataPtr p0 + UInt64.ofNat off) := by
  have hByte : ∀ k : Nat, k < 8 →
      byteArrayRead d (off + k) = post.mem (dataPtr p0 + UInt64.ofNat off + UInt64.ofNat k) := by
    intro k hk
    rw [hRead (off + k) (by omega)]
    congr 1
    apply UInt64.toNat_inj.mp
    have hA : (UInt64.ofNat off).toNat = off := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hK : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hAK : (UInt64.ofNat (off + k)).toNat = off + k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [u64_add_toNat_noWrap (by omega), hD0, hAK,
      u64_add_toNat_noWrap (by
        rw [u64_add_toNat_noWrap (by omega), hD0, hA]
        omega),
      u64_add_toNat_noWrap (by omega), hD0, hA, hK]
    omega
  have hB4 : ∀ k : Nat, k < 4 →
      byteArrayRead d (off + 4 + k) =
        post.mem (dataPtr p0 + UInt64.ofNat off + 4 + UInt64.ofNat k) := by
    intro k hk
    have h1 := hByte (4 + k) (by omega)
    rw [← Nat.add_assoc] at h1
    rw [h1]
    congr 1
    apply UInt64.toNat_inj.mp
    have hA : (UInt64.ofNat off).toNat = off := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hK : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have h4K : (UInt64.ofNat (4 + k)).toNat = 4 + k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have h4 : (4 : UInt64).toNat = 4 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [u64_add_toNat_noWrap (by omega), hD0, hA]
      omega),
      u64_add_toNat_noWrap (by omega), hD0, hA, h4K,
      u64_add_toNat_noWrap (by
        rw [u64_add_toNat_noWrap (by
          rw [u64_add_toNat_noWrap (by omega), hD0, hA]
          omega),
          u64_add_toNat_noWrap (by omega), hD0, hA, h4]
        omega),
      u64_add_toNat_noWrap (by
        rw [u64_add_toNat_noWrap (by omega), hD0, hA]
        omega),
      u64_add_toNat_noWrap (by omega), hD0, hA, h4, hK]
    omega
  unfold byteArrayReadU64 byteArrayReadU32 SvmState.readU64 SvmState.readU32
  dsimp only
  have h0 := hByte 0 (by decide)
  have h1 := hByte 1 (by decide)
  have h2 := hByte 2 (by decide)
  have h3 := hByte 3 (by decide)
  have h4 := hB4 0 (by decide)
  have h5 := hB4 1 (by decide)
  have h6 := hB4 2 (by decide)
  have h7 := hB4 3 (by decide)
  simp only [Nat.add_zero, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero,
    show UInt64.ofNat 1 = 1 from rfl, show UInt64.ofNat 2 = 2 from rfl,
    show UInt64.ofNat 3 = 3 from rfl] at h0 h1 h2 h3 h4 h5 h6 h7
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

theorem adapterCrank_slot0_post_and_frame
    {c : Chain} {adp mkt feed oracPda percProg : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {post : SvmState}
    (hB : AgaveTxBounds c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix)
    (hLive : AdapterLive c (adp :: mkt :: feed :: oracPda :: percProg :: rest))
    (hnd0 : ((txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg)[0]'(by
      rw [txAccSpecs_length]
      simp)).isDup = false)
    (hnd1 : ((txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg)[1]'(by
      rw [txAccSpecs_length]
      simp)).isDup = false)
    (hAdpSzCases : (c.acctOrEmpty adp.key).data.size = 312 ∨
      (c.acctOrEmpty adp.key).data.size = 328)
    (hPostOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      let p0 := accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0
      let p1 := accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1
      ¬ (p0.toNat + 88 + 296 ≤ x.toNat ∧ x.toNat < p0.toNat + 88 + 304) →
      ¬ ((c.acctOrEmpty adp.key).data.size = 328 ∧
         p0.toNat + 88 + 312 ≤ x.toNat ∧ x.toNat < p0.toNat + 88 + 328) →
      ¬ (p1.toNat + 40 ≤ x.toNat ∧
         x.toNat < p1.toNat + 88 + (c.acctOrEmpty mkt.key).data.size +
           MAX_PERMITTED_DATA_INCREASE.toNat) →
      post.mem x = (serializeTx c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid).mem x)
    (hNoWrite :
      let a0 := readAdapter (c.acctOrEmpty adp.key).data
      let p0 := accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0
      a0.ewmaAlphaBps = 0 → (a0.flags &&& FLAG_HYBRID_AH) = 0 →
      ∀ off, off < (c.acctOrEmpty adp.key).data.size →
        post.mem (dataPtr p0 + UInt64.ofNat off) =
          (serializeTx c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid).mem
            (dataPtr p0 + UInt64.ofNat off))
    (hRO :
      let p0 := accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0
      metaIsWritable (adp :: mkt :: feed :: oracPda :: percProg :: rest) adp.key = false →
      ∀ off, off < (c.acctOrEmpty adp.key).data.size →
        post.mem (dataPtr p0 + UInt64.ofNat off) =
          (serializeTx c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid).mem
            (dataPtr p0 + UInt64.ofNat off))
    (hHyb328 :
      ((readAdapter (c.acctOrEmpty adp.key).data).flags &&& FLAG_HYBRID_AH) ≠ 0 →
      (c.acctOrEmpty adp.key).data.size = 328)
    (hHybPost :
      let a0 := readAdapter (c.acctOrEmpty adp.key).data
      let fd := (c.acctOrEmpty feed.key).data
      let p0 := accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0
      (a0.flags &&& FLAG_HYBRID_AH) ≠ 0 →
      (post.readU64 (dataPtr p0 + AdpOff.lastValidBaseSlot) = c.slot ∧
       post.readU64 (dataPtr p0 + AdpOff.lastBaseId) = readBasePubId fd a0.feedType + 1 ∧
       a0.lastBaseId < readBasePubId fd a0.feedType + 1) ∨
      (post.readU64 (dataPtr p0 + AdpOff.lastValidBaseSlot) = a0.lastValidBaseSlot ∧
       post.readU64 (dataPtr p0 + AdpOff.lastBaseId) = a0.lastBaseId)) :
    let ms := adp :: mkt :: feed :: oracPda :: percProg :: rest
    let a0 := readAdapter (c.acctOrEmpty adp.key).data
    let fd := (c.acctOrEmpty feed.key).data
    ∃ a', (commitTx c ms sg post).accts adp.key = some a' ∧
      let v' := readAdapter a'.data
      AdapterImmutableEq v' a0 ∧
      (a0.ewmaAlphaBps = 0 → (a0.flags &&& FLAG_HYBRID_AH) = 0 →
        a'.data = (c.acctOrEmpty adp.key).data) ∧
      ((a0.flags &&& FLAG_HYBRID_AH) ≠ 0 →
        (v'.lastValidBaseSlot = c.slot ∧
         v'.lastBaseId = readBasePubId fd a0.feedType + 1 ∧
         a0.lastBaseId < v'.lastBaseId) ∨
        (v'.lastValidBaseSlot = a0.lastValidBaseSlot ∧ v'.lastBaseId = a0.lastBaseId)) ∧
      (∀ k, k ≠ adp.key → k ≠ mkt.key → (commitTx c ms sg post).accts k = c.accts k) := by
  let ms := adp :: mkt :: feed :: oracPda :: percProg :: rest
  have hI0 := serializeTx_slot_info c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid hB
    (j := 0) (by simp) hnd0
  have hI1 := serializeTx_slot_info c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid hB
    (j := 1) (by simp) hnd1
  have hDj01 := serializeTx_nonDup_disj_slots c (adp :: mkt :: feed :: oracPda :: percProg :: rest)
    sg ix pid hB (by simp) (by simp) (by decide) hnd0 hnd1
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hI0 hI1 hDj01
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPad2 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hD0 : (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0)).toNat =
      (accPtr ACC_MEM_LO
        (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have hDisj01 : ∀ x : UInt64,
      (accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0).toNat ≤
        x.toNat →
      x.toNat < (accPtr ACC_MEM_LO
          (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0).toNat +
        88 + (c.acctOrEmpty adp.key).data.size →
      ¬ ((accPtr ACC_MEM_LO
            (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1).toNat + 40 ≤ x.toNat ∧
         x.toNat < (accPtr ACC_MEM_LO
            (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1).toNat +
           88 + (c.acctOrEmpty mkt.key).data.size + MAX_PERMITTED_DATA_INCREASE.toNat) := by
    intro x hlo hhi hIn1
    rcases hDj01 with h1 | h2
    · omega
    · omega
  have hSerByte : ∀ off, off < (c.acctOrEmpty adp.key).data.size →
      (serializeTx c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid).mem
        (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + UInt64.ofNat off) =
        byteArrayRead (c.acctOrEmpty adp.key).data off := fun off hoff => by
    have hS := serializeTx_slot_readU8 c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid hB
      (j := 0) (by simp) hnd0 off (by
      simp only [List.getElem_cons_zero]
      exact hoff)
    simpa [SvmState.readU8] using hS
  have hAdpGe312 : 312 ≤ (c.acctOrEmpty adp.key).data.size := by
    rcases hAdpSzCases with h | h
    · omega
    · omega
  have hAdpLe328 : (c.acctOrEmpty adp.key).data.size ≤ 328 := by
    rcases hAdpSzCases with h | h
    · omega
    · omega
  obtain ⟨a', hAcc', hSz', hRead'⟩ := commitTx_slot0_readback c
    (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid post hB hLive
    (by simp) hnd0 (by
      simp only [List.getElem_cons_zero]
      omega)
    (fun x hlo hhi => hPostOut x (by omega) (by omega) (by omega) (hDisj01 x (by omega) (by omega)))
    (fun hWF off hoff => (hRO hWF off hoff).trans (hSerByte off hoff))
  simp only [List.getElem_cons_zero] at hAcc' hSz' hRead'
  have hOffNat : ∀ off, off < (c.acctOrEmpty adp.key).data.size →
      (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + UInt64.ofNat off).toNat =
      (accPtr ACC_MEM_LO
        (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0).toNat + 88 + off :=
    fun off hoff => by
      have hO : (UInt64.ofNat off).toNat = off := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_toNat_noWrap (by
        rw [hD0, hO]
        omega), hD0, hO]
  have hBytePres : ∀ off, off < (c.acctOrEmpty adp.key).data.size →
      ¬ (296 ≤ off ∧ off < 304) → ¬ (312 ≤ off ∧ off < 328) →
      byteArrayRead a'.data off = byteArrayRead (c.acctOrEmpty adp.key).data off := by
    intro off hoff hN1 hN2
    rw [hRead' off (by omega),
      hPostOut (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + UInt64.ofNat off) (by
        rw [hOffNat off hoff]
        omega) (by
        rw [hOffNat off hoff]
        omega) (by
        rw [hOffNat off hoff]
        omega) (hDisj01 _ (by
        rw [hOffNat off hoff]
        omega) (by
        rw [hOffNat off hoff]
        omega))]
    exact hSerByte off hoff
  have hImm : AdapterImmutableEq (readAdapter a'.data) (readAdapter (c.acctOrEmpty adp.key).data) :=
    adapterImmutableEq_of_bytes
      (fun off hoff => hBytePres off (by omega) (by omega) (by omega))
      (fun off h1 h2 => hBytePres off (by omega) (by omega) (by omega))
  have hPassEq : (readAdapter (c.acctOrEmpty adp.key).data).ewmaAlphaBps = 0 →
      ((readAdapter (c.acctOrEmpty adp.key).data).flags &&& FLAG_HYBRID_AH) = 0 →
      a'.data = (c.acctOrEmpty adp.key).data := fun hA0 hNH =>
    byteArray_eq_of_reads hSz' fun i hi => by
      rw [hRead' i hi, hNoWrite hA0 hNH i (by omega)]
      exact hSerByte i (by omega)
  have hHybOut : ((readAdapter (c.acctOrEmpty adp.key).data).flags &&& FLAG_HYBRID_AH) ≠ 0 →
      ((readAdapter a'.data).lastValidBaseSlot = c.slot ∧
       (readAdapter a'.data).lastBaseId =
         readBasePubId (c.acctOrEmpty feed.key).data (readAdapter (c.acctOrEmpty adp.key).data).feedType + 1 ∧
       (readAdapter (c.acctOrEmpty adp.key).data).lastBaseId < (readAdapter a'.data).lastBaseId) ∨
      ((readAdapter a'.data).lastValidBaseSlot = (readAdapter (c.acctOrEmpty adp.key).data).lastValidBaseSlot ∧
       (readAdapter a'.data).lastBaseId = (readAdapter (c.acctOrEmpty adp.key).data).lastBaseId) := by
    intro hHyb
    have h328 := hHyb328 hHyb
    have hLvb : (readAdapter a'.data).lastValidBaseSlot =
        post.readU64 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) +
          AdpOff.lastValidBaseSlot) := by
      have h1 := readU64_byteArray_of_mem (d := a'.data)
        (p0 := accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0)
        (post := post) (off := 312) (by omega) (by omega) hD0 hRead'
      exact h1
    have hLid : (readAdapter a'.data).lastBaseId =
        post.readU64 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) +
          AdpOff.lastBaseId) := by
      have h1 := readU64_byteArray_of_mem (d := a'.data)
        (p0 := accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0)
        (post := post) (off := 320) (by omega) (by omega) hD0 hRead'
      exact h1
    rw [hLvb, hLid]
    rcases hHybPost hHyb with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2, h2.symm ▸ h3⟩
    · exact Or.inr ⟨h1, h2⟩
  have hFrame : ∀ k, k ≠ adp.key → k ≠ mkt.key → (commitTx c ms sg post).accts k = c.accts k := by
    intro k hk0 hk1
    exact commitTx_crank_other_accts_unchanged c (adp :: mkt :: feed :: oracPda :: percProg :: rest)
      sg ix pid post hB hLive (by simp) hnd0 hnd1
      (fun x hAcc hNot0 hNot1 => by
        simp only [List.getElem_cons_zero] at hNot0
        exact hPostOut x hAcc (fun hIn => hNot0 ⟨by omega, by omega⟩)
          (fun hIn => hNot0 ⟨by omega, by omega⟩) hNot1)
      k hk0 hk1
  exact ⟨a', hAcc', hImm, hPassEq, hHybOut, hFrame⟩

end Percolator.Oracles.Proofs
