import Percolator.Matchers.Proofs.OracleAmmQuote

/-!
# Percolator.Matchers.Proofs.OracleAmmQuoteTx

Tx-level readback bridge lifting `oracleAmmQuoteBody_content_svm` into the pure
`OracleAmmQuoteContent` Audit predicate over `TxSlotBundle` and `commitTx`.
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxCommitFrame
open LeanSVM.AccountView (dataPtr)
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter
open Percolator.Matchers.Impl Percolator.Matchers.Audit

theorem ammSlot_dataPtr_noWrap {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {k : Fin n} (hNd : b.nonDup k = true) :
    (b.dataPtr k.val).toNat + (b.acct k).data.size < 2 ^ 64 ∧
    (b.sPre.readU64 (b.slotPtr k.val + ABI.accDataLenOffset)).toNat = (b.acct k).data.size := by
  have hk : k.val < b.specs.length := by
    rw [TxSlotBundle.specs, txAccSpecs_length]
    exact Nat.lt_of_lt_of_le k.isLt b.hLen
  have hNdS : (b.specs[k.val]'hk).isDup = false := b.hNonDup k hNd
  have hSlot := b.validInput.slotsValid k.val hk
  unfold ValidAccSlot at hSlot
  simp only [hNdS, Bool.false_eq_true, ↓reduceIte] at hSlot
  have hB1 := (accStride_bounds (b.specs[k.val]'hk).dataLen hSlot.2.2.2.2.2.2.2.2).1
  have hStr : (b.specs[k.val]'hk).stride =
      ((b.specs[k.val]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp [SerializedAccSpec.stride, hNdS]
  have hP := b.validInput.accPtr_toNat (Nat.le_of_lt hk)
  have hTot := accOffsetNat_add_stride_le_total hk
  have hNW := b.validInput.noWrap
  have hInfo := b.slot_info hNd
  have hDL : (b.specs[k.val]'hk).dataLen.toNat = (b.acct k).data.size := by
    have hEq := congrArg UInt64.toNat (hSlot.2.2.2.2.2.2.2.1.symm.trans hInfo.2.2.2.2.2.2.1)
    have hSm := b.hB.2.1 (ms[k.val]'(Nat.lt_of_lt_of_le k.isLt b.hLen)) (List.getElem_mem ..)
    change _ = (UInt64.ofNat (b.acct k).data.size).toNat at hEq
    rw [u64_ofNat_small_toNat (by omega)] at hEq
    exact hEq
  have hStrN : (b.specs[k.val]'hk).stride.toNat =
      (((b.specs[k.val]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat := by
    rw [hStr]
  have hSP : (b.slotPtr k.val).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat b.specs k.val := hP
  have hDP : (b.dataPtr k.val).toNat = (b.slotPtr k.val).toNat + 88 := by
    change (b.slotPtr k.val + 88).toNat = _
    have h88 : (88 : UInt64).toNat = 88 := rfl
    rw [u64_add_toNat_noWrap (by omega), h88]
  have hReadDL : (b.sPre.readU64 (b.slotPtr k.val + ABI.accDataLenOffset)).toNat = (b.acct k).data.size := by
    have hSm := b.hB.2.1 (ms[k.val]'(Nat.lt_of_lt_of_le k.isLt b.hLen)) (List.getElem_mem ..)
    have hEq := congrArg UInt64.toNat hInfo.2.2.2.2.2.2.1
    change _ = (UInt64.ofNat (b.acct k).data.size).toNat at hEq
    rw [u64_ofNat_small_toNat (by omega)] at hEq
    exact hEq
  exact ⟨by omega, hReadDL⟩

private theorem pflLegPtr_add_eq {fData : Ptr} {i : Nat} {off : UInt64}
    (hi : i < 8) (ho : off.toNat < 104) :
    fData + PflOff.headerSize + UInt64.ofNat i * PflOff.legStride + off =
      fData + UInt64.ofNat (PflOff.headerSize.toNat + i * PflOff.legStride.toNat + off.toNat) := by
  rw [UInt64.add_assoc, UInt64.add_assoc]
  apply congrArg (fData + ·)
  apply UInt64.toNat_inj.mp
  have h144 : PflOff.headerSize.toNat = 144 := rfl
  have h104 : PflOff.legStride.toNat = 104 := rfl
  have hI : (UInt64.ofNat i).toNat = i := u64_ofNat_small_toNat (by omega)
  have hM : (UInt64.ofNat i * PflOff.legStride).toNat = i * 104 := by
    rw [UInt64.toNat_mul, hI, h104, Nat.mod_eq_of_lt (by omega)]
  have hA1 : (UInt64.ofNat i * PflOff.legStride + off).toNat = i * 104 + off.toNat := by
    rw [u64_add_toNat_noWrap (by
      rw [hM]
      omega), hM]
  rw [u64_add_toNat_noWrap (by
    rw [h144, hA1]
    omega), u64_ofNat_small_toNat (by
    rw [h144, h104]
    omega), h144, h104, hA1]
  omega

private theorem amm_sPre_readU16_data {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {k : Fin n} (hNd : b.nonDup k = true)
    {off : Nat} (hFit : off + 2 ≤ (b.acct k).data.size) :
    b.sPre.readU16 (b.dataPtr k.val + UInt64.ofNat off) =
      byteArrayReadU16 (b.acct k).data off := by
  have h0 : b.sPre.mem (b.dataPtr k.val + UInt64.ofNat off) =
      byteArrayRead (b.acct k).data off :=
    sPre_readU8_data b hNd (by omega)
  have h1 : b.sPre.mem (b.dataPtr k.val + UInt64.ofNat off + 1) =
      byteArrayRead (b.acct k).data (off + 1) := by
    have hAdd : b.dataPtr k.val + UInt64.ofNat off + 1 =
        b.dataPtr k.val + UInt64.ofNat (off + 1) := by
      rw [UInt64.add_assoc]
      apply congrArg (b.dataPtr k.val + ·)
      apply UInt64.toNat_inj.mp
      have hSm := b.hB.2.1 (ms[k.val]'(Nat.lt_of_lt_of_le k.isLt b.hLen)) (List.getElem_mem ..)
      have hAc : (b.acct k).data.size =
          (c.acctOrEmpty (ms[k.val]'(Nat.lt_of_lt_of_le k.isLt b.hLen)).key).data.size := rfl
      have h1' : (1 : UInt64).toNat = 1 := rfl
      have hRd : ABI.accStrideRoundAdd.toNat = 10343 := rfl
      rw [u64_add_toNat_noWrap (by
        rw [u64_ofNat_small_toNat (by omega), h1']
        omega), u64_ofNat_small_toNat (by omega), u64_ofNat_small_toNat (by omega), h1']
    rw [hAdd]
    exact sPre_readU8_data b hNd (by omega)
  unfold SvmState.readU16 byteArrayReadU16
  rw [h0, h1]

private theorem findPflLegSlotLoop_eq_idx_aux {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {k : Fin n} (hNd : b.nonDup k = true)
    (hSz : (b.acct k).data.size = PflOff.size.toNat) (mid : UInt64) :
    ∀ (fuel i : Nat) (ammSlot : UInt64),
      i + fuel = MAX_LEGS.toNat →
      findPflLegSlotLoop (b.dataPtr k.val) mid (UInt64.ofNat i) b.sPre = .ok ammSlot b.sPre →
      ammSlot.toNat = findPflLegIdxLoop (b.acct k).data mid i
  | 0, i, ammSlot, hSum, hLoop => by
    have h8 : MAX_LEGS.toNat = 8 := rfl
    have hI8 : i = 8 := by omega
    subst hI8
    unfold findPflLegSlotLoop at hLoop
    have hGe : ¬ (UInt64.ofNat 8 < MAX_LEGS) := by decide
    simp only [hGe] at hLoop
    cases hLoop
    unfold findPflLegIdxLoop
    simp [h8]
  | fuel + 1, i, ammSlot, hSum, hLoop => by
    have h8 : MAX_LEGS.toNat = 8 := rfl
    have hI : i < 8 := by omega
    have hILt : UInt64.ofNat i < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr (by
      rw [u64_ofNat_small_toNat (by omega), h8]
      exact hI)
    unfold findPflLegSlotLoop at hLoop
    simp only [hILt] at hLoop
    obtain ⟨act, _, hA, hLoop⟩ := step_bind hLoop
    cases hA
    obtain ⟨lm, _, hM, hLoop⟩ := step_bind hLoop
    cases hM
    have hPfl : PflOff.size.toNat = 976 := rfl
    have h144 : PflOff.headerSize.toNat = 144 := rfl
    have h104 : PflOff.legStride.toNat = 104 := rfl
    have hActEq : b.sPre.readU8 (b.dataPtr k.val + PflOff.headerSize +
        UInt64.ofNat i * PflOff.legStride + LegOff.active) =
        (readPflLeg (b.acct k).data i).active := by
      rw [pflLegPtr_add_eq hI (by decide)]
      exact sPre_readU8_data b hNd (by
        have : LegOff.active.toNat = 0 := rfl
        rw [hSz, hPfl, h144, h104, this]
        omega)
    have hMidEq : b.sPre.readU64 (b.dataPtr k.val + PflOff.headerSize +
        UInt64.ofNat i * PflOff.legStride + LegOff.marketId) =
        (readPflLeg (b.acct k).data i).marketId := by
      rw [pflLegPtr_add_eq hI (by decide)]
      exact sPre_readU64_data b hNd (by
        have : LegOff.marketId.toNat = 8 := rfl
        rw [hSz, hPfl, h144, h104, this]
        omega)
    unfold findPflLegIdxLoop
    have hILtN : i < MAX_LEGS.toNat := by omega
    simp only [hILtN, ↓reduceDIte]
    rw [hActEq, hMidEq] at hLoop
    have hCondEq : ((readPflLeg (b.acct k).data i).active != 0 &&
        (readPflLeg (b.acct k).data i).marketId == mid) =
        (decide ((readPflLeg (b.acct k).data i).active ≠ 0) &&
          (readPflLeg (b.acct k).data i).marketId == mid) := by
      by_cases h0 : (readPflLeg (b.acct k).data i).active = 0
      · simp [h0, bne]
      · simp [h0, bne]
    by_cases hc : (decide ((readPflLeg (b.acct k).data i).active ≠ 0) &&
        (readPflLeg (b.acct k).data i).marketId == mid) = true
    · have hc' : ((readPflLeg (b.acct k).data i).active != 0 &&
          (readPflLeg (b.acct k).data i).marketId == mid) = true := hCondEq.trans hc
      simp only [hc', ↓reduceIte] at hLoop
      simp only [hc, ↓reduceIte]
      cases hLoop
      exact u64_ofNat_small_toNat (by omega)
    · have hc' : ((readPflLeg (b.acct k).data i).active != 0 &&
          (readPflLeg (b.acct k).data i).marketId == mid) = false :=
        Bool.eq_false_iff.mpr (fun h => hc (hCondEq.symm.trans h))
      simp only [hc', Bool.false_eq_true, ↓reduceIte] at hLoop
      simp only [hc]
      have hSucc : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := by
        apply UInt64.toNat_inj.mp
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [u64_add_toNat_noWrap (by
          rw [u64_ofNat_small_toNat (by omega), h1]
          omega), u64_ofNat_small_toNat (by omega), u64_ofNat_small_toNat (by omega), h1]
      rw [hSucc] at hLoop
      exact findPflLegSlotLoop_eq_idx_aux b hNd hSz mid fuel (i + 1) ammSlot (by omega) hLoop

theorem findPflLegSlotLoop_eq_idx {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {k : Fin n} (hNd : b.nonDup k = true)
    (hSz : (b.acct k).data.size = PflOff.size.toNat) {mid ammSlot : UInt64}
    (hLoop : findPflLegSlotLoop (b.dataPtr k.val) mid 0 b.sPre = .ok ammSlot b.sPre) :
    ammSlot.toNat = findPflLegIdx (b.acct k).data mid :=
  findPflLegSlotLoop_eq_idx_aux b hNd hSz mid MAX_LEGS.toNat 0 ammSlot (by decide) hLoop

theorem feedFreshOk_of_svm {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {k : Fin n} (hNd : b.nonDup k = true)
    {ft : UInt8} {pin : Bool} {expectedFidPtr : Ptr} {expectedFid : Pubkey}
    {maxAge : UInt64}
    (hFid : readPubkey b.sPre expectedFidPtr = expectedFid)
    (hF : FeedFreshSvm b.sPre (b.dataPtr k.val)
      (b.sPre.readU64 (b.slotPtr k.val + ABI.accDataLenOffset))
      ft pin expectedFidPtr maxAge b.sPre.slot b.sPre.unixTimestamp) :
    FeedFreshOk (b.acct k).data ft pin expectedFid maxAge c.slot c.unixTimestamp := by
  have ⟨hFDNW, hDLNat⟩ := ammSlot_dataPtr_noWrap b hNd
  have hSlotEq : b.sPre.slot = c.slot := rfl
  have hTsEq : b.sPre.unixTimestamp = c.unixTimestamp := rfl
  rw [hSlotEq, hTsEq] at hF
  unfold FeedFreshSvm at hF
  unfold FeedFreshOk
  by_cases hC : ft = FEED_CUSTOM
  · simp only [hC, ↓reduceIte] at hF ⊢
    obtain ⟨hLen, hMag, hPubLe, hAge⟩ := hF
    have hSz : FeedOff.size.toNat ≤ (b.acct k).data.size := by
      have := UInt64.le_iff_toNat_le.mp hLen
      omega
    have hMagE := sPre_readU32_u64 b hNd (off := FeedOff.magic) (by
      have : FeedOff.magic.toNat + 4 ≤ FeedOff.size.toNat := by decide
      omega)
    have hPubE := sPre_readU64_u64 b hNd (off := FeedOff.publishSlot) (by
      have : FeedOff.publishSlot.toNat + 8 ≤ FeedOff.size.toNat := by decide
      omega)
    rw [hMagE] at hMag
    rw [hPubE] at hPubLe hAge
    exact ⟨hSz, hMag, hPubLe, hAge⟩
  · simp only [hC, ↓reduceIte] at hF ⊢
    by_cases hP : ft = FEED_PYTH_V2
    · simp only [hP, ↓reduceIte] at hF ⊢
      obtain ⟨hLen, hDisc, hVer, hPin, hPtS, hTsS, hTime, hPost⟩ := hF
      have hSz : PythOff.minSize.toNat ≤ (b.acct k).data.size := by
        have := UInt64.le_iff_toNat_le.mp hLen
        omega
      have hMin : PythOff.minSize.toNat = 133 := rfl
      have hZ0 : (0 : UInt64).toNat = 0 := rfl
      have hDiscE := sPre_readU64_u64 b hNd (off := 0) (by omega)
      have hVerE := sPre_readU8_u64 b hNd (off := PythOff.verLevel) (by
        have : PythOff.verLevel.toNat < 133 := by decide
        omega)
      have hFidE := sPre_readPubkey_u64 b hNd (off := PythOff.feedId) (by
        have : PythOff.feedId.toNat + 32 ≤ 133 := by decide
        omega)
      have hPtE := sPre_readU64_u64 b hNd (off := PythOff.publishTime) (by
        have : PythOff.publishTime.toNat + 8 ≤ 133 := by decide
        omega)
      have hPsE := sPre_readU64_u64 b hNd (off := PythOff.postedSlot) (by
        have : PythOff.postedSlot.toNat + 8 ≤ 133 := by decide
        omega)
      rw [hDiscE] at hDisc
      rw [hVerE] at hVer
      rw [hFidE, hFid] at hPin
      rw [hPtE] at hPtS hTime
      rw [hPsE] at hPost
      exact ⟨hSz, hDisc, hVer, hPin, hPtS, hTsS, hTime, hPost⟩
    · simp only [hP, ↓reduceIte] at hF ⊢
      by_cases hCL : ft = FEED_CHAINLINK
      · simp only [hCL, ↓reduceIte] at hF ⊢
        obtain ⟨hLen, hDisc, hVer, hRPos, hLPos, hEntLe, hSlLe, hAge⟩ := hF
        have hSz : ChainlinkOff.headerTotal.toNat + ChainlinkOff.entrySize.toNat ≤ (b.acct k).data.size := by
          have := UInt64.le_iff_toNat_le.mp hLen
          have h1 : (ChainlinkOff.headerTotal + ChainlinkOff.entrySize).toNat =
              ChainlinkOff.headerTotal.toNat + ChainlinkOff.entrySize.toNat := by decide
          omega
        have hHdr : ChainlinkOff.headerTotal.toNat = 200 := rfl
        have hEntS : ChainlinkOff.entrySize.toNat = 48 := rfl
        have hZ0 : (0 : UInt64).toNat = 0 := rfl
        have hDiscE := sPre_readU64_u64 b hNd (off := 0) (by omega)
        have hVerE := sPre_readU8_u64 b hNd (off := ChainlinkOff.version) (by
          have : ChainlinkOff.version.toNat < 200 := by decide
          omega)
        have hRidE := sPre_readU32_u64 b hNd (off := ChainlinkOff.latestRoundId) (by
          have : ChainlinkOff.latestRoundId.toNat + 4 ≤ 200 := by decide
          omega)
        have hLenE := sPre_readU32_u64 b hNd (off := ChainlinkOff.liveLength) (by
          have : ChainlinkOff.liveLength.toNat + 4 ≤ 200 := by decide
          omega)
        have hCurE := sPre_readU32_u64 b hNd (off := ChainlinkOff.liveCursor) (by
          have : ChainlinkOff.liveCursor.toNat + 4 ≤ 200 := by decide
          omega)
        rw [hDiscE] at hDisc
        rw [hVerE] at hVer
        rw [hRidE] at hRPos
        rw [hLenE] at hLPos hEntLe hSlLe hAge
        rw [hCurE] at hEntLe hSlLe hAge
        let liveLen := (byteArrayReadU32 (b.acct k).data ChainlinkOff.liveLength.toNat).toUInt64
        let liveCur := (byteArrayReadU32 (b.acct k).data ChainlinkOff.liveCursor.toNat).toUInt64
        let idx := (liveCur + liveLen - 1) % liveLen
        let entryOff := ChainlinkOff.headerTotal + idx * ChainlinkOff.entrySize
        have hIdxLt : idx.toNat < liveLen.toNat := by
          have hPos : 0 < liveLen.toNat := UInt64.lt_iff_toNat_lt.mp hLPos
          dsimp only [idx]
          rw [UInt64.toNat_mod]
          exact Nat.mod_lt _ hPos
        have hLiveLenBound : liveLen.toNat < 2 ^ 32 := by
          dsimp only [liveLen]
          rw [UInt32.toNat_toUInt64]
          exact UInt32.toNat_lt _
        have hEntNoWrap : entryOff.toNat + ChainlinkOff.entrySize.toNat < 2 ^ 64 := by
          have hM : (idx * ChainlinkOff.entrySize).toNat = idx.toNat * 48 := by
            rw [UInt64.toNat_mul, hEntS, Nat.mod_eq_of_lt (by omega)]
          have hE : entryOff.toNat = 200 + idx.toNat * 48 := by
            dsimp only [entryOff]
            rw [u64_add_toNat_noWrap (by
              rw [hHdr, hM]
              omega), hHdr, hM]
          omega
        have hEntNat : entryOff.toNat + ChainlinkOff.entrySize.toNat ≤ (b.acct k).data.size := by
          have hLe := UInt64.le_iff_toNat_le.mp hEntLe
          rw [u64_add_toNat_noWrap hEntNoWrap] at hLe
          omega
        have hSlOff : (entryOff + ChainlinkOff.entrySlot).toNat =
            entryOff.toNat + ChainlinkOff.entrySlot.toNat := by
          have : ChainlinkOff.entrySlot.toNat = 0 := rfl
          rw [u64_add_toNat_noWrap (by omega)]
        have hSlE := sPre_readU64_u64 b hNd (off := entryOff + ChainlinkOff.entrySlot) (by
          have : ChainlinkOff.entrySlot.toNat = 0 := rfl
          rw [hSlOff]
          omega)
        rw [hSlOff] at hSlE
        rw [hSlE] at hSlLe hAge
        exact ⟨hSz, hDisc, hVer, hRPos, hLPos, hEntNat, hSlLe, hAge⟩
      · simp only [hCL, ↓reduceIte] at hF ⊢
        by_cases hSB : ft = FEED_SWITCHBOARD
        · simp only [hSB, ↓reduceIte] at hF ⊢
          obtain ⟨hLen, hDisc, hNS, hResPos, hResLe, hAge⟩ := hF
          have hSz : SwitchboardOff.minSize.toNat ≤ (b.acct k).data.size := by
            have := UInt64.le_iff_toNat_le.mp hLen
            omega
          have hMin : SwitchboardOff.minSize.toNat = 2392 := rfl
          have hZ0 : (0 : UInt64).toNat = 0 := rfl
          have hDiscE := sPre_readU64_u64 b hNd (off := 0) (by omega)
          have hNSE := sPre_readU8_u64 b hNd (off := SwitchboardOff.numSamples) (by
            have : SwitchboardOff.numSamples.toNat < 2392 := by decide
            omega)
          have hResE := sPre_readU64_u64 b hNd (off := SwitchboardOff.resSlot) (by
            have : SwitchboardOff.resSlot.toNat + 8 ≤ 2392 := by decide
            omega)
          rw [hDiscE] at hDisc
          rw [hNSE] at hNS
          rw [hResE] at hResPos hResLe hAge
          exact ⟨hSz, hDisc, hNS, hResPos, hResLe, hAge⟩
        · simp only [hSB, ↓reduceIte] at hF ⊢

theorem decodeFeedQuote_of_svm {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {k : Fin n} (hNd : b.nonDup k = true)
    {ft : UInt8} {pin : Bool} {expectedFidPtr : Ptr} {maxAge feedP feedC : UInt64}
    (hFr : FeedFreshSvm b.sPre (b.dataPtr k.val)
      (b.sPre.readU64 (b.slotPtr k.val + ABI.accDataLenOffset))
      ft pin expectedFidPtr maxAge b.sPre.slot b.sPre.unixTimestamp)
    (hQ : FeedQuoteSvm b.sPre (b.dataPtr k.val) ft feedP feedC) :
    decodeFeedQuote (b.acct k).data ft = some (feedP, feedC) := by
  have ⟨_, hDLNat⟩ := ammSlot_dataPtr_noWrap b hNd
  unfold FeedQuoteSvm at hQ
  unfold FeedFreshSvm at hFr
  unfold decodeFeedQuote
  by_cases hC : ft = FEED_CUSTOM
  · simp only [hC, ↓reduceIte] at hQ hFr ⊢
    have hSz : FeedOff.size.toNat ≤ (b.acct k).data.size := by
      have := UInt64.le_iff_toNat_le.mp hFr.1
      omega
    have hPrE := sPre_readU64_u64 b hNd (off := FeedOff.price) (by
      have : FeedOff.price.toNat + 8 ≤ FeedOff.size.toNat := by decide
      omega)
    have hCoE := sPre_readU64_u64 b hNd (off := FeedOff.conf) (by
      have : FeedOff.conf.toNat + 8 ≤ FeedOff.size.toNat := by decide
      omega)
    rw [hPrE, hCoE] at hQ
    rw [hQ.1, hQ.2]
  · simp only [hC, ↓reduceIte] at hQ hFr ⊢
    by_cases hP : ft = FEED_PYTH_V2
    · simp only [hP, ↓reduceIte] at hQ hFr ⊢
      have hSz : PythOff.minSize.toNat ≤ (b.acct k).data.size := by
        have := UInt64.le_iff_toNat_le.mp hFr.1
        omega
      have hPrE := sPre_readU64_u64 b hNd (off := PythOff.price) (by
        have : PythOff.price.toNat + 8 ≤ PythOff.minSize.toNat := by decide
        omega)
      have hCoE := sPre_readU64_u64 b hNd (off := PythOff.conf) (by
        have : PythOff.conf.toNat + 8 ≤ PythOff.minSize.toNat := by decide
        omega)
      have hExE := sPre_readU32_u64 b hNd (off := PythOff.expo) (by
        have : PythOff.expo.toNat + 4 ≤ PythOff.minSize.toNat := by decide
        omega)
      rw [hPrE, hCoE, hExE] at hQ
      obtain ⟨hRawP, hQ2⟩ := hQ
      simp only [hRawP, ↓reduceIte]
      split at hQ2
      · rename_i hNeg
        simp only [hNeg, ↓reduceIte, hQ2.1, hQ2.2]
      · rename_i hNeg
        simp only [hNeg, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hPosE, hFP, hFC, hOv⟩ := hQ2
        simp only [hPosE, ↓reduceIte]
        rw [hFP, hFC] at hOv ⊢
        simp only [hOv, ↓reduceIte]
    · simp only [hP, ↓reduceIte] at hQ hFr ⊢
      by_cases hCL : ft = FEED_CHAINLINK
      · simp only [hCL, ↓reduceIte] at hQ hFr ⊢
        obtain ⟨hLen, _, _, _, hLPos, hEntLe, _, _⟩ := hFr
        have hSz : ChainlinkOff.headerTotal.toNat + ChainlinkOff.entrySize.toNat ≤ (b.acct k).data.size := by
          have := UInt64.le_iff_toNat_le.mp hLen
          have h1 : (ChainlinkOff.headerTotal + ChainlinkOff.entrySize).toNat =
              ChainlinkOff.headerTotal.toNat + ChainlinkOff.entrySize.toNat := by decide
          omega
        have hHdr : ChainlinkOff.headerTotal.toNat = 200 := rfl
        have hEntS : ChainlinkOff.entrySize.toNat = 48 := rfl
        have hDecE := sPre_readU8_u64 b hNd (off := ChainlinkOff.decimals) (by
          have : ChainlinkOff.decimals.toNat < 200 := by decide
          omega)
        have hLenE := sPre_readU32_u64 b hNd (off := ChainlinkOff.liveLength) (by
          have : ChainlinkOff.liveLength.toNat + 4 ≤ 200 := by decide
          omega)
        have hCurE := sPre_readU32_u64 b hNd (off := ChainlinkOff.liveCursor) (by
          have : ChainlinkOff.liveCursor.toNat + 4 ≤ 200 := by decide
          omega)
        rw [hDecE, hLenE, hCurE] at hQ
        rw [hLenE] at hLPos hEntLe
        rw [hCurE] at hEntLe
        let liveLen := (byteArrayReadU32 (b.acct k).data ChainlinkOff.liveLength.toNat).toUInt64
        let liveCur := (byteArrayReadU32 (b.acct k).data ChainlinkOff.liveCursor.toNat).toUInt64
        let idx := (liveCur + liveLen - 1) % liveLen
        let entryOff := ChainlinkOff.headerTotal + idx * ChainlinkOff.entrySize
        have hIdxLt : idx.toNat < liveLen.toNat := by
          have hPos : 0 < liveLen.toNat := UInt64.lt_iff_toNat_lt.mp hLPos
          dsimp only [idx]
          rw [UInt64.toNat_mod]
          exact Nat.mod_lt _ hPos
        have hLiveLenBound : liveLen.toNat < 2 ^ 32 := by
          dsimp only [liveLen]
          rw [UInt32.toNat_toUInt64]
          exact UInt32.toNat_lt _
        have hEntNoWrap : entryOff.toNat + ChainlinkOff.entrySize.toNat < 2 ^ 64 := by
          have hM : (idx * ChainlinkOff.entrySize).toNat = idx.toNat * 48 := by
            rw [UInt64.toNat_mul, hEntS, Nat.mod_eq_of_lt (by omega)]
          have hE : entryOff.toNat = 200 + idx.toNat * 48 := by
            dsimp only [entryOff]
            rw [u64_add_toNat_noWrap (by
              rw [hHdr, hM]
              omega), hHdr, hM]
          omega
        have hEntNat : entryOff.toNat + ChainlinkOff.entrySize.toNat ≤ (b.acct k).data.size := by
          have hLe := UInt64.le_iff_toNat_le.mp hEntLe
          rw [u64_add_toNat_noWrap hEntNoWrap] at hLe
          omega
        have hALoOff : (entryOff + ChainlinkOff.entryAnswerLo).toNat =
            entryOff.toNat + ChainlinkOff.entryAnswerLo.toNat := by
          have : ChainlinkOff.entryAnswerLo.toNat + 8 ≤ 48 := by decide
          rw [u64_add_toNat_noWrap (by omega)]
        have hAHiOff : (entryOff + ChainlinkOff.entryAnswerHi).toNat =
            entryOff.toNat + ChainlinkOff.entryAnswerHi.toNat := by
          have : ChainlinkOff.entryAnswerHi.toNat + 8 ≤ 48 := by decide
          rw [u64_add_toNat_noWrap (by omega)]
        have hALoE := sPre_readU64_u64 b hNd (off := entryOff + ChainlinkOff.entryAnswerLo) (by
          have : ChainlinkOff.entryAnswerLo.toNat + 8 ≤ 48 := by decide
          rw [hALoOff]
          omega)
        have hAHiE := sPre_readU64_u64 b hNd (off := entryOff + ChainlinkOff.entryAnswerHi) (by
          have : ChainlinkOff.entryAnswerHi.toNat + 8 ≤ 48 := by decide
          rw [hAHiOff]
          omega)
        rw [hALoOff] at hALoE
        rw [hAHiOff] at hAHiE
        rw [hALoE, hAHiE] at hQ
        obtain ⟨hLPos', hAnsPos, hSc, hC0⟩ := hQ
        dsimp only [entryOff, idx, liveCur, liveLen] at hAnsPos hSc
        simp only [hLPos', hAnsPos, hSc, hC0, ↓reduceIte]
      · simp only [hCL, ↓reduceIte] at hQ hFr ⊢
        by_cases hSB : ft = FEED_SWITCHBOARD
        · simp only [hSB, ↓reduceIte] at hQ hFr ⊢
          have hSz : SwitchboardOff.minSize.toNat ≤ (b.acct k).data.size := by
            have := UInt64.le_iff_toNat_le.mp hFr.1
            omega
          have hVLE := sPre_readU64_u64 b hNd (off := SwitchboardOff.resValLo) (by
            have : SwitchboardOff.resValLo.toNat + 8 ≤ SwitchboardOff.minSize.toNat := by decide
            omega)
          have hVHE := sPre_readU64_u64 b hNd (off := SwitchboardOff.resValHi) (by
            have : SwitchboardOff.resValHi.toNat + 8 ≤ SwitchboardOff.minSize.toNat := by decide
            omega)
          have hSLE := sPre_readU64_u64 b hNd (off := SwitchboardOff.resStdLo) (by
            have : SwitchboardOff.resStdLo.toNat + 8 ≤ SwitchboardOff.minSize.toNat := by decide
            omega)
          have hSHE := sPre_readU64_u64 b hNd (off := SwitchboardOff.resStdHi) (by
            have : SwitchboardOff.resStdHi.toNat + 8 ≤ SwitchboardOff.minSize.toNat := by decide
            omega)
          rw [hVLE, hVHE, hSLE, hSHE] at hQ
          obtain ⟨hVPos, hP6, hC6⟩ := hQ
          simp only [hVPos, hP6, hC6, ↓reduceIte]
        · simp only [hSB, ↓reduceIte] at hQ ⊢

theorem oracleAmmQuoteContent_of_tx {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {post : SvmState}
    (b : TxSlotBundle c ms sg ix pid 3)
    (hNd0 : b.nonDup 0 = true) (hNd1 : b.nonDup 1 = true) (hNd2 : b.nonDup 2 = true)
    (hSz0 : (b.acct 0).data.size = 1856) (hSz2 : (b.acct 2).data.size = PflOff.size.toNat)
    {reqSeq mid maxQty markP maxMove mSlot : UInt64}
    {mode takerIsLong isRamping : UInt8}
    (hMSlot8 : mSlot.toNat < 8) (hMarkPos : 0 < markP)
    (hBody : oracleAmmQuoteBody (b.dataPtr 0)
      (b.dataPtr 0 + AmmOff.slotsBase + mSlot * AmmOff.slotStride)
      (b.dataPtr 2) (b.slotPtr 1) reqSeq mid maxQty markP maxMove mSlot
      (b.sPre.readU8 (b.dataPtr 0 + AmmOff.allowedCount)).toUInt64
      mode takerIsLong isRamping b.sPre = .ok () post)
    (rb : SlotReadback b post ⟨0, by decide⟩) :
    OracleAmmQuoteContent c (b.acct 0).data (b.acct 1).data (b.acct 2).data mSlot.toNat
      mode takerIsLong isRamping mid maxQty markP maxMove
      (readQuotePrice ((commitTx c ms sg post).acctOrEmpty (b.key 0)).data 0)
      (readQuoteQty ((commitTx c ms sg post).acctOrEmpty (b.key 0)).data 0) := by
  have ⟨hD0NW, _⟩ := ammSlot_dataPtr_noWrap b hNd0
  have ⟨hD1NW, hDL1⟩ := ammSlot_dataPtr_noWrap b hNd1
  have ⟨hD2NW, _⟩ := ammSlot_dataPtr_noWrap b hNd2
  have hInfo0 := b.slot_info hNd0
  have hInfo1 := b.slot_info hNd1
  have hInfo2 := b.slot_info hNd2
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hInfo0 hInfo1 hInfo2 hD0NW hD1NW hD2NW hDL1
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hD0Lo : ACC_MEM_LO.toNat ≤ (b.dataPtr 0).toNat := by
    have hDP : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 := by
      change (b.slotPtr 0 + 88).toNat = _
      have := hInfo0.2.1
      rw [u64_add_toNat_noWrap (by omega), h88]
    have := hInfo0.1
    omega
  have hD2Lo : ACC_MEM_LO.toNat ≤ (b.dataPtr 2).toNat := by
    have hDP : (b.dataPtr 2).toNat = (b.slotPtr 2).toNat + 88 := by
      change (b.slotPtr 2 + 88).toNat = _
      have := hInfo2.2.1
      rw [u64_add_toNat_noWrap (by omega), h88]
    have := hInfo2.1
    omega
  have hS1Lo : ACC_MEM_LO.toNat ≤ (b.slotPtr 1).toNat := hInfo1.1
  have hS1Hi : (b.slotPtr 1).toNat + 88 < 2 ^ 64 := by
    have := hInfo1.2.1
    omega
  let sPtr := b.dataPtr 0 + AmmOff.slotsBase + mSlot * AmmOff.slotStride
  have hSPtrNat : sPtr.toNat = (b.dataPtr 0).toNat + 384 + mSlot.toNat * 184 := by
    have h384 : AmmOff.slotsBase.toNat = 384 := rfl
    have h184 : AmmOff.slotStride.toNat = 184 := rfl
    have hM : (mSlot * AmmOff.slotStride).toNat = mSlot.toNat * 184 := by
      rw [UInt64.toNat_mul, h184, Nat.mod_eq_of_lt (by omega)]
    have hA1 : (b.dataPtr 0 + AmmOff.slotsBase).toNat = (b.dataPtr 0).toNat + 384 := by
      rw [u64_add_toNat_noWrap (by
        rw [h384]
        omega), h384]
    dsimp only [sPtr]
    rw [u64_add_toNat_noWrap (by
      rw [hA1, hM]
      omega), hA1, hM]
  have hSpLo : 40 ≤ b.sPre.stackSp.toNat := by
    have : b.sPre.stackSp = STACK_MEM_HI := rfl
    rw [this]
    decide
  have hSpHi : b.sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have : b.sPre.stackSp = STACK_MEM_HI := rfl
    rw [this]
    exact Nat.le_refl _
  have hRes := oracleAmmQuoteBody_content_svm hD0Lo (by omega)
    (show ACC_MEM_LO.toNat ≤ sPtr.toNat by omega)
    (show sPtr.toNat + 184 < 2 ^ 64 by omega)
    hD2Lo (by omega) hS1Lo hS1Hi
    (show (b.dataPtr 1).toNat + (b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset)).toNat < 2 ^ 64 by omega)
    hSpLo hSpHi hMarkPos hBody
  obtain ⟨ammSlot, hSlotLoop, hLegFresh, feedP, feedC, hQuoteS, hFreshS, hFPPos, hFPLe, hConfLe, hRest⟩ := hRes
  have hIdxEq : ammSlot.toNat = findPflLegIdx (b.acct 2).data mid :=
    findPflLegSlotLoop_eq_idx b hNd2 hSz2 hSlotLoop
  have hSlotOffEq : ∀ (fOff : UInt64), fOff.toNat < 184 →
      sPtr + fOff =
        b.dataPtr 0 + UInt64.ofNat (AmmOff.slotsBase.toNat + mSlot.toNat * AmmOff.slotStride.toNat +
          fOff.toNat) := by
    intro fOff hf
    rw [UInt64.add_assoc, UInt64.add_assoc]
    apply congrArg (b.dataPtr 0 + ·)
    apply UInt64.toNat_inj.mp
    have h384 : AmmOff.slotsBase.toNat = 384 := rfl
    have h184 : AmmOff.slotStride.toNat = 184 := rfl
    have hM : (mSlot * AmmOff.slotStride).toNat = mSlot.toNat * 184 := by
      rw [UInt64.toNat_mul, h184, Nat.mod_eq_of_lt (by omega)]
    have hA : (mSlot * AmmOff.slotStride + fOff).toNat = mSlot.toNat * 184 + fOff.toNat := by
      rw [u64_add_toNat_noWrap (by
        rw [hM]
        omega), hM]
    rw [u64_add_toNat_noWrap (by
      rw [h384, hA]
      omega), u64_ofNat_small_toNat (by
      rw [h384, h184]
      omega), h384, h184, hA]
    omega
  -- Readbacks for all ctx, slot, portfolio, and post quote fields
  have hS8 : ∀ (fOff : UInt64), fOff.toNat < 184 →
      b.sPre.readU8 (sPtr + fOff) =
        byteArrayRead (b.acct 0).data (AmmOff.slotsBase.toNat + mSlot.toNat * AmmOff.slotStride.toNat +
          fOff.toNat) := by
    intro fOff hf
    rw [hSlotOffEq fOff hf]
    exact sPre_readU8_data b hNd0 (by
      have h384 : AmmOff.slotsBase.toNat = 384 := rfl
      have h184 : AmmOff.slotStride.toNat = 184 := rfl
      rw [hSz0, h384, h184]
      omega)
  have hS16 : ∀ (fOff : UInt64), fOff.toNat + 2 ≤ 184 →
      b.sPre.readU16 (sPtr + fOff) =
        byteArrayReadU16 (b.acct 0).data (AmmOff.slotsBase.toNat + mSlot.toNat * AmmOff.slotStride.toNat +
          fOff.toNat) := by
    intro fOff hf
    rw [hSlotOffEq fOff (by omega)]
    exact amm_sPre_readU16_data b hNd0 (by
      have h384 : AmmOff.slotsBase.toNat = 384 := rfl
      have h184 : AmmOff.slotStride.toNat = 184 := rfl
      rw [hSz0, h384, h184]
      omega)
  have hS64 : ∀ (fOff : UInt64), fOff.toNat + 8 ≤ 184 →
      b.sPre.readU64 (sPtr + fOff) =
        byteArrayReadU64 (b.acct 0).data (AmmOff.slotsBase.toNat + mSlot.toNat * AmmOff.slotStride.toNat +
          fOff.toNat) := by
    intro fOff hf
    rw [hSlotOffEq fOff (by omega)]
    exact sPre_readU64_data b hNd0 (by
      have h384 : AmmOff.slotsBase.toNat = 384 := rfl
      have h184 : AmmOff.slotStride.toNat = 184 := rfl
      rw [hSz0, h384, h184]
      omega)
  have hSFid : readPubkey b.sPre (sPtr + AmmSlotOff.feedId) =
      (readAmmSlot (b.acct 0).data mSlot.toNat).feedId := by
    rw [hSlotOffEq AmmSlotOff.feedId (by decide)]
    exact sPre_readPubkey_data b hNd0 (by
      have h384 : AmmOff.slotsBase.toNat = 384 := rfl
      have h184 : AmmOff.slotStride.toNat = 184 := rfl
      have hFI : AmmSlotOff.feedId.toNat = 104 := rfl
      rw [hSz0, h384, h184, hFI]
      omega)
  have hC8 : ∀ (o : UInt64), o.toNat < 1856 →
      b.sPre.readU8 (b.dataPtr 0 + o) = byteArrayRead (b.acct 0).data o.toNat :=
    fun o ho => sPre_readU8_u64 b hNd0 (by omega)
  have hC64 : ∀ (o : UInt64), o.toNat + 8 ≤ 1856 →
      b.sPre.readU64 (b.dataPtr 0 + o) = byteArrayReadU64 (b.acct 0).data o.toNat :=
    fun o ho => sPre_readU64_u64 b hNd0 (by omega)
  have hP64 : ∀ (o : UInt64), o.toNat + 8 ≤ PflOff.size.toNat →
      b.sPre.readU64 (b.dataPtr 2 + o) = byteArrayReadU64 (b.acct 2).data o.toNat :=
    fun o ho => sPre_readU64_u64 b hNd2 (by omega)
  have hExecEq : post.readU64 (b.dataPtr 0 + AmmOff.quotesBase) =
      readQuotePrice ((commitTx c ms sg post).acctOrEmpty (b.key 0)).data 0 :=
    (slotReadback_readU64_u64 rb (by
      change AmmOff.quotesBase.toNat + 8 ≤ (b.acct 0).data.size
      rw [hSz0]
      decide)).symm
  have hFillEq : post.readU64 (b.dataPtr 0 + (AmmOff.quotesBase + 8)) =
      readQuoteQty ((commitTx c ms sg post).acctOrEmpty (b.key 0)).data 0 :=
    (slotReadback_readU64_u64 rb (by
      change (AmmOff.quotesBase + 8).toNat + 8 ≤ (b.acct 0).data.size
      rw [hSz0]
      decide)).symm
  have hSlotLtIff : (ammSlot < MAX_LEGS) ↔ (findPflLegIdx (b.acct 2).data mid < MAX_LEGS.toNat) := by
    rw [← hIdxEq]
    exact UInt64.lt_iff_toNat_lt
  have hLegRead : ammSlot < MAX_LEGS →
      b.sPre.readU8 (b.dataPtr 2 + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.side) =
        (readPflLeg (b.acct 2).data (findPflLegIdx (b.acct 2).data mid)).side ∧
      b.sPre.readU64 (b.dataPtr 2 + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis) =
        (readPflLeg (b.acct 2).data (findPflLegIdx (b.acct 2).data mid)).rawBasis ∧
      b.sPre.readU8 (b.dataPtr 2 + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.bankruptMark) =
        (readPflLeg (b.acct 2).data (findPflLegIdx (b.acct 2).data mid)).bankruptMark ∧
      b.sPre.readU64 (b.dataPtr 2 + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.lastRefreshSlot) =
        (readPflLeg (b.acct 2).data (findPflLegIdx (b.acct 2).data mid)).lastRefreshSlot ∧
      b.sPre.readU8 (b.dataPtr 2 + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.postOracle) =
        (readPflLeg (b.acct 2).data (findPflLegIdx (b.acct 2).data mid)).postOracle := by
    intro hLt
    have hLt8 : ammSlot.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hLt
    have hAS : ammSlot = UInt64.ofNat ammSlot.toNat :=
      UInt64.toNat_inj.mp (u64_ofNat_small_toNat (by omega)).symm
    have hPfl : PflOff.size.toNat = 976 := rfl
    have h144 : PflOff.headerSize.toNat = 144 := rfl
    have h104 : PflOff.legStride.toNat = 104 := rfl
    rw [hAS, ← hIdxEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [pflLegPtr_add_eq hLt8 (by decide)]
      exact sPre_readU8_data b hNd2 (by
        have : LegOff.side.toNat < 104 := by decide
        rw [hSz2, hPfl, h144, h104]
        omega)
    · rw [pflLegPtr_add_eq hLt8 (by decide)]
      exact sPre_readU64_data b hNd2 (by
        have : LegOff.rawBasis.toNat + 8 ≤ 104 := by decide
        rw [hSz2, hPfl, h144, h104]
        omega)
    · rw [pflLegPtr_add_eq hLt8 (by decide)]
      exact sPre_readU8_data b hNd2 (by
        have : LegOff.bankruptMark.toNat < 104 := by decide
        rw [hSz2, hPfl, h144, h104]
        omega)
    · rw [pflLegPtr_add_eq hLt8 (by decide)]
      exact sPre_readU64_data b hNd2 (by
        have : LegOff.lastRefreshSlot.toNat + 8 ≤ 104 := by decide
        rw [hSz2, hPfl, h144, h104]
        omega)
    · rw [pflLegPtr_add_eq hLt8 (by decide)]
      exact sPre_readU8_data b hNd2 (by
        have : LegOff.postOracle.toNat < 104 := by decide
        rw [hSz2, hPfl, h144, h104]
        omega)
  have hSideEq : (if ammSlot < MAX_LEGS then
        b.sPre.readU8 (b.dataPtr 2 + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.side)
      else SIDE_FLAT) =
      (if findPflLegIdx (b.acct 2).data mid < MAX_LEGS.toNat then
        (readPflLeg (b.acct 2).data (findPflLegIdx (b.acct 2).data mid)).side else SIDE_FLAT) := by
    by_cases hLt : ammSlot < MAX_LEGS
    · have hLt' : findPflLegIdx (b.acct 2).data mid < MAX_LEGS.toNat := hSlotLtIff.mp hLt
      simp only [hLt, hLt', ↓reduceIte]
      exact (hLegRead hLt).1
    · have hLt' : ¬ (findPflLegIdx (b.acct 2).data mid < MAX_LEGS.toNat) := fun h => hLt (hSlotLtIff.mpr h)
      simp only [hLt, hLt', ↓reduceIte]
  have hInvEq : (if ammSlot < MAX_LEGS then
        b.sPre.readU64 (b.dataPtr 2 + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis)
      else 0) =
      (if findPflLegIdx (b.acct 2).data mid < MAX_LEGS.toNat then
        (readPflLeg (b.acct 2).data (findPflLegIdx (b.acct 2).data mid)).rawBasis else 0) := by
    by_cases hLt : ammSlot < MAX_LEGS
    · have hLt' : findPflLegIdx (b.acct 2).data mid < MAX_LEGS.toNat := hSlotLtIff.mp hLt
      simp only [hLt, hLt', ↓reduceIte]
      exact (hLegRead hLt).2.1
    · have hLt' : ¬ (findPflLegIdx (b.acct 2).data mid < MAX_LEGS.toNat) := fun h => hLt (hSlotLtIff.mpr h)
      simp only [hLt, hLt', ↓reduceIte]
  have hQuoteOk : decodeFeedQuote (b.acct 1).data
      (readAmmSlot (b.acct 0).data mSlot.toNat).feedType = some (feedP, feedC) := by
    rw [hS8 AmmSlotOff.feedType (by decide)] at hQuoteS hFreshS
    exact decodeFeedQuote_of_svm b hNd1 hFreshS hQuoteS
  have hFreshOk : FeedFreshOk (b.acct 1).data
      (readAmmSlot (b.acct 0).data mSlot.toNat).feedType
      (((readAmmSlot (b.acct 0).data mSlot.toNat).flags &&& 1) != 0)
      (readAmmSlot (b.acct 0).data mSlot.toNat).feedId
      (readAmmSlot (b.acct 0).data mSlot.toNat).maxFeedAge c.slot c.unixTimestamp := by
    rw [hS8 AmmSlotOff.feedType (by decide), hS8 AmmSlotOff.flags (by decide),
      hS64 AmmSlotOff.maxFeedAge (by decide)] at hFreshS
    exact feedFreshOk_of_svm b hNd1 hSFid hFreshS
  unfold OracleAmmQuoteContent
  dsimp only
  refine ⟨?_, feedP, feedC, hQuoteOk, hFreshOk, hFPPos, hFPLe, ?_, ?_⟩
  · intro hLt hNe
    have hLt' : ammSlot < MAX_LEGS := hSlotLtIff.mpr hLt
    have hLR := hLegRead hLt'
    have hNe' : (if ammSlot < MAX_LEGS then
        b.sPre.readU8 (b.dataPtr 2 + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.side)
      else SIDE_FLAT) ≠ SIDE_FLAT := by
      rw [hSideEq]
      simpa [hLt] using hNe
    have ⟨hBM, hLRf, hPO⟩ := hLegFresh hLt' hNe'
    rw [hLR.2.2.1] at hBM
    rw [hLR.2.2.2.1] at hLRf
    rw [hLR.2.2.2.2] at hPO
    exact ⟨hBM, hLRf, hPO⟩
  · rw [hS64 AmmSlotOff.maxConfBps (by decide)] at hConfLe
    exact hConfLe
  · rw [hSideEq, hInvEq, hExecEq, hFillEq,
      hS64 AmmSlotOff.maxFillQty (by decide),
      hS64 AmmSlotOff.maxInvQty (by decide),
      hS16 AmmSlotOff.imBps (by decide),
      hS64 AmmSlotOff.minMm (by decide),
      hC64 AmmOff.confMultBps (by decide),
      hC64 AmmOff.exitRequestSlot (by decide),
      hC64 AmmOff.exitUnlockSlot (by decide),
      hC8 AmmOff.paused (by decide),
      hC64 AmmOff.maxUtilBps (by decide),
      hC8 AmmOff.allowedCount (by decide),
      hP64 PflOff.capital (by decide),
      hP64 PflOff.totalLockedMm (by decide),
      hP64 PflOff.totalIm (by decide)] at hRest
    have hAllowNat : (byteArrayRead (b.acct 0).data AmmOff.allowedCount.toNat).toUInt64.toNat =
        (byteArrayRead (b.acct 0).data AmmOff.allowedCount.toNat).toNat :=
      UInt8.toNat_toUInt64 _
    have hImBpsNat : (byteArrayReadU16 (b.acct 0).data
        (AmmOff.slotsBase.toNat + mSlot.toNat * AmmOff.slotStride.toNat +
          AmmSlotOff.imBps.toNat)).toUInt64.toNat =
        (byteArrayReadU16 (b.acct 0).data
        (AmmOff.slotsBase.toNat + mSlot.toNat * AmmOff.slotStride.toNat +
          AmmSlotOff.imBps.toNat)).toNat :=
      UInt16.toNat_toUInt64 _
    rw [hAllowNat, hImBpsNat] at hRest
    exact hRest

end Percolator.Matchers.Proofs
