import Percolator.Oracles.Audit.EwmaOracle
import Percolator.Oracles.Proofs.EwmaOracleCrank
import Percolator.Oracles.Proofs.EwmaPyth
import Percolator.Oracles.Proofs.OraclesPyth

/-!
# Percolator.Oracles.Proofs.EwmaOracleSettle

Kernel-pure proofs of `EwmaOracle` Promises 5 and 6 directly over REAL
`Percolator.EwmaOracle.dispatch` (Op 2 `handleTriggerSettle`, non-CPI):
- `ewmaTriggerSettleMonotonicAndFrame_proved`: `MODE_TERMINAL`, `STATE_LIVE`,
  active market, `expirySlot ≤ c.slot`, pinned `settleFeed`/`settleFeedOwner`,
  Custom freshness/post-expiry/conf/bounds checks, irreversible latch of
  `settledPrice` and `STATE_SETTLING`/`STATE_TERMINATED`, and exact frame
  preservation on all non-`cfg` accounts.
- `ewmaTriggerSettleRejectsAfterHoursOrPremature_proved`: rejects with zero
  state mutation on after-hours mode, non-live state, premature slot, or
  pre-expiry / out-of-bounds Custom settle feed.
-/
namespace Percolator.Oracles.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.SymExec LeanSVM.Math LeanSVM.AccountView
open Percolator Percolator.OracleAdapter Percolator.EwmaOracle Percolator.Oracles.Audit

/-! ### Op 2 (`handleTriggerSettle`) Core Extraction & Proofs of Promises 5–6 -/

private theorem settle_two_stores_ok {d : Ptr} {sPrice : UInt64} {stByte : UInt8}
    {s1 post : SvmState}
    (hSp : s1.stackSp.toNat < ACC_MEM_LO.toNat)
    (hValid : SpanValid d EwoOff.size)
    (hOk : (do
      storeU64 d EwoOff.settledPrice sPrice
      storeU8 d EwoOff.state stByte) s1 = .ok () post) :
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (d + EwoOff.settledPrice) 8 x → x ≠ d + EwoOff.state →
      post.mem x = s1.mem x) ∧
    post.readU64 (d + EwoOff.settledPrice) = sPrice ∧
    post.readU8 (d + EwoOff.state) = stByte := by
  svm_symexec hOk
  refine ⟨fun x hAcc hNotSp hNeSt => hframe.1 x fun hW => ?_, by svm_frame_close, by svm_frame_close⟩
  have hNW : d.toNat + 376 ≤ 2 ^ 64 := by
    have h376 : EwoOff.size.toNat = 376 := rfl
    exact Nat.le_of_lt (h376 ▸ hValid.2)
  rcases hW with hLt | hW
  · omega
  · rcases hW with hW1 | hW2
    · unfold WSpan at hW1
      apply hNotSp
      unfold inSpanNat
      have h344 : (d + EwoOff.settledPrice).toNat = d.toNat + 344 := by
        have hO : EwoOff.settledPrice.toNat = 344 := rfl
        rw [UInt64.toNat_add, hO, Nat.mod_eq_of_lt (by omega)]
      have hxLt : x.toNat < 2 ^ 64 := x.toNat_lt
      omega
    · unfold WSpan at hW2
      apply hNeSt
      apply UInt64.toNat_inj.mp
      have h4 : (d + EwoOff.state).toNat = d.toNat + 4 := by
        have hO : EwoOff.state.toNat = 4 := rfl
        rw [UInt64.toNat_add, hO, Nat.mod_eq_of_lt (by omega)]
      have hxLt : x.toNat < 2 ^ 64 := x.toNat_lt
      omega

private theorem triggerSettle_ok_facts
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {post : SvmState}
    (hB : AgaveTxBounds c ms sg ix)
    (hOk : handleTriggerSettle ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post) :
    ∃ cfg mkt settleFeed percProg rest,
      ms = cfg :: mkt :: settleFeed :: percProg :: rest ∧
      metaIsWritable ms cfg.key = true ∧
      (c.acctOrEmpty cfg.key).owner = pid ∧
      (c.acctOrEmpty cfg.key).data.size = EwoOff.size.toNat ∧
      let e0 := readEwma (c.acctOrEmpty cfg.key).data
      e0.magic = MAGIC_EWMA_ORACLE ∧
      e0.mode = MODE_TERMINAL ∧
      e0.state = STATE_LIVE ∧
      percProg.key = e0.percProg ∧
      mkt.key = e0.market ∧
      (c.acctOrEmpty mkt.key).owner = percProg.key ∧
      byteArrayRead (c.acctOrEmpty mkt.key).data MktOff.status.toNat = STATUS_ACTIVE ∧
      e0.expirySlot ≤ c.slot ∧
      settleFeed.key = e0.settleFeed ∧
      (c.acctOrEmpty settleFeed.key).owner = e0.settleFeedOwner ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) + EwoOff.settledPrice) 8 x →
        x ≠ dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) + EwoOff.state →
        post.mem x = (serializeTx c ms sg ix pid).mem x) ∧
      (post.readU8 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) + EwoOff.state) =
          STATE_SETTLING ∨
       post.readU8 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) + EwoOff.state) =
          STATE_TERMINATED) ∧
      e0.minSettlePrice ≤
        post.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) + EwoOff.settledPrice) ∧
      post.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) + EwoOff.settledPrice) ≤
        e0.maxSettlePrice ∧
      (e0.settleFeedKind = FEED_CUSTOM →
        let sData := (c.acctOrEmpty settleFeed.key).data
        let f0 := readCustomFeed sData
        let effMaxAge :=
          if e0.settleFeedKind != e0.feedKind || e0.settleMaxAge < e0.maxFeedAge
          then e0.settleMaxAge else e0.maxFeedAge
        e0.expirySlot ≤ f0.publishSlot ∧
        customValidQuote sData c.slot effMaxAge e0.settleMaxConfBps f0.price f0.conf ∧
        post.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) + EwoOff.settledPrice) =
          f0.price ∧
        post.readU8 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) + EwoOff.state) =
          (if byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat == f0.price
           then STATE_TERMINATED else STATE_SETTLING)) ∧
      (e0.settleFeedKind = FEED_PYTH_V2 →
        let sData := (c.acctOrEmpty settleFeed.key).data
        let p0 := readPythV2 sData
        let effMaxAge :=
          if e0.settleFeedKind != e0.feedKind || e0.settleMaxAge < e0.maxFeedAge
          then e0.settleMaxAge else e0.maxFeedAge
        ((e0.flags &&& FLAG_PIN_SETTLE_FID) ≠ 0 →
          p0.feedId = byteArrayReadPubkey (c.acctOrEmpty cfg.key).data EwoOff.settleFeedId.toNat) ∧
        e0.expirySlot ≤ p0.postedSlot ∧
        (c.unixTimestamp < p0.publishTime ∨
          c.unixTimestamp - p0.publishTime ≤ (c.slot - e0.expirySlot) / 3) ∧
        ∃ feedP feedC,
          pythValidQuote sData c.slot c.unixTimestamp effMaxAge e0.settleMaxConfBps feedP feedC ∧
          post.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) + EwoOff.settledPrice) =
            feedP ∧
          post.readU8 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) + EwoOff.state) =
            (if byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat == feedP
             then STATE_TERMINATED else STATE_SETTLING)) := by
  have hv := hB.valid_input pid
  have hSpLen : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
  unfold handleTriggerSettle at hOk
  obtain ⟨⟨n, cfgP, ixS, progIdP⟩, hParse, hOk⟩ := step_parseIxOnly hOk
  rw [hv.parseIxOnly_valid] at hParse
  cases hParse
  svm_symexec hOk
  have hLenGe4 : 4 ≤ ms.length := length_ge_of_u64 hB (by decide) hreq
  rcases ms with _ | ⟨cfg, _ | ⟨mkt, _ | ⟨settleFeed, _ | ⟨percProg, rest⟩⟩⟩⟩
  · simp at hLenGe4
  · simp at hLenGe4
  · simp at hLenGe4
  · simp at hLenGe4
  rw [hv.nextCursor_at (k := 0) (by simp [hSpLen])] at hcursor
  cases hcursor
  rw [hv.nextCursor_at (k := 1) (by simp [hSpLen])] at hcursor_1
  cases hcursor_1
  rw [hv.nextCursor_at (k := 2) (by simp [hSpLen])] at hcursor_2
  cases hcursor_2
  have hnd0 : ((txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg)[0]'(by
      simp [hSpLen])).isDup = false :=
    nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hreq_1.1.1.1
  have hnd1 : ((txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg)[1]'(by
      simp [hSpLen])).isDup = false :=
    nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hreq_1.1.1.2
  have hnd2 : ((txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg)[2]'(by
      simp [hSpLen])).isDup = false :=
    nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hreq_1.1.2
  have hnd3 : ((txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg)[3]'(by
      simp [hSpLen])).isDup = false :=
    nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hreq_1.2
  have hI0 := serializeTx_slot_info c (cfg :: mkt :: settleFeed :: percProg :: rest)
    sg ix pid hB (j := 0) (by simp) hnd0
  have hI1 := serializeTx_slot_info c (cfg :: mkt :: settleFeed :: percProg :: rest)
    sg ix pid hB (j := 1) (by simp) hnd1
  have hI2 := serializeTx_slot_info c (cfg :: mkt :: settleFeed :: percProg :: rest)
    sg ix pid hB (j := 2) (by simp) hnd2
  have hI3 := serializeTx_slot_info c (cfg :: mkt :: settleFeed :: percProg :: rest)
    sg ix pid hB (j := 3) (by simp) hnd3
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hI0 hI1 hI2 hI3
  have hCfgWrt : metaIsWritable (cfg :: mkt :: settleFeed :: percProg :: rest) cfg.key = true :=
    hI0.2.2.2.2.2.2.2.2.1.mp hreq_2
  have hCfgOwn : (c.acctOrEmpty cfg.key).owner = pid := by
    have hPid := serializeTx_progId_eq c (cfg :: mkt :: settleFeed :: percProg :: rest) sg ix pid hB
    rw [hI0.2.2.2.2.1, hPid] at hreq_3
    exact hreq_3
  have hCfgSz : (c.acctOrEmpty cfg.key).data.size = EwoOff.size.toNat := by
    rw [hI0.2.2.2.2.2.2.1] at hreq_4
    have hT := congrArg UInt64.toNat hreq_4
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hI0.2.1
                                                  omega)] at hT
    exact hT
  have hCfgMag : (readEwma (c.acctOrEmpty cfg.key).data).magic = MAGIC_EWMA_ORACLE := by
    have hR := serializeTx_slot_readU32 c (cfg :: mkt :: settleFeed :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 0 (by
        simp only [List.getElem_cons_zero, hCfgSz]
        decide)
    simpa [readEwma, EwoOff.magic] using hR.symm.trans hreq_5
  have hCfgMode : (readEwma (c.acctOrEmpty cfg.key).data).mode = MODE_TERMINAL := by
    have hR := serializeTx_slot_readU8 c (cfg :: mkt :: settleFeed :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 9 (by
        simp only [List.getElem_cons_zero, hCfgSz]
        decide)
    simpa [readEwma, EwoOff.mode] using hR.symm.trans hreq_6
  have hCfgState : (readEwma (c.acctOrEmpty cfg.key).data).state = STATE_LIVE := by
    have hR := serializeTx_slot_readU8 c (cfg :: mkt :: settleFeed :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 4 (by
        simp only [List.getElem_cons_zero, hCfgSz]
        decide)
    simpa [readEwma, EwoOff.state] using hR.symm.trans hreq_7
  have hPercPin : percProg.key = (readEwma (c.acctOrEmpty cfg.key).data).percProg := by
    have hR := serializeTx_slot_readPubkey c (cfg :: mkt :: settleFeed :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 16 (by
        simp only [List.getElem_cons_zero, hCfgSz]
        decide)
    simp only [List.getElem_cons_zero] at hR
    rw [hI3.2.2.2.1, show EwoOff.percProg = UInt64.ofNat 16 from rfl, hR] at hreq_8
    exact hreq_8
  have hMktPin : mkt.key = (readEwma (c.acctOrEmpty cfg.key).data).market := by
    have hR := serializeTx_slot_readPubkey c (cfg :: mkt :: settleFeed :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 48 (by
        simp only [List.getElem_cons_zero, hCfgSz]
        decide)
    simp only [List.getElem_cons_zero] at hR
    rw [hI1.2.2.2.1, show EwoOff.market = UInt64.ofNat 48 from rfl, hR] at hreq_9
    exact hreq_9
  have hMktOwn : (c.acctOrEmpty mkt.key).owner = percProg.key := by
    rw [hI1.2.2.2.2.1, hI3.2.2.2.1] at hreq_10
    exact hreq_10
  have hMktSz : (c.acctOrEmpty mkt.key).data.size = MktOff.size.toNat := by
    rw [hI1.2.2.2.2.2.2.1] at hreq_11
    have hT := congrArg UInt64.toNat hreq_11
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hI1.2.1
                                                  omega)] at hT
    exact hT
  have hMktStat : byteArrayRead (c.acctOrEmpty mkt.key).data MktOff.status.toNat =
      STATUS_ACTIVE := by
    have hR := serializeTx_slot_readU8 c (cfg :: mkt :: settleFeed :: percProg :: rest)
      sg ix pid hB (j := 1) (by simp) hnd1 MktOff.status.toNat (by
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, hMktSz]
        decide)
    simpa only [List.getElem_cons_succ, List.getElem_cons_zero] using hR.symm.trans hreq_13
  obtain ⟨⟨curSlot, curTs⟩, s1, hClk, hOk⟩ := step_bind hOk
  have hClk' : getClockSlotAndTs
      { serializeTx c (cfg :: mkt :: settleFeed :: percProg :: rest) sg ix pid with
        cpiHandler := defaultCpiHandler } = .ok (curSlot, curTs) s1 := by
    simpa [serializeTx] using hClk
  obtain ⟨hSlEq, _, hS1Mem⟩ := getClockSlotAndTs_ok_of_serializeTx hClk'
  have hTsEq : curTs = c.unixTimestamp := getClockSlotAndTs_ts_of_serializeTx hClk'
  have hS1U8 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat →
      s1.readU8 p = (serializeTx c (cfg :: mkt :: settleFeed :: percProg :: rest)
        sg ix pid).readU8 p := fun p hp => hS1Mem p hp
  have hS1U64 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 →
      s1.readU64 p = (serializeTx c (cfg :: mkt :: settleFeed :: percProg :: rest)
        sg ix pid).readU64 p := fun p hp hnw =>
    readU64_eq_of_inSpanNat hnw fun x hx => hS1Mem x (by unfold inSpanNat at hx
                                                         omega)
  have hS1Pk : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 →
      readPubkey s1 p = readPubkey (serializeTx c
        (cfg :: mkt :: settleFeed :: percProg :: rest) sg ix pid) p := fun p hp hnw =>
    readPubkey_eq_of_inSpanNat hnw fun x hx => hS1Mem x (by unfold inSpanNat at hx
                                                            omega)
  have hS1Sp : s1.stackSp.toNat < ACC_MEM_LO.toNat := by
    have hSp0 : (serializeTx c (cfg :: mkt :: settleFeed :: percProg :: rest) sg ix pid).stackSp =
        STACK_MEM_HI := rfl
    have hSpLo : 40 ≤ (serializeTx c (cfg :: mkt :: settleFeed :: percProg :: rest)
        sg ix pid).stackSp.toNat := by
      rw [hSp0]
      decide
    unfold getClockSlotAndTs at hClk
    svm_symexec hClk
    have hHiLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hLe := hstack.2
    rw [hSp0] at hLe
    omega
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hD0 := dataPtr_toNat_of_lt
    (a := accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0)
    (by omega)
  have hD1 := dataPtr_toNat_of_lt
    (a := accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 1)
    (by omega)
  have hD2 := dataPtr_toNat_of_lt
    (a := accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 2)
    (by omega)
  have hK2 := keyPtr_toNat_of_lt
    (a := accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 2)
    (by omega)
  have hO2 := ownerPtr_toNat_of_lt
    (a := accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 2)
    (by omega)
  have hCfgOffNat : ∀ (off : Nat), off + 32 ≤ 376 →
      (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0)
        + UInt64.ofNat off).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0).toNat +
        88 + off := by
    intro off hOff
    rw [UInt64.toNat_add, hD0, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  dsimp only at hOk
  svm_symexec hOk
  have hExpEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) + EwoOff.expirySlot) =
      (readEwma (c.acctOrEmpty cfg.key).data).expirySlot := by
    have h1 := hS1U64 _
      (by rw [hCfgOffNat 296 (by decide)]
          omega)
      (by rw [hCfgOffNat 296 (by decide)]
          omega)
    have h2 := serializeTx_slot_readU64 c (cfg :: mkt :: settleFeed :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 296 (by
        simp only [List.getElem_cons_zero, hCfgSz]
        decide)
    simpa [readEwma, EwoOff.expirySlot] using h1.trans h2
  have hExpLe : (readEwma (c.acctOrEmpty cfg.key).data).expirySlot ≤ c.slot := by
    rw [← hSlEq, ← hExpEq]
    exact hreq_14
  have hSFKindEq : s1.readU8 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) + EwoOff.settleFeedKind) =
      (readEwma (c.acctOrEmpty cfg.key).data).settleFeedKind := by
    have h1 := hS1U8 _ (by rw [hCfgOffNat 7 (by decide)]
                           omega)
    have h2 := serializeTx_slot_readU8 c (cfg :: mkt :: settleFeed :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 7 (by
        simp only [List.getElem_cons_zero, hCfgSz]
        decide)
    simpa [readEwma, EwoOff.settleFeedKind] using h1.trans h2
  have hSConfEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
      EwoOff.settleMaxConfBps) =
      (readEwma (c.acctOrEmpty cfg.key).data).settleMaxConfBps := by
    have h1 := hS1U64 _
      (by rw [hCfgOffNat 328 (by decide)]
          omega)
      (by rw [hCfgOffNat 328 (by decide)]
          omega)
    have h2 := serializeTx_slot_readU64 c (cfg :: mkt :: settleFeed :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 328 (by
        simp only [List.getElem_cons_zero, hCfgSz]
        decide)
    simpa [readEwma, EwoOff.settleMaxConfBps] using h1.trans h2
  obtain ⟨⟨sPrice, sConf⟩, s2, hPF, hOk⟩ := step_bind hOk
  have hS2Eq : s2 = s1 := (parseOracleFeed_state_eq _ _ _ _ _ _ _ _ _ _).elim hPF
  subst s2
  have hPubAndTail : ∃ pubSlot,
      (s1.readU8 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
        EwoOff.settleFeedKind) = FEED_CUSTOM →
       pubSlot = s1.readU64 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 2) +
        FeedOff.publishSlot)) ∧
      (s1.readU8 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
        EwoOff.settleFeedKind) = FEED_PYTH_V2 →
       pubSlot = s1.readU64 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 2) +
        PythOff.postedSlot) ∧
       (curTs < s1.readU64 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 2) +
          PythOff.publishTime) ∨
        curTs - s1.readU64 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 2) +
          PythOff.publishTime) ≤
        (curSlot - s1.readU64 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
          EwoOff.expirySlot)) / 3)) ∧
      s1.readU64 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
        EwoOff.expirySlot) ≤ pubSlot ∧
      (do
        let maxSC ← mulDiv64 sPrice (s1.readU64 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
          EwoOff.settleMaxConfBps)) BPS_DEN
        SolanaM.require (sConf <= maxSC) OErr.feedWideConf
        let minP ← loadU64 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0)) EwoOff.minSettlePrice
        let maxP ← loadU64 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0)) EwoOff.maxSettlePrice
        SolanaM.require (sPrice >= minP && sPrice <= maxP) EErr.badSettlePrice
        let curMark ← loadU64 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 1)) MktOff.markPrice
        storeU64 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0))
          EwoOff.settledPrice sPrice
        if curMark == sPrice then
          storeU8 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0))
            EwoOff.state STATE_TERMINATED
        else
          storeU8 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0))
            EwoOff.state STATE_SETTLING) s1 = .ok () post := by
    have hPeelReq : ∀ {ps : UInt64} {k : Unit → SolanaM Unit},
        (SolanaM.require (ps >= s1.readU64 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
          EwoOff.expirySlot)) EErr.notExpired >>= k) s1 = .ok () post →
        s1.readU64 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
          EwoOff.expirySlot) ≤ ps ∧ k () s1 = .ok () post := by
      intro ps k hA
      obtain ⟨_, s4, hReq, hA⟩ := step_bind hA
      unfold SolanaM.require at hReq
      split at hReq
      · rename_i hGe
        cases hReq
        exact ⟨by simpa using hGe, hA⟩
      · cases hReq
    split at hOk
    · rename_i hIsC
      have hIsCEq : s1.readU8 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
          EwoOff.settleFeedKind) = FEED_CUSTOM := beq_iff_eq.mp hIsC
      have hNotP : (s1.readU8 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
          EwoOff.settleFeedKind) == FEED_PYTH_V2) = false := by
        rw [hIsCEq]
        decide
      obtain ⟨ps, _, hL, hOk⟩ := step_bind hOk
      cases hL
      obtain ⟨hGe, hT⟩ := hPeelReq hOk
      simp only [hNotP, Bool.false_eq_true, ↓reduceIte] at hT
      exact ⟨_, fun _ => rfl, fun hp => absurd (hIsCEq.symm.trans hp) (by decide), hGe, hT⟩
    · rename_i hNotCust
      have hNeC : s1.readU8 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
          EwoOff.settleFeedKind) ≠ FEED_CUSTOM := fun h => hNotCust (by simp [h])
      split at hOk
      · obtain ⟨ps, _, hL, hOk⟩ := step_bind hOk
        cases hL
        obtain ⟨hGe, hT⟩ := hPeelReq hOk
        obtain ⟨_, _, hPt, hT⟩ := step_bind hT
        cases hPt
        obtain ⟨_, _, hPtReq, hT⟩ := step_bind hT
        unfold SolanaM.require at hPtReq
        split at hPtReq
        · rename_i hPtOk
          cases hPtReq
          simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt] at hPtOk
          exact ⟨_, fun hc => absurd hc hNeC, fun _ => ⟨rfl, hPtOk⟩, hGe, hT⟩
        · cases hPtReq
      · rename_i hNotP0
        have hNeP : s1.readU8 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
            EwoOff.settleFeedKind) ≠ FEED_PYTH_V2 := fun h => hNotP0 (by simp [h])
        split at hOk
        · obtain ⟨_, _, h1, hOk⟩ := step_bind hOk
          cases h1
          obtain ⟨_, _, h2, hOk⟩ := step_bind hOk
          cases h2
          obtain ⟨ps, _, h3, hOk⟩ := step_bind hOk
          cases h3
          obtain ⟨hGe, hT⟩ := hPeelReq hOk
          exact ⟨_, fun hc => absurd hc hNeC, fun hp => absurd hp hNeP, hGe, hT⟩
        · obtain ⟨ps, _, hL, hOk⟩ := step_bind hOk
          cases hL
          obtain ⟨hGe, hT⟩ := hPeelReq hOk
          exact ⟨_, fun hc => absurd hc hNeC, fun hp => absurd hp hNeP, hGe, hT⟩
  obtain ⟨pubSlot, hPubCust, hPubPyth, hPubGeExp, hOk⟩ := hPubAndTail
  obtain ⟨maxSC, s6, hMul, hOk⟩ := step_bind hOk
  have hM := (LeanSVM.Math.mulDiv64_ok_iff ..).mp hMul
  have hS6Eq : s6 = s1 := hM.2.2
  subst s6
  obtain ⟨_, s7, hConfReq, hOk⟩ := step_bind hOk
  have hS7Eq : s7 = s1 := (StateEq.require _ _).elim hConfReq
  subst s7
  have hConfLe : sConf ≤ maxSC := by
    unfold SolanaM.require at hConfReq
    split at hConfReq
    · rename_i h
      simpa using h
    · cases hConfReq
  obtain ⟨_, _, hLMin, hOk⟩ := step_bind hOk
  cases hLMin
  obtain ⟨_, _, hLMax, hOk⟩ := step_bind hOk
  cases hLMax
  obtain ⟨_, sBnd, hBndReq, hOk⟩ := step_bind hOk
  have hBndEq : sBnd = s1 := (StateEq.require _ _).elim hBndReq
  subst sBnd
  have hBnd : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
      EwoOff.minSettlePrice) ≤ sPrice ∧
      sPrice ≤ s1.readU64 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
        EwoOff.maxSettlePrice) := by
    unfold SolanaM.require at hBndReq
    split at hBndReq
    · rename_i h
      simpa [Bool.and_eq_true, decide_eq_true_eq] using h
    · cases hBndReq
  obtain ⟨_, _, hLMark, hOk⟩ := step_bind hOk
  cases hLMark
  have hMinEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) + EwoOff.minSettlePrice) =
      (readEwma (c.acctOrEmpty cfg.key).data).minSettlePrice := by
    have h1 := hS1U64 _
      (by rw [hCfgOffNat 304 (by decide)]
          omega)
      (by rw [hCfgOffNat 304 (by decide)]
          omega)
    have h2 := serializeTx_slot_readU64 c (cfg :: mkt :: settleFeed :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 304 (by
        simp only [List.getElem_cons_zero, hCfgSz]
        decide)
    simpa [readEwma, EwoOff.minSettlePrice] using h1.trans h2
  have hMaxEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) + EwoOff.maxSettlePrice) =
      (readEwma (c.acctOrEmpty cfg.key).data).maxSettlePrice := by
    have h1 := hS1U64 _
      (by rw [hCfgOffNat 312 (by decide)]
          omega)
      (by rw [hCfgOffNat 312 (by decide)]
          omega)
    have h2 := serializeTx_slot_readU64 c (cfg :: mkt :: settleFeed :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 312 (by
        simp only [List.getElem_cons_zero, hCfgSz]
        decide)
    simpa [readEwma, EwoOff.maxSettlePrice] using h1.trans h2
  have hSPriceGeMin : (readEwma (c.acctOrEmpty cfg.key).data).minSettlePrice ≤ sPrice :=
    hMinEq ▸ hBnd.1
  have hSPriceLeMax : sPrice ≤ (readEwma (c.acctOrEmpty cfg.key).data).maxSettlePrice :=
    hMaxEq ▸ hBnd.2
  have hCurMarkEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 1) + MktOff.markPrice) =
      byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat := by
    have h464 : MktOff.size.toNat = 464 := rfl
    have hM : MktOff.markPrice.toNat = 80 := rfl
    have hOff : (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 1) + MktOff.markPrice).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 1).toNat +
          88 + MktOff.markPrice.toNat := by
      rw [UInt64.toNat_add, hD1, hM, Nat.mod_eq_of_lt (by omega)]
    have h1 := hS1U64 _ (by rw [hOff]
                            omega) (by rw [hOff]
                                       omega)
    have h2 := serializeTx_slot_readU64 c (cfg :: mkt :: settleFeed :: percProg :: rest)
      sg ix pid hB (j := 1) (by simp) hnd1 MktOff.markPrice.toNat (by
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, hMktSz]
        decide)
    simpa only [List.getElem_cons_succ, List.getElem_cons_zero] using h1.trans h2
  -- Extract post-write frame and readback from the 2-store tail
  have hTail : (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
          EwoOff.settledPrice) 8 x →
      x ≠ dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
          EwoOff.state →
      post.mem x = (serializeTx c (cfg :: mkt :: settleFeed :: percProg :: rest) sg ix pid).mem x) ∧
      post.readU64 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
        EwoOff.settledPrice) = sPrice ∧
      post.readU8 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
        EwoOff.state) =
        (if byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat == sPrice
         then STATE_TERMINATED else STATE_SETTLING) := by
    have hValid0 : SpanValid (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0)) EwoOff.size := by
      have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have h376 : EwoOff.size.toNat = 376 := rfl
      exact ⟨by omega, by omega⟩
    have hStSp : (if s1.readU64 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 1) +
          MktOff.markPrice) == sPrice
        then storeU8 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0))
          EwoOff.state STATE_TERMINATED
        else storeU8 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0))
          EwoOff.state STATE_SETTLING) =
        storeU8 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0))
          EwoOff.state
          (if byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat == sPrice
           then STATE_TERMINATED else STATE_SETTLING) := by
      rw [hCurMarkEq]
      split
      · rfl
      · rfl
    rw [hStSp] at hOk
    obtain ⟨hFr, hR1, hR2⟩ := settle_two_stores_ok hS1Sp hValid0 hOk
    exact ⟨fun x hAcc hNotSp hNeSt => (hFr x hAcc hNotSp hNeSt).trans (hS1Mem x hAcc), hR1, hR2⟩
  -- Extract settleFeed pinning, Custom branch, and Pyth V2 branch facts from `hPF`
  have hPFOrig := hPF
  unfold parseOracleFeed at hPF
  svm_symexec hPF
  have hSFPin : settleFeed.key = (readEwma (c.acctOrEmpty cfg.key).data).settleFeed := by
    have h1 := hS1Pk _ (by rw [hK2]
                           omega) (by rw [hK2]
                                      omega)
    have h2 := hS1Pk _
      (by rw [hCfgOffNat 176 (by decide)]
          omega)
      (by rw [hCfgOffNat 176 (by decide)]
          omega)
    have hR := serializeTx_slot_readPubkey c (cfg :: mkt :: settleFeed :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 176 (by
        simp only [List.getElem_cons_zero, hCfgSz]
        decide)
    simp only [List.getElem_cons_zero] at hR
    rw [show EwoOff.settleFeed = UInt64.ofNat 176 from rfl, h1, h2, hI2.2.2.2.1, hR] at hreq_15
    exact hreq_15
  have hSFOwnPin : (c.acctOrEmpty settleFeed.key).owner =
      (readEwma (c.acctOrEmpty cfg.key).data).settleFeedOwner := by
    have h1 := hS1Pk _ (by rw [hO2]
                           omega) (by rw [hO2]
                                      omega)
    have h2 := hS1Pk _
      (by rw [hCfgOffNat 208 (by decide)]
          omega)
      (by rw [hCfgOffNat 208 (by decide)]
          omega)
    have hR := serializeTx_slot_readPubkey c (cfg :: mkt :: settleFeed :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 208 (by
        simp only [List.getElem_cons_zero, hCfgSz]
        decide)
    simp only [List.getElem_cons_zero] at hR
    rw [show EwoOff.settleFeedOwner = UInt64.ofNat 208 from rfl,
      h1, h2, hI2.2.2.2.2.1, hR] at hreq_16
    exact hreq_16
  have hStateDisj :
      post.readU8 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) + EwoOff.state) =
        STATE_SETTLING ∨
      post.readU8 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) + EwoOff.state) =
        STATE_TERMINATED := by
    rw [hTail.2.2]
    split
    · right
      rfl
    · left
      rfl
  have hFKindEq : s1.readU8 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) + EwoOff.feedKind) =
      (readEwma (c.acctOrEmpty cfg.key).data).feedKind := by
    have h1 := hS1U8 _ (by rw [hCfgOffNat 6 (by decide)]
                           omega)
    have h2 := serializeTx_slot_readU8 c (cfg :: mkt :: settleFeed :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 6 (by
        simp only [List.getElem_cons_zero, hCfgSz]
        decide)
    simpa [readEwma, EwoOff.feedKind] using h1.trans h2
  have hFlEq : s1.readU8 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) + EwoOff.flags) =
      (readEwma (c.acctOrEmpty cfg.key).data).flags := by
    have h1 := hS1U8 _ (by rw [hCfgOffNat 8 (by decide)]
                           omega)
    have h2 := serializeTx_slot_readU8 c (cfg :: mkt :: settleFeed :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 8 (by
        simp only [List.getElem_cons_zero, hCfgSz]
        decide)
    simpa [readEwma, EwoOff.flags] using h1.trans h2
  have hMFAgeEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) + EwoOff.maxFeedAge) =
      (readEwma (c.acctOrEmpty cfg.key).data).maxFeedAge := by
    have h1 := hS1U64 _
      (by rw [hCfgOffNat 272 (by decide)]
          omega)
      (by rw [hCfgOffNat 272 (by decide)]
          omega)
    have h2 := serializeTx_slot_readU64 c (cfg :: mkt :: settleFeed :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 272 (by
        simp only [List.getElem_cons_zero, hCfgSz]
        decide)
    simpa [readEwma, EwoOff.maxFeedAge] using h1.trans h2
  have hSMAgeEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) + EwoOff.settleMaxAge) =
      (readEwma (c.acctOrEmpty cfg.key).data).settleMaxAge := by
    have h1 := hS1U64 _
      (by rw [hCfgOffNat 320 (by decide)]
          omega)
      (by rw [hCfgOffNat 320 (by decide)]
          omega)
    have h2 := serializeTx_slot_readU64 c (cfg :: mkt :: settleFeed :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 320 (by
        simp only [List.getElem_cons_zero, hCfgSz]
        decide)
    simpa [readEwma, EwoOff.settleMaxAge] using h1.trans h2
  refine ⟨cfg, mkt, settleFeed, percProg, rest, rfl, hCfgWrt, hCfgOwn, hCfgSz,
    hCfgMag, hCfgMode, hCfgState, hPercPin, hMktPin, hMktOwn, hMktStat, hExpLe,
    hSFPin, hSFOwnPin, hTail.1, hStateDisj,
    hTail.2.1.symm ▸ hSPriceGeMin, hTail.2.1.symm ▸ hSPriceLeMax, ?_, ?_⟩
  · intro hCust
    have hSFKTrue : (s1.readU8 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
        EwoOff.settleFeedKind) == FEED_CUSTOM) = true := by
      rw [hSFKindEq, hCust]
      rfl
    simp only [hSFKTrue, ↓reduceIte] at hPF
    svm_symexec hPF
    have hFeedLen : s1.readU64 (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 2 + ABI.accDataLenOffset) =
        UInt64.ofNat (c.acctOrEmpty settleFeed.key).data.size := by
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have hP80 : (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 2 +
          ABI.accDataLenOffset).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 2).toNat +
            80 := u64_add_toNat_noWrap (by omega)
      exact (hS1U64 _ (by omega) (by omega)).trans hI2.2.2.2.2.2.2.1
    have hFeedSzGe : FeedOff.size.toNat ≤ (c.acctOrEmpty settleFeed.key).data.size := by
      rw [hFeedLen] at hreq_17
      have hT := UInt64.le_iff_toNat_le.mp hreq_17
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hI2.2.1
                                                    omega)] at hT
      exact hT
    have hFSz : FeedOff.size.toNat = 32 := rfl
    have hFOff : ∀ (off : Nat), off + 8 ≤ 32 →
        (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 2) +
          UInt64.ofNat off).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 2).toNat +
          88 + off := by
      intro off hOff
      rw [UInt64.toNat_add, hD2, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hFMag : (readCustomFeed (c.acctOrEmpty settleFeed.key).data).magic = MAGIC_FEED := by
      have h1 : s1.readU32 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 2) + FeedOff.magic) =
          (serializeTx c (cfg :: mkt :: settleFeed :: percProg :: rest) sg ix pid).readU32
            (dataPtr (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 2) + FeedOff.magic) :=
        readU32_eq_of_inSpanNat (by
          rw [show FeedOff.magic = UInt64.ofNat 0 from rfl, hFOff 0 (by decide)]
          omega) fun x hx => by
          unfold inSpanNat at hx
          rw [show FeedOff.magic = UInt64.ofNat 0 from rfl, hFOff 0 (by decide)] at hx
          exact hS1Mem x (by omega)
      have h2 := serializeTx_slot_readU32 c (cfg :: mkt :: settleFeed :: percProg :: rest)
        sg ix pid hB (j := 2) (by simp) hnd2 0 (by
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          omega)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2
      simpa [readCustomFeed, FeedOff.magic] using (h1.trans h2).symm.trans hreq_18
    have hFPriceEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 2) + FeedOff.price) =
        (readCustomFeed (c.acctOrEmpty settleFeed.key).data).price := by
      have h1 := hS1U64 _
        (by rw [hFOff 8 (by decide)]
            omega)
        (by rw [hFOff 8 (by decide)]
            omega)
      have h2 := serializeTx_slot_readU64 c (cfg :: mkt :: settleFeed :: percProg :: rest)
        sg ix pid hB (j := 2) (by simp) hnd2 8 (by
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          omega)
      simpa [readCustomFeed, FeedOff.price] using h1.trans h2
    have hFConfEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 2) + FeedOff.conf) =
        (readCustomFeed (c.acctOrEmpty settleFeed.key).data).conf := by
      have h1 := hS1U64 _
        (by rw [hFOff 16 (by decide)]
            omega)
        (by rw [hFOff 16 (by decide)]
            omega)
      have h2 := serializeTx_slot_readU64 c (cfg :: mkt :: settleFeed :: percProg :: rest)
        sg ix pid hB (j := 2) (by simp) hnd2 16 (by
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          omega)
      simpa [readCustomFeed, FeedOff.conf] using h1.trans h2
    have hFSlotEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 2) + FeedOff.publishSlot) =
        (readCustomFeed (c.acctOrEmpty settleFeed.key).data).publishSlot := by
      have h1 := hS1U64 _
        (by rw [hFOff 24 (by decide)]
            omega)
        (by rw [hFOff 24 (by decide)]
            omega)
      have h2 := serializeTx_slot_readU64 c (cfg :: mkt :: settleFeed :: percProg :: rest)
        sg ix pid hB (j := 2) (by simp) hnd2 24 (by
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          omega)
      simpa [readCustomFeed, FeedOff.publishSlot] using h1.trans h2
    have hPubEq : pubSlot = (readCustomFeed (c.acctOrEmpty settleFeed.key).data).publishSlot :=
      (hPubCust (hSFKindEq.trans hCust)).trans hFSlotEq
    have hCustomOk :
        (readCustomFeed (c.acctOrEmpty settleFeed.key).data).publishSlot ≤ c.slot ∧
        (c.slot - (readCustomFeed (c.acctOrEmpty settleFeed.key).data).publishSlot) ≤
          (if (readEwma (c.acctOrEmpty cfg.key).data).settleFeedKind !=
              (readEwma (c.acctOrEmpty cfg.key).data).feedKind ||
              (readEwma (c.acctOrEmpty cfg.key).data).settleMaxAge <
              (readEwma (c.acctOrEmpty cfg.key).data).maxFeedAge
           then (readEwma (c.acctOrEmpty cfg.key).data).settleMaxAge
           else (readEwma (c.acctOrEmpty cfg.key).data).maxFeedAge) ∧
        0 < (readCustomFeed (c.acctOrEmpty settleFeed.key).data).price ∧
        (readCustomFeed (c.acctOrEmpty settleFeed.key).data).price ≤ MAX_PRICE ∧
        sPrice = (readCustomFeed (c.acctOrEmpty settleFeed.key).data).price ∧
        sConf = (readCustomFeed (c.acctOrEmpty settleFeed.key).data).conf := by
      let isFresh : Bool :=
        decide (curSlot ≥ s1.readU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 2) +
            FeedOff.publishSlot)) &&
        decide (curSlot - s1.readU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 2) +
            FeedOff.publishSlot) ≤
          if (s1.readU8 (dataPtr (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
              EwoOff.settleFeedKind) !=
            s1.readU8 (dataPtr (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
              EwoOff.feedKind) ||
            decide (s1.readU64 (dataPtr (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
              EwoOff.settleMaxAge) <
              s1.readU64 (dataPtr (accPtr ACC_MEM_LO
                (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
                EwoOff.maxFeedAge))) = true
          then s1.readU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
            EwoOff.settleMaxAge)
          else s1.readU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
            EwoOff.maxFeedAge))
      change (if (!isFresh) = true then (_ : SolanaM (UInt64 × UInt64)) else _) s1 = _ at hPF
      cases hFr : isFresh
      · simp only [hFr, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
          SolanaM.fail, Bind.bind, SolanaM.bind] at hPF
        cases hPF
      · have hFrPair := hFr
        simp only [isFresh, Bool.and_eq_true] at hFrPair
        have hPubLeSlot :
            (readCustomFeed (c.acctOrEmpty settleFeed.key).data).publishSlot ≤ c.slot := by
          simpa [hSlEq, hFSlotEq, ge_iff_le] using of_decide_eq_true hFrPair.1
        have hAgeLe :
            (c.slot - (readCustomFeed (c.acctOrEmpty settleFeed.key).data).publishSlot) ≤
              (if (readEwma (c.acctOrEmpty cfg.key).data).settleFeedKind !=
                  (readEwma (c.acctOrEmpty cfg.key).data).feedKind ||
                  (readEwma (c.acctOrEmpty cfg.key).data).settleMaxAge <
                  (readEwma (c.acctOrEmpty cfg.key).data).maxFeedAge
               then (readEwma (c.acctOrEmpty cfg.key).data).settleMaxAge
               else (readEwma (c.acctOrEmpty cfg.key).data).maxFeedAge) := by
          simpa [hSlEq, hFSlotEq, hSFKindEq, hFKindEq, hSMAgeEq, hMFAgeEq] using
            of_decide_eq_true hFrPair.2
        simp only [hFr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPF
        svm_symexec hPF
        exact ⟨hPubLeSlot, hAgeLe, hFPriceEq ▸ hreq_19.1, hFPriceEq ▸ hreq_19.2,
          by rw [← hFPriceEq]
             exact congrArg Prod.fst hret,
          by rw [← hFConfEq]
             exact congrArg Prod.snd hret⟩
    have hConfBound : (readCustomFeed (c.acctOrEmpty settleFeed.key).data).conf.toNat ≤
        (readCustomFeed (c.acctOrEmpty settleFeed.key).data).price.toNat *
          (readEwma (c.acctOrEmpty cfg.key).data).settleMaxConfBps.toNat / BPS_DEN.toNat := by
      have hL := UInt64.le_iff_toNat_le.mp hConfLe
      rw [hCustomOk.2.2.2.2.2, hM.2.1, hCustomOk.2.2.2.2.1, hSConfEq] at hL
      exact hL
    refine ⟨by rw [← hExpEq, ← hPubEq]
               exact hPubGeExp, ?_, hTail.2.1.trans hCustomOk.2.2.2.2.1,
      hTail.2.2.trans (by rw [hCustomOk.2.2.2.2.1])⟩
    exact ⟨hFeedSzGe, hFMag, hCustomOk.1, hCustomOk.2.1, hCustomOk.2.2.1,
      hCustomOk.2.2.2.1, hConfBound, rfl, rfl⟩
  · intro hPy
    have hSFKEqP : s1.readU8 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
        EwoOff.settleFeedKind) = FEED_PYTH_V2 := hSFKindEq.trans hPy
    have hEffEq :
        (if (s1.readU8 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
            EwoOff.settleFeedKind) !=
          s1.readU8 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
            EwoOff.feedKind) ||
          decide (s1.readU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
            EwoOff.settleMaxAge) <
            s1.readU64 (dataPtr (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
              EwoOff.maxFeedAge))) = true
         then s1.readU64 (dataPtr (accPtr ACC_MEM_LO
           (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
           EwoOff.settleMaxAge)
         else s1.readU64 (dataPtr (accPtr ACC_MEM_LO
           (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
           EwoOff.maxFeedAge)) =
        (if (readEwma (c.acctOrEmpty cfg.key).data).settleFeedKind !=
            (readEwma (c.acctOrEmpty cfg.key).data).feedKind ||
            (readEwma (c.acctOrEmpty cfg.key).data).settleMaxAge <
            (readEwma (c.acctOrEmpty cfg.key).data).maxFeedAge
         then (readEwma (c.acctOrEmpty cfg.key).data).settleMaxAge
         else (readEwma (c.acctOrEmpty cfg.key).data).maxFeedAge) := by
      rw [hSFKindEq, hFKindEq, hSMAgeEq, hMFAgeEq]
    rw [hEffEq, hSFKEqP, hFlEq, hSlEq, hTsEq] at hPFOrig
    obtain ⟨_, hSz, hDisc, hVl, hFid1, hPrPos, hPrSign, hDisj⟩ :=
      parseOracleFeed_pyth_slot_ok hB (j := 2) (by simp) hnd2 hS1Mem hPFOrig
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hSz hDisc hVl hFid1 hPrPos hPrSign hDisj
    rcases hDisj with ⟨_, _, hFalse, _⟩ | ⟨hFresh, hScale, _, _⟩
    · cases hFalse
    · have h133 : PythOff.minSize.toNat = 133 := rfl
      have hFR64 : ∀ off : Nat, off + 8 ≤ 133 →
          s1.readU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 2) + UInt64.ofNat off) =
          byteArrayReadU64 (c.acctOrEmpty settleFeed.key).data off := fun off ho => by
        have hPO : (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 2) + UInt64.ofNat off).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 2).toNat +
              88 + off := by
          rw [UInt64.toNat_add, hD2, UInt64.toNat_ofNat',
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2 := serializeTx_slot_readU64 c (cfg :: mkt :: settleFeed :: percProg :: rest)
          sg ix pid hB (j := 2) (by simp) hnd2 off (by
            simp only [List.getElem_cons_succ, List.getElem_cons_zero]
            omega)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2
        exact (hS1U64 _ (by omega) (by omega)).trans h2
      have hPsEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 2) + PythOff.postedSlot) =
          (readPythV2 (c.acctOrEmpty settleFeed.key).data).postedSlot := hFR64 125 (by decide)
      have hPtEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 2) + PythOff.publishTime) =
          (readPythV2 (c.acctOrEmpty settleFeed.key).data).publishTime := hFR64 93 (by decide)
      obtain ⟨hPubEqP, hPtBnd⟩ := hPubPyth hSFKEqP
      rw [hTsEq, hSlEq, hPtEq, hExpEq] at hPtBnd
      have hConfBound : sConf.toNat ≤ sPrice.toNat *
          (readEwma (c.acctOrEmpty cfg.key).data).settleMaxConfBps.toNat / BPS_DEN.toNat := by
        have hL := UInt64.le_iff_toNat_le.mp hConfLe
        rw [hM.2.1, hSConfEq] at hL
        exact hL
      refine ⟨fun hPin => ?_, by
          rw [← hExpEq, ← hPsEq, ← hPubEqP]
          exact hPubGeExp, hPtBnd, sPrice, sConf, ?_, hTail.2.1, hTail.2.2⟩
      · have hFid := hFid1 (bne_iff_ne.mpr hPin)
        have h2 := hS1Pk _
          (by rw [hCfgOffNat 240 (by decide)]
              omega)
          (by rw [hCfgOffNat 240 (by decide)]
              omega)
        have hR := serializeTx_slot_readPubkey c (cfg :: mkt :: settleFeed :: percProg :: rest)
          sg ix pid hB (j := 0) (by simp) hnd0 240 (by
            simp only [List.getElem_cons_zero, hCfgSz]
            decide)
        simp only [List.getElem_cons_zero] at hR
        rw [show EwoOff.settleFeedId = UInt64.ofNat 240 from rfl, h2, hR] at hFid
        exact hFid
      · exact ⟨hSz, hDisc, hVl, hPrPos, hPrSign, hFresh, hScale, hConfBound⟩

/-- **Promise 5 (`EwmaTriggerSettleMonotonicAndFrame`).** -/
theorem ewmaTriggerSettleMonotonicAndFrame_proved : EwmaTriggerSettleMonotonicAndFrame := by
  intro c pid ms sg ix hB hLive hPos hOp2 hOk
  obtain ⟨post, hDisp⟩ := succeeded_ok hOk
  have hD := ewo_dispatch_with_eq_op (pid := pid) (cpiH := defaultCpiHandler) hB hPos
  simp only [hOp2, show (2 : UInt8) ≠ 0 by decide, show (2 : UInt8) ≠ 1 by decide,
    beq_iff_eq, ↓reduceIte] at hD
  have hTS : handleTriggerSettle ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post := by
    have hD' : Percolator.EwmaOracle.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
        handleTriggerSettle ACC_MEM_LO (serializeTx c ms sg ix pid) := by
      simpa [serializeTx] using hD
    rw [← hD']
    exact hDisp
  obtain ⟨cfg, mkt, settleFeed, percProg, rest, rfl, hWrt, hOwn, hSz, hMag, hMode, hSt,
    hPerc, hMkt, hMktOwn, hMktStat, hExpLe, hSFPin, hSFOwnPin, hFrameExact, hStDisj,
    hGeMin, hLeMax, hCust, hPyth⟩ := triggerSettle_ok_facts hB hTS
  have hSpLen : (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg).length =
      (cfg :: mkt :: settleFeed :: percProg :: rest).length := txAccSpecs_length c _ sg
  have hnd0 : ((txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg)[0]'(by
      simp [hSpLen])).isDup = false := rfl
  have hI0 := serializeTx_slot_info c (cfg :: mkt :: settleFeed :: percProg :: rest)
    sg ix pid hB (j := 0) (by simp) hnd0
  simp only [List.getElem_cons_zero] at hI0
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h376 : EwoOff.size.toNat = 376 := rfl
  obtain ⟨cfg0, hCfgSome⟩ := some_of_size_pos (n := (c.acctOrEmpty cfg.key).data.size)
    (by omega) rfl
  have hOrCfg : c.acctOrEmpty cfg.key = cfg0 := by simp [Chain.acctOrEmpty, hCfgSome]
  have hD0 := dataPtr_toNat_of_lt
    (a := accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0)
    (by omega)
  have hFrame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0))
        (c.acctOrEmpty cfg.key).data.size x →
      post.mem x = (serializeTx c (cfg :: mkt :: settleFeed :: percProg :: rest) sg ix pid).mem x := by
    intro x hAcc hNotIn
    have hD344 : (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
        EwoOff.settledPrice).toNat =
        (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0)).toNat + 344 := by
      have hO : EwoOff.settledPrice.toNat = 344 := rfl
      rw [UInt64.toNat_add, hO, Nat.mod_eq_of_lt (by omega)]
    have hD4 : (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
        EwoOff.state).toNat =
        (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0)).toNat + 4 := by
      have hO : EwoOff.state.toNat = 4 := rfl
      rw [UInt64.toNat_add, hO, Nat.mod_eq_of_lt (by omega)]
    exact hFrameExact x hAcc (fun hSp => hNotIn (by
        unfold inSpanNat at hSp ⊢
        omega)) (fun hEq => hNotIn (by
        unfold inSpanNat
        rw [hEq, hD4]
        omega))
  have hHeaderUnch : ∀ (off len : Nat), off + len ≤ 88 →
      ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0 + UInt64.ofNat off) len x →
      post.mem x = (serializeTx c (cfg :: mkt :: settleFeed :: percProg :: rest) sg ix pid).mem x := by
    intro off len hOff x hx
    have hPOff : (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0 + UInt64.ofNat off).toNat =
        (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0).toNat + off := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    unfold inSpanNat at hx
    apply hFrame x (by omega)
    intro hIn
    unfold inSpanNat at hIn
    omega
  have hLamNz : post.readU64 (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0 +
      ABI.accLamportsOffset) ≠ 0 := by
    rw [commitTx_slot_lamports_of_mem_agree c (cfg :: mkt :: settleFeed :: percProg :: rest)
      sg ix pid post hB (j := 0) (by simp) hnd0 (fun x hlo hhi =>
        hFrame x (by
          have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
          have hP72 : (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0 +
              ABI.accLamportsOffset).toNat =
              (accPtr ACC_MEM_LO
                (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0).toNat + 72 :=
            u64_add_toNat_noWrap (by omega)
          omega) (fun hIn => by
          unfold inSpanNat at hIn
          omega))]
    simp only [List.getElem_cons_zero, hOrCfg]
    exact hLive cfg.key hWrt cfg0 hCfgSome
  obtain ⟨a', hCommitCfg, _, _, _, hRB8, _, _, hRB64, _⟩ :=
    commitTx_writable_slot_read c (cfg :: mkt :: settleFeed :: percProg :: rest) sg ix pid post
      cfg.key cfg0 hB hCfgSome 0 (by simp) rfl hnd0 hWrt hLamNz
      (hHeaderUnch 40 32 (by decide)) (hHeaderUnch 80 8 (by decide))
  have hRunEq : runEwma c pid (cfg :: mkt :: settleFeed :: percProg :: rest) sg ix =
      commitTx c (cfg :: mkt :: settleFeed :: percProg :: rest) sg post := by
    simp [runEwma, executeChainTxn, hDisp]
  have hOtherPres : ∀ k, k ≠ cfg.key →
      (runEwma c pid (cfg :: mkt :: settleFeed :: percProg :: rest) sg ix).accts k = c.accts k := by
    intro k hNe
    rw [hRunEq]
    have hDisjK : ∀ (j : Nat) (hj : j < (cfg :: mkt :: settleFeed :: percProg :: rest).length),
        ((cfg :: mkt :: settleFeed :: percProg :: rest)[j]'hj).key = k →
        ((txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg)[j]'(hSpLen ▸ hj)).isDup =
          false →
        ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) j + 40)
          (48 + (c.acctOrEmpty k).data.size) x →
        post.mem x = (serializeTx c (cfg :: mkt :: settleFeed :: percProg :: rest) sg ix pid).mem x := by
      intro j hj hkj hndj x hx
      have hjNe0 : 0 ≠ j := by
        intro h0
        subst h0
        exact hNe hkj.symm
      have hIj := serializeTx_slot_info c (cfg :: mkt :: settleFeed :: percProg :: rest)
        sg ix pid hB hj hndj
      have h40 : (40 : UInt64).toNat = 40 := rfl
      have hP40 : (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) j + 40).toNat =
          (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) j).toNat + 40 :=
        u64_add_toNat_noWrap (by omega)
      unfold inSpanNat at hx
      apply hFrame x (by omega)
      intro hIn0
      have hDj := serializeTx_nonDup_disj_slots c (cfg :: mkt :: settleFeed :: percProg :: rest)
        sg ix pid hB (by simp) hj hjNe0 hnd0 hndj
      simp only [List.getElem_cons_zero] at hDj
      rw [hkj] at hDj
      unfold inSpanNat at hIn0
      rcases hDj with h1 | h2
      · omega
      · omega
    cases hCk : c.accts k with
    | some ak =>
      have hOrK : c.acctOrEmpty k = ak := by simp [Chain.acctOrEmpty, hCk]
      exact commitTx_acct_unchanged_of_mem_agree c (cfg :: mkt :: settleFeed :: percProg :: rest)
        sg ix pid post k ak hB hCk (fun hW => hLive k hW ak hCk)
        (fun j hj hkj hndj x hx => hDisjK j hj hkj hndj x (by rw [hOrK]
                                                              exact hx))
    | none =>
      by_cases hWk : metaIsWritable (cfg :: mkt :: settleFeed :: percProg :: rest) k = true
      · obtain ⟨j, hj, hkj, hndj, _⟩ := commitTx_writable_slot c
          (cfg :: mkt :: settleFeed :: percProg :: rest) sg post hWk
        have hLam0 : post.readU64 (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) j +
            ABI.accLamportsOffset) = 0 := by
          rw [commitTx_slot_lamports_of_mem_agree c (cfg :: mkt :: settleFeed :: percProg :: rest)
            sg ix pid post hB hj hndj (fun x hlo hhi =>
              hDisjK j hj hkj hndj x (by
                have hIj := serializeTx_slot_info c (cfg :: mkt :: settleFeed :: percProg :: rest)
                  sg ix pid hB hj hndj
                have h40 : (40 : UInt64).toNat = 40 := rfl
                have hP40 : (accPtr ACC_MEM_LO
                    (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) j + 40).toNat =
                    (accPtr ACC_MEM_LO
                      (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) j).toNat + 40 :=
                  u64_add_toNat_noWrap (by omega)
                unfold inSpanNat
                omega))]
          simp [hkj, Chain.acctOrEmpty, hCk]
        exact commitTx_slot_reaped c (cfg :: mkt :: settleFeed :: percProg :: rest) sg post
          hWk hj hkj hndj hLam0
      · rw [commitTx_readOnly_eq c (cfg :: mkt :: settleFeed :: percProg :: rest) sg post
          (Bool.eq_false_iff.mpr hWk), hCk]
  have hCfg0Sz : cfg0.data.size = 376 := by
    rw [← hOrCfg]
    omega
  have hByteEq : ∀ off, off < 376 → off ≠ 4 → (off < 344 ∨ 352 ≤ off) →
      byteArrayRead a'.data off = byteArrayRead (c.acctOrEmpty cfg.key).data off := by
    intro off hLt hNe4 hNotSp
    have hD344 : (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
        EwoOff.settledPrice).toNat =
        (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0)).toNat + 344 := by
      have hO : EwoOff.settledPrice.toNat = 344 := rfl
      rw [UInt64.toNat_add, hO, Nat.mod_eq_of_lt (by omega)]
    have hD4 : (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
        EwoOff.state).toNat =
        (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0)).toNat + 4 := by
      have hO : EwoOff.state.toNat = 4 := rfl
      rw [UInt64.toNat_add, hO, Nat.mod_eq_of_lt (by omega)]
    have hDOff : (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) +
        UInt64.ofNat off).toNat =
        (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0)).toNat + off := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have h1 : byteArrayRead a'.data off = post.readU8 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) + UInt64.ofNat off) :=
      hRB8 off (by omega)
    have h2 : post.readU8 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) + UInt64.ofNat off) =
        (serializeTx c (cfg :: mkt :: settleFeed :: percProg :: rest) sg ix pid).readU8
          (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) + UInt64.ofNat off) :=
      hFrameExact _ (by omega) (fun hIn => by
        unfold inSpanNat at hIn
        omega) (fun hEq => by
        have := congrArg UInt64.toNat hEq
        omega)
    have h3 := serializeTx_slot_readU8 c (cfg :: mkt :: settleFeed :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 off (by
        simp only [List.getElem_cons_zero]
        omega)
    simp only [List.getElem_cons_zero] at h3
    exact (h1.trans h2).trans h3
  have hImm : EwmaImmutableEq (readEwma a'.data) (readEwma (c.acctOrEmpty cfg.key).data) :=
    ewmaImmutableEq_of_bytes
      (fun off h => hByteEq off (by omega) (by omega) (Or.inl (by omega)))
      (fun off h1 h2 => hByteEq off (by omega) (by omega) (Or.inl (by omega)))
      (fun off h1 h2 => hByteEq off (by omega) (by omega) (Or.inr (by omega)))
  have hU64Eq : ∀ off, off + 8 ≤ 376 → (off + 8 ≤ 344 ∨ 352 ≤ off) → 5 ≤ off →
      byteArrayReadU64 a'.data off = byteArrayReadU64 (c.acctOrEmpty cfg.key).data off := by
    intro off hFit hNotSp hGe5
    have h32Eq : ∀ p, p + 4 ≤ 376 → (p + 4 ≤ 344 ∨ 352 ≤ p) → 5 ≤ p →
        byteArrayReadU32 a'.data p = byteArrayReadU32 (c.acctOrEmpty cfg.key).data p := by
      intro p hP hN h5
      unfold byteArrayReadU32
      have hb : ∀ k, k < 4 → byteArrayRead a'.data (p + k) =
          byteArrayRead (c.acctOrEmpty cfg.key).data (p + k) := fun k hk =>
        hByteEq (p + k) (by omega) (by omega) (by rcases hN with hL | hR
                                                  · exact Or.inl (by omega)
                                                  · exact Or.inr (by omega))
      have h0 := hb 0 (by decide)
      rw [Nat.add_zero] at h0
      rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
    unfold byteArrayReadU64
    rw [h32Eq off (by omega) (by rcases hNotSp with hL | hR
                                 · exact Or.inl (by omega)
                                 · exact Or.inr (by omega)) hGe5,
        h32Eq (off + 4) (by omega) (by rcases hNotSp with hL | hR
                                       · exact Or.inl (by omega)
                                       · exact Or.inr (by omega)) (by omega)]
  have hEwmaEq : (readEwma a'.data).ewmaPrice = (readEwma (c.acctOrEmpty cfg.key).data).ewmaPrice :=
    hU64Eq 336 (by decide) (Or.inl (by decide)) (by decide)
  have hCrankEq : (readEwma a'.data).lastCrankSlot =
      (readEwma (c.acctOrEmpty cfg.key).data).lastCrankSlot :=
    hU64Eq 352 (by decide) (Or.inr (by decide)) (by decide)
  have hLiveEq : (readEwma a'.data).lastLivePrice =
      (readEwma (c.acctOrEmpty cfg.key).data).lastLivePrice :=
    hU64Eq 368 (by decide) (Or.inr (by decide)) (by decide)
  have hStRB : (readEwma a'.data).state = post.readU8 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) + EwoOff.state) :=
    hRB8 4 (by omega)
  have hSpRB : (readEwma a'.data).settledPrice = post.readU64 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: settleFeed :: percProg :: rest) sg) 0) + EwoOff.settledPrice) :=
    hRB64 344 (by omega)
  refine ⟨cfg, mkt, settleFeed, percProg, rest, a', rfl, hWrt, hOwn, hSz, hMag, hMode, hSt,
    hPerc, hMkt, hMktOwn, hMktStat, hExpLe, hSFPin, hSFOwnPin,
    by rw [hRunEq]
       exact hCommitCfg,
    hImm, hEwmaEq, hCrankEq, hLiveEq,
    by rw [hStRB]
       exact hStDisj,
    by rw [hSpRB]
       exact hGeMin,
    by rw [hSpRB]
       exact hLeMax,
    fun hC => ?_, fun hP => ?_, hOtherPres⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hCust hC
    exact ⟨h1, h2, hSpRB.trans h3, hStRB.trans h4⟩
  · obtain ⟨h1, h2, h3, feedP, feedC, hQ, hSp, hStP⟩ := hPyth hP
    exact ⟨h1, h2, h3, feedP, feedC, hQ, hSpRB.trans hSp, hStRB.trans hStP⟩

/-- **Promise 6 (`EwmaTriggerSettleRejectsAfterHoursOrPremature`).** -/
theorem ewmaTriggerSettleRejectsAfterHoursOrPremature_proved :
    EwmaTriggerSettleRejectsAfterHoursOrPremature := by
  dsimp only [EwmaTriggerSettleRejectsAfterHoursOrPremature]
  intro c pid cfg mkt settleFeed percProg rest sg ix hB hPos hOp2 hBad
  cases hStep : Percolator.EwmaOracle.dispatch ACC_MEM_LO
      (serializeTx c (cfg :: mkt :: settleFeed :: percProg :: rest) sg ix pid) with
  | err e t => exact ewo_exec_err_accts hStep
  | ok _ post =>
    exfalso
    have hD := ewo_dispatch_with_eq_op (pid := pid) (cpiH := defaultCpiHandler) hB hPos
    simp only [hOp2, show (2 : UInt8) ≠ 0 by decide, show (2 : UInt8) ≠ 1 by decide,
      beq_iff_eq, ↓reduceIte] at hD
    have hTS : handleTriggerSettle ACC_MEM_LO
        (serializeTx c (cfg :: mkt :: settleFeed :: percProg :: rest) sg ix pid) = .ok () post := by
      have hD' : Percolator.EwmaOracle.dispatch ACC_MEM_LO
          (serializeTx c (cfg :: mkt :: settleFeed :: percProg :: rest) sg ix pid) =
          handleTriggerSettle ACC_MEM_LO
            (serializeTx c (cfg :: mkt :: settleFeed :: percProg :: rest) sg ix pid) := by
        simpa [serializeTx] using hD
      rw [← hD']
      exact hStep
    obtain ⟨cfg', _, settleFeed', _, _, hMs, _, _, _, _, hMode, hSt, _, _, _, _,
      hExpLe, _, _, _, _, hGeMin, hLeMax, hCust, hPyth⟩ := triggerSettle_ok_facts hB hTS
    simp only [List.cons.injEq] at hMs
    obtain ⟨rfl, _, rfl, _, _⟩ := hMs
    rcases hBad with hBadM | hBadS | hBadSl | ⟨hC, hBadF⟩ | ⟨hP, hBadP⟩
    · exact hBadM hMode
    · exact hBadS hSt
    · exact absurd (UInt64.lt_of_lt_of_le hBadSl hExpLe) (UInt64.lt_irrefl _)
    · obtain ⟨hPubGe, _, hSpEq, _⟩ := hCust hC
      rcases hBadF with hPre | hLo | hHi
      · exact absurd (UInt64.lt_of_lt_of_le hPre hPubGe) (UInt64.lt_irrefl _)
      · rw [hSpEq] at hGeMin
        exact absurd (UInt64.lt_of_lt_of_le hLo hGeMin) (UInt64.lt_irrefl _)
      · rw [hSpEq] at hLeMax
        exact absurd (UInt64.lt_of_lt_of_le hHi hLeMax) (UInt64.lt_irrefl _)
    · obtain ⟨hFid, hPsGe, hPtBnd, feedP, feedC,
        ⟨hSz, hDisc, hVl, hPrPos, hPrSign, hFresh, hScale, _⟩, hSpEq, _⟩ := hPyth hP
      rcases hBadP with hBadSz | hBadDisc | hBadVl | ⟨hPin, hBadFid⟩ | hP0 | hNeg |
          hStale | hPreSlot | ⟨hPtLe, hPreTs⟩ | ⟨pE6, cE6, hSc2, hOut⟩
      · omega
      · exact hBadDisc hDisc
      · exact hBadVl hVl
      · exact hBadFid (hFid hPin)
      · exact absurd (hP0 ▸ hPrPos) (UInt64.lt_irrefl _)
      · exact hNeg hPrSign
      · exact hStale hFresh
      · exact absurd (UInt64.lt_of_lt_of_le hPreSlot hPsGe) (UInt64.lt_irrefl _)
      · rcases hPtBnd with hFut | hLe3
        · exact absurd (UInt64.lt_of_lt_of_le hFut hPtLe) (UInt64.lt_irrefl _)
        · exact absurd (UInt64.lt_of_lt_of_le hPreTs hLe3) (UInt64.lt_irrefl _)
      · obtain ⟨rfl, rfl⟩ := pythScaleOk_unique hScale hSc2
        rcases hOut with hLo | hHi
        · rw [hSpEq] at hGeMin
          exact absurd (UInt64.lt_of_lt_of_le hLo hGeMin) (UInt64.lt_irrefl _)
        · rw [hSpEq] at hLeMax
          exact absurd (UInt64.lt_of_lt_of_le hHi hLeMax) (UInt64.lt_irrefl _)

end Percolator.Oracles.Proofs
