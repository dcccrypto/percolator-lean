import Percolator.Oracles.Proofs.EwmaOracleCrankAh
import Percolator.Oracles.Proofs.EwmaPyth

/-!
# Percolator.Oracles.Proofs.EwmaOracleCrankPost

Kernel-pure proofs of `EwmaOracle` Promises 3 and 4 directly over REAL
`Percolator.EwmaOracle.dispatch`, tying the ACTUAL `UpdateOracle` CPI payload
(`post.cpiTrace = [inv]`, `cpiNewP = post.readU64 (inv.dataPtr + 1)`) to:
- `STATE_SETTLING` monotonic step & `maxAllowed` cap,
- `STATE_LIVE` live-feed identity/owner/Pyth-`feedId` pinning, freshness/conf/price bounds,
  or authorized non-empty, non-zero-drift after-hours EWMA fallback & `[bandLo, bandHi]` band clamp,
- Pre-CPI (`t.cpiTrace = []`) rejection on terminated/invalid state, spoofed `percProg`/`mkt`,
  or in `STATE_LIVE` on spoofed `liveFeed`/`liveFeedOwner` or empty-market stale/wide-conf Custom feed.
-/
namespace Percolator.Oracles.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.SymExec LeanSVM.Math LeanSVM.AccountView
open Percolator Percolator.OracleAdapter Percolator.EwmaOracle Percolator.Oracles.Audit

private theorem solanaM_bind_assoc {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ) :
    ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
  funext st
  cases hM : m st with
  | ok a s1 => simp [Bind.bind, SolanaM.bind, hM]
  | err e s1 => simp [Bind.bind, SolanaM.bind, hM]

private theorem ite_bind_right {α β : Type} {p : Prop} [Decidable p]
    (a b : SolanaM α) (k : α → SolanaM β) :
    ((if p then a else b) >>= k) = (if p then a >>= k else b >>= k) := by
  split
  · rfl
  · rfl

private theorem ewo_crank_post_facts
    {c : Chain} {pid : Pubkey} {cfg mkt liveFeed ewoPda percProg : TxAccMeta}
    {rest : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {cpiH : VerifyCpiHandler} {post : SvmState}
    (hB : AgaveTxBounds c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix)
    (hnd0 : ((txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg)[0]'(by
      rw [txAccSpecs_length]
      simp)).isDup = false)
    (hnd1 : ((txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg)[1]'(by
      rw [txAccSpecs_length]
      simp)).isDup = false)
    (hnd2 : ((txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg)[2]'(by
      rw [txAccSpecs_length]
      simp)).isDup = false)
    (hnd3 : ((txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg)[3]'(by
      rw [txAccSpecs_length]
      simp)).isDup = false)
    (hnd4 : ((txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg)[4]'(by
      rw [txAccSpecs_length]
      simp)).isDup = false)
    (hWrt : metaIsWritable (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) cfg.key = true)
    (hCfgSz : (c.acctOrEmpty cfg.key).data.size = EwoOff.size.toNat)
    (hMktSz : (c.acctOrEmpty mkt.key).data.size = MktOff.size.toNat)
    (hPost : ewoCrankPost
      (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0,
       accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1,
       accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 2,
       accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 3,
       accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 4,
       (readEwma (c.acctOrEmpty cfg.key).data).state)
      { serializeTx c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix pid with
        cpiHandler := cpiH } = .ok () post) :
    let ms := cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest
    let e0 := readEwma (c.acctOrEmpty cfg.key).data
    let mData := (c.acctOrEmpty mkt.key).data
    let lData := (c.acctOrEmpty liveFeed.key).data
    let curMark := byteArrayReadU64 mData MktOff.markPrice.toNat
    let lastSlot := byteArrayReadU64 mData MktOff.lastOracleSlot.toNat
    let rawMaxMove := byteArrayReadU64 mData MktOff.maxMoveBps.toNat
    let isEmpty :=
      byteArrayReadU64 mData MktOff.oiLong.toNat == 0 &&
      byteArrayReadU64 mData MktOff.oiShort.toNat == 0 &&
      byteArrayReadU64 mData MktOff.rawBasisLong.toNat == 0 &&
      byteArrayReadU64 mData MktOff.rawBasisShort.toNat == 0
    let effMaxMove :=
      if c.slot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
    let maxAllowedNat := curMark.toNat * effMaxMove.toNat / BPS_DEN.toNat
    ∃ inv,
      UpdateOracleCpiBound post inv percProg.key mkt.key ewoPda.key cfg.key
        [0x65, 0x77, 0x6F] e0.pdaBump ∧
      post.readU8 (inv.dataPtr + 9) = 0 ∧
      post.readU64 (inv.dataPtr + 10) = 0 ∧
      let cpiNewP := post.readU64 (inv.dataPtr + 1)
      (e0.state = STATE_SETTLING →
        (isEmpty = true → cpiNewP = e0.settledPrice) ∧
        (isEmpty = false →
          min curMark.toNat e0.settledPrice.toNat ≤ cpiNewP.toNat ∧
          cpiNewP.toNat ≤ max curMark.toNat e0.settledPrice.toNat ∧
          (if curMark ≤ e0.settledPrice then cpiNewP.toNat - curMark.toNat ≤ maxAllowedNat
           else curMark.toNat - cpiNewP.toNat ≤ maxAllowedNat))) ∧
      (e0.state = STATE_LIVE →
        liveFeed.key = e0.liveFeed ∧
        (c.acctOrEmpty liveFeed.key).owner = e0.liveFeedOwner ∧
        (e0.feedKind = FEED_PYTH_V2 → (e0.flags &&& FLAG_PIN_LIVE_FID) ≠ 0 →
          (readPythV2 lData).feedId =
            byteArrayReadPubkey (c.acctOrEmpty cfg.key).data EwoOff.liveFeedId.toNat) ∧
        ((e0.feedKind ≤ FEED_SWITCHBOARD ∧
          (isEmpty = true → BPS_DEN ≤ cpiNewP ∧ cpiNewP ≤ MAX_PRICE) ∧
          (isEmpty = false →
            (if curMark ≤ cpiNewP then cpiNewP.toNat - curMark.toNat ≤ maxAllowedNat
             else curMark.toNat - cpiNewP.toNat ≤ maxAllowedNat)) ∧
          (e0.feedKind = FEED_CUSTOM →
            ∃ feedP feedC,
              customValidQuote lData c.slot e0.maxFeedAge e0.maxConfBps feedP feedC ∧
              ewmaLiveStepBound curMark.toNat maxAllowedNat feedP cpiNewP isEmpty) ∧
          (e0.feedKind = FEED_PYTH_V2 →
            ∃ feedP feedC,
              pythValidQuote lData c.slot c.unixTimestamp e0.maxFeedAge e0.maxConfBps feedP feedC ∧
              ewmaLiveStepBound curMark.toNat maxAllowedNat feedP cpiNewP isEmpty)) ∨
         ((e0.feedKind = FEED_CUSTOM →
            ¬ ∃ feedP feedC, customValidQuote lData c.slot e0.maxFeedAge e0.maxConfBps feedP feedC) ∧
          (e0.feedKind = FEED_PYTH_V2 →
            ¬ ∃ feedP feedC,
              pythValidQuote lData c.slot c.unixTimestamp e0.maxFeedAge e0.maxConfBps feedP feedC) ∧
          isEmpty = false ∧ cpiNewP ≠ curMark ∧
          let premBiased := byteArrayReadU64 mData MktOff.premiumEwma.toNat
          premBiased ≠ 0 ∧ premBiased ≠ PREM_ZERO ∧
          (BPS_DEN ≤ curMark → curMark ≤ MAX_PRICE → rawMaxMove ≤ BPS_DEN →
            (if curMark ≤ cpiNewP then cpiNewP.toNat - curMark.toNat ≤ maxAllowedNat
             else curMark.toNat - cpiNewP.toNat ≤ maxAllowedNat)) ∧
          (e0.ahBandBps ≠ 0 → e0.lastLivePrice ≠ 0 →
            let bandDelta :=
              UInt64.ofNat (e0.lastLivePrice.toNat * e0.ahBandBps.toNat / BPS_DEN.toNat)
            let bandLo := if e0.lastLivePrice > bandDelta + BPS_DEN
                          then e0.lastLivePrice - bandDelta else BPS_DEN
            let bandHi := if e0.lastLivePrice ≤ MAX_PRICE - bandDelta
                          then e0.lastLivePrice + bandDelta else MAX_PRICE
            (PREM_ZERO < premBiased → curMark < bandHi ∧ cpiNewP ≤ bandHi) ∧
            (premBiased < PREM_ZERO → bandLo < curMark ∧ bandLo ≤ cpiNewP))))) ∧
      (EwmaLive c ms →
        ∃ a', (commitTx c ms sg post).accts cfg.key = some a' ∧
          let e1 := readEwma a'.data
          EwmaImmutableEq e1 e0 ∧
          e1.ewmaPrice = cpiNewP ∧ e1.lastCrankSlot = c.slot ∧
          (e0.state = STATE_SETTLING →
            e1.settledPrice = e0.settledPrice ∧ e1.lastLivePrice = e0.lastLivePrice ∧
            e1.state = (if cpiNewP == e0.settledPrice then STATE_TERMINATED else STATE_SETTLING)) ∧
          (e0.state = STATE_LIVE → e1.state = STATE_LIVE ∧ e1.settledPrice = e0.settledPrice) ∧
          (∀ k, k ≠ cfg.key → k ≠ mkt.key → (commitTx c ms sg post).accts k = c.accts k)) := by
  have hI0 := serializeTx_slot_info c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
    sg ix pid hB (j := 0) (by simp) hnd0
  have hI1 := serializeTx_slot_info c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
    sg ix pid hB (j := 1) (by simp) hnd1
  have hI3 := serializeTx_slot_info c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
    sg ix pid hB (j := 3) (by simp) hnd3
  have hI4 := serializeTx_slot_info c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
    sg ix pid hB (j := 4) (by simp) hnd4
  have hDj01 := serializeTx_nonDup_disj_slots c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
    sg ix pid hB (by simp) (by simp) (by decide) hnd0 hnd1
  have hDj03 := serializeTx_nonDup_disj_slots c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
    sg ix pid hB (by simp) (by simp) (by decide) hnd0 hnd3
  have hDj04 := serializeTx_nonDup_disj_slots c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
    sg ix pid hB (by simp) (by simp) (by decide) hnd0 hnd4
  have hDj13 := serializeTx_nonDup_disj_slots c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
    sg ix pid hB (by simp) (by simp) (by decide) hnd1 hnd3
  have hDj14 := serializeTx_nonDup_disj_slots c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
    sg ix pid hB (by simp) (by simp) (by decide) hnd1 hnd4
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hI0 hI1 hI3 hI4 hDj01 hDj03 hDj04 hDj13 hDj14
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPad2 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have h376 : EwoOff.size.toNat = 376 := rfl
  have h464 : MktOff.size.toNat = 464 := rfl
  have hD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
    (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) (by omega)
  have hD1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
    (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) (by omega)
  unfold ewoCrankPost at hPost
  dsimp only at hPost
  obtain ⟨⟨curSlot, curTs⟩, s1, hClk, hPost⟩ := step_bind hPost
  obtain ⟨hSlEq, hS1Tr, hS1Mem⟩ := getClockSlotAndTs_ok_of_serializeTx hClk
  have hTsEq : curTs = c.unixTimestamp := getClockSlotAndTs_ts_of_serializeTx hClk
  have hS1Sp : s1.stackSp = STACK_MEM_HI - 40 := getClockSlotAndTs_stackSp_of_serializeTx hClk
  have hS1U64 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 →
      s1.readU64 p = (serializeTx c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
        sg ix pid).readU64 p := fun p hp hnw =>
    readU64_eq_of_inSpanNat hnw fun x hx => hS1Mem x (by unfold inSpanNat at hx
                                                         omega)
  have hCfgR8 : ∀ off : Nat, off < 376 →
      s1.readU8 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + UInt64.ofNat off) =
      byteArrayRead (c.acctOrEmpty cfg.key).data off := fun off ho => by
    have hPO : (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) +
        UInt64.ofNat off).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat +
          88 + off := by
      rw [UInt64.toNat_add, hD0, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hR := serializeTx_slot_readU8 c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 off (by simp only [List.getElem_cons_zero, hCfgSz]
                                                   omega)
    simp only [List.getElem_cons_zero] at hR
    exact (hS1Mem _ (by omega)).trans hR
  have hCfgR16 : ∀ off : Nat, off + 2 ≤ 376 →
      s1.readU16 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + UInt64.ofNat off) =
      Audit.byteArrayReadU16 (c.acctOrEmpty cfg.key).data off := fun off ho => by
    have hPO : (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) +
        UInt64.ofNat off).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat +
          88 + off := by
      rw [UInt64.toNat_add, hD0, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hPO1 : dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) +
        UInt64.ofNat off + 1 =
        dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) +
          UInt64.ofNat (off + 1) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, hPO, UInt64.toNat_add, hD0, UInt64.toNat_ofNat',
        show (1 : UInt64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    unfold SvmState.readU16 Audit.byteArrayReadU16
    change (s1.readU8 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) +
      UInt64.ofNat off)).toUInt16 |||
      ((s1.readU8 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) +
        UInt64.ofNat off + 1)).toUInt16 <<< 8) = _
    rw [hPO1, hCfgR8 off (by omega), hCfgR8 (off + 1) (by omega)]
  have hCfgR64 : ∀ off : Nat, off + 8 ≤ 376 →
      s1.readU64 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + UInt64.ofNat off) =
      byteArrayReadU64 (c.acctOrEmpty cfg.key).data off := fun off ho => by
    have hPO : (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) +
        UInt64.ofNat off).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat +
          88 + off := by
      rw [UInt64.toNat_add, hD0, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hR := serializeTx_slot_readU64 c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 off (by simp only [List.getElem_cons_zero, hCfgSz]
                                                   omega)
    simp only [List.getElem_cons_zero] at hR
    exact (hS1U64 _ (by omega) (by omega)).trans hR
  have hMktR64 : ∀ off : Nat, off + 8 ≤ 464 →
      s1.readU64 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + UInt64.ofNat off) =
      byteArrayReadU64 (c.acctOrEmpty mkt.key).data off := fun off ho => by
    have hPO : (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) +
        UInt64.ofNat off).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1).toNat +
          88 + off := by
      rw [UInt64.toNat_add, hD1, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hR := serializeTx_slot_readU64 c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
      sg ix pid hB (j := 1) (by simp) hnd1 off (by
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, hMktSz]
        omega)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hR
    exact (hS1U64 _ (by omega) (by omega)).trans hR
  obtain ⟨curMarkV, _, hL1, hPost⟩ := step_bind hPost
  cases hL1
  obtain ⟨lastSlotV, _, hL2, hPost⟩ := step_bind hPost
  cases hL2
  obtain ⟨rawMaxMoveV, _, hL3, hPost⟩ := step_bind hPost
  cases hL3
  obtain ⟨oiLV, _, hL4, hPost⟩ := step_bind hPost
  cases hL4
  obtain ⟨oiSV, _, hL5, hPost⟩ := step_bind hPost
  cases hL5
  obtain ⟨rLV, _, hL6, hPost⟩ := step_bind hPost
  cases hL6
  obtain ⟨rSV, _, hL7, hPost⟩ := step_bind hPost
  cases hL7
  obtain ⟨maxAllowed, s2, hMul, hPost⟩ := step_bind hPost
  have hMulSpec := (LeanSVM.Math.mulDiv64_ok_iff ..).mp hMul
  have hS2Eq : s2 = s1 := hMulSpec.2.2
  subst s2
  obtain ⟨bump, _, hLBump, hPost⟩ := step_bind hPost
  cases hLBump
  have hCurMarkEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.markPrice) =
      byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat := hMktR64 80 (by decide)
  have hLastSlotEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.lastOracleSlot) =
      byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.lastOracleSlot.toNat := hMktR64 88 (by decide)
  have hRawMMEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.maxMoveBps) =
      byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.maxMoveBps.toNat := hMktR64 160 (by decide)
  have hOiLEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.oiLong) =
      byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.oiLong.toNat := hMktR64 208 (by decide)
  have hOiSEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.oiShort) =
      byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.oiShort.toNat := hMktR64 216 (by decide)
  have hRLEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.rawBasisLong) =
      byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.rawBasisLong.toNat := hMktR64 224 (by decide)
  have hRSEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.rawBasisShort) =
      byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.rawBasisShort.toNat := hMktR64 232 (by decide)
  have hMaxAllNat : maxAllowed.toNat =
      (byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat).toNat *
        (if c.slot == byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.lastOracleSlot.toNat + 1 &&
            byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.maxMoveBps.toNat > 1
         then byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.maxMoveBps.toNat >>> 1
         else byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.maxMoveBps.toNat).toNat /
        BPS_DEN.toNat := by
    rw [hMulSpec.2.1, hCurMarkEq, hSlEq, hLastSlotEq, hRawMMEq]
  have hMktDL : s1.readU64 (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1 + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty mkt.key).data.size := by
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1 +
        ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1).toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    exact (hS1U64 _ (by omega) (by omega)).trans hI1.2.2.2.2.2.2.1
  have hPdaDL : s1.readU64 (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 3 + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty ewoPda.key).data.size := by
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 3 +
        ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 3).toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    exact (hS1U64 _ (by omega) (by omega)).trans hI3.2.2.2.2.2.2.1
  have hMktDLN : (s1.readU64 (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1 + ABI.accDataLenOffset)).toNat =
      (c.acctOrEmpty mkt.key).data.size := by
    rw [hMktDL, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hPdaDLN : (s1.readU64 (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 3 + ABI.accDataLenOffset)).toNat =
      (c.acctOrEmpty ewoPda.key).data.size := by
    rw [hPdaDL, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hSpLo : 280 ≤ s1.stackSp.toNat := by
    rw [hS1Sp]
    decide
  have hSpHi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hS1Sp]
    decide
  have hS1Key0 : readPubkey s1 (keyPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0)) = cfg.key := by
    have hK := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) (by omega)
    exact (readPubkey_eq_of_inSpanNat (by omega) fun x hx => by
      unfold inSpanNat at hx
      exact hS1Mem x (by omega)).trans hI0.2.2.2.1
  have hS1Key1 : readPubkey s1 (keyPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1)) = mkt.key := by
    have hK := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) (by omega)
    exact (readPubkey_eq_of_inSpanNat (by omega) fun x hx => by
      unfold inSpanNat at hx
      exact hS1Mem x (by omega)).trans hI1.2.2.2.1
  have hS1Key3 : readPubkey s1 (keyPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 3)) = ewoPda.key := by
    have hK := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 3) (by omega)
    exact (readPubkey_eq_of_inSpanNat (by omega) fun x hx => by
      unfold inSpanNat at hx
      exact hS1Mem x (by omega)).trans hI3.2.2.2.1
  have hS1Key4 : readPubkey s1 (keyPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 4)) = percProg.key := by
    have hK := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 4) (by omega)
    exact (readPubkey_eq_of_inSpanNat (by omega) fun x hx => by
      unfold inSpanNat at hx
      exact hS1Mem x (by omega)).trans hI4.2.2.2.1
  have hBumpEq : s1.readU8 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.pdaBump) =
      (readEwma (c.acctOrEmpty cfg.key).data).pdaBump := hCfgR8 5 (by decide)
  have hKeysOutCfgData : ∀ {sA sB : SvmState},
      (∀ x : UInt64,
        ¬ ((accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 ≤ x.toNat ∧
           x.toNat < (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 + 376) →
        sB.mem x = sA.mem x) →
      ∀ x : UInt64,
        (((accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1).toNat + 8 ≤ x.toNat ∧
          x.toNat < (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1).toNat + 40) ∨
         ((accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 4).toNat + 8 ≤ x.toNat ∧
          x.toNat < (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 4).toNat + 40) ∨
         ((accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 3).toNat + 8 ≤ x.toNat ∧
          x.toNat < (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 3).toNat + 40) ∨
         ((accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 8 ≤ x.toNat ∧
          x.toNat < (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 40)) →
        sB.mem x = sA.mem x := by
    intro sA sB hOut x hx
    apply hOut x
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hDj01 with ha | hb
      · omega
      · omega
    · rcases hDj04 with ha | hb
      · omega
      · omega
    · rcases hDj03 with ha | hb
      · omega
      · omega
    · omega
  by_cases hIsSettle : (readEwma (c.acctOrEmpty cfg.key).data).state = STATE_SETTLING
  · simp only [hIsSettle, beq_self_eq_true, ↓reduceIte] at hPost
    obtain ⟨target, _, hLTgt, hPost⟩ := step_bind hPost
    cases hLTgt
    obtain ⟨_, sCpi, hCpi, hTail⟩ := step_bind hPost
    obtain ⟨inv, hCpiPostFn, _, _, hCpiAcc⟩ :=
      ewo_cpiUpdateOracle_bound hSpLo hSpHi hS1Tr (by omega) (by
        rw [hMktDLN]
        omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun x h1 h2 hIn1 => by
          rw [hMktDLN] at hIn1
          rcases hDj14 with ha | hb
          · omega
          · omega)
        (fun x h1 h2 hIn1 => by
          rw [hMktDLN] at hIn1
          rcases hDj13 with ha | hb
          · omega
          · omega)
        (fun x h1 h2 hIn1 => by
          rw [hMktDLN] at hIn1
          rcases hDj01 with ha | hb
          · omega
          · omega)
        (by
          rw [hS1Key3, hS1Key1]
          exact txAccSpecs_nonDup_keys_ne_31 hnd3) hCpi
    obtain ⟨hPTr, hPStack, hPOut, hPEwma, hPLast, hPState⟩ :=
      ewo_postCpi_settling_stores (by omega) (by omega) hTail
    obtain ⟨hCpiB0, hPNP, hPFS, hPFE⟩ := hCpiPostFn post hPTr hPStack
      (hKeysOutCfgData fun x hx => hPOut x (by omega) (by omega) (by omega))
    have hCpiBound : UpdateOracleCpiBound post inv percProg.key mkt.key ewoPda.key cfg.key
        [0x65, 0x77, 0x6F] (readEwma (c.acctOrEmpty cfg.key).data).pdaBump := by
      rw [← hBumpEq, ← hS1Key4, ← hS1Key1, ← hS1Key3, ← hS1Key0]
      exact hCpiB0
    have hTgtEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) +
        EwoOff.settledPrice) =
        (readEwma (c.acctOrEmpty cfg.key).data).settledPrice := hCfgR64 344 (by decide)
    have hBnd := computeSettleStepU64_bounds
      (byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat)
      (readEwma (c.acctOrEmpty cfg.key).data).settledPrice maxAllowed
      (byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.oiLong.toNat == 0 &&
       byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.oiShort.toNat == 0 &&
       byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.rawBasisLong.toNat == 0 &&
       byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.rawBasisShort.toNat == 0)
    have hPostOutSet : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        x.toNat ≠ (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 + 4 →
        ¬ ((accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 + 336 ≤ x.toNat ∧
           x.toNat < (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 + 344) →
        ¬ ((accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 + 352 ≤ x.toNat ∧
           x.toNat < (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 + 360) →
        ¬ ((accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 + 368 ≤ x.toNat ∧
           x.toNat < (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 + 376) →
        ¬ ((accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1).toNat + 40 ≤ x.toNat ∧
           x.toNat < (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1).toNat + 88 +
             (c.acctOrEmpty mkt.key).data.size + MAX_PERMITTED_DATA_INCREASE.toNat) →
        post.mem x = (serializeTx c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix pid).mem x := by
      intro x hAcc h4 h336 h352 _ hN1
      exact (hPOut x (by omega) (by omega) (by omega)).trans
        ((hCpiAcc x hAcc (by
          rw [hMktDLN]
          exact hN1)).trans (hS1Mem x hAcc))
    have hStCpi : sCpi.readU8 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.state) =
        STATE_SETTLING := by
      have h4O : (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.state).toNat =
          (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 + 4 := by
        rw [u64_add_toNat_noWrap (by
          rw [hD0, show EwoOff.state.toNat = 4 from rfl]
          omega), hD0, show EwoOff.state.toNat = 4 from rfl]
      have h1 : sCpi.mem (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.state) =
          s1.mem (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.state) :=
        hCpiAcc _ (by omega) (by
          rw [hMktDLN]
          rcases hDj01 with ha | hb
          · omega
          · omega)
      exact h1.trans ((hCfgR8 4 (by decide)).trans hIsSettle)
    have hSetPost : post.readU8 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.state) =
        (if post.readU64 (inv.dataPtr + 1) == (readEwma (c.acctOrEmpty cfg.key).data).settledPrice
         then STATE_TERMINATED else STATE_SETTLING) ∧
        ∀ off, 368 ≤ off → off < 376 →
          post.mem (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + UInt64.ofNat off) =
          (serializeTx c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix pid).mem
            (dataPtr (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + UInt64.ofNat off) := by
      refine ⟨?_, fun off h1 h2 => ?_⟩
      · rw [hPState, hStCpi, hPNP, hTgtEq]
      · have hO : (UInt64.ofNat off).toNat = off := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hPO : (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + UInt64.ofNat off).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat +
              88 + off := by
          rw [u64_add_toNat_noWrap (by
            rw [hD0, hO]
            omega), hD0, hO]
        exact (hPOut _ (by omega) (by omega) (by omega)).trans
          ((hCpiAcc _ (by omega) (by
            rw [hMktDLN]
            rcases hDj01 with ha | hb
            · omega
            · omega)).trans (hS1Mem _ (by omega)))
    have hFrameSet := fun hLive => ewmaCrank_slot0_post_and_frame hB hLive hWrt hnd0 hnd1 hCfgSz
      hPostOutSet (hPEwma.trans hPNP.symm) (hPLast.trans hSlEq)
      (fun _ => hSetPost)
      (fun hL => by
        rw [hIsSettle] at hL
        exact absurd hL (by decide))
    rw [hCurMarkEq, hTgtEq, hOiLEq, hOiSEq, hRLEq, hRSEq] at hPNP
    refine ⟨inv, hCpiBound, hPFS, hPFE, ?_, fun hL => by
      rw [hIsSettle] at hL
      exact absurd hL (by decide), hFrameSet⟩
    intro _
    rw [hPNP, ← hMaxAllNat]
    exact hBnd
  · have hNeS : ((readEwma (c.acctOrEmpty cfg.key).data).state == STATE_SETTLING) = false :=
      beq_false_of_ne hIsSettle
    simp only [hNeS, Bool.false_eq_true, ↓reduceIte] at hPost
    obtain ⟨feedKind, _, hLFk, hPost⟩ := step_bind hPost
    cases hLFk
    obtain ⟨flags, _, hLFl, hPost⟩ := step_bind hPost
    cases hLFl
    obtain ⟨maxAge, _, hLMA, hPost⟩ := step_bind hPost
    cases hLMA
    obtain ⟨maxConfBps, _, hLMC, hPost⟩ := step_bind hPost
    cases hLMC
    obtain ⟨⟨rawP, rawC⟩, sPF, hPF, hPost⟩ := step_bind hPost
    dsimp only at hPost
    have hSPFEq : sPF = s1 := (parseOracleFeed_state_eq _ _ _ _ _ _ _ _ _ _).elim hPF
    subst sPF
    have hStepLC : ∃ liveConfOk,
        (if rawP > 0 then do
          let maxC ← mulDiv64 rawP (s1.readU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) +
            EwoOff.maxConfBps)) BPS_DEN
          pure (decide (rawC ≤ maxC))
        else pure false) s1 = .ok liveConfOk s1 ∧
        ((if rawP > 0 && liveConfOk then do
            let flooredP := if rawP < BPS_DEN then BPS_DEN else rawP
            pure (computeSettleStepU64 (s1.readU64 (dataPtr (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.markPrice))
              flooredP maxAllowed
              (s1.readU64 (dataPtr (accPtr ACC_MEM_LO
                (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.oiLong) == 0 &&
               s1.readU64 (dataPtr (accPtr ACC_MEM_LO
                (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.oiShort) == 0 &&
               s1.readU64 (dataPtr (accPtr ACC_MEM_LO
                (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) +
                MktOff.rawBasisLong) == 0 &&
               s1.readU64 (dataPtr (accPtr ACC_MEM_LO
                (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) +
                MktOff.rawBasisShort) == 0))
          else if (s1.readU64 (dataPtr (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.oiLong) == 0 &&
              s1.readU64 (dataPtr (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.oiShort) == 0 &&
              s1.readU64 (dataPtr (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) +
              MktOff.rawBasisLong) == 0 &&
              s1.readU64 (dataPtr (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) +
              MktOff.rawBasisShort) == 0) then
            SolanaM.fail OErr.feedStale
          else do
            let premBiased ← loadU64 (dataPtr (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1)) MktOff.premiumEwma
            if premBiased == 0 || premBiased == PREM_ZERO then
              pure (s1.readU64 (dataPtr (accPtr ACC_MEM_LO
                (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.markPrice))
            else
              let premUp := premBiased > PREM_ZERO
              let premMag := if premUp then premBiased - PREM_ZERO else PREM_ZERO - premBiased
              let maxPremE6 := s1.readU64 (dataPtr (accPtr ACC_MEM_LO
                (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.maxMoveBps) * 100
              let premClamped := if premMag < maxPremE6 then premMag else maxPremE6
              let decaySlots ← loadU64 (dataPtr (accPtr ACC_MEM_LO
                (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0)) EwoOff.decaySlots
              let horizon ← loadU64 (dataPtr (accPtr ACC_MEM_LO
                (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0)) EwoOff.markHorizonSlots
              let dtRaw := if curSlot > s1.readU64 (dataPtr (accPtr ACC_MEM_LO
                (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.lastOracleSlot)
                then curSlot - s1.readU64 (dataPtr (accPtr ACC_MEM_LO
                  (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.lastOracleSlot)
                else 0
              let dt := if dtRaw < decaySlots then dtRaw else decaySlots
              let step1 ← mulDiv64 (s1.readU64 (dataPtr (accPtr ACC_MEM_LO
                (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.markPrice))
                premClamped POS_SCALE
              let rawNudge ← mulDiv64 step1 dt horizon
              let nudge := if rawNudge < maxAllowed then rawNudge else maxAllowed
              let cand := if premUp then
                  let up := s1.readU64 (dataPtr (accPtr ACC_MEM_LO
                    (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) +
                    MktOff.markPrice) + nudge
                  if up <= MAX_PRICE then up else MAX_PRICE
                else
                  if s1.readU64 (dataPtr (accPtr ACC_MEM_LO
                    (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.markPrice) >
                    nudge + BPS_DEN then
                    s1.readU64 (dataPtr (accPtr ACC_MEM_LO
                      (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) +
                      MktOff.markPrice) - nudge
                  else BPS_DEN
              let ahBandBps ← loadU16 (dataPtr (accPtr ACC_MEM_LO
                (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0)) EwoOff.ahBandBps
              if ahBandBps == 0 then pure cand
              else
                let lastLive ← loadU64 (dataPtr (accPtr ACC_MEM_LO
                  (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0)) EwoOff.lastLivePrice
                let bandDelta ← mulDiv64 lastLive ahBandBps.toUInt64 BPS_DEN
                pure (clampAfterHoursBandU64 (s1.readU64 (dataPtr (accPtr ACC_MEM_LO
                  (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.markPrice))
                  cand lastLive bandDelta ahBandBps premUp)) >>= fun nextMark => do
          if !(rawP > 0 && liveConfOk) && !(s1.readU64 (dataPtr (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.oiLong) == 0 &&
              s1.readU64 (dataPtr (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.oiShort) == 0 &&
              s1.readU64 (dataPtr (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.rawBasisLong) == 0 &&
              s1.readU64 (dataPtr (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) +
              MktOff.rawBasisShort) == 0) then
            SolanaM.require (nextMark != s1.readU64 (dataPtr (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) +
              MktOff.markPrice)) OErr.feedStale
          cpiUpdateOracle
            (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0)
            (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1)
            (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 3)
            (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 4)
            nextMark (s1.readU8 (dataPtr (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) +
              EwoOff.pdaBump))
          storeU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0)) EwoOff.ewmaPrice nextMark
          storeU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0)) EwoOff.lastCrankSlot curSlot
          if rawP > 0 && liveConfOk then
            let flooredP := if rawP < BPS_DEN then BPS_DEN else rawP
            storeU64 (dataPtr (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0))
              EwoOff.lastLivePrice flooredP)
          s1 = .ok () post := by
      by_cases hP : rawP > 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hP)] at hPost
        obtain ⟨maxC, sM, hM, hPost⟩ := step_bind hPost
        have hSM : sM = s1 := ((LeanSVM.Math.mulDiv64_ok_iff ..).mp hM).2.2
        subst sM
        have hPureBind : ∀ {α β : Type} (a : α) (k : α → SolanaM β) (st : SvmState),
            (pure a >>= k) st = k a st := fun _ _ _ => rfl
        rw [hPureBind] at hPost
        refine ⟨decide (rawC ≤ maxC), ?_, ?_⟩
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hP)]
          simp only [Bind.bind, SolanaM.bind, hM, Pure.pure, SolanaM.pure]
        · rw [← hPost]
          exact congrFun (by simp only [ite_bind_right, solanaM_bind_assoc]) s1
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hP)] at hPost
        have hPureBind : ∀ {α β : Type} (a : α) (k : α → SolanaM β) (st : SvmState),
            (pure a >>= k) st = k a st := fun _ _ _ => rfl
        rw [hPureBind] at hPost
        refine ⟨false, ?_, ?_⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hP)]
          rfl
        · rw [← hPost]
          exact congrFun (by simp only [ite_bind_right, solanaM_bind_assoc]) s1
    obtain ⟨liveConfOk, hLC, hPost⟩ := hStepLC
    obtain ⟨nextMark, sNM, hNM, hPost⟩ := step_bind hPost
    have hSNMEq : sNM = s1 := by
      split at hNM
      · cases hNM
        rfl
      · split at hNM
        · cases hNM
        · obtain ⟨pb, _, hL, hNM⟩ := step_bind hNM
          cases hL
          split at hNM
          · cases hNM
            rfl
          · obtain ⟨ds, _, hL1, hNM⟩ := step_bind hNM
            cases hL1
            obtain ⟨hor, _, hL2, hNM⟩ := step_bind hNM
            cases hL2
            obtain ⟨st1, sA, hM1, hNM⟩ := step_bind hNM
            have hSA : sA = s1 := ((LeanSVM.Math.mulDiv64_ok_iff ..).mp hM1).2.2
            subst sA
            obtain ⟨rn, sB, hM2, hNM⟩ := step_bind hNM
            have hSB : sB = s1 := ((LeanSVM.Math.mulDiv64_ok_iff ..).mp hM2).2.2
            subst sB
            obtain ⟨ahb, _, hL3, hNM⟩ := step_bind hNM
            cases hL3
            split at hNM
            · cases hNM
              rfl
            · obtain ⟨ll, _, hL4, hNM⟩ := step_bind hNM
              cases hL4
              obtain ⟨bd, sC, hM3, hNM⟩ := step_bind hNM
              have hSC : sC = s1 := ((LeanSVM.Math.mulDiv64_ok_iff ..).mp hM3).2.2
              subst sC
              cases hNM
              rfl
    subst sNM
    have hReqAndPost :
        ((!(rawP > 0 && liveConfOk) && !(s1.readU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.oiLong) == 0 &&
            s1.readU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.oiShort) == 0 &&
            s1.readU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.rawBasisLong) == 0 &&
            s1.readU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) +
            MktOff.rawBasisShort) == 0)) = true →
          nextMark ≠ s1.readU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.markPrice)) ∧
        (do
          cpiUpdateOracle
            (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0)
            (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1)
            (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 3)
            (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 4)
            nextMark (s1.readU8 (dataPtr (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.pdaBump))
          storeU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0)) EwoOff.ewmaPrice nextMark
          storeU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0)) EwoOff.lastCrankSlot curSlot
          if rawP > 0 && liveConfOk then
            let flooredP := if rawP < BPS_DEN then BPS_DEN else rawP
            storeU64 (dataPtr (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0))
              EwoOff.lastLivePrice flooredP)
          s1 = .ok () post := by
      dsimp only at hPost
      split at hPost
      · rename_i hCond
        obtain ⟨_, sReq, hReq, hPost⟩ := step_bind hPost
        have hSReqEq : sReq = s1 := (StateEq.require _ _).elim hReq
        subst sReq
        have hNe : nextMark ≠ s1.readU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.markPrice) := by
          unfold SolanaM.require at hReq
          split at hReq
          · rename_i h
            exact bne_iff_ne.mp h
          · cases hReq
        exact ⟨fun _ => hNe, hPost⟩
      · rename_i hNotCond
        exact ⟨fun h => absurd h hNotCond, hPost⟩
    obtain ⟨hReqND, hPost⟩ := hReqAndPost
    obtain ⟨_, sCpi, hCpi, hTail⟩ := step_bind hPost
    obtain ⟨inv, hCpiPostFn, _, _, hCpiAcc⟩ :=
      ewo_cpiUpdateOracle_bound hSpLo hSpHi hS1Tr (by omega) (by
        rw [hMktDLN]
        omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun x h1 h2 hIn1 => by
          rw [hMktDLN] at hIn1
          rcases hDj14 with ha | hb
          · omega
          · omega)
        (fun x h1 h2 hIn1 => by
          rw [hMktDLN] at hIn1
          rcases hDj13 with ha | hb
          · omega
          · omega)
        (fun x h1 h2 hIn1 => by
          rw [hMktDLN] at hIn1
          rcases hDj01 with ha | hb
          · omega
          · omega)
        (by
          rw [hS1Key3, hS1Key1]
          exact txAccSpecs_nonDup_keys_ne_31 hnd3) hCpi
    obtain ⟨hPTr, hPStack, hPOut, hPEwma, hPLast⟩ :=
      ewo_postCpi_live_stores (by omega) (by omega) hTail
    obtain ⟨hCpiB0, hPNP, hPFS, hPFE⟩ := hCpiPostFn post hPTr hPStack
      (hKeysOutCfgData fun x hx => hPOut x (by omega) (by omega) (by omega))
    have hCpiBound : UpdateOracleCpiBound post inv percProg.key mkt.key ewoPda.key cfg.key
        [0x65, 0x77, 0x6F] (readEwma (c.acctOrEmpty cfg.key).data).pdaBump := by
      rw [← hBumpEq, ← hS1Key4, ← hS1Key1, ← hS1Key3, ← hS1Key0]
      exact hCpiB0
    have hPostOutLive : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        x.toNat ≠ (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 + 4 →
        ¬ ((accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 + 336 ≤ x.toNat ∧
           x.toNat < (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 + 344) →
        ¬ ((accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 + 352 ≤ x.toNat ∧
           x.toNat < (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 + 360) →
        ¬ ((accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 + 368 ≤ x.toNat ∧
           x.toNat < (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 + 376) →
        ¬ ((accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1).toNat + 40 ≤ x.toNat ∧
           x.toNat < (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1).toNat + 88 +
             (c.acctOrEmpty mkt.key).data.size + MAX_PERMITTED_DATA_INCREASE.toNat) →
        post.mem x = (serializeTx c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix pid).mem x := by
      intro x hAcc _ h336 h352 h368 hN1
      exact (hPOut x (by omega) (by omega) (by omega)).trans
        ((hCpiAcc x hAcc (by
          rw [hMktDLN]
          exact hN1)).trans (hS1Mem x hAcc))
    have hFrameLive := fun hLive => ewmaCrank_slot0_post_and_frame hB hLive hWrt hnd0 hnd1 hCfgSz
      hPostOutLive (hPEwma.trans hPNP.symm) (hPLast.trans hSlEq)
      (fun hS => absurd hS hIsSettle)
      (fun hL => by
        have h4O : (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.state).toNat =
            (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0).toNat + 88 + 4 := by
          rw [u64_add_toNat_noWrap (by
            rw [hD0, show EwoOff.state.toNat = 4 from rfl]
            omega), hD0, show EwoOff.state.toNat = 4 from rfl]
        exact (hPOut _ (by omega) (by omega) (by omega)).trans
          ((hCpiAcc _ (by omega) (by
            rw [hMktDLN]
            rcases hDj01 with ha | hb
            · omega
            · omega)).trans ((hCfgR8 4 (by decide)).trans hL)))
    obtain ⟨hLFPin, hLFOwnPin, hPythPin, hCustPF, hCustStale⟩ :=
      ewo_live_parseOracleFeed_facts hB hnd0 hnd2 hCfgSz hSlEq hS1Mem hPF
    obtain ⟨hFkLe, hRawMax, hPythPF, hPythStale⟩ :=
      ewo_live_parseOracleFeed_pyth_facts hB hnd0 hnd2 hCfgSz hSlEq hTsEq hS1Mem hPF
    have hMCEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.maxConfBps) =
        (readEwma (c.acctOrEmpty cfg.key).data).maxConfBps := hCfgR64 280 (by decide)
    refine ⟨inv, hCpiBound, hPFS, hPFE, fun hS => absurd hS hIsSettle, fun _ => ?_, hFrameLive⟩
    refine ⟨hLFPin, hLFOwnPin, hPythPin, ?_⟩
    by_cases hLiveOk : (decide (rawP > 0) && liveConfOk) = true
    · left
      simp only [hLiveOk, ↓reduceIte] at hNM
      cases hNM
      have hPosRaw : 0 < rawP := of_decide_eq_true (Bool.and_eq_true_iff.mp hLiveOk).1
      have hLCT : liveConfOk = true := (Bool.and_eq_true_iff.mp hLiveOk).2
      have hRawMaxP : rawP ≤ MAX_PRICE := hRawMax hPosRaw
      have hFlBnd := computeSettleStepU64_bounds
        (byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat)
        (if rawP < BPS_DEN then BPS_DEN else rawP) maxAllowed
        (byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.oiLong.toNat == 0 &&
         byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.oiShort.toNat == 0 &&
         byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.rawBasisLong.toNat == 0 &&
         byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.rawBasisShort.toNat == 0)
      rw [hCurMarkEq, hOiLEq, hOiSEq, hRLEq, hRSEq] at hPNP
      have hConfRaw : rawC.toNat ≤ rawP.toNat *
          (readEwma (c.acctOrEmpty cfg.key).data).maxConfBps.toNat / BPS_DEN.toNat := by
        simp only [hPosRaw, ↓reduceIte] at hLC
        obtain ⟨maxC, sM, hM, hP⟩ := step_bind hLC
        cases hP
        have hMS := (LeanSVM.Math.mulDiv64_ok_iff ..).mp hM
        have hLeN := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hLCT)
        rw [hMS.2.1, hMCEq] at hLeN
        exact hLeN
      have hStepNE :
          (byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.oiLong.toNat == 0 &&
           byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.oiShort.toNat == 0 &&
           byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.rawBasisLong.toNat == 0 &&
           byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.rawBasisShort.toNat == 0) = false →
          (if byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat ≤
              post.readU64 (inv.dataPtr + 1)
           then (post.readU64 (inv.dataPtr + 1)).toNat -
             (byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat).toNat ≤
             (byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat).toNat *
               (if c.slot == byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.lastOracleSlot.toNat + 1 &&
                   byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.maxMoveBps.toNat > 1
                then byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.maxMoveBps.toNat >>> 1
                else byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.maxMoveBps.toNat).toNat /
               BPS_DEN.toNat
           else (byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat).toNat -
             (post.readU64 (inv.dataPtr + 1)).toNat ≤
             (byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat).toNat *
               (if c.slot == byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.lastOracleSlot.toNat + 1 &&
                   byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.maxMoveBps.toNat > 1
                then byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.maxMoveBps.toNat >>> 1
                else byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.maxMoveBps.toNat).toNat /
               BPS_DEN.toNat) := by
        intro hNE
        have h3 := (hFlBnd.2 hNE).2.2
        have hMin := (hFlBnd.2 hNE).1
        have hMax := (hFlBnd.2 hNE).2.1
        rw [hPNP, ← hMaxAllNat]
        by_cases hCT : byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat ≤
            (if rawP < BPS_DEN then BPS_DEN else rawP)
        · simp only [hCT, ↓reduceIte] at h3
          have hCTN := UInt64.le_iff_toNat_le.mp hCT
          have hCN : byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat ≤
              computeSettleStepU64 (byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat)
                (if rawP < BPS_DEN then BPS_DEN else rawP) maxAllowed
                (byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.oiLong.toNat == 0 &&
                 byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.oiShort.toNat == 0 &&
                 byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.rawBasisLong.toNat == 0 &&
                 byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.rawBasisShort.toNat == 0) :=
            UInt64.le_iff_toNat_le.mpr (by omega)
          simp only [hCN, ↓reduceIte]
          exact h3
        · simp only [hCT, ↓reduceIte] at h3
          have hTCN : (if rawP < BPS_DEN then BPS_DEN else rawP).toNat <
              (byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat).toNat := by
            have := mt UInt64.le_iff_toNat_le.mpr hCT
            omega
          by_cases hCN : byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat ≤
              computeSettleStepU64 (byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat)
                (if rawP < BPS_DEN then BPS_DEN else rawP) maxAllowed
                (byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.oiLong.toNat == 0 &&
                 byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.oiShort.toNat == 0 &&
                 byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.rawBasisLong.toNat == 0 &&
                 byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.rawBasisShort.toNat == 0)
          · simp only [hCN, ↓reduceIte]
            have := UInt64.le_iff_toNat_le.mp hCN
            omega
          · simp only [hCN, ↓reduceIte]
            exact h3
      have hLiveStepBnd :
          ewmaLiveStepBound (byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat).toNat
            ((byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat).toNat *
              (if c.slot == byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.lastOracleSlot.toNat + 1 &&
                  byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.maxMoveBps.toNat > 1
               then byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.maxMoveBps.toNat >>> 1
               else byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.maxMoveBps.toNat).toNat /
              BPS_DEN.toNat)
            rawP (post.readU64 (inv.dataPtr + 1))
            (byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.oiLong.toNat == 0 &&
             byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.oiShort.toNat == 0 &&
             byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.rawBasisLong.toNat == 0 &&
             byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.rawBasisShort.toNat == 0) := by
        refine ⟨fun hE => hPNP.trans (hFlBnd.1 hE), fun hNE => ⟨by
          rw [hPNP]
          exact (hFlBnd.2 hNE).1, by
          rw [hPNP]
          exact (hFlBnd.2 hNE).2.1, ?_⟩⟩
        have hS := hStepNE hNE
        by_cases hLe : (byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat).toNat ≤
            (post.readU64 (inv.dataPtr + 1)).toNat
        · have hU : byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat ≤
              post.readU64 (inv.dataPtr + 1) := UInt64.le_iff_toNat_le.mpr hLe
          simpa only [hLe, hU, ↓reduceIte] using hS
        · have hU : ¬ (byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat ≤
              post.readU64 (inv.dataPtr + 1)) := fun h => hLe (UInt64.le_iff_toNat_le.mp h)
          simpa only [hLe, hU, ↓reduceIte] using hS
      refine ⟨hFkLe, fun hE => ?_, hStepNE, fun hCust => ?_, fun hPy => ?_⟩
      · rw [hPNP.trans (hFlBnd.1 hE)]
        split
        · exact ⟨UInt64.le_refl _, by decide⟩
        · rename_i hNotLt
          exact ⟨UInt64.le_iff_toNat_le.mpr (by
            have := mt UInt64.lt_iff_toNat_lt.mpr hNotLt
            omega), hRawMaxP⟩
      · obtain ⟨hFSzGe, hFMag, hPubLe, hAgeLe, hPrPos, hPrMax, hRawEq, hConfEq⟩ :=
          hCustPF hPosRaw hCust
        refine ⟨rawP, rawC, ?_, hLiveStepBnd⟩
        exact ⟨hFSzGe, hFMag, hPubLe, hAgeLe, hPrPos, hPrMax,
          hConfEq ▸ hRawEq ▸ hConfRaw, hRawEq, hConfEq⟩
      · obtain ⟨hSz, hDisc, hVl, hPrPos, hPrSign, hFresh, hScale⟩ := hPythPF hPosRaw hPy
        refine ⟨rawP, rawC, ?_, hLiveStepBnd⟩
        exact ⟨hSz, hDisc, hVl, hPrPos, hPrSign, hFresh, hScale, hConfRaw⟩
    · right
      have hLiveF : (decide (rawP > 0) && liveConfOk) = false := Bool.eq_false_iff.mpr hLiveOk
      simp only [hLiveF, Bool.false_eq_true, ↓reduceIte] at hNM
      by_cases hEmpT :
          (s1.readU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.oiLong) == 0 &&
           s1.readU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.oiShort) == 0 &&
           s1.readU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.rawBasisLong) == 0 &&
           s1.readU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) +
            MktOff.rawBasisShort) == 0) = true
      · simp only [hEmpT, ↓reduceIte, SolanaM.fail] at hNM
        cases hNM
      · have hEmpF : (s1.readU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.oiLong) == 0 &&
            s1.readU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.oiShort) == 0 &&
            s1.readU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.rawBasisLong) == 0 &&
            s1.readU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) +
            MktOff.rawBasisShort) == 0) = false :=
          Bool.eq_false_iff.mpr hEmpT
        have hEmpOut : (byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.oiLong.toNat == 0 &&
            byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.oiShort.toNat == 0 &&
            byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.rawBasisLong.toNat == 0 &&
            byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.rawBasisShort.toNat == 0) = false := by
          simpa [hOiLEq, hOiSEq, hRLEq, hRSEq] using hEmpF
        have hNeCur : nextMark ≠ s1.readU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.markPrice) :=
          hReqND (by simp only [hLiveF, Bool.not_false, hEmpF, Bool.and_self])
        simp only [hEmpF, Bool.false_eq_true, ↓reduceIte] at hNM
        rw [hCurMarkEq, hLastSlotEq, hRawMMEq, hSlEq] at hNM
        have hPbEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) + MktOff.premiumEwma) =
            byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.premiumEwma.toNat := hMktR64 352 (by decide)
        have hAhEq : s1.readU16 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.ahBandBps) =
            (readEwma (c.acctOrEmpty cfg.key).data).ahBandBps := hCfgR16 10 (by decide)
        have hLLPEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) + EwoOff.lastLivePrice) =
            (readEwma (c.acctOrEmpty cfg.key).data).lastLivePrice := hCfgR64 368 (by decide)
        have hMaxLeCur : byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.maxMoveBps.toNat ≤ BPS_DEN →
            maxAllowed.toNat ≤
            (byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat).toNat := by
          intro hMMLe
          rw [hMaxAllNat]
          have hMMN := UInt64.le_iff_toNat_le.mp hMMLe
          have hEffLe : (if c.slot == byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.lastOracleSlot.toNat + 1 &&
              byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.maxMoveBps.toNat > 1
            then byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.maxMoveBps.toNat >>> 1
            else byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.maxMoveBps.toNat).toNat ≤
            BPS_DEN.toNat := by
            split
            · rw [UInt64.toNat_shiftRight, show (1 : UInt64).toNat % 64 = 1 from rfl,
                Nat.shiftRight_eq_div_pow]
              omega
            · exact hMMN
          exact Nat.div_le_of_le_mul (by
            have hM := Nat.mul_le_mul_left
              (byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat).toNat hEffLe
            rw [Nat.mul_comm
              (byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat).toNat
              BPS_DEN.toNat] at hM
            exact hM)
        rw [hCurMarkEq] at hNeCur
        obtain ⟨hPb1, hPb2, hStepAh, hBandAh⟩ :=
          ewo_crank_afterhours_facts hPbEq hAhEq hLLPEq hNeCur hMaxLeCur hNM
        have hNoCustValid : (readEwma (c.acctOrEmpty cfg.key).data).feedKind = FEED_CUSTOM →
            ¬ ∃ feedP feedC,
              customValidQuote (c.acctOrEmpty liveFeed.key).data c.slot
                (readEwma (c.acctOrEmpty cfg.key).data).maxFeedAge
                (readEwma (c.acctOrEmpty cfg.key).data).maxConfBps feedP feedC := by
          intro hCust ⟨fp, fc, hV⟩
          by_cases hPos : 0 < rawP
          · have hLCF : liveConfOk = false := by
              have hT : decide (rawP > 0) = true := decide_eq_true hPos
              simp [hT] at hLiveF
              exact hLiveF
            simp only [hPos, ↓reduceIte] at hLC
            obtain ⟨maxC, sM, hM, hP⟩ := step_bind hLC
            cases hP
            have hMS := (LeanSVM.Math.mulDiv64_ok_iff ..).mp hM
            have hGt : maxC < rawC := by
              have hNLe := of_decide_eq_false hLCF
              exact UInt64.lt_iff_toNat_lt.mpr (by
                have := mt UInt64.le_iff_toNat_le.mpr hNLe
                omega)
            have hGtN := UInt64.lt_iff_toNat_lt.mp hGt
            rw [hMS.2.1, hMCEq] at hGtN
            obtain ⟨_, _, _, _, _, _, hRawEq, hConfEq⟩ := hCustPF hPos hCust
            rw [hRawEq, hConfEq] at hGtN
            have hCV := hV.2.2.2.2.2.2.1
            omega
          · have hZero : rawP = 0 := UInt64.toNat_inj.mp (by
              have h0 : (0 : UInt64).toNat = 0 := rfl
              have := mt UInt64.lt_iff_toNat_lt.mpr hPos
              omega)
            rcases hCustStale hZero hCust with hLt | hAge
            · have hLe := hV.2.2.1
              have := UInt64.lt_iff_toNat_lt.mp hLt
              have := UInt64.le_iff_toNat_le.mp hLe
              omega
            · have hLe := hV.2.2.2.1
              have := UInt64.lt_iff_toNat_lt.mp hAge
              have := UInt64.le_iff_toNat_le.mp hLe
              omega
        have hNoPythValid : (readEwma (c.acctOrEmpty cfg.key).data).feedKind = FEED_PYTH_V2 →
            ¬ ∃ feedP feedC,
              pythValidQuote (c.acctOrEmpty liveFeed.key).data c.slot c.unixTimestamp
                (readEwma (c.acctOrEmpty cfg.key).data).maxFeedAge
                (readEwma (c.acctOrEmpty cfg.key).data).maxConfBps feedP feedC := by
          intro hPy ⟨fp, fc, hV⟩
          by_cases hPos : 0 < rawP
          · have hLCF : liveConfOk = false := by
              have hT : decide (rawP > 0) = true := decide_eq_true hPos
              simp [hT] at hLiveF
              exact hLiveF
            simp only [hPos, ↓reduceIte] at hLC
            obtain ⟨maxC, sM, hM, hP⟩ := step_bind hLC
            cases hP
            have hMS := (LeanSVM.Math.mulDiv64_ok_iff ..).mp hM
            have hGt : maxC < rawC := by
              have hNLe := of_decide_eq_false hLCF
              exact UInt64.lt_iff_toNat_lt.mpr (by
                have := mt UInt64.le_iff_toNat_le.mpr hNLe
                omega)
            have hGtN := UInt64.lt_iff_toNat_lt.mp hGt
            rw [hMS.2.1, hMCEq] at hGtN
            obtain ⟨_, _, _, _, _, _, hScale⟩ := hPythPF hPos hPy
            obtain ⟨rfl, rfl⟩ := pythScaleOk_unique hScale hV.2.2.2.2.2.2.1
            have hCV := hV.2.2.2.2.2.2.2
            omega
          · have hZero : rawP = 0 := UInt64.toNat_inj.mp (by
              have h0 : (0 : UInt64).toNat = 0 := rfl
              have := mt UInt64.lt_iff_toNat_lt.mpr hPos
              omega)
            exact hPythStale hZero hPy hV.2.2.2.2.2.1
        refine ⟨hNoCustValid, hNoPythValid, hEmpOut, by rw [hPNP]
                                                        exact hNeCur, hPb1, hPb2,
          fun h1 h2 h3 => by rw [hPNP, ← hMaxAllNat]
                             exact hStepAh h1 h2 h3,
          fun h1 h2 => by rw [hPNP]
                          exact hBandAh h1 h2⟩

/-- **Promise 3 (`EwmaCrankGuardAndBounds`).** -/
theorem ewmaCrankGuardAndBounds_proved : EwmaCrankGuardAndBounds := by
  intro c pid ms sg ix cpiH post hB hPos hOp1 hOk
  have hD := ewo_dispatch_with_eq_op (pid := pid) (cpiH := cpiH) hB hPos
  simp only [hOp1, show (1 : UInt8) ≠ 0 by decide, beq_iff_eq, ↓reduceIte] at hD
  unfold ewmaDispatchWith at hOk
  rw [hD, ewo_handleCrank_eq_pre_bind_post] at hOk
  obtain ⟨r, u, hPre, hPost⟩ := step_bind hOk
  obtain ⟨cfg, mkt, liveFeed, ewoPda, percProg, rest, hMs, hU, hR, hnd0, hnd1, hnd2, hnd3, hnd4,
    hWrt, hOwn, hCfgSz, hMag, hSt, hPerc, hMkt, hMktOwn, hMktSz, hMktMag⟩ :=
    ewoCrankPre_ok_facts hB hPre
  subst hMs
  rw [hU, hR] at hPost
  obtain ⟨inv, hInv⟩ := ewo_crank_post_facts hB hnd0 hnd1 hnd2 hnd3 hnd4 hWrt hCfgSz hMktSz hPost
  exact ⟨cfg, mkt, liveFeed, ewoPda, percProg, rest, inv, rfl, hWrt, hOwn, hCfgSz, hMag, hSt,
    hPerc, hMkt, hMktOwn, hMktSz, hMktMag, hInv⟩

/-- **Promise 4 (`EwmaCrankRejectsTerminatedOrSpoofed`).** -/
theorem ewmaCrankRejectsTerminatedOrSpoofed_proved : EwmaCrankRejectsTerminatedOrSpoofed := by
  dsimp only [EwmaCrankRejectsTerminatedOrSpoofed]
  intro c pid cfg mkt liveFeed ewoPda percProg rest sg ix cpiH hB hPos hOp1 hBad
  have hForCpi : ∀ hC : VerifyCpiHandler,
      ∃ e t, ewmaDispatchWith c pid (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
        sg ix hC = .err e t ∧ t.cpiTrace = [] := by
    intro hC
    have hD := ewo_dispatch_with_eq_op (pid := pid) (cpiH := hC) hB hPos
    simp only [hOp1, show (1 : UInt8) ≠ 0 by decide, beq_iff_eq, ↓reduceIte] at hD
    unfold ewmaDispatchWith
    rw [hD, ewo_handleCrank_eq_pre_bind_post]
    cases hPre : ewoCrankPre ACC_MEM_LO
        { serializeTx c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix pid with
          cpiHandler := hC } with
    | err e t =>
      exact ⟨e, t, by simp [Bind.bind, SolanaM.bind, hPre],
        (cpiFree_ewoCrankPre ACC_MEM_LO _).2 e t hPre⟩
    | ok r u =>
      obtain ⟨cfg', mkt', liveFeed', ewoPda', percProg', rest', hMs, hU, hR,
        hnd0, hnd1, hnd2, hnd3, hnd4,
        hWrt, _, hCfgSz, _, hSt, hPerc, hMkt, _, hMktSz, _⟩ := ewoCrankPre_ok_facts hB hPre
      simp only [List.cons.injEq] at hMs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
      rcases hBad with ⟨hNeL, hNeS⟩ | hBadP | hBadM | ⟨hLiveSt, hLiveBad⟩
      · rcases hSt with hL | hS
        · exact False.elim (hNeL hL)
        · exact False.elim (hNeS hS)
      · exact False.elim (hBadP hPerc)
      · exact False.elim (hBadM hMkt)
      · simp only [Bind.bind, SolanaM.bind, hPre]
        rw [hU, hR]
        cases hPost : ewoCrankPost
            (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0,
             accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1,
             accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 2,
             accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 3,
             accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 4,
             (readEwma (c.acctOrEmpty cfg.key).data).state)
            { serializeTx c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix pid with
              cpiHandler := hC } with
        | ok _ post =>
          exfalso
          obtain ⟨inv, _, _, _, _, hLiveFacts, _⟩ :=
            ewo_crank_post_facts hB hnd0 hnd1 hnd2 hnd3 hnd4 hWrt hCfgSz hMktSz hPost
          obtain ⟨hLF, hLFO, hPythFid, hLiveOrAh⟩ := hLiveFacts hLiveSt
          rcases hLiveBad with hBadF | hBadFO | ⟨hND, hCust, hBadCF⟩ | ⟨hND, hPy, hBadPF⟩
          · exact hBadF hLF
          · exact hBadFO hLFO
          · rcases hLiveOrAh with ⟨_, _, _, hCF, _⟩ | ⟨_, _, hNotEmp, _, hPb0, hPbZ, _⟩
            · obtain ⟨feedP, feedC, ⟨hFSz, hFM, hPub, hAge, hPPos, hPMax, hConf, _, _⟩, _⟩ := hCF hCust
              rcases hBadCF with hBadSz | hBadMag | hFut | hStale | hPZero | hPOver | hWide
              · omega
              · exact hBadMag hFM
              · exact absurd (UInt64.lt_of_lt_of_le hFut hPub) (UInt64.lt_irrefl _)
              · exact absurd (UInt64.lt_of_lt_of_le hStale hAge) (UInt64.lt_irrefl _)
              · exact absurd (hPZero ▸ hPPos) (UInt64.lt_irrefl _)
              · exact absurd (UInt64.lt_of_lt_of_le hPOver hPMax) (UInt64.lt_irrefl _)
              · omega
            · rcases hND with hEmp | hP0 | hPZ
              · rw [hEmp] at hNotEmp
                exact Bool.noConfusion hNotEmp
              · exact hPb0 hP0
              · exact hPbZ hPZ
          · rcases hLiveOrAh with ⟨_, _, _, _, hPF⟩ | ⟨_, _, hNotEmp, _, hPb0, hPbZ, _⟩
            · obtain ⟨feedP, feedC, ⟨hSz, hDisc, hVl, hPrPos, hPrSign, hFresh, hScale, hConf⟩, _⟩ :=
                hPF hPy
              rcases hBadPF with hBadSz | hBadDisc | hBadVl | ⟨hPin, hBadFid⟩ | hP0 | hNeg |
                  hStale | ⟨pE6, cE6, hSc2, hWide⟩
              · omega
              · exact hBadDisc hDisc
              · exact hBadVl hVl
              · exact hBadFid (hPythFid hPy hPin)
              · exact absurd (hP0 ▸ hPrPos) (UInt64.lt_irrefl _)
              · exact hNeg hPrSign
              · exact hStale hFresh
              · obtain ⟨rfl, rfl⟩ := pythScaleOk_unique hScale hSc2
                omega
            · rcases hND with hEmp | hP0 | hPZ
              · rw [hEmp] at hNotEmp
                exact Bool.noConfusion hNotEmp
              · exact hPb0 hP0
              · exact hPbZ hPZ
        | err e t =>
          refine ⟨e, t, rfl, ?_⟩
          unfold ewoCrankPost at hPost
          dsimp only at hPost
          have hNeS : ((readEwma (c.acctOrEmpty cfg.key).data).state == STATE_SETTLING) = false := by
            rw [hLiveSt]
            rfl
          have hCFPre : ∀ {α : Type} (m : SolanaM α), CpiFree m →
              ∀ (sA : SvmState) (k : α → SolanaM Unit), sA.cpiTrace = [] →
              (m >>= k) sA = .err e t →
              (∀ a s1, m sA = .ok a s1 → s1.cpiTrace = [] → k a s1 = .err e t → t.cpiTrace = []) →
              t.cpiTrace = [] := fun m hCF sA k hTrA hErr hk => by
            cases hm : m sA with
            | err e1 t1 =>
              simp only [Bind.bind, SolanaM.bind, hm] at hErr
              cases hErr
              exact ((hCF sA).2 e t hm).trans hTrA
            | ok a s1 =>
              simp only [Bind.bind, SolanaM.bind, hm] at hErr
              exact hk a s1 hm (((hCF sA).1 a s1 hm).trans hTrA) hErr
          refine hCFPre _ cpiFree_getClockSlotAndTs _ _ rfl hPost fun ⟨curSlot, curTs⟩ s1 hClk hT1 hPost => ?_
          refine hCFPre _ (CpiFree.loadU64 _ _) _ _ hT1 hPost fun curMark _ hL1 hT1 hPost => ?_
          cases hL1
          refine hCFPre _ (CpiFree.loadU64 _ _) _ _ hT1 hPost fun lastSlot _ hL2 hT1 hPost => ?_
          cases hL2
          refine hCFPre _ (CpiFree.loadU64 _ _) _ _ hT1 hPost fun rawMM _ hL3 hT1 hPost => ?_
          cases hL3
          refine hCFPre _ (CpiFree.loadU64 _ _) _ _ hT1 hPost fun oiL _ hL4 hT1 hPost => ?_
          cases hL4
          refine hCFPre _ (CpiFree.loadU64 _ _) _ _ hT1 hPost fun oiS _ hL5 hT1 hPost => ?_
          cases hL5
          refine hCFPre _ (CpiFree.loadU64 _ _) _ _ hT1 hPost fun rL _ hL6 hT1 hPost => ?_
          cases hL6
          refine hCFPre _ (CpiFree.loadU64 _ _) _ _ hT1 hPost fun rS _ hL7 hT1 hPost => ?_
          cases hL7
          refine hCFPre _ (CpiFree.mulDiv64 _ _ _) _ _ hT1 hPost fun maxAll s2 hM hT2 hPost => ?_
          have hS2 : s2 = s1 := ((LeanSVM.Math.mulDiv64_ok_iff ..).mp hM).2.2
          subst s2
          refine hCFPre _ (CpiFree.loadU8 _ _) _ _ hT1 hPost fun bump _ hLB hT1 hPost => ?_
          cases hLB
          simp only [hNeS, Bool.false_eq_true, ↓reduceIte] at hPost
          refine hCFPre _ (CpiFree.loadU8 _ _) _ _ hT1 hPost fun fk _ hLFk hT1 hPost => ?_
          cases hLFk
          refine hCFPre _ (CpiFree.loadU8 _ _) _ _ hT1 hPost fun fl _ hLFl hT1 hPost => ?_
          cases hLFl
          refine hCFPre _ (CpiFree.loadU64 _ _) _ _ hT1 hPost fun ma _ hLMa hT1 hPost => ?_
          cases hLMa
          refine hCFPre _ (CpiFree.loadU64 _ _) _ _ hT1 hPost fun mc _ hLMc hT1 hPost => ?_
          cases hLMc
          refine hCFPre _ (cpiFree_parseOracleFeed _ _ _ _ _ _ _ _ _ _) _ _ hT1 hPost
            fun ⟨rp, rc⟩ sP hPF hTP hPost => ?_
          dsimp only at hPost
          have hSP : sP = s1 := (parseOracleFeed_state_eq _ _ _ _ _ _ _ _ _ _).elim hPF
          subst sP
          let a0 := accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0
          let a1 := accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1
          let a3 := accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 3
          let a4 := accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 4
          let d0 := dataPtr a0
          let d1 := dataPtr a1
          let curM := s1.readU64 (d1 + MktOff.markPrice)
          let isEmp : Bool :=
            s1.readU64 (d1 + MktOff.oiLong) == 0 && s1.readU64 (d1 + MktOff.oiShort) == 0 &&
            s1.readU64 (d1 + MktOff.rawBasisLong) == 0 && s1.readU64 (d1 + MktOff.rawBasisShort) == 0
          have hStepErrLC :
              (∀ (lc : Bool) (hLC : (if rp > 0 then do
                  let maxC ← mulDiv64 rp (s1.readU64 (d0 + EwoOff.maxConfBps)) BPS_DEN
                  pure (decide (rc ≤ maxC))
                else pure false) s1 = .ok lc s1),
                ((if rp > 0 && lc then do
                    let flooredP := if rp < BPS_DEN then BPS_DEN else rp
                    pure (computeSettleStepU64 curM flooredP maxAll isEmp)
                  else if isEmp then SolanaM.fail OErr.feedStale
                  else do
                    let pb ← loadU64 d1 MktOff.premiumEwma
                    if pb == 0 || pb == PREM_ZERO then pure curM
                    else
                      let premUp := pb > PREM_ZERO
                      let premMag := if premUp then pb - PREM_ZERO else PREM_ZERO - pb
                      let maxPremE6 := s1.readU64 (d1 + MktOff.maxMoveBps) * 100
                      let premClamped := if premMag < maxPremE6 then premMag else maxPremE6
                      let ds ← loadU64 d0 EwoOff.decaySlots
                      let hor ← loadU64 d0 EwoOff.markHorizonSlots
                      let dtRaw := if curSlot > s1.readU64 (d1 + MktOff.lastOracleSlot) then
                        curSlot - s1.readU64 (d1 + MktOff.lastOracleSlot) else 0
                      let dt := if dtRaw < ds then dtRaw else ds
                      let st1 ← mulDiv64 curM premClamped POS_SCALE
                      let rn ← mulDiv64 st1 dt hor
                      let nudge := if rn < maxAll then rn else maxAll
                      let cand := if premUp then
                          let up := curM + nudge
                          if up <= MAX_PRICE then up else MAX_PRICE
                        else if curM > nudge + BPS_DEN then curM - nudge else BPS_DEN
                      let ahb ← loadU16 d0 EwoOff.ahBandBps
                      if ahb == 0 then pure cand
                      else
                        let ll ← loadU64 d0 EwoOff.lastLivePrice
                        let bd ← mulDiv64 ll ahb.toUInt64 BPS_DEN
                        pure (clampAfterHoursBandU64 curM cand ll bd ahb premUp)) >>= fun nm => do
                  if !(rp > 0 && lc) && !isEmp then
                    SolanaM.require (nm != curM) OErr.feedStale
                  cpiUpdateOracle a0 a1 a3 a4 nm (s1.readU8 (d0 + EwoOff.pdaBump))
                  storeU64 d0 EwoOff.ewmaPrice nm
                  storeU64 d0 EwoOff.lastCrankSlot curSlot
                  if rp > 0 && lc then
                    let flooredP := if rp < BPS_DEN then BPS_DEN else rp
                    storeU64 d0 EwoOff.lastLivePrice flooredP) s1 = .err e t → t.cpiTrace = []) →
              t.cpiTrace = [] := fun hk => by
            have hPureBind : ∀ {α β : Type} (a : α) (k : α → SolanaM β) (st : SvmState),
                (pure a >>= k) st = k a st := fun _ _ _ => rfl
            by_cases hP : rp > 0
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hP)] at hPost
              refine hCFPre _ (CpiFree.mulDiv64 _ _ _) _ _ hT1 hPost fun maxC sM hM _ hPost => ?_
              have hSM : sM = s1 := ((LeanSVM.Math.mulDiv64_ok_iff ..).mp hM).2.2
              subst sM
              rw [hPureBind] at hPost
              exact hk (decide (rc ≤ maxC)) (by
                rw [ite_eq_left_of_eq_true _ _ (eq_true hP)]
                simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, d0, a0, hM]) (by
                rw [← hPost]
                exact congrFun (by
                  dsimp only [a0, a1, a3, a4, d0, d1, curM, isEmp]
                  simp only [ite_bind_right, solanaM_bind_assoc]) s1)
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hP)] at hPost
              rw [hPureBind] at hPost
              exact hk false (by
                rw [ite_eq_right_of_eq_false _ _ (eq_false hP)]
                rfl) (by
                rw [← hPost]
                exact congrFun (by
                  dsimp only [a0, a1, a3, a4, d0, d1, curM, isEmp]
                  simp only [ite_bind_right, solanaM_bind_assoc]) s1)
          refine hStepErrLC fun lc hLC hPost => ?_
          have hCFNM : CpiFree (if rp > 0 && lc then do
              let flooredP := if rp < BPS_DEN then BPS_DEN else rp
              pure (computeSettleStepU64 curM flooredP maxAll isEmp)
            else if isEmp then SolanaM.fail OErr.feedStale
            else do
              let pb ← loadU64 d1 MktOff.premiumEwma
              if pb == 0 || pb == PREM_ZERO then pure curM
              else
                let premUp := pb > PREM_ZERO
                let premMag := if premUp then pb - PREM_ZERO else PREM_ZERO - pb
                let maxPremE6 := s1.readU64 (d1 + MktOff.maxMoveBps) * 100
                let premClamped := if premMag < maxPremE6 then premMag else maxPremE6
                let ds ← loadU64 d0 EwoOff.decaySlots
                let hor ← loadU64 d0 EwoOff.markHorizonSlots
                let dtRaw := if curSlot > s1.readU64 (d1 + MktOff.lastOracleSlot) then
                  curSlot - s1.readU64 (d1 + MktOff.lastOracleSlot) else 0
                let dt := if dtRaw < ds then dtRaw else ds
                let st1 ← mulDiv64 curM premClamped POS_SCALE
                let rn ← mulDiv64 st1 dt hor
                let nudge := if rn < maxAll then rn else maxAll
                let cand := if premUp then
                    let up := curM + nudge
                    if up <= MAX_PRICE then up else MAX_PRICE
                  else if curM > nudge + BPS_DEN then curM - nudge else BPS_DEN
                let ahb ← loadU16 d0 EwoOff.ahBandBps
                if ahb == 0 then pure cand
                else
                  let ll ← loadU64 d0 EwoOff.lastLivePrice
                  let bd ← mulDiv64 ll ahb.toUInt64 BPS_DEN
                  pure (clampAfterHoursBandU64 curM cand ll bd ahb premUp)) :=
            CpiFree.ite (CpiFree.pure _) (CpiFree.ite (CpiFree.fail _)
              (CpiFree.bind (CpiFree.loadU64 _ _) fun _ =>
                CpiFree.ite (CpiFree.pure _)
                  (CpiFree.bind (CpiFree.loadU64 _ _) fun _ =>
                   CpiFree.bind (CpiFree.loadU64 _ _) fun _ =>
                   CpiFree.bind (CpiFree.mulDiv64 _ _ _) fun _ =>
                   CpiFree.bind (CpiFree.mulDiv64 _ _ _) fun _ =>
                   CpiFree.bind (CpiFree.loadU16 _ _) fun _ =>
                   CpiFree.ite (CpiFree.pure _)
                     (CpiFree.bind (CpiFree.loadU64 _ _) fun _ =>
                      CpiFree.bind (CpiFree.mulDiv64 _ _ _) fun _ => CpiFree.pure _))))
          refine hCFPre _ hCFNM _ _ hT1 hPost fun nm sN hNM hTN hPost => ?_
          have hStepReq : (∀ hReqND : ((!(decide (rp > 0) && lc) && !isEmp) = true → nm ≠ curM),
              t.cpiTrace = []) → t.cpiTrace = [] := fun hk => by
            by_cases hCnd : (!(decide (rp > 0) && lc) && !isEmp) = true
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hCnd)] at hPost
              refine hCFPre _ (CpiFree.require _ _) _ _ hTN hPost fun _ _ hReq _ _ => hk fun _ => ?_
              unfold SolanaM.require at hReq
              split at hReq
              · rename_i hNe
                exact bne_iff_ne.mp hNe
              · cases hReq
            · exact hk fun h => absurd h hCnd
          refine hStepReq fun hReqND => ?_
          exfalso
          obtain ⟨hSlEq, _, hS1Mem⟩ := getClockSlotAndTs_ok_of_serializeTx hClk
          have hTsEq : curTs = c.unixTimestamp := getClockSlotAndTs_ts_of_serializeTx hClk
          obtain ⟨hLF, hLFO, hPythFid, hCustPF, _⟩ :=
            ewo_live_parseOracleFeed_facts hB hnd0 hnd2 hCfgSz hSlEq hS1Mem hPF
          obtain ⟨_, _, hPythPF, _⟩ :=
            ewo_live_parseOracleFeed_pyth_facts hB hnd0 hnd2 hCfgSz hSlEq hTsEq hS1Mem hPF
          have hI0 := serializeTx_slot_info c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
            sg ix pid hB (j := 0) (by simp) hnd0
          have hI1 := serializeTx_slot_info c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
            sg ix pid hB (j := 1) (by simp) hnd1
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hI0 hI1
          have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
          have h376 : EwoOff.size.toNat = 376 := rfl
          have h464 : MktOff.size.toNat = 464 := rfl
          have hD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 0) (by omega)
          have hD1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) (by omega)
          have hS1U64 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 →
              s1.readU64 p = (serializeTx c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
                sg ix pid).readU64 p := fun p hp hnw =>
            readU64_eq_of_inSpanNat hnw fun x hx => hS1Mem x (by
              unfold inSpanNat at hx
              omega)
          have hMktR64 : ∀ off : Nat, off + 8 ≤ 464 →
              s1.readU64 (dataPtr (accPtr ACC_MEM_LO
                (txAccSpecs c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg) 1) +
                UInt64.ofNat off) = byteArrayReadU64 (c.acctOrEmpty mkt.key).data off := fun off ho =>
            (hS1U64 _ (by
                rw [UInt64.toNat_add, hD1, UInt64.toNat_ofNat',
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                omega)
              (by
                rw [UInt64.toNat_add, hD1, UInt64.toNat_ofNat',
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                omega)).trans (by
              have h2 := serializeTx_slot_readU64 c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest)
                sg ix pid hB (j := 1) (by simp) hnd1 off (by
                  simp only [List.getElem_cons_succ, List.getElem_cons_zero, hMktSz]
                  omega)
              simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2
              exact h2)
          have hLiveOfND :
              ((byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.oiLong.toNat == 0 &&
                byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.oiShort.toNat == 0 &&
                byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.rawBasisLong.toNat == 0 &&
                byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.rawBasisShort.toNat == 0) = true ∨
               byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.premiumEwma.toNat = 0 ∨
               byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.premiumEwma.toNat = PREM_ZERO) →
              (decide (rp > 0) && lc) = true := by
            intro hND
            cases h0 : (decide (rp > 0) && lc)
            · rcases hND with hEmp | hP0 | hPZ
              · have hEmp1 : isEmp = true := by
                  dsimp only [isEmp, d1, a1]
                  rw [show MktOff.oiLong = UInt64.ofNat 208 from rfl, hMktR64 208 (by decide),
                    show MktOff.oiShort = UInt64.ofNat 216 from rfl, hMktR64 216 (by decide),
                    show MktOff.rawBasisLong = UInt64.ofNat 224 from rfl, hMktR64 224 (by decide),
                    show MktOff.rawBasisShort = UInt64.ofNat 232 from rfl, hMktR64 232 (by decide)]
                  exact hEmp
                simp only [h0, Bool.false_eq_true, ↓reduceIte, hEmp1, SolanaM.fail] at hNM
                cases hNM
              · cases hE : isEmp
                · simp only [h0, Bool.false_eq_true, ↓reduceIte, hE] at hNM
                  obtain ⟨pb, _, hLpb, hNM⟩ := step_bind hNM
                  cases hLpb
                  have hPbEq : s1.readU64 (d1 + MktOff.premiumEwma) = 0 :=
                    (hMktR64 352 (by decide)).trans hP0
                  rw [hPbEq] at hNM
                  simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, Pure.pure, SolanaM.pure] at hNM
                  cases hNM
                  exact False.elim (hReqND (by simp [h0, hE]) rfl)
                · simp only [h0, Bool.false_eq_true, ↓reduceIte, hE, SolanaM.fail] at hNM
                  cases hNM
              · cases hE : isEmp
                · simp only [h0, Bool.false_eq_true, ↓reduceIte, hE] at hNM
                  obtain ⟨pb, _, hLpb, hNM⟩ := step_bind hNM
                  cases hLpb
                  have hPbEq : s1.readU64 (d1 + MktOff.premiumEwma) = PREM_ZERO :=
                    (hMktR64 352 (by decide)).trans hPZ
                  rw [hPbEq] at hNM
                  simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte, Pure.pure, SolanaM.pure] at hNM
                  cases hNM
                  exact False.elim (hReqND (by simp [h0, hE]) rfl)
                · simp only [h0, Bool.false_eq_true, ↓reduceIte, hE, SolanaM.fail] at hNM
                  cases hNM
            · rfl
          have hMCEq : s1.readU64 (d0 + EwoOff.maxConfBps) =
              (readEwma (c.acctOrEmpty cfg.key).data).maxConfBps :=
            (hS1U64 _ (by
                rw [UInt64.toNat_add, hD0, show EwoOff.maxConfBps.toNat = 280 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
                omega)
              (by
                rw [UInt64.toNat_add, hD0, show EwoOff.maxConfBps.toNat = 280 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
                omega)).trans (by
              have h2 := serializeTx_slot_readU64 c
                (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix pid hB (j := 0)
                (by simp) hnd0 280 (by
                  simp only [List.getElem_cons_zero, hCfgSz]
                  decide)
              simp only [List.getElem_cons_zero] at h2
              simpa [readEwma, EwoOff.maxConfBps] using h2)
          rcases hLiveBad with hBadF | hBadFO | ⟨hND, hCust, hBadCF⟩ | ⟨hND, hPy, hBadPF⟩
          · exact hBadF hLF
          · exact hBadFO hLFO
          · have hLiveT := hLiveOfND hND
            have hPosRp : 0 < rp := of_decide_eq_true (Bool.and_eq_true_iff.mp hLiveT).1
            have hLcT : lc = true := (Bool.and_eq_true_iff.mp hLiveT).2
            obtain ⟨hFSz, hFM, hPubLe, hAgeLe, hPPos, hPMax, hRawEq, hConfEq⟩ := hCustPF hPosRp hCust
            rcases hBadCF with hBadSz | hBadMag | hFut | hStale | hPZero | hPOver | hWide
            · omega
            · exact hBadMag hFM
            · exact absurd (UInt64.lt_of_lt_of_le hFut hPubLe) (UInt64.lt_irrefl _)
            · exact absurd (UInt64.lt_of_lt_of_le hStale hAgeLe) (UInt64.lt_irrefl _)
            · exact absurd (hPZero ▸ hPPos) (UInt64.lt_irrefl _)
            · exact absurd (UInt64.lt_of_lt_of_le hPOver hPMax) (UInt64.lt_irrefl _)
            · simp only [hPosRp, ↓reduceIte] at hLC
              obtain ⟨maxC, sM, hM, hP⟩ := step_bind hLC
              cases hP
              have hMS := (LeanSVM.Math.mulDiv64_ok_iff ..).mp hM
              have hLeN := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hLcT)
              rw [hConfEq, hMS.2.1, hRawEq, hMCEq] at hLeN
              omega
          · have hLiveT := hLiveOfND hND
            have hPosRp : 0 < rp := of_decide_eq_true (Bool.and_eq_true_iff.mp hLiveT).1
            have hLcT : lc = true := (Bool.and_eq_true_iff.mp hLiveT).2
            obtain ⟨hSz, hDisc, hVl, hPrPos, hPrSign, hFresh, hScale⟩ := hPythPF hPosRp hPy
            rcases hBadPF with hBadSz | hBadDisc | hBadVl | ⟨hPin, hBadFid⟩ | hP0 | hNeg |
                hStale | ⟨pE6, cE6, hSc2, hWide⟩
            · omega
            · exact hBadDisc hDisc
            · exact hBadVl hVl
            · exact hBadFid (hPythFid hPy hPin)
            · exact absurd (hP0 ▸ hPrPos) (UInt64.lt_irrefl _)
            · exact hNeg hPrSign
            · exact hStale hFresh
            · obtain ⟨rfl, rfl⟩ := pythScaleOk_unique hScale hSc2
              simp only [hPosRp, ↓reduceIte] at hLC
              obtain ⟨maxC, sM, hM, hP⟩ := step_bind hLC
              cases hP
              have hMS := (LeanSVM.Math.mulDiv64_ok_iff ..).mp hM
              have hLeN := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hLcT)
              rw [hMS.2.1, hMCEq] at hLeN
              omega
  obtain ⟨e, t, hErr, hTr⟩ := hForCpi cpiH
  obtain ⟨eD, tD, hErrD, _⟩ := hForCpi defaultCpiHandler
  have hDef : Percolator.EwmaOracle.dispatch ACC_MEM_LO
      (serializeTx c (cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest) sg ix pid) = .err eD tD := by
    simpa [ewmaDispatchWith, serializeTx] using hErrD
  exact ⟨⟨e, t, hErr, hTr⟩, ewo_exec_err_accts hDef⟩

end Percolator.Oracles.Proofs
