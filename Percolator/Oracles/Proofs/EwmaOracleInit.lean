import Percolator.Oracles.Proofs.EwmaOracleInitHelper

/-!
# Percolator.Oracles.Proofs.EwmaOracleInit

Kernel-pure proofs of `EwmaOracle` Promises 1 and 2 (`handleInitEwmaOracle`).
-/
namespace Percolator.Oracles.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.SymExec LeanSVM.Math LeanSVM.AccountView
open Percolator Percolator.OracleAdapter Percolator.EwmaOracle Percolator.Oracles.Audit

private theorem ewo_init_sf_step
    {c : Chain} {pid : Pubkey} {cfg ewoPda percProg mkt liveFeed : TxAccMeta}
    {rest : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {s1 post : SvmState} {k : AccountView → SolanaM Unit}
    (hB : AgaveTxBounds c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix)
    (hnd0 : ((txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg)[0]'(by
      rw [txAccSpecs_length]
      simp)).isDup = false)
    (hnd4 : ((txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg)[4]'(by
      rw [txAccSpecs_length]
      simp)).isDup = false)
    (hCfgSz : (c.acctOrEmpty cfg.key).data.size = EwoOff.size.toNat)
    (hS1Mem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      s1.mem x = (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid).mem x)
    (hSF : (if UInt64.ofNat (txAccSpecs c
        (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg).length ≥ 6 then do
        let sf ← AccountView.nextCursor (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 4)
        SolanaM.require ((← rawLoadU8 sf) == ABI.nonDupMarker) PErr.aliasedAccounts
        let settleFeed ← pure sf
        k settleFeed
      else do
        let settleFeed ← pure (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 4)
        k settleFeed) s1 = .ok () post) :
    ∃ settleFeedP : AccountView,
      spansDisjoint (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 0)) EwoOff.size
        (keyPtr settleFeedP) 32 ∧
      spansDisjoint (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 0)) EwoOff.size
        (ownerPtr settleFeedP) 32 ∧
      (ACC_MEM_LO.toNat ≤ (keyPtr settleFeedP).toNat ∧ (keyPtr settleFeedP).toNat + 32 < 2 ^ 64) ∧
      (ACC_MEM_LO.toNat ≤ (ownerPtr settleFeedP).toNat ∧ (ownerPtr settleFeedP).toNat + 32 < 2 ^ 64) ∧
      readPubkey (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid)
        (keyPtr settleFeedP) = (match rest with | sf :: _ => sf.key | [] => liveFeed.key) ∧
      readPubkey (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid)
        (ownerPtr settleFeedP) =
        (c.acctOrEmpty (match rest with | sf :: _ => sf.key | [] => liveFeed.key)).owner ∧
      k settleFeedP s1 = .ok () post := by
  have hv := hB.valid_input pid
  have hSpLen : (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg).length =
      (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest).length := txAccSpecs_length c _ sg
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hI0 := serializeTx_slot_info c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
    sg ix pid hB (j := 0) (by simp) hnd0
  have hI4 := serializeTx_slot_info c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
    sg ix pid hB (j := 4) (by simp) hnd4
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hI0 hI4
  have hD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
    (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 0) (by omega)
  have hK4 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
    (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 4) (by omega)
  have hO4 := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
    (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 4) (by omega)
  have hS1U64 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 →
      s1.readU64 p = (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
        sg ix pid).readU64 p := fun p hp hnw =>
    readU64_eq_of_inSpanNat hnw fun x hx => hS1Mem x (by unfold inSpanNat at hx
                                                         omega)
  have hDisjSlot : ∀ (j : Nat) (hj : j < (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest).length)
      (hne : 0 ≠ j)
      (hndj : ((txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg)[j]'(hSpLen ▸ hj)).isDup = false)
      (off len : Nat) (hOff : off + len ≤ 88),
      spansDisjoint (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 0)) EwoOff.size
        (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) j + UInt64.ofNat off)
        (UInt64.ofNat len) := by
    intro j hj hne hndj off len hOff
    have hDj := serializeTx_nonDup_disj_slots c
      (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid hB (by simp) hj hne hnd0 hndj
    have hIj := serializeTx_slot_info c
      (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid hB hj hndj
    have hPjOff : (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) j +
        UInt64.ofNat off).toNat =
        (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) j).toNat + off := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hLenJ : (UInt64.ofNat len).toNat = len := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have h376 : EwoOff.size.toNat = 376 := rfl
    simp only [List.getElem_cons_zero] at hDj
    unfold spansDisjoint
    rw [hD0, hPjOff, hLenJ]
    rcases hDj with h1 | h2
    · left
      omega
    · right
      omega
  cases rest with
  | nil =>
    have hNotGe6 : ¬ (UInt64.ofNat (txAccSpecs c
        (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: []) sg).length ≥ 6) := by
      rw [hSpLen]
      simp only [List.length_cons, List.length_nil]
      decide
    simp only [hNotGe6, ↓reduceIte] at hSF
    obtain ⟨_, _, hP, hSF⟩ := step_bind hSF
    cases hP
    exact ⟨accPtr ACC_MEM_LO (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: []) sg) 4,
      hDisjSlot 4 (by simp) (by decide) hnd4 8 32 (by decide),
      hDisjSlot 4 (by simp) (by decide) hnd4 40 32 (by decide),
      ⟨by have := hI4.1
          rw [hK4]
          omega,
       by have := hI4.2.1
          rw [hK4]
          omega⟩,
      ⟨by have := hI4.1
          rw [hO4]
          omega,
       by have := hI4.2.1
          rw [hO4]
          omega⟩,
      hI4.2.2.2.1, hI4.2.2.2.2.1, hSF⟩
  | cons sf rest' =>
    have hGe6 : (UInt64.ofNat (txAccSpecs c
        (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: sf :: rest') sg).length ≥ 6) := by
      have hLen := hB.1
      change (6 : UInt64) ≤ UInt64.ofNat _
      rw [hSpLen, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by
          simp only [List.length_cons] at hLen ⊢
          omega)]
      simp only [List.length_cons]
      have h6 : (6 : UInt64).toNat = 6 := rfl
      omega
    simp only [hGe6, ↓reduceIte] at hSF
    obtain ⟨sfP, s3a, hNC, hSF⟩ := step_bind hSF
    obtain ⟨hS3a, h1eq⟩ := (nextCursor_ok_iff _ _ s1 s3a).mp hNC
    subst s3a
    have hSfPEq : sfP = accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: sf :: rest') sg) 5 := by
      have hNC0 : AccountView.nextCursor (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: sf :: rest') sg) 4)
          (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: sf :: rest') sg ix pid) =
          .ok (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: sf :: rest') sg) 5)
            (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: sf :: rest') sg ix pid) :=
        hv.nextCursor_at (k := 4) (by simp [hSpLen])
      have h0 := ((nextCursor_ok_iff _ _ _ _).mp hNC0).2
      have hP4 : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: sf :: rest') sg) 4).toNat :=
        by omega
      have h80 : (80 : UInt64).toNat = 80 := rfl
      have hP480 : (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: sf :: rest') sg) 4 + 80).toNat =
          (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: sf :: rest') sg) 4).toNat + 80 :=
        u64_add_toNat_noWrap (by omega)
      have hMem4 : s1.mem (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: sf :: rest') sg) 4) =
          (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: sf :: rest') sg ix pid).mem
            (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: sf :: rest') sg) 4) :=
        hS1Mem _ hP4
      have hU644 : s1.readU64 (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: sf :: rest') sg) 4 + 80) =
          (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: sf :: rest') sg ix pid).readU64
            (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: sf :: rest') sg) 4 + 80) :=
        hS1U64 _ (by omega) (by omega)
      have hU644' : s1.readU64 (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: sf :: rest') sg) 4 +
          ABI.accDataLenOffset) =
          (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: sf :: rest') sg ix pid).readU64
            (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: sf :: rest') sg) 4 +
              ABI.accDataLenOffset) := hU644
      rw [h1eq, h0]
      dsimp only [SvmState.readU8]
      simp only [hMem4, hU644']
      rfl
    subst hSfPEq
    obtain ⟨_, _, hRaw, hSF⟩ := step_bind hSF
    cases hRaw
    obtain ⟨_, _, hReq, hSF⟩ := step_bind hSF
    unfold SolanaM.require at hReq
    split at hReq
    · rename_i hMk5
      cases hReq
      obtain ⟨_, _, hP, hSF⟩ := step_bind hSF
      cases hP
      have hP5Acc : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: sf :: rest') sg) 5).toNat := by
        have h5 := hv.accPtr_toNat (k := 5) (by simp [hSpLen])
        omega
      have hMk5' : (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: sf :: rest') sg ix pid).mem
          (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: sf :: rest') sg) 5) =
          ABI.nonDupMarker := by
        rw [← hS1Mem _ hP5Acc]
        exact of_decide_eq_true hMk5
      have hnd5 : ((txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: sf :: rest') sg)[5]'(by
          simp [hSpLen])).isDup = false :=
        nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hMk5'
      have hI5 := serializeTx_slot_info c
        (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: sf :: rest') sg ix pid hB (j := 5) (by simp) hnd5
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hI5
      have hK5 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: sf :: rest') sg) 5) (by omega)
      have hO5 := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: sf :: rest') sg) 5) (by omega)
      exact ⟨accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: sf :: rest') sg) 5,
        hDisjSlot 5 (by simp) (by decide) hnd5 8 32 (by decide),
        hDisjSlot 5 (by simp) (by decide) hnd5 40 32 (by decide),
        ⟨by have := hI5.1
            rw [hK5]
            omega,
         by have := hI5.2.1
            rw [hK5]
            omega⟩,
        ⟨by have := hI5.1
            rw [hO5]
            omega,
         by have := hI5.2.1
            rw [hO5]
            omega⟩,
        hI5.2.2.2.1, hI5.2.2.2.2.1, hSF⟩
    · cases hReq

private theorem initEwma_ok_preconds
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {post : SvmState}
    (hB : AgaveTxBounds c ms sg ix)
    (hOk : handleInitEwmaOracle ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post) :
    ∃ cfg ewoPda percProg mkt liveFeed rest,
      ms = cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest ∧
      72 ≤ ix.size ∧
      cfg.key ∈ sg ∧ metaIsWritable ms cfg.key = true ∧
      (c.acctOrEmpty cfg.key).owner = pid ∧
      (c.acctOrEmpty cfg.key).data.size = EwoOff.size.toNat ∧
      (readEwma (c.acctOrEmpty cfg.key).data).magic = 0 ∧
      (c.acctOrEmpty percProg.key).executable = true ∧
      percProg.key ≠ pid ∧
      ewoPda.key ∉ sg ∧
      Sha256.hash ([0x65, 0x77, 0x6F] ++ pubkeyToBytes cfg.key ++ [byteArrayRead ix 1] ++
        pubkeyToBytes pid ++ pdaMarkerBytes) = pubkeyToBytes ewoPda.key ∧
      (c.acctOrEmpty mkt.key).owner = percProg.key ∧
      byteArrayReadU32 (c.acctOrEmpty mkt.key).data MktOff.magic.toNat = MAGIC_MARKET ∧
      byteArrayRead (c.acctOrEmpty mkt.key).data MktOff.status.toNat = STATUS_ACTIVE ∧
      byteArrayReadPubkey (c.acctOrEmpty mkt.key).data MktOff.oracleAuth.toNat = ewoPda.key ∧
      (byteArrayRead ix 2 = MODE_AFTER_HOURS ∨ byteArrayRead ix 2 = MODE_TERMINAL) ∧
      byteArrayRead ix 3 ≤ FEED_SWITCHBOARD ∧
      (Percolator.Oracles.Audit.byteArrayReadU16 ix 5).toUInt64 ≤ BPS_DEN ∧
      1 ≤ byteArrayReadU64 ix 8 ∧ byteArrayReadU64 ix 8 ≤ 9000 ∧
      byteArrayReadU64 ix 56 ≤ 9000 ∧
      1 ≤ byteArrayReadU64 ix 24 ∧ byteArrayReadU64 ix 24 ≤ MAX_MARK_HORIZON_SLOTS ∧
      let mData := (c.acctOrEmpty mkt.key).data
      let rawMaxMove := byteArrayReadU64 mData MktOff.maxMoveBps.toNat
      let tradeFeeBps := byteArrayReadU64 mData MktOff.tradeFeeBps.toNat
      let fCfg := byteArrayReadU64 mData MktOff.fundingCfg.toNat
      let maxFundBps := (fCfg >>> 32) &&& 0xFFFF
      let decaySlots := (fCfg >>> 48) &&& 0xFFFF
      let d0 := dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)
      let sfKey := match rest with | sf :: _ => sf.key | [] => liveFeed.key
      let pinLive : Bool := decide (104 ≤ ix.size) && (byteArrayReadPubkey ix 72 != Pubkey.zero)
      let pinSettle : Bool := decide (136 ≤ ix.size) && (byteArrayReadPubkey ix 104 != Pubkey.zero)
      evBudgetOkU64 rawMaxMove maxFundBps decaySlots tradeFeeBps (byteArrayReadU64 ix 24) = true ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat d0 (c.acctOrEmpty cfg.key).data.size x →
        post.mem x = (serializeTx c ms sg ix pid).mem x) ∧
      (post.readU32 (d0 + EwoOff.magic) = MAGIC_EWMA_ORACLE ∧
       post.readU8 (d0 + EwoOff.state) = STATE_LIVE ∧
       post.readU8 (d0 + EwoOff.pdaBump) = byteArrayRead ix 1 ∧
       post.readU8 (d0 + EwoOff.mode) = byteArrayRead ix 2 ∧
       post.readU8 (d0 + EwoOff.feedKind) = byteArrayRead ix 3 ∧
       post.readU8 (d0 + EwoOff.settleFeedKind) = byteArrayRead ix 4 ∧
       post.readU8 (d0 + EwoOff.flags) = ((if pinLive then FLAG_PIN_LIVE_FID else 0) |||
         (if pinSettle then FLAG_PIN_SETTLE_FID else 0)) ∧
       post.readU16 (d0 + EwoOff.ahBandBps) = Percolator.Oracles.Audit.byteArrayReadU16 ix 5) ∧
      (readPubkey post (d0 + EwoOff.percProg) = percProg.key ∧
       readPubkey post (d0 + EwoOff.market) = mkt.key ∧
       readPubkey post (d0 + EwoOff.liveFeed) = liveFeed.key ∧
       readPubkey post (d0 + EwoOff.liveFeedOwner) = (c.acctOrEmpty liveFeed.key).owner ∧
       readPubkey post (d0 + EwoOff.liveFeedId) =
         (if pinLive then byteArrayReadPubkey ix 72 else Pubkey.zero) ∧
       readPubkey post (d0 + EwoOff.settleFeed) = sfKey ∧
       readPubkey post (d0 + EwoOff.settleFeedOwner) = (c.acctOrEmpty sfKey).owner ∧
       readPubkey post (d0 + EwoOff.settleFeedId) =
         (if pinSettle then byteArrayReadPubkey ix 104 else Pubkey.zero)) ∧
      (post.readU64 (d0 + EwoOff.maxFeedAge) = byteArrayReadU64 ix 8 ∧
       post.readU64 (d0 + EwoOff.maxConfBps) = byteArrayReadU64 ix 16 ∧
       post.readU64 (d0 + EwoOff.markHorizonSlots) = byteArrayReadU64 ix 24 ∧
       post.readU64 (d0 + EwoOff.expirySlot) = byteArrayReadU64 ix 32 ∧
       post.readU64 (d0 + EwoOff.minSettlePrice) = byteArrayReadU64 ix 40 ∧
       post.readU64 (d0 + EwoOff.maxSettlePrice) = byteArrayReadU64 ix 48 ∧
       post.readU64 (d0 + EwoOff.settleMaxAge) = byteArrayReadU64 ix 56 ∧
       post.readU64 (d0 + EwoOff.settleMaxConfBps) = byteArrayReadU64 ix 64) ∧
      (post.readU64 (d0 + EwoOff.settledPrice) = 0 ∧
       post.readU64 (d0 + EwoOff.ewmaPrice) = byteArrayReadU64 mData MktOff.markPrice.toNat ∧
       post.readU64 (d0 + EwoOff.lastLivePrice) = byteArrayReadU64 mData MktOff.markPrice.toNat ∧
       post.readU64 (d0 + EwoOff.lastCrankSlot) = c.slot ∧
       post.readU64 (d0 + EwoOff.decaySlots) = decaySlots) := by
  have hv := hB.valid_input pid
  have hSpLen : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
  unfold handleInitEwmaOracle at hOk
  obtain ⟨⟨n, cfgP, ixS, progIdP⟩, hParse, hOk⟩ := step_parseIxOnly hOk
  rw [hv.parseIxOnly_valid] at hParse
  cases hParse
  svm_symexec hOk
  have hLenGe5 : 5 ≤ ms.length := length_ge_of_u64 hB (by decide) hreq
  have hIxLenNat : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hB.2.2
                                                  omega)]
  have hIxGe72 : 72 ≤ ix.size := by
    have hT := UInt64.le_iff_toNat_le.mp hreq_1
    rw [hIxLenNat] at hT
    exact hT
  rcases ms with _ | ⟨cfg, _ | ⟨ewoPda, _ | ⟨percProg, _ | ⟨mkt, _ | ⟨liveFeed, rest⟩⟩⟩⟩⟩
  · simp at hLenGe5
  · simp at hLenGe5
  · simp at hLenGe5
  · simp at hLenGe5
  · simp at hLenGe5
  rw [hv.nextCursor_at (k := 0) (by simp [hSpLen])] at hcursor
  cases hcursor
  rw [hv.nextCursor_at (k := 1) (by simp [hSpLen])] at hcursor_1
  cases hcursor_1
  rw [hv.nextCursor_at (k := 2) (by simp [hSpLen])] at hcursor_2
  cases hcursor_2
  rw [hv.nextCursor_at (k := 3) (by simp [hSpLen])] at hcursor_3
  cases hcursor_3
  have hnd0 : ((txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg)[0]'(by
      simp [hSpLen])).isDup = false :=
    nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hreq_2.1.1.1.1
  have hnd1 : ((txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg)[1]'(by
      simp [hSpLen])).isDup = false :=
    nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hreq_2.1.1.1.2
  have hnd2 : ((txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg)[2]'(by
      simp [hSpLen])).isDup = false :=
    nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hreq_2.1.1.2
  have hnd3 : ((txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg)[3]'(by
      simp [hSpLen])).isDup = false :=
    nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hreq_2.1.2
  have hnd4 : ((txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg)[4]'(by
      simp [hSpLen])).isDup = false :=
    nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hreq_2.2
  have hI0 := serializeTx_slot_info c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
    sg ix pid hB (j := 0) (by simp) hnd0
  have hI1 := serializeTx_slot_info c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
    sg ix pid hB (j := 1) (by simp) hnd1
  have hI2 := serializeTx_slot_info c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
    sg ix pid hB (j := 2) (by simp) hnd2
  have hI3 := serializeTx_slot_info c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
    sg ix pid hB (j := 3) (by simp) hnd3
  have hI4 := serializeTx_slot_info c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
    sg ix pid hB (j := 4) (by simp) hnd4
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hI0 hI1 hI2 hI3 hI4
  have hCfgSg : cfg.key ∈ sg := hI0.2.2.2.2.2.2.2.1.mp hreq_3
  have hCfgWrt : metaIsWritable (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
      cfg.key = true := hI0.2.2.2.2.2.2.2.2.1.mp hreq_4
  have hCfgOwn : (c.acctOrEmpty cfg.key).owner = pid := by
    rw [hI0.2.2.2.2.1, serializeTx_progId_eq c _ sg ix pid hB] at hreq_5
    exact hreq_5
  have hCfgSz : (c.acctOrEmpty cfg.key).data.size = EwoOff.size.toNat := by
    rw [hI0.2.2.2.2.2.2.1] at hreq_6
    have hT := congrArg UInt64.toNat hreq_6
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hI0.2.1
                                                  omega)] at hT
    exact hT
  have hCfgMag0 : (readEwma (c.acctOrEmpty cfg.key).data).magic = 0 := by
    have hR := serializeTx_slot_readU32 c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 0 (by
        simp only [List.getElem_cons_zero, hCfgSz]
        decide)
    simpa [readEwma, EwoOff.magic] using hR.symm.trans hreq_7
  have hPercExec : (c.acctOrEmpty percProg.key).executable = true := by
    have hSlot2 := hv.slotsValid 2 (by simp [hSpLen])
    unfold ValidAccSlot at hSlot2
    rw [hnd2] at hSlot2
    simp only [Bool.false_eq_true, ↓reduceIte] at hSlot2
    rcases hSlot2 with ⟨_, _, _, hEx3, _, _, _, _, _⟩
    have hF2 := (txAccSpecs_nonDup_fields c
      (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg (j := 2) (by simp) hnd2).2.2.2.2.2.1
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hF2
    change (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid).readU8
      (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 2 +
        ABI.accIsExecutableOffset) ≠ 0 at hreq_8
    rw [hEx3, hF2] at hreq_8
    cases hEx : (c.acctOrEmpty percProg.key).executable
    · simp [hEx] at hreq_8
    · rfl
  have hPercNePid : percProg.key ≠ pid := by
    rw [hI2.2.2.2.1, serializeTx_progId_eq c _ sg ix pid hB] at hreq_9
    exact hreq_9
  have hModeEq : (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
      sg ix pid).readU8 (afterAccsPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 2) =
      byteArrayRead ix 2 := ix_readU8 (pid := pid) hB (off := 2) (by omega)
  have hFkEq : (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
      sg ix pid).readU8 (afterAccsPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 3) =
      byteArrayRead ix 3 := ix_readU8 (pid := pid) hB (off := 3) (by omega)
  have hBandEq : (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
      sg ix pid).readU16 (afterAccsPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 5) =
      Percolator.Oracles.Audit.byteArrayReadU16 ix 5 := by
    have h0 := ix_readU8 (pid := pid) hB (off := 5) (by omega)
    have h1 := ix_readU8 (pid := pid) hB (off := 6) (by omega)
    have hAdd : afterAccsPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 5 + 1 =
        afterAccsPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 6 := by
      rw [UInt64.add_assoc]
      rfl
    dsimp only [SvmState.readU16, Percolator.Oracles.Audit.byteArrayReadU16]
    rw [hAdd]
    have h5 : (5 : UInt64) = UInt64.ofNat 5 := rfl
    have h6 : (6 : UInt64) = UInt64.ofNat 6 := rfl
    rw [h5, h6, h0, h1]
  have hAgeEq : (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
      sg ix pid).readU64 (afterAccsPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 8) =
      byteArrayReadU64 ix 8 := ix_readU64 (pid := pid) hB (off := 8) (by omega)
  have hHorEq : (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
      sg ix pid).readU64 (afterAccsPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 24) =
      byteArrayReadU64 ix 24 := ix_readU64 (pid := pid) hB (off := 24) (by omega)
  have hSAgeEq : (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
      sg ix pid).readU64 (afterAccsPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 56) =
      byteArrayReadU64 ix 56 := ix_readU64 (pid := pid) hB (off := 56) (by omega)
  have hAgeLe : byteArrayReadU64 ix 8 ≤ 9000 := hAgeEq ▸ hreq_10
  have hSAgeLe : byteArrayReadU64 ix 56 ≤ 9000 := hSAgeEq ▸ hreq_11
  have hBandLe : (Percolator.Oracles.Audit.byteArrayReadU16 ix 5).toUInt64 ≤ BPS_DEN :=
    hBandEq ▸ hreq_12
  -- Step over `verifyEwoPda`
  have hBumpEq : (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
      sg ix pid).readU8 (afterAccsPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 1) =
      byteArrayRead ix 1 := ix_readU8 (pid := pid) hB (off := 1) (by omega)
  have hSfkEq : (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
      sg ix pid).readU8 (afterAccsPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 4) =
      byteArrayRead ix 4 := ix_readU8 (pid := pid) hB (off := 4) (by omega)
  have hConfEq : (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
      sg ix pid).readU64 (afterAccsPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 16) =
      byteArrayReadU64 ix 16 := ix_readU64 (pid := pid) hB (off := 16) (by omega)
  have hExpEq : (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
      sg ix pid).readU64 (afterAccsPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 32) =
      byteArrayReadU64 ix 32 := ix_readU64 (pid := pid) hB (off := 32) (by omega)
  have hMinSEq : (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
      sg ix pid).readU64 (afterAccsPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 40) =
      byteArrayReadU64 ix 40 := ix_readU64 (pid := pid) hB (off := 40) (by omega)
  have hMaxSEq : (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
      sg ix pid).readU64 (afterAccsPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 48) =
      byteArrayReadU64 ix 48 := ix_readU64 (pid := pid) hB (off := 48) (by omega)
  have hSConfEq : (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
      sg ix pid).readU64 (afterAccsPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 64) =
      byteArrayReadU64 ix 64 := ix_readU64 (pid := pid) hB (off := 64) (by omega)
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hK0 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
    (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 0) (by omega)
  have hK1 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
    (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 1) (by omega)
  have hAfterNat : (afterAccsPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) :=
    hv.accPtr_toNat (Nat.le_refl _)
  have hPidNat : (afterAccsPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 +
      UInt64.ofNat ix.size).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + ix.size := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hB2 := hB.2.2
    rw [UInt64.toNat_add, UInt64.toNat_add, hAfterNat, h8, hIxLenNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  obtain ⟨_, s1, hPda, hOk⟩ := step_bind hOk
  obtain ⟨hPdaNotSgByte, hShaPdaRaw, hS1Sp, hS1Slot, hS1Mem⟩ :=
    verifyEwoPda_ok_facts rfl
      ⟨by have := hI0.1
          rw [hK0]
          omega,
       by have := hI0.2.1
          rw [hK0]
          omega⟩
      ⟨by rw [hPidNat]
          omega,
       by rw [hPidNat]
          have := hB.2.2
          omega⟩
      ⟨by have := hI1.1
          rw [hK1]
          omega,
       by have := hI1.2.1
          rw [hK1]
          omega⟩ hPda
  have hShaPda : Sha256.hash ([0x65, 0x77, 0x6F] ++ pubkeyToBytes cfg.key ++ [byteArrayRead ix 1] ++
      pubkeyToBytes pid ++ pdaMarkerBytes) = pubkeyToBytes ewoPda.key := by
    rw [hI0.2.2.2.1, hBumpEq, serializeTx_progId_eq c _ sg ix pid hB, hI1.2.2.2.1] at hShaPdaRaw
    exact hShaPdaRaw
  have hPdaNotSg : ewoPda.key ∉ sg := fun hMem =>
    (hI1.2.2.2.2.2.2.2.1.mpr hMem) hPdaNotSgByte
  have hS1U8 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat →
      s1.readU8 p = (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
        sg ix pid).readU8 p := fun p hp => hS1Mem p hp
  have hS1U32 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 4 ≤ 2 ^ 64 →
      s1.readU32 p = (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
        sg ix pid).readU32 p := fun p hp hnw =>
    readU32_eq_of_inSpanNat hnw fun x hx => hS1Mem x (by unfold inSpanNat at hx
                                                         omega)
  have hS1U64 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 →
      s1.readU64 p = (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
        sg ix pid).readU64 p := fun p hp hnw =>
    readU64_eq_of_inSpanNat hnw fun x hx => hS1Mem x (by unfold inSpanNat at hx
                                                         omega)
  have hS1Pk : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 →
      readPubkey s1 p = readPubkey (serializeTx c
        (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid) p := fun p hp hnw =>
    readPubkey_eq_of_inSpanNat hnw fun x hx => hS1Mem x (by unfold inSpanNat at hx
                                                            omega)
  have hD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
    (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 0) (by omega)
  have hK2 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
    (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 2) (by omega)
  have hK3 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
    (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 3) (by omega)
  have hO3 := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
    (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 3) (by omega)
  have hD3 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
    (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 3) (by omega)
  have hK4 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
    (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 4) (by omega)
  have hO4 := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
    (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 4) (by omega)
  -- Step through market + mode + budget checks on `s1`
  dsimp only at hOk
  svm_symexec hOk
  have hMktOwn : (c.acctOrEmpty mkt.key).owner = percProg.key := by
    have h1 := hS1Pk _ (by rw [hO3]
                           omega) (by rw [hO3]
                                      omega)
    have h2 := hS1Pk _ (by rw [hK2]
                           omega) (by rw [hK2]
                                      omega)
    rw [h1, h2, hI3.2.2.2.2.1, hI2.2.2.2.1] at hreq_13
    exact hreq_13
  have hMktSz : (c.acctOrEmpty mkt.key).data.size = MktOff.size.toNat := by
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hP80 : (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 3 +
        ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 3).toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    have h1 := hS1U64 (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 3 +
        ABI.accDataLenOffset) (by omega) (by omega)
    rw [h1, hI3.2.2.2.2.2.2.1] at hreq_14
    have hT := congrArg UInt64.toNat hreq_14
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hI3.2.1
                                                  omega)] at hT
    exact hT
  have hMktOff : ∀ (off : Nat), off + 32 ≤ MktOff.size.toNat →
      (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 3) +
        UInt64.ofNat off).toNat =
      (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 3).toNat +
        88 + off := by
    intro off hOff
    have h464 : MktOff.size.toNat = 464 := rfl
    rw [UInt64.toNat_add, hD3, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hMktMag : byteArrayReadU32 (c.acctOrEmpty mkt.key).data MktOff.magic.toNat =
      MAGIC_MARKET := by
    have h1 := hS1U32 _
      (by rw [hMktOff 0 (by decide)]
          omega)
      (by rw [hMktOff 0 (by decide)]
          omega)
    have h2 := serializeTx_slot_readU32 c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
      sg ix pid hB (j := 3) (by simp) hnd3 0 (by
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, hMktSz]
        decide)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2
    simpa [MktOff.magic] using (h1.trans h2).symm.trans hreq_15
  have hMktStat : byteArrayRead (c.acctOrEmpty mkt.key).data MktOff.status.toNat =
      STATUS_ACTIVE := by
    have h1 := hS1U8 _ (by rw [hMktOff 4 (by decide)]
                           omega)
    have h2 := serializeTx_slot_readU8 c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
      sg ix pid hB (j := 3) (by simp) hnd3 4 (by
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, hMktSz]
        decide)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2
    have hSt4 : MktOff.status.toNat = 4 := rfl
    rw [hSt4]
    exact (h1.trans h2).symm.trans hreq_16
  have hMktOa : byteArrayReadPubkey (c.acctOrEmpty mkt.key).data MktOff.oracleAuth.toNat =
      ewoPda.key := by
    have h464 : MktOff.size.toNat = 464 := rfl
    have hOaLt : MktOff.oracleAuth.toNat + 32 ≤ 464 := by decide
    have h1 := hS1Pk _
      (by rw [hMktOff MktOff.oracleAuth.toNat (by decide)]
          omega)
      (by rw [hMktOff MktOff.oracleAuth.toNat (by decide)]
          omega)
    have h2 := hS1Pk _ (by rw [hK1]
                           omega) (by rw [hK1]
                                      omega)
    have hR := serializeTx_slot_readPubkey c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
      sg ix pid hB (j := 3) (by simp) hnd3 MktOff.oracleAuth.toNat (by
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, hMktSz]
        decide)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hR
    rw [show MktOff.oracleAuth = UInt64.ofNat MktOff.oracleAuth.toNat from rfl,
      h1, h2, hR, hI1.2.2.2.1] at hreq_17
    exact hreq_17
  have hModeOk : byteArrayRead ix 2 = MODE_AFTER_HOURS ∨ byteArrayRead ix 2 = MODE_TERMINAL :=
    hModeEq ▸ hreq_18
  have hFkLe : byteArrayRead ix 3 ≤ FEED_SWITCHBOARD := hFkEq ▸ hreq_19
  have hAgeGe1 : 1 ≤ byteArrayReadU64 ix 8 := hAgeEq ▸ hreq_20.1.1.1
  have hHorGe1 : 1 ≤ byteArrayReadU64 ix 24 := hHorEq ▸ hreq_20.1.2
  have hHorLe : byteArrayReadU64 ix 24 ≤ MAX_MARK_HORIZON_SLOTS := hHorEq ▸ hreq_20.2
  -- Step past optional `if mode == MODE_TERMINAL` check (join-point in `do`, preserves `s1`)
  have hAfterTerm : (do
      let initMark ← loadU64 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 3)) MktOff.markPrice
      let rawMaxMove ← loadU64 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 3)) MktOff.maxMoveBps
      let tradeFeeBps ← loadU64 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 3)) MktOff.tradeFeeBps
      let fundingCfg ← loadU64 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 3)) MktOff.fundingCfg
      SolanaM.require (initMark >= BPS_DEN && initMark <= MAX_PRICE &&
                       rawMaxMove >= 2 && rawMaxMove <= BPS_DEN &&
                       tradeFeeBps <= BPS_DEN &&
                       fundingCfg != 0) PErr.invalidParams
      let maxFundBps := (fundingCfg >>> 32) &&& 0xFFFF
      let decaySlots := (fundingCfg >>> 48) &&& 0xFFFF
      SolanaM.require (tradeFeeBps > 0 && decaySlots >= 1 && maxFundBps <= MAX_FUND_8H_BPS)
        EErr.badFeeBudget
      SolanaM.require (evBudgetOkU64 rawMaxMove maxFundBps decaySlots tradeFeeBps
        ((serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid).readU64
          (afterAccsPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 24)))
        EErr.badFeeBudget
      let settleFeed ← if UInt64.ofNat (txAccSpecs c
            (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg).length >= 6 then do
          let sf ← AccountView.nextCursor (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 4)
          SolanaM.require ((← rawLoadU8 sf) == ABI.nonDupMarker) PErr.aliasedAccounts
          pure sf
        else pure (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 4)
      let (curSlot, _) ← getClockSlotAndTs
      let d := dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 0)
      CPI.zeroWords d 0 (EwoOff.size >>> 3)
      let mut flags : UInt8 := 0
      if UInt64.ofNat ix.size >= 104 then
        let f0 ← loadU64 (afterAccsPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8) 72
        let f1 ← loadU64 (afterAccsPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8) 80
        let f2 ← loadU64 (afterAccsPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8) 88
        let f3 ← loadU64 (afterAccsPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8) 96
        if (f0 ||| f1 ||| f2 ||| f3) != 0 then
          pubkeyCopy (d + EwoOff.liveFeedId) (afterAccsPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 72)
          flags := flags ||| FLAG_PIN_LIVE_FID
      if UInt64.ofNat ix.size >= 136 then
        let s0 ← loadU64 (afterAccsPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8) 104
        let s1 ← loadU64 (afterAccsPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8) 112
        let s2 ← loadU64 (afterAccsPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8) 120
        let s3 ← loadU64 (afterAccsPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8) 128
        if (s0 ||| s1 ||| s2 ||| s3) != 0 then
          pubkeyCopy (d + EwoOff.settleFeedId) (afterAccsPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 104)
          flags := flags ||| FLAG_PIN_SETTLE_FID
      storeU32 d EwoOff.magic MAGIC_EWMA_ORACLE
      storeU8  d EwoOff.state STATE_LIVE
      storeU8  d EwoOff.pdaBump
        ((serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid).readU8
          (afterAccsPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 1))
      storeU8  d EwoOff.feedKind
        ((serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid).readU8
          (afterAccsPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 3))
      storeU8  d EwoOff.settleFeedKind
        ((serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid).readU8
          (afterAccsPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 4))
      storeU8  d EwoOff.flags flags
      storeU8  d EwoOff.mode
        ((serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid).readU8
          (afterAccsPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 2))
      storeU16 d EwoOff.ahBandBps
        ((serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid).readU16
          (afterAccsPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 5))
      pubkeyCopy (d + EwoOff.percProg) (keyPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 2))
      pubkeyCopy (d + EwoOff.market) (keyPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 3))
      pubkeyCopy (d + EwoOff.liveFeed) (keyPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 4))
      pubkeyCopy (d + EwoOff.liveFeedOwner) (ownerPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 4))
      pubkeyCopy (d + EwoOff.settleFeed) (keyPtr settleFeed)
      pubkeyCopy (d + EwoOff.settleFeedOwner) (ownerPtr settleFeed)
      storeU64 d EwoOff.maxFeedAge
        ((serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid).readU64
          (afterAccsPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 8))
      storeU64 d EwoOff.maxConfBps
        ((serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid).readU64
          (afterAccsPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 16))
      storeU64 d EwoOff.markHorizonSlots
        ((serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid).readU64
          (afterAccsPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 24))
      storeU64 d EwoOff.expirySlot
        ((serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid).readU64
          (afterAccsPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 32))
      storeU64 d EwoOff.minSettlePrice
        ((serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid).readU64
          (afterAccsPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 40))
      storeU64 d EwoOff.maxSettlePrice
        ((serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid).readU64
          (afterAccsPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 48))
      storeU64 d EwoOff.settleMaxAge
        ((serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid).readU64
          (afterAccsPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 56))
      storeU64 d EwoOff.settleMaxConfBps
        ((serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid).readU64
          (afterAccsPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 64))
      storeU64 d EwoOff.ewmaPrice initMark
      storeU64 d EwoOff.settledPrice 0
      storeU64 d EwoOff.lastCrankSlot curSlot
      storeU64 d EwoOff.decaySlots decaySlots
      storeU64 d EwoOff.lastLivePrice initMark) s1 = .ok () post := by
    by_cases hIsTerm : ((serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
        sg ix pid).readU8 (afterAccsPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 2) ==
        MODE_TERMINAL) = true
    · simp only [hIsTerm, ↓reduceIte] at hOk
      obtain ⟨_, _, hr1, hOk⟩ := step_bind hOk
      unfold SolanaM.require at hr1
      split at hr1
      · cases hr1
        obtain ⟨_, _, hr2, hOk⟩ := step_bind hOk
        unfold SolanaM.require at hr2
        split at hr2
        · cases hr2
          exact hOk
        · cases hr2
      · cases hr1
    · simp only [hIsTerm, Bool.false_eq_true, ↓reduceIte] at hOk
      exact hOk
  clear hOk
  svm_symexec hAfterTerm
  have hMktRead64 : ∀ (off : Nat), off + 32 ≤ MktOff.size.toNat →
      s1.readU64 (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 3) +
        UInt64.ofNat off) =
      byteArrayReadU64 (c.acctOrEmpty mkt.key).data off := by
    intro off hOff
    have h1 := hS1U64 _
      (by rw [hMktOff off hOff]
          omega)
      (by rw [hMktOff off hOff]
          omega)
    have h2 := serializeTx_slot_readU64 c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
      sg ix pid hB (j := 3) (by simp) hnd3 off (by
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, hMktSz]
        have h464 : MktOff.size.toNat = 464 := rfl
        omega)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2
    exact h1.trans h2
  have hMarkEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 3) +
      MktOff.markPrice) =
      byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat :=
    hMktRead64 MktOff.markPrice.toNat (by decide)
  have hMoveEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 3) +
      MktOff.maxMoveBps) =
      byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.maxMoveBps.toNat :=
    hMktRead64 MktOff.maxMoveBps.toNat (by decide)
  have hFeeEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 3) +
      MktOff.tradeFeeBps) =
      byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.tradeFeeBps.toNat :=
    hMktRead64 MktOff.tradeFeeBps.toNat (by decide)
  have hFCfgEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 3) +
      MktOff.fundingCfg) =
      byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.fundingCfg.toNat :=
    hMktRead64 MktOff.fundingCfg.toNat (by decide)
  have hBudgetOk : evBudgetOkU64
      (byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.maxMoveBps.toNat)
      ((byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.fundingCfg.toNat >>> 32) &&& 0xFFFF)
      ((byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.fundingCfg.toNat >>> 48) &&& 0xFFFF)
      (byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.tradeFeeBps.toNat)
      (byteArrayReadU64 ix 24) = true := by
    rw [hMoveEq, hFCfgEq, hFeeEq, hHorEq] at hreq_23
    exact hreq_23
  have hDisjSlot : ∀ (j : Nat) (hj : j < (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest).length)
      (hne : 0 ≠ j)
      (hndj : ((txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg)[j]'(hSpLen ▸ hj)).isDup = false)
      (off len : Nat) (hOff : off + len ≤ 88),
      spansDisjoint (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 0)) EwoOff.size
        (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) j + UInt64.ofNat off)
        (UInt64.ofNat len) := by
    intro j hj hne hndj off len hOff
    have hDj := serializeTx_nonDup_disj_slots c
      (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid hB (by simp) hj hne hnd0 hndj
    have hIj := serializeTx_slot_info c
      (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid hB hj hndj
    have hPjOff : (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) j +
        UInt64.ofNat off).toNat =
        (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) j).toNat + off := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hLenJ : (UInt64.ofNat len).toNat = len := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have h376 : EwoOff.size.toNat = 376 := rfl
    simp only [List.getElem_cons_zero] at hDj
    unfold spansDisjoint
    rw [hD0, hPjOff, hLenJ]
    rcases hDj with h1 | h2
    · left
      omega
    · right
      omega
  -- Step past optional `settleFeed` cursor lookup (state-preserving on `s1`)
  obtain ⟨settleFeedP, hDisjSFK, hDisjSFO, hSFKAcc, hSFOAcc, hSFKey, hSFOwn, hOk⟩ :=
    ewo_init_sf_step hB hnd0 hnd4 hCfgSz hS1Mem hAfterTerm
  -- Step past `getClockSlotAndTs` on `s1`
  obtain ⟨⟨curSlot, curTs⟩, s4, hClk, hOk⟩ := step_bind hOk
  obtain ⟨hSlEq, hS4Sp, hS4Mem⟩ := getClockSlotAndTs_ok_of_stack hS1Sp hClk
  have hCurSlotEq : curSlot = c.slot := hSlEq.trans hS1Slot
  have hS4Mem0 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      s4.mem x = (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
        sg ix pid).mem x := fun x hx => (hS4Mem x hx).trans (hS1Mem x hx)
  have hS4Pk : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 →
      readPubkey s4 p = readPubkey (serializeTx c
        (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid) p := fun p hp hnw =>
    readPubkey_eq_of_inSpanNat hnw fun x hx => hS4Mem0 x (by unfold inSpanNat at hx
                                                             omega)
  have hValidD : SpanValid (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 0)) EwoOff.size := by
    have hStLt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have h376 : EwoOff.size.toNat = 376 := rfl
    exact ⟨by omega, by omega⟩
  have hIxBase : (afterAccsPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8).toNat =
      ACC_MEM_LO.toNat + 8 +
        totalAccsBytes (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 := by
    have hNo := hB.2.2
    have hAfter : (afterAccsPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg)).toNat =
        ACC_MEM_LO.toNat + 8 +
          totalAccsBytes (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) := by
      have h1 := hv.accPtr_toNat (k := (txAccSpecs c
        (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg).length) (Nat.le_refl _)
      have hGen : ∀ (l : List SerializedAccSpec), accOffsetNat l l.length = totalAccsBytes l := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs ih =>
          change x.stride.toNat + accOffsetNat xs xs.length = x.stride.toNat + totalAccsBytes xs
          rw [ih]
      simpa [afterAccsPtr, hGen] using h1
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [UInt64.toNat_add, hAfter, h8, Nat.mod_eq_of_lt (by omega)]
  have hD0LeIx : (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 0)).toNat +
      EwoOff.size.toNat ≤
      (afterAccsPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8).toNat := by
    have hMono : ∀ (l : List SerializedAccSpec) (i : Nat), i ≤ l.length →
        accOffsetNat l i ≤ totalAccsBytes l := by
      intro l
      induction l with
      | nil =>
        intro i hi
        have h0 : i = 0 := Nat.le_zero.mp hi
        subst h0
        exact Nat.le_refl 0
      | cons x xs ih =>
        intro i hi
        cases i with
        | zero => exact Nat.zero_le _
        | succ k =>
          change x.stride.toNat + accOffsetNat xs k ≤ x.stride.toNat + totalAccsBytes xs
          have hk : k ≤ xs.length := Nat.le_of_succ_le_succ hi
          exact Nat.add_le_add_left (ih k hk) _
    have h1Le : 1 ≤ (txAccSpecs c
        (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg).length := by
      rw [hSpLen]
      simp
    have hA1 := hv.accPtr_toNat (k := 1) h1Le
    have hLe := hMono _ 1 h1Le
    have hDj01 := serializeTx_nonDup_disj_slots c
      (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid hB
      (by simp) (by simp) (by decide) hnd0 hnd1
    simp only [List.getElem_cons_zero] at hDj01
    have hA0 := hv.accPtr_toNat (k := 0) (by simp [hSpLen])
    have hOff0 : accOffsetNat (txAccSpecs c
        (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 0 = 0 := rfl
    have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have h376 : EwoOff.size.toNat = 376 := rfl
    rcases hDj01 with hL | hR
    · omega
    · omega
  have hIxOffInfo : ∀ (off : Nat), off + 32 ≤ ix.size →
      spansDisjoint (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 0)) EwoOff.size
        (afterAccsPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 +
          UInt64.ofNat off) 32 ∧
      ACC_MEM_LO.toNat ≤ (afterAccsPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 +
        UInt64.ofNat off).toNat ∧
      (afterAccsPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 +
        UInt64.ofNat off).toNat + 32 < 2 ^ 64 := by
    intro off hFit
    have hNo := hB.2.2
    have hPtr : (afterAccsPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 +
        UInt64.ofNat off).toNat =
        (afterAccsPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8).toNat + off := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact ⟨Or.inl (by rw [hPtr]
                      omega), by omega, by omega⟩
  dsimp only at hOk
  obtain ⟨hFr, hHdr, hPks, hCfg64, hSt64⟩ :=
    initEwma_writes_and_post
      (ix := ⟨afterAccsPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8,
        UInt64.ofNat ix.size⟩)
      hS4Sp (by omega) hValidD
      (hDisjSlot 2 (by simp) (by decide) hnd2 8 32 (by decide))
      (hDisjSlot 3 (by simp) (by decide) hnd3 8 32 (by decide))
      (hDisjSlot 4 (by simp) (by decide) hnd4 8 32 (by decide))
      (hDisjSlot 4 (by simp) (by decide) hnd4 40 32 (by decide))
      hDisjSFK hDisjSFO
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ hSFKAcc hSFOAcc
      (fun h104 => hIxOffInfo 72 (by rw [hIxLenNat] at h104
                                     omega))
      (fun h136 => hIxOffInfo 104 (by rw [hIxLenNat] at h136
                                      omega))
      hOk
  have hPinLiveEq : (decide (104 ≤ (UInt64.ofNat ix.size).toNat) &&
      (readPubkey s4 (afterAccsPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 72) !=
        Pubkey.zero)) =
      (decide (104 ≤ ix.size) && (byteArrayReadPubkey ix 72 != Pubkey.zero)) := by
    rw [hIxLenNat]
    by_cases h104 : 104 ≤ ix.size
    · have hInfo := hIxOffInfo 72 (by omega)
      have hPk : readPubkey s4 (afterAccsPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 72) =
          byteArrayReadPubkey ix 72 :=
        (hS4Pk _ hInfo.2.1 (Nat.le_of_lt hInfo.2.2)).trans (ix_readPubkey hB (off := 72) (by omega))
      simp [h104, hPk]
    · simp [h104]
  have hPinSettleEq : (decide (136 ≤ (UInt64.ofNat ix.size).toNat) &&
      (readPubkey s4 (afterAccsPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 104) !=
        Pubkey.zero)) =
      (decide (136 ≤ ix.size) && (byteArrayReadPubkey ix 104 != Pubkey.zero)) := by
    rw [hIxLenNat]
    by_cases h136 : 136 ≤ ix.size
    · have hInfo := hIxOffInfo 104 (by omega)
      have hPk : readPubkey s4 (afterAccsPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 104) =
          byteArrayReadPubkey ix 104 :=
        (hS4Pk _ hInfo.2.1 (Nat.le_of_lt hInfo.2.2)).trans (ix_readPubkey hB (off := 104) (by omega))
      simp [h136, hPk]
    · simp [h136]
  have hLiveFidPost : readPubkey post (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 0) +
      EwoOff.liveFeedId) =
      (if (decide (104 ≤ ix.size) && (byteArrayReadPubkey ix 72 != Pubkey.zero)) = true
       then byteArrayReadPubkey ix 72 else Pubkey.zero) := by
    rw [hPks.2.2.2.2.1, hPinLiveEq]
    by_cases h104 : 104 ≤ ix.size
    · have hInfo := hIxOffInfo 72 (by omega)
      have hPk : readPubkey s4 (afterAccsPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 72) =
          byteArrayReadPubkey ix 72 :=
        (hS4Pk _ hInfo.2.1 (Nat.le_of_lt hInfo.2.2)).trans (ix_readPubkey hB (off := 72) (by omega))
      simp [h104, hPk]
    · simp [h104]
  have hSettleFidPost : readPubkey post (dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 0) +
      EwoOff.settleFeedId) =
      (if (decide (136 ≤ ix.size) && (byteArrayReadPubkey ix 104 != Pubkey.zero)) = true
       then byteArrayReadPubkey ix 104 else Pubkey.zero) := by
    rw [hPks.2.2.2.2.2.2.2, hPinSettleEq]
    by_cases h136 : 136 ≤ ix.size
    · have hInfo := hIxOffInfo 104 (by omega)
      have hPk : readPubkey s4 (afterAccsPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) + 8 + 104) =
          byteArrayReadPubkey ix 104 :=
        (hS4Pk _ hInfo.2.1 (Nat.le_of_lt hInfo.2.2)).trans (ix_readPubkey hB (off := 104) (by omega))
      simp [h136, hPk]
    · simp [h136]
  rw [hBumpEq, hModeEq, hFkEq, hSfkEq, hPinLiveEq, hPinSettleEq, hBandEq] at hHdr
  rw [hS4Pk _ (by omega) (by omega), hI2.2.2.2.1,
    hS4Pk _ (by omega) (by omega), hI3.2.2.2.1,
    hS4Pk _ (by omega) (by omega), hI4.2.2.2.1,
    hS4Pk _ (by omega) (by omega), hI4.2.2.2.2.1,
    hS4Pk _ hSFKAcc.1 (Nat.le_of_lt hSFKAcc.2), hSFKey,
    hS4Pk _ hSFOAcc.1 (Nat.le_of_lt hSFOAcc.2), hSFOwn] at hPks
  rw [hAgeEq, hConfEq, hHorEq, hExpEq, hMinSEq, hMaxSEq, hSAgeEq, hSConfEq] at hCfg64
  rw [hMarkEq, hCurSlotEq, hFCfgEq] at hSt64
  have hFr0 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (dataPtr (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 0))
        (c.acctOrEmpty cfg.key).data.size x →
      post.mem x = (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
        sg ix pid).mem x := fun x hAcc hx =>
    (hFr x hAcc (by rw [← hCfgSz]
                    exact hx)).trans (hS4Mem0 x hAcc)
  exact ⟨cfg, ewoPda, percProg, mkt, liveFeed, rest, rfl, hIxGe72, hCfgSg, hCfgWrt, hCfgOwn,
    hCfgSz, hCfgMag0, hPercExec, hPercNePid, hPdaNotSg, hShaPda, hMktOwn, hMktMag, hMktStat, hMktOa,
    hModeOk, hFkLe, hBandLe, hAgeGe1, hAgeLe, hSAgeLe, hHorGe1, hHorLe, hBudgetOk,
    hFr0, hHdr,
    ⟨hPks.1, hPks.2.1, hPks.2.2.1, hPks.2.2.2.1, hLiveFidPost,
      by cases rest
         · exact hPks.2.2.2.2.2.1
         · exact hPks.2.2.2.2.2.1,
      by cases rest
         · exact hPks.2.2.2.2.2.2.1
         · exact hPks.2.2.2.2.2.2.1,
      hSettleFidPost⟩,
    hCfg64, hSt64⟩

/-- **Promise 1 (`EwmaInitAuthAndBudget`).** -/
theorem ewmaInitAuthAndBudget_proved : EwmaInitAuthAndBudget := by
  intro c pid ms sg ix hB hLive hPos hOp0 hOk
  obtain ⟨post, hDisp⟩ := succeeded_ok hOk
  have hD := ewo_dispatch_with_eq_op (pid := pid) (cpiH := defaultCpiHandler) hB hPos
  simp only [hOp0, beq_self_eq_true, ↓reduceIte] at hD
  have hInit : handleInitEwmaOracle ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post := by
    have hD' : Percolator.EwmaOracle.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
        handleInitEwmaOracle ACC_MEM_LO (serializeTx c ms sg ix pid) := by
      simpa [serializeTx] using hD
    rw [← hD']
    exact hDisp
  obtain ⟨cfg, ewoPda, percProg, mkt, liveFeed, rest, rfl, hIx72, hSg, hWrt, hOwn, hSz, hMag0,
    hExec, hNePid, hNotSg, hShaPda, hMktOwn, hMktMag, hMktStat, hMktOa, hModeOk, hFkLe, hBandLe,
    hAge1, hAgeLe, hSAgeLe, hHor1, hHorLe, hBud, hFrame, hHdr, hPks, hCfg64, hSt64⟩ :=
    initEwma_ok_preconds hB hInit
  have hSpLen : (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg).length =
      (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest).length := txAccSpecs_length c _ sg
  have hnd0 : ((txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg)[0]'(by
      simp [hSpLen])).isDup = false := rfl
  have hI0 := serializeTx_slot_info c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
    sg ix pid hB (j := 0) (by simp) hnd0
  simp only [List.getElem_cons_zero] at hI0
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h376 : EwoOff.size.toNat = 376 := rfl
  obtain ⟨cfg0, hCfgSome⟩ := some_of_size_pos (n := (c.acctOrEmpty cfg.key).data.size)
    (by omega) rfl
  have hOrCfg : c.acctOrEmpty cfg.key = cfg0 := by simp [Chain.acctOrEmpty, hCfgSome]
  have hD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
    (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 0) (by omega)
  have hHeaderUnch : ∀ (off len : Nat), off + len ≤ 88 →
      ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 0 +
        UInt64.ofNat off) len x →
      post.mem x = (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
        sg ix pid).mem x := by
    intro off len hOff x hx
    have hPOff : (accPtr ACC_MEM_LO
        (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 0 +
        UInt64.ofNat off).toNat =
        (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 0).toNat + off := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    unfold inSpanNat at hx
    apply hFrame x (by omega)
    intro hIn
    unfold inSpanNat at hIn
    omega
  have hLamNz : post.readU64 (accPtr ACC_MEM_LO
      (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 0 +
      ABI.accLamportsOffset) ≠ 0 := by
    rw [commitTx_slot_lamports_of_mem_agree c
      (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid post hB (j := 0) (by simp)
      hnd0 (fun x hlo hhi => hFrame x (by
        have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
        have hP72 : (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 0 +
            ABI.accLamportsOffset).toNat =
            (accPtr ACC_MEM_LO
              (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 0).toNat + 72 :=
          u64_add_toNat_noWrap (by omega)
        omega) (fun hIn => by
        unfold inSpanNat at hIn
        omega))]
    simp only [List.getElem_cons_zero, hOrCfg]
    exact hLive cfg.key hWrt cfg0 hCfgSome
  obtain ⟨a', hCommitCfg, _, _, _, hRB8, hRB16, hRB32, hRB64, hRBPk⟩ :=
    commitTx_writable_slot_read c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
      sg ix pid post cfg.key cfg0 hB hCfgSome 0 (by simp) rfl hnd0 hWrt hLamNz
      (hHeaderUnch 40 32 (by decide)) (hHeaderUnch 80 8 (by decide))
  have hRunEq : runEwma c pid (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix =
      commitTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg post := by
    simp [runEwma, executeChainTxn, hDisp]
  have hOtherPres : ∀ k, k ≠ cfg.key →
      (runEwma c pid (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix).accts k =
        c.accts k := by
    intro k hNe
    rw [hRunEq]
    have hDisjK : ∀ (j : Nat) (hj : j < (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest).length),
        ((cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)[j]'hj).key = k →
        ((txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg)[j]'(hSpLen ▸ hj)).isDup =
          false →
        ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) j + 40)
          (48 + (c.acctOrEmpty k).data.size) x →
        post.mem x = (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
          sg ix pid).mem x := by
      intro j hj hkj hndj x hx
      have hjNe0 : 0 ≠ j := by
        intro h0
        subst h0
        exact hNe hkj.symm
      have hIj := serializeTx_slot_info c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest)
        sg ix pid hB hj hndj
      have h40 : (40 : UInt64).toNat = 40 := rfl
      have hP40 : (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) j + 40).toNat =
          (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) j).toNat + 40 :=
        u64_add_toNat_noWrap (by omega)
      unfold inSpanNat at hx
      apply hFrame x (by omega)
      intro hIn0
      have hDj := serializeTx_nonDup_disj_slots c
        (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid hB (by simp) hj hjNe0 hnd0 hndj
      simp only [List.getElem_cons_zero] at hDj
      rw [hkj] at hDj
      unfold inSpanNat at hIn0
      rcases hDj with h1 | h2
      · omega
      · omega
    cases hCk : c.accts k with
    | some ak =>
      have hOrK : c.acctOrEmpty k = ak := by simp [Chain.acctOrEmpty, hCk]
      exact commitTx_acct_unchanged_of_mem_agree c
        (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid post k ak hB hCk
        (fun hW => hLive k hW ak hCk)
        (fun j hj hkj hndj x hx => hDisjK j hj hkj hndj x (by rw [hOrK]
                                                              exact hx))
    | none =>
      by_cases hWk : metaIsWritable (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) k = true
      · obtain ⟨j, hj, hkj, hndj, _⟩ := commitTx_writable_slot c
          (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg post hWk
        have hLam0 : post.readU64 (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) j +
            ABI.accLamportsOffset) = 0 := by
          rw [commitTx_slot_lamports_of_mem_agree c
            (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid post hB hj hndj
            (fun x hlo hhi => hDisjK j hj hkj hndj x (by
              have hIj := serializeTx_slot_info c
                (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid hB hj hndj
              have h40 : (40 : UInt64).toNat = 40 := rfl
              have hP40 : (accPtr ACC_MEM_LO
                  (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) j +
                  40).toNat =
                  (accPtr ACC_MEM_LO
                    (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) j).toNat +
                    40 := u64_add_toNat_noWrap (by omega)
              unfold inSpanNat
              omega))]
          simp [hkj, Chain.acctOrEmpty, hCk]
        exact commitTx_slot_reaped c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg post
          hWk hj hkj hndj hLam0
      · rw [commitTx_readOnly_eq c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg post
          (Bool.eq_false_iff.mpr hWk), hCk]
  have hCfg0Sz : cfg0.data.size = 376 := by
    rw [← hOrCfg]
    omega
  refine ⟨cfg, ewoPda, percProg, mkt, liveFeed, rest, a', rfl, hIx72, hSg, hWrt, hOwn, hSz, hMag0,
    hExec, hNePid, hNotSg, hShaPda, hMktOwn, hMktMag, hMktStat, hMktOa, hModeOk, hFkLe, hBandLe,
    hAge1, hAgeLe, hSAgeLe, hHor1, hHorLe, hBud,
    by rw [hRunEq]
       exact hCommitCfg,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hOtherPres⟩
  · simpa [readEwma, EwoOff.magic] using (hRB32 0 (by omega)).trans hHdr.1
  · simpa [readEwma, EwoOff.state] using (hRB8 4 (by omega)).trans hHdr.2.1
  · simpa [readEwma, EwoOff.pdaBump] using (hRB8 5 (by omega)).trans hHdr.2.2.1
  · simpa [readEwma, EwoOff.mode] using (hRB8 9 (by omega)).trans hHdr.2.2.2.1
  · simpa [readEwma, EwoOff.feedKind] using (hRB8 6 (by omega)).trans hHdr.2.2.2.2.1
  · simpa [readEwma, EwoOff.settleFeedKind] using (hRB8 7 (by omega)).trans hHdr.2.2.2.2.2.1
  · simpa [readEwma, EwoOff.flags] using (hRB8 8 (by omega)).trans hHdr.2.2.2.2.2.2.1
  · have h10 : Percolator.Oracles.Audit.byteArrayReadU16 a'.data 10 =
        post.readU16 (dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 0) + 10) := by
      have h0 := hRB8 10 (by omega)
      have h1 := hRB8 11 (by omega)
      have hA1 : dataPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 0) + 10 + 1 =
          dataPtr (accPtr ACC_MEM_LO
            (txAccSpecs c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg) 0) + 11 := by
        rw [UInt64.add_assoc]
        rfl
      dsimp only [Percolator.Oracles.Audit.byteArrayReadU16, SvmState.readU16]
      rw [hA1]
      have h10' : (10 : UInt64) = UInt64.ofNat 10 := rfl
      have h11' : (11 : UInt64) = UInt64.ofNat 11 := rfl
      rw [h10', h11', h0, h1]
    simpa [readEwma, EwoOff.ahBandBps] using h10.trans hHdr.2.2.2.2.2.2.2
  · simpa [readEwma, EwoOff.percProg] using (hRBPk 16 (by omega)).trans hPks.1
  · simpa [readEwma, EwoOff.market] using (hRBPk 48 (by omega)).trans hPks.2.1
  · simpa [readEwma, EwoOff.liveFeed] using (hRBPk 80 (by omega)).trans hPks.2.2.1
  · simpa [readEwma, EwoOff.liveFeedOwner] using (hRBPk 112 (by omega)).trans hPks.2.2.2.1
  · simpa [readEwma, EwoOff.liveFeedId] using (hRBPk 144 (by omega)).trans hPks.2.2.2.2.1
  · have hEq := (hRBPk 176 (by omega)).trans hPks.2.2.2.2.2.1
    cases rest
    · simpa [readEwma, EwoOff.settleFeed] using hEq
    · simpa [readEwma, EwoOff.settleFeed] using hEq
  · have hEq := (hRBPk 208 (by omega)).trans hPks.2.2.2.2.2.2.1
    cases rest
    · simpa [readEwma, EwoOff.settleFeedOwner] using hEq
    · simpa [readEwma, EwoOff.settleFeedOwner] using hEq
  · simpa [readEwma, EwoOff.settleFeedId] using (hRBPk 240 (by omega)).trans hPks.2.2.2.2.2.2.2
  · simpa [readEwma, EwoOff.maxFeedAge] using (hRB64 272 (by omega)).trans hCfg64.1
  · simpa [readEwma, EwoOff.maxConfBps] using (hRB64 280 (by omega)).trans hCfg64.2.1
  · simpa [readEwma, EwoOff.markHorizonSlots] using (hRB64 288 (by omega)).trans hCfg64.2.2.1
  · simpa [readEwma, EwoOff.expirySlot] using (hRB64 296 (by omega)).trans hCfg64.2.2.2.1
  · simpa [readEwma, EwoOff.minSettlePrice] using (hRB64 304 (by omega)).trans hCfg64.2.2.2.2.1
  · simpa [readEwma, EwoOff.maxSettlePrice] using (hRB64 312 (by omega)).trans hCfg64.2.2.2.2.2.1
  · simpa [readEwma, EwoOff.settleMaxAge] using (hRB64 320 (by omega)).trans hCfg64.2.2.2.2.2.2.1
  · simpa [readEwma, EwoOff.settleMaxConfBps] using (hRB64 328 (by omega)).trans hCfg64.2.2.2.2.2.2.2
  · simpa [readEwma, EwoOff.settledPrice] using (hRB64 344 (by omega)).trans hSt64.1
  · simpa [readEwma, EwoOff.ewmaPrice] using (hRB64 336 (by omega)).trans hSt64.2.1
  · simpa [readEwma, EwoOff.lastLivePrice] using (hRB64 368 (by omega)).trans hSt64.2.2.1
  · simpa [readEwma, EwoOff.lastCrankSlot] using (hRB64 352 (by omega)).trans hSt64.2.2.2.1
  · simpa [readEwma, EwoOff.decaySlots] using (hRB64 360 (by omega)).trans hSt64.2.2.2.2

/-- **Promise 2 (`EwmaInitRejectsBadAuthOrBudget`).** -/
theorem ewmaInitRejectsBadAuthOrBudget_proved : EwmaInitRejectsBadAuthOrBudget := by
  dsimp only [EwmaInitRejectsBadAuthOrBudget]
  intro c pid cfg ewoPda percProg mkt liveFeed rest sg ix hB hIx72 hOp0 hBad
  cases hStep : Percolator.EwmaOracle.dispatch ACC_MEM_LO
      (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid) with
  | err e t => exact ewo_exec_err_accts hStep
  | ok _ post =>
    exfalso
    have hD := ewo_dispatch_with_eq_op (pid := pid) (cpiH := defaultCpiHandler) hB (by omega)
    simp only [hOp0, beq_self_eq_true, ↓reduceIte] at hD
    have hInit : handleInitEwmaOracle ACC_MEM_LO
        (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid) =
        .ok () post := by
      have hD' : Percolator.EwmaOracle.dispatch ACC_MEM_LO
          (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid) =
          handleInitEwmaOracle ACC_MEM_LO
            (serializeTx c (cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest) sg ix pid) := by
        simpa [serializeTx] using hD
      rw [← hD']
      exact hStep
    obtain ⟨cfg', _, _, mkt', _, _, hMs, _, hSg, _, _, _, hMag0, _, _, _, _, _, _, _, _,
      hModeOk, _, _, _, hAgeLe, _, _, _, hBud, _⟩ := initEwma_ok_preconds hB hInit
    simp only [List.cons.injEq] at hMs
    obtain ⟨rfl, _, _, rfl, _, _⟩ := hMs
    rcases hBad with hNoSg | hMagNz | hAgeHi | ⟨hNeAh, hNeTerm⟩ | hBadBud
    · exact hNoSg hSg
    · exact hMagNz hMag0
    · exact absurd (UInt64.lt_of_lt_of_le hAgeHi hAgeLe) (UInt64.lt_irrefl _)
    · rcases hModeOk with hAh | hTm
      · exact hNeAh hAh
      · exact hNeTerm hTm
    · rw [hBud] at hBadBud
      exact Bool.noConfusion hBadBud

end Percolator.Oracles.Proofs
