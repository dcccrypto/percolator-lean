import Percolator.Reward.Proofs.RewardStartTailSpec

/-!
# Percolator.Reward.Proofs.RewardStartFundedReadback

Post-state commit readbacks, `RewardFundedStartStep` witness, and exact 3-account frame outside
`{cfgKey, epKey, qVault}` for fee-funded Op 1 (`StartEpoch`) under `fundedCreditCpi avail`.

ZERO `Percolator.Core` imports!
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.HandlerContract
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.RewardModule Percolator.Reward.Audit
open Percolator.Verify.TypedRewardModuleSpecs

private theorem funded_ledger_step_abs {c c' : Chain} {pid cfgKey : Pubkey} {ms : List TxAccMeta}
    {ix : ByteArray} {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {cfg0 : ChainAcct}
    (S : LocalTxSetup c ms [] ix pid) (hLive : RewardLive c ms) (hLen : 10 ≤ ms.length)
    (hIxSz : 0 < ix.size) (hOp : ix.get! 0 = 1)
    (hHead : ms.head?.map TxAccMeta.key = some cfgKey)
    (hWr7 : (ms[7]'(by omega)).isWritable = true)
    (hC' : c' = runRewardWithCpi c pid ms [] ix cpi linked)
    (hQvPost : ∃ qv', c'.accts (ms[7]'(by omega)).key = some qv' ∧ qv'.data.size = 165)
    (hOk : rewardWithCpiOk c pid ms [] ix cpi linked = true)
    (hCfg0 : c.accts cfgKey = some cfg0)
    (hCfgOwn : cfg0.owner = pid) (hCfgSz : cfg0.data.size = RewOff.size.toNat)
    (hMin1 : 1 ≤ rewMinBatch cfg0.data) (hRMax : rewReserveRate cfg0.data ≤ MAX_RATE_E6) :
    ∃ (epKey : Pubkey) (cfg' ep' qv' : ChainAcct) (pulled : UInt64),
      c'.accts cfgKey = some cfg' ∧ c'.accts epKey = some ep' ∧
      c'.accts (rewQuoteVault cfg0.data) = some qv' ∧
      cfg'.owner = pid ∧ cfg'.data.size = RewOff.size.toNat ∧
      rewMagic cfg'.data = rewMagic cfg0.data ∧
      rewBurnMode cfg'.data = rewBurnMode cfg0.data ∧
      rewMinBatch cfg'.data = rewMinBatch cfg0.data ∧
      rewReserveRate cfg'.data = rewReserveRate cfg0.data ∧
      rewQuoteVault cfg'.data = rewQuoteVault cfg0.data ∧
      rewTargetEscrow cfg'.data = rewTargetEscrow cfg0.data ∧
      rewPendingClaims cfg'.data = rewPendingClaims cfg0.data ∧
      rewActiveEpochAcc cfg'.data = epKey ∧
      0 < rewActiveQuote cfg'.data ∧
      (rewActiveQuote cfg'.data).toNat + (rewRolloverQuote cfg'.data).toNat =
        (rewRolloverQuote cfg0.data).toNat + pulled.toNat ∧
      (c.acctOrEmpty (rewQuoteVault cfg0.data)).splAmount.toNat + pulled.toNat = qv'.splAmount.toNat ∧
      ep'.owner = pid ∧ ep'.data.size = EpochOff.size.toNat ∧
      epMagic ep'.data = MAGIC_EPOCH ∧ epCfg ep'.data = cfgKey ∧ epSettled ep'.data = 0 ∧
      epQuotePot ep'.data = rewActiveQuote cfg'.data ∧
      epTotalBids ep'.data = 0 ∧ epClaimedBids ep'.data = 0 ∧ epClaimedQuote ep'.data = 0 := by
  subst hC'
  obtain ⟨epKey, cfg', ep', qv', pulled, _, _, _, _, _, hCfgLk', hEpLk', hQvLk',
    hCfgOwn', hCfgSz', hCfgMag', hBm', hMin', hRate', hQvCfg', hTe', hPend', hActEp',
    hActPos', hSumEq, hQvSplNat', _, hEpOwn', hEpSz', hEpMag', hEpCfg', hEpSet', hEpQp',
    hEpTb', hEpCb', hEpCq', _⟩ :=
    startEpoch_funded_ledger_step S hLive hLen hIxSz hOp hHead hWr7 hQvPost hOk
      hCfg0 hCfgOwn hCfgSz hMin1 hRMax
  exact ⟨epKey, cfg', ep', qv', pulled, hCfgLk', hEpLk', hQvLk',
    hCfgOwn', hCfgSz', hCfgMag', hBm', hMin', hRate', hQvCfg', hTe', hPend', hActEp',
    hActPos', hSumEq, hQvSplNat'.symm, hEpOwn', hEpSz', hEpMag', hEpCfg', hEpSet', hEpQp',
    hEpTb', hEpCb', hEpCq'⟩

/-- Core-free forward execution of fee-funded Op 1 (`StartEpoch`) under `fundedCreditCpi avail`.
    Proves `RewardFundedStartStep`, exact post-state fields of `cfg'`, `ep'`, `qv'`, and an exact
    3-account frame outside `{cfgKey, epKey, qVault}`. -/
theorem startEpoch_funded_credit_fwd {c : Chain} {rewPid percProg cfgKey epKey dex mkt rewAuth
    qMint dexVault qVault : Pubkey} {cfg0 ep0 dex0 mkt0 dv0 qv0 : ChainAcct} {avail : UInt64}
    (S : LocalTxSetup c
      (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault splTokenProgId percProg)
      [] startEpochIx rewPid)
    (hLive : RewardLive c
      (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault splTokenProgId percProg))
    (hLkCfg : c.accts cfgKey = some cfg0) (hLkEp : c.accts epKey = some ep0)
    (hLkDex : c.accts dex = some dex0) (hLkMkt : c.accts mkt = some mkt0)
    (hLkDv : c.accts dexVault = some dv0) (hLkQv : c.accts qVault = some qv0)
    (hDexNotPid : dex0.owner ≠ rewPid) (hMktNotPid : mkt0.owner ≠ rewPid) (hDvNotPid : dv0.owner ≠ rewPid)
    (hCfgOwn : cfg0.owner = rewPid) (hCfgSz : cfg0.data.size = 408)
    (hCfgMag : rewMagic cfg0.data = MAGIC_REWARD)
    (hCfgProg : rewPercProg cfg0.data = percProg)
    (hCfgDex : rewDex cfg0.data = dex) (hCfgMkt : rewMarket cfg0.data = mkt)
    (hCfgMint : rewQuoteMint cfg0.data = qMint) (hCfgQv : rewQuoteVault cfg0.data = qVault)
    (hAct0 : rewActiveQuote cfg0.data = 0)
    (hMin1 : 1 ≤ rewMinBatch cfg0.data)
    (hRollNw : (rewRolloverQuote cfg0.data).toNat + avail.toNat < 2 ^ 64)
    (hGeMin : rewMinBatch cfg0.data ≤ rewRolloverQuote cfg0.data + avail)
    (hTotNe1 : rewRolloverQuote cfg0.data + avail ≠ 1)
    (hRLo : MIN_RATE_E6 ≤ rewReserveRate cfg0.data)
    (hRHi : rewReserveRate cfg0.data ≤ MAX_RATE_E6)
    (hEpNw : (rewActiveEpochId cfg0.data).toNat + 1 < 2 ^ 64)
    (hSlotNw : c.slot.toNat + (rewEpochSlots cfg0.data).toNat < 2 ^ 64)
    (hEpOwn : ep0.owner = rewPid) (hEpSz : ep0.data.size = 112) (hEpMag : epMagic ep0.data = 0)
    (hDexEx : dex0.executable = false)
    (hMktOwn : mkt0.owner = percProg) (hMktSz : mkt0.data.size = MktOff.size.toNat)
    (hMktEx : mkt0.executable = false)
    (hMktMag : byteArrayReadU32 mkt0.data MktOff.magic.toNat = MAGIC_MARKET)
    (hMktDex : byteArrayReadPubkey mkt0.data MktOff.dex.toNat = dex)
    (hMktId : byteArrayReadU64 mkt0.data MktOff.marketId.toNat = rewMarketId cfg0.data)
    (hMktRec : byteArrayReadPubkey mkt0.data MktOff.rewardRecipient.toNat = rewAuth)
    (hMktAvail : byteArrayReadU64 mkt0.data MktOff.rewardAccrued.toNat = avail)
    (hAvailPos : 0 < avail)
    (hMktStat : byteArrayRead mkt0.data MktOff.status.toNat = STATUS_ACTIVE)
    (hMintOwn : (c.acctOrEmpty qMint).owner = splTokenProgId)
    (hDvEx : dv0.executable = false)
    (hQvOwn : qv0.owner = splTokenProgId) (hQvSz : qv0.data.size = 165)
    (hQvEx : qv0.executable = false) (hQvAuth : byteArrayReadPubkey qv0.data 32 = rewAuth)
    (hQvNw : qv0.splAmount.toNat + avail.toNat < 2 ^ 64)
    (hPda : RewPdaReady cfgKey rewAuth rewPid (rewPdaBump cfg0.data)) :
    let ms := startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault splTokenProgId percProg
    let cpi := fundedCreditCpi avail
    let linked := [pubkeyToBytes percProg]
    let c' := runRewardWithCpi c rewPid ms [] startEpochIx cpi linked
    RewardFundedStartStep rewPid cfgKey c c' ∧
    ∃ cfg' ep' qv',
      c'.accts cfgKey = some cfg' ∧ c'.accts epKey = some ep' ∧ c'.accts qVault = some qv' ∧
      cfg'.owner = rewPid ∧ cfg'.data.size = 408 ∧ cfg'.lamports = cfg0.lamports ∧
      rewMagic cfg'.data = MAGIC_REWARD ∧
      rewPdaBump cfg'.data = rewPdaBump cfg0.data ∧
      rewBurnMode cfg'.data = rewBurnMode cfg0.data ∧
      rewQuoteDecimals cfg'.data = rewQuoteDecimals cfg0.data ∧
      rewTargetDecimals cfg'.data = rewTargetDecimals cfg0.data ∧
      rewQuoteMint cfg'.data = qMint ∧ rewQuoteVault cfg'.data = qVault ∧
      rewTargetMint cfg'.data = rewTargetMint cfg0.data ∧
      rewTargetEscrow cfg'.data = rewTargetEscrow cfg0.data ∧
      rewTargetTokProg cfg'.data = rewTargetTokProg cfg0.data ∧
      rewPendingClaims cfg'.data = rewPendingClaims cfg0.data ∧
      rewActiveEpochId cfg'.data = rewActiveEpochId cfg0.data + 1 ∧
      rewActiveEpochAcc cfg'.data = epKey ∧
      0 < rewActiveQuote cfg'.data ∧
      (rewActiveQuote cfg'.data).toNat + (rewRolloverQuote cfg'.data).toNat =
        (rewRolloverQuote cfg0.data).toNat + avail.toNat ∧
      rewMinBatch cfg'.data = rewMinBatch cfg0.data ∧
      rewReserveRate cfg'.data = rewReserveRate cfg0.data ∧
      qv'.owner = splTokenProgId ∧ qv'.data.size = 165 ∧ qv'.lamports = qv0.lamports ∧
      qv'.executable = qv0.executable ∧
      (∀ off, off < 165 → (off < 64 ∨ 72 ≤ off) → byteArrayRead qv'.data off = byteArrayRead qv0.data off) ∧
      qv'.splAmount = qv0.splAmount + avail ∧
      ep'.owner = rewPid ∧ ep'.data.size = 112 ∧ ep'.lamports = ep0.lamports ∧
      epMagic ep'.data = MAGIC_EPOCH ∧ epCfg ep'.data = cfgKey ∧
      epSettled ep'.data = 0 ∧ epEpochId ep'.data = rewActiveEpochId cfg0.data + 1 ∧
      epEndSlot ep'.data = c.slot + rewEpochSlots cfg0.data ∧
      epQuotePot ep'.data = rewActiveQuote cfg'.data ∧
      1 ≤ (epVirtBids ep'.data).toNat ∧ epVirtBids ep'.data ≤ MAX_VIRT_BIDS ∧
      (rewReserveRate cfg0.data = POS_SCALE → rewRolloverQuote cfg0.data + avail ≤ MAX_VIRT_BIDS →
        epQuotePot ep'.data = rewRolloverQuote cfg0.data + avail ∧
        epVirtBids ep'.data = rewRolloverQuote cfg0.data + avail) ∧
      epTotalBids ep'.data = 0 ∧ epClaimedBids ep'.data = 0 ∧ epClaimedQuote ep'.data = 0 ∧
      (∀ k, k ≠ cfgKey → k ≠ epKey → k ≠ qVault → c'.accts k = c.accts k) := by
  intro ms cpi linked c'
  have hLen10 : (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault
      splTokenProgId percProg).length = 10 := rfl
  obtain ⟨sCpi, sFinal, hDispOk, hTailOk, hFrame, hSpCpiVal, hCpiSl, hCpiFr, hPostQ, hCfgCpi64,
      hVbLo, hVbHi, hPosScale⟩ :=
    startEpoch_funded_credit_run S hLkCfg hLkEp hLkDex hLkMkt hLkDv hLkQv
      hCfgOwn hCfgSz hCfgMag hCfgProg hCfgDex hCfgMkt hCfgMint hCfgQv hAct0 hMin1
      hRollNw hGeMin hTotNe1 hRLo hRHi hEpNw hSlotNw hEpOwn hEpSz hEpMag hDexEx
      hMktOwn hMktSz hMktEx hMktMag hMktDex hMktId hMktRec hMktAvail hAvailPos hMktStat
      hMintOwn hDvEx hQvOwn hQvSz hQvEx hQvAuth hQvNw hPda
  have hA0 : S.slots.acct ⟨0, by omega⟩ = cfg0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkCfg
  have hA1 : S.slots.acct ⟨1, by omega⟩ = ep0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkEp
  have hA7 : S.slots.acct ⟨7, by omega⟩ = qv0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkQv
  have hStAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hI0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
  have hI1 := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
  have hI7 := S.slots.slot_info (S.nonDup ⟨7, by omega⟩)
  dsimp only at hI0 hI1 hI7
  rw [hA0, hCfgSz] at hI0
  rw [hA1, hEpSz] at hI1
  rw [hA7, hQvSz] at hI7
  have hD0 : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD1 : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD7 : (dataPtr (S.slots.slotPtr 7)).toNat = (S.slots.slotPtr 7).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD7_64 : (dataPtr (S.slots.slotPtr 7) + 64).toNat = (dataPtr (S.slots.slotPtr 7)).toNat + 64 :=
    u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
  have hOk : rewardWithCpiOk c rewPid ms [] startEpochIx cpi linked = true := by
    unfold rewardWithCpiOk Contract.succeeded
    rw [hDispOk]
  have hC'Commit : c' = commitTx c ms [] sFinal := by
    unfold c' runRewardWithCpi
    rw [hDispOk]
  have hRoom64 : StackRoom sCpi 64 := by
    unfold StackRoom
    rw [hSpCpiVal]
    exact ⟨by decide, by decide⟩
  have hTailFr := startEpochTail_memStackOr (S.slots.slotPtr 0) (S.slots.slotPtr 1) false avail
    hRoom64 (by
      have : RewOff.size.toNat = 408 := rfl
      omega) (by
      have : EpochOff.size.toNat = 112 := rfl
      omega) hTailOk
  have hAllFr : MemStackOr S.slots.sPre sFinal (fun x =>
      inSpan (dataPtr (S.slots.slotPtr 0)) 408 x ∨
      inSpan (dataPtr (S.slots.slotPtr 1)) 112 x ∨
      inSpan (dataPtr (S.slots.slotPtr 7) + 64) 8 x) := by
    intro x hx
    have hT : sFinal.mem x = sCpi.mem x := hTailFr x (fun h => hx (by
      rcases h with hLt | h0 | h1
      · exact Or.inl hLt
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr (Or.inl h1))))
    have hC : sCpi.mem x = S.slots.sPre.mem x := hCpiFr x (by
      by_cases hLt : x.toNat < STACK_MEM_HI.toNat
      · exact absurd (Or.inl hLt) hx
      · omega) (fun h7 => hx (Or.inr (Or.inr (Or.inr h7))))
    exact hT.trans hC
  have hDirty017 : MemStackOr S.slots.sPre sFinal (S.slots.inDirtySlots [0, 1, 7]) :=
    hAllFr.weaken fun x hx => by
      rcases hx with h0 | h1 | h7
      · refine ⟨⟨0, by omega⟩, by simp, S.nonDup ⟨0, by omega⟩, ?_⟩
        unfold inSlotFull inSpanNat
        dsimp only
        rw [hA0, hCfgSz]
        unfold inSpan at h0
        have : (408 : UInt64).toNat = 408 := rfl
        omega
      · refine ⟨⟨1, by omega⟩, by simp, S.nonDup ⟨1, by omega⟩, ?_⟩
        unfold inSlotFull inSpanNat
        dsimp only
        rw [hA1, hEpSz]
        unfold inSpan at h1
        have : (112 : UInt64).toNat = 112 := rfl
        omega
      · refine ⟨⟨7, by omega⟩, by simp, S.nonDup ⟨7, by omega⟩, ?_⟩
        unfold inSlotFull inSpanNat
        dsimp only
        rw [hA7, hQvSz]
        unfold inSpan at h7
        have : (8 : UInt64).toNat = 8 := rfl
        omega
  have hFrame3 : ∀ k, k ≠ cfgKey → k ≠ epKey → k ≠ qVault → c'.accts k = c.accts k := fun k h0 h1 h7 => by
    rw [hC'Commit]
    exact accts_unchanged_of_memStackOr_dirty S hLive hDirty017 (fun d hd hLt hEq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact h0 (hEq.symm.trans rfl)
      · exact h1 (hEq.symm.trans rfl)
      · exact h7 (hEq.symm.trans rfl))
  have hHdrUnch (j : Fin ms.length) : AccMemUnchanged S.slots.sPre sFinal (S.slots.slotPtr j.val) 88 := by
    have hIj := S.slots.slot_info (S.nonDup j)
    dsimp only at hIj
    intro x hx
    unfold inSpan at hx
    have h88 : (88 : UInt64).toNat = 88 := rfl
    symm
    apply hAllFr x
    rintro (hSt | h0 | h1 | h7)
    · omega
    · by_cases hj0 : j.val = 0
      · unfold inSpan at h0
        rw [hj0] at hx
        omega
      · exact slot_inSlotFull_disjoint S j.isLt (by omega) hj0 (x := x) (by
          unfold inSlotFull inSpanNat
          omega) (by
          unfold inSlotFull inSpanNat
          rw [hA0, hCfgSz]
          unfold inSpan at h0
          have : (408 : UInt64).toNat = 408 := rfl
          omega)
    · by_cases hj1 : j.val = 1
      · unfold inSpan at h1
        rw [hj1] at hx
        omega
      · exact slot_inSlotFull_disjoint S j.isLt (by omega) hj1 (x := x) (by
          unfold inSlotFull inSpanNat
          omega) (by
          unfold inSlotFull inSpanNat
          rw [hA1, hEpSz]
          unfold inSpan at h1
          have : (112 : UInt64).toNat = 112 := rfl
          omega)
    · by_cases hj7 : j.val = 7
      · unfold inSpan at h7
        rw [hj7] at hx
        omega
      · exact slot_inSlotFull_disjoint S j.isLt (by omega) hj7 (x := x) (by
          unfold inSlotFull inSpanNat
          omega) (by
          unfold inSlotFull inSpanNat
          rw [hA7, hQvSz]
          unfold inSpan at h7
          have : (8 : UInt64).toNat = 8 := rfl
          omega)
  have hQvWr : metaIsWritable ms qVault = true := by
    simp [metaIsWritable, ms, startEpochMetas]
  have hLenMs : ms.length = 10 := rfl
  have hWr0 : metaIsWritable ms (S.slots.key ⟨0, by omega⟩) = true := by
    change metaIsWritable ms cfgKey = true
    simp [metaIsWritable, ms, startEpochMetas]
  have hWr1 : metaIsWritable ms (S.slots.key ⟨1, by omega⟩) = true := by
    change metaIsWritable ms epKey = true
    simp [metaIsWritable, ms, startEpochMetas]
  obtain ⟨_, _, _, rb0⟩ := slot_readback_of_header S (i := ⟨0, by omega⟩) hWr0
    (hA0.symm ▸ hLive cfgKey hWr0 cfg0 hLkCfg) (hHdrUnch ⟨0, by omega⟩)
  obtain ⟨_, _, _, rb1⟩ := slot_readback_of_header S (i := ⟨1, by omega⟩) hWr1
    (hA1.symm ▸ hLive epKey hWr1 ep0 hLkEp) (hHdrUnch ⟨1, by omega⟩)
  obtain ⟨_, _, _, rb7⟩ := slot_readback_of_header S (i := ⟨7, by omega⟩) hQvWr
    (hA7.symm ▸ hLive qVault hQvWr qv0 hLkQv) (hHdrUnch ⟨7, by omega⟩)
  have hLamEq (j : Fin ms.length) (rb : SlotReadback S.slots sFinal j) :
      ((commitTx c ms [] sFinal).acctOrEmpty (S.slots.key j)).lamports = (S.slots.acct j).lamports := by
    have hIj := S.slots.slot_info (S.nonDup j)
    dsimp only at hIj
    have hO72 : (S.slots.slotPtr j.val + ABI.accLamportsOffset).toNat = (S.slots.slotPtr j.val).toNat + 72 :=
      u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
    have hEq : sFinal.readU64 (S.slots.slotPtr j.val + ABI.accLamportsOffset) =
        S.slots.sPre.readU64 (S.slots.slotPtr j.val + ABI.accLamportsOffset) :=
      readU64_eq_of_memEqRange (by omega) fun x hx =>
        (hHdrUnch j x (by
          unfold inSpan at hx ⊢
          have : (8 : UInt64).toNat = 8 := rfl
          have : (88 : UInt64).toNat = 88 := rfl
          omega)).symm
    exact rb.lamports_eq_read.trans (hEq.trans (S.facts j.val j.isLt).lamports)
  obtain ⟨qv', hQvLk', hQvEq'⟩ : ∃ qv', c'.accts qVault = some qv' ∧ qv' = c'.acctOrEmpty qVault :=
    ⟨(commitTx c ms [] sFinal).acctOrEmpty qVault, hC'Commit ▸ rb7.lookup,
      by simp [Chain.acctOrEmpty, hC'Commit]⟩
  have hQvSz' : qv'.data.size = 165 := by
    rw [hQvEq', hC'Commit]
    exact rb7.data_size_eq.trans (hA7 ▸ hQvSz)
  have hNonPid (i : Nat) (hi : i ∈ [2, 3, 6]) (hLt : i < ms.length) :
      (c.acctOrEmpty (ms[i]'hLt).key).owner ≠ rewPid ∧
      (c'.acctOrEmpty (ms[i]'hLt).key).owner ≠ rewPid := by
    have hNe0 : (ms[i]'hLt).key ≠ cfgKey := S.key_ne (i := ⟨i, hLt⟩) (j := ⟨0, by omega⟩) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      intro hF
      have hV := congrArg Fin.val hF
      dsimp only at hV
      omega)
    have hNe1 : (ms[i]'hLt).key ≠ epKey := S.key_ne (i := ⟨i, hLt⟩) (j := ⟨1, by omega⟩) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      intro hF
      have hV := congrArg Fin.val hF
      dsimp only at hV
      omega)
    have hNe7 : (ms[i]'hLt).key ≠ qVault := S.key_ne (i := ⟨i, hLt⟩) (j := ⟨7, by omega⟩) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      intro hF
      have hV := congrArg Fin.val hF
      dsimp only at hV
      omega)
    have hEqAc : c'.acctOrEmpty (ms[i]'hLt).key = c.acctOrEmpty (ms[i]'hLt).key := by
      unfold Chain.acctOrEmpty
      rw [hFrame3 _ hNe0 hNe1 hNe7]
    rw [hEqAc]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · simp only [ms, startEpochMetas, List.getElem_cons_succ, List.getElem_cons_zero,
        Chain.acctOrEmpty, hLkDex]
      exact ⟨hDexNotPid, hDexNotPid⟩
    · simp only [ms, startEpochMetas, List.getElem_cons_succ, List.getElem_cons_zero,
        Chain.acctOrEmpty, hLkMkt]
      exact ⟨hMktNotPid, hMktNotPid⟩
    · simp only [ms, startEpochMetas, List.getElem_cons_succ, List.getElem_cons_zero,
        Chain.acctOrEmpty, hLkDv]
      exact ⟨hDvNotPid, hDvNotPid⟩
  have hStep : RewardFundedStartStep rewPid cfgKey c c' :=
    ⟨ms, startEpochIx, cpi, linked, by omega, S, hLive, by decide, by decide, rfl, rfl,
      hNonPid, ⟨qv', hQvLk', hQvSz'⟩, hOk, rfl⟩
  have hQvPost : ∃ qv', (commitTx c ms [] sFinal).accts
      (ms[7]'(by omega)).key = some qv' ∧ qv'.data.size = 165 := by
    refine ⟨qv', ?_, hQvSz'⟩
    have hK7 : (ms[7]'(by omega)).key = qVault := rfl
    rw [hK7]
    exact hC'Commit ▸ hQvLk'
  obtain ⟨epKey', cfg', ep', qv'', pulled, hCfgLk'0, hEpLk'0, hQvLk''0,
    hCfgOwn', hCfgSz', hCfgMag', hBm', hMin', hRate', hQvCfg', hTe', hPend', hActEp',
    hActPos', hSumEq, hQvSplNat', hEpOwn', hEpSz', hEpMag', hEpCfg', hEpSet', hEpQp',
    hEpTb', hEpCb', hEpCq'⟩ :=
    funded_ledger_step_abs S hLive (by omega) (by decide) (by decide) rfl rfl
      hC'Commit.symm hQvPost hOk hLkCfg hCfgOwn hCfgSz hMin1 hRHi
  have hCfgEq' : cfg' = (commitTx c ms [] sFinal).acctOrEmpty cfgKey := by
    simp [Chain.acctOrEmpty, hCfgLk'0]
  have hK0N : (keyPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hK1N : (keyPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have h01Order : (S.slots.slotPtr 0).toNat + 88 + 408 ≤ (S.slots.slotPtr 1).toNat ∨
      (S.slots.slotPtr 1).toNat + 88 + 112 ≤ (S.slots.slotPtr 0).toNat := by
    by_cases hLt : (S.slots.slotPtr 0).toNat ≤ (S.slots.slotPtr 1).toNat
    · left
      exact Classical.byContradiction fun hGt =>
        slot_inSlotFull_disjoint S (i := 0) (j := 1) (by omega) (by omega) (by decide)
          (x := S.slots.slotPtr 1)
          (by
            unfold inSlotFull inSpanNat
            rw [hA0, hCfgSz]
            omega)
          (by
            unfold inSlotFull inSpanNat
            rw [hA1, hEpSz]
            omega)
    · right
      exact Classical.byContradiction fun hGt =>
        slot_inSlotFull_disjoint S (i := 0) (j := 1) (by omega) (by omega) (by decide)
          (x := S.slots.slotPtr 0)
          (by
            unfold inSlotFull inSpanNat
            rw [hA0, hCfgSz]
            omega)
          (by
            unfold inSlotFull inSpanNat
            rw [hA1, hEpSz]
            omega)
  have hTailWr := startEpochTail_ledger_writes (S.slots.slotPtr 0) (S.slots.slotPtr 1) false avail
    hRoom64 (by omega) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (by omega) (by omega) hFrame.hDisj
    (by
      unfold spansDisjoint
      have : (32 : UInt64).toNat = 32 := rfl
      have : (112 : UInt64).toNat = 112 := rfl
      omega)
    (by
      unfold spansDisjoint
      have : (32 : UInt64).toNat = 32 := rfl
      omega)
    (by
      unfold spansDisjoint
      have : (408 : UInt64).toNat = 408 := rfl
      have : (32 : UInt64).toNat = 32 := rfl
      omega)
    (by
      rw [hCfgCpi64 RewOff.minBatchQuote (by decide)]
      exact hMin1)
    (by
      rw [hCfgCpi64 RewOff.reserveRateE6 (by decide)]
      exact hRHi)
    hTailOk
  have hTailIdEnd := startEpochTail_id_end (S.slots.slotPtr 0) (S.slots.slotPtr 1) avail
    hRoom64 (by omega) (by omega) (by omega) hFrame.hDisj hTailOk
  have hEpKeySame : epKey' = epKey := by
    have hRb : rewActiveEpochAcc cfg'.data =
        readPubkey sFinal (dataPtr (S.slots.slotPtr 0) + RewOff.activeEpochAcc) := by
      rw [hCfgEq']
      exact funded_slot_readPubkey_of_rb rb0 (by
        rw [hA0, hCfgSz]
        decide)
    have hK1Cpi : readPubkey sCpi (keyPtr (S.slots.slotPtr 1)) = epKey := by
      have hEq := readPubkey_eq_of_memEqRange (s1 := sCpi) (s2 := S.slots.sPre)
        (a := keyPtr (S.slots.slotPtr 1)) (by omega) fun x hx =>
        hCpiFr x (by
          unfold inSpan at hx
          omega) fun h7 =>
          slot_inSlotFull_disjoint S (i := 1) (j := 7) (by omega) (by omega) (by decide) (x := x)
            (by
              unfold inSlotFull inSpanNat
              rw [hA1, hEpSz]
              unfold inSpan at hx
              have : (32 : UInt64).toNat = 32 := rfl
              omega)
            (by
              unfold inSlotFull inSpanNat
              rw [hA7, hQvSz]
              unfold inSpan at h7
              have : (8 : UInt64).toNat = 8 := rfl
              omega)
      exact hEq.trans (S.facts 1 (by omega)).key
    exact hActEp'.symm.trans (hRb.trans (hTailWr.2.1.trans hK1Cpi))
  rcases hEpKeySame.symm with rfl
  have hCfgLk' : c'.accts cfgKey = some cfg' := by
    rw [hC'Commit]
    exact hCfgLk'0
  have hEpLk' : c'.accts epKey = some ep' := by
    rw [hC'Commit]
    exact hEpLk'0
  have hQvLk'' : c'.accts (rewQuoteVault cfg0.data) = some qv'' := by
    rw [hC'Commit]
    exact hQvLk''0
  have hQvSame : qv'' = qv' := Option.some.inj ((hCfgQv ▸ hQvLk'').symm.trans hQvLk')
  rcases hQvSame.symm with rfl
  have hEpEq' : ep' = (commitTx c ms [] sFinal).acctOrEmpty epKey := by
    unfold Chain.acctOrEmpty
    rw [hEpLk'0]
  have hQvSpl' : qv'.splAmount = qv0.splAmount + avail := by
    have hRb : qv'.splAmount = sFinal.readU64 (dataPtr (S.slots.slotPtr 7) + 64) := by
      have h := slot_readU64_of_readback (off := 64) rb7 (by
        rw [hA7, hQvSz]
        decide)
      rw [hQvEq', hC'Commit]
      exact h
    have hT : sFinal.readU64 (dataPtr (S.slots.slotPtr 7) + 64) =
        sCpi.readU64 (dataPtr (S.slots.slotPtr 7) + 64) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => hTailFr x (fun h => by
        rcases h with hLt | h0 | h1
        · unfold inSpan at hx
          omega
        · exact slot_inSlotFull_disjoint S (i := 7) (j := 0) (by omega) (by omega) (by decide) (x := x)
            (by
              unfold inSlotFull inSpanNat
              rw [hA7, hQvSz]
              unfold inSpan at hx
              have : (8 : UInt64).toNat = 8 := rfl
              omega)
            (by
              unfold inSlotFull inSpanNat
              rw [hA0, hCfgSz]
              unfold inSpan at h0
              have : (408 : UInt64).toNat = 408 := rfl
              omega)
        · exact slot_inSlotFull_disjoint S (i := 7) (j := 1) (by omega) (by omega) (by decide) (x := x)
            (by
              unfold inSlotFull inSpanNat
              rw [hA7, hQvSz]
              unfold inSpan at hx
              have : (8 : UInt64).toNat = 8 := rfl
              omega)
            (by
              unfold inSlotFull inSpanNat
              rw [hA1, hEpSz]
              unfold inSpan at h1
              have : (112 : UInt64).toNat = 112 := rfl
              omega))
    rw [hRb, hT, hPostQ]
  have hPullEq : pulled = avail := by
    apply UInt64.toNat_inj.mp
    have hA : qv'.splAmount.toNat = qv0.splAmount.toNat + avail.toNat := by
      rw [hQvSpl', u64_add_toNat_noWrap hQvNw]
    have hB : (c.acctOrEmpty qVault).splAmount.toNat = qv0.splAmount.toNat := by
      simp [Chain.acctOrEmpty, hLkQv]
    rw [hCfgQv, hB] at hQvSplNat'
    omega
  rw [hPullEq] at hSumEq
  have hCfgKeepByte (off : Nat) (hoff : off < 296) :
      sFinal.mem (dataPtr (S.slots.slotPtr 0) + UInt64.ofNat off) =
        S.slots.sPre.mem (dataPtr (S.slots.slotPtr 0) + UInt64.ofNat off) := by
    have hOffN : (UInt64.ofNat off).toNat = off := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    have hAdd := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := UInt64.ofNat off) (by omega)
    have hT : sFinal.mem (dataPtr (S.slots.slotPtr 0) + UInt64.ofNat off) =
        sCpi.mem (dataPtr (S.slots.slotPtr 0) + UInt64.ofNat off) :=
      hTailWr.2.2.1 _
        (by
          unfold inSpan
          have : (408 : UInt64).toNat = 408 := rfl
          omega)
        (fun hIn => by
          unfold inSpan at hIn
          have h296 := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := RewOff.activeEpochAcc) (by
            have : RewOff.activeEpochAcc.toNat = 296 := rfl
            omega)
          have : RewOff.activeEpochAcc.toNat = 296 := rfl
          omega)
        (fun hIn => by
          unfold inSpan at hIn
          have h352 := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := RewOff.activeEpochId) (by
            have : RewOff.activeEpochId.toNat = 352 := rfl
            omega)
          have : RewOff.activeEpochId.toNat = 352 := rfl
          omega)
    have hC : sCpi.mem (dataPtr (S.slots.slotPtr 0) + UInt64.ofNat off) =
        S.slots.sPre.mem (dataPtr (S.slots.slotPtr 0) + UInt64.ofNat off) :=
      hCpiFr _ (by omega) fun h7 =>
        slot_inSlotFull_disjoint S (i := 0) (j := 7) (by omega) (by omega) (by decide)
          (x := dataPtr (S.slots.slotPtr 0) + UInt64.ofNat off)
          (by
            unfold inSlotFull inSpanNat
            rw [hA0, hCfgSz]
            omega)
          (by
            unfold inSlotFull inSpanNat
            rw [hA7, hQvSz]
            unfold inSpan at h7
            have : (8 : UInt64).toNat = 8 := rfl
            omega)
    exact hT.trans hC
  have hCfgKeepU8 (o : UInt64) (ho : o.toNat < 296) :
      byteArrayRead cfg'.data o.toNat = byteArrayRead cfg0.data o.toNat := by
    have hRb : byteArrayRead cfg'.data o.toNat = sFinal.readU8 (dataPtr (S.slots.slotPtr 0) + o) := by
      rw [hCfgEq']
      exact slot_readU8_of_readback rb0 (by
        rw [hA0, hCfgSz]
        omega)
    have hPre := (S.facts 0 (by omega)).readU8 o (by
      rw [hA0, hCfgSz]
      omega)
    rw [hA0] at hPre
    have hEq := hCfgKeepByte o.toNat ho
    rw [UInt64.ofNat_toNat] at hEq
    exact hRb.trans (hEq.trans hPre)
  have hCfgKeepPk (o : UInt64) (ho : o.toNat + 32 ≤ 296) :
      byteArrayReadPubkey cfg'.data o.toNat = byteArrayReadPubkey cfg0.data o.toNat := by
    have hRb : byteArrayReadPubkey cfg'.data o.toNat = readPubkey sFinal (dataPtr (S.slots.slotPtr 0) + o) := by
      rw [hCfgEq']
      exact funded_slot_readPubkey_of_rb rb0 (by
        rw [hA0, hCfgSz]
        omega)
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := o) (by omega)
    have hEq := readPubkey_eq_of_memEqRange (s1 := sFinal) (s2 := S.slots.sPre)
      (a := dataPtr (S.slots.slotPtr 0) + o) (by omega) fun x hx => by
      unfold inSpan at hx
      have : (32 : UInt64).toNat = 32 := rfl
      have hD : x = dataPtr (S.slots.slotPtr 0) + UInt64.ofNat (x.toNat - (dataPtr (S.slots.slotPtr 0)).toNat) := by
        apply UInt64.toNat_inj.mp
        rw [u64_add_ofNat_toNat_noWrap (by omega)]
        omega
      rw [hD]
      exact hCfgKeepByte _ (by omega)
    have hPre := (S.facts 0 (by omega)).readPubkey o (by
      rw [hA0, hCfgSz]
      omega)
    rw [hA0] at hPre
    exact hRb.trans (hEq.trans hPre)
  have hEpId' : epEpochId ep'.data = rewActiveEpochId cfg0.data + 1 := by
    have hRb : epEpochId ep'.data = sFinal.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.epochId) := by
      have h := slot_readU64_of_readback (off := EpochOff.epochId) rb1 (by
        rw [hA1, hEpSz]
        decide)
      rw [hEpEq']
      exact h
    rw [hRb, hTailIdEnd.1, hCfgCpi64 RewOff.activeEpochId (by decide)]
  have hEpEnd' : epEndSlot ep'.data = c.slot + rewEpochSlots cfg0.data := by
    have hRb : epEndSlot ep'.data = sFinal.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.endSlot) := by
      have h := slot_readU64_of_readback (off := EpochOff.endSlot) rb1 (by
        rw [hA1, hEpSz]
        decide)
      rw [hEpEq']
      exact h
    rw [hRb, hTailIdEnd.2.1, hCpiSl, hCfgCpi64 RewOff.epochSlots (by decide)]
  have hEpQpEq : epQuotePot ep'.data = sFinal.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePot) := by
    have h := slot_readU64_of_readback (off := EpochOff.quotePot) rb1 (by
      rw [hA1, hEpSz]
      decide)
    rw [hEpEq']
    exact h
  have hEpVbEq : epVirtBids ep'.data = sFinal.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids) := by
    have h := slot_readU64_of_readback (off := EpochOff.virtBids) rb1 (by
      rw [hA1, hEpSz]
      decide)
    rw [hEpEq']
    exact h
  have hActId' : rewActiveEpochId cfg'.data = rewActiveEpochId cfg0.data + 1 := by
    have hRb : rewActiveEpochId cfg'.data = sFinal.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.activeEpochId) := by
      have h := slot_readU64_of_readback (off := RewOff.activeEpochId) rb0 (by
        rw [hA0, hCfgSz]
        decide)
      rw [hCfgEq']
      exact h
    rw [hRb, hTailIdEnd.2.2, hCfgCpi64 RewOff.activeEpochId (by decide)]
  have hCfgLam' : cfg'.lamports = cfg0.lamports := by
    rw [hCfgEq']
    exact (hLamEq ⟨0, by omega⟩ rb0).trans (congrArg ChainAcct.lamports hA0)
  have hQvLam' : qv'.lamports = qv0.lamports := by
    rw [hQvEq', hC'Commit]
    exact (hLamEq ⟨7, by omega⟩ rb7).trans (congrArg ChainAcct.lamports hA7)
  have hEpLam' : ep'.lamports = ep0.lamports := by
    rw [hEpEq']
    exact (hLamEq ⟨1, by omega⟩ rb1).trans (congrArg ChainAcct.lamports hA1)
  exact ⟨hStep, cfg', ep', qv', hCfgLk', hEpLk', hQvLk',
    hCfgOwn', hCfgSz', hCfgLam',
    hCfgMag'.trans hCfgMag, hCfgKeepU8 RewOff.pdaBump (by decide), hBm',
    hCfgKeepU8 RewOff.quoteDecimals (by decide), hCfgKeepU8 RewOff.targetDecimals (by decide),
    (hCfgKeepPk RewOff.quoteMint (by decide)).trans hCfgMint,
    hQvCfg'.trans hCfgQv,
    hCfgKeepPk RewOff.targetMint (by decide), hTe',
    hCfgKeepPk RewOff.targetTokProg (by decide),
    hPend', hActId', hActEp', hActPos', hSumEq, hMin', hRate',
    by
      rw [hQvEq', hC'Commit]
      exact rb7.owner_eq.trans ((congrArg ChainAcct.owner hA7).trans hQvOwn),
    hQvSz', hQvLam',
    by
      rw [hQvEq', hC'Commit]
      exact rb7.executable_eq.trans (congrArg ChainAcct.executable hA7),
    fun off hoff hNot => by
      have hRb : byteArrayRead qv'.data off = sFinal.readU8 (dataPtr (S.slots.slotPtr 7) + UInt64.ofNat off) := by
        rw [hQvEq', hC'Commit]
        have h := slot_readU8_of_readback rb7 (off := UInt64.ofNat off) (by
          rw [hA7, hQvSz, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          exact hoff)
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h
        exact h
      have hOffN : (UInt64.ofNat off).toNat = off := by
        rw [UInt64.toNat_ofNat']
        exact Nat.mod_eq_of_lt (by omega)
      have hAdd := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 7)) (b := UInt64.ofNat off) (by omega)
      have hEq : sFinal.mem (dataPtr (S.slots.slotPtr 7) + UInt64.ofNat off) =
          S.slots.sPre.mem (dataPtr (S.slots.slotPtr 7) + UInt64.ofNat off) :=
        hAllFr _ (by
          rintro (hSt | h0 | h1 | h7)
          · omega
          · exact slot_inSlotFull_disjoint S (i := 7) (j := 0) (by omega) (by omega) (by decide)
              (x := dataPtr (S.slots.slotPtr 7) + UInt64.ofNat off)
              (by
                unfold inSlotFull inSpanNat
                rw [hA7, hQvSz]
                omega)
              (by
                unfold inSlotFull inSpanNat
                rw [hA0, hCfgSz]
                unfold inSpan at h0
                have : (408 : UInt64).toNat = 408 := rfl
                omega)
          · exact slot_inSlotFull_disjoint S (i := 7) (j := 1) (by omega) (by omega) (by decide)
              (x := dataPtr (S.slots.slotPtr 7) + UInt64.ofNat off)
              (by
                unfold inSlotFull inSpanNat
                rw [hA7, hQvSz]
                omega)
              (by
                unfold inSlotFull inSpanNat
                rw [hA1, hEpSz]
                unfold inSpan at h1
                have : (112 : UInt64).toNat = 112 := rfl
                omega)
          · unfold inSpan at h7
            have : (8 : UInt64).toNat = 8 := rfl
            omega)
      have hPre := (S.facts 7 (by omega)).readU8 (UInt64.ofNat off) (by
        rw [hA7, hQvSz, hOffN]
        exact hoff)
      rw [hOffN, hA7] at hPre
      exact hRb.trans (hEq.trans hPre),
    hQvSpl',
    hEpOwn', hEpSz', hEpLam',
    hEpMag', hEpCfg', hEpSet', hEpId', hEpEnd', hEpQp',
    hEpVbEq ▸ hVbLo, hEpVbEq ▸ hVbHi,
    fun hR1 hLeM => by
      obtain ⟨h1, h2⟩ := hPosScale hR1 hLeM
      exact ⟨hEpQpEq.trans h1, hEpVbEq.trans h2⟩,
    hEpTb', hEpCb', hEpCq', hFrame3⟩

end Percolator.Reward.Proofs
