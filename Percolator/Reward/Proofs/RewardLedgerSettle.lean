import Percolator.Reward.Audit.RewardLiveness
import Percolator.Reward.Proofs.RewardLedgerSettlePre

/-!
# Percolator.Reward.Proofs.RewardLedgerSettle

Ledger step extractor for Op 3 (`SettleEpoch`) directly over REAL compiled
`Percolator.RewardModule.dispatch`.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit

private theorem slot_readU32_of_readback {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {n : Nat}
    {b : TxSlotBundle c ms sg ix pid n} {sPost : SvmState} {i : Fin n}
    (rb : SlotReadback b sPost i) {off : UInt64} (hFit : off.toNat + 4 ≤ (b.acct i).data.size) :
    byteArrayReadU32 ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data off.toNat =
      sPost.readU32 (b.dataPtr i.val + off) := by
  rw [rb.data_eq]
  have hEnd := rb.span_valid.2
  have h := byteArrayReadU32_readByteArray sPost (b.dataPtr i.val) (b.acct i).data.size off.toNat hFit (by omega)
  simpa [UInt64.ofNat_toNat] using h

private theorem slot_readPubkey_of_readback {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {n : Nat}
    {b : TxSlotBundle c ms sg ix pid n} {sPost : SvmState} {i : Fin n}
    (rb : SlotReadback b sPost i) {off : UInt64} (hFit : off.toNat + 32 ≤ (b.acct i).data.size) :
    byteArrayReadPubkey ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data off.toNat =
      readPubkey sPost (b.dataPtr i.val + off) := by
  have hEnd := rb.span_valid.2
  have hO := u64_add_toNat_noWrap (a := b.dataPtr i.val) (b := off) (by omega)
  have hW (k : Nat) (hk : k + 8 ≤ 32) :
      byteArrayReadU64 ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data (off.toNat + k) =
        sPost.readU64 (b.dataPtr i.val + off + UInt64.ofNat k) := by
    have h1 := slot_readU64_of_readback rb (off := off + UInt64.ofNat k) (by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega)
    rw [u64_add_ofNat_toNat_noWrap (by omega)] at h1
    rw [← UInt64.add_assoc] at h1
    exact h1
  unfold byteArrayReadPubkey readPubkey
  have h0 := hW 0 (by decide)
  have h8 := hW 8 (by decide)
  have h16 := hW 16 (by decide)
  have h24 := hW 24 (by decide)
  simp only [Nat.add_zero, show (UInt64.ofNat 0 : UInt64) = 0 from rfl, UInt64.add_zero] at h0
  rw [h0, h8, h16, h24]
  rfl

private theorem list_ge7 {α : Type} {l : List α} (h : 7 ≤ l.length) :
    ∃ a0 a1 a2 a3 a4 a5 a6 rest, l = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: rest := by
  match l with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: rest => exact ⟨a0, a1, a2, a3, a4, a5, a6, rest, rfl⟩
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] => simp at h

/-- Tail preservation of unmodified fields of `cfg` and `ep` during `SettleEpoch` tail writes. -/
private theorem settleEpoch_tail_keep_fields (cfg ep : AccountView)
    (qPot totBids virtBids epId quotePaid : UInt64) {sMid sPost : SvmState}
    (hSp : StackRoom sMid 8)
    (hAccC : ACC_MEM_LO.toNat ≤ (dataPtr cfg).toNat)
    (hAccE : ACC_MEM_LO.toNat ≤ (dataPtr ep).toNat)
    (hC : (dataPtr cfg).toNat + 408 < 2 ^ 64)
    (hE : (dataPtr ep).toNat + 112 < 2 ^ 64)
    (hDisj : spansDisjoint (dataPtr cfg) 408 (dataPtr ep) 112)
    (hRun : (do
      let rollover ← LeanSVM.checkedSub64 qPot quotePaid Err.arithmeticOverflow
      let prevRate ← loadU64 (dataPtr cfg) RewOff.reserveRateE6
      let nextRate ← nextReserveRateU64 prevRate qPot totBids virtBids
      storeU8 (dataPtr ep) EpochOff.settled 1
      storeU64 (dataPtr ep) EpochOff.quotePaid quotePaid
      storeU64 (dataPtr cfg) RewOff.activeQuote 0
      let newRoll ← LeanSVM.checkedAdd64 (← loadU64 (dataPtr cfg) RewOff.rolloverQuote) rollover
      let newPend ← LeanSVM.checkedAdd64 (← loadU64 (dataPtr cfg) RewOff.pendingClaims) quotePaid
      let newTotQ := RewardModule.satAdd64 (← loadU64 (dataPtr cfg) RewOff.totalQuoteSpent) quotePaid
      let newTotB := RewardModule.satAdd64 (← loadU64 (dataPtr cfg) RewOff.totalTargetBurned) totBids
      storeU64 (dataPtr cfg) RewOff.rolloverQuote newRoll
      storeU64 (dataPtr cfg) RewOff.pendingClaims newPend
      storeU64 (dataPtr cfg) RewOff.totalQuoteSpent newTotQ
      storeU64 (dataPtr cfg) RewOff.totalTargetBurned newTotB
      storeU64 (dataPtr cfg) RewOff.reserveRateE6 nextRate
      log64 EVT_SETTLE_EPOCH epId quotePaid totBids nextRate) sMid = .ok () sPost) :
    (∀ x, inSpan (dataPtr cfg) 344 x → sPost.mem x = sMid.mem x) ∧
    (∀ x, inSpan (dataPtr ep) 112 x →
      x ≠ dataPtr ep + EpochOff.settled →
      ¬ inSpan (dataPtr ep + EpochOff.quotePaid) 8 x → sPost.mem x = sMid.mem x) := by
  have hStLeAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h112 : (112 : UInt64).toNat = 112 := rfl
  have h344 : (344 : UInt64).toNat = 344 := rfl
  have h408 : (408 : UInt64).toNat = 408 := rfl
  rcases (bind_ok_iff ..).mp hRun with ⟨rollover, s0, hSub, h1⟩
  obtain ⟨_, _, _, hS0⟩ := (checkedSub64_ok_iff ..).mp hSub
  rw [hS0] at h1
  rcases (bind_ok_iff ..).mp h1 with ⟨prevRate, _, hLdR, h2⟩
  cases hLdR
  rcases (bind_ok_iff ..).mp h2 with ⟨nextRate, sR, hNr, h3⟩
  have hNrMem := (nextReserveRateU64_spec (sMid.readU64 (dataPtr cfg + RewOff.reserveRateE6))
    qPot totBids virtBids nextRate hSp hNr).1
  rcases (bind_ok_iff ..).mp h3 with ⟨_, s4, hW1, h4⟩
  cases hW1
  rcases (bind_ok_iff ..).mp h4 with ⟨_, s5, hW2, h5⟩
  cases hW2
  rcases (bind_ok_iff ..).mp h5 with ⟨_, s6, hW3, h6⟩
  cases hW3
  rcases (bind_ok_iff ..).mp h6 with ⟨_, _, hLdRo, h7⟩
  cases hLdRo
  rcases (bind_ok_iff ..).mp h7 with ⟨newRoll, s8, hAddR, h8'⟩
  obtain ⟨_, _, _, hS8⟩ := (checkedAdd64_ok_iff ..).mp hAddR
  rw [hS8] at h8'
  rcases (bind_ok_iff ..).mp h8' with ⟨_, _, hLdP, h9⟩
  cases hLdP
  rcases (bind_ok_iff ..).mp h9 with ⟨newPend, s10, hAddP, h10⟩
  obtain ⟨_, _, _, hS10⟩ := (checkedAdd64_ok_iff ..).mp hAddP
  rw [hS10] at h10
  rcases (bind_ok_iff ..).mp h10 with ⟨qSpent, _, hLdQ, h11⟩
  cases hLdQ
  rcases (bind_ok_iff ..).mp h11 with ⟨tBurned, _, hLdB, h12⟩
  cases hLdB
  rcases (bind_ok_iff ..).mp h12 with ⟨_, s13, hW4, h13⟩
  cases hW4
  rcases (bind_ok_iff ..).mp h13 with ⟨_, s14, hW5, h14⟩
  cases hW5
  rcases (bind_ok_iff ..).mp h14 with ⟨_, s15, hW6, h15⟩
  cases hW6
  rcases (bind_ok_iff ..).mp h15 with ⟨_, s16, hW7, h16⟩
  cases hW7
  rcases (bind_ok_iff ..).mp h16 with ⟨_, s17, hW8, hLog⟩
  cases hW8
  have hLogMem : ∃ v1 v2, sPost.mem =
      ((((((((sR.writeU8 (dataPtr ep + EpochOff.settled) 1).writeU64
        (dataPtr ep + EpochOff.quotePaid) quotePaid).writeU64
        (dataPtr cfg + RewOff.activeQuote) 0).writeU64
        (dataPtr cfg + RewOff.rolloverQuote) newRoll).writeU64
        (dataPtr cfg + RewOff.pendingClaims) newPend).writeU64
        (dataPtr cfg + RewOff.totalQuoteSpent) v1).writeU64
        (dataPtr cfg + RewOff.totalTargetBurned) v2).writeU64
        (dataPtr cfg + RewOff.reserveRateE6) nextRate).mem := by
    unfold log64 at hLog
    cases hLog
    exact ⟨_, _, rfl⟩
  obtain ⟨v1, v2, hLogMem⟩ := hLogMem
  have hOffC (o : UInt64) (ho : o.toNat + 8 ≤ 408) :
      (dataPtr cfg + o).toNat = (dataPtr cfg).toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  have hC344 : (dataPtr cfg + RewOff.reserveRateE6).toNat = (dataPtr cfg).toNat + 344 := hOffC _ (by decide)
  have hC360 : (dataPtr cfg + RewOff.activeQuote).toNat = (dataPtr cfg).toNat + 360 := hOffC _ (by decide)
  have hC368 : (dataPtr cfg + RewOff.rolloverQuote).toNat = (dataPtr cfg).toNat + 368 := hOffC _ (by decide)
  have hC376 : (dataPtr cfg + RewOff.pendingClaims).toNat = (dataPtr cfg).toNat + 376 := hOffC _ (by decide)
  have hC384 : (dataPtr cfg + RewOff.totalQuoteSpent).toNat = (dataPtr cfg).toNat + 384 := hOffC _ (by decide)
  have hC392 : (dataPtr cfg + RewOff.totalTargetBurned).toNat = (dataPtr cfg).toNat + 392 := hOffC _ (by decide)
  have hE4 : (dataPtr ep + EpochOff.settled).toNat = (dataPtr ep).toNat + 4 :=
    u64_add_toNat_noWrap (by
      have : EpochOff.settled.toNat = 4 := rfl
      omega)
  have hE72 : (dataPtr ep + EpochOff.quotePaid).toNat = (dataPtr ep).toNat + 72 :=
    u64_add_toNat_noWrap (by
      have : EpochOff.quotePaid.toNat = 72 := rfl
      omega)
  have hNot8 (p x : Ptr) (hp : p.toNat + 8 ≤ 2 ^ 64)
      (hSep : x.toNat < p.toNat ∨ p.toNat + 8 ≤ x.toNat) : ¬ inSpan p 8 x := fun hi => by
    unfold inSpan at hi
    omega
  constructor
  · intro x hx
    unfold inSpan at hx
    unfold spansDisjoint at hDisj
    rw [congrFun hLogMem x,
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega)),
      mem_writeU8_ne _ _ _ _ (fun heq => by
        have := congrArg UInt64.toNat heq
        omega)]
    exact hNrMem x (fun hB => hB.elim (by omega) False.elim)
  · intro x hx hNeS hNotQ
    unfold inSpan at hx
    unfold spansDisjoint at hDisj
    rw [congrFun hLogMem x,
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNot8 _ _ (by omega) (by omega)),
      mem_writeU64_outside_span _ _ _ _ (by omega) hNotQ,
      mem_writeU8_ne _ _ _ _ hNeS]
    exact hNrMem x (fun hB => hB.elim (by omega) False.elim)

/-- Passing Op 3 (`SettleEpoch`) settles `epKey = rewActiveEpochAcc cfg0.data`, conserves
    `active + rollover + pending`, preserves all immutable `cfg`/`ep` fields, leaves `qVault`
    untouched, and leaves every account outside `{cfgKey, epKey}` whose pre- or post-size is
    not in `{82, 165}` (in particular all tracked epochs `112` and receipts `120`) untouched. -/
theorem settleEpoch_ledger_step {c : Chain} {pid cfgKey : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cfg0 : ChainAcct}
    (S : LocalTxSetup c ms sg ix pid) (hLive : RewardSplLive c ms) (hNe2022 : pid ≠ splToken2022ProgId)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 3)
    (hHead : ms.head?.map TxAccMeta.key = some cfgKey)
    (hNe4 : ms[4]?.map TxAccMeta.key ≠ some (rewQuoteVault (c.acctOrEmpty cfgKey).data))
    (hNe6 : ms[6]?.map TxAccMeta.key ≠ some (rewQuoteVault (c.acctOrEmpty cfgKey).data))
    (hOk : rewardOk c pid ms sg ix = true)
    (hCfg0 : c.accts cfgKey = some cfg0)
    (hCfgOwn : cfg0.owner = pid) (_hCfgSz : cfg0.data.size = RewOff.size.toNat)
    (hRateLo : MIN_RATE_E6 ≤ rewReserveRate cfg0.data)
    (hRateHi : rewReserveRate cfg0.data ≤ MAX_RATE_E6)
    (hQVNeTE : rewQuoteVault cfg0.data ≠ rewTargetEscrow cfg0.data)
    (hCfgNeQV : cfgKey ≠ rewQuoteVault cfg0.data)
    (hEpNeQV : 0 < rewActiveQuote cfg0.data → rewActiveEpochAcc cfg0.data ≠ rewQuoteVault cfg0.data) :
    ∃ epKey cfg' ep',
      let e0 := (c.acctOrEmpty epKey).data
      cfgKey ≠ epKey ∧ epKey = rewActiveEpochAcc cfg0.data ∧
      0 < rewActiveQuote cfg0.data ∧ epSettled e0 = 0 ∧
      (runReward c pid ms sg ix).accts cfgKey = some cfg' ∧
      (runReward c pid ms sg ix).accts epKey = some ep' ∧
      cfg'.owner = pid ∧ cfg'.data.size = RewOff.size.toNat ∧
      rewMagic cfg'.data = rewMagic cfg0.data ∧
      rewBurnMode cfg'.data = rewBurnMode cfg0.data ∧
      rewMinBatch cfg'.data = rewMinBatch cfg0.data ∧
      rewQuoteVault cfg'.data = rewQuoteVault cfg0.data ∧
      rewTargetEscrow cfg'.data = rewTargetEscrow cfg0.data ∧
      rewActiveQuote cfg'.data = 0 ∧
      MIN_RATE_E6 ≤ rewReserveRate cfg'.data ∧ rewReserveRate cfg'.data ≤ MAX_RATE_E6 ∧
      (epQuotePaid ep'.data).toNat =
        epochQuotePaidNat (epQuotePot e0).toNat (epTotalBids e0).toNat (epVirtBids e0).toNat ∧
      (epQuotePaid ep'.data).toNat ≤ (epQuotePot e0).toNat ∧
      (rewRolloverQuote cfg'.data).toNat =
        (rewRolloverQuote cfg0.data).toNat + ((epQuotePot e0).toNat - (epQuotePaid ep'.data).toNat) ∧
      (rewPendingClaims cfg'.data).toNat =
        (rewPendingClaims cfg0.data).toNat + (epQuotePaid ep'.data).toNat ∧
      ep'.owner = (c.acctOrEmpty epKey).owner ∧ ep'.data.size = EpochOff.size.toNat ∧
      epMagic ep'.data = epMagic e0 ∧ epCfg ep'.data = epCfg e0 ∧
      epSettled ep'.data = 1 ∧ epEpochId ep'.data = epEpochId e0 ∧
      epQuotePot ep'.data = epQuotePot e0 ∧ epVirtBids ep'.data = epVirtBids e0 ∧
      epTotalBids ep'.data = epTotalBids e0 ∧ epClaimedBids ep'.data = epClaimedBids e0 ∧
      epClaimedQuote ep'.data = epClaimedQuote e0 ∧
      (runReward c pid ms sg ix).accts (rewQuoteVault cfg0.data) = c.accts (rewQuoteVault cfg0.data) ∧
      (∀ k, k ≠ cfgKey → k ≠ epKey →
        ((c.acctOrEmpty k).data.size ≠ 82 ∧ (c.acctOrEmpty k).data.size ≠ 165) →
        (runReward c pid ms sg ix).accts k = c.accts k) ∧
      (∀ k a', k ≠ cfgKey → k ≠ epKey →
        (runReward c pid ms sg ix).accts k = some a' →
        a'.data.size ≠ 82 → a'.data.size ≠ 165 →
        (runReward c pid ms sg ix).accts k = c.accts k) ∧
      (cfg'.lamports = cfg0.lamports ∧ ep'.lamports = (c.acctOrEmpty epKey).lamports ∧
        rewPdaBump cfg'.data = rewPdaBump cfg0.data ∧
        rewQuoteDecimals cfg'.data = rewQuoteDecimals cfg0.data ∧
        rewQuoteMint cfg'.data = rewQuoteMint cfg0.data) := by
  obtain ⟨sPost, hDisp⟩ := rewardOk_iff_ok.mp hOk
  have hCommitEq := runReward_of_ok hDisp
  obtain ⟨hLen6, hSz0, hSz1, hWr0, hWr1, hEscK, sMid, qp, hSpMid, hZeroFr, hMode0Fr, hMode1Fr, hTail⟩ :=
    settleEpoch_tight_extract S hPos hOp hDisp
  obtain ⟨m0, m1, m2, m3, m4, m5, rest, hMs⟩ := list_ge6 hLen6
  have hCfgEq : m0.key = cfgKey := by
    simp only [hMs, List.head?_cons, Option.map_some, Option.some.injEq] at hHead
    exact hHead
  subst hCfgEq
  have hK0 : S.slots.key ⟨0, by omega⟩ = m0.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK1 : S.slots.key ⟨1, by omega⟩ = m1.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK3 : S.slots.key ⟨3, by omega⟩ = m3.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK4 : S.slots.key ⟨4, by omega⟩ = m4.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hA0 : S.slots.acct ⟨0, by omega⟩ = cfg0 := by
    simp only [TxSlotBundle.acct, hK0, Chain.acctOrEmpty, hCfg0]
  have hA1 : S.slots.acct ⟨1, by omega⟩ = c.acctOrEmpty m1.key := by simp [TxSlotBundle.acct, hK1]
  have hOrEmpty0 : c.acctOrEmpty m0.key = cfg0 := by simp [Chain.acctOrEmpty, hCfg0]
  obtain ⟨cB, eB, aB, esB, tmB, ttB, rB, cfg', ep', hMsB, hActPos, hEpKeyEq, hSet0, _, _, _, _,
    hCfgLk, hEpLk, hSet1, hQpEq, hQpLe, hAct0, hRollEq, hRollNW, hPendEq, hPendNW, _, hRateRange, _⟩ :=
    settleEpochClearingAndConservation_proved.1 c pid ms sg ix S hLive hNe2022 hPos hOp hOk
  have hEqB : m0 = cB ∧ m1 = eB := by
    rw [hMs] at hMsB
    simp only [List.cons.injEq] at hMsB
    exact ⟨hMsB.1, hMsB.2.1⟩
  obtain ⟨hM0B, hM1B⟩ := hEqB
  simp only [← hM0B, ← hM1B, hOrEmpty0] at hActPos hEpKeyEq hSet0 hCfgLk hEpLk hSet1 hQpEq hQpLe hAct0 hRollEq
  simp only [← hM0B, ← hM1B, hOrEmpty0] at hRollNW hPendEq hPendNW hRateRange
  have hRollNat : (rewRolloverQuote cfg'.data).toNat =
      (rewRolloverQuote cfg0.data).toNat +
        ((epQuotePot (c.acctOrEmpty m1.key).data).toNat - (epQuotePaid ep'.data).toNat) := by
    rw [hRollEq, u64_add_toNat_noWrap hRollNW, u64_sub_toNat_noWrap hQpLe]
  have hPendNat : (rewPendingClaims cfg'.data).toNat =
      (rewPendingClaims cfg0.data).toNat + (epQuotePaid ep'.data).toNat := by
    rw [hPendEq, u64_add_toNat_noWrap hPendNW]
  have hI0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
  have hI1 := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
  have hI3 := S.slots.slot_info (S.nonDup ⟨3, by omega⟩)
  have hI4 := S.slots.slot_info (S.nonDup ⟨4, by omega⟩)
  dsimp only at hI0 hI1 hI3 hI4
  have hD0 : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD1 : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD0 : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD1 : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hStLeAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hDisj01 : spansDisjoint (dataPtr (S.slots.slotPtr 0)) 408 (dataPtr (S.slots.slotPtr 1)) 112 := by
    have hd := S.dataDisjoint (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
      (Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 1))
      (oi := 0) (wi := 408) (oj := 0) (wj := 112)
      (by
        rw [hSz0]
        decide)
      (by
        rw [hSz1]
        decide)
    simpa only [UInt64.add_zero] using hd
  have hTailSpec := settleEpoch_tail_spec (S.slots.slotPtr 0) (S.slots.slotPtr 1)
    (epQuotePot (S.slots.acct ⟨1, by omega⟩).data)
    (epTotalBids (S.slots.acct ⟨1, by omega⟩).data)
    (epVirtBids (S.slots.acct ⟨1, by omega⟩).data)
    (epEpochId (S.slots.acct ⟨1, by omega⟩).data) qp
    hSpMid (by omega) (by omega) (by omega) (by omega) hDisj01 hTail
  have hTailKeep := settleEpoch_tail_keep_fields (S.slots.slotPtr 0) (S.slots.slotPtr 1)
    (epQuotePot (S.slots.acct ⟨1, by omega⟩).data)
    (epTotalBids (S.slots.acct ⟨1, by omega⟩).data)
    (epVirtBids (S.slots.acct ⟨1, by omega⟩).data)
    (epEpochId (S.slots.acct ⟨1, by omega⟩).data) qp
    hSpMid (by omega) (by omega) (by omega) (by omega) hDisj01 hTail
  have hFrMidPost := hTailSpec.2.1
  -- Unified tight pre→mid frame: any byte outside slots {3, 4} (mode 0) or {3, 6} (mode 1) is unchanged
  have hMidSlot01 : ∀ j : Fin ms.length, j.val = 0 ∨ j.val = 1 →
      ∀ x, inSlotFull (S.slots.slotPtr j.val) (S.slots.acct j).data.size x →
        sMid.mem x = S.slots.sPre.mem x := by
    intro j hj x hx
    have hIJ := S.slots.slot_info (S.nonDup j)
    dsimp only at hIJ
    have hGeAcc : ACC_MEM_LO.toNat ≤ x.toNat := by
      unfold inSlotFull inSpanNat at hx
      omega
    by_cases hB0 : epTotalBids (S.slots.acct ⟨1, by omega⟩).data = 0
    · exact hZeroFr hB0 x (by
        rintro (hLt | hF)
        · omega
        · exact hF.elim)
    · have hBPos : 0 < epTotalBids (S.slots.acct ⟨1, by omega⟩).data :=
        UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun hz => hB0 (UInt64.toNat_inj.mp hz))
      by_cases hM0 : rewBurnMode (S.slots.acct ⟨0, by omega⟩).data = 0
      · obtain ⟨hSz3, hSz4, hM0Mem⟩ := hMode0Fr hBPos hM0
        exact hM0Mem x hGeAcc
          (fun hi => slot_inSlotFull_disjoint S j.isLt (by omega : 3 < ms.length) (by omega) hx (by
            have hD3 : (dataPtr (S.slots.slotPtr 3)).toNat = (S.slots.slotPtr 3).toNat + 88 :=
              u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
            unfold inSpan at hi
            unfold inSlotFull inSpanNat
            rw [hSz3]
            have : (165 : UInt64).toNat = 165 := rfl
            omega))
          (fun hi => slot_inSlotFull_disjoint S j.isLt (by omega : 4 < ms.length) (by omega) hx (by
            have hD4 : (dataPtr (S.slots.slotPtr 4)).toNat = (S.slots.slotPtr 4).toNat + 88 :=
              u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
            unfold inSpan at hi
            unfold inSlotFull inSpanNat
            rw [hSz4]
            have : (82 : UInt64).toNat = 82 := rfl
            omega))
      · obtain ⟨hLen7, _, _, _, _, _, _, hFr36⟩ := hMode1Fr hBPos hM0
        exact hFr36 x hGeAcc (by
          rintro ⟨sl, hMem, _, hIn⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
          exact slot_inSlotFull_disjoint S j.isLt sl.isLt (by omega) hx hIn)
  have hHdr01 (j : Fin ms.length) (hj : j.val = 0 ∨ j.val = 1) :
      AccMemUnchanged S.slots.sPre sPost (S.slots.slotPtr j.val) 88 := by
    intro x hx
    have hIJ := S.slots.slot_info (S.nonDup j)
    dsimp only at hIJ
    unfold inSpan at hx
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have h408 : (408 : UInt64).toNat = 408 := rfl
    have h112 : (112 : UInt64).toNat = 112 := rfl
    have hxF : inSlotFull (S.slots.slotPtr j.val) (S.slots.acct j).data.size x := by
      unfold inSlotFull inSpanNat
      omega
    have hPostM : sPost.mem x = sMid.mem x := hFrMidPost x (by
      rintro (hLt | h0 | h1)
      · omega
      · unfold inSpan at h0
        rcases hj with hJ | hJ
        · rw [hJ] at hx
          omega
        · exact slot_inSlotFull_disjoint S j.isLt (by omega : 0 < ms.length) (by omega) hxF (by
            unfold inSlotFull inSpanNat
            rw [hSz0]
            omega)
      · unfold inSpan at h1
        rcases hj with hJ | hJ
        · exact slot_inSlotFull_disjoint S j.isLt (by omega : 1 < ms.length) (by omega) hxF (by
            unfold inSlotFull inSpanNat
            rw [hSz1]
            omega)
        · rw [hJ] at hx
          omega)
    exact (hPostM.trans (hMidSlot01 j hj x hxF)).symm
  have rb0 := (readback_of_header (b := S.slots) (i := ⟨0, by omega⟩) ⟨S.nonDup ⟨0, by omega⟩, hWr0⟩
    (live_of_size_ne_zero hLive.1 hWr0 (by
      show (S.slots.acct ⟨0, by omega⟩).data.size ≠ 0
      rw [hSz0]
      decide)) (hHdr01 ⟨0, by omega⟩ (Or.inl rfl))).1
  have rb1 := (readback_of_header (b := S.slots) (i := ⟨1, by omega⟩) ⟨S.nonDup ⟨1, by omega⟩, hWr1⟩
    (live_of_size_ne_zero hLive.1 hWr1 (by
      show (S.slots.acct ⟨1, by omega⟩).data.size ≠ 0
      rw [hSz1]
      decide)) (hHdr01 ⟨1, by omega⟩ (Or.inr rfl))).1
  have hCfgEq' : cfg' = (commitTx c ms sg sPost).acctOrEmpty m0.key := by
    rw [hCommitEq] at hCfgLk
    have hL := rb0.lookup
    rw [hK0] at hL
    exact Option.some.inj (hCfgLk.symm.trans hL)
  have hEpEq' : ep' = (commitTx c ms sg sPost).acctOrEmpty m1.key := by
    rw [hCommitEq] at hEpLk
    have hL := rb1.lookup
    rw [hK1] at hL
    exact Option.some.inj (hEpLk.symm.trans hL)
  have hCfgKeepByte (off : Nat) (hLt : off < 344) :
      sPost.mem (dataPtr (S.slots.slotPtr 0) + UInt64.ofNat off) =
        S.slots.sPre.mem (dataPtr (S.slots.slotPtr 0) + UInt64.ofNat off) := by
    have hO := u64_add_ofNat_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (k := off) (by omega)
    have h1 := hTailKeep.1 (dataPtr (S.slots.slotPtr 0) + UInt64.ofNat off) (by
      unfold inSpan
      have : (344 : UInt64).toNat = 344 := rfl
      omega)
    have h2 := hMidSlot01 ⟨0, by omega⟩ (Or.inl rfl) (dataPtr (S.slots.slotPtr 0) + UInt64.ofNat off) (by
      unfold inSlotFull inSpanNat
      dsimp only
      rw [hSz0]
      omega)
    exact h1.trans h2
  have hEpKeepByte (off : Nat) (hLt : off < 112) (hNe4 : off ≠ 4) (hNot72 : off < 72 ∨ 80 ≤ off) :
      sPost.mem (dataPtr (S.slots.slotPtr 1) + UInt64.ofNat off) =
        S.slots.sPre.mem (dataPtr (S.slots.slotPtr 1) + UInt64.ofNat off) := by
    have hO := u64_add_ofNat_toNat_noWrap (a := dataPtr (S.slots.slotPtr 1)) (k := off) (by omega)
    have hE4 : (dataPtr (S.slots.slotPtr 1) + EpochOff.settled).toNat = (dataPtr (S.slots.slotPtr 1)).toNat + 4 :=
      u64_add_toNat_noWrap (by
        have : EpochOff.settled.toNat = 4 := rfl
        omega)
    have hE72 : (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePaid).toNat = (dataPtr (S.slots.slotPtr 1)).toNat + 72 :=
      u64_add_toNat_noWrap (by
        have : EpochOff.quotePaid.toNat = 72 := rfl
        omega)
    have h1 := hTailKeep.2 (dataPtr (S.slots.slotPtr 1) + UInt64.ofNat off) (by
      unfold inSpan
      have : (112 : UInt64).toNat = 112 := rfl
      omega) (fun heq => by
      have := congrArg UInt64.toNat heq
      omega) (fun hi => by
      unfold inSpan at hi
      have : (8 : UInt64).toNat = 8 := rfl
      omega)
    have h2 := hMidSlot01 ⟨1, by omega⟩ (Or.inr rfl) (dataPtr (S.slots.slotPtr 1) + UInt64.ofNat off) (by
      unfold inSlotFull inSpanNat
      dsimp only
      rw [hSz1]
      omega)
    exact h1.trans h2
  have hCfgKeepU64 (o : UInt64) (ho : o.toNat + 8 ≤ 344) :
      byteArrayReadU64 cfg'.data o.toNat = byteArrayReadU64 cfg0.data o.toNat := by
    have hRb : byteArrayReadU64 cfg'.data o.toNat = sPost.readU64 (dataPtr (S.slots.slotPtr 0) + o) := by
      rw [hCfgEq', ← hK0]
      exact slot_readU64_of_readback rb0 (by
        rw [hSz0]
        omega)
    have hPre := (S.facts 0 (by omega)).readU64 o (by
      rw [hSz0]
      omega)
    rw [hA0] at hPre
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := o) (by omega)
    have hEq : sPost.readU64 (dataPtr (S.slots.slotPtr 0) + o) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + o) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hD : x = dataPtr (S.slots.slotPtr 0) + UInt64.ofNat (x.toNat - (dataPtr (S.slots.slotPtr 0)).toNat) := by
          apply UInt64.toNat_inj.mp
          rw [u64_add_ofNat_toNat_noWrap (by omega)]
          omega
        rw [hD]
        exact hCfgKeepByte _ (by omega)
    exact hRb.trans (hEq.trans hPre)
  have hCfgKeepPk (o : UInt64) (ho : o.toNat + 32 ≤ 344) :
      byteArrayReadPubkey cfg'.data o.toNat = byteArrayReadPubkey cfg0.data o.toNat := by
    have hRb : byteArrayReadPubkey cfg'.data o.toNat = readPubkey sPost (dataPtr (S.slots.slotPtr 0) + o) := by
      rw [hCfgEq', ← hK0]
      exact slot_readPubkey_of_readback rb0 (by
        rw [hSz0]
        omega)
    have hPre := (S.facts 0 (by omega)).readPubkey o (by
      rw [hSz0]
      omega)
    rw [hA0] at hPre
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := o) (by omega)
    have hEq : readPubkey sPost (dataPtr (S.slots.slotPtr 0) + o) =
        readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + o) :=
      readPubkey_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        have h32 : (32 : UInt64).toNat = 32 := rfl
        have hD : x = dataPtr (S.slots.slotPtr 0) + UInt64.ofNat (x.toNat - (dataPtr (S.slots.slotPtr 0)).toNat) := by
          apply UInt64.toNat_inj.mp
          rw [u64_add_ofNat_toNat_noWrap (by omega)]
          omega
        rw [hD]
        exact hCfgKeepByte _ (by omega)
    exact hRb.trans (hEq.trans hPre)
  have hEpKeepU64 (o : UInt64) (ho : o.toNat + 8 ≤ 112) (hNot4 : 5 ≤ o.toNat)
      (hNot72 : o.toNat + 8 ≤ 72 ∨ 80 ≤ o.toNat) :
      byteArrayReadU64 ep'.data o.toNat = byteArrayReadU64 (c.acctOrEmpty m1.key).data o.toNat := by
    have hRb : byteArrayReadU64 ep'.data o.toNat = sPost.readU64 (dataPtr (S.slots.slotPtr 1) + o) := by
      rw [hEpEq', ← hK1]
      exact slot_readU64_of_readback rb1 (by
        rw [hSz1]
        omega)
    have hPre := (S.facts 1 (by omega)).readU64 o (by
      rw [hSz1]
      omega)
    rw [hA1] at hPre
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 1)) (b := o) (by omega)
    have hEq : sPost.readU64 (dataPtr (S.slots.slotPtr 1) + o) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + o) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hD : x = dataPtr (S.slots.slotPtr 1) + UInt64.ofNat (x.toNat - (dataPtr (S.slots.slotPtr 1)).toNat) := by
          apply UInt64.toNat_inj.mp
          rw [u64_add_ofNat_toNat_noWrap (by omega)]
          omega
        rw [hD]
        exact hEpKeepByte _ (by omega) (by omega) (by omega)
    exact hRb.trans (hEq.trans hPre)
  -- Helper: any key not in `dirty` is unchanged in `commitTx`
  have hTailDirty (d : List Nat) (h0 : 0 ∈ d) (h1 : 1 ∈ d)
      (hPreMid : MemStackOr S.slots.sPre sMid (S.slots.inDirtySlots d)) :
      MemStackOr S.slots.sPre sPost (S.slots.inDirtySlots d) := by
    intro x hx
    have hNot01 : ¬ (x.toNat < STACK_MEM_HI.toNat ∨
        inSpan (dataPtr (S.slots.slotPtr 0)) 408 x ∨ inSpan (dataPtr (S.slots.slotPtr 1)) 112 x) := by
      rintro (hLt | hD0x | hD1x)
      · exact hx (Or.inl hLt)
      · exact hx (Or.inr ⟨⟨0, by omega⟩, h0, S.nonDup ⟨0, by omega⟩, by
          unfold inSpan at hD0x
          unfold inSlotFull inSpanNat
          dsimp only
          rw [hSz0]
          have : (408 : UInt64).toNat = 408 := rfl
          omega⟩)
      · exact hx (Or.inr ⟨⟨1, by omega⟩, h1, S.nonDup ⟨1, by omega⟩, by
          unfold inSpan at hD1x
          unfold inSlotFull inSpanNat
          dsimp only
          rw [hSz1]
          have : (112 : UInt64).toNat = 112 := rfl
          omega⟩)
    exact (hFrMidPost x hNot01).trans (hPreMid x hx)
  -- Post-size helper for any dirty CPI slot `j` with `sMid.readU64 (slotPtr j + 80) = targetSz`
  have hCpiSlotSize (j : Fin ms.length) (hj0 : j.val ≠ 0) (hj1 : j.val ≠ 1) (targetSz : UInt64)
      (hDLMid : sMid.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) = targetSz)
      (hPreSz : (S.slots.acct j).data.size = targetSz.toNat) :
      ∀ a', (commitTx c ms sg sPost).accts (S.slots.key j) = some a' → a'.data.size = targetSz.toNat := by
    intro a' hLk
    by_cases hWrJ : metaIsWritable ms (S.slots.key j) = true
    · have hIJ := S.slots.slot_info (S.nonDup j)
      dsimp only at hIJ
      have h80 : (S.slots.slotPtr j.val + ABI.accDataLenOffset).toNat = (S.slots.slotPtr j.val).toNat + 80 :=
        u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
      have hDLPost : sPost.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) = targetSz := by
        have hEq : sPost.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
            sMid.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) :=
          readU64_eq_of_memEqRange (by omega) fun x hx => hFrMidPost x (by
            unfold inSpan at hx
            have h8 : (8 : UInt64).toNat = 8 := rfl
            have hxF : inSlotFull (S.slots.slotPtr j.val) (S.slots.acct j).data.size x := by
              unfold inSlotFull inSpanNat
              omega
            rintro (hLt | h0 | h1)
            · omega
            · exact slot_inSlotFull_disjoint S j.isLt (by omega : 0 < ms.length) hj0 hxF (by
                unfold inSpan at h0
                unfold inSlotFull inSpanNat
                rw [hSz0]
                have : (408 : UInt64).toNat = 408 := rfl
                omega)
            · exact slot_inSlotFull_disjoint S j.isLt (by omega : 1 < ms.length) hj1 hxF (by
                unfold inSpan at h1
                unfold inSlotFull inSpanNat
                rw [hSz1]
                have : (112 : UInt64).toNat = 112 := rfl
                omega))
        exact hEq.trans hDLMid
      by_cases hLam : sPost.readU64 (S.slots.slotPtr j.val + ABI.accLamportsOffset) = 0
      · have hNone := commitTx_slot_reaped c ms sg sPost hWrJ j.isLt rfl
          (S.slots.hNonDup j (S.nonDup j)) hLam
        rw [hNone] at hLk
        cases hLk
      · have hLiveJ := commitTx_slot_live c ms sg sPost hWrJ j.isLt rfl
          (S.slots.hNonDup j (S.nonDup j)) hLam
        rw [hLiveJ] at hLk
        cases hLk
        change (readByteArray sPost (dataPtr (S.slots.slotPtr j.val))
          (sPost.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset)).toNat).size = targetSz.toNat
        rw [hDLPost, readByteArray_size]
    · have hUnch := commitTx_readOnly_eq c ms sg sPost (k := S.slots.key j) (Bool.eq_false_iff.mpr hWrJ)
      rw [hUnch] at hLk
      have hAc : S.slots.acct j = a' := by
        simp [TxSlotBundle.acct, Chain.acctOrEmpty, hLk]
      rw [← hAc]
      exact hPreSz
  -- Assemble the 3 frame properties by casing on `totBids = 0` / `burnMode = 0` / `burnMode ≠ 0`
  have hQVNe1 : rewQuoteVault cfg0.data ≠ m1.key := fun he =>
    hEpNeQV hActPos (hEpKeyEq.symm.trans he.symm)
  have hQVNe3 : rewQuoteVault cfg0.data ≠ m3.key := by
    rw [← hK3, hEscK, hA0]
    exact hQVNeTE
  have hQVNe4 : rewQuoteVault cfg0.data ≠ m4.key := fun he => by
    apply hNe4
    simp [hMs, hOrEmpty0, he]
  have hFrameAll :
      (commitTx c ms sg sPost).accts (rewQuoteVault cfg0.data) = c.accts (rewQuoteVault cfg0.data) ∧
      (∀ k, k ≠ m0.key → k ≠ m1.key →
        ((c.acctOrEmpty k).data.size ≠ 82 ∧ (c.acctOrEmpty k).data.size ≠ 165) →
        (commitTx c ms sg sPost).accts k = c.accts k) ∧
      (∀ k a', k ≠ m0.key → k ≠ m1.key →
        (commitTx c ms sg sPost).accts k = some a' →
        a'.data.size ≠ 82 → a'.data.size ≠ 165 →
        (commitTx c ms sg sPost).accts k = c.accts k) := by
    by_cases hB0 : epTotalBids (S.slots.acct ⟨1, by omega⟩).data = 0
    · have hDirty := hTailDirty [0, 1] (by simp) (by simp) ((hZeroFr hB0).weaken fun _ hf => hf.elim)
      have hFr : ∀ k, k ≠ m0.key → k ≠ m1.key → (commitTx c ms sg sPost).accts k = c.accts k :=
        fun k hk0 hk1 => accts_unchanged_of_memStackOr_dirty S hLive.1 hDirty fun d hd _ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · exact fun he => hk0 (he.symm.trans hK0)
          · exact fun he => hk1 (he.symm.trans hK1)
      exact ⟨hFr _ hCfgNeQV.symm hQVNe1, fun k hk0 hk1 _ => hFr k hk0 hk1,
        fun k _ hk0 hk1 _ _ _ => hFr k hk0 hk1⟩
    · have hBPos : 0 < epTotalBids (S.slots.acct ⟨1, by omega⟩).data :=
        UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun hz => hB0 (UInt64.toNat_inj.mp hz))
      by_cases hM0 : rewBurnMode (S.slots.acct ⟨0, by omega⟩).data = 0
      · obtain ⟨hSz3, hSz4, hM0Mem⟩ := hMode0Fr hBPos hM0
        have hPreMid : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ S.slots.inDirtySlots [0, 1, 3, 4] x →
            sMid.mem x = S.slots.sPre.mem x := fun x hxAcc hx =>
          hM0Mem x hxAcc
            (fun hi => hx ⟨⟨3, by omega⟩, by simp, S.nonDup ⟨3, by omega⟩, by
              have hD3 : (dataPtr (S.slots.slotPtr 3)).toNat = (S.slots.slotPtr 3).toNat + 88 :=
                u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
              unfold inSpan at hi
              unfold inSlotFull inSpanNat
              dsimp only
              rw [hSz3]
              have : (165 : UInt64).toNat = 165 := rfl
              omega⟩)
            (fun hi => hx ⟨⟨4, by omega⟩, by simp, S.nonDup ⟨4, by omega⟩, by
              have hD4 : (dataPtr (S.slots.slotPtr 4)).toNat = (S.slots.slotPtr 4).toNat + 88 :=
                u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
              unfold inSpan at hi
              unfold inSlotFull inSpanNat
              dsimp only
              rw [hSz4]
              have : (82 : UInt64).toNat = 82 := rfl
              omega⟩)
        have hPostOut0 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ S.slots.inDirtySlots [0, 1, 3, 4] x →
            sPost.mem x = S.slots.sPre.mem x := fun x hxAcc hx => by
          have hNot01 : ¬ (x.toNat < STACK_MEM_HI.toNat ∨
              inSpan (dataPtr (S.slots.slotPtr 0)) 408 x ∨ inSpan (dataPtr (S.slots.slotPtr 1)) 112 x) := by
            rintro (hLt | hD0x | hD1x)
            · omega
            · exact hx ⟨⟨0, by omega⟩, by simp, S.nonDup ⟨0, by omega⟩, by
                unfold inSpan at hD0x
                unfold inSlotFull inSpanNat
                dsimp only
                rw [hSz0]
                have : (408 : UInt64).toNat = 408 := rfl
                omega⟩
            · exact hx ⟨⟨1, by omega⟩, by simp, S.nonDup ⟨1, by omega⟩, by
                unfold inSpan at hD1x
                unfold inSlotFull inSpanNat
                dsimp only
                rw [hSz1]
                have : (112 : UInt64).toNat = 112 := rfl
                omega⟩
          exact (hFrMidPost x hNot01).trans (hPreMid x hxAcc hx)
        have hFr : ∀ k, k ≠ m0.key → k ≠ m1.key → k ≠ m3.key → k ≠ m4.key →
            (commitTx c ms sg sPost).accts k = c.accts k :=
          fun k hk0 hk1 hk3 hk4 => accts_unchanged_of_accMem_dirty S hLive.1 hPostOut0 fun d hd _ => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl
            · exact fun he => hk0 (he.symm.trans hK0)
            · exact fun he => hk1 (he.symm.trans hK1)
            · exact fun he => hk3 (he.symm.trans hK3)
            · exact fun he => hk4 (he.symm.trans hK4)
        have hDLMid3 : sMid.readU64 (S.slots.slotPtr 3 + ABI.accDataLenOffset) = 165 := by
          have h80 : (S.slots.slotPtr 3 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 3).toNat + 80 :=
            u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
          have hD3 : (dataPtr (S.slots.slotPtr 3)).toNat = (S.slots.slotPtr 3).toNat + 88 :=
            u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
          have hEq : sMid.readU64 (S.slots.slotPtr 3 + ABI.accDataLenOffset) =
              S.slots.sPre.readU64 (S.slots.slotPtr 3 + ABI.accDataLenOffset) :=
            readU64_eq_of_memEqRange (by omega) fun x hx => by
              unfold inSpan at hx
              have h8 : (8 : UInt64).toNat = 8 := rfl
              have hxF : inSlotFull (S.slots.slotPtr 3) (S.slots.acct ⟨3, by omega⟩).data.size x := by
                unfold inSlotFull inSpanNat
                omega
              exact hM0Mem x (by omega)
                (fun hi => by
                  unfold inSpan at hi
                  omega)
                (fun hi => slot_inSlotFull_disjoint S (by omega : 3 < ms.length) (by omega : 4 < ms.length)
                  (by decide) hxF (by
                    have hD4 : (dataPtr (S.slots.slotPtr 4)).toNat = (S.slots.slotPtr 4).toNat + 88 :=
                      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
                    unfold inSpan at hi
                    unfold inSlotFull inSpanNat
                    rw [hSz4]
                    have : (82 : UInt64).toNat = 82 := rfl
                    omega))
          rw [hEq, (S.facts 3 (by omega)).dataLen, hSz3]
          rfl
        have hDLMid4 : sMid.readU64 (S.slots.slotPtr 4 + ABI.accDataLenOffset) = 82 := by
          have h80 : (S.slots.slotPtr 4 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 4).toNat + 80 :=
            u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
          have hD4 : (dataPtr (S.slots.slotPtr 4)).toNat = (S.slots.slotPtr 4).toNat + 88 :=
            u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
          have hEq : sMid.readU64 (S.slots.slotPtr 4 + ABI.accDataLenOffset) =
              S.slots.sPre.readU64 (S.slots.slotPtr 4 + ABI.accDataLenOffset) :=
            readU64_eq_of_memEqRange (by omega) fun x hx => by
              unfold inSpan at hx
              have h8 : (8 : UInt64).toNat = 8 := rfl
              have hxF : inSlotFull (S.slots.slotPtr 4) (S.slots.acct ⟨4, by omega⟩).data.size x := by
                unfold inSlotFull inSpanNat
                omega
              exact hM0Mem x (by omega)
                (fun hi => slot_inSlotFull_disjoint S (by omega : 4 < ms.length) (by omega : 3 < ms.length)
                  (by decide) hxF (by
                    have hD3 : (dataPtr (S.slots.slotPtr 3)).toNat = (S.slots.slotPtr 3).toNat + 88 :=
                      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
                    unfold inSpan at hi
                    unfold inSlotFull inSpanNat
                    rw [hSz3]
                    have : (165 : UInt64).toNat = 165 := rfl
                    omega))
                (fun hi => by
                  unfold inSpan at hi
                  omega)
          rw [hEq, (S.facts 4 (by omega)).dataLen, hSz4]
          rfl
        have hPost3 := hCpiSlotSize ⟨3, by omega⟩ (by
            dsimp only
            decide) (by
            dsimp only
            decide) 165 hDLMid3 hSz3
        have hPost4 := hCpiSlotSize ⟨4, by omega⟩ (by
            dsimp only
            decide) (by
            dsimp only
            decide) 82 hDLMid4 hSz4
        refine ⟨hFr _ hCfgNeQV.symm hQVNe1 hQVNe3 hQVNe4, fun k hk0 hk1 hPreSz => ?_,
          fun k a' hk0 hk1 hLk hNe82 hNe165 => ?_⟩
        · have hk3 : k ≠ m3.key := fun he => hPreSz.2 (by
            rw [he, ← hK3]
            exact hSz3)
          have hk4 : k ≠ m4.key := fun he => hPreSz.1 (by
            rw [he, ← hK4]
            exact hSz4)
          exact hFr k hk0 hk1 hk3 hk4
        · have hk3 : k ≠ m3.key := fun he => hNe165 (hPost3 a' (by rwa [hK3, ← he]))
          have hk4 : k ≠ m4.key := fun he => hNe82 (hPost4 a' (by rwa [hK4, ← he]))
          exact hFr k hk0 hk1 hk3 hk4
      · obtain ⟨hLen7, hSz3, hSz6, _, _, hDL3Mid, hDL6Mid, hFr36⟩ := hMode1Fr hBPos hM0
        obtain ⟨x0, x1, x2, x3, x4, x5, m6, rest7, hMs7⟩ := list_ge7 hLen7
        have hK6 : S.slots.key ⟨6, by omega⟩ = m6.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs7]
        have hQVNe6 : rewQuoteVault cfg0.data ≠ m6.key := fun he => by
          apply hNe6
          simp [hMs7, hOrEmpty0, he]
        have hPreMid : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ S.slots.inDirtySlots [0, 1, 3, 6] x →
            sMid.mem x = S.slots.sPre.mem x := fun x hxAcc hx =>
          hFr36 x hxAcc (fun ⟨sl, hMem, hNd, hIn⟩ => hx ⟨sl, by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem ⊢
            rcases hMem with h3 | h6
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr h6)), hNd, hIn⟩)
        have hPostOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ S.slots.inDirtySlots [0, 1, 3, 6] x →
            sPost.mem x = S.slots.sPre.mem x := fun x hxAcc hx => by
          have hNot01 : ¬ (x.toNat < STACK_MEM_HI.toNat ∨
              inSpan (dataPtr (S.slots.slotPtr 0)) 408 x ∨ inSpan (dataPtr (S.slots.slotPtr 1)) 112 x) := by
            rintro (hLt | hD0x | hD1x)
            · omega
            · exact hx ⟨⟨0, by omega⟩, by simp, S.nonDup ⟨0, by omega⟩, by
                unfold inSpan at hD0x
                unfold inSlotFull inSpanNat
                dsimp only
                rw [hSz0]
                have : (408 : UInt64).toNat = 408 := rfl
                omega⟩
            · exact hx ⟨⟨1, by omega⟩, by simp, S.nonDup ⟨1, by omega⟩, by
                unfold inSpan at hD1x
                unfold inSlotFull inSpanNat
                dsimp only
                rw [hSz1]
                have : (112 : UInt64).toNat = 112 := rfl
                omega⟩
          exact (hFrMidPost x hNot01).trans (hPreMid x hxAcc hx)
        have hFr : ∀ k, k ≠ m0.key → k ≠ m1.key → k ≠ m3.key → k ≠ m6.key →
            (commitTx c ms sg sPost).accts k = c.accts k :=
          fun k hk0 hk1 hk3 hk6 => accts_unchanged_of_accMem_dirty S hLive.1 hPostOut fun d hd _ => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl
            · exact fun he => hk0 (he.symm.trans hK0)
            · exact fun he => hk1 (he.symm.trans hK1)
            · exact fun he => hk3 (he.symm.trans hK3)
            · exact fun he => hk6 (he.symm.trans hK6)
        have hPost3 := hCpiSlotSize ⟨3, by omega⟩ (by
            dsimp only
            decide) (by
            dsimp only
            decide) 165 hDL3Mid hSz3
        have hPost6 := hCpiSlotSize ⟨6, by omega⟩ (by
            dsimp only
            decide) (by
            dsimp only
            decide) 165 hDL6Mid hSz6
        refine ⟨hFr _ hCfgNeQV.symm hQVNe1 hQVNe3 hQVNe6, fun k hk0 hk1 hPreSz => ?_,
          fun k a' hk0 hk1 hLk _ hNe165 => ?_⟩
        · have hk3 : k ≠ m3.key := fun he => hPreSz.2 (by
            rw [he, ← hK3]
            exact hSz3)
          have hk6 : k ≠ m6.key := fun he => hPreSz.2 (by
            rw [he, ← hK6]
            exact hSz6)
          exact hFr k hk0 hk1 hk3 hk6
        · have hk3 : k ≠ m3.key := fun he => hNe165 (hPost3 a' (by rwa [hK3, ← he]))
          have hk6 : k ≠ m6.key := fun he => hNe165 (hPost6 a' (by rwa [hK6, ← he]))
          exact hFr k hk0 hk1 hk3 hk6
  have hNe01 : m0.key ≠ m1.key := by
    rw [← hK0, ← hK1]
    exact S.key_ne (Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 1))
  have hRatePost := hRateRange hRateLo hRateHi
  refine ⟨m1.key, cfg', ep', hNe01, hEpKeyEq, hActPos, hSet0, hCfgLk, hEpLk,
    by rw [hCfgEq', ← hK0, rb0.owner_eq, hA0, hCfgOwn],
    by
      rw [hCfgEq', ← hK0, rb0.data_size_eq, hSz0]
      rfl,
    ?_, ?_,
    hCfgKeepU64 RewOff.minBatchQuote (by decide),
    hCfgKeepPk RewOff.quoteVault (by decide),
    hCfgKeepPk RewOff.targetEscrow (by decide),
    hAct0, hRatePost.1, hRatePost.2, hQpEq, hQpLe, hRollNat, hPendNat,
    by
      rw [hEpEq', ← hK1, rb1.owner_eq]
      rfl,
    by
      rw [hEpEq', ← hK1, rb1.data_size_eq, hSz1]
      rfl,
    ?_, ?_, hSet1,
    hEpKeepU64 EpochOff.epochId (by decide) (by decide) (Or.inl (by decide)),
    hEpKeepU64 EpochOff.quotePot (by decide) (by decide) (Or.inl (by decide)),
    hEpKeepU64 EpochOff.virtBids (by decide) (by decide) (Or.inl (by decide)),
    hEpKeepU64 EpochOff.totalBids (by decide) (by decide) (Or.inl (by decide)),
    hEpKeepU64 EpochOff.claimedBids (by decide) (by decide) (Or.inr (by decide)),
    hEpKeepU64 EpochOff.claimedQuote (by decide) (by decide) (Or.inr (by decide)),
    hCommitEq ▸ hFrameAll.1,
    fun k hk0 hk1 hs => hCommitEq ▸ hFrameAll.2.1 k hk0 hk1 hs,
    fun k a' hk0 hk1 hLk h82 h165 =>
      hCommitEq ▸ hFrameAll.2.2 k a' hk0 hk1 (hCommitEq ▸ hLk) h82 h165,
    ⟨by
       have hL0 := rb0.lamports_eq_read
       have hI0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
       dsimp only at hI0
       have hO72 : (S.slots.slotPtr 0 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 0).toNat + 72 :=
         u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
       have hEq : sPost.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) =
           S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) :=
         readU64_eq_of_memEqRange (by omega) fun x hx =>
           (hHdr01 ⟨0, by omega⟩ (Or.inl rfl) x (by
             unfold inSpan at hx ⊢
             dsimp only
             have : (8 : UInt64).toNat = 8 := rfl
             have : (88 : UInt64).toNat = 88 := rfl
             omega)).symm
       rw [hCfgEq', ← hK0, hL0, hEq, (S.facts 0 (by omega)).lamports, hA0],
     by
       have hL1 := rb1.lamports_eq_read
       have hI1 := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
       dsimp only at hI1
       have hO72 : (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 1).toNat + 72 :=
         u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
       have hEq : sPost.readU64 (S.slots.slotPtr 1 + ABI.accLamportsOffset) =
           S.slots.sPre.readU64 (S.slots.slotPtr 1 + ABI.accLamportsOffset) :=
         readU64_eq_of_memEqRange (by omega) fun x hx =>
           (hHdr01 ⟨1, by omega⟩ (Or.inr rfl) x (by
             unfold inSpan at hx ⊢
             dsimp only
             have : (8 : UInt64).toNat = 8 := rfl
             have : (88 : UInt64).toNat = 88 := rfl
             omega)).symm
       rw [hEpEq', ← hK1, hL1, hEq, (S.facts 1 (by omega)).lamports]
       rfl,
     by
       have hRb : rewPdaBump cfg'.data = sPost.readU8 (dataPtr (S.slots.slotPtr 0) + RewOff.pdaBump) := by
         rw [hCfgEq', ← hK0]
         exact slot_readU8_of_readback rb0 (by
           rw [hSz0]
           decide)
       have hPre := (S.facts 0 (by omega)).readU8 RewOff.pdaBump (by
         rw [hSz0]
         decide)
       rw [hA0] at hPre
       exact hRb.trans ((hCfgKeepByte 4 (by decide)).trans hPre),
     by
       have hRb : rewQuoteDecimals cfg'.data =
           sPost.readU8 (dataPtr (S.slots.slotPtr 0) + RewOff.quoteDecimals) := by
         rw [hCfgEq', ← hK0]
         exact slot_readU8_of_readback rb0 (by
           rw [hSz0]
           decide)
       have hPre := (S.facts 0 (by omega)).readU8 RewOff.quoteDecimals (by
         rw [hSz0]
         decide)
       rw [hA0] at hPre
       exact hRb.trans ((hCfgKeepByte 6 (by decide)).trans hPre),
     hCfgKeepPk RewOff.quoteMint (by decide)⟩⟩
  · have hRb : rewMagic cfg'.data = sPost.readU32 (dataPtr (S.slots.slotPtr 0) + RewOff.magic) := by
      rw [hCfgEq', ← hK0]
      exact slot_readU32_of_readback rb0 (by
        rw [hSz0]
        decide)
    have hPre := (S.facts 0 (by omega)).readU32 RewOff.magic (by
      rw [hSz0]
      decide)
    rw [hA0] at hPre
    have hEq : sPost.readU32 (dataPtr (S.slots.slotPtr 0) + RewOff.magic) =
        S.slots.sPre.readU32 (dataPtr (S.slots.slotPtr 0) + RewOff.magic) :=
      readU32_eq_of_memEqRange (by
        rw [show RewOff.magic = 0 from rfl, UInt64.add_zero]
        omega) fun x hx => by
        rw [show RewOff.magic = 0 from rfl, UInt64.add_zero] at hx
        unfold inSpan at hx
        have : (4 : UInt64).toNat = 4 := rfl
        have hD : x = dataPtr (S.slots.slotPtr 0) + UInt64.ofNat (x.toNat - (dataPtr (S.slots.slotPtr 0)).toNat) := by
          apply UInt64.toNat_inj.mp
          rw [u64_add_ofNat_toNat_noWrap (by omega)]
          omega
        rw [hD]
        exact hCfgKeepByte _ (by omega)
    exact hRb.trans (hEq.trans hPre)
  · have hRb : rewBurnMode cfg'.data = sPost.readU8 (dataPtr (S.slots.slotPtr 0) + RewOff.burnMode) := by
      rw [hCfgEq', ← hK0]
      exact slot_readU8_of_readback rb0 (by
        rw [hSz0]
        decide)
    have hPre := (S.facts 0 (by omega)).readU8 RewOff.burnMode (by
      rw [hSz0]
      decide)
    rw [hA0] at hPre
    exact hRb.trans ((hCfgKeepByte 5 (by decide)).trans hPre)
  · have hRb : epMagic ep'.data = sPost.readU32 (dataPtr (S.slots.slotPtr 1) + EpochOff.magic) := by
      rw [hEpEq', ← hK1]
      exact slot_readU32_of_readback rb1 (by
        rw [hSz1]
        decide)
    have hPre := (S.facts 1 (by omega)).readU32 EpochOff.magic (by
      rw [hSz1]
      decide)
    rw [hA1] at hPre
    have hEq : sPost.readU32 (dataPtr (S.slots.slotPtr 1) + EpochOff.magic) =
        S.slots.sPre.readU32 (dataPtr (S.slots.slotPtr 1) + EpochOff.magic) :=
      readU32_eq_of_memEqRange (by
        rw [show EpochOff.magic = 0 from rfl, UInt64.add_zero]
        omega) fun x hx => by
        rw [show EpochOff.magic = 0 from rfl, UInt64.add_zero] at hx
        unfold inSpan at hx
        have : (4 : UInt64).toNat = 4 := rfl
        have hD : x = dataPtr (S.slots.slotPtr 1) + UInt64.ofNat (x.toNat - (dataPtr (S.slots.slotPtr 1)).toNat) := by
          apply UInt64.toNat_inj.mp
          rw [u64_add_ofNat_toNat_noWrap (by omega)]
          omega
        rw [hD]
        exact hEpKeepByte _ (by omega) (by omega) (by omega)
    exact hRb.trans (hEq.trans hPre)
  · have hRb : epCfg ep'.data = readPubkey sPost (dataPtr (S.slots.slotPtr 1) + EpochOff.cfg) := by
      rw [hEpEq', ← hK1]
      exact slot_readPubkey_of_readback rb1 (by
        rw [hSz1]
        decide)
    have hPre := (S.facts 1 (by omega)).readPubkey EpochOff.cfg (by
      rw [hSz1]
      decide)
    rw [hA1] at hPre
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 1)) (b := EpochOff.cfg) (by
      have : EpochOff.cfg.toNat = 8 := rfl
      omega)
    have hEq : readPubkey sPost (dataPtr (S.slots.slotPtr 1) + EpochOff.cfg) =
        readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 1) + EpochOff.cfg) :=
      readPubkey_eq_of_memEqRange (by
        have : EpochOff.cfg.toNat = 8 := rfl
        omega) fun x hx => by
        unfold inSpan at hx
        have : (32 : UInt64).toNat = 32 := rfl
        have : EpochOff.cfg.toNat = 8 := rfl
        have hD : x = dataPtr (S.slots.slotPtr 1) + UInt64.ofNat (x.toNat - (dataPtr (S.slots.slotPtr 1)).toNat) := by
          apply UInt64.toNat_inj.mp
          rw [u64_add_ofNat_toNat_noWrap (by omega)]
          omega
        rw [hD]
        exact hEpKeepByte _ (by omega) (by omega) (by omega)
    exact hRb.trans (hEq.trans hPre)

end Percolator.Reward.Proofs
