import Percolator.Reward.Proofs.RewardGenesisSetup
import Percolator.Reward.Proofs.RewardSettleFwd
import Percolator.Reward.Proofs.RewardStartFundedReadback
import Percolator.Reward.Proofs.RewardSubmitBidFwd
import Percolator.Reward.Proofs.RewardBid

/-!
# Percolator.Reward.Proofs.RewardGenesisLifecycleNV

Connected 5-step Genesis-to-Claim non-vacuity witness (`RewardLedgerReachableNV`) exercising
REAL compiled `Percolator.RewardModule.dispatch` from `InitReward` genesis through a complete
positive-payout bidder lifecycle:
1. `c0 -> c1`: Op 0 (`InitReward`) genesis (`activeQuote = 0`, `lc_reach1`).
2. `c1 -> c2`: Op 1 (`StartEpoch`, `RewardFundedStartStep` fee-funded CPI, `activeQuote = 40_000`,
   `virtBids = 40_000`, `endSlot = 101`).
3. `c2 -> c3`: Op 2 (`SubmitBid`, `bid = 500 > 0`, escrow + receipt credited).
4. `c3 -> c4`: `RewardReachable.advanceSlot` (`slot: 1 -> 101 = endSlot`).
5. `c4 -> c5`: Op 3 (`SettleEpoch` via `settleEpochForwardLiveness_proved.1`, `totBids = 500 > 0`,
   `settled = 1`, `quotePaid = 493 > 0`, SPL Burn).
6. `c5 -> c6`: Op 4 (`ClaimQuote` via `reachableClaimQuoteForwardLiveness_proved`, `pay = 493 > 0`,
   receipt reaped, 100% rent refund, exact SPL debit/credit, `RewardReachable` + `RewardLedger`).

ZERO `Percolator.Core` imports!
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.RewardModule Percolator.Reward.Audit Percolator.Reward.Abi

private theorem hide_chain (x : Chain) {P : Prop} (h : ∀ c : Chain, c = x → P) : P := h x rfl

/-- Connected 5-step Genesis-to-Claim non-vacuity witness (`RewardLedgerReachableNV`):
    `InitReward` (`c1`) -> fee-funded `StartEpoch` (`c2`) -> `SubmitBid` (`c3`, `bid = 500`) ->
    `advanceSlot 101` (`c4`) -> `SettleEpoch` (`c5`, `totBids = 500`, `quotePaid = 493`) ->
    `ClaimQuote` (`c6`, `pay = 493 > 0`, receipt reaped, 100% rent refund, `RewardLedger`). -/
theorem rewardLedgerReachableNV_proved : RewardLedgerReachableNV := by
  obtain ⟨hLk1Cfg, hLk1Ep, hLk1Dex, hLk1Mkt, hLk1Dv, hLk1Qv, hLk1Rec, hLk1Bid, hLk1Src,
    hLk1Esc, hLk1Tm, hLk1Dst, hLk1Qm, hLk1AuthN, hLk1SplN⟩ := lc_c1_lookups
  obtain ⟨hC1Sz, hC1Mag, hC1Prog, hC1Dex, hC1Mkt, hC1QM, hC1QV, hC1Act0, hC1Roll0, hC1Min,
    hC1Rate, hC1EpId, hC1EpSl, hC1Pend0, hC1Bm0, hC1Bump, hC1QDec, hC1TDec, hC1TM, hC1TE,
    hC1TP, hC1MktId⟩ := lc_cfg1_facts
  obtain ⟨hEp1Sz, hEp1Mag, hMkt1Sz, hMkt1Mag, hMkt1Dex, hMkt1Id, hMkt1Rec, hMkt1Avail,
    hMkt1Stat, hQm1Own, hQv1Sz, hQv1Auth, hQv1Spl⟩ := lc_mkt_ep_facts
  obtain ⟨hRec1Sz, hRec1Mag0, hBid1Sz, hSrc1Sz, hSrc1Nat, hEsc1Sz, hEsc1Nat, hEsc1Spl0,
    hTm1Sz, hTm1Sup, hDst1Sz, hDst1Nat, hDst1Spl0, hQm1Sz, hIxSz, hIxOp2, hIxAmt500,
    hSplFacts3, hEsc1Ready, hTm1Ready, hQv1Ready, hQm1Ready, hDst1Ready⟩ := lc_spl_bid_facts
  let c1 := lcChain1
  refine hide_chain (runRewardWithCpi c1 rewPid
    (startEpochMetas rewCfgKey rewEpochKey rewDexKey rewMktKey rewAuthKey rewQuoteMintKey
      rewDexVaultKey rewQuoteVaultKey splTokenProgId rewPercProgKey)
    [] startEpochIx (fundedCreditCpi 40_000) [pubkeyToBytes rewPercProgKey]) fun c2 hc2 => ?_
  have hC2Slot : c2.slot = 1 :=
    (congrArg Chain.slot hc2).trans (lc_runRewardWithCpi_slot_eq c1 rewPid
      (startEpochMetas rewCfgKey rewEpochKey rewDexKey rewMktKey rewAuthKey rewQuoteMintKey
        rewDexVaultKey rewQuoteVaultKey splTokenProgId rewPercProgKey)
      [] startEpochIx (fundedCreditCpi 40_000) [pubkeyToBytes rewPercProgKey])
  obtain ⟨hStep2', cfg2, ep2, qv2, hCfg2Lk', hEp2Lk', hQv2Lk',
    hCfg2Own, hCfg2Sz, hCfg2Lam, hCfg2Mag, hCfg2Bump, hCfg2Bm, hCfg2QDec, hCfg2TDec,
    hCfg2QMint, hCfg2Qv, hCfg2TMint, hCfg2TEsc, hCfg2TProg, hCfg2Pend, hCfg2ActId, hCfg2ActEp,
    hCfg2ActPos, hCfg2Sum, hCfg2Min, hCfg2Rate,
    hQv2Own, hQv2Sz, hQv2Lam, hQv2Ex, hQv2Bytes, hQv2Spl,
    hEp2Own, hEp2Sz, hEp2Lam, hEp2Mag, hEp2Cfg, hEp2Set, hEp2Id, hEp2End, hEp2Qp,
    hEp2VbLo, hEp2VbHi, hEp2PosScale, hEp2Tb, hEp2Cb, hEp2Cq, hFrame2'⟩ :=
    startEpoch_funded_credit_fwd (c := c1) (rewPid := rewPid) (percProg := rewPercProgKey)
      (cfgKey := rewCfgKey) (epKey := rewEpochKey) (dex := rewDexKey) (mkt := rewMktKey)
      (rewAuth := rewAuthKey) (qMint := rewQuoteMintKey) (dexVault := rewDexVaultKey)
      (qVault := rewQuoteVaultKey) (cfg0 := lcCfg1) (ep0 := mkFreshEpochAcct)
      (dex0 := mkDexForReward) (mkt0 := lcMkt0) (dv0 := lcDexV0) (qv0 := lcQv0) (avail := 40_000)
      lc_step2_setup lc_step2_live
      hLk1Cfg hLk1Ep hLk1Dex hLk1Mkt hLk1Dv hLk1Qv
      (by decide) (by decide) (by decide)
      rfl hC1Sz hC1Mag hC1Prog hC1Dex hC1Mkt hC1QM hC1QV hC1Act0
      (hC1Min ▸ (by decide))
      (hC1Roll0 ▸ (by decide))
      (by
        rw [hC1Min, hC1Roll0]
        decide)
      (hC1Roll0 ▸ (by decide))
      (hC1Rate ▸ (by decide))
      (hC1Rate ▸ (by decide))
      (hC1EpId ▸ (by decide))
      (hC1EpSl ▸ (by decide))
      rfl hEp1Sz hEp1Mag rfl rfl hMkt1Sz rfl
      hMkt1Mag hMkt1Dex (hMkt1Id.trans hC1MktId.symm) hMkt1Rec hMkt1Avail (by decide) hMkt1Stat
      hQm1Own rfl rfl hQv1Sz rfl hQv1Auth (hQv1Spl ▸ (by decide))
      (hC1Bump.symm ▸ lc_pda_ready)
  have hStep2 : RewardFundedStartStep rewPid rewCfgKey c1 c2 := hc2.symm ▸ hStep2'
  have hCfg2Lk : c2.accts rewCfgKey = some cfg2 := hc2.symm ▸ hCfg2Lk'
  have hEp2Lk : c2.accts rewEpochKey = some ep2 := hc2.symm ▸ hEp2Lk'
  have hQv2Lk : c2.accts rewQuoteVaultKey = some qv2 := hc2.symm ▸ hQv2Lk'
  have hFrame2 : ∀ k, k ≠ rewCfgKey → k ≠ rewEpochKey → k ≠ rewQuoteVaultKey →
      c2.accts k = c1.accts k := hc2.symm ▸ hFrame2'
  have hReach2 : RewardReachable rewPid rewCfgKey c2 := RewardReachable.startEpochFunded lc_reach1 hStep2
  have ⟨hEp2Qp40, hEp2Vb40⟩ := hEp2PosScale (hC1Rate ▸ rfl) (hC1Roll0 ▸ (by decide))
  have hEp2QpV : epQuotePot ep2.data = 40_000 := hEp2Qp40.trans (hC1Roll0 ▸ rfl)
  have hEp2VbV : epVirtBids ep2.data = 40_000 := hEp2Vb40.trans (hC1Roll0 ▸ rfl)
  have hCfg2Act40 : rewActiveQuote cfg2.data = 40_000 := hEp2Qp.symm.trans hEp2QpV
  have hCfg2Roll0 : rewRolloverQuote cfg2.data = 0 := by
    rw [hCfg2Act40, hC1Roll0] at hCfg2Sum
    exact UInt64.toNat_inj.mp (by omega)
  have hEp2End101 : epEndSlot ep2.data = 101 := hEp2End.trans (hC1EpSl ▸ rfl)
  have hCfg2Pend0 : rewPendingClaims cfg2.data = 0 := hCfg2Pend.trans hC1Pend0
  have hCfg2Bm0 : rewBurnMode cfg2.data = 0 := hCfg2Bm.trans hC1Bm0
  have hCfg2BumpV : rewPdaBump cfg2.data = rewBump := hCfg2Bump.trans hC1Bump
  have hCfg2QDecV : rewQuoteDecimals cfg2.data = 6 := hCfg2QDec.trans hC1QDec
  have hCfg2TDecV : rewTargetDecimals cfg2.data = 6 := hCfg2TDec.trans hC1TDec
  have hCfg2TMintV : rewTargetMint cfg2.data = rewTargetMintKey := hCfg2TMint.trans hC1TM
  have hCfg2TEscV : rewTargetEscrow cfg2.data = rewTargetEscrowKey := hCfg2TEsc.trans hC1TE
  have hCfg2TProgV : rewTargetTokProg cfg2.data = splTokenProgId := hCfg2TProg.trans hC1TP
  have hCfg2RateV : rewReserveRate cfg2.data = 1_000_000 := hCfg2Rate.trans hC1Rate
  have hRec2Lk : c2.accts rewReceiptKey = some lcFreshRec :=
    (hFrame2 _ (by decide) (by decide) (by decide)).trans hLk1Rec
  have hBid2Lk : c2.accts rewBidderKey = some lcBid0 :=
    (hFrame2 _ (by decide) (by decide) (by decide)).trans hLk1Bid
  have hSrc2Lk : c2.accts rewBidderTargetTokKey = some lcBidTok0 :=
    (hFrame2 _ (by decide) (by decide) (by decide)).trans hLk1Src
  have hEsc2Lk : c2.accts rewTargetEscrowKey = some lcEsc0 :=
    (hFrame2 _ (by decide) (by decide) (by decide)).trans hLk1Esc
  have hTm2Lk : c2.accts rewTargetMintKey = some lcTargetMint0 :=
    (hFrame2 _ (by decide) (by decide) (by decide)).trans hLk1Tm
  have hDst2Lk : c2.accts rewBidderQuoteTokKey = some lcDst0 :=
    (hFrame2 _ (by decide) (by decide) (by decide)).trans hLk1Dst
  have hQm2Lk : c2.accts rewQuoteMintKey = some lcQMint0 :=
    (hFrame2 _ (by decide) (by decide) (by decide)).trans hLk1Qm
  have hSpl2N : c2.accts splTokenProgId = none :=
    (hFrame2 _ (by decide) (by decide) (by decide)).trans hLk1SplN
  have hAuth2N : c2.accts rewAuthKey = none :=
    (hFrame2 _ (by decide) (by decide) (by decide)).trans hLk1AuthN
  have hSetup3 : LocalTxSetup c2 lcBidMetas [rewBidderKey, rewReceiptKey] lcBidIx rewPid := by
    refine LocalTxSetup.ofLookups ?_ (by decide) (hIxSz ▸ (by decide)) (by decide)
    intro m hm a hLk
    simp only [lcBidMetas, submitBidMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases Option.some.inj (hLk.symm.trans hCfg2Lk)
      rw [hCfg2Sz]
      decide
    · cases Option.some.inj (hLk.symm.trans hEp2Lk)
      rw [hEp2Sz]
      decide
    · cases Option.some.inj (hLk.symm.trans hRec2Lk)
      rw [hRec1Sz]
      decide
    · cases Option.some.inj (hLk.symm.trans hBid2Lk)
      rw [hBid1Sz]
      decide
    · cases Option.some.inj (hLk.symm.trans hSrc2Lk)
      rw [hSrc1Sz]
      decide
    · cases Option.some.inj (hLk.symm.trans hEsc2Lk)
      rw [hEsc1Sz]
      decide
    · cases Option.some.inj (hLk.symm.trans hTm2Lk)
      rw [hTm1Sz]
      decide
    · rw [hSpl2N] at hLk
      cases hLk
  have hSplLive3 : RewardSplLive c2 lcBidMetas := by
    refine ⟨fun k hk a hLk => ?_, fun k hk a hLk _ hS hN => ?_⟩
    · simp [metaIsWritable, lcBidMetas, submitBidMetas] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · cases Option.some.inj (hLk.symm.trans hEp2Lk)
        rw [hEp2Lam]
        decide
      · cases Option.some.inj (hLk.symm.trans hRec2Lk)
        decide
      · cases Option.some.inj (hLk.symm.trans hSrc2Lk)
        decide
      · cases Option.some.inj (hLk.symm.trans hEsc2Lk)
        decide
    · simp [metaIsWritable, lcBidMetas, submitBidMetas] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · cases Option.some.inj (hLk.symm.trans hEp2Lk)
        exact absurd (hEp2Sz ▸ hS) (by decide)
      · cases Option.some.inj (hLk.symm.trans hRec2Lk)
        exact absurd (hRec1Sz ▸ hS) (by decide)
      · cases Option.some.inj (hLk.symm.trans hSrc2Lk)
        exact absurd hSrc1Nat hN
      · cases Option.some.inj (hLk.symm.trans hEsc2Lk)
        exact absurd hEsc1Nat hN
  have hBidOk : rewardOk c2 rewPid lcBidMetas [rewBidderKey, rewReceiptKey] lcBidIx = true :=
    submitBid_fresh_ok (c := c2) (pid := rewPid) (cfgKey := rewCfgKey) (epKey := rewEpochKey)
      (recKey := rewReceiptKey) (bidderKey := rewBidderKey) (srcKey := rewBidderTargetTokKey)
      (escKey := rewTargetEscrowKey) (tMintKey := rewTargetMintKey)
      (cfg0 := cfg2) (ep0 := ep2) (rec0 := lcFreshRec) (src0 := lcBidTok0)
      (esc0 := lcEsc0) (tm0 := lcTargetMint0) (amount := 500)
      lcBidMetas [rewBidderKey, rewReceiptKey] lcBidIx
      rfl rfl hIxSz hIxOp2 hIxAmt500 (by decide)
      hSetup3 hCfg2Lk hEp2Lk hRec2Lk hSrc2Lk hEsc2Lk hTm2Lk rfl rfl
      hCfg2Own hCfg2Sz hCfg2Mag hCfg2ActPos hCfg2ActEp hCfg2TEscV hCfg2TMintV hCfg2TProgV
      hEp2Own hEp2Sz hEp2Mag hEp2Cfg hEp2Set
      (by
        rw [hC2Slot, hEp2End101]
        decide)
      rfl hRec1Sz hRec1Mag0 (hCfg2TDecV.symm ▸ hSplFacts3)
      (by
        rw [hEp2Tb]
        decide)
      (by
        rw [hEp2Tb, hEp2VbV]
        decide)
  refine hide_chain (runReward c2 rewPid lcBidMetas [rewBidderKey, rewReceiptKey] lcBidIx) fun c3 hc3 => ?_
  have hBidNeQV : lcBidMetas[4]?.map TxAccMeta.key ≠ some (rewQuoteVault (c2.acctOrEmpty rewCfgKey).data) := by
    rw [Chain.acctOrEmpty, hCfg2Lk]
    dsimp only
    rw [hCfg2Qv]
    decide
  have hStep3 : RewardOpStep rewPid rewCfgKey c2 c3 :=
    ⟨lcBidMetas, [rewBidderKey, rewReceiptKey], lcBidIx, hSetup3, hSplLive3, by decide,
      hIxSz ▸ (by decide), rfl, Or.inr (Or.inl hIxOp2), fun _ => hBidNeQV,
      fun h3 => absurd (hIxOp2.symm.trans h3) (by decide), hBidOk, hc3⟩
  have hReach3 : RewardReachable rewPid rewCfgKey c3 := RewardReachable.step hReach2 hStep3
  have hC3Slot : c3.slot = 1 :=
    (congrArg Chain.slot hc3).trans
      ((lc_runReward_meta_eq c2 rewPid lcBidMetas [rewBidderKey, rewReceiptKey] lcBidIx).1.trans hC2Slot)
  obtain ⟨epK3, recK3, _, escK3, ep3, rec3, amt3,
    _, _, _, _, hNeEpRec3, _, hEscK3Eq, _, _, hEpK3Eq, _, _, _, _, _, hRec2Sz,
    hEp3Lk, hRec3Lk, hEp3Own, hEp3Sz, hEp3Mag, hEp3Cfg, hEp3Set, _, hEp3Qp, hEp3Vb,
    hEp3Cb, hEp3Cq, hEp3Tb, _, hRec3Own, hRec3Sz, hRec3Mag, hRec3Cfg, hRec3Ep, _,
    hRec3Amt, _, _, hEsc3Sz, _, hEp3Lam, hRec3Lam, hEp3End, hEsc3Extra⟩ :=
    submitBid_ledger_step hSetup3 hSplLive3 (by decide) (hIxSz ▸ (by decide)) hIxOp2 rfl hBidNeQV hBidOk
  obtain ⟨_, _, _, _, _, _, _, _, _, ep3b, rec3b, hMsEq3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, ⟨esc3, hEsc3Lk, _, hEsc3Spl⟩, hEp3bLk, hRec3bLk, hEp3bTb, _, _, _, _,
    hRec3bBid, _, _, _, hFrame3b⟩ :=
    submitBidTransfersEscrowAndCreditsReceipt_proved c2 rewPid lcBidMetas [rewBidderKey, rewReceiptKey] lcBidIx
      hSetup3 hSplLive3 (by decide) (hIxSz ▸ (by decide)) hIxOp2 hBidOk
  rw [← hc3] at hEp3Lk hRec3Lk hEsc3Sz hEsc3Extra hEsc3Lk hEp3bLk hRec3bLk hFrame3b
  simp only [lcBidMetas, submitBidMetas, List.cons.injEq] at hMsEq3
  rcases hMsEq3 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hEpK3 : epK3 = rewEpochKey := by
    dsimp only at hEpK3Eq
    rw [Chain.acctOrEmpty, hCfg2Lk] at hEpK3Eq
    exact hEpK3Eq.trans hCfg2ActEp
  subst hEpK3
  have hEscK3 : escK3 = rewTargetEscrowKey := by
    dsimp only at hEscK3Eq
    rw [Chain.acctOrEmpty, hCfg2Lk] at hEscK3Eq
    exact hEscK3Eq.trans hCfg2TEscV
  subst hEscK3
  rcases Option.some.inj (hEp3Lk.symm.trans hEp3bLk) with rfl
  have hEp3Tb500 : epTotalBids ep3.data = 500 := by
    rw [Chain.acctOrEmpty, hEp2Lk] at hEp3bTb
    rw [hEp3bTb, hEp2Tb, hIxAmt500]
    rfl
  have hAmt3Eq : amt3 = 500 := by
    rw [Chain.acctOrEmpty, hEp2Lk] at hEp3Tb
    rw [hEp2Tb] at hEp3Tb
    have h1 : (0 : UInt64) + amt3 = 500 := hEp3Tb.symm.trans hEp3Tb500
    simpa using h1
  have hRecK3 : recK3 = rewReceiptKey := Classical.byContradiction fun hNe => by
    have hNeEsc : recK3 ≠ rewTargetEscrowKey := fun hE => by
      subst hE
      rw [Chain.acctOrEmpty, hEsc2Lk] at hRec2Sz
      exact absurd (hEsc1Sz ▸ hRec2Sz) (by decide)
    have hNeSrc : recK3 ≠ rewBidderTargetTokKey := fun hE => by
      subst hE
      rw [Chain.acctOrEmpty, hSrc2Lk] at hRec2Sz
      exact absurd (hSrc1Sz ▸ hRec2Sz) (by decide)
    have hC2 : c2.accts recK3 = some rec3 := (hFrame3b recK3 hNeEpRec3.symm hNe hNeSrc hNeEsc).symm.trans hRec3Lk
    have hNeCfg : recK3 ≠ rewCfgKey := fun hE => by
      subst hE
      have h1 := Option.some.inj (hC2.symm.trans hCfg2Lk)
      rw [h1, hCfg2Sz] at hRec3Sz
      exact absurd hRec3Sz (by decide)
    have hNeQv : recK3 ≠ rewQuoteVaultKey := fun hE => by
      subst hE
      have h1 := Option.some.inj (hC2.symm.trans hQv2Lk)
      rw [h1, hQv2Sz] at hRec3Sz
      exact absurd hRec3Sz (by decide)
    have hC1 : c1.accts recK3 = some rec3 := (hFrame2 recK3 hNeCfg hNeEpRec3.symm hNeQv).symm.trans hC2
    exact lc_c1_no_magic_bid hC1 hRec3Sz hRec3Mag
  subst hRecK3
  rcases Option.some.inj (hRec3Lk.symm.trans hRec3bLk) with rfl
  have hRec3Amt500 : bidAmount rec3.data = 500 := by
    rw [Chain.acctOrEmpty, hRec2Lk, hAmt3Eq] at hRec3Amt
    simpa [hRec1Mag0] using hRec3Amt
  have hEp3OwnV : ep3.owner = rewPid := by
    rw [Chain.acctOrEmpty, hEp2Lk] at hEp3Own
    exact hEp3Own.trans hEp2Own
  have hEp3LamV : ep3.lamports = 1_000 := by
    rw [Chain.acctOrEmpty, hEp2Lk] at hEp3Lam
    exact hEp3Lam.trans hEp2Lam
  have hRec3LamV : rec3.lamports = 5_000 := by
    rw [Chain.acctOrEmpty, hRec2Lk] at hRec3Lam
    exact hRec3Lam
  have hEp3MagV : epMagic ep3.data = MAGIC_EPOCH := by
    rw [Chain.acctOrEmpty, hEp2Lk] at hEp3Mag
    exact hEp3Mag.trans hEp2Mag
  have hEp3CfgV : epCfg ep3.data = rewCfgKey := by
    rw [Chain.acctOrEmpty, hEp2Lk] at hEp3Cfg
    exact hEp3Cfg.trans hEp2Cfg
  have hEp3Set0 : epSettled ep3.data = 0 := by
    rw [Chain.acctOrEmpty, hEp2Lk] at hEp3Set
    exact hEp3Set.trans hEp2Set
  have hEp3Qp40 : epQuotePot ep3.data = 40_000 := by
    rw [Chain.acctOrEmpty, hEp2Lk] at hEp3Qp
    exact hEp3Qp.trans hEp2QpV
  have hEp3Vb40 : epVirtBids ep3.data = 40_000 := by
    rw [Chain.acctOrEmpty, hEp2Lk] at hEp3Vb
    exact hEp3Vb.trans hEp2VbV
  have hEp3End101 : epEndSlot ep3.data = 101 := by
    rw [Chain.acctOrEmpty, hEp2Lk] at hEp3End
    exact hEp3End.trans hEp2End101
  have hEp3Cq0 : epClaimedQuote ep3.data = 0 := by
    rw [Chain.acctOrEmpty, hEp2Lk] at hEp3Cq
    exact hEp3Cq.trans hEp2Cq
  have ⟨hEsc3Own, hEsc3LamNe, hEsc3Ex, hEsc3Bytes⟩ := hEsc3Extra esc3 hEsc3Lk
  have hEsc3Ready : RewSplSrcReady esc3 rewTargetMintKey rewAuthKey := by
    rw [Chain.acctOrEmpty, hEsc2Lk] at hEsc3Own hEsc3Ex hEsc3Bytes
    exact lc_splSrcReady_of_bytes_eq hEsc1Ready hEsc3Own
      ((hEsc3Sz esc3 hEsc3Lk).trans hEsc1Sz.symm) hEsc3LamNe hEsc3Ex hEsc3Bytes
  have hEsc3Spl500 : esc3.splAmount = 500 := by
    rw [Chain.acctOrEmpty, hEsc2Lk] at hEsc3Spl
    rw [hEsc3Spl, hEsc1Spl0, hIxAmt500]
    rfl
  have hCfg3Lk : c3.accts rewCfgKey = some cfg2 :=
    (hFrame3b _ (by decide) (by decide) (by decide) (by decide)).trans hCfg2Lk
  have hQv3Lk : c3.accts rewQuoteVaultKey = some qv2 :=
    (hFrame3b _ (by decide) (by decide) (by decide) (by decide)).trans hQv2Lk
  have hBid3Lk : c3.accts rewBidderKey = some lcBid0 :=
    (hFrame3b _ (by decide) (by decide) (by decide) (by decide)).trans hBid2Lk
  have hDst3Lk : c3.accts rewBidderQuoteTokKey = some lcDst0 :=
    (hFrame3b _ (by decide) (by decide) (by decide) (by decide)).trans hDst2Lk
  have hQm3Lk : c3.accts rewQuoteMintKey = some lcQMint0 :=
    (hFrame3b _ (by decide) (by decide) (by decide) (by decide)).trans hQm2Lk
  have hTm3Lk : c3.accts rewTargetMintKey = some lcTargetMint0 :=
    (hFrame3b _ (by decide) (by decide) (by decide) (by decide)).trans hTm2Lk
  have hAuth3N : c3.accts rewAuthKey = none :=
    (hFrame3b _ (by decide) (by decide) (by decide) (by decide)).trans hAuth2N
  have hSpl3N : c3.accts splTokenProgId = none :=
    (hFrame3b _ (by decide) (by decide) (by decide) (by decide)).trans hSpl2N
  let c4 : Chain := { c3 with slot := 101 }
  have hReach4 : RewardReachable rewPid rewCfgKey c4 :=
    RewardReachable.advanceSlot 101 hReach3 (hC3Slot ▸ (by decide))
  have hSetup5 : LocalTxSetup c4 lcSettleMetas [] settleEpochIx rewPid := by
    refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
    intro m hm a hLk
    simp only [lcSettleMetas, settleEpochMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · cases Option.some.inj (hLk.symm.trans hCfg3Lk)
      rw [hCfg2Sz]
      decide
    · cases Option.some.inj (hLk.symm.trans hEp3Lk)
      rw [hEp3Sz]
      decide
    · rw [hAuth3N] at hLk
      cases hLk
    · cases Option.some.inj (hLk.symm.trans hEsc3Lk)
      rw [hEsc3Sz esc3 hEsc3Lk]
      decide
    · cases Option.some.inj (hLk.symm.trans hTm3Lk)
      rw [hTm1Sz]
      decide
    · rw [hSpl3N] at hLk
      cases hLk
  have hSplLive5 : RewardSplLive c4 lcSettleMetas := by
    refine ⟨fun k hk a hLk => ?_, fun k hk a hLk _ hS hN => ?_⟩
    · simp [metaIsWritable, lcSettleMetas, settleEpochMetas] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · cases Option.some.inj (hLk.symm.trans hCfg3Lk)
        rw [hCfg2Lam]
        decide
      · cases Option.some.inj (hLk.symm.trans hEp3Lk)
        rw [hEp3LamV]
        decide
      · cases Option.some.inj (hLk.symm.trans hEsc3Lk)
        exact hEsc3LamNe
      · cases Option.some.inj (hLk.symm.trans hTm3Lk)
        decide
    · simp [metaIsWritable, lcSettleMetas, settleEpochMetas] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · cases Option.some.inj (hLk.symm.trans hCfg3Lk)
        exact absurd (hCfg2Sz ▸ hS) (by decide)
      · cases Option.some.inj (hLk.symm.trans hEp3Lk)
        exact absurd (hEp3Sz ▸ hS) (by decide)
      · cases Option.some.inj (hLk.symm.trans hEsc3Lk)
        exact absurd hEsc3Ready.2.2.2.2.2.2.1 hN
      · cases Option.some.inj (hLk.symm.trans hTm3Lk)
        exact absurd (hTm1Sz ▸ hS) (by decide)
  have hSettleQp493 : settleQpU64 ep3 = 493 := by
    unfold settleQpU64 epochQuotePaidNat
    rw [hEp3Qp40, hEp3Tb500, hEp3Vb40]
    decide
  have hPre5 : SettlePreReady c4 rewPid rewCfgKey rewEpochKey rewTargetEscrowKey rewTargetMintKey cfg2 ep3 :=
    ⟨hCfg3Lk, hEp3Lk, hCfg2Own, hCfg2Sz, hCfg2Lam ▸ (by decide),
      hEp3OwnV, hEp3Sz, hEp3LamV ▸ (by decide),
      hCfg2Mag, hEp3MagV, hEp3CfgV, hCfg2ActPos, hCfg2ActEp.symm, hEp3Set0,
      (by
        dsimp only [c4]
        rw [hEp3End101]
        decide), hCfg2TEscV.symm, hCfg2TMintV.symm, hCfg2TProgV.symm,
      by
        rw [hEp3Tb500, hEp3Vb40]
        decide,
      by
        rw [hCfg2Roll0, hEp3Qp40, hSettleQp493]
        decide,
      by
        rw [hCfg2Pend0, hSettleQp493]
        decide⟩
  obtain ⟨hSettleOk, hPostBook5, hBurn5, _⟩ :=
    settleEpochForwardLiveness_proved.1 c4 rewPid rewCfgKey rewEpochKey rewAuthKey
      rewTargetEscrowKey rewTargetMintKey cfg2 ep3 esc3 lcTargetMint0
      hSetup5 hSplLive5.1 hPre5 hCfg2Bm0
      (fun _ => ⟨hEsc3Lk, hTm3Lk, hCfg2BumpV ▸ lc_pda_ready, hEsc3Ready,
        hCfg2TDecV.symm ▸ hTm1Ready,
        by
          rw [hEp3Tb500, hEsc3Spl500]
          decide,
        by
          rw [hEp3Tb500, hTm1Sup]
          decide⟩)
  have hCfg4Lk : c4.accts rewCfgKey = some cfg2 := hCfg3Lk
  refine hide_chain (runReward c4 rewPid lcSettleMetas [] settleEpochIx) fun c5 hc5 => ?_
  have hSettleNe4 : lcSettleMetas[4]?.map TxAccMeta.key ≠ some (rewQuoteVault (c4.acctOrEmpty rewCfgKey).data) := by
    rw [Chain.acctOrEmpty, hCfg4Lk]
    dsimp only
    rw [hCfg2Qv]
    decide
  have hSettleNe6 : lcSettleMetas[6]?.map TxAccMeta.key ≠ some (rewQuoteVault (c4.acctOrEmpty rewCfgKey).data) := by
    rw [Chain.acctOrEmpty, hCfg4Lk]
    dsimp only
    rw [hCfg2Qv]
    decide
  have hStep5 : RewardOpStep rewPid rewCfgKey c4 c5 :=
    ⟨lcSettleMetas, [], settleEpochIx, hSetup5, hSplLive5, by decide, by decide, rfl,
      Or.inr (Or.inr (Or.inl rfl)), fun h2 => absurd h2 (by decide),
      fun _ => ⟨hSettleNe4, hSettleNe6⟩, hSettleOk, hc5⟩
  have hReach5 : RewardReachable rewPid rewCfgKey c5 := RewardReachable.step hReach4 hStep5
  obtain ⟨tracked5, hLed5⟩ := rewardLedgerReachable_proved.1 rewPid rewCfgKey c5 hReach5
  obtain ⟨_, _, _, _, _, _, hFrame5⟩ := hBurn5 (hEp3Tb500 ▸ (by decide))
  obtain ⟨epK5, cfg5, ep5, _, hEpK5Eq, _, _, hCfg5Lk, hEp5Lk,
    _, hCfg5Sz, _, _, _, hCfg5Qv, _, _, _, _, _, _, hCfg5RollNat, _,
    _, hEp5Sz, _, _, hEp5Set1, _, hEp5Qp, hEp5Vb, hEp5Tb, _, hEp5Cq,
    _, _, _, hCfg5Lam, hEp5Lam, hCfg5Bump, hCfg5QDec, hCfg5QMint⟩ :=
    settleEpoch_ledger_step hSetup5 hSplLive5 (by decide) (by decide) rfl rfl
      hSettleNe4 hSettleNe6 hSettleOk hCfg3Lk hCfg2Own hCfg2Sz
      (hCfg2RateV ▸ (by decide)) (hCfg2RateV ▸ (by decide))
      (by
        rw [hCfg2Qv, hCfg2TEscV]
        decide)
      (hCfg2Qv ▸ (by decide))
      (fun _ => by
        rw [hCfg2ActEp, hCfg2Qv]
        decide)
  rw [← hc5] at hPostBook5 hFrame5 hCfg5Lk hEp5Lk
  have hEpK5 : epK5 = rewEpochKey := hEpK5Eq.trans hCfg2ActEp
  subst hEpK5
  have hRec5Lk : c5.accts rewReceiptKey = some rec3 :=
    (hFrame5 _ (by decide) (by decide) (by decide) (by decide)).trans hRec3Lk
  have hBid5Lk : c5.accts rewBidderKey = some lcBid0 :=
    (hFrame5 _ (by decide) (by decide) (by decide) (by decide)).trans hBid3Lk
  have hQv5Lk : c5.accts rewQuoteVaultKey = some qv2 :=
    (hFrame5 _ (by decide) (by decide) (by decide) (by decide)).trans hQv3Lk
  have hDst5Lk : c5.accts rewBidderQuoteTokKey = some lcDst0 :=
    (hFrame5 _ (by decide) (by decide) (by decide) (by decide)).trans hDst3Lk
  have hQm5Lk : c5.accts rewQuoteMintKey = some lcQMint0 :=
    (hFrame5 _ (by decide) (by decide) (by decide) (by decide)).trans hQm3Lk
  have hAuth5N : c5.accts rewAuthKey = none :=
    (hFrame5 _ (by decide) (by decide) (by decide) (by decide)).trans hAuth3N
  have hSpl5N : c5.accts splTokenProgId = none :=
    (hFrame5 _ (by decide) (by decide) (by decide) (by decide)).trans hSpl3N
  have hSetup6 : LocalTxSetup c5 lcClaimMetas [rewBidderKey] claimQuoteIx rewPid := by
    refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
    intro m hm a hLk
    simp only [lcClaimMetas, claimQuoteMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases Option.some.inj (hLk.symm.trans hCfg5Lk)
      rw [hCfg5Sz]
      decide
    · cases Option.some.inj (hLk.symm.trans hEp5Lk)
      rw [hEp5Sz]
      decide
    · cases Option.some.inj (hLk.symm.trans hRec5Lk)
      rw [hRec3Sz]
      decide
    · cases Option.some.inj (hLk.symm.trans hBid5Lk)
      rw [hBid1Sz]
      decide
    · rw [hAuth5N] at hLk
      cases hLk
    · cases Option.some.inj (hLk.symm.trans hQv5Lk)
      rw [hQv2Sz]
      decide
    · cases Option.some.inj (hLk.symm.trans hDst5Lk)
      rw [hDst1Sz]
      decide
    · cases Option.some.inj (hLk.symm.trans hQm5Lk)
      rw [hQm1Sz]
      decide
    · rw [hSpl5N] at hLk
      cases hLk
  have hEp5Qp40 : epQuotePot ep5.data = 40_000 := by
    rw [Chain.acctOrEmpty, hEp3Lk] at hEp5Qp
    exact hEp5Qp.trans hEp3Qp40
  have hEp5Tb500 : epTotalBids ep5.data = 500 := by
    rw [Chain.acctOrEmpty, hEp3Lk] at hEp5Tb
    exact hEp5Tb.trans hEp3Tb500
  have hEp5Vb40 : epVirtBids ep5.data = 40_000 := by
    rw [Chain.acctOrEmpty, hEp3Lk] at hEp5Vb
    exact hEp5Vb.trans hEp3Vb40
  have hEp5Cq0 : epClaimedQuote ep5.data = 0 := by
    rw [Chain.acctOrEmpty, hEp3Lk] at hEp5Cq
    exact hEp5Cq.trans hEp3Cq0
  have hPay493 : claimPayU64 ep5 rec3 = 493 := by
    unfold claimPayU64 batchPayoutNat
    rw [hEp5Qp40, hRec3Amt500, hEp5Tb500, hEp5Vb40]
    decide
  have hCfg5RollLt : (rewRolloverQuote cfg5.data).toNat ≤ 40_000 := by
    rw [Chain.acctOrEmpty, hEp3Lk] at hCfg5RollNat
    rw [hCfg2Roll0, hEp3Qp40] at hCfg5RollNat
    rw [hCfg5RollNat]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.sub_le _ _) _) (by decide)
  have hQv2Ready : RewSplSrcReady qv2 rewQuoteMintKey rewAuthKey :=
    lc_splSrcReady_of_bytes_eq hQv1Ready hQv2Own (hQv2Sz.trans hQv1Sz.symm)
      (hQv2Lam ▸ (by decide)) hQv2Ex hQv2Bytes
  have hSplLive6 : RewardSplLive c5 lcClaimMetas := by
    refine ⟨fun k hk a hLk => ?_, fun k hk a hLk _ hS hN => ?_⟩
    · simp [metaIsWritable, lcClaimMetas, claimQuoteMetas] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
      · cases Option.some.inj (hLk.symm.trans hCfg5Lk)
        rw [hCfg5Lam, hCfg2Lam]
        decide
      · cases Option.some.inj (hLk.symm.trans hEp5Lk)
        rw [hEp5Lam, Chain.acctOrEmpty, hEp3Lk, hEp3LamV]
        decide
      · cases Option.some.inj (hLk.symm.trans hRec5Lk)
        rw [hRec3LamV]
        decide
      · cases Option.some.inj (hLk.symm.trans hBid5Lk)
        decide
      · cases Option.some.inj (hLk.symm.trans hQv5Lk)
        rw [hQv2Lam]
        decide
      · cases Option.some.inj (hLk.symm.trans hDst5Lk)
        decide
    · simp [metaIsWritable, lcClaimMetas, claimQuoteMetas] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
      · cases Option.some.inj (hLk.symm.trans hCfg5Lk)
        exact absurd (hCfg5Sz ▸ hS) (by decide)
      · cases Option.some.inj (hLk.symm.trans hEp5Lk)
        exact absurd (hEp5Sz ▸ hS) (by decide)
      · cases Option.some.inj (hLk.symm.trans hRec5Lk)
        exact absurd (hRec3Sz ▸ hS) (by decide)
      · cases Option.some.inj (hLk.symm.trans hBid5Lk)
        exact absurd (hBid1Sz ▸ hS) (by decide)
      · cases Option.some.inj (hLk.symm.trans hQv5Lk)
        exact absurd hQv2Ready.2.2.2.2.2.2.1 hN
      · cases Option.some.inj (hLk.symm.trans hDst5Lk)
        exact absurd hDst1Nat hN
  have hClaimPost : ClaimQuotePostOk c5 rewPid rewCfgKey rewEpochKey rewReceiptKey rewBidderKey
      rewAuthKey rewQuoteVaultKey rewBidderQuoteTokKey rewQuoteMintKey cfg5 ep5 rec3 lcBid0 qv2 lcDst0 :=
    reachableClaimQuoteForwardLiveness_proved c5 rewPid rewCfgKey rewEpochKey rewReceiptKey rewBidderKey
      rewAuthKey rewQuoteVaultKey rewBidderQuoteTokKey rewQuoteMintKey
      cfg5 ep5 rec3 lcBid0 qv2 lcDst0 lcQMint0
      hReach5 hSetup6 hSplLive6.1
      ⟨hCfg5Lk, hEp5Lk, hRec5Lk, hBid5Lk, hQv5Lk, hDst5Lk, hQm5Lk⟩
      ⟨by
        rw [hCfg5Lam, hCfg2Lam]
        decide,
        by
          rw [hEp5Lam, Chain.acctOrEmpty, hEp3Lk, hEp3LamV]
          decide,
        by decide, hRec3Own, hRec3Sz, hRec3Mag, hRec3Cfg, hRec3Ep, hRec3bBid, hEp5Set1,
        (hCfg5Qv.trans hCfg2Qv).symm, (hCfg5QMint.trans hCfg2QMint).symm, rfl, hQv2Own⟩
      ⟨by
        have hDustLe : (claimDustU64 ep5 rec3).toNat ≤ 40_000 := by
          unfold claimDustU64
          split
          · obtain ⟨_, ep5b, _, hEp5bLk, _, hQp5b, _, _, _, _⟩ := hPostBook5
            rcases Option.some.inj (hEp5Lk.symm.trans hEp5bLk) with rfl
            rw [hQp5b, hSettleQp493, hEp5Cq0, hPay493]
            decide
          · decide
        exact Nat.lt_of_le_of_lt (Nat.add_le_add hCfg5RollLt hDustLe) (by decide),
        hRec3LamV ▸ (by decide)⟩
      (fun _ => ⟨(hCfg5Bump.trans hCfg2BumpV) ▸ lc_pda_ready, hQv2Ready,
        (hCfg5QDec.trans hCfg2QDecV).symm ▸ hQm1Ready, hDst1Ready,
        by
          rw [hDst1Spl0, hPay493]
          decide⟩)
  refine hide_chain (runReward c5 rewPid lcClaimMetas [rewBidderKey] claimQuoteIx) fun c6 hc6 => ?_
  have hStep6 : RewardOpStep rewPid rewCfgKey c5 c6 :=
    ⟨lcClaimMetas, [rewBidderKey], claimQuoteIx, hSetup6, hSplLive6, by decide, by decide, rfl,
      Or.inr (Or.inr (Or.inr rfl)), fun h2 => absurd h2 (by decide), fun h3 => absurd h3 (by decide),
      hClaimPost.1, hc6⟩
  have hReach6 : RewardReachable rewPid rewCfgKey c6 := RewardReachable.step hReach5 hStep6
  obtain ⟨tracked6, hLed6⟩ := rewardLedgerReachable_proved.1 rewPid rewCfgKey c6 hReach6
  exact ⟨rewPid, rewCfgKey, rewEpochKey, rewReceiptKey, rewBidderKey, rewAuthKey,
    rewQuoteVaultKey, rewBidderQuoteTokKey, rewQuoteMintKey,
    c1, c2, c3, c4, c5, cfg5, ep5, rec3, lcBid0, qv2, lcDst0, lcQMint0, tracked5, tracked6,
    lc_reach1, by
      rw [Chain.acctOrEmpty, hLk1Cfg]
      exact hC1Act0,
    hStep2, by
      rw [Chain.acctOrEmpty, hCfg2Lk]
      dsimp only
      rw [hCfg2Act40]
      decide,
    hStep3, by
      rw [Chain.acctOrEmpty, hEp3Lk]
      dsimp only
      rw [hEp3Tb500]
      decide,
    (show c3.slot ≤ 101 from hC3Slot ▸ (by decide)), rfl, hStep5, hReach5, hLed5,
    hCfg5Lk, hEp5Lk, hRec5Lk, hBid5Lk, hQv5Lk, hDst5Lk, hQm5Lk,
    hEp5Set1, hEp5Tb500 ▸ (by decide), hPay493 ▸ (by decide),
    hClaimPost, hc6 ▸ hReach6, hc6 ▸ hLed6⟩

end Percolator.Reward.Proofs
