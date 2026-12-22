import Percolator.Reward.Proofs.RewardCrossLifecycleSetup
import Percolator.Reward.Proofs.RewardSubmitBidFwd
import Percolator.Reward.Proofs.RewardSettleFwd
import Percolator.Reward.Proofs.RewardClaimLiveness

/-!
# Percolator.Reward.Proofs.RewardCrossLifecycleNV

Connected 5-step Genesis-to-Claim non-vacuity witness (`FeeFundedLifecycleViaCoreNV`) funded by the
REAL 2-level linked `Percolator.RewardModule.dispatch` Op 1 -> `Percolator.Core.dispatch` Op 21 ->
`defaultCpiHandler` SPL `TransferChecked` CPI handler (`coreLinkedCpiRuntime`, zero synthetic stub):
1. `c0 -> c1`: Op 0 (`InitReward` genesis) producing `crossLifeChain1` (`RewardReachable.genesis`).
2. `c1 -> c2`: Real 2-level linked `RewardModule` Op 1 -> `Core` Op 21 -> SPL `TransferChecked`
   (`activeQuote = 40_000`, `virtBids = 40_000`, `endSlot = 150`, `mkt.rewardAccrued = 0`,
   `dex` debited & solvent, `dexVault -= 40_000`, `quoteVault = 40_000`, `RewardFundedStartStep`).
3. `c2 -> c3`: Op 2 (`SubmitBid`, `bid = 500`, `totalBids = 500`, `RewardOpStep`).
4. `c3 -> c4`: `advanceSlot 150` (`c3.slot = 50 ≤ 150`, `RewardReachable.advanceSlot`).
5. `c4 -> c5`: Op 3 (`SettleEpoch`, `burnMode = 0`, `totBids = 500`, `quotePaid = 493`, SPL Burn).
6. `c5 -> c6`: Op 4 (`ClaimQuote` via `reachableClaimQuoteForwardLiveness_proved`, `pay = 493 > 0`,
   receipt reaped, 100% rent refund, exact SPL debit/credit, `RewardReachable` + `RewardLedger`).
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.RewardModule Percolator.Reward.Audit Percolator.Reward.Abi
open Percolator.Reward.CrossAudit Percolator.Core Percolator.Core.Audit Percolator.Core.Impl
open Percolator.Core.Abi

private theorem cl_hide_chain (x : Chain) {P : Prop} (h : ∀ c : Chain, c = x → P) : P := h x rfl

/-- Connected 5-step real Core-funded Genesis-to-Claim non-vacuity witness
    (`FeeFundedLifecycleViaCoreNV`, zero synthetic credit stub). -/
theorem feeFundedLifecycleViaCoreNV_proved : FeeFundedLifecycleViaCoreNV := by
  obtain ⟨hLk1Cfg, hLk1Ep, hLk1Dex, hLk1Mkt, hLk1Dv, hLk1Qv, hLk1Rec, hLk1Bid, hLk1Src,
    hLk1Esc, hLk1Tm, hLk1Dst, hLk1Qm, hLk1AuthN, hLk1SplN⟩ := crossLife_c1_lookups
  have hP := cross_data_props
  obtain ⟨hC1QDec, hC1TDec, hC1TM, hC1TP, hDst1Sz, hDst1Nat, hDst1Spl0,
    hQv1Ready, hQm1Ready, hDst1Ready⟩ := crossLife_extra_facts
  obtain ⟨hRec1Sz, hRec1Mag0, hBid1Sz, hSrc1Sz, hSrc1Nat, hEsc1Sz, hEsc1Nat, hEsc1Spl0,
    hTm1Sz, hTm1Sup, _, _, _, _, hIxSz, hIxOp2, hIxAmt500,
    hSplFacts3, hEsc1Ready, hTm1Ready, _, _, _⟩ := lc_spl_bid_facts
  obtain ⟨c2, hc2, hStep2Ok, hStep2, hC2Slot, cfg2, ep2, dex2, mkt2, dv2, qv2, rb2, hSolv2⟩ :=
    crossLife_step2_post
  have hReach2 : RewardReachable rewPid rewCfgKey c2 :=
    RewardReachable.startEpochFunded crossLife_reach1 hStep2
  have hCfg2Act40 : rewActiveQuote cfg2.data = 40_000 := by
    have h := rb2.hActFull hP.cfgRate (by
      rw [hP.cfgRoll, hP.mktRew]
      decide)
    rw [hP.cfgRoll, hP.mktRew] at h
    exact h
  have hEp2Qp40 : epQuotePot ep2.data = 40_000 := rb2.hEpQp.trans hCfg2Act40
  have hEp2Vb40 : epVirtBids ep2.data = 40_000 := by
    have h := rb2.hEpVbFull hP.cfgRate (by
      rw [hP.cfgRoll, hP.mktRew]
      decide)
    rw [hP.cfgRoll, hP.mktRew] at h
    exact h
  have hCfg2Roll0 : rewRolloverQuote cfg2.data = 0 := by
    have hSum := rb2.hSumEq
    rw [hCfg2Act40, hP.cfgRoll, hP.mktRew] at hSum
    have hZ : (0 : UInt64).toNat = 0 := rfl
    rw [hZ, Nat.zero_add] at hSum
    exact UInt64.toNat_inj.mp (Nat.add_left_cancel (hSum.trans (Nat.add_zero _).symm))
  have hEp2End150 : epEndSlot ep2.data = 150 := by
    have h := rb2.hEpEnd
    have hS : crossLifeChain1.slot = 50 := rfl
    rw [hS, hP.cfgEpSlots] at h
    exact h
  have hCfg2Mag : rewMagic cfg2.data = MAGIC_REWARD := rb2.hCfgMag.trans hP.cfgMag
  have hCfg2Bm0 : rewBurnMode cfg2.data = 0 := rb2.hCfgBm.trans hP.cfgBm
  have hCfg2RateV : rewReserveRate cfg2.data = 1_000_000 := rb2.hCfgRes.trans hP.cfgRate
  have hCfg2QvV : rewQuoteVault cfg2.data = rewQuoteVaultKey := rb2.hCfgQv.trans hP.cfgQV
  have hCfg2TEscV : rewTargetEscrow cfg2.data = rewTargetEscrowKey := rb2.hCfgTe.trans hP.cfgTE
  have hCfg2Pend0 : rewPendingClaims cfg2.data = 0 := rb2.hCfgPend.trans hP.cfgPend
  have hCfg2BumpV : rewPdaBump cfg2.data = rewBump := rb2.hCfgBump.trans hP.cfgBump
  have hCfg2QDecV : rewQuoteDecimals cfg2.data = 6 := rb2.hCfgQDec.trans hC1QDec
  have hCfg2TDecV : rewTargetDecimals cfg2.data = 6 := rb2.hCfgTDec.trans hC1TDec
  have hCfg2QMintV : rewQuoteMint cfg2.data = abiWMintKey := rb2.hCfgQMint.trans hP.cfgQMint
  have hCfg2TMintV : rewTargetMint cfg2.data = rewTargetMintKey := rb2.hCfgTMint.trans hC1TM
  have hCfg2TProgV : rewTargetTokProg cfg2.data = splTokenProgId := rb2.hCfgTProg.trans hC1TP
  have hEp2Lam1000 : ep2.lamports = 1_000 := by
    have h := rb2.hEpLam
    rw [Chain.acctOrEmpty, hLk1Ep] at h
    exact h
  have hRec2Lk : c2.accts rewReceiptKey = some lcFreshRec :=
    (rb2.hFrame6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hLk1Rec
  have hBid2Lk : c2.accts rewBidderKey = some lcBid0 :=
    (rb2.hFrame6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hLk1Bid
  have hSrc2Lk : c2.accts rewBidderTargetTokKey = some lcBidTok0 :=
    (rb2.hFrame6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hLk1Src
  have hEsc2Lk : c2.accts rewTargetEscrowKey = some lcEsc0 :=
    (rb2.hFrame6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hLk1Esc
  have hTm2Lk : c2.accts rewTargetMintKey = some lcTargetMint0 :=
    (rb2.hFrame6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hLk1Tm
  have hDst2Lk : c2.accts rewBidderQuoteTokKey = some crossDst0 :=
    (rb2.hFrame6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hLk1Dst
  have hQm2Lk : c2.accts abiWMintKey = some crossMint0 :=
    (rb2.hFrame6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hLk1Qm
  have hSpl2N : c2.accts splTokenProgId = none :=
    (rb2.hFrame6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hLk1SplN
  have hAuth2N : c2.accts rewAuthKey = none :=
    (rb2.hFrame6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hLk1AuthN
  -- Step 3: `c2 -> c3` (Op 2 `SubmitBid`, `bid = 500`)
  have hSetup3 : LocalTxSetup c2 lcBidMetas [rewBidderKey, rewReceiptKey] lcBidIx rewPid := by
    refine LocalTxSetup.ofLookups ?_ (by decide) (hIxSz ▸ (by decide)) (by decide)
    intro m hm a hLk
    simp only [lcBidMetas, submitBidMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases Option.some.inj (hLk.symm.trans rb2.hCfgLk)
      rw [rb2.hCfgSz]
      decide
    · cases Option.some.inj (hLk.symm.trans rb2.hEpLk)
      rw [rb2.hEpSz]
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
      · cases Option.some.inj (hLk.symm.trans rb2.hEpLk)
        rw [hEp2Lam1000]
        decide
      · cases Option.some.inj (hLk.symm.trans hRec2Lk)
        decide
      · cases Option.some.inj (hLk.symm.trans hSrc2Lk)
        decide
      · cases Option.some.inj (hLk.symm.trans hEsc2Lk)
        decide
    · simp [metaIsWritable, lcBidMetas, submitBidMetas] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · cases Option.some.inj (hLk.symm.trans rb2.hEpLk)
        exact absurd (rb2.hEpSz ▸ hS) (by decide)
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
      hSetup3 rb2.hCfgLk rb2.hEpLk hRec2Lk hSrc2Lk hEsc2Lk hTm2Lk rfl rfl
      rb2.hCfgOwn rb2.hCfgSz hCfg2Mag rb2.hActPos rb2.hCfgActEp hCfg2TEscV hCfg2TMintV hCfg2TProgV
      rb2.hEpOwn rb2.hEpSz rb2.hEpMag rb2.hEpCfg rb2.hEpSet
      (by
        rw [hC2Slot, hEp2End150]
        decide)
      rfl hRec1Sz hRec1Mag0 (hCfg2TDecV.symm ▸ hSplFacts3)
      (by
        rw [rb2.hEpTb]
        decide)
      (by
        rw [rb2.hEpTb, hEp2Vb40]
        decide)
  refine cl_hide_chain (runReward c2 rewPid lcBidMetas [rewBidderKey, rewReceiptKey] lcBidIx) fun c3 hc3 => ?_
  have hBidNeQV : lcBidMetas[4]?.map TxAccMeta.key ≠ some (rewQuoteVault (c2.acctOrEmpty rewCfgKey).data) := by
    rw [Chain.acctOrEmpty, rb2.hCfgLk]
    dsimp only
    rw [hCfg2QvV]
    decide
  have hStep3 : RewardOpStep rewPid rewCfgKey c2 c3 :=
    ⟨lcBidMetas, [rewBidderKey, rewReceiptKey], lcBidIx, hSetup3, hSplLive3, by decide,
      hIxSz ▸ (by decide), rfl, Or.inr (Or.inl hIxOp2), fun _ => hBidNeQV,
      fun h3 => absurd (hIxOp2.symm.trans h3) (by decide), hBidOk, hc3⟩
  have hReach3 : RewardReachable rewPid rewCfgKey c3 := RewardReachable.step hReach2 hStep3
  have hC3Slot : c3.slot = 50 :=
    (congrArg Chain.slot hc3).trans
      ((lc_runReward_meta_eq c2 rewPid lcBidMetas [rewBidderKey, rewReceiptKey] lcBidIx).1.trans hC2Slot)
  obtain ⟨epK3, recK3, _, escK3, ep3, rec3, amt3,
    _, _, _, _, hNeEpRec3, _, hEscK3Eq, _, _, hEpK3Eq, _, _, _, _, _, hRec2Sz,
    hEp3Lk, hRec3Lk, hEp3Own, hEp3Sz, hEp3Mag, hEp3Cfg, hEp3Set, _, hEp3Qp, hEp3Vb,
    _, hEp3Cq, hEp3Tb, _, hRec3Own, hRec3Sz, hRec3Mag, hRec3Cfg, hRec3Ep, _,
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
    rw [Chain.acctOrEmpty, rb2.hCfgLk] at hEpK3Eq
    exact hEpK3Eq.trans rb2.hCfgActEp
  subst hEpK3
  have hEscK3 : escK3 = rewTargetEscrowKey := by
    dsimp only at hEscK3Eq
    rw [Chain.acctOrEmpty, rb2.hCfgLk] at hEscK3Eq
    exact hEscK3Eq.trans hCfg2TEscV
  subst hEscK3
  rcases Option.some.inj (hEp3Lk.symm.trans hEp3bLk) with rfl
  have hEp3Tb500 : epTotalBids ep3.data = 500 := by
    rw [Chain.acctOrEmpty, rb2.hEpLk] at hEp3bTb
    rw [hEp3bTb, rb2.hEpTb, hIxAmt500]
    rfl
  have hAmt3Eq : amt3 = 500 := by
    rw [Chain.acctOrEmpty, rb2.hEpLk] at hEp3Tb
    rw [rb2.hEpTb] at hEp3Tb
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
      have h1 := Option.some.inj (hC2.symm.trans rb2.hCfgLk)
      rw [h1, rb2.hCfgSz] at hRec3Sz
      exact absurd hRec3Sz (by decide)
    have hNeDex : recK3 ≠ abiDexKey := fun hE => by
      subst hE
      have h1 := Option.some.inj (hC2.symm.trans rb2.hDexLk)
      rw [h1, rb2.hDexSz] at hRec3Sz
      exact absurd hRec3Sz (by decide)
    have hNeMkt : recK3 ≠ abiWMktKey := fun hE => by
      subst hE
      have h1 := Option.some.inj (hC2.symm.trans rb2.hMktLk)
      rw [h1, rb2.hMktSz] at hRec3Sz
      exact absurd hRec3Sz (by decide)
    have hNeDv : recK3 ≠ abiVaultKey := fun hE => by
      subst hE
      have h1 := Option.some.inj (hC2.symm.trans rb2.hDvLk)
      rw [h1, rb2.hDvSz] at hRec3Sz
      exact absurd hRec3Sz (by decide)
    have hNeQv : recK3 ≠ rewQuoteVaultKey := fun hE => by
      subst hE
      have h1 := Option.some.inj (hC2.symm.trans rb2.hQvLk)
      rw [h1, rb2.hQvSz] at hRec3Sz
      exact absurd hRec3Sz (by decide)
    have hC1 : crossLifeChain1.accts recK3 = some rec3 :=
      (rb2.hFrame6 recK3 hNeCfg hNeEpRec3.symm hNeDex hNeMkt hNeDv hNeQv).symm.trans hC2
    exact crossLife_c1_no_magic_bid hC1 hRec3Sz hRec3Mag
  subst hRecK3
  rcases Option.some.inj (hRec3Lk.symm.trans hRec3bLk) with rfl
  have hRec3Amt500 : bidAmount rec3.data = 500 := by
    rw [Chain.acctOrEmpty, hRec2Lk, hRec1Mag0] at hRec3Amt
    simpa [hAmt3Eq] using hRec3Amt
  have hEp3OwnV : ep3.owner = rewPid := by
    rw [Chain.acctOrEmpty, rb2.hEpLk] at hEp3Own
    exact hEp3Own.trans rb2.hEpOwn
  have hEp3LamV : ep3.lamports = 1_000 := by
    rw [Chain.acctOrEmpty, rb2.hEpLk] at hEp3Lam
    exact hEp3Lam.trans hEp2Lam1000
  have hRec3LamV : rec3.lamports = 5_000 := by
    rw [Chain.acctOrEmpty, hRec2Lk] at hRec3Lam
    exact hRec3Lam
  have hEp3MagV : epMagic ep3.data = MAGIC_EPOCH := by
    rw [Chain.acctOrEmpty, rb2.hEpLk] at hEp3Mag
    exact hEp3Mag.trans rb2.hEpMag
  have hEp3CfgV : epCfg ep3.data = rewCfgKey := by
    rw [Chain.acctOrEmpty, rb2.hEpLk] at hEp3Cfg
    exact hEp3Cfg.trans rb2.hEpCfg
  have hEp3Set0 : epSettled ep3.data = 0 := by
    rw [Chain.acctOrEmpty, rb2.hEpLk] at hEp3Set
    exact hEp3Set.trans rb2.hEpSet
  have hEp3Qp40 : epQuotePot ep3.data = 40_000 := by
    rw [Chain.acctOrEmpty, rb2.hEpLk] at hEp3Qp
    exact hEp3Qp.trans hEp2Qp40
  have hEp3Vb40 : epVirtBids ep3.data = 40_000 := by
    rw [Chain.acctOrEmpty, rb2.hEpLk] at hEp3Vb
    exact hEp3Vb.trans hEp2Vb40
  have hEp3Cq0 : epClaimedQuote ep3.data = 0 := by
    rw [Chain.acctOrEmpty, rb2.hEpLk] at hEp3Cq
    exact hEp3Cq.trans rb2.hEpCq
  have hEp3End150 : epEndSlot ep3.data = 150 := by
    rw [Chain.acctOrEmpty, rb2.hEpLk] at hEp3End
    exact hEp3End.trans hEp2End150
  have hEsc3Spl500 : esc3.splAmount = 500 := by
    rw [Chain.acctOrEmpty, hEsc2Lk] at hEsc3Spl
    rw [hEsc3Spl, hEsc1Spl0, hIxAmt500]
    rfl
  obtain ⟨hEsc3Own, hEsc3LamNe, hEsc3Ex, hEsc3Bytes⟩ := hEsc3Extra esc3 hEsc3Lk
  have hEsc3Ready : RewSplSrcReady esc3 rewTargetMintKey rewAuthKey :=
    lc_splSrcReady_of_bytes_eq hEsc1Ready
      (by
        rw [Chain.acctOrEmpty, hEsc2Lk] at hEsc3Own
        exact hEsc3Own)
      ((hEsc3Sz esc3 hEsc3Lk).trans hEsc1Sz.symm)
      hEsc3LamNe
      (by
        rw [Chain.acctOrEmpty, hEsc2Lk] at hEsc3Ex
        exact hEsc3Ex)
      (fun j hj hOut => by
        have h := hEsc3Bytes j hj hOut
        rw [Chain.acctOrEmpty, hEsc2Lk] at h
        exact h)
  have hCfg3Lk : c3.accts rewCfgKey = some cfg2 :=
    (hFrame3b _ (by decide) (by decide) (by decide) (by decide)).trans rb2.hCfgLk
  have hQv3Lk : c3.accts rewQuoteVaultKey = some qv2 :=
    (hFrame3b _ (by decide) (by decide) (by decide) (by decide)).trans rb2.hQvLk
  have hBid3Lk : c3.accts rewBidderKey = some lcBid0 :=
    (hFrame3b _ (by decide) (by decide) (by decide) (by decide)).trans hBid2Lk
  have hDst3Lk : c3.accts rewBidderQuoteTokKey = some crossDst0 :=
    (hFrame3b _ (by decide) (by decide) (by decide) (by decide)).trans hDst2Lk
  have hQm3Lk : c3.accts abiWMintKey = some crossMint0 :=
    (hFrame3b _ (by decide) (by decide) (by decide) (by decide)).trans hQm2Lk
  have hTm3Lk : c3.accts rewTargetMintKey = some lcTargetMint0 :=
    (hFrame3b _ (by decide) (by decide) (by decide) (by decide)).trans hTm2Lk
  have hAuth3N : c3.accts rewAuthKey = none :=
    (hFrame3b _ (by decide) (by decide) (by decide) (by decide)).trans hAuth2N
  have hSpl3N : c3.accts splTokenProgId = none :=
    (hFrame3b _ (by decide) (by decide) (by decide) (by decide)).trans hSpl2N
  -- Step 4 & 5: `c3 -> c4` (`advanceSlot 150`) -> `c5` (Op 3 `SettleEpoch`, Burn)
  let c4 : Chain := { c3 with slot := 150 }
  have hReach4 : RewardReachable rewPid rewCfgKey c4 :=
    RewardReachable.advanceSlot 150 hReach3 (hC3Slot ▸ (by decide))
  have hSetup5 : LocalTxSetup c4 lcSettleMetas [] settleEpochIx rewPid := by
    refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
    intro m hm a hLk
    simp only [lcSettleMetas, settleEpochMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · cases Option.some.inj (hLk.symm.trans hCfg3Lk)
      rw [rb2.hCfgSz]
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
        rw [rb2.hCfgLam]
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
        exact absurd (rb2.hCfgSz ▸ hS) (by decide)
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
    ⟨hCfg3Lk, hEp3Lk, rb2.hCfgOwn, rb2.hCfgSz, rb2.hCfgLam ▸ (by decide),
      hEp3OwnV, hEp3Sz, hEp3LamV ▸ (by decide),
      hCfg2Mag, hEp3MagV, hEp3CfgV, rb2.hActPos, rb2.hCfgActEp.symm, hEp3Set0,
      (by
        dsimp only [c4]
        rw [hEp3End150]
        decide),
      hCfg2TEscV.symm, hCfg2TMintV.symm, hCfg2TProgV.symm,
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
      (fun _ => ⟨hEsc3Lk, hTm3Lk, hCfg2BumpV ▸ cross_pda_ready, hEsc3Ready,
        hCfg2TDecV.symm ▸ hTm1Ready,
        by
          rw [hEp3Tb500, hEsc3Spl500]
          decide,
        by
          rw [hEp3Tb500, hTm1Sup]
          decide⟩)
  have hCfg4Lk : c4.accts rewCfgKey = some cfg2 := hCfg3Lk
  refine cl_hide_chain (runReward c4 rewPid lcSettleMetas [] settleEpochIx) fun c5 hc5 => ?_
  have hSettleNe4 : lcSettleMetas[4]?.map TxAccMeta.key ≠ some (rewQuoteVault (c4.acctOrEmpty rewCfgKey).data) := by
    rw [Chain.acctOrEmpty, hCfg4Lk]
    dsimp only
    rw [hCfg2QvV]
    decide
  have hSettleNe6 : lcSettleMetas[6]?.map TxAccMeta.key ≠ some (rewQuoteVault (c4.acctOrEmpty rewCfgKey).data) := by
    rw [Chain.acctOrEmpty, hCfg4Lk]
    dsimp only
    rw [hCfg2QvV]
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
      hSettleNe4 hSettleNe6 hSettleOk hCfg3Lk rb2.hCfgOwn rb2.hCfgSz
      (hCfg2RateV ▸ (by decide)) (hCfg2RateV ▸ (by decide))
      (by
        rw [hCfg2QvV, hCfg2TEscV]
        decide)
      (hCfg2QvV ▸ (by decide))
      (fun _ => by
        rw [rb2.hCfgActEp, hCfg2QvV]
        decide)
  rw [← hc5] at hPostBook5 hFrame5 hCfg5Lk hEp5Lk
  have hEpK5 : epK5 = rewEpochKey := hEpK5Eq.trans rb2.hCfgActEp
  subst hEpK5
  have hRec5Lk : c5.accts rewReceiptKey = some rec3 :=
    (hFrame5 _ (by decide) (by decide) (by decide) (by decide)).trans hRec3Lk
  have hBid5Lk : c5.accts rewBidderKey = some lcBid0 :=
    (hFrame5 _ (by decide) (by decide) (by decide) (by decide)).trans hBid3Lk
  have hQv5Lk : c5.accts rewQuoteVaultKey = some qv2 :=
    (hFrame5 _ (by decide) (by decide) (by decide) (by decide)).trans hQv3Lk
  have hDst5Lk : c5.accts rewBidderQuoteTokKey = some crossDst0 :=
    (hFrame5 _ (by decide) (by decide) (by decide) (by decide)).trans hDst3Lk
  have hQm5Lk : c5.accts abiWMintKey = some crossMint0 :=
    (hFrame5 _ (by decide) (by decide) (by decide) (by decide)).trans hQm3Lk
  have hAuth5N : c5.accts rewAuthKey = none :=
    (hFrame5 _ (by decide) (by decide) (by decide) (by decide)).trans hAuth3N
  have hSpl5N : c5.accts splTokenProgId = none :=
    (hFrame5 _ (by decide) (by decide) (by decide) (by decide)).trans hSpl3N
  -- Step 6: `c5 -> c6` (Op 4 `ClaimQuote` via `reachableClaimQuoteForwardLiveness_proved`)
  have hSetup6 : LocalTxSetup c5 crossClaimMetas [rewBidderKey] claimQuoteIx rewPid := by
    refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
    intro m hm a hLk
    simp only [crossClaimMetas, claimQuoteMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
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
      rw [rb2.hQvSz]
      decide
    · cases Option.some.inj (hLk.symm.trans hDst5Lk)
      rw [hDst1Sz]
      decide
    · cases Option.some.inj (hLk.symm.trans hQm5Lk)
      rw [hP.mintSz]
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
  have hQv2Ready : RewSplSrcReady qv2 abiWMintKey rewAuthKey :=
    lc_splSrcReady_of_bytes_eq hQv1Ready rb2.hQvOwn (rb2.hQvSz.trans hP.qvSz.symm)
      (rb2.hQvLam ▸ (by decide)) rb2.hQvEx rb2.hQvBytes
  have hSplLive6 : RewardSplLive c5 crossClaimMetas := by
    refine ⟨fun k hk a hLk => ?_, fun k hk a hLk _ hS hN => ?_⟩
    · simp [metaIsWritable, crossClaimMetas, claimQuoteMetas] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
      · cases Option.some.inj (hLk.symm.trans hCfg5Lk)
        rw [hCfg5Lam, rb2.hCfgLam]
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
        rw [rb2.hQvLam]
        decide
      · cases Option.some.inj (hLk.symm.trans hDst5Lk)
        decide
    · simp [metaIsWritable, crossClaimMetas, claimQuoteMetas] at hk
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
      rewAuthKey rewQuoteVaultKey rewBidderQuoteTokKey abiWMintKey cfg5 ep5 rec3 lcBid0 qv2 crossDst0 :=
    reachableClaimQuoteForwardLiveness_proved c5 rewPid rewCfgKey rewEpochKey rewReceiptKey rewBidderKey
      rewAuthKey rewQuoteVaultKey rewBidderQuoteTokKey abiWMintKey
      cfg5 ep5 rec3 lcBid0 qv2 crossDst0 crossMint0
      hReach5 hSetup6 hSplLive6.1
      ⟨hCfg5Lk, hEp5Lk, hRec5Lk, hBid5Lk, hQv5Lk, hDst5Lk, hQm5Lk⟩
      ⟨by
        rw [hCfg5Lam, rb2.hCfgLam]
        decide,
        by
          rw [hEp5Lam, Chain.acctOrEmpty, hEp3Lk, hEp3LamV]
          decide,
        by decide, hRec3Own, hRec3Sz, hRec3Mag, hRec3Cfg, hRec3Ep, hRec3bBid, hEp5Set1,
        (hCfg5Qv.trans hCfg2QvV).symm, (hCfg5QMint.trans hCfg2QMintV).symm, rfl, rb2.hQvOwn⟩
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
      (fun _ => ⟨(hCfg5Bump.trans hCfg2BumpV) ▸ cross_pda_ready, hQv2Ready,
        (hCfg5QDec.trans hCfg2QDecV).symm ▸ hQm1Ready, hDst1Ready,
        by
          rw [hDst1Spl0, hPay493]
          decide⟩)
  refine cl_hide_chain (runReward c5 rewPid crossClaimMetas [rewBidderKey] claimQuoteIx) fun c6 hc6 => ?_
  have hStep6 : RewardOpStep rewPid rewCfgKey c5 c6 :=
    ⟨crossClaimMetas, [rewBidderKey], claimQuoteIx, hSetup6, hSplLive6, by decide, by decide, rfl,
      Or.inr (Or.inr (Or.inr rfl)), fun h2 => absurd h2 (by decide), fun h3 => absurd h3 (by decide),
      hClaimPost.1, hc6⟩
  have hReach6 : RewardReachable rewPid rewCfgKey c6 := RewardReachable.step hReach5 hStep6
  obtain ⟨tracked6, hLed6⟩ := rewardLedgerReachable_proved.1 rewPid rewCfgKey c6 hReach6
  exact ⟨rewPid, abiVaultPid, rewCfgKey, rewEpochKey, rewReceiptKey, rewBidderKey, rewAuthKey,
    abiWMintKey, abiDexKey, abiWMktKey, abiVaultKey, rewQuoteVaultKey, rewBidderQuoteTokKey,
    crossLifeChain1, c2, c3, c4, c5, crossCfg0, crossDex0, crossMkt0, crossDv0, crossQv0,
    dex2, mkt2, dv2, qv2, cfg5, ep5, rec3, lcBid0, qv2, crossDst0, crossMint0, tracked5, tracked6,
    crossLife_reach1, hLk1Cfg, hLk1Dex, hLk1Mkt, hLk1Dv, hLk1Qv,
    hP.cfgAct, hP.cfgRoll, hP.qvSpl,
    by
      rw [hP.mktRew]
      decide,
    hP.solvent, hStep2Ok, hc2, hStep2,
    by
      rw [Chain.acctOrEmpty, rb2.hCfgLk]
      dsimp only
      rw [hCfg2Act40]
      decide,
    rb2.hDexLk, rb2.hMktLk, rb2.hDvLk, rb2.hQvLk,
    rb2.hMktRew, rb2.hDexTr, rb2.hDexVb, hSolv2, rb2.hDvSpl,
    rb2.hQvSpl.trans (by
      rw [hP.qvSpl, UInt64.zero_add]),
    hStep3,
    by
      rw [Chain.acctOrEmpty, hEp3Lk]
      dsimp only
      rw [hEp3Tb500]
      decide,
    (show c3.slot ≤ 150 from hC3Slot ▸ (by decide)), rfl,
    hStep5, hReach5, hLed5,
    hCfg5Lk, hEp5Lk, hRec5Lk, hBid5Lk, hQv5Lk, hDst5Lk, hQm5Lk,
    hEp5Set1, hEp5Tb500 ▸ (by decide), hPay493 ▸ (by decide),
    hClaimPost, hc6 ▸ hReach6, hc6 ▸ hLed6⟩

end Percolator.Reward.Proofs
