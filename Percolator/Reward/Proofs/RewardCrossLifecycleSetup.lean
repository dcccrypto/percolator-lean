import Percolator.Reward.Proofs.RewardCrossNV
import Percolator.Reward.Proofs.RewardGenesisSetup

/-!
# Percolator.Reward.Proofs.RewardCrossLifecycleSetup

Steps 1-2 of the connected real Core-funded Genesis-to-Claim witness (`FeeFundedLifecycleViaCoreNV`):
1. `c0 -> c1`: Op 0 (`InitReward` genesis) on `crossLifeChain0` producing `crossLifeChain1`
   (`RewardReachable.genesis`), agreeing with `crossChain` on all 7 Core + Reward accounts.
2. `c1 -> c2`: REAL 2-level linked `Percolator.RewardModule.dispatch` Op 1 (`StartEpoch`) ->
   `Percolator.Core.dispatch` Op 21 (`ClaimReward`) -> `defaultCpiHandler` SPL `TransferChecked`
   under `coreLinkedCpiRuntime rewPid abiVaultPid` (zero synthetic credit stub!), discharging
   `RewardFundedStartStep` and exposing all Core/Reward post-state readbacks for Steps 3-6.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.HandlerContract
open Percolator Percolator.RewardModule Percolator.Reward.Audit Percolator.Reward.Abi
open Percolator.Reward.CrossAudit Percolator.Core Percolator.Core.Audit Percolator.Core.Impl
open Percolator.Core.Abi

def crossDst0 : ChainAcct :=
  mkSplTokAcct rewBidderQuoteTokKey abiWMintKey rewBidderKey 0

def crossInitMetas : List TxAccMeta :=
  [⟨rewCfgKey, true⟩, ⟨rewAdminKey, false⟩, ⟨abiVaultPid, false⟩, ⟨abiDexKey, false⟩,
   ⟨abiWMktKey, false⟩, ⟨rewAuthKey, false⟩, ⟨abiWMintKey, false⟩,
   ⟨rewQuoteVaultKey, false⟩, ⟨splTokenProgId, false⟩, ⟨rewTargetMintKey, false⟩,
   ⟨rewTargetEscrowKey, false⟩, ⟨splTokenProgId, false⟩]

abbrev crossClaimMetas : List TxAccMeta :=
  claimQuoteMetas rewCfgKey rewEpochKey rewReceiptKey rewBidderKey rewAuthKey
    rewQuoteVaultKey rewBidderQuoteTokKey abiWMintKey splTokenProgId

def crossLifeAccts0 : List ChainAcct :=
  [mkFreshCfgAcct, crossEp0, lcFreshRec, lcBid0, crossDex0, crossMkt0,
   crossMint0, crossQv0, crossDv0, crossDst0, lcTargetMint0, lcEsc0, lcBidTok0]

def crossLifeAccts1 : List ChainAcct :=
  [crossCfg0, crossEp0, lcFreshRec, lcBid0, crossDex0, crossMkt0,
   crossMint0, crossQv0, crossDv0, crossDst0, lcTargetMint0, lcEsc0, lcBidTok0]

def crossLifeChain0 : Chain := WitnessAuto.mkChain 50 crossLifeAccts0
def crossLifeChain1 : Chain := WitnessAuto.mkChain 50 crossLifeAccts1

private def clKeys1 : List Pubkey :=
  [rewCfgKey, rewEpochKey, rewReceiptKey, rewBidderKey, abiDexKey, abiWMktKey,
   abiWMintKey, rewQuoteVaultKey, abiVaultKey, rewBidderQuoteTokKey,
   rewTargetMintKey, rewTargetEscrowKey, rewBidderTargetTokKey]

private theorem clAccts1_keys : crossLifeAccts1.map (·.key) = clKeys1 := rfl

private theorem cl_find_of_map_key : ∀ (xs : List ChainAcct) (k : Pubkey) (n : Nat) (h : n < xs.length),
    (xs.map (·.key)).findIdx (fun x => x == k) = n →
    xs.find? (fun x => x.key == k) = some xs[n]
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | x :: xs, k, n, h, hIdx => by
    cases hb : (x.key == k) with
    | true =>
      have hn : n = 0 := by
        simpa [List.map, List.findIdx_cons, hb] using hIdx.symm
      subst hn
      simp [List.find?, hb]
    | false =>
      cases n with
      | zero =>
        simp [List.map, List.findIdx_cons, hb] at hIdx
      | succ m =>
        simp only [List.map, List.findIdx_cons, hb, Bool.false_eq_true, ↓reduceIte,
          Nat.succ.injEq] at hIdx
        simp only [List.find?, hb]
        exact cl_find_of_map_key xs k m (Nat.lt_of_succ_lt_succ h) hIdx

private theorem cl_find_none_of_map_key : ∀ (xs : List ChainAcct) (k : Pubkey),
    (xs.map (·.key)).all (fun x => !(x == k)) = true →
    xs.find? (fun x => x.key == k) = none
  | [], _, _ => rfl
  | x :: xs, k, hAll => by
    simp only [List.map, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hAll
    simp only [List.find?, hAll.1]
    exact cl_find_none_of_map_key xs k hAll.2

private theorem cl1_lookup (k : Pubkey) (n : Nat) (h : n < crossLifeAccts1.length)
    (hIdx : clKeys1.findIdx (fun x => x == k) = n) :
    crossLifeChain1.accts k = some crossLifeAccts1[n] :=
  cl_find_of_map_key crossLifeAccts1 k n h (clAccts1_keys.symm ▸ hIdx)

private theorem cl1_lookup_none (k : Pubkey)
    (hAll : clKeys1.all (fun x => !(x == k)) = true) :
    crossLifeChain1.accts k = none :=
  cl_find_none_of_map_key crossLifeAccts1 k (clAccts1_keys.symm ▸ hAll)

theorem crossLife_c1_lookups :
    crossLifeChain1.accts rewCfgKey = some crossCfg0 ∧
    crossLifeChain1.accts rewEpochKey = some crossEp0 ∧
    crossLifeChain1.accts abiDexKey = some crossDex0 ∧
    crossLifeChain1.accts abiWMktKey = some crossMkt0 ∧
    crossLifeChain1.accts abiVaultKey = some crossDv0 ∧
    crossLifeChain1.accts rewQuoteVaultKey = some crossQv0 ∧
    crossLifeChain1.accts rewReceiptKey = some lcFreshRec ∧
    crossLifeChain1.accts rewBidderKey = some lcBid0 ∧
    crossLifeChain1.accts rewBidderTargetTokKey = some lcBidTok0 ∧
    crossLifeChain1.accts rewTargetEscrowKey = some lcEsc0 ∧
    crossLifeChain1.accts rewTargetMintKey = some lcTargetMint0 ∧
    crossLifeChain1.accts rewBidderQuoteTokKey = some crossDst0 ∧
    crossLifeChain1.accts abiWMintKey = some crossMint0 ∧
    crossLifeChain1.accts rewAuthKey = none ∧
    crossLifeChain1.accts splTokenProgId = none :=
  ⟨cl1_lookup rewCfgKey 0 (by decide) (by decide),
   cl1_lookup rewEpochKey 1 (by decide) (by decide),
   cl1_lookup abiDexKey 4 (by decide) (by decide),
   cl1_lookup abiWMktKey 5 (by decide) (by decide),
   cl1_lookup abiVaultKey 8 (by decide) (by decide),
   cl1_lookup rewQuoteVaultKey 7 (by decide) (by decide),
   cl1_lookup rewReceiptKey 2 (by decide) (by decide),
   cl1_lookup rewBidderKey 3 (by decide) (by decide),
   cl1_lookup rewBidderTargetTokKey 12 (by decide) (by decide),
   cl1_lookup rewTargetEscrowKey 11 (by decide) (by decide),
   cl1_lookup rewTargetMintKey 10 (by decide) (by decide),
   cl1_lookup rewBidderQuoteTokKey 9 (by decide) (by decide),
   cl1_lookup abiWMintKey 6 (by decide) (by decide),
   cl1_lookup_none rewAuthKey (by decide),
   cl1_lookup_none splTokenProgId (by decide)⟩

private theorem cl_chain_eq_of_accts {c1 c2 : Chain}
    (hSlot : c1.slot = c2.slot) (hTs : c1.epochStartTimestamp = c2.epochStartTimestamp)
    (hEp : c1.epoch = c2.epoch) (hLs : c1.leaderScheduleEpoch = c2.leaderScheduleEpoch)
    (hUx : c1.unixTimestamp = c2.unixTimestamp) (hRent : c1.rent = c2.rent)
    (hAc : ∀ k, c1.accts k = c2.accts k) : c1 = c2 := by
  cases c1
  cases c2
  simp only at hSlot hTs hEp hLs hUx hRent hAc
  have hFun : _ = _ := funext hAc
  subst hSlot
  subst hTs
  subst hEp
  subst hLs
  subst hUx
  subst hRent
  subst hFun
  rfl

private theorem cl_runReward_not_writable_eq (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) {k : Pubkey} (hRO : metaIsWritable ms k = false) :
    (runReward c pid ms sg ix).accts k = c.accts k := by
  unfold runReward executeChainTxn
  dsimp only
  cases Percolator.RewardModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | err _ _ => rfl
  | ok u s' =>
    cases u
    exact commitTx_not_writable_eq c ms sg s' hRO

private theorem cl_live_of_mkChain {slot : UInt64} {accts : List ChainAcct} {ms : List TxAccMeta}
    (h : accts.all (fun a => a.lamports != 0) = true) :
    RewardLive (WitnessAuto.mkChain slot accts) ms := by
  intro k _ a hLk
  have hMem : a ∈ accts := List.mem_of_find?_eq_some hLk
  have hAll := (List.all_eq_true.mp h) a hMem
  simpa using hAll

private theorem cl_optAcctEqBool_eq {o1 o2 : Option ChainAcct}
    (h : (match o1, o2 with
      | some a, some b =>
          a.key == b.key && a.owner == b.owner && a.lamports == b.lamports &&
          a.executable == b.executable && a.data.data.toList == b.data.data.toList
      | none, none => true
      | _, _ => false) = true) : o1 = o2 := by
  cases o1 with
  | none =>
    cases o2 with
    | none => rfl
    | some _ => cases h
  | some a =>
    cases o2 with
    | none => cases h
    | some b =>
      cases a with
      | mk ka oa la da ea =>
        cases b with
        | mk kb ob lb db eb =>
          cases da with
          | mk da =>
            cases da with
            | mk dal =>
              cases db with
              | mk db =>
                cases db with
                | mk dbl =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at h
                  rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
                  rfl

/-! ### Step 1: `c0 -> c1` (Op 0 `InitReward` Genesis) -/

private theorem cl_step1_bounds :
    AgaveTxBounds crossLifeChain0 crossInitMetas [rewCfgKey] lcInitIx := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [crossInitMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem cl_step1_live : RewardLive crossLifeChain0 crossInitMetas :=
  cl_live_of_mkChain (by decide +kernel)

private theorem cl_step1_fresh : FreshRewardReceipts crossLifeChain0 rewPid rewCfgKey := by
  intro k r0 hLk _ hSz hMag _
  unfold crossLifeChain0 WitnessAuto.mkChain at hLk
  dsimp only at hLk
  have hMem : r0 ∈ crossLifeAccts0 := List.mem_of_find?_eq_some hLk
  simp only [crossLifeAccts0, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact absurd hSz (by decide +kernel) | exact absurd hMag (by decide +kernel)

private theorem cl_step1_ok :
    rewardOk crossLifeChain0 rewPid crossInitMetas [rewCfgKey] lcInitIx = true := by
  decide +kernel

private theorem cl_step1_cfg :
    (runReward crossLifeChain0 rewPid crossInitMetas [rewCfgKey] lcInitIx).accts rewCfgKey =
      some crossCfg0 :=
  cl_optAcctEqBool_eq (by decide +kernel)

private theorem cl_step1_eq :
    runReward crossLifeChain0 rewPid crossInitMetas [rewCfgKey] lcInitIx = crossLifeChain1 := by
  have hM := lc_runReward_meta_eq crossLifeChain0 rewPid crossInitMetas [rewCfgKey] lcInitIx
  refine cl_chain_eq_of_accts hM.1 hM.2.1 hM.2.2.1 hM.2.2.2.1 hM.2.2.2.2.1 hM.2.2.2.2.2 fun k => ?_
  by_cases hk : k = rewCfgKey
  · subst hk
    exact cl_step1_cfg.trans crossLife_c1_lookups.1.symm
  · have hRO : metaIsWritable crossInitMetas k = false := by
      have hNe : (rewCfgKey == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm hk)
      simp [metaIsWritable, crossInitMetas, hNe]
    rw [cl_runReward_not_writable_eq _ _ _ _ _ hRO]
    unfold crossLifeChain0 crossLifeChain1 WitnessAuto.mkChain
    dsimp only [crossLifeAccts0, crossLifeAccts1]
    have hNe : (rewCfgKey == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm hk)
    simp [List.find?, mkFreshCfgAcct, crossCfg0, hNe]

theorem crossLife_reach1 : RewardReachable rewPid rewCfgKey crossLifeChain1 := by
  rw [← cl_step1_eq]
  exact RewardReachable.genesis crossLifeChain0 crossInitMetas [rewCfgKey] lcInitIx
    cl_step1_bounds cl_step1_live (by decide) (by decide) rfl cl_step1_fresh cl_step1_ok

theorem crossLife_c1_no_magic_bid {k : Pubkey} {r : ChainAcct}
    (hLk : crossLifeChain1.accts k = some r) (hSz : r.data.size = BidOff.size.toNat)
    (hMag : bidMagic r.data = MAGIC_BID) : False := by
  unfold crossLifeChain1 WitnessAuto.mkChain at hLk
  dsimp only at hLk
  have hMem := List.mem_of_find?_eq_some hLk
  simp only [crossLifeAccts1, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact absurd hSz (by decide +kernel) | exact absurd hMag (by decide +kernel)

/-! ### Step 2: `c1 -> c2` (Real 2-Level Linked `RewardModule -> Core Op 21 -> SPL TransferChecked`) -/

private theorem cl_step2_setup :
    LocalTxSetup crossLifeChain1 crossStartMetas [] startEpochIx rewPid := by
  refine LocalTxSetup.ofLookups ?_ (by decide) (by decide +kernel) (by decide)
  obtain ⟨hCfg, hEp, hDex, hMkt, hDv, hQv, _, _, _, _, _, _, hMint, hAuthN, hSplN⟩ :=
    crossLife_c1_lookups
  have hP := cross_data_props
  intro m hm a hLk
  simp only [crossStartMetas, startEpochMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases Option.some.inj (hLk.symm.trans hCfg)
    rw [hP.cfgSz]
    decide
  · cases Option.some.inj (hLk.symm.trans hEp)
    rw [hP.epSz]
    decide
  · cases Option.some.inj (hLk.symm.trans hDex)
    rw [hP.dexSz]
    decide
  · cases Option.some.inj (hLk.symm.trans hMkt)
    rw [hP.mktSz]
    decide
  · rw [hAuthN] at hLk
    cases hLk
  · cases Option.some.inj (hLk.symm.trans hMint)
    rw [hP.mintSz]
    decide
  · cases Option.some.inj (hLk.symm.trans hDv)
    rw [hP.dvSz]
    decide
  · cases Option.some.inj (hLk.symm.trans hQv)
    rw [hP.qvSz]
    decide
  · rw [hSplN] at hLk
    cases hLk
  · have hV : crossLifeChain1.accts abiVaultPid = none := cl1_lookup_none abiVaultPid (by decide)
    rw [hV] at hLk
    cases hLk

private theorem cl_step2_live : RewardLive crossLifeChain1 crossStartMetas :=
  cl_live_of_mkChain (by decide +kernel)

private theorem cl_step2_preReady :
    FeeFundedStartPreReady crossLifeChain1 rewPid abiVaultPid rewCfgKey rewEpochKey abiDexKey
      abiWMktKey rewAuthKey abiWMintKey abiVaultKey rewQuoteVaultKey
      crossCfg0 crossEp0 crossDex0 crossMkt0 crossDv0 crossQv0 := by
  obtain ⟨hCfg, hEp, hDex, hMkt, hDv, hQv, _, _, _, _, _, _, hMint, _, _⟩ := crossLife_c1_lookups
  have hP := cross_data_props
  have hMintOr : crossLifeChain1.acctOrEmpty abiWMintKey = crossMint0 := by
    simp [Chain.acctOrEmpty, hMint]
  refine ⟨by decide, hCfg, hEp, hDex, hMkt, hDv, hQv,
    rfl, hP.cfgSz, hP.cfgMag, hP.cfgPerc, hP.cfgDex, hP.cfgMkt, hP.cfgQMint, hP.cfgQV,
    hP.cfgMktId.trans hP.mktId.symm, hP.cfgAct,
    by
      rw [hP.cfgMinB]
      decide,
    by
      rw [hP.cfgRate]
      decide,
    by
      rw [hP.cfgRate]
      decide,
    by
      rw [hP.cfgEpId]
      decide,
    by
      have hSlot : crossLifeChain1.slot = 50 := rfl
      rw [hSlot, hP.cfgEpSlots]
      decide,
    rfl, hP.epSz, hP.epMag, rfl, hP.dexSz, rfl, rfl, hP.mktSz, rfl,
    hP.mktMag, hP.mktDex, hP.mktRec, hP.mktStat,
    by
      rw [hP.mktRew]
      decide,
    by
      rw [hMintOr]
      rfl,
    by
      rw [hMintOr]
      exact hP.mintSz,
    rfl, hP.dvSz, rfl, rfl, hP.qvSz, rfl, hP.qvAuth,
    by
      rw [hP.qvSpl, hP.mktRew]
      decide,
    by
      rw [hP.cfgRoll, hP.mktRew]
      decide,
    by
      rw [hP.cfgMinB, hP.cfgRoll, hP.mktRew]
      decide,
    by
      rw [hP.cfgBump]
      exact cross_pda_ready⟩

private theorem cl_step2_coreCpi :
    CoreClaimRewardCpi crossLifeChain1 (Percolator.Audit.coreLinkedCpiRuntime rewPid abiVaultPid)
      rewPid abiVaultPid abiDexKey abiWMktKey rewAuthKey abiWMintKey
      abiVaultKey rewQuoteVaultKey 40_000 := by
  obtain ⟨_, _, hDex1, hMkt1, hDv1, hQv1, _, _, _, _, _, _, hMint1, _, _⟩ := crossLife_c1_lookups
  have hL := cross_lookups
  intro mem inv i0 i1 i2 i3 i4 i5 i6 hCaller hReent hProg hDLen hDPtr hOp hAmt
    hPriv hInfosValid hMetasRes hInfos hGeom hMetaLen hEx4 hEx5
    hW0 hW1 hW4 hW5 hS2 hMLen hM0 hM1 hM2 hM3 hM4 hM5 hM6
    hK0 hK1 hK2 hK3 hK4 hK5 hK6 hO0 hO1 hO3 hO4 hO5 hL0 hL1 hL3 hL4 hL5
    hB0 hB1 hB3 hB4 hB5 hAlloc
  exact cross_coreClaimRewardCpi mem inv i0 i1 i2 i3 i4 i5 i6 hCaller hReent hProg hDLen hDPtr hOp
    hAmt hPriv hInfosValid hMetasRes hInfos hGeom hMetaLen hEx4 hEx5
    hW0 hW1 hW4 hW5 hS2 hMLen hM0 hM1 hM2 hM3 hM4 hM5 hM6
    hK0 hK1 hK2 hK3 hK4 hK5 hK6 hO0 hO1 hO3 hO4 hO5 hL0 hL1 hL3 hL4 hL5
    (fun k hk => (hB0 k hk).trans (by simp [Chain.acctOrEmpty, hDex1, hL.2.2.1]))
    (fun k hk => (hB1 k hk).trans (by simp [Chain.acctOrEmpty, hMkt1, hL.2.2.2.1]))
    (fun k hk => (hB3 k hk).trans (by simp [Chain.acctOrEmpty, hMint1, hL.2.2.2.2.1]))
    (fun k hk => (hB4 k hk).trans (by simp [Chain.acctOrEmpty, hDv1, hL.2.2.2.2.2.1]))
    (fun k hk => (hB5 k hk).trans (by simp [Chain.acctOrEmpty, hQv1, hL.2.2.2.2.2.2]))
    hAlloc

private theorem cl_step2_post_of {c : Chain}
    (S : LocalTxSetup c
      (startEpochMetas rewCfgKey rewEpochKey abiDexKey abiWMktKey rewAuthKey abiWMintKey
        abiVaultKey rewQuoteVaultKey splTokenProgId abiVaultPid)
      [] startEpochIx rewPid)
    (hLive : RewardLive c
      (startEpochMetas rewCfgKey rewEpochKey abiDexKey abiWMktKey rewAuthKey abiWMintKey
        abiVaultKey rewQuoteVaultKey splTokenProgId abiVaultPid))
    (hPre : FeeFundedStartPreReady c rewPid abiVaultPid rewCfgKey rewEpochKey abiDexKey
      abiWMktKey rewAuthKey abiWMintKey abiVaultKey rewQuoteVaultKey
      crossCfg0 crossEp0 crossDex0 crossMkt0 crossDv0 crossQv0)
    (hCoreCpi : CoreClaimRewardCpi c (Percolator.Audit.coreLinkedCpiRuntime rewPid abiVaultPid)
      rewPid abiVaultPid abiDexKey abiWMktKey rewAuthKey abiWMintKey
      abiVaultKey rewQuoteVaultKey (Market.readBytes crossMkt0.data).rewardAccrued)
    (hSlotC : c.slot = 50) :
    ∃ c2,
      c2 = runRewardWithCpi c rewPid
        (startEpochMetas rewCfgKey rewEpochKey abiDexKey abiWMktKey rewAuthKey abiWMintKey
          abiVaultKey rewQuoteVaultKey splTokenProgId abiVaultPid)
        [] startEpochIx (Percolator.Audit.coreLinkedCpiRuntime rewPid abiVaultPid)
        [pubkeyToBytes abiVaultPid] ∧
      rewardWithCpiOk c rewPid
        (startEpochMetas rewCfgKey rewEpochKey abiDexKey abiWMktKey rewAuthKey abiWMintKey
          abiVaultKey rewQuoteVaultKey splTokenProgId abiVaultPid)
        [] startEpochIx (Percolator.Audit.coreLinkedCpiRuntime rewPid abiVaultPid)
        [pubkeyToBytes abiVaultPid] = true ∧
      RewardFundedStartStep rewPid rewCfgKey c c2 ∧
      c2.slot = 50 ∧
      ∃ cfg2 ep2 dex2 mkt2 dv2 qv2,
        StartLinkedReadback c c2 rewPid rewCfgKey rewEpochKey abiDexKey abiWMktKey
          abiVaultKey rewQuoteVaultKey crossCfg0 crossDex0 crossMkt0 crossDv0 crossQv0
          cfg2 ep2 dex2 mkt2 dv2 qv2 ∧
        dexSolvent (Dex.readBytes dex2.data) := by
  let ms := startEpochMetas rewCfgKey rewEpochKey abiDexKey abiWMktKey rewAuthKey abiWMintKey
    abiVaultKey rewQuoteVaultKey splTokenProgId abiVaultPid
  let cpi := Percolator.Audit.coreLinkedCpiRuntime rewPid abiVaultPid
  let s0 := { serializeTxWithCpi c ms [] startEpochIx rewPid cpi with
    linkedCalleeProgs := [pubkeyToBytes abiVaultPid] }
  have hP := cross_data_props
  have hPref := startEpoch_linked_prefix (s0 := s0) S hPre rfl
  obtain ⟨sFinal, sPostCpi, prop, hPullRun, hTailOk, hMemProp, hOutProp, hDexVb, hDexTr, hDexOut,
    hMktRew, hDvSpl, hQvOut, hQvSpl, hRoom64, _, hSlotPost⟩ :=
    startEpoch_pull_tail_linked (s0 := s0) S hPre hCoreCpi
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hDispOk : Percolator.RewardModule.dispatch ACC_MEM_LO s0 = .ok () sFinal :=
    hPref.trans hPullRun
  have hOkTrue :
      rewardWithCpiOk c rewPid ms [] startEpochIx cpi [pubkeyToBytes abiVaultPid] = true := by
    simp [rewardWithCpiOk, s0, hDispOk, Contract.succeeded]
  have hC2Eq :
      runRewardWithCpi c rewPid ms [] startEpochIx cpi [pubkeyToBytes abiVaultPid] =
        commitTx c ms [] sFinal := by
    simp [runRewardWithCpi, s0, hDispOk]
  have hSlot2 :
      (runRewardWithCpi c rewPid ms [] startEpochIx cpi [pubkeyToBytes abiVaultPid]).slot = 50 :=
    (lc_runRewardWithCpi_slot_eq c rewPid ms [] startEpochIx cpi
      [pubkeyToBytes abiVaultPid]).trans hSlotC
  obtain ⟨cfg2, ep2, dex2, mkt2, dv2, qv2, rb⟩ := startEpoch_linked_readback S
    hLive hPre hTailOk hMemProp hOutProp hDexVb hDexTr hDexOut hMktRew hDvSpl hQvOut
    hQvSpl hRoom64 hSlotPost
  have hSolv2 : dexSolvent (Dex.readBytes dex2.data) := by
    have hS0 := hP.solvent
    unfold dexSolvent at hS0 ⊢
    rw [rb.hDexCap, rb.hDexIns, rb.hDexRes, rb.hDexTr, rb.hDexBuf, rb.hDexVb]
    have hTrGe : (Market.readBytes crossMkt0.data).rewardAccrued ≤
        (Dex.readBytes crossDex0.data).totalRewards := by
      rw [hP.mktRew, hP.dexTotRew]
      decide
    have hVbGe : (Market.readBytes crossMkt0.data).rewardAccrued ≤
        (Dex.readBytes crossDex0.data).vaultBalance := by
      rw [hP.mktRew, hP.dexVBal]
      decide
    rw [UInt64.toNat_sub_of_le _ _ hTrGe, UInt64.toNat_sub_of_le _ _ hVbGe]
    have h1 := UInt64.le_iff_toNat_le.mp hTrGe
    have h2 := UInt64.le_iff_toNat_le.mp hVbGe
    omega
  have hFunded : RewardFundedStartStep rewPid rewCfgKey c
      (runRewardWithCpi c rewPid ms [] startEpochIx cpi [pubkeyToBytes abiVaultPid]) := by
    obtain ⟨_, _, _, hDexLk0, hMktLk0, hDvLk0, _⟩ := hPre
    refine ⟨ms, startEpochIx, cpi, [pubkeyToBytes abiVaultPid], by decide,
      S, hLive, by decide, by decide, rfl, rfl, ?_,
      ⟨qv2, hC2Eq ▸ rb.hQvLk, rb.hQvSz⟩, hOkTrue, rfl⟩
    have hDexLk' := hC2Eq ▸ rb.hDexLk
    have hMktLk' := hC2Eq ▸ rb.hMktLk
    have hDvLk' := hC2Eq ▸ rb.hDvLk
    intro i hi _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · have hK : ms[2].key = abiDexKey := rfl
      rw [hK, Chain.acctOrEmpty, hDexLk0, Chain.acctOrEmpty, hDexLk']
      exact ⟨by decide, by
        rw [rb.hDexOwn]
        decide⟩
    · have hK : ms[3].key = abiWMktKey := rfl
      rw [hK, Chain.acctOrEmpty, hMktLk0, Chain.acctOrEmpty, hMktLk']
      exact ⟨by decide, by
        rw [rb.hMktOwn]
        decide⟩
    · have hK : ms[6].key = abiVaultKey := rfl
      rw [hK, Chain.acctOrEmpty, hDvLk0, Chain.acctOrEmpty, hDvLk']
      exact ⟨by decide, by
        rw [rb.hDvOwn]
        decide⟩
  exact ⟨_, rfl, hOkTrue, hFunded, hSlot2, cfg2, ep2, dex2, mkt2, dv2, qv2, hC2Eq ▸ rb, hSolv2⟩

theorem crossLife_step2_post :
    ∃ c2,
      c2 = runRewardWithCpi crossLifeChain1 rewPid
        (startEpochMetas rewCfgKey rewEpochKey abiDexKey abiWMktKey rewAuthKey abiWMintKey
          abiVaultKey rewQuoteVaultKey splTokenProgId abiVaultPid)
        [] startEpochIx (Percolator.Audit.coreLinkedCpiRuntime rewPid abiVaultPid)
        [pubkeyToBytes abiVaultPid] ∧
      rewardWithCpiOk crossLifeChain1 rewPid
        (startEpochMetas rewCfgKey rewEpochKey abiDexKey abiWMktKey rewAuthKey abiWMintKey
          abiVaultKey rewQuoteVaultKey splTokenProgId abiVaultPid)
        [] startEpochIx (Percolator.Audit.coreLinkedCpiRuntime rewPid abiVaultPid)
        [pubkeyToBytes abiVaultPid] = true ∧
      RewardFundedStartStep rewPid rewCfgKey crossLifeChain1 c2 ∧
      c2.slot = 50 ∧
      ∃ cfg2 ep2 dex2 mkt2 dv2 qv2,
        StartLinkedReadback crossLifeChain1 c2 rewPid rewCfgKey rewEpochKey abiDexKey abiWMktKey
          abiVaultKey rewQuoteVaultKey crossCfg0 crossDex0 crossMkt0 crossDv0 crossQv0
          cfg2 ep2 dex2 mkt2 dv2 qv2 ∧
        dexSolvent (Dex.readBytes dex2.data) :=
  cl_step2_post_of cl_step2_setup cl_step2_live cl_step2_preReady
    (cross_data_props.mktRew.symm ▸ cl_step2_coreCpi) rfl

theorem crossLife_extra_facts :
    rewQuoteDecimals crossCfg0.data = 6 ∧ rewTargetDecimals crossCfg0.data = 6 ∧
    rewTargetMint crossCfg0.data = rewTargetMintKey ∧
    rewTargetTokProg crossCfg0.data = splTokenProgId ∧
    crossDst0.data.size = 165 ∧ crossDst0.splIsNative = 0 ∧ crossDst0.splAmount = 0 ∧
    RewSplSrcReady crossQv0 abiWMintKey rewAuthKey ∧
    RewSplMintReady crossMint0 6 ∧
    RewSplDstReady crossDst0 abiWMintKey :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel,
   ⟨rfl, by decide +kernel, by decide, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, Or.inl (by decide +kernel)⟩,
   ⟨rfl, by decide +kernel, by decide, rfl, by decide +kernel, by decide +kernel⟩,
   ⟨rfl, by decide +kernel, by decide, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel⟩⟩

end Percolator.Reward.Proofs
