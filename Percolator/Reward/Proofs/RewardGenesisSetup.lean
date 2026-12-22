import Percolator.Reward.Proofs.RewardLedger
import Percolator.Reward.Abi.Reward

/-!
# Percolator.Reward.Proofs.RewardGenesisSetup

Concrete Step 1 (`InitReward` genesis `c0 -> c1`) and helper lemmas for the connected 5-step
Genesis-to-Claim non-vacuity witness (`RewardGenesisLifecycleNV`).

ZERO `Percolator.Core` imports!
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.RewardModule Percolator.Reward.Audit Percolator.Reward.Abi

def lcFreshRec : ChainAcct :=
  ⟨rewReceiptKey, rewPid, 5_000, ⟨⟨List.replicate BidOff.size.toNat 0⟩⟩, false⟩

def lcTargetMint0 : ChainAcct :=
  ⟨rewTargetMintKey, splTokenProgId, 1_000,
    ⟨⟨List.replicate 36 0 ++ u64ToLeBytes 1_000_000 ++ [6, 1] ++ List.replicate 36 0⟩⟩, false⟩

def lcCfg1 : ChainAcct :=
  ⟨rewCfgKey, rewPid, 1_000, ⟨⟨u32ToLeBytes MAGIC_REWARD ++ [rewBump, 0, 6, 6] ++
    pubkeyToBytes rewPercProgKey ++ pubkeyToBytes rewDexKey ++ pubkeyToBytes rewMktKey ++
    pubkeyToBytes rewQuoteMintKey ++ pubkeyToBytes rewQuoteVaultKey ++
    pubkeyToBytes rewTargetMintKey ++ pubkeyToBytes rewTargetEscrowKey ++
    pubkeyToBytes splTokenProgId ++ pubkeyToBytes Pubkey.zero ++
    pubkeyToBytes Pubkey.zero ++ u64ToLeBytes 100 ++ u64ToLeBytes 1_000 ++
    u64ToLeBytes 1_000_000 ++ u64ToLeBytes 0 ++ u64ToLeBytes 0 ++
    u64ToLeBytes 0 ++ u64ToLeBytes 0 ++ u64ToLeBytes 0 ++ u64ToLeBytes 0 ++
    u64ToLeBytes 7⟩⟩, false⟩

def lcBid0 : ChainAcct := mkBidderAcct 10_000
def lcDst0 : ChainAcct := mkSplTokAcct rewBidderQuoteTokKey rewQuoteMintKey rewBidderKey 0
def lcQMint0 : ChainAcct := mkSplMintAcct rewQuoteMintKey 6
def lcDexV0 : ChainAcct := mkSplTokAcct rewDexVaultKey rewQuoteMintKey rewDexKey 40_000
def lcMkt0 : ChainAcct := mkMktForReward 7 STATUS_ACTIVE 40_000
def lcQv0 : ChainAcct := mkSplTokAcct rewQuoteVaultKey rewQuoteMintKey rewAuthKey 0
def lcEsc0 : ChainAcct := mkSplTokAcct rewTargetEscrowKey rewTargetMintKey rewAuthKey 0
def lcBidTok0 : ChainAcct := mkSplTokAcct rewBidderTargetTokKey rewTargetMintKey rewBidderKey 500

def lcAccts0 : List ChainAcct :=
  [mkFreshCfgAcct, mkFreshEpochAcct, lcFreshRec, lcBid0, mkDexForReward, lcMkt0,
   lcQMint0, lcQv0, lcDexV0, lcDst0, lcTargetMint0, lcEsc0, lcBidTok0]

def lcAccts1 : List ChainAcct :=
  [lcCfg1, mkFreshEpochAcct, lcFreshRec, lcBid0, mkDexForReward, lcMkt0,
   lcQMint0, lcQv0, lcDexV0, lcDst0, lcTargetMint0, lcEsc0, lcBidTok0]

def lcChain0 : Chain := WitnessAuto.mkChain 1 lcAccts0
def lcChain1 : Chain := WitnessAuto.mkChain 1 lcAccts1
def lcInitIx : ByteArray := initRewardIx rewBump 0 100 1_000 1_000_000
def lcBidIx : ByteArray := submitBidIxAbi 500

abbrev lcBidMetas : List TxAccMeta :=
  submitBidMetas rewCfgKey rewEpochKey rewReceiptKey rewBidderKey
    rewBidderTargetTokKey rewTargetEscrowKey rewTargetMintKey splTokenProgId

abbrev lcSettleMetas : List TxAccMeta :=
  settleEpochMetas rewCfgKey rewEpochKey rewAuthKey rewTargetEscrowKey rewTargetMintKey splTokenProgId

abbrev lcClaimMetas : List TxAccMeta :=
  claimQuoteMetas rewCfgKey rewEpochKey rewReceiptKey rewBidderKey rewAuthKey
    rewQuoteVaultKey rewBidderQuoteTokKey rewQuoteMintKey splTokenProgId

private theorem chain_eq_of_accts {c1 c2 : Chain}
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

theorem lc_runReward_meta_eq (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) :
    let c' := runReward c pid ms sg ix
    c'.slot = c.slot ∧ c'.epochStartTimestamp = c.epochStartTimestamp ∧
    c'.epoch = c.epoch ∧ c'.leaderScheduleEpoch = c.leaderScheduleEpoch ∧
    c'.unixTimestamp = c.unixTimestamp ∧ c'.rent = c.rent := by
  unfold runReward executeChainTxn
  dsimp only
  cases Percolator.RewardModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | err _ _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ok u _ =>
    cases u
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem lc_runRewardWithCpi_slot_eq (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (cpi : VerifyCpiHandler) (linked : List (List UInt8)) :
    (runRewardWithCpi c pid ms sg ix cpi linked).slot = c.slot := by
  unfold runRewardWithCpi
  cases Percolator.RewardModule.dispatch ACC_MEM_LO
      { serializeTxWithCpi c ms sg ix pid cpi with linkedCalleeProgs := linked } with
  | err _ _ => rfl
  | ok u _ =>
    cases u
    rfl

private theorem lc_runReward_not_writable_eq (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) {k : Pubkey} (hRO : metaIsWritable ms k = false) :
    (runReward c pid ms sg ix).accts k = c.accts k := by
  unfold runReward executeChainTxn
  dsimp only
  cases Percolator.RewardModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | err _ _ => rfl
  | ok u s' =>
    cases u
    exact commitTx_not_writable_eq c ms sg s' hRO

def optAcctEqBool (oa : Option ChainAcct) (b : ChainAcct) : Bool :=
  match oa with
  | none => false
  | some a => a.key == b.key && a.owner == b.owner && a.lamports == b.lamports &&
      a.data.data == b.data.data && a.executable == b.executable

theorem optAcctEqBool_eq {oa : Option ChainAcct} {b : ChainAcct}
    (h : optAcctEqBool oa b = true) : oa = some b := by
  cases oa with
  | none => cases h
  | some a =>
    cases a with
    | mk k1 o1 l1 d1 e1 =>
      cases b with
      | mk k2 o2 l2 d2 e2 =>
        cases d1 with
        | mk arr1 =>
          cases d2 with
          | mk arr2 =>
            simp only [optAcctEqBool, Bool.and_eq_true, beq_iff_eq] at h
            rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
            rfl

theorem lc_pda_ready : RewPdaReady rewCfgKey rewAuthKey rewPid rewBump := by
  have h := createProgramAddress_isValidPda (pda3SeedsBytes TAG_REW_AUTH rewCfgKey rewBump)
    rewPid rewAuthKey (by decide +kernel) (by decide +kernel)
  refine ⟨?_, h.2⟩
  unfold expectedRewAuthPda
  have h1 : pdaDerive (pda3SeedsBytes TAG_REW_AUTH rewCfgKey rewBump) (pubkeyToBytes rewPid) =
      pubkeyToBytes rewAuthKey := h.1
  unfold pdaDerive pda3SeedsBytes at h1
  rw [h1, bytesToPubkey_pubkeyToBytes]

theorem lc_splLive_of_mkChain {sl : UInt64} {accts : List ChainAcct} {ms : List TxAccMeta}
    (hAll : accts.all (fun a => a.lamports != 0 &&
      (!(a.owner == splTokenProgId && a.data.size == 165) || a.splIsNative == 0)) = true) :
    RewardSplLive (WitnessAuto.mkChain sl accts) ms := by
  have hElem : ∀ a ∈ accts, a.lamports ≠ 0 ∧
      (a.owner = splTokenProgId → a.data.size = 165 → a.splIsNative ≠ 0 → False) := by
    intro a ha
    have h1 := List.all_eq_true.mp hAll a ha
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, beq_iff_eq, beq_eq_false_iff_ne] at h1
    refine ⟨h1.1, fun hO hS hN => ?_⟩
    rcases h1.2 with (hNo | hNs) | hZ
    · exact hNo hO
    · exact hNs hS
    · exact hN hZ
  refine ⟨fun k _ a hLk => (hElem a (List.mem_of_find?_eq_some hLk)).1,
    fun k _ a hLk hO hS hN => False.elim ((hElem a (List.mem_of_find?_eq_some hLk)).2 hO hS hN)⟩

theorem lc_splSrcReady_of_bytes_eq {a0 a1 : ChainAcct} {mint auth : Pubkey}
    (h0 : RewSplSrcReady a0 mint auth)
    (hOwn : a1.owner = a0.owner) (hSz : a1.data.size = a0.data.size)
    (hLam : a1.lamports ≠ 0) (hEx : a1.executable = a0.executable)
    (hB : ∀ off, off < 165 → (off < 64 ∨ 72 ≤ off) → byteArrayRead a1.data off = byteArrayRead a0.data off) :
    RewSplSrcReady a1 mint auth := by
  have hU32 (off : Nat) (h1 : off + 4 ≤ 64 ∨ (72 ≤ off ∧ off + 4 ≤ 165)) :
      byteArrayReadU32 a1.data off = byteArrayReadU32 a0.data off := by
    unfold byteArrayReadU32
    rw [hB off (by omega) (by omega), hB (off + 1) (by omega) (by omega),
      hB (off + 2) (by omega) (by omega), hB (off + 3) (by omega) (by omega)]
  have hU64 (off : Nat) (h1 : off + 8 ≤ 64 ∨ (72 ≤ off ∧ off + 8 ≤ 165)) :
      byteArrayReadU64 a1.data off = byteArrayReadU64 a0.data off := by
    unfold byteArrayReadU64
    rw [hU32 off (by omega), hU32 (off + 4) (by omega)]
  have hPk (off : Nat) (h1 : off + 32 ≤ 64 ∨ (72 ≤ off ∧ off + 32 ≤ 165)) :
      byteArrayReadPubkey a1.data off = byteArrayReadPubkey a0.data off := by
    unfold byteArrayReadPubkey
    rw [hU64 off (by omega), hU64 (off + 8) (by omega),
      hU64 (off + 16) (by omega), hU64 (off + 24) (by omega)]
  rcases h0 with ⟨hO, hS, _, hE, hSt, hM, hN, hA, hDel⟩
  refine ⟨hOwn.trans hO, hSz.trans hS, hLam, hEx.trans hE,
    (hB 108 (by decide) (Or.inr (by decide))).trans hSt,
    (hPk 0 (Or.inl (by decide))).trans hM,
    (hU32 109 (Or.inr (by decide))).trans hN,
    (hPk 32 (Or.inl (by decide))).trans hA, ?_⟩
  change byteArrayReadU32 a1.data 72 ≠ 1 ∨ byteArrayReadPubkey a1.data 76 ≠ auth
  rw [hU32 72 (Or.inr (by decide)), hPk 76 (Or.inr (by decide))]
  exact hDel

/-! ### Step 1: `c0 -> c1` (Op 0 `InitReward` Genesis) -/

private theorem lc_step1_bounds :
    AgaveTxBounds lcChain0 initRewardMetasAbi [rewCfgKey] lcInitIx := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [initRewardMetasAbi, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem lc_step1_live : RewardLive lcChain0 initRewardMetasAbi :=
  (lc_splLive_of_mkChain (by decide +kernel)).1

private theorem lc_step1_fresh : FreshRewardReceipts lcChain0 rewPid rewCfgKey := by
  intro k r0 hLk _ hSz hMag _
  unfold lcChain0 WitnessAuto.mkChain at hLk
  dsimp only at hLk
  have hMem : r0 ∈ lcAccts0 := List.mem_of_find?_eq_some hLk
  simp only [lcAccts0, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact absurd hSz (by decide +kernel) | exact absurd hMag (by decide +kernel)

private theorem lc_step1_ok :
    rewardOk lcChain0 rewPid initRewardMetasAbi [rewCfgKey] lcInitIx = true := by
  decide +kernel

private theorem lc_step1_cfg :
    (runReward lcChain0 rewPid initRewardMetasAbi [rewCfgKey] lcInitIx).accts rewCfgKey =
      some lcCfg1 :=
  optAcctEqBool_eq (by decide +kernel)

private theorem lc_step1_eq :
    runReward lcChain0 rewPid initRewardMetasAbi [rewCfgKey] lcInitIx = lcChain1 := by
  have hM := lc_runReward_meta_eq lcChain0 rewPid initRewardMetasAbi [rewCfgKey] lcInitIx
  refine chain_eq_of_accts hM.1 hM.2.1 hM.2.2.1 hM.2.2.2.1 hM.2.2.2.2.1 hM.2.2.2.2.2 fun k => ?_
  by_cases hk : k = rewCfgKey
  · subst hk
    exact lc_step1_cfg.trans (optAcctEqBool_eq (by decide +kernel)).symm
  · have hRO : metaIsWritable initRewardMetasAbi k = false := by
      have hNe : (rewCfgKey == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm hk)
      simp [metaIsWritable, initRewardMetasAbi, hNe]
    rw [lc_runReward_not_writable_eq _ _ _ _ _ hRO]
    unfold lcChain0 lcChain1 WitnessAuto.mkChain
    dsimp only [lcAccts0, lcAccts1]
    have hNe : (rewCfgKey == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm hk)
    simp [List.find?, mkFreshCfgAcct, lcCfg1, hNe]

theorem lc_reach1 : RewardReachable rewPid rewCfgKey lcChain1 := by
  rw [← lc_step1_eq]
  exact RewardReachable.genesis lcChain0 initRewardMetasAbi [rewCfgKey] lcInitIx
    lc_step1_bounds lc_step1_live (by decide) (by decide) rfl lc_step1_fresh lc_step1_ok

theorem lc_step2_setup :
    LocalTxSetup lcChain1 startEpochMetasAbi [] startEpochIx rewPid := by
  refine ⟨?_, by decide, by decide +kernel, by decide⟩
  intro m hm
  simp only [startEpochMetasAbi, startEpochMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem lc_step2_live : RewardLive lcChain1 startEpochMetasAbi :=
  (lc_splLive_of_mkChain (by decide +kernel)).1

private def lcKeys1 : List Pubkey :=
  [rewCfgKey, rewEpochKey, rewReceiptKey, rewBidderKey, rewDexKey, rewMktKey,
   rewQuoteMintKey, rewQuoteVaultKey, rewDexVaultKey, rewBidderQuoteTokKey,
   rewTargetMintKey, rewTargetEscrowKey, rewBidderTargetTokKey]

private theorem lcAccts1_keys : lcAccts1.map (·.key) = lcKeys1 := rfl

private theorem find_of_map_key : ∀ (xs : List ChainAcct) (k : Pubkey) (n : Nat) (h : n < xs.length),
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
        exact find_of_map_key xs k m (Nat.lt_of_succ_lt_succ h) hIdx

private theorem find_none_of_map_key : ∀ (xs : List ChainAcct) (k : Pubkey),
    (xs.map (·.key)).all (fun x => !(x == k)) = true →
    xs.find? (fun x => x.key == k) = none
  | [], _, _ => rfl
  | x :: xs, k, hAll => by
    simp only [List.map, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hAll
    simp only [List.find?, hAll.1]
    exact find_none_of_map_key xs k hAll.2

private theorem lc1_lookup (k : Pubkey) (n : Nat) (h : n < lcAccts1.length)
    (hIdx : lcKeys1.findIdx (fun x => x == k) = n) :
    lcChain1.accts k = some lcAccts1[n] :=
  find_of_map_key lcAccts1 k n h (lcAccts1_keys.symm ▸ hIdx)

private theorem lc1_lookup_none (k : Pubkey)
    (hAll : lcKeys1.all (fun x => !(x == k)) = true) :
    lcChain1.accts k = none :=
  find_none_of_map_key lcAccts1 k (lcAccts1_keys.symm ▸ hAll)

theorem lc_c1_lookups :
    lcChain1.accts rewCfgKey = some lcCfg1 ∧
    lcChain1.accts rewEpochKey = some mkFreshEpochAcct ∧
    lcChain1.accts rewDexKey = some mkDexForReward ∧
    lcChain1.accts rewMktKey = some lcMkt0 ∧
    lcChain1.accts rewDexVaultKey = some lcDexV0 ∧
    lcChain1.accts rewQuoteVaultKey = some lcQv0 ∧
    lcChain1.accts rewReceiptKey = some lcFreshRec ∧
    lcChain1.accts rewBidderKey = some lcBid0 ∧
    lcChain1.accts rewBidderTargetTokKey = some lcBidTok0 ∧
    lcChain1.accts rewTargetEscrowKey = some lcEsc0 ∧
    lcChain1.accts rewTargetMintKey = some lcTargetMint0 ∧
    lcChain1.accts rewBidderQuoteTokKey = some lcDst0 ∧
    lcChain1.accts rewQuoteMintKey = some lcQMint0 ∧
    lcChain1.accts rewAuthKey = none ∧
    lcChain1.accts splTokenProgId = none :=
  ⟨lc1_lookup rewCfgKey 0 (by decide) (by decide),
   lc1_lookup rewEpochKey 1 (by decide) (by decide),
   lc1_lookup rewDexKey 4 (by decide) (by decide),
   lc1_lookup rewMktKey 5 (by decide) (by decide),
   lc1_lookup rewDexVaultKey 8 (by decide) (by decide),
   lc1_lookup rewQuoteVaultKey 7 (by decide) (by decide),
   lc1_lookup rewReceiptKey 2 (by decide) (by decide),
   lc1_lookup rewBidderKey 3 (by decide) (by decide),
   lc1_lookup rewBidderTargetTokKey 12 (by decide) (by decide),
   lc1_lookup rewTargetEscrowKey 11 (by decide) (by decide),
   lc1_lookup rewTargetMintKey 10 (by decide) (by decide),
   lc1_lookup rewBidderQuoteTokKey 9 (by decide) (by decide),
   lc1_lookup rewQuoteMintKey 6 (by decide) (by decide),
   lc1_lookup_none rewAuthKey (by decide),
   lc1_lookup_none splTokenProgId (by decide)⟩

theorem lc_cfg1_facts :
    lcCfg1.data.size = 408 ∧ rewMagic lcCfg1.data = MAGIC_REWARD ∧
    rewPercProg lcCfg1.data = rewPercProgKey ∧ rewDex lcCfg1.data = rewDexKey ∧
    rewMarket lcCfg1.data = rewMktKey ∧ rewQuoteMint lcCfg1.data = rewQuoteMintKey ∧
    rewQuoteVault lcCfg1.data = rewQuoteVaultKey ∧ rewActiveQuote lcCfg1.data = 0 ∧
    rewRolloverQuote lcCfg1.data = 0 ∧ rewMinBatch lcCfg1.data = 1_000 ∧
    rewReserveRate lcCfg1.data = 1_000_000 ∧ rewActiveEpochId lcCfg1.data = 0 ∧
    rewEpochSlots lcCfg1.data = 100 ∧ rewPendingClaims lcCfg1.data = 0 ∧
    rewBurnMode lcCfg1.data = 0 ∧ rewPdaBump lcCfg1.data = rewBump ∧
    rewQuoteDecimals lcCfg1.data = 6 ∧ rewTargetDecimals lcCfg1.data = 6 ∧
    rewTargetMint lcCfg1.data = rewTargetMintKey ∧
    rewTargetEscrow lcCfg1.data = rewTargetEscrowKey ∧
    rewTargetTokProg lcCfg1.data = splTokenProgId ∧
    rewMarketId lcCfg1.data = 7 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem lc_mkt_ep_facts :
    mkFreshEpochAcct.data.size = 112 ∧ epMagic mkFreshEpochAcct.data = 0 ∧
    lcMkt0.data.size = MktOff.size.toNat ∧
    byteArrayReadU32 lcMkt0.data MktOff.magic.toNat = MAGIC_MARKET ∧
    byteArrayReadPubkey lcMkt0.data MktOff.dex.toNat = rewDexKey ∧
    byteArrayReadU64 lcMkt0.data MktOff.marketId.toNat = 7 ∧
    byteArrayReadPubkey lcMkt0.data MktOff.rewardRecipient.toNat = rewAuthKey ∧
    byteArrayReadU64 lcMkt0.data MktOff.rewardAccrued.toNat = 40_000 ∧
    byteArrayRead lcMkt0.data MktOff.status.toNat = STATUS_ACTIVE ∧
    (lcChain1.acctOrEmpty rewQuoteMintKey).owner = splTokenProgId ∧
    lcQv0.data.size = 165 ∧ byteArrayReadPubkey lcQv0.data 32 = rewAuthKey ∧
    lcQv0.splAmount = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

theorem lc_spl_bid_facts :
    lcFreshRec.data.size = 120 ∧ bidMagic lcFreshRec.data = 0 ∧
    lcBid0.data.size = 0 ∧ lcBidTok0.data.size = 165 ∧ lcBidTok0.splIsNative = 0 ∧
    lcEsc0.data.size = 165 ∧ lcEsc0.splIsNative = 0 ∧ lcEsc0.splAmount = 0 ∧
    lcTargetMint0.data.size = 82 ∧ splMintSupply lcTargetMint0.data = 1_000_000 ∧
    lcDst0.data.size = 165 ∧ lcDst0.splIsNative = 0 ∧ lcDst0.splAmount = 0 ∧
    lcQMint0.data.size = 82 ∧
    lcBidIx.size = 9 ∧ byteArrayRead lcBidIx 0 = 2 ∧ byteArrayReadU64 lcBidIx 1 = 500 ∧
    SplTransferFacts lcBidTok0 lcTargetMint0 lcEsc0 rewTargetMintKey rewBidderKey 500 6 ∧
    RewSplSrcReady lcEsc0 rewTargetMintKey rewAuthKey ∧
    RewSplMintReady lcTargetMint0 6 ∧
    RewSplSrcReady lcQv0 rewQuoteMintKey rewAuthKey ∧
    RewSplMintReady lcQMint0 6 ∧
    RewSplDstReady lcDst0 rewQuoteMintKey := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel,
    ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, Or.inl (by decide +kernel), by decide +kernel, by decide +kernel,
      rfl, rfl⟩,
    ⟨rfl, by decide +kernel, by decide, rfl, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, Or.inl (by decide +kernel)⟩,
    ⟨rfl, by decide +kernel, by decide, rfl, by decide +kernel, by decide +kernel⟩,
    ⟨rfl, by decide +kernel, by decide, rfl, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, Or.inl (by decide +kernel)⟩,
    ⟨rfl, by decide +kernel, by decide, rfl, by decide +kernel, by decide +kernel⟩,
    ⟨rfl, by decide +kernel, by decide, rfl, by decide +kernel, by decide +kernel,
      by decide +kernel⟩⟩

theorem lc_c1_no_magic_bid {k : Pubkey} {r : ChainAcct}
    (hLk : lcChain1.accts k = some r) (hSz : r.data.size = BidOff.size.toNat)
    (hMag : bidMagic r.data = MAGIC_BID) : False := by
  unfold lcChain1 WitnessAuto.mkChain at hLk
  dsimp only at hLk
  have hMem := List.mem_of_find?_eq_some hLk
  simp only [lcAccts1, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact absurd hSz (by decide +kernel) | exact absurd hMag (by decide +kernel)

end Percolator.Reward.Proofs
