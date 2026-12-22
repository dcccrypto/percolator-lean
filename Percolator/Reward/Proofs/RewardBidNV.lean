import Percolator.Reward.Proofs.RewardBid
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.ConstructivePdaTransferAuto
import LeanSVM.Verify.SplExitAuto

/-!
# Percolator.Reward.Proofs.RewardBidNV

Concrete outer-existential non-vacuity witnesses for Op 2 (`SubmitBid`),
proved via symbolic forward execution + `ConstructiveAuto.tokenTransferChecked_exec_ok`.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit Percolator.Reward.Abi

private abbrev bidCfg0 : ChainAcct := mkRewardCfgAcct 1 1_000 0 0 1_000 1_000_000 7
private abbrev bidEp0 : ChainAcct := mkEpochAcct 0 1 1_000 1_000 200 0 50 150 0 0
private abbrev bidRec0 : ChainAcct := mkBidReceiptAcct 1 200
private abbrev bidSrc0 : ChainAcct := mkSplTokAcct rewBidderTargetTokKey rewTargetMintKey rewBidderKey 500
private abbrev bidEsc0 : ChainAcct := mkSplTokAcct rewTargetEscrowKey rewTargetMintKey rewAuthKey 200
private abbrev bidMint0 : ChainAcct := mkSplMintAcct rewTargetMintKey 6
private abbrev bidChain60 : Chain := WitnessAuto.mkChain 60 submitBidAccts

private theorem bid_props_cfg :
    bidCfg0.data.size = 408 ∧ bidCfg0.owner = rewPid ∧
    rewMagic bidCfg0.data = MAGIC_REWARD ∧
    rewActiveQuote bidCfg0.data = 1_000 ∧
    rewActiveEpochAcc bidCfg0.data = rewEpochKey ∧
    rewTargetEscrow bidCfg0.data = rewTargetEscrowKey ∧
    rewTargetMint bidCfg0.data = rewTargetMintKey ∧
    rewTargetTokProg bidCfg0.data = splTokenProgId ∧
    byteArrayRead bidCfg0.data RewOff.targetDecimals.toNat = 6 := by
  decide +kernel

private theorem bid_props_ep :
    bidEp0.data.size = 112 ∧ bidEp0.owner = rewPid ∧
    epMagic bidEp0.data = MAGIC_EPOCH ∧
    epCfg bidEp0.data = rewCfgKey ∧
    epSettled bidEp0.data = 0 ∧
    epEpochId bidEp0.data = 1 ∧
    epVirtBids bidEp0.data = 1_000 ∧
    epTotalBids bidEp0.data = 200 ∧
    epEndSlot bidEp0.data = 150 := by
  decide +kernel

private theorem bid_props_rec :
    bidRec0.data.size = 120 ∧ bidRec0.owner = rewPid ∧
    bidMagic bidRec0.data = MAGIC_BID ∧
    bidCfg bidRec0.data = rewCfgKey ∧
    bidEpochAcc bidRec0.data = rewEpochKey ∧
    bidBidder bidRec0.data = rewBidderKey ∧
    bidEpochId bidRec0.data = 1 ∧
    bidAmount bidRec0.data = 200 := by
  decide +kernel

private theorem bid_props_spl :
    bidSrc0.data.size = 165 ∧ bidSrc0.owner = splTokenProgId ∧
    bidEsc0.data.size = 165 ∧ bidEsc0.owner = splTokenProgId ∧
    bidMint0.data.size = 82 ∧ bidMint0.owner = splTokenProgId ∧
    byteArrayRead bidMint0.data 45 = 1 ∧ byteArrayRead bidMint0.data 44 = 6 ∧
    bidSrc0.splState = 1 ∧ bidEsc0.splState = 1 ∧
    bidSrc0.splMint = rewTargetMintKey ∧ bidEsc0.splMint = rewTargetMintKey ∧
    bidSrc0.splIsNative = 0 ∧ bidEsc0.splIsNative = 0 ∧
    bidSrc0.splOwner = rewBidderKey ∧
    bidSrc0.splDelegateOpt = 0 ∧
    bidSrc0.splAmount = 500 ∧ bidEsc0.splAmount = 200 ∧
    bidSrc0.executable = false ∧ bidEsc0.executable = false := by
  decide +kernel

private theorem bid60_spl_facts :
    SplTransferFacts bidSrc0 bidMint0 bidEsc0 rewTargetMintKey rewBidderKey 300 6 :=
  { srcOwner := bid_props_spl.2.1
    mintOwner := bid_props_spl.2.2.2.2.2.1
    dstOwner := bid_props_spl.2.2.2.1
    srcSize := bid_props_spl.1
    mintSize := bid_props_spl.2.2.2.2.1
    dstSize := bid_props_spl.2.2.1
    mintInit := bid_props_spl.2.2.2.2.2.2.1
    mintDecimals := bid_props_spl.2.2.2.2.2.2.2.1
    srcInit := bid_props_spl.2.2.2.2.2.2.2.2.1
    dstInit := bid_props_spl.2.2.2.2.2.2.2.2.2.1
    srcMint := bid_props_spl.2.2.2.2.2.2.2.2.2.2.1
    dstMint := bid_props_spl.2.2.2.2.2.2.2.2.2.2.2.1
    srcNative := bid_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.1
    dstNative := bid_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    srcAuthority := bid_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    noMatchingDelegate := Or.inl (by
      rw [bid_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      decide)
    debit := by
      rw [bid_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      decide
    credit := by
      rw [bid_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      decide
    srcNonExec := bid_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    dstNonExec := bid_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }

private theorem bid60_setup_good :
    LocalTxSetup bidChain60 submitBidMetasAbi [rewBidderKey] (submitBidIx 300) rewPid := by
  refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
  intro m _ a ha
  simp only [bidChain60, WitnessAuto.mkChain] at ha
  have hMem := List.mem_of_find?_eq_some ha
  simp only [submitBidAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [bid_props_cfg.1]
    decide
  · rw [bid_props_ep.1]
    decide
  · rw [bid_props_rec.1]
    decide
  · rw [bid_props_spl.1]
    decide
  · rw [bid_props_spl.2.2.1]
    decide
  · rw [bid_props_spl.2.2.2.2.1]
    decide

private theorem bid60_setup_unsigned :
    LocalTxSetup bidChain60 submitBidMetasAbi [] (submitBidIx 300) rewPid := by
  refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
  intro m _ a ha
  simp only [bidChain60, WitnessAuto.mkChain] at ha
  have hMem := List.mem_of_find?_eq_some ha
  simp only [submitBidAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [bid_props_cfg.1]
    decide
  · rw [bid_props_ep.1]
    decide
  · rw [bid_props_rec.1]
    decide
  · rw [bid_props_spl.1]
    decide
  · rw [bid_props_spl.2.2.1]
    decide
  · rw [bid_props_spl.2.2.2.2.1]
    decide

private theorem bid60_live : RewardSplLive bidChain60 submitBidMetasAbi := by
  apply rewardSplLive_of_mkChain
  · intro a ha
    simp only [submitBidAccts, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide
  · intro a ha hOwn hSz hNat
    simp only [submitBidAccts, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hSz (by
        rw [bid_props_cfg.1]
        decide)
    · exact absurd hSz (by
        rw [bid_props_ep.1]
        decide)
    · exact absurd hSz (by
        rw [bid_props_rec.1]
        decide)
    · exact absurd bid_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.1 hNat
    · exact absurd bid_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hNat
    · exact absurd hSz (by
        rw [bid_props_spl.2.2.2.2.1]
        decide)

private theorem bid60_lookups :
    bidChain60.accts rewCfgKey = some bidCfg0 ∧
    bidChain60.accts rewEpochKey = some bidEp0 ∧
    bidChain60.accts rewReceiptKey = some bidRec0 ∧
    bidChain60.accts rewBidderTargetTokKey = some bidSrc0 ∧
    bidChain60.accts rewTargetEscrowKey = some bidEsc0 ∧
    bidChain60.accts rewTargetMintKey = some bidMint0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fwd_getSlot_plain {s : SvmState} (hSp : s.stackSp = STACK_MEM_HI) :
    ∃ sSlot, getSlot s = .ok s.slot sSlot ∧ MemStackOr s sSlot (fun _ => False) ∧
      sSlot = { s with mem := sSlot.mem, stackSp := s.stackSp - 40 } := by
  let sAlloc : SvmState := { s with stackSp := s.stackSp - 40 }
  let sClk : SvmState :=
    (((sAlloc.writeU64 (s.stackSp - 40) s.slot).writeU64
      (s.stackSp - 40 + 8) s.epochStartTimestamp).writeU64
      (s.stackSp - 40 + 16) s.epoch).writeU64
      (s.stackSp - 40 + 24) s.leaderScheduleEpoch |>.writeU64
      (s.stackSp - 40 + 32) s.unixTimestamp
  have hBufNe : ((s.stackSp - 40) == 0) = false := by
    rw [hSp]
    decide
  have hBufOk : (decide ((s.stackSp - 40).toNat ≥ ACC_MEM_LO.toNat) ||
      (s.stackSp - 40).toNat % 8 != 0) = false := by
    rw [hSp]
    decide
  have hGsEq : getSlot s = .ok (sClk.readU64 (s.stackSp - 40)) sClk := by
    unfold getSlot stackAlloc rawStackAlloc sysGetClock loadU64 rawLoadU64
    simp only [Bind.bind, SolanaM.bind, SolanaM.require,
      show (40 + 7 &&& (18446744073709551608 : UInt64)) = 40 by decide,
      hBufNe, hBufOk, Bool.false_eq_true, ↓reduceIte, UInt64.add_zero, sAlloc, sClk]
    rfl
  have hSpec := getSlot_full_spec (by
    unfold StackRoom
    rw [hSp]
    exact ⟨by decide, by decide⟩) hGsEq
  rw [hSpec.2.1] at hGsEq
  exact ⟨sClk, hGsEq, hSpec.1, rfl⟩

private theorem transferInputs_of_getSlot {s t : SvmState} {tok src mint dst auth : AccountView}
    {amt : UInt64} {dec : UInt8}
    (I : ConstructiveAuto.TransferInputs s tok src mint dst auth amt dec)
    (hPlain : t = { s with mem := t.mem, stackSp := s.stackSp - 40 })
    (hFr : MemStackOr s t (fun _ => False))
    (hBase : s.cpiBaselineMem = none) :
    ConstructiveAuto.TransferInputs t tok src mint dst auth amt dec := by
  have hAbv : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x := fun x hx =>
    hFr x (by
      rintro (hLt | hF)
      · omega
      · exact hF)
  have hU8 {p : Ptr} (h : STACK_MEM_HI.toNat ≤ p.toNat) : t.mem p = s.mem p := hAbv p h
  have hU32 {p : Ptr} (h1 : STACK_MEM_HI.toNat ≤ p.toNat) (h2 : p.toNat + 4 ≤ 2 ^ 64) :
      t.readU32 p = s.readU32 p :=
    readU32_eq_of_memEqRange h2 (fun x hx => hAbv x (by
      unfold inSpan at hx
      have h4 : (4 : UInt64).toNat = 4 := rfl
      omega))
  have hU64 {p : Ptr} (h1 : STACK_MEM_HI.toNat ≤ p.toNat) (h2 : p.toNat + 8 ≤ 2 ^ 64) :
      t.readU64 p = s.readU64 p :=
    readU64_eq_of_memEqRange h2 (fun x hx => hAbv x (by
      unfold inSpan at hx
      have h8 : (8 : UInt64).toNat = 8 := rfl
      omega))
  have hPk {p : Ptr} (h1 : STACK_MEM_HI.toNat ≤ p.toNat) (h2 : p.toNat + 32 ≤ 2 ^ 64) :
      readPubkey t p = readPubkey s p :=
    readPubkey_eq_of_mem_agree h2 (fun x hx => hAbv x (by
      unfold inSpanNat at hx
      omega))
  have hK {a : AccountView} {w : Nat} (hw : 40 ≤ w) (hS : WireAuto.CpiBufAuto.inAccMem a w) :
      accKey t a = accKey s a := by
    unfold WireAuto.CpiBufAuto.inAccMem at hS
    have h8 : (AccountView.keyPtr a).toNat = a.toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (a := a) (k := 8) (by omega)
    exact hPk (by omega) (by omega)
  have hO {a : AccountView} {w : Nat} (hw : 72 ≤ w) (hS : WireAuto.CpiBufAuto.inAccMem a w) :
      accOwner t a = accOwner s a := by
    unfold WireAuto.CpiBufAuto.inAccMem at hS
    have h40 : (AccountView.ownerPtr a).toNat = a.toNat + 40 :=
      u64_add_ofNat_toNat_noWrap (a := a) (k := 40) (by omega)
    exact hPk (by omega) (by omega)
  have hD {a : AccountView} {w : Nat} (hw : 88 ≤ w) (hS : WireAuto.CpiBufAuto.inAccMem a w) :
      (dataPtr a).toNat = a.toNat + 88 := by
    unfold WireAuto.CpiBufAuto.inAccMem at hS
    exact u64_add_ofNat_toNat_noWrap (a := a) (k := 88) (by omega)
  have hSpS : STACK_MEM_HI.toNat ≤ src.toNat ∧ src.toNat + 253 < 2 ^ 64 := I.sourceSpan
  have hSpM : STACK_MEM_HI.toNat ≤ mint.toNat ∧ mint.toNat + 170 < 2 ^ 64 := I.mintSpan
  have hSpD : STACK_MEM_HI.toNat ≤ dst.toNat ∧ dst.toNat + 253 < 2 ^ 64 := I.destSpan
  have hSpanOf {a : AccountView} (ha : a ∈ [src, mint, dst, auth]) :
      WireAuto.CpiBufAuto.inAccMem a 88 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨hSpS.1, by omega⟩
    · exact ⟨hSpM.1, by omega⟩
    · exact ⟨hSpD.1, by omega⟩
    · exact I.authoritySpan
  have hDtSrc := hD (by decide) I.sourceSpan
  have hDtDst := hD (by decide) I.destSpan
  have hDtMint := hD (by decide) I.mintSpan
  have h80s : (src + ABI.accDataLenOffset).toNat = src.toNat + 80 :=
    u64_add_ofNat_toNat_noWrap (a := src) (k := 80) (by omega)
  have h80m : (mint + ABI.accDataLenOffset).toNat = mint.toNat + 80 :=
    u64_add_ofNat_toNat_noWrap (a := mint) (k := 80) (by omega)
  have h80d : (dst + ABI.accDataLenOffset).toNat = dst.toNat + 80 :=
    u64_add_ofNat_toNat_noWrap (a := dst) (k := 80) (by omega)
  have h64s : (dataPtr src + SPL_TOKEN_AMOUNT_OFF).toNat = (dataPtr src).toNat + 64 :=
    u64_add_ofNat_toNat_noWrap (a := dataPtr src) (k := 64) (by omega)
  have h64d : (dataPtr dst + SPL_TOKEN_AMOUNT_OFF).toNat = (dataPtr dst).toNat + 64 :=
    u64_add_ofNat_toNat_noWrap (a := dataPtr dst) (k := 64) (by omega)
  have h32s : (dataPtr src + 32).toNat = (dataPtr src).toNat + 32 :=
    u64_add_ofNat_toNat_noWrap (a := dataPtr src) (k := 32) (by omega)
  have h72s : (dataPtr src + 72).toNat = (dataPtr src).toNat + 72 :=
    u64_add_ofNat_toNat_noWrap (a := dataPtr src) (k := 72) (by omega)
  have h76s : (dataPtr src + 76).toNat = (dataPtr src).toNat + 76 :=
    u64_add_ofNat_toNat_noWrap (a := dataPtr src) (k := 76) (by omega)
  have h108s : (dataPtr src + 108).toNat = (dataPtr src).toNat + 108 :=
    u64_add_ofNat_toNat_noWrap (a := dataPtr src) (k := 108) (by omega)
  have h108d : (dataPtr dst + 108).toNat = (dataPtr dst).toNat + 108 :=
    u64_add_ofNat_toNat_noWrap (a := dataPtr dst) (k := 108) (by omega)
  have h109s : (dataPtr src + 109).toNat = (dataPtr src).toNat + 109 :=
    u64_add_ofNat_toNat_noWrap (a := dataPtr src) (k := 109) (by omega)
  have h109d : (dataPtr dst + 109).toNat = (dataPtr dst).toNat + 109 :=
    u64_add_ofNat_toNat_noWrap (a := dataPtr dst) (k := 109) (by omega)
  have h44m : (dataPtr mint + 44).toNat = (dataPtr mint).toNat + 44 :=
    u64_add_ofNat_toNat_noWrap (a := dataPtr mint) (k := 44) (by omega)
  have h45m : (dataPtr mint + 45).toNat = (dataPtr mint).toNat + 45 :=
    u64_add_ofNat_toNat_noWrap (a := dataPtr mint) (k := 45) (by omega)
  have hKTok := hK (by decide) I.tokenSpan
  have hKSrc := hK (by decide) I.sourceSpan
  have hKMint := hK (by decide) I.mintSpan
  have hKDst := hK (by decide) I.destSpan
  have hKAuth := hK (by decide) I.authoritySpan
  have hOSrc := hO (by decide) I.sourceSpan
  have hOMint := hO (by decide) I.mintSpan
  have hODst := hO (by decide) I.destSpan
  have hBalSrc : splBalance t src = splBalance s src := hU64 (by omega) (by omega)
  have hBalDst : splBalance t dst = splBalance s dst := hU64 (by omega) (by omega)
  have hPriv : t.callerSlotPrivileges = s.callerSlotPrivileges := by
    rw [hPlain]
  have hOrig : t.callerSlotOrigDataLens = s.callerSlotOrigDataLens := by
    rw [hPlain]
  have hWr {a : AccountView} (hS : WireAuto.CpiBufAuto.inAccMem a 88) :
      SplTokenSpecs.accCallerWritable t a = SplTokenSpecs.accCallerWritable s a := by
    unfold WireAuto.CpiBufAuto.inAccMem at hS
    unfold SplTokenSpecs.accCallerWritable
    have h2 : (a + ABI.accIsWritableOffset).toNat = a.toNat + 2 :=
      u64_add_ofNat_toNat_noWrap (a := a) (k := 2) (by omega)
    rw [hPriv, hU8 (by omega)]
  have hSlotOk {a : AccountView} {w : Bool}
      (hC : AgaveAuto.CallerSlotConsistent s a w) : AgaveAuto.CallerSlotConsistent t a w := by
    unfold AgaveAuto.CallerSlotConsistent at hC ⊢
    rcases hC with ⟨_, hAll⟩ | ⟨cs, _, hNE, hKP, hLP, hAll⟩
    · exact Or.inl ⟨by
        rw [hOrig]
        exact hAll t.mem hAbv, fun mem hm => by
        rw [hOrig]
        exact hAll mem (fun x hx => (hm x hx).trans (hAbv x hx))⟩
    · exact Or.inr ⟨cs, by
        rw [hOrig]
        exact hAll t.mem hAbv, hNE, hKP, hLP, fun mem hm => by
        rw [hOrig]
        exact hAll mem (fun x hx => (hm x hx).trans (hAbv x hx))⟩
  refine
    { handler := by
        rw [hPlain]
        exact I.handler
      budget := by
        rw [hPlain]
        exact I.budget
      tokenSpan := I.tokenSpan
      sourceSpan := I.sourceSpan
      mintSpan := I.mintSpan
      destSpan := I.destSpan
      authoritySpan := I.authoritySpan
      tokenKey := hKTok.trans I.tokenKey
      sourceOwner := hOSrc.trans I.sourceOwner
      mintOwner := hOMint.trans I.mintOwner
      destOwner := hODst.trans I.destOwner
      sourceSize := (hU64 (by omega) (by omega)).trans I.sourceSize
      mintSize := (hU64 (by omega) (by omega)).trans I.mintSize
      destSize := (hU64 (by omega) (by omega)).trans I.destSize
      sourceWritable := (hWr ⟨hSpS.1, by omega⟩).trans I.sourceWritable
      destWritable := (hWr ⟨hSpD.1, by omega⟩).trans I.destWritable
      mintInitialized := (hU8 (by omega)).trans I.mintInitialized
      mintDecimals := (hU8 (by omega)).trans I.mintDecimals
      sourceInitialized := (hU8 (by omega)).trans I.sourceInitialized
      destInitialized := (hU8 (by omega)).trans I.destInitialized
      sourceMint := (hPk (by omega) (by omega)).trans (I.sourceMint.trans hKMint.symm)
      destMint := (hPk (by omega) (by omega)).trans (I.destMint.trans hKMint.symm)
      sourceNonNative := (hU32 (by omega) (by omega)).trans I.sourceNonNative
      destNonNative := (hU32 (by omega) (by omega)).trans I.destNonNative
      sourceAuthority := (hPk (by omega) (by omega)).trans
        (I.sourceAuthority.trans hKAuth.symm)
      noMatchingDelegate := by
        rw [hU32 (by omega) (by omega), hPk (by omega) (by omega), hKAuth]
        exact I.noMatchingDelegate
      distinct := by
        rw [hKSrc, hKDst]
        exact I.distinct
      canonical := fun a ha b hb hEq => by
        rw [hK (by decide) (hSpanOf ha), hK (by decide) (hSpanOf hb)] at hEq
        exact I.canonical a ha b hb hEq
      balanceDisjoint := I.balanceDisjoint
      srcDstDisjoint := I.srcDstDisjoint
      debit := by
        rw [hBalSrc]
        exact I.debit
      credit := by
        rw [hBalDst]
        exact I.credit
      baseline := by
        unfold ConstructiveAuto.TransferBaseline
        intro hIs
        rw [hPlain] at hIs
        simp [hBase] at hIs
      directMode := by
        rw [hPlain]
        exact I.directMode
      callerSlots := fun a ha => by
        have hC := I.callerSlots a ha
        unfold CallerAccount at hC ⊢
        rw [hPriv]
        exact hC
      sourceSlotOk := hSlotOk I.sourceSlotOk
      mintSlotOk := hSlotOk I.mintSlotOk
      destSlotOk := hSlotOk I.destSlotOk
      authSlotOk := hSlotOk I.authSlotOk }

private theorem bid60_ok_good :
    rewardOk bidChain60 rewPid submitBidMetasAbi [rewBidderKey] (submitBidIx 300) = true := by
  have S := bid60_setup_good
  have hD := dispatch_eq_handler S (by decide)
  have hOp : byteArrayRead (submitBidIx 300) 0 = 2 := by decide
  rw [hOp] at hD
  have hDispEq : Percolator.RewardModule.dispatch ACC_MEM_LO S.slots.sPre =
      handleSubmitBid ACC_MEM_LO S.slots.sPre := by
    have h0 : ¬ ((2 : UInt8) == 0) = true := by decide
    have h1 : ¬ ((2 : UInt8) == 1) = true := by decide
    have h2 : ((2 : UInt8) == 2) = true := by decide
    dsimp only at hD
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2] at hD
    exact hD
  apply rewardOk_iff_ok.mpr
  change ∃ sPost, Percolator.RewardModule.dispatch ACC_MEM_LO S.slots.sPre = .ok () sPost
  rw [hDispEq]
  have f0 := S.facts 0 (by decide)
  have f1 := S.facts 1 (by decide)
  have f2 := S.facts 2 (by decide)
  have f3 := S.facts 3 (by decide)
  have f4 := S.facts 4 (by decide)
  have f5 := S.facts 5 (by decide)
  have f6 := S.facts 6 (by decide)
  have f7 := S.facts 7 (by decide)
  have hAc0 : S.slots.acct ⟨0, by decide⟩ = bidCfg0 := acctOrEmpty_of_lookup bid60_lookups.1
  have hAc1 : S.slots.acct ⟨1, by decide⟩ = bidEp0 := acctOrEmpty_of_lookup bid60_lookups.2.1
  have hAc2 : S.slots.acct ⟨2, by decide⟩ = bidRec0 := acctOrEmpty_of_lookup bid60_lookups.2.2.1
  have hAc4 : S.slots.acct ⟨4, by decide⟩ = bidSrc0 := acctOrEmpty_of_lookup bid60_lookups.2.2.2.1
  have hAc5 : S.slots.acct ⟨5, by decide⟩ = bidEsc0 := acctOrEmpty_of_lookup bid60_lookups.2.2.2.2.1
  have hAc6 : S.slots.acct ⟨6, by decide⟩ = bidMint0 := acctOrEmpty_of_lookup bid60_lookups.2.2.2.2.2
  have hSz0 : (S.slots.acct ⟨0, by decide⟩).data.size = 408 := hAc0 ▸ bid_props_cfg.1
  have hSz1 : (S.slots.acct ⟨1, by decide⟩).data.size = 112 := hAc1 ▸ bid_props_ep.1
  have hSz2 : (S.slots.acct ⟨2, by decide⟩).data.size = 120 := hAc2 ▸ bid_props_rec.1
  have hSz5 : (S.slots.acct ⟨5, by decide⟩).data.size = 165 := hAc5 ▸ bid_props_spl.2.2.1
  have hInfo0 := S.slots.slot_info (S.nonDup ⟨0, by decide⟩)
  have hInfo1 := S.slots.slot_info (S.nonDup ⟨1, by decide⟩)
  have hInfo2 := S.slots.slot_info (S.nonDup ⟨2, by decide⟩)
  have hInfo3 := S.slots.slot_info (S.nonDup ⟨3, by decide⟩)
  have hInfo4 := S.slots.slot_info (S.nonDup ⟨4, by decide⟩)
  have hInfo5 := S.slots.slot_info (S.nonDup ⟨5, by decide⟩)
  have hInfo6 := S.slots.slot_info (S.nonDup ⟨6, by decide⟩)
  have hInfo7 := S.slots.slot_info (S.nonDup ⟨7, by decide⟩)
  dsimp only at hInfo0 hInfo1 hInfo2 hInfo3 hInfo4 hInfo5 hInfo6 hInfo7
  have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hStLt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨sSlot, hGetSl, hFrSl, hSlPlain⟩ := fwd_getSlot_plain (s := S.slots.sPre) rfl
  have hSlAbv : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sSlot.mem x = S.slots.sPre.mem x := fun x hx =>
    hFrSl x (by
      rintro (hLt | hF)
      · omega
      · exact hF)
  have hSlU8 {p : Ptr} (h : ACC_MEM_LO.toNat ≤ p.toNat) : sSlot.readU8 p = S.slots.sPre.readU8 p := hSlAbv p h
  have hSlU32 {p : Ptr} (h1 : ACC_MEM_LO.toNat ≤ p.toNat) (h2 : p.toNat + 4 ≤ 2 ^ 64) :
      sSlot.readU32 p = S.slots.sPre.readU32 p :=
    readU32_eq_of_memEqRange h2 (fun x hx => hSlAbv x (by
      unfold inSpan at hx
      have h4 : (4 : UInt64).toNat = 4 := rfl
      omega))
  have hSlU64 {p : Ptr} (h1 : ACC_MEM_LO.toNat ≤ p.toNat) (h2 : p.toNat + 8 ≤ 2 ^ 64) :
      sSlot.readU64 p = S.slots.sPre.readU64 p :=
    readU64_eq_of_memEqRange h2 (fun x hx => hSlAbv x (by
      unfold inSpan at hx
      have h8 : (8 : UInt64).toNat = 8 := rfl
      omega))
  have hSlPk {p : Ptr} (h1 : ACC_MEM_LO.toNat ≤ p.toNat) (h2 : p.toNat + 32 ≤ 2 ^ 64) :
      readPubkey sSlot p = readPubkey S.slots.sPre p :=
    readPubkey_eq_of_mem_agree h2 (fun x hx => hSlAbv x (by
      unfold inSpanNat at hx
      omega))
  have hI0 := S.transferInputs (tok := ⟨7, by decide⟩) (src := ⟨4, by decide⟩)
    (mint := ⟨6, by decide⟩) (dst := ⟨5, by decide⟩) (auth := ⟨3, by decide⟩)
    (by decide)
    (by
      change metaIsWritable submitBidMetasAbi rewBidderTargetTokKey = true
      decide)
    (by
      change metaIsWritable submitBidMetasAbi rewTargetEscrowKey = true
      decide)
    hAc4 hAc6 hAc5 bid60_spl_facts
  have hISlot := transferInputs_of_getSlot hI0 hSlPlain hFrSl rfl
  have hRoomSl : StackRoom sSlot 377 := by
    rw [hSlPlain]
    exact ⟨by
      change 377 ≤ (STACK_MEM_HI - 40).toNat
      decide, by
      change (STACK_MEM_HI - 40).toNat ≤ STACK_MEM_HI.toNat
      decide⟩
  have hAuthSgSl : SplTokenSpecs.accCallerSigner sSlot (S.slots.slotPtr 3) = true := by
    have hEq : SplTokenSpecs.accCallerSigner sSlot (S.slots.slotPtr 3) =
        SplTokenSpecs.accCallerSigner S.slots.sPre (S.slots.slotPtr 3) := by
      unfold SplTokenSpecs.accCallerSigner
      have h1 : (S.slots.slotPtr 3 + ABI.accIsSignerOffset).toNat = (S.slots.slotPtr 3).toNat + 1 :=
        u64_add_ofNat_toNat_noWrap (a := S.slots.slotPtr 3) (k := 1) (by omega)
      have hMem1 : sSlot.mem (S.slots.slotPtr 3 + ABI.accIsSignerOffset) =
          S.slots.sPre.mem (S.slots.slotPtr 3 + ABI.accIsSignerOffset) :=
        hSlAbv _ (by omega)
      rw [hSlPlain]
      dsimp only
      rw [hMem1]
    rw [hEq]
    exact (accCallerSigner_iff_mem_signers bidChain60 submitBidMetasAbi [rewBidderKey]
      (submitBidIx 300) rewPid S.bounds rfl (j := 3) (by decide)
      (S.slots.hNonDup ⟨3, by decide⟩ (S.nonDup ⟨3, by decide⟩))).mpr (by
        change rewBidderKey ∈ [rewBidderKey]
        decide)
  obtain ⟨sCpi, hXferOk, hXferPost⟩ :=
    ConstructiveAuto.tokenTransferChecked_exec_ok hISlot hRoomSl hAuthSgSl
  have hBal5Post : sCpi.readU64 (dataPtr (S.slots.slotPtr 5) + 64) = 500 := by
    have hC := hXferPost.destBalance
    have hD5 : (dataPtr (S.slots.slotPtr 5)).toNat = (S.slots.slotPtr 5).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    have h64 : (dataPtr (S.slots.slotPtr 5) + SPL_TOKEN_AMOUNT_OFF).toNat =
        (dataPtr (S.slots.slotPtr 5)).toNat + 64 :=
      u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
    have hPre5 : splBalance sSlot (S.slots.slotPtr 5) = 200 := by
      unfold splBalance
      rw [hSlU64 (by omega) (by omega), show SPL_TOKEN_AMOUNT_OFF = 64 from rfl, f5.readU64 64 (by
        rw [hSz5]
        decide), hAc5]
      exact bid_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hPre5] at hC
    exact hC
  have hCpiSlot {j : Nat} (hj : j < 8) (hne4 : j ≠ 4) (hne5 : j ≠ 5) :
      ∀ x, inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, hj⟩).data.size x →
        sCpi.mem x = S.slots.sPre.mem x := by
    intro x hx
    have hIj := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
    dsimp only at hIj
    have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by
      unfold inSlotFull inSpanNat at hx
      omega
    have hNotFoot : ¬ (x.toNat < STACK_MEM_HI.toNat ∨
        ConstructiveAuto.transferBalanceWrites (S.slots.slotPtr 4) (S.slots.slotPtr 5) x) := by
      rintro (hSt | hTr)
      · omega
      · unfold ConstructiveAuto.transferBalanceWrites at hTr
        rcases hTr with h4 | h5
        · exact slot_inSlotFull_disjoint S hj (by decide) hne4 hx (by
            have hD4 : (dataPtr (S.slots.slotPtr 4)).toNat = (S.slots.slotPtr 4).toNat + 88 :=
              u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
            have h64 : (dataPtr (S.slots.slotPtr 4) + 64).toNat = (dataPtr (S.slots.slotPtr 4)).toNat + 64 :=
              u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
            have hSz4 : (S.slots.acct ⟨4, by decide⟩).data.size = 165 := hAc4 ▸ bid_props_spl.1
            unfold inSlotFull inSpanNat
            unfold inSpan at h4
            change (dataPtr (S.slots.slotPtr 4) + 64).toNat ≤ x.toNat ∧
              x.toNat < (dataPtr (S.slots.slotPtr 4) + 64).toNat + 8 at h4
            omega)
        · exact slot_inSlotFull_disjoint S hj (by decide) hne5 hx (by
            have hD5 : (dataPtr (S.slots.slotPtr 5)).toNat = (S.slots.slotPtr 5).toNat + 88 :=
              u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
            have h64 : (dataPtr (S.slots.slotPtr 5) + 64).toNat = (dataPtr (S.slots.slotPtr 5)).toNat + 64 :=
              u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
            unfold inSlotFull inSpanNat
            unfold inSpan at h5
            change (dataPtr (S.slots.slotPtr 5) + 64).toNat ≤ x.toNat ∧
              x.toNat < (dataPtr (S.slots.slotPtr 5) + 64).toNat + 8 at h5
            omega)
    exact (hXferPost.memory x hNotFoot).trans (hSlAbv x hLo)
  have hP := (fwd_parseIxOnly S.slots).run
  have hN1 : nextCursor (S.slots.slotPtr 0) S.slots.sPre = .ok (S.slots.slotPtr 1) S.slots.sPre :=
    (fwd_nextCursor S.slots (i := 0) (by decide)).run
  have hN2 : nextCursor (S.slots.slotPtr 1) S.slots.sPre = .ok (S.slots.slotPtr 2) S.slots.sPre :=
    (fwd_nextCursor S.slots (i := 1) (by decide)).run
  have hN3 : nextCursor (S.slots.slotPtr 2) S.slots.sPre = .ok (S.slots.slotPtr 3) S.slots.sPre :=
    (fwd_nextCursor S.slots (i := 2) (by decide)).run
  have hN4 : nextCursor (S.slots.slotPtr 3) S.slots.sPre = .ok (S.slots.slotPtr 4) S.slots.sPre :=
    (fwd_nextCursor S.slots (i := 3) (by decide)).run
  have hN5 : nextCursor (S.slots.slotPtr 4) S.slots.sPre = .ok (S.slots.slotPtr 5) S.slots.sPre :=
    (fwd_nextCursor S.slots (i := 4) (by decide)).run
  have hN6 : nextCursor (S.slots.slotPtr 5) S.slots.sPre = .ok (S.slots.slotPtr 6) S.slots.sPre :=
    (fwd_nextCursor S.slots (i := 5) (by decide)).run
  have hN7 : nextCursor (S.slots.slotPtr 6) S.slots.sPre = .ok (S.slots.slotPtr 7) S.slots.sPre :=
    (fwd_nextCursor S.slots (i := 6) (by decide)).run
  have hNd (j : Nat) (hj : j < 8) : S.slots.sPre.mem (S.slots.slotPtr j) = ABI.nonDupMarker :=
    (S.slots.slot_info (S.nonDup ⟨j, hj⟩)).2.2.1
  have hD0 : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD1 : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD2 : (dataPtr (S.slots.slotPtr 2)).toNat = (S.slots.slotPtr 2).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD5 : (dataPtr (S.slots.slotPtr 5)).toNat = (S.slots.slotPtr 5).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hPreStep {α : Type} {m : SolanaM α} {a : α} {s1 s2 : SvmState}
      (hm : m s1 = .ok a s2) {f : α → SolanaM Unit} : (m >>= f) s1 = f a s2 :=
    bid_bind_ok_rw hm
  have hReqT {cnd : Bool} {err : UInt64} {s : SvmState} (hc : cnd = true) :
      SolanaM.require cnd err s = .ok () s := by
    unfold SolanaM.require
    simp [hc, SolanaM.pure]
  have hNdOk (j : Nat) (hj : j < 8) :
      RewardModule.requireNonDup (S.slots.slotPtr j) S.slots.sPre = .ok () S.slots.sPre := by
    unfold RewardModule.requireNonDup
    exact (AccountView.requireNonDup_ok_iff ..).mpr ⟨hNd j hj, rfl⟩
  have hPkEqOk {u : SvmState} {a b : Ptr} (hEq : readPubkey u a = readPubkey u b) :
      pubkeyEq a b u = .ok true u :=
    (pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hEq).symm, rfl⟩
  have hPkNeOk {u : SvmState} {a b : Ptr} (hNe : readPubkey u a ≠ readPubkey u b) :
      pubkeyEq a b u = .ok false u :=
    (pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_false hNe).symm, rfl⟩
  have hChkCfg : checkRewardCfg (S.slots.slotPtr 0)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs bidChain60 submitBidMetasAbi [rewBidderKey]) + 8 +
        UInt64.ofNat (submitBidIx 300).size) S.slots.sPre = .ok () S.slots.sPre := by
    unfold checkRewardCfg
    rw [hPreStep (hPkEqOk (f0.owner.trans (bid_props_cfg.2.1.trans
      (serializeTx_progId_eq bidChain60 submitBidMetasAbi [rewBidderKey] (submitBidIx 300) rewPid S.bounds).symm)))]
    rw [hPreStep (hReqT rfl)]
    have hDL : AccountView.dataLen (S.slots.slotPtr 0) S.slots.sPre = .ok 408 S.slots.sPre := by
      change SvmStep.ok (S.slots.sPre.readU64 _) _ = _
      rw [f0.dataLen, hSz0]
      rfl
    rw [hPreStep hDL, hPreStep (hReqT (by decide))]
    have hM : loadU32 (dataPtr (S.slots.slotPtr 0)) RewOff.magic S.slots.sPre =
        .ok MAGIC_REWARD S.slots.sPre := by
      change SvmStep.ok (S.slots.sPre.readU32 _) _ = _
      rw [show RewOff.magic = 0 from rfl, f0.readU32 0 (by
        rw [hSz0]
        decide), hAc0]
      exact congrArg (fun x => SvmStep.ok x _) bid_props_cfg.2.2.1
    rw [hPreStep hM]
    exact hReqT (by decide)
  have hChkEp : checkEpochAcc (S.slots.slotPtr 1) (S.slots.slotPtr 0)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs bidChain60 submitBidMetasAbi [rewBidderKey]) + 8 +
        UInt64.ofNat (submitBidIx 300).size) S.slots.sPre = .ok () S.slots.sPre := by
    unfold checkEpochAcc
    rw [hPreStep (hPkEqOk (f1.owner.trans (bid_props_ep.2.1.trans
      (serializeTx_progId_eq bidChain60 submitBidMetasAbi [rewBidderKey] (submitBidIx 300) rewPid S.bounds).symm)))]
    rw [hPreStep (hReqT rfl)]
    have hDL : AccountView.dataLen (S.slots.slotPtr 1) S.slots.sPre = .ok 112 S.slots.sPre := by
      change SvmStep.ok (S.slots.sPre.readU64 _) _ = _
      rw [f1.dataLen, hSz1]
      rfl
    rw [hPreStep hDL, hPreStep (hReqT (by decide))]
    have hM : loadU32 (dataPtr (S.slots.slotPtr 1)) EpochOff.magic S.slots.sPre =
        .ok MAGIC_EPOCH S.slots.sPre := by
      change SvmStep.ok (S.slots.sPre.readU32 _) _ = _
      rw [show EpochOff.magic = 0 from rfl, f1.readU32 0 (by
        rw [hSz1]
        decide), hAc1]
      exact congrArg (fun x => SvmStep.ok x _) bid_props_ep.2.2.1
    rw [hPreStep hM, hPreStep (hReqT (by decide))]
    have hEpCfgEq : readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 1) + EpochOff.cfg) =
        readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 0)) := by
      rw [show EpochOff.cfg = 8 from rfl]
      exact (f1.readPubkey 8 (by
        rw [hSz1]
        decide)).trans ((hAc1 ▸ bid_props_ep.2.2.2.1).trans f0.key.symm)
    rw [hPreStep (hPkEqOk hEpCfgEq)]
    exact hReqT rfl
  have hIxAmt : sSlot.readU64
      (afterAccsPtr ACC_MEM_LO (txAccSpecs bidChain60 submitBidMetasAbi [rewBidderKey]) + 8 + 1) = 300 := by
    have hB2 := S.bounds.2.2
    have hAft : (afterAccsPtr ACC_MEM_LO (txAccSpecs bidChain60 submitBidMetasAbi [rewBidderKey])).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs bidChain60 submitBidMetasAbi [rewBidderKey]) := by
      unfold afterAccsPtr
      exact (S.bounds.valid_input rewPid).accPtr_toNat (k := S.slots.specs.length) (Nat.le_refl _)
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have h1n : (1 : UInt64).toNat = 1 := rfl
    have hIx8 : (afterAccsPtr ACC_MEM_LO (txAccSpecs bidChain60 submitBidMetasAbi [rewBidderKey]) + 8).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs bidChain60 submitBidMetasAbi [rewBidderKey]) + 8 := by
      rw [u64_add_toNat_noWrap (by
        rw [hAft, h8n]
        omega), hAft, h8n]
    have hIx1 : (afterAccsPtr ACC_MEM_LO (txAccSpecs bidChain60 submitBidMetasAbi [rewBidderKey]) + 8 + 1).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs bidChain60 submitBidMetasAbi [rewBidderKey]) + 8 + 1 := by
      rw [u64_add_toNat_noWrap (by
        rw [hIx8, h1n]
        omega), hIx8, h1n]
    rw [hSlU64 (by omega) (by omega)]
    have hRd := serializeTx_ix_readU64 S.bounds (pid := rewPid) (off := 1) (by decide)
    change S.slots.sPre.readU64
      (afterAccsPtr ACC_MEM_LO (txAccSpecs bidChain60 submitBidMetasAbi [rewBidderKey]) + 8 + 1) =
      byteArrayReadU64 (submitBidIx 300) 1 at hRd
    rw [hRd]
    decide +kernel
  have hKOf (j : Nat) (hj : j < 8) : (keyPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 8 := by
    have hIj := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
    dsimp only at hIj
    exact u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hSlK (j : Nat) (hj : j < 8) : readPubkey sSlot (keyPtr (S.slots.slotPtr j)) = S.slots.key ⟨j, hj⟩ := by
    have hIj := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
    dsimp only at hIj
    have hK := hKOf j hj
    exact (hSlPk (by omega) (by omega)).trans (S.facts j hj).key
  have hSlD0Pk (off : UInt64) (ho : off.toNat + 32 ≤ 408) :
      readPubkey sSlot (dataPtr (S.slots.slotPtr 0) + off) = byteArrayReadPubkey bidCfg0.data off.toNat := by
    have hA : (dataPtr (S.slots.slotPtr 0) + off).toNat = (dataPtr (S.slots.slotPtr 0)).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact (hSlPk (by omega) (by omega)).trans ((f0.readPubkey off (by
      rw [hSz0]
      omega)).trans (by rw [hAc0]))
  have hSlD2Pk (off : UInt64) (ho : off.toNat + 32 ≤ 120) :
      readPubkey sSlot (dataPtr (S.slots.slotPtr 2) + off) = byteArrayReadPubkey bidRec0.data off.toNat := by
    have hA : (dataPtr (S.slots.slotPtr 2) + off).toNat = (dataPtr (S.slots.slotPtr 2)).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact (hSlPk (by omega) (by omega)).trans ((f2.readPubkey off (by
      rw [hSz2]
      omega)).trans (by rw [hAc2]))
  have hCpiD1U64 (off : UInt64) (ho : off.toNat + 8 ≤ 112) :
      sCpi.readU64 (dataPtr (S.slots.slotPtr 1) + off) = byteArrayReadU64 bidEp0.data off.toNat := by
    have hA : (dataPtr (S.slots.slotPtr 1) + off).toNat = (dataPtr (S.slots.slotPtr 1)).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    have hEq := readU64_eq_of_memEqRange (s1 := sCpi) (s2 := S.slots.sPre)
      (a := dataPtr (S.slots.slotPtr 1) + off) (by omega) (fun x hx => hCpiSlot (j := 1) (by decide)
        (by decide) (by decide) x (by
          unfold inSlotFull inSpanNat
          unfold inSpan at hx
          have h8n : (8 : UInt64).toNat = 8 := rfl
          omega))
    exact hEq.trans ((f1.readU64 off (by
      rw [hSz1]
      omega)).trans (by rw [hAc1]))
  have hCpiD2U64 (off : UInt64) (ho : off.toNat + 8 ≤ 120) :
      sCpi.readU64 (dataPtr (S.slots.slotPtr 2) + off) = byteArrayReadU64 bidRec0.data off.toNat := by
    have hA : (dataPtr (S.slots.slotPtr 2) + off).toNat = (dataPtr (S.slots.slotPtr 2)).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    have hEq := readU64_eq_of_memEqRange (s1 := sCpi) (s2 := S.slots.sPre)
      (a := dataPtr (S.slots.slotPtr 2) + off) (by omega) (fun x hx => hCpiSlot (j := 2) (by decide)
        (by decide) (by decide) x (by
          unfold inSlotFull inSpanNat
          unfold inSpan at hx
          have h8n : (8 : UInt64).toNat = 8 := rfl
          omega))
    exact hEq.trans ((f2.readU64 off (by
      rw [hSz2]
      omega)).trans (by rw [hAc2]))
  let s1 := sCpi.writeU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids) 500
  let s2 := s1.writeU64 (dataPtr (S.slots.slotPtr 2) + BidOff.amount) 500
  suffices hMain : handleSubmitBid ACC_MEM_LO S.slots.sPre =
      log64 EVT_SUBMIT_BID 1 300 500 500 s2 from
    ⟨_, hMain.trans (fwd_log64 EVT_SUBMIT_BID 1 300 500 500 s2).run⟩
  have hN8Ix9 : (decide (UInt64.ofNat submitBidMetasAbi.length ≥ 8) &&
      decide (UInt64.ofNat (submitBidIx 300).size ≥ 9)) = true := by decide
  unfold handleSubmitBid
  rw [hPreStep hP]
  dsimp only [TxBuilderAuto.ixSlice, TxSlotBundle.progIdPtr, TxSlotBundle.specs]
  rw [hPreStep (hReqT hN8Ix9),
    hPreStep hN1, hPreStep hN2, hPreStep hN3, hPreStep hN4, hPreStep hN5, hPreStep hN6, hPreStep hN7,
    hPreStep (hNdOk 0 (by decide)), hPreStep (hNdOk 1 (by decide)), hPreStep (hNdOk 2 (by decide)),
    hPreStep (hNdOk 3 (by decide)), hPreStep (hNdOk 4 (by decide)), hPreStep (hNdOk 5 (by decide)),
    hPreStep (hNdOk 6 (by decide)), hPreStep (hNdOk 7 (by decide))]
  have hSg3 : AccountView.isSigner (S.slots.slotPtr 3) S.slots.sPre = .ok true S.slots.sPre := by
    change SvmStep.ok (S.slots.sPre.readU8 _ != 0) _ = _
    rw [bne_iff_ne.mpr (f3.signer.mpr (by
      change rewBidderKey ∈ [rewBidderKey]
      decide))]
  have hWr1 : AccountView.isWritable (S.slots.slotPtr 1) S.slots.sPre = .ok true S.slots.sPre := by
    change SvmStep.ok (S.slots.sPre.readU8 _ != 0) _ = _
    rw [bne_iff_ne.mpr (f1.writable.mpr (by
      change metaIsWritable submitBidMetasAbi rewEpochKey = true
      decide))]
  have hWr2 : AccountView.isWritable (S.slots.slotPtr 2) S.slots.sPre = .ok true S.slots.sPre := by
    change SvmStep.ok (S.slots.sPre.readU8 _ != 0) _ = _
    rw [bne_iff_ne.mpr (f2.writable.mpr (by
      change metaIsWritable submitBidMetasAbi rewReceiptKey = true
      decide))]
  rw [hPreStep hSg3, hPreStep (hReqT rfl), hPreStep hWr1, hPreStep (hReqT rfl),
    hPreStep hWr2, hPreStep (hReqT rfl), hPreStep hChkCfg, hPreStep hChkEp]
  have hActQ : loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.activeQuote S.slots.sPre = .ok 1_000 S.slots.sPre := by
    change SvmStep.ok (S.slots.sPre.readU64 _) _ = _
    rw [show RewOff.activeQuote = 360 from rfl, f0.readU64 360 (by
      rw [hSz0]
      decide), hAc0]
    exact congrArg (fun x => SvmStep.ok x _) bid_props_cfg.2.2.2.1
  rw [hPreStep hActQ, hPreStep (hReqT (by decide))]
  have hActEpEq : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 1)) =
      readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.activeEpochAcc) := by
    change accKey S.slots.sPre (S.slots.slotPtr 1) = _
    rw [f1.key, show RewOff.activeEpochAcc = 296 from rfl, f0.readPubkey 296 (by
      rw [hSz0]
      decide), hAc0]
    exact bid_props_cfg.2.2.2.2.1.symm
  rw [hPreStep (hPkEqOk hActEpEq), hPreStep (hReqT rfl)]
  have hSet0 : loadU8 (dataPtr (S.slots.slotPtr 1)) EpochOff.settled S.slots.sPre = .ok 0 S.slots.sPre := by
    change SvmStep.ok (S.slots.sPre.readU8 _) _ = _
    rw [show EpochOff.settled = 4 from rfl, f1.readU8 4 (by
      rw [hSz1]
      decide), hAc1]
    exact congrArg (fun x => SvmStep.ok x _) bid_props_ep.2.2.2.2.1
  rw [hPreStep hSet0, hPreStep (hReqT (by decide)), hPreStep hGetSl]
  have hEndSl : loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.endSlot sSlot = .ok 150 sSlot := by
    change SvmStep.ok (sSlot.readU64 _) _ = _
    have hA : (dataPtr (S.slots.slotPtr 1) + EpochOff.endSlot).toNat = (dataPtr (S.slots.slotPtr 1)).toNat + 88 :=
      u64_add_toNat_noWrap (by
        change (dataPtr (S.slots.slotPtr 1)).toNat + 88 < 2 ^ 64
        omega)
    rw [hSlU64 (by omega) (by omega), show EpochOff.endSlot = 88 from rfl, f1.readU64 88 (by
      rw [hSz1]
      decide), hAc1]
    exact congrArg (fun x => SvmStep.ok x _) bid_props_ep.2.2.2.2.2.2.2.2
  have hSlLt150 : decide (S.slots.sPre.slot < 150) = true := by
    rw [show S.slots.sPre.slot = 60 from rfl]
    decide
  rw [hPreStep hEndSl, hPreStep (hReqT hSlLt150)]
  rw [hPreStep (hPkEqOk ((hSlK 5 (by decide)).trans (bid_props_cfg.2.2.2.2.2.1.symm.trans
    (hSlD0Pk RewOff.targetEscrow (by decide)).symm))), hPreStep (hReqT rfl)]
  have hDL5 : AccountView.dataLen (S.slots.slotPtr 5) sSlot = .ok 165 sSlot := by
    change SvmStep.ok (sSlot.readU64 _) _ = _
    have h80 : (S.slots.slotPtr 5 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 5).toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (a := S.slots.slotPtr 5) (k := 80) (by omega)
    rw [hSlU64 (by omega) (by omega), f5.dataLen, hSz5]
    rfl
  rw [hPreStep hDL5, hPreStep (hReqT (by decide))]
  rw [hPreStep (hPkEqOk ((hSlK 6 (by decide)).trans (bid_props_cfg.2.2.2.2.2.2.1.symm.trans
    (hSlD0Pk RewOff.targetMint (by decide)).symm))), hPreStep (hReqT rfl)]
  rw [hPreStep (hPkEqOk ((hSlK 7 (by decide)).trans (bid_props_cfg.2.2.2.2.2.2.2.1.symm.trans
    (hSlD0Pk RewOff.targetTokProg (by decide)).symm))), hPreStep (hReqT rfl)]
  rw [hPreStep (hPkNeOk (by
    rw [hSlK 4 (by decide), hSlK 5 (by decide)]
    change rewBidderTargetTokKey ≠ rewTargetEscrowKey
    decide)), hPreStep (hReqT (by decide : (!false) = true))]
  have hLdAmt : loadU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs bidChain60 submitBidMetasAbi [rewBidderKey]) + 8)
      1 sSlot = .ok 300 sSlot := by
    change SvmStep.ok (sSlot.readU64 _) _ = _
    rw [hIxAmt]
  rw [hPreStep hLdAmt, hPreStep (hReqT (by decide))]
  have hOwn2 : readPubkey sSlot (ownerPtr (S.slots.slotPtr 2)) =
      readPubkey sSlot (afterAccsPtr ACC_MEM_LO (txAccSpecs bidChain60 submitBidMetasAbi [rewBidderKey]) + 8 +
        UInt64.ofNat (submitBidIx 300).size) := by
    have h40 : (ownerPtr (S.slots.slotPtr 2)).toNat = (S.slots.slotPtr 2).toNat + 40 :=
      u64_add_ofNat_toNat_noWrap (a := S.slots.slotPtr 2) (k := 40) (by omega)
    have hB2 := S.bounds.2.2
    have hAft : (afterAccsPtr ACC_MEM_LO (txAccSpecs bidChain60 submitBidMetasAbi [rewBidderKey])).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs bidChain60 submitBidMetasAbi [rewBidderKey]) := by
      unfold afterAccsPtr
      exact (S.bounds.valid_input rewPid).accPtr_toNat (k := S.slots.specs.length) (Nat.le_refl _)
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have hIx8 : (afterAccsPtr ACC_MEM_LO (txAccSpecs bidChain60 submitBidMetasAbi [rewBidderKey]) + 8).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs bidChain60 submitBidMetasAbi [rewBidderKey]) + 8 := by
      rw [u64_add_toNat_noWrap (by
        rw [hAft, h8n]
        omega), hAft, h8n]
    have hPidToNat : (afterAccsPtr ACC_MEM_LO (txAccSpecs bidChain60 submitBidMetasAbi [rewBidderKey]) + 8 +
        UInt64.ofNat (submitBidIx 300).size).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs bidChain60 submitBidMetasAbi [rewBidderKey]) + 8 +
        (submitBidIx 300).size := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), hIx8]
    rw [hSlPk (by omega) (by omega), hSlPk (by omega) (by omega)]
    change accOwner S.slots.sPre (S.slots.slotPtr 2) = _
    rw [f2.owner, hAc2, bid_props_rec.2.1]
    exact (serializeTx_progId_eq bidChain60 submitBidMetasAbi [rewBidderKey] (submitBidIx 300) rewPid
      S.bounds).symm
  rw [hPreStep (hPkEqOk hOwn2), hPreStep (hReqT rfl)]
  have hDL2 : AccountView.dataLen (S.slots.slotPtr 2) sSlot = .ok 120 sSlot := by
    change SvmStep.ok (sSlot.readU64 _) _ = _
    have h80 : (S.slots.slotPtr 2 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 2).toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (a := S.slots.slotPtr 2) (k := 80) (by omega)
    rw [hSlU64 (by omega) (by omega), f2.dataLen, hSz2]
    rfl
  rw [hPreStep hDL2, hPreStep (hReqT (by decide))]
  have hEpId : loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.epochId sSlot = .ok 1 sSlot := by
    change SvmStep.ok (sSlot.readU64 _) _ = _
    have h40 : (dataPtr (S.slots.slotPtr 1) + EpochOff.epochId).toNat =
        (dataPtr (S.slots.slotPtr 1)).toNat + 40 :=
      u64_add_ofNat_toNat_noWrap (a := dataPtr (S.slots.slotPtr 1)) (k := 40) (by omega)
    rw [hSlU64 (by omega) (by omega), show EpochOff.epochId = 40 from rfl, f1.readU64 40 (by
      rw [hSz1]
      decide), hAc1]
    exact congrArg (fun x => SvmStep.ok x _) bid_props_ep.2.2.2.2.2.1
  have hRMag : loadU32 (dataPtr (S.slots.slotPtr 2)) BidOff.magic sSlot = .ok MAGIC_BID sSlot := by
    change SvmStep.ok (sSlot.readU32 _) _ = _
    rw [show BidOff.magic = 0 from rfl, u64_add_0, hSlU32 (by omega) (by omega), ← u64_add_0 (dataPtr _),
      f2.readU32 0 (by
        rw [hSz2]
        decide), hAc2]
    exact congrArg (fun x => SvmStep.ok x _) bid_props_rec.2.2.1
  rw [hPreStep hEpId, hPreStep hRMag]
  have hMagNe0 : ¬ (MAGIC_BID == 0) = true := by decide
  rw [ite_eq_right hMagNe0, hPreStep (hReqT (by decide))]
  rw [hPreStep (hPkEqOk ((hSlD2Pk BidOff.cfg (by decide)).trans (bid_props_rec.2.2.2.1.trans
    (hSlK 0 (by decide)).symm))), hPreStep (hReqT rfl)]
  rw [hPreStep (hPkEqOk ((hSlD2Pk BidOff.epochAcc (by decide)).trans (bid_props_rec.2.2.2.2.1.trans
    (hSlK 1 (by decide)).symm))), hPreStep (hReqT rfl)]
  rw [hPreStep (hPkEqOk ((hSlD2Pk BidOff.bidder (by decide)).trans (bid_props_rec.2.2.2.2.2.1.trans
    (hSlK 3 (by decide)).symm))), hPreStep (hReqT rfl)]
  have hRecId : loadU64 (dataPtr (S.slots.slotPtr 2)) BidOff.epochId sSlot = .ok 1 sSlot := by
    change SvmStep.ok (sSlot.readU64 _) _ = _
    have h104 : (dataPtr (S.slots.slotPtr 2) + BidOff.epochId).toNat =
        (dataPtr (S.slots.slotPtr 2)).toNat + 104 :=
      u64_add_ofNat_toNat_noWrap (a := dataPtr (S.slots.slotPtr 2)) (k := 104) (by omega)
    rw [hSlU64 (by omega) (by omega), show BidOff.epochId = 104 from rfl, f2.readU64 104 (by
      rw [hSz2]
      decide), hAc2]
    exact congrArg (fun x => SvmStep.ok x _) bid_props_rec.2.2.2.2.2.2.1
  rw [hPreStep hRecId, hPreStep (hReqT (by decide))]
  have hPreBal : loadU64 (dataPtr (S.slots.slotPtr 5)) 64 sSlot = .ok 200 sSlot := by
    change SvmStep.ok (sSlot.readU64 _) _ = _
    have h64 : (dataPtr (S.slots.slotPtr 5) + 64).toNat = (dataPtr (S.slots.slotPtr 5)).toNat + 64 :=
      u64_add_ofNat_toNat_noWrap (a := dataPtr (S.slots.slotPtr 5)) (k := 64) (by omega)
    rw [hSlU64 (by omega) (by omega), f5.readU64 64 (by
      rw [hSz5]
      decide), hAc5]
    exact congrArg (fun x => SvmStep.ok x _) bid_props_spl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTDec : loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.targetDecimals sSlot = .ok 6 sSlot := by
    change SvmStep.ok (sSlot.readU8 _) _ = _
    have h7 : (dataPtr (S.slots.slotPtr 0) + RewOff.targetDecimals).toNat =
        (dataPtr (S.slots.slotPtr 0)).toNat + 7 :=
      u64_add_ofNat_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (k := 7) (by omega)
    rw [hSlU8 (by omega), show RewOff.targetDecimals = 7 from rfl, f0.readU8 7 (by
      rw [hSz0]
      decide), hAc0]
    exact congrArg (fun x => SvmStep.ok x _) bid_props_cfg.2.2.2.2.2.2.2.2
  have hXferOk' : CPI.tokenTransferChecked (S.slots.slotPtr 7) (S.slots.slotPtr 4)
      (S.slots.slotPtr 6) (S.slots.slotPtr 5) (S.slots.slotPtr 3) 300 6 sSlot = .ok () sCpi :=
    hXferOk
  rw [hPreStep hPreBal, hPreStep hTDec, hPreStep hXferOk']
  have hPostBal : loadU64 (dataPtr (S.slots.slotPtr 5)) 64 sCpi = .ok 500 sCpi := by
    change SvmStep.ok (sCpi.readU64 _) _ = _
    rw [hBal5Post]
  have hSub : checkedSub64 500 200 Err.arithmeticOverflow sCpi = .ok 300 sCpi := rfl
  have hLdTB : loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.totalBids sCpi = .ok 200 sCpi := by
    change SvmStep.ok (sCpi.readU64 _) _ = _
    rw [hCpiD1U64 EpochOff.totalBids (by decide)]
    exact congrArg (fun x => SvmStep.ok x _) bid_props_ep.2.2.2.2.2.2.2.1
  have hAdd1 : checkedAdd64 200 300 sCpi = .ok 500 sCpi := rfl
  have hLdVB : loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.virtBids sCpi = .ok 1_000 sCpi := by
    change SvmStep.ok (sCpi.readU64 _) _ = _
    rw [hCpiD1U64 EpochOff.virtBids (by decide)]
    exact congrArg (fun x => SvmStep.ok x _) bid_props_ep.2.2.2.2.2.2.1
  have hAdd2 : checkedAdd64 500 1_000 sCpi = .ok 1_500 sCpi := rfl
  have hLdRA : loadU64 (dataPtr (S.slots.slotPtr 2)) BidOff.amount sCpi = .ok 200 sCpi := by
    change SvmStep.ok (sCpi.readU64 _) _ = _
    rw [hCpiD2U64 BidOff.amount (by decide)]
    exact congrArg (fun x => SvmStep.ok x _) bid_props_rec.2.2.2.2.2.2.2
  rw [hPreStep hPostBal, hPreStep hSub, hPreStep (hReqT (by decide)),
    hPreStep hLdTB, hPreStep hAdd1, hPreStep hLdVB, hPreStep hAdd2,
    hPreStep hLdRA, hPreStep hAdd1]
  have hSt1 : storeU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.totalBids 500 sCpi =
      .ok () s1 := rfl
  have hSt2 : storeU64 (dataPtr (S.slots.slotPtr 2)) BidOff.amount 500 s1 =
      .ok () s2 := rfl
  rw [hPreStep hSt1, hPreStep hSt2]

theorem submitBidTransfersEscrowAndCreditsReceiptNV_proved :
    SubmitBidTransfersEscrowAndCreditsReceiptNV := by
  have hU := submitBidTransfersEscrowAndCreditsReceipt_proved bidChain60 rewPid submitBidMetasAbi
    [rewBidderKey] (submitBidIx 300) bid60_setup_good bid60_live (by decide) (by decide) (by decide) bid60_ok_good
  rcases hU with ⟨cfg, ep, rec, bidder, srcTok, escrow, tMint, tTok, rest, ep', rec',
    hMs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨src', hSrcLk, _, hSrcAmt⟩, ⟨esc', hEscLk, _, hEscAmt⟩,
    hEpLk, hRecLk, hTotEq, _, _, _, _, _, _, hRecAmt, _, _⟩
  cases hMs
  have hEp0 : bidChain60.accts rewEpochKey = some bidEp0 := rfl
  have hRec0 : bidChain60.accts rewReceiptKey = some bidRec0 := rfl
  have hSrc0 : bidChain60.accts rewBidderTargetTokKey = some bidSrc0 := rfl
  have hEsc0 : bidChain60.accts rewTargetEscrowKey = some bidEsc0 := rfl
  have hRecMagNe : bidMagic bidRec0.data ≠ 0 := by decide +kernel
  have hA1 : bidChain60.acctOrEmpty rewEpochKey = bidEp0 := acctOrEmpty_of_lookup hEp0
  have hA2 : bidChain60.acctOrEmpty rewReceiptKey = bidRec0 := acctOrEmpty_of_lookup hRec0
  have hA4 : bidChain60.acctOrEmpty rewBidderTargetTokKey = bidSrc0 := acctOrEmpty_of_lookup hSrc0
  have hA5 : bidChain60.acctOrEmpty rewTargetEscrowKey = bidEsc0 := acctOrEmpty_of_lookup hEsc0
  have hAmt300 : byteArrayReadU64 (submitBidIx 300) 1 = 300 := by decide +kernel
  dsimp only at hTotEq hRecAmt hSrcAmt hEscAmt
  rw [hA1, hAmt300] at hTotEq
  rw [hA2, hAmt300] at hRecAmt
  rw [hA4, hAmt300] at hSrcAmt
  rw [hA5, hAmt300] at hEscAmt
  simp only [hRecMagNe, ↓reduceIte] at hRecAmt
  exact ⟨bidChain60, rewPid, rewCfgKey, rewEpochKey, rewReceiptKey, rewBidderKey,
    rewBidderTargetTokKey, rewTargetEscrowKey, rewTargetMintKey, 300,
    bidEp0, bidRec0, bidSrc0, bidEsc0, ep', rec', src', esc',
    bid60_setup_good, bid60_live, by decide, by decide, by decide, by decide,
    hEp0, hRec0, hSrc0, hEsc0, bid60_ok_good,
    hEpLk, hRecLk, hSrcLk, hEscLk, hTotEq, hRecAmt, hSrcAmt, hEscAmt⟩

theorem submitBidRejectsBadAuthClosedOrAliasedNV_proved :
    SubmitBidRejectsBadAuthClosedOrAliasedNV := by
  have hRej := submitBidRejectsBadAuthClosedOrAliased_proved.1 bidChain60 rewPid
    ⟨rewCfgKey, false⟩ ⟨rewEpochKey, true⟩ ⟨rewReceiptKey, true⟩ ⟨rewBidderKey, false⟩
    [⟨rewBidderTargetTokKey, true⟩, ⟨rewTargetEscrowKey, true⟩, ⟨rewTargetMintKey, false⟩,
      ⟨splTokenProgId, false⟩]
    [] (submitBidIx 300) bid60_setup_unsigned (by decide) (by decide)
    (Or.inr (Or.inr (Or.inl (by decide))))
  exact ⟨bidChain60, rewPid, rewCfgKey, rewEpochKey, rewReceiptKey, rewBidderKey,
    rewBidderTargetTokKey, rewTargetEscrowKey, rewTargetMintKey, 300,
    bid60_setup_unsigned, bid60_setup_good, by decide, by decide, by decide,
    hRej.1, hRej.2, bid60_ok_good⟩

end Percolator.Reward.Proofs
