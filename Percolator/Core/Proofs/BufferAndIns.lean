import Percolator.Core.Audit.BufferAndIns
import Percolator.Core.Abi.BufferAndIns
import Percolator.Core.Proofs.Cash
import Percolator.Core.Proofs.BufferAndInsSafety
import Percolator.Core.Proofs.VaultPayoutsNV
import Percolator.Verify.AbstractVaultSpecsCollateral
import Percolator.Verify.PromiseCoreFlatWithdrawFwd
import Percolator.Verify.PromiseCoreDebitFwd

/-!
# Percolator.Core.Proofs.BufferAndIns

Kernel-pure proofs directly over REAL compiled `Percolator.Core.dispatch` for the 4 remaining
`Percolator.Core.VaultOps` opcodes — with ZERO shadow `VerifiedCpiHandler2` handlers:
- Op 9 (`IxOp.withdrawInsurance`, `VaultOps.handleWithdrawInsurance`)
- Op 24 (`IxOp.depositBuffer`, `VaultOps.handleDepositBuffer`)
- Op 25 (`IxOp.withdrawBuffer`, `VaultOps.handleWithdrawBuffer`)
- Op 21 (`IxOp.claimReward`, `VaultOps.handleClaimReward`)

Reuses `AbstractVaultSpecsCollateral` (`handleWithdrawInsurance_gen`, `handleDepositBuffer_gen_noWrap`,
`handleWithdrawBuffer_gen`, `handleClaimReward_complete`), `PromiseCoreDebitFwd` (`reaches_transfer`),
`PromiseCoreFlatWithdrawFwd`, `SplTokenSpecs.mirrorExecTransferChecked_base`, and `Core.Abi.BufferAndIns`.
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.CpiReadback
open LeanSVM.Verify.ConstructivePdaTransferAuto LeanSVM.Verify.SplExitAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl (dexSolvent amountIx depositBufferHandler depositHandler VaultSlot
  payoutHandler withdrawInsuranceHandler withdrawBufferHandler claimRewardHandler PayoutRead)
open Percolator.Core.Kernels Percolator.Core.VaultOps Percolator.Core.Abi
open Percolator.Verify.AbstractVaultSpecs Percolator.Verify.AbstractToken2022VaultCpi
open Percolator.Verify.TypedChainComposition

/-! ### 4. Shared Concrete Fixture & Constructive Forward Witnesses (Ops 9, 24, 25, 21) -/

private def bufInsChain : Chain := WitnessAuto.mkChain 1 bufInsAccts

private abbrev wInsMetas : List TxAccMeta :=
  withdrawInsuranceMetas abiDexKey abiWMktKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey
private abbrev dBufMetas : List TxAccMeta :=
  depositBufferMetas abiDexKey abiWMktKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey
private abbrev wBufMetas : List TxAccMeta :=
  withdrawBufferMetas abiDexKey abiWMktKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey
private abbrev cRewMetas : List TxAccMeta :=
  claimRewardMetas abiDexKey abiWMktKey abiWOwnerKey abiWMintKey abiVaultKey abiWDestKey

private theorem bufIns_lookups :
    bufInsChain.accts abiDexKey = some bufInsDexAcct ∧
    bufInsChain.accts abiWMktKey = some bufInsMktAcct ∧
    bufInsChain.accts abiVaultKey = some openVaultAcct ∧
    bufInsChain.accts abiWDestKey = some openUserTokAcct ∧
    bufInsChain.accts abiWMintKey = some abiMintAcct :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private structure BufInsProps : Prop where
  dexSz     : bufInsDexAcct.data.size = Dex.size.toNat
  mktSz     : bufInsMktAcct.data.size = Market.size.toNat
  vaultSz   : openVaultAcct.data.size = 165
  tokSz     : openUserTokAcct.data.size = 165
  dexMagic  : (Dex.readBytes bufInsDexAcct.data).magic = MAGIC_DEX
  quoteMint : (Dex.readBytes bufInsDexAcct.data).quoteMint = abiWMintKey
  vaultPda  : (Dex.readBytes bufInsDexAcct.data).vaultPda = abiVaultKey
  vaultBal  : (Dex.readBytes bufInsDexAcct.data).vaultBalance = 1_000_000
  totIns    : (Dex.readBytes bufInsDexAcct.data).totalInsurance = 200_000
  totRew    : (Dex.readBytes bufInsDexAcct.data).totalRewards = 200_000
  totBuf    : (Dex.readBytes bufInsDexAcct.data).totalBuffer = 200_000
  decimals  : (Dex.readBytes bufInsDexAcct.data).decimals = 6
  vaultBump : (Dex.readBytes bufInsDexAcct.data).vaultBump = 255
  mktMagic  : (Market.readBytes bufInsMktAcct.data).magic = MAGIC_MARKET
  status    : (Market.readBytes bufInsMktAcct.data).status = STATUS_ACTIVE
  mktDex    : (Market.readBytes bufInsMktAcct.data).dex = abiDexKey
  ins       : (Market.readBytes bufInsMktAcct.data).insurance = 200_000
  insAuth   : (Market.readBytes bufInsMktAcct.data).insuranceAuth = abiWOwnerKey
  rewAcc    : (Market.readBytes bufInsMktAcct.data).rewardAccrued = 200_000
  rewRec    : (Market.readBytes bufInsMktAcct.data).rewardRecipient = abiWOwnerKey
  buf       : (Market.readBytes bufInsMktAcct.data).buffer = 200_000
  bufAuth   : (Market.readBytes bufInsMktAcct.data).bufferAuth = abiWOwnerKey
  solvent   : dexSolvent (Dex.readBytes bufInsDexAcct.data)

private theorem bufIns_data_props : BufInsProps :=
  { dexSz     := by decide +kernel
    mktSz     := by decide +kernel
    vaultSz   := by decide +kernel
    tokSz     := by decide +kernel
    dexMagic  := by decide +kernel
    quoteMint := by decide +kernel
    vaultPda  := by decide +kernel
    vaultBal  := by decide +kernel
    totIns    := by decide +kernel
    totRew    := by decide +kernel
    totBuf    := by decide +kernel
    decimals  := by decide +kernel
    vaultBump := by decide +kernel
    mktMagic  := by decide +kernel
    status    := by decide +kernel
    mktDex    := by decide +kernel
    ins       := by decide +kernel
    insAuth   := by decide +kernel
    rewAcc    := by decide +kernel
    rewRec    := by decide +kernel
    buf       := by decide +kernel
    bufAuth   := by decide +kernel
    solvent   := by
      unfold dexSolvent
      decide +kernel }

private theorem bufIns_vaultLive (ms : List TxAccMeta) : VaultLive bufInsChain ms := by
  refine ⟨?_, ?_⟩
  · intro k _ a ha
    have hMem := List.mem_of_find?_eq_some ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro k _ a ha hOwn hSz hNat
    have hMem := List.mem_of_find?_eq_some ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd (by decide +kernel : openVaultAcct.splIsNative = 0) hNat
    · exact absurd (by decide +kernel : openUserTokAcct.splIsNative = 0) hNat
    · exact absurd hSz (by decide +kernel)

private theorem bufIns_deposit_splFacts :
    SplTransferFacts openUserTokAcct abiMintAcct openVaultAcct abiWMintKey abiWOwnerKey 40_000 6 := by
  constructor
  all_goals decide +kernel

private theorem bufIns_withdraw_splFacts :
    SplTransferFacts openVaultAcct abiMintAcct openUserTokAcct abiWMintKey abiVaultKey 40_000 6 := by
  constructor
  all_goals decide +kernel

private theorem writeU64_3_eq_mk (s : SvmState) (p1 v1 p2 v2 p3 v3 : UInt64) :
    let t := ((s.writeU64 p1 v1).writeU64 p2 v2).writeU64 p3 v3
    t = { s with mem := t.mem, stackSp := s.stackSp } := by
  cases s
  rfl

private theorem stackRoom_of_same_sp {s t : SvmState} {n : Nat}
    (h : t = { s with mem := t.mem, stackSp := s.stackSp }) (hr : MathSpecs.StackRoom s n) :
    MathSpecs.StackRoom t n := by
  rw [h]
  exact hr

private theorem payout_performs {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (hLen : 7 ≤ ms.length)
    (authOff stateBucketOff dexBucketOff : UInt64) (allowZeroAll isReward : Bool)
    (hAuthFit : authOff.toNat + 32 ≤ Market.size.toNat)
    (hStFit : stateBucketOff.toNat + 8 ≤ Market.size.toNat)
    (hDexBFit : dexBucketOff.toNat + 8 ≤ Dex.size.toNat)
    {r : PayoutRead} {res : UInt64 × UInt64 × UInt64} {fs₁ fs₂ : Contract.Words}
    (hEv : (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).eval
      (Query.inputs c ms sg ix pid (if isReward then rewardIndex hLen else vaultIndex hLen)) 0 =
      .ok (r, res, fs₁, fs₂)) :
    let idx := if isReward then rewardIndex hLen else vaultIndex hLen
    let cur : Query.Cursor VaultSlot := Query.slotCursor S.slots idx
    (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).run (pure 0) cur S.slots.sPre =
      wordStores (cur.slot .state).dataPtr fs₁
        (wordStores (cur.slot .dex).dataPtr fs₂
          ((payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).after r 0 res cur))
        S.slots.sPre := by
  intro idx cur
  let x := Query.inputs c ms sg ix pid idx
  have hIxFit : ix.size < 2 ^ 64 := by
    have := S.bounds.2.2
    omega
  have hPacket : cur.ix.len.toNat = x.ix.size := by
    change (UInt64.ofNat ix.size).toNat = ix.size
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxFit]
  have hReads : 9 ≤ x.ix.size → Query.Decodes 9 x cur S.slots.sPre := fun h9 =>
    Query.decodeSlots S.slots idx (fun i => S.nonDup (idx i)) (fun _ _ => rfl) h9
  have hBound := payoutHandler_bounded authOff stateBucketOff dexBucketOff allowZeroAll
    hAuthFit hStFit hDexBFit
  have hP := (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).performs
    hBound hPacket hReads (rfl : (pure (0 : UInt64) : SolanaM UInt64) S.slots.sPre = .ok 0 S.slots.sPre)
  dsimp only [x] at hP
  rw [hEv] at hP
  exact hP

/-- Unified constructive forward execution for Op 9 (`k = 0`) and Op 25 (`k = 1`) via DSL `payoutHandler`. -/
private theorem draw_dispatch_ok (k : UInt8) {ms : List TxAccMeta} {ix : ByteArray}
    (hMs : ms = wInsMetas) (hIx : ix = amountIx (Percolator.InsuranceModule.poolWithdrawOp k) 40_000)
    (S : LocalTxSetup bufInsChain ms [abiWOwnerKey] ix abiVaultPid)
    (hTag : S.slots.sPre.readU8 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8) =
      Percolator.InsuranceModule.poolWithdrawOp k) :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO (serializeTx bufInsChain ms [abiWOwnerKey] ix abiVaultPid) =
      .ok () t := by
  subst hMs hIx
  have hL := bufIns_lookups
  have hP := bufIns_data_props
  have hA0 : S.slots.acct ⟨0, by decide⟩ = bufInsDexAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.1
  have hA1 : S.slots.acct ⟨1, by decide⟩ = bufInsMktAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.1
  have hA3 : S.slots.acct ⟨3, by decide⟩ = openUserTokAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.1
  have hA4 : S.slots.acct ⟨4, by decide⟩ = abiMintAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.2
  have hA5 : S.slots.acct ⟨5, by decide⟩ = openVaultAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.1
  have f0 := S.facts 0 (by decide)
  have hSz0 : (S.slots.acct ⟨0, by decide⟩).data.size = Dex.size.toNat := hA0 ▸ hP.dexSz
  have hSz1 : (S.slots.acct ⟨1, by decide⟩).data.size = Market.size.toNat := hA1 ▸ hP.mktSz
  have hValid9 : ValidSerializedInput S.slots.sPre ACC_MEM_LO S.slots.specs 9 := S.slots.validInput
  let bk := Percolator.Verify.PromiseCoreDebitFwd.bucket k
  have hDisp := Percolator.Verify.PromiseCoreDebitFwd.dispatch_draw hValid9 hTag
  have hAuthFit : bk.authority.toNat + 32 ≤ Market.size.toNat := by
    dsimp only [bk, Percolator.Verify.PromiseCoreDebitFwd.bucket]
    split
    · decide
    · decide
  let s1 := S.slots.sPre.writeU64 (S.slots.dataPtr 1 + bk.cash) (200_000 - 40_000)
  let s2 := s1.writeU64 (S.slots.dataPtr 0 + bk.total) (200_000 - 40_000)
  let stg := s2.writeU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) (1_000_000 - 40_000)
  have own (j : Nat) (hj : j < wInsMetas.length)
      (hd : (⟨j, hj⟩ : Fin wInsMetas.length) ∈ [⟨0, by decide⟩, ⟨1, by decide⟩])
      (off : UInt64) (fit : off.toNat + 8 ≤ (S.slots.acct ⟨j, hj⟩).data.size) (v : UInt64) {u : SvmState}
      (hu : MemStackOr S.slots.sPre u (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩])) :
      MemStackOr S.slots.sPre (u.writeU64 (AccountView.dataPtr (S.slots.slotPtr j) + off) v)
        (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩]) :=
    hu.trans_same ((memStackOr_writeU64 v ((S.facts j hj).field fit).2.1).weaken
      (fun _ hx => WireAuto.in_dirtyData_padded (b := S.slots) (i := ⟨j, hj⟩) hd rfl (off := off) (w := 8)
        (Nat.le_trans fit (Nat.le_add_right _ _)) hx))
  have hStagedFrame : MemStackOr S.slots.sPre stg (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩]) :=
    own 0 (by decide) (by simp) Dex.vaultBalanceOff (by
        rw [hSz0]
        decide) _
      (own 0 (by decide) (by simp) bk.total (by
          rw [hSz0]
          exact bk.totalFits) _
        (own 1 (by decide) (by simp) bk.cash (by
            rw [hSz1]
            exact bk.cashFits) _ (fun _ _ => rfl)))
  have hStagedEq : stg = { S.slots.sPre with mem := stg.mem, stackSp := S.slots.sPre.stackSp } :=
    writeU64_3_eq_mk S.slots.sPre _ _ _ _ _ _
  have hTI := pdaTransferInputs S (tok := ⟨6, by decide⟩) (src := ⟨5, by decide⟩)
    (mint := ⟨4, by decide⟩) (dst := ⟨3, by decide⟩) (auth := ⟨5, by decide⟩)
    (by simp) (S.metaWritable ⟨5, by decide⟩ rfl) (S.metaWritable ⟨3, by decide⟩ rfl)
    (by
      rw [hA5, hA4, hA3]
      exact bufIns_withdraw_splFacts)
  have hJ := transferInputs_after S hTI
    (by
      rw [hA5]
      rfl)
    (by
      rw [hA3]
      rfl) hStagedEq hStagedFrame (by simp)
  have hSeed : readPubkey stg (AccountView.keyPtr (S.slots.slotPtr 0)) = abiDexKey :=
    ((S.slots.hdr_unchanged_of_inDirtyDataSlots hStagedFrame (S.nonDup ⟨0, by decide⟩)).readPubkey
      (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨0, by decide⟩)) (off := ABI.accKeyOffset)
      (by decide)).symm.trans f0.key
  have hAuth : accKey stg (S.slots.slotPtr 5) = abiVaultKey :=
    key_after S hStagedFrame (i := ⟨5, by decide⟩) (by simp)
  have hCaller : stg.callerProgramId = pubkeyToBytes abiVaultPid :=
    (congrArg SvmState.callerProgramId hStagedEq).trans
      (serializeTx_resets_runtime bufInsChain wInsMetas [abiWOwnerKey]
        (amountIx (Percolator.InsuranceModule.poolWithdrawOp k) 40_000) abiVaultPid).2.2.2.2
  obtain ⟨⟨⟩, u, hCpiRun, _, _⟩ := tokenTransferCheckedSigned_succeeds_general
    (tag := TAG_DEX_VAULT) (bump := 255) hJ (stackRoom_of_same_sp hStagedEq (S.room (by decide)))
    (inAccMem_iff_spanValid.mpr f0.keySpan) (hCaller ▸ (rfl : (pubkeyToBytes abiVaultPid).length = 32))
    (by
      rw [hSeed, hCaller, hAuth]
      exact concreteTypedWorld.hVaultDerived)
    (hAuth.symm ▸ concreteTypedWorld.hVaultOff)
  let idx : VaultSlot → Fin wInsMetas.length := vaultIndex (Nat.le_refl 7)
  let x := Query.inputs bufInsChain wInsMetas [abiWOwnerKey]
    (amountIx (Percolator.InsuranceModule.poolWithdrawOp k) 40_000) abiVaultPid idx
  let cur : Query.Cursor VaultSlot := Query.slotCursor S.slots idx
  have hEv : (payoutHandler bk.authority bk.cash bk.total false).eval x 0 =
      .ok (⟨40_000, 200_000, 200_000, 1_000_000, 6, 255⟩, (160_000, 160_000, 960_000),
        [(bk.cash, 160_000)],
        [(bk.total, 160_000), (Dex.vaultBalanceOff, 960_000)]) := by
    rw [payoutHandler_eval_ok_iff]
    have hADex : x.acct .dex = bufInsDexAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.1
    have hASt : x.acct .state = bufInsMktAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.1
    have hAVault : x.acct .vault = openVaultAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.1
    have hAMint : x.acct .mint = abiMintAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.2
    rw [hADex, hASt, hAVault, hAMint]
    have hAmtIx : byteArrayReadU64 (amountIx (Percolator.InsuranceModule.poolWithdrawOp k) 40_000) 1 = 40_000 := by
      dsimp only [Percolator.InsuranceModule.poolWithdrawOp]
      split
      · decide +kernel
      · decide +kernel
    have hAuthW : byteArrayReadPubkey bufInsMktAcct.data bk.authority.toNat = abiWOwnerKey := by
      dsimp only [bk, Percolator.Verify.PromiseCoreDebitFwd.bucket]
      split
      · exact hP.insAuth
      · exact hP.bufAuth
    have hCashW : byteArrayReadU64 bufInsMktAcct.data bk.cash.toNat = 200_000 := by
      dsimp only [bk, Percolator.Verify.PromiseCoreDebitFwd.bucket]
      split
      · exact hP.ins
      · exact hP.buf
    have hTotW : byteArrayReadU64 bufInsDexAcct.data bk.total.toNat = 200_000 := by
      dsimp only [bk, Percolator.Verify.PromiseCoreDebitFwd.bucket]
      split
      · exact hP.totIns
      · exact hP.totBuf
    have hVbW : byteArrayReadU64 bufInsDexAcct.data Dex.vaultBalanceOff.toNat = 1_000_000 := hP.vaultBal
    have hDecB : byteArrayRead bufInsDexAcct.data Dex.decimalsOff.toNat = 6 := by decide +kernel
    have hBumpB : byteArrayRead bufInsDexAcct.data Dex.vaultBumpOff.toNat = 255 := by decide +kernel
    dsimp only [x, Query.inputs, idx, vaultIndex, vaultSlotFin]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hAmtIx, hAuthW, hCashW, hTotW, hVbW, hDecB, hBumpB]
    exact ⟨by simp [amountIx, ByteArray.size], by decide, rfl, rfl, rfl, rfl, rfl, hP.dexSz ▸ rfl, hP.dexMagic,
      rfl, hP.mktSz ▸ rfl, hP.mktMagic, hP.mktDex, by decide, rfl, Or.inl rfl,
      hP.quoteMint, hP.vaultPda, rfl, rfl, by decide, by decide, by decide, trivial,
      by decide, by decide, rfl, trivial, trivial⟩
  have hPerf := payout_performs S (Nat.le_refl 7) bk.authority bk.cash bk.total false false
    hAuthFit bk.cashFits bk.totalFits hEv
  simp only [Bool.false_eq_true, ↓reduceIte] at hPerf
  refine ⟨u, ?_⟩
  change Percolator.Core.dispatch ACC_MEM_LO S.slots.sPre = .ok () u
  rw [hDisp]
  unfold Percolator.Verify.PromiseCoreDebitFwd.draw runVault7
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind]
  refine (bind_ok (fwd_parseStrict7 S.slots PErr.aliasedAccounts (Nat.le_refl 7) fun j _ => S.nonDup j).run).trans ?_
  dsimp only
  have hFun :
      (fun i : VaultSlot => match i with
          | .dex => S.slots.slotPtr 0 | .state => S.slots.slotPtr 1 | .auth => S.slots.slotPtr 2
          | .tok => S.slots.slotPtr 3 | .mint => S.slots.slotPtr 4 | .vault => S.slots.slotPtr 5
          | .tokProg => S.slots.slotPtr 6) = cur.slot := by
    funext i
    cases i
    all_goals rfl
  have hRunEq :
      (payoutHandler bk.authority bk.cash bk.total false).run (pure 0)
        ⟨(fun i : VaultSlot => match i with
            | .dex => S.slots.slotPtr 0 | .state => S.slots.slotPtr 1 | .auth => S.slots.slotPtr 2
            | .tok => S.slots.slotPtr 3 | .mint => S.slots.slotPtr 4 | .vault => S.slots.slotPtr 5
            | .tokProg => S.slots.slotPtr 6),
          TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr⟩ S.slots.sPre =
      (payoutHandler bk.authority bk.cash bk.total false).run (pure 0) cur S.slots.sPre := by
    rw [hFun]
    rfl
  refine hRunEq.trans ?_
  rw [hPerf]
  dsimp only [payoutHandler, LeanSVM.Verify.VerifiedCpiHandler.splAfter,
    LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.after, Percolator.Core.Impl.payoutSplCall,
    cur, Query.slotCursor, idx, vaultIndex, vaultSlotFin]
  rw [wordStores_cons, wordStores_nil, wordStores_cons, wordStores_cons, wordStores_nil]
  dsimp only [LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.run]
  exact hCpiRun.run

private theorem op9_localSetup (sg : List Pubkey) :
    LocalTxSetup bufInsChain wInsMetas sg (withdrawInsuranceIx 40_000) abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem op24_localSetup (sg : List Pubkey) :
    LocalTxSetup bufInsChain dBufMetas sg (depositBufferIx 40_000) abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem op25_localSetup (sg : List Pubkey) :
    LocalTxSetup bufInsChain wBufMetas sg (withdrawBufferIx 40_000) abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem op21_localSetup (sg : List Pubkey) :
    LocalTxSetup bufInsChain cRewMetas sg (claimRewardIx 40_000) abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem op9_dispatch_ok :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx bufInsChain wInsMetas [abiWOwnerKey] (withdrawInsuranceIx 40_000) abiVaultPid) = .ok () t := by
  have S := op9_localSetup [abiWOwnerKey]
  have hTag : S.slots.sPre.readU8 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8) =
      Percolator.InsuranceModule.poolWithdrawOp 0 := by
    have h0 := S.ixByte 0 (by decide)
    rw [u64_add_0] at h0
    exact h0.trans (by decide)
  exact draw_dispatch_ok 0 rfl rfl S hTag

private theorem op25_dispatch_ok :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx bufInsChain wBufMetas [abiWOwnerKey] (withdrawBufferIx 40_000) abiVaultPid) = .ok () t := by
  have S := op25_localSetup [abiWOwnerKey]
  have hTag : S.slots.sPre.readU8 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8) =
      Percolator.InsuranceModule.poolWithdrawOp 1 := by
    have h0 := S.ixByte 0 (by decide)
    rw [u64_add_0] at h0
    exact h0.trans (by decide)
  exact draw_dispatch_ok 1 rfl rfl S hTag

private theorem depositBuffer_performs {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (hLen : 7 ≤ ms.length)
    {r : Percolator.Core.Impl.DepositRead} {res : UInt64 × UInt64 × UInt64} {fs₁ fs₂ : Contract.Words}
    (hEv : depositBufferHandler.eval (Query.inputs c ms sg ix pid (vaultIndex hLen)) 0 =
      .ok (r, res, fs₁, fs₂)) :
    let cur : Query.Cursor VaultSlot := Query.slotCursor S.slots (vaultIndex hLen)
    depositBufferHandler.run (pure 0) cur S.slots.sPre =
      wordStores (cur.slot .state).dataPtr fs₁
        (wordStores (cur.slot .dex).dataPtr fs₂
          (depositBufferHandler.after r 0 res cur)) S.slots.sPre := by
  intro cur
  let idx : VaultSlot → Fin ms.length := vaultIndex hLen
  let x := Query.inputs c ms sg ix pid idx
  have hIxFit : ix.size < 2 ^ 64 := by
    have := S.bounds.2.2
    omega
  have hPacket : cur.ix.len.toNat = x.ix.size := by
    change (UInt64.ofNat ix.size).toNat = ix.size
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxFit]
  have hReads : 9 ≤ x.ix.size → Query.Decodes 9 x cur S.slots.sPre := fun h9 =>
    Query.decodeSlots S.slots idx (fun i => S.nonDup (idx i)) (fun _ _ => rfl) h9
  have hBound : depositBufferHandler.Bounded :=
    depositHandler_bounded Market.size MAGIC_MARKET Market.dexOff Market.bufferOff
      Dex.totalBufferOff true (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
  have hP := depositBufferHandler.performs hBound hPacket hReads
    (rfl : (pure (0 : UInt64) : SolanaM UInt64) S.slots.sPre = .ok 0 S.slots.sPre)
  dsimp only [x, idx] at hP
  rw [hEv] at hP
  exact hP

private theorem op24_dispatch_ok_of
    (S : LocalTxSetup bufInsChain dBufMetas [abiWOwnerKey] (depositBufferIx 40_000) abiVaultPid) :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx bufInsChain dBufMetas [abiWOwnerKey] (depositBufferIx 40_000) abiVaultPid) = .ok () t := by
  have hDisp := dispatch_op24_eq S (by decide) (by decide)
  have hL := bufIns_lookups
  have hA0 : S.slots.acct ⟨0, by decide⟩ = bufInsDexAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.1
  have hA1 : S.slots.acct ⟨1, by decide⟩ = bufInsMktAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.1
  have hA3 : S.slots.acct ⟨3, by decide⟩ = openUserTokAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.1
  have hA4 : S.slots.acct ⟨4, by decide⟩ = abiMintAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.2
  have hA5 : S.slots.acct ⟨5, by decide⟩ = openVaultAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.1
  let idx : VaultSlot → Fin dBufMetas.length := vaultIndex (Nat.le_refl 7)
  let x := Query.inputs bufInsChain dBufMetas [abiWOwnerKey] (depositBufferIx 40_000) abiVaultPid idx
  let cur : Query.Cursor VaultSlot := Query.slotCursor S.slots idx
  have hP := bufIns_data_props
  have hEv : depositBufferHandler.eval x 0 =
      .ok (⟨40_000, 200_000, 200_000, 1_000_000, 6⟩, (240_000, 240_000, 1_040_000),
        [(Market.bufferOff, 240_000)],
        [(Dex.totalBufferOff, 240_000), (Dex.vaultBalanceOff, 1_040_000)]) := by
    unfold depositBufferHandler
    rw [depositHandler_eval_ok_iff]
    have hADex : x.acct .dex = bufInsDexAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.1
    have hASt : x.acct .state = bufInsMktAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.1
    have hAVault : x.acct .vault = openVaultAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.1
    have hAMint : x.acct .mint = abiMintAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.2
    rw [hADex, hASt, hAVault, hAMint]
    have hStByte : byteArrayRead bufInsMktAcct.data Market.statusOff.toNat = STATUS_ACTIVE := by
      have hEq : ∀ d, byteArrayRead d Market.statusOff.toNat = (Market.readBytes d).status := fun _ => rfl
      rw [hEq]
      exact hP.status
    have hBufWord : byteArrayReadU64 bufInsMktAcct.data Market.bufferOff.toNat = 200_000 := by
      have hEq : ∀ d, byteArrayReadU64 d Market.bufferOff.toNat = (Market.readBytes d).buffer := fun _ => rfl
      rw [hEq]
      exact hP.buf
    have hTotBufWord : byteArrayReadU64 bufInsDexAcct.data Dex.totalBufferOff.toNat = 200_000 := by
      have hEq : ∀ d, byteArrayReadU64 d Dex.totalBufferOff.toNat = (Dex.readBytes d).totalBuffer := fun _ => rfl
      rw [hEq]
      exact hP.totBuf
    have hVbWord : byteArrayReadU64 bufInsDexAcct.data Dex.vaultBalanceOff.toNat = 1_000_000 := by
      have hEq : ∀ d, byteArrayReadU64 d Dex.vaultBalanceOff.toNat = (Dex.readBytes d).vaultBalance := fun _ => rfl
      rw [hEq]
      exact hP.vaultBal
    have hDecByte : byteArrayRead bufInsDexAcct.data Dex.decimalsOff.toNat = 6 := by
      have hEq : ∀ d, byteArrayRead d Dex.decimalsOff.toNat = (Dex.readBytes d).decimals := fun _ => rfl
      rw [hEq]
      exact hP.decimals
    have hDexMag : byteArrayReadU32 bufInsDexAcct.data 0 = MAGIC_DEX := by
      have hEq : ∀ d, byteArrayReadU32 d 0 = (Dex.readBytes d).magic := fun _ => rfl
      rw [hEq]
      exact hP.dexMagic
    have hMktMag : byteArrayReadU32 bufInsMktAcct.data 0 = MAGIC_MARKET := by
      have hEq : ∀ d, byteArrayReadU32 d 0 = (Market.readBytes d).magic := fun _ => rfl
      rw [hEq]
      exact hP.mktMagic
    have hMktDexPk : byteArrayReadPubkey bufInsMktAcct.data Market.dexOff.toNat = abiDexKey := by
      have hEq : ∀ d, byteArrayReadPubkey d Market.dexOff.toNat = (Market.readBytes d).dex := fun _ => rfl
      rw [hEq]
      exact hP.mktDex
    have hQmPk : byteArrayReadPubkey bufInsDexAcct.data Dex.quoteMintOff.toNat = abiWMintKey := by
      have hEq : ∀ d, byteArrayReadPubkey d Dex.quoteMintOff.toNat = (Dex.readBytes d).quoteMint := fun _ => rfl
      rw [hEq]
      exact hP.quoteMint
    have hVpPk : byteArrayReadPubkey bufInsDexAcct.data Dex.vaultPdaOff.toNat = abiVaultKey := by
      have hEq : ∀ d, byteArrayReadPubkey d Dex.vaultPdaOff.toNat = (Dex.readBytes d).vaultPda := fun _ => rfl
      rw [hEq]
      exact hP.vaultPda
    refine ⟨by decide, by decide, by decide, by decide,
      (fun _ => ⟨by decide, by decide⟩),
      rfl, (by
        rw [hP.dexSz]
        rfl), hDexMag,
      rfl, (by
        rw [hP.mktSz]
        rfl), hMktMag,
      by decide, hMktDexPk, Or.inl rfl,
      hQmPk, hVpPk, rfl, rfl, by decide,
      (fun _ => Or.inl hStByte),
      (by
        simp only [Percolator.Core.Impl.DepositRead.mk.injEq]
        exact ⟨by decide +kernel, hBufWord.symm, hTotBufWord.symm, hVbWord.symm, hDecByte.symm⟩),
      by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩
  have hPerf := depositBuffer_performs S (Nat.le_refl 7) hEv
  obtain ⟨s1, hs1⟩ : ∃ t, t = S.slots.sPre.writeU64 (S.slots.dataPtr 1 + Market.bufferOff) 240_000 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ t, t = s1.writeU64 (S.slots.dataPtr 0 + Dex.totalBufferOff) 240_000 := ⟨_, rfl⟩
  obtain ⟨sMid, hsMid⟩ : ∃ t, t = s2.writeU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) 1_040_000 := ⟨_, rfl⟩
  have hp1 : s1 = { S.slots.sPre with mem := s1.mem, stackSp := S.slots.sPre.stackSp } := writeU64_plain hs1
  have hp2 : s2 = { S.slots.sPre with mem := s2.mem, stackSp := S.slots.sPre.stackSp } := by
    rw [writeU64_plain hs2, hp1]
  have hp3 : sMid = { S.slots.sPre with mem := sMid.mem, stackSp := S.slots.sPre.stackSp } := by
    rw [writeU64_plain hsMid, hp2]
  have hDexSz : Dex.size.toNat ≤ (S.slots.acct ⟨0, by decide⟩).data.size := by
    rw [hA0]
    decide +kernel
  have hMktSz : Market.size.toNat ≤ (S.slots.acct ⟨1, by decide⟩).data.size := by
    rw [hA1]
    decide +kernel
  have hf1 : MemStackOr S.slots.sPre s1 (TxCommitFrame.dirtyData S.slots [⟨1, by decide⟩]) := by
    rw [hs1]
    exact writeU64_dirty_step S (k := ⟨1, by decide⟩) (off := Market.bufferOff) hMktSz (by decide)
  have hf2 : MemStackOr s1 s2 (TxCommitFrame.dirtyData S.slots [⟨0, by decide⟩]) := by
    rw [hs2]
    exact writeU64_dirty_step S (k := ⟨0, by decide⟩) (off := Dex.totalBufferOff) hDexSz (by decide)
  have hf3 : MemStackOr s2 sMid (TxCommitFrame.dirtyData S.slots [⟨0, by decide⟩]) := by
    rw [hsMid]
    exact writeU64_dirty_step S (k := ⟨0, by decide⟩) (off := Dex.vaultBalanceOff) hDexSz (by decide)
  have hFw : MemStackOr S.slots.sPre sMid (TxCommitFrame.dirtyData S.slots [⟨1, by decide⟩, ⟨0, by decide⟩]) :=
    writes_join hf1 (hf2.trans_same hf3)
  have hTI := S.transferInputs (tok := ⟨6, by decide⟩) (src := ⟨3, by decide⟩)
    (mint := ⟨4, by decide⟩) (dst := ⟨5, by decide⟩) (auth := ⟨2, by decide⟩)
    (by decide) (S.metaWritable ⟨3, by decide⟩ rfl) (S.metaWritable ⟨5, by decide⟩ rfl)
    hA3 hA4 hA5 bufIns_deposit_splFacts
  have hJ := transferInputs_canonical_after S hTI
    (by
      rw [hA3]
      rfl)
    (by
      rw [hA5]
      rfl)
    hp3
    hFw (by
      intro i hi hMem
      simp only [Fin.ext_iff, List.mem_cons, List.not_mem_nil, or_false] at hi hMem
      rcases hi with h | h | h | h | h
      all_goals rcases hMem with hm | hm
      all_goals exact absurd (h.symm.trans hm) (by decide))
  have hAuthSig : SplTokenSpecs.accCallerSigner sMid (S.slots.slotPtr 2) = true := by
    have hPriv : sMid.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges := by rw [hp3]
    have hMem2 : sMid.mem (S.slots.slotPtr 2 + ABI.accIsSignerOffset) =
        S.slots.sPre.mem (S.slots.slotPtr 2 + ABI.accIsSignerOffset) :=
      ((S.slots.hdr_unchanged_of_inDirtyDataSlots hFw (S.nonDup ⟨2, by decide⟩))
        (S.slots.slotPtr 2 + ABI.accIsSignerOffset) (by
          have hSpan : (S.slots.slotPtr 2).toNat + 88 < 2 ^ 64 := hJ.authoritySpan.2
          have h1 : ABI.accIsSignerOffset.toNat = 1 := rfl
          have h88 : (88 : UInt64).toNat = 88 := rfl
          have hAdd : (S.slots.slotPtr 2 + ABI.accIsSignerOffset).toNat = (S.slots.slotPtr 2).toNat + 1 :=
            u64_add_toNat_noWrap (by omega)
          change (S.slots.slotPtr 2).toNat ≤ (S.slots.slotPtr 2 + ABI.accIsSignerOffset).toNat ∧
            (S.slots.slotPtr 2 + ABI.accIsSignerOffset).toNat < (S.slots.slotPtr 2).toNat + 88
          omega)).symm
    have hEq : ∀ {s s' : SvmState} {acc : AccountView},
        s'.callerSlotPrivileges = s.callerSlotPrivileges →
        s'.mem (acc + ABI.accIsSignerOffset) = s.mem (acc + ABI.accIsSignerOffset) →
        SplTokenSpecs.accCallerSigner s' acc = SplTokenSpecs.accCallerSigner s acc := by
      intro s s' acc hp hm
      unfold SplTokenSpecs.accCallerSigner
      rw [hp, hm]
    exact (hEq hPriv hMem2).trans (S.accCallerSigner (i := ⟨2, by decide⟩) (List.mem_singleton_self _))
  have hRoom : StackRoom sMid 377 := by
    have hR : StackRoom S.slots.sPre 377 := S.room (by decide)
    unfold StackRoom at hR ⊢
    rw [hp3]
    exact hR
  obtain ⟨⟨⟩, t, eXfer, _, _⟩ := tokenTransferChecked_succeeds hJ hRoom hAuthSig
  refine ⟨t, ?_⟩
  rw [hDisp]
  unfold handleDepositBuffer runVault7
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind]
  refine (bind_ok (fwd_parseStrict7 S.slots PErr.aliasedAccounts (by decide) fun j _ => S.nonDup j).run).trans ?_
  dsimp only
  have hFun :
      (fun i : VaultSlot => match i with
          | .dex => S.slots.slotPtr 0 | .state => S.slots.slotPtr 1 | .auth => S.slots.slotPtr 2
          | .tok => S.slots.slotPtr 3 | .mint => S.slots.slotPtr 4 | .vault => S.slots.slotPtr 5
          | .tokProg => S.slots.slotPtr 6) = cur.slot := by
    funext i
    cases i
    all_goals rfl
  have hRunEq :
      depositBufferHandler.run (pure 0)
        { slot := fun i : VaultSlot => match i with
            | .dex => S.slots.slotPtr 0 | .state => S.slots.slotPtr 1 | .auth => S.slots.slotPtr 2
            | .tok => S.slots.slotPtr 3 | .mint => S.slots.slotPtr 4 | .vault => S.slots.slotPtr 5
            | .tokProg => S.slots.slotPtr 6
          ix := TxBuilderAuto.ixSlice S.slots, pid := S.slots.progIdPtr } S.slots.sPre =
      depositBufferHandler.run (pure 0) cur S.slots.sPre := by
    rw [hFun]
    rfl
  refine hRunEq.trans ?_
  rw [hPerf]
  dsimp only [depositBufferHandler, depositHandler, LeanSVM.Verify.VerifiedCpiHandler.splAfter,
    LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.after, Percolator.Core.Impl.depositSplCall,
    cur, Query.slotCursor, idx, vaultIndex, vaultSlotFin]
  rw [wordStores_cons, wordStores_nil]
  have hD1 : AccountView.dataPtr (S.slots.slotPtr ↑(1 : Fin 7)) = S.slots.dataPtr 1 := rfl
  have hD0 : AccountView.dataPtr (S.slots.slotPtr ↑(0 : Fin 7)) = S.slots.dataPtr 0 := rfl
  rw [hD1, ← hs1, wordStores_cons, hD0, ← hs2, wordStores_cons, wordStores_nil, ← hsMid]
  dsimp only [LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.run]
  exact eXfer.run

private theorem op24_dispatch_ok :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx bufInsChain dBufMetas [abiWOwnerKey] (depositBufferIx 40_000) abiVaultPid) = .ok () t :=
  op24_dispatch_ok_of (op24_localSetup [abiWOwnerKey])

private theorem op21_dispatch_ok_of
    (S : LocalTxSetup bufInsChain cRewMetas [abiWOwnerKey] (claimRewardIx 40_000) abiVaultPid) :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx bufInsChain cRewMetas [abiWOwnerKey] (claimRewardIx 40_000) abiVaultPid) = .ok () t := by
  have hDisp := dispatch_op21_eq S (by decide) (by decide)
  have hL := bufIns_lookups
  have hP := bufIns_data_props
  have hA0 : S.slots.acct ⟨0, by decide⟩ = bufInsDexAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.1
  have hA1 : S.slots.acct ⟨1, by decide⟩ = bufInsMktAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.1
  have hA3 : S.slots.acct ⟨3, by decide⟩ = abiMintAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.2
  have hA4 : S.slots.acct ⟨4, by decide⟩ = openVaultAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.1
  have hA5 : S.slots.acct ⟨5, by decide⟩ = openUserTokAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.1
  have f0 := S.facts 0 (by decide)
  have hSz0 : (S.slots.acct ⟨0, by decide⟩).data.size = Dex.size.toNat := hA0 ▸ hP.dexSz
  have hSz1 : (S.slots.acct ⟨1, by decide⟩).data.size = Market.size.toNat := hA1 ▸ hP.mktSz
  let s1 := S.slots.sPre.writeU64 (S.slots.dataPtr 1 + Market.rewardAccruedOff) (200_000 - 40_000)
  let s2 := s1.writeU64 (S.slots.dataPtr 0 + Dex.totalRewardsOff) (200_000 - 40_000)
  let stg := s2.writeU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) (1_000_000 - 40_000)
  have own (j : Nat) (hj : j < cRewMetas.length)
      (hd : (⟨j, hj⟩ : Fin cRewMetas.length) ∈ [⟨0, by decide⟩, ⟨1, by decide⟩])
      (off : UInt64) (fit : off.toNat + 8 ≤ (S.slots.acct ⟨j, hj⟩).data.size) (v : UInt64) {u : SvmState}
      (hu : MemStackOr S.slots.sPre u (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩])) :
      MemStackOr S.slots.sPre (u.writeU64 (AccountView.dataPtr (S.slots.slotPtr j) + off) v)
        (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩]) :=
    hu.trans_same ((memStackOr_writeU64 v ((S.facts j hj).field fit).2.1).weaken
      (fun _ hx => WireAuto.in_dirtyData_padded (b := S.slots) (i := ⟨j, hj⟩) hd rfl (off := off) (w := 8)
        (Nat.le_trans fit (Nat.le_add_right _ _)) hx))
  have hStagedFrame : MemStackOr S.slots.sPre stg (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩]) :=
    own 0 (by decide) (by simp) Dex.vaultBalanceOff (by
        rw [hSz0]
        decide) _
      (own 0 (by decide) (by simp) Dex.totalRewardsOff (by
          rw [hSz0]
          decide) _
        (own 1 (by decide) (by simp) Market.rewardAccruedOff (by
            rw [hSz1]
            decide) _ (fun _ _ => rfl)))
  have hStagedEq : stg = { S.slots.sPre with mem := stg.mem, stackSp := S.slots.sPre.stackSp } :=
    writeU64_3_eq_mk S.slots.sPre _ _ _ _ _ _
  have hTI := pdaTransferInputs S (tok := ⟨6, by decide⟩) (src := ⟨4, by decide⟩)
    (mint := ⟨3, by decide⟩) (dst := ⟨5, by decide⟩) (auth := ⟨4, by decide⟩)
    (by simp) (S.metaWritable ⟨4, by decide⟩ rfl) (S.metaWritable ⟨5, by decide⟩ rfl)
    (by
      rw [hA4, hA3, hA5]
      exact bufIns_withdraw_splFacts)
  have hJ := transferInputs_after S hTI
    (by
      rw [hA4]
      rfl)
    (by
      rw [hA5]
      rfl) hStagedEq hStagedFrame (by simp)
  have hSeed : readPubkey stg (AccountView.keyPtr (S.slots.slotPtr 0)) = abiDexKey :=
    ((S.slots.hdr_unchanged_of_inDirtyDataSlots hStagedFrame (S.nonDup ⟨0, by decide⟩)).readPubkey
      (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨0, by decide⟩)) (off := ABI.accKeyOffset)
      (by decide)).symm.trans f0.key
  have hAuth : accKey stg (S.slots.slotPtr 4) = abiVaultKey :=
    key_after S hStagedFrame (i := ⟨4, by decide⟩) (by simp)
  have hCaller : stg.callerProgramId = pubkeyToBytes abiVaultPid :=
    (congrArg SvmState.callerProgramId hStagedEq).trans
      (serializeTx_resets_runtime bufInsChain cRewMetas [abiWOwnerKey] (claimRewardIx 40_000) abiVaultPid).2.2.2.2
  obtain ⟨⟨⟩, u, hCpiRun, _, _⟩ := tokenTransferCheckedSigned_succeeds_general
    (tag := TAG_DEX_VAULT) (bump := 255) hJ (stackRoom_of_same_sp hStagedEq (S.room (by decide)))
    (inAccMem_iff_spanValid.mpr f0.keySpan) (hCaller ▸ (rfl : (pubkeyToBytes abiVaultPid).length = 32))
    (by
      rw [hSeed, hCaller, hAuth]
      exact concreteTypedWorld.hVaultDerived)
    (hAuth.symm ▸ concreteTypedWorld.hVaultOff)
  let idx : VaultSlot → Fin cRewMetas.length := rewardIndex (Nat.le_refl 7)
  let x := Query.inputs bufInsChain cRewMetas [abiWOwnerKey] (claimRewardIx 40_000) abiVaultPid idx
  let cur : Query.Cursor VaultSlot := Query.slotCursor S.slots idx
  have hEv : claimRewardHandler.eval x 0 =
      .ok (⟨40_000, 200_000, 200_000, 1_000_000, 6, 255⟩, (160_000, 160_000, 960_000),
        [(Market.rewardAccruedOff, 160_000)],
        [(Dex.totalRewardsOff, 160_000), (Dex.vaultBalanceOff, 960_000)]) := by
    unfold claimRewardHandler
    rw [payoutHandler_eval_ok_iff]
    have hADex : x.acct .dex = bufInsDexAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.1
    have hASt : x.acct .state = bufInsMktAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.1
    have hAVault : x.acct .vault = openVaultAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.1
    have hAMint : x.acct .mint = abiMintAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.2
    rw [hADex, hASt, hAVault, hAMint]
    have hAmtIx : byteArrayReadU64 (claimRewardIx 40_000) 1 = 40_000 := by decide +kernel
    have hDecB : byteArrayRead bufInsDexAcct.data Dex.decimalsOff.toNat = 6 := by decide +kernel
    have hBumpB : byteArrayRead bufInsDexAcct.data Dex.vaultBumpOff.toNat = 255 := by decide +kernel
    have hRewW : byteArrayReadU64 bufInsMktAcct.data Market.rewardAccruedOff.toNat = 200_000 := hP.rewAcc
    have hTotRewW : byteArrayReadU64 bufInsDexAcct.data Dex.totalRewardsOff.toNat = 200_000 := hP.totRew
    have hVbW : byteArrayReadU64 bufInsDexAcct.data Dex.vaultBalanceOff.toNat = 1_000_000 := hP.vaultBal
    dsimp only [x, Query.inputs, idx, rewardIndex, rewardSlotFin]
    simp only [Bool.true_and, hAmtIx, hRewW, hTotRewW, hVbW, hDecB, hBumpB]
    exact ⟨by decide, by decide, rfl, rfl, rfl, rfl, rfl, hP.dexSz ▸ rfl, hP.dexMagic,
      rfl, hP.mktSz ▸ rfl, hP.mktMagic, hP.mktDex, by decide, hP.rewRec, Or.inl rfl,
      hP.quoteMint, hP.vaultPda, rfl, rfl, by decide, by decide, by decide, rfl,
      by decide, by decide, rfl, trivial, trivial⟩
  have hPerf := payout_performs S (Nat.le_refl 7) Market.rewardRecipientOff Market.rewardAccruedOff
    Dex.totalRewardsOff true true (by decide) (by decide) (by decide) hEv
  simp only [↓reduceIte] at hPerf
  refine ⟨u, ?_⟩
  rw [hDisp]
  unfold handleClaimReward runReward7 claimRewardHandler
  simp only [RewardTransferAccs.unpack, unpack7, bind_assoc, pure_bind]
  refine (bind_ok (fwd_parseStrict7 S.slots PErr.aliasedAccounts (Nat.le_refl 7) fun j _ => S.nonDup j).run).trans ?_
  dsimp only
  have hFun :
      (fun i : VaultSlot => match i with
          | .dex => S.slots.slotPtr 0 | .state => S.slots.slotPtr 1 | .auth => S.slots.slotPtr 2
          | .mint => S.slots.slotPtr 3 | .vault => S.slots.slotPtr 4 | .tok => S.slots.slotPtr 5
          | .tokProg => S.slots.slotPtr 6) = cur.slot := by
    funext i
    cases i
    all_goals rfl
  have hRunEq :
      (payoutHandler Market.rewardRecipientOff Market.rewardAccruedOff Dex.totalRewardsOff true).run (pure 0)
        ⟨(fun i : VaultSlot => match i with
            | .dex => S.slots.slotPtr 0 | .state => S.slots.slotPtr 1 | .auth => S.slots.slotPtr 2
            | .mint => S.slots.slotPtr 3 | .vault => S.slots.slotPtr 4 | .tok => S.slots.slotPtr 5
            | .tokProg => S.slots.slotPtr 6),
          TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr⟩ S.slots.sPre =
      (payoutHandler Market.rewardRecipientOff Market.rewardAccruedOff Dex.totalRewardsOff true).run
        (pure 0) cur S.slots.sPre := by
    rw [hFun]
    rfl
  refine hRunEq.trans ?_
  rw [hPerf]
  dsimp only [payoutHandler, LeanSVM.Verify.VerifiedCpiHandler.splAfter,
    LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.after, Percolator.Core.Impl.payoutSplCall,
    cur, Query.slotCursor, idx, rewardIndex, rewardSlotFin]
  rw [wordStores_cons, wordStores_nil, wordStores_cons, wordStores_cons, wordStores_nil]
  dsimp only [LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.run]
  exact hCpiRun.run

private theorem op21_dispatch_ok :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx bufInsChain cRewMetas [abiWOwnerKey] (claimRewardIx 40_000) abiVaultPid) = .ok () t :=
  op21_dispatch_ok_of (op21_localSetup [abiWOwnerKey])

private theorem dex_with_vb_ti (d : Dex) (v t : UInt64) :
    ({ d with vaultBalance := v, totalInsurance := t }).vaultBalance = v ∧
    ({ d with vaultBalance := v, totalInsurance := t }).totalInsurance = t := ⟨rfl, rfl⟩

private theorem dex_with_vb_tb (d : Dex) (v t : UInt64) :
    ({ d with vaultBalance := v, totalBuffer := t }).vaultBalance = v ∧
    ({ d with vaultBalance := v, totalBuffer := t }).totalBuffer = t := ⟨rfl, rfl⟩

private theorem dex_with_vb_tr (d : Dex) (v t : UInt64) :
    ({ d with vaultBalance := v, totalRewards := t }).vaultBalance = v ∧
    ({ d with vaultBalance := v, totalRewards := t }).totalRewards = t := ⟨rfl, rfl⟩

private theorem mkt_with_ins (m : Market) (v : UInt64) : ({ m with insurance := v }).insurance = v := rfl

private theorem mkt_with_buf (m : Market) (v : UInt64) : ({ m with buffer := v }).buffer = v := rfl

private theorem mkt_with_rew (m : Market) (v : UInt64) : ({ m with rewardAccrued := v }).rewardAccrued = v := rfl

/-! ### 5. The 8 Non-Vacuity Witnesses & Master Theorem `bufferAndIns_complete` -/

theorem op9_2022_dispatch_ok :
    Contract.succeeded (Percolator.Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi bufIns2022Chain wIns2022Metas [abiWOwnerKey]
        (withdrawInsuranceIx 40_000) abiVaultPid token2022CpiHandler)) = true :=
  (op9_iff_and_t22_nv (op9_localSetup [abiWOwnerKey])
    (coreOk_of_dispatch_ok op9_dispatch_ok.choose_spec)).2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem withdrawInsuranceBooksAndAuthNV_proved : WithdrawInsuranceBooksAndAuthNV := by
  have hS := op9_localSetup [abiWOwnerKey]
  have hOk := coreOk_of_dispatch_ok op9_dispatch_ok.choose_spec
  obtain ⟨dex', mkt', auth', dst', mint', vault', tok', rest', d', m', hMs,
    _, _, _, _, _, _, hdFound, hdRead, hSolKeep, hmFound, hmRead, _, hSpl⟩ :=
    withdrawInsuranceBooksAndAuth_proved.1 bufInsChain abiVaultPid wInsMetas [abiWOwnerKey]
      (withdrawInsuranceIx 40_000) hS (bufIns_vaultLive wInsMetas) (by decide +kernel)
      (by decide) (by decide) hOk
  unfold wInsMetas withdrawInsuranceMetas vault7Metas at hMs
  simp only [List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
  obtain ⟨_, ⟨⟨v', hvFound, _, hvAmt⟩, ⟨dst'', hdstFound, _, hdstAmt⟩⟩, _⟩ := hSpl rfl
  have hDexEq := AgaveAuto.acctOrEmpty_eq_of_lookup bufIns_lookups.1
  have hMktEq := AgaveAuto.acctOrEmpty_eq_of_lookup bufIns_lookups.2.1
  have hVaultEq := AgaveAuto.acctOrEmpty_eq_of_lookup bufIns_lookups.2.2.1
  have hDestEq := AgaveAuto.acctOrEmpty_eq_of_lookup bufIns_lookups.2.2.2.1
  have hAmtRead : byteArrayReadU64 (withdrawInsuranceIx 40_000) 1 = 40_000 := by decide +kernel
  have hTail := op9_iff_and_t22_nv hS hOk
  simp only [Bool.false_eq_true, ↓reduceIte] at hdRead hmRead hvAmt hdstAmt
  exact ⟨bufInsChain, abiVaultPid, abiDexKey, abiWMktKey, abiWOwnerKey, abiWDestKey, abiWMintKey,
    abiVaultKey, bufInsDexAcct, bufInsMktAcct, openVaultAcct, openUserTokAcct, d', m', v', dst'', 40_000,
    bufIns2022Chain, abiVaultPid, abiDexKey, abiWMktKey, abiWOwnerKey, abiWDestKey, abiWMintKey,
    abiVaultKey, openVault2022Acct, openUserAta170Acct, 40_000, Nat.le_refl 7, Nat.le_refl 7,
    ⟨hS, bufIns_vaultLive wInsMetas, by decide +kernel, by decide, by decide, by decide,
    bufIns_lookups.1, bufIns_lookups.2.1, bufIns_lookups.2.2.1, bufIns_lookups.2.2.2.1,
    bufIns_data_props.solvent, hOk, hdFound, hmFound, hvFound, hdstFound,
    by
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [congrArg Dex.vaultBalance hdRead, (dex_with_vb_ti ..).1, hDexEq, hAmtRead],
    by
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [congrArg Dex.totalInsurance hdRead, (dex_with_vb_ti ..).2, hDexEq, hAmtRead],
    by
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [congrArg Market.insurance hmRead, mkt_with_ins, hMktEq, hAmtRead],
    by rw [hvAmt, hVaultEq, hAmtRead],
    by rw [hdstAmt, hDestEq, hAmtRead],
    hSolKeep (hDexEq.symm ▸ bufIns_data_props.solvent)⟩,
    hTail⟩

theorem withdrawInsuranceRejectsUnauthorizedNV_proved : WithdrawInsuranceRejectsUnauthorizedNV := by
  have S := op9_localSetup []
  have hPos : 0 < (withdrawInsuranceIx 40_000).size := by decide
  have hOp : byteArrayRead (withdrawInsuranceIx 40_000) 0 = IxOp.withdrawInsurance := by decide
  obtain ⟨hFail, hKeep⟩ := withdrawInsuranceRejectsUnauthorized_proved bufInsChain abiVaultPid
    ⟨abiDexKey, true⟩ ⟨abiWMktKey, true⟩ ⟨abiWOwnerKey, false⟩ ⟨abiWDestKey, true⟩
    ⟨abiWMintKey, false⟩ ⟨abiVaultKey, true⟩ ⟨splTokenProgId, false⟩ [] [] (withdrawInsuranceIx 40_000)
    S hPos hOp (Or.inl (by simp))
  have hSignedOk := coreOk_of_dispatch_ok op9_dispatch_ok.choose_spec
  exact ⟨bufInsChain, abiVaultPid, abiDexKey, abiWMktKey, abiWOwnerKey, abiWDestKey, abiWMintKey,
    abiVaultKey, bufInsMktAcct, 40_000, S, hPos, hOp, bufIns_lookups.2.1,
    bufIns_data_props.insAuth, hFail, hKeep, hSignedOk⟩

private theorem mk_dBuf_nv {c : Chain} {pid dex mkt depositor srcTok mint vault : Pubkey}
    {d0 m0 src0 v0 : ChainAcct} {amt : UInt64}
    (hS : LocalTxSetup c (depositBufferMetas dex mkt depositor srcTok mint vault) [depositor]
      (depositBufferIx amt) pid)
    (hLive : VaultLive c (depositBufferMetas dex mkt depositor srcTok mint vault))
    (hNe22 : pid ≠ splToken2022ProgId) (hPos : 0 < (depositBufferIx amt).size)
    (hOp : byteArrayRead (depositBufferIx amt) 0 = IxOp.depositBuffer) (hAmtPos : 0 < amt)
    (hAmtRead : byteArrayReadU64 (depositBufferIx amt) 1 = amt)
    (hLd : c.accts dex = some d0) (hLm : c.accts mkt = some m0)
    (hLsrc : c.accts srcTok = some src0) (hLv : c.accts vault = some v0)
    (hSol0 : dexSolvent (Dex.readBytes d0.data))
    (hOk : coreOk c pid (depositBufferMetas dex mkt depositor srcTok mint vault) [depositor]
      (depositBufferIx amt) = true) :
    DepositBufferBooksAndSolvencyNV := by
  obtain ⟨dex', mkt', dep', src', mint', vault', tok', rest', d', m', hMs,
    _, _, _, _, _, _, hdFound, hdRead, hSolKeep, hmFound, hmRead, _, hSpl⟩ :=
    depositBufferBooksAndSolvency_proved c pid (depositBufferMetas dex mkt depositor srcTok mint vault)
      [depositor] (depositBufferIx amt) hS hLive hNe22 hPos hOp hOk
  unfold depositBufferMetas at hMs
  simp only [List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
  obtain ⟨_, ⟨⟨src'', hsrcFound, _, hsrcAmt⟩, ⟨v', hvFound, _, hvAmt⟩⟩, _⟩ := hSpl rfl
  have hDexEq := AgaveAuto.acctOrEmpty_eq_of_lookup hLd
  have hMktEq := AgaveAuto.acctOrEmpty_eq_of_lookup hLm
  have hSrcEq := AgaveAuto.acctOrEmpty_eq_of_lookup hLsrc
  have hVaultEq := AgaveAuto.acctOrEmpty_eq_of_lookup hLv
  simp only [↓reduceIte] at hdRead hmRead hsrcAmt hvAmt
  exact ⟨c, pid, dex, mkt, depositor, srcTok, mint, vault, d0, m0, src0, v0, d', m', src'', v', amt,
    hS, hLive, hNe22, hPos, hOp, hAmtPos, hLd, hLm, hLsrc, hLv, hSol0, hOk,
    hdFound, hmFound, hsrcFound, hvFound,
    by simp only [↓reduceIte]
       rw [congrArg Dex.vaultBalance hdRead, (dex_with_vb_tb ..).1, hDexEq, hAmtRead],
    by simp only [↓reduceIte]
       rw [congrArg Dex.totalBuffer hdRead, (dex_with_vb_tb ..).2, hDexEq, hAmtRead],
    by simp only [↓reduceIte]
       rw [congrArg Market.buffer hmRead, mkt_with_buf, hMktEq, hAmtRead],
    by rw [hsrcAmt, hSrcEq, hAmtRead],
    by rw [hvAmt, hVaultEq, hAmtRead], hSolKeep (hDexEq.symm ▸ hSol0)⟩

theorem depositBufferBooksAndSolvencyNV_proved : DepositBufferBooksAndSolvencyNV :=
  mk_dBuf_nv (op24_localSetup [abiWOwnerKey]) (bufIns_vaultLive dBufMetas) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel)
    bufIns_lookups.1 bufIns_lookups.2.1 bufIns_lookups.2.2.2.1 bufIns_lookups.2.2.1
    bufIns_data_props.solvent (coreOk_of_dispatch_ok op24_dispatch_ok.choose_spec)

theorem depositBufferRejectsUnsignedNV_proved : DepositBufferRejectsUnsignedNV := by
  have S := op24_localSetup []
  have hPos : 0 < (depositBufferIx 40_000).size := by decide
  have hOp : byteArrayRead (depositBufferIx 40_000) 0 = IxOp.depositBuffer := by decide
  obtain ⟨hFail, hKeep⟩ := depositBufferRejectsUnsigned_proved bufInsChain abiVaultPid
    ⟨abiDexKey, true⟩ ⟨abiWMktKey, true⟩ ⟨abiWOwnerKey, false⟩ ⟨abiWDestKey, true⟩
    ⟨abiWMintKey, false⟩ ⟨abiVaultKey, true⟩ ⟨splTokenProgId, false⟩ [] [] (depositBufferIx 40_000)
    S hPos hOp (Or.inl (by simp))
  have hSignedOk := coreOk_of_dispatch_ok op24_dispatch_ok.choose_spec
  exact ⟨bufInsChain, abiVaultPid, abiDexKey, abiWMktKey, abiWOwnerKey, abiWDestKey, abiWMintKey,
    abiVaultKey, bufInsMktAcct, 40_000, S, hPos, hOp, bufIns_lookups.2.1,
    bufIns_data_props.status, hFail, hKeep, hSignedOk⟩

theorem withdrawBufferBooksAndAuthNV_proved : WithdrawBufferBooksAndAuthNV := by
  have hS := op25_localSetup [abiWOwnerKey]
  have hOk := coreOk_of_dispatch_ok op25_dispatch_ok.choose_spec
  obtain ⟨dex', mkt', auth', dst', mint', vault', tok', rest', d', m', hMs,
    _, _, _, _, _, _, hdFound, hdRead, hSolKeep, hmFound, hmRead, _, hSpl⟩ :=
    withdrawBufferBooksAndAuth_proved.1 bufInsChain abiVaultPid wBufMetas [abiWOwnerKey]
      (withdrawBufferIx 40_000) hS (bufIns_vaultLive wBufMetas) (by decide +kernel)
      (by decide) (by decide) hOk
  unfold wBufMetas withdrawBufferMetas vault7Metas at hMs
  simp only [List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
  obtain ⟨_, ⟨⟨v', hvFound, _, hvAmt⟩, ⟨dst'', hdstFound, _, hdstAmt⟩⟩, _⟩ := hSpl rfl
  have hDexEq := AgaveAuto.acctOrEmpty_eq_of_lookup bufIns_lookups.1
  have hMktEq := AgaveAuto.acctOrEmpty_eq_of_lookup bufIns_lookups.2.1
  have hVaultEq := AgaveAuto.acctOrEmpty_eq_of_lookup bufIns_lookups.2.2.1
  have hDestEq := AgaveAuto.acctOrEmpty_eq_of_lookup bufIns_lookups.2.2.2.1
  have hAmtRead : byteArrayReadU64 (withdrawBufferIx 40_000) 1 = 40_000 := by decide +kernel
  have hTail := op25_iff_and_t22_nv hS hOk
  simp only [Bool.false_eq_true, ↓reduceIte] at hdRead hmRead hvAmt hdstAmt
  exact ⟨bufInsChain, abiVaultPid, abiDexKey, abiWMktKey, abiWOwnerKey, abiWDestKey, abiWMintKey,
    abiVaultKey, bufInsDexAcct, bufInsMktAcct, openVaultAcct, openUserTokAcct, d', m', v', dst'', 40_000,
    bufIns2022Chain, abiVaultPid, abiDexKey, abiWMktKey, abiWOwnerKey, abiWDestKey, abiWMintKey,
    abiVaultKey, openVault2022Acct, openUserAta170Acct, 40_000, Nat.le_refl 7, Nat.le_refl 7,
    ⟨hS, bufIns_vaultLive wBufMetas, by decide +kernel, by decide, by decide, by decide,
    bufIns_lookups.1, bufIns_lookups.2.1, bufIns_lookups.2.2.1, bufIns_lookups.2.2.2.1,
    bufIns_data_props.solvent, hOk, hdFound, hmFound, hvFound, hdstFound,
    by
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [congrArg Dex.vaultBalance hdRead, (dex_with_vb_tb ..).1, hDexEq, hAmtRead],
    by
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [congrArg Dex.totalBuffer hdRead, (dex_with_vb_tb ..).2, hDexEq, hAmtRead],
    by
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [congrArg Market.buffer hmRead, mkt_with_buf, hMktEq, hAmtRead],
    by rw [hvAmt, hVaultEq, hAmtRead],
    by rw [hdstAmt, hDestEq, hAmtRead],
    hSolKeep (hDexEq.symm ▸ bufIns_data_props.solvent)⟩,
    hTail⟩

theorem withdrawBufferRejectsUnauthorizedNV_proved : WithdrawBufferRejectsUnauthorizedNV := by
  have S := op25_localSetup []
  have hPos : 0 < (withdrawBufferIx 40_000).size := by decide
  have hOp : byteArrayRead (withdrawBufferIx 40_000) 0 = IxOp.withdrawBuffer := by decide
  obtain ⟨hFail, hKeep⟩ := withdrawBufferRejectsUnauthorized_proved bufInsChain abiVaultPid
    ⟨abiDexKey, true⟩ ⟨abiWMktKey, true⟩ ⟨abiWOwnerKey, false⟩ ⟨abiWDestKey, true⟩
    ⟨abiWMintKey, false⟩ ⟨abiVaultKey, true⟩ ⟨splTokenProgId, false⟩ [] [] (withdrawBufferIx 40_000)
    S hPos hOp (Or.inl (by simp))
  have hSignedOk := coreOk_of_dispatch_ok op25_dispatch_ok.choose_spec
  exact ⟨bufInsChain, abiVaultPid, abiDexKey, abiWMktKey, abiWOwnerKey, abiWDestKey, abiWMintKey,
    abiVaultKey, bufInsMktAcct, 40_000, S, hPos, hOp, bufIns_lookups.2.1,
    bufIns_data_props.bufAuth, hFail, hKeep, hSignedOk⟩

theorem claimRewardBooksAndAuthNV_proved : ClaimRewardBooksAndAuthNV := by
  have hS := op21_localSetup [abiWOwnerKey]
  have hOk := coreOk_of_dispatch_ok op21_dispatch_ok.choose_spec
  obtain ⟨dex', mkt', auth', dst', mint', vault', tok', rest', d', m', hMs,
    _, _, _, _, _, _, hdFound, hdRead, hSolKeep, hmFound, hmRead, _, hSpl⟩ :=
    claimRewardBooksAndAuth_proved.1 bufInsChain abiVaultPid cRewMetas [abiWOwnerKey]
      (claimRewardIx 40_000) hS (bufIns_vaultLive cRewMetas) (by decide +kernel)
      (by decide) (by decide) hOk
  unfold cRewMetas claimRewardMetas at hMs
  simp only [List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
  obtain ⟨_, ⟨⟨v', hvFound, _, hvAmt⟩, ⟨dst'', hdstFound, _, hdstAmt⟩⟩, _⟩ := hSpl rfl
  have hDexEq := AgaveAuto.acctOrEmpty_eq_of_lookup bufIns_lookups.1
  have hMktEq := AgaveAuto.acctOrEmpty_eq_of_lookup bufIns_lookups.2.1
  have hVaultEq := AgaveAuto.acctOrEmpty_eq_of_lookup bufIns_lookups.2.2.1
  have hDestEq := AgaveAuto.acctOrEmpty_eq_of_lookup bufIns_lookups.2.2.2.1
  have hClaimEq : (if byteArrayReadU64 (claimRewardIx 40_000) 1 == 0 then
      (Market.readBytes (bufInsChain.acctOrEmpty abiWMktKey).data).rewardAccrued
      else byteArrayReadU64 (claimRewardIx 40_000) 1) = 40_000 := by
    have hAmtRead : byteArrayReadU64 (claimRewardIx 40_000) 1 = 40_000 := by decide +kernel
    rw [hAmtRead]
    rfl
  have hTail := op21_iff_and_t22_nv hS hOk
  simp only [Bool.false_eq_true, ↓reduceIte] at hdRead hmRead hvAmt hdstAmt
  exact ⟨bufInsChain, abiVaultPid, abiDexKey, abiWMktKey, abiWOwnerKey, abiWDestKey, abiWMintKey,
    abiVaultKey, bufInsDexAcct, bufInsMktAcct, openVaultAcct, openUserTokAcct, d', m', v', dst'', 40_000,
    bufIns2022Chain, abiVaultPid, abiDexKey, abiWMktKey, abiWOwnerKey, abiWDestKey, abiWMintKey,
    abiVaultKey, openVault2022Acct, openUserAta170Acct, 40_000, Nat.le_refl 7, Nat.le_refl 7,
    ⟨hS, bufIns_vaultLive cRewMetas, by decide +kernel, by decide, by decide, by decide,
    bufIns_lookups.1, bufIns_lookups.2.1, bufIns_lookups.2.2.1, bufIns_lookups.2.2.2.1,
    bufIns_data_props.solvent, hOk, hdFound, hmFound, hvFound, hdstFound,
    by
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [congrArg Dex.vaultBalance hdRead, (dex_with_vb_tr ..).1, hClaimEq, hDexEq],
    by
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [congrArg Dex.totalRewards hdRead, (dex_with_vb_tr ..).2, hClaimEq, hDexEq],
    by
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [congrArg Market.rewardAccrued hmRead, mkt_with_rew, hClaimEq, hMktEq],
    by rw [hvAmt, hClaimEq, hVaultEq],
    by rw [hdstAmt, hClaimEq, hDestEq],
    hSolKeep (hDexEq.symm ▸ bufIns_data_props.solvent)⟩,
    hTail⟩

theorem claimRewardRejectsUnauthorizedNV_proved : ClaimRewardRejectsUnauthorizedNV := by
  have S := op21_localSetup []
  have hPos : 0 < (claimRewardIx 40_000).size := by decide
  have hOp : byteArrayRead (claimRewardIx 40_000) 0 = IxOp.claimReward := by decide
  obtain ⟨hFail, hKeep⟩ := claimRewardRejectsUnauthorized_proved bufInsChain abiVaultPid
    ⟨abiDexKey, true⟩ ⟨abiWMktKey, true⟩ ⟨abiWOwnerKey, false⟩ ⟨abiWDestKey, true⟩
    ⟨abiWMintKey, false⟩ ⟨abiVaultKey, true⟩ ⟨splTokenProgId, false⟩ [] [] (claimRewardIx 40_000)
    S hPos hOp (Or.inl (by simp))
  have hSignedOk := coreOk_of_dispatch_ok op21_dispatch_ok.choose_spec
  exact ⟨bufInsChain, abiVaultPid, abiDexKey, abiWMktKey, abiWOwnerKey, abiWDestKey, abiWMintKey,
    abiVaultKey, bufInsMktAcct, 40_000, S, hPos, hOp, bufIns_lookups.2.1,
    bufIns_data_props.rewRec, hFail, hKeep, hSignedOk⟩

/-- Master completeness proof for all 4 `BufferAndIns` VaultOps opcodes (8 promises + 8 NVs). -/
theorem bufferAndIns_complete : BufferAndInsPromises :=
  ⟨withdrawInsuranceBooksAndAuth_proved, withdrawInsuranceRejectsUnauthorized_proved,
   depositBufferBooksAndSolvency_proved, depositBufferRejectsUnsigned_proved,
   withdrawBufferBooksAndAuth_proved, withdrawBufferRejectsUnauthorized_proved,
   claimRewardBooksAndAuth_proved, claimRewardRejectsUnauthorized_proved,
   withdrawInsuranceBooksAndAuthNV_proved, withdrawInsuranceRejectsUnauthorizedNV_proved,
   depositBufferBooksAndSolvencyNV_proved, depositBufferRejectsUnsignedNV_proved,
   withdrawBufferBooksAndAuthNV_proved, withdrawBufferRejectsUnauthorizedNV_proved,
   claimRewardBooksAndAuthNV_proved, claimRewardRejectsUnauthorizedNV_proved⟩

end Percolator.Core.Proofs
