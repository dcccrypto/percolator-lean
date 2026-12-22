import Percolator.Reward.Proofs.RewardCrossStart
import Percolator.Reward.Proofs.RewardCrossNVCommit
import LeanSVM.Verify.SplExitAuto

/-!
# Percolator.Reward.Proofs.RewardCrossNV

Concrete non-vacuity witness `feeFundedStartEpochViaCoreNV_proved : FeeFundedStartEpochViaCoreNV`:
1. `cross_core_dispatch_ok`: standalone real `Percolator.Core.dispatch` Op 21 (`coreOk = true`)
   on `crossChain` via abstract `claimReward_tx_ok_abs`.
2. `feeFundedStartEpochViaCoreNV_proved`: master concrete witness inhabiting `FeeFundedStartEpochViaCoreNV`.
3. `feeFundedStartEpochViaCoreNV_proved`: composes `cross_coreClaimRewardCpi`,
   `startEpoch_linked_prefix`, `startEpoch_pull_tail_linked`, `startEpoch_linked_readback`,
   and `startEpoch_linked_ledger` on `crossChain` under real `coreLinkedCpiRuntime rewPid abiVaultPid`.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.ConstructivePdaTransferAuto LeanSVM.Verify.SplExitAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.HandlerContract LeanSVM.Verify.CalleeLinkDepth
open LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.CpiCommitAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.RewardModule Percolator.Reward.Audit Percolator.Reward.Abi
open Percolator.Reward.CrossAudit Percolator.Core Percolator.Core.Audit Percolator.Core.Impl
open Percolator.Core.Abi Percolator.Verify.TypedChainComposition
open Percolator.Verify.PromiseCoreDebitFwd (subtract)

/-! ### 1. Standalone Real `Percolator.Core.dispatch` Op 21 Witness (`coreOk = true`) -/

private theorem claimStaged_eq_with (s : SvmState) (specs : List SerializedAccSpec) :
    claimStaged s specs = { s with mem := (claimStaged s specs).mem, stackSp := s.stackSp } := by
  cases s
  rfl

private theorem cross_core_dispatch_stage {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {mint0 dv0 qv0 : ChainAcct}
    (S : LocalTxSetup c ms sg ix abiVaultPid)
    (hMsLen : ms.length = 7)
    (hK0 : (ms[0]'(by omega)).key = abiDexKey) (hK3 : (ms[3]'(by omega)).key = abiWMintKey)
    (hK4 : (ms[4]'(by omega)).key = abiVaultKey) (hK6 : (ms[6]'(by omega)).key = splTokenProgId)
    (hW4 : (ms[4]'(by omega)).isWritable = true) (hW5 : (ms[5]'(by omega)).isWritable = true)
    (hA3 : S.slots.acct ⟨3, by omega⟩ = mint0) (hA4 : S.slots.acct ⟨4, by omega⟩ = dv0)
    (hA5 : S.slots.acct ⟨5, by omega⟩ = qv0)
    (hSz0 : (S.slots.acct ⟨0, by omega⟩).data.size = Dex.size.toNat)
    (hSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = Market.size.toNat)
    (hExDv : dv0.executable = false) (hExQv : qv0.executable = false)
    (hSpl : SplTransferFacts dv0 mint0 qv0 abiWMintKey abiVaultKey 40_000 6)
    (hChk : ClaimChecks S.slots.sPre S.slots.specs)
    (hAmt : S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 1) = 40_000)
    (hDecPre : S.slots.sPre.readU8 (dataPtr (accPtr ACC_MEM_LO S.slots.specs 0) + Dex.decimalsOff) = 6)
    (hBumpPre : S.slots.sPre.readU8 (dataPtr (accPtr ACC_MEM_LO S.slots.specs 0) + Dex.vaultBumpOff) = 255)
    (stg : SvmState) (hStg : stg = claimStaged S.slots.sPre S.slots.specs) :
    ∃ u, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix abiVaultPid) = .ok () u := by
  have f0 := S.facts 0 (by omega)
  have hF0Key : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 0)) = abiDexKey := f0.key.trans hK0
  have hStagedEq : stg = { S.slots.sPre with mem := stg.mem, stackSp := S.slots.sPre.stackSp } := by
    rw [hStg]
    exact claimStaged_eq_with S.slots.sPre S.slots.specs
  have hStagedFrame : MemStackOr S.slots.sPre stg (dirtyData S.slots [⟨0, by omega⟩, ⟨1, by omega⟩]) := by
    rw [hStg]
    refine hChk.ledger.weaken fun x hx => ?_
    rcases hx with hM | hTr | hVb
    · exact WireAuto.in_dirtyData_padded (b := S.slots) (i := ⟨1, by omega⟩) (by simp) rfl
        (off := Market.rewardAccruedOff) (w := 8) (by
          rw [hSz1]
          exact Nat.le_trans (by decide) (Nat.le_add_right _ _)) hM
    · exact WireAuto.in_dirtyData_padded (b := S.slots) (i := ⟨0, by omega⟩) (by simp) rfl
        (off := Dex.totalRewardsOff) (w := 8) (by
          rw [hSz0]
          exact Nat.le_trans (by decide) (Nat.le_add_right _ _)) hTr
    · exact WireAuto.in_dirtyData_padded (b := S.slots) (i := ⟨0, by omega⟩) (by simp) rfl
        (off := Dex.vaultBalanceOff) (w := 8) (by
          rw [hSz0]
          exact Nat.le_trans (by decide) (Nat.le_add_right _ _)) hVb
  have hTI := pdaTransferInputs S (tok := ⟨6, by omega⟩) (src := ⟨4, by omega⟩)
    (mint := ⟨3, by omega⟩) (dst := ⟨5, by omega⟩) (auth := ⟨4, by omega⟩)
    (tokenId := by
      change (ms[6]'(by omega)).key = splTokenProgId
      exact hK6)
    (by simp) (S.metaWritable ⟨4, by omega⟩ hW4) (S.metaWritable ⟨5, by omega⟩ hW5)
    (by
      rw [hA4, hA3, hA5]
      change SplTransferFacts dv0 mint0 qv0 (ms[3]'(by omega)).key (ms[4]'(by omega)).key 40_000 6
      rw [hK3, hK4]
      exact hSpl)
  have hJ := transferInputs_after S hTI (hA4 ▸ hExDv) (hA5 ▸ hExQv) hStagedEq hStagedFrame (by simp)
  have hSeed : readPubkey stg (keyPtr (S.slots.slotPtr 0)) = abiDexKey :=
    ((S.slots.hdr_unchanged_of_inDirtyDataSlots hStagedFrame (S.nonDup ⟨0, by omega⟩)).readPubkey
      (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨0, by omega⟩)) (off := ABI.accKeyOffset)
      (by decide)).symm.trans hF0Key
  have hAuth : accKey stg (S.slots.slotPtr 4) = abiVaultKey :=
    (key_after S hStagedFrame (i := ⟨4, by omega⟩) (by simp)).trans hK4
  have hCaller : stg.callerProgramId = pubkeyToBytes abiVaultPid :=
    (congrArg SvmState.callerProgramId hStagedEq).trans
      (serializeTx_resets_runtime c ms sg ix abiVaultPid).2.2.2.2
  have hRoom : MathSpecs.StackRoom stg 449 := by
    rw [hStagedEq]
    exact S.room (by decide)
  have hPda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (readPubkey stg (keyPtr (S.slots.slotPtr 0))) 255)
      stg.callerProgramId = pubkeyToBytes (accKey stg (S.slots.slotPtr 4)) := by
    rw [hSeed, hCaller, hAuth]
    exact concreteTypedWorld.hVaultDerived
  have hOff : ed25519IsOffCurve (accKey stg (S.slots.slotPtr 4)) = true :=
    hAuth.symm ▸ concreteTypedWorld.hVaultOff
  have hCallerLen : stg.callerProgramId.length = 32 := by
    rw [hCaller]
    rfl
  exact claimReward_tx_ok_abs hChk hAmt hDecPre hBumpPre hStg hJ hRoom
    (inAccMem_iff_spanValid.mpr f0.keySpan) hCallerLen hPda hOff

private theorem cross_core_dispatch_ok_of {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {dex0 mkt0 mint0 dv0 qv0 : ChainAcct}
    (S : LocalTxSetup c ms sg ix abiVaultPid)
    (hMsLen : ms.length = 7) (hIxSz : ix.size = 9)
    (hK0 : (ms[0]'(by omega)).key = abiDexKey) (hK1 : (ms[1]'(by omega)).key = abiWMktKey)
    (hK2 : (ms[2]'(by omega)).key = rewAuthKey) (hK3 : (ms[3]'(by omega)).key = abiWMintKey)
    (hK4 : (ms[4]'(by omega)).key = abiVaultKey) (hK5 : (ms[5]'(by omega)).key = rewQuoteVaultKey)
    (hK6 : (ms[6]'(by omega)).key = splTokenProgId)
    (hW0 : (ms[0]'(by omega)).isWritable = true) (hW1 : (ms[1]'(by omega)).isWritable = true)
    (hW4 : (ms[4]'(by omega)).isWritable = true) (hW5 : (ms[5]'(by omega)).isWritable = true)
    (hSg2 : rewAuthKey ∈ sg)
    (hIx0 : byteArrayRead ix 0 = IxOp.claimReward) (hIx1 : byteArrayReadU64 ix 1 = 40_000)
    (hLkD : c.accts abiDexKey = some dex0) (hLkM : c.accts abiWMktKey = some mkt0)
    (hLkMi : c.accts abiWMintKey = some mint0) (hLkDv : c.accts abiVaultKey = some dv0)
    (hLkQv : c.accts rewQuoteVaultKey = some qv0)
    (hOwnD : dex0.owner = abiVaultPid) (hOwnM : mkt0.owner = abiVaultPid)
    (hOwnMi : mint0.owner = splTokenProgId) (hOwnDv : dv0.owner = splTokenProgId)
    (hSzD : dex0.data.size = DexOff.size.toNat) (hSzM : mkt0.data.size = MktOff.size.toNat)
    (hExDv : dv0.executable = false) (hExQv : qv0.executable = false)
    (hMagD : byteArrayReadU32 dex0.data 0 = MAGIC_DEX)
    (hMagM : byteArrayReadU32 mkt0.data 0 = MAGIC_MARKET)
    (hMktDex : byteArrayReadPubkey mkt0.data Market.dexOff.toNat = abiDexKey)
    (hDexQM : byteArrayReadPubkey dex0.data Dex.quoteMintOff.toNat = abiWMintKey)
    (hDexVP : byteArrayReadPubkey dex0.data Dex.vaultPdaOff.toNat = abiVaultKey)
    (hMktRec : byteArrayReadPubkey mkt0.data Market.rewardRecipientOff.toNat = rewAuthKey)
    (hMktRew : byteArrayReadU64 mkt0.data Market.rewardAccruedOff.toNat = 40_000)
    (hDexTr : byteArrayReadU64 dex0.data Dex.totalRewardsOff.toNat = 200_000)
    (hDexVb : byteArrayReadU64 dex0.data Dex.vaultBalanceOff.toNat = 1_000_000)
    (hDexDec : byteArrayRead dex0.data Dex.decimalsOff.toNat = 6)
    (hDexBump : byteArrayRead dex0.data Dex.vaultBumpOff.toNat = 255)
    (hSpl : SplTransferFacts dv0 mint0 qv0 abiWMintKey abiVaultKey 40_000 6) :
    ∃ u, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix abiVaultPid) = .ok () u := by
  have hA0 : S.slots.acct ⟨0, by omega⟩ = dex0 := by
    change c.acctOrEmpty (ms[0]'(by omega)).key = dex0
    rw [hK0]
    exact AgaveAuto.acctOrEmpty_eq_of_lookup hLkD
  have hA1 : S.slots.acct ⟨1, by omega⟩ = mkt0 := by
    change c.acctOrEmpty (ms[1]'(by omega)).key = mkt0
    rw [hK1]
    exact AgaveAuto.acctOrEmpty_eq_of_lookup hLkM
  have hA3 : S.slots.acct ⟨3, by omega⟩ = mint0 := by
    change c.acctOrEmpty (ms[3]'(by omega)).key = mint0
    rw [hK3]
    exact AgaveAuto.acctOrEmpty_eq_of_lookup hLkMi
  have hA4 : S.slots.acct ⟨4, by omega⟩ = dv0 := by
    change c.acctOrEmpty (ms[4]'(by omega)).key = dv0
    rw [hK4]
    exact AgaveAuto.acctOrEmpty_eq_of_lookup hLkDv
  have hA5 : S.slots.acct ⟨5, by omega⟩ = qv0 := by
    change c.acctOrEmpty (ms[5]'(by omega)).key = qv0
    rw [hK5]
    exact AgaveAuto.acctOrEmpty_eq_of_lookup hLkQv
  have f0 := S.facts 0 (by omega)
  have f1 := S.facts 1 (by omega)
  have f2 := S.facts 2 (by omega)
  have f3 := S.facts 3 (by omega)
  have f4 := S.facts 4 (by omega)
  have f5 := S.facts 5 (by omega)
  have f6 := S.facts 6 (by omega)
  have hSz0 : (S.slots.acct ⟨0, by omega⟩).data.size = Dex.size.toNat := hA0 ▸ hSzD
  have hSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = Market.size.toNat := hA1 ▸ hSzM
  have hD0Mag : S.slots.sPre.readU32 (dataPtr (accPtr ACC_MEM_LO S.slots.specs 0)) = MAGIC_DEX := by
    have h1 := f0.readU32 0 (by
      rw [hSz0]
      decide)
    rw [UInt64.add_zero, hA0] at h1
    exact h1.trans hMagD
  have hM1Mag : S.slots.sPre.readU32 (dataPtr (accPtr ACC_MEM_LO S.slots.specs 1)) = MAGIC_MARKET := by
    have h1 := f1.readU32 0 (by
      rw [hSz1]
      decide)
    rw [UInt64.add_zero, hA1] at h1
    exact h1.trans hMagM
  have hM1Dex : readPubkey S.slots.sPre (dataPtr (accPtr ACC_MEM_LO S.slots.specs 1) + Market.dexOff) = abiDexKey := by
    have h1 := f1.readPubkey Market.dexOff (by
      rw [hSz1]
      decide)
    rw [hA1] at h1
    exact h1.trans hMktDex
  have hD0QM : readPubkey S.slots.sPre (dataPtr (accPtr ACC_MEM_LO S.slots.specs 0) + Dex.quoteMintOff) =
      abiWMintKey := by
    have h1 := f0.readPubkey Dex.quoteMintOff (by
      rw [hSz0]
      decide)
    rw [hA0] at h1
    exact h1.trans hDexQM
  have hD0VP : readPubkey S.slots.sPre (dataPtr (accPtr ACC_MEM_LO S.slots.specs 0) + Dex.vaultPdaOff) =
      abiVaultKey := by
    have h1 := f0.readPubkey Dex.vaultPdaOff (by
      rw [hSz0]
      decide)
    rw [hA0] at h1
    exact h1.trans hDexVP
  have hM1Rec : readPubkey S.slots.sPre (dataPtr (accPtr ACC_MEM_LO S.slots.specs 1) + Market.rewardRecipientOff) =
      rewAuthKey := by
    have h1 := f1.readPubkey Market.rewardRecipientOff (by
      rw [hSz1]
      decide)
    rw [hA1] at h1
    exact h1.trans hMktRec
  have hM1Rew : S.slots.sPre.readU64 (dataPtr (accPtr ACC_MEM_LO S.slots.specs 1) + Market.rewardAccruedOff) =
      40_000 := by
    have h1 := f1.readU64 Market.rewardAccruedOff (by
      rw [hSz1]
      decide)
    rw [hA1] at h1
    exact h1.trans hMktRew
  have hD0Tr : S.slots.sPre.readU64 (dataPtr (accPtr ACC_MEM_LO S.slots.specs 0) + Dex.totalRewardsOff) =
      200_000 := by
    have h1 := f0.readU64 Dex.totalRewardsOff (by
      rw [hSz0]
      decide)
    rw [hA0] at h1
    exact h1.trans hDexTr
  have hD0Vb : S.slots.sPre.readU64 (dataPtr (accPtr ACC_MEM_LO S.slots.specs 0) + Dex.vaultBalanceOff) =
      1_000_000 := by
    have h1 := f0.readU64 Dex.vaultBalanceOff (by
      rw [hSz0]
      decide)
    rw [hA0] at h1
    exact h1.trans hDexVb
  have hTag : S.slots.sPre.readU8 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8) = IxOp.claimReward := by
    have h1 := S.ixByte 0 (by
      change 0 < ix.size
      omega)
    change S.slots.sPre.readU8 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 0) = _ at h1
    rw [UInt64.add_zero] at h1
    exact h1.trans hIx0
  have hAmt : S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 1) = 40_000 :=
    (S.ixWord 1 (by
      change 1 + 8 ≤ ix.size
      omega)).trans hIx1
  have hValid9 : ValidSerializedInput S.slots.sPre ACC_MEM_LO S.slots.specs 9 := by
    have hV := S.slots.validInput
    rw [hIxSz] at hV
    exact hV
  have hLen7 : 7 ≤ S.slots.specs.length := by
    rw [TxSlotBundle.specs, txAccSpecs_length]
    omega
  have hNd : ∀ j (hj : j < 7), (S.slots.specs[j]'(Nat.lt_of_lt_of_le hj hLen7)).isDup = false :=
    fun j hj => S.slots.hNonDup ⟨j, by omega⟩ (S.nonDup ⟨j, by omega⟩)
  have hF0Key : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 0)) = abiDexKey := f0.key.trans hK0
  have hF2Key : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 2)) = rewAuthKey := f2.key.trans hK2
  have hF3Key : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 3)) = abiWMintKey := f3.key.trans hK3
  have hF4Key : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 4)) = abiVaultKey := f4.key.trans hK4
  have hF6Key : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 6)) = splTokenProgId := f6.key.trans hK6
  have hChk : ClaimChecks S.slots.sPre S.slots.specs := by
    refine ⟨hValid9, hLen7, hNd, hTag,
      f2.signer_ne (by
        change (ms[2]'(by omega)).key ∈ sg
        rw [hK2]
        exact hSg2), ?_, ?_,
      f0.dataLen.trans (by
        rw [hSz0]
        rfl),
      hD0Mag,
      f1.dataLen.trans (by
        rw [hSz1]
        rfl),
      hM1Mag,
      hF0Key.trans hM1Dex.symm, hF6Key, hF3Key.trans hD0QM.symm, hF4Key.trans hD0VP.symm,
      f3.owner.trans (hA3 ▸ hOwnMi), f4.owner.trans (hA4 ▸ hOwnDv),
      fun h => S.key_ne (i := ⟨5, by omega⟩) (j := ⟨4, by omega⟩) (by
        intro hEq
        cases hEq)
        (f5.key.symm.trans (h.trans f4.key)),
      by
        change readPubkey S.slots.sPre (dataPtr (accPtr ACC_MEM_LO S.slots.specs 1) + Market.rewardRecipientOff) ≠
          Pubkey.zero
        rw [hM1Rec]
        decide,
      hF2Key.trans hM1Rec.symm,
      by
        rw [hAmt]
        decide,
      by
        rw [hAmt, hM1Rew]
        decide,
      by
        rw [hAmt, hD0Tr]
        decide,
      by
        rw [hAmt, hD0Vb]
        decide⟩
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · exact f0.writable_ne (S.metaWritable ⟨0, by omega⟩ hW0)
      · exact f1.writable_ne (S.metaWritable ⟨1, by omega⟩ hW1)
      · exact f4.writable_ne (S.metaWritable ⟨4, by omega⟩ hW4)
      · exact f5.writable_ne (S.metaWritable ⟨5, by omega⟩ hW5)
    · intro j hj
      have hPid : readPubkey S.slots.sPre (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 9) = abiVaultPid := by
        have hP := serializeTx_progId_eq c ms sg ix abiVaultPid S.slots.hB
        rw [hIxSz] at hP
        exact hP
      rw [hPid]
      rcases j with _ | _ | k
      · exact f0.owner.trans (hA0 ▸ hOwnD)
      · exact f1.owner.trans (hA1 ▸ hOwnM)
      · omega
  have hDecPre : S.slots.sPre.readU8 (dataPtr (accPtr ACC_MEM_LO S.slots.specs 0) + Dex.decimalsOff) = 6 := by
    have h1 := f0.readU8 Dex.decimalsOff (by
      rw [hA0, hSzD]
      decide)
    rw [hA0] at h1
    exact h1.trans hDexDec
  have hBumpPre : S.slots.sPre.readU8 (dataPtr (accPtr ACC_MEM_LO S.slots.specs 0) + Dex.vaultBumpOff) = 255 := by
    have h1 := f0.readU8 Dex.vaultBumpOff (by
      rw [hA0, hSzD]
      decide)
    rw [hA0] at h1
    exact h1.trans hDexBump
  exact cross_core_dispatch_stage S hMsLen hK0 hK3 hK4 hK6 hW4 hW5 hA3 hA4 hA5 hSz0 hSz1
    hExDv hExQv hSpl hChk hAmt hDecPre hBumpPre (claimStaged S.slots.sPre S.slots.specs) rfl

theorem cross_core_dispatch_ok :
    coreOk crossChain abiVaultPid crossCoreMetas [rewAuthKey] (claimRewardIx 40_000) = true := by
  have hL := cross_lookups
  have hP := cross_data_props
  obtain ⟨_, hRun⟩ := cross_core_dispatch_ok_of cross_core_localSetup
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (List.mem_singleton_self _)
    cross_ixTag cross_ixAmt
    hL.2.2.1 hL.2.2.2.1 hL.2.2.2.2.1 hL.2.2.2.2.2.1 hL.2.2.2.2.2.2
    rfl rfl rfl rfl hP.dexSz hP.mktSz rfl rfl
    hP.dexMag hP.mktMag hP.mktDex hP.dexQMint hP.dexVPda hP.mktRec hP.mktRew hP.dexTotRew hP.dexVBal
    cross_dex_dec cross_dex_bump cross_splFacts
  unfold coreOk
  rw [hRun]
  rfl

/-! ### 2. Concrete Non-Vacuity Witness (`FeeFundedStartEpochViaCoreNV`) -/

private theorem feeFundedStartEpochViaCoreNV_of {c : Chain} {cfg0 ep0 dex0 mkt0 dv0 qv0 : ChainAcct}
    (S : LocalTxSetup c (startEpochMetas rewCfgKey rewEpochKey abiDexKey abiWMktKey rewAuthKey
      abiWMintKey abiVaultKey rewQuoteVaultKey splTokenProgId abiVaultPid) [] startEpochIx rewPid)
    (hLive : RewardLive c (startEpochMetas rewCfgKey rewEpochKey abiDexKey abiWMktKey rewAuthKey
      abiWMintKey abiVaultKey rewQuoteVaultKey splTokenProgId abiVaultPid))
    (hCoreSetup : LocalTxSetup c (claimRewardMetas abiDexKey abiWMktKey rewAuthKey abiWMintKey
      abiVaultKey rewQuoteVaultKey) [rewAuthKey]
      (claimRewardIx (Market.readBytes mkt0.data).rewardAccrued) abiVaultPid)
    (hVLive : VaultLive c (claimRewardMetas abiDexKey abiWMktKey rewAuthKey abiWMintKey
      abiVaultKey rewQuoteVaultKey))
    (hPre : FeeFundedStartPreReady c rewPid abiVaultPid rewCfgKey rewEpochKey abiDexKey abiWMktKey
      rewAuthKey abiWMintKey abiVaultKey rewQuoteVaultKey cfg0 ep0 dex0 mkt0 dv0 qv0)
    (hLed0 : RewardLedger c rewPid rewCfgKey [])
    (hSolv0 : dexSolvent (Dex.readBytes dex0.data))
    (hRoll0 : rewRolloverQuote cfg0.data = 0)
    (hRateFull : rewReserveRate cfg0.data = POS_SCALE)
    (hQv0 : qv0.splAmount = 0)
    (hRewEq : (Market.readBytes mkt0.data).rewardAccrued = 40_000)
    (hTrEq : (Dex.readBytes dex0.data).totalRewards = 200_000)
    (hVbEq : (Dex.readBytes dex0.data).vaultBalance = 1_000_000)
    (hCoreOk : coreOk c abiVaultPid (claimRewardMetas abiDexKey abiWMktKey rewAuthKey abiWMintKey
      abiVaultKey rewQuoteVaultKey) [rewAuthKey]
      (claimRewardIx (Market.readBytes mkt0.data).rewardAccrued) = true)
    (hCoreCpi : CoreClaimRewardCpi c (Percolator.Audit.coreLinkedCpiRuntime rewPid abiVaultPid)
      rewPid abiVaultPid
      abiDexKey abiWMktKey rewAuthKey abiWMintKey abiVaultKey rewQuoteVaultKey
      (Market.readBytes mkt0.data).rewardAccrued) :
    FeeFundedStartEpochViaCoreNV := by
  let ms := startEpochMetas rewCfgKey rewEpochKey abiDexKey abiWMktKey rewAuthKey abiWMintKey
    abiVaultKey rewQuoteVaultKey splTokenProgId abiVaultPid
  let cpi := Percolator.Audit.coreLinkedCpiRuntime rewPid abiVaultPid
  let s0 := { serializeTxWithCpi c ms [] startEpochIx rewPid cpi with
    linkedCalleeProgs := [pubkeyToBytes abiVaultPid] }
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
  have hC'Eq :
      runRewardWithCpi c rewPid ms [] startEpochIx cpi [pubkeyToBytes abiVaultPid] =
        commitTx c ms [] sFinal := by
    simp [runRewardWithCpi, s0, hDispOk]
  obtain ⟨cfg', ep', dex', mkt', dv', qv', rb⟩ := startEpoch_linked_readback S hLive
    hPre hTailOk hMemProp hOutProp hDexVb hDexTr hDexOut hMktRew hDvSpl hQvOut hQvSpl hRoom64 hSlotPost
  have hLed' := startEpoch_linked_ledger S hPre rb hLed0
    (by simp) (by simp) (by simp) (by simp) (fun _ h => by cases h)
  have hActExact : rewActiveQuote cfg'.data = (Market.readBytes mkt0.data).rewardAccrued := by
    have h := rb.hActFull hRateFull (by
      rw [hRoll0, hRewEq]
      decide)
    rw [hRoll0, UInt64.zero_add] at h
    exact h
  have hRollPost0 : rewRolloverQuote cfg'.data = 0 := by
    apply UInt64.toNat_inj.mp
    have hSum := rb.hSumEq
    rw [hActExact, hRoll0] at hSum
    have hZ0 : (0 : UInt64).toNat = 0 := rfl
    change (rewRolloverQuote cfg'.data).toNat = 0
    omega
  have hSolv' : dexSolvent (Dex.readBytes dex'.data) := by
    unfold dexSolvent at hSolv0 ⊢
    rw [rb.hDexCap, rb.hDexIns, rb.hDexRes, rb.hDexTr, rb.hDexBuf, rb.hDexVb]
    have hTrGe : (Market.readBytes mkt0.data).rewardAccrued ≤ (Dex.readBytes dex0.data).totalRewards := by
      rw [hRewEq, hTrEq]
      decide
    have hVbGe : (Market.readBytes mkt0.data).rewardAccrued ≤ (Dex.readBytes dex0.data).vaultBalance := by
      rw [hRewEq, hVbEq]
      decide
    rw [UInt64.toNat_sub_of_le _ _ hTrGe, UInt64.toNat_sub_of_le _ _ hVbGe]
    have h1 := UInt64.le_iff_toNat_le.mp hTrGe
    have h2 := UInt64.le_iff_toNat_le.mp hVbGe
    omega
  have hFundedStep : RewardFundedStartStep rewPid rewCfgKey c
      (runRewardWithCpi c rewPid ms [] startEpochIx cpi [pubkeyToBytes abiVaultPid]) := by
    obtain ⟨_, _, _, hDexLk0, hMktLk0, hDvLk0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hDexO, _, _, hMktO, _, _, _, _, _, _, _, _, _, hDvO, _⟩ := hPre
    refine ⟨ms, startEpochIx, cpi, [pubkeyToBytes abiVaultPid], by decide, S, hLive,
      by decide, by decide, rfl, rfl, ?_, ⟨qv', hC'Eq ▸ rb.hQvLk, rb.hQvSz⟩, hOkTrue, rfl⟩
    have hDexLk' := hC'Eq ▸ rb.hDexLk
    have hMktLk' := hC'Eq ▸ rb.hMktLk
    have hDvLk' := hC'Eq ▸ rb.hDvLk
    intro i hi hLt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · have hK : ms[2].key = abiDexKey := rfl
      rw [hK, Chain.acctOrEmpty, hDexLk0, Chain.acctOrEmpty, hDexLk']
      exact ⟨by
        rw [hDexO]
        decide, by
        rw [rb.hDexOwn, hDexO]
        decide⟩
    · have hK : ms[3].key = abiWMktKey := rfl
      rw [hK, Chain.acctOrEmpty, hMktLk0, Chain.acctOrEmpty, hMktLk']
      exact ⟨by
        rw [hMktO]
        decide, by
        rw [rb.hMktOwn, hMktO]
        decide⟩
    · have hK : ms[6].key = abiVaultKey := rfl
      rw [hK, Chain.acctOrEmpty, hDvLk0, Chain.acctOrEmpty, hDvLk']
      exact ⟨by
        rw [hDvO]
        decide, by
        rw [rb.hDvOwn, hDvO]
        decide⟩
  refine ⟨c, rewPid, abiVaultPid, rewCfgKey, rewEpochKey, abiDexKey, abiWMktKey, rewAuthKey,
    abiWMintKey, abiVaultKey, rewQuoteVaultKey, cfg0, ep0, dex0, mkt0,
    dv0, qv0, cfg', ep', dex', mkt', dv', qv',
    S, hLive, hCoreSetup, hVLive, by decide +kernel, hPre, hLed0, hSolv0,
    hRoll0, hQv0,
    by
      rw [hRewEq]
      decide,
    hCoreOk, hOkTrue,
    hC'Eq ▸ rb.hCfgLk, hC'Eq ▸ rb.hEpLk, hC'Eq ▸ rb.hDexLk, hC'Eq ▸ rb.hMktLk,
    hC'Eq ▸ rb.hDvLk, hC'Eq ▸ rb.hQvLk,
    hActExact, hRollPost0, rb.hEpMag, rb.hEpSet, rb.hEpQp.trans hActExact,
    rb.hMktRew, rb.hDexTr, rb.hDexVb, hSolv', rb.hDvSpl,
    rb.hQvSpl.trans (by
      rw [hQv0, UInt64.zero_add]),
    hFundedStep,
    hC'Eq ▸ hLed'⟩

/-- Master concrete non-vacuity witness for `FeeFundedStartEpochViaCore`. -/
theorem feeFundedStartEpochViaCoreNV_proved : FeeFundedStartEpochViaCoreNV := by
  have hP := cross_data_props
  exact feeFundedStartEpochViaCoreNV_of cross_start_localSetup cross_rewardLive
    (hP.mktRew.symm ▸ cross_core_localSetup) cross_vaultLive cross_preReady cross_ledger0
    hP.solvent hP.cfgRoll hP.cfgRate hP.qvSpl hP.mktRew hP.dexTotRew hP.dexVBal
    (hP.mktRew.symm ▸ cross_core_dispatch_ok) (hP.mktRew.symm ▸ cross_coreClaimRewardCpi)

end Percolator.Reward.Proofs
