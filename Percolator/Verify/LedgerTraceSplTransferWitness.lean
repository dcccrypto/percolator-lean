import Percolator.Verify.CoreGenesisLedgerTrace

/-!
# Concrete positive-amount `externalSplTransfer` witness for `CorePostGenesisTrace`

Closes `percolator-lean#229` non-vacuity requirement: constructs a concrete funded non-native
chain `c0` on `concreteTypedWorld` (DEX + SPL vault + initialized mint + distinct funded source
and destination token accounts + signer authority), runs a real positive-amount (`75`, 6 decimals)
`CPI.tokenTransferChecked` via `ConstructiveAuto.tokenTransferChecked_exec_ok`, applies
`CorePostGenesisTrace.externalSplTransfer`, proves committed balance changes (`500 → 425` and
`100 → 175`), and instantiates `CorePostGenesisTrace.safety_nonNative`.
-/

set_option autoImplicit false

namespace Percolator.Verify.LedgerTraceSplTransferWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ExitViewAuto
open Percolator Percolator.TypedAccounts
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.PromiseCoreCompiledBridge
open Percolator.Verify.LedgerTraceNonNative
open Percolator.Verify.CoreGenesisLedgerTrace

private def wMintKey : Pubkey := ⟨0x1111, 0x2222, 0x3333, 0x4444⟩
private def wSrcKey : Pubkey := ⟨0x5555, 0x6666, 0x7777, 0x8888⟩
private def wDstKey : Pubkey := ⟨0x9999, 0xaaaa, 0xbbbb, 0xcccc⟩
private def wAuthKey : Pubkey := ⟨0x1234, 0x5678, 0x9abc, 0xdef0⟩
private def wDstWallet : Pubkey := ⟨0x2468, 0xace0, 0x1357, 0x9bdf⟩

private def u64Bytes (v : UInt64) : List UInt8 :=
  [ (v &&& 0xff).toUInt8,
    ((v >>> 8) &&& 0xff).toUInt8,
    ((v >>> 16) &&& 0xff).toUInt8,
    ((v >>> 24) &&& 0xff).toUInt8,
    ((v >>> 32) &&& 0xff).toUInt8,
    ((v >>> 40) &&& 0xff).toUInt8,
    ((v >>> 48) &&& 0xff).toUInt8,
    ((v >>> 56) &&& 0xff).toUInt8 ]

private def mkTokenData (mint wallet : Pubkey) (amt : UInt64) : ByteArray :=
  ⟨⟨pubkeyToBytes mint ++ pubkeyToBytes wallet ++ u64Bytes amt ++
    List.replicate 36 0 ++ [1] ++ List.replicate 56 0⟩⟩

private def wDexData : ByteArray :=
  ⟨⟨[0x50, 0x44, 0x45, 0x58, 0, concreteTypedWorld.vaultBump, 6, 0] ++
    pubkeyToBytes wMintKey ++ pubkeyToBytes concreteTypedWorld.vaultKey ++
    List.replicate 64 0⟩⟩

private def wMintData : ByteArray :=
  ⟨⟨List.replicate 44 0 ++ [6, 1] ++ List.replicate 36 0⟩⟩

private def wDexAcct : ChainAcct where
  key := concreteTypedWorld.dexKey
  lamports := 1_000_000
  data := wDexData
  owner := concreteTypedWorld.progId
  executable := false

private def wVaultAcct : ChainAcct where
  key := concreteTypedWorld.vaultKey
  lamports := 2_039_280
  data := mkTokenData wMintKey concreteTypedWorld.vaultKey 0
  owner := splTokenProgId
  executable := false

private def wSrcAcct : ChainAcct where
  key := wSrcKey
  lamports := 2_039_280
  data := mkTokenData wMintKey wAuthKey 500
  owner := splTokenProgId
  executable := false

private def wDstAcct : ChainAcct where
  key := wDstKey
  lamports := 2_039_280
  data := mkTokenData wMintKey wDstWallet 100
  owner := splTokenProgId
  executable := false

private def wMintAcct : ChainAcct where
  key := wMintKey
  lamports := 1_461_600
  data := wMintData
  owner := splTokenProgId
  executable := false

private def wAuthAcct : ChainAcct where
  key := wAuthKey
  lamports := 1_000_000
  data := ByteArray.empty
  owner := Pubkey.zero
  executable := false

private def wTokProgAcct : ChainAcct where
  key := splTokenProgId
  lamports := 1
  data := ByteArray.empty
  owner := Pubkey.zero
  executable := true

private def wChain0 : Chain where
  slot := 10
  accts := fun k =>
    if k == concreteTypedWorld.dexKey then some wDexAcct
    else if k == concreteTypedWorld.vaultKey then some wVaultAcct
    else if k == wSrcKey then some wSrcAcct
    else if k == wDstKey then some wDstAcct
    else if k == wMintKey then some wMintAcct
    else if k == wAuthKey then some wAuthAcct
    else if k == splTokenProgId then some wTokProgAcct
    else none
  keysConsistent := by
    intro k a ha
    split at ha
    · cases ha
      exact (beq_iff_eq.mp ‹_›).symm
    · split at ha
      · cases ha
        exact (beq_iff_eq.mp ‹_›).symm
      · split at ha
        · cases ha
          exact (beq_iff_eq.mp ‹_›).symm
        · split at ha
          · cases ha
            exact (beq_iff_eq.mp ‹_›).symm
          · split at ha
            · cases ha
              exact (beq_iff_eq.mp ‹_›).symm
            · split at ha
              · cases ha
                exact (beq_iff_eq.mp ‹_›).symm
              · split at ha
                · cases ha
                  exact (beq_iff_eq.mp ‹_›).symm
                · cases ha

private def wMetas : List TxAccMeta :=
  [ ⟨splTokenProgId, false⟩,
    ⟨wSrcKey, true⟩,
    ⟨wMintKey, false⟩,
    ⟨wDstKey, true⟩,
    ⟨wAuthKey, false⟩ ]

private def wSigners : List Pubkey := [wAuthKey]

private theorem wChain0_elim {k : Pubkey} {a : ChainAcct} (ha : wChain0.accts k = some a) :
    (k = concreteTypedWorld.dexKey ∧ a = wDexAcct) ∨
    (k = concreteTypedWorld.vaultKey ∧ a = wVaultAcct) ∨
    (k = wSrcKey ∧ a = wSrcAcct) ∨
    (k = wDstKey ∧ a = wDstAcct) ∨
    (k = wMintKey ∧ a = wMintAcct) ∨
    (k = wAuthKey ∧ a = wAuthAcct) ∨
    (k = splTokenProgId ∧ a = wTokProgAcct) := by
  unfold wChain0 at ha
  dsimp only at ha
  split at ha
  · cases ha
    exact Or.inl ⟨beq_iff_eq.mp ‹_›, rfl⟩
  · split at ha
    · cases ha
      exact Or.inr (Or.inl ⟨beq_iff_eq.mp ‹_›, rfl⟩)
    · split at ha
      · cases ha
        exact Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp ‹_›, rfl⟩))
      · split at ha
        · cases ha
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp ‹_›, rfl⟩)))
        · split at ha
          · cases ha
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp ‹_›, rfl⟩))))
          · split at ha
            · cases ha
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp ‹_›, rfl⟩)))))
            · split at ha
              · cases ha
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨beq_iff_eq.mp ‹_›, rfl⟩)))))
              · cases ha

private theorem wDex_ok :
    IsDexAcct concreteTypedWorld.progId wDexAcct ∧
    (dexOf wDexAcct).vaultPda = concreteTypedWorld.vaultKey ∧
    (dexOf wDexAcct).quoteMint = wMintKey ∧
    (dexOf wDexAcct).vaultBalance = 0 ∧
    DexBucketsConserved (dexOf wDexAcct) := by
  refine ⟨⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_⟩
  unfold DexBucketsConserved
  decide +kernel

private theorem wVault_ok :
    wVaultAcct.isInitSplTokenV1 ∧
    wVaultAcct.splMint = wMintKey ∧
    wVaultAcct.splOwner = concreteTypedWorld.vaultKey ∧
    wVaultAcct.splDelegateOpt = 0 ∧
    wVaultAcct.splCloseAuthOpt = 0 ∧
    wVaultAcct.splIsNative = 0 :=
  ⟨⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem wSrc_ok :
    wSrcAcct.isInitSplTokenV1 ∧
    wSrcAcct.splMint = wMintKey ∧
    wSrcAcct.splOwner = wAuthKey ∧
    wSrcAcct.splDelegateOpt = 0 ∧
    wSrcAcct.splIsNative = 0 ∧
    wSrcAcct.splAmount = 500 :=
  ⟨⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem wDst_ok :
    wDstAcct.isInitSplTokenV1 ∧
    wDstAcct.splMint = wMintKey ∧
    wDstAcct.splOwner = wDstWallet ∧
    wDstAcct.splIsNative = 0 ∧
    wDstAcct.splAmount = 100 :=
  ⟨⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private theorem wChain0_live : LiveLedger wChain0 := by
  intro k a ha
  rcases wChain0_elim ha with
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  all_goals decide

private theorem wChain0_nonNative : NonNativeSplLedger wChain0 := by
  intro k a ha hNat
  rcases wChain0_elim ha with
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact absurd hNat.2.1 (by decide +kernel)
  · exact hNat.2.2 wVault_ok.2.2.2.2.2
  · exact hNat.2.2 wSrc_ok.2.2.2.2.1
  · exact hNat.2.2 wDst_ok.2.2.2.1
  · exact absurd hNat.2.1 (by decide +kernel)
  · exact absurd hNat.2.1 (by decide +kernel)
  · exact absurd hNat.2.1 (by decide +kernel)

private theorem wChain0_inv : concreteTypedWorld.Inv wChain0 := by
  have hD : wChain0.accts concreteTypedWorld.dexKey = some wDexAcct := by
    unfold wChain0
    simp
  have hV : wChain0.accts concreteTypedWorld.vaultKey = some wVaultAcct := by
    unfold wChain0
    simp [concreteTypedWorld_vault_ne_dex]
  have hBalLe : (dexOf wDexAcct).vaultBalance.toNat ≤ wVaultAcct.splAmount.toNat := by
    rw [wDex_ok.2.2.2.1]
    exact Nat.zero_le _
  refine ⟨wDexAcct, wVaultAcct, hD, wDex_ok.1, wDex_ok.2.1, wDex_ok.2.2.2.2,
    hV, wVault_ok.1, wVault_ok.2.1.trans wDex_ok.2.2.1.symm, wVault_ok.2.2.1,
    wVault_ok.2.2.2.1, wVault_ok.2.2.2.2.1, hBalLe, ?_, ?_⟩
  · intro k a ha hMkt
    rcases wChain0_elim ha with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact absurd hMkt.2.1 (by decide +kernel)
    · exact absurd hMkt.1 (by decide +kernel)
    · exact absurd hMkt.1 (by decide +kernel)
    · exact absurd hMkt.1 (by decide +kernel)
    · exact absurd hMkt.1 (by decide +kernel)
    · exact absurd hMkt.1 (by decide +kernel)
    · exact absurd hMkt.1 (by decide +kernel)
  · intro k a ha hPfl
    rcases wChain0_elim ha with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact absurd hPfl.2.1 (by decide +kernel)
    · exact absurd hPfl.1 (by decide +kernel)
    · exact absurd hPfl.1 (by decide +kernel)
    · exact absurd hPfl.1 (by decide +kernel)
    · exact absurd hPfl.1 (by decide +kernel)
    · exact absurd hPfl.1 (by decide +kernel)
    · exact absurd hPfl.1 (by decide +kernel)

private theorem wSetup : LocalTxSetup wChain0 wMetas wSigners ByteArray.empty splTokenProgId := by
  refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide +kernel)
  intro m _ a ha
  rcases wChain0_elim ha with
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  all_goals decide +kernel

private theorem wSplFacts : SplTransferFacts wSrcAcct wMintAcct wDstAcct wMintKey wAuthKey 75 6 :=
  ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, wSrc_ok.1.2.2, wDst_ok.1.2.2,
    wSrc_ok.2.1, wDst_ok.2.1, wSrc_ok.2.2.2.2.1, wDst_ok.2.2.2.1,
    wSrc_ok.2.2.1, Or.inl (by
      rw [wSrc_ok.2.2.2.1]
      decide),
    by
      rw [wSrc_ok.2.2.2.2.2]
      decide,
    by
      rw [wDst_ok.2.2.2.2]
      decide,
    rfl, rfl⟩

/-- **Concrete positive-amount `externalSplTransfer` witness (`percolator-lean#229`):**
    Exercises `CorePostGenesisTrace.externalSplTransfer` with a real passing `amount = 75`,
    `decimals = 6` `CPI.tokenTransferChecked` between distinct funded non-native accounts
    (`500 → 425` and `100 → 175`) and instantiates `CorePostGenesisTrace.safety_nonNative`. -/
theorem corePostGenesisTrace_splTransfer_concrete_witness :
    ∃ (c1 : Chain) (sPost : SvmState),
      c1 = commitTx wChain0 wMetas wSigners sPost ∧
      CPI.tokenTransferChecked
        (accPtr ACC_MEM_LO (txAccSpecs wChain0 wMetas wSigners) 0)
        (accPtr ACC_MEM_LO (txAccSpecs wChain0 wMetas wSigners) 1)
        (accPtr ACC_MEM_LO (txAccSpecs wChain0 wMetas wSigners) 2)
        (accPtr ACC_MEM_LO (txAccSpecs wChain0 wMetas wSigners) 3)
        (accPtr ACC_MEM_LO (txAccSpecs wChain0 wMetas wSigners) 4)
        75 6 (serializeTx wChain0 wMetas wSigners ByteArray.empty splTokenProgId) = .ok () sPost ∧
      CorePostGenesisTrace concreteTypedWorld wChain0 [⟨.idle, wChain0, c1⟩] c1 ∧
      (c1.acctOrEmpty wSrcKey).splAmount = 425 ∧
      (c1.acctOrEmpty wDstKey).splAmount = 175 ∧
      LiveLedger wChain0 ∧ NonNativeSplLedger wChain0 ∧ concreteTypedWorld.Inv wChain0 ∧
      NonNativeVault concreteTypedWorld wChain0 ∧ concreteTypedWorld.Inv c1 := by
  have hB : AgaveTxBounds wChain0 wMetas wSigners ByteArray.empty := wSetup.bounds
  have hSrcGet : wChain0.accts wSrcKey = some wSrcAcct := by
    unfold wChain0
    have h1 : wSrcKey ≠ concreteTypedWorld.dexKey := by decide
    have h2 : wSrcKey ≠ concreteTypedWorld.vaultKey := by decide
    simp [h1, h2]
  have hDstGet : wChain0.accts wDstKey = some wDstAcct := by
    unfold wChain0
    have h1 : wDstKey ≠ concreteTypedWorld.dexKey := by decide
    have h2 : wDstKey ≠ concreteTypedWorld.vaultKey := by decide
    have h3 : wDstKey ≠ wSrcKey := by decide
    simp [h1, h2, h3]
  have hMintGet : wChain0.accts wMintKey = some wMintAcct := by
    unfold wChain0
    have h1 : wMintKey ≠ concreteTypedWorld.dexKey := by decide
    have h2 : wMintKey ≠ concreteTypedWorld.vaultKey := by decide
    have h3 : wMintKey ≠ wSrcKey := by decide
    have h4 : wMintKey ≠ wDstKey := by decide
    simp [h1, h2, h3, h4]
  have hSrcAc : wSetup.slots.acct ⟨1, by decide⟩ = wSrcAcct := by
    change wChain0.acctOrEmpty wSrcKey = wSrcAcct
    unfold Chain.acctOrEmpty
    rw [hSrcGet]
  have hMintAc : wSetup.slots.acct ⟨2, by decide⟩ = wMintAcct := by
    change wChain0.acctOrEmpty wMintKey = wMintAcct
    unfold Chain.acctOrEmpty
    rw [hMintGet]
  have hDstAc : wSetup.slots.acct ⟨3, by decide⟩ = wDstAcct := by
    change wChain0.acctOrEmpty wDstKey = wDstAcct
    unfold Chain.acctOrEmpty
    rw [hDstGet]
  have hInputs := wSetup.transferInputs (tok := ⟨0, by decide⟩) (src := ⟨1, by decide⟩)
    (mint := ⟨2, by decide⟩) (dst := ⟨3, by decide⟩) (auth := ⟨4, by decide⟩)
    (by decide) (by decide +kernel) (by decide +kernel) hSrcAc hMintAc hDstAc wSplFacts
    rfl rfl rfl
  have hAuthSig := wSetup.accCallerSigner (i := ⟨4, by decide⟩) (List.mem_singleton.mpr rfl)
  obtain ⟨sPost, hOk, _⟩ := ConstructiveAuto.tokenTransferChecked_exec_ok hInputs
    ⟨by decide, by decide⟩ hAuthSig
  have hAuthNeVault : wAuthKey ≠ concreteTypedWorld.vaultKey := by decide
  have hSigValid : ExternalSignersValid concreteTypedWorld.isOffCurve
      (· = concreteTypedWorld.vaultKey) concreteTypedWorld.allowedSigners wSigners := by
    intro s hs hCant
    have hEq : s = wAuthKey := List.mem_singleton.mp hs
    subst hEq
    rcases hCant with ⟨_, hV⟩ | ⟨_, hAllow⟩
    · exact hAuthNeVault hV
    · exact hAllow hAuthNeVault
  let S : SplTransferSlots wChain0 wMetas wSigners ByteArray.empty splTokenProgId
      (serializeTx wChain0 wMetas wSigners ByteArray.empty splTokenProgId) :=
    { iTok := 0, iSrc := 1, iMint := 2, iDst := 3, iAuth := 4,
      hiTok := by decide, hiSrc := by decide, hiMint := by decide, hiDst := by decide, hiAuth := by decide,
      hNeSD := by decide,
      hNdTok := wSetup.slots.hNonDup ⟨0, by decide⟩ (wSetup.nonDup ⟨0, by decide⟩),
      hNdSrc := wSetup.slots.hNonDup ⟨1, by decide⟩ (wSetup.nonDup ⟨1, by decide⟩),
      hNdMint := wSetup.slots.hNonDup ⟨2, by decide⟩ (wSetup.nonDup ⟨2, by decide⟩),
      hNdDst := wSetup.slots.hNonDup ⟨3, by decide⟩ (wSetup.nonDup ⟨3, by decide⟩),
      hNdAuth := wSetup.slots.hNonDup ⟨4, by decide⟩ (wSetup.nonDup ⟨4, by decide⟩),
      hTokKey := rfl, srcAcct := wSrcAcct, dstAcct := wDstAcct,
      hSrcGet := hSrcGet, hDstGet := hDstGet,
      hSrcInit := wSrc_ok.1, hDstInit := wDst_ok.1,
      hSrcDel0 := wSrc_ok.2.2.2.1, hSrcNonNat := wSrc_ok.2.2.2.2.1,
      hAgreeTok := fun _ _ => rfl, hAgreeSrc := fun _ _ => rfl,
      hAgreeMint := fun _ _ => rfl, hAgreeDst := fun _ _ => rfl,
      hAgreeAuth := fun _ _ => rfl, hPriv := rfl }
  have hTr : CorePostGenesisTrace concreteTypedWorld wChain0
      [⟨.idle, wChain0, commitTx wChain0 wMetas wSigners sPost⟩]
      (commitTx wChain0 wMetas wSigners sPost) :=
    CorePostGenesisTrace.externalSplTransfer CorePostGenesisTrace.start
      (by decide +kernel) hB hSigValid S hOk
  have hSafe := CorePostGenesisTrace.safety_nonNative hTr wChain0_live wChain0_nonNative wChain0_inv
  have hCommit := commitTx_tokenTransferChecked_ok hB
    (defaultCpiHandler_satisfies_cpiPolicyAgave splTokenProgId) S
    (show wSrcAcct.lamports ≠ 0 by decide) (show wDstAcct.lamports ≠ 0 by decide)
    rfl (by decide) (by decide) hOk
  have hSrcBal : ((commitTx wChain0 wMetas wSigners sPost).acctOrEmpty wSrcKey).splAmount = 425 := by
    obtain ⟨s', hs', _, _, _, _, _, _, _, _, _, hSub⟩ := hCommit.2.1
    simp only [S] at hs' hSub
    have hK : wMetas[1].key = wSrcKey := rfl
    rw [hK] at hs'
    unfold Chain.acctOrEmpty
    rw [hs', hSub, wSrc_ok.2.2.2.2.2]
    decide
  have hDstBal : ((commitTx wChain0 wMetas wSigners sPost).acctOrEmpty wDstKey).splAmount = 175 := by
    obtain ⟨d', hd', _, _, _, _, _, _, _, _, _, hAdd⟩ := hCommit.2.2.1
    simp only [S] at hd' hAdd
    have hK : wMetas[3].key = wDstKey := rfl
    rw [hK] at hd'
    unfold Chain.acctOrEmpty
    rw [hd', hAdd, wDst_ok.2.2.2.2]
    decide
  exact ⟨commitTx wChain0 wMetas wSigners sPost, sPost, rfl, hOk, hTr, hSrcBal, hDstBal,
    wChain0_live, wChain0_nonNative, wChain0_inv, hSafe.1, hSafe.2.2.2.1.1⟩

end Percolator.Verify.LedgerTraceSplTransferWitness

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.LedgerTraceSplTransferWitness."
