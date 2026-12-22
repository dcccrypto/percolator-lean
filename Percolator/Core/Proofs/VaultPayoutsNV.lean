import Percolator.Core.Proofs.VaultPayoutsFwd
import Percolator.Core.Abi.BufferAndIns

/-!
# Percolator.Core.Proofs.VaultPayoutsNV

Concrete non-vacuity (`*NV`) witnesses for Core Ops 9 (`WithdrawInsurance`), 25 (`WithdrawBuffer`),
and 21 (`ClaimReward`) exercising:
1. Classic SPL Token v1 `PayoutSplV1Iff` premises (`SplChainPreV1SelfAuth payoutSplCall`) + `SplModelPred` + exact model
   commit on REAL `Percolator.Core.dispatch` (`bufInsChain`).
2. Concrete **Token-2022 170-byte `ImmutableOwner` ATA** (`openUserAta170Acct`, `data.size = 170`,
   `AccountType::Account = 2`, `ExtensionType::ImmutableOwner = 7`) settlement over REAL
   `Percolator.Core.dispatch` under `token2022CpiHandler` (`bufIns2022Chain`), directly exercising
   `withdrawInsurance_spl2022_ata170_iff`, `withdrawBuffer_spl2022_ata170_iff`, and
   `claimReward_spl2022_ata170_iff`.
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType
open LeanSVM.Svm.DeclExt
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.DslSplForward LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Abi Percolator.Verify.AbstractVaultSpecs

/-! ### 1. Shared Token-2022 170B `ImmutableOwner` ATA Fixture -/

def openVault2022Acct : ChainAcct :=
  { openVaultAcct with owner := splToken2022ProgId }

/-- Concrete 170-byte Token-2022 `ImmutableOwner` ATA: 165B base token account followed by
    `AccountType::Account` (`2`) + `ExtensionType::ImmutableOwner` (`7, 0`) + length `0` (`0, 0`). -/
def openUserAta170Acct : ChainAcct :=
  { openUserTokAcct with
    owner := splToken2022ProgId
    data := ⟨openUserTokAcct.data.data ++ #[2, 7, 0, 0, 0]⟩ }

def abiMint2022Acct : ChainAcct :=
  { abiMintAcct with owner := splToken2022ProgId }

def bufIns2022Accts : List ChainAcct :=
  [bufInsDexAcct, bufInsMktAcct, openVault2022Acct, openUserAta170Acct, abiMint2022Acct]

def bufIns2022Chain : Chain := WitnessAuto.mkChain 1 bufIns2022Accts

abbrev wIns2022Metas : List TxAccMeta :=
  vault7Metas abiDexKey abiWMktKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey
    splToken2022ProgId

abbrev wBuf2022Metas : List TxAccMeta :=
  vault7Metas abiDexKey abiWMktKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey
    splToken2022ProgId

abbrev cRew2022Metas : List TxAccMeta :=
  claimRewardMetas abiDexKey abiWMktKey abiWOwnerKey abiWMintKey abiVaultKey abiWDestKey
    splToken2022ProgId

private theorem bufIns2022_lookups :
    bufIns2022Chain.accts abiDexKey = some bufInsDexAcct ∧
    bufIns2022Chain.accts abiWMktKey = some bufInsMktAcct ∧
    bufIns2022Chain.accts abiVaultKey = some openVault2022Acct ∧
    bufIns2022Chain.accts abiWDestKey = some openUserAta170Acct ∧
    bufIns2022Chain.accts abiWMintKey = some abiMint2022Acct :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem bufIns_pda_offCurve :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT abiDexKey 255) (pubkeyToBytes abiVaultPid) =
      pubkeyToBytes abiVaultKey ∧
    ed25519IsOffCurve abiVaultKey = true :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem bufIns_dex_dec_bump :
    byteArrayRead bufInsDexAcct.data Dex.decimalsOff.toNat = 6 ∧
    byteArrayRead bufInsDexAcct.data Dex.vaultBumpOff.toNat = 255 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem openVault_v1_facts :
    openVaultAcct.owner = splTokenProgId ∧ openVaultAcct.data.size = 165 ∧
    byteArrayRead openVaultAcct.data 108 = 1 ∧ byteArrayReadU32 openVaultAcct.data 109 = 0 ∧
    byteArrayReadPubkey openVaultAcct.data 0 = abiWMintKey ∧
    byteArrayReadPubkey openVaultAcct.data 32 = abiVaultKey ∧
    byteArrayReadU32 openVaultAcct.data 72 = 0 ∧ openVaultAcct.executable = false ∧
    openVaultAcct.splAmount = 1_000_000 ∧
    byteArrayReadU32 openVaultAcct.data 129 = 0 :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

private theorem openUserTok_v1_facts :
    openUserTokAcct.owner = splTokenProgId ∧ openUserTokAcct.data.size = 165 ∧
    byteArrayRead openUserTokAcct.data 108 = 1 ∧ byteArrayReadU32 openUserTokAcct.data 109 = 0 ∧
    byteArrayReadPubkey openUserTokAcct.data 0 = abiWMintKey ∧
    openUserTokAcct.executable = false ∧ openUserTokAcct.splAmount = 200_000 :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   rfl, by decide +kernel⟩

private theorem abiMint_facts :
    abiMintAcct.owner = splTokenProgId ∧ abiMintAcct.data.size = 82 ∧
    byteArrayRead abiMintAcct.data 45 = 1 ∧ byteArrayRead abiMintAcct.data 44 = 6 ∧
    byteArrayReadU32 abiMintAcct.data 0 = 0 ∧ byteArrayReadU32 abiMintAcct.data 46 = 0 :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel⟩

private theorem openUserAta170_facts :
    openUserAta170Acct.owner = splToken2022ProgId ∧
    openUserAta170Acct.data.size = 170 ∧
    byteArrayRead openUserAta170Acct.data 165 = ACCT_TYPE_ACCOUNT ∧
    byteArrayReadU16 openUserAta170Acct.data 166 = ExtensionType.ImmutableOwner ∧
    byteArrayReadU16 openUserAta170Acct.data 168 = 0 ∧
    byteArrayRead openUserAta170Acct.data 108 = 1 ∧
    byteArrayReadU32 openUserAta170Acct.data 109 = 0 ∧
    byteArrayReadU32 openUserAta170Acct.data 72 = 0 ∧
    byteArrayReadU32 openUserAta170Acct.data 129 = 0 ∧
    byteArrayReadPubkey openUserAta170Acct.data 0 = abiWMintKey ∧
    openUserAta170Acct.executable = false ∧
    openUserAta170Acct.splAmount = 200_000 :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, rfl, by decide +kernel⟩

/-! ### 2. Shared SPL v1 & Token-2022 170B ATA Precondition Builders -/

private theorem bufIns_payoutV1Pre {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (authOff stateBucketOff dexBucketOff : UInt64) (allowZeroAll isReward : Bool)
    (hLen : 7 ≤ ms.length)
    (hKeyDex : (Query.inputs c ms sg ix abiVaultPid (payoutSlotIdx isReward hLen)).key .dex = abiDexKey)
    (hKeyMint : (Query.inputs c ms sg ix abiVaultPid (payoutSlotIdx isReward hLen)).key .mint = abiWMintKey)
    (hKeyVault : (Query.inputs c ms sg ix abiVaultPid (payoutSlotIdx isReward hLen)).key .vault = abiVaultKey)
    (hKeyTok : (Query.inputs c ms sg ix abiVaultPid (payoutSlotIdx isReward hLen)).key .tokProg = splTokenProgId)
    (hAcctDex : (Query.inputs c ms sg ix abiVaultPid (payoutSlotIdx isReward hLen)).acct .dex = bufInsDexAcct)
    (hAcctVault : (Query.inputs c ms sg ix abiVaultPid (payoutSlotIdx isReward hLen)).acct .vault = openVaultAcct)
    (hAcctDst : (Query.inputs c ms sg ix abiVaultPid (payoutSlotIdx isReward hLen)).acct .tok = openUserTokAcct)
    (hAcctMint : (Query.inputs c ms sg ix abiVaultPid (payoutSlotIdx isReward hLen)).acct .mint = abiMintAcct) :
    let x := Query.inputs c ms sg ix abiVaultPid (payoutSlotIdx isReward hLen)
    ∀ v res fs₁ fs₂,
      (payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll).eval x 0 = .ok (v, res, fs₁, fs₂) →
      SplChainPreV1SelfAuth payoutSplCall x v abiVaultPid := by
  intro x v res fs₁ fs₂ hEv
  have hEv' : (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).eval x 0 =
      .ok (v, res, fs₁, fs₂) := hEv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hvEq, _, _, _, _, _⟩ :=
    (payoutHandler_eval_ok_iff authOff stateBucketOff dexBucketOff allowZeroAll x 0 v res fs₁ fs₂).mp hEv'
  have hDec : v.decimals = 6 := by
    subst hvEq
    simp only [x, hAcctDex]
    exact bufIns_dex_dec_bump.1
  have hBump : v.bump = 255 := by
    subst hvEq
    simp only [x, hAcctDex]
    exact bufIns_dex_dec_bump.2
  have hV := openVault_v1_facts
  have hD := openUserTok_v1_facts
  have hM := abiMint_facts
  refine
    { tokKey := hKeyTok
      srcOwn := hAcctVault ▸ hV.1
      dstOwn := hAcctDst ▸ hD.1
      mintOwn := hAcctMint ▸ hM.1
      srcSz := hAcctVault ▸ hV.2.1
      dstSz := hAcctDst ▸ hD.2.1
      mintSz := hAcctMint ▸ hM.2.1
      mintInit := hAcctMint ▸ hM.2.2.1
      mintDec := by
        dsimp only [payoutSplCall]
        rw [hAcctMint, hDec]
        exact hM.2.2.2.1
      srcState := hAcctVault ▸ hV.2.2.1
      dstState := hAcctDst ▸ hD.2.2.1
      srcNotNative := hAcctVault ▸ hV.2.2.2.1
      dstNotNative := hAcctDst ▸ hD.2.2.2.1
      srcMint := by
        dsimp only [payoutSplCall]
        rw [hAcctVault, hKeyMint]
        exact hV.2.2.2.2.1
      dstMint := by
        dsimp only [payoutSplCall]
        rw [hAcctDst, hKeyMint]
        exact hD.2.2.2.2.1
      srcSelfAuth := by
        dsimp only [payoutSplCall]
        rw [hAcctVault, hKeyVault]
        exact hV.2.2.2.2.2.1
      srcNotDelAuth := fun hDel => by
        dsimp only [payoutSplCall] at hDel ⊢
        rw [hAcctVault] at hDel
        have h0 := hV.2.2.2.2.2.2.1
        rw [h0] at hDel
        cases hDel
      srcNonExec := hAcctVault ▸ hV.2.2.2.2.2.2.2.1
      dstNonExec := hAcctDst ▸ hD.2.2.2.2.2.1
      pdaOk := by
        dsimp only [payoutSplCall]
        rw [hKeyDex, hKeyVault, hBump]
        exact bufIns_pda_offCurve }

private theorem bufIns_payout2022Pre {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (authOff stateBucketOff dexBucketOff : UInt64) (allowZeroAll isReward : Bool)
    (hLen : 7 ≤ ms.length)
    (hKeyDex : (Query.inputs bufIns2022Chain ms sg ix abiVaultPid
      (payoutSlotIdx isReward hLen)).key .dex = abiDexKey)
    (hKeyMint : (Query.inputs bufIns2022Chain ms sg ix abiVaultPid
      (payoutSlotIdx isReward hLen)).key .mint = abiWMintKey)
    (hKeyVault : (Query.inputs bufIns2022Chain ms sg ix abiVaultPid
      (payoutSlotIdx isReward hLen)).key .vault = abiVaultKey)
    (hKeyTok : (Query.inputs bufIns2022Chain ms sg ix abiVaultPid
      (payoutSlotIdx isReward hLen)).key .tokProg = splToken2022ProgId)
    (hAcctDex : (Query.inputs bufIns2022Chain ms sg ix abiVaultPid
      (payoutSlotIdx isReward hLen)).acct .dex = bufInsDexAcct)
    (hAcctVault : (Query.inputs bufIns2022Chain ms sg ix abiVaultPid
      (payoutSlotIdx isReward hLen)).acct .vault = openVault2022Acct)
    (hAcctDst : (Query.inputs bufIns2022Chain ms sg ix abiVaultPid
      (payoutSlotIdx isReward hLen)).acct .tok = openUserAta170Acct)
    (hAcctMint : (Query.inputs bufIns2022Chain ms sg ix abiVaultPid
      (payoutSlotIdx isReward hLen)).acct .mint = abiMint2022Acct) :
    let x := Query.inputs bufIns2022Chain ms sg ix abiVaultPid (payoutSlotIdx isReward hLen)
    ∀ v res fs₁ fs₂,
      (payoutEffHandler authOff stateBucketOff dexBucketOff allowZeroAll false).eval x 0 = .ok (v, res, fs₁, fs₂) →
      SplChainPre2022SelfAuth payoutSplCall false x v abiVaultPid := by
  intro x v res fs₁ fs₂ hEv
  have hEv' : (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).eval x 0 =
      .ok (v, res, fs₁, fs₂) := hEv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hvEq, _, _, _, _, _⟩ :=
    (payoutHandler_eval_ok_iff authOff stateBucketOff dexBucketOff allowZeroAll x 0 v res fs₁ fs₂).mp hEv'
  have hDec : v.decimals = 6 := by
    subst hvEq
    simp only [x, hAcctDex]
    exact bufIns_dex_dec_bump.1
  have hBump : v.bump = 255 := by
    subst hvEq
    simp only [x, hAcctDex]
    exact bufIns_dex_dec_bump.2
  have hV := openVault_v1_facts
  have hD := openUserAta170_facts
  have hM := abiMint_facts
  refine
    { tokKey := hKeyTok
      srcOwn := hAcctVault ▸ rfl
      dstOwn := hAcctDst ▸ hD.1
      mintOwn := hAcctMint ▸ rfl
      srcLayout := Or.inl (hAcctVault ▸ hV.2.1)
      dstLayout := Or.inr ⟨hAcctDst ▸ hD.2.1, hAcctDst ▸ hD.2.2.1,
        hAcctDst ▸ hD.2.2.2.1, hAcctDst ▸ hD.2.2.2.2.1⟩
      mintSz := hAcctMint ▸ hM.2.1
      mintInit := hAcctMint ▸ hM.2.2.1
      mintDec := by
        dsimp only [payoutSplCall]
        rw [hAcctMint, hDec]
        exact hM.2.2.2.1
      mintAuthOpt := Or.inl (hAcctMint ▸ hM.2.2.2.2.1)
      mintFrzOpt := Or.inl (hAcctMint ▸ hM.2.2.2.2.2)
      srcState := hAcctVault ▸ hV.2.2.1
      dstState := hAcctDst ▸ hD.2.2.2.2.2.1
      srcNotNative := hAcctVault ▸ hV.2.2.2.1
      dstNotNative := hAcctDst ▸ hD.2.2.2.2.2.2.1
      srcDelOpt := Or.inl (hAcctVault ▸ hV.2.2.2.2.2.2.1)
      srcNotDelAuth := fun hDel => by
        dsimp only [payoutSplCall] at hDel ⊢
        rw [hAcctVault] at hDel
        have h0 : byteArrayReadU32 openVault2022Acct.data 72 = 0 := hV.2.2.2.2.2.2.1
        rw [h0] at hDel
        cases hDel
      dstDelOpt := Or.inl (hAcctDst ▸ hD.2.2.2.2.2.2.2.1)
      srcCloseOpt := Or.inl (hAcctVault ▸ hV.2.2.2.2.2.2.2.2.2)
      dstCloseOpt := Or.inl (hAcctDst ▸ hD.2.2.2.2.2.2.2.2.1)
      srcMint := by
        dsimp only [payoutSplCall]
        rw [hAcctVault, hKeyMint]
        exact hV.2.2.2.2.1
      dstMint := by
        dsimp only [payoutSplCall]
        rw [hAcctDst, hKeyMint]
        exact hD.2.2.2.2.2.2.2.2.2.1
      srcSelfAuth := by
        dsimp only [payoutSplCall]
        rw [hAcctVault, hKeyVault]
        exact hV.2.2.2.2.2.1
      srcNonExec := hAcctVault ▸ hV.2.2.2.2.2.2.2.1
      dstNonExec := hAcctDst ▸ hD.2.2.2.2.2.2.2.2.2.2.1
      pdaOk := by
        dsimp only [payoutSplCall]
        rw [hKeyDex, hKeyVault, hBump]
        exact bufIns_pda_offCurve }

/-! ### 3. Shared Token-2022 170B ATA `LocalTxSetup` & `eval` Helpers (Ops 9, 25, 21) -/

private theorem op9_2022_localSetup :
    LocalTxSetup bufIns2022Chain wIns2022Metas [abiWOwnerKey] (withdrawInsuranceIx 40_000) abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem op25_2022_localSetup :
    LocalTxSetup bufIns2022Chain wBuf2022Metas [abiWOwnerKey] (withdrawBufferIx 40_000) abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem op21_2022_localSetup :
    LocalTxSetup bufIns2022Chain cRew2022Metas [abiWOwnerKey] (claimRewardIx 40_000) abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem bufIns2022_eval_ok {ms : List TxAccMeta} {ix : ByteArray}
    (authOff stateBucketOff dexBucketOff : UInt64) (allowZeroAll isReward : Bool)
    (hLen : 7 ≤ ms.length)
    (hIxLen : 9 ≤ ix.size) (hAmtIx : byteArrayReadU64 ix 1 = 40_000)
    (hSg : (Query.inputs bufIns2022Chain ms [abiWOwnerKey] ix abiVaultPid
      (payoutSlotIdx isReward hLen)).signer .auth = true)
    (hWDex : (Query.inputs bufIns2022Chain ms [abiWOwnerKey] ix abiVaultPid
      (payoutSlotIdx isReward hLen)).writable .dex = true)
    (hWSt : (Query.inputs bufIns2022Chain ms [abiWOwnerKey] ix abiVaultPid
      (payoutSlotIdx isReward hLen)).writable .state = true)
    (hWTok : (Query.inputs bufIns2022Chain ms [abiWOwnerKey] ix abiVaultPid
      (payoutSlotIdx isReward hLen)).writable .tok = true)
    (hWVlt : (Query.inputs bufIns2022Chain ms [abiWOwnerKey] ix abiVaultPid
      (payoutSlotIdx isReward hLen)).writable .vault = true)
    (hKeyDex : (Query.inputs bufIns2022Chain ms [abiWOwnerKey] ix abiVaultPid
      (payoutSlotIdx isReward hLen)).key .dex = abiDexKey)
    (hKeyAuth : (Query.inputs bufIns2022Chain ms [abiWOwnerKey] ix abiVaultPid
      (payoutSlotIdx isReward hLen)).key .auth = abiWOwnerKey)
    (hKeyMint : (Query.inputs bufIns2022Chain ms [abiWOwnerKey] ix abiVaultPid
      (payoutSlotIdx isReward hLen)).key .mint = abiWMintKey)
    (hKeyVault : (Query.inputs bufIns2022Chain ms [abiWOwnerKey] ix abiVaultPid
      (payoutSlotIdx isReward hLen)).key .vault = abiVaultKey)
    (hKeyDst : (Query.inputs bufIns2022Chain ms [abiWOwnerKey] ix abiVaultPid
      (payoutSlotIdx isReward hLen)).key .tok = abiWDestKey)
    (hKeyTokP : (Query.inputs bufIns2022Chain ms [abiWOwnerKey] ix abiVaultPid
      (payoutSlotIdx isReward hLen)).key .tokProg = splToken2022ProgId)
    (hAcctDex : (Query.inputs bufIns2022Chain ms [abiWOwnerKey] ix abiVaultPid
      (payoutSlotIdx isReward hLen)).acct .dex = bufInsDexAcct)
    (hAcctSt : (Query.inputs bufIns2022Chain ms [abiWOwnerKey] ix abiVaultPid
      (payoutSlotIdx isReward hLen)).acct .state = bufInsMktAcct)
    (hAcctVault : (Query.inputs bufIns2022Chain ms [abiWOwnerKey] ix abiVaultPid
      (payoutSlotIdx isReward hLen)).acct .vault = openVault2022Acct)
    (hAcctMint : (Query.inputs bufIns2022Chain ms [abiWOwnerKey] ix abiVaultPid
      (payoutSlotIdx isReward hLen)).acct .mint = abiMint2022Acct)
    (hAuthVal : byteArrayReadPubkey bufInsMktAcct.data authOff.toNat = abiWOwnerKey)
    (hStVal : byteArrayReadU64 bufInsMktAcct.data stateBucketOff.toNat = 200_000)
    (hDexVal : byteArrayReadU64 bufInsDexAcct.data dexBucketOff.toNat = 200_000) :
    let x := Query.inputs bufIns2022Chain ms [abiWOwnerKey] ix abiVaultPid (payoutSlotIdx isReward hLen)
    (payoutEffHandler authOff stateBucketOff dexBucketOff allowZeroAll false).eval x 0 =
      .ok (⟨40_000, 200_000, 200_000, 1_000_000, 6, 255⟩, (160_000, 160_000, 960_000),
        [(stateBucketOff, 160_000)],
        [(dexBucketOff, 160_000), (Dex.vaultBalanceOff, 960_000)]) := by
  intro x
  show (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).eval x 0 = _
  rw [payoutHandler_eval_ok_iff]
  have hDexSz : UInt64.ofNat bufInsDexAcct.data.size = Dex.size := by decide +kernel
  have hMktSz : UInt64.ofNat bufInsMktAcct.data.size = Market.size := by decide +kernel
  have hDexMag : byteArrayReadU32 bufInsDexAcct.data 0 = MAGIC_DEX := by decide +kernel
  have hMktMag : byteArrayReadU32 bufInsMktAcct.data 0 = MAGIC_MARKET := by decide +kernel
  have hMktDex : byteArrayReadPubkey bufInsMktAcct.data Market.dexOff.toNat = abiDexKey := by decide +kernel
  have hQuoteMint : byteArrayReadPubkey bufInsDexAcct.data Dex.quoteMintOff.toNat = abiWMintKey := by decide +kernel
  have hVaultPda : byteArrayReadPubkey bufInsDexAcct.data Dex.vaultPdaOff.toNat = abiVaultKey := by decide +kernel
  have hVb : byteArrayReadU64 bufInsDexAcct.data Dex.vaultBalanceOff.toNat = 1_000_000 := by decide +kernel
  have hAmtCond : (if (allowZeroAll && (byteArrayReadU64 ix 1 == 0)) = true then
      (200_000 : UInt64) else byteArrayReadU64 ix 1) = 40_000 := by
    rw [hAmtIx]
    cases allowZeroAll
    · rfl
    · rfl
  rw [hAcctDex, hAcctSt, hAcctVault, hAcctMint, hKeyDex, hKeyAuth, hKeyMint, hKeyVault, hKeyDst, hKeyTokP]
  simp only [x, Query.inputs, hStVal, hDexVal, hVb, bufIns_dex_dec_bump.1, bufIns_dex_dec_bump.2, hAmtCond]
  exact ⟨hIxLen, hSg, hWDex, hWSt, hWTok, hWVlt, rfl, hDexSz, hDexMag,
    rfl, hMktSz, hMktMag, hMktDex, by decide, hAuthVal, Or.inr trivial,
    hQuoteMint, hVaultPda, rfl, rfl, by decide, by decide, by decide, trivial,
    by decide, by decide, rfl, trivial, trivial⟩

/-! ### 4. Per-Opcode SPL v1 + Token-2022 170B ATA NV Witness Tail Builders -/

theorem op9_iff_and_t22_nv
    (S1 : LocalTxSetup (WitnessAuto.mkChain 1 bufInsAccts)
      (withdrawInsuranceMetas abiDexKey abiWMktKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey)
      [abiWOwnerKey] (withdrawInsuranceIx 40_000) abiVaultPid)
    (hOk1 : coreOk (WitnessAuto.mkChain 1 bufInsAccts) abiVaultPid
      (withdrawInsuranceMetas abiDexKey abiWMktKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey)
      [abiWOwnerKey] (withdrawInsuranceIx 40_000) = true) :
    let c1 := WitnessAuto.mkChain 1 bufInsAccts
    let ms1 := vault7Metas abiDexKey abiWMktKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey splTokenProgId
    let ix1 := withdrawInsuranceIx 40_000
    let idx1 := payoutSlotIdx false (Nat.le_refl 7)
    let x1 := Query.inputs c1 ms1 [abiWOwnerKey] ix1 abiVaultPid idx1
    let h1 := payoutV1Handler Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false
    let s1 : Scope := ⟨abiVaultPid, ms1, [abiWOwnerKey]⟩
    let pda1 := payoutVaultPda abiDexKey
    let ms22 := wIns2022Metas
    let ix22 := withdrawInsuranceIx 40_000
    let idx22 := payoutSlotIdx false (Nat.le_refl 7)
    let x22 := Query.inputs bufIns2022Chain ms22 [abiWOwnerKey] ix22 abiVaultPid idx22
    let h22 := payoutEffHandler Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false false
    let s22 : Scope := ⟨abiVaultPid, ms22, [abiWOwnerKey]⟩
    let pda22 := payoutVaultPda abiDexKey
    let r22 := Percolator.Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi bufIns2022Chain ms22 [abiWOwnerKey] ix22 abiVaultPid token2022CpiHandler)
    (∀ v res fs₁ fs₂, h1.eval x1 0 = .ok (v, res, fs₁, fs₂) → SplChainPreV1SelfAuth payoutSplCall x1 v abiVaultPid) ∧
    SplModelPred h1 payoutSplCall x1 0 s1 pda1 ∧
    (runCore c1 abiVaultPid ms1 [abiWOwnerKey] ix1).accts =
      (h1.splModel payoutSplCall x1 0 c1.acctOrEmpty).commit s1 c1 ∧
    LocalTxSetup bufIns2022Chain ms22 [abiWOwnerKey] ix22 abiVaultPid ∧
    0 < ix22.size ∧ byteArrayRead ix22 0 = IxOp.withdrawInsurance ∧ (0 : UInt64) < 40_000 ∧
    bufIns2022Chain.accts abiVaultKey = some openVault2022Acct ∧
    bufIns2022Chain.accts abiWDestKey = some openUserAta170Acct ∧
    openUserAta170Acct.owner = splToken2022ProgId ∧ openUserAta170Acct.data.size = 170 ∧
    (∀ v res fs₁ fs₂, h22.eval x22 0 = .ok (v, res, fs₁, fs₂) →
      SplChainPre2022SelfAuth payoutSplCall false x22 v abiVaultPid) ∧
    SplModelPred h22.toCpiHandler payoutSplCall x22 0 s22 pda22 ∧
    Contract.succeeded r22 = true ∧
    (commitStep bufIns2022Chain s22 r22).accts =
      (h22.model x22 0 bufIns2022Chain.acctOrEmpty).commit s22 bufIns2022Chain := by
  have hPre1 := bufIns_payoutV1Pre (c := WitnessAuto.mkChain 1 bufInsAccts)
    (ms := vault7Metas abiDexKey abiWMktKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey splTokenProgId)
    (sg := [abiWOwnerKey]) (ix := withdrawInsuranceIx 40_000)
    Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false false (Nat.le_refl 7)
    rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨hIff1, _, _, hCom1⟩ := withdrawInsurance_splV1_iff (WitnessAuto.mkChain 1 bufInsAccts) abiVaultPid
    (vault7Metas abiDexKey abiWMktKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey splTokenProgId)
    [abiWOwnerKey] (withdrawInsuranceIx 40_000) (Nat.le_refl 7)
    (payoutVaultPda abiDexKey)
    S1 (by decide) (by decide) (fun a _ hp => ⟨a.bump, hp⟩) hPre1
  have hP1 := hIff1.mp hOk1
  have hPre22 := bufIns_payout2022Pre (ms := wIns2022Metas) (sg := [abiWOwnerKey])
    (ix := withdrawInsuranceIx 40_000)
    Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false false (Nat.le_refl 7)
    rfl rfl rfl rfl rfl rfl rfl rfl
  have hEv22 := bufIns2022_eval_ok (ms := wIns2022Metas) (ix := withdrawInsuranceIx 40_000)
    Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false false (Nat.le_refl 7)
    (by decide) (by decide +kernel) (by decide) rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let x22 := Query.inputs bufIns2022Chain wIns2022Metas [abiWOwnerKey] (withdrawInsuranceIx 40_000) abiVaultPid
    (payoutSlotIdx false (Nat.le_refl 7))
  have hP22 : SplModelPred
      (payoutEffHandler Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false false).toCpiHandler
      payoutSplCall x22 0
      ⟨abiVaultPid, wIns2022Metas, [abiWOwnerKey]⟩
      (payoutVaultPda abiDexKey) := by
    refine ⟨_, _, _, _, hEv22, by decide, by decide, Or.inr ⟨255, bufIns_pda_offCurve.1⟩, ?_, ?_⟩
    · change (40_000 : UInt64) ≤ openVault2022Acct.splAmount
      have hS : openVault2022Acct.splAmount = 1_000_000 := openVault_v1_facts.2.2.2.2.2.2.2.2.1
      rw [hS]
      decide
    · change openUserAta170Acct.splAmount.toNat + (40_000 : UInt64).toNat < 2 ^ 64
      rw [openUserAta170_facts.2.2.2.2.2.2.2.2.2.2.2]
      decide
  obtain ⟨hIff22, _, _, hCom22⟩ := withdrawInsurance_spl2022_ata170_iff (ms := wIns2022Metas)
    (pda := payoutVaultPda abiDexKey)
    false (Nat.le_refl 7) op9_2022_localSetup (by decide) (by decide) (fun a _ hp => ⟨a.bump, hp⟩) hPre22
  exact ⟨hPre1, hP1, hCom1 hP1, op9_2022_localSetup, by decide, by decide, by decide,
    bufIns2022_lookups.2.2.1, bufIns2022_lookups.2.2.2.1,
    openUserAta170_facts.1, openUserAta170_facts.2.1,
    hPre22, hP22, hIff22.mpr hP22, hCom22 hP22⟩

theorem op25_iff_and_t22_nv
    (S1 : LocalTxSetup (WitnessAuto.mkChain 1 bufInsAccts)
      (withdrawBufferMetas abiDexKey abiWMktKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey)
      [abiWOwnerKey] (withdrawBufferIx 40_000) abiVaultPid)
    (hOk1 : coreOk (WitnessAuto.mkChain 1 bufInsAccts) abiVaultPid
      (withdrawBufferMetas abiDexKey abiWMktKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey)
      [abiWOwnerKey] (withdrawBufferIx 40_000) = true) :
    let c1 := WitnessAuto.mkChain 1 bufInsAccts
    let ms1 := vault7Metas abiDexKey abiWMktKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey splTokenProgId
    let ix1 := withdrawBufferIx 40_000
    let idx1 := payoutSlotIdx false (Nat.le_refl 7)
    let x1 := Query.inputs c1 ms1 [abiWOwnerKey] ix1 abiVaultPid idx1
    let h1 := payoutV1Handler Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff false
    let s1 : Scope := ⟨abiVaultPid, ms1, [abiWOwnerKey]⟩
    let pda1 := payoutVaultPda abiDexKey
    let ms22 := wBuf2022Metas
    let ix22 := withdrawBufferIx 40_000
    let idx22 := payoutSlotIdx false (Nat.le_refl 7)
    let x22 := Query.inputs bufIns2022Chain ms22 [abiWOwnerKey] ix22 abiVaultPid idx22
    let h22 := payoutEffHandler Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff false false
    let s22 : Scope := ⟨abiVaultPid, ms22, [abiWOwnerKey]⟩
    let pda22 := payoutVaultPda abiDexKey
    let r22 := Percolator.Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi bufIns2022Chain ms22 [abiWOwnerKey] ix22 abiVaultPid token2022CpiHandler)
    (∀ v res fs₁ fs₂, h1.eval x1 0 = .ok (v, res, fs₁, fs₂) → SplChainPreV1SelfAuth payoutSplCall x1 v abiVaultPid) ∧
    SplModelPred h1 payoutSplCall x1 0 s1 pda1 ∧
    (runCore c1 abiVaultPid ms1 [abiWOwnerKey] ix1).accts =
      (h1.splModel payoutSplCall x1 0 c1.acctOrEmpty).commit s1 c1 ∧
    LocalTxSetup bufIns2022Chain ms22 [abiWOwnerKey] ix22 abiVaultPid ∧
    0 < ix22.size ∧ byteArrayRead ix22 0 = IxOp.withdrawBuffer ∧ (0 : UInt64) < 40_000 ∧
    bufIns2022Chain.accts abiVaultKey = some openVault2022Acct ∧
    bufIns2022Chain.accts abiWDestKey = some openUserAta170Acct ∧
    openUserAta170Acct.owner = splToken2022ProgId ∧ openUserAta170Acct.data.size = 170 ∧
    (∀ v res fs₁ fs₂, h22.eval x22 0 = .ok (v, res, fs₁, fs₂) →
      SplChainPre2022SelfAuth payoutSplCall false x22 v abiVaultPid) ∧
    SplModelPred h22.toCpiHandler payoutSplCall x22 0 s22 pda22 ∧
    Contract.succeeded r22 = true ∧
    (commitStep bufIns2022Chain s22 r22).accts =
      (h22.model x22 0 bufIns2022Chain.acctOrEmpty).commit s22 bufIns2022Chain := by
  have hPre1 := bufIns_payoutV1Pre (c := WitnessAuto.mkChain 1 bufInsAccts)
    (ms := vault7Metas abiDexKey abiWMktKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey splTokenProgId)
    (sg := [abiWOwnerKey]) (ix := withdrawBufferIx 40_000)
    Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff false false (Nat.le_refl 7)
    rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨hIff1, _, _, hCom1⟩ := withdrawBuffer_splV1_iff (WitnessAuto.mkChain 1 bufInsAccts) abiVaultPid
    (vault7Metas abiDexKey abiWMktKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey splTokenProgId)
    [abiWOwnerKey] (withdrawBufferIx 40_000) (Nat.le_refl 7)
    (payoutVaultPda abiDexKey)
    S1 (by decide) (by decide) (fun a _ hp => ⟨a.bump, hp⟩) hPre1
  have hP1 := hIff1.mp hOk1
  have hPre22 := bufIns_payout2022Pre (ms := wBuf2022Metas) (sg := [abiWOwnerKey])
    (ix := withdrawBufferIx 40_000)
    Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff false false (Nat.le_refl 7)
    rfl rfl rfl rfl rfl rfl rfl rfl
  have hEv22 := bufIns2022_eval_ok (ms := wBuf2022Metas) (ix := withdrawBufferIx 40_000)
    Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff false false (Nat.le_refl 7)
    (by decide) (by decide +kernel) (by decide) rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let x22 := Query.inputs bufIns2022Chain wBuf2022Metas [abiWOwnerKey] (withdrawBufferIx 40_000) abiVaultPid
    (payoutSlotIdx false (Nat.le_refl 7))
  have hP22 : SplModelPred
      (payoutEffHandler Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff false false).toCpiHandler
      payoutSplCall x22 0
      ⟨abiVaultPid, wBuf2022Metas, [abiWOwnerKey]⟩
      (payoutVaultPda abiDexKey) := by
    refine ⟨_, _, _, _, hEv22, by decide, by decide, Or.inr ⟨255, bufIns_pda_offCurve.1⟩, ?_, ?_⟩
    · change (40_000 : UInt64) ≤ openVault2022Acct.splAmount
      have hS : openVault2022Acct.splAmount = 1_000_000 := openVault_v1_facts.2.2.2.2.2.2.2.2.1
      rw [hS]
      decide
    · change openUserAta170Acct.splAmount.toNat + (40_000 : UInt64).toNat < 2 ^ 64
      rw [openUserAta170_facts.2.2.2.2.2.2.2.2.2.2.2]
      decide
  obtain ⟨hIff22, _, _, hCom22⟩ := withdrawBuffer_spl2022_ata170_iff (ms := wBuf2022Metas)
    (pda := payoutVaultPda abiDexKey)
    false (Nat.le_refl 7) op25_2022_localSetup (by decide) (by decide) (fun a _ hp => ⟨a.bump, hp⟩) hPre22
  exact ⟨hPre1, hP1, hCom1 hP1, op25_2022_localSetup, by decide, by decide, by decide,
    bufIns2022_lookups.2.2.1, bufIns2022_lookups.2.2.2.1,
    openUserAta170_facts.1, openUserAta170_facts.2.1,
    hPre22, hP22, hIff22.mpr hP22, hCom22 hP22⟩

theorem op21_iff_and_t22_nv
    (S1 : LocalTxSetup (WitnessAuto.mkChain 1 bufInsAccts)
      (claimRewardMetas abiDexKey abiWMktKey abiWOwnerKey abiWMintKey abiVaultKey abiWDestKey)
      [abiWOwnerKey] (claimRewardIx 40_000) abiVaultPid)
    (hOk1 : coreOk (WitnessAuto.mkChain 1 bufInsAccts) abiVaultPid
      (claimRewardMetas abiDexKey abiWMktKey abiWOwnerKey abiWMintKey abiVaultKey abiWDestKey)
      [abiWOwnerKey] (claimRewardIx 40_000) = true) :
    let c1 := WitnessAuto.mkChain 1 bufInsAccts
    let ms1 := claimRewardMetas abiDexKey abiWMktKey abiWOwnerKey abiWMintKey abiVaultKey abiWDestKey splTokenProgId
    let ix1 := claimRewardIx 40_000
    let idx1 := payoutSlotIdx true (Nat.le_refl 7)
    let x1 := Query.inputs c1 ms1 [abiWOwnerKey] ix1 abiVaultPid idx1
    let h1 := payoutV1Handler Market.rewardRecipientOff Market.rewardAccruedOff Dex.totalRewardsOff true
    let s1 : Scope := ⟨abiVaultPid, ms1, [abiWOwnerKey]⟩
    let pda1 := payoutVaultPda abiDexKey
    let ms22 := cRew2022Metas
    let ix22 := claimRewardIx 40_000
    let idx22 := payoutSlotIdx true (Nat.le_refl 7)
    let x22 := Query.inputs bufIns2022Chain ms22 [abiWOwnerKey] ix22 abiVaultPid idx22
    let h22 := payoutEffHandler Market.rewardRecipientOff Market.rewardAccruedOff Dex.totalRewardsOff true false
    let s22 : Scope := ⟨abiVaultPid, ms22, [abiWOwnerKey]⟩
    let pda22 := payoutVaultPda abiDexKey
    let r22 := Percolator.Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi bufIns2022Chain ms22 [abiWOwnerKey] ix22 abiVaultPid token2022CpiHandler)
    (∀ v res fs₁ fs₂, h1.eval x1 0 = .ok (v, res, fs₁, fs₂) → SplChainPreV1SelfAuth payoutSplCall x1 v abiVaultPid) ∧
    SplModelPred h1 payoutSplCall x1 0 s1 pda1 ∧
    (runCore c1 abiVaultPid ms1 [abiWOwnerKey] ix1).accts =
      (h1.splModel payoutSplCall x1 0 c1.acctOrEmpty).commit s1 c1 ∧
    LocalTxSetup bufIns2022Chain ms22 [abiWOwnerKey] ix22 abiVaultPid ∧
    0 < ix22.size ∧ byteArrayRead ix22 0 = IxOp.claimReward ∧ (0 : UInt64) < 40_000 ∧
    bufIns2022Chain.accts abiVaultKey = some openVault2022Acct ∧
    bufIns2022Chain.accts abiWDestKey = some openUserAta170Acct ∧
    openUserAta170Acct.owner = splToken2022ProgId ∧ openUserAta170Acct.data.size = 170 ∧
    (∀ v res fs₁ fs₂, h22.eval x22 0 = .ok (v, res, fs₁, fs₂) →
      SplChainPre2022SelfAuth payoutSplCall false x22 v abiVaultPid) ∧
    SplModelPred h22.toCpiHandler payoutSplCall x22 0 s22 pda22 ∧
    Contract.succeeded r22 = true ∧
    (commitStep bufIns2022Chain s22 r22).accts =
      (h22.model x22 0 bufIns2022Chain.acctOrEmpty).commit s22 bufIns2022Chain := by
  have hPre1 := bufIns_payoutV1Pre (c := WitnessAuto.mkChain 1 bufInsAccts)
    (ms := claimRewardMetas abiDexKey abiWMktKey abiWOwnerKey abiWMintKey abiVaultKey abiWDestKey splTokenProgId)
    (sg := [abiWOwnerKey]) (ix := claimRewardIx 40_000)
    Market.rewardRecipientOff Market.rewardAccruedOff Dex.totalRewardsOff true true (Nat.le_refl 7)
    rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨hIff1, _, _, hCom1⟩ := claimReward_splV1_iff (WitnessAuto.mkChain 1 bufInsAccts) abiVaultPid
    (claimRewardMetas abiDexKey abiWMktKey abiWOwnerKey abiWMintKey abiVaultKey abiWDestKey splTokenProgId)
    [abiWOwnerKey] (claimRewardIx 40_000) (Nat.le_refl 7)
    (payoutVaultPda abiDexKey)
    S1 (by decide) (by decide) (fun a _ hp => ⟨a.bump, hp⟩) hPre1
  have hP1 := hIff1.mp hOk1
  have hPre22 := bufIns_payout2022Pre (ms := cRew2022Metas) (sg := [abiWOwnerKey])
    (ix := claimRewardIx 40_000)
    Market.rewardRecipientOff Market.rewardAccruedOff Dex.totalRewardsOff true true (Nat.le_refl 7)
    rfl rfl rfl rfl rfl rfl rfl rfl
  have hEv22 := bufIns2022_eval_ok (ms := cRew2022Metas) (ix := claimRewardIx 40_000)
    Market.rewardRecipientOff Market.rewardAccruedOff Dex.totalRewardsOff true true (Nat.le_refl 7)
    (by decide) (by decide +kernel) (by decide) rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let x22 := Query.inputs bufIns2022Chain cRew2022Metas [abiWOwnerKey] (claimRewardIx 40_000) abiVaultPid
    (payoutSlotIdx true (Nat.le_refl 7))
  have hP22 : SplModelPred
      (payoutEffHandler Market.rewardRecipientOff Market.rewardAccruedOff Dex.totalRewardsOff true false).toCpiHandler
      payoutSplCall x22 0
      ⟨abiVaultPid, cRew2022Metas, [abiWOwnerKey]⟩
      (payoutVaultPda abiDexKey) := by
    refine ⟨_, _, _, _, hEv22, by decide, by decide, Or.inr ⟨255, bufIns_pda_offCurve.1⟩, ?_, ?_⟩
    · change (40_000 : UInt64) ≤ openVault2022Acct.splAmount
      have hS : openVault2022Acct.splAmount = 1_000_000 := openVault_v1_facts.2.2.2.2.2.2.2.2.1
      rw [hS]
      decide
    · change openUserAta170Acct.splAmount.toNat + (40_000 : UInt64).toNat < 2 ^ 64
      rw [openUserAta170_facts.2.2.2.2.2.2.2.2.2.2.2]
      decide
  obtain ⟨hIff22, _, _, hCom22⟩ := claimReward_spl2022_ata170_iff (ms := cRew2022Metas)
    (pda := payoutVaultPda abiDexKey)
    false (Nat.le_refl 7) op21_2022_localSetup (by decide) (by decide) (fun a _ hp => ⟨a.bump, hp⟩) hPre22
  exact ⟨hPre1, hP1, hCom1 hP1, op21_2022_localSetup, by decide, by decide, by decide,
    bufIns2022_lookups.2.2.1, bufIns2022_lookups.2.2.2.1,
    openUserAta170_facts.1, openUserAta170_facts.2.1,
    hPre22, hP22, hIff22.mpr hP22, hCom22 hP22⟩

end Percolator.Core.Proofs
