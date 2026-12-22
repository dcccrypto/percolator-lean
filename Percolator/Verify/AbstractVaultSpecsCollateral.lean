import Percolator.Verify.AbstractVaultSpecsFinalize
namespace Percolator.Verify.AbstractVaultSpecs
open LeanSVM.Verify.CpiReadback
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.HandlerContract
open TypedArrayAuto WireAuto.CpiBufAuto Percolator.Core.VaultOps Percolator.Core.Impl
open Percolator.Verify.AbstractToken2022VaultCpi
private abbrev Slots (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) := TxSlotBundle c metas signers ix pid 7
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}

/-- Map `VaultSlot` to its canonical `Fin 7` position in `VaultTransferAccs`. -/
def vaultSlotFin : VaultSlot → Fin 7
  | .dex => 0 | .state => 1 | .auth => 2 | .tok => 3 | .mint => 4 | .vault => 5 | .tokProg => 6

/-- Map `VaultSlot` to its canonical `Fin 7` position in `RewardTransferAccs`. -/
def rewardSlotFin : VaultSlot → Fin 7
  | .dex => 0 | .state => 1 | .auth => 2 | .mint => 3 | .vault => 4 | .tok => 5 | .tokProg => 6

/-- Lift `VaultSlot` into `Fin n` for any `7 ≤ n` (`VaultTransferAccs` wire order). -/
def vaultIndex {n : Nat} (h : 7 ≤ n) (s : VaultSlot) : Fin n :=
  ⟨(vaultSlotFin s).val, Nat.lt_of_lt_of_le (vaultSlotFin s).isLt h⟩

/-- Lift `VaultSlot` into `Fin n` for any `7 ≤ n` (`RewardTransferAccs` wire order). -/
def rewardIndex {n : Nat} (h : 7 ≤ n) (s : VaultSlot) : Fin n :=
  ⟨(rewardSlotFin s).val, Nat.lt_of_lt_of_le (rewardSlotFin s).isLt h⟩

theorem pubkeyEq_iff (a b : Pubkey) : DslArith.pubkeyEq4 a b = true ↔ a = b :=
  DslArith.pubkeyEq4_eq_true_iff a b

theorem checkOwnedMagicQuery_bounded {l : Nat} (i : VaultSlot) (sz : UInt64) (magic : UInt32)
    (hSz4 : 4 ≤ sz.toNat) (x : Query.Inputs VaultSlot) :
    (checkOwnedMagicQuery (l := l) i sz magic).bounded x := by
  unfold checkOwnedMagicQuery
  simp only [Query.bounded_bind, Query.same, Query.check, Query.size, Query.tag, Query.Key.fits,
    Query.Fits, Except.ok.injEq, succeeds_test, beq_iff_eq,
    and_true, true_and, forall_const, implies_true]
  intro _ _ _ a ha hEq
  subst hEq
  change 0 + 4 ≤ (UInt64.ofNat (x.acct i).data.size).toNat
  rw [ha]
  exact hSz4

theorem checkOwnedMagicQuery_eval_ok_iff {l : Nat} (i : VaultSlot) (sz : UInt64) (magic : UInt32)
    (x : Query.Inputs VaultSlot) :
    (checkOwnedMagicQuery (l := l) i sz magic).eval x = .ok () ↔
      (x.acct i).owner = x.pid ∧ UInt64.ofNat (x.acct i).data.size = sz ∧
      byteArrayReadU32 (x.acct i).data 0 = magic := by
  unfold checkOwnedMagicQuery
  svm_query_ok [Query.same]
  exact ⟨fun ⟨hO, hS, hM⟩ => ⟨of_decide_eq_true hO, hS, hM⟩,
    fun ⟨hO, hS, hM⟩ => ⟨decide_eq_true hO, hS, hM⟩⟩

theorem checkDexVaultAndMintQuery_bounded {l : Nat} (x : Query.Inputs VaultSlot)
    (hDexSz : UInt64.ofNat (x.acct .dex).data.size = Dex.size) :
    (checkDexVaultAndMintQuery (l := l)).bounded x := by
  unfold checkDexVaultAndMintQuery
  simp only [Query.bounded_bind, readKey, Query.same, Query.check, Query.Key.fits, Query.Fits,
    Except.ok.injEq, forall_eq', true_and, forall_const, implies_true]
  intro _ _
  refine ⟨⟨?_, trivial⟩, fun _ _ => ⟨⟨?_, trivial⟩, trivial⟩⟩
  · change Dex.quoteMintOff.toNat + 32 ≤ (UInt64.ofNat (x.acct .dex).data.size).toNat
    rw [hDexSz]
    decide
  · change Dex.vaultPdaOff.toNat + 32 ≤ (UInt64.ofNat (x.acct .dex).data.size).toNat
    rw [hDexSz]
    decide

theorem checkDexVaultAndMintQuery_eval_ok_iff {l : Nat} (x : Query.Inputs VaultSlot) :
    (checkDexVaultAndMintQuery (l := l)).eval x = .ok () ↔
      (x.key .tokProg = splTokenProgId ∨ x.key .tokProg = splToken2022ProgId) ∧
      byteArrayReadPubkey (x.acct .dex).data Dex.quoteMintOff.toNat = x.key .mint ∧
      byteArrayReadPubkey (x.acct .dex).data Dex.vaultPdaOff.toNat = x.key .vault ∧
      (x.acct .mint).owner = x.key .tokProg ∧ (x.acct .vault).owner = x.key .tokProg := by
  unfold checkDexVaultAndMintQuery
  svm_query_ok [readKey]
  constructor
  · rintro ⟨hTok, hMint, hVault, hMO, hVO⟩
    refine ⟨?_, of_decide_eq_true hMint, of_decide_eq_true hVault,
      of_decide_eq_true hMO, of_decide_eq_true hVO⟩
    rcases Bool.or_eq_true _ _ |>.mp hTok with h1 | h2
    · exact Or.inl ((pubkeyEq_iff ..).mp h1)
    · exact Or.inr ((pubkeyEq_iff ..).mp h2)
  · rintro ⟨hTok, hMint, hVault, hMO, hVO⟩
    refine ⟨?_, decide_eq_true hMint, decide_eq_true hVault,
      decide_eq_true hMO, decide_eq_true hVO⟩
    rcases hTok with h1 | h2
    · exact Bool.or_eq_true _ _ |>.mpr (Or.inl ((pubkeyEq_iff ..).mpr h1))
    · exact Bool.or_eq_true _ _ |>.mpr (Or.inr ((pubkeyEq_iff ..).mpr h2))

theorem depositHandler_bounded (stateSize : UInt64) (stateMagic : UInt32) (stateDexOff : UInt64)
    (stateBucketOff dexBucketOff : UInt64) (isMarket : Bool)
    (hSz4 : 4 ≤ stateSize.toNat)
    (hDexFit : stateDexOff.toNat + 32 ≤ stateSize.toNat)
    (hStFit : stateBucketOff.toNat + 8 ≤ stateSize.toNat)
    (hDexBFit : dexBucketOff.toNat + 8 ≤ Dex.size.toNat)
    (hStatFit : isMarket = true → Market.statusOff.toNat + 1 ≤ stateSize.toNat) :
    (depositHandler stateSize stateMagic stateDexOff stateBucketOff dexBucketOff isMarket).Bounded := by
  intro x _
  unfold depositHandler
  dsimp only
  cases isMarket
  · simp only [Bool.false_eq_true, ↓reduceIte, Query.bounded_bind, Query.signer, Query.writable,
      Query.check, Query.same, Query.arg, Query.word, Query.byte, Query.pure, Pure.pure,
      Query.Key.fits, Query.Fits, Except.ok.injEq, forall_eq', true_and, forall_const, implies_true]
    intro _ _ _ _ _ _
    refine ⟨checkOwnedMagicQuery_bounded .dex Dex.size MAGIC_DEX (by decide) x, fun _ hDex =>
      ⟨checkOwnedMagicQuery_bounded .state stateSize stateMagic hSz4 x, fun _ hSt => ?_⟩⟩
    have hDexSz : UInt64.ofNat (x.acct .dex).data.size = Dex.size :=
      ((checkOwnedMagicQuery_eval_ok_iff .dex Dex.size MAGIC_DEX x).mp hDex).2.1
    have hStSz : UInt64.ofNat (x.acct .state).data.size = stateSize :=
      ((checkOwnedMagicQuery_eval_ok_iff .state stateSize stateMagic x).mp hSt).2.1
    refine fun _ _ => ⟨⟨?_, trivial⟩, fun _ _ => ⟨checkDexVaultAndMintQuery_bounded x hDexSz, fun _ _ _ _ =>
      ⟨?_, ?_, ?_, ?_, trivial⟩⟩⟩
    · change stateDexOff.toNat + 32 ≤ (UInt64.ofNat (x.acct .state).data.size).toNat
      rw [hStSz]
      exact hDexFit
    · change stateBucketOff.toNat + 8 ≤ (UInt64.ofNat (x.acct .state).data.size).toNat
      rw [hStSz]
      exact hStFit
    · change dexBucketOff.toNat + 8 ≤ (UInt64.ofNat (x.acct .dex).data.size).toNat
      rw [hDexSz]
      exact hDexBFit
    · change Dex.vaultBalanceOff.toNat + 8 ≤ (UInt64.ofNat (x.acct .dex).data.size).toNat
      rw [hDexSz]
      decide
    · change Dex.decimalsOff.toNat + 1 ≤ (UInt64.ofNat (x.acct .dex).data.size).toNat
      rw [hDexSz]
      decide
  · simp only [↓reduceIte, Query.bounded_bind, Query.signer, Query.writable,
      Query.check, Query.same, Query.arg, Query.word, Query.byte, Query.pure, Pure.pure,
      Query.Key.fits, Query.Fits, Except.ok.injEq, forall_eq', true_and, forall_const, implies_true]
    intro _ _ _ _ _ _ _ _ _ _
    refine ⟨checkOwnedMagicQuery_bounded .dex Dex.size MAGIC_DEX (by decide) x, fun _ hDex =>
      ⟨checkOwnedMagicQuery_bounded .state stateSize stateMagic hSz4 x, fun _ hSt => ?_⟩⟩
    have hDexSz : UInt64.ofNat (x.acct .dex).data.size = Dex.size :=
      ((checkOwnedMagicQuery_eval_ok_iff .dex Dex.size MAGIC_DEX x).mp hDex).2.1
    have hStSz : UInt64.ofNat (x.acct .state).data.size = stateSize :=
      ((checkOwnedMagicQuery_eval_ok_iff .state stateSize stateMagic x).mp hSt).2.1
    refine fun _ _ => ⟨⟨?_, trivial⟩, fun _ _ => ⟨checkDexVaultAndMintQuery_bounded x hDexSz, fun _ _ _ _ =>
      ⟨?_, fun _ _ => ⟨?_, ?_, ?_, ?_, trivial⟩⟩⟩⟩
    · change stateDexOff.toNat + 32 ≤ (UInt64.ofNat (x.acct .state).data.size).toNat
      rw [hStSz]
      exact hDexFit
    · change Market.statusOff.toNat + 1 ≤ (UInt64.ofNat (x.acct .state).data.size).toNat
      rw [hStSz]
      exact hStatFit rfl
    · change stateBucketOff.toNat + 8 ≤ (UInt64.ofNat (x.acct .state).data.size).toNat
      rw [hStSz]
      exact hStFit
    · change dexBucketOff.toNat + 8 ≤ (UInt64.ofNat (x.acct .dex).data.size).toNat
      rw [hDexSz]
      exact hDexBFit
    · change Dex.vaultBalanceOff.toNat + 8 ≤ (UInt64.ofNat (x.acct .dex).data.size).toNat
      rw [hDexSz]
      decide
    · change Dex.decimalsOff.toNat + 1 ≤ (UInt64.ofNat (x.acct .dex).data.size).toNat
      rw [hDexSz]
      decide

theorem depositHandler_eval_ok_iff (stateSize : UInt64) (stateMagic : UInt32) (stateDexOff : UInt64)
    (stateBucketOff dexBucketOff : UInt64) (isMarket : Bool)
    (x : Query.Inputs VaultSlot) (slot : UInt64)
    (r : DepositRead) (res : UInt64 × UInt64 × UInt64) (fs₁ fs₂ : Contract.Words) :
    (depositHandler stateSize stateMagic stateDexOff stateBucketOff dexBucketOff isMarket).eval x slot =
      .ok (r, res, fs₁, fs₂) ↔
      9 ≤ x.ix.size ∧
      x.signer .auth = true ∧ x.writable .dex = true ∧ x.writable .state = true ∧
      (isMarket = true → x.writable .tok = true ∧ x.writable .vault = true) ∧
      (x.acct .dex).owner = x.pid ∧ UInt64.ofNat (x.acct .dex).data.size = Dex.size ∧
      byteArrayReadU32 (x.acct .dex).data 0 = MAGIC_DEX ∧
      (x.acct .state).owner = x.pid ∧ UInt64.ofNat (x.acct .state).data.size = stateSize ∧
      byteArrayReadU32 (x.acct .state).data 0 = stateMagic ∧
      x.key .dex ≠ x.key .state ∧
      byteArrayReadPubkey (x.acct .state).data stateDexOff.toNat = x.key .dex ∧
      (x.key .tokProg = splTokenProgId ∨ x.key .tokProg = splToken2022ProgId) ∧
      byteArrayReadPubkey (x.acct .dex).data Dex.quoteMintOff.toNat = x.key .mint ∧
      byteArrayReadPubkey (x.acct .dex).data Dex.vaultPdaOff.toNat = x.key .vault ∧
      (x.acct .mint).owner = x.key .tokProg ∧ (x.acct .vault).owner = x.key .tokProg ∧
      x.key .tok ≠ x.key .vault ∧
      (isMarket = true →
        byteArrayRead (x.acct .state).data Market.statusOff.toNat = STATUS_ACTIVE ∨
        byteArrayRead (x.acct .state).data Market.statusOff.toNat = STATUS_WINDDOWN) ∧
      r = ⟨ byteArrayReadU64 x.ix 1
          , byteArrayReadU64 (x.acct .state).data stateBucketOff.toNat
          , byteArrayReadU64 (x.acct .dex).data dexBucketOff.toNat
          , byteArrayReadU64 (x.acct .dex).data Dex.vaultBalanceOff.toNat
          , byteArrayRead (x.acct .dex).data Dex.decimalsOff.toNat ⟩ ∧
      0 < r.amount ∧
      r.stBucket.toNat + r.amount.toNat < 2 ^ 64 ∧
      r.dexBucket.toNat + r.amount.toNat < 2 ^ 64 ∧
      r.vaultBal.toNat + r.amount.toNat < 2 ^ 64 ∧
      res = (r.stBucket + r.amount, r.dexBucket + r.amount, r.vaultBal + r.amount) ∧
      fs₁ = [(stateBucketOff, res.1)] ∧
      fs₂ = [(dexBucketOff, res.2.1), (Dex.vaultBalanceOff, res.2.2)] := by
  rw [Query.CpiUpdate2.eval_ok]
  unfold depositHandler
  dsimp only
  cases isMarket
  · simp only [Bool.false_eq_true, ↓reduceIte, false_implies, true_and]
    svm_query_ok [Scalar.eval_ok_require, checkOwnedMagicQuery_eval_ok_iff,
      checkDexVaultAndMintQuery_eval_ok_iff]
    constructor
    · rintro ⟨hIx, ⟨hSg, hW0, hW1, ⟨hO0, hSz0, hM0⟩, ⟨hO1, hSz1, hM1⟩, hNe01, hDex,
        ⟨hTok, hMint, hVault, hMO, hVO⟩, hNe35, hr⟩,
        ⟨hPos, s1, hAdd1, s2, hAdd2, s3, hAdd3, hRes⟩, rfl, rfl⟩
      simp only [Scalar.add] at hAdd1 hAdd2 hAdd3
      split at hAdd1
      · rename_i hF1
        cases hAdd1
        split at hAdd2
        · rename_i hF2
          cases hAdd2
          split at hAdd3
          · rename_i hF3
            cases hAdd3
            exact ⟨hIx, hSg, hW0, hW1, hO0, hSz0, hM0, hO1, hSz1, hM1,
              of_decide_eq_false ((Bool.not_eq_true' _).mp hNe01), of_decide_eq_true hDex,
              hTok, hMint, hVault, hMO, hVO,
              of_decide_eq_false ((Bool.not_eq_true' _).mp hNe35), hr.symm, hPos, hF1, hF2, hF3,
              hRes.symm, rfl, rfl⟩
          · cases hAdd3
        · cases hAdd2
      · cases hAdd1
    · rintro ⟨hIx, hSg, hW0, hW1, hO0, hSz0, hM0, hO1, hSz1, hM1, hNe01, hDex,
        hTok, hMint, hVault, hMO, hVO, hNe35, rfl, hPos, hF1, hF2, hF3, rfl, rfl, rfl⟩
      refine ⟨hIx, ⟨hSg, hW0, hW1, ⟨hO0, hSz0, hM0⟩, ⟨hO1, hSz1, hM1⟩,
        (Bool.not_eq_true' _).mpr (decide_eq_false hNe01),
        decide_eq_true hDex, ⟨hTok, hMint, hVault, hMO, hVO⟩,
        (Bool.not_eq_true' _).mpr (decide_eq_false hNe35), rfl⟩,
        ⟨hPos, _, by simp [Scalar.add, hF1], _, by simp [Scalar.add, hF2], _,
          by simp [Scalar.add, hF3], rfl⟩, rfl, rfl⟩
  · simp only [↓reduceIte, forall_const]
    svm_query_ok [Scalar.eval_ok_require, checkOwnedMagicQuery_eval_ok_iff,
      checkDexVaultAndMintQuery_eval_ok_iff]
    constructor
    · rintro ⟨hIx, ⟨hSg, hW0, hW1, hW3, hW5, ⟨hO0, hSz0, hM0⟩, ⟨hO1, hSz1, hM1⟩, hNe01, hDex,
        ⟨hTok, hMint, hVault, hMO, hVO⟩, hNe35, hSt, hr⟩,
        ⟨hPos, s1, hAdd1, s2, hAdd2, s3, hAdd3, hRes⟩, rfl, rfl⟩
      simp only [Scalar.add] at hAdd1 hAdd2 hAdd3
      split at hAdd1
      · rename_i hF1
        cases hAdd1
        split at hAdd2
        · rename_i hF2
          cases hAdd2
          split at hAdd3
          · rename_i hF3
            cases hAdd3
            have hSt' : byteArrayRead (x.acct .state).data Market.statusOff.toNat = STATUS_ACTIVE ∨
                byteArrayRead (x.acct .state).data Market.statusOff.toNat = STATUS_WINDDOWN :=
              ((Bool.or_eq_true _ _).mp hSt).imp beq_iff_eq.mp beq_iff_eq.mp
            exact ⟨hIx, hSg, hW0, hW1, ⟨hW3, hW5⟩, hO0, hSz0, hM0, hO1, hSz1, hM1,
              of_decide_eq_false ((Bool.not_eq_true' _).mp hNe01), of_decide_eq_true hDex,
              hTok, hMint, hVault, hMO, hVO,
              of_decide_eq_false ((Bool.not_eq_true' _).mp hNe35), hSt', hr.symm, hPos, hF1, hF2, hF3,
              hRes.symm, rfl, rfl⟩
          · cases hAdd3
        · cases hAdd2
      · cases hAdd1
    · rintro ⟨hIx, hSg, hW0, hW1, ⟨hW3, hW5⟩, hO0, hSz0, hM0, hO1, hSz1, hM1, hNe01, hDex,
        hTok, hMint, hVault, hMO, hVO, hNe35, hSt, rfl, hPos, hF1, hF2, hF3, rfl, rfl, rfl⟩
      have hStB : (byteArrayRead (x.acct .state).data Market.statusOff.toNat == STATUS_ACTIVE ||
          byteArrayRead (x.acct .state).data Market.statusOff.toNat == STATUS_WINDDOWN) = true :=
        (Bool.or_eq_true _ _).mpr (hSt.imp beq_iff_eq.mpr beq_iff_eq.mpr)
      refine ⟨hIx, ⟨hSg, hW0, hW1, hW3, hW5, ⟨hO0, hSz0, hM0⟩, ⟨hO1, hSz1, hM1⟩,
        (Bool.not_eq_true' _).mpr (decide_eq_false hNe01), decide_eq_true hDex,
        ⟨hTok, hMint, hVault, hMO, hVO⟩,
        (Bool.not_eq_true' _).mpr (decide_eq_false hNe35), hStB, rfl⟩,
        ⟨hPos, _, by simp [Scalar.add, hF1], _, by simp [Scalar.add, hF2], _,
          by simp [Scalar.add, hF3], rfl⟩, rfl, rfl⟩

private def bundleFull (b : Slots c metas signers ix pid) :
    TxSlotBundle c metas signers ix pid metas.length where
  hB := b.hB
  hLen := Nat.le_refl _
  nonDup := fun i => !((txAccSpecs c metas signers)[i.val]'(by
    rw [txAccSpecs_length]
    exact i.isLt)).isDup
  hNonDup := fun i hi => by simpa [Bool.not_eq_true'] using hi

private theorem bundleFull_nd (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (s : VaultSlot) : (bundleFull b).nonDup (vaultIndex b.hLen s) = true := by
  have h := b.hNonDup (vaultSlotFin s) (nd (vaultSlotFin s))
  simpa [bundleFull, vaultIndex] using h

theorem deposit_postWrite_unified {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    {sMid post : SvmState} {amount : UInt64} {dec : UInt8} {du : Dex → Dex} {au : α → α}
    (funds : ExitViewAuto.TransferFunds c metas)
    (auth : Authorization b vaultSlots) (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    (fw : MemStackOr b.sPre sMid (TxCommitFrame.dirtyData b [1, 0]))
    (hCpiS : sMid.cpiHandler = hCpi) (hCaller : sMid.callerProgramId = pubkeyToBytes pid)
    (hPriv : sMid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSp : 376 ≤ sMid.stackSp.toNat ∧ sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hXfer : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4)
      (b.slotPtr 5) (b.slotPtr 2) amount dec sMid = .ok () post)
    (hd : Dex.read sMid (b.dataPtr 0) = du (Dex.read b.sPre (b.dataPtr 0)))
    (ha : codec.read sMid (b.dataPtr 1) = au (codec.read b.sPre (b.dataPtr 1)))
    (hCon : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0)))) :
    FrameSlots b 3 5 b.sPre post ∧
    (b.key 6 = splTokenProgId → (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
    VaultResult codec b 3 5 4 amount du au hCpi post ∧
    (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [3, 5] x → post.mem x = sMid.mem x) := by
  rcases auth.tokenProgram with hTok | hTok22
  · have eff := transfer_effect_user_post b nd hTok hPol fw (by decide) (by decide) hCpiS hCaller hPriv hSp hXfer
    have postD := xfer_keeps_state (svm_codec Dex) nd eff d (by decide) (by decide)
    have postA := xfer_keeps_state codec nd eff a (by decide) (by decide)
    have frameAll := withdraw_frame b eff fw (by decide)
    exact ⟨frameGen_to_slots b nd frameAll, fun _ => eff.auth,
      finalizeGen codec b nd d a funds hTok eff (by decide) (by decide) frameAll
        (fun _ _ => rfl) (fun _ _ => rfl) (postD.trans hd) (postA.trans ha) hCon,
      eff_frame_slots nd eff⟩
  · obtain ⟨frSlots, hFr, hRes⟩ := deposit_tok22_postWrite ⟨nd, funds.existing, d, a, hTok22, hNe22⟩ hPol
      fw hCpiS hCaller hSp.1 hSp.2 hXfer hd ha hCon
    exact ⟨frSlots, fun hSpl => absurd (hSpl.symm.trans hTok22) (by decide), hRes, hFr⟩

private theorem writeWords_deposit_eq (p1 p0 o1 o2 o3 v1 v2 v3 : UInt64) (s : SvmState) :
    Contract.writeWords p0 (Contract.writeWords p1 s [(o1, v1)]) [(o2, v2), (o3, v3)] =
      ((s.writeU64 (p1 + o1) v1).writeU64 (p0 + o2) v2).writeU64 (p0 + o3) v3 := rfl

private theorem storeU64_write_eq (p off v : UInt64) (s : SvmState) :
    storeU64 p off v s = .ok () (s.writeU64 (p + off) v) := rfl

theorem peel_depositHandler {ctx : SvmState} {post : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (stateSize : UInt64) (stateMagic : UInt32) (stateDexOff stateBucketOff dexBucketOff : UInt64)
    (isMarket : Bool) (hSz4 : 4 ≤ stateSize.toNat)
    (hDexFit : stateDexOff.toNat + 32 ≤ stateSize.toNat)
    (hStFit : stateBucketOff.toNat + 8 ≤ stateSize.toNat)
    (hDexBFit : dexBucketOff.toNat + 8 ≤ Dex.size.toNat)
    (hStatFit : isMarket = true → Market.statusOff.toNat + 1 ≤ stateSize.toNat)
    (hRun : runVault7 (depositHandler stateSize stateMagic stateDexOff stateBucketOff dexBucketOff isMarket)
      ACC_MEM_LO (withFrame ctx (serializeTxWithCpi c metas signers ix pid hCpi)) = .ok () post) :
    ∃ (b : Slots c metas signers ix pid) (s0 s1 s2 sMid : SvmState),
      (∀ i, b.nonDup i = true) ∧
      9 ≤ ix.size ∧
      StateSlot b 0 Dex.size ∧
      ((b.acct 0).data.size = Dex.size.toNat ∧ (b.acct 0).owner = pid ∧
        byteArrayReadU32 (b.acct 0).data 0 = MAGIC_DEX) ∧
      StateSlot b 1 stateSize ∧
      ((b.acct 1).data.size = stateSize.toNat ∧ (b.acct 1).owner = pid ∧
        byteArrayReadU32 (b.acct 1).data 0 = stateMagic) ∧
      Authorization b vaultSlots ∧
      byteArrayReadPubkey (b.acct 1).data stateDexOff.toNat = b.key 0 ∧
      (isMarket = true →
        byteArrayRead (b.acct 1).data Market.statusOff.toNat = STATUS_ACTIVE ∨
        byteArrayRead (b.acct 1).data Market.statusOff.toNat = STATUS_WINDDOWN) ∧
      let amt := byteArrayReadU64 ix 1
      let st0 := byteArrayReadU64 (b.acct 1).data stateBucketOff.toNat
      let dex0 := byteArrayReadU64 (b.acct 0).data dexBucketOff.toNat
      let vb0 := byteArrayReadU64 (b.acct 0).data Dex.vaultBalanceOff.toNat
      let dec := byteArrayRead (b.acct 0).data Dex.decimalsOff.toNat
      0 < amt ∧ st0.toNat + amt.toNat < 2 ^ 64 ∧ dex0.toNat + amt.toNat < 2 ^ 64 ∧
      vb0.toNat + amt.toNat < 2 ^ 64 ∧
      s0 = withFrame ctx (b.sPreCpi hCpi) ∧
      storeU64 (b.dataPtr 1) stateBucketOff (st0 + amt) s0 = .ok () s1 ∧
      storeU64 (b.dataPtr 0) dexBucketOff (dex0 + amt) s1 = .ok () s2 ∧
      storeU64 (b.dataPtr 0) Dex.vaultBalanceOff (vb0 + amt) s2 = .ok () sMid ∧
      sMid.cpiHandler = hCpi ∧ sMid.callerProgramId = pubkeyToBytes pid ∧
      sMid.callerSlotPrivileges = b.sPre.callerSlotPrivileges ∧
      376 ≤ sMid.stackSp.toNat ∧ sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 2)
        amt dec sMid = .ok () post := by
  simp only [runVault7, VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at hRun
  obtain ⟨b, nd, hRun⟩ := peel_vault_prefix hB hRun
  dsimp only at hRun
  let bFull := bundleFull b
  let idx := vaultIndex b.hLen
  let x := Query.inputs c metas signers ix pid idx
  let cur : Query.Cursor VaultSlot := Query.slotCursor bFull idx
  have hRunCur : (depositHandler stateSize stateMagic stateDexOff stateBucketOff dexBucketOff isMarket).run
      (pure 0) cur (withFrame ctx (b.sPreCpi hCpi)) = .ok () post := by
    rw [← hRun]
    congr 2
    dsimp only [cur, Query.slotCursor, bFull, bundleFull, idx, vaultIndex, vaultSlotFin]
    congr 1
    funext i
    cases i
    all_goals rfl
  have hIxFit : ix.size < 2 ^ 64 := by
    have := b.hB.2.2
    omega
  have hPacket : cur.ix.len.toNat = x.ix.size := by
    change (UInt64.ofNat ix.size).toNat = ix.size
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxFit]
  have hReads : 9 ≤ x.ix.size → Query.Decodes 9 x cur (withFrame ctx (b.sPreCpi hCpi)) := fun h9 =>
    Query.decodeSlots bFull idx (bundleFull_nd b nd) (fun _ _ => rfl) h9
  have hBound := depositHandler_bounded stateSize stateMagic stateDexOff stateBucketOff dexBucketOff
    isMarket hSz4 hDexFit hStFit hDexBFit hStatFit
  have hPerf := (depositHandler stateSize stateMagic stateDexOff stateBucketOff dexBucketOff isMarket).performs
    hBound hPacket hReads (rfl : (pure (0 : UInt64) : SolanaM UInt64) (withFrame ctx (b.sPreCpi hCpi)) =
      .ok 0 (withFrame ctx (b.sPreCpi hCpi)))
  cases hEv : (depositHandler stateSize stateMagic stateDexOff stateBucketOff dexBucketOff isMarket).eval x 0 with
  | error e =>
    rw [hEv] at hPerf
    obtain ⟨_, hErr⟩ := hPerf
    rw [hRunCur] at hErr
    cases hErr
  | ok tup =>
    obtain ⟨r, res, fs₁, fs₂⟩ := tup
    rw [hEv] at hPerf
    rw [hRunCur] at hPerf
    have hAfter := VerifiedHandler.wordStores_ok_tail (VerifiedHandler.wordStores_ok_tail hPerf.symm)
    obtain ⟨hIx, hSg, hW0, hW1, _, hO0, hSz0, hM0, hO1, hSz1, hM1, _, hDex,
      hTok, hMint, hVault, hMO, hVO, hNe35, hSt, rfl, hPos, hF1, hF2, hF3, rfl, rfl, rfl⟩ :=
      (depositHandler_eval_ok_iff stateSize stateMagic stateDexOff stateBucketOff dexBucketOff isMarket
        x 0 r res fs₁ fs₂).mp hEv
    have hSz0Nat : (b.acct 0).data.size = Dex.size.toNat := by
      have hBnd := b.hB.2.1 (metas[0]'(Nat.lt_of_lt_of_le (by decide) b.hLen)) (List.getElem_mem _)
      have hFit : (b.acct 0).data.size < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hBnd
      have hEq := congrArg UInt64.toNat hSz0
      change (UInt64.ofNat (b.acct 0).data.size).toNat = Dex.size.toNat at hEq
      rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFit] at hEq
    have hSz1Nat : (b.acct 1).data.size = stateSize.toNat := by
      have hBnd := b.hB.2.1 (metas[1]'(Nat.lt_of_lt_of_le (by decide) b.hLen)) (List.getElem_mem _)
      have hFit : (b.acct 1).data.size < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hBnd
      have hEq := congrArg UInt64.toNat hSz1
      change (UInt64.ofNat (b.acct 1).data.size).toNat = stateSize.toNat at hEq
      rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFit] at hEq
    have hPresent0 : c.accts (b.key 0) = some (b.acct 0) :=
      present_of_data_size_pos (by
        change 0 < (b.acct 0).data.size
        rw [hSz0Nat]
        decide)
    have hPresent1 : c.accts (b.key 1) = some (b.acct 1) := by
      apply present_of_data_size_pos
      change 0 < (b.acct 1).data.size
      rw [hSz1Nat]
      omega
    have hSpan0 : SpanValid (b.dataPtr 0) Dex.size :=
      FrameAuto.slot_spanValid (b := b) (i := 0) (p := b.dataPtr 0) (w := Dex.size)
        (FrameAuto.slot_data_span (b := b) (i := 0) (w := Dex.size) (nd 0)
          (Nat.le_trans (Nat.le_of_eq hSz0Nat.symm) (Nat.le_add_right _ _))) (nd 0)
    have hSpan1 : SpanValid (b.dataPtr 1) stateSize :=
      FrameAuto.slot_spanValid (b := b) (i := 1) (p := b.dataPtr 1) (w := stateSize)
        (FrameAuto.slot_data_span (b := b) (i := 1) (w := stateSize) (nd 1)
          (Nat.le_trans (Nat.le_of_eq hSz1Nat.symm) (Nat.le_add_right _ _))) (nd 1)
    have dSlot : StateSlot b 0 Dex.size := ⟨hPresent0, Nat.le_of_eq hSz0Nat.symm, hSpan0, hW0⟩
    have aSlot : StateSlot b 1 stateSize := ⟨hPresent1, Nat.le_of_eq hSz1Nat.symm, hSpan1, hW1⟩
    have hRdD : Dex.readBytes (b.acct 0).data = Dex.read b.sPre (b.dataPtr 0) :=
      Dex.readBytes_eq_read_pre b (nd 0) dSlot.fits
    have hSgMem : b.key 2 ∈ signers := by
      change decide (b.key 2 ∈ signers) = true at hSg
      exact of_decide_eq_true hSg
    have hAuth : Authorization b vaultSlots :=
      ⟨hSgMem, hTok,
        (by
          have h1 : (Dex.readBytes (b.acct 0).data).quoteMint = b.key 4 := hMint
          exact (congrArg Dex.quoteMint hRdD ▸ h1).symm),
        (by
          have h1 : (Dex.readBytes (b.acct 0).data).vaultPda = b.key 5 := hVault
          exact (congrArg Dex.vaultPda hRdD ▸ h1).symm),
        hMO, hVO, hNe35⟩
    rw [writeWords_deposit_eq] at hAfter
    refine ⟨b, withFrame ctx (b.sPreCpi hCpi), _, _, _, nd, hIx, dSlot, ⟨hSz0Nat, hO0, hM0⟩,
      aSlot, ⟨hSz1Nat, hO1, hM1⟩, hAuth, hDex, hSt, hPos, hF1, hF2, hF3, rfl,
      storeU64_write_eq _ _ _ _, storeU64_write_eq _ _ _ _, storeU64_write_eq _ _ _ _,
      rfl, rfl, rfl, show 376 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _, hAfter⟩

theorem payoutHandler_bounded (authOff stateBucketOff dexBucketOff : UInt64) (allowZeroAll : Bool)
    (hAuthFit : authOff.toNat + 32 ≤ Market.size.toNat)
    (hStFit : stateBucketOff.toNat + 8 ≤ Market.size.toNat)
    (hDexBFit : dexBucketOff.toNat + 8 ≤ Dex.size.toNat) :
    (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).Bounded := by
  intro x _
  unfold payoutHandler
  dsimp only
  simp only [Query.bounded_bind, Query.signer, Query.writable, Query.check, Query.same, Query.arg,
    Query.word, Query.byte, Query.pure, Pure.pure, readKey, Query.Key.fits, Query.Fits,
    Except.ok.injEq, forall_eq', true_and, forall_const, implies_true]
  intro _ _ _ _ _ _ _ _ _ _
  refine ⟨checkOwnedMagicQuery_bounded .dex Dex.size MAGIC_DEX (by decide) x, fun _ hDex =>
    ⟨checkOwnedMagicQuery_bounded .state Market.size MAGIC_MARKET (by decide) x, fun _ hSt => ?_⟩⟩
  have hDexSz : UInt64.ofNat (x.acct .dex).data.size = Dex.size :=
    ((checkOwnedMagicQuery_eval_ok_iff .dex Dex.size MAGIC_DEX x).mp hDex).2.1
  have hStSz : UInt64.ofNat (x.acct .state).data.size = Market.size :=
    ((checkOwnedMagicQuery_eval_ok_iff .state Market.size MAGIC_MARKET x).mp hSt).2.1
  refine ⟨⟨?_, trivial⟩, fun _ _ _ _ => ⟨⟨?_, trivial⟩, fun _ _ =>
    ⟨checkDexVaultAndMintQuery_bounded x hDexSz, fun _ _ _ _ =>
      ⟨?_, fun _ _ _ _ => ⟨?_, ?_, ?_, ?_, trivial⟩⟩⟩⟩⟩
  · change Market.dexOff.toNat + 32 ≤ (UInt64.ofNat (x.acct .state).data.size).toNat
    rw [hStSz]
    decide
  · change authOff.toNat + 32 ≤ (UInt64.ofNat (x.acct .state).data.size).toNat
    rw [hStSz]
    exact hAuthFit
  · change stateBucketOff.toNat + 8 ≤ (UInt64.ofNat (x.acct .state).data.size).toNat
    rw [hStSz]
    exact hStFit
  · change dexBucketOff.toNat + 8 ≤ (UInt64.ofNat (x.acct .dex).data.size).toNat
    rw [hDexSz]
    exact hDexBFit
  · change Dex.vaultBalanceOff.toNat + 8 ≤ (UInt64.ofNat (x.acct .dex).data.size).toNat
    rw [hDexSz]
    decide
  · change Dex.decimalsOff.toNat + 1 ≤ (UInt64.ofNat (x.acct .dex).data.size).toNat
    rw [hDexSz]
    decide
  · change Dex.vaultBumpOff.toNat + 1 ≤ (UInt64.ofNat (x.acct .dex).data.size).toNat
    rw [hDexSz]
    decide

theorem payoutHandler_eval_ok_iff (authOff stateBucketOff dexBucketOff : UInt64) (allowZeroAll : Bool)
    (x : Query.Inputs VaultSlot) (slot : UInt64)
    (r : PayoutRead) (res : UInt64 × UInt64 × UInt64) (fs₁ fs₂ : Contract.Words) :
    (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).eval x slot =
      .ok (r, res, fs₁, fs₂) ↔
      let reqAmt := byteArrayReadU64 x.ix 1
      let avail := byteArrayReadU64 (x.acct .state).data stateBucketOff.toNat
      let amt := if allowZeroAll && reqAmt == 0 then avail else reqAmt
      9 ≤ x.ix.size ∧
      x.signer .auth = true ∧ x.writable .dex = true ∧ x.writable .state = true ∧
      x.writable .tok = true ∧ x.writable .vault = true ∧
      (x.acct .dex).owner = x.pid ∧ UInt64.ofNat (x.acct .dex).data.size = Dex.size ∧
      byteArrayReadU32 (x.acct .dex).data 0 = MAGIC_DEX ∧
      (x.acct .state).owner = x.pid ∧ UInt64.ofNat (x.acct .state).data.size = Market.size ∧
      byteArrayReadU32 (x.acct .state).data 0 = MAGIC_MARKET ∧
      byteArrayReadPubkey (x.acct .state).data Market.dexOff.toNat = x.key .dex ∧
      x.key .auth ≠ Pubkey.zero ∧
      byteArrayReadPubkey (x.acct .state).data authOff.toNat = x.key .auth ∧
      (x.key .tokProg = splTokenProgId ∨ x.key .tokProg = splToken2022ProgId) ∧
      byteArrayReadPubkey (x.acct .dex).data Dex.quoteMintOff.toNat = x.key .mint ∧
      byteArrayReadPubkey (x.acct .dex).data Dex.vaultPdaOff.toNat = x.key .vault ∧
      (x.acct .mint).owner = x.key .tokProg ∧ (x.acct .vault).owner = x.key .tokProg ∧
      x.key .tok ≠ x.key .vault ∧
      0 < amt ∧ amt ≤ avail ∧
      r = ⟨ amt, avail
          , byteArrayReadU64 (x.acct .dex).data dexBucketOff.toNat
          , byteArrayReadU64 (x.acct .dex).data Dex.vaultBalanceOff.toNat
          , byteArrayRead (x.acct .dex).data Dex.decimalsOff.toNat
          , byteArrayRead (x.acct .dex).data Dex.vaultBumpOff.toNat ⟩ ∧
      r.amt.toNat ≤ r.dexBucket.toNat ∧
      r.amt.toNat ≤ r.vaultBal.toNat ∧
      res = (r.avail - r.amt, r.dexBucket - r.amt, r.vaultBal - r.amt) ∧
      fs₁ = [(stateBucketOff, res.1)] ∧
      fs₂ = [(dexBucketOff, res.2.1), (Dex.vaultBalanceOff, res.2.2)] := by
  rw [Query.CpiUpdate2.eval_ok]
  unfold payoutHandler
  dsimp only
  svm_query_ok [readKey, checkOwnedMagicQuery_eval_ok_iff, checkDexVaultAndMintQuery_eval_ok_iff]
  constructor
  · rintro ⟨hIx, ⟨hSg, hW0, hW1, hWt, hWv, ⟨hO0, hSz0, hM0⟩, ⟨hO1, hSz1, hM1⟩, hDex,
      hNz, hAuth, ⟨hTok, hMint, hVault, hMO, hVO⟩, hNe, hPos, hLe, hr⟩,
      ⟨s1, ⟨_, hs1⟩, s2, ⟨hLeD, hs2⟩, s3, ⟨hLeV, hs3⟩, hRes⟩, rfl, rfl⟩
    subst hs1 hs2 hs3
    have hNz' : x.key .auth ≠ Pubkey.zero := fun hEq => by
      have hT := (pubkeyEq_iff (x.key .auth) Pubkey.zero).mpr hEq
      simp [hT] at hNz
    exact ⟨hIx, hSg, hW0, hW1, hWt, hWv, hO0, hSz0, hM0, hO1, hSz1, hM1,
      of_decide_eq_true hDex, hNz', of_decide_eq_true hAuth,
      hTok, hMint, hVault, hMO, hVO,
      of_decide_eq_false ((Bool.not_eq_true' _).mp hNe),
      hPos, hLe, hr.symm, hLeD, hLeV, hRes.symm, rfl, rfl⟩
  · rintro ⟨hIx, hSg, hW0, hW1, hWt, hWv, hO0, hSz0, hM0, hO1, hSz1, hM1, hDex,
      hNz, hAuth, hTok, hMint, hVault, hMO, hVO, hNe, hPos, hLe, rfl, hLeD, hLeV, rfl, rfl, rfl⟩
    have hNzB : (!DslArith.pubkeyEq4 (x.key .auth) Pubkey.zero) = true := by
      rw [Bool.not_eq_true']
      cases hEq : DslArith.pubkeyEq4 (x.key .auth) Pubkey.zero
      · rfl
      · exact absurd ((pubkeyEq_iff _ _).mp hEq) hNz
    refine ⟨hIx, ⟨hSg, hW0, hW1, hWt, hWv, ⟨hO0, hSz0, hM0⟩, ⟨hO1, hSz1, hM1⟩,
      decide_eq_true hDex, hNzB, decide_eq_true hAuth, ⟨hTok, hMint, hVault, hMO, hVO⟩,
      (Bool.not_eq_true' _).mpr (decide_eq_false hNe), hPos, hLe, rfl⟩,
      ⟨_, ⟨UInt64.le_iff_toNat_le.mp hLe, rfl⟩, _, ⟨hLeD, rfl⟩, _, ⟨hLeV, rfl⟩, rfl⟩, rfl, rfl⟩

theorem peel_payoutHandler {ctx : SvmState} {post : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (authOff stateBucketOff dexBucketOff : UInt64) (allowZeroAll isReward : Bool)
    (hAuthFit : authOff.toNat + 32 ≤ Market.size.toNat)
    (hStFit : stateBucketOff.toNat + 8 ≤ Market.size.toNat)
    (hDexBFit : dexBucketOff.toNat + 8 ≤ Dex.size.toNat)
    (hRun : (if isReward then runReward7 else runVault7)
      (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll)
      ACC_MEM_LO (withFrame ctx (serializeTxWithCpi c metas signers ix pid hCpi)) = .ok () post) :
    let sl := if isReward then rewardSlots else vaultSlots
    ∃ (b : Slots c metas signers ix pid) (s0 s1 s2 sMid : SvmState),
      (∀ i, b.nonDup i = true) ∧
      9 ≤ ix.size ∧
      StateSlot b 0 Dex.size ∧
      ((b.acct 0).data.size = Dex.size.toNat ∧ (b.acct 0).owner = pid ∧
        byteArrayReadU32 (b.acct 0).data 0 = MAGIC_DEX) ∧
      StateSlot b 1 Market.size ∧
      ((b.acct 1).data.size = Market.size.toNat ∧ (b.acct 1).owner = pid ∧
        byteArrayReadU32 (b.acct 1).data 0 = MAGIC_MARKET) ∧
      Authorization b sl ∧
      byteArrayReadPubkey (b.acct 1).data Market.dexOff.toNat = b.key 0 ∧
      byteArrayReadPubkey (b.acct 1).data authOff.toNat ≠ Pubkey.zero ∧
      byteArrayReadPubkey (b.acct 1).data authOff.toNat = b.key 2 ∧
      let reqAmt := byteArrayReadU64 ix 1
      let avail := byteArrayReadU64 (b.acct 1).data stateBucketOff.toNat
      let amt := if allowZeroAll && reqAmt == 0 then avail else reqAmt
      let dex0 := byteArrayReadU64 (b.acct 0).data dexBucketOff.toNat
      let vb0 := byteArrayReadU64 (b.acct 0).data Dex.vaultBalanceOff.toNat
      let dec := byteArrayRead (b.acct 0).data Dex.decimalsOff.toNat
      let bump := byteArrayRead (b.acct 0).data Dex.vaultBumpOff.toNat
      0 < amt ∧ amt ≤ avail ∧ amt.toNat ≤ dex0.toNat ∧ amt.toNat ≤ vb0.toNat ∧
      s0 = withFrame ctx (b.sPreCpi hCpi) ∧
      storeU64 (b.dataPtr 1) stateBucketOff (avail - amt) s0 = .ok () s1 ∧
      storeU64 (b.dataPtr 0) dexBucketOff (dex0 - amt) s1 = .ok () s2 ∧
      storeU64 (b.dataPtr 0) Dex.vaultBalanceOff (vb0 - amt) s2 = .ok () sMid ∧
      sMid.cpiHandler = hCpi ∧ sMid.callerProgramId = pubkeyToBytes pid ∧
      sMid.callerSlotPrivileges = b.sPre.callerSlotPrivileges ∧
      sMid.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens ∧
      449 ≤ sMid.stackSp.toNat ∧ sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr sl.vault) (b.slotPtr sl.mint)
        (b.slotPtr sl.counterparty) (b.slotPtr sl.vault) amt dec TAG_DEX_VAULT
        (AccountView.keyPtr (b.slotPtr 0)) bump sMid = .ok () post := by
  have hUnpack : ∃ (b : Slots c metas signers ix pid), (∀ i, b.nonDup i = true) ∧
      let idx := if isReward then rewardIndex b.hLen else vaultIndex b.hLen
      (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).run (pure 0)
        (Query.slotCursor (bundleFull b) idx) (withFrame ctx (b.sPreCpi hCpi)) = .ok () post := by
    cases isReward
    · simp only [Bool.false_eq_true, ↓reduceIte, runVault7, VaultTransferAccs.unpack, unpack7,
        bind_assoc, pure_bind] at hRun ⊢
      obtain ⟨b, nd, hRun⟩ := peel_vault_prefix hB hRun
      refine ⟨b, nd, ?_⟩
      rw [← hRun]
      congr 2
      dsimp only [Query.slotCursor, bundleFull, vaultIndex, vaultSlotFin]
      congr 1
      funext i
      cases i
      all_goals rfl
    · simp only [↓reduceIte, runReward7, RewardTransferAccs.unpack, unpack7,
        bind_assoc, pure_bind] at hRun ⊢
      obtain ⟨b, nd, hRun⟩ := peel_vault_prefix hB hRun
      refine ⟨b, nd, ?_⟩
      rw [← hRun]
      congr 2
      dsimp only [Query.slotCursor, bundleFull, rewardIndex, rewardSlotFin]
      congr 1
      funext i
      cases i
      all_goals rfl
  obtain ⟨b, nd, hRunCur⟩ := hUnpack
  let bFull := bundleFull b
  let idx := if isReward then rewardIndex b.hLen else vaultIndex b.hLen
  let x := Query.inputs c metas signers ix pid idx
  let cur : Query.Cursor VaultSlot := Query.slotCursor bFull idx
  have hIxFit : ix.size < 2 ^ 64 := by
    have := b.hB.2.2
    omega
  have hPacket : cur.ix.len.toNat = x.ix.size := by
    change (UInt64.ofNat ix.size).toNat = ix.size
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxFit]
  have hNdFull : ∀ s : VaultSlot, bFull.nonDup (idx s) = true := fun s => by
    cases isReward
    · exact bundleFull_nd b nd s
    · have h := b.hNonDup (rewardSlotFin s) (nd (rewardSlotFin s))
      simpa [bFull, bundleFull, idx, rewardIndex] using h
  have hReads : 9 ≤ x.ix.size → Query.Decodes 9 x cur (withFrame ctx (b.sPreCpi hCpi)) := fun h9 =>
    Query.decodeSlots bFull idx hNdFull (fun _ _ => rfl) h9
  have hBound := payoutHandler_bounded authOff stateBucketOff dexBucketOff allowZeroAll
    hAuthFit hStFit hDexBFit
  have hPerf := (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).performs
    hBound hPacket hReads (rfl : (pure (0 : UInt64) : SolanaM UInt64) (withFrame ctx (b.sPreCpi hCpi)) =
      .ok 0 (withFrame ctx (b.sPreCpi hCpi)))
  cases hEv : (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).eval x 0 with
  | error e =>
    rw [hEv] at hPerf
    obtain ⟨_, hErr⟩ := hPerf
    rw [hRunCur] at hErr
    cases hErr
  | ok tup =>
    obtain ⟨r, res, fs₁, fs₂⟩ := tup
    rw [hEv] at hPerf
    rw [hRunCur] at hPerf
    have hAfter := VerifiedHandler.wordStores_ok_tail (VerifiedHandler.wordStores_ok_tail hPerf.symm)
    obtain ⟨hIx, hSg, hW0, hW1, _, _, hO0, hSz0, hM0, hO1, hSz1, hM1, hDex,
      hNz, hAuth, hTok, hMint, hVault, hMO, hVO, hNe, hPos, hLe, rfl, hLeD, hLeV, rfl, rfl, rfl⟩ :=
      (payoutHandler_eval_ok_iff authOff stateBucketOff dexBucketOff allowZeroAll x 0 r res fs₁ fs₂).mp hEv
    have hK0 : x.key .dex = b.key 0 := by
      cases isReward
      · rfl
      · rfl
    have hK1 : x.key .state = b.key 1 := by
      cases isReward
      · rfl
      · rfl
    have hK2 : x.key .auth = b.key 2 := by
      cases isReward
      · rfl
      · rfl
    have hA0 : x.acct .dex = b.acct 0 := by
      cases isReward
      · rfl
      · rfl
    have hA1 : x.acct .state = b.acct 1 := by
      cases isReward
      · rfl
      · rfl
    simp only [hA0, hA1, hK0, hK2] at hO0 hSz0 hM0 hO1 hSz1 hM1 hDex hNz hAuth hMint hVault hPos hLe hLeD hLeV
    have hSz0Nat : (b.acct 0).data.size = Dex.size.toNat := by
      have hBnd := b.hB.2.1 (metas[0]'(Nat.lt_of_lt_of_le (by decide) b.hLen)) (List.getElem_mem _)
      have hFit : (b.acct 0).data.size < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hBnd
      have hEq := congrArg UInt64.toNat hSz0
      change (UInt64.ofNat (b.acct 0).data.size).toNat = Dex.size.toNat at hEq
      rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFit] at hEq
    have hSz1Nat : (b.acct 1).data.size = Market.size.toNat := by
      have hBnd := b.hB.2.1 (metas[1]'(Nat.lt_of_lt_of_le (by decide) b.hLen)) (List.getElem_mem _)
      have hFit : (b.acct 1).data.size < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hBnd
      have hEq := congrArg UInt64.toNat hSz1
      change (UInt64.ofNat (b.acct 1).data.size).toNat = Market.size.toNat at hEq
      rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFit] at hEq
    have hPresent0 : c.accts (b.key 0) = some (b.acct 0) :=
      present_of_data_size_pos (by
        change 0 < (b.acct 0).data.size
        rw [hSz0Nat]
        decide)
    have hPresent1 : c.accts (b.key 1) = some (b.acct 1) :=
      present_of_data_size_pos (by
        change 0 < (b.acct 1).data.size
        rw [hSz1Nat]
        decide)
    have hSpan0 : SpanValid (b.dataPtr 0) Dex.size :=
      FrameAuto.slot_spanValid (b := b) (i := 0) (p := b.dataPtr 0) (w := Dex.size)
        (FrameAuto.slot_data_span (b := b) (i := 0) (w := Dex.size) (nd 0)
          (Nat.le_trans (Nat.le_of_eq hSz0Nat.symm) (Nat.le_add_right _ _))) (nd 0)
    have hSpan1 : SpanValid (b.dataPtr 1) Market.size :=
      FrameAuto.slot_spanValid (b := b) (i := 1) (p := b.dataPtr 1) (w := Market.size)
        (FrameAuto.slot_data_span (b := b) (i := 1) (w := Market.size) (nd 1)
          (Nat.le_trans (Nat.le_of_eq hSz1Nat.symm) (Nat.le_add_right _ _))) (nd 1)
    have hW0' : metaIsWritable metas (b.key 0) = true := by
      cases isReward
      · exact hW0
      · exact hW0
    have hW1' : metaIsWritable metas (b.key 1) = true := by
      cases isReward
      · exact hW1
      · exact hW1
    have dSlot : StateSlot b 0 Dex.size := ⟨hPresent0, Nat.le_of_eq hSz0Nat.symm, hSpan0, hW0'⟩
    have aSlot : StateSlot b 1 Market.size := ⟨hPresent1, Nat.le_of_eq hSz1Nat.symm, hSpan1, hW1'⟩
    have hRdD : Dex.readBytes (b.acct 0).data = Dex.read b.sPre (b.dataPtr 0) :=
      Dex.readBytes_eq_read_pre b (nd 0) dSlot.fits
    have hSgMem : b.key 2 ∈ signers := by
      have hSg' : decide (b.key 2 ∈ signers) = true := by
        cases isReward
        · exact hSg
        · exact hSg
      exact of_decide_eq_true hSg'
    have hAuthRec : Authorization b (if isReward then rewardSlots else vaultSlots) := by
      cases isReward
      · exact ⟨hSgMem, hTok,
          (by
            have h1 : (Dex.readBytes (b.acct 0).data).quoteMint = b.key 4 := hMint
            exact (congrArg Dex.quoteMint hRdD ▸ h1).symm),
          (by
            have h1 : (Dex.readBytes (b.acct 0).data).vaultPda = b.key 5 := hVault
            exact (congrArg Dex.vaultPda hRdD ▸ h1).symm), hMO, hVO, hNe⟩
      · exact ⟨hSgMem, hTok,
          (by
            have h1 : (Dex.readBytes (b.acct 0).data).quoteMint = b.key 3 := hMint
            exact (congrArg Dex.quoteMint hRdD ▸ h1).symm),
          (by
            have h1 : (Dex.readBytes (b.acct 0).data).vaultPda = b.key 4 := hVault
            exact (congrArg Dex.vaultPda hRdD ▸ h1).symm), hMO, hVO, hNe⟩
    have hNz' : byteArrayReadPubkey (b.acct 1).data authOff.toNat ≠ Pubkey.zero := hAuth.symm ▸ hNz
    have hXfer : CPI.tokenTransferCheckedSigned (b.slotPtr 6)
        (b.slotPtr (if isReward then rewardSlots else vaultSlots).vault)
        (b.slotPtr (if isReward then rewardSlots else vaultSlots).mint)
        (b.slotPtr (if isReward then rewardSlots else vaultSlots).counterparty)
        (b.slotPtr (if isReward then rewardSlots else vaultSlots).vault)
        (if allowZeroAll && byteArrayReadU64 ix 1 == 0 then
          byteArrayReadU64 (b.acct 1).data stateBucketOff.toNat else byteArrayReadU64 ix 1)
        (byteArrayRead (b.acct 0).data Dex.decimalsOff.toNat) TAG_DEX_VAULT
        (AccountView.keyPtr (b.slotPtr 0))
        (byteArrayRead (b.acct 0).data Dex.vaultBumpOff.toNat)
        ((((withFrame ctx (b.sPreCpi hCpi)).writeU64 (b.dataPtr 1 + stateBucketOff)
          (byteArrayReadU64 (b.acct 1).data stateBucketOff.toNat -
            (if allowZeroAll && byteArrayReadU64 ix 1 == 0 then
              byteArrayReadU64 (b.acct 1).data stateBucketOff.toNat else byteArrayReadU64 ix 1))).writeU64
          (b.dataPtr 0 + dexBucketOff)
          (byteArrayReadU64 (b.acct 0).data dexBucketOff.toNat -
            (if allowZeroAll && byteArrayReadU64 ix 1 == 0 then
              byteArrayReadU64 (b.acct 1).data stateBucketOff.toNat else byteArrayReadU64 ix 1))).writeU64
          (b.dataPtr 0 + Dex.vaultBalanceOff)
          (byteArrayReadU64 (b.acct 0).data Dex.vaultBalanceOff.toNat -
            (if allowZeroAll && byteArrayReadU64 ix 1 == 0 then
              byteArrayReadU64 (b.acct 1).data stateBucketOff.toNat else byteArrayReadU64 ix 1))) =
        .ok () post := by
      cases isReward
      · dsimp only [Bool.false_eq_true, ↓reduceIte, payoutHandler, splAfter, payoutSplCall,
          cur, Query.slotCursor, bFull, bundleFull, idx, vaultIndex, vaultSlotFin, x, Query.inputs] at hAfter
        rw [writeWords_deposit_eq] at hAfter
        exact hAfter
      · dsimp only [↓reduceIte, payoutHandler, splAfter, payoutSplCall,
          cur, Query.slotCursor, bFull, bundleFull, idx, rewardIndex, rewardSlotFin, x, Query.inputs] at hAfter
        rw [writeWords_deposit_eq] at hAfter
        exact hAfter
    refine ⟨b, withFrame ctx (b.sPreCpi hCpi), _, _, _, nd, hIx, dSlot, ⟨hSz0Nat, hO0, hM0⟩,
      aSlot, ⟨hSz1Nat, hO1, hM1⟩, hAuthRec, hDex, hNz', hAuth, hPos, hLe, hLeD, hLeV, rfl,
      storeU64_write_eq _ _ _ _, storeU64_write_eq _ _ _ _, storeU64_write_eq _ _ _ _,
      rfl, rfl, rfl, rfl, show 449 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _, hXfer⟩

theorem deposit_unified {fr : SvmState} {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    {t post : SvmState} {amount : UInt64} {du : Dex → Dex} {au : α → α}
    (funds : ExitViewAuto.TransferFunds c metas)
    (auth : Authorization b vaultSlots) (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    (hXfer : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4)
      (b.slotPtr 5) (b.slotPtr 2) amount (Dex.read (withFrame fr (b.sPreCpi hCpi)) (b.dataPtr 0)).decimals
      (withFrame fr (b.sPreCpi hCpi)) = .ok () t)
    {dirty : List (Fin 7)} (tail : MemStackOr t post (TxCommitFrame.dirtyData b dirty))
    (sub : ∀ n ∈ dirty, n ∈ [0, 1])
    (hd : Dex.read post (b.dataPtr 0) = du (Dex.read t (b.dataPtr 0)))
    (ha : codec.read post (b.dataPtr 1) = au (codec.read t (b.dataPtr 1)))
    (hCon : Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) →
      Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0)))) :
    FrameSlots b 3 5 b.sPre post ∧
    (b.key 6 = splTokenProgId → (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
    Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) ∧
    codec.read t (b.dataPtr 1) = codec.read b.sPre (b.dataPtr 1) ∧
    VaultResult codec b 3 5 4 amount du au hCpi post ∧
    ((b.acct 1).data.size = portfolioLayout.totalSize.toNat → ∀ j : Nat, j < 8 →
      Leg.read t (b.dataPtr 1 + 144 + UInt64.ofNat j * 104) =
        Leg.read b.sPre (b.dataPtr 1 + 144 + UInt64.ofNat j * 104)) := by
  rcases auth.tokenProgram with hTok | hTok22
  · have eff := transfer_effect_user b nd hTok hPol hXfer
    obtain ⟨frameAll, sameS, sameD⟩ := deposit_frame b nd eff tail sub
    have preD := xfer_keeps_state (svm_codec Dex) nd eff d (by decide) (by decide)
    have preA := xfer_keeps_state codec nd eff a (by decide) (by decide)
    exact ⟨frameGen_to_slots b nd frameAll, fun _ => eff.auth, preD, preA,
      finalizeGen codec b nd d a funds hTok eff (by decide) (by decide) frameAll sameS sameD
        (hd.trans (congrArg du preD)) (ha.trans (congrArg au preA)) (hCon preD),
      fun hsz => legs_of_slots_transfer nd (Nat.le_of_eq hsz.symm) (eff_frame_slots nd eff)⟩
  · have tk : accKey (withFrame fr (b.sPreCpi hCpi)) (b.slotPtr 6) = splToken2022ProgId := by
      unfold accKey
      rw [frameKey]
      exact (keyAt b 6 (nd 6)).trans hTok22
    obtain ⟨frSlots, hFr, preD, preA, hRes⟩ := deposit_tok22_common (du := du) (au := au)
      (s := withFrame fr (b.sPreCpi hCpi)) ⟨nd, funds.existing, d, a, hTok22, hNe22⟩ hPol rfl rfl rfl rfl
      tk hXfer tail sub hd ha hCon
    exact ⟨frSlots, fun hSpl => absurd (hSpl.symm.trans hTok22) (by decide), preD, preA, hRes,
      fun hsz => legs_of_slots_transfer (s := b.sPre) (t := t) (src := 3) (dst := 5) nd
        (Nat.le_of_eq hsz.symm) hFr (by decide) (by decide)⟩
private theorem legs_of_hdr_write {b : Slots c metas signers ix pid}
    {aFull : StateSlot b 1 portfolioLayout.totalSize} {s t : SvmState} {off : UInt64}
    (hOff : off.toNat + 8 ≤ PortfolioHeader.size.toNat)
    (hw : StructMemWrites (b.dataPtr 1) [⟨off, 8⟩] s t) : SameLegs b s t := fun _ hj =>
  legLens.readElem_eq_of_hdr_structWrites aFull.span hj (fun _ hg => (List.mem_singleton.mp hg) ▸ hOff) hw

open Percolator.Core.Impl (WithdrawSlot WithdrawRead withdrawTransferCall withdrawClock
  withdrawComputeSpec withdrawCompute withdrawCollateralHandler withdrawAction checkTokenProgQuery)

/-- Wire-order index of each `WithdrawSlot` in a transaction with `7 ≤ metas.length`. -/
def withdrawIdx {n : Nat} (h : 7 ≤ n) : WithdrawSlot → Fin n
  | .dex   => ⟨0, by omega⟩
  | .pfl   => ⟨1, by omega⟩
  | .owner => ⟨2, by omega⟩
  | .dest  => ⟨3, by omega⟩
  | .mint  => ⟨4, by omega⟩
  | .vault => ⟨5, by omega⟩
  | .tok   => ⟨6, by omega⟩

open LeanSVM.Verify.Query in
theorem withdrawAction_bounded : withdrawAction.Bounded := by
  intro x _
  have hFits (i : WithdrawSlot) (sz off : UInt64) (w : Nat)
      (hSz : UInt64.ofNat (x.acct i).data.size = sz) (hLe : off.toNat + w ≤ sz.toNat) :
      Fits x i off w := by
    unfold Fits AccountRegion.fits
    rw [hSz]
    exact hLe
  have hSizeEq {i : WithdrawSlot} {sz s : UInt64}
      (h1 : (Query.size (l := 9) i).eval x = .ok s)
      (h2 : (Query.check (l := 9) (s == sz) Err.invalidAccountData).eval x = .ok ()) :
      UInt64.ofNat (x.acct i).data.size = sz := by
    simp only [Query.size, Except.ok.injEq] at h1
    subst h1
    by_cases hEq : (UInt64.ofNat (x.acct i).data.size == sz) = true
    · exact beq_iff_eq.mp hEq
    · simp [Query.check, hEq] at h2
  dsimp only [withdrawAction, withdrawCollateralHandler]
  refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
    ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
    ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
    ⟨⟨trivial, trivial⟩, fun _ _ => ⟨trivial, fun _ _ =>
    ⟨trivial, fun _ hD1 => ⟨trivial, fun _ hD2 => ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hD := hSizeEq hD1 hD2
  refine ⟨hFits .dex Dex.size Dex.magicOff 4 hD (by decide), fun _ _ => ⟨trivial, fun _ _ =>
    ⟨⟨trivial, trivial⟩, fun _ _ => ⟨trivial, fun _ _ =>
    ⟨trivial, fun _ hP1 => ⟨trivial, fun _ hP2 => ?_⟩⟩⟩⟩⟩⟩
  have hP := hSizeEq hP1 hP2
  refine ⟨hFits .pfl PflOff.size PortfolioHeader.magicOff 4 hP (by decide), fun _ _ => ⟨trivial, fun _ _ =>
    ⟨⟨hFits .pfl PflOff.size PortfolioHeader.dexOff 32 hP (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ =>
    ⟨⟨hFits .pfl PflOff.size PortfolioHeader.ownerOff 32 hP (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ =>
    ⟨trivial, fun _ _ =>
    ⟨⟨hFits .dex Dex.size Dex.quoteMintOff 32 hD (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ =>
    ⟨⟨hFits .dex Dex.size Dex.vaultPdaOff 32 hD (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ =>
    ⟨⟨trivial, trivial⟩, fun _ _ => ⟨trivial, fun _ _ =>
    ⟨⟨trivial, trivial⟩, fun _ _ => ⟨trivial, fun _ _ =>
    ⟨⟨trivial, trivial⟩, fun _ _ => ⟨trivial, fun _ _ =>
    ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
    ⟨hFits .pfl PflOff.size PortfolioHeader.capitalOff 8 hP (by decide), fun _ _ =>
    ⟨hFits .pfl PflOff.size PortfolioHeader.totalLockedMmOff 8 hP (by decide), fun _ _ =>
    ⟨hFits .pfl PflOff.size PortfolioHeader.totalImOff 8 hP (by decide), fun _ _ =>
    ⟨hFits .dex Dex.size Dex.totalCapitalOff 8 hD (by decide), fun _ _ =>
    ⟨hFits .dex Dex.size Dex.vaultBalanceOff 8 hD (by decide), fun _ _ =>
    ⟨hFits .dex Dex.size Dex.decimalsOff 1 hD (by decide), fun _ _ =>
    ⟨hFits .dex Dex.size Dex.vaultBumpOff 1 hD (by decide), fun _ _ =>
      trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

open LeanSVM.Verify.Query in
theorem withdrawAction_read_eval_ok_iff (x : Inputs WithdrawSlot) (r : WithdrawRead) :
    withdrawAction.read.eval x = .ok r ↔
      x.signer .owner = true ∧ x.writable .dex = true ∧ x.writable .pfl = true ∧
      (x.acct .dex).owner = x.pid ∧ UInt64.ofNat (x.acct .dex).data.size = Dex.size ∧
      byteArrayReadU32 (x.acct .dex).data 0 = MAGIC_DEX ∧
      (x.acct .pfl).owner = x.pid ∧ UInt64.ofNat (x.acct .pfl).data.size = PflOff.size ∧
      byteArrayReadU32 (x.acct .pfl).data 0 = MAGIC_PORTFOLIO ∧
      byteArrayReadPubkey (x.acct .pfl).data PortfolioHeader.dexOff.toNat = x.key .dex ∧
      byteArrayReadPubkey (x.acct .pfl).data PortfolioHeader.ownerOff.toNat = x.key .owner ∧
      (x.key .tok = splTokenProgId ∨ x.key .tok = splToken2022ProgId) ∧
      byteArrayReadPubkey (x.acct .dex).data Dex.quoteMintOff.toNat = x.key .mint ∧
      byteArrayReadPubkey (x.acct .dex).data Dex.vaultPdaOff.toNat = x.key .vault ∧
      (x.acct .mint).owner = x.key .tok ∧ (x.acct .vault).owner = x.key .tok ∧
      x.key .dest ≠ x.key .vault ∧ 0 < byteArrayReadU64 x.ix 1 ∧
      r = ⟨ byteArrayReadU64 x.ix 1
          , byteArrayReadU64 (x.acct .pfl).data PortfolioHeader.capitalOff.toNat
          , byteArrayReadU64 (x.acct .pfl).data PortfolioHeader.totalLockedMmOff.toNat
          , byteArrayReadU64 (x.acct .pfl).data PortfolioHeader.totalImOff.toNat
          , byteArrayReadU64 (x.acct .dex).data Dex.totalCapitalOff.toNat
          , byteArrayReadU64 (x.acct .dex).data Dex.vaultBalanceOff.toNat
          , byteArrayRead (x.acct .dex).data Dex.decimalsOff.toNat
          , byteArrayRead (x.acct .dex).data Dex.vaultBumpOff.toNat ⟩ := by
  have hTok : (checkTokenProgQuery (l := 9) .tok).eval x = .ok () ↔
      x.key .tok = splTokenProgId ∨ x.key .tok = splToken2022ProgId := by
    simp only [checkTokenProgQuery, Bool.or_eq_true, beq_iff_eq]
    split
    · rename_i h
      exact iff_of_true rfl h
    · rename_i h
      exact iff_of_false (fun hc => by cases hc) h
  dsimp only [withdrawAction, withdrawCollateralHandler]
  svm_query_ok [hTok, Dex.magicOff, PortfolioHeader.magicOff]
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  simp only [h0, h1, gt_iff_lt, Bool.not_eq_true']
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20⟩
    exact ⟨a1, a2, a3, of_decide_eq_true a4, a5, a6, of_decide_eq_true a7, a8, a9,
      of_decide_eq_true a11, of_decide_eq_true a12, a13,
      of_decide_eq_true a14, of_decide_eq_true a15, of_decide_eq_true a16, of_decide_eq_true a17,
      of_decide_eq_false a18, a19, a20.symm⟩
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20⟩
    exact ⟨a1, a2, a3, decide_eq_true a4, a5, a6, decide_eq_true a7, a8, a9,
      decide_eq_true a11, decide_eq_true a12, a13,
      decide_eq_true a14, decide_eq_true a15, decide_eq_true a16, decide_eq_true a17,
      decide_eq_false a18, a19, a20.symm⟩

open LeanSVM.Verify.Query in
theorem withdrawCompute_eval_ok_iff (r : WithdrawRead) (res : UInt64 × UInt64 × UInt64) :
    (withdrawCompute r).eval = .ok res ↔
      r.amount ≤ r.freeCap ∧
      (r.freeCap - r.amount).toNat + r.lockedMm.toNat < 2 ^ 64 ∧
      r.totalIm ≤ (r.freeCap - r.amount) + r.lockedMm ∧
      r.amount ≤ r.totCap ∧ r.amount ≤ r.vaultBal ∧
      res = (r.freeCap - r.amount, r.totCap - r.amount, r.vaultBal - r.amount) := by
  change (withdrawComputeSpec r).eval = .ok res ↔ _
  unfold withdrawComputeSpec
  constructor
  · intro h
    svm_query_ok [Scalar.eval_ok_require] at h
    obtain ⟨hLeCap, remFree, ⟨_, hSubCap⟩, effCap, hAddCap, hMarg, newTc, ⟨hTcLe, hTcEq⟩,
      newVb, ⟨hVbLe, hVbEq⟩, hRes⟩ := h
    simp only [Scalar.add] at hAddCap
    split at hAddCap
    · rename_i hAddFit
      cases hAddCap
      subst hSubCap hTcEq hVbEq
      exact ⟨hLeCap, hAddFit, hMarg, hTcLe, hVbLe, hRes.symm⟩
    · cases hAddCap
  · rintro ⟨hLeCap, hAddFit, hMarg, hTcLe, hVbLe, rfl⟩
    svm_query_ok [Scalar.eval_ok_require]
    refine ⟨hLeCap, _, ⟨hLeCap, rfl⟩, _, ?_, hMarg, _, ⟨hTcLe, rfl⟩, _, ⟨hVbLe, rfl⟩, rfl⟩
    simp [Scalar.add, hAddFit]

private theorem payout_finish {sl : TransferSlots}
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 Market.size)
    (funds : ExitViewAuto.TransferFunds c metas) (auth : Authorization b sl)
    (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    (hNeVC : sl.vault ≠ sl.counterparty)
    (hvN : sl.vault.val ∉ [0, 1]) (hcN : sl.counterparty.val ∉ [0, 1])
    {s1 sMid post : SvmState} {amt : UInt64} {dNew : Dex → Dex} {mNew : Market → Market}
    (signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens sMid)
    (fw : MemStackOr b.sPre sMid (TxCommitFrame.dirtyData b [1, 0]))
    (hMidD : Dex.read s1 (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0))
    (hMidM : Market.read sMid (b.dataPtr 1) = Market.read s1 (b.dataPtr 1))
    (hRdDMid : Dex.read sMid (b.dataPtr 0) = dNew (Dex.read s1 (b.dataPtr 0)))
    (hM1 : Market.read s1 (b.dataPtr 1) = mNew (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)))
    (hDecMid : (Dex.read sMid (b.dataPtr 0)).decimals = (Dex.read b.sPre (b.dataPtr 0)).decimals)
    (hBumpMid : (Dex.read sMid (b.dataPtr 0)).vaultBump = (Dex.read b.sPre (b.dataPtr 0)).vaultBump)
    (hCon : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (dNew (Dex.read b.sPre (b.dataPtr 0))))
    (hXfer : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr sl.vault) (b.slotPtr sl.mint)
      (b.slotPtr sl.counterparty) (b.slotPtr sl.vault) amt (Dex.read b.sPre (b.dataPtr 0)).decimals
      TAG_DEX_VAULT (AccountView.keyPtr (b.slotPtr 0)) (Dex.read b.sPre (b.dataPtr 0)).vaultBump sMid =
      .ok () post) :
    (¬ b.key sl.vault ∈ signers → ∃ bump,
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) =
        pubkeyToBytes (b.key sl.vault)) ∧
    VaultResult (svm_codec Market) b sl.vault sl.counterparty sl.mint amt dNew mNew hCpi post := by
  have hv0 : (0 : Fin 7) ≠ sl.vault := fun h => hvN (by simp [← h])
  have hv1 : (1 : Fin 7) ≠ sl.vault := fun h => hvN (by simp [← h])
  have hc0 : (0 : Fin 7) ≠ sl.counterparty := fun h => hcN (by simp [← h])
  have hc1 : (1 : Fin 7) ≠ sl.counterparty := fun h => hcN (by simp [← h])
  have hvF : sl.vault ∉ ([1, 0] : List (Fin 7)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hv1.symm, hv0.symm⟩
  have hcF : sl.counterparty ∉ ([1, 0] : List (Fin 7)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hc1.symm, hc0.symm⟩
  have hRdMMid : Market.read sMid (b.dataPtr 1) = mNew (Market.read b.sPre (b.dataPtr 1)) :=
    hMidM.trans (hM1.trans (congrArg mNew (readCpi Market.read b (b.dataPtr 1))))
  rcases auth.tokenProgram with hTok | hTok22
  · obtain ⟨eff, hpda⟩ := transfer_effect_signed b nd (src := sl.vault) (dst := sl.counterparty)
      (mint := sl.mint) (auth := sl.vault) hNeVC hTok fw hvF hcF signer hXfer
    have postD := xfer_keeps_state (svm_codec Dex) nd eff d hv0 hc0
    have postM := xfer_keeps_state (svm_codec Market) nd eff a hv1 hc1
    exact ⟨pda_from_dex_key (nd 0) fw hpda, finalizeGen (svm_codec Market) b nd d a funds hTok eff hvN hcN
      (withdraw_frame b eff fw (by decide)) (fun _ _ => rfl) (fun _ _ => rfl)
      (postD.trans (hRdDMid.trans (congrArg dNew hMidD))) (postM.trans hRdMMid) hCon⟩
  · rw [← hDecMid, ← hBumpMid] at hXfer
    exact marketWithdraw_tok22_res (sl := sl) ⟨nd, funds.existing, d, a, hTok22, hNe22⟩ hPol hvN hcN
      signer fw hMidD hMidM hRdDMid hM1 hCon hXfer

variable (hB : AgaveTxBounds c metas signers ix) {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi)
  (hNe22 : pid ≠ splToken2022ProgId) {post : SvmState}
  (funds : ExitViewAuto.TransferFunds c metas)
include hB hPol hNe22 funds

private abbrev DebitFacts (b : Slots c metas signers ix pid) (slots : TransferSlots)
    (auth : Market → Pubkey) (bucket amount : Market → UInt64) (post : UInt64 → Prop) : Prop :=
  let m := Market.read b.sPre (b.dataPtr 1)
  Authorization b slots ∧ m.dex = b.key 0 ∧ auth m ≠ Pubkey.zero ∧ auth m = b.key 2 ∧
    0 < amount m ∧ amount m ≤ bucket m ∧ post (amount m)

private abbrev DebitGeneral (b : Slots c metas signers ix pid) (vault : Fin 7)
    (amount : UInt64) (post : Prop) : Prop :=
  (b.key vault ∉ signers → ∃ bump : UInt8,
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) = pubkeyToBytes (b.key vault)) ∧
  amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat ∧
  PreGen (svm_codec Market) b Market.size MAGIC_MARKET ∧ post

private theorem marketTransfers_insurance (ctx : SvmState)
    (run : handleWithdrawInsurance ACC_MEM_LO
      (withFrame ctx (serializeTxWithCpi c metas signers ix pid hCpi)) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, DebitFacts b vaultSlots Market.insuranceAuth Market.insurance
        (fun _ => byteArrayReadU64 ix 1) fun amount =>
      DebitGeneral b 5 amount (PostGen (svm_codec Market) b 5 3 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalInsurance := d.totalInsurance - amount})
        (fun m => {m with insurance := m.insurance - amount}) hCpi post) := by
  unfold handleWithdrawInsurance withdrawInsuranceHandler at run
  obtain ⟨b, s0, s1, s2, sMid, nd, _, d, fd, a, fa, auth, hLink, hNon, hAuth,
    hPos, hFund, hLeD, hLeV, hs0, hSt1, hSt2, hSt3, hCpiS, hCalS, hPrivS, hOrigS, hSpLo, hSpHi, hXfer⟩ :=
    peel_payoutHandler hB Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff
      false false (by decide) (by decide) (by decide) run
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hPos hFund hLeD hLeV hSt1 hSt2 hSt3 hXfer
  have hPre := pre_gen (svm_codec Market) nd d a fd fa
  let amt := byteArrayReadU64 ix 1
  let dNew : Dex → Dex := fun d =>
    { d with vaultBalance := d.vaultBalance - amt, totalInsurance := d.totalInsurance - amt }
  let mNew : Market → Market := fun m => { m with insurance := m.insurance - amt }
  obtain ⟨hM1Raw, hW1⟩ := Market.read_after_set_insurance (b.dataPtr 1) _ s0 s1 a.span hSt1
  obtain ⟨hD2Raw, hW2⟩ := Dex.read_after_set_totalInsurance (b.dataPtr 0) _ s1 s2 d.span hSt2
  obtain ⟨hD3Raw, hW3⟩ := Dex.read_after_set_vaultBalance (b.dataPtr 0) _ s2 sMid d.span hSt3
  have fm : MemStackOr s0 s1 (TxCommitFrame.dirtyData b [1]) :=
    b.dirty_of_fieldWrite (nd 1) (by decide) a.span a.fits (by decide) hW1
  have fdv : MemStackOr s1 sMid (TxCommitFrame.dirtyData b [0]) :=
    (b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits (by decide) hW2).trans_same
      (b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits (by decide) hW3)
  have fw : MemStackOr b.sPre sMid (TxCommitFrame.dirtyData b [1, 0]) := fun x hnot =>
    (writes_join fm fdv x hnot).trans (hs0 ▸ congrFun (b.sPreCpi_mem hCpi) x)
  have hInsEq : byteArrayReadU64 (b.acct 1).data Market.insuranceOff.toNat =
      (Market.read b.sPre (b.dataPtr 1)).insurance := congrArg Market.insurance hPre.stRead
  have hTiEq : byteArrayReadU64 (b.acct 0).data Dex.totalInsuranceOff.toNat =
      (Dex.read b.sPre (b.dataPtr 0)).totalInsurance := congrArg Dex.totalInsurance hPre.dexRead
  have hVbEq : byteArrayReadU64 (b.acct 0).data Dex.vaultBalanceOff.toNat =
      (Dex.read b.sPre (b.dataPtr 0)).vaultBalance := congrArg Dex.vaultBalance hPre.dexRead
  have hM1 : Market.read s1 (b.dataPtr 1) = mNew (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)) := by
    rw [hs0, frameMarket, readCpi Market.read b, hInsEq] at hM1Raw
    rw [readCpi Market.read b]
    exact hM1Raw
  have hMidD : Dex.read s1 (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) :=
    (d.keep (svm_codec Dex) (nd 0) fm (by decide)).trans (hs0 ▸ (frameDex ..).trans (readCpi Dex.read b _))
  have hRdDMid : Dex.read sMid (b.dataPtr 0) = dNew (Dex.read s1 (b.dataPtr 0)) := by
    have h2 : Dex.read s2 (b.dataPtr 0) =
        { Dex.read s1 (b.dataPtr 0) with
            totalInsurance := (Dex.read s1 (b.dataPtr 0)).totalInsurance - amt } := by
      rw [hTiEq, ← hMidD] at hD2Raw
      exact hD2Raw
    rw [h2, hVbEq, ← hMidD] at hD3Raw
    exact hD3Raw
  have hLeD' : amt.toNat ≤ (Dex.read b.sPre (b.dataPtr 0)).totalInsurance.toNat := hTiEq ▸ hLeD
  have hLeV' : amt.toNat ≤ (Dex.read b.sPre (b.dataPtr 0)).vaultBalance.toNat := hVbEq ▸ hLeV
  have hDecEq : byteArrayRead (b.acct 0).data Dex.decimalsOff.toNat =
      (Dex.read b.sPre (b.dataPtr 0)).decimals := congrArg Dex.decimals hPre.dexRead
  have hBumpEq : byteArrayRead (b.acct 0).data Dex.vaultBumpOff.toNat =
      (Dex.read b.sPre (b.dataPtr 0)).vaultBump := congrArg Dex.vaultBump hPre.dexRead
  rw [hDecEq, hBumpEq] at hXfer
  have key := payout_finish (sl := vaultSlots) b nd d a funds auth hPol hNe22 (by decide) (by decide) (by decide)
    ⟨hPol, hCpiS, hCalS, hPrivS, hOrigS, hSpLo, hSpHi⟩ fw hMidD
    (a.keep (svm_codec Market) (nd 1) fdv (by decide)) hRdDMid hM1
    (by rw [hRdDMid, hMidD]) (by rw [hRdDMid, hMidD])
    (fun hC => by
      dsimp only [Conserves, dNew] at hC ⊢
      rw [u64_sub_toNat_noWrap hLeV', u64_sub_toNat_noWrap hLeD']
      omega) hXfer
  exact ⟨b, auth, (congrArg Market.dex hPre.stRead).symm.trans hLink,
    fun h => hNon ((congrArg Market.insuranceAuth hPre.stRead).trans h),
    (congrArg Market.insuranceAuth hPre.stRead).symm.trans hAuth,
    hPos, hInsEq ▸ hFund, key.1, hLeV, hPre, key.2.1⟩

private theorem marketTransfers_buffer (ctx : SvmState)
    (run : handleWithdrawBuffer ACC_MEM_LO
      (withFrame ctx (serializeTxWithCpi c metas signers ix pid hCpi)) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      DebitFacts b vaultSlots Market.bufferAuth Market.buffer (fun _ => byteArrayReadU64 ix 1) fun amount =>
      DebitGeneral b 5 amount (PostGen (svm_codec Market) b 5 3 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalBuffer := d.totalBuffer - amount})
        (fun m => {m with buffer := m.buffer - amount}) hCpi post) := by
  unfold handleWithdrawBuffer withdrawBufferHandler at run
  obtain ⟨b, s0, s1, s2, sMid, nd, _, d, fd, a, fa, auth, hLink, hNon, hAuth,
    hPos, hFund, hLeD, hLeV, hs0, hSt1, hSt2, hSt3, hCpiS, hCalS, hPrivS, hOrigS, hSpLo, hSpHi, hXfer⟩ :=
    peel_payoutHandler hB Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff
      false false (by decide) (by decide) (by decide) run
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hPos hFund hLeD hLeV hSt1 hSt2 hSt3 hXfer
  have hPre := pre_gen (svm_codec Market) nd d a fd fa
  let amt := byteArrayReadU64 ix 1
  let dNew : Dex → Dex := fun d =>
    { d with vaultBalance := d.vaultBalance - amt, totalBuffer := d.totalBuffer - amt }
  let mNew : Market → Market := fun m => { m with buffer := m.buffer - amt }
  obtain ⟨hM1Raw, hW1⟩ := Market.read_after_set_buffer (b.dataPtr 1) _ s0 s1 a.span hSt1
  obtain ⟨hD2Raw, hW2⟩ := Dex.read_after_set_totalBuffer (b.dataPtr 0) _ s1 s2 d.span hSt2
  obtain ⟨hD3Raw, hW3⟩ := Dex.read_after_set_vaultBalance (b.dataPtr 0) _ s2 sMid d.span hSt3
  have fm : MemStackOr s0 s1 (TxCommitFrame.dirtyData b [1]) :=
    b.dirty_of_fieldWrite (nd 1) (by decide) a.span a.fits (by decide) hW1
  have fdv : MemStackOr s1 sMid (TxCommitFrame.dirtyData b [0]) :=
    (b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits (by decide) hW2).trans_same
      (b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits (by decide) hW3)
  have fw : MemStackOr b.sPre sMid (TxCommitFrame.dirtyData b [1, 0]) := fun x hnot =>
    (writes_join fm fdv x hnot).trans (hs0 ▸ congrFun (b.sPreCpi_mem hCpi) x)
  have hBufEq : byteArrayReadU64 (b.acct 1).data Market.bufferOff.toNat =
      (Market.read b.sPre (b.dataPtr 1)).buffer := congrArg Market.buffer hPre.stRead
  have hTbEq : byteArrayReadU64 (b.acct 0).data Dex.totalBufferOff.toNat =
      (Dex.read b.sPre (b.dataPtr 0)).totalBuffer := congrArg Dex.totalBuffer hPre.dexRead
  have hVbEq : byteArrayReadU64 (b.acct 0).data Dex.vaultBalanceOff.toNat =
      (Dex.read b.sPre (b.dataPtr 0)).vaultBalance := congrArg Dex.vaultBalance hPre.dexRead
  have hM1 : Market.read s1 (b.dataPtr 1) = mNew (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)) := by
    rw [hs0, frameMarket, readCpi Market.read b, hBufEq] at hM1Raw
    rw [readCpi Market.read b]
    exact hM1Raw
  have hMidD : Dex.read s1 (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) :=
    (d.keep (svm_codec Dex) (nd 0) fm (by decide)).trans (hs0 ▸ (frameDex ..).trans (readCpi Dex.read b _))
  have hRdDMid : Dex.read sMid (b.dataPtr 0) = dNew (Dex.read s1 (b.dataPtr 0)) := by
    have h2 : Dex.read s2 (b.dataPtr 0) =
        { Dex.read s1 (b.dataPtr 0) with
            totalBuffer := (Dex.read s1 (b.dataPtr 0)).totalBuffer - amt } := by
      rw [hTbEq, ← hMidD] at hD2Raw
      exact hD2Raw
    rw [h2, hVbEq, ← hMidD] at hD3Raw
    exact hD3Raw
  have hLeD' : amt.toNat ≤ (Dex.read b.sPre (b.dataPtr 0)).totalBuffer.toNat := hTbEq ▸ hLeD
  have hLeV' : amt.toNat ≤ (Dex.read b.sPre (b.dataPtr 0)).vaultBalance.toNat := hVbEq ▸ hLeV
  have hDecEq : byteArrayRead (b.acct 0).data Dex.decimalsOff.toNat =
      (Dex.read b.sPre (b.dataPtr 0)).decimals := congrArg Dex.decimals hPre.dexRead
  have hBumpEq : byteArrayRead (b.acct 0).data Dex.vaultBumpOff.toNat =
      (Dex.read b.sPre (b.dataPtr 0)).vaultBump := congrArg Dex.vaultBump hPre.dexRead
  rw [hDecEq, hBumpEq] at hXfer
  have key := payout_finish (sl := vaultSlots) b nd d a funds auth hPol hNe22 (by decide) (by decide) (by decide)
    ⟨hPol, hCpiS, hCalS, hPrivS, hOrigS, hSpLo, hSpHi⟩ fw hMidD
    (a.keep (svm_codec Market) (nd 1) fdv (by decide)) hRdDMid hM1
    (by rw [hRdDMid, hMidD]) (by rw [hRdDMid, hMidD])
    (fun hC => by
      dsimp only [Conserves, dNew] at hC ⊢
      rw [u64_sub_toNat_noWrap hLeV', u64_sub_toNat_noWrap hLeD']
      omega) hXfer
  exact ⟨b, auth, (congrArg Market.dex hPre.stRead).symm.trans hLink,
    fun h => hNon ((congrArg Market.bufferAuth hPre.stRead).trans h),
    (congrArg Market.bufferAuth hPre.stRead).symm.trans hAuth,
    hPos, hBufEq ▸ hFund, key.1, hLeV, hPre, key.2.1⟩

private theorem marketTransfers_reward (ctx : SvmState)
    (run : handleClaimReward ACC_MEM_LO
      (withFrame ctx (serializeTxWithCpi c metas signers ix pid hCpi)) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, DebitFacts b rewardSlots Market.rewardRecipient Market.rewardAccrued
        (fun m => if byteArrayReadU64 ix 1 == 0 then m.rewardAccrued else byteArrayReadU64 ix 1) fun amount =>
      DebitGeneral b 4 amount (VaultResult (svm_codec Market) b 4 5 3 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalRewards := d.totalRewards - amount})
        (fun m => {m with rewardAccrued := m.rewardAccrued - amount}) hCpi post) := by
  unfold handleClaimReward claimRewardHandler at run
  obtain ⟨b, s0, s1, s2, sMid, nd, _, d, fd, a, fa, auth, hLink, hNon, hAuth,
    hPos, hFund, hLeD, hLeV, hs0, hSt1, hSt2, hSt3, hCpiS, hCalS, hPrivS, hOrigS, hSpLo, hSpHi, hXfer⟩ :=
    peel_payoutHandler hB Market.rewardRecipientOff Market.rewardAccruedOff Dex.totalRewardsOff
      true true (by decide) (by decide) (by decide) run
  have hPre := pre_gen (svm_codec Market) nd d a fd fa
  have hRewEq : byteArrayReadU64 (b.acct 1).data Market.rewardAccruedOff.toNat =
      (Market.read b.sPre (b.dataPtr 1)).rewardAccrued := congrArg Market.rewardAccrued hPre.stRead
  let amt := if byteArrayReadU64 ix 1 == 0 then (Market.read b.sPre (b.dataPtr 1)).rewardAccrued
    else byteArrayReadU64 ix 1
  have hAmtEq : (if true && byteArrayReadU64 ix 1 == 0 then
      byteArrayReadU64 (b.acct 1).data Market.rewardAccruedOff.toNat else byteArrayReadU64 ix 1) = amt := by
    simp only [Bool.true_and, hRewEq, amt]
  rw [hAmtEq] at hPos hFund hLeD hLeV hSt1 hSt2 hSt3 hXfer
  let dNew : Dex → Dex := fun d =>
    { d with vaultBalance := d.vaultBalance - amt, totalRewards := d.totalRewards - amt }
  let mNew : Market → Market := fun m => { m with rewardAccrued := m.rewardAccrued - amt }
  obtain ⟨hM1Raw, hW1⟩ := Market.read_after_set_rewardAccrued (b.dataPtr 1) _ s0 s1 a.span hSt1
  obtain ⟨hD2Raw, hW2⟩ := Dex.read_after_set_totalRewards (b.dataPtr 0) _ s1 s2 d.span hSt2
  obtain ⟨hD3Raw, hW3⟩ := Dex.read_after_set_vaultBalance (b.dataPtr 0) _ s2 sMid d.span hSt3
  have fm : MemStackOr s0 s1 (TxCommitFrame.dirtyData b [1]) :=
    b.dirty_of_fieldWrite (nd 1) (by decide) a.span a.fits (by decide) hW1
  have fdv : MemStackOr s1 sMid (TxCommitFrame.dirtyData b [0]) :=
    (b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits (by decide) hW2).trans_same
      (b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits (by decide) hW3)
  have fw : MemStackOr b.sPre sMid (TxCommitFrame.dirtyData b [1, 0]) := fun x hnot =>
    (writes_join fm fdv x hnot).trans (hs0 ▸ congrFun (b.sPreCpi_mem hCpi) x)
  have hTrEq : byteArrayReadU64 (b.acct 0).data Dex.totalRewardsOff.toNat =
      (Dex.read b.sPre (b.dataPtr 0)).totalRewards := congrArg Dex.totalRewards hPre.dexRead
  have hVbEq : byteArrayReadU64 (b.acct 0).data Dex.vaultBalanceOff.toNat =
      (Dex.read b.sPre (b.dataPtr 0)).vaultBalance := congrArg Dex.vaultBalance hPre.dexRead
  have hM1 : Market.read s1 (b.dataPtr 1) = mNew (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)) := by
    rw [hs0, frameMarket, readCpi Market.read b, hRewEq] at hM1Raw
    rw [readCpi Market.read b]
    exact hM1Raw
  have hMidD : Dex.read s1 (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) :=
    (d.keep (svm_codec Dex) (nd 0) fm (by decide)).trans (hs0 ▸ (frameDex ..).trans (readCpi Dex.read b _))
  have hRdDMid : Dex.read sMid (b.dataPtr 0) = dNew (Dex.read s1 (b.dataPtr 0)) := by
    have h2 : Dex.read s2 (b.dataPtr 0) =
        { Dex.read s1 (b.dataPtr 0) with
            totalRewards := (Dex.read s1 (b.dataPtr 0)).totalRewards - amt } := by
      rw [hTrEq, ← hMidD] at hD2Raw
      exact hD2Raw
    rw [h2, hVbEq, ← hMidD] at hD3Raw
    exact hD3Raw
  have hLeD' : amt.toNat ≤ (Dex.read b.sPre (b.dataPtr 0)).totalRewards.toNat := hTrEq ▸ hLeD
  have hLeV' : amt.toNat ≤ (Dex.read b.sPre (b.dataPtr 0)).vaultBalance.toNat := hVbEq ▸ hLeV
  have hDecEq : byteArrayRead (b.acct 0).data Dex.decimalsOff.toNat =
      (Dex.read b.sPre (b.dataPtr 0)).decimals := congrArg Dex.decimals hPre.dexRead
  have hBumpEq : byteArrayRead (b.acct 0).data Dex.vaultBumpOff.toNat =
      (Dex.read b.sPre (b.dataPtr 0)).vaultBump := congrArg Dex.vaultBump hPre.dexRead
  rw [hDecEq, hBumpEq] at hXfer
  have key := payout_finish (sl := rewardSlots) b nd d a funds auth hPol hNe22 (by decide) (by decide) (by decide)
    ⟨hPol, hCpiS, hCalS, hPrivS, hOrigS, hSpLo, hSpHi⟩ fw hMidD
    (a.keep (svm_codec Market) (nd 1) fdv (by decide)) hRdDMid hM1
    (by rw [hRdDMid, hMidD]) (by rw [hRdDMid, hMidD])
    (fun hC => by
      dsimp only [Conserves, dNew] at hC ⊢
      rw [u64_sub_toNat_noWrap hLeV', u64_sub_toNat_noWrap hLeD']
      omega) hXfer
  exact ⟨b, auth, (congrArg Market.dex hPre.stRead).symm.trans hLink,
    fun h => hNon ((congrArg Market.rewardRecipient hPre.stRead).trans h),
    (congrArg Market.rewardRecipient hPre.stRead).symm.trans hAuth,
    hPos, hRewEq ▸ hFund, key.1, hLeV, hPre, key.2⟩

theorem marketTransfers (ctx : SvmState := .empty) :
    MarketTransferSpecs c metas signers ix pid hCpi post ctx := by
  refine ⟨?creditInsurance, ?creditBuffer, ?insurance, ?buffer, ?reward⟩
  case creditInsurance =>
    intro run
    unfold handleDepositInsurance depositInsuranceHandler at run
    obtain ⟨b, s0, s1, s2, sMid, nd, _, d, fd, a, fa, auth, hLink, hSt, hPos, hOvM, hOvD, hOvV,
      hs0, hSt1, hSt2, hSt3, hCpiS, hCalS, hPrivS, hSpLo, hSpHi, hXfer⟩ :=
      peel_depositHandler hB Market.size MAGIC_MARKET Market.dexOff Market.insuranceOff
        Dex.totalInsuranceOff true (by decide) (by decide) (by decide) (by decide) (fun _ => by decide) run
    have hPre := pre_gen (svm_codec Market) nd d a fd fa
    let amt := byteArrayReadU64 ix 1
    obtain ⟨hM1Raw, hW1⟩ := Market.read_after_set_insurance (b.dataPtr 1) _ s0 s1 a.span hSt1
    obtain ⟨hD2Raw, hW2⟩ := Dex.read_after_set_totalInsurance (b.dataPtr 0) _ s1 s2 d.span hSt2
    obtain ⟨hD3Raw, hW3⟩ := Dex.read_after_set_vaultBalance (b.dataPtr 0) _ s2 sMid d.span hSt3
    have fm : MemStackOr s0 s1 (TxCommitFrame.dirtyData b [1]) :=
      b.dirty_of_fieldWrite (nd 1) (by decide) a.span a.fits (by decide) hW1
    have fd2 : MemStackOr s1 s2 (TxCommitFrame.dirtyData b [0]) :=
      b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits (by decide) hW2
    have fd3 : MemStackOr s2 sMid (TxCommitFrame.dirtyData b [0]) :=
      b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits (by decide) hW3
    have fdv := fd2.trans_same fd3
    have fw : MemStackOr b.sPre sMid (TxCommitFrame.dirtyData b [1, 0]) := fun x hnot =>
      (writes_join fm fdv x hnot).trans (hs0 ▸ congrFun (b.sPreCpi_mem hCpi) x)
    have hInsEq : byteArrayReadU64 (b.acct 1).data Market.insuranceOff.toNat =
        (Market.read b.sPre (b.dataPtr 1)).insurance := congrArg Market.insurance hPre.stRead
    have hTiEq : byteArrayReadU64 (b.acct 0).data Dex.totalInsuranceOff.toNat =
        (Dex.read b.sPre (b.dataPtr 0)).totalInsurance := congrArg Dex.totalInsurance hPre.dexRead
    have hVbEq : byteArrayReadU64 (b.acct 0).data Dex.vaultBalanceOff.toNat =
        (Dex.read b.sPre (b.dataPtr 0)).vaultBalance := congrArg Dex.vaultBalance hPre.dexRead
    have hRdM1 : Market.read s1 (b.dataPtr 1) =
        { Market.read b.sPre (b.dataPtr 1) with
            insurance := (Market.read b.sPre (b.dataPtr 1)).insurance + amt } := by
      rw [hs0, frameMarket, readCpi Market.read b, hInsEq] at hM1Raw
      exact hM1Raw
    have hRdMMid : Market.read sMid (b.dataPtr 1) =
        { Market.read b.sPre (b.dataPtr 1) with
            insurance := (Market.read b.sPre (b.dataPtr 1)).insurance + amt } :=
      (a.keep (svm_codec Market) (nd 1) fdv (by decide)).trans hRdM1
    have hRdD1 : Dex.read s1 (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) :=
      (d.keep (svm_codec Dex) (nd 0) fm (by decide)).trans (hs0 ▸ (frameDex ..).trans (readCpi Dex.read b _))
    have hRdD2 : Dex.read s2 (b.dataPtr 0) =
        { Dex.read b.sPre (b.dataPtr 0) with
            totalInsurance := (Dex.read b.sPre (b.dataPtr 0)).totalInsurance + amt } := by
      rw [hRdD1, hTiEq] at hD2Raw
      exact hD2Raw
    have hRdDMid : Dex.read sMid (b.dataPtr 0) =
        { Dex.read b.sPre (b.dataPtr 0) with
            vaultBalance := (Dex.read b.sPre (b.dataPtr 0)).vaultBalance + amt
            totalInsurance := (Dex.read b.sPre (b.dataPtr 0)).totalInsurance + amt } := by
      rw [hRdD2, hVbEq] at hD3Raw
      exact hD3Raw
    obtain ⟨_, hAuth, hRes, _⟩ := deposit_postWrite_unified (svm_codec Market) b nd d a
      (du := fun d => { d with vaultBalance := d.vaultBalance + amt, totalInsurance := d.totalInsurance + amt })
      (au := fun m => { m with insurance := m.insurance + amt })
      funds auth hPol hNe22 fw hCpiS hCalS hPrivS ⟨hSpLo, hSpHi⟩ hXfer hRdDMid hRdMMid
      (fun hCon => by
        dsimp only [Conserves] at hCon ⊢
        have hOvD' : (Dex.read b.sPre (b.dataPtr 0)).totalInsurance.toNat + amt.toNat < 2 ^ 64 := hTiEq ▸ hOvD
        have hOvV' : (Dex.read b.sPre (b.dataPtr 0)).vaultBalance.toNat + amt.toNat < 2 ^ 64 := hVbEq ▸ hOvV
        rw [u64_add_toNat_noWrap hOvD', u64_add_toNat_noWrap hOvV']
        omega)
    exact ⟨b, auth, hPos, (congrArg Market.dex hPre.stRead).symm.trans hLink,
      (hSt rfl).imp (fun h => (congrArg Market.status hPre.stRead).symm.trans h)
        (fun h => (congrArg Market.status hPre.stRead).symm.trans h),
      hAuth, hPre, hRes.1, hOvM, hOvV⟩
  case creditBuffer =>
    intro run
    unfold handleDepositBuffer depositBufferHandler at run
    obtain ⟨b, s0, s1, s2, sMid, nd, _, d, fd, a, fa, auth, hLink, hSt, hPos, hOvM, hOvD, hOvV,
      hs0, hSt1, hSt2, hSt3, hCpiS, hCalS, hPrivS, hSpLo, hSpHi, hXfer⟩ :=
      peel_depositHandler hB Market.size MAGIC_MARKET Market.dexOff Market.bufferOff
        Dex.totalBufferOff true (by decide) (by decide) (by decide) (by decide) (fun _ => by decide) run
    have hPre := pre_gen (svm_codec Market) nd d a fd fa
    let amt := byteArrayReadU64 ix 1
    obtain ⟨hM1Raw, hW1⟩ := Market.read_after_set_buffer (b.dataPtr 1) _ s0 s1 a.span hSt1
    obtain ⟨hD2Raw, hW2⟩ := Dex.read_after_set_totalBuffer (b.dataPtr 0) _ s1 s2 d.span hSt2
    obtain ⟨hD3Raw, hW3⟩ := Dex.read_after_set_vaultBalance (b.dataPtr 0) _ s2 sMid d.span hSt3
    have fm : MemStackOr s0 s1 (TxCommitFrame.dirtyData b [1]) :=
      b.dirty_of_fieldWrite (nd 1) (by decide) a.span a.fits (by decide) hW1
    have fd2 : MemStackOr s1 s2 (TxCommitFrame.dirtyData b [0]) :=
      b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits (by decide) hW2
    have fd3 : MemStackOr s2 sMid (TxCommitFrame.dirtyData b [0]) :=
      b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits (by decide) hW3
    have fdv := fd2.trans_same fd3
    have fw : MemStackOr b.sPre sMid (TxCommitFrame.dirtyData b [1, 0]) := fun x hnot =>
      (writes_join fm fdv x hnot).trans (hs0 ▸ congrFun (b.sPreCpi_mem hCpi) x)
    have hBufEq : byteArrayReadU64 (b.acct 1).data Market.bufferOff.toNat =
        (Market.read b.sPre (b.dataPtr 1)).buffer := congrArg Market.buffer hPre.stRead
    have hTbEq : byteArrayReadU64 (b.acct 0).data Dex.totalBufferOff.toNat =
        (Dex.read b.sPre (b.dataPtr 0)).totalBuffer := congrArg Dex.totalBuffer hPre.dexRead
    have hVbEq : byteArrayReadU64 (b.acct 0).data Dex.vaultBalanceOff.toNat =
        (Dex.read b.sPre (b.dataPtr 0)).vaultBalance := congrArg Dex.vaultBalance hPre.dexRead
    have hRdM1 : Market.read s1 (b.dataPtr 1) =
        { Market.read b.sPre (b.dataPtr 1) with
            buffer := (Market.read b.sPre (b.dataPtr 1)).buffer + amt } := by
      rw [hs0, frameMarket, readCpi Market.read b, hBufEq] at hM1Raw
      exact hM1Raw
    have hRdMMid : Market.read sMid (b.dataPtr 1) =
        { Market.read b.sPre (b.dataPtr 1) with
            buffer := (Market.read b.sPre (b.dataPtr 1)).buffer + amt } :=
      (a.keep (svm_codec Market) (nd 1) fdv (by decide)).trans hRdM1
    have hRdD1 : Dex.read s1 (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) :=
      (d.keep (svm_codec Dex) (nd 0) fm (by decide)).trans (hs0 ▸ (frameDex ..).trans (readCpi Dex.read b _))
    have hRdD2 : Dex.read s2 (b.dataPtr 0) =
        { Dex.read b.sPre (b.dataPtr 0) with
            totalBuffer := (Dex.read b.sPre (b.dataPtr 0)).totalBuffer + amt } := by
      rw [hRdD1, hTbEq] at hD2Raw
      exact hD2Raw
    have hRdDMid : Dex.read sMid (b.dataPtr 0) =
        { Dex.read b.sPre (b.dataPtr 0) with
            vaultBalance := (Dex.read b.sPre (b.dataPtr 0)).vaultBalance + amt
            totalBuffer := (Dex.read b.sPre (b.dataPtr 0)).totalBuffer + amt } := by
      rw [hRdD2, hVbEq] at hD3Raw
      exact hD3Raw
    obtain ⟨_, hAuth, hRes, _⟩ := deposit_postWrite_unified (svm_codec Market) b nd d a
      (du := fun d => { d with vaultBalance := d.vaultBalance + amt, totalBuffer := d.totalBuffer + amt })
      (au := fun m => { m with buffer := m.buffer + amt })
      funds auth hPol hNe22 fw hCpiS hCalS hPrivS ⟨hSpLo, hSpHi⟩ hXfer hRdDMid hRdMMid
      (fun hCon => by
        dsimp only [Conserves] at hCon ⊢
        have hOvD' : (Dex.read b.sPre (b.dataPtr 0)).totalBuffer.toNat + amt.toNat < 2 ^ 64 := hTbEq ▸ hOvD
        have hOvV' : (Dex.read b.sPre (b.dataPtr 0)).vaultBalance.toNat + amt.toNat < 2 ^ 64 := hVbEq ▸ hOvV
        rw [u64_add_toNat_noWrap hOvD', u64_add_toNat_noWrap hOvV']
        omega)
    exact ⟨b, auth, hPos, (congrArg Market.dex hPre.stRead).symm.trans hLink,
      (hSt rfl).imp (fun h => (congrArg Market.status hPre.stRead).symm.trans h)
        (fun h => (congrArg Market.status hPre.stRead).symm.trans h),
      hAuth, hPre, hRes.1, hOvM, hOvV⟩
  · exact marketTransfers_insurance hB hPol hNe22 funds ctx
  · exact marketTransfers_buffer hB hPol hNe22 funds ctx
  · exact marketTransfers_reward hB hPol hNe22 funds ctx

theorem handleDepositInsurance_gen_noWrap
    (h : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol hNe22 funds).creditInsurance h) :=
      (marketTransfers hB hPol hNe22 funds).creditInsurance h
theorem handleWithdrawInsurance_gen
    (h : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol hNe22 funds).insurance h) := (marketTransfers hB hPol hNe22 funds).insurance h
theorem handleDepositBuffer_gen_noWrap
    (h : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol hNe22 funds).creditBuffer h) :=
      (marketTransfers hB hPol hNe22 funds).creditBuffer h
theorem handleDepositBuffer_gen
    (h : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, MarketDepositFacts b fun amount =>
      MarketDepositGeneral b (PostGen (svm_codec Market) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalBuffer := d.totalBuffer + amount})
        (fun m => {m with buffer := m.buffer + amount}) hCpi post) := by
  obtain ⟨b, auth, pos, link, status, signer, pre, result, -, -⟩ :=
    handleDepositBuffer_gen_noWrap hB hPol hNe22 funds h
  exact ⟨b, auth, pos, link, status, signer, pre, result⟩
theorem handleWithdrawBuffer_gen
    (h : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol hNe22 funds).buffer h) := (marketTransfers hB hPol hNe22 funds).buffer h
theorem handleClaimReward_complete
    (h : handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol hNe22 funds).reward h) := (marketTransfers hB hPol hNe22 funds).reward h
theorem handleDepositCollateral_complete_noWrap
    (h : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ 0 < amount ∧ (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 ∧
      (b.key 6 = splTokenProgId → (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
      PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO ∧
      VaultResult (svm_codec PortfolioHeader) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalCapital := d.totalCapital + amount})
        (fun p => {p with capital := p.capital + amount}) hCpi post ∧
      (∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧ ∀ j : Nat, j < 8 →
        portfolioLayout.readSlotBytes a.data j = portfolioLayout.readSlotBytes (b.acct 1).data j) ∧
      (PortfolioHeader.readBytes (b.acct 1).data).capital.toNat + amount.toNat < 2 ^ 64 ∧
      (Dex.readBytes (b.acct 0).data).vaultBalance.toNat + amount.toNat < 2 ^ 64 := by
  have hFr : handleDepositCollateral ACC_MEM_LO
      (withFrame .empty (serializeTxWithCpi c metas signers ix pid hCpi)) = .ok () post := h
  unfold handleDepositCollateral depositCollateralHandler at hFr
  obtain ⟨b, s0, s1, s2, sMid, nd, _, d, fd, aFull, fa, auth, hLink, _, hPos, hOvP, hOvD, hOvV,
    hs0, hSt1, hSt2, hSt3, hCpiS, hCalS, hPrivS, hSpLo, hSpHi, hXfer⟩ :=
    peel_depositHandler hB PflOff.size MAGIC_PORTFOLIO PortfolioHeader.dexOff PortfolioHeader.capitalOff
      Dex.totalCapitalOff false (by decide) (by decide) (by decide) (by decide) (fun h => by cases h) hFr
  have aFull' : StateSlot b 1 portfolioLayout.totalSize := aFull
  let a := portfolioHeaderSlot aFull'
  have hPre := pre_gen (svm_codec PortfolioHeader) nd d a fd fa
  let amt := byteArrayReadU64 ix 1
  obtain ⟨hP1Raw, hW1⟩ := PortfolioHeader.read_after_set_capital (b.dataPtr 1) _ s0 s1 a.span hSt1
  obtain ⟨hD2Raw, hW2⟩ := Dex.read_after_set_totalCapital (b.dataPtr 0) _ s1 s2 d.span hSt2
  obtain ⟨hD3Raw, hW3⟩ := Dex.read_after_set_vaultBalance (b.dataPtr 0) _ s2 sMid d.span hSt3
  have fp : MemStackOr s0 s1 (TxCommitFrame.dirtyData b [1]) :=
    b.dirty_of_fieldWrite (nd 1) (by decide) a.span a.fits (by decide) hW1
  have fd2 : MemStackOr s1 s2 (TxCommitFrame.dirtyData b [0]) :=
    b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits (by decide) hW2
  have fd3 : MemStackOr s2 sMid (TxCommitFrame.dirtyData b [0]) :=
    b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits (by decide) hW3
  have fdv := fd2.trans_same fd3
  have fw : MemStackOr b.sPre sMid (TxCommitFrame.dirtyData b [1, 0]) := fun x hnot =>
    (writes_join fp fdv x hnot).trans (hs0 ▸ congrFun (b.sPreCpi_mem hCpi) x)
  have hCapEq : byteArrayReadU64 (b.acct 1).data PortfolioHeader.capitalOff.toNat =
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital := congrArg PortfolioHeader.capital hPre.stRead
  have hTcEq : byteArrayReadU64 (b.acct 0).data Dex.totalCapitalOff.toNat =
      (Dex.read b.sPre (b.dataPtr 0)).totalCapital := congrArg Dex.totalCapital hPre.dexRead
  have hVbEq : byteArrayReadU64 (b.acct 0).data Dex.vaultBalanceOff.toNat =
      (Dex.read b.sPre (b.dataPtr 0)).vaultBalance := congrArg Dex.vaultBalance hPre.dexRead
  have hRdP1 : PortfolioHeader.read s1 (b.dataPtr 1) =
      { PortfolioHeader.read b.sPre (b.dataPtr 1) with
          capital := (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital + amt } := by
    rw [hs0, show PortfolioHeader.read (withFrame .empty (b.sPreCpi hCpi)) (b.dataPtr 1) =
        PortfolioHeader.read b.sPre (b.dataPtr 1) from readCpi PortfolioHeader.read b _, hCapEq] at hP1Raw
    exact hP1Raw
  have hRdPMid : PortfolioHeader.read sMid (b.dataPtr 1) =
      { PortfolioHeader.read b.sPre (b.dataPtr 1) with
          capital := (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital + amt } :=
    (a.keep (svm_codec PortfolioHeader) (nd 1) fdv (by decide)).trans hRdP1
  have hRdD1 : Dex.read s1 (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) :=
    (d.keep (svm_codec Dex) (nd 0) fp (by decide)).trans (hs0 ▸ (frameDex ..).trans (readCpi Dex.read b _))
  have hRdD2 : Dex.read s2 (b.dataPtr 0) =
      { Dex.read b.sPre (b.dataPtr 0) with
          totalCapital := (Dex.read b.sPre (b.dataPtr 0)).totalCapital + amt } := by
    rw [hRdD1, hTcEq] at hD2Raw
    exact hD2Raw
  have hRdDMid : Dex.read sMid (b.dataPtr 0) =
      { Dex.read b.sPre (b.dataPtr 0) with
          vaultBalance := (Dex.read b.sPre (b.dataPtr 0)).vaultBalance + amt
          totalCapital := (Dex.read b.sPre (b.dataPtr 0)).totalCapital + amt } := by
    rw [hRdD2, hVbEq] at hD3Raw
    exact hD3Raw
  obtain ⟨frSlots, hAuth, hRes, hFrPost⟩ := deposit_postWrite_unified (svm_codec PortfolioHeader) b nd d a
    (du := fun d => { d with vaultBalance := d.vaultBalance + amt, totalCapital := d.totalCapital + amt })
    (au := fun p => { p with capital := p.capital + amt })
    funds auth hPol hNe22 fw hCpiS hCalS hPrivS ⟨hSpLo, hSpHi⟩ hXfer hRdDMid hRdPMid
    (fun hCon => by
      dsimp only [Conserves] at hCon ⊢
      have hOvD' : (Dex.read b.sPre (b.dataPtr 0)).totalCapital.toNat + amt.toNat < 2 ^ 64 := hTcEq ▸ hOvD
      have hOvV' : (Dex.read b.sPre (b.dataPtr 0)).vaultBalance.toNat + amt.toNat < 2 ^ 64 := hVbEq ▸ hOvV
      rw [u64_add_toNat_noWrap hOvD', u64_add_toNat_noWrap hOvV']
      omega)
  have fit := Nat.le_of_eq hPre.stSize.symm
  have hLegsMid : SameLegs b b.sPre sMid := fun j hj =>
    (legs_of_clean (nd 1) fit fdv (by decide) j hj).trans
      ((legs_of_hdr_write (aFull := aFull') (by decide) hW1 j hj).trans
        (by
          rw [hs0]
          exact readCpi Leg.read b _))
  refine ⟨b, auth, hPos, (congrArg PortfolioHeader.dex hPre.stRead).symm.trans hLink,
    hAuth, hPre, hRes, ?_, hOvP, hOvV⟩
  exact commit_legs (core_readback_slots b nd frSlots (by decide) (by decide) a.writable
    (funds.existing _ a.writable _ a.present)) fit fun j hj =>
    (legs_of_slots_transfer (src := 3) (dst := 5) nd fit hFrPost (by decide) (by decide) j hj).trans (hLegsMid j hj)
theorem handleDepositCollateral_complete
    (h : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ 0 < amount ∧ (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 ∧
      (b.key 6 = splTokenProgId → (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
      PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO ∧
      VaultResult (svm_codec PortfolioHeader) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalCapital := d.totalCapital + amount})
        (fun p => {p with capital := p.capital + amount}) hCpi post ∧
      (∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧ ∀ j : Nat, j < 8 →
        portfolioLayout.readSlotBytes a.data j = portfolioLayout.readSlotBytes (b.acct 1).data j) := by
  obtain ⟨b, auth, pos, link, authority, pre, post, legs, -, -⟩ :=
    handleDepositCollateral_complete_noWrap hB hPol hNe22 funds h
  exact ⟨b, auth, pos, link, authority, pre, post, legs⟩
/-- Op 6 credits the depositing portfolio, the capital bucket, and the vault. -/
theorem handleDepositCollateral_spec
    (h : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ 0 < amount ∧ (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 ∧
      (StandardTransfer b 3 5 4 → VaultPost (svm_codec PortfolioHeader) b 3 5 amount
          (fun d => {d with vaultBalance := d.vaultBalance + amount, totalCapital := d.totalCapital + amount})
          (fun p => {p with capital := p.capital + amount}) post) := by
  obtain ⟨b, auth, pos, link, _, _, facts, _⟩ := handleDepositCollateral_complete hB hPol hNe22 funds h
  exact ⟨b, auth, pos, link,
    fun hStd => facts.2 (auth.vaultOwner.symm.trans hStd.destination.1)⟩
theorem handleWithdrawCollateral_complete (ctx : SvmState)
    (h : handleWithdrawCollateral ACC_MEM_LO
      (withFrame ctx (serializeTxWithCpi c metas signers ix pid hCpi)) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      let p := PortfolioHeader.read b.sPre (b.dataPtr 1)
      let count := UInt64.ofNat (b.specs.length - 7)
      let start := if count > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0
      Authorization b vaultSlots ∧ 0 < amount ∧ amount ≤ p.capital ∧ (b.key 5 ∉ signers → ∃ bump : UInt8,
        pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) = pubkeyToBytes (b.key 5)) ∧
      amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat ∧
      PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO ∧
      VaultResult (svm_codec PortfolioHeader) b 5 3 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalCapital := d.totalCapital - amount})
        (fun p => {p with capital := p.capital - amount}) hCpi post ∧
      (∃ a', (commitTx c metas signers post).accts (b.key 1) = some a' ∧
        ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a'.data j = portfolioLayout.readSlotBytes (b.acct 1).data j) ∧
      p.dex = b.key 0 ∧ p.owner = b.key 2 ∧ p.totalIm.toNat ≤ p.capital.toNat - amount.toNat + p.totalLockedMm.toNat ∧
      SiblingsFresh b.sPre (b.dataPtr 1) b.progIdPtr start count c.slot 0 := by
  unfold handleWithdrawCollateral at h
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _, hp, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, b, nd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl⟩ :=
    parseStrict7Trail_bundle (s := withFrame ctx (serializeTxWithCpi c metas signers ix pid hCpi))
      (progId := pid) hB rfl hp
  unfold LeanSVM.Verify.Query.CpiUpdate2.run at h
  obtain ⟨len, h⟩ := SvmPeel.bind_require_ok h
  have hLenNat : 9 ≤ ix.size := by
    have h9 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true len)
    dsimp only at h9
    have hIxFit : ix.size < UInt64.size := by
      have := hB.2.2
      change ix.size < 2 ^ 64
      omega
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxFit] at h9
    exact h9
  let bFull : TxSlotBundle c metas signers ix pid metas.length :=
    ⟨b.hB, Nat.le_refl _, fun i => if hlt : i.val < 7 then b.nonDup ⟨i.val, hlt⟩ else false,
     fun i hi => by
       split at hi
       · rename_i hlt
         exact b.hNonDup ⟨i.val, hlt⟩ hi
       · cases hi⟩
  let idx := withdrawIdx b.hLen
  let x := LeanSVM.Verify.Query.inputs c metas signers ix pid idx
  have hCurEq : (⟨fun i : WithdrawSlot => match i with
      | .dex => b.slotPtr 0 | .pfl => b.slotPtr 1 | .owner => b.slotPtr 2
      | .dest => b.slotPtr 3 | .mint => b.slotPtr 4 | .vault => b.slotPtr 5
      | .tok => b.slotPtr 6,
      { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size }, b.progIdPtr⟩ :
      LeanSVM.Verify.Query.Cursor WithdrawSlot) = LeanSVM.Verify.Query.slotCursor bFull idx := by
    congr 1
    funext i
    cases i
    all_goals rfl
  have hNdFull : ∀ i : WithdrawSlot, bFull.nonDup (idx i) = true := by
    intro i
    cases i
    · exact nd 0
    · exact nd 1
    · exact nd 2
    · exact nd 3
    · exact nd 4
    · exact nd 5
    · exact nd 6
  have hDec := LeanSVM.Verify.Query.decodeSlots (l := 9) (t := withFrame ctx (b.sPreCpi hCpi)) bFull idx hNdFull
    (LeanSVM.Verify.Query.Update.memStackOr_of_mem_eq rfl) hLenNat
  have hReadRun := withdrawAction.read.valid hDec (withdrawAction_bounded x hLenNat)
  obtain ⟨r, sR, hRdStep, h⟩ := (bind_ok_iff ..).mp h
  have hRdStep' : withdrawAction.read.run (LeanSVM.Verify.Query.slotCursor bFull idx)
      (withFrame ctx (b.sPreCpi hCpi)) = .ok r sR := hCurEq ▸ hRdStep
  rw [hReadRun] at hRdStep'
  cases hEvRd : withdrawAction.read.eval x with
  | error e =>
    rw [hEvRd] at hRdStep'
    cases hRdStep'
  | ok r' =>
    rw [hEvRd] at hRdStep'
    cases hRdStep'
    obtain ⟨hSg2, hW0, hW1, hO0, hSz0U, hM0, hO1, hSz1U, hM1, hLink, hOwn, hTok,
      hMint, hVault, hMintOwn, hVaultOwn, hD35, hPosAmt, hrEq⟩ :=
      (withdrawAction_read_eval_ok_iff x r).mp hEvRd
    have hXAcct (i : WithdrawSlot) : x.acct i = b.acct (withdrawIdx (by decide) i) := by
      cases i
      all_goals rfl
    have hXKey (i : WithdrawSlot) : x.key i = b.key (withdrawIdx (by decide) i) := by
      cases i
      all_goals rfl
    have hSz0 : (b.acct 0).data.size = Dex.size.toNat := by
      have hFit : (b.acct 0).data.size < 2 ^ 64 := by
        have := (b.slot_info (nd 0)).2.1
        omega
      rw [hXAcct .dex] at hSz0U
      have hNat := congrArg UInt64.toNat hSz0U
      rw [UInt64.toNat_ofNat', show withdrawIdx (by decide) .dex = 0 from rfl,
        Nat.mod_eq_of_lt hFit] at hNat
      exact hNat
    have hSz1 : (b.acct 1).data.size = portfolioLayout.totalSize.toNat := by
      have hFit : (b.acct 1).data.size < 2 ^ 64 := by
        have := (b.slot_info (nd 1)).2.1
        omega
      rw [hXAcct .pfl] at hSz1U
      have hNat := congrArg UInt64.toNat hSz1U
      have hPflEq : PflOff.size.toNat = portfolioLayout.totalSize.toNat := by decide
      rw [UInt64.toNat_ofNat', show withdrawIdx (by decide) .pfl = 1 from rfl,
        Nat.mod_eq_of_lt hFit, hPflEq] at hNat
      exact hNat
    have mkSpan (i : Fin 7) (sz : UInt64) (hSz : (b.acct i).data.size = sz.toNat) :
        SpanValid (b.dataPtr i.val) sz := by
      have hInfo := b.slot_info (nd i)
      have hData : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
        dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
      have hLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      exact ⟨by omega, by omega⟩
    let d : StateSlot b 0 Dex.size :=
      ⟨present_of_data_size_pos (hSz0 ▸ by decide), Nat.le_of_eq hSz0.symm, mkSpan 0 Dex.size hSz0, hW0⟩
    let aFull : StateSlot b 1 portfolioLayout.totalSize :=
      ⟨present_of_data_size_pos (hSz1 ▸ by decide), Nat.le_of_eq hSz1.symm,
       mkSpan 1 portfolioLayout.totalSize hSz1, hW1⟩
    let a := portfolioHeaderSlot aFull
    have hPre := pre_gen (svm_codec PortfolioHeader) nd d a ⟨hSz0, hO0, hM0⟩ ⟨hSz1, hO1, hM1⟩
    have auth : Authorization b vaultSlots :=
      ⟨of_decide_eq_true hSg2, hTok,
       by
         rw [hXAcct .dex, hXKey .mint] at hMint
         rw [← hPre.dexRead]
         exact hMint.symm,
       by
         rw [hXAcct .dex, hXKey .vault] at hVault
         rw [← hPre.dexRead]
         exact hVault.symm,
       hMintOwn, hVaultOwn, hD35⟩
    let tail : SolanaM Unit := do
      let res ← (withdrawCompute r).run
      (LeanSVM.Writes.nil.put PortfolioHeader.capitalOff res.1).emit (b.dataPtr 1)
        ((LeanSVM.Writes.nil
            |>.put Dex.vaultBalanceOff res.2.2
            |>.put Dex.totalCapitalOff res.2.1).emit (b.dataPtr 0)
          (withdrawTransferCall.run r res (LeanSVM.Verify.Query.slotCursor bFull idx)))
    have hClockFlat : (do
        let curSlot ← Percolator.Core.Kernels.getClockSlot
        let freshCtx ← stackAlloc Percolator.Core.Kernels.FreshCtx.size
        Percolator.Core.Kernels.FreshCtx.set_progId freshCtx b.progIdPtr
        Percolator.Core.Kernels.FreshCtx.set_mktArr freshCtx 0
        Percolator.Core.Kernels.FreshCtx.set_nArr freshCtx 0
        Percolator.Core.Kernels.FreshCtx.set_trailStart freshCtx
          (if UInt64.ofNat (b.specs.length - 7) > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0)
        Percolator.Core.Kernels.FreshCtx.set_trailCnt freshCtx (UInt64.ofNat (b.specs.length - 7))
        Percolator.Core.Kernels.checkAllLegsFreshLoop (b.dataPtr 1) freshCtx curSlot 0 true
        tail) (withFrame ctx (b.sPreCpi hCpi)) = .ok () post := by
      have h1 := hCurEq ▸ h
      have hP1 : ((LeanSVM.Verify.Query.slotCursor bFull idx).slot .pfl).dataPtr = b.dataPtr 1 := rfl
      have hP0 : ((LeanSVM.Verify.Query.slotCursor bFull idx).slot .dex).dataPtr = b.dataPtr 0 := rfl
      have hD1 : AccountView.dataPtr (b.slotPtr 1) = b.dataPtr 1 := rfl
      simpa only [tail, withdrawClock, bind_assoc, pure_bind, withdrawAction, withdrawCollateralHandler,
        LeanSVM.Verify.VerifiedCpiHandler.splAfter, LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.after,
        hP1, hP0, hD1] using h1
    obtain ⟨fresh, prep, _, hSpLo, hSpHi, hCpiF, hCalF, hPrivF, hLensF, hfresh, h⟩ :=
      withdraw_fresh ctx (hCpi := hCpi) aFull.span hClockFlat
    have signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens fresh :=
      ⟨hPol, hCpiF, hCalF, hPrivF, hLensF, hSpLo, hSpHi⟩
    dsimp only [tail] at h
    obtain ⟨res, sComp, hCompRun, h⟩ := (bind_ok_iff ..).mp h
    rw [(withdrawCompute r).valid fresh] at hCompRun
    cases hEvComp : (withdrawCompute r).eval with
    | error e =>
      rw [hEvComp] at hCompRun
      cases hCompRun
    | ok res' =>
      rw [hEvComp] at hCompRun
      cases hCompRun
      obtain ⟨hCapLe, hAddFit, hMarg, hTcLe, hVbLe, rfl⟩ := (withdrawCompute_eval_ok_iff r res).mp hEvComp
      subst hrEq
      have hX0 : x.acct .dex = b.acct 0 := rfl
      have hX1 : x.acct .pfl = b.acct 1 := rfl
      rw [hX0, hX1] at hCapLe hAddFit hMarg hTcLe hVbLe h
      simp only [LeanSVM.Writes.put, LeanSVM.Writes.nil,
        LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.run, withdrawTransferCall] at h
      obtain ⟨_, sp, hset1, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, sc, hset2, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, s4, hset3, h⟩ := (bind_ok_iff ..).mp h
      have preP := empty_frame_read (svm_codec PortfolioHeader) prep a.span
      have preD := empty_frame_read (svm_codec Dex) prep d.span
      dsimp only [Fin.val_zero, Fin.val_one] at preP preD
      have hRdP : PortfolioHeader.read b.sPre (b.dataPtr 1) = PortfolioHeader.readBytes (b.acct 1).data :=
        hPre.stRead.symm
      have hRdD : Dex.read b.sPre (b.dataPtr 0) = Dex.readBytes (b.acct 0).data :=
        hPre.dexRead.symm
      obtain ⟨hpPost, hpWrite⟩ := PortfolioHeader.read_after_set_capital _ _ _ sp a.span hset1
      have fp : MemStackOr fresh sp (TxCommitFrame.dirtyData b [1]) :=
        b.dirty_of_fieldWrite (nd 1) (by decide) a.span a.fits (by decide) hpWrite
      obtain ⟨hdTc, hTcWrite⟩ := Dex.read_after_set_totalCapital _ _ _ sc d.span hset2
      have fd' : MemStackOr sp sc (TxCommitFrame.dirtyData b [0]) :=
        b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits (by decide) hTcWrite
      obtain ⟨hdVb, hVbWrite⟩ := Dex.read_after_set_vaultBalance _ _ _ s4 d.span hset3
      have fv : MemStackOr sc s4 (TxCommitFrame.dirtyData b [0]) :=
        b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits (by decide) hVbWrite
      replace signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens sp :=
        (storeU64_ok_iff ..).mp hset1 ▸ signer
      replace signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens sc :=
        (storeU64_ok_iff ..).mp hset2 ▸ signer
      replace signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens s4 :=
        (storeU64_ok_iff ..).mp hset3 ▸ signer
      have fdv := fd'.trans_same fv
      have fw : MemStackOr b.sPre s4 (TxCommitFrame.dirtyData b [1, 0]) := fun y hnot =>
        (writes_join fp fdv y hnot).trans (prep y fun hOr => hOr.elim (hnot ∘ Or.inl) fun ⟨_, hi, _⟩ => by simp at hi)
      have midD := d.keep (svm_codec Dex) (nd 0) fp (by decide)
      have midP := a.keep (svm_codec PortfolioHeader) (nd 1) fdv (by decide)
      dsimp only [Fin.val_zero, Fin.val_one] at midD midP hpPost hdTc hdVb
      have hleV' : (byteArrayReadU64 ix 1).toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat :=
        UInt64.le_iff_toNat_le.mp hVbLe
      have fit := Nat.le_of_eq hPre.stSize.symm
      have hLegsPre : SameLegs b b.sPre s4 := fun j hj =>
        (legs_of_clean (nd 1) fit fdv (by decide) j hj).trans
          ((legs_of_hdr_write (aFull := aFull) (by decide) hpWrite j hj).trans
            (legs_of_clean (nd 1) fit prep (by decide) j hj))
      have hcap : byteArrayReadU64 ix 1 ≤ (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital := by
        rw [hRdP]
        exact hCapLe
      have hmargin : (PortfolioHeader.read b.sPre (b.dataPtr 1)).totalIm.toNat ≤
          (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital.toNat - (byteArrayReadU64 ix 1).toNat +
            (PortfolioHeader.read b.sPre (b.dataPtr 1)).totalLockedMm.toNat := by
        have hM := UInt64.le_iff_toNat_le.mp hMarg
        rw [u64_add_toNat_noWrap hAddFit, UInt64.toNat_sub_of_le _ _ hCapLe] at hM
        rw [hRdP]
        exact hM
      have hDecEq : (Dex.readBytes (b.acct 0).data).decimals = (Dex.read s4 (b.dataPtr 0)).decimals := by
        rw [hdVb, hdTc, midD, preD, hRdD]
      have hBumpEq : (Dex.readBytes (b.acct 0).data).vaultBump = (Dex.read s4 (b.dataPtr 0)).vaultBump := by
        rw [hdVb, hdTc, midD, preD, hRdD]
      have hCpiCall : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3)
          (b.slotPtr 5) (byteArrayReadU64 ix 1) (Dex.read s4 (b.dataPtr 0)).decimals TAG_DEX_VAULT
          (AccountView.keyPtr (b.slotPtr 0)) (Dex.read s4 (b.dataPtr 0)).vaultBump s4 = .ok () post := by
        rw [← hDecEq, ← hBumpEq]
        exact h
      have hPostD : Dex.read s4 (b.dataPtr 0) =
          { Dex.read b.sPre (b.dataPtr 0) with
            vaultBalance := (Dex.read b.sPre (b.dataPtr 0)).vaultBalance - byteArrayReadU64 ix 1,
            totalCapital := (Dex.read b.sPre (b.dataPtr 0)).totalCapital - byteArrayReadU64 ix 1 } := by
        rw [hdVb, hdTc, midD, preD]
        simp only [hRdD]
        rfl
      have hPostP : PortfolioHeader.read s4 (b.dataPtr 1) =
          { PortfolioHeader.read b.sPre (b.dataPtr 1) with
            capital := (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital - byteArrayReadU64 ix 1 } := by
        rw [midP, hpPost, preP]
        simp only [hRdP]
        rfl
      have hCons : Conserves (Dex.read b.sPre (b.dataPtr 0)) →
          Conserves { Dex.read b.sPre (b.dataPtr 0) with
            vaultBalance := (Dex.read b.sPre (b.dataPtr 0)).vaultBalance - byteArrayReadU64 ix 1,
            totalCapital := (Dex.read b.sPre (b.dataPtr 0)).totalCapital - byteArrayReadU64 ix 1 } := by
        intro hCon
        unfold Conserves at *
        dsimp only
        have hTc' : byteArrayReadU64 ix 1 ≤ (Dex.read b.sPre (b.dataPtr 0)).totalCapital := hRdD ▸ hTcLe
        have hVb' : byteArrayReadU64 ix 1 ≤ (Dex.read b.sPre (b.dataPtr 0)).vaultBalance := hRdD ▸ hVbLe
        rw [UInt64.toNat_sub_of_le _ _ hTc', UInt64.toNat_sub_of_le _ _ hVb']
        have := UInt64.le_iff_toNat_le.mp hTc'
        have := UInt64.le_iff_toNat_le.mp hVb'
        omega
      suffices key : _ ∧ _ ∧ _ from ⟨b, auth, hPosAmt, hcap, key.1, hleV', hPre, key.2.1, key.2.2,
        by
          rw [hRdP]
          exact hLink,
        by
          rw [hRdP]
          exact hOwn,
        hmargin, hfresh⟩
      rcases auth.tokenProgram with hTok' | hTok22
      · obtain ⟨eff, hpda⟩ := transfer_effect_signed b nd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide)
          hTok' fw (by decide) (by decide) signer hCpiCall
        have postD := xfer_keeps_state (svm_codec Dex) nd eff d (by decide) (by decide)
        have postP := xfer_keeps_state (svm_codec PortfolioHeader) nd eff a (by decide) (by decide)
        dsimp only [Fin.val_zero, Fin.val_one] at postD postP
        have frameAll := withdraw_frame b eff fw (by decide)
        exact ⟨pda_from_dex_key (nd 0) fw hpda,
          finalizeGen (svm_codec PortfolioHeader) b nd d a funds hTok' eff (by decide) (by decide) frameAll
            (fun _ _ => rfl) (fun _ _ => rfl) (postD.trans hPostD) (postP.trans hPostP) hCons,
          commit_legs (core_readback_slots b nd (frameGen_to_slots b nd frameAll) (by decide) (by decide) a.writable
            (funds.existing _ a.writable _ a.present)) fit fun j hj =>
            (legs_of_slots_transfer nd fit (eff_frame_slots nd eff) (by decide) (by decide) j hj).trans
              (hLegsPre j hj)⟩
      · exact withdrawCollateral_tok22_res ⟨nd, funds.existing, d, a, hTok22, hNe22⟩ hPol signer fw
          preD preP (by
            rw [midP, hpPost, preP, hRdP]
            rfl) (by
            rw [hdVb, hdTc, midD, preD, hRdD]
            rfl) hCons fit hLegsPre hCpiCall
/-- Op 7 checks all open legs with the entire parsed trailing account list before debiting capital. -/
theorem handleWithdrawCollateral_spec
    (h : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      let p := PortfolioHeader.read b.sPre (b.dataPtr 1)
      let count := UInt64.ofNat (b.specs.length - 7)
      let start := if count > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0
      Authorization b vaultSlots ∧ p.dex = b.key 0 ∧ p.owner = b.key 2 ∧ 0 < amount ∧ amount ≤ p.capital ∧
      p.totalIm.toNat ≤ p.capital.toNat - amount.toNat + p.totalLockedMm.toNat ∧
      SiblingsFresh b.sPre (b.dataPtr 1) b.progIdPtr start count c.slot 0 ∧ (StandardTransfer b 5 3 4 →
        VaultPost (svm_codec PortfolioHeader) b 5 3 amount
          (fun d => {d with vaultBalance := d.vaultBalance - amount, totalCapital := d.totalCapital - amount})
          (fun p => {p with capital := p.capital - amount}) post) := by
  obtain ⟨b, auth, pos, funded, _, _, _, facts, _, link, owner, margin, fresh⟩ :=
    handleWithdrawCollateral_complete hB hPol hNe22 funds .empty h
  exact ⟨b, auth, link, owner, pos, funded, margin, fresh,
    fun hStd => facts.2 (auth.vaultOwner.symm.trans hStd.source.1)⟩
end Percolator.Verify.AbstractVaultSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSpecs."
