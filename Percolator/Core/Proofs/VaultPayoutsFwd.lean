import Percolator.Core.Audit.BufferAndIns
import Percolator.Verify.AbstractVaultSpecsCollateral
import LeanSVM.Svm.DeclExt

/-!
# Percolator.Core.Proofs.VaultPayoutsFwd

Exact `#34` self-authority (`auth = vault`) forward + backward (`iff`) SPL Token v1 and
Token-2022 165B / 170B `ImmutableOwner` ATA settlement proofs directly over REAL compiled
`Percolator.Core.dispatch` for the 3 authority-gated PDA vault payouts (`VaultPayoutsDsl`):
- Op 9  (`IxOp.withdrawInsurance`, `VaultOps.handleWithdrawInsurance`)
- Op 25 (`IxOp.withdrawBuffer`,    `VaultOps.handleWithdrawBuffer`)
- Op 21 (`IxOp.claimReward`,       `VaultOps.handleClaimReward`)

Uses `LeanSVM.Verify.DslSplSelfAuth.{verifiedCpiHandler2_spl_selfAuth_iff,
verifiedCpiEffect_splDyn_selfAuth_iff}` with ZERO `srcNoDel` and ZERO runtime overhead.
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType
open LeanSVM.Svm.DeclExt
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.DslSplForward LeanSVM.Verify.DslSplSelfAuth
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.VaultOps
open Percolator.Verify.AbstractVaultSpecs Percolator.Verify.TypedChainComposition

/-! ### 1. Shared Slot Geometry & `guardedRead []` Bridges -/

private theorem guardedRead_nil_bounded {ι α : Type} {l : Nat} (e : UInt64) (q : Query ι l α)
    (x : Query.Inputs ι) :
    (guardedRead [] e [] q).bounded x ↔ q.bounded x := by
  simp [guardedRead, checkSpecs, checkDistinct, Query.bounded_bind, Query.pure, Pure.pure]

private theorem payoutV1Handler_bounded (authOff stateBucketOff dexBucketOff : UInt64)
    (allowZeroAll : Bool) (hAuthFit : authOff.toNat + 32 ≤ Market.size.toNat)
    (hStFit : stateBucketOff.toNat + 8 ≤ Market.size.toNat)
    (hDexBFit : dexBucketOff.toNat + 8 ≤ Dex.size.toNat) :
    (payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll).toCpiUpdate2.Bounded := by
  intro x hIx
  exact (guardedRead_nil_bounded _ _ x).mpr
    (payoutHandler_bounded authOff stateBucketOff dexBucketOff allowZeroAll
      hAuthFit hStFit hDexBFit x hIx)

private theorem payoutEffHandler_bounded (authOff stateBucketOff dexBucketOff : UInt64)
    (allowZeroAll allowKyc : Bool) (hAuthFit : authOff.toNat + 32 ≤ Market.size.toNat)
    (hStFit : stateBucketOff.toNat + 8 ≤ Market.size.toNat)
    (hDexBFit : dexBucketOff.toNat + 8 ≤ Dex.size.toNat) :
    (payoutEffHandler authOff stateBucketOff dexBucketOff allowZeroAll allowKyc).toCpiUpdate2.Bounded :=
  payoutV1Handler_bounded authOff stateBucketOff dexBucketOff allowZeroAll hAuthFit hStFit hDexBFit

private theorem payoutHandler_safeDistinct (authOff stateBucketOff dexBucketOff : UInt64)
    (allowZeroAll : Bool) (hStFit : stateBucketOff.toNat + 8 ≤ Market.size.toNat)
    (hDexBFit : dexBucketOff.toNat + 8 ≤ Dex.size.toNat)
    {after : PayoutRead → UInt64 → UInt64 × UInt64 × UInt64 → Query.Cursor VaultSlot → SolanaM Unit} :
    SafeDistinct ({
      first := .state
      second := .dex
      read := guardedRead [] Err.invalidAccountData []
        (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).read
      compute := (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).compute
      fields₁ := (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).fields₁
      fields₂ := (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).fields₂
      after := after } : Query.CpiUpdate2 VaultSlot 9 PayoutRead (UInt64 × UInt64 × UInt64)) := by
  intro x slot r res fs₁ fs₂ _ hEv
  have hEv' : (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).eval x slot =
      .ok (r, res, fs₁, fs₂) := hEv
  obtain ⟨_, _, hWDex, hWSt, _, _, hODex, hSzDex, _, hOSt, hSzSt, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, rfl, rfl⟩ :=
    (payoutHandler_eval_ok_iff authOff stateBucketOff dexBucketOff allowZeroAll x slot r res fs₁ fs₂).mp hEv'
  have hModSt : (x.acct .state).data.size % 2 ^ 64 ≤ (x.acct .state).data.size := Nat.mod_le _ _
  have hModDex : (x.acct .dex).data.size % 2 ^ 64 ≤ (x.acct .dex).data.size := Nat.mod_le _ _
  have hGeSt : Market.size.toNat ≤ (x.acct .state).data.size := by
    have h := congrArg UInt64.toNat hSzSt
    rw [UInt64.toNat_ofNat'] at h
    omega
  have hGeDex : Dex.size.toNat ≤ (x.acct .dex).data.size := by
    have h := congrArg UInt64.toNat hSzDex
    rw [UInt64.toNat_ofNat'] at h
    omega
  refine ⟨hWSt, hOSt, fun f hf => ?_, hWDex, hODex, fun f hf => ?_⟩
  · simp only [List.mem_singleton] at hf
    rw [hf]
    dsimp only
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · dsimp only
      omega
    · dsimp only
      have hVB : Dex.vaultBalanceOff.toNat + 8 ≤ Dex.size.toNat := by decide
      omega

private theorem payoutSlotIdx_geom (isReward : Bool) {n : Nat} (h : 7 ≤ n) :
    let idx := payoutSlotIdx isReward h
    idx .state ≠ idx .dex ∧
    ([idx .tokProg, idx .vault, idx .mint, idx .tok] : List (Fin n)).Nodup ∧
    idx .vault ≠ idx .state ∧ idx .vault ≠ idx .dex ∧
    idx .tok ≠ idx .state ∧ idx .tok ≠ idx .dex ∧
    idx .mint ≠ idx .state ∧ idx .mint ≠ idx .dex := by
  cases isReward with
  | false =>
    simp only [payoutSlotIdx, Bool.false_eq_true, ↓reduceIte, ne_eq, Fin.mk.injEq,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
    decide
  | true =>
    simp only [payoutSlotIdx, ↓reduceIte, ne_eq, Fin.mk.injEq,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
    decide

/-! ### 2. Real `Percolator.Core.dispatch` Routing Under Any `hCpi` -/

private theorem validInput_of_mem_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    {st : SvmState} (hMem : st.mem = b.sPre.mem) :
    ValidSerializedInput st ACC_MEM_LO b.specs (UInt64.ofNat ix.size) :=
  { aboveAccLo := b.validInput.aboveAccLo
    noWrap := b.validInput.noWrap
    lenLt64 := b.validInput.lenLt64
    numAccsEq := by simpa [SvmState.readU64, SvmState.readU32, hMem] using b.validInput.numAccsEq
    slotsValid := fun k hk => by
      have hA := b.validInput.slotsValid k hk
      simpa [ValidAccSlot, SvmState.readU8, SvmState.readU64, SvmState.readU32, readPubkey, hMem] using hA
    ixLenEq := by simpa [SvmState.readU64, SvmState.readU32, hMem] using b.validInput.ixLenEq }

theorem dispatch_route_mem {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix)
    {st : SvmState} (hMem : st.mem = (canonical hB pid).sPre.mem) (hPos : 0 < ix.size) :
    Percolator.Core.dispatch ACC_MEM_LO st =
      route (byteArrayRead ix 0) ACC_MEM_LO st := by
  let b := canonical hB pid
  have hV := validInput_of_mem_eq b hMem
  have hParse := hV.parseIxOnly_valid
  have hIxLen : (UInt64.ofNat ix.size).toNat = ix.size := b.ixSlice_len_toNat
  have hDisp := dispatch_eq_route (s := st) (s1 := st)
    (ix := { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size })
    (hParse := hParse) (by
      change 1 ≤ (UInt64.ofNat ix.size).toNat
      rw [hIxLen]
      exact hPos)
  have hByte : st.readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8) = byteArrayRead ix 0 := by
    change st.mem (afterAccsPtr ACC_MEM_LO b.specs + 8) = _
    rw [hMem]
    have hb := serializeTx_ix_byte c ms sg ix pid hB.2.2 hPos
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at hb
    exact hb
  rw [hDisp, hByte]

private theorem unpack7_route_payout {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    (hLen : 7 ≤ ms.length) (isReward : Bool)
    (hNd : ∀ j : VaultSlot, b.nonDup (payoutSlotIdx isReward hLen j) = true)
    {st : SvmState} (hMem : st.mem = b.sPre.mem)
    (authOff stateBucketOff dexBucketOff : UInt64) (allowZeroAll : Bool) :
    (if isReward then runReward7 else runVault7)
      (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll) ACC_MEM_LO st =
      (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).run (pure 0)
        (Query.slotCursor b (payoutSlotIdx isReward hLen)) st := by
  have hV := validInput_of_mem_eq b hMem
  have hSpecsLen : b.specs.length = ms.length := txAccSpecs_length c ms sg
  have hP7 := hV.parse7_valid (hSpecsLen.symm ▸ hLen)
  have hMarker : ∀ (j : VaultSlot),
      rawLoadU8 (b.slotPtr (payoutSlotIdx isReward hLen j).val) st = .ok ABI.nonDupMarker st := fun j => by
    have hi := (b.slot_info (hNd j)).2.2.1
    change SvmStep.ok (st.mem _) st = _
    rw [hMem, hi]
  have hUnp7 : unpack7 ACC_MEM_LO PErr.aliasedAccounts st =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4,
        b.slotPtr 5, b.slotPtr 6,
        { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size }, b.progIdPtr) st := by
    have hNdNat : ∀ k (hk : k < 7), rawLoadU8 (accPtr ACC_MEM_LO b.specs k) st = .ok ABI.nonDupMarker st := by
      intro k hk
      cases isReward with
      | false =>
        match k with
        | 0 => exact hMarker .dex
        | 1 => exact hMarker .state
        | 2 => exact hMarker .auth
        | 3 => exact hMarker .tok
        | 4 => exact hMarker .mint
        | 5 => exact hMarker .vault
        | 6 => exact hMarker .tokProg
      | true =>
        match k with
        | 0 => exact hMarker .dex
        | 1 => exact hMarker .state
        | 2 => exact hMarker .auth
        | 3 => exact hMarker .mint
        | 4 => exact hMarker .vault
        | 5 => exact hMarker .tok
        | 6 => exact hMarker .tokProg
    unfold unpack7 Input.parseStrict7
    rw [bind_ok hP7]
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.require,
      AccountView.requireNonDup,
      hNdNat 0 (by decide), hNdNat 1 (by decide), hNdNat 2 (by decide), hNdNat 3 (by decide),
      hNdNat 4 (by decide), hNdNat 5 (by decide), hNdNat 6 (by decide), BEq.rfl, ↓reduceIte]
    rfl
  cases isReward with
  | false =>
    change runVault7 (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll) ACC_MEM_LO st = _
    unfold runVault7 VaultTransferAccs.unpack
    have hUnpV : (do
        let __x ← unpack7 ACC_MEM_LO PErr.aliasedAccounts
        match __x with
          | (a0, a1, a2, a3, a4, a5, a6, ixS, pid) => Pure.pure (a0, a1, a2, a3, a4, a5, a6, ixS, pid)) st =
        .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4,
          b.slotPtr 5, b.slotPtr 6,
          { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size }, b.progIdPtr) st := by
      rw [bind_ok hUnp7]
      rfl
    rw [bind_ok hUnpV]
    dsimp only
    congr 2
    funext j
    cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  | true =>
    change runReward7 (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll) ACC_MEM_LO st = _
    unfold runReward7 RewardTransferAccs.unpack
    have hUnpR : (do
        let __x ← unpack7 ACC_MEM_LO PErr.aliasedAccounts
        match __x with
          | (a0, a1, a2, a3, a4, a5, a6, ixS, pid) => Pure.pure (a0, a1, a2, a3, a4, a5, a6, ixS, pid)) st =
        .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4,
          b.slotPtr 5, b.slotPtr 6,
          { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size }, b.progIdPtr) st := by
      rw [bind_ok hUnp7]
      rfl
    rw [bind_ok hUnpR]
    dsimp only
    congr 2
    funext j
    cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

/-! ### 3. Dynamic Token-2022 Bridge (`payoutHandler.run = payoutEffHandler.run` under `hChain`) -/

private theorem runSplTransfer2022_eq_run_of_chain {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} (allowKyc : Bool)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : VaultSlot → Fin ms.length)
    {dirty : List (Fin ms.length)} {mid : SvmState} {v : PayoutRead}
    {res : UInt64 × UInt64 × UInt64}
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots (dirty.map Fin.val)))
    (hNd : ∀ j : VaultSlot, b.nonDup (idx j) = true)
    (hCleanSrc : idx .vault ∉ dirty) (hCleanDst : idx .tok ∉ dirty) (hCleanMint : idx .mint ∉ dirty)
    (hChain : SplChainPreDynSelfAuth payoutSplCall allowKyc (Query.inputs c ms sg ix pid idx) v pid) :
    CpiEffect.runSplTransfer2022 payoutSplCall allowKyc v res (Query.slotCursor b idx) mid =
      payoutSplCall.run v res (Query.slotCursor b idx) mid := by
  have hReqS_D_M : (requireTokenAccount2022 (b.slotPtr (idx .vault).val) (b.slotPtr (idx .tokProg).val)) mid =
      .ok () mid ∧
      (requireTokenAccount2022 (b.slotPtr (idx .tok).val) (b.slotPtr (idx .tokProg).val)) mid = .ok () mid ∧
      requireSafeCollateralMint (b.slotPtr (idx .mint).val) (b.slotPtr (idx .tokProg).val) v.decimals allowKyc
        Err.illegalOwner Err.invalidAccountData Err.uninitializedAccount Err.invalidArgument mid = .ok () mid := by
    rcases hChain with ⟨hV1, hFrz⟩ | h22
    · have hTokMid : accKey mid (b.slotPtr (idx .tokProg).val) = splTokenProgId :=
        (slot_key_mid b (hNd .tokProg) hPre).trans hV1.tokKey
      have hV1Tok : ∀ (s : VaultSlot), (b.acct (idx s)).owner = splTokenProgId → (b.acct (idx s)).data.size = 165 →
          (requireTokenAccount2022 (b.slotPtr (idx s).val) (b.slotPtr (idx .tokProg).val)) mid = .ok () mid :=
        fun s hOwn hSz => requireTokenAccount2022_ok_iff.mpr ⟨rfl,
          ((slot_owner_mid b (hNd s) hPre).trans hOwn).trans hTokMid.symm,
          Or.inl ((slot_dataLen_mid b (hNd s) hPre).trans (congrArg UInt64.ofNat hSz))⟩
      have hMintSz : (b.acct (idx .mint)).data.size = 82 := hV1.mintSz
      refine ⟨hV1Tok .vault hV1.srcOwn hV1.srcSz, hV1Tok .tok hV1.dstOwn hV1.dstSz,
        requireSafeCollateralMint_base82_ok (allowKyc := allowKyc)
          (((slot_owner_mid b (hNd .mint) hPre).trans hV1.mintOwn).trans hTokMid.symm)
          ((slot_dataLen_mid b (hNd .mint) hPre).trans (congrArg UInt64.ofNat hMintSz))
          ((clean_slot_mem_eq b (hNd .mint) hCleanMint hPre 45 (by omega)).trans hV1.mintInit)
          ((clean_slot_mem_eq b (hNd .mint) hCleanMint hPre 44 (by omega)).trans hV1.mintDec)
          (hFrz.elim Or.inl fun h0 =>
            Or.inr ((clean_slot_u32 b (hNd .mint) hCleanMint hPre (off := 46) (by omega)).trans h0))⟩
    · have hTokMid : accKey mid (b.slotPtr (idx .tokProg).val) = splToken2022ProgId :=
        (slot_key_mid b (hNd .tokProg) hPre).trans h22.tokKey
      have h22Tok : ∀ (s : VaultSlot), idx s ∉ dirty →
          (b.acct (idx s)).owner = splToken2022ProgId → ChainAcct2022Layout (b.acct (idx s)) →
          (requireTokenAccount2022 (b.slotPtr (idx s).val) (b.slotPtr (idx .tokProg).val)) mid = .ok () mid := by
        intro s hCl hOwn hLay
        refine requireTokenAccount2022_ok_iff.mpr ⟨rfl,
          ((slot_owner_mid b (hNd s) hPre).trans hOwn).trans hTokMid.symm, ?_⟩
        rcases hLay with h165 | ⟨h170, hTp, _, _⟩
        · exact Or.inl ((slot_dataLen_mid b (hNd s) hPre).trans (congrArg UInt64.ofNat h165))
        · have hLen170 : mid.readU64 (b.slotPtr (idx s).val + ABI.accDataLenOffset) = 170 :=
            (slot_dataLen_mid b (hNd s) hPre).trans (congrArg UInt64.ofNat h170)
          have hTpMid : mid.readU8 (AccountView.dataPtr (b.slotPtr (idx s).val) + ACCOUNT_TYPE_OFF) =
              ACCT_TYPE_ACCOUNT :=
            (clean_slot_mem_eq b (hNd s) hCl hPre 165 (by
              have hSzS : (b.acct (idx s)).data.size = 170 := h170
              omega)).trans hTp
          exact Or.inr ⟨hTokMid,
            by
              rw [hLen170]
              decide,
            by
              rw [hLen170]
              decide,
            hTpMid⟩
      have hMintSz : (b.acct (idx .mint)).data.size = 82 := h22.mintSz
      refine ⟨h22Tok .vault hCleanSrc h22.srcOwn h22.srcLayout, h22Tok .tok hCleanDst h22.dstOwn h22.dstLayout,
        requireSafeCollateralMint_base82_ok (allowKyc := allowKyc)
          (((slot_owner_mid b (hNd .mint) hPre).trans h22.mintOwn).trans hTokMid.symm)
          ((slot_dataLen_mid b (hNd .mint) hPre).trans (congrArg UInt64.ofNat hMintSz))
          ((clean_slot_mem_eq b (hNd .mint) hCleanMint hPre 45 (by omega)).trans h22.mintInit)
          ((clean_slot_mem_eq b (hNd .mint) hCleanMint hPre 44 (by omega)).trans h22.mintDec)
          (by
            rcases h22.mintFrzOpt with h0 | ⟨hKyc, _⟩
            · exact Or.inr ((clean_slot_u32 b (hNd .mint) hCleanMint hPre (off := 46) (by omega)).trans h0)
            · exact Or.inl hKyc)⟩
  show ((requireTokenAccount2022 (b.slotPtr (idx .vault).val) (b.slotPtr (idx .tokProg).val)) >>= fun _ =>
    (requireTokenAccount2022 (b.slotPtr (idx .tok).val) (b.slotPtr (idx .tokProg).val)) >>= fun _ =>
    requireSafeCollateralMint (b.slotPtr (idx .mint).val) (b.slotPtr (idx .tokProg).val) v.decimals allowKyc
      Err.illegalOwner Err.invalidAccountData Err.uninitializedAccount Err.invalidArgument >>= fun _ =>
    payoutSplCall.run v res (Query.slotCursor b idx)) mid =
    payoutSplCall.run v res (Query.slotCursor b idx) mid
  rw [bind_ok hReqS_D_M.1, bind_ok hReqS_D_M.2.1, bind_ok hReqS_D_M.2.2]

private theorem wordStores_eq_cont (ptr : Ptr) (fs : Contract.Words) (cont : SolanaM Unit) (s : SvmState) :
    wordStores ptr fs cont s = cont (Contract.writeWords ptr s fs) := by
  induction fs generalizing s with
  | nil => rfl
  | cons f rest ih => exact ih _

private theorem payoutHandler_run_eq_eff_run {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (authOff stateBucketOff dexBucketOff : UInt64) (allowZeroAll allowKyc isReward : Bool)
    (hAuthFit : authOff.toNat + 32 ≤ Market.size.toNat)
    (hStFit : stateBucketOff.toNat + 8 ≤ Market.size.toNat)
    (hDexBFit : dexBucketOff.toNat + 8 ≤ Dex.size.toNat)
    (b : TxSlotBundle c ms sg ix pid ms.length) (hLen : 7 ≤ ms.length)
    (hNd : ∀ j : VaultSlot, b.nonDup (payoutSlotIdx isReward hLen j) = true)
    {st : SvmState} (hMem : st.mem = b.sPre.mem)
    (hChain : ∀ v res fs₁ fs₂,
      (payoutEffHandler authOff stateBucketOff dexBucketOff allowZeroAll allowKyc).eval
        (Query.inputs c ms sg ix pid (payoutSlotIdx isReward hLen)) 0 = .ok (v, res, fs₁, fs₂) →
      SplChainPreDynSelfAuth payoutSplCall allowKyc
        (Query.inputs c ms sg ix pid (payoutSlotIdx isReward hLen)) v pid) :
    let idx := payoutSlotIdx isReward hLen
    let cur := Query.slotCursor b idx
    (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll).run (pure 0) cur st =
      (payoutEffHandler authOff stateBucketOff dexBucketOff allowZeroAll allowKyc).toCpiUpdate2.run
        (pure 0) cur st := by
  intro idx cur
  let x := Query.inputs c ms sg ix pid idx
  let p := payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll
  let e := payoutEffHandler authOff stateBucketOff dexBucketOff allowZeroAll allowKyc
  have hPacket : cur.ix.len.toNat = x.ix.size := b.ixSlice_len_toNat
  have hReads : 9 ≤ x.ix.size → Query.Decodes 9 x cur st := fun h9 =>
    Query.decodeSlots b idx hNd (fun z _ => congrFun hMem z) h9
  have hBndP := payoutHandler_bounded authOff stateBucketOff dexBucketOff allowZeroAll hAuthFit hStFit hDexBFit
  have hBndE := payoutEffHandler_bounded authOff stateBucketOff dexBucketOff allowZeroAll allowKyc
    hAuthFit hStFit hDexBFit
  have hSafeE : SafeDistinct e.toCpiUpdate2 :=
    payoutHandler_safeDistinct authOff stateBucketOff dexBucketOff allowZeroAll hStFit hDexBFit
  have hPerfP := p.performs hBndP hPacket hReads (rfl : (pure (0 : UInt64) : SolanaM UInt64) st = .ok 0 st)
  have hPerfE := e.toCpiUpdate2.performs hBndE hPacket hReads
    (rfl : (pure (0 : UInt64) : SolanaM UInt64) st = .ok 0 st)
  have hEvalEq : e.toCpiUpdate2.eval x 0 = p.eval x 0 := rfl
  cases hEv : p.eval x 0 with
  | error err =>
    have enough : decide (cur.ix.len ≥ 9) = true ↔ 9 ≤ x.ix.size := by
      rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, hPacket]
      rfl
    by_cases hIx : 9 ≤ x.ix.size
    · have hReq : decide (cur.ix.len ≥ 9) = true := enough.mpr hIx
      have hRdV := p.read.valid (hReads hIx) (hBndP x hIx)
      unfold Query.CpiUpdate2.run
      dsimp only [p, e, payoutEffHandler, VerifiedCpiEffectHandler.toCpiUpdate2,
        VerifiedCpiEffectHandler.toCpiHandler, VerifiedCpiHandler2.toCpiUpdate2]
      simp only [SolanaM.require, hReq, ↓reduceIte, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure]
      change (p.read.run cur >>= fun a => (p.compute a 0).run >>= fun b => _) st =
        (p.read.run cur >>= fun a => (p.compute a 0).run >>= fun b => _) st
      simp only [Bind.bind, SolanaM.bind, hRdV]
      cases hR : p.read.eval x with
      | error eR => rfl
      | ok a =>
        simp only [Query.result, Query.Scalar.valid]
        cases hC : (p.compute a 0).eval with
        | error eC => rfl
        | ok res =>
          exfalso
          have hOk : p.eval x 0 = .ok (a, res, (p.fields₁ a 0 res).words, (p.fields₂ a 0 res).words) :=
            (p.eval_ok x 0 a res _ _).mpr ⟨hIx, hR, hC, rfl, rfl⟩
          rw [hEv] at hOk
          cases hOk
    · have hReq : decide (cur.ix.len ≥ 9) = false := Bool.eq_false_iff.mpr (mt enough.mp hIx)
      unfold Query.CpiUpdate2.run
      simp only [SolanaM.require, hReq, Bool.false_eq_true, ↓reduceIte, Bind.bind, SolanaM.bind, SolanaM.fail]
  | ok tup =>
    rcases tup with ⟨v, res, fs₁, fs₂⟩
    rw [hEv] at hPerfP
    have hEvE : e.toCpiUpdate2.eval x 0 = .ok (v, res, fs₁, fs₂) := hEvalEq.trans hEv
    rw [hEvE] at hPerfE
    rw [hPerfP, hPerfE]
    obtain ⟨hNeTarget, _, hClS1, hClS2, hClD1, hClD2, hClM1, hClM2⟩ := payoutSlotIdx_geom isReward hLen
    have hKeyNe : x.key .state ≠ x.key .dex := b.key_ne hNeTarget (hNd .state) (hNd .dex)
    obtain ⟨_, _, hFit₁, _, _, hFit₂⟩ := hSafeE x 0 v res fs₁ fs₂ hKeyNe hEvE
    have hWMem : MemStackOr b.sPre st (fun _ => False) := fun z _ => congrFun hMem z
    obtain ⟨hPreMid, _⟩ := midState_memStackOr_gen e.toCpiUpdate2 b idx hNd hWMem hFit₁ hFit₂
    have hClean : ∀ {k : VaultSlot}, idx k ≠ idx .state → idx k ≠ idx .dex →
        idx k ∉ [idx .state, idx .dex] := fun h1 h2 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (hEq | hEq)
      · exact h1 hEq
      · exact h2 hEq
    have hMidEq : ∀ {f g : SolanaM Unit},
        f (e.toCpiUpdate2.midState b idx st fs₁ fs₂) = g (e.toCpiUpdate2.midState b idx st fs₁ fs₂) →
        wordStores (cur.slot .state).dataPtr fs₁ (wordStores (cur.slot .dex).dataPtr fs₂ f) st =
          wordStores (cur.slot .state).dataPtr fs₁ (wordStores (cur.slot .dex).dataPtr fs₂ g) st := by
      intro f g hEq
      rw [wordStores_eq_cont, wordStores_eq_cont, wordStores_eq_cont, wordStores_eq_cont]
      exact hEq
    apply hMidEq
    have hCh := hChain v res fs₁ fs₂ hEvE
    symm
    exact runSplTransfer2022_eq_run_of_chain allowKyc b idx hPreMid hNd
      (hClean hClS1 hClS2) (hClean hClD1 hClD2) (hClean hClM1 hClM2) hCh

/-! ### 4. Generic `#34` Self-Authority Forward + Backward (`iff`) Theorems Over REAL `Core.dispatch` -/

private theorem payoutSlotIdx_lt7 (isReward : Bool) {n : Nat} (h : 7 ≤ n) (j : VaultSlot) :
    (payoutSlotIdx isReward h j).val < 7 := by
  cases isReward with
  | false =>
    cases j with
    | dex => simp [payoutSlotIdx]
    | state => simp [payoutSlotIdx]
    | auth => simp [payoutSlotIdx]
    | tok => simp [payoutSlotIdx]
    | mint => simp [payoutSlotIdx]
    | vault => simp [payoutSlotIdx]
    | tokProg => simp [payoutSlotIdx]
  | true =>
    cases j with
    | dex => simp [payoutSlotIdx]
    | state => simp [payoutSlotIdx]
    | auth => simp [payoutSlotIdx]
    | tok => simp [payoutSlotIdx]
    | mint => simp [payoutSlotIdx]
    | vault => simp [payoutSlotIdx]
    | tokProg => simp [payoutSlotIdx]

/-- Generic `#34` self-authority SPL Token v1 `iff` over REAL `Percolator.Core.dispatch`
    with `StrictInput.Prefix 7` (works under BOTH `defaultCpiHandler` and `token2022CpiHandler`). -/
theorem payout_splV1_prefix_iff {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (op : UInt8) (authOff stateBucketOff dexBucketOff : UInt64) (allowZeroAll isReward : Bool)
    (hAuthFit : authOff.toNat + 32 ≤ Market.size.toNat)
    (hStFit : stateBucketOff.toNat + 8 ≤ Market.size.toNat)
    (hDexBFit : dexBucketOff.toNat + 8 ≤ Dex.size.toNat)
    (hRouteOp : ∀ s, route op ACC_MEM_LO s =
      (if isReward then runReward7 else runVault7)
        (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll) ACC_MEM_LO s)
    (hLen : 7 ≤ ms.length) (S : StrictInput.Prefix 7 c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op)
    {hCpi : VerifyCpiHandler} (hHand : hCpi = defaultCpiHandler ∨ hCpi = token2022CpiHandler)
    {pda : Pubkey → Pubkey → Prop}
    (hPda : ∀ a k, payoutSplCall.auth.pdaPred
      (Query.inputs c ms sg ix pid (payoutSlotIdx isReward hLen)) a pid k → pda pid k)
    (hChain : ∀ v res fs₁ fs₂,
      (payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll).eval
        (Query.inputs c ms sg ix pid (payoutSlotIdx isReward hLen)) 0 = .ok (v, res, fs₁, fs₂) →
      SplChainPreV1SelfAuth payoutSplCall
        (Query.inputs c ms sg ix pid (payoutSlotIdx isReward hLen)) v pid) :
    let idx := payoutSlotIdx isReward hLen
    let x := Query.inputs c ms sg ix pid idx
    let h := payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll
    let s : Scope := ⟨pid, ms, sg⟩
    let st := serializeTxWithCpi c ms sg ix pid hCpi
    let r := Percolator.Core.dispatch ACC_MEM_LO st
    let P := SplModelPred h payoutSplCall x 0 s pda
    (Contract.succeeded r = true ↔ P) ∧
    (Contract.succeeded r = false ↔ ¬ P) ∧
    (¬ P → (commitStep c s r).accts = c.accts) ∧
    (P → (commitStep c s r).accts = (h.splModel payoutSplCall x 0 c.acctOrEmpty).commit s c) := by
  let idx := payoutSlotIdx isReward hLen
  let h := payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll
  let st := serializeTxWithCpi c ms sg ix pid hCpi
  have hMem : st.mem = S.slots.sPre.mem := rfl
  have hNd : ∀ j : VaultSlot, S.slots.nonDup (idx j) = true := fun j =>
    S.full (idx j) (payoutSlotIdx_lt7 isReward hLen j)
  obtain ⟨hNeTarget, hNodup4, hClS1, hClS2, hClD1, hClD2, hClM1, hClM2⟩ := payoutSlotIdx_geom isReward hLen
  have hRoute : Percolator.Core.dispatch ACC_MEM_LO st =
      h.toCpiUpdate2.run (pure 0) (Query.slotCursor S.slots idx) st := by
    rw [dispatch_route_mem S.bounds hMem hPos, hOp, hRouteOp st,
      unpack7_route_payout S.slots hLen isReward hNd hMem authOff stateBucketOff dexBucketOff allowZeroAll]
    rfl
  exact verifiedCpiHandler2_spl_selfAuth_iff h payoutSplCall rfl rfl
    (payoutHandler_safeDistinct authOff stateBucketOff dexBucketOff allowZeroAll hStFit hDexBFit)
    (payoutV1Handler_bounded authOff stateBucketOff dexBucketOff allowZeroAll hAuthFit hStFit hDexBFit)
    S.slots idx hMem 0 (fwd_pure st 0) hRoute hHand rfl rfl rfl
    (show (0 : Nat) ≤ MAX_TX_DATA_ALLOC.toNat by decide) rfl
    (show pubkeyToBytes splTokenProgId ∉ ([] : List (List UInt8)) by simp)
    (show payoutSplCall.auth.minStack + 1 ≤ STACK_MEM_HI.toNat by decide)
    (show STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat from Nat.le_refl _)
    hNd hNeTarget (List.nodup_cons.mp hNodup4).2
    hClS1 hClS2 hClD1 hClD2 hClM1 hClM2 hPda trivial hChain

/-- Generic `#34` self-authority SPL Token v1 `iff` over REAL `Percolator.Core.dispatch`
    (works under BOTH `defaultCpiHandler` and `token2022CpiHandler`!). -/
theorem payout_splV1_selfAuth_iff {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (op : UInt8) (authOff stateBucketOff dexBucketOff : UInt64) (allowZeroAll isReward : Bool)
    (hAuthFit : authOff.toNat + 32 ≤ Market.size.toNat)
    (hStFit : stateBucketOff.toNat + 8 ≤ Market.size.toNat)
    (hDexBFit : dexBucketOff.toNat + 8 ≤ Dex.size.toNat)
    (hRouteOp : ∀ s, route op ACC_MEM_LO s =
      (if isReward then runReward7 else runVault7)
        (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll) ACC_MEM_LO s)
    (hLen : 7 ≤ ms.length) (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op)
    {hCpi : VerifyCpiHandler} (hHand : hCpi = defaultCpiHandler ∨ hCpi = token2022CpiHandler)
    {pda : Pubkey → Pubkey → Prop}
    (hPda : ∀ a k, payoutSplCall.auth.pdaPred
      (Query.inputs c ms sg ix pid (payoutSlotIdx isReward hLen)) a pid k → pda pid k)
    (hChain : ∀ v res fs₁ fs₂,
      (payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll).eval
        (Query.inputs c ms sg ix pid (payoutSlotIdx isReward hLen)) 0 = .ok (v, res, fs₁, fs₂) →
      SplChainPreV1SelfAuth payoutSplCall
        (Query.inputs c ms sg ix pid (payoutSlotIdx isReward hLen)) v pid) :
    let idx := payoutSlotIdx isReward hLen
    let x := Query.inputs c ms sg ix pid idx
    let h := payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll
    let s : Scope := ⟨pid, ms, sg⟩
    let st := serializeTxWithCpi c ms sg ix pid hCpi
    let r := Percolator.Core.dispatch ACC_MEM_LO st
    let P := SplModelPred h payoutSplCall x 0 s pda
    (Contract.succeeded r = true ↔ P) ∧
    (Contract.succeeded r = false ↔ ¬ P) ∧
    (¬ P → (commitStep c s r).accts = c.accts) ∧
    (P → (commitStep c s r).accts = (h.splModel payoutSplCall x 0 c.acctOrEmpty).commit s c) :=
  payout_splV1_prefix_iff op authOff stateBucketOff dexBucketOff allowZeroAll isReward
    hAuthFit hStFit hDexBFit hRouteOp hLen (StrictInput.Prefix.ofLocal 7 S) hPos hOp hHand hPda hChain

/-- Generic `#34` self-authority dynamic SPL v1 ∨ Token-2022 165B / 170B `ImmutableOwner` ATA
    `iff` over REAL `Percolator.Core.dispatch` with `StrictInput.Prefix 7` under
    `token2022CpiHandler`! -/
theorem payout_splDyn2022_prefix_iff {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (op : UInt8) (authOff stateBucketOff dexBucketOff : UInt64) (allowZeroAll allowKyc isReward : Bool)
    (hAuthFit : authOff.toNat + 32 ≤ Market.size.toNat)
    (hStFit : stateBucketOff.toNat + 8 ≤ Market.size.toNat)
    (hDexBFit : dexBucketOff.toNat + 8 ≤ Dex.size.toNat)
    (hRouteOp : ∀ s, route op ACC_MEM_LO s =
      (if isReward then runReward7 else runVault7)
        (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll) ACC_MEM_LO s)
    (hLen : 7 ≤ ms.length) (S : StrictInput.Prefix 7 c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op)
    {pda : Pubkey → Pubkey → Prop}
    (hPda : ∀ a k, payoutSplCall.auth.pdaPred
      (Query.inputs c ms sg ix pid (payoutSlotIdx isReward hLen)) a pid k → pda pid k)
    (hChain : ∀ v res fs₁ fs₂,
      (payoutEffHandler authOff stateBucketOff dexBucketOff allowZeroAll allowKyc).eval
        (Query.inputs c ms sg ix pid (payoutSlotIdx isReward hLen)) 0 = .ok (v, res, fs₁, fs₂) →
      SplChainPreDynSelfAuth payoutSplCall allowKyc
        (Query.inputs c ms sg ix pid (payoutSlotIdx isReward hLen)) v pid) :
    let idx := payoutSlotIdx isReward hLen
    let x := Query.inputs c ms sg ix pid idx
    let h := payoutEffHandler authOff stateBucketOff dexBucketOff allowZeroAll allowKyc
    let s : Scope := ⟨pid, ms, sg⟩
    let st := serializeTxWithCpi c ms sg ix pid token2022CpiHandler
    let r := Percolator.Core.dispatch ACC_MEM_LO st
    let P := SplModelPred h.toCpiHandler payoutSplCall x 0 s pda
    (Contract.succeeded r = true ↔ P) ∧
    (Contract.succeeded r = false ↔ ¬ P) ∧
    (¬ P → (commitStep c s r).accts = c.accts) ∧
    (P → (commitStep c s r).accts = (h.model x 0 c.acctOrEmpty).commit s c) := by
  let idx := payoutSlotIdx isReward hLen
  let h := payoutEffHandler authOff stateBucketOff dexBucketOff allowZeroAll allowKyc
  let st := serializeTxWithCpi c ms sg ix pid token2022CpiHandler
  have hMem : st.mem = S.slots.sPre.mem := rfl
  have hNd : ∀ j : VaultSlot, S.slots.nonDup (idx j) = true := fun j =>
    S.full (idx j) (payoutSlotIdx_lt7 isReward hLen j)
  obtain ⟨hNeTarget, hNodup4, hClS1, hClS2, hClD1, hClD2, hClM1, hClM2⟩ := payoutSlotIdx_geom isReward hLen
  have hRoute : Percolator.Core.dispatch ACC_MEM_LO st =
      h.toCpiUpdate2.run (pure 0) (Query.slotCursor S.slots idx) st := by
    rw [dispatch_route_mem S.bounds hMem hPos, hOp, hRouteOp st,
      unpack7_route_payout S.slots hLen isReward hNd hMem authOff stateBucketOff dexBucketOff allowZeroAll]
    exact payoutHandler_run_eq_eff_run authOff stateBucketOff dexBucketOff allowZeroAll allowKyc isReward
      hAuthFit hStFit hDexBFit S.slots hLen hNd hMem hChain
  exact verifiedCpiEffect_splDyn_selfAuth_iff h payoutSplCall allowKyc rfl rfl
    (payoutHandler_safeDistinct authOff stateBucketOff dexBucketOff allowZeroAll hStFit hDexBFit)
    (payoutEffHandler_bounded authOff stateBucketOff dexBucketOff allowZeroAll allowKyc
      hAuthFit hStFit hDexBFit)
    S.slots idx hMem 0 (fwd_pure st 0) hRoute rfl rfl rfl rfl
    (show (0 : Nat) ≤ MAX_TX_DATA_ALLOC.toNat by decide) rfl
    (show pubkeyToBytes splTokenProgId ∉ ([] : List (List UInt8)) by simp)
    (show pubkeyToBytes splToken2022ProgId ∉ ([] : List (List UInt8)) by simp)
    (show payoutSplCall.auth.minStack + 1 ≤ STACK_MEM_HI.toNat by decide)
    (show STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat from Nat.le_refl _)
    hNd hNeTarget hNodup4
    hClS1 hClS2 hClD1 hClD2 hClM1 hClM2 hPda trivial hChain

/-- Generic `#34` self-authority dynamic SPL v1 ∨ Token-2022 165B / 170B `ImmutableOwner` ATA
    `iff` over REAL `Percolator.Core.dispatch` under `token2022CpiHandler`! -/
theorem payout_splDyn2022_selfAuth_iff {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (op : UInt8) (authOff stateBucketOff dexBucketOff : UInt64) (allowZeroAll allowKyc isReward : Bool)
    (hAuthFit : authOff.toNat + 32 ≤ Market.size.toNat)
    (hStFit : stateBucketOff.toNat + 8 ≤ Market.size.toNat)
    (hDexBFit : dexBucketOff.toNat + 8 ≤ Dex.size.toNat)
    (hRouteOp : ∀ s, route op ACC_MEM_LO s =
      (if isReward then runReward7 else runVault7)
        (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll) ACC_MEM_LO s)
    (hLen : 7 ≤ ms.length) (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op)
    {pda : Pubkey → Pubkey → Prop}
    (hPda : ∀ a k, payoutSplCall.auth.pdaPred
      (Query.inputs c ms sg ix pid (payoutSlotIdx isReward hLen)) a pid k → pda pid k)
    (hChain : ∀ v res fs₁ fs₂,
      (payoutEffHandler authOff stateBucketOff dexBucketOff allowZeroAll allowKyc).eval
        (Query.inputs c ms sg ix pid (payoutSlotIdx isReward hLen)) 0 = .ok (v, res, fs₁, fs₂) →
      SplChainPreDynSelfAuth payoutSplCall allowKyc
        (Query.inputs c ms sg ix pid (payoutSlotIdx isReward hLen)) v pid) :
    let idx := payoutSlotIdx isReward hLen
    let x := Query.inputs c ms sg ix pid idx
    let h := payoutEffHandler authOff stateBucketOff dexBucketOff allowZeroAll allowKyc
    let s : Scope := ⟨pid, ms, sg⟩
    let st := serializeTxWithCpi c ms sg ix pid token2022CpiHandler
    let r := Percolator.Core.dispatch ACC_MEM_LO st
    let P := SplModelPred h.toCpiHandler payoutSplCall x 0 s pda
    (Contract.succeeded r = true ↔ P) ∧
    (Contract.succeeded r = false ↔ ¬ P) ∧
    (¬ P → (commitStep c s r).accts = c.accts) ∧
    (P → (commitStep c s r).accts = (h.model x 0 c.acctOrEmpty).commit s c) :=
  payout_splDyn2022_prefix_iff op authOff stateBucketOff dexBucketOff allowZeroAll allowKyc isReward
    hAuthFit hStFit hDexBFit hRouteOp hLen (StrictInput.Prefix.ofLocal 7 S) hPos hOp hPda hChain

private theorem commitStep_default_eq_runCore (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) :
    (commitStep c ⟨pid, ms, sg⟩
      (Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid))).accts =
      (runCore c pid ms sg ix).accts := by
  unfold commitStep runCore executeChainTxn
  dsimp only
  cases Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok u _ =>
    cases u
    rfl
  | err _ _ => rfl

/-! ### 5. Per-Opcode Headlines Over REAL `Percolator.Core.dispatch` (Ops 9, 25, 21) -/

/-- Op 9 (`WithdrawInsurance`): exact SPL Token v1 forward + backward (`iff`) promise. -/
theorem withdrawInsurance_splV1_iff :
    PayoutSplV1Iff IxOp.withdrawInsurance Market.insuranceAuthOff Market.insuranceOff
      Dex.totalInsuranceOff false false := by
  intro c pid ms sg ix hLen pda S hPos hOp idx x h hPda hPre
  simpa only [coreOk, serializeTxWithCpi_default, commitStep_default_eq_runCore] using
    payout_splV1_selfAuth_iff IxOp.withdrawInsurance Market.insuranceAuthOff Market.insuranceOff
      Dex.totalInsuranceOff false false (by decide) (by decide) (by decide) (fun _ => rfl)
      hLen S hPos hOp (Or.inl rfl) hPda hPre

/-- Op 25 (`WithdrawBuffer`): exact SPL Token v1 forward + backward (`iff`) promise. -/
theorem withdrawBuffer_splV1_iff :
    PayoutSplV1Iff IxOp.withdrawBuffer Market.bufferAuthOff Market.bufferOff
      Dex.totalBufferOff false false := by
  intro c pid ms sg ix hLen pda S hPos hOp idx x h hPda hPre
  simpa only [coreOk, serializeTxWithCpi_default, commitStep_default_eq_runCore] using
    payout_splV1_selfAuth_iff IxOp.withdrawBuffer Market.bufferAuthOff Market.bufferOff
      Dex.totalBufferOff false false (by decide) (by decide) (by decide) (fun _ => rfl)
      hLen S hPos hOp (Or.inl rfl) hPda hPre

/-- Op 21 (`ClaimReward`): exact SPL Token v1 forward + backward (`iff`) promise. -/
theorem claimReward_splV1_iff :
    PayoutSplV1Iff IxOp.claimReward Market.rewardRecipientOff Market.rewardAccruedOff
      Dex.totalRewardsOff true true := by
  intro c pid ms sg ix hLen pda S hPos hOp idx x h hPda hPre
  simpa only [coreOk, serializeTxWithCpi_default, commitStep_default_eq_runCore] using
    payout_splV1_selfAuth_iff IxOp.claimReward Market.rewardRecipientOff Market.rewardAccruedOff
      Dex.totalRewardsOff true true (by decide) (by decide) (by decide) (fun _ => rfl)
      hLen S hPos hOp (Or.inl rfl) hPda hPre

/-- Op 9 (`WithdrawInsurance`): exact dynamic SPL v1 ∨ Token-2022 165B / 170B `ImmutableOwner` ATA
    forward + backward (`iff`) settlement over REAL `Percolator.Core.dispatch` under `token2022CpiHandler`. -/
theorem withdrawInsurance_splDyn2022_iff :
    PayoutSplDyn2022Iff IxOp.withdrawInsurance Market.insuranceAuthOff Market.insuranceOff
      Dex.totalInsuranceOff false false := by
  intro allowKyc c pid ms sg ix hLen pda S hPos hOp idx x h hPda hPre
  exact payout_splDyn2022_selfAuth_iff IxOp.withdrawInsurance Market.insuranceAuthOff Market.insuranceOff
    Dex.totalInsuranceOff false allowKyc false (by decide) (by decide) (by decide)
    (fun _ => rfl) hLen S hPos hOp hPda hPre

/-- Op 25 (`WithdrawBuffer`): exact dynamic SPL v1 ∨ Token-2022 165B / 170B `ImmutableOwner` ATA
    forward + backward (`iff`) settlement over REAL `Percolator.Core.dispatch` under `token2022CpiHandler`. -/
theorem withdrawBuffer_splDyn2022_iff :
    PayoutSplDyn2022Iff IxOp.withdrawBuffer Market.bufferAuthOff Market.bufferOff
      Dex.totalBufferOff false false := by
  intro allowKyc c pid ms sg ix hLen pda S hPos hOp idx x h hPda hPre
  exact payout_splDyn2022_selfAuth_iff IxOp.withdrawBuffer Market.bufferAuthOff Market.bufferOff
    Dex.totalBufferOff false allowKyc false (by decide) (by decide) (by decide)
    (fun _ => rfl) hLen S hPos hOp hPda hPre

/-- Op 21 (`ClaimReward`): exact dynamic SPL v1 ∨ Token-2022 165B / 170B `ImmutableOwner` ATA
    forward + backward (`iff`) settlement over REAL `Percolator.Core.dispatch` under `token2022CpiHandler`. -/
theorem claimReward_splDyn2022_iff :
    PayoutSplDyn2022Iff IxOp.claimReward Market.rewardRecipientOff Market.rewardAccruedOff
      Dex.totalRewardsOff true true := by
  intro allowKyc c pid ms sg ix hLen pda S hPos hOp idx x h hPda hPre
  exact payout_splDyn2022_selfAuth_iff IxOp.claimReward Market.rewardRecipientOff Market.rewardAccruedOff
    Dex.totalRewardsOff true allowKyc true (by decide) (by decide) (by decide)
    (fun _ => rfl) hLen S hPos hOp hPda hPre

/-- Op 9 (`WithdrawInsurance`): pure Token-2022 165B / 170B `ImmutableOwner` ATA `iff` corollary. -/
theorem withdrawInsurance_spl2022_ata170_iff {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (allowKyc : Bool) (hLen : 7 ≤ ms.length)
    (S : LocalTxSetup c ms sg ix pid) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.withdrawInsurance) {pda : Pubkey → Pubkey → Prop}
    (hPda : ∀ a k, payoutSplCall.auth.pdaPred
      (Query.inputs c ms sg ix pid (payoutSlotIdx false hLen)) a pid k → pda pid k)
    (hChain : ∀ v res fs₁ fs₂,
      (payoutEffHandler Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false allowKyc).eval
        (Query.inputs c ms sg ix pid (payoutSlotIdx false hLen)) 0 = .ok (v, res, fs₁, fs₂) →
      SplChainPre2022SelfAuth payoutSplCall allowKyc
        (Query.inputs c ms sg ix pid (payoutSlotIdx false hLen)) v pid) :
    let idx := payoutSlotIdx false hLen
    let x := Query.inputs c ms sg ix pid idx
    let h := payoutEffHandler Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false allowKyc
    let s : Scope := ⟨pid, ms, sg⟩
    let r := Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid token2022CpiHandler)
    let P := SplModelPred h.toCpiHandler payoutSplCall x 0 s pda
    (Contract.succeeded r = true ↔ P) ∧
    (Contract.succeeded r = false ↔ ¬ P) ∧
    (¬ P → (commitStep c s r).accts = c.accts) ∧
    (P → (commitStep c s r).accts = (h.model x 0 c.acctOrEmpty).commit s c) :=
  withdrawInsurance_splDyn2022_iff allowKyc c pid ms sg ix hLen pda S hPos hOp hPda
    (fun v res fs₁ fs₂ hEv => Or.inr (hChain v res fs₁ fs₂ hEv))

/-- Op 25 (`WithdrawBuffer`): pure Token-2022 165B / 170B `ImmutableOwner` ATA `iff` corollary. -/
theorem withdrawBuffer_spl2022_ata170_iff {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (allowKyc : Bool) (hLen : 7 ≤ ms.length)
    (S : LocalTxSetup c ms sg ix pid) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.withdrawBuffer) {pda : Pubkey → Pubkey → Prop}
    (hPda : ∀ a k, payoutSplCall.auth.pdaPred
      (Query.inputs c ms sg ix pid (payoutSlotIdx false hLen)) a pid k → pda pid k)
    (hChain : ∀ v res fs₁ fs₂,
      (payoutEffHandler Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff false allowKyc).eval
        (Query.inputs c ms sg ix pid (payoutSlotIdx false hLen)) 0 = .ok (v, res, fs₁, fs₂) →
      SplChainPre2022SelfAuth payoutSplCall allowKyc
        (Query.inputs c ms sg ix pid (payoutSlotIdx false hLen)) v pid) :
    let idx := payoutSlotIdx false hLen
    let x := Query.inputs c ms sg ix pid idx
    let h := payoutEffHandler Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff false allowKyc
    let s : Scope := ⟨pid, ms, sg⟩
    let r := Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid token2022CpiHandler)
    let P := SplModelPred h.toCpiHandler payoutSplCall x 0 s pda
    (Contract.succeeded r = true ↔ P) ∧
    (Contract.succeeded r = false ↔ ¬ P) ∧
    (¬ P → (commitStep c s r).accts = c.accts) ∧
    (P → (commitStep c s r).accts = (h.model x 0 c.acctOrEmpty).commit s c) :=
  withdrawBuffer_splDyn2022_iff allowKyc c pid ms sg ix hLen pda S hPos hOp hPda
    (fun v res fs₁ fs₂ hEv => Or.inr (hChain v res fs₁ fs₂ hEv))

/-- Op 21 (`ClaimReward`): pure Token-2022 165B / 170B `ImmutableOwner` ATA `iff` corollary. -/
theorem claimReward_spl2022_ata170_iff {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (allowKyc : Bool) (hLen : 7 ≤ ms.length)
    (S : LocalTxSetup c ms sg ix pid) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.claimReward) {pda : Pubkey → Pubkey → Prop}
    (hPda : ∀ a k, payoutSplCall.auth.pdaPred
      (Query.inputs c ms sg ix pid (payoutSlotIdx true hLen)) a pid k → pda pid k)
    (hChain : ∀ v res fs₁ fs₂,
      (payoutEffHandler Market.rewardRecipientOff Market.rewardAccruedOff Dex.totalRewardsOff true allowKyc).eval
        (Query.inputs c ms sg ix pid (payoutSlotIdx true hLen)) 0 = .ok (v, res, fs₁, fs₂) →
      SplChainPre2022SelfAuth payoutSplCall allowKyc
        (Query.inputs c ms sg ix pid (payoutSlotIdx true hLen)) v pid) :
    let idx := payoutSlotIdx true hLen
    let x := Query.inputs c ms sg ix pid idx
    let h := payoutEffHandler Market.rewardRecipientOff Market.rewardAccruedOff Dex.totalRewardsOff true allowKyc
    let s : Scope := ⟨pid, ms, sg⟩
    let r := Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid token2022CpiHandler)
    let P := SplModelPred h.toCpiHandler payoutSplCall x 0 s pda
    (Contract.succeeded r = true ↔ P) ∧
    (Contract.succeeded r = false ↔ ¬ P) ∧
    (¬ P → (commitStep c s r).accts = c.accts) ∧
    (P → (commitStep c s r).accts = (h.model x 0 c.acctOrEmpty).commit s c) :=
  claimReward_splDyn2022_iff allowKyc c pid ms sg ix hLen pda S hPos hOp hPda
    (fun v res fs₁ fs₂ hEv => Or.inr (hChain v res fs₁ fs₂ hEv))

end Percolator.Core.Proofs
