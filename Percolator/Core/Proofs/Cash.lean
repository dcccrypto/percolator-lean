import Percolator.Core.Audit.Cash
import Percolator.Core.Abi.Fixtures
import Percolator.Verify.AbstractVaultSpecsCollateral
import Percolator.Verify.PromiseCoreFlatWithdrawFwd
import Percolator.Verify.PromiseCoreDebitFwd

/-!
# Percolator.Core.Proofs.Cash

Kernel-pure proofs directly over REAL compiled `Percolator.Core.dispatch` (`handler = model`
via `Query.CpiUpdate2` + `SplTransferCall`) for cash-deposit handlers:
- Op 6 (`IxOp.depositCollateral`, `VaultOps.handleDepositCollateral`)
- Op 8 (`IxOp.depositInsurance`, `VaultOps.handleDepositInsurance`)

1. Tightened SPL Token v1 delegate-precedence authority extractor (`cash_spl_auth_of_xfer`)
   for post-local-write `TransferChecked` CPIs.
2. Direct proofs of Promises 8, 9, 10, 11 (`DepositCollateralBooksAndOwner`,
   `DepositCollateralRejectsUnsigned`, `DepositInsuranceBooksAndSolvency`,
   `DepositInsuranceRejectsUnsigned`) from `peel_depositHandler` + `AbstractVaultSpecsCollateral`.
3. Concrete outer-existential non-vacuity witnesses via `Query.CpiUpdate2.performs`.
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiReadback
open LeanSVM.Verify.ConstructivePdaTransferAuto LeanSVM.Verify.SplExitAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.VaultOps Percolator.Core.Abi
open Percolator.Verify.AbstractVaultSpecs Percolator.Verify.AbstractToken2022VaultCpi
open Percolator.Verify.TypedChainComposition

/-! ### 1. Dispatch Routing & Tightened SPL Token v1 Delegate-Precedence Extractor -/

private theorem dispatch_op6_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.depositCollateral) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleDepositCollateral ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  have hR := Percolator.Verify.PromiseCoreWindDownCranksFwd.dispatch_route S hPos
  change Percolator.Core.dispatch ACC_MEM_LO S.slots.sPre = handleDepositCollateral ACC_MEM_LO S.slots.sPre
  rw [hR, hOp]
  rfl

private theorem dispatch_op8_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.depositInsurance) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleDepositInsurance ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  have hR := Percolator.Verify.PromiseCoreWindDownCranksFwd.dispatch_route S hPos
  change Percolator.Core.dispatch ACC_MEM_LO S.slots.sPre = handleDepositInsurance ACC_MEM_LO S.slots.sPre
  rw [hR, hOp]
  rfl

private theorem cash_vaultLive_to_transferFunds {c : Chain} {ms : List TxAccMeta}
    (hL : VaultLive c ms) : ExitViewAuto.TransferFunds c ms :=
  ⟨hL.1, hL.2⟩

private theorem defaultCpi_spl_auth {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo} {rest : List CpiAccountInfo}
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 10) (hOp : mem inv.dataPtr = 12)
    (hResolved : resolveDefaultCpiInfos mem inv = some (src :: mint :: dst :: auth :: rest))
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    (memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∧
        (memReadU32 mem (src.dataPtr + 72) ≠ 1 ∨ memEq32 mem (src.dataPtr + 76) auth.keyPtr = false)) ∨
      (memReadU32 mem (src.dataPtr + 72) = 1 ∧
        memEq32 mem (src.dataPtr + 76) auth.keyPtr = true ∧
        memReadU64 mem (inv.dataPtr + 1) ≤ memReadU64 mem (src.dataPtr + 121)) := by
  rcases hProg with ⟨hw0, hw1, hw2, hw3⟩
  have hNotSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by
    rw [hw0, hw1, hw2, hw3]
    decide
  have hIsTok :
      (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
        memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
        memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
        memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by
    rw [hw0, hw1, hw2, hw3]
    decide
  have hLen1 : ¬ inv.dataLen < 1 := by
    have hL := UInt64.le_iff_toNat_le.mp hLen
    intro hBad
    have hLt := UInt64.lt_iff_toNat_lt.mp hBad
    change inv.dataLen.toNat < 1 at hLt
    change 10 ≤ inv.dataLen.toNat at hL
    omega
  have hLen10 : ¬ inv.dataLen < 10 := UInt64.not_lt.mpr hLen
  unfold defaultCpiHandler at hOk
  simp only [hNotSys, hIsTok, hLen1, hLen10, hOp, hResolved, Bool.false_eq_true, ↓reduceIte,
    show ((12 : UInt8) == 3) = false by decide, show ((12 : UInt8) == 12) = true by decide] at hOk
  by_cases hMintBad : (!memEq32 mem mint.ownerPtr inv.progKeyPtr || !(mint.dataLen == 82) ||
      mem (mint.dataPtr + 45) != 1 || mem (mint.dataPtr + 44) != mem (inv.dataPtr + 9) ||
      !memEq32 mem src.dataPtr mint.keyPtr) = true
  · simp only [hMintBad, ↓reduceIte] at hOk
    cases hOk
  simp only [hMintBad, Bool.false_eq_true, ↓reduceIte] at hOk
  by_cases hVABad : (!(cpiCalleeIsWritable mem inv 0 src && cpiCalleeIsWritable mem inv 2 dst &&
      cpiCalleeIsSigner mem inv 3 auth && memEq32 mem src.ownerPtr inv.progKeyPtr &&
      memEq32 mem dst.ownerPtr inv.progKeyPtr && (src.dataLen == 165) && (dst.dataLen == 165) &&
      (mem (src.dataPtr + 108) == 1) && (mem (dst.dataPtr + 108) == 1) &&
      memEq32 mem src.dataPtr dst.dataPtr)) = true
  · simp only [hVABad, ↓reduceIte] at hOk
    cases hOk
  simp only [hVABad, Bool.false_eq_true, ↓reduceIte] at hOk
  by_cases hNatMis : ((memReadU32 mem (src.dataPtr + 109) != 0) !=
      (memReadU32 mem (dst.dataPtr + 109) != 0)) = true
  · simp only [hNatMis, ↓reduceIte] at hOk
    cases hOk
  simp only [hNatMis, Bool.false_eq_true, ↓reduceIte] at hOk
  by_cases hNoAuth : (!(if memReadU32 mem (src.dataPtr + 72) == 1 &&
      memEq32 mem (src.dataPtr + 76) auth.keyPtr then
      decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1))
      else memEq32 mem (src.dataPtr + 32) auth.keyPtr)) = true
  · simp only [hNoAuth, ↓reduceIte] at hOk
    cases hOk
  have hCond : (if memReadU32 mem (src.dataPtr + 72) == 1 &&
      memEq32 mem (src.dataPtr + 76) auth.keyPtr then
      decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1))
      else memEq32 mem (src.dataPtr + 32) auth.keyPtr) = true := by
    by_cases hT : (if memReadU32 mem (src.dataPtr + 72) == 1 &&
        memEq32 mem (src.dataPtr + 76) auth.keyPtr then
        decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1))
        else memEq32 mem (src.dataPtr + 32) auth.keyPtr) = true
    · exact hT
    · exfalso
      apply hNoAuth
      have hF := Bool.eq_false_iff.mpr hT
      rw [hF]
      rfl
  by_cases hDel : (memReadU32 mem (src.dataPtr + 72) == 1 &&
      memEq32 mem (src.dataPtr + 76) auth.keyPtr) = true
  · simp only [hDel, ↓reduceIte] at hCond
    obtain ⟨hOpt, hKey⟩ := Bool.and_eq_true_iff.mp hDel
    exact Or.inr ⟨beq_iff_eq.mp hOpt, hKey, of_decide_eq_true hCond⟩
  · simp only [hDel, Bool.false_eq_true, ↓reduceIte] at hCond
    refine Or.inl ⟨hCond, ?_⟩
    by_cases hOpt : memReadU32 mem (src.dataPtr + 72) = 1
    · right
      cases hKey : memEq32 mem (src.dataPtr + 76) auth.keyPtr
      · rfl
      · exfalso
        exact hDel (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hOpt, hKey⟩)
    · exact Or.inl hOpt

theorem cash_spl_auth_of_xfer {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid 7}
    (nd : ∀ i, b.nonDup i = true) (hTok : b.key 6 = splTokenProgId)
    {amt : UInt64} {dec : UInt8} {sMid post : SvmState}
    (fw : MemStackOr b.sPre sMid (TxCommitFrame.dirtyData b [1, 0]))
    (hHand : sMid.cpiHandler = defaultCpiHandler)
    (hSpLo : 376 ≤ sMid.stackSp.toNat) (hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hXfer : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 2)
      amt dec sMid = .ok () post) :
    ((b.acct 3).splOwner = b.key 2 ∧
      ((b.acct 3).splDelegateOpt ≠ 1 ∨ (b.acct 3).splDelegate ≠ b.key 2)) ∨
      ((b.acct 3).splDelegateOpt = 1 ∧ (b.acct 3).splDelegate = b.key 2 ∧
       amt ≤ (b.acct 3).splDelegatedAmount) := by
  have hCtx := AgaveAuto.TransferContext.of_bundle
    (b := b) (dirty := [1, 0]) ⟨6, 3, 4, 5, 2, nd 6, nd 3, nd 4, nd 5, nd 2, by decide, hTok⟩ fw
  have geo := (SplTransferAuto.TransferGeometry.of_context hCtx).1
  have hDef : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 2)
      amt dec sMid =
      (do
        let accs4 ← stackAlloc 32
        storeU64 accs4 0 (b.slotPtr 3)
        storeU64 accs4 8 (b.slotPtr 4)
        storeU64 accs4 16 (b.slotPtr 5)
        storeU64 accs4 24 (b.slotPtr 2)
        SplTokenSpecs.mirrorExecTransferChecked (b.slotPtr 6) accs4 amt dec 0) sMid := rfl
  rw [hDef] at hXfer
  rcases (bind_ok_iff ..).mp hXfer with ⟨a, s1, hAlloc, hXfer⟩
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have ⟨hA4, hA4Hi, hs1⟩ := SplTokenSpecs.stackAlloc_ok (n := 32) (by decide) (by omega) hAlloc
  rcases (bind_ok_iff ..).mp hXfer with ⟨_, s2, hW0, hXfer⟩
  have hs2 := SplTokenSpecs.storeU64_ok_elim hW0
  rcases (bind_ok_iff ..).mp hXfer with ⟨_, s3, hW1, hXfer⟩
  have hs3 := SplTokenSpecs.storeU64_ok_elim hW1
  rcases (bind_ok_iff ..).mp hXfer with ⟨_, s4, hW2, hXfer⟩
  have hs4 := SplTokenSpecs.storeU64_ok_elim hW2
  rcases (bind_ok_iff ..).mp hXfer with ⟨_, sA, hW3, hExec⟩
  have hsA := SplTokenSpecs.storeU64_ok_elim hW3
  have hsAEq : sA = writePubkey s1 a ⟨b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 2⟩ := by
    rw [hsA, hs4, hs3, hs2, u64_add_0]
    rfl
  have hS4 := SplTokenSpecs.store4_u64_spec (a := a) (v0 := b.slotPtr 3) (v1 := b.slotPtr 4)
    (v2 := b.slotPtr 5) (v3 := b.slotPtr 2) (s := s1) (by omega)
  have hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = sMid.mem x := fun x hx => by
    rw [hsAEq, SplTokenSpecs.stack_preserves_above_accLo (by omega) hS4.2.2.2.2 x hx, hs1]
  have hSpA : sA.stackSp = a := by
    rw [hsAEq, hs1]
    rfl
  have hHandA : sA.cpiHandler = defaultCpiHandler := by
    rw [hsAEq, hs1]
    exact hHand
  have hTokLo : ACC_MEM_LO.toNat ≤ (b.slotPtr 6).toNat := geo.tokenLo
  have hTokE : (b.slotPtr 6).toNat + 88 < 2 ^ 64 := geo.tokenEnd
  have hSrcLo : ACC_MEM_LO.toNat ≤ (b.slotPtr 3).toNat := geo.srcLo
  have hSrcE : (b.slotPtr 3).toNat + 88 + (sMid.readU64 (b.slotPtr 3 + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 :=
    geo.srcEnd
  have hDstLo : ACC_MEM_LO.toNat ≤ (b.slotPtr 5).toNat := geo.dstLo
  have hDstE : (b.slotPtr 5).toNat + 88 + (sMid.readU64 (b.slotPtr 5 + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 :=
    geo.dstEnd
  have hAuthLo : ACC_MEM_LO.toNat ≤ (b.slotPtr 2).toNat := geo.authorityLo
  have hAuthE : (b.slotPtr 2).toNat + 88 < 2 ^ 64 := geo.authorityEnd
  have hTokIdA : accKey sA (b.slotPtr 6) = splTokenProgId :=
    (SplTokenSpecs.key_eq_abv _ hTokLo hTokE hAbvA).trans geo.tokenId
  obtain ⟨sPrep, _, _, proposedMem, _, _, _, hAboveEq, _, _, _, _, _, _, _, _, _, hInvDP, hInvDL, hOp12, hAmt,
    hInvInfos, ⟨hInvMPtr, hInvMLen, hMPtrNe0, hMR0, hMR1, hMR2, hMR3⟩, hProgSpl, _, hDefOk, _⟩ :=
    SplTokenSpecs.mirrorExecTransferChecked_base (defaultCpiHandler_satisfies_cpiPolicyAgave pid)
      (source := b.slotPtr 3) (mint := b.slotPtr 4) (dest := b.slotPtr 5) (authority := b.slotPtr 2)
      hHandA
      (by
        rw [hSpA]
        omega)
      (by
        rw [hSpA]
        omega)
      (hsAEq ▸ hS4.1) (hsAEq ▸ hS4.2.1) (hsAEq ▸ hS4.2.2.1) (hsAEq ▸ hS4.2.2.2.1)
      hTokLo (by omega) hTokIdA hSrcLo (by omega) hDstLo (by omega) hExec
  obtain ⟨dst', auth', _, _, _, _, hAuthKey, hInvRes⟩ :=
    SplTokenSpecs.resolveDefaultCpiInfos_splTransferChecked_of_metas4 sPrep.mem proposedMem _ _ _ _ _
      hProgSpl
      (by
        rw [hInvDL]
        decide)
      (by
        rw [hInvDP]
        exact hOp12)
      hInvInfos hInvMLen hMPtrNe0
      (by
        rw [hInvMPtr]
        exact hMR0)
      (by
        rw [hInvMPtr]
        exact hMR1)
      (by
        rw [hInvMPtr]
        exact hMR2)
      (by
        rw [hInvMPtr]
        exact hMR3)
      hDefOk
  have hTC := defaultCpiHandler_splTransferChecked_ok sPrep.mem proposedMem _ _ _ dst' auth' []
    hProgSpl
    (by
      rw [hInvDL]
      decide)
    (by
      rw [hInvDP]
      exact hOp12)
    hInvRes hDefOk
  have hSrcLenMid : sMid.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) = 165 := by
    have hL : sA.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) = 165 := hTC.2.2.2.2.2.2.1
    have h80 : (b.slotPtr 3 + ABI.accDataLenOffset).toNat = (b.slotPtr 3).toNat + 80 := by
      have : ABI.accDataLenOffset.toNat = 80 := rfl
      rw [u64_add_toNat_noWrap (by omega), this]
    rw [← SplTokenSpecs.u64_eq_abv _ (by omega) (by omega) hAbvA]
    exact hL
  have hSrcSz : (b.acct 3).data.size = 165 :=
    (AgaveAuto.readAccDataLen_of_dataFrame (b := b) (dirty := [1, 0]) fw (nd 3)).symm.trans
      (congrArg UInt64.toNat hSrcLenMid)
  have hRaw := defaultCpi_spl_auth hProgSpl
    (by
      rw [hInvDL]
      decide)
    (by
      rw [hInvDP]
      exact hOp12)
    hInvRes hDefOk
  rw [hInvDP, hAmt] at hRaw
  have hAbvMid : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = sMid.mem x :=
    fun x hx => (hAboveEq x hx).trans (hAbvA x hx)
  have hSrcD : (b.dataPtr 3).toNat = (b.slotPtr 3).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have hSrc165 : (b.slotPtr 3).toNat + 253 < 2 ^ 64 := by
    rw [hSrcLenMid] at hSrcE
    have : (165 : UInt64).toNat = 165 := rfl
    omega
  have hAuthKey0 : readPubkey sPrep auth'.keyPtr = b.key 2 := by
    have hEq := (memEq32_iff_readPubkey sPrep auth'.keyPtr (AccountView.keyPtr (b.slotPtr 2))).mp hAuthKey
    have hK2 := SplTokenSpecs.key_eq_abv (b.slotPtr 2) hAuthLo hAuthE hAbvMid
    have hMidK2 := (b.slot_hdr_info_of_unchanged (nd 2) (b.hdr_unchanged_of_inDirtyDataSlots fw (nd 2))).1
    exact hEq.trans (hK2.trans hMidK2)
  have hFacts3 := ConstructiveChainAuto.slotFacts b (k := 3) (by decide) (nd 3)
  have hSrcSz3 : (b.acct ⟨3, by decide⟩).data.size = 165 := hSrcSz
  have hSrcSz3' : (b.acct 3).data.size = 165 := hSrcSz
  have h3Clean : ∀ x, inSpanNat (b.dataPtr 3) 165 x → sMid.mem x = b.sPre.mem x := fun x hx =>
    (AgaveAuto.cleanSlot_unchanged fw
      (FrameAuto.slot_data_span (b := b) (i := 3) (w := 165) (nd 3)
        (Nat.le_trans (by
          rw [hSrcSz3']
          decide) (Nat.le_add_right _ _))) (nd 3) (by decide) x hx).symm
  have h3MidEq : ∀ x, inSpanNat (b.dataPtr 3) 165 x → sPrep.mem x = b.sPre.mem x := fun x hx =>
    (hAbvMid x (Nat.le_trans hSrcLo (Nat.le_trans (by omega : (b.slotPtr 3).toNat ≤ (b.dataPtr 3).toNat)
      hx.1))).trans (h3Clean x hx)
  have hRead3U32 (off : UInt64) (hOff : off.toNat + 4 ≤ 165) :
      sPrep.readU32 (b.dataPtr 3 + off) = b.sPre.readU32 (b.dataPtr 3 + off) := by
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have hAdd : (b.dataPtr 3 + off).toNat = (b.dataPtr 3).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact readU32_eq_of_memEqRange (by omega) fun x hx =>
      h3MidEq x ⟨by
        have := hx.1
        omega, by
        have := hx.2
        omega⟩
  have hRead3U64 (off : UInt64) (hOff : off.toNat + 8 ≤ 165) :
      sPrep.readU64 (b.dataPtr 3 + off) = b.sPre.readU64 (b.dataPtr 3 + off) := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hAdd : (b.dataPtr 3 + off).toNat = (b.dataPtr 3).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      h3MidEq x ⟨by
        have := hx.1
        omega, by
        have := hx.2
        omega⟩
  have hRead3Pk (off : UInt64) (hOff : off.toNat + 32 ≤ 165) :
      readPubkey sPrep (b.dataPtr 3 + off) = readPubkey b.sPre (b.dataPtr 3 + off) := by
    have h32' : (32 : UInt64).toNat = 32 := rfl
    have hAdd : (b.dataPtr 3 + off).toNat = (b.dataPtr 3).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact readPubkey_eq_of_memEqRange (by omega) fun x hx =>
      h3MidEq x ⟨by
        have := hx.1
        omega, by
        have := hx.2
        omega⟩
  have hOptEq : sPrep.readU32 (b.dataPtr 3 + 72) = (b.acct 3).splDelegateOpt :=
    (hRead3U32 72 (by decide)).trans (hFacts3.readU32 72 (by
      rw [hSrcSz3]
      decide))
  have hDelPkEq : readPubkey sPrep (b.dataPtr 3 + 76) = (b.acct 3).splDelegate :=
    (hRead3Pk 76 (by decide)).trans (hFacts3.readPubkey 76 (by
      rw [hSrcSz3]
      decide))
  rcases hRaw with ⟨hOwn, hNotDel⟩ | ⟨hOpt, hDel, hDelAmt⟩
  · left
    have h1 := (memEq32_iff_readPubkey sPrep _ _).mp hOwn
    have h2 : readPubkey sPrep (b.dataPtr 3 + 32) = (b.acct 3).splOwner :=
      (hRead3Pk 32 (by decide)).trans (hFacts3.readPubkey 32 (by
        rw [hSrcSz3]
        decide))
    refine ⟨h2.symm.trans (h1.trans hAuthKey0), ?_⟩
    rcases hNotDel with hOptNe | hDelNe
    · exact Or.inl (fun h => hOptNe (hOptEq.trans h))
    · exact Or.inr (fun h => Bool.false_ne_true (hDelNe.symm.trans
        ((memEq32_iff_readPubkey sPrep _ _).mpr (hDelPkEq.trans (h.trans hAuthKey0.symm)))))
  · right
    have hAmt0 : amt ≤ (b.acct 3).splDelegatedAmount := by
      have h1 : sPrep.readU64 (b.dataPtr 3 + 121) = (b.acct 3).splDelegatedAmount :=
        (hRead3U64 121 (by decide)).trans (hFacts3.readU64 121 (by
          rw [hSrcSz3]
          decide))
      rw [← h1]
      exact hDelAmt
    exact ⟨hOptEq.symm.trans hOpt,
      hDelPkEq.symm.trans (((memEq32_iff_readPubkey sPrep _ _).mp hDel).trans hAuthKey0), hAmt0⟩

/-! ### 2. Promises 8, 9, 10, 11 (Direct over REAL `Percolator.Core.dispatch`) -/

private theorem dexSolvent_add_capital {d : Dex} {amt : UInt64}
    (hTc : d.totalCapital.toNat + amt.toNat < 2 ^ 64)
    (hVb : d.vaultBalance.toNat + amt.toNat < 2 ^ 64) (hSol : dexSolvent d) :
    dexSolvent { d with vaultBalance := d.vaultBalance + amt, totalCapital := d.totalCapital + amt } := by
  unfold dexSolvent at *
  dsimp only
  rw [u64_add_toNat_noWrap hTc, u64_add_toNat_noWrap hVb]
  omega

private theorem dexSolvent_add_insurance {d : Dex} {amt : UInt64}
    (hTi : d.totalInsurance.toNat + amt.toNat < 2 ^ 64)
    (hVb : d.vaultBalance.toNat + amt.toNat < 2 ^ 64) (hSol : dexSolvent d) :
    dexSolvent { d with vaultBalance := d.vaultBalance + amt, totalInsurance := d.totalInsurance + amt } := by
  unfold dexSolvent at *
  dsimp only
  rw [u64_add_toNat_noWrap hTi, u64_add_toNat_noWrap hVb]
  omega

private theorem coreOk_exists_post_cash {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (hOk : coreOk c pid ms sg ix = true) :
    ∃ post, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post := by
  unfold coreOk Contract.succeeded at hOk
  cases hR : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | err _ _ =>
    rw [hR] at hOk
    cases hOk
  | ok u post =>
    cases u
    exact ⟨post, rfl⟩

theorem cash_fw_of_stores {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid 7}
    (nd : ∀ i, b.nonDup i = true)
    {stSz stOff dexOff v1 v2 v3 : UInt64} {s0 s1 s2 sMid : SvmState}
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 stSz)
    (hStFit : stOff.toNat + 8 ≤ stSz.toNat) (hDexFit : dexOff.toNat + 8 ≤ Dex.size.toNat)
    (hs0 : s0 = withFrame .empty (b.sPreCpi defaultCpiHandler))
    (hSt1 : storeU64 (b.dataPtr 1) stOff v1 s0 = .ok () s1)
    (hSt2 : storeU64 (b.dataPtr 0) dexOff v2 s1 = .ok () s2)
    (hSt3 : storeU64 (b.dataPtr 0) Dex.vaultBalanceOff v3 s2 = .ok () sMid) :
    MemStackOr b.sPre sMid (TxCommitFrame.dirtyData b [1, 0]) := by
  have hNW1 : (b.dataPtr 1 + stOff).toNat + 8 ≤ 2 ^ 64 := by
    have hSp : (b.dataPtr 1).toNat + stSz.toNat < 2 ^ 64 := a.span.2
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have hNW2 : (b.dataPtr 0 + dexOff).toNat + 8 ≤ 2 ^ 64 := by
    have hSp : (b.dataPtr 0).toNat + Dex.size.toNat < 2 ^ 64 := d.span.2
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have hNW3 : (b.dataPtr 0 + Dex.vaultBalanceOff).toNat + 8 ≤ 2 ^ 64 := by
    have hSp : (b.dataPtr 0).toNat + Dex.size.toNat < 2 ^ 64 := d.span.2
    have hVb : Dex.vaultBalanceOff.toNat + 8 ≤ Dex.size.toNat := by decide
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have hW1 : StructMemWrites (b.dataPtr 1) [⟨stOff, 8⟩] s0 s1 :=
    StructMemWrites.storeU64 hNW1 hSt1
  have hW2 : StructMemWrites (b.dataPtr 0) [⟨dexOff, 8⟩] s1 s2 :=
    StructMemWrites.storeU64 hNW2 hSt2
  have hW3 : StructMemWrites (b.dataPtr 0) [⟨Dex.vaultBalanceOff, 8⟩] s2 sMid :=
    StructMemWrites.storeU64 hNW3 hSt3
  have f1 : MemStackOr s0 s1 (TxCommitFrame.dirtyData b [1]) :=
    b.dirty_of_fieldWrite (nd 1) (by decide) a.span a.fits hStFit hW1
  have f2 : MemStackOr s1 s2 (TxCommitFrame.dirtyData b [0]) :=
    b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits hDexFit hW2
  have f3 : MemStackOr s2 sMid (TxCommitFrame.dirtyData b [0]) :=
    b.dirty_of_fieldWrite (nd 0) (by decide) d.span d.fits (by decide) hW3
  exact fun x hnot =>
    (writes_join f1 (f2.trans_same f3) x hnot).trans (hs0 ▸ congrFun (b.sPreCpi_mem defaultCpiHandler) x)

theorem depositCollateralBooksAndOwner_proved : DepositCollateralBooksAndOwner := by
  intro c pid ms sg ix S hLive hNe22 hPos hOp hOk
  obtain ⟨post, hRun⟩ := coreOk_exists_post_cash hOk
  have hRunD := hRun
  rw [dispatch_op6_eq S hPos hOp] at hRunD
  have hH : handleDepositCollateral ACC_MEM_LO
      (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = .ok () post := hRunD
  obtain ⟨b, auth, hPosAmt, hLink, _, hPre, hRes, ⟨pLegs, hpLegsFound, hpLegsEq⟩, hCapOv, hVbOv⟩ :=
    handleDepositCollateral_complete_noWrap S.bounds (defaultCpiHandler_satisfies_cpiPolicyAgave pid)
      hNe22 (cash_vaultLive_to_transferFunds hLive) hH
  have hHFr : runVault7 depositCollateralHandler ACC_MEM_LO
      (withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler)) = .ok () post := hH
  obtain ⟨b', s0, s1, s2, sMid, nd', _, d', _, a', _, _, _, _, _, _, hTcOv, _,
    hs0, hSt1, hSt2, hSt3, hCpiS, _, _, hSpLo, hSpHi, hXfer⟩ :=
    peel_depositHandler S.bounds PflOff.size MAGIC_PORTFOLIO PortfolioHeader.dexOff
      PortfolioHeader.capitalOff Dex.totalCapitalOff false (by decide) (by decide) (by decide)
      (by decide) (fun h => by cases h) hHFr
  have hFw := cash_fw_of_stores nd' d' a' (by decide) (by decide) hs0 hSt1 hSt2 hSt3
  have hLen : 7 ≤ ms.length := b.hLen
  rcases ms with _ | ⟨dex, _ | ⟨pfl, _ | ⟨owner, _ | ⟨srcTok, _ | ⟨mint, _ | ⟨vault, _ | ⟨tok, rest⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | (simp at hLen)
    | skip
  have hExec : runCore c pid (dex :: pfl :: owner :: srcTok :: mint :: vault :: tok :: rest) sg ix =
      commitTx c (dex :: pfl :: owner :: srcTok :: mint :: vault :: tok :: rest) sg post := by
    simp [runCore, executeChainTxn, hRun]
  obtain ⟨dC, hdFound, _, _, hdRead⟩ := hRes.1.dexCommit
  obtain ⟨pC, hpFound, _, _, hpRead⟩ := hRes.1.stateCommit
  have hRdD : Dex.readBytes (c.acctOrEmpty dex.key).data = Dex.read b.sPre (b.dataPtr 0) := hPre.dexRead
  have hRdP : PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data =
      PortfolioHeader.read b.sPre (b.dataPtr 1) := hPre.stRead
  have hPLeq : pC = pLegs := Option.some.inj (hpFound.symm.trans hpLegsFound)
  refine ⟨dex, pfl, owner, srcTok, mint, vault, tok, rest, dC, pC, rfl,
    hPosAmt, ⟨hRdP.symm ▸ hLink, hCapOv⟩, auth.signer,
    ⟨hRdD.symm ▸ auth.vault, hRdD.symm ▸ auth.quoteMint,
      auth.tokenProgram, auth.mintOwner, auth.vaultOwner⟩,
    hTcOv, hVbOv,
    hExec ▸ hdFound, hdRead,
    fun hSol => by
      rw [hdRead]
      exact dexSolvent_add_capital hTcOv hVbOv hSol,
    hExec ▸ hpFound, ⟨hpRead, fun j hj => hPLeq ▸ hpLegsEq j hj⟩,
    ⟨hExec ▸ hRes.1.others, hExec ▸ hRes.1.othersNone⟩,
    fun hTok => by
      rw [hExec]
      have hS := hRes.1.spl hTok
      obtain ⟨src', hsrcFound, _, _, _, _, _, _, hsrcLe, hsrcAmt, _, _⟩ := hS.srcCommit
      obtain ⟨v', hvFound, _, _, _, _, _, _, hvOv, hvAmt, _, _⟩ := hS.dstCommit
      refine ⟨cash_spl_auth_of_xfer nd' hTok hFw hCpiS hSpLo hSpHi hXfer,
        ⟨⟨src', hsrcFound, hsrcLe, hsrcAmt⟩, ⟨v', hvFound, hvOv, hvAmt⟩⟩,
        fun k a h0 h1 hs hv hk => ?_⟩
      exact (other_slots b (cash_vaultLive_to_transferFunds hLive).existing hRes.1.frameSlots h0 h1 hs hv).1 a hk⟩

theorem depositCollateralRejectsUnsigned_proved : DepositCollateralRejectsUnsigned := by
  intro c pid dex pfl owner srcTok mint vault tok rest sg ix ms S hPos hOp hBad
  have hNoOk : ∀ post, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) ≠ .ok () post := by
    intro post hRun
    rw [dispatch_op6_eq S hPos hOp] at hRun
    have hH : runVault7 depositCollateralHandler ACC_MEM_LO
        (withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler)) = .ok () post := hRun
    obtain ⟨b, _, _, _, _, _, _, _, _, _, _, auth, _, _, hPosAmt, _⟩ :=
      peel_depositHandler S.bounds PflOff.size MAGIC_PORTFOLIO PortfolioHeader.dexOff
        PortfolioHeader.capitalOff Dex.totalCapitalOff false (by decide) (by decide) (by decide)
        (by decide) (fun h => by cases h) hH
    rcases hBad with hNoSig | ⟨_, hZero⟩
    · exact hNoSig auth.signer
    · rw [hZero] at hPosAmt
      exact (by decide : ¬ (0 : UInt64) < 0) hPosAmt
  cases hR : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok u post =>
    cases u
    exact absurd hR (hNoOk post)
  | err _ _ =>
    exact ⟨by simp [coreOk, Contract.succeeded, hR], by simp [runCore, executeChainTxn, hR]⟩

theorem depositInsuranceBooksAndSolvency_proved : DepositInsuranceBooksAndSolvency := by
  intro c pid ms sg ix S hLive hNe22 hPos hOp hOk
  obtain ⟨post, hRun⟩ := coreOk_exists_post_cash hOk
  have hRunD := hRun
  rw [dispatch_op8_eq S hPos hOp] at hRunD
  have hH : handleDepositInsurance ACC_MEM_LO
      (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = .ok () post := hRunD
  obtain ⟨b, auth, hPosAmt, hLink, hSt, _, hPre, hPost, hInsOv, hVbOv⟩ :=
    handleDepositInsurance_gen_noWrap S.bounds (defaultCpiHandler_satisfies_cpiPolicyAgave pid)
      hNe22 (cash_vaultLive_to_transferFunds hLive) hH
  have hHFr : runVault7 depositInsuranceHandler ACC_MEM_LO
      (withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler)) = .ok () post := hH
  obtain ⟨b', s0, s1, s2, sMid, nd', _, d', _, a', _, _, _, _, _, _, hTiOv, _,
    hs0, hSt1, hSt2, hSt3, hCpiS, _, _, hSpLo, hSpHi, hXfer⟩ :=
    peel_depositHandler S.bounds Market.size MAGIC_MARKET Market.dexOff
      Market.insuranceOff Dex.totalInsuranceOff true (by decide) (by decide) (by decide)
      (by decide) (fun _ => by decide) hHFr
  have hFw := cash_fw_of_stores nd' d' a' (by decide) (by decide) hs0 hSt1 hSt2 hSt3
  have hLen : 7 ≤ ms.length := b.hLen
  rcases ms with _ | ⟨dex, _ | ⟨mkt, _ | ⟨depositor, _ | ⟨srcTok, _ | ⟨mint, _ | ⟨vault, _ | ⟨tok, rest⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | (simp at hLen)
    | skip
  have hExec : runCore c pid (dex :: mkt :: depositor :: srcTok :: mint :: vault :: tok :: rest) sg ix =
      commitTx c (dex :: mkt :: depositor :: srcTok :: mint :: vault :: tok :: rest) sg post := by
    simp [runCore, executeChainTxn, hRun]
  obtain ⟨dC, hdFound, _, _, hdRead⟩ := hPost.dexCommit
  obtain ⟨mC, hmFound, _, _, hmRead⟩ := hPost.stateCommit
  have hRdD : Dex.readBytes (c.acctOrEmpty dex.key).data = Dex.read b.sPre (b.dataPtr 0) := hPre.dexRead
  have hRdM : Market.readBytes (c.acctOrEmpty mkt.key).data = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
  refine ⟨dex, mkt, depositor, srcTok, mint, vault, tok, rest, dC, mC, rfl,
    hPosAmt, ⟨hRdM.symm ▸ hLink, hRdM.symm ▸ hSt, hInsOv⟩, auth.signer,
    ⟨hRdD.symm ▸ auth.vault, hRdD.symm ▸ auth.quoteMint,
      auth.tokenProgram, auth.mintOwner, auth.vaultOwner⟩,
    hTiOv, hVbOv,
    hExec ▸ hdFound, hdRead,
    fun hSol => by
      rw [hdRead]
      exact dexSolvent_add_insurance hTiOv hVbOv hSol,
    hExec ▸ hmFound, hmRead,
    ⟨hExec ▸ hPost.others, hExec ▸ hPost.othersNone⟩,
    fun hTok => by
      rw [hExec]
      have hS := hPost.spl hTok
      obtain ⟨src', hsrcFound, _, _, _, _, _, _, hsrcLe, hsrcAmt, _, _⟩ := hS.srcCommit
      obtain ⟨v', hvFound, _, _, _, _, _, _, hvOv, hvAmt, _, _⟩ := hS.dstCommit
      refine ⟨cash_spl_auth_of_xfer nd' hTok hFw hCpiS hSpLo hSpHi hXfer,
        ⟨⟨src', hsrcFound, hsrcLe, hsrcAmt⟩, ⟨v', hvFound, hvOv, hvAmt⟩⟩,
        fun k a h0 h1 hs hv hk => ?_⟩
      exact (other_slots b (cash_vaultLive_to_transferFunds hLive).existing hPost.frameSlots h0 h1 hs hv).1 a hk⟩

theorem depositInsuranceRejectsUnsigned_proved : DepositInsuranceRejectsUnsigned := by
  intro c pid dex mkt depositor srcTok mint vault tok rest sg ix ms S hPos hOp hBad
  have hNoOk : ∀ post, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) ≠ .ok () post := by
    intro post hRun
    rw [dispatch_op8_eq S hPos hOp] at hRun
    have hH : runVault7 depositInsuranceHandler ACC_MEM_LO
        (withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler)) = .ok () post := hRun
    obtain ⟨b, _, _, _, _, _, _, _, _, _, _, auth, _, _, hPosAmt, _⟩ :=
      peel_depositHandler S.bounds Market.size MAGIC_MARKET Market.dexOff
        Market.insuranceOff Dex.totalInsuranceOff true (by decide) (by decide) (by decide)
        (by decide) (fun _ => by decide) hH
    rcases hBad with hNoSig | ⟨_, hZero⟩
    · exact hNoSig auth.signer
    · rw [hZero] at hPosAmt
      exact (by decide : ¬ (0 : UInt64) < 0) hPosAmt
  cases hR : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok u post =>
    cases u
    exact absurd hR (hNoOk post)
  | err _ _ =>
    exact ⟨by simp [coreOk, Contract.succeeded, hR], by simp [runCore, executeChainTxn, hR]⟩

/-! ### 3. Concrete Outer-Existential Non-Vacuity Witnesses (Ops 6 & 8) -/

private def depDexAcct : ChainAcct := mkDexAcct 1_000_000 1_000_000
private def depPflAcct : ChainAcct := mkFlatPflAcct 300_000 0 0
private def depMktAcct : ChainAcct := mkDexMktAcct STATUS_ACTIVE 0
private def depVaultAcct : ChainAcct := mkTokAcct abiVaultKey abiVaultKey 1_000_000
private def depSrcAcct : ChainAcct := mkTokAcct abiWDestKey abiWOwnerKey 200_000
private def depColAccts : List ChainAcct := [depDexAcct, depPflAcct, depVaultAcct, depSrcAcct, abiMintAcct]
private def depInsAccts : List ChainAcct := [depDexAcct, depMktAcct, depVaultAcct, depSrcAcct, abiMintAcct]
private def depColChain : Chain := WitnessAuto.mkChain 1 depColAccts
private def depInsChain : Chain := WitnessAuto.mkChain 1 depInsAccts
private abbrev depColMetas : List TxAccMeta :=
  depositCollateralMetas abiDexKey abiWPflKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey
private abbrev depInsMetas : List TxAccMeta :=
  depositInsuranceMetas abiDexKey abiWMktKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey

private theorem depCol_localSetup (sg : List Pubkey) :
    LocalTxSetup depColChain depColMetas sg (depositCollateralIx 40_000) abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem depIns_localSetup (sg : List Pubkey) :
    LocalTxSetup depInsChain depInsMetas sg (depositInsuranceIx 40_000) abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem dep_vaultLive {accts : List ChainAcct} {ms : List TxAccMeta}
    {stAcct : ChainAcct}
    (hEq : accts = [depDexAcct, stAcct, depVaultAcct, depSrcAcct, abiMintAcct])
    (hStLam : stAcct.lamports ≠ 0) (hStOwn : stAcct.owner ≠ splTokenProgId) :
    VaultLive (WitnessAuto.mkChain 1 accts) ms := by
  refine ⟨?_, ?_⟩
  · intro k _ a ha
    have hMem := List.mem_of_find?_eq_some ha
    rw [hEq] at hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · exact hStLam
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · intro k _ a ha hOwn hSz hNat
    have hMem := List.mem_of_find?_eq_some ha
    rw [hEq] at hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn hStOwn
    · exact absurd (by decide +kernel : depVaultAcct.splIsNative = 0) hNat
    · exact absurd (by decide +kernel : depSrcAcct.splIsNative = 0) hNat
    · exact absurd hSz (by decide +kernel)

private theorem depCol_vaultLive : VaultLive depColChain depColMetas :=
  dep_vaultLive (stAcct := depPflAcct) rfl (by decide +kernel) (by decide +kernel)

private theorem depIns_vaultLive : VaultLive depInsChain depInsMetas :=
  dep_vaultLive (stAcct := depMktAcct) rfl (by decide +kernel) (by decide +kernel)

private theorem depCol_lookups :
    depColChain.accts abiDexKey = some depDexAcct ∧
    depColChain.accts abiWPflKey = some depPflAcct ∧
    depColChain.accts abiVaultKey = some depVaultAcct ∧
    depColChain.accts abiWDestKey = some depSrcAcct ∧
    depColChain.accts abiWMintKey = some abiMintAcct :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem depIns_lookups :
    depInsChain.accts abiDexKey = some depDexAcct ∧
    depInsChain.accts abiWMktKey = some depMktAcct ∧
    depInsChain.accts abiVaultKey = some depVaultAcct ∧
    depInsChain.accts abiWDestKey = some depSrcAcct ∧
    depInsChain.accts abiWMintKey = some abiMintAcct :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem dep_tok_splFacts :
    SplTransferFacts depSrcAcct abiMintAcct depVaultAcct abiWMintKey abiWOwnerKey 40_000 6 := by
  constructor
  all_goals decide +kernel

theorem writeU64_dirty_step {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {k : Fin ms.length} {off sz v : UInt64} {s : SvmState}
    (hSz : sz.toNat ≤ (S.slots.acct k).data.size) (hOff : off.toNat + 8 ≤ sz.toNat) :
    MemStackOr s (s.writeU64 (S.slots.dataPtr k + off) v) (TxCommitFrame.dirtyData S.slots [k]) := by
  have hSub := FrameAuto.slot_data_span (b := S.slots) (i := k) (w := sz) (S.nonDup k)
    (Nat.le_trans hSz (Nat.le_add_right _ _))
  have hSpan : SpanValid (S.slots.dataPtr k) sz := FrameAuto.slot_spanValid hSub (S.nonDup k)
  have hSpan' := hSpan.2
  have hNW : (S.slots.dataPtr k + off).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  exact S.slots.dirty_of_fieldWrite (S.nonDup k) (by simp) hSpan hSz hOff
    (StructMemWrites.writeU64 s (S.slots.dataPtr k) off v hNW)

theorem transferInputs_canonical_after {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {t : SvmState} {dirty : List (Fin ms.length)}
    (S : LocalTxSetup c ms sg ix pid) {tok src mint dst auth : Fin ms.length}
    {amount : UInt64} {dec : UInt8}
    (I : TransferInputs S.slots.sPre (S.slots.slotPtr tok) (S.slots.slotPtr src) (S.slots.slotPtr mint)
      (S.slots.slotPtr dst) (S.slots.slotPtr auth) amount dec)
    (srcData : (S.slots.acct src).executable = false) (dstData : (S.slots.acct dst).executable = false)
    {m : UInt64 → UInt8} {sp : UInt64} (plain : t = { S.slots.sPre with mem := m, stackSp := sp })
    (frame : MemStackOr S.slots.sPre t (TxCommitFrame.dirtyData S.slots dirty))
    (clean : ∀ i ∈ [tok, src, mint, dst, auth], i ∉ dirty) :
    TransferInputs t (S.slots.slotPtr tok) (S.slots.slotPtr src) (S.slots.slotPtr mint)
      (S.slots.slotPtr dst) (S.slots.slotPtr auth) amount dec := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at clean
  obtain ⟨cT, cS, cM, cD, cA⟩ := clean
  obtain ⟨kT, kV, kM, kD, kA, oV, oM, oD, zV, zM, zD, wV, wD, mI, mD, vS, dS, vM, dM, vA, vP, vN, dN, vDel, bV, bD⟩ :=
    SplTransport.acct_reads (slot_window_kept S frame cT (w := 88) (by decide))
      (slot_window_kept S frame cS (w := 253) (by decide)) (slot_window_kept S frame cM (w := 170) (by decide))
      (slot_window_kept S frame cD (w := 253) (by decide)) (slot_window_kept S frame cA (w := 88) (by decide))
      I.tokenSpan I.sourceSpan I.mintSpan I.destSpan I.authoritySpan
  have M : t.cpiHandler = S.slots.sPre.cpiHandler ∧ t.txDataAllocated = S.slots.sPre.txDataAllocated ∧
      t.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges ∧ t.cpiBaselineMem = none ∧
      t.linkedCalleeProgs = S.slots.sPre.linkedCalleeProgs ∧
      t.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens := by
    subst plain
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have slot (i : Fin ms.length) (w : Bool) (exec : (!w || !(S.slots.acct i).executable) = true) :
      AgaveAuto.CallerSlotConsistent t (S.slots.slotPtr i) w :=
    (CpiCallerTransport.callerSlotCert_of_serialized S.slots (S.nonDup i) exec).of_memStackOr M.2.2.2.2.2 frame
      fun _ hx => CpiCallerTransport.not_callerHeaderByte_of_inDirtyDataSlots S.slots hx
  have ca (a : AccountView) (h : CallerAccount S.slots.sPre a) : CallerAccount t a := by
    unfold CallerAccount at h ⊢
    rw [M.2.2.1]
    exact h
  have hKeyEq : ∀ a ∈ [S.slots.slotPtr src, S.slots.slotPtr mint, S.slots.slotPtr dst, S.slots.slotPtr auth],
      accKey t a = accKey S.slots.sPre a := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact kV
    · exact kM
    · exact kD
    · exact kA
  exact
    { handler := M.1.trans I.handler, budget := M.2.1.symm ▸ I.budget, tokenSpan := I.tokenSpan
      sourceSpan := I.sourceSpan, mintSpan := I.mintSpan, destSpan := I.destSpan, authoritySpan := I.authoritySpan
      tokenKey := kT.trans I.tokenKey, sourceOwner := oV.trans I.sourceOwner, mintOwner := oM.trans I.mintOwner
      destOwner := oD.trans I.destOwner, sourceSize := zV.trans I.sourceSize, mintSize := zM.trans I.mintSize
      destSize := zD.trans I.destSize, mintInitialized := mI.trans I.mintInitialized
      sourceWritable := (CpiCallerTransport.accCallerWritable_of_mem_eq M.2.2.1 wV).trans I.sourceWritable
      destWritable := (CpiCallerTransport.accCallerWritable_of_mem_eq M.2.2.1 wD).trans I.destWritable
      mintDecimals := mD.trans I.mintDecimals, sourceInitialized := vS.trans I.sourceInitialized
      destInitialized := dS.trans I.destInitialized, sourceMint := vM.trans (I.sourceMint.trans kM.symm)
      destMint := dM.trans (I.destMint.trans kM.symm), sourceNonNative := vN.trans I.sourceNonNative
      destNonNative := dN.trans I.destNonNative, sourceAuthority := vA.trans (I.sourceAuthority.trans kA.symm)
      noMatchingDelegate := by
        rw [vDel, vP, kA]
        exact I.noMatchingDelegate
      distinct := by
        rw [kV, kD]
        exact I.distinct
      canonical := fun a ha b hb hEq => I.canonical a ha b hb ((hKeyEq a ha).symm.trans (hEq.trans (hKeyEq b hb)))
      balanceDisjoint := I.balanceDisjoint, srcDstDisjoint := I.srcDstDisjoint, debit := bV.symm ▸ I.debit
      credit := bD.symm ▸ I.credit, baseline := fun h => absurd h (by simp [M.2.2.2.1])
      directMode := by
        rw [M.2.2.2.2.1]
        exact I.directMode
      callerSlots := fun a ha => ca a (I.callerSlots a ha), sourceSlotOk := slot src true (by simp [srcData])
      mintSlotOk := slot mint false rfl, destSlotOk := slot dst true (by simp [dstData])
      authSlotOk := slot auth false rfl }

theorem writeU64_plain {s t : SvmState} {a v : UInt64} (h : t = s.writeU64 a v) :
    t = { s with mem := t.mem, stackSp := s.stackSp } := by
  subst h
  rfl

theorem wordStores_cons (base off v : UInt64) (rest : Contract.Words) (k : SolanaM Unit) (s : SvmState) :
    wordStores base ((off, v) :: rest) k s =
      wordStores base rest k (s.writeU64 (base + off) v) := rfl

theorem wordStores_nil (base : UInt64) (k : SolanaM Unit) (s : SvmState) :
    wordStores base [] k s = k s := rfl

private theorem dep_forward_run {c : Chain} {ix : ByteArray}
    {stKey : Pubkey} {stAcct : ChainAcct}
    {stateSize stateDexOff stateBucketOff dexBucketOff : UInt64} {stateMagic : UInt32} {isMarket : Bool}
    (S : LocalTxSetup c
      (depositCollateralMetas abiDexKey stKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey)
      [abiWOwnerKey] ix abiVaultPid)
    (hL0 : c.accts abiDexKey = some depDexAcct) (hL1 : c.accts stKey = some stAcct)
    (hLv : c.accts abiVaultKey = some depVaultAcct) (hLs : c.accts abiWDestKey = some depSrcAcct)
    (hLm : c.accts abiWMintKey = some abiMintAcct)
    (hBound : (depositHandler stateSize stateMagic stateDexOff stateBucketOff dexBucketOff isMarket).Bounded)
    (hStSz : stateSize.toNat ≤ stAcct.data.size)
    (hStOff : stateBucketOff.toNat + 8 ≤ stateSize.toNat)
    (hDexOff : dexBucketOff.toNat + 8 ≤ Dex.size.toNat)
    {r : DepositRead} {res : UInt64 × UInt64 × UInt64}
    {fs₁ fs₂ : List (UInt64 × UInt64)}
    (hEv : (depositHandler stateSize stateMagic stateDexOff stateBucketOff dexBucketOff isMarket).eval
      (Query.inputs c
        (depositCollateralMetas abiDexKey stKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey)
        [abiWOwnerKey] ix abiVaultPid
        (vaultIndex
          (n := (depositCollateralMetas abiDexKey stKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey).length)
          (Nat.le_refl 7))) 0 = .ok (r, res, fs₁, fs₂))
    (hAmt : r.amount = 40_000) (hDec : r.decimals = 6)
    (hFs1 : fs₁ = [(stateBucketOff, res.1)])
    (hFs2 : fs₂ = [(dexBucketOff, res.2.1), (Dex.vaultBalanceOff, res.2.2)]) :
    ∃ t, runVault7 (depositHandler stateSize stateMagic stateDexOff stateBucketOff dexBucketOff isMarket)
      ACC_MEM_LO (serializeTx c
        (depositCollateralMetas abiDexKey stKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey)
        [abiWOwnerKey] ix abiVaultPid) = .ok () t := by
  let ms := depositCollateralMetas abiDexKey stKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey
  let idx : VaultSlot → Fin ms.length := vaultIndex (Nat.le_refl 7)
  let x := Query.inputs c ms [abiWOwnerKey] ix abiVaultPid idx
  let cur : Query.Cursor VaultSlot := Query.slotCursor S.slots idx
  have hIxFit : ix.size < 2 ^ 64 := by
    have := S.bounds.2.2
    omega
  have hPacket : cur.ix.len.toNat = x.ix.size := by
    change (UInt64.ofNat ix.size).toNat = ix.size
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxFit]
  have hReads : 9 ≤ x.ix.size → Query.Decodes 9 x cur S.slots.sPre := fun h9 =>
    Query.decodeSlots S.slots idx (fun i => S.nonDup (idx i)) (fun _ _ => rfl) h9
  have hPerf := (depositHandler stateSize stateMagic stateDexOff stateBucketOff dexBucketOff isMarket).performs
    hBound hPacket hReads (rfl : (pure (0 : UInt64) : SolanaM UInt64) S.slots.sPre = .ok 0 S.slots.sPre)
  dsimp only [x, idx, ms] at hPerf
  rw [hEv] at hPerf
  have hA0 : S.slots.acct (idx .dex) = depDexAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL0
  have hA1 : S.slots.acct (idx .state) = stAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL1
  have hA3 : S.slots.acct (idx .tok) = depSrcAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hLs
  have hA4 : S.slots.acct (idx .mint) = abiMintAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hLm
  have hA5 : S.slots.acct (idx .vault) = depVaultAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hLv
  obtain ⟨s1, hs1⟩ : ∃ t, t = S.slots.sPre.writeU64 (S.slots.dataPtr 1 + stateBucketOff) res.1 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ t, t = s1.writeU64 (S.slots.dataPtr 0 + dexBucketOff) res.2.1 := ⟨_, rfl⟩
  obtain ⟨sMid, hsMid⟩ : ∃ t, t = s2.writeU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) res.2.2 := ⟨_, rfl⟩
  have hp1 : s1 = { S.slots.sPre with mem := s1.mem, stackSp := S.slots.sPre.stackSp } := writeU64_plain hs1
  have hp2 : s2 = { S.slots.sPre with mem := s2.mem, stackSp := S.slots.sPre.stackSp } := by
    rw [writeU64_plain hs2, hp1]
  have hp3 : sMid = { S.slots.sPre with mem := sMid.mem, stackSp := S.slots.sPre.stackSp } := by
    rw [writeU64_plain hsMid, hp2]
  have hDexSz : Dex.size.toNat ≤ (S.slots.acct (idx .dex)).data.size := by
    rw [hA0]
    decide +kernel
  have hStSz' : stateSize.toNat ≤ (S.slots.acct (idx .state)).data.size := by
    rw [hA1]
    exact hStSz
  have hf1 : MemStackOr S.slots.sPre s1 (TxCommitFrame.dirtyData S.slots [idx .state]) :=
    hs1 ▸ writeU64_dirty_step S (k := idx .state) hStSz' hStOff
  have hf2 : MemStackOr s1 s2 (TxCommitFrame.dirtyData S.slots [idx .dex]) :=
    hs2 ▸ writeU64_dirty_step S (k := idx .dex) hDexSz hDexOff
  have hf3 : MemStackOr s2 sMid (TxCommitFrame.dirtyData S.slots [idx .dex]) :=
    hsMid ▸ writeU64_dirty_step S (k := idx .dex) hDexSz (by decide)
  have hFw : MemStackOr S.slots.sPre sMid (TxCommitFrame.dirtyData S.slots [idx .state, idx .dex]) :=
    writes_join hf1 (hf2.trans_same hf3)
  have hTI := S.transferInputs (tok := idx .tokProg) (src := idx .tok)
    (mint := idx .mint) (dst := idx .vault) (auth := idx .auth)
    (by
      simp only [idx, vaultIndex, vaultSlotFin, Fin.ext_iff, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, not_or, and_true]
      decide)
    (S.metaWritable (idx .tok) rfl) (S.metaWritable (idx .vault) rfl)
    hA3 hA4 hA5 dep_tok_splFacts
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
      simp only [idx, vaultIndex, vaultSlotFin, Fin.ext_iff, List.mem_cons, List.not_mem_nil, or_false] at hi hMem
      rcases hi with h | h | h | h | h
      all_goals rcases hMem with hm | hm
      all_goals exact absurd (h.symm.trans hm) (by decide))
  have hAuthSig : SplTokenSpecs.accCallerSigner sMid (S.slots.slotPtr 2) = true := by
    have hPriv : sMid.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges := by rw [hp3]
    have hMem2 : sMid.mem (S.slots.slotPtr 2 + ABI.accIsSignerOffset) =
        S.slots.sPre.mem (S.slots.slotPtr 2 + ABI.accIsSignerOffset) :=
      ((S.slots.hdr_unchanged_of_inDirtyDataSlots hFw (S.nonDup (idx .auth)))
        (S.slots.slotPtr 2 + ABI.accIsSignerOffset) (by
          have hSpan : (S.slots.slotPtr 2).toNat + 88 < 2 ^ 64 := hJ.authoritySpan.2
          have h1 : ABI.accIsSignerOffset.toNat = 1 := rfl
          have h88 : (88 : UInt64).toNat = 88 := rfl
          have hAdd : (S.slots.slotPtr 2 + ABI.accIsSignerOffset).toNat = (S.slots.slotPtr 2).toNat + 1 :=
            u64_add_toNat_noWrap (by omega)
          change (S.slots.slotPtr 2).toNat ≤ (S.slots.slotPtr 2 + ABI.accIsSignerOffset).toNat ∧
            (S.slots.slotPtr 2 + ABI.accIsSignerOffset).toNat < (S.slots.slotPtr 2).toNat + 88
          omega)).symm
    unfold SplTokenSpecs.accCallerSigner
    rw [hPriv, hMem2]
    exact S.accCallerSigner (i := idx .auth) (List.mem_singleton_self _)
  have hRoom : StackRoom sMid 377 := by
    have hR : StackRoom S.slots.sPre 377 := S.room (by decide)
    unfold StackRoom at hR ⊢
    rw [hp3]
    exact hR
  obtain ⟨⟨⟩, t, eXfer, _, _⟩ := tokenTransferChecked_succeeds hJ hRoom hAuthSig
  refine ⟨t, ?_⟩
  unfold runVault7
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind]
  refine (bind_ok (fwd_parseStrict7 S.slots PErr.aliasedAccounts (Nat.le_refl 7) fun j _ => S.nonDup j).run).trans ?_
  dsimp only
  have hRunEq :
      (depositHandler stateSize stateMagic stateDexOff stateBucketOff dexBucketOff isMarket).run (pure 0)
        { slot := fun i : VaultSlot => match i with
            | .dex => S.slots.slotPtr 0 | .state => S.slots.slotPtr 1
            | .auth => S.slots.slotPtr 2 | .tok => S.slots.slotPtr 3
            | .mint => S.slots.slotPtr 4 | .vault => S.slots.slotPtr 5
            | .tokProg => S.slots.slotPtr 6
          ix := TxBuilderAuto.ixSlice S.slots, pid := S.slots.progIdPtr } S.slots.sPre =
      (depositHandler stateSize stateMagic stateDexOff stateBucketOff dexBucketOff isMarket).run
        (pure 0) cur S.slots.sPre := by
    congr 2
    dsimp only [cur, Query.slotCursor, idx, vaultIndex, vaultSlotFin]
    congr 1
    funext i
    cases i
    all_goals rfl
  refine hRunEq.trans ?_
  dsimp only [Query.CpiUpdate2.Performs] at hPerf
  rw [hPerf, hFs1, hFs2]
  dsimp only [depositHandler, splAfter, SplTransferCall.after, depositSplCall,
    cur, Query.slotCursor, idx, vaultIndex, vaultSlotFin]
  rw [wordStores_cons, wordStores_nil]
  have hD1 : AccountView.dataPtr (S.slots.slotPtr ↑(1 : Fin 7)) = S.slots.dataPtr 1 := rfl
  have hD0 : AccountView.dataPtr (S.slots.slotPtr ↑(0 : Fin 7)) = S.slots.dataPtr 0 := rfl
  rw [hD1, ← hs1, wordStores_cons, hD0, ← hs2, wordStores_cons, wordStores_nil, ← hsMid]
  dsimp only [SplTransferCall.run]
  rw [hAmt, hDec]
  exact eXfer.run

private theorem dep_data_props :
    depDexAcct.owner = abiVaultPid ∧
    UInt64.ofNat depDexAcct.data.size = Dex.size ∧
    byteArrayReadU32 depDexAcct.data 0 = MAGIC_DEX ∧
    byteArrayReadPubkey depDexAcct.data Dex.quoteMintOff.toNat = abiWMintKey ∧
    byteArrayReadPubkey depDexAcct.data Dex.vaultPdaOff.toNat = abiVaultKey ∧
    byteArrayReadU64 depDexAcct.data Dex.totalCapitalOff.toNat = 1_000_000 ∧
    byteArrayReadU64 depDexAcct.data Dex.totalInsuranceOff.toNat = 0 ∧
    byteArrayReadU64 depDexAcct.data Dex.vaultBalanceOff.toNat = 1_000_000 ∧
    byteArrayRead depDexAcct.data Dex.decimalsOff.toNat = 6 ∧
    depPflAcct.owner = abiVaultPid ∧
    UInt64.ofNat depPflAcct.data.size = PflOff.size ∧
    PflOff.size.toNat ≤ depPflAcct.data.size ∧
    byteArrayReadU32 depPflAcct.data 0 = MAGIC_PORTFOLIO ∧
    byteArrayReadPubkey depPflAcct.data PortfolioHeader.dexOff.toNat = abiDexKey ∧
    byteArrayReadU64 depPflAcct.data PortfolioHeader.capitalOff.toNat = 300_000 ∧
    depMktAcct.owner = abiVaultPid ∧
    UInt64.ofNat depMktAcct.data.size = Market.size ∧
    Market.size.toNat ≤ depMktAcct.data.size ∧
    byteArrayReadU32 depMktAcct.data 0 = MAGIC_MARKET ∧
    byteArrayReadPubkey depMktAcct.data Market.dexOff.toNat = abiDexKey ∧
    byteArrayRead depMktAcct.data Market.statusOff.toNat = STATUS_ACTIVE ∧
    byteArrayReadU64 depMktAcct.data Market.insuranceOff.toNat = 0 ∧
    abiMintAcct.owner = splTokenProgId ∧
    depVaultAcct.owner = splTokenProgId ∧
    byteArrayReadU64 (depositCollateralIx 40_000) 1 = 40_000 ∧
    byteArrayReadU64 (depositInsuranceIx 40_000) 1 = 40_000 := by
  decide +kernel

private theorem depCol_dispatch_ok :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx depColChain depColMetas [abiWOwnerKey] (depositCollateralIx 40_000) abiVaultPid) = .ok () t := by
  let S := depCol_localSetup [abiWOwnerKey]
  have hP := dep_data_props
  rw [dispatch_op6_eq S (by decide) (by decide)]
  unfold handleDepositCollateral depositCollateralHandler
  refine dep_forward_run S depCol_lookups.1 depCol_lookups.2.1 depCol_lookups.2.2.1
    depCol_lookups.2.2.2.1 depCol_lookups.2.2.2.2
    (depositHandler_bounded PflOff.size MAGIC_PORTFOLIO PortfolioHeader.dexOff
      PortfolioHeader.capitalOff Dex.totalCapitalOff false
      (by decide) (by decide) (by decide) (by decide) (fun h => by cases h))
    hP.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (r := ⟨40_000, 300_000, 1_000_000, 1_000_000, 6⟩) (res := (340_000, 1_040_000, 1_040_000))
    (fs₁ := [(PortfolioHeader.capitalOff, 340_000)])
    (fs₂ := [(Dex.totalCapitalOff, 1_040_000), (Dex.vaultBalanceOff, 1_040_000)])
    ?_ rfl rfl rfl rfl
  rw [depositHandler_eval_ok_iff]
  have hADex : (Query.inputs depColChain depColMetas [abiWOwnerKey] (depositCollateralIx 40_000) abiVaultPid
      (vaultIndex (Nat.le_refl 7))).acct .dex = depDexAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup depCol_lookups.1
  have hASt : (Query.inputs depColChain depColMetas [abiWOwnerKey] (depositCollateralIx 40_000) abiVaultPid
      (vaultIndex (Nat.le_refl 7))).acct .state = depPflAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup depCol_lookups.2.1
  have hAVault : (Query.inputs depColChain depColMetas [abiWOwnerKey] (depositCollateralIx 40_000) abiVaultPid
      (vaultIndex (Nat.le_refl 7))).acct .vault = depVaultAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup depCol_lookups.2.2.1
  have hAMint : (Query.inputs depColChain depColMetas [abiWOwnerKey] (depositCollateralIx 40_000) abiVaultPid
      (vaultIndex (Nat.le_refl 7))).acct .mint = abiMintAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup depCol_lookups.2.2.2.2
  rw [hADex, hASt, hAVault, hAMint]
  refine ⟨by decide, by decide, by decide, by decide, (fun h => by cases h),
    hP.1, hP.2.1, hP.2.2.1,
    hP.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by decide, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Or.inl rfl,
    hP.2.2.2.1, hP.2.2.2.2.1,
    hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, by decide,
    (fun h => by cases h),
    (by
      simp only [DepositRead.mk.injEq]
      exact ⟨hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
        hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
        hP.2.2.2.2.2.1.symm, hP.2.2.2.2.2.2.2.1.symm, hP.2.2.2.2.2.2.2.2.1.symm⟩),
    by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩

private theorem depIns_dispatch_ok :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx depInsChain depInsMetas [abiWOwnerKey] (depositInsuranceIx 40_000) abiVaultPid) = .ok () t := by
  let S := depIns_localSetup [abiWOwnerKey]
  have hP := dep_data_props
  rw [dispatch_op8_eq S (by decide) (by decide)]
  unfold handleDepositInsurance depositInsuranceHandler
  refine dep_forward_run S depIns_lookups.1 depIns_lookups.2.1 depIns_lookups.2.2.1
    depIns_lookups.2.2.2.1 depIns_lookups.2.2.2.2
    (depositHandler_bounded Market.size MAGIC_MARKET Market.dexOff
      Market.insuranceOff Dex.totalInsuranceOff true
      (by decide) (by decide) (by decide) (by decide) (fun _ => by decide))
    hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    (r := ⟨40_000, 0, 0, 1_000_000, 6⟩) (res := (40_000, 40_000, 1_040_000))
    (fs₁ := [(Market.insuranceOff, 40_000)])
    (fs₂ := [(Dex.totalInsuranceOff, 40_000), (Dex.vaultBalanceOff, 1_040_000)])
    ?_ rfl rfl rfl rfl
  rw [depositHandler_eval_ok_iff]
  let mIns := depositCollateralMetas abiDexKey abiWMktKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey
  have hADex : (Query.inputs depInsChain mIns [abiWOwnerKey] (depositInsuranceIx 40_000) abiVaultPid
      (vaultIndex (n := mIns.length) (Nat.le_refl 7))).acct .dex = depDexAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup depIns_lookups.1
  have hASt : (Query.inputs depInsChain mIns [abiWOwnerKey] (depositInsuranceIx 40_000) abiVaultPid
      (vaultIndex (n := mIns.length) (Nat.le_refl 7))).acct .state = depMktAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup depIns_lookups.2.1
  have hAVault : (Query.inputs depInsChain mIns [abiWOwnerKey] (depositInsuranceIx 40_000) abiVaultPid
      (vaultIndex (n := mIns.length) (Nat.le_refl 7))).acct .vault = depVaultAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup depIns_lookups.2.2.1
  have hAMint : (Query.inputs depInsChain mIns [abiWOwnerKey] (depositInsuranceIx 40_000) abiVaultPid
      (vaultIndex (n := mIns.length) (Nat.le_refl 7))).acct .mint = abiMintAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup depIns_lookups.2.2.2.2
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  dsimp only [mIns] at hADex hASt hAVault hAMint
  rw [hADex, hASt, hAVault, hAMint]
  refine ⟨by decide, by decide, by decide, by decide,
    (fun _ => ⟨by decide, by decide⟩),
    hP.1, hP.2.1, hP.2.2.1,
    hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by decide, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Or.inl rfl,
    hP.2.2.2.1, hP.2.2.2.2.1,
    hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, by decide,
    (fun _ => Or.inl hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
    (by
      simp only [DepositRead.mk.injEq]
      exact ⟨hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm,
        hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
        hP.2.2.2.2.2.2.1.symm, hP.2.2.2.2.2.2.2.1.symm, hP.2.2.2.2.2.2.2.2.1.symm⟩),
    by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩

theorem depositCollateralBooksAndOwnerNV_proved : DepositCollateralBooksAndOwnerNV := by
  let S := depCol_localSetup [abiWOwnerKey]
  obtain ⟨t, hEq⟩ := depCol_dispatch_ok
  have hOk : coreOk depColChain abiVaultPid depColMetas [abiWOwnerKey] (depositCollateralIx 40_000) = true := by
    unfold coreOk Contract.succeeded
    rw [hEq]
  have hNe22 : abiVaultPid ≠ splToken2022ProgId := by decide +kernel
  have hPos : 0 < (depositCollateralIx 40_000).size := by decide
  have hOp : byteArrayRead (depositCollateralIx 40_000) 0 = IxOp.depositCollateral := by decide
  have hAmtRead : byteArrayReadU64 (depositCollateralIx 40_000) 1 = 40_000 := by decide +kernel
  obtain ⟨dex', pfl', owner', srcTok', mint', vault', tok', rest', d', p', hMs,
    _, _, _, _, _, _, hdFound, hdRead, hSolImp, hpFound, ⟨hpRead, _⟩, _, hSpl⟩ :=
    depositCollateralBooksAndOwner_proved depColChain abiVaultPid depColMetas [abiWOwnerKey]
      (depositCollateralIx 40_000) S depCol_vaultLive hNe22 hPos hOp hOk
  have hMsEq : depColMetas = ⟨abiDexKey, true⟩ :: ⟨abiWPflKey, true⟩ :: ⟨abiWOwnerKey, false⟩ ::
      ⟨abiWDestKey, true⟩ :: ⟨abiWMintKey, false⟩ :: ⟨abiVaultKey, true⟩ :: ⟨splTokenProgId, false⟩ :: [] := rfl
  rw [hMsEq] at hMs
  simp only [List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
  obtain ⟨_, ⟨⟨src', hSrcFound, _, hSrcAmt⟩, ⟨v', hVFound, _, hVAmt⟩⟩, _⟩ := hSpl rfl
  have hDexEq : depColChain.acctOrEmpty abiDexKey = depDexAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup depCol_lookups.1
  have hPflEq : depColChain.acctOrEmpty abiWPflKey = depPflAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup depCol_lookups.2.1
  have hVaultEq : depColChain.acctOrEmpty abiVaultKey = depVaultAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup depCol_lookups.2.2.1
  have hSrcEq : depColChain.acctOrEmpty abiWDestKey = depSrcAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup depCol_lookups.2.2.2.1
  have hSol0 : dexSolvent (Dex.readBytes depDexAcct.data) := by
    unfold dexSolvent
    decide +kernel
  refine ⟨depColChain, abiVaultPid, abiDexKey, abiWPflKey, abiWOwnerKey, abiWDestKey, abiWMintKey,
    abiVaultKey, depDexAcct, depPflAcct, depSrcAcct, depVaultAcct, d', p', src', v', 40_000,
    S, depCol_vaultLive, hNe22, hPos, hOp, by decide,
    depCol_lookups.1, depCol_lookups.2.1, depCol_lookups.2.2.2.1, depCol_lookups.2.2.1, hSol0,
    hOk, hdFound, hpFound, hSrcFound, hVFound, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [↓reduceIte] at hdRead ⊢
    rw [hdRead, hDexEq, hAmtRead]
  · simp only [↓reduceIte] at hdRead ⊢
    rw [hdRead, hDexEq, hAmtRead]
  · simp only [↓reduceIte] at hpRead ⊢
    rw [hpRead, hPflEq, hAmtRead]
  · simp only [↓reduceIte] at hSrcAmt ⊢
    rw [hSrcAmt, hSrcEq, hAmtRead]
  · simp only [↓reduceIte] at hVAmt ⊢
    rw [hVAmt, hVaultEq, hAmtRead]
  · exact hSolImp (hDexEq.symm ▸ hSol0)

theorem depositCollateralRejectsUnsignedNV_proved : DepositCollateralRejectsUnsignedNV := by
  have hS := depCol_localSetup []
  have hPos : 0 < (depositCollateralIx 40_000).size := by decide
  have hOp : byteArrayRead (depositCollateralIx 40_000) 0 = IxOp.depositCollateral := by decide
  obtain ⟨hFail, hKeep⟩ := depositCollateralRejectsUnsigned_proved depColChain abiVaultPid
    ⟨abiDexKey, true⟩ ⟨abiWPflKey, true⟩ ⟨abiWOwnerKey, false⟩ ⟨abiWDestKey, true⟩
    ⟨abiWMintKey, false⟩ ⟨abiVaultKey, true⟩ ⟨splTokenProgId, false⟩ [] [] (depositCollateralIx 40_000)
    hS hPos hOp (Or.inl (by simp))
  have hSignedOk : coreOk depColChain abiVaultPid depColMetas [abiWOwnerKey] (depositCollateralIx 40_000) = true := by
    obtain ⟨t, hEq⟩ := depCol_dispatch_ok
    unfold coreOk Contract.succeeded
    rw [hEq]
  exact ⟨depColChain, abiVaultPid, abiDexKey, abiWPflKey, abiWOwnerKey, abiWDestKey, abiWMintKey,
    abiVaultKey, depPflAcct, 40_000, hS, hPos, hOp, depCol_lookups.2.1,
    by decide +kernel, hFail, hKeep, hSignedOk⟩

theorem depositInsuranceBooksAndSolvencyNV_proved : DepositInsuranceBooksAndSolvencyNV := by
  let S := depIns_localSetup [abiWOwnerKey]
  obtain ⟨t, hEq⟩ := depIns_dispatch_ok
  have hOk : coreOk depInsChain abiVaultPid depInsMetas [abiWOwnerKey] (depositInsuranceIx 40_000) = true := by
    unfold coreOk Contract.succeeded
    rw [hEq]
  have hNe22 : abiVaultPid ≠ splToken2022ProgId := by decide +kernel
  have hPos : 0 < (depositInsuranceIx 40_000).size := by decide
  have hOp : byteArrayRead (depositInsuranceIx 40_000) 0 = IxOp.depositInsurance := by decide
  have hAmtRead : byteArrayReadU64 (depositInsuranceIx 40_000) 1 = 40_000 := by decide +kernel
  obtain ⟨dex', mkt', dep', srcTok', mint', vault', tok', rest', d', m', hMs,
    _, _, _, _, _, _, hdFound, hdRead, hSolImp, hmFound, hmRead, _, hSpl⟩ :=
    depositInsuranceBooksAndSolvency_proved depInsChain abiVaultPid depInsMetas [abiWOwnerKey]
      (depositInsuranceIx 40_000) S depIns_vaultLive hNe22 hPos hOp hOk
  have hMsEq : depInsMetas = ⟨abiDexKey, true⟩ :: ⟨abiWMktKey, true⟩ :: ⟨abiWOwnerKey, false⟩ ::
      ⟨abiWDestKey, true⟩ :: ⟨abiWMintKey, false⟩ :: ⟨abiVaultKey, true⟩ :: ⟨splTokenProgId, false⟩ :: [] := rfl
  rw [hMsEq] at hMs
  simp only [List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
  obtain ⟨_, ⟨⟨src', hSrcFound, _, hSrcAmt⟩, ⟨v', hVFound, _, hVAmt⟩⟩, _⟩ := hSpl rfl
  have hDexEq : depInsChain.acctOrEmpty abiDexKey = depDexAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup depIns_lookups.1
  have hMktEq : depInsChain.acctOrEmpty abiWMktKey = depMktAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup depIns_lookups.2.1
  have hVaultEq : depInsChain.acctOrEmpty abiVaultKey = depVaultAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup depIns_lookups.2.2.1
  have hSrcEq : depInsChain.acctOrEmpty abiWDestKey = depSrcAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup depIns_lookups.2.2.2.1
  have hSol0 : dexSolvent (Dex.readBytes depDexAcct.data) := by
    unfold dexSolvent
    decide +kernel
  refine ⟨depInsChain, abiVaultPid, abiDexKey, abiWMktKey, abiWOwnerKey, abiWDestKey, abiWMintKey,
    abiVaultKey, depDexAcct, depMktAcct, depSrcAcct, depVaultAcct, d', m', src', v', 40_000,
    S, depIns_vaultLive, hNe22, hPos, hOp, by decide,
    depIns_lookups.1, depIns_lookups.2.1, depIns_lookups.2.2.2.1, depIns_lookups.2.2.1, hSol0,
    hOk, hdFound, hmFound, hSrcFound, hVFound, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [↓reduceIte] at hdRead ⊢
    rw [hdRead, hDexEq, hAmtRead]
  · simp only [↓reduceIte] at hdRead ⊢
    rw [hdRead, hDexEq, hAmtRead]
  · simp only [↓reduceIte] at hmRead ⊢
    rw [hmRead, hMktEq, hAmtRead]
  · simp only [↓reduceIte] at hSrcAmt ⊢
    rw [hSrcAmt, hSrcEq, hAmtRead]
  · simp only [↓reduceIte] at hVAmt ⊢
    rw [hVAmt, hVaultEq, hAmtRead]
  · exact hSolImp (hDexEq.symm ▸ hSol0)

theorem depositInsuranceRejectsUnsignedNV_proved : DepositInsuranceRejectsUnsignedNV := by
  have hS := depIns_localSetup []
  have hPos : 0 < (depositInsuranceIx 40_000).size := by decide
  have hOp : byteArrayRead (depositInsuranceIx 40_000) 0 = IxOp.depositInsurance := by decide
  obtain ⟨hFail, hKeep⟩ := depositInsuranceRejectsUnsigned_proved depInsChain abiVaultPid
    ⟨abiDexKey, true⟩ ⟨abiWMktKey, true⟩ ⟨abiWOwnerKey, false⟩ ⟨abiWDestKey, true⟩
    ⟨abiWMintKey, false⟩ ⟨abiVaultKey, true⟩ ⟨splTokenProgId, false⟩ [] [] (depositInsuranceIx 40_000)
    hS hPos hOp (Or.inl (by simp))
  have hSignedOk : coreOk depInsChain abiVaultPid depInsMetas [abiWOwnerKey] (depositInsuranceIx 40_000) = true := by
    obtain ⟨t, hEq⟩ := depIns_dispatch_ok
    unfold coreOk Contract.succeeded
    rw [hEq]
  exact ⟨depInsChain, abiVaultPid, abiDexKey, abiWMktKey, abiWOwnerKey, abiWDestKey, abiWMintKey,
    abiVaultKey, depMktAcct, 40_000, hS, hPos, hOp, depIns_lookups.2.1,
    by decide +kernel, hFail, hKeep, hSignedOk⟩

end Percolator.Core.Proofs
