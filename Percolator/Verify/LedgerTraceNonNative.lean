import Percolator.Verify.PromiseCoreCompiledBridge

/-!
# Non-native SPL `LedgerTrace` discharge (`percolator-lean#229`)

Discharges the external SPL `token` survival and `NativeAccounting` premises of
`PromiseCoreCompiledBridge.LedgerTrace` for **non-native owner-signed classic SPL `TransferChecked`**
(`splIsNative = 0`, matching `LeanSVM.Verify.SplTokenSpecs.SplTransferSlots.hSrcNonNat`).
Wrapped-SOL native SPL accounts (`splIsNative ≠ 0`) and arbitrary non-`TransferChecked` external SPL
instructions remain explicitly on raw `LedgerTrace.external` with its explicit `token` premise.

Exports:
* `NonNativeSplLedger`, `NonNativeVault`, `LiveLedger`, `ledgerFunds_of_nonNative`,
  `nonNativeVault_of_ledger`: non-native ledger funding and vault predicates.
* `external_nonNative_splTransfer_discharges_token` & `ledgerTrace_externalNonNativeSplTransfer`:
  discharges `AgaveExternalIxStep splTokenProgId`, `NativeAccounting`, initialized-SPL lamport
  survival, and `reapLedger` idempotence directly from `SplTokenSpecs.tokenTransferChecked_ok`.

Multi-step trace assembly (`CorePostGenesisTrace`) and safety theorems live in
`Percolator.Verify.CoreGenesisLedgerTrace`.
-/

set_option autoImplicit false

namespace Percolator.Verify.LedgerTraceNonNative

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.TypedAccounts
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedToken2022Guard
open Percolator.Verify.PromiseCoreCompiledBridge
open Percolator.Verify.PromiseCoreWaveHandlers (slotKey TokenOp DirectOp)
open Percolator.Verify.PromiseCoreWaveHandlersLiq (core_wave_handlers)

/-! ## 1. Non-native SPL ledger & live-lamport predicates -/

/-- No SPL Token v1 165-byte account in `c` is a wrapped-SOL native account (`splIsNative ≠ 0`).
    Matches the non-native scope of `LeanSVM.Verify.SplTokenSpecs` (`SplTransferSlots.hSrcNonNat`).
    Wrapped-SOL native SPL mints are explicitly out of scope. -/
def NonNativeSplLedger (c : Chain) : Prop :=
  ∀ k a, c.accts k = some a → ¬ NativeAccount a

/-- The tracked vault account is a non-native SPL token account (`splIsNative = 0`). -/
def NonNativeVault (w : TypedWorld) (c : Chain) : Prop :=
  (c.acctOrEmpty w.vaultKey).splIsNative = 0

/-- Every present account in `c` holds nonzero lamports (`LedgerFunds.live`). -/
def LiveLedger (c : Chain) : Prop :=
  ∀ k a, c.accts k = some a → a.lamports ≠ 0

/-- Under `w.Inv c`, a `NonNativeSplLedger` implies `NonNativeVault w c` (`splIsNative = 0`). -/
theorem nonNativeVault_of_ledger {w : TypedWorld} {c : Chain}
    (nonNative : NonNativeSplLedger c) (inv : w.Inv c) : NonNativeVault w c := by
  obtain ⟨_, vA, _, _, _, _, hV, hInit, _⟩ := inv
  have hNotNat : ¬ NativeAccount vA := nonNative w.vaultKey vA hV
  unfold NonNativeVault Chain.acctOrEmpty
  rw [hV]
  exact Classical.byContradiction fun hNz => hNotNat ⟨hInit.1, hInit.2.1, hNz⟩

/-- On a non-native SPL ledger, `LiveLedger c` alone yields `LedgerFunds c` (the native-SPL reserve
    obligation `LedgerFunds.backed` is vacuous when no `NativeAccount` exists). -/
theorem ledgerFunds_of_nonNative {c : Chain} (live : LiveLedger c) (nonNative : NonNativeSplLedger c) :
    LedgerFunds c :=
  ⟨live, fun k a ha hNat => (nonNative k a ha hNat).elim⟩

/-- Any chain with no `NativeAccount` satisfies `NativeAccounting` from any pre-state. -/
theorem nativeAccounting_of_nonNative {c raw : Chain} (nonNative : NonNativeSplLedger raw) :
    NativeAccounting c raw :=
  fun k b hb hNat => (nonNative k b hb hNat).elim

/-- `commitTx` preserves `LiveLedger` unconditionally (without needing `NativeAccounting`):
    non-writable accounts keep their entry lamports and writable zero-lamport accounts are reaped. -/
theorem liveLedger_commitTx {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {post : SvmState}
    (live : LiveLedger c) : LiveLedger (commitTx c ms sg post) := by
  intro k a ha
  cases wr : metaIsWritable ms k with
  | false => exact live k a ((commitTx_not_writable_eq c ms sg post wr).symm.trans ha)
  | true =>
    obtain ⟨_, _, _, _, write⟩ := commitTx_writable_slot c ms sg post wr
    dsimp only at write
    rw [write] at ha
    split at ha
    · cases ha
    · rename_i nz
      cases ha
      exact fun eq => nz (beq_iff_eq.mpr eq)

/-- `reapLedger` is the identity on any `LiveLedger` chain. -/
theorem reapLedger_eq_of_live {c : Chain} (live : LiveLedger c) : reapLedger c = c := by
  have hAccts : (reapLedger c).accts = c.accts := by
    funext k
    cases h : c.accts k with
    | none =>
      cases h' : (reapLedger c).accts k with
      | none => rfl
      | some b =>
        have hb := (reapLedger_some.mp h').1
        rw [h] at hb
        cases hb
    | some a =>
      exact reapLedger_some.mpr ⟨h, live k a h⟩
  cases c with
  | mk accts slot es ep lse ut rent kc =>
    simp only [reapLedger] at hAccts ⊢
    congr

/-! ## 2. Discharging external non-native SPL `TransferChecked` via `SplTokenSpecs` -/

section NonAmt
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {progId : Pubkey}
  {sPost : SvmState} {k : Pubkey} {a a' : ChainAcct} {j : Nat}
  (hB : AgaveTxBounds c ms sg ix) (hj : j < ms.length) (hkj : (ms[j]'hj).key = k)
  (hnd : ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isDup = false)
  (hw : metaIsWritable ms k = true) (hPre : c.accts k = some a)
  (hPost : (commitTx c ms sg sPost).accts k = some a') (hSzPre : a.data.size = 165)
  (hSzPost : a'.data.size = 165)
  (hAgree : ∀ i : Nat, i < 165 → SplNonAmountOff i →
    sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + UInt64.ofNat i) =
      (serializeTx c ms sg ix progId).mem
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + UInt64.ofNat i))
include hB hj hkj hnd hw hPre hPost hSzPre hSzPost hAgree

private theorem slot_byte_readback {i : Nat} (hi : i < 165) (hna : SplNonAmountOff i) :
    byteArrayRead a'.data i = byteArrayRead a.data i := by
  have hPostB := commitTx_slot_readU8 c ms sg sPost hj hkj hnd hw hPost i (by omega)
  have hOr : c.acctOrEmpty (ms[j]'hj).key = a := by
    unfold Chain.acctOrEmpty
    rw [hkj, hPre]
  have hPreB := serializeTx_slot_readU8 c ms sg ix progId hB hj hnd i (by
    rw [hOr]
    omega)
  rw [hOr] at hPreB
  change (serializeTx c ms sg ix progId).mem _ = _ at hPreB
  rw [hPostB, hAgree i hi hna, hPreB]

private theorem spl_nonAmt_u32_eq {off : Nat} (h0 : off + 3 < 165)
    (hna : ∀ m, m < 4 → SplNonAmountOff (off + m)) :
    byteArrayReadU32 a'.data off = byteArrayReadU32 a.data off := by
  have hb (m : Nat) (hm : m < 4) : byteArrayRead a'.data (off + m) = byteArrayRead a.data (off + m) :=
    slot_byte_readback hB hj hkj hnd hw hPre hPost hSzPre hSzPost hAgree (by omega) (hna m hm)
  unfold byteArrayReadU32
  rw [show off = off + 0 from rfl, hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]

private theorem spl_nonAmt_pk_eq {off : Nat} (h0 : off + 31 < 165)
    (hna : ∀ m, m < 32 → SplNonAmountOff (off + m)) :
    byteArrayReadPubkey a'.data off = byteArrayReadPubkey a.data off := by
  have h8 (w : Nat) (hw8 : w < 4) :
      byteArrayReadU64 a'.data (off + w * 8) = byteArrayReadU64 a.data (off + w * 8) := by
    have lo := spl_nonAmt_u32_eq hB hj hkj hnd hw hPre hPost hSzPre hSzPost hAgree (off := off + w * 8)
      (by omega) (fun m hm => by
        rw [Nat.add_assoc]
        exact hna (w * 8 + m) (by omega))
    have hi := spl_nonAmt_u32_eq hB hj hkj hnd hw hPre hPost hSzPre hSzPost hAgree (off := off + w * 8 + 4)
      (by omega) (fun m hm => by
        rw [Nat.add_assoc, Nat.add_assoc]
        exact hna (w * 8 + (4 + m)) (by omega))
    unfold byteArrayReadU64
    rw [lo, hi]
  unfold byteArrayReadPubkey
  have e0 := h8 0 (by decide)
  have e1 := h8 1 (by decide)
  have e2 := h8 2 (by decide)
  have e3 := h8 3 (by decide)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at e0 e1 e2 e3
  rw [e0, e1, e2, e3]
end NonAmt

/-- **External non-native SPL Token v1 `TransferChecked` discharge.**
    Directly from `LeanSVM.Verify.SplTokenSpecs.tokenTransferChecked_ok` (non-native scope
    `S.hSrcNonNat : S.srcAcct.splIsNative = 0`) and `LiveLedger c`, derives:
    1. `AgaveExternalIxStep splTokenProgId` for `raw := commitTx c ms sg sPost`,
    2. `NativeAccounting c raw` (zero post-state native-accounting premise),
    3. `∀ k a, raw.accts k = some a → a.isInitSplTokenV1 → a.lamports ≠ 0` (zero external SPL
       survival premise), and
    4. `reapLedger raw = raw`. -/
theorem external_nonNative_splTransfer_discharges_token
    {w : TypedWorld} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {sPost : SvmState} {amount : UInt64} {decimals : UInt8}
    (hB : AgaveTxBounds c ms sg ix)
    (hSigValid : ExternalSignersValid w.isOffCurve (· = w.vaultKey) w.allowedSigners sg)
    (S : SplTransferSlots c ms sg ix progId (serializeTx c ms sg ix progId))
    (hLive : LiveLedger c)
    (hOk : CPI.tokenTransferChecked
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iTok)
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iSrc)
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iMint)
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iDst)
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iAuth)
        amount decimals (serializeTx c ms sg ix progId) = .ok () sPost) :
    let raw := commitTx c ms sg sPost
    AgaveExternalIxStep splTokenProgId w.isOffCurve (· = w.vaultKey) w.allowedSigners c raw ∧
    NativeAccounting c raw ∧
    (∀ k a, raw.accts k = some a → a.isInitSplTokenV1 → a.lamports ≠ 0) ∧
    reapLedger raw = raw := by
  intro raw
  have hLiveRaw : LiveLedger raw := liveLedger_commitTx hLive
  have hReap : reapLedger raw = raw := reapLedger_eq_of_live hLiveRaw
  have hPol : CpiPolicyAgave progId defaultCpiHandler := defaultCpiHandler_satisfies_cpiPolicyAgave progId
  have hSrcLam : S.srcAcct.lamports ≠ 0 := hLive _ _ S.hSrcGet
  have hDstLam : S.dstAcct.lamports ≠ 0 := hLive _ _ S.hDstGet
  have hSpLo : 376 ≤ (serializeTx c ms sg ix progId).stackSp.toNat := by
    have : (serializeTx c ms sg ix progId).stackSp = STACK_MEM_HI := rfl
    rw [this]
    decide
  have hSpHi : (serializeTx c ms sg ix progId).stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have : (serializeTx c ms sg ix progId).stackSp = STACK_MEM_HI := rfl
    rw [this]
    exact Nat.le_refl _
  obtain ⟨hAuthSig, ⟨src', hSrcPost, hSrcInit', hSrcOwn', hSrcSz', hSrcMint', hSrcWallet', hSrcSt',
      hSrcDel0', hSrcNonNat', hBalLe', hSrcBal'⟩,
      ⟨dst', hDstPost, hDstInit', hDstOwn', hDstSz', hDstMint', hDstWallet', hDstSt',
      hDstDelOpt', hDstNonNat', hNoOv', hDstBal'⟩, hOthers⟩ :=
    commitTx_tokenTransferChecked_ok hB hPol S hSrcLam hDstLam rfl hSpLo hSpHi hOk
  have hIS := serializeTx_slot_info c ms sg ix progId hB S.hiSrc S.hNdSrc
  have hID := serializeTx_slot_info c ms sg ix progId hB S.hiDst S.hNdDst
  have hIA := serializeTx_slot_info c ms sg ix progId hB S.hiAuth S.hNdAuth
  have hIT := serializeTx_slot_info c ms sg ix progId hB S.hiTok S.hNdTok
  have hIM := serializeTx_slot_info c ms sg ix progId hB S.hiMint S.hNdMint
  have hOrS : c.acctOrEmpty (ms[S.iSrc]'S.hiSrc).key = S.srcAcct := by
    unfold Chain.acctOrEmpty
    rw [S.hSrcGet]
  have hOrD : c.acctOrEmpty (ms[S.iDst]'S.hiDst).key = S.dstAcct := by
    unfold Chain.acctOrEmpty
    rw [S.hDstGet]
  have hPS := hIS.2.1
  rw [hOrS, S.hSrcInit.2.1] at hPS
  have hPD := hID.2.1
  rw [hOrD, S.hDstInit.2.1] at hPD
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDS := serializeTx_nonDup_disj_slots c ms sg ix progId hB S.hiSrc S.hiDst S.hNeSD S.hNdSrc S.hNdDst
  rw [hOrS, hOrD, S.hSrcInit.2.1, S.hDstInit.2.1] at hDS
  have hSD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iSrc) (by omega)
  have hDD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iDst) (by omega)
  have hKeySD : accKey (serializeTx c ms sg ix progId) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iSrc) ≠
      accKey (serializeTx c ms sg ix progId) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iDst) := by
    unfold accKey
    rw [hIS.2.2.2.1, hID.2.2.2.1]
    exact txAccSpecs_nonDup_key_ne c ms sg S.hiSrc S.hiDst S.hNeSD S.hNdSrc S.hNdDst
  have hSrcSzOr : 72 + 4 ≤ (c.acctOrEmpty (ms[S.iSrc]'S.hiSrc).key).data.size := by
    rw [hOrS, S.hSrcInit.2.1]
    decide
  have hSrcSz109 : 109 + 4 ≤ (c.acctOrEmpty (ms[S.iSrc]'S.hiSrc).key).data.size := by
    rw [hOrS, S.hSrcInit.2.1]
    decide
  have hSrcSz32 : 32 + 32 ≤ (c.acctOrEmpty (ms[S.iSrc]'S.hiSrc).key).data.size := by
    rw [hOrS, S.hSrcInit.2.1]
    decide
  have hSrcDel0Mem := (hOrS ▸ serializeTx_slot_readU32 c ms sg ix progId hB S.hiSrc S.hNdSrc 72
    hSrcSzOr).trans S.hSrcDel0
  have hSrcNonNatMem := (hOrS ▸ serializeTx_slot_readU32 c ms sg ix progId hB S.hiSrc S.hNdSrc 109
    hSrcSz109).trans S.hSrcNonNat
  have hTokId := hIT.2.2.2.1.trans S.hTokKey
  have hDisjSD : spansDisjoint (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iSrc) 253
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iDst) 253 := by
    unfold spansDisjoint
    have : (253 : UInt64).toNat = 253 := rfl
    omega
  have hIT2 := hIT.2.1
  have hIM2 := hIM.2.1
  have hIA2 := hIA.2.1
  have hRaw := tokenTransferChecked_ok hPol rfl hSpLo hSpHi
    hIT.1 (by omega) hTokId hIS.1 (by omega) hID.1 (by omega)
    hIM.1 (by omega) hIA.1 (by omega)
    hKeySD hDisjSD hSrcDel0Mem hSrcNonNatMem hOk
  have hS64 := ptr_add (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iSrc)) 64 64 (by omega)
  have hD64 := ptr_add (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iDst)) 64 64 (by omega)
  have hN8 : (8 : UInt64).toNat = 8 := rfl
  have hN32 : (32 : UInt64).toNat = 32 := rfl
  have hFr := hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSrcWalletEqAuth : S.srcAcct.splOwner = (ms[S.iAuth]'S.hiAuth).key := by
    have h1 := hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    unfold accKey at h1
    rw [hIA.2.2.2.1] at h1
    have hPostOwn : splOwner sPost (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iSrc) =
        splOwner (serializeTx c ms sg ix progId) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iSrc) := by
      unfold splOwner SPL_TOKEN_OWNER_OFF
      have h32 := ptr_add (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iSrc)) 32 32 (by omega)
      refine readPubkey_eq_of_memEqRange (by omega) fun x hx => ?_
      unfold inSpan at hx
      refine hFr x (by omega) fun hf => ?_
      rcases hf with f | f
      all_goals
        unfold inSpan at f
        omega
    have hPreOwn : splOwner (serializeTx c ms sg ix progId) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iSrc) =
        S.srcAcct.splOwner := by
      unfold splOwner SPL_TOKEN_OWNER_OFF ChainAcct.splOwner
      exact hOrS ▸ serializeTx_slot_readPubkey c ms sg ix progId hB S.hiSrc S.hNdSrc 32 hSrcSz32
    rw [← hPreOwn, ← hPostOwn]
    exact h1
  have hDstWrt : metaIsWritable ms (ms[S.iDst]'S.hiDst).key = true :=
    (accCallerWritable_iff_metaIsWritable c ms sg ix progId hB rfl S.hiDst S.hNdDst).mp
      hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNoneKept : ∀ k, k ≠ (ms[S.iSrc]'S.hiSrc).key → k ≠ (ms[S.iDst]'S.hiDst).key →
      c.accts k = none → raw.accts k = none := by
    intro k hkS hkD hNone
    cases hw : metaIsWritable ms k with
    | false => exact (commitTx_not_writable_eq c ms sg sPost hw).trans hNone
    | true =>
      obtain ⟨j, hj, hkj, hndj, -⟩ := commitTx_writable_slot c ms sg sPost hw
      have hjS : j ≠ S.iSrc := fun h => hkS (h ▸ hkj.symm)
      have hjD : j ≠ S.iDst := fun h => hkD (h ▸ hkj.symm)
      have hIJ := serializeTx_slot_info c ms sg ix progId hB hj hndj
      have hDJ1 := serializeTx_nonDup_disj_slots c ms sg ix progId hB hj S.hiSrc hjS hndj S.hNdSrc
      have hDJ2 := serializeTx_nonDup_disj_slots c ms sg ix progId hB hj S.hiDst hjD hndj S.hNdDst
      rw [hOrS, S.hSrcInit.2.1] at hDJ1
      rw [hOrD, S.hDstInit.2.1] at hDJ2
      have hJLo := hIJ.1
      refine commitTx_slot_reaped_of_mem_agree c ms sg ix progId sPost hB hNone hw hj hkj hndj fun x hxLo hxHi => ?_
      refine hFr x (by omega) fun hf => ?_
      rcases hf with f | f
      all_goals
        unfold inSpan at f
        omega
  have hOtherEq : ∀ k, k ≠ (ms[S.iSrc]'S.hiSrc).key → k ≠ (ms[S.iDst]'S.hiDst).key →
      raw.accts k = c.accts k := by
    intro k hkS hkD
    cases hGet : c.accts k with
    | none => exact hNoneKept k hkS hkD hGet
    | some a => exact hOthers k a hkS hkD hGet (fun _ => hLive k a hGet) (fun _ _ _ _ _ _ => rfl)
  have hDstNonAmt : ∀ i : Nat, i < 165 → SplNonAmountOff i →
      sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iDst) + UInt64.ofNat i) =
        (serializeTx c ms sg ix progId).mem
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iDst) + UInt64.ofNat i) := by
    intro i hi hna
    have hAi := u64_add_ofNat_toNat_noWrap
      (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iDst)) (k := i) (by omega)
    refine hFr _ (by omega) fun hf => ?_
    rcases hf with f | f
    · unfold inSpan at f
      omega
    · unfold inSpan at f
      rcases hna with h1 | h2
      · omega
      · omega
  have hDstDelEq : dst'.splDelegate = S.dstAcct.splDelegate :=
    spl_nonAmt_pk_eq hB S.hiDst rfl S.hNdDst hDstWrt S.hDstGet hDstPost S.hDstInit.2.1 hDstSz' hDstNonAmt
      (by decide) (fun m hm => Or.inr (by omega))
  have hDstCloseOptEq : dst'.splCloseAuthOpt = S.dstAcct.splCloseAuthOpt :=
    spl_nonAmt_u32_eq hB S.hiDst rfl S.hNdDst hDstWrt S.hDstGet hDstPost S.hDstInit.2.1 hDstSz' hDstNonAmt
      (by decide) (fun m hm => Or.inr (by omega))
  have hDstCloseEq : dst'.splCloseAuth = S.dstAcct.splCloseAuth :=
    spl_nonAmt_pk_eq hB S.hiDst rfl S.hNdDst hDstWrt S.hDstGet hDstPost S.hDstInit.2.1 hDstSz' hDstNonAmt
      (by decide) (fun m hm => Or.inr (by omega))
  have hExt : AgaveExternalIxStep splTokenProgId w.isOffCurve (· = w.vaultKey) w.allowedSigners c raw := by
    refine ⟨Nat.le_refl _, ?_, ?_, ?_⟩
    · intro k a hGet hOwnNe
      have hkS : k ≠ (ms[S.iSrc]'S.hiSrc).key := by
        intro eq
        rw [eq, S.hSrcGet] at hGet
        cases hGet
        exact hOwnNe S.hSrcInit.1
      have hkD : k ≠ (ms[S.iDst]'S.hiDst).key := by
        intro eq
        rw [eq, S.hDstGet] at hGet
        cases hGet
        exact hOwnNe S.hDstInit.1
      exact ⟨a.lamports, Nat.le_refl _, (hOtherEq k hkS hkD).trans hGet⟩
    · intro targetProg k a' hNeT hFresh hPost hOwnT
      have hkS : k ≠ (ms[S.iSrc]'S.hiSrc).key := by
        intro eq
        rw [eq, hSrcPost] at hPost
        cases hPost
        exact hNeT (hOwnT.symm.trans hSrcOwn')
      have hkD : k ≠ (ms[S.iDst]'S.hiDst).key := by
        intro eq
        rw [eq, hDstPost] at hPost
        cases hPost
        exact hNeT (hOwnT.symm.trans hDstOwn')
      rw [hOtherEq k hkS hkD] at hPost
      rcases hFresh with hNone | ⟨a, hGet, hOwnNe⟩
      · rw [hNone] at hPost
        cases hPost
      · rw [hGet] at hPost
        cases hPost
        exact (hOwnNe hOwnT).elim
    · intro _
      refine ⟨sg, hSigValid, fun k a hGet hInit => ?_⟩
      by_cases hkS : k = (ms[S.iSrc]'S.hiSrc).key
      · rw [hkS, S.hSrcGet] at hGet
        cases hGet
        exact Or.inr (Or.inl (hSrcWalletEqAuth ▸ hAuthSig))
      · by_cases hkD : k = (ms[S.iDst]'S.hiDst).key
        · rw [hkD, S.hDstGet] at hGet
          cases hGet
          refine Or.inl ⟨dst', hkD ▸ hDstPost, hDstInit', hDstMint', hDstWallet', hDstDelOpt',
            hDstDelEq, hDstCloseOptEq, hDstCloseEq, ?_⟩
          rw [hDstBal', UInt64.toNat_add, Nat.mod_eq_of_lt hNoOv']
          exact Nat.le_add_right _ _
        · exact Or.inl ⟨a, (hOtherEq k hkS hkD).trans hGet, hInit, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  have hAcc : NativeAccounting c raw := by
    intro k b hb hNat
    by_cases hkS : k = (ms[S.iSrc]'S.hiSrc).key
    · rw [hkS, hSrcPost] at hb
      cases hb
      exact (hNat.2.2 hSrcNonNat').elim
    · by_cases hkD : k = (ms[S.iDst]'S.hiDst).key
      · rw [hkD, hDstPost] at hb
        cases hb
        exact (hNat.2.2 hDstNonNat').elim
      · exact Or.inl ⟨b, (hOtherEq k hkS hkD).symm.trans hb, hNat, Nat.le_refl _⟩
  exact ⟨hExt, hAcc, fun k a ha _ => hLiveRaw k a ha, hReap⟩

/-- Append a non-native external SPL Token v1 `TransferChecked` directly onto a `LedgerTrace`,
    discharging both `AgaveExternalIxStep` and the `token` premise via `SplTokenSpecs`. -/
theorem ledgerTrace_externalNonNativeSplTransfer
    {w : TypedWorld} {log start c ms sg ix progId sPost} {amount : UInt64} {decimals : UInt8}
    (tr : LedgerTrace w start log c) (initial : LedgerFunds start)
    (hSplNe : splTokenProgId ≠ w.progId) (hB : AgaveTxBounds c ms sg ix)
    (hSigValid : ExternalSignersValid w.isOffCurve (· = w.vaultKey) w.allowedSigners sg)
    (S : SplTransferSlots c ms sg ix progId (serializeTx c ms sg ix progId))
    (hOk : CPI.tokenTransferChecked
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iTok)
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iSrc)
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iMint)
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iDst)
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) S.iAuth)
        amount decimals (serializeTx c ms sg ix progId) = .ok () sPost) :
    LedgerTrace w start (log ++ [⟨.idle, c, commitTx c ms sg sPost⟩]) (commitTx c ms sg sPost) := by
  have hFunded : LedgerFunds c := (tr.typed initial).1
  obtain ⟨hExt, hAcc, hSurv, hReap⟩ :=
    external_nonNative_splTransfer_discharges_token (w := w) hB hSigValid S hFunded.live hOk
  have hStep := LedgerTrace.external tr hSplNe hExt (fun _ => ⟨hAcc, hSurv⟩)
  rwa [hReap] at hStep

end Percolator.Verify.LedgerTraceNonNative

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.LedgerTraceNonNative."
