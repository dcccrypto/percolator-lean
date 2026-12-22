import Percolator.Core.Proofs.LedgerC13
import Percolator.Core.Proofs.LedgerC14
import Percolator.Core.Proofs.SimpleOpsDsl
import Percolator.Core.Proofs.LedgerStep0Kernel
import Percolator.Core.Proofs.Cash
import Percolator.Core.Proofs.WithdrawNV
import Percolator.Verify.PromiseCoreFlatWithdrawFwd
import Percolator.Verify.PromiseCoreWindDownFwd
import Percolator.Verify.InitDexDslSpec

/-!
# Percolator.Core.Proofs.LedgerNVHelpers

Concrete outer-existential non-vacuity witnesses for C13 and C14 over REAL compiled
`Percolator.Core.dispatch`:
1. **`pflMarginHeaderLedgerNV_proved : PflMarginHeaderLedgerNV`** (C14):
   Pairs the live `InitPortfolio` Genesis witness (`activeLegCount = 0`, `legCount = 0`,
   `pflTotalsExact`) with the live active-1-leg `WithdrawCollateral` witness (`activeLegCount = 1`,
   `totalIm = 500_000`, `totalMm = 280_000`, `totalLockedMm = 280_000`, `pflTotalsExact`).
2. **`coreBucketVaultLedgerNV_proved : CoreBucketVaultLedgerNV`** (C13):
   A live 4-transaction chain on REAL `Percolator.Core.dispatch`:
   `InitDex` (Genesis: 0 buckets, 0 SPL) → `InitPortfolio` → `DepositCollateral 100_000`
   (buckets = SPL = 100_000) → `WithdrawCollateral 40_000` (buckets = SPL = 60_000 > 0),
   establishing and preserving `coreChainLedgerInv` at every step.
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.SplExitAuto LeanSVM.Verify.SlotFrameAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.Verify.PeelFrameAuto LeanSVM.Verify.FrameAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Abi Percolator.Core.SimpleOps Percolator.Core.VaultOps
open Percolator.TypedAccounts Percolator.Verify.AbstractSimpleSpecs Percolator.Verify.AbstractVaultSpecs
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.PromiseCoreFlatWithdrawFwd (FlatReady op7_flat_withdraw_exists)
open Percolator.Verify.PromiseCoreWindDownCranksFwd (witPolicy)

/-! ### 1. Shared Helpers -/

theorem abi_vaultPdaScoped {ms : List TxAccMeta}
    (hSlot0 : ∀ m, ms[0]? = some m → m.key = abiDexKey) :
    vaultPdaScoped abiVaultPid abiDexKey abiVaultKey 255 ms := by
  have hBumpEq : ∀ b : UInt8,
      pdaDerive (dexVaultSeeds abiDexKey b) (pubkeyToBytes abiVaultPid) = pubkeyToBytes abiVaultKey →
      b = 255 := fun b hDer =>
    (concreteTypedWorld.vaultPdaTargetSeedUnique abiDexKey b ⟨b, rfl⟩ hDer).2
  refine ⟨(concreteIsOffCurvePda_iff_isOffCurveBytes abiVaultKey).mp concreteTypedWorld.hVaultOff,
    concreteTypedWorld.hVaultDerived, hBumpEq, ?_⟩
  intro m b hm hDer
  have hk : m.key = abiDexKey := hSlot0 m hm
  rw [hk] at hDer
  exact ⟨hk, hBumpEq b hDer⟩

theorem coreOk_eq_true_elim {r : SvmStep Unit} (h : Contract.succeeded r = true) :
    ∃ t, r = .ok () t := by
  cases r with
  | err _ _ => cases h
  | ok u t =>
    cases u
    exact ⟨t, rfl⟩

theorem coreOk_of_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {t : SvmState}
    (h : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t) :
    coreOk c pid ms sg ix = true := by
  unfold coreOk Contract.succeeded
  rw [h]

theorem runCore_of_dispatch_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {t : SvmState}
    (h : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t) :
    runCore c pid ms sg ix = commitTx c ms sg t := by
  unfold runCore executeChainTxn
  change (match Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
    | .ok () sPost => commitTx c ms sg sPost
    | .err _ _ => c) = _
  rw [h]

theorem activeLegCount_congr {d1 d2 : ByteArray}
    (hEq : ∀ j, j < MAX_LEGS.toNat → legAt d1 j = legAt d2 j) :
    activeLegCount d1 = activeLegCount d2 := by
  have hAux : ∀ (ls : List Nat) (acc : Nat),
      (∀ j ∈ ls, j < MAX_LEGS.toNat) →
      ls.foldl (fun s j => if (legAt d1 j).active = 0 then s else s + 1) acc =
      ls.foldl (fun s j => if (legAt d2 j).active = 0 then s else s + 1) acc := by
    intro ls
    induction ls with
    | nil =>
      intro acc _
      simp only [List.foldl_nil]
    | cons j rest ih =>
      intro acc hMem
      have hj := hEq j (hMem j (List.mem_cons_self ..))
      simp only [List.foldl_cons, hj]
      exact ih _ (fun x hx => hMem x (List.mem_cons_of_mem j hx))
  unfold activeLegCount
  exact hAux (List.range MAX_LEGS.toNat) 0 (fun _ hj => List.mem_range.mp hj)

/-! ### 3. C13 Non-Vacuity Witness (`CoreBucketVaultLedgerNV`: 4-Step Live Chain Helpers) -/

/-- Symbolic `handleInitDex` post-state extras on `defaultCpiHandler` (zero `t.mem` kernel reduction):
    exact `vaultBump`, `decimals`, `allowFreeze` from `ix`, `splIsNative = 0` on non-native mint,
    preserved `dex` header (hence `lamports`), and untouched `admin` owner/dataLen. -/
theorem initDex_nv_extras {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {t : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hLen : 6 ≤ ms.length) (hIx12 : 12 ≤ ix.size)
    (hRun : handleInitDex ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t)
    (hAdminSz0 : (c.acctOrEmpty (ms[1]'(by omega)).key).data.size = 0)
    (hNotNat : (ms[2]'(by omega)).key ≠ nativeMintPubkey) :
    Dex.read t (S.slots.dataPtr 0) =
      { zeroDex with
        magic := MAGIC_DEX,
        vaultBump := byteArrayRead ix 1,
        decimals := byteArrayRead ix 2,
        allowFreeze := byteArrayRead ix 3,
        nextMarketId := 1,
        quoteMint := (ms[2]'(by omega)).key,
        vaultPda := (ms[3]'(by omega)).key } ∧
    t.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) = (c.acctOrEmpty (ms[0]'(by omega)).key).lamports ∧
    t.readU32 (S.slots.dataPtr 3 + 109) = 0 ∧
    t.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) = 0 ∧
    accOwner t (S.slots.slotPtr 1) = (c.acctOrEmpty (ms[1]'(by omega)).key).owner := by
  have hB := S.bounds
  -- (A) Get `lamports(0)`, `dataLen(1)`, `owner(1)` directly from `initDex_genesis_effect`
  obtain ⟨bG, oldG, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hMemOr, hHdr0⟩ :=
    initDex_genesis_effect hB hRun
  have hS0Ptr : bG.tx.slotPtr 0 = S.slots.slotPtr 0 := rfl
  have hS1Ptr : bG.tx.slotPtr 1 = S.slots.slotPtr 1 := rfl
  have hInfo0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
  have hInfo1 := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
  have hInfo3 := S.slots.slot_info (S.nonDup ⟨3, by omega⟩)
  have hLam0 : t.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) =
      (c.acctOrEmpty (ms[0]'(by omega)).key).lamports := by
    have hP0 : (S.slots.slotPtr 0).toNat + 88 + (S.slots.acct ⟨0, by omega⟩).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo0.2.1
    have hAdd : (S.slots.slotPtr 0 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 0).toNat + 72 :=
      u64_add_toNat_noWrap (by
        have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
        omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hR := readU64_eq_of_memEqRange (s1 := t) (s2 := S.slots.sPre)
      (a := S.slots.slotPtr 0 + ABI.accLamportsOffset) (by omega) fun x ⟨lo, hi⟩ =>
      (hHdr0 x (by
        rw [hS0Ptr]
        change (S.slots.slotPtr 0).toNat ≤ x.toNat ∧ x.toNat < (S.slots.slotPtr 0).toNat + 88
        omega)).symm
    exact hR.trans hInfo0.2.2.2.2.2.1
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSp0Data := slot_data_span (b := S.slots) (i := ⟨0, by omega⟩) (w := Dex.size)
    (S.nonDup ⟨0, by omega⟩) (by
      have hDex136 : Dex.size.toNat = 136 := rfl
      omega)
  have hSp3 := slot_subspan (b := S.slots) (i := ⟨3, by omega⟩) (off := ABI.accOwnerOffset) (w := 213)
    (S.nonDup ⟨3, by omega⟩) (by simp [slotSize, ABI.accOwnerOffset, hPad])
  have hSp1Own := slot_subspan (b := S.slots) (i := ⟨1, by omega⟩) (off := ABI.accOwnerOffset) (w := 32)
    (S.nonDup ⟨1, by omega⟩) (by simp [slotSize, ABI.accOwnerOffset, hPad])
  have hSp1Len := slot_subspan (b := S.slots) (i := ⟨1, by omega⟩) (off := ABI.accDataLenOffset) (w := 8)
    (S.nonDup ⟨1, by omega⟩) (by simp [slotSize, ABI.accDataLenOffset, hPad])
  have hSp1Lam := slot_subspan (b := S.slots) (i := ⟨1, by omega⟩) (off := ABI.accLamportsOffset) (w := 8)
    (S.nonDup ⟨1, by omega⟩) (by simp [slotSize, ABI.accLamportsOffset, hPad])
  have hMem1 : ∀ x, (inSpan (S.slots.slotPtr 1 + ABI.accOwnerOffset) 32 x ∨
      inSpan (S.slots.slotPtr 1 + ABI.accDataLenOffset) 8 x) → t.mem x = S.slots.sPre.mem x := by
    intro x hx
    have hP1 : (S.slots.slotPtr 1).toNat + 88 + (S.slots.acct ⟨1, by omega⟩).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo1.2.1
    have hLo1 : ACC_MEM_LO.toNat ≤ (S.slots.slotPtr 1).toNat := hInfo1.1
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hA40 : (S.slots.slotPtr 1 + ABI.accOwnerOffset).toNat = (S.slots.slotPtr 1).toNat + 40 :=
      u64_add_toNat_noWrap (by omega)
    have hA72 : (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 1).toNat + 72 :=
      u64_add_toNat_noWrap (by omega)
    have hA80 : (S.slots.slotPtr 1 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 1).toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := by
      have hLeLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      rcases hx with h | h
      all_goals unfold inSpan at h
      all_goals omega
    refine hMemOr x fun hBad => ?_
    rcases hBad with hSt | ((⟨_, hL⟩ | h3) | h0)
    · exact hNotSt hSt
    · rw [hS1Ptr] at hL
      rcases hx with h | h
      all_goals unfold inSpan at h hL
      all_goals omega
    · rcases hx with h | h
      · exact not_inSpan_of_spansDisjoint
          (slots_disjoint hSp1Own hSp3 (Fin.ne_of_val_ne (by simp)) (S.nonDup ⟨1, by omega⟩)
            (S.nonDup ⟨3, by omega⟩)) h3 h
      · exact not_inSpan_of_spansDisjoint
          (slots_disjoint hSp1Len hSp3 (Fin.ne_of_val_ne (by simp)) (S.nonDup ⟨1, by omega⟩)
            (S.nonDup ⟨3, by omega⟩)) h3 h
    · rcases hx with h | h
      · exact not_inSpan_of_spansDisjoint
          (slots_disjoint hSp1Own hSp0Data (Fin.ne_of_val_ne (by simp)) (S.nonDup ⟨1, by omega⟩)
            (S.nonDup ⟨0, by omega⟩)) h0 h
      · exact not_inSpan_of_spansDisjoint
          (slots_disjoint hSp1Len hSp0Data (Fin.ne_of_val_ne (by simp)) (S.nonDup ⟨1, by omega⟩)
            (S.nonDup ⟨0, by omega⟩)) h0 h
  have hAdminLen : t.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) = 0 := by
    have hP1 : (S.slots.slotPtr 1).toNat + 88 + (S.slots.acct ⟨1, by omega⟩).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo1.2.1
    have hA80 : (S.slots.slotPtr 1 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 1).toNat + 80 :=
      u64_add_toNat_noWrap (by
        have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
        omega)
    have hR := readU64_eq_of_memEqRange (s1 := t) (s2 := S.slots.sPre)
      (a := S.slots.slotPtr 1 + ABI.accDataLenOffset) (by omega) fun x ⟨lo, hi⟩ =>
      hMem1 x (Or.inr (by
        unfold inSpan
        omega))
    rw [hR, hInfo1.2.2.2.2.2.2.1]
    change UInt64.ofNat (c.acctOrEmpty (ms[1]'(by omega)).key).data.size = 0
    rw [hAdminSz0]
    rfl
  have hAdminOwn : accOwner t (S.slots.slotPtr 1) = (c.acctOrEmpty (ms[1]'(by omega)).key).owner := by
    have hP1 : (S.slots.slotPtr 1).toNat + 88 + (S.slots.acct ⟨1, by omega⟩).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo1.2.1
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have hA40 : (S.slots.slotPtr 1 + ABI.accOwnerOffset).toNat = (S.slots.slotPtr 1).toNat + 40 :=
      u64_add_toNat_noWrap (by omega)
    have hR := readPubkey_eq_of_mem_agree (s1 := t) (s2 := S.slots.sPre)
      (p := S.slots.slotPtr 1 + ABI.accOwnerOffset) (by omega) fun x hx => hMem1 x (Or.inl hx)
    exact hR.trans hInfo1.2.2.2.2.1
  -- (B) Peel `handleInitDex` once via `InitDexDslSpec` to extract exact `ix[1..3]` + `splIsNative = 0`
  rw [Percolator.Verify.InitDexDslSpec.handleInitDex_eq] at hRun
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, unpack, run⟩ :=
    bind_pureM_ok (PureM.bind (PureM.parseStrict6 _ _) fun _ => PureM.pure _) hRun
  obtain ⟨_, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.InitDexAccs.unpack_sound hB unpack
  have nd := b.allNonDup
  obtain ⟨_, sChk, hChk, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hSChk, _, _, hOwnD, hSzD, hMagD, _, _, _, hTokId, hSysId, _⟩ :=
    Percolator.Verify.InitDexDslSpec.initDexCheck_spec _ _ _ _ _ _ _ _ _ _ hChk
  rw [hSChk] at run
  have hOwnP0 : readPubkey b.tx.sPre b.tx.progIdPtr = pid := b.tx.lift_progId
  have hMagD0 : b.tx.sPre.readU32 (b.tx.dataPtr 0) = 0 := by
    change (serializeTx c ms sg ix pid).readU32 (AccountView.dataPtr (b.tx.slotPtr 0)) = 0
    rw [u64_add_0] at hMagD
    exact hMagD
  obtain ⟨old, hOld, _, size, _, hv⟩ :=
    b.tx.unpack_owned_magic_slot_of_agree (nd 0) (by decide : 4 ≤ Dex.size.toNat) (fun _ _ => rfl)
      (hOwnD.trans hOwnP0) hSzD hMagD0
  obtain ⟨_, sB1, hLB1, run⟩ := (bind_ok_iff ..).mp run
  simp only [loadU8, rawLoadU8, SvmStep.ok.injEq] at hLB1
  rw [← hLB1.1, ← hLB1.2] at run
  obtain ⟨_, sB2, hLB2, run⟩ := (bind_ok_iff ..).mp run
  simp only [loadU8, rawLoadU8, SvmStep.ok.injEq] at hLB2
  rw [← hLB2.1, ← hLB2.2] at run
  obtain ⟨_, sB3, hLB3, run⟩ := (bind_ok_iff ..).mp run
  simp only [loadU8, rawLoadU8, SvmStep.ok.injEq] at hLB3
  rw [← hLB3.1, ← hLB3.2] at run
  obtain ⟨_, sRent, hLRent, run⟩ := (bind_ok_iff ..).mp run
  simp only [loadU64, rawLoadU64, SvmStep.ok.injEq] at hLRent
  rw [← hLRent.1, ← hLRent.2] at run
  have hB1 : b.tx.sPre.readU8 ((TxBuilderAuto.ixSlice b.tx).ptr + 1) = byteArrayRead ix 1 :=
    TxBuilderAuto.readIxByte b.tx 1 (by omega)
  have hB2 : b.tx.sPre.readU8 ((TxBuilderAuto.ixSlice b.tx).ptr + 2) = byteArrayRead ix 2 :=
    TxBuilderAuto.readIxByte b.tx 2 (by omega)
  have hB3 : b.tx.sPre.readU8 ((TxBuilderAuto.ixSlice b.tx).ptr + 3) = byteArrayRead ix 3 :=
    TxBuilderAuto.readIxByte b.tx 3 (by omega)
  obtain ⟨⟨⟩, _, ⟨rfl, _⟩, run⟩ := via run Token2022Specs.requireCollateralMint_sound
  obtain ⟨_, _, ⟨_, rfl⟩, run⟩ := via run (rawLoadU64_ok_iff ..).mp
  obtain ⟨sTop, topup, run⟩ := Percolator.Verify.KernelSpecs.do_if_jp_ok run
  obtain ⟨⟨⟩, sAlloc, hAlloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, sAssign, hAssign, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, sGen, hInit3, run⟩ := (bind_ok_iff ..).mp run
  have policy := defaultCpiHandler_satisfies_cpiPolicyAgave pid
  have fits (i : Fin 6) :=
    slot_subspan (b := b.tx) (nd i) (by simp [slotSize, ABI.accLamportsOffset, hPad])
      (off := ABI.accLamportsOffset) (w := 8)
  have i0 := b.tx.slot_info (nd ⟨0, by decide⟩)
  have i1 := b.tx.slot_info (nd ⟨1, by decide⟩)
  have i2 := b.tx.slot_info (nd ⟨2, by decide⟩)
  have i3 := b.tx.slot_info (nd ⟨3, by decide⟩)
  have i4 := b.tx.slot_info (nd ⟨4, by decide⟩)
  have i5 := b.tx.slot_info (nd ⟨5, by decide⟩)
  dsimp only at i0 i1 i2 i3 i4 i5
  have n64 : (64 : UInt64).toNat = 64 := rfl
  have n80 : (80 : UInt64).toNat = 80 := rfl
  have n165 : (165 : UInt64).toNat = 165 := rfl
  have n200 : (200 : UInt64).toNat = 200 := rfl
  have n224 : (224 : UInt64).toNat = 224 := rfl
  have k0 := keyPtr_toNat_of_lt (a := b.tx.slotPtr 0) (by omega)
  have k3 := keyPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)
  have k4 := keyPtr_toNat_of_lt (a := b.tx.slotPtr 4) (by omega)
  have own3 := ownerPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)
  have data3 := dataPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)
  have keyOf {i : Fin 6} {v} (h : accKey b.tx.sPre (b.tx.slotPtr i.val) = v) : b.tx.key i = v :=
    (b.tx.lift_read_keyPtr (nd i)).symm.trans h
  let W (x : Ptr) := inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
    inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x
  obtain ⟨W1, hH1, hLow, hHigh⟩ : MemStackOr b.tx.sPre sTop W ∧
      sTop.cpiHandler = defaultCpiHandler ∧ 1024 ≤ sTop.stackSp.toNat ∧ sTop.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    split at topup
    · have hK13 : accKey b.tx.sPre (b.tx.slotPtr 1) ≠ accKey b.tx.sPre (b.tx.slotPtr 3) :=
        fun he => b.tx.key_ne (by decide : (⟨1, by decide⟩ : Fin 6) ≠ ⟨3, by decide⟩) (nd 1) (nd 3)
          (i1.2.2.2.1.symm.trans (he.trans i3.2.2.2.1))
      obtain ⟨sp, h, _, _, _, _, _, _, _, _, _, mem, _⟩ := systemTransfer_ok policy rfl
        (by decide : 200 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _) i5.1 (by svm_frame_arith) hSysId i1.1
        (by svm_frame_arith) i3.1 (by svm_frame_arith) (slots_disjoint (fits 1) (fits 3) (by decide) (nd 1) (nd 3))
        hK13 topup
      have hTop : sTop.stackSp.toNat = (STACK_MEM_HI - 200).toNat := congrArg UInt64.toNat sp
      exact ⟨mem.weaken fun _ => Or.imp_right fun hx => by
          unfold inSpan at hx ⊢
          svm_frame_arith, h, hTop ▸ by decide, hTop ▸ by decide⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp topup
      exact ⟨fun _ _ => rfl, rfl, show 1024 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
  have sysKey : b.tx.key 5 = systemProgId := keyOf hSysId
  have hVault := slot_subspan (b := b.tx) (nd 3) (by simp [slotSize, ABI.accOwnerOffset, hPad])
    (off := ABI.accOwnerOffset) (w := 213)
  have head (i : Fin 6) := slot_base_span (i := i) (b := b.tx) (w := 88) (by simp [slotSize, hPad])
  have hdr {s} (fr : MemStackOr b.tx.sPre s W) (i : Fin 6) (h : i.val ∉ [1, 3]) :=
    fr.accMemUnchanged (slot_spanValid (head i) (nd i)) fun x hx hW => hW.elim
      (fun h1 => not_inSpan_of_spansDisjoint
        (slots_disjoint (head i) (fits 1) (fun eq => h (eq ▸ by decide)) (nd i) (nd 1)) h1 hx)
      (fun h3 => not_inSpan_of_spansDisjoint
        (slots_disjoint (head i) hVault (fun eq => h (eq ▸ by decide)) (nd i) (nd 3)) h3 hx)
  have keyAt {s} fr (i : Fin 6) h := (b.tx.slot_hdr_info_of_unchanged (s := s) (nd i) (hdr fr i h)).1
  have h80 : (b.tx.slotPtr 3 + 80).toNat = (b.tx.slotPtr 3).toNat + 80 := u64_add_toNat_noWrap (by omega)
  obtain ⟨sp2, _, h2, _, _, _, _, _, _, _, _, allocFr⟩ := systemAllocateSigned_memStackOr policy hH1
    (by omega) hHigh i5.1 (by omega) ((keyAt W1 5 (by decide)).trans sysKey) i3.1 (by omega) (by omega)
    (by omega) hAlloc
  have W2 : MemStackOr b.tx.sPre sAlloc W := W1.trans_same (allocFr.weaken fun _ hx => Or.inr (by
    change inSpanNat (b.tx.slotPtr 3 + 80) 8 _ ∨ inSpanNat (AccountView.dataPtr (b.tx.slotPtr 3)) 165 _ at hx
    simp only [inSpanNat, inSpan, UInt64.reduceToNat, h80, data3] at hx ⊢
    omega))
  have sp2' : sAlloc.stackSp.toNat = sTop.stackSp.toNat - 200 := by
    rw [sp2, u64_sub_toNat_noWrap (by omega)]
    rfl
  obtain ⟨sp3, _, h3, _, _, _, assignFr⟩ := systemAssignSigned_memStackOr policy (h2.trans hH1) (by omega)
    (by omega) i5.1 (by omega) ((keyAt W2 5 (by decide)).trans sysKey) i3.1 (by omega) (by omega) (by omega)
    (by omega) (by omega) hAssign
  have W3 : MemStackOr b.tx.sPre sAssign W := W2.trans_same (assignFr.weaken fun _ hx => Or.inr (by
    simp only [inSpanNat, inSpan, UInt64.reduceToNat] at hx ⊢
    omega))
  have sp3' : sAssign.stackSp.toNat = sAlloc.stackSp.toNat - 224 := by
    rw [sp3, u64_sub_toNat_noWrap (by omega)]
    rfl
  have hH3Def : sAssign.cpiHandler = defaultCpiHandler := h3.trans (h2.trans hH1)
  have hTokSpl : b.tx.key 4 = splTokenProgId := by
    have hk4 : accKey sAssign (b.tx.slotPtr 4) = b.tx.key 4 := keyAt W3 ⟨4, by decide⟩ (by decide)
    rcases hTokId with h1 | h22
    · exact keyOf (i := ⟨4, by decide⟩) h1
    · exact absurd (hk4.trans (keyOf (i := ⟨4, by decide⟩) h22))
        (Percolator.Verify.TypedToken2022Guard.defaultCpiHandler_tokenInitializeAccount3_not_2022
          hH3Def (by omega) (by omega)
          i4.1 (by omega) i3.1 (by omega) i2.1 (by omega) (by omega) (by omega) hInit3)
  have hk4Spl : accKey sAssign (b.tx.slotPtr 4) = splTokenProgId :=
    (keyAt W3 ⟨4, by decide⟩ (by decide)).trans hTokSpl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨hNatOfFalse, _⟩, initFr⟩ :=
    tokenInitializeAccount3_memStackOr policy hH3Def (by omega) (by omega)
      i4.1 (by omega) hk4Spl i3.1 (by omega) i2.1 (by omega) (by omega) (by omega) hInit3
  have hNotNatBool : isNativeMintKey sAssign.mem (AccountView.keyPtr (b.tx.slotPtr 2)) = false := by
    cases hBm : isNativeMintKey sAssign.mem (AccountView.keyPtr (b.tx.slotPtr 2))
    · rfl
    · have hEq : accKey sAssign (b.tx.slotPtr 2) = nativeMintPubkey :=
        (isNativeMintKey_iff_readPubkey sAssign _).mp hBm
      exact absurd ((keyAt W3 2 (by decide)).symm.trans hEq) hNotNat
  have hNatGen : sGen.readU32 (AccountView.dataPtr (b.tx.slotPtr 3) + 109) = 0 :=
    hNatOfFalse hNotNatBool
  have W4 : MemStackOr b.tx.sPre sGen W := W3.trans_same (initFr.weaken fun _ hx => Or.inr (by
    simp only [inSpanNat, inSpan, UInt64.reduceToNat, own3, data3] at hx ⊢
    omega))
  have fit := acctFit b.tx hOld size
  obtain ⟨readback, tail⟩ := Percolator.Verify.InitDexDslSpec.initDexWrite_spec _ _ _ _ _ _ _ _ _ _ hv run
  have hMintKey : readPubkey sGen (AccountView.keyPtr (b.tx.slotPtr 2)) = b.tx.key 2 :=
    keyAt W4 2 (by decide)
  have hKey3Sub := slot_subspan (b := b.tx) (off := ABI.accKeyOffset) (w := 32) (nd 3)
    (by simp [slotSize, ABI.accKeyOffset, hPad])
  have hVaultKey : readPubkey sGen (AccountView.keyPtr (b.tx.slotPtr 3)) = b.tx.key 3 :=
    (W4.readPubkey_disjoint (b.tx.keyPtr_spanValid (i := 3) (nd 3)) fun x hK h => h.elim
      (fun hit => not_inSpan_of_spansDisjoint (spansDisjoint_symm
        (slots_disjoint hKey3Sub (fits 1) (by decide) (nd 3) (nd 1))) hK hit)
      fun hv3 => by
        change inSpan (AccountView.keyPtr (b.tx.slotPtr 3)) 32 x at hK
        simp only [inSpan, k3, own3, UInt64.reduceToNat] at hK hv3
        omega).trans (b.tx.lift_read_keyPtr (i := 3) (nd 3))
  have hIxUnch : ∀ k : UInt64, k.toNat < ix.size →
      sGen.readU8 ((TxBuilderAuto.ixSlice b.tx).ptr + k) =
        b.tx.sPre.readU8 ((TxBuilderAuto.ixSlice b.tx).ptr + k) := fun k hk => by
    have hBound : ACC_MEM_LO.toNat + 8 + totalAccsBytes b.tx.specs + 8 + ix.size + 32 < 2 ^ 64 := b.tx.hB.2.2
    have hAfter : (afterAccsPtr ACC_MEM_LO b.tx.specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.tx.specs :=
      b.tx.validInput.accPtr_toNat (Nat.le_refl b.tx.specs.length)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hPtr : (TxBuilderAuto.ixSlice b.tx).ptr.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.tx.specs + 8 := by
      change (afterAccsPtr ACC_MEM_LO b.tx.specs + 8).toNat = _
      rw [u64_add_toNat_noWrap (by omega), hAfter, h8]
    have hIxP : ((TxBuilderAuto.ixSlice b.tx).ptr + k).toNat =
        (TxBuilderAuto.ixSlice b.tx).ptr.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
    have hL : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hSlotEnd : ∀ (j : Fin 6), b.tx.nonDup j = true →
        (b.tx.slotPtr j.val).toNat + 88 + ABI.maxPermittedDataIncrease.toNat ≤
          ACC_MEM_LO.toNat + 8 + totalAccsBytes b.tx.specs := fun j hnd => by
      have hj : j.val < b.tx.specs.length := Nat.lt_of_lt_of_le j.isLt (by
        simpa [TxSlotBundle.specs, txAccSpecs_length] using b.tx.hLen)
      have hPJ := b.tx.validInput.accPtr_toNat (Nat.le_of_lt hj)
      have hTot := accOffsetNat_add_stride_le_total hj
      have hSp : b.tx.slotPtr j.val = accPtr ACC_MEM_LO b.tx.specs j.val := rfl
      have hSlot := b.tx.validInput.slotsValid j.val hj
      unfold ValidAccSlot at hSlot
      have hNd' : (b.tx.specs[j.val]'hj).isDup = false := by
        cases hD : (b.tx.specs[j.val]'hj).isDup
        · rfl
        · simp only [hD, ↓reduceIte] at hSlot
          have hM := (b.tx.slot_info hnd).2.2.1
          change (b.tx.sPre.readU8 (accPtr ACC_MEM_LO b.tx.specs j.val)) = ABI.nonDupMarker at hM
          exact absurd hM (hSlot.1 ▸ hSlot.2)
      simp only [hNd', Bool.false_eq_true, ↓reduceIte] at hSlot
      have hStrideB := accStride_bounds (b.tx.specs[j.val]'hj).dataLen hSlot.2.2.2.2.2.2.2.2
      have hStrideGe : 88 + ABI.maxPermittedDataIncrease.toNat ≤ (b.tx.specs[j.val]'hj).stride.toNat := by
        simp only [SerializedAccSpec.stride, hNd', Bool.false_eq_true, ↓reduceIte, hPad]
        omega
      rw [hSp, hPJ]
      omega
    have hEnd1 : (b.tx.slotPtr 1).toNat + 88 + 10240 ≤ ACC_MEM_LO.toNat + 8 + totalAccsBytes b.tx.specs :=
      hPad ▸ hSlotEnd ⟨1, by decide⟩ (nd 1)
    have hEnd3 : (b.tx.slotPtr 3).toNat + 88 + 10240 ≤ ACC_MEM_LO.toNat + 8 + totalAccsBytes b.tx.specs :=
      hPad ▸ hSlotEnd ⟨3, by decide⟩ (nd 3)
    exact W4 ((TxBuilderAuto.ixSlice b.tx).ptr + k) fun hHit => by
      have hLamOff : ABI.accLamportsOffset.toNat = 72 := rfl
      have hLam1 : (b.tx.slotPtr 1 + ABI.accLamportsOffset).toNat = (b.tx.slotPtr 1).toNat + 72 :=
        u64_add_toNat_noWrap (by omega)
      rcases hHit with hSt | (h1 | h3)
      · omega
      · simp only [inSpan, hLam1, UInt64.reduceToNat] at h1
        omega
      · simp only [inSpan, own3, UInt64.reduceToNat] at h3
        omega
  have hB1' : sGen.readU8 ((TxBuilderAuto.ixSlice b.tx).ptr + 1) = byteArrayRead ix 1 :=
    (hIxUnch 1 (by change 1 < ix.size; omega)).trans hB1
  have hB2' : sGen.readU8 ((TxBuilderAuto.ixSlice b.tx).ptr + 2) = byteArrayRead ix 2 :=
    (hIxUnch 2 (by change 2 < ix.size; omega)).trans hB2
  have hB3' : sGen.readU8 ((TxBuilderAuto.ixSlice b.tx).ptr + 3) = byteArrayRead ix 3 :=
    (hIxUnch 3 (by change 3 < ix.size; omega)).trans hB3
  dsimp only [TxBuilderAuto.ixSlice] at hB1' hB2' hB3'
  change Dex.read t (S.slots.dataPtr 0) = _ at readback
  dsimp only at readback
  rw [show Dex.zero = zeroDex by decide, hMintKey, hVaultKey, hB1', hB2', hB3'] at readback
  have hDexSp := slot_data_span (b := b.tx) (i := 0) (nd 0) (Nat.le_add_right_of_le fit)
  have hVSp := slot_subspan (b := b.tx) (i := 3) (off := ABI.accOwnerOffset) (w := 213) (nd 3)
    (by simp [slotSize, ABI.accOwnerOffset, hPad])
  have hVUnch : AccMemUnchanged sGen t (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
    tail.accMemUnchanged (slot_spanValid hVSp (nd 3)) fun x hx hit =>
      not_inSpan_of_spansDisjoint (slots_disjoint hVSp hDexSp (by decide) (nd 3) (nd 0)) hit hx
  have hNatT : t.readU32 (S.slots.dataPtr 3 + 109) = 0 := by
    have n109 : (109 : UInt64).toNat = 109 := rfl
    have n4 : (4 : UInt64).toNat = 4 := rfl
    have hD3Eq : b.tx.dataPtr 3 = AccountView.dataPtr (b.tx.slotPtr 3) := rfl
    have hD3Add : (AccountView.dataPtr (b.tx.slotPtr 3) + 109).toNat =
        (AccountView.dataPtr (b.tx.slotPtr 3)).toNat + 109 :=
      u64_add_toNat_noWrap (by omega)
    have hEq32 : t.readU32 (AccountView.dataPtr (b.tx.slotPtr 3) + 109) =
        sGen.readU32 (AccountView.dataPtr (b.tx.slotPtr 3) + 109) :=
      readU32_eq_of_memEqRange (by omega) fun x hx =>
        (hVUnch x (by
          change (AccountView.ownerPtr (b.tx.slotPtr 3)).toNat ≤ x.toNat ∧
            x.toNat < (AccountView.ownerPtr (b.tx.slotPtr 3)).toNat + 213
          unfold inSpan at hx
          omega)).symm
    exact hEq32.trans hNatGen
  exact ⟨readback, hLam0, hNatT, hAdminLen, hAdminOwn⟩

private theorem initDex_of_succeeded {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hLen : 6 ≤ ms.length) (hIx12 : 12 ≤ ix.size) (hOp : byteArrayRead ix 0 = IxOp.initDex)
    (hSuc : Contract.succeeded (handleInitDex ACC_MEM_LO (serializeTx c ms sg ix pid)) = true)
    {b1 b2 b3 : UInt8} {k2 k3 kOwn : Pubkey} {lam0 : UInt64}
    (hAdmSz : (c.acctOrEmpty (ms[1]'(by omega)).key).data.size = 0)
    (hNotNat : (ms[2]'(by omega)).key ≠ nativeMintPubkey)
    (hB1 : byteArrayRead ix 1 = b1) (hB2 : byteArrayRead ix 2 = b2) (hB3 : byteArrayRead ix 3 = b3)
    (hK2 : (ms[2]'(by omega)).key = k2) (hK3 : (ms[3]'(by omega)).key = k3)
    (hLam0 : (c.acctOrEmpty (ms[0]'(by omega)).key).lamports = lam0)
    (hOwn1 : (c.acctOrEmpty (ms[1]'(by omega)).key).owner = kOwn) :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t ∧
      Dex.read t (S.slots.dataPtr 0) =
        { zeroDex with
          magic := MAGIC_DEX, vaultBump := b1, decimals := b2, allowFreeze := b3,
          nextMarketId := 1, quoteMint := k2, vaultPda := k3 } ∧
      t.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) = lam0 ∧
      t.readU32 (S.slots.dataPtr 3 + 109) = 0 ∧
      t.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) = 0 ∧
      accOwner t (S.slots.slotPtr 1) = kOwn := by
  obtain ⟨t, hRun⟩ := coreOk_eq_true_elim hSuc
  have hDisp : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t := by
    have hRt := Percolator.Verify.PromiseCoreWindDownCranksFwd.dispatch_route S (by omega)
    rw [hOp] at hRt
    exact hRt.trans hRun
  obtain ⟨hDexR, hLam, hNat, hASz, hAOwn⟩ := initDex_nv_extras S hLen hIx12 hRun hAdmSz hNotNat
  rw [hB1, hB2, hB3, hK2, hK3] at hDexR
  rw [hLam0] at hLam
  rw [hOwn1] at hAOwn
  exact ⟨t, hDisp, hDexR, hLam, hNat, hASz, hAOwn⟩

theorem nvStep0_ok_state :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx nvC0 nvMs0 [abiWOwnerKey] nvIx0 abiVaultPid) = .ok () t ∧
      Dex.read t (nvS0.slots.dataPtr 0) =
        { zeroDex with
          magic := MAGIC_DEX, vaultBump := 255, decimals := 6, allowFreeze := 0,
          nextMarketId := 1, quoteMint := abiWMintKey, vaultPda := abiVaultKey } ∧
      t.readU64 (nvS0.slots.slotPtr 0 + ABI.accLamportsOffset) = 1 ∧
      t.readU32 (nvS0.slots.dataPtr 3 + 109) = 0 ∧
      t.readU64 (nvS0.slots.slotPtr 1 + ABI.accDataLenOffset) = 0 ∧
      accOwner t (nvS0.slots.slotPtr 1) = systemProgId :=
  initDex_of_succeeded nvS0 (by decide) (by decide) (by decide) nvStep0_handle_ok
    (by
      change (nvC0.acctOrEmpty abiWOwnerKey).data.size = 0
      unfold nvC0 WitnessAuto.mkChain nvAccts0 Chain.acctOrEmpty
      simp [nvFreshDex, nvAdminAcct])
    (by decide) (by decide) (by decide) (by decide) rfl rfl
    (by
      change (nvC0.acctOrEmpty abiDexKey).lamports = 1
      unfold nvC0 WitnessAuto.mkChain nvAccts0 Chain.acctOrEmpty
      simp [nvFreshDex])
    (by
      change (nvC0.acctOrEmpty abiWOwnerKey).owner = systemProgId
      unfold nvC0 WitnessAuto.mkChain nvAccts0 Chain.acctOrEmpty
      simp [nvFreshDex, nvAdminAcct])

/-- Forward existence of Op 5 (`InitPortfolio`) over any chain `c` with initialized DEX and fresh portfolio. -/
theorem nv_initPortfolio_fwd {c : Chain} {d p : ChainAcct}
    (S : LocalTxSetup c nvMs1 [abiWOwnerKey] nvIx1 abiVaultPid)
    (hd : c.accts abiDexKey = some d) (hdo : d.owner = abiVaultPid) (hds : d.data.size = Dex.size.toNat)
    (hdm : byteArrayReadU32 d.data 0 = MAGIC_DEX)
    (hp : c.accts abiWPflKey = some p) (hpo : p.owner = abiVaultPid) (hps : p.data.size = PflOff.size.toNat)
    (hpm : byteArrayReadU32 p.data 0 = 0) :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c nvMs1 [abiWOwnerKey] nvIx1 abiVaultPid) = .ok () t := by
  have hTag : 0 < nvIx1.size ∧ byteArrayRead nvIx1 0 = IxOp.initPortfolio := ⟨by decide, by decide⟩
  have hRef := initPortfolio_refines_dispatch c abiVaultPid nvMs1 [abiWOwnerKey] nvIx1
    (by simp [nvMs1, initPortfolioMetas]) (by simp [nvMs1, initPortfolioMetas]) S hTag.1 hTag.2
  have hOk : coreOk c abiVaultPid nvMs1 [abiWOwnerKey] nvIx1 = true := by
    apply hRef.1.mpr
    let idx : Fin 3 → Fin nvMs1.length := VerifiedHandler.prefixIndex 3 (by simp [nvMs1, initPortfolioMetas])
    let x := Query.inputs c nvMs1 [abiWOwnerKey] nvIx1 abiVaultPid idx
    have hDexData : (x.acct 0).data = d.data := by
      simp [x, Query.inputs, idx, VerifiedHandler.prefixIndex, nvMs1, initPortfolioMetas, Chain.acctOrEmpty, hd]
    have hPflData : (x.acct 1).data = p.data := by
      simp [x, Query.inputs, idx, VerifiedHandler.prefixIndex, nvMs1, initPortfolioMetas, Chain.acctOrEmpty, hp]
    have hRd : initPortfolioHandler.toUpdateEv.read.eval x = .ok (x.key 0, x.key 2) := by
      refine (VerifiedHandler.guardedRead_eval_ok_iff _ _ _ _ x _).mpr ⟨?_, ?_, ?_⟩
      · intro sp hSp
        simp only [initPortfolioHandler, List.mem_cons, List.not_mem_nil, or_false] at hSp
        rcases hSp with rfl | rfl | rfl
        · refine ⟨(fun h => by cases h), (fun h => by cases h), ?_, ?_, (fun _ _ h => by cases h), ?_⟩
          · dsimp only [simpleDexSpec]
            simp [x, Query.inputs, idx, VerifiedHandler.prefixIndex, nvMs1, initPortfolioMetas,
              Chain.acctOrEmpty, hd, hdo]
          · intro _
            rw [hDexData, hds]
            decide
          · intro _ _ hEq
            cases hEq
            rw [hDexData]
            exact hdm
        · refine ⟨(fun _ => S.metaWritable ⟨1, by simp [nvMs1, initPortfolioMetas]⟩ rfl), (fun h => by cases h),
            ?_, ?_, (fun _ _ h => by cases h), ?_⟩
          · dsimp only [freshPflSpec]
            simp [x, Query.inputs, idx, VerifiedHandler.prefixIndex, nvMs1, initPortfolioMetas,
              Chain.acctOrEmpty, hp, hpo]
          · intro _
            rw [hPflData, hps]
            decide
          · intro _ _ hEq
            cases hEq
            rw [hPflData]
            exact hpm
        · exact ⟨(fun h => by cases h),
            (fun _ => by simp [x, Query.inputs, idx, VerifiedHandler.prefixIndex, nvMs1, initPortfolioMetas]),
            trivial, (fun h => absurd h (by decide)), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      · intro pair hPair
        simp [initPortfolioHandler] at hPair
      · have hSz0 : UInt64.ofNat (x.acct 0).data.size = Dex.size := by
          rw [hDexData, hds]
          rfl
        have hSz1 : UInt64.ofNat (x.acct 1).data.size = PflOff.size := by
          rw [hPflData, hps]
          rfl
        unfold initPortfolioHandler
        simp only [Bind.bind, Query.bind, Query.size, Query.check, readKey, Pure.pure, Query.pure,
          Except.bind, hSz0, hSz1, BEq.rfl, ↓reduceIte]
    have hEv : initPortfolioHandler.toUpdateEv.eval x 0 =
        .ok ((initPortfolioHandler.fields (x.key 0, x.key 2) 0 (x.key 0, x.key 2)).words,
          DslEvent.DeclEvent.silent) :=
      (initPortfolioHandler.toUpdateEv.eval_ok_iff x 0 _ _).mpr ⟨hTag.1, (x.key 0, x.key 2), hRd,
        (x.key 0, x.key 2), rfl, rfl, rfl⟩
    obtain ⟨hWr, hOwn, hFit⟩ := initPortfolio_safe x 0 _ _ hEv
    show (Query.Update.contract (x.key 1) (initPortfolioHandler.toUpdateEv.evalWords x 0)).Enabled _ _ _
    rw [DslEvent.UpdateEv.evalWords, hEv]
    exact Contract.words_enabled hWr hOwn hFit
  unfold coreOk at hOk
  cases hDisp : Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx c nvMs1 [abiWOwnerKey] nvIx1 abiVaultPid) with
  | ok u t =>
    cases u
    exact ⟨t, rfl⟩
  | err _ _ => simp [hDisp, Contract.succeeded] at hOk

theorem writeU64_plain_nv {s t : SvmState} {p v : UInt64} (h : t = s.writeU64 p v) :
    t = { s with mem := t.mem, stackSp := s.stackSp } := by
  subst h
  rfl

/-- Forward existence of Op 6 (`DepositCollateral 100_000`) from clean 0-balance DEX + portfolio + vault. -/
theorem nv_depositCol_fwd {c : Chain} {dA pA vA : ChainAcct} {nextId : UInt64}
    (S : LocalTxSetup c nvMs2 [abiWOwnerKey] nvIx2 abiVaultPid)
    (hD : c.accts abiDexKey = some dA) (hP : c.accts abiWPflKey = some pA)
    (hV : c.accts abiVaultKey = some vA) (hU : c.accts abiWDestKey = some openUserTokAcct)
    (hM : c.accts abiWMintKey = some abiMintAcct)
    (hDOwn : dA.owner = abiVaultPid) (hDSz : dA.data.size = Dex.size.toNat)
    (hDRead : Dex.readBytes dA.data = { Dex.readBytes ByteArray.empty with
      magic := MAGIC_DEX, vaultBump := 255, decimals := 6,
      nextMarketId := nextId, quoteMint := abiWMintKey, vaultPda := abiVaultKey })
    (hPOwn : pA.owner = abiVaultPid) (hPSz : pA.data.size = PflOff.size.toNat)
    (hPMag : (PortfolioHeader.readBytes pA.data).magic = MAGIC_PORTFOLIO)
    (hPDex : (PortfolioHeader.readBytes pA.data).dex = abiDexKey)
    (hPCap : (PortfolioHeader.readBytes pA.data).capital = 0)
    (hSpl : SplTransferFacts openUserTokAcct abiMintAcct vA abiWMintKey abiWOwnerKey 100_000 6) :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c nvMs2 [abiWOwnerKey] nvIx2 abiVaultPid) = .ok () t ∧
      MemStackOr S.slots.sPre t (TxCommitFrame.dirtyData S.slots [⟨1, by decide⟩, ⟨0, by decide⟩,
        ⟨3, by decide⟩, ⟨5, by decide⟩]) ∧
      (∀ (k : Fin nvMs2.length), (k = ⟨3, by decide⟩ ∨ k = ⟨5, by decide⟩) →
        ∀ off : Nat, off < 165 → (off < 64 ∨ 72 ≤ off) →
          t.mem (S.slots.dataPtr k.val + UInt64.ofNat off) =
            S.slots.sPre.mem (S.slots.dataPtr k.val + UInt64.ofNat off)) := by
  let hdl := depositHandler PflOff.size MAGIC_PORTFOLIO PortfolioHeader.dexOff
    PortfolioHeader.capitalOff Dex.totalCapitalOff false
  let idx : VaultSlot → Fin nvMs2.length := vaultIndex (Nat.le_refl 7)
  let x := Query.inputs c nvMs2 [abiWOwnerKey] nvIx2 abiVaultPid idx
  let cur : Query.Cursor VaultSlot := Query.slotCursor S.slots idx
  have hBound : hdl.Bounded :=
    depositHandler_bounded PflOff.size MAGIC_PORTFOLIO PortfolioHeader.dexOff
      PortfolioHeader.capitalOff Dex.totalCapitalOff false
      (by decide) (by decide) (by decide) (by decide) (fun h => by cases h)
  have hIxFit : nvIx2.size < 2 ^ 64 := by
    have := S.bounds.2.2
    omega
  have hPacket : cur.ix.len.toNat = x.ix.size := by
    change (UInt64.ofNat nvIx2.size).toNat = nvIx2.size
    rw [UInt64.toNat_ofNat_of_lt' hIxFit]
  have hReads : 9 ≤ x.ix.size → Query.Decodes 9 x cur S.slots.sPre := fun h9 =>
    Query.decodeSlots S.slots idx (fun i => S.nonDup (idx i)) (fun _ _ => rfl) h9
  have hADex : x.acct .dex = dA := AgaveAuto.acctOrEmpty_eq_of_lookup hD
  have hAPfl : x.acct .state = pA := AgaveAuto.acctOrEmpty_eq_of_lookup hP
  have hAVlt : x.acct .vault = vA := AgaveAuto.acctOrEmpty_eq_of_lookup hV
  have hAMnt : x.acct .mint = abiMintAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hM
  have hEv : hdl.eval x 0 = .ok (⟨100_000, 0, 0, 0, 6⟩, (100_000, 100_000, 100_000),
      [(PortfolioHeader.capitalOff, 100_000)],
      [(Dex.totalCapitalOff, 100_000), (Dex.vaultBalanceOff, 100_000)]) := by
    rw [depositHandler_eval_ok_iff]
    rw [hADex, hAPfl, hAVlt, hAMnt]
    have hDR := hDRead
    have hDFields :
        byteArrayReadU32 dA.data Dex.magicOff.toNat = MAGIC_DEX ∧
        byteArrayReadPubkey dA.data Dex.quoteMintOff.toNat = abiWMintKey ∧
        byteArrayReadPubkey dA.data Dex.vaultPdaOff.toNat = abiVaultKey ∧
        byteArrayReadU64 dA.data Dex.totalCapitalOff.toNat = 0 ∧
        byteArrayReadU64 dA.data Dex.vaultBalanceOff.toNat = 0 ∧
        byteArrayRead dA.data Dex.decimalsOff.toNat = 6 := by
      refine ⟨(congrArg Dex.magic hDR).trans rfl, (congrArg Dex.quoteMint hDR).trans rfl,
        (congrArg Dex.vaultPda hDR).trans rfl, (congrArg Dex.totalCapital hDR).trans rfl,
        (congrArg Dex.vaultBalance hDR).trans rfl, (congrArg Dex.decimals hDR).trans rfl⟩
    refine ⟨by
        dsimp only [x, Query.inputs]
        decide,
      by
        dsimp only [x, idx, Query.inputs, vaultIndex, vaultSlotFin]
        decide,
      by
        dsimp only [x, idx, Query.inputs, vaultIndex, vaultSlotFin]
        decide,
      by
        dsimp only [x, idx, Query.inputs, vaultIndex, vaultSlotFin]
        decide,
      (fun h => by cases h),
      hDOwn, by
        rw [hDSz]
        rfl,
      hDFields.1, hPOwn, by
        rw [hPSz]
        rfl,
      hPMag,
      by
        dsimp only [x, idx, Query.inputs, vaultIndex, vaultSlotFin]
        decide,
      hPDex, Or.inl rfl,
      hDFields.2.1, hDFields.2.2.1,
      hSpl.mintOwner, hSpl.dstOwner,
      by
        dsimp only [x, idx, Query.inputs, vaultIndex, vaultSlotFin]
        decide,
      (fun h => by cases h),
      (by
        simp only [DepositRead.mk.injEq]
        refine ⟨(by decide +kernel : byteArrayReadU64 nvIx2 1 = 100_000).symm,
          hPCap.symm, hDFields.2.2.2.1.symm, hDFields.2.2.2.2.1.symm, hDFields.2.2.2.2.2.symm⟩),
      by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩
  have hPerf := hdl.performs hBound hPacket hReads (rfl : (pure (0 : UInt64) : SolanaM UInt64) S.slots.sPre = .ok 0 _)
  dsimp only [x, idx] at hPerf
  rw [hEv] at hPerf
  have hA0 : S.slots.acct (idx .dex) = dA := AgaveAuto.acctOrEmpty_eq_of_lookup hD
  have hA1 : S.slots.acct (idx .state) = pA := AgaveAuto.acctOrEmpty_eq_of_lookup hP
  have hA3 : S.slots.acct (idx .tok) = openUserTokAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hU
  have hA4 : S.slots.acct (idx .mint) = abiMintAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hM
  have hA5 : S.slots.acct (idx .vault) = vA := AgaveAuto.acctOrEmpty_eq_of_lookup hV
  obtain ⟨s1, hs1⟩ : ∃ t, t = S.slots.sPre.writeU64 (S.slots.dataPtr 1 + PortfolioHeader.capitalOff) 100_000 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ t, t = s1.writeU64 (S.slots.dataPtr 0 + Dex.totalCapitalOff) 100_000 := ⟨_, rfl⟩
  obtain ⟨sMid, hsMid⟩ : ∃ t, t = s2.writeU64 (S.slots.dataPtr 0 + Dex.vaultBalanceOff) 100_000 := ⟨_, rfl⟩
  have hp1 := writeU64_plain_nv hs1
  have hp2 : s2 = { S.slots.sPre with mem := s2.mem, stackSp := S.slots.sPre.stackSp } := by
    rw [writeU64_plain_nv hs2, hp1]
  have hp3 : sMid = { S.slots.sPre with mem := sMid.mem, stackSp := S.slots.sPre.stackSp } := by
    rw [writeU64_plain_nv hsMid, hp2]
  have hf1 : MemStackOr S.slots.sPre s1 (TxCommitFrame.dirtyData S.slots [idx .state]) :=
    hs1 ▸ writeU64_dirty_step S (k := idx .state) (off := PortfolioHeader.capitalOff) (sz := PflOff.size)
      (by
        rw [hA1, hPSz]
        exact Nat.le_refl _) (by decide)
  have hf2 : MemStackOr s1 s2 (TxCommitFrame.dirtyData S.slots [idx .dex]) :=
    hs2 ▸ writeU64_dirty_step S (k := idx .dex) (off := Dex.totalCapitalOff) (sz := Dex.size)
      (by
        rw [hA0, hDSz]
        exact Nat.le_refl _) (by decide)
  have hf3 : MemStackOr s2 sMid (TxCommitFrame.dirtyData S.slots [idx .dex]) :=
    hsMid ▸ writeU64_dirty_step S (k := idx .dex) (off := Dex.vaultBalanceOff) (sz := Dex.size)
      (by
        rw [hA0, hDSz]
        exact Nat.le_refl _) (by decide)
  have hFw : MemStackOr S.slots.sPre sMid (TxCommitFrame.dirtyData S.slots [idx .state, idx .dex]) :=
    writes_join hf1 (hf2.trans_same hf3)
  have hTI := S.transferInputs (tok := idx .tokProg) (src := idx .tok)
    (mint := idx .mint) (dst := idx .vault) (auth := idx .auth)
    (by
      simp only [idx, vaultIndex, vaultSlotFin, Fin.ext_iff, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, not_or, and_true]
      decide)
    (S.metaWritable (idx .tok) rfl) (S.metaWritable (idx .vault) rfl)
    hA3 hA4 hA5 hSpl
  have hJ := transferInputs_canonical_after S hTI (by
        rw [hA3]
        rfl) (by
        rw [hA5]
        exact hSpl.dstNonExec) hp3 hFw (by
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
          have hAdd : (S.slots.slotPtr 2 + ABI.accIsSignerOffset).toNat = (S.slots.slotPtr 2).toNat + 1 :=
            u64_add_toNat_noWrap (by omega)
          change (S.slots.slotPtr 2).toNat ≤ (S.slots.slotPtr 2 + ABI.accIsSignerOffset).toNat ∧
            (S.slots.slotPtr 2 + ABI.accIsSignerOffset).toNat < (S.slots.slotPtr 2).toNat + 88
          omega)).symm
    unfold SplTokenSpecs.accCallerSigner
    rw [hPriv, hMem2]
    exact S.accCallerSigner (i := idx .auth) (List.mem_singleton_self _)
  have hRoom : MathSpecs.StackRoom sMid 377 := by
    have hR : MathSpecs.StackRoom S.slots.sPre 377 := S.room (by decide)
    unfold MathSpecs.StackRoom at hR ⊢
    rw [hp3]
    exact hR
  obtain ⟨⟨⟩, t, eXfer, _, _⟩ := tokenTransferChecked_succeeds hJ hRoom hAuthSig
  have hFullRun : Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx c nvMs2 [abiWOwnerKey] nvIx2 abiVaultPid) = .ok () t := by
    refine (Percolator.Verify.PromiseCoreWindDownCranksFwd.dispatch_route S (by decide)).trans ?_
    change handleDepositCollateral ACC_MEM_LO S.slots.sPre = .ok () t
    unfold handleDepositCollateral depositCollateralHandler runVault7
    simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind]
    refine (bind_ok (fwd_parseStrict7 S.slots PErr.aliasedAccounts (Nat.le_refl 7)
      fun j _ => S.nonDup j).run).trans ?_
    dsimp only
    have hRunEq : hdl.run (pure 0)
        { slot := fun i : VaultSlot => match i with
            | .dex => S.slots.slotPtr 0 | .state => S.slots.slotPtr 1
            | .auth => S.slots.slotPtr 2 | .tok => S.slots.slotPtr 3
            | .mint => S.slots.slotPtr 4 | .vault => S.slots.slotPtr 5
            | .tokProg => S.slots.slotPtr 6
          ix := TxBuilderAuto.ixSlice S.slots, pid := S.slots.progIdPtr } S.slots.sPre =
        hdl.run (pure 0) cur S.slots.sPre := by
      congr 2
      dsimp only [cur, Query.slotCursor, idx, vaultIndex, vaultSlotFin]
      congr 1
      funext i
      cases i
      all_goals rfl
    refine hRunEq.trans (hPerf.trans ?_)
    dsimp only [hdl, depositHandler, splAfter, SplTransferCall.after, depositSplCall,
      cur, Query.slotCursor, idx, vaultIndex, vaultSlotFin]
    rw [wordStores_cons, wordStores_nil]
    have hD1 : AccountView.dataPtr (S.slots.slotPtr ↑(1 : Fin 7)) = S.slots.dataPtr 1 := rfl
    have hD0 : AccountView.dataPtr (S.slots.slotPtr ↑(0 : Fin 7)) = S.slots.dataPtr 0 := rfl
    rw [hD1, ← hs1, wordStores_cons, hD0, ← hs2, wordStores_cons, wordStores_nil, ← hsMid]
    dsimp only [SplTransferCall.run]
    exact eXfer.run
  have hB3 : (S.slots.dataPtr 3).toNat + 165 < 2 ^ 64 := by
    have hF3 := (S.facts 3 (by decide)).dataSpan.2
    have hSz3 : (UInt64.ofNat (S.slots.acct ⟨3, by decide⟩).data.size).toNat = 165 := by
      have hA3' : S.slots.acct ⟨3, by decide⟩ = openUserTokAcct := hA3
      rw [hA3', hSpl.srcSize]
      rfl
    change (S.slots.dataPtr 3).toNat + (UInt64.ofNat (S.slots.acct ⟨3, by decide⟩).data.size).toNat < 2 ^ 64 at hF3
    omega
  have hB5 : (S.slots.dataPtr 5).toNat + 165 < 2 ^ 64 := by
    have hF5 := (S.facts 5 (by decide)).dataSpan.2
    have hSz5 : (UInt64.ofNat (S.slots.acct ⟨5, by decide⟩).data.size).toNat = 165 := by
      have hA5' : S.slots.acct ⟨5, by decide⟩ = vA := hA5
      rw [hA5', hSpl.dstSize]
      rfl
    change (S.slots.dataPtr 5).toNat + (UInt64.ofNat (S.slots.acct ⟨5, by decide⟩).data.size).toNat < 2 ^ 64 at hF5
    omega
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hA3_64 : (S.slots.dataPtr 3 + 64).toNat = (S.slots.dataPtr 3).toNat + 64 :=
    u64_add_toNat_noWrap (by omega)
  have hA5_64 : (S.slots.dataPtr 5 + 64).toNat = (S.slots.dataPtr 5).toNat + 64 :=
    u64_add_toNat_noWrap (by omega)
  have hXferDirty : MemStackOr sMid t (TxCommitFrame.dirtyData S.slots [⟨3, by decide⟩, ⟨5, by decide⟩]) := by
    intro a hNot
    have hNotSt : ¬ a.toNat < STACK_MEM_HI.toNat := fun hs => hNot (Or.inl hs)
    exact eXfer.mem a fun hOr => hNot (hOr.imp_right fun hW => by
      rcases hW with h3 | h5
      · change inSpan (S.slots.dataPtr 3 + 64) 8 a at h3
        refine ⟨⟨3, by decide⟩, by decide, S.nonDup ⟨3, by decide⟩, ?_⟩
        have hSz3 : (S.slots.acct ⟨3, by decide⟩).data.size = 165 := hA3 ▸ hSpl.srcSize
        unfold inSpan at h3
        unfold inSpanNat
        dsimp only
        omega
      · change inSpan (S.slots.dataPtr 5 + 64) 8 a at h5
        refine ⟨⟨5, by decide⟩, by decide, S.nonDup ⟨5, by decide⟩, ?_⟩
        have hSz5 : (S.slots.acct ⟨5, by decide⟩).data.size = 165 := hA5 ▸ hSpl.dstSize
        unfold inSpan at h5
        unfold inSpanNat
        dsimp only
        omega)
  have hNonBalAgree : ∀ (k : Fin nvMs2.length), (k = ⟨3, by decide⟩ ∨ k = ⟨5, by decide⟩) →
      ∀ off : Nat, off < 165 → (off < 64 ∨ 72 ≤ off) →
        t.mem (S.slots.dataPtr k.val + UInt64.ofNat off) =
          S.slots.sPre.mem (S.slots.dataPtr k.val + UInt64.ofNat off) := by
    intro k hk off hLt hOut
    have hSzK : (S.slots.acct k).data.size = 165 := by
      rcases hk with rfl | rfl
      · exact hA3 ▸ hSpl.srcSize
      · exact hA5 ▸ hSpl.dstSize
    have hBK : (S.slots.dataPtr k.val).toNat + 165 < 2 ^ 64 := by
      rcases hk with rfl | rfl
      · exact hB3
      · exact hB5
    have hLo : STACK_MEM_HI.toNat ≤ (S.slots.dataPtr k.val).toNat := (S.facts k.val k.isLt).dataSpan.1
    have hOffNat : (UInt64.ofNat off).toNat = off := UInt64.toNat_ofNat_of_lt' (by
      change off < 2 ^ 64
      omega)
    have hAdd : (S.slots.dataPtr k.val + UInt64.ofNat off).toNat = (S.slots.dataPtr k.val).toNat + off := by
      rw [u64_add_toNat_noWrap (by omega), hOffNat]
    let a := S.slots.dataPtr k.val + UInt64.ofNat off
    have hNotSt : ¬ a.toNat < STACK_MEM_HI.toNat := by
      change ¬ (S.slots.dataPtr k.val + UInt64.ofNat off).toNat < STACK_MEM_HI.toNat
      omega
    have hInK : inSpanNat (S.slots.dataPtr k.val)
        ((S.slots.acct k).data.size + ABI.maxPermittedDataIncrease.toNat) a := by
      unfold inSpanNat
      change (S.slots.dataPtr k.val).toNat ≤ (S.slots.dataPtr k.val + UInt64.ofNat off).toNat ∧
        (S.slots.dataPtr k.val + UInt64.ofNat off).toNat <
          (S.slots.dataPtr k.val).toNat + ((S.slots.acct k).data.size + ABI.maxPermittedDataIncrease.toNat)
      omega
    have hDataDisj : ∀ {i j : Fin nvMs2.length}, i ≠ j → S.slots.nonDup i = true → S.slots.nonDup j = true →
        inSpanNat (S.slots.dataPtr i.val) ((S.slots.acct i).data.size + ABI.maxPermittedDataIncrease.toNat) a →
        ¬ inSpanNat (S.slots.dataPtr j.val) ((S.slots.acct j).data.size + ABI.maxPermittedDataIncrease.toNat) a := by
      intro i j hNe hNi hNj hIi hIj
      have hBi : (S.slots.acct i).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _)
          (S.bounds.2.1 (nvMs2[i.val]'i.isLt) (List.getElem_mem i.isLt))
      have hBj : (S.slots.acct j).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _)
          (S.bounds.2.1 (nvMs2[j.val]'j.isLt) (List.getElem_mem j.isLt))
      let wi := UInt64.ofNat ((S.slots.acct i).data.size + ABI.maxPermittedDataIncrease.toNat)
      let wj := UInt64.ofNat ((S.slots.acct j).data.size + ABI.maxPermittedDataIncrease.toNat)
      have hWi : wi.toNat = (S.slots.acct i).data.size + ABI.maxPermittedDataIncrease.toNat :=
        UInt64.toNat_ofNat_of_lt' hBi
      have hWj : wj.toNat = (S.slots.acct j).data.size + ABI.maxPermittedDataIncrease.toNat :=
        UInt64.toNat_ofNat_of_lt' hBj
      have hSpi := FrameAuto.slot_data_span (b := S.slots) (i := i) (w := wi) hNi (Nat.le_of_eq hWi)
      have hSpj := FrameAuto.slot_data_span (b := S.slots) (i := j) (w := wj) hNj (Nat.le_of_eq hWj)
      have hIi' : inSpan (S.slots.dataPtr i.val) wi a := by
        unfold inSpanNat at hIi
        unfold inSpan
        rw [hWi]
        exact hIi
      have hIj' : inSpan (S.slots.dataPtr j.val) wj a := by
        unfold inSpanNat at hIj
        unfold inSpan
        rw [hWj]
        exact hIj
      exact not_inSpan_of_spansDisjoint (FrameAuto.slots_disjoint hSpj hSpi hNe.symm hNj hNi) hIi' hIj'
    have h1 : t.mem a = sMid.mem a := eXfer.mem a fun hOr => by
      rcases hOr with hSt | (h3 | h5)
      · exact hNotSt hSt
      · change inSpan (S.slots.dataPtr 3 + 64) 8 a at h3
        unfold inSpan at h3
        rcases hk with rfl | rfl
        · dsimp only [a] at h3 hAdd
          omega
        · have hIn3 : inSpanNat (S.slots.dataPtr 3)
              ((S.slots.acct ⟨3, by decide⟩).data.size + ABI.maxPermittedDataIncrease.toNat) a := by
            have hSz3 : (S.slots.acct ⟨3, by decide⟩).data.size = 165 := hA3 ▸ hSpl.srcSize
            unfold inSpanNat
            omega
          exact hDataDisj (i := ⟨5, by decide⟩) (j := ⟨3, by decide⟩) (by decide)
            (S.nonDup ⟨5, by decide⟩) (S.nonDup ⟨3, by decide⟩) hInK hIn3
      · change inSpan (S.slots.dataPtr 5 + 64) 8 a at h5
        unfold inSpan at h5
        rcases hk with rfl | rfl
        · have hIn5 : inSpanNat (S.slots.dataPtr 5)
              ((S.slots.acct ⟨5, by decide⟩).data.size + ABI.maxPermittedDataIncrease.toNat) a := by
            have hSz5 : (S.slots.acct ⟨5, by decide⟩).data.size = 165 := hA5 ▸ hSpl.dstSize
            unfold inSpanNat
            omega
          exact hDataDisj (i := ⟨3, by decide⟩) (j := ⟨5, by decide⟩) (by decide)
            (S.nonDup ⟨3, by decide⟩) (S.nonDup ⟨5, by decide⟩) hInK hIn5
        · dsimp only [a] at h5 hAdd
          omega
    have h2 : sMid.mem a = S.slots.sPre.mem a := hFw a (fun hOr => by
      rcases hOr with hSt | ⟨j, hj, hNdJ, hInJ⟩
      · exact hNotSt hSt
      · have hNe : k ≠ j := by
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
          intro hEq
          subst hEq
          rcases hk with rfl | rfl
          all_goals rcases hj with h | h
          all_goals exact absurd h (by decide)
        exact hDataDisj hNe (S.nonDup k) hNdJ hInK hInJ)
    exact h1.trans h2
  exact ⟨t, hFullRun, writes_join hFw hXferDirty, hNonBalAgree⟩

/-- Helper: `commitTx` preserves `lamports`, `owner`, `data.size`, and `executable` on every
    writable non-dup slot when `MemStackOr` only dirties `dirtyData`. -/
theorem commitTx_hdr_preserved {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {t : SvmState} {dirty : List (Fin ms.length)}
    (S : LocalTxSetup c ms sg ix pid) (hFr : MemStackOr S.slots.sPre t (TxCommitFrame.dirtyData S.slots dirty))
    (k : Fin ms.length) (hWr : metaIsWritable ms (ms[k.val]'k.isLt).key = true) {a a' : ChainAcct}
    (hPre : c.accts (ms[k.val]'k.isLt).key = some a)
    (hPost : (commitTx c ms sg t).accts (ms[k.val]'k.isLt).key = some a') :
    a'.lamports = a.lamports ∧ a'.executable = a.executable ∧
    a'.owner = a.owner ∧ a'.data.size = a.data.size := by
  obtain ⟨j, hj, hkj, hndj, hCommit⟩ := commitTx_writable_slot c ms sg t hWr
  have hjk : j = k.val := Classical.byContradiction fun hne =>
    absurd hkj (txAccSpecs_nonDup_key_ne c ms sg hj k.isLt hne hndj (S.slots.hNonDup k (S.nonDup k)))
  subst hjk
  rw [hPost] at hCommit
  have hPostEq : a' = readChainAcctFromSlot t (ms[k.val]'k.isLt).key
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k.val) (c.acctOrEmpty (ms[k.val]'k.isLt).key).executable := by
    dsimp only at hCommit
    split at hCommit
    · cases hCommit
    · exact Option.some.inj hCommit
  have hHdrEq := S.slots.hdr_unchanged_of_inDirtyDataSlots hFr (S.nonDup k)
  have hInfo := serializeTx_slot_info c ms sg ix pid S.bounds k.isLt hndj
  have hP : (S.slots.slotPtr k.val).toNat + 88 + (c.acctOrEmpty (ms[k.val]'k.isLt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo.2.1
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hLam : t.readU64 (S.slots.slotPtr k.val + ABI.accLamportsOffset) = a.lamports := by
    have h1 := commitTx_slot_lamports_of_mem_agree c ms sg ix pid t S.bounds k.isLt hndj (fun x hx1 hx2 =>
      (hHdrEq x (by
        change (S.slots.slotPtr k.val).toNat ≤ x.toNat ∧ x.toNat < (S.slots.slotPtr k.val).toNat + 88
        change (S.slots.slotPtr k.val).toNat + 72 ≤ x.toNat at hx1
        change x.toNat < (S.slots.slotPtr k.val).toNat + 80 at hx2
        omega)).symm)
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hPre] at h1
    exact h1
  have hOwn : accOwner t (S.slots.slotPtr k.val) = a.owner := by
    have hAdd : (S.slots.slotPtr k.val + ABI.accOwnerOffset).toNat = (S.slots.slotPtr k.val).toNat + 40 :=
      u64_add_toNat_noWrap (by omega)
    have hAgree : ∀ x, inSpan (S.slots.slotPtr k.val + ABI.accOwnerOffset) 32 x →
        t.mem x = S.slots.sPre.mem x := fun x hx =>
      (hHdrEq x (by
        unfold inSpan at hx
        change (S.slots.slotPtr k.val).toNat ≤ x.toNat ∧ x.toNat < (S.slots.slotPtr k.val).toNat + 88
        omega)).symm
    have hR := readPubkey_eq_of_mem_agree (s1 := t) (s2 := S.slots.sPre)
      (p := S.slots.slotPtr k.val + ABI.accOwnerOffset) (by omega) hAgree
    have hPreO := hInfo.2.2.2.2.1
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hPre] at hPreO
    exact hR.trans hPreO
  have hLen : (t.readU64 (S.slots.slotPtr k.val + ABI.accDataLenOffset)).toNat = a.data.size := by
    have hAdd : (S.slots.slotPtr k.val + ABI.accDataLenOffset).toNat = (S.slots.slotPtr k.val).toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    have hR := readU64_eq_of_memEqRange (s1 := t) (s2 := S.slots.sPre)
      (a := S.slots.slotPtr k.val + ABI.accDataLenOffset) (by omega) fun x ⟨lo, hi⟩ =>
      (hHdrEq x (by
        change (S.slots.slotPtr k.val).toNat ≤ x.toNat ∧ x.toNat < (S.slots.slotPtr k.val).toNat + 88
        omega)).symm
    have hPreL := hInfo.2.2.2.2.2.2.1
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hPre] at hPreL
    have hBound : a.data.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
        (AgaveAuto.acctOrEmpty_eq_of_lookup hPre ▸ S.bounds.2.1 (ms[k.val]'k.isLt) (List.getElem_mem k.isLt))
    rw [hR]
    change ((serializeTx c ms sg ix pid).readU64
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k.val + ABI.accDataLenOffset)).toNat = a.data.size
    rw [hPreL, UInt64.toNat_ofNat_of_lt' hBound]
  have hExec : (c.acctOrEmpty (ms[k.val]'k.isLt).key).executable = a.executable :=
    congrArg ChainAcct.executable (AgaveAuto.acctOrEmpty_eq_of_lookup hPre)
  rw [hPostEq]
  refine ⟨hLam, hExec, hOwn, ?_⟩
  unfold readChainAcctFromSlot
  dsimp only
  rw [readByteArray_size]
  exact hLen

theorem commitTx_nonBal_spl_preserved {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {t : SvmState} {dirty : List (Fin ms.length)}
    (S : LocalTxSetup c ms sg ix pid) (hFr : MemStackOr S.slots.sPre t (TxCommitFrame.dirtyData S.slots dirty))
    (k : Fin ms.length) (hWr : metaIsWritable ms (ms[k.val]'k.isLt).key = true) {a a' : ChainAcct}
    (hPre : c.accts (ms[k.val]'k.isLt).key = some a)
    (hPost : (commitTx c ms sg t).accts (ms[k.val]'k.isLt).key = some a')
    (hSz : a.data.size = 165)
    (hAgree : ∀ off : Nat, off < 165 → (off < 64 ∨ 72 ≤ off) →
      t.mem (S.slots.dataPtr k.val + UInt64.ofNat off) =
        S.slots.sPre.mem (S.slots.dataPtr k.val + UInt64.ofNat off)) :
    a'.splIsNative = a.splIsNative ∧ a'.splState = a.splState ∧ a'.splMint = a.splMint := by
  obtain ⟨j, hj, hkj, hndj, hCommit⟩ := commitTx_writable_slot c ms sg t hWr
  have hjk : j = k.val := Classical.byContradiction fun hne =>
    absurd hkj (txAccSpecs_nonDup_key_ne c ms sg hj k.isLt hne hndj (S.slots.hNonDup k (S.nonDup k)))
  subst hjk
  rw [hPost] at hCommit
  have hPostEq : a' = readChainAcctFromSlot t (ms[k.val]'k.isLt).key
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k.val) (c.acctOrEmpty (ms[k.val]'k.isLt).key).executable := by
    dsimp only at hCommit
    split at hCommit
    · cases hCommit
    · exact Option.some.inj hCommit
  have hLen := (commitTx_hdr_preserved S hFr k hWr hPre hPost).2.2.2
  have hSz' : a'.data.size = 165 := hLen.trans hSz
  have hData : a'.data = readByteArray t (S.slots.dataPtr k.val) 165 := by
    have h0 : a'.data = readByteArray t (S.slots.dataPtr k.val)
        (t.readU64 (S.slots.slotPtr k.val + ABI.accDataLenOffset)).toNat := by
      rw [hPostEq]
      rfl
    have hEqLen : (t.readU64 (S.slots.slotPtr k.val + ABI.accDataLenOffset)).toNat = 165 := by
      have hS := congrArg ByteArray.size h0
      rw [readByteArray_size] at hS
      exact hS.symm.trans hSz'
    rw [h0, hEqLen]
  have hInfoK := serializeTx_slot_info c ms sg ix pid S.bounds k.isLt hndj
  have hByteEq : ∀ off : Nat, off < 165 → (off < 64 ∨ 72 ≤ off) →
      byteArrayRead a'.data off = byteArrayRead a.data off := by
    intro off hLt hOut
    rw [hData, byteArrayRead_readByteArray t (S.slots.dataPtr k.val) 165 off hLt, hAgree off hLt hOut]
    have hPreB := hInfoK.2.2.2.2.2.2.2.2.2 off (by
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup hPre]
      exact hSz.symm ▸ hLt)
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hPre] at hPreB
    exact hPreB
  refine ⟨?_, ?_, ?_⟩
  · unfold ChainAcct.splIsNative byteArrayReadU32
    rw [hByteEq 109 (by decide) (by omega), hByteEq 110 (by decide) (by omega),
      hByteEq 111 (by decide) (by omega), hByteEq 112 (by decide) (by omega)]
  · unfold ChainAcct.splState
    exact hByteEq 108 (by decide) (by omega)
  · unfold ChainAcct.splMint byteArrayReadPubkey byteArrayReadU64 byteArrayReadU32
    repeat rw [hByteEq _ (by decide) (by omega)]


end Percolator.Core.Proofs
