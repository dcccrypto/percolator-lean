import Percolator.Insurance.CrossAudit
import Percolator.Verify.PromiseLinkedCoreCpi
import Percolator.Verify.AbstractVaultSpecsCollateral
import Percolator.Verify.AbstractVaultSpecsFinalize
import LeanSVM.Verify.Token2022Transfer
import LeanSVM.Verify.CpiSlotEffect
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Insurance.Proofs.RealCoreNoForge

Proves `CrossAudit.RealCoreNoForgePid`: REAL compiled `Percolator.Core.dispatch` (with nested
`defaultCpiHandler` for classic SPL Token v1 transfers) satisfies `Audit.CpiNoForgePid` on all
9-byte Core liquidity CPIs (`Ops 8/9/24/25`).
-/
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.CpiSlotEffect
open LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.CpiReadback
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit Percolator.Insurance.CrossAudit
open Percolator.Verify.PromiseLinkedCoreCpi Percolator.Verify.AbstractVaultSpecs
open Percolator.Verify.TypedChainComposition

theorem resolved_writable_mem_infos {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} (hPriv : cpiPrivilegesValid mem inv = true)
    (hRes : resolveCpiInfos mem inv = some resolved) {a : CpiAccountInfo} (ha : a ∈ resolved)
    (hWr : cpiMetaAllowsWrite mem inv a = true) : a ∈ inv.infos := by
  have hSub := resolveCpiInfos_mem_subset hRes a ha
  unfold cpiInfoPool at hSub
  rcases List.mem_append.mp hSub with hIn | hExec
  · exact hIn
  · unfold cpiExecSlotInfos at hExec
    obtain ⟨cs0, hCs0Mem, _⟩ := List.mem_map.mp hExec
    have hNonEmpty : inv.callerSlots.isEmpty = false := by
      cases hL : inv.callerSlots with
      | nil => simp [hL] at hCs0Mem
      | cons _ _ => rfl
    unfold cpiMetaAllowsWrite at hWr
    cases hBad : (!(cpiCallerPrivileges inv.callerSlotPrivileges mem a).2 ||
        inv.metasLen == 0 || inv.metasPtr == 0) with
    | true => simp [hBad] at hWr
    | false =>
      simp only [hBad, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true] at hWr
      obtain ⟨m, hmMem, hmWr, hmEq⟩ := hWr
      have hNz : inv.metasLen ≠ 0 := fun h0 => by simp [h0] at hBad
      have hAll := (((cpiMetasResolveOk_eq_true_iff mem inv).mp hPriv).2.2.2 hNz).2
      simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte] at hAll
      have hGood := hAll m hmMem
      cases hLk : cpiCallerSlotLookup mem inv m.pubkeyPtr with
      | none => simp [hLk] at hGood
      | some cs =>
        rw [hLk] at hGood
        obtain ⟨hHasInfo, hWrOk, _⟩ := hGood
        simp only [hmWr, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hWrOk
        simp only [hWrOk.2, Bool.false_eq_true, false_or, Option.isSome_iff_exists] at hHasInfo
        obtain ⟨info0, hFind0⟩ := hHasInfo
        have hEq0 := List.find?_some hFind0
        have hFoundKey : memReadPubkey mem info0.keyPtr = memReadPubkey mem a.keyPtr :=
          ((memEq32_iff_memReadPubkey ..).mp hEq0).trans
            ((memEq32_iff_memReadPubkey ..).mp hmEq).symm
        unfold resolveCpiInfos at hRes
        have hGo : ∀ (xs : List CpiAccountMeta) (ys : List CpiAccountInfo),
            resolveKeys (cpiInfoKey mem) (cpiInfoPool inv) (xs.map (cpiMetaKey mem)) = some ys →
            a ∈ ys → ∃ m0, resolveKey (cpiInfoKey mem) (cpiInfoPool inv) (cpiMetaKey mem m0) = some a := by
          intro xs
          induction xs with
          | nil =>
            intro ys h hy
            simp [resolveKeys] at h
            subst h
            cases hy
          | cons x xs ih =>
            intro ys h hy
            simp only [List.map_cons, resolveKeys] at h
            cases h1 : resolveKey (cpiInfoKey mem) (cpiInfoPool inv) (cpiMetaKey mem x) with
            | none => simp [h1] at h
            | some r =>
              cases h2 : resolveKeys (cpiInfoKey mem) (cpiInfoPool inv) (xs.map (cpiMetaKey mem)) with
              | none => simp [h1, h2] at h
              | some rs =>
                simp only [h1, h2, Option.some.injEq] at h
                subst h
                rcases List.mem_cons.mp hy with rfl | hmem
                · exact ⟨x, h1⟩
                · exact ih rs h2 hmem
        obtain ⟨m0, hRk0⟩ := hGo _ _ hRes ha
        unfold resolveKey at hRk0
        have hBeq := List.find?_some hRk0
        have hM0Key : memReadPubkey mem a.keyPtr = memReadPubkey mem m0.pubkeyPtr :=
          @beq_iff_eq Pubkey instBEqOfDecidableEq _ |>.mp hBeq
        have hMatch0 : @BEq.beq Pubkey instBEqOfDecidableEq (cpiInfoKey mem info0) (cpiMetaKey mem m0) = true :=
          (@beq_iff_eq Pubkey instBEqOfDecidableEq _).mpr (hFoundKey.trans hM0Key)
        cases hIn : resolveKey (cpiInfoKey mem) inv.infos (cpiMetaKey mem m0) with
        | none =>
          unfold resolveKey at hIn
          have hNone := List.find?_eq_none.mp hIn info0 (List.mem_of_find?_eq_some hFind0)
          exact absurd hMatch0 hNone
        | some b =>
          unfold resolveKey at hIn
          unfold cpiInfoPool at hRk0
          rw [List.find?_append, hIn] at hRk0
          have hEqAB : b = a := Option.some.inj hRk0
          exact hEqAB ▸ List.mem_of_find?_eq_some hIn

theorem memReadU64_eq_byte {m1 m2 : UInt64 → UInt8} {p1 p2 : UInt64}
    (h : memReadU64 m1 p1 = memReadU64 m2 p2) {k : Nat} (hk : k < 8) :
    m1 (p1 + UInt64.ofNat k) = m2 (p2 + UInt64.ofNat k) := by
  have h1 := HandlerCpiWriteback.u64ToLeBytes_readU64_get { SvmState.empty with mem := m1 } p1 k hk
  have h2 := HandlerCpiWriteback.u64ToLeBytes_readU64_get { SvmState.empty with mem := m2 } p2 k hk
  have hRd : { SvmState.empty with mem := m1 }.readU64 p1 = { SvmState.empty with mem := m2 }.readU64 p2 := by
    rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
    exact h
  have hEq : (u64ToLeBytes ({ SvmState.empty with mem := m1 }.readU64 p1))[k]? =
      (u64ToLeBytes ({ SvmState.empty with mem := m2 }.readU64 p2))[k]? :=
    congrArg (fun x => (u64ToLeBytes x)[k]?) hRd
  exact Option.some.inj (h1.symm.trans (hEq.trans h2))

theorem memReadPubkey_eq_byte {m1 m2 : UInt64 → UInt8} {p1 p2 : UInt64}
    (h : memReadPubkey m1 p1 = memReadPubkey m2 p2) {k : Nat} (hk : k < 32) :
    m1 (p1 + UInt64.ofNat k) = m2 (p2 + UInt64.ofNat k) := by
  have h0 : memReadU64 m1 p1 = memReadU64 m2 p2 := congrArg Pubkey.w0 h
  have h1 : memReadU64 m1 (p1 + 8) = memReadU64 m2 (p2 + 8) := congrArg Pubkey.w1 h
  have h2 : memReadU64 m1 (p1 + 16) = memReadU64 m2 (p2 + 16) := congrArg Pubkey.w2 h
  have h3 : memReadU64 m1 (p1 + 24) = memReadU64 m2 (p2 + 24) := congrArg Pubkey.w3 h
  have hAdd (p : UInt64) (off : Nat) (hLe : off ≤ k) :
      p + UInt64.ofNat off + UInt64.ofNat (k - off) = p + UInt64.ofNat k := by
    rw [UInt64.add_assoc, ← UInt64.ofNat_add, Nat.add_sub_of_le hLe]
  by_cases c0 : k < 8
  · exact memReadU64_eq_byte h0 c0
  · by_cases c1 : k < 16
    · have hb := memReadU64_eq_byte h1 (k := k - 8) (by omega)
      have ha1 : p1 + 8 + UInt64.ofNat (k - 8) = p1 + UInt64.ofNat k := hAdd p1 8 (by omega)
      have ha2 : p2 + 8 + UInt64.ofNat (k - 8) = p2 + UInt64.ofNat k := hAdd p2 8 (by omega)
      rwa [ha1, ha2] at hb
    · by_cases c2 : k < 24
      · have hb := memReadU64_eq_byte h2 (k := k - 16) (by omega)
        have ha1 : p1 + 16 + UInt64.ofNat (k - 16) = p1 + UInt64.ofNat k := hAdd p1 16 (by omega)
        have ha2 : p2 + 16 + UInt64.ofNat (k - 16) = p2 + UInt64.ofNat k := hAdd p2 16 (by omega)
        rwa [ha1, ha2] at hb
      · have hb := memReadU64_eq_byte h3 (k := k - 24) (by omega)
        have ha1 : p1 + 24 + UInt64.ofNat (k - 24) = p1 + UInt64.ofNat k := hAdd p1 24 (by omega)
        have ha2 : p2 + 24 + UInt64.ofNat (k - 24) = p2 + UInt64.ofNat k := hAdd p2 24 (by omega)
        rwa [ha1, ha2] at hb

private theorem memReadPubkey_eq_of_32bytes {m1 m2 : UInt64 → UInt8} {p : UInt64}
    (hb : ∀ k : Nat, k < 32 → m1 (p + UInt64.ofNat k) = m2 (p + UInt64.ofNat k)) :
    memReadPubkey m1 p = memReadPubkey m2 p := by
  have hW (off : Nat) (hOff : off + 8 ≤ 32) :
      memReadU64 m1 (p + UInt64.ofNat off) = memReadU64 m2 (p + UInt64.ofNat off) :=
    CpiCommitAuto.memReadU64_eq_of_8bytes fun j hj => by
      have h1 := hb (off + j) (by omega)
      have hAdd : p + UInt64.ofNat off + UInt64.ofNat j = p + UInt64.ofNat (off + j) := by
        rw [UInt64.add_assoc, ← UInt64.ofNat_add]
      rwa [hAdd]
  have h0 : memReadU64 m1 p = memReadU64 m2 p := by simpa [u64_add_0] using hW 0 (by decide)
  have h8 : memReadU64 m1 (p + 8) = memReadU64 m2 (p + 8) := hW 8 (by decide)
  have h16 : memReadU64 m1 (p + 16) = memReadU64 m2 (p + 16) := hW 16 (by decide)
  have h24 : memReadU64 m1 (p + 24) = memReadU64 m2 (p + 24) := hW 24 (by decide)
  unfold memReadPubkey
  rw [h0, h8, h16, h24]

private theorem clean_owner_disj_data {mem : UInt64 → UInt8} {infos : List CpiAccountInfo}
    (hCl : CpiInfosClean mem infos) {a b : CpiAccountInfo} (ha : a ∈ infos) (hb : b ∈ infos)
    {k : Nat} (hk : k < 32) :
    ¬ inSpanNat a.dataPtr a.dataLen.toNat (b.ownerPtr + UInt64.ofNat k) := by
  obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
  have la := hCl.1 _ ha
  have lb := hCl.1 _ hb
  unfold CpiSlotLayout at la lb
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have haDat : infos[ia].dataPtr.toNat = (infos[ia].keyPtr - 8).toNat + 88 := by
    rw [la.2.2.2.2.2.2.1, u64_add_toNat_noWrap (by omega), h88]
  have hbOwn : infos[ib].ownerPtr.toNat = (infos[ib].keyPtr - 8).toNat + 40 := by
    rw [lb.2.2.2.2.1, u64_add_toNat_noWrap (by omega), h40]
  have hxNat : (infos[ib].ownerPtr + UInt64.ofNat k).toNat = (infos[ib].keyPtr - 8).toNat + 40 + k := by
    rw [u64_add_ofNat_toNat_noWrap (by omega), hbOwn]
  intro hin
  unfold inSpanNat at hin
  by_cases hEq : ia = ib
  · subst hEq
    omega
  · have hD := (hCl.2 ⟨ia, hia⟩ ⟨ib, hib⟩ (fun h => hEq (congrArg Fin.val h))).1
    change (infos[ia].keyPtr - 8).toNat + 88 + infos[ia].dataLen.toNat ≤ (infos[ib].keyPtr - 8).toNat ∨
      (infos[ib].keyPtr - 8).toNat + 88 + infos[ib].dataLen.toNat ≤ (infos[ia].keyPtr - 8).toNat at hD
    rcases hD with h1 | h2
    · omega
    · omega

private theorem clean_owner_disj_other {mem : UInt64 → UInt8} {infos : List CpiAccountInfo}
    (hCl : CpiInfosClean mem infos) {a b : CpiAccountInfo} (ha : a ∈ infos) (hb : b ∈ infos)
    {k : Nat} (hk : k < 32) :
    let x := b.ownerPtr + UInt64.ofNat k
    ¬ inSpanNat (a.infoPtr + 16) 8 x ∧ ¬ inSpanNat (a.lamportsPtr + 8) 8 x ∧
    ¬ inSpan a.lamportsPtr 8 x ∧ ¬ inSpanNat a.dataPtr a.dataLen.toNat x ∧
    (inSpanNat a.ownerPtr 32 x → a = b) := by
  intro x
  obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
  have la := hCl.1 _ ha
  have lb := hCl.1 _ hb
  unfold CpiSlotLayout at la lb
  have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  have hInf : (infos[ia].infoPtr + 16).toNat = infos[ia].infoPtr.toNat + 16 :=
    u64_add_toNat_noWrap (by omega)
  have hLam : infos[ia].lamportsPtr.toNat = (infos[ia].keyPtr - 8).toNat + 72 := by
    rw [la.2.2.2.2.2.1, u64_add_toNat_noWrap (by omega), h72]
  have hLen : (infos[ia].lamportsPtr + 8).toNat = (infos[ia].keyPtr - 8).toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), hLam, h8]
  have haOwn : infos[ia].ownerPtr.toNat = (infos[ia].keyPtr - 8).toNat + 40 := by
    rw [la.2.2.2.2.1, u64_add_toNat_noWrap (by omega), h40]
  have hbOwn : infos[ib].ownerPtr.toNat = (infos[ib].keyPtr - 8).toNat + 40 := by
    rw [lb.2.2.2.2.1, u64_add_toNat_noWrap (by omega), h40]
  have hxNat : x.toNat = (infos[ib].keyPtr - 8).toNat + 40 + k := by
    dsimp only [x]
    rw [u64_add_ofNat_toNat_noWrap (by omega), hbOwn]
  refine ⟨fun hin => ?_, fun hin => ?_, fun hin => ?_, clean_owner_disj_data hCl ha hb hk, fun hin => ?_⟩
  · unfold inSpanNat at hin
    omega
  · unfold inSpanNat at hin
    by_cases hEq : ia = ib
    · subst hEq
      omega
    · have hD := (hCl.2 ⟨ia, hia⟩ ⟨ib, hib⟩ (fun h => hEq (congrArg Fin.val h))).1
      change (infos[ia].keyPtr - 8).toNat + 88 + infos[ia].dataLen.toNat ≤ (infos[ib].keyPtr - 8).toNat ∨
        (infos[ib].keyPtr - 8).toNat + 88 + infos[ib].dataLen.toNat ≤ (infos[ia].keyPtr - 8).toNat at hD
      rcases hD with h1 | h2
      · omega
      · omega
  · unfold inSpan at hin
    by_cases hEq : ia = ib
    · subst hEq
      omega
    · have hD := (hCl.2 ⟨ia, hia⟩ ⟨ib, hib⟩ (fun h => hEq (congrArg Fin.val h))).1
      change (infos[ia].keyPtr - 8).toNat + 88 + infos[ia].dataLen.toNat ≤ (infos[ib].keyPtr - 8).toNat ∨
        (infos[ib].keyPtr - 8).toNat + 88 + infos[ib].dataLen.toNat ≤ (infos[ia].keyPtr - 8).toNat at hD
      rcases hD with h1 | h2
      · omega
      · omega
  · unfold inSpanNat at hin
    by_cases hEq : ia = ib
    · subst hEq
      rfl
    · exfalso
      have hD := (hCl.2 ⟨ia, hia⟩ ⟨ib, hib⟩ (fun h => hEq (congrArg Fin.val h))).1
      change (infos[ia].keyPtr - 8).toNat + 88 + infos[ia].dataLen.toNat ≤ (infos[ib].keyPtr - 8).toNat ∨
        (infos[ib].keyPtr - 8).toNat + 88 + infos[ib].dataLen.toNat ≤ (infos[ia].keyPtr - 8).toNat at hD
      rcases hD with h1 | h2
      · omega
      · omega

private theorem memWriteU64_outside_data {mem m : UInt64 → UInt8} {info target : CpiAccountInfo}
    {infos : List CpiAccountInfo} (hCl : CpiInfosClean mem infos)
    (hI : info ∈ infos) (hT : target ∈ infos) {k : Nat} (hk : k < 32)
    {off v : UInt64} (hFit : off.toNat + 8 ≤ info.dataLen.toNat) :
    memWriteU64 m (info.dataPtr + off) v (target.ownerPtr + UInt64.ofNat k) =
      m (target.ownerPtr + UInt64.ofNat k) := by
  have li := hCl.1 _ hI
  unfold CpiSlotLayout at li
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hDat : info.dataPtr.toNat = (info.keyPtr - 8).toNat + 88 := by
    rw [li.2.2.2.2.2.2.1, u64_add_toNat_noWrap (by omega), h88]
  have hPtr : (info.dataPtr + off).toNat = info.dataPtr.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine memWriteU64_outside m (info.dataPtr + off) (target.ownerPtr + UInt64.ofNat k) v (by omega) fun hin => ?_
  apply clean_owner_disj_data hCl hI hT hk
  unfold inSpan at hin
  unfold inSpanNat
  omega

private theorem memWriteU32_outside_data {mem m : UInt64 → UInt8} {info target : CpiAccountInfo}
    {infos : List CpiAccountInfo} (hCl : CpiInfosClean mem infos)
    (hI : info ∈ infos) (hT : target ∈ infos) {k : Nat} (hk : k < 32)
    {off : UInt64} {v : UInt32} (hFit : off.toNat + 4 ≤ info.dataLen.toNat) :
    memWriteU32 m (info.dataPtr + off) v (target.ownerPtr + UInt64.ofNat k) =
      m (target.ownerPtr + UInt64.ofNat k) := by
  have li := hCl.1 _ hI
  unfold CpiSlotLayout at li
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hDat : info.dataPtr.toNat = (info.keyPtr - 8).toNat + 88 := by
    rw [li.2.2.2.2.2.2.1, u64_add_toNat_noWrap (by omega), h88]
  have hPtr : (info.dataPtr + off).toNat = info.dataPtr.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have h4 : (4 : UInt64).toNat = 4 := rfl
  refine memWriteU32_outside m (info.dataPtr + off) (target.ownerPtr + UInt64.ofNat k) v (by omega) fun hin => ?_
  apply clean_owner_disj_data hCl hI hT hk
  unfold inSpanNat at hin ⊢
  omega

private theorem defaultCpiHandler_op892425_owner_eq {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hLen : inv.dataLen = 9)
    (hOp : mem inv.dataPtr = IxOp.depositInsurance ∨ mem inv.dataPtr = IxOp.withdrawInsurance ∨
      mem inv.dataPtr = IxOp.depositBuffer ∨ mem inv.dataPtr = IxOp.withdrawBuffer)
    (hCl : CpiInfosClean mem inv.infos) (hPriv : cpiPrivilegesValid mem inv = true)
    (hOk : (defaultCpiHandler mem inv).1 = 0)
    {target : CpiAccountInfo} (hT : target ∈ inv.infos) {k : Nat} (hk : k < 32) :
    (defaultCpiHandler mem inv).2 (target.ownerPtr + UInt64.ofNat k) =
      mem (target.ownerPtr + UInt64.ofNat k) := by
  unfold defaultCpiHandler at hOk ⊢
  cases hRes : resolveDefaultCpiInfos mem inv with
  | none =>
    simp only [hRes] at hOk
    cases hOk
  | some resolved =>
    simp only [hRes] at hOk ⊢
    have hBounds : ((inv.metasLen != 0 && inv.metasPtr == 0) || inv.metasLen > 255) = false := by
      cases hB : ((inv.metasLen != 0 && inv.metasPtr == 0) || inv.metasLen > 255)
      · rfl
      · unfold resolveDefaultCpiInfos at hRes
        simp [hB] at hRes
    have hRes' : resolveCpiInfos mem inv = some resolved := by
      rw [resolveCpiInfos_eq_resolveDefaultCpiInfos mem inv hBounds]
      exact hRes
    have hResMem : ∀ a ∈ resolved, cpiMetaAllowsWrite mem inv a = true → a ∈ inv.infos := fun a ha hw =>
      resolved_writable_mem_infos hPriv hRes' ha hw
    cases hSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
        memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) with
    | true =>
      simp only [hSys, ↓reduceIte] at hOk
      rw [hLen] at hOk
      have hLt4 : ¬ (9 : UInt64) < 4 := by decide
      have hLt12 : (9 : UInt64) < 12 := by decide
      have hLt36 : (9 : UInt64) < 36 := by decide
      simp only [hLt4, hLt12, hLt36, ↓reduceIte] at hOk
      split at hOk
      · cases hOk
      · split at hOk
        · cases hOk
        · split at hOk
          · cases hOk
          · cases hOk
    | false =>
      cases hSpl : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
          memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
          memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
          memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) with
      | false =>
        simp only [hSys, hSpl] at hOk
        cases hOk
      | true =>
        simp only [hSys, hSpl] at hOk ⊢
        have hNotLt1 : ¬ inv.dataLen < 1 := hLen ▸ (by decide : ¬ (9 : UInt64) < 1)
        have hNotLt9 : ¬ inv.dataLen < 9 := hLen ▸ (by decide : ¬ (9 : UInt64) < 9)
        have hNe (v : UInt8) (h8 : (IxOp.depositInsurance == v) = false)
            (h9 : (IxOp.withdrawInsurance == v) = false) (h24 : (IxOp.depositBuffer == v) = false)
            (h25 : (IxOp.withdrawBuffer == v) = false) : (mem inv.dataPtr == v) = false := by
          rcases hOp with h | h | h | h
          · exact h ▸ h8
          · exact h ▸ h9
          · exact h ▸ h24
          · exact h ▸ h25
        have hNe3 := hNe 3 rfl rfl rfl rfl
        have hNe12 := hNe 12 rfl rfl rfl rfl
        have hNe7 := hNe 7 rfl rfl rfl rfl
        have hNe6 := hNe 6 rfl rfl rfl rfl
        have hNe18 := hNe 18 rfl rfl rfl rfl
        simp only [hNotLt1, hNotLt9, hNe3, hNe12, hNe7, hNe6, hNe18,
          Bool.false_eq_true, ↓reduceIte] at hOk ⊢
        split at hOk
        · rename_i hEq8
          simp only [hEq8, ↓reduceIte] at hOk ⊢
          cases resolved with
          | nil => cases hOk
          | cons src r1 =>
            cases r1 with
            | nil => cases hOk
            | cons mint r2 =>
              cases r2 with
              | nil => cases hOk
              | cons auth r3 =>
                dsimp only at hOk ⊢
                split at hOk
                · cases hOk
                · rename_i hNoFail1
                  simp only [hNoFail1] at hOk ⊢
                  have hNo1 := hNoFail1
                  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, bne_iff_ne] at hNo1
                  have hSrcWrC : cpiCalleeIsWritable mem inv 0 src = true := by
                    cases hV : cpiCalleeIsWritable mem inv 0 src
                    · exact absurd hV hNo1.1.1.1.1.1.1.1.1.1.1
                    · rfl
                  have hMintWrC : cpiCalleeIsWritable mem inv 1 mint = true := by
                    cases hV : cpiCalleeIsWritable mem inv 1 mint
                    · exact absurd hV hNo1.1.1.1.1.1.1.1.1.1.2
                    · rfl
                  have hSrcMem : src ∈ inv.infos :=
                    hResMem src List.mem_cons_self (cpiMetaAllowsWrite_of_calleeWritable mem inv 0 src hSrcWrC)
                  have hMintMem : mint ∈ inv.infos :=
                    hResMem mint (List.mem_cons_of_mem _ List.mem_cons_self)
                      (cpiMetaAllowsWrite_of_calleeWritable mem inv 1 mint hMintWrC)
                  have hTokSz : src.dataLen = 165 := by
                    cases hV : (src.dataLen == 165)
                    · exact absurd hV hNo1.1.1.1.1.1.2
                    · exact beq_iff_eq.mp hV
                  have hMintSz : mint.dataLen = 82 := by
                    cases hV : (mint.dataLen == 82)
                    · exact absurd hV hNo1.1.1.1.1.2
                    · exact beq_iff_eq.mp hV
                  by_cases hFail2 : (!(if memReadU32 mem (src.dataPtr + 72) == 1 &&
                        memEq32 mem (src.dataPtr + 76) auth.keyPtr then
                      decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1))
                    else memEq32 mem (src.dataPtr + 32) auth.keyPtr)) = true
                  · rw [ite_eq_left hFail2] at hOk
                    cases hOk
                  · rw [ite_eq_right hFail2] at hOk ⊢
                    by_cases hFail3 : (decide (memReadU64 mem (src.dataPtr + 64) < memReadU64 mem (inv.dataPtr + 1)) ||
                        decide (memReadU64 mem (mint.dataPtr + 36) < memReadU64 mem (inv.dataPtr + 1))) = true
                    · rw [ite_eq_left hFail3] at hOk
                      cases hOk
                    · rw [ite_eq_right hFail3]
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      have hFitM : (36 : UInt64).toNat + 8 ≤ mint.dataLen.toNat := hMintSz ▸ by decide
                      have hFitS64 : (64 : UInt64).toNat + 8 ≤ src.dataLen.toNat := hTokSz ▸ by decide
                      have hFitS121 : (121 : UInt64).toNat + 8 ≤ src.dataLen.toNat := hTokSz ▸ by decide
                      have hFitS72 : (72 : UInt64).toNat + 4 ≤ src.dataLen.toNat := hTokSz ▸ by decide
                      rw [memWriteU64_outside_data hCl hMintMem hT hk hFitM,
                        memWriteU64_outside_data hCl hSrcMem hT hk hFitS64]
                      split
                      · split
                        · rw [memWriteU32_outside_data hCl hSrcMem hT hk hFitS72,
                            memWriteU64_outside_data hCl hSrcMem hT hk hFitS121]
                        · rw [memWriteU64_outside_data hCl hSrcMem hT hk hFitS121]
                      · rfl
        · cases hOk

private theorem marshalCpiCalleeState_owner_byte {calleeProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {innerCpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {ret : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)} {cs : SvmState}
    (h : marshalCpiCalleeStateWith calleeProgId mem inv innerCpi linked ret = some cs)
    {resolved : List CpiAccountInfo} (hRes : resolveCpiInfos mem inv = some resolved)
    {j : Nat} (hj : j < resolved.length)
    (hNonDup : ((cpiCalleeAccSpecs mem inv)[j]'(cpiCalleeAccSpecs_length hRes ▸ hj)).isDup = false)
    {k : Nat} (hk : k < 32) :
    cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j + ABI.accOwnerOffset + UInt64.ofNat k) =
      mem ((resolved[j]'hj).ownerPtr + UInt64.ofNat k) := by
  have hv := marshalCpiCalleeState_valid_input h
  have hj' : j < (cpiCalleeAccSpecs mem inv).length := cpiCalleeAccSpecs_length hRes ▸ hj
  have hSpecOf : cpiCalleeAccSpecs mem inv = cpiCalleeAccSpecsOf mem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  have hSpecEq : (cpiCalleeAccSpecs mem inv)[j]'hj' = cpiCalleeAccSpec mem inv (resolved[j]'hj) := by
    simp only [hSpecOf] at hNonDup ⊢
    exact cpiCalleeAccSpecsOf_nonDup_eq mem inv resolved hj hNonDup
  have hSlot := hv.slotsValid j hj'
  simp only [ValidAccSlot, hSpecEq] at hSlot
  have hOwnEq : memReadPubkey cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j + ABI.accOwnerOffset) =
      memReadPubkey mem (resolved[j]'hj).ownerPtr := hSlot.2.2.2.2.2.1
  exact memReadPubkey_eq_byte hOwnEq hk

private theorem commitOne_preserves_owner {origMem curMem : UInt64 → UInt8} {inv : CpiInvocation}
    {cs' : SvmState} {slotPtr : Ptr} {info target : CpiAccountInfo}
    (hCl : CpiInfosClean origMem inv.infos) (hI : info ∈ inv.infos) (hT : target ∈ inv.infos)
    {k : Nat} (hk : k < 32)
    (hCur : curMem (target.ownerPtr + UInt64.ofNat k) = origMem (target.ownerPtr + UInt64.ofNat k))
    (hCal : ∀ j : Nat, j < 32 →
      cs'.mem (slotPtr + ABI.accOwnerOffset + UInt64.ofNat j) = origMem (info.ownerPtr + UInt64.ofNat j)) :
    commitOneCpiAccount origMem inv cs' slotPtr info curMem (target.ownerPtr + UInt64.ofNat k) =
      origMem (target.ownerPtr + UInt64.ofNat k) := by
  let x := target.ownerPtr + UInt64.ofNat k
  obtain ⟨hInfOut, hLenOut, hLamOut, hDatOut, hOwnEq⟩ := clean_owner_disj_other hCl hI hT hk
  unfold commitOneCpiAccount
  cases hW : cpiMetaAllowsWrite origMem inv info with
  | false => simpa using hCur
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hAfter : ∀ m : UInt64 → UInt8,
        (if decide (info.lamportsPtr.toNat + 8 ≤ 2 ^ 64) then
          memWriteU64 (memPatchRange (memPatchRange (memPatchRange m cs'.mem
            (info.infoPtr + 16) (slotPtr + ABI.accDataLenOffset) 8) cs'.mem
            (info.lamportsPtr + 8) (slotPtr + ABI.accDataLenOffset) 8) cs'.mem
            info.dataPtr (AccountView.dataPtr slotPtr) info.dataLen.toNat) info.lamportsPtr
            (cs'.readU64 (slotPtr + ABI.accLamportsOffset))
        else memPatchRange (memPatchRange (memPatchRange m cs'.mem
            (info.infoPtr + 16) (slotPtr + ABI.accDataLenOffset) 8) cs'.mem
            (info.lamportsPtr + 8) (slotPtr + ABI.accDataLenOffset) 8) cs'.mem
            info.dataPtr (AccountView.dataPtr slotPtr) info.dataLen.toNat) x = m x := by
      intro m
      split
      · rename_i hNW
        rw [memWriteU64_outside _ info.lamportsPtr x _ (of_decide_eq_true hNW) hLamOut,
          memPatchRange_outside _ _ _ _ _ _ hDatOut, memPatchRange_outside _ _ _ _ _ _ hLenOut,
          memPatchRange_outside _ _ _ _ _ _ hInfOut]
      · rw [memPatchRange_outside _ _ _ _ _ _ hDatOut, memPatchRange_outside _ _ _ _ _ _ hLenOut,
          memPatchRange_outside _ _ _ _ _ _ hInfOut]
    rw [hAfter]
    by_cases hIn : inSpanNat info.ownerPtr 32 x
    · obtain rfl := hOwnEq hIn
      have li := hCl.1 _ hI
      unfold CpiSlotLayout at li
      have h40 : (40 : UInt64).toNat = 40 := rfl
      have hOwnNat : info.ownerPtr.toNat = (info.keyPtr - 8).toNat + 40 := by
        rw [li.2.2.2.2.1, u64_add_toNat_noWrap (by omega), h40]
      have hXNat : x.toNat = info.ownerPtr.toNat + k := u64_add_ofNat_toNat_noWrap (by omega)
      have hOff : x.toNat - info.ownerPtr.toNat = k := by omega
      unfold memPatchRange
      simp only [show info.ownerPtr.toNat ≤ x.toNat ∧ x.toNat < info.ownerPtr.toNat + 32 from hIn,
        hOff]
      exact hCal k hk
    · rw [memPatchRange_outside _ _ _ _ _ _ hIn]
      exact hCur

private theorem commitCpiCalleeWritable_preserves_owner_of_clean {origMem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs' : SvmState} {resolved : List CpiAccountInfo}
    (hCl : CpiInfosClean origMem inv.infos) (hPriv : cpiPrivilegesValid origMem inv = true)
    (hRes : resolveCpiInfos origMem inv = some resolved)
    (hCal : ∀ (j : Nat) (hj : j < resolved.length),
      ((cpiCalleeAccSpecsOf origMem inv resolved)[j]'(cpiCalleeAccSpecsOf_length origMem inv resolved ▸ hj)).isDup =
        false →
      ∀ k : Nat, k < 32 →
        cs'.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecsOf origMem inv resolved) j + ABI.accOwnerOffset +
          UInt64.ofNat k) = origMem ((resolved[j]'hj).ownerPtr + UInt64.ofNat k))
    {target : CpiAccountInfo} (hT : target ∈ inv.infos) {k : Nat} (hk : k < 32) :
    commitCpiCalleeWritable origMem inv cs' (target.ownerPtr + UInt64.ofNat k) =
      origMem (target.ownerPtr + UInt64.ofNat k) := by
  unfold commitCpiCalleeWritable
  simp only [hRes]
  let allSpecs := cpiCalleeAccSpecsOf origMem inv resolved
  suffices hGo : ∀ (idx : Nat) (rs : List CpiAccountInfo) (ss : List SerializedAccSpec)
      (cm : UInt64 → UInt8),
      (∀ u (hu : u < rs.length), ∃ huR : idx + u < resolved.length, rs[u]'hu = resolved[idx + u]'huR) →
      (∀ u (hu : u < ss.length), ∃ huS : idx + u < allSpecs.length, ss[u]'hu = allSpecs[idx + u]'huS) →
      cm (target.ownerPtr + UInt64.ofNat k) = origMem (target.ownerPtr + UInt64.ofNat k) →
      commitCpiCalleeWritableGo origMem inv allSpecs cs' idx rs ss cm (target.ownerPtr + UInt64.ofNat k) =
        origMem (target.ownerPtr + UInt64.ofNat k) from
    hGo 0 resolved allSpecs origMem (fun u hu => ⟨by simpa using hu, by simp⟩)
      (fun u hu => ⟨by simpa using hu, by simp⟩) rfl
  intro idx rs
  induction rs generalizing idx with
  | nil =>
    intro ss cm _ _ hCm
    cases ss
    · exact hCm
    · exact hCm
  | cons r0 rs' ih =>
    intro ss cm hRs hSs hCm
    cases ss with
    | nil => exact hCm
    | cons s0 ss' =>
      obtain ⟨huR, hR0⟩ := hRs 0 (Nat.zero_lt_succ _)
      obtain ⟨huS, hS0⟩ := hSs 0 (Nat.zero_lt_succ _)
      have hR0' : r0 = resolved[idx]'(by simpa using huR) := by simpa using hR0
      have hS0' : s0 = allSpecs[idx]'(by simpa using huS) := by simpa using hS0
      unfold commitCpiCalleeWritableGo
      dsimp only
      refine ih (idx + 1) ss' _
        (fun u hu => by
          obtain ⟨h1, h2⟩ := hRs (u + 1) (Nat.succ_lt_succ hu)
          exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 u] using h2⟩)
        (fun u hu => by
          obtain ⟨h1, h2⟩ := hSs (u + 1) (Nat.succ_lt_succ hu)
          exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 u] using h2⟩) ?_
      cases hDup : s0.isDup with
      | true => exact hCm
      | false =>
        have hNd : (allSpecs[idx]'(by simpa using huS)).isDup = false := hS0' ▸ hDup
        cases hWr : cpiMetaAllowsWrite origMem inv r0 with
        | false =>
          unfold commitOneCpiAccount
          simpa [hWr] using hCm
        | true =>
          have hI : r0 ∈ inv.infos :=
            resolved_writable_mem_infos hPriv hRes (hR0' ▸ List.getElem_mem _) hWr
          exact commitOne_preserves_owner hCl hI hT hk hCm fun j hj => by
            simpa only [hR0'] using hCal idx (by simpa using huR) hNd j hj

private theorem owner_byte_outside_data_and_spl {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c metas signers ix pid 7) (nd : ∀ i : Fin 7, b.nonDup i = true)
    {src dst : Fin 7} (hSrcSz : (b.acct src).data.size = 165) (hDstSz : (b.acct dst).data.size = 165)
    {j : Nat} (hj : j < (txAccSpecs c metas signers).length)
    (hNdJ : ((txAccSpecs c metas signers)[j]'hj).isDup = false) {k : Nat} (hk : k < 32) :
    let x := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accOwnerOffset + UInt64.ofNat k
    ACC_MEM_LO.toNat ≤ x.toNat ∧
    ¬ TxCommitFrame.dirtyData b [1, 0] x ∧
    ¬ SplTokenSpecs.SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x := by
  intro x
  have hVal : ValidSerializedInput b.sPre ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
    serializeTx_valid_input c metas signers ix pid b.hB.1 b.hB.2.1 b.hB.2.2
  have hNdOf (i : Fin 7) :
      ((txAccSpecs c metas signers)[i.val]'(txAccSpecs_length c metas signers ▸
        Nat.lt_of_lt_of_le i.isLt b.hLen)).isDup = false :=
    b.hNonDup i (nd i)
  have hJ := CpiSlotEffect.slot_bounds hVal hj hNdJ
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h65 : (65 : UInt64).toNat = 65 := rfl
  have hJLo := hJ.1.1
  have hJHi := hJ.1.2
  have hJStr := hJ.2
  have hXNat : x.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 + k := by
    have h1 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accOwnerOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
      u64_add_toNat_noWrap (by omega)
    dsimp only [x]
    rw [u64_add_ofNat_toNat_noWrap (by omega), h1]
  have hSlotDisj (idx : Fin 7) :
      ∀ (off len : Nat), 72 ≤ off → off + len ≤ ((txAccSpecs c metas signers)[idx.val]'(by
          rw [txAccSpecs_length]
          exact Nat.lt_of_lt_of_le idx.isLt b.hLen)).stride.toNat →
        ¬ ((b.slotPtr idx.val).toNat + off ≤ x.toNat ∧ x.toNat < (b.slotPtr idx.val).toNat + off + len) := by
    intro off len hOff hLen ⟨hL, hU⟩
    by_cases hEq : j = idx.val
    · subst hEq
      have hPtr : b.slotPtr idx.val = accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx.val := rfl
      rw [hPtr] at hL hU
      omega
    · have hIdxLt : idx.val < (txAccSpecs c metas signers).length := by
        rw [txAccSpecs_length]
        exact Nat.lt_of_lt_of_le idx.isLt b.hLen
      have hSep := hVal.slots_disjoint hj hIdxLt hEq
      unfold spansDisjoint at hSep
      have hPtr : b.slotPtr idx.val = accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx.val := rfl
      rw [hPtr] at hL hU
      omega
  have hStLeAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  refine ⟨by
      have hJAcc := hVal.accPtr_toNat (Nat.le_of_lt hj)
      have hAbv := hVal.aboveAccLo
      omega, ?_, ?_⟩
  · rintro ⟨i, hi, hIn⟩
    have hILt : i.val < (txAccSpecs c metas signers).length :=
      txAccSpecs_length c metas signers ▸ Nat.lt_of_lt_of_le i.isLt b.hLen
    have hIShape := hVal.slotsValid i.val hILt
    simp only [ValidAccSlot, hNdOf i] at hIShape
    have hIStr : 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat ≤
        ((txAccSpecs c metas signers)[i.val]'hILt).stride.toNat := by
      have hBnd := accStride_bounds _ hIShape.2.2.2.2.2.2.2.2
      have hISF := Token2022Transfer.SlotPtrFacts.of b (nd i)
      have hLenEq : ((txAccSpecs c metas signers)[i.val]'hILt).dataLen.toNat = (b.acct i).data.size := by
        have h1 : b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) =
            ((txAccSpecs c metas signers)[i.val]'hILt).dataLen := hIShape.2.2.2.2.2.2.2.1
        rw [← h1]
        exact hISF.lenNat
      have hStrEq : ((txAccSpecs c metas signers)[i.val]'hILt).stride =
          (((txAccSpecs c metas signers)[i.val]'hILt).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
        simp [SerializedAccSpec.stride, hNdOf i]
      have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      rw [hStrEq, h10k]
      omega
    have hISF := Token2022Transfer.SlotPtrFacts.of b (nd i)
    have hDNat : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := hISF.dataEq
    unfold inSpanNat at hIn
    exact hSlotDisj i 88 ((b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat) (by omega)
      (by omega) ⟨by omega, by omega⟩
  · intro hFp
    have hSrcLt : src.val < (txAccSpecs c metas signers).length :=
      txAccSpecs_length c metas signers ▸ Nat.lt_of_lt_of_le src.isLt b.hLen
    have hDstLt : dst.val < (txAccSpecs c metas signers).length :=
      txAccSpecs_length c metas signers ▸ Nat.lt_of_lt_of_le dst.isLt b.hLen
    have hSrcB := CpiSlotEffect.slot_bounds hVal hSrcLt (hNdOf src)
    have hDstB := CpiSlotEffect.slot_bounds hVal hDstLt (hNdOf dst)
    have hSrcSF := Token2022Transfer.SlotPtrFacts.of b (nd src)
    have hDstSF := Token2022Transfer.SlotPtrFacts.of b (nd dst)
    have hSrcStr : 88 + 165 ≤ ((txAccSpecs c metas signers)[src.val]'hSrcLt).stride.toNat := by
      have h2 : 88 + (b.sPre.readU64 (b.slotPtr src.val + ABI.accDataLenOffset)).toNat ≤
          ((txAccSpecs c metas signers)[src.val]'hSrcLt).stride.toNat := hSrcB.2
      rw [hSrcSF.lenNat, hSrcSz] at h2
      exact h2
    have hDstStr : 88 + 165 ≤ ((txAccSpecs c metas signers)[dst.val]'hDstLt).stride.toNat := by
      have h2 : 88 + (b.sPre.readU64 (b.slotPtr dst.val + ABI.accDataLenOffset)).toNat ≤
          ((txAccSpecs c metas signers)[dst.val]'hDstLt).stride.toNat := hDstB.2
      rw [hDstSF.lenNat, hDstSz] at h2
      exact h2
    unfold SplTokenSpecs.SplTransferFootprintGen at hFp
    rcases hFp with h1 | h2 | h3 | h4
    · unfold inSpan at h1
      have hP : (AccountView.dataPtr (b.slotPtr src.val) + 64).toNat = (b.slotPtr src.val).toNat + 152 := by
        have hD : (AccountView.dataPtr (b.slotPtr src.val)).toNat = (b.slotPtr src.val).toNat + 88 := hSrcSF.dataEq
        have hHi := hSrcSF.hi
        rw [u64_add_toNat_noWrap (by omega), hD, h64]
      exact hSlotDisj src 152 65 (by omega) (by omega) ⟨by omega, by omega⟩
    · unfold inSpan at h2
      have hP : (AccountView.dataPtr (b.slotPtr dst.val) + 64).toNat = (b.slotPtr dst.val).toNat + 152 := by
        have hD : (AccountView.dataPtr (b.slotPtr dst.val)).toNat = (b.slotPtr dst.val).toNat + 88 := hDstSF.dataEq
        have hHi := hDstSF.hi
        rw [u64_add_toNat_noWrap (by omega), hD, h64]
      exact hSlotDisj dst 152 8 (by omega) (by omega) ⟨by omega, by omega⟩
    · unfold inSpan at h3
      have hP := hSrcSF.lamEq
      exact hSlotDisj src 72 8 (by omega) (by omega) ⟨by omega, by omega⟩
    · unfold inSpan at h4
      have hP := hDstSF.lamEq
      exact hSlotDisj dst 72 8 (by omega) (by omega) ⟨by omega, by omega⟩

private theorem nested_rejects_tok22 {pid core : Pubkey}
    (hCore22 : core ≠ splToken2022ProgId) (m : UInt64 → UInt8) (i : CpiInvocation)
    (h22 : isToken2022Inv m i) :
    (depthCpiFullHandler (realCoreRegistry core) 1 (fun m i => (defaultCpiHandler m i, none))
      [core, pid] [pubkeyToBytes core] m i).1.1 ≠ 0 := by
  have hKey : memReadPubkey m i.progKeyPtr = splToken2022ProgId :=
    (isProgInv_iff_readPubkey splToken2022ProgId { SvmState.empty with mem := m } i).mp h22
  unfold depthCpiFullHandler
  dsimp only
  split
  · intro h0
    cases h0
  · have hRegNone : realCoreRegistry core (memReadPubkey m i.progKeyPtr) = none := by
      simp [realCoreRegistry, hKey, hCore22.symm]
    rw [hRegNone]
    dsimp only
    unfold defaultCpiHandler
    dsimp only
    split
    · intro h0
      cases h0
    · have hNotSys : memIsZero32 m i.progKeyPtr = false := by
        cases hS : memIsZero32 m i.progKeyPtr with
        | false => rfl
        | true =>
          have hEq := (isSystemProgInv_iff_readPubkey { SvmState.empty with mem := m } i).mp hS
          have hNe : splToken2022ProgId ≠ systemProgId := by decide
          exact absurd (hKey.symm.trans hEq) hNe
      have hNotSpl : (memReadU64 m i.progKeyPtr == splTokenProgId.w0 &&
          memReadU64 m (i.progKeyPtr + 8) == splTokenProgId.w1 &&
          memReadU64 m (i.progKeyPtr + 16) == splTokenProgId.w2 &&
          memReadU64 m (i.progKeyPtr + 24) == splTokenProgId.w3) = false := by
        cases hV : (memReadU64 m i.progKeyPtr == splTokenProgId.w0 &&
            memReadU64 m (i.progKeyPtr + 8) == splTokenProgId.w1 &&
            memReadU64 m (i.progKeyPtr + 16) == splTokenProgId.w2 &&
            memReadU64 m (i.progKeyPtr + 24) == splTokenProgId.w3) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hV
          have hEq : memReadPubkey m i.progKeyPtr = splTokenProgId := by
            unfold memReadPubkey
            rw [hV.1.1.1, hV.1.1.2, hV.1.2, hV.2]
          have hNe : splToken2022ProgId ≠ splTokenProgId := by decide
          exact absurd (hKey.symm.trans hEq) hNe
      change (if memIsZero32 m i.progKeyPtr = true then _ else
        if (memReadU64 m i.progKeyPtr == splTokenProgId.w0 &&
            memReadU64 m (i.progKeyPtr + 8) == splTokenProgId.w1 &&
            memReadU64 m (i.progKeyPtr + 16) == splTokenProgId.w2 &&
            memReadU64 m (i.progKeyPtr + 24) == splTokenProgId.w3) = true then _ else (1, m)).1 ≠ 0
      rw [hNotSys, hNotSpl]
      intro h0
      cases h0

theorem storeU64_dirtyData {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {core : Pubkey}
    (b : TxSlotBundle c metas signers ix core 7) (nd : ∀ i : Fin 7, b.nonDup i = true)
    {idx : Fin 7} (hIdx : idx ∈ ([1, 0] : List (Fin 7))) {off v : UInt64} {s1 s2 : SvmState}
    (hFit : off.toNat + 8 ≤ (b.acct idx).data.size)
    (hSt : storeU64 (b.dataPtr idx.val) off v s1 = .ok () s2) :
    MemStackOr s1 s2 (TxCommitFrame.dirtyData b [1, 0]) := by
  have sf := Token2022Transfer.SlotPtrFacts.of b (nd idx)
  have hSfLo := sf.lo
  have hSfData := sf.dataEq
  have hSfHi := sf.hi
  have hStLeAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hW : s2 = s1.writeU64 (b.dataPtr idx.val + off) v := by
    unfold storeU64 at hSt
    cases hSt
    rfl
  have hSzNat : (UInt64.ofNat (b.acct idx).data.size).toNat = (b.acct idx).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hSpan : SpanValid (b.dataPtr idx.val) (UInt64.ofNat (b.acct idx).data.size) :=
    ⟨by omega, by omega⟩
  have hSzLe : (UInt64.ofNat (b.acct idx).data.size).toNat ≤ (b.acct idx).data.size := by
    omega
  have hFitSz : off.toNat + (8 : UInt64).toNat ≤ (UInt64.ofNat (b.acct idx).data.size).toNat := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    omega
  have hSW : StructMemWrites (b.dataPtr idx.val) [⟨off, 8⟩] s1 s2 :=
    StructMemWrites.of_writesWithin_span
      (WritesWithin.storeU64 (b.dataPtr idx.val) off v (by
        have hOffNW : (b.dataPtr idx.val + off).toNat = (b.dataPtr idx.val).toNat + off.toNat :=
          u64_add_toNat_noWrap (by omega)
        have h8 : (8 : UInt64).toNat = 8 := rfl
        omega)) hSt
  unfold TxCommitFrame.dirtyData
  exact b.dirty_of_fieldWrite (nd idx) (List.mem_map_of_mem hIdx) hSpan hSzLe hFitSz hSW

/-- Callee-view slot `j` sits at the canonical tx pointer and is not a duplicate. -/
theorem callee_view_slot {mem : UInt64 → UInt8} {inv : CpiInvocation} {resolved : List CpiAccountInfo}
    (hRes : resolveCpiInfos mem inv = some resolved) {j : Nat} (hj : j < resolved.length)
    (hNdJ : ((cpiCalleeAccSpecsOf mem inv resolved)[j]'(cpiCalleeAccSpecsOf_length mem inv resolved ▸ hj)).isDup =
      false) :
    accPtr ACC_MEM_LO (cpiCalleeAccSpecsOf mem inv resolved) j =
      accPtr ACC_MEM_LO (txAccSpecs (calleeViewChain mem inv) (calleeViewMetas mem inv)
        (calleeViewSigners mem inv)) j ∧
    ∃ hjTx : j < (txAccSpecs (calleeViewChain mem inv) (calleeViewMetas mem inv)
        (calleeViewSigners mem inv)).length,
      ((txAccSpecs (calleeViewChain mem inv) (calleeViewMetas mem inv)
        (calleeViewSigners mem inv))[j]'hjTx).isDup = false := by
  have hSpecOf : cpiCalleeAccSpecs mem inv = cpiCalleeAccSpecsOf mem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  have hCan := LinkedCpiAuto.calleeView_canon hRes
  have hPtrEq : accPtr ACC_MEM_LO (cpiCalleeAccSpecsOf mem inv resolved) j =
      accPtr ACC_MEM_LO (txAccSpecs (calleeViewChain mem inv) (calleeViewMetas mem inv)
        (calleeViewSigners mem inv)) j := by
    rw [← hSpecOf, ← canonSpec_accPtr, ← hCan, canonSpec_accPtr]
  have hjTx : j < (txAccSpecs (calleeViewChain mem inv) (calleeViewMetas mem inv)
      (calleeViewSigners mem inv)).length := by
    have hL := congrArg List.length hCan
    simp only [List.length_map, cpiCalleeAccSpecs_length hRes] at hL
    omega
  have hNdTx : ((txAccSpecs (calleeViewChain mem inv) (calleeViewMetas mem inv)
      (calleeViewSigners mem inv))[j]'hjTx).isDup = false := by
    have hE := congrArg (fun l => l[j]?) hCan
    simp only [List.getElem?_map, List.getElem?_eq_getElem hjTx,
      List.getElem?_eq_getElem (cpiCalleeAccSpecs_length hRes ▸ hj),
      Option.map_some, Option.some.injEq] at hE
    have hCanonDup (s : SerializedAccSpec) : (canonSpec s).isDup = s.isDup := by
      cases s with
      | mk isDup dupIdx isSig isWr isEx key own lam dl =>
        cases isDup
        · rfl
        · rfl
    have hIsDup : ((txAccSpecs (calleeViewChain mem inv) (calleeViewMetas mem inv)
        (calleeViewSigners mem inv))[j]'hjTx).isDup =
        ((cpiCalleeAccSpecs mem inv)[j]'(cpiCalleeAccSpecs_length hRes ▸ hj)).isDup :=
      (hCanonDup _).symm.trans ((congrArg SerializedAccSpec.isDup hE).trans (hCanonDup _))
    exact hIsDup.trans (by simpa [hSpecOf] using hNdJ)
  exact ⟨hPtrEq, hjTx, hNdTx⟩

/-- Shared Core vault4 frame: the 9-byte liquidity handlers preserve any callee byte `x` outside
    the two ledger data slots and the SPL transfer footprint. -/
theorem core_vault4_frame {pid core : Pubkey} {mem proposed : UInt64 → UInt8}
    {inv : CpiInvocation} {cs cs' : SvmState} {o : LiveOp} {x : Ptr}
    (hCoreSpl : core ≠ splTokenProgId) (hCore22 : core ≠ splToken2022ProgId) (hCoreSys : core ≠ systemProgId)
    (hPidSpl : pid ≠ splTokenProgId) (hPidSys : pid ≠ systemProgId)
    (hRun : CoreCpiRun core (nested (realCoreRegistry core) 1 (fun m i => (defaultCpiHandler m i, none))
      [pid] [pubkeyToBytes core] core inv) [pubkeyToBytes core] mem proposed inv cs cs' o)
    (hOp : o = .depositInsurance ∨ o = .withdrawInsurance ∨ o = .depositBuffer ∨ o = .withdrawBuffer)
    (hOut : ∀ (b : TxSlotBundle (calleeViewChain mem inv) (calleeViewMetas mem inv)
          (calleeViewSigners mem inv) (calleeViewIx mem inv) core 7) (_ : ∀ i, b.nonDup i = true),
        b.sPre.mem = cs.mem → (b.acct 0).owner = core → (b.acct 1).owner = core →
        ∀ src dst : Fin 7, (b.acct src).data.size = 165 → (b.acct dst).data.size = 165 →
        (b.acct src).owner = splTokenProgId → (b.acct dst).owner = splTokenProgId →
        ACC_MEM_LO.toNat ≤ x.toNat ∧ ¬ TxCommitFrame.dirtyData b [1, 0] x ∧
        ¬ SplTokenSpecs.SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x) :
    cs'.mem x = cs.mem x := by
  have hMarshal := hRun.marshal
  have hHand := hRun.handler
  obtain ⟨hBounds, hRestore⟩ := LinkedCpiAuto.marshalCpiCalleeStateWith_view hMarshal
  have hRestore' : withFrame cs (serializeTxWithCpi (calleeViewChain mem inv) (calleeViewMetas mem inv)
      (calleeViewSigners mem inv) (calleeViewIx mem inv) core cs.cpiHandler) = cs :=
    (congrArg (withFrame cs) hRestore.symm).trans (CpiReadback.restore cs)
  have hBaseMem : (withFrame cs (serializeTxWithCpi (calleeViewChain mem inv) (calleeViewMetas mem inv)
      (calleeViewSigners mem inv) (calleeViewIx mem inv) core cs.cpiHandler)).mem = cs.mem :=
    congrArg SvmState.mem hRestore'
  rw [← hRestore'] at hHand
  have hMemEq (b : TxSlotBundle (calleeViewChain mem inv) (calleeViewMetas mem inv)
      (calleeViewSigners mem inv) (calleeViewIx mem inv) core 7) : b.sPre.mem = cs.mem := by
    rw [← hBaseMem]
    exact (b.sPreCpi_mem cs.cpiHandler).symm
  have hPolCs : CpiPolicyAgave core cs.cpiHandler := by
    have hm := hMarshal
    unfold marshalCpiCalleeStateWith at hm
    split at hm
    · cases hm
      exact CpiSlotEffect.stack_policy 0 [pubkeyToBytes core]
        (fun k hk => by
          have hNe : k ≠ core := fun e => hk (e ▸ List.mem_cons_self)
          simp [realCoreRegistry, hNe])
        (by simp [hCoreSpl.symm, hPidSpl.symm])
        (by simp [hCoreSys.symm, hPidSys.symm])
        (defaultCpiHandler_satisfies_cpiPolicyAgave core)
    · contradiction
  have hHandlerEq : cs.cpiHandler =
      (fun m i => (depthCpiFullHandler (realCoreRegistry core) 1
        (fun m i => (defaultCpiHandler m i, none)) [core, pid] [pubkeyToBytes core] m i).1) := by
    have hm := hMarshal
    unfold marshalCpiCalleeStateWith at hm
    split at hm
    · cases hm
      rfl
    · contradiction
  have hDepositBranch :
      ∀ {stOff dexOff : UInt64} (hStFit : stOff.toNat + 8 ≤ Market.size.toNat)
        (hDexFit : dexOff.toNat + 8 ≤ Dex.size.toNat)
        (b : TxSlotBundle (calleeViewChain mem inv) (calleeViewMetas mem inv)
          (calleeViewSigners mem inv) (calleeViewIx mem inv) core 7)
        (s0 s1 s2 sMid : SvmState) (nd : ∀ i, b.nonDup i = true)
        (hD0 : (b.acct 0).data.size = Dex.size.toNat) (hD0Own : (b.acct 0).owner = core)
        (hM1 : (b.acct 1).data.size = Market.size.toNat) (hM1Own : (b.acct 1).owner = core)
        (auth : Authorization b vaultSlots) {amt : UInt64} {dec : UInt8} {v1 v2 v3 : UInt64}
        (hs0 : s0 = withFrame cs (b.sPreCpi cs.cpiHandler))
        (hSt1 : storeU64 (b.dataPtr 1) stOff v1 s0 = .ok () s1)
        (hSt2 : storeU64 (b.dataPtr 0) dexOff v2 s1 = .ok () s2)
        (hSt3 : storeU64 (b.dataPtr 0) Dex.vaultBalanceOff v3 s2 = .ok () sMid)
        (hCpiS : sMid.cpiHandler = cs.cpiHandler)
        (hCalS : sMid.callerProgramId = pubkeyToBytes core)
        (hPrivS : sMid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
        (hSpLo : 376 ≤ sMid.stackSp.toNat) (hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
        (hXfer : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5)
          (b.slotPtr 2) amt dec sMid = .ok () cs'),
      cs'.mem x = cs.mem x := by
    intro stOff dexOff hStFit hDexFit b s0 s1 s2 sMid nd hD0 hD0Own hM1 hM1Own auth amt dec v1 v2 v3
      hs0 hSt1 hSt2 hSt3 hCpiS hCalS hPrivS hSpLo hSpHi hXfer
    have hS0Pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b [1, 0]) := fun y _ =>
      hs0 ▸ congrFun (b.sPreCpi_mem cs.cpiHandler) y
    have hPreMid : MemStackOr b.sPre sMid (TxCommitFrame.dirtyData b [1, 0]) :=
      ((hS0Pre.trans_same (storeU64_dirtyData b nd (idx := 1) (by decide) (hM1.symm ▸ hStFit) hSt1)).trans_same
        (storeU64_dirtyData b nd (idx := 0) (by decide) (hD0.symm ▸ hDexFit) hSt2)).trans_same
        (storeU64_dirtyData b nd (idx := 0) (by decide) (hD0.symm ▸ by decide) hSt3)
    rcases auth.tokenProgram with hTokV1 | hTok22
    · have e := transfer_effect_user_post b nd hTokV1 hPolCs hPreMid
        (by decide) (by decide) hCpiS hCalS hPrivS ⟨hSpLo, hSpHi⟩ hXfer
      obtain ⟨hLo, hOutD, hOutSpl⟩ := hOut b nd (hMemEq b) hD0Own hM1Own 3 5 e.srcSize e.dstSize
        e.srcOwner e.dstOwner
      have h1 := e.spl.frame x hLo hOutSpl
      have hStLeAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have h2 := hPreMid x (fun h => h.elim (fun hLt => by omega) hOutD)
      have h3 : b.sPre.mem x = cs.mem x := by
        rw [← hBaseMem]
        exact (congrFun (b.sPreCpi_mem cs.cpiHandler) x).symm
      exact h1.trans (h2.trans h3)
    · exfalso
      obtain ⟨a, sA, _, hALo, hAHi, hAH, hAC, hAPriv, hASp, hAbvA, r0, r1, r2, r3, hExec⟩ :=
        Token2022Transfer.unsigned_prep_sA (token := (6 : Fin 7)) (src := 3) (dst := 5) (mint := 4) (auth := 2)
          b hSpLo hSpHi hXfer
      have hKey6 : accKey sMid (b.slotPtr 6) = splToken2022ProgId :=
        ((b.slot_hdr_info_of_unchanged (nd 6) (b.hdr_unchanged_of_inDirtyDataSlots hPreMid (nd 6))).1).trans hTok22
      have p := Token2022Transfer.mirrorExecTransferChecked_prep (token := (6 : Fin 7)) (src := 3) (dst := 5)
        (mint := 4) (auth := 2) b nd hCpiS hAH hAC hAPriv
        hASp hALo hAHi hAbvA r0 r1 r2 r3 hKey6 hExec
      have hZero : (cs.cpiHandler p.sPrep.mem p.inv).1 = 0 := congrArg Prod.fst p.hHandCall
      exact nested_rejects_tok22 hCore22 p.sPrep.mem p.inv p.h22
        ((congrArg (fun f => (f p.sPrep.mem p.inv).1) hHandlerEq).symm.trans hZero)
  have hWithdrawBranch :
      ∀ {stOff dexOff : UInt64} (hStFit : stOff.toNat + 8 ≤ Market.size.toNat)
        (hDexFit : dexOff.toNat + 8 ≤ Dex.size.toNat)
        (b : TxSlotBundle (calleeViewChain mem inv) (calleeViewMetas mem inv)
          (calleeViewSigners mem inv) (calleeViewIx mem inv) core 7)
        (s0 s1 s2 sMid : SvmState) (nd : ∀ i, b.nonDup i = true)
        (hD0 : (b.acct 0).data.size = Dex.size.toNat) (hD0Own : (b.acct 0).owner = core)
        (hM1 : (b.acct 1).data.size = Market.size.toNat) (hM1Own : (b.acct 1).owner = core)
        (auth : Authorization b vaultSlots) {amt : UInt64} {dec bump : UInt8} {v1 v2 v3 : UInt64}
        (hs0 : s0 = withFrame cs (b.sPreCpi cs.cpiHandler))
        (hSt1 : storeU64 (b.dataPtr 1) stOff v1 s0 = .ok () s1)
        (hSt2 : storeU64 (b.dataPtr 0) dexOff v2 s1 = .ok () s2)
        (hSt3 : storeU64 (b.dataPtr 0) Dex.vaultBalanceOff v3 s2 = .ok () sMid)
        (hCpiS : sMid.cpiHandler = cs.cpiHandler)
        (hCalS : sMid.callerProgramId = pubkeyToBytes core)
        (hPrivS : sMid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
        (hOrigS : sMid.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens)
        (hSpLo : 449 ≤ sMid.stackSp.toNat) (hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
        (hXfer : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3)
          (b.slotPtr 5) amt dec TAG_DEX_VAULT (AccountView.keyPtr (b.slotPtr 0)) bump sMid = .ok () cs'),
      cs'.mem x = cs.mem x := by
    intro stOff dexOff hStFit hDexFit b s0 s1 s2 sMid nd hD0 hD0Own hM1 hM1Own auth amt dec bump v1 v2 v3
      hs0 hSt1 hSt2 hSt3 hCpiS hCalS hPrivS hOrigS hSpLo hSpHi hXfer
    have hS0Pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b [1, 0]) := fun y _ =>
      hs0 ▸ congrFun (b.sPreCpi_mem cs.cpiHandler) y
    have hPreMid : MemStackOr b.sPre sMid (TxCommitFrame.dirtyData b [1, 0]) :=
      ((hS0Pre.trans_same (storeU64_dirtyData b nd (idx := 1) (by decide) (hM1.symm ▸ hStFit) hSt1)).trans_same
        (storeU64_dirtyData b nd (idx := 0) (by decide) (hD0.symm ▸ hDexFit) hSt2)).trans_same
        (storeU64_dirtyData b nd (idx := 0) (by decide) (hD0.symm ▸ by decide) hSt3)
    rcases auth.tokenProgram with hTokV1 | hTok22
    · have e := (transfer_effect_signed b nd (src := 5) (dst := 3) (mint := 4)
        (auth := 5) (by decide) hTokV1 hPreMid (by decide) (by decide)
        ⟨hPolCs, hCpiS, hCalS, hPrivS, hOrigS, by omega, hSpHi⟩ hXfer).1
      obtain ⟨hLo, hOutD, hOutSpl⟩ := hOut b nd (hMemEq b) hD0Own hM1Own 5 3 e.srcSize e.dstSize
        e.srcOwner e.dstOwner
      have h1 := e.spl.frame x hLo hOutSpl
      have hStLeAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have h2 := hPreMid x (fun h => h.elim (fun hLt => by omega) hOutD)
      have h3 : b.sPre.mem x = cs.mem x := by
        rw [← hBaseMem]
        exact (congrFun (b.sPreCpi_mem cs.cpiHandler) x).symm
      exact h1.trans (h2.trans h3)
    · exfalso
      obtain ⟨a, sA, _, hALo, hAHi, hAH, hAC, hAPriv, _, hASp, hAbvA, r0, r1, r2, r3, _, hExec⟩ :=
        Token2022Transfer.signed_prep_sA (token := (6 : Fin 7)) (src := 5) (dst := 3) (mint := 4) (auth := 5)
          b hSpLo hSpHi hXfer
      have hKey6 : accKey sMid (b.slotPtr 6) = splToken2022ProgId :=
        ((b.slot_hdr_info_of_unchanged (nd 6) (b.hdr_unchanged_of_inDirtyDataSlots hPreMid (nd 6))).1).trans hTok22
      have p := Token2022Transfer.mirrorExecTransferChecked_prep (token := (6 : Fin 7)) (src := 5) (dst := 3)
        (mint := 4) (auth := 5) b nd hCpiS hAH hAC hAPriv
        hASp hALo hAHi hAbvA r0 r1 r2 r3 hKey6 hExec
      have hZero : (cs.cpiHandler p.sPrep.mem p.inv).1 = 0 := congrArg Prod.fst p.hHandCall
      exact nested_rejects_tok22 hCore22 p.sPrep.mem p.inv p.h22
        ((congrArg (fun f => (f p.sPrep.mem p.inv).1) hHandlerEq).symm.trans hZero)
  rcases hOp with rfl | rfl | rfl | rfl
  · unfold LiveOp.handler Percolator.Core.VaultOps.handleDepositInsurance Core.Impl.depositInsuranceHandler at hHand
    obtain ⟨b, s0, s1, s2, sMid, nd, _, _, fd, _, fa, auth, _, _, _, _, _, _,
      hs0, hSt1, hSt2, hSt3, hCpiS, hCalS, hPrivS, hSpLo, hSpHi, hXfer⟩ :=
      peel_depositHandler hBounds Market.size MAGIC_MARKET Market.dexOff Market.insuranceOff
        Dex.totalInsuranceOff true (by decide) (by decide) (by decide) (by decide) (fun _ => by decide) hHand
    exact hDepositBranch (by decide) (by decide) b s0 s1 s2 sMid nd fd.1 fd.2.1 fa.1 fa.2.1 auth
      hs0 hSt1 hSt2 hSt3 hCpiS hCalS hPrivS hSpLo hSpHi hXfer
  · unfold LiveOp.handler Percolator.Core.VaultOps.handleWithdrawInsurance Core.Impl.withdrawInsuranceHandler at hHand
    obtain ⟨b, s0, s1, s2, sMid, nd, _, _, fd, _, fa, auth, _, _, _, _, _, _, _,
      hs0, hSt1, hSt2, hSt3, hCpiS, hCalS, hPrivS, hOrigS, hSpLo, hSpHi, hXfer⟩ :=
      peel_payoutHandler hBounds Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff
        false false (by decide) (by decide) (by decide) hHand
    exact hWithdrawBranch (by decide) (by decide) b s0 s1 s2 sMid nd fd.1 fd.2.1 fa.1 fa.2.1 auth
      hs0 hSt1 hSt2 hSt3 hCpiS hCalS hPrivS hOrigS hSpLo hSpHi hXfer
  · unfold LiveOp.handler Percolator.Core.VaultOps.handleDepositBuffer Core.Impl.depositBufferHandler at hHand
    obtain ⟨b, s0, s1, s2, sMid, nd, _, _, fd, _, fa, auth, _, _, _, _, _, _,
      hs0, hSt1, hSt2, hSt3, hCpiS, hCalS, hPrivS, hSpLo, hSpHi, hXfer⟩ :=
      peel_depositHandler hBounds Market.size MAGIC_MARKET Market.dexOff Market.bufferOff
        Dex.totalBufferOff true (by decide) (by decide) (by decide) (by decide) (fun _ => by decide) hHand
    exact hDepositBranch (by decide) (by decide) b s0 s1 s2 sMid nd fd.1 fd.2.1 fa.1 fa.2.1 auth
      hs0 hSt1 hSt2 hSt3 hCpiS hCalS hPrivS hSpLo hSpHi hXfer
  · unfold LiveOp.handler Percolator.Core.VaultOps.handleWithdrawBuffer Core.Impl.withdrawBufferHandler at hHand
    obtain ⟨b, s0, s1, s2, sMid, nd, _, _, fd, _, fa, auth, _, _, _, _, _, _, _,
      hs0, hSt1, hSt2, hSt3, hCpiS, hCalS, hPrivS, hOrigS, hSpLo, hSpHi, hXfer⟩ :=
      peel_payoutHandler hBounds Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff
        false false (by decide) (by decide) (by decide) hHand
    exact hWithdrawBranch (by decide) (by decide) b s0 s1 s2 sMid nd fd.1 fd.2.1 fa.1 fa.2.1 auth
      hs0 hSt1 hSt2 hSt3 hCpiS hCalS hPrivS hOrigS hSpLo hSpHi hXfer

private theorem core_vault4_owner_eq {pid core : Pubkey} {mem proposed : UInt64 → UInt8}
    {inv : CpiInvocation} {cs cs' : SvmState} {o : LiveOp} {resolved : List CpiAccountInfo}
    (hCoreSpl : core ≠ splTokenProgId) (hCore22 : core ≠ splToken2022ProgId) (hCoreSys : core ≠ systemProgId)
    (hPidSpl : pid ≠ splTokenProgId) (hPidSys : pid ≠ systemProgId)
    (hRun : CoreCpiRun core
      (nested (realCoreRegistry core) 1 (fun m i => (defaultCpiHandler m i, none)) [pid]
        [pubkeyToBytes core] core inv) [pubkeyToBytes core] mem proposed inv cs cs' o)
    (hOp : o = .depositInsurance ∨ o = .withdrawInsurance ∨ o = .depositBuffer ∨ o = .withdrawBuffer)
    (hRes : resolveCpiInfos mem inv = some resolved)
    {j : Nat} (hj : j < resolved.length)
    (hNdJ : ((cpiCalleeAccSpecsOf mem inv resolved)[j]'(cpiCalleeAccSpecsOf_length mem inv resolved ▸ hj)).isDup =
      false)
    {k : Nat} (hk : k < 32) :
    cs'.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecsOf mem inv resolved) j + ABI.accOwnerOffset + UInt64.ofNat k) =
      mem ((resolved[j]'hj).ownerPtr + UInt64.ofNat k) := by
  have hSpecOf : cpiCalleeAccSpecs mem inv = cpiCalleeAccSpecsOf mem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  have hCsMem : cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecsOf mem inv resolved) j +
      ABI.accOwnerOffset + UInt64.ofNat k) = mem ((resolved[j]'hj).ownerPtr + UInt64.ofNat k) := by
    rw [← hSpecOf]
    exact marshalCpiCalleeState_owner_byte hRun.marshal hRes hj (by simpa [hSpecOf] using hNdJ) hk
  rw [← hCsMem]
  obtain ⟨hPtrEq, hjTx, hNdTx⟩ := callee_view_slot hRes hj hNdJ
  rw [hPtrEq]
  refine core_vault4_frame hCoreSpl hCore22 hCoreSys hPidSpl hPidSys hRun hOp ?_
  intro b nd _ _ _ src dst hSrcSz hDstSz _ _
  exact owner_byte_outside_data_and_spl b nd hSrcSz hDstSz hjTx hNdTx hk

/-- `CrossAudit.RealCoreNoForgePid`: REAL `Percolator.Core.dispatch` + `defaultCpiHandler` never
    forges `pid` ownership on 9-byte Core liquidity CPIs (`Ops 8/9/24/25`). -/
theorem real_core_no_forge_pid : RealCoreNoForgePid := by
  intro pid core hCoreSpl hCore22 hCoreSys hPidSpl hPidSys mem inv info hNePid hLen hOp hCl hPriv hOk hAct hNotOwn
  have hInfoMem : info ∈ inv.infos := cpiActiveInfos_mem hAct
  change (depthCpiFullHandler (realCoreRegistry core) 2 (fun m i => (defaultCpiHandler m i, none))
    [pid] [pubkeyToBytes core] mem inv).1.1 = 0 at hOk
  change memReadPubkey (depthCpiFullHandler (realCoreRegistry core) 2
    (fun m i => (defaultCpiHandler m i, none)) [pid] [pubkeyToBytes core] mem inv).1.2 info.ownerPtr ≠ pid
  by_cases hIsCore : memReadPubkey mem inv.progKeyPtr = core
  · have hProg : isProgInv core mem inv :=
      (isProgInv_iff_readPubkey core { SvmState.empty with mem := mem } inv).mpr hIsCore
    have hReg : realCoreRegistry core core = some Core.dispatch := by simp [realCoreRegistry]
    let prop := (depthCpiFullHandler (realCoreRegistry core) 2 (fun m i => (defaultCpiHandler m i, none))
      [pid] [pubkeyToBytes core] mem inv).1.2
    have hOkPair : linkedCore (realCoreRegistry core) 1 (fun m i => (defaultCpiHandler m i, none))
        [pid] [pubkeyToBytes core] mem inv = (0, prop) := Prod.ext hOk rfl
    obtain ⟨_, cs, cs', o, hRun⟩ := linked_core_cpi_run hReg hProg hOkPair
    have hOpLive : o = .depositInsurance ∨ o = .withdrawInsurance ∨ o = .depositBuffer ∨ o = .withdrawBuffer := by
      have hCode := hRun.opcode.2
      rcases hOp with h | h | h | h
      · exact .inl (code_inj (hCode.trans h))
      · exact .inr (.inl (code_inj (hCode.trans h)))
      · exact .inr (.inr (.inl (code_inj (hCode.trans h))))
      · exact .inr (.inr (.inr (code_inj (hCode.trans h))))
    cases hRes : resolveCpiInfos mem inv with
    | none =>
      have hPropEq : prop = mem := by
        rw [hRun.writeback]
        simp [commitCpiCalleeWritable, hRes]
      change memReadPubkey prop info.ownerPtr ≠ pid
      rw [hPropEq]
      exact hNotOwn
    | some resolved =>
      have hEqOwn : memReadPubkey prop info.ownerPtr = memReadPubkey mem info.ownerPtr :=
        memReadPubkey_eq_of_32bytes fun k hk => by
          rw [hRun.writeback]
          exact commitCpiCalleeWritable_preserves_owner_of_clean hCl hPriv hRes
            (fun j hj hNdJ m hm => core_vault4_owner_eq hCoreSpl hCore22 hCoreSys hPidSpl hPidSys
              hRun hOpLive hRes hj hNdJ hm) hInfoMem hk
      change memReadPubkey prop info.ownerPtr ≠ pid
      rw [hEqOwn]
      exact hNotOwn
  · have hRegNone : realCoreRegistry core (memReadPubkey mem inv.progKeyPtr) = none := by
      simp [realCoreRegistry, hIsCore]
    have hNoRe : isIndirectReentrancy inv [pid] (memReadPubkey mem inv.progKeyPtr) = false := by
      simp only [isIndirectReentrancy, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      simp [hNePid]
    have hDef : (depthCpiFullHandler (realCoreRegistry core) 2 (fun m i => (defaultCpiHandler m i, none))
        [pid] [pubkeyToBytes core] mem inv).1 = defaultCpiHandler mem inv := by
      unfold depthCpiFullHandler
      simp [hNoRe, hRegNone]
    rw [hDef] at hOk ⊢
    have hEqOwn : memReadPubkey (defaultCpiHandler mem inv).2 info.ownerPtr =
        memReadPubkey mem info.ownerPtr :=
      memReadPubkey_eq_of_32bytes fun k hk =>
        defaultCpiHandler_op892425_owner_eq hLen hOp hCl hPriv hOk hInfoMem hk
    rw [hEqOwn]
    exact hNotOwn

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."

end Percolator.Insurance.Proofs
