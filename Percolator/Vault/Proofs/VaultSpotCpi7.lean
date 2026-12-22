import Percolator.Vault.Proofs.VaultSpotCpiBase

/-!
# Percolator.Vault.Proofs.VaultSpotCpi7

Reusable `WriteBox` framing and universal backward spec `cpiVaultTransfer7_ok_spec` for
`PercolatorVault.cpiVaultTransfer7`, shared across Op 2 (`DepositVault`), Op 3 (`WithdrawVault`),
and Op 9 (`SettleMaturedWithdrawVault`).
-/
namespace Percolator.Vault.Proofs.SpotCpi7

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.CpiCallerFrame
open Percolator Percolator.PercolatorVault Percolator.Vault.Audit
open Percolator.Vault.Proofs.Cpi Percolator.Vault.Proofs.SpotCpiBase

/-! ### 1. `WriteBox` Framing & Stack CPI Marshalling Helpers -/

/-- `WriteBox lo hi s t`: transition `s → t` preserves `stackSp`, `cpiTrace`,
    `callerSlotPrivileges`, and every memory byte outside `[lo, hi)`. -/
structure WriteBox (lo hi : Nat) (s t : SvmState) : Prop where
  sp   : t.stackSp = s.stackSp
  tr   : t.cpiTrace = s.cpiTrace
  priv : t.callerSlotPrivileges = s.callerSlotPrivileges
  mem  : ∀ a : UInt64, ¬ (lo ≤ a.toNat ∧ a.toNat < hi) → t.mem a = s.mem a

theorem WriteBox.refl (lo hi : Nat) (s : SvmState) : WriteBox lo hi s s :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem WriteBox.widen {lo hi lo' hi' : Nat} {s t : SvmState}
    (hLo : lo' ≤ lo) (hHi : hi ≤ hi') (h : WriteBox lo hi s t) : WriteBox lo' hi' s t :=
  ⟨h.sp, h.tr, h.priv, fun a ha =>
    h.mem a (fun ⟨h1, h2⟩ => ha ⟨Nat.le_trans hLo h1, Nat.lt_of_lt_of_le h2 hHi⟩)⟩

theorem WriteBox.trans {lo hi : Nat} {s s1 t : SvmState}
    (h1 : WriteBox lo hi s s1) (h2 : WriteBox lo hi s1 t) : WriteBox lo hi s t :=
  ⟨h2.sp.trans h1.sp, h2.tr.trans h1.tr, h2.priv.trans h1.priv,
   fun a ha => (h2.mem a ha).trans (h1.mem a ha)⟩

theorem writeBox_storeU8 {p off : UInt64} {v : UInt8} {s t : SvmState}
    (hFit : p.toNat + off.toNat + 1 < 2 ^ 64)
    (hRun : storeU8 p off v s = .ok () t) :
    WriteBox (p.toNat + off.toNat) (p.toNat + off.toNat + 1) s t ∧
    t.readU8 (p + off) = v := by
  unfold storeU8 at hRun
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj hRun
  have hAdd : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  refine ⟨⟨rfl, rfl, rfl, fun a ha => ?_⟩, ?_⟩
  · unfold SvmState.writeU8
    dsimp only
    split
    · rename_i hEq
      have hA : a.toNat = p.toNat + off.toNat := (congrArg UInt64.toNat (beq_iff_eq.mp hEq)).trans hAdd
      exact absurd ⟨by omega, by omega⟩ ha
    · rfl
  · unfold SvmState.readU8 SvmState.writeU8
    simp

theorem writeBox_storeU32 {p off : UInt64} {v : UInt32} {s t : SvmState}
    (hFit : p.toNat + off.toNat + 4 < 2 ^ 64)
    (hRun : storeU32 p off v s = .ok () t) :
    WriteBox (p.toNat + off.toNat) (p.toNat + off.toNat + 4) s t := by
  unfold storeU32 at hRun
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj hRun
  have hAdd : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  refine ⟨rfl, rfl, rfl, fun a ha => ?_⟩
  have hNot : ¬ SymExec.WSpan (p + off) 4 a := by
    intro hw
    unfold SymExec.WSpan at hw
    have haLt := a.toNat_lt
    by_cases hLe : (p + off).toNat ≤ a.toNat
    · have hEq : (a.toNat + (2 ^ 64 - (p + off).toNat)) % 2 ^ 64 = a.toNat - (p + off).toNat := by
        rw [show a.toNat + (2 ^ 64 - (p + off).toNat) = 2 ^ 64 + (a.toNat - (p + off).toNat) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hEq] at hw
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hw
      omega
  exact SymExec.mem_writeU32_of_not_wspan _ _ hNot

theorem writeBox_storeU64 {p off v : UInt64} {s t : SvmState}
    (hFit : p.toNat + off.toNat + 8 < 2 ^ 64)
    (hRun : storeU64 p off v s = .ok () t) :
    WriteBox (p.toNat + off.toNat) (p.toNat + off.toNat + 8) s t ∧
    t.readU64 (p + off) = v := by
  unfold storeU64 at hRun
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj hRun
  have hAdd : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  refine ⟨⟨rfl, rfl, rfl, fun a ha => ?_⟩, SvmState.readU64_writeU64_same s (p + off) v⟩
  have hNot : ¬ SymExec.WSpan (p + off) 8 a := by
    intro hw
    unfold SymExec.WSpan at hw
    have haLt := a.toNat_lt
    by_cases hLe : (p + off).toNat ≤ a.toNat
    · have hEq : (a.toNat + (2 ^ 64 - (p + off).toNat)) % 2 ^ 64 = a.toNat - (p + off).toNat := by
        rw [show a.toNat + (2 ^ 64 - (p + off).toNat) = 2 ^ 64 + (a.toNat - (p + off).toNat) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hEq] at hw
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hw
      omega
  exact SymExec.mem_writeU64_of_not_wspan _ _ hNot

theorem writeBox_readU64_outside {lo hi : Nat} {s t : SvmState}
    (h : WriteBox lo hi s t) {p : UInt64}
    (hFit : p.toNat + 8 < 2 ^ 64) (hDisj : p.toNat + 8 ≤ lo ∨ hi ≤ p.toNat) :
    t.readU64 p = s.readU64 p := by
  apply readU64_of_mem_eq
  intro k hk
  have hK : (UInt64.ofNat k).toNat = k := by
    change k % 2 ^ 64 = k
    exact Nat.mod_eq_of_lt (by omega)
  have hAdd : (p + UInt64.ofNat k).toNat = p.toNat + k := by
    rw [u64_add_toNat_noWrap (by omega), hK]
  exact h.mem _ (by omega)

private theorem writeMeta_writeBox {m acc : UInt64} {w sg : UInt8} {s t : SvmState}
    (hFit : m.toNat + 16 < 2 ^ 64) (hRun : writeMeta m acc w sg s = .ok () t) :
    WriteBox m.toNat (m.toNat + 16) s t := by
  unfold writeMeta at hRun
  obtain ⟨_, s1, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s2, h2, h3⟩ := (bind_ok_iff ..).mp hRun
  have e0 : (0 : UInt64).toNat = 0 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e9 : (9 : UInt64).toNat = 9 := rfl
  exact ((writeBox_storeU64 (by omega) h1).1.widen (by omega) (by omega)).trans <|
    ((writeBox_storeU8 (by omega) h2).1.widen (by omega) (by omega)).trans
      ((writeBox_storeU8 (by omega) h3).1.widen (by omega) (by omega))

private theorem writeAccountInfo_spec {info acc : UInt64} {s t : SvmState}
    (hFit : info.toNat + 56 < 2 ^ 64) (hRun : writeAccountInfo info acc s = .ok () t) :
    WriteBox info.toNat (info.toNat + 56) s t ∧
    t.readU64 (info + 8) = acc + ABI.accLamportsOffset ∧
    t.readU64 (info + 16) = s.readU64 (acc + ABI.accDataLenOffset) := by
  unfold writeAccountInfo AccountView.dataLen rawLoadU64 rawLoadU8 at hRun
  obtain ⟨_, _, hDL, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hDL
  obtain ⟨_, _, hSig, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hSig
  obtain ⟨_, _, hWrt, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hWrt
  obtain ⟨_, _, hExe, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hExe
  obtain ⟨_, s1, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s2, h2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s3, h3, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s4, h4, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s5, h5, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s6, h6, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s7, h7, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s8, h8, h9⟩ := (bind_ok_iff ..).mp hRun
  have e0 : (0 : UInt64).toNat = 0 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e16 : (16 : UInt64).toNat = 16 := rfl
  have e24 : (24 : UInt64).toNat = 24 := rfl
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have e40 : (40 : UInt64).toNat = 40 := rfl
  have e48 : (48 : UInt64).toNat = 48 := rfl
  have e49 : (49 : UInt64).toNat = 49 := rfl
  have e50 : (50 : UInt64).toNat = 50 := rfl
  have b1 := (writeBox_storeU64 (by omega) h1).1
  obtain ⟨b2, r2⟩ := writeBox_storeU64 (by omega) h2
  obtain ⟨b3, r3⟩ := writeBox_storeU64 (by omega) h3
  have b4 := (writeBox_storeU64 (by omega) h4).1
  have b5 := (writeBox_storeU64 (by omega) h5).1
  have b6 := (writeBox_storeU64 (by omega) h6).1
  have b7 := (writeBox_storeU8 (by omega) h7).1
  have b8 := (writeBox_storeU8 (by omega) h8).1
  have b9 := (writeBox_storeU8 (by omega) h9).1
  have bTail3 : WriteBox (info.toNat + 24) (info.toNat + 56) s3 t :=
    (b4.widen (by omega) (by omega)).trans <|
    (b5.widen (by omega) (by omega)).trans <|
    (b6.widen (by omega) (by omega)).trans <|
    (b7.widen (by omega) (by omega)).trans <|
    (b8.widen (by omega) (by omega)).trans (b9.widen (by omega) (by omega))
  have bTail2 : WriteBox (info.toNat + 16) (info.toNat + 56) s2 t :=
    (b3.widen (by omega) (by omega)).trans (bTail3.widen (by omega) (by omega))
  have bAll : WriteBox info.toNat (info.toNat + 56) s t :=
    (b1.widen (by omega) (by omega)).trans <|
    (b2.widen (by omega) (by omega)).trans (bTail2.widen (by omega) (by omega))
  have h8Add : (info + 8).toNat = info.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have h16Add : (info + 16).toNat = info.toNat + 16 := u64_add_toNat_noWrap (by omega)
  refine ⟨bAll, ?_, ?_⟩
  · rw [writeBox_readU64_outside bTail2 (by omega) (Or.inl (by omega)), r2]
  · rw [writeBox_readU64_outside bTail3 (by omega) (Or.inl (by omega)), r3]

private theorem writeInstruction_spec {ixPtr progKeyPtr metasPtr numMetas dataPtr dataLen : UInt64}
    {s t : SvmState} (hFit : ixPtr.toNat + 40 < 2 ^ 64)
    (hRun : writeInstruction ixPtr progKeyPtr metasPtr numMetas dataPtr dataLen s = .ok () t) :
    WriteBox ixPtr.toNat (ixPtr.toNat + 40) s t ∧
    t.readU64 ixPtr = progKeyPtr ∧
    t.readU64 (ixPtr + 24) = dataPtr ∧
    t.readU64 (ixPtr + 32) = dataLen := by
  unfold writeInstruction at hRun
  obtain ⟨_, s1, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s2, h2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s3, h3, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s4, h4, h5⟩ := (bind_ok_iff ..).mp hRun
  have e0 : (0 : UInt64).toNat = 0 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e16 : (16 : UInt64).toNat = 16 := rfl
  have e24 : (24 : UInt64).toNat = 24 := rfl
  have e32 : (32 : UInt64).toNat = 32 := rfl
  obtain ⟨b1, r1⟩ := writeBox_storeU64 (by omega) h1
  have b2 := (writeBox_storeU64 (by omega) h2).1
  have b3 := (writeBox_storeU64 (by omega) h3).1
  obtain ⟨b4, r4⟩ := writeBox_storeU64 (by omega) h4
  obtain ⟨b5, r5⟩ := writeBox_storeU64 (by omega) h5
  have bTail4 : WriteBox (ixPtr.toNat + 32) (ixPtr.toNat + 40) s4 t :=
    b5.widen (by omega) (by omega)
  have bTail1 : WriteBox (ixPtr.toNat + 8) (ixPtr.toNat + 40) s1 t :=
    (b2.widen (by omega) (by omega)).trans <|
    (b3.widen (by omega) (by omega)).trans <|
    (b4.widen (by omega) (by omega)).trans (bTail4.widen (by omega) (by omega))
  have bAll : WriteBox ixPtr.toNat (ixPtr.toNat + 40) s t :=
    (b1.widen (by omega) (by omega)).trans (bTail1.widen (by omega) (by omega))
  have h24 : (ixPtr + 24).toNat = ixPtr.toNat + 24 := u64_add_toNat_noWrap (by omega)
  refine ⟨bAll, ?_, ?_, r5⟩
  · rw [writeBox_readU64_outside bTail1 (by omega) (Or.inl (by omega))]
    simpa [u64_add_0] using r1
  · rw [writeBox_readU64_outside bTail4 (by omega) (Or.inl (by omega)), r4]

private theorem writePvPdaSeeds_writeBox {sbuf vkp ret : UInt64} {bump : UInt8} {s t : SvmState}
    (hFit : sbuf.toNat + 72 < 2 ^ 64) (hRun : writePvPdaSeeds sbuf vkp bump s = .ok ret t) :
    WriteBox sbuf.toNat (sbuf.toNat + 72) s t := by
  unfold writePvPdaSeeds at hRun
  obtain ⟨_, s1, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s2, h2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s3, h3, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s4, h4, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s5, h5, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s6, h6, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s7, h7, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s8, h8, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s9, h9, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s10, h10, hRet⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hRet
  have e0 : (0 : UInt64).toNat = 0 := rfl
  have e4 : (4 : UInt64).toNat = 4 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e16 : (16 : UInt64).toNat = 16 := rfl
  have e24 : (24 : UInt64).toNat = 24 := rfl
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have e40 : (40 : UInt64).toNat = 40 := rfl
  have e56 : (56 : UInt64).toNat = 56 := rfl
  have hA8 : (sbuf + 8).toNat = sbuf.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have hA56 : (sbuf + 56).toNat = sbuf.toNat + 56 := u64_add_toNat_noWrap (by omega)
  exact ((writeBox_storeU32 (by omega) h1).widen (by omega) (by omega)).trans <|
    ((writeBox_storeU8 (by omega) h2).1.widen (by omega) (by omega)).trans <|
    ((writeBox_storeU64 (by omega) h3).1.widen (by omega) (by omega)).trans <|
    ((writeBox_storeU64 (by omega) h4).1.widen (by omega) (by omega)).trans <|
    ((writeBox_storeU64 (by omega) h5).1.widen (by omega) (by omega)).trans <|
    ((writeBox_storeU64 (by omega) h6).1.widen (by omega) (by omega)).trans <|
    ((writeBox_storeU64 (by omega) h7).1.widen (by omega) (by omega)).trans <|
    ((writeBox_storeU64 (by omega) h8).1.widen (by omega) (by omega)).trans <|
    ((writeBox_storeU64 (by omega) h9).1.widen (by omega) (by omega)).trans
      ((writeBox_storeU64 (by omega) h10).1.widen (by omega) (by omega))

/-! ### 2. `SlotHdrAgree`, `appendTrailReadonlyLoop`, & `cpiVaultTransfer7_ok_spec` -/

/-- `SlotHdrAgree S s`: `s.mem` agrees with `S.slots.sPre.mem` on every slot's dup-marker byte
    (`+0`) and 8-byte `dataLen` field (`+80..+88`). -/
def SlotHdrAgree {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (s : SvmState) : Prop :=
  ∀ (j : Nat) (_hj : j < ms.length),
    s.mem (S.slots.slotPtr j) = S.slots.sPre.mem (S.slots.slotPtr j) ∧
    ∀ k : Nat, k < 8 →
      s.mem (S.slots.slotPtr j + ABI.accDataLenOffset + UInt64.ofNat k) =
        S.slots.sPre.mem (S.slots.slotPtr j + ABI.accDataLenOffset + UInt64.ofNat k)

theorem slotHdrAgree_of_mem_ge {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) {s : SvmState}
    (hMem : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = S.slots.sPre.mem x) :
    SlotHdrAgree S s := by
  intro j hj
  have hB := slotPtr_bounds S hj
  dsimp only at hB
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have h88Off : ABI.accDataOffset.toNat = 88 := rfl
  refine ⟨hMem _ hB.1, fun k hk => hMem _ ?_⟩
  have h80 : (S.slots.slotPtr j + ABI.accDataLenOffset).toNat = (S.slots.slotPtr j).toNat + 80 :=
    u64_add_toNat_noWrap (by omega)
  have hK : (UInt64.ofNat k).toNat = k := by
    change k % 2 ^ 64 = k
    exact Nat.mod_eq_of_lt (by omega)
  rw [u64_add_toNat_noWrap (by omega)]
  omega

theorem slotHdrAgree_of_mem_outside_spans {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) {s t : SvmState}
    (hA : SlotHdrAgree S s)
    (hMem : ∀ (j : Nat) (_hj : j < ms.length),
      t.mem (S.slots.slotPtr j) = s.mem (S.slots.slotPtr j) ∧
      ∀ k : Nat, k < 8 →
        t.mem (S.slots.slotPtr j + ABI.accDataLenOffset + UInt64.ofNat k) =
          s.mem (S.slots.slotPtr j + ABI.accDataLenOffset + UInt64.ofNat k)) :
    SlotHdrAgree S t :=
  fun j hj => ⟨(hMem j hj).1.trans (hA j hj).1, fun k hk => ((hMem j hj).2 k hk).trans ((hA j hj).2 k hk)⟩

theorem slotHdrAgree_of_writeBox_stack {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {lo hi : Nat} {s t : SvmState} (hHi : hi ≤ ACC_MEM_LO.toNat)
    (hBox : WriteBox lo hi s t) (hA : SlotHdrAgree S s) : SlotHdrAgree S t := by
  refine slotHdrAgree_of_mem_outside_spans S hA (fun j hj => ?_)
  have hB := slotPtr_bounds S hj
  dsimp only at hB
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have h88Off : ABI.accDataOffset.toNat = 88 := rfl
  have h80 : (S.slots.slotPtr j + ABI.accDataLenOffset).toNat = (S.slots.slotPtr j).toNat + 80 :=
    u64_add_toNat_noWrap (by omega)
  refine ⟨hBox.mem _ (by omega), fun k hk => ?_⟩
  have hK : (UInt64.ofNat k).toNat = k := by
    change k % 2 ^ 64 = k
    exact Nat.mod_eq_of_lt (by omega)
  have hAdd : (S.slots.slotPtr j + ABI.accDataLenOffset + UInt64.ofNat k).toNat =
      (S.slots.slotPtr j).toNat + 80 + k := by
    rw [u64_add_toNat_noWrap (by omega), h80, hK]
  exact hBox.mem _ (by omega)

private theorem slot_dataLen_of_agree {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) {s : SvmState}
    (hA : SlotHdrAgree S s) {j : Nat} (hj : j < ms.length) :
    s.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset) =
      ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).dataLen := by
  have hEq : s.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset) =
      S.slots.sPre.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset) :=
    readU64_of_mem_eq (fun k hk => (hA j hj).2 k hk)
  rw [hEq]
  have hv := S.slots.hB.valid_input pid
  have hV := hv.slotsValid j (txAccSpecs_length c ms sg ▸ hj)
  unfold ValidAccSlot at hV
  simp only [slot_isDup_false S hj, Bool.false_eq_true, ↓reduceIte] at hV
  exact hV.2.2.2.2.2.2.2.1

theorem nextCursor_of_agree {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) {s : SvmState}
    (hA : SlotHdrAgree S s) {j : Nat} (hj : j + 1 < ms.length) :
    AccountView.nextCursor (S.slots.slotPtr j) s = .ok (S.slots.slotPtr (j + 1)) s := by
  have hOrig := nextCursor_sPreCpi S defaultCpiHandler (i := j) (by omega)
  have hM0' : s.readU8 (S.slots.slotPtr j) =
      (sPreCpi S defaultCpiHandler).readU8 (S.slots.slotPtr j) := (hA j (by omega)).1
  have hDL : s.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset) =
      (sPreCpi S defaultCpiHandler).readU64 (S.slots.slotPtr j + ABI.accDataLenOffset) :=
    readU64_of_mem_eq (fun k hk => (hA j (by omega)).2 k hk)
  unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at hOrig ⊢
  simp only [Bind.bind, SolanaM.bind, Pure.pure] at hOrig ⊢
  rw [hM0']
  split at hOrig
  · rename_i hEq
    rw [ite_eq_left hEq]
    simp only [SolanaM.bind, SolanaM.pure] at hOrig ⊢
    rw [hDL]
    exact congrArg (fun r => SvmStep.ok r s) (SvmStep.ok.inj hOrig).1
  · rename_i hNe
    rw [ite_eq_right hNe]
    simp only [SolanaM.pure] at hOrig ⊢
    exact congrArg (fun r => SvmStep.ok r s) (SvmStep.ok.inj hOrig).1

private theorem appendTrail_spec {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {metas infos : Ptr} {nTrail : UInt64}
    (hNT : nTrail.toNat ≤ 8)
    (hMetas : metas.toNat + 128 ≤ infos.toNat)
    (hInfos : infos.toNat + 448 ≤ STACK_MEM_HI.toNat)
    (hLen : 11 + nTrail.toNat ≤ ms.length) :
    ∀ (i : UInt64) (s t : SvmState),
      i.toNat ≤ nTrail.toNat →
      SlotHdrAgree S s →
      appendTrailReadonlyLoop (S.slots.slotPtr (11 + i.toNat)) metas infos i nTrail s = .ok () t →
      t.stackSp = s.stackSp ∧
      t.cpiTrace = s.cpiTrace ∧
      t.callerSlotPrivileges = s.callerSlotPrivileges ∧
      (∀ a : UInt64,
        ¬ (metas.toNat + 16 * i.toNat ≤ a.toNat ∧ a.toNat < metas.toNat + 128) →
        ¬ (infos.toNat + 56 * i.toNat ≤ a.toNat ∧ a.toNat < infos.toNat + 448) →
        t.mem a = s.mem a) ∧
      (∀ (r : Nat) (_hrLo : i.toNat ≤ r) (hrHi : r < nTrail.toNat),
        t.readU64 (infos + UInt64.ofNat (56 * r) + 8) =
          S.slots.slotPtr (11 + r) + ABI.accLamportsOffset ∧
        t.readU64 (infos + UInt64.ofNat (56 * r) + 16) =
          ((txAccSpecs c ms sg)[11 + r]'(txAccSpecs_length c ms sg ▸ by omega)).dataLen) := by
  intro i s t hiLe hA hRun
  suffices hGen : ∀ (fuel : Nat) (i : UInt64) (s t : SvmState),
      16 - i.toNat = fuel → i.toNat ≤ nTrail.toNat → SlotHdrAgree S s →
      appendTrailReadonlyLoop (S.slots.slotPtr (11 + i.toNat)) metas infos i nTrail s = .ok () t →
      t.stackSp = s.stackSp ∧
      t.cpiTrace = s.cpiTrace ∧
      t.callerSlotPrivileges = s.callerSlotPrivileges ∧
      (∀ a : UInt64,
        ¬ (metas.toNat + 16 * i.toNat ≤ a.toNat ∧ a.toNat < metas.toNat + 128) →
        ¬ (infos.toNat + 56 * i.toNat ≤ a.toNat ∧ a.toNat < infos.toNat + 448) →
        t.mem a = s.mem a) ∧
      (∀ (r : Nat) (_hrLo : i.toNat ≤ r) (hrHi : r < nTrail.toNat),
        t.readU64 (infos + UInt64.ofNat (56 * r) + 8) =
          S.slots.slotPtr (11 + r) + ABI.accLamportsOffset ∧
        t.readU64 (infos + UInt64.ofNat (56 * r) + 16) =
          ((txAccSpecs c ms sg)[11 + r]'(txAccSpecs_length c ms sg ▸ by omega)).dataLen) from
    hGen (16 - i.toNat) i s t rfl hiLe hA hRun
  intro fuel
  induction fuel with
  | zero =>
    intro i s t hFuel hiLe _ _
    omega
  | succ fuel ih =>
    intro i s t hFuel hiLe hA hRun
    have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hAccLt : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
    have e1 : (1 : UInt64).toNat = 1 := rfl
    have e8 : (8 : UInt64).toNat = 8 := rfl
    have e16 : (16 : UInt64).toNat = 16 := rfl
    have e56 : (56 : UInt64).toNat = 56 := rfl
    rw [appendTrailReadonlyLoop] at hRun
    have hLt16 : i < 16 := UInt64.lt_iff_toNat_lt.mpr (by omega)
    rw [dite_eq_left hLt16] at hRun
    by_cases hiLt : i < nTrail
    · rw [ite_eq_left hiLt] at hRun
      have hiLtN : i.toNat < nTrail.toNat := UInt64.lt_iff_toNat_lt.mp hiLt
      obtain ⟨_, s0, hND, hRun0⟩ := (bind_ok_iff ..).mp hRun
      have hs0 : s0 = s := by
        unfold PercolatorVault.requireNonDup rawLoadU8 at hND
        obtain ⟨_, _, hL, hR⟩ := (bind_ok_iff ..).mp hND
        obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hL
        unfold SolanaM.require at hR
        split at hR
        · exact (SvmStep.ok.inj hR).2.symm
        · cases hR
      subst hs0
      obtain ⟨_, s1, hWM, hRun1⟩ := (bind_ok_iff ..).mp hRun0
      obtain ⟨_, s2, hWI, hRun2⟩ := (bind_ok_iff ..).mp hRun1
      have hMul16 : (i * 16).toNat = i.toNat * 16 := by
        rw [UInt64.toNat_mul, e16, Nat.mod_eq_of_lt (by omega)]
      have hMul56 : (i * 56).toNat = i.toNat * 56 := by
        rw [UInt64.toNat_mul, e56, Nat.mod_eq_of_lt (by omega)]
      have hMAdd : (metas + i * 16).toNat = metas.toNat + i.toNat * 16 := by
        rw [u64_add_toNat_noWrap (by omega), hMul16]
      have hIAdd : (infos + i * 56).toNat = infos.toNat + i.toNat * 56 := by
        rw [u64_add_toNat_noWrap (by omega), hMul56]
      have hBoxM := writeMeta_writeBox (by omega) hWM
      obtain ⟨hBoxI, hLamI, hDLI⟩ := writeAccountInfo_spec (by omega) hWI
      have hA1 := slotHdrAgree_of_writeBox_stack S (by omega) hBoxM hA
      have hDLI' : s2.readU64 (infos + i * 56 + 16) =
          ((txAccSpecs c ms sg)[11 + i.toNat]'(txAccSpecs_length c ms sg ▸ by omega)).dataLen :=
        hDLI.trans (slot_dataLen_of_agree S hA1 (by omega))
      have hA2 := slotHdrAgree_of_writeBox_stack S (by omega) hBoxI hA1
      have hMulEq : i * 56 = UInt64.ofNat (56 * i.toNat) := by
        apply UInt64.toNat_inj.mp
        rw [hMul56]
        change i.toNat * 56 = (56 * i.toNat) % 2 ^ 64
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      have hSuccN : (i + 1).toNat = i.toNat + 1 := by
        rw [u64_add_toNat_noWrap (by omega), e1]
      by_cases hNext : i + 1 < nTrail
      · rw [ite_eq_left hNext] at hRun2
        have hNextN : i.toNat + 1 < nTrail.toNat := by
          have := UInt64.lt_iff_toNat_lt.mp hNext
          omega
        obtain ⟨nxt, s2', hNC, hRec⟩ := (bind_ok_iff ..).mp hRun2
        rw [nextCursor_of_agree S hA2 (by omega)] at hNC
        obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hNC
        have hIdxEq : 11 + (i + 1).toNat = (11 + i.toNat) + 1 := by omega
        rw [← hIdxEq] at hRec
        obtain ⟨hSpR, hTrR, hPrR, hMemR, hRecF⟩ := ih (i + 1) s2 t (by omega) (by omega) hA2 hRec
        refine ⟨hSpR.trans (hBoxI.sp.trans hBoxM.sp),
          hTrR.trans (hBoxI.tr.trans hBoxM.tr),
          hPrR.trans (hBoxI.priv.trans hBoxM.priv),
          fun a haM haI => (hMemR a (by omega) (by omega)).trans
            ((hBoxI.mem a (by omega)).trans (hBoxM.mem a (by omega))),
          fun r hrLo hrHi => ?_⟩
        by_cases hrEq : r = i.toNat
        · subst hrEq
          rw [← hMulEq]
          have hPres : ∀ (off : UInt64), off.toNat ≤ 16 →
              t.readU64 (infos + i * 56 + off) = s2.readU64 (infos + i * 56 + off) := by
            intro off hoff
            apply readU64_of_mem_eq
            intro k hk
            have hK : (UInt64.ofNat k).toNat = k := by
              change k % 2 ^ 64 = k
              exact Nat.mod_eq_of_lt (by omega)
            have hOff : (infos + i * 56 + off).toNat = infos.toNat + i.toNat * 56 + off.toNat := by
              rw [u64_add_toNat_noWrap (a := infos + i * 56) (b := off) (by omega), hIAdd]
            have hAOff : (infos + i * 56 + off + UInt64.ofNat k).toNat =
                infos.toNat + i.toNat * 56 + off.toNat + k := by
              rw [u64_add_toNat_noWrap (a := infos + i * 56 + off) (b := UInt64.ofNat k) (by omega), hOff, hK]
            exact hMemR _ (by omega) (by omega)
          exact ⟨(hPres 8 (by decide)).trans hLamI, (hPres 16 (by decide)).trans hDLI'⟩
        · exact hRecF r (by omega) hrHi
      · rw [ite_eq_right hNext] at hRun2
        obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hRun2
        refine ⟨hBoxI.sp.trans hBoxM.sp, hBoxI.tr.trans hBoxM.tr, hBoxI.priv.trans hBoxM.priv,
          fun a haM haI => (hBoxI.mem a (by omega)).trans (hBoxM.mem a (by omega)),
          fun r hrLo hrHi => ?_⟩
        have hEqR : r = i.toNat := by
          have : ¬ (i.toNat + 1 < nTrail.toNat) := fun h => hNext (UInt64.lt_iff_toNat_lt.mpr (by omega))
          omega
        subst hEqR
        rw [← hMulEq]
        exact ⟨hLamI, hDLI'⟩
    · rw [ite_eq_right hiLt] at hRun
      obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hRun
      have hGe : nTrail.toNat ≤ i.toNat := Nat.le_of_not_lt (fun h => hiLt (UInt64.lt_iff_toNat_lt.mpr h))
      exact ⟨rfl, rfl, rfl, fun _ _ _ => rfl, fun r hrLo hrHi => by omega⟩

private theorem decodeCpiInfos_mem_getElem (mem : UInt64 → UInt8) :
    ∀ (n : Nat) (base : UInt64) {info : CpiAccountInfo},
      info ∈ decodeCpiInfos mem base n →
      ∃ k : Nat, k < n ∧
        info.lamportsPtr = memReadU64 mem (base + UInt64.ofNat (56 * k) + 8) ∧
        info.dataLen = memReadU64 mem (base + UInt64.ofNat (56 * k) + 16)
  | 0, _, _, h => by cases h
  | n + 1, base, info, h => by
    unfold decodeCpiInfos at h
    rcases List.mem_cons.mp h with rfl | hTl
    · exact ⟨0, Nat.zero_lt_succ _, by simp, by simp⟩
    · obtain ⟨k, hk, hL, hD⟩ := decodeCpiInfos_mem_getElem mem n (base + 56) hTl
      refine ⟨k + 1, Nat.succ_lt_succ hk, ?_, ?_⟩
      · rw [hL]
        congr 2
        rw [u64_add_assoc]
        congr 1
        change (56 : UInt64) + UInt64.ofNat (56 * k) = UInt64.ofNat (56 * (k + 1))
        rw [show 56 * (k + 1) = 56 + 56 * k by omega, UInt64.ofNat_add]
        rfl
      · rw [hD]
        congr 2
        rw [u64_add_assoc]
        congr 1
        change (56 : UInt64) + UInt64.ofNat (56 * k) = UInt64.ofNat (56 * (k + 1))
        rw [show 56 * (k + 1) = 56 + 56 * k by omega, UInt64.ofNat_add]
        rfl

private theorem writeAccountInfo_step {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {base o : UInt64} {j : Nat} {s t : SvmState}
    (hj : 1 ≤ j ∧ j < ms.length) (hBase : base.toNat + o.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (hHdr : SlotHdrAgree S s)
    (hRun : writeAccountInfo (base + o) (S.slots.slotPtr j) s = .ok () t) :
    WriteBox (base.toNat + o.toNat) (base.toNat + o.toNat + 56) s t ∧
    SlotHdrAgree S t ∧
    t.readU64 (base + o + 8) = S.slots.slotPtr j + ABI.accLamportsOffset ∧
    t.readU64 (base + o + 16) =
      ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj.2)).dataLen := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAccLt : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  have hBO : (base + o).toNat = base.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  obtain ⟨hBox, hL, hD⟩ := writeAccountInfo_spec (by omega) hRun
  have hBox' : WriteBox (base.toNat + o.toNat) (base.toNat + o.toNat + 56) s t :=
    hBox.widen (by omega) (by omega)
  exact ⟨hBox', slotHdrAgree_of_writeBox_stack S (by omega) hBox' hHdr, hL,
    hD.trans (slot_dataLen_of_agree S hHdr hj.2)⟩

private theorem writeMeta_step {base o : UInt64} {acc : AccountView} {w sg : UInt8}
    {s t : SvmState} (hFit : base.toNat + o.toNat + 16 < 2 ^ 64)
    (hRun : writeMeta (base + o) acc w sg s = .ok () t) :
    WriteBox (base.toNat + o.toNat) (base.toNat + o.toNat + 16) s t := by
  have hBO : (base + o).toNat = base.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  exact (writeMeta_writeBox (by omega) hRun).widen (by omega) (by omega)

private theorem cpiVaultTransfer7_invoke_tail {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {pIdx : Nat} (hpIdx : pIdx < ms.length) (hPos : 0 < ms.length)
    {buf vkp nTrail amount : UInt64} {op bump usePda : UInt8}
    {s sAmt sTr t : SvmState}
    (hBufBd : 1208 ≤ buf.toNat ∧ buf.toNat + 1208 ≤ STACK_MEM_HI.toNat)
    (hNTLe : nTrail.toNat ≤ 8)
    (hTr : s.cpiTrace = [])
    (hPriv : s.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hKeyP : ∀ k : Nat, k < 32 →
      s.mem (AccountView.keyPtr (S.slots.slotPtr pIdx) + UInt64.ofNat k) =
        S.slots.sPre.mem (AccountView.keyPtr (S.slots.slotPtr pIdx) + UInt64.ofNat k))
    (hOpAmt : sAmt.readU8 (buf + 1120) = op ∧ sAmt.readU64 (buf + 1120 + 1) = amount)
    (bData : WriteBox (buf.toNat + 1120) (buf.toNat + 1129) { s with stackSp := buf } sAmt)
    (bPreTr : WriteBox (buf.toNat + 40) (buf.toNat + 1120) sAmt sTr)
    (hTrBox2 : ∀ r : Nat, r < (7 + nTrail).toNat →
      ∃ (j : Nat) (hj : 1 ≤ j ∧ j < ms.length),
        sTr.readU64 (buf + 280 + UInt64.ofNat (56 * r) + 8) = S.slots.slotPtr j + ABI.accLamportsOffset ∧
        sTr.readU64 (buf + 280 + UInt64.ofNat (56 * r) + 16) =
          ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj.2)).dataLen)
    (hRun : (do
        writeInstruction buf (AccountView.keyPtr (S.slots.slotPtr pIdx)) (buf + 40) (7 + nTrail)
          (buf + 1120) 9
        let rc ← if usePda != 0 then do
            let signersArr ← writePvPdaSeeds (buf + 1136) vkp bump
            sysInvokeSignedC buf (buf + 280) (7 + nTrail) signersArr 1
          else
            sysInvokeSignedC buf (buf + 280) (7 + nTrail) 0 0
        SolanaM.require (rc == 0) rc) sTr = .ok () t) :
    (∃ inv, t.cpiTrace = [inv] ∧
      readPubkey t inv.progKeyPtr = (ms[pIdx]'hpIdx).key ∧
      inv.dataLen = 9 ∧
      t.readU8 inv.dataPtr = op ∧
      t.readU64 (inv.dataPtr + 1) = amount) ∧
    (∀ a : UInt64,
      (S.slots.slotPtr 0).toNat ≤ a.toNat →
      a.toNat < (S.slots.slotPtr 0).toNat +
        ((txAccSpecs c ms sg)[0]'(txAccSpecs_length c ms sg ▸ hPos)).stride.toNat →
      t.mem a = s.mem a) := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAccLt : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  have e1 : (1 : UInt64).toNat = 1 := rfl
  have e7 : (7 : UInt64).toNat = 7 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e16 : (16 : UInt64).toNat = 16 := rfl
  have e24 : (24 : UInt64).toNat = 24 := rfl
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have e40 : (40 : UInt64).toNat = 40 := rfl
  have e280 : (280 : UInt64).toNat = 280 := rfl
  have e1120 : (1120 : UInt64).toNat = 1120 := rfl
  have e1136 : (1136 : UInt64).toNat = 1136 := rfl
  have h280 : (buf + 280).toNat = buf.toNat + 280 := u64_add_toNat_noWrap (by omega)
  have h1120 : (buf + 1120).toNat = buf.toNat + 1120 := u64_add_toNat_noWrap (by omega)
  have h1136 : (buf + 1136).toNat = buf.toNat + 1136 := u64_add_toNat_noWrap (by omega)
  have hSum : (7 + nTrail).toNat = 7 + nTrail.toNat := by
    rw [u64_add_toNat_noWrap (by omega), e7]
  obtain ⟨_, sIx, hIx, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨bIx, rIxProg, rIxData, rIxLen⟩ := writeInstruction_spec (by omega) hIx
  have bMid : WriteBox buf.toNat (buf.toNat + 1120) sAmt sIx :=
    (bPreTr.widen (by omega) (by omega)).trans (bIx.widen (by omega) (by omega))
  have hPrep : ∃ (sPrep : SvmState) (seedsPtr seedsLen : UInt64),
      WriteBox (buf.toNat + 1136) (buf.toNat + 1208) sIx sPrep ∧
      sysInvokeSignedC buf (buf + 280) (7 + nTrail) seedsPtr seedsLen sPrep = .ok 0 t := by
    by_cases hPda : usePda != 0
    · rw [ite_eq_left hPda] at hRun
      obtain ⟨sArr, sSeeds, hSeeds, hRun⟩ := (bind_ok_iff ..).mp hRun
      obtain ⟨rc, sInv, hSys, hRcReq⟩ := (bind_ok_iff ..).mp hRun
      unfold SolanaM.require at hRcReq
      dsimp only at hRcReq
      split at hRcReq
      · rename_i hEq
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj hRcReq
        rw [beq_iff_eq.mp hEq] at hSys
        exact ⟨sSeeds, sArr, 1, (writePvPdaSeeds_writeBox (by omega) hSeeds).widen (by omega) (by omega), hSys⟩
      · cases hRcReq
    · rw [ite_eq_right hPda] at hRun
      obtain ⟨rc, sInv, hSys, hRcReq⟩ := (bind_ok_iff ..).mp hRun
      unfold SolanaM.require at hRcReq
      dsimp only at hRcReq
      split at hRcReq
      · rename_i hEq
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj hRcReq
        rw [beq_iff_eq.mp hEq] at hSys
        exact ⟨sIx, 0, 0, WriteBox.refl _ _ sIx, hSys⟩
      · cases hRcReq
  obtain ⟨sPrep, seedsPtr, seedsLen, bSeeds, hSys⟩ := hPrep
  let sInv := t
  have bAllPre : WriteBox buf.toNat (buf.toNat + 1208) { s with stackSp := buf } sPrep :=
    (bData.widen (by omega) (by omega)).trans <|
    (bMid.widen (by omega) (by omega)).trans (bSeeds.widen (by omega) (by omega))
  have hPrivPrep : sPrep.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges :=
    bAllPre.priv.trans hPriv
  have hTrPrep : sPrep.cpiTrace = [] := bAllPre.tr.trans hTr
  have hLen15 : (7 + nTrail).toNat ≤ 15 := by omega
  have hIxPres := sysInvoke_preserves_ixData S hBufBd hLen15 hPrivPrep hSys
  have hPrepInfo : ∀ info ∈ decodeCpiInfos sPrep.mem (buf + 280) (7 + nTrail).toNat,
      ∃ (j : Nat) (hj : 1 ≤ j ∧ j < ms.length),
        info.lamportsPtr = S.slots.slotPtr j + ABI.accLamportsOffset ∧
        info.dataLen = ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj.2)).dataLen := by
    intro info hInfo
    obtain ⟨k, hk, hL, hD⟩ := decodeCpiInfos_mem_getElem sPrep.mem (7 + nTrail).toNat (buf + 280) hInfo
    obtain ⟨j, hj, hLTr, hDTr⟩ := hTrBox2 k hk
    have bTrToPrep : WriteBox buf.toNat (buf.toNat + 40) sTr sIx := bIx.widen (by omega) (by omega)
    have hK56 : (UInt64.ofNat (56 * k)).toNat = 56 * k := by
      change (56 * k) % 2 ^ 64 = 56 * k
      exact Nat.mod_eq_of_lt (by omega)
    have hBase : (buf + 280 + UInt64.ofNat (56 * k)).toNat = buf.toNat + 280 + 56 * k := by
      rw [u64_add_toNat_noWrap (by omega), h280, hK56]
    have h8A : (buf + 280 + UInt64.ofNat (56 * k) + 8).toNat = buf.toNat + 280 + 56 * k + 8 := by
      rw [u64_add_toNat_noWrap (a := buf + 280 + UInt64.ofNat (56 * k)) (b := 8) (by omega), hBase, e8]
    have h16A : (buf + 280 + UInt64.ofNat (56 * k) + 16).toNat = buf.toNat + 280 + 56 * k + 16 := by
      rw [u64_add_toNat_noWrap (a := buf + 280 + UInt64.ofNat (56 * k)) (b := 16) (by omega), hBase, e16]
    have hLPrep : sPrep.readU64 (buf + 280 + UInt64.ofNat (56 * k) + 8) =
        sTr.readU64 (buf + 280 + UInt64.ofNat (56 * k) + 8) :=
      (writeBox_readU64_outside bSeeds (by omega) (Or.inl (by omega))).trans
        (writeBox_readU64_outside bTrToPrep (by omega) (Or.inr (by omega)))
    have hDPrep : sPrep.readU64 (buf + 280 + UInt64.ofNat (56 * k) + 16) =
        sTr.readU64 (buf + 280 + UInt64.ofNat (56 * k) + 16) :=
      (writeBox_readU64_outside bSeeds (by omega) (Or.inl (by omega))).trans
        (writeBox_readU64_outside bTrToPrep (by omega) (Or.inr (by omega)))
    rw [memReadU64_eq_readU64] at hL hD
    exact ⟨j, hj, hL.trans (hLPrep.trans hLTr), hD.trans (hDPrep.trans hDTr)⟩
  have hSlotInj : ∀ {j1 j2 : Nat}, j1 < ms.length → j2 < ms.length →
      S.slots.slotPtr j1 + ABI.accLamportsOffset = S.slots.slotPtr j2 + ABI.accLamportsOffset →
      j1 = j2 := by
    intro j1 j2 hj1' hj2' hEq
    exact Classical.byContradiction fun hNe => by
      have hv := S.slots.hB.valid_input pid
      have hD := hv.slots_disjoint (txAccSpecs_length c ms sg ▸ hj1') (txAccSpecs_length c ms sg ▸ hj2') hNe
      have hB1 := slotPtr_bounds S hj1'
      have hB2 := slotPtr_bounds S hj2'
      dsimp only at hB1 hB2
      have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
      have h88 : ABI.accDataOffset.toNat = 88 := rfl
      have hN1 : (S.slots.slotPtr j1 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr j1).toNat + 72 :=
        u64_add_toNat_noWrap (by omega)
      have hN2 : (S.slots.slotPtr j2 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr j2).toNat + 72 :=
        u64_add_toNat_noWrap (by omega)
      have hEqN := congrArg UInt64.toNat hEq
      unfold spansDisjoint at hD
      change (S.slots.slotPtr j1).toNat + _ ≤ (S.slots.slotPtr j2).toNat ∨
        (S.slots.slotPtr j2).toNat + _ ≤ (S.slots.slotPtr j1).toNat at hD
      omega
  have hDataLens : ∀ info ∈ decodeCpiInfos sPrep.mem (buf + 280) (7 + nTrail).toNat,
      ∀ (j : Nat) (hj : j < ms.length),
        info.lamportsPtr = S.slots.slotPtr j + ABI.accLamportsOffset →
        info.dataLen = ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).dataLen := by
    intro info hInfo j hj hLam
    obtain ⟨j', hj', hLam', hD'⟩ := hPrepInfo info hInfo
    have hEqJ : j' = j := hSlotInj hj'.2 hj (hLam'.symm.trans hLam)
    subst hEqJ
    exact hD'
  have hNoSlot0 : ∀ info ∈ decodeCpiInfos sPrep.mem (buf + 280) (7 + nTrail).toNat,
      info.lamportsPtr ≠ S.slots.slotPtr 0 + ABI.accLamportsOffset := by
    intro info hInfo hLam
    obtain ⟨j', hj', hLam', _⟩ := hPrepInfo info hInfo
    have hEqJ : j' = 0 := hSlotInj hj'.2 hPos (hLam'.symm.trans hLam)
    omega
  have hKeyPres := sysInvoke_preserves_keyPtr S hBufBd hLen15 hPrivPrep hDataLens hSys hpIdx
  have hSlot0Pres := sysInvoke_preserves_slot0 S hBufBd hLen15 hPrivPrep hNoSlot0 hSys hPos
  have hCpiTr := (sysInvokeSignedC_cpiTrace_spec buf (buf + 280) (7 + nTrail) seedsPtr seedsLen
    sPrep sInv 0 hSys).1 rfl
  rw [hTrPrep, List.nil_append] at hCpiTr
  let inv := decodeCpiInvocation sPrep.mem buf (buf + 280) (7 + nTrail) seedsPtr seedsLen
    sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges
    sPrep.slot sPrep.epochStartTimestamp sPrep.epoch sPrep.leaderScheduleEpoch
    sPrep.unixTimestamp sPrep.rent sPrep.callerSlotOrigDataLens
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr (S.slots.slotPtr pIdx) := by
    change memReadU64 sPrep.mem buf = _
    rw [memReadU64_eq_readU64, writeBox_readU64_outside bSeeds (by omega) (Or.inl (by omega)), rIxProg]
  have hInvData : inv.dataPtr = buf + 1120 := by
    change memReadU64 sPrep.mem (buf + 24) = _
    have h24 : (buf + 24).toNat = buf.toNat + 24 := u64_add_toNat_noWrap (by omega)
    rw [memReadU64_eq_readU64, writeBox_readU64_outside bSeeds (by omega) (Or.inl (by omega)), rIxData]
  have hInvLen : inv.dataLen = 9 := by
    change memReadU64 sPrep.mem (buf + 32) = _
    have h32 : (buf + 32).toNat = buf.toNat + 32 := u64_add_toNat_noWrap (by omega)
    rw [memReadU64_eq_readU64, writeBox_readU64_outside bSeeds (by omega) (Or.inl (by omega)), rIxLen]
  refine ⟨⟨inv, hCpiTr, ?_, hInvLen, ?_, ?_⟩, fun a haLo haHi => ?_⟩
  · rw [hInvProg]
    have hBndP := slotPtr_bounds S hpIdx
    dsimp only at hBndP
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    have hKeyEq : ∀ k : Nat, k < 32 →
        sInv.mem (AccountView.keyPtr (S.slots.slotPtr pIdx) + UInt64.ofNat k) =
          S.slots.sPre.mem (AccountView.keyPtr (S.slots.slotPtr pIdx) + UInt64.ofNat k) := by
      intro k hk
      have hKeyOff : ABI.accKeyOffset.toNat = 8 := rfl
      have hKP : (AccountView.keyPtr (S.slots.slotPtr pIdx)).toNat = (S.slots.slotPtr pIdx).toNat + 8 := by
        unfold AccountView.keyPtr
        exact u64_add_toNat_noWrap (by omega)
      have hK : (UInt64.ofNat k).toNat = k := by
        change k % 2 ^ 64 = k
        exact Nat.mod_eq_of_lt (by omega)
      have hA : (AccountView.keyPtr (S.slots.slotPtr pIdx) + UInt64.ofNat k).toNat =
          (S.slots.slotPtr pIdx).toNat + 8 + k := by
        rw [u64_add_toNat_noWrap (by omega), hKP, hK]
      exact (hKeyPres _ (by omega) (by omega)).trans
        ((bAllPre.mem _ (by omega)).trans (hKeyP k hk))
    have hReadP : readPubkey sInv (AccountView.keyPtr (S.slots.slotPtr pIdx)) =
        readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr pIdx)) := by
      have hW (base : Nat) (hB : base + 8 ≤ 32) :
          sInv.readU64 (AccountView.keyPtr (S.slots.slotPtr pIdx) + UInt64.ofNat base) =
            S.slots.sPre.readU64 (AccountView.keyPtr (S.slots.slotPtr pIdx) + UInt64.ofNat base) := by
        apply readU64_of_mem_eq
        intro k hk
        have hE := hKeyEq (base + k) (by omega)
        rw [UInt64.ofNat_add, ← u64_add_assoc] at hE
        exact hE
      have hW0 : sInv.readU64 (AccountView.keyPtr (S.slots.slotPtr pIdx)) =
          S.slots.sPre.readU64 (AccountView.keyPtr (S.slots.slotPtr pIdx)) :=
        readU64_of_mem_eq (fun k hk => hKeyEq k (by omega))
      have hW8 : sInv.readU64 (AccountView.keyPtr (S.slots.slotPtr pIdx) + 8) =
          S.slots.sPre.readU64 (AccountView.keyPtr (S.slots.slotPtr pIdx) + 8) := hW 8 (by decide)
      have hW16 : sInv.readU64 (AccountView.keyPtr (S.slots.slotPtr pIdx) + 16) =
          S.slots.sPre.readU64 (AccountView.keyPtr (S.slots.slotPtr pIdx) + 16) := hW 16 (by decide)
      have hW24 : sInv.readU64 (AccountView.keyPtr (S.slots.slotPtr pIdx) + 24) =
          S.slots.sPre.readU64 (AccountView.keyPtr (S.slots.slotPtr pIdx) + 24) := hW 24 (by decide)
      unfold readPubkey
      rw [hW0, hW8, hW16, hW24]
    rw [hReadP]
    exact readPubkey_key_sPreCpi S defaultCpiHandler hpIdx
  · rw [hInvData]
    unfold SvmState.readU8
    rw [hIxPres (buf + 1120) (by omega) (by omega),
      bSeeds.mem (buf + 1120) (by omega),
      bMid.mem (buf + 1120) (by omega)]
    exact hOpAmt.1
  · rw [hInvData]
    have hEqAmt : sInv.readU64 (buf + 1120 + 1) = sAmt.readU64 (buf + 1120 + 1) := by
      apply readU64_of_mem_eq
      intro k hk
      have hK : (UInt64.ofNat k).toNat = k := by
        change k % 2 ^ 64 = k
        exact Nat.mod_eq_of_lt (by omega)
      have h1 : (buf + 1120 + 1).toNat = buf.toNat + 1121 := by
        rw [u64_add_toNat_noWrap (by omega), h1120, e1]
      have hA : (buf + 1120 + 1 + UInt64.ofNat k).toNat = buf.toNat + 1121 + k := by
        rw [u64_add_toNat_noWrap (by omega), h1, hK]
      exact (hIxPres _ (by omega) (by omega)).trans
        ((bSeeds.mem _ (by omega)).trans (bMid.mem _ (by omega)))
    exact hEqAmt.trans hOpAmt.2
  · have hBnd0 := slotPtr_bounds S hPos
    dsimp only at hBnd0
    exact (hSlot0Pres a haLo haHi).trans (bAllPre.mem a (by omega))

/-- Master backward spec for `cpiVaultTransfer7` (reused by Ops 2, 3, and 9). -/
theorem cpiVaultTransfer7_ok_spec {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {pIdx : Nat} (hpIdx : pIdx < ms.length) (hPos : 0 < ms.length)
    {accs7 vkp trailStart nTrail amount : UInt64} {op bump usePda : UInt8}
    {j0 j1 j2 j3 j4 j5 j6 : Nat} {s t : SvmState}
    (hj0 : 1 ≤ j0 ∧ j0 < ms.length) (hj1 : 1 ≤ j1 ∧ j1 < ms.length)
    (hj2 : 1 ≤ j2 ∧ j2 < ms.length) (hj3 : 1 ≤ j3 ∧ j3 < ms.length)
    (hj4 : 1 ≤ j4 ∧ j4 < ms.length) (hj5 : 1 ≤ j5 ∧ j5 < ms.length)
    (hj6 : 1 ≤ j6 ∧ j6 < ms.length)
    (hAcc0 : s.readU64 accs7 = S.slots.slotPtr j0)
    (hAcc1 : s.readU64 (accs7 + 8) = S.slots.slotPtr j1)
    (hAcc2 : s.readU64 (accs7 + 16) = S.slots.slotPtr j2)
    (hAcc3 : s.readU64 (accs7 + 24) = S.slots.slotPtr j3)
    (hAcc4 : s.readU64 (accs7 + 32) = S.slots.slotPtr j4)
    (hAcc5 : s.readU64 (accs7 + 40) = S.slots.slotPtr j5)
    (hAcc6 : s.readU64 (accs7 + 48) = S.slots.slotPtr j6)
    (hTrail : 0 < nTrail.toNat → trailStart = S.slots.slotPtr 11 ∧ 11 + nTrail.toNat ≤ ms.length)
    (hSp : 2416 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTr : s.cpiTrace = [])
    (hPriv : s.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hHdr : SlotHdrAgree S s)
    (hKeyP : ∀ k : Nat, k < 32 →
      s.mem (AccountView.keyPtr (S.slots.slotPtr pIdx) + UInt64.ofNat k) =
        S.slots.sPre.mem (AccountView.keyPtr (S.slots.slotPtr pIdx) + UInt64.ofNat k))
    (hRun : cpiVaultTransfer7 (S.slots.slotPtr pIdx) accs7 op amount vkp bump usePda
      trailStart nTrail s = .ok () t) :
    (∃ inv, t.cpiTrace = [inv] ∧
      readPubkey t inv.progKeyPtr = (ms[pIdx]'hpIdx).key ∧
      inv.dataLen = 9 ∧
      t.readU8 inv.dataPtr = op ∧
      t.readU64 (inv.dataPtr + 1) = amount) ∧
    (∀ a : UInt64,
      (S.slots.slotPtr 0).toNat ≤ a.toNat →
      a.toNat < (S.slots.slotPtr 0).toNat +
        ((txAccSpecs c ms sg)[0]'(txAccSpecs_length c ms sg ▸ hPos)).stride.toNat →
      t.mem a = s.mem a) := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAccLt : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  have e0 : (0 : UInt64).toNat = 0 := rfl
  have e1 : (1 : UInt64).toNat = 1 := rfl
  have e7 : (7 : UInt64).toNat = 7 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e16 : (16 : UInt64).toNat = 16 := rfl
  have e24 : (24 : UInt64).toNat = 24 := rfl
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have e40 : (40 : UInt64).toNat = 40 := rfl
  have e48 : (48 : UInt64).toNat = 48 := rfl
  have e56 : (56 : UInt64).toNat = 56 := rfl
  have e64 : (64 : UInt64).toNat = 64 := rfl
  have e80 : (80 : UInt64).toNat = 80 := rfl
  have e96 : (96 : UInt64).toNat = 96 := rfl
  have e112 : (112 : UInt64).toNat = 112 := rfl
  have e168 : (168 : UInt64).toNat = 168 := rfl
  have e224 : (224 : UInt64).toNat = 224 := rfl
  have e280 : (280 : UInt64).toNat = 280 := rfl
  have e336 : (336 : UInt64).toNat = 336 := rfl
  have e392 : (392 : UInt64).toNat = 392 := rfl
  have e1120 : (1120 : UInt64).toNat = 1120 := rfl
  have e1136 : (1136 : UInt64).toNat = 1136 := rfl
  have e1208 : (1208 : UInt64).toNat = 1208 := rfl
  unfold cpiVaultTransfer7 at hRun
  obtain ⟨hNTReq, hRun⟩ := SvmPeel.bind_require_ok hRun
  have hNTLe : nTrail.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hNTReq)
  repeat' replace hRun := SvmPeel.bind_loadU64_ok hRun
  simp only [u64_add_0, hAcc0, hAcc1, hAcc2, hAcc3, hAcc4, hAcc5, hAcc6] at hRun
  obtain ⟨buf, sAlloc, hAlloc, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hBufEq, hsAlloc⟩ := (stackAlloc_ok_iff ..).mp hAlloc
  subst hsAlloc
  have hBufNat : buf.toNat = s.stackSp.toNat - 1208 := by
    have hAlign : (1208 + 7 &&& (18446744073709551608 : UInt64)) = 1208 := by decide
    rw [hBufEq, hAlign, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e1208]
  have hBufBd : 1208 ≤ buf.toNat ∧ buf.toNat + 1208 ≤ STACK_MEM_HI.toNat := by omega
  have h40 : (buf + 40).toNat = buf.toNat + 40 := u64_add_toNat_noWrap (by omega)
  have h280 : (buf + 280).toNat = buf.toNat + 280 := u64_add_toNat_noWrap (by omega)
  have h1120 : (buf + 1120).toNat = buf.toNat + 1120 := u64_add_toNat_noWrap (by omega)
  have h1136 : (buf + 1136).toNat = buf.toNat + 1136 := u64_add_toNat_noWrap (by omega)
  obtain ⟨_, sOp, hOp, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sAmt, hAmt, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨bOp, rOp⟩ := writeBox_storeU8 (by omega) hOp
  obtain ⟨bAmt, rAmt⟩ := writeBox_storeU64 (by omega) hAmt
  have hOpAmt : sAmt.readU8 (buf + 1120) = op ∧ sAmt.readU64 (buf + 1120 + 1) = amount := by
    refine ⟨?_, rAmt⟩
    have hMem0 : sAmt.mem (buf + 1120) = sOp.mem (buf + 1120) := bAmt.mem (buf + 1120) (by omega)
    unfold SvmState.readU8
    rw [hMem0]
    have hOp0 : sOp.mem (buf + 1120) = op := by simpa [SvmState.readU8, u64_add_0] using rOp
    exact hOp0
  have bData : WriteBox (buf.toNat + 1120) (buf.toNat + 1129) { s with stackSp := buf } sAmt :=
    (bOp.widen (by omega) (by omega)).trans (bAmt.widen (by omega) (by omega))
  have hHdrAmt : SlotHdrAgree S sAmt := slotHdrAgree_of_writeBox_stack S (by omega) bData hHdr
  obtain ⟨_, sM0, hM0, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sM1, hM1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sM2, hM2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sM3, hM3, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sM4, hM4, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sM5, hM5, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sM6, hM6, hRun⟩ := (bind_ok_iff ..).mp hRun
  have bM : WriteBox (buf.toNat + 40) (buf.toNat + 152) sAmt sM6 :=
    ((writeMeta_writeBox (by omega) hM0).widen (by omega) (by omega)).trans <|
    ((writeMeta_step (by omega) hM1).widen (by omega) (by omega)).trans <|
    ((writeMeta_step (by omega) hM2).widen (by omega) (by omega)).trans <|
    ((writeMeta_step (by omega) hM3).widen (by omega) (by omega)).trans <|
    ((writeMeta_step (by omega) hM4).widen (by omega) (by omega)).trans <|
    ((writeMeta_step (by omega) hM5).widen (by omega) (by omega)).trans
      ((writeMeta_step (by omega) hM6).widen (by omega) (by omega))
  have hHdrM : SlotHdrAgree S sM6 := slotHdrAgree_of_writeBox_stack S (by omega) bM hHdrAmt
  obtain ⟨_, sI0, hI0, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sI1, hI1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sI2, hI2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sI3, hI3, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sI4, hI4, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sI5, hI5, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sI6, hI6, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨bI0, hHdrI0, lI0, dI0⟩ :=
    writeAccountInfo_step S hj0 (base := buf + 280) (o := 0) (by omega) hHdrM
      (by
        rw [u64_add_0]
        exact hI0)
  obtain ⟨bI1, hHdrI1, lI1, dI1⟩ := writeAccountInfo_step S hj1 (by omega) hHdrI0 hI1
  obtain ⟨bI2, hHdrI2, lI2, dI2⟩ := writeAccountInfo_step S hj2 (by omega) hHdrI1 hI2
  obtain ⟨bI3, hHdrI3, lI3, dI3⟩ := writeAccountInfo_step S hj3 (by omega) hHdrI2 hI3
  obtain ⟨bI4, hHdrI4, lI4, dI4⟩ := writeAccountInfo_step S hj4 (by omega) hHdrI3 hI4
  obtain ⟨bI5, hHdrI5, lI5, dI5⟩ := writeAccountInfo_step S hj5 (by omega) hHdrI4 hI5
  obtain ⟨bI6, hHdrI6, lI6, dI6⟩ := writeAccountInfo_step S hj6 (by omega) hHdrI5 hI6
  have bT5 : WriteBox (buf.toNat + 616) (buf.toNat + 672) sI5 sI6 := bI6.widen (by omega) (by omega)
  have bT4 : WriteBox (buf.toNat + 560) (buf.toNat + 672) sI4 sI6 :=
    (bI5.widen (by omega) (by omega)).trans (bT5.widen (by omega) (by omega))
  have bT3 : WriteBox (buf.toNat + 504) (buf.toNat + 672) sI3 sI6 :=
    (bI4.widen (by omega) (by omega)).trans (bT4.widen (by omega) (by omega))
  have bT2 : WriteBox (buf.toNat + 448) (buf.toNat + 672) sI2 sI6 :=
    (bI3.widen (by omega) (by omega)).trans (bT3.widen (by omega) (by omega))
  have bT1 : WriteBox (buf.toNat + 392) (buf.toNat + 672) sI1 sI6 :=
    (bI2.widen (by omega) (by omega)).trans (bT2.widen (by omega) (by omega))
  have bT0 : WriteBox (buf.toNat + 336) (buf.toNat + 672) sI0 sI6 :=
    (bI1.widen (by omega) (by omega)).trans (bT1.widen (by omega) (by omega))
  have bIAll : WriteBox (buf.toNat + 280) (buf.toNat + 672) sM6 sI6 :=
    (bI0.widen (by omega) (by omega)).trans (bT0.widen (by omega) (by omega))
  have hI7Facts : ∀ r : Nat, r < 7 →
      ∃ (j : Nat) (hj : 1 ≤ j ∧ j < ms.length),
        sI6.readU64 (buf + 280 + UInt64.ofNat (56 * r) + 8) = S.slots.slotPtr j + ABI.accLamportsOffset ∧
        sI6.readU64 (buf + 280 + UInt64.ofNat (56 * r) + 16) =
          ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj.2)).dataLen := by
    intro r hr
    have hAfter (stA stB : SvmState) (loB : Nat) (hB : WriteBox loB (buf.toNat + 672) stA stB)
        (o : UInt64) (ho : buf.toNat + 280 + o.toNat + 56 ≤ loB ∧ o.toNat ≤ 336) :
        stB.readU64 (buf + 280 + o + 8) = stA.readU64 (buf + 280 + o + 8) ∧
        stB.readU64 (buf + 280 + o + 16) = stA.readU64 (buf + 280 + o + 16) := by
      have hO : (buf + 280 + o).toNat = buf.toNat + 280 + o.toNat := by
        rw [u64_add_toNat_noWrap (a := buf + 280) (b := o) (by omega), h280]
      have h8 := u64_add_toNat_noWrap (a := buf + 280 + o) (b := 8) (by omega)
      have h16 := u64_add_toNat_noWrap (a := buf + 280 + o) (b := 16) (by omega)
      exact ⟨writeBox_readU64_outside hB (by omega) (Or.inl (by omega)),
        writeBox_readU64_outside hB (by omega) (Or.inl (by omega))⟩
    match r with
    | 0 =>
      have hP := hAfter sI0 sI6 (buf.toNat + 336) bT0 0 (by omega)
      exact ⟨j0, hj0, hP.1.trans lI0, hP.2.trans dI0⟩
    | 1 =>
      have hP := hAfter sI1 sI6 (buf.toNat + 392) bT1 56 (by omega)
      exact ⟨j1, hj1, hP.1.trans lI1, hP.2.trans dI1⟩
    | 2 =>
      have hP := hAfter sI2 sI6 (buf.toNat + 448) bT2 112 (by omega)
      exact ⟨j2, hj2, hP.1.trans lI2, hP.2.trans dI2⟩
    | 3 =>
      have hP := hAfter sI3 sI6 (buf.toNat + 504) bT3 168 (by omega)
      exact ⟨j3, hj3, hP.1.trans lI3, hP.2.trans dI3⟩
    | 4 =>
      have hP := hAfter sI4 sI6 (buf.toNat + 560) bT4 224 (by omega)
      exact ⟨j4, hj4, hP.1.trans lI4, hP.2.trans dI4⟩
    | 5 =>
      have hP := hAfter sI5 sI6 (buf.toNat + 616) bT5 280 (by omega)
      exact ⟨j5, hj5, hP.1.trans lI5, hP.2.trans dI5⟩
    | 6 =>
      exact ⟨j6, hj6, lI6, dI6⟩
  have hAfterTrail : ∃ sTr,
      WriteBox (buf.toNat + 152) (buf.toNat + 1120) sI6 sTr ∧
      (∀ r : Nat, r < (7 + nTrail).toNat →
        ∃ (j : Nat) (hj : 1 ≤ j ∧ j < ms.length),
          sTr.readU64 (buf + 280 + UInt64.ofNat (56 * r) + 8) = S.slots.slotPtr j + ABI.accLamportsOffset ∧
          sTr.readU64 (buf + 280 + UInt64.ofNat (56 * r) + 16) =
            ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj.2)).dataLen) ∧
      (do
        writeInstruction buf (AccountView.keyPtr (S.slots.slotPtr pIdx)) (buf + 40) (7 + nTrail)
          (buf + 1120) 9
        let rc ← if usePda != 0 then do
            let signersArr ← writePvPdaSeeds (buf + 1136) vkp bump
            sysInvokeSignedC buf (buf + 280) (7 + nTrail) signersArr 1
          else
            sysInvokeSignedC buf (buf + 280) (7 + nTrail) 0 0
        SolanaM.require (rc == 0) rc) sTr = .ok () t := by
    have hSum : (7 + nTrail).toNat = 7 + nTrail.toNat := by
      rw [u64_add_toNat_noWrap (by omega), e7]
    by_cases hPosNT : nTrail > 0
    · rw [ite_eq_left hPosNT] at hRun
      obtain ⟨_, sTr, hTrStep, hRest⟩ := (bind_ok_iff ..).mp hRun
      have hPosNTN : 0 < nTrail.toNat := UInt64.lt_iff_toNat_lt.mp hPosNT
      obtain ⟨hTS, hLenNT⟩ := hTrail hPosNTN
      subst hTS
      have hM112 : (buf + 40 + 112).toNat = buf.toNat + 152 := by
        rw [u64_add_toNat_noWrap (by omega), h40, e112]
      have hI392 : (buf + 280 + 392).toNat = buf.toNat + 672 := by
        rw [u64_add_toNat_noWrap (by omega), h280, e392]
      obtain ⟨hSpA, hTrA, hPrA, hMemA, hFA⟩ := appendTrail_spec S hNTLe (by omega) (by omega) hLenNT
        0 sI6 sTr (Nat.zero_le _) hHdrI6 hTrStep
      refine ⟨sTr, ⟨hSpA, hTrA, hPrA, fun a ha => hMemA a (by omega) (by omega)⟩, fun r hr => ?_, hRest⟩
      by_cases hr7 : r < 7
      · obtain ⟨j, hj, hL, hD⟩ := hI7Facts r hr7
        have hPres : ∀ off : UInt64, off.toNat ≤ 16 →
            sTr.readU64 (buf + 280 + UInt64.ofNat (56 * r) + off) =
              sI6.readU64 (buf + 280 + UInt64.ofNat (56 * r) + off) := by
          intro off hoff
          apply readU64_of_mem_eq
          intro k hk
          have hK : (UInt64.ofNat k).toNat = k := by
            change k % 2 ^ 64 = k
            exact Nat.mod_eq_of_lt (by omega)
          have h56r : (UInt64.ofNat (56 * r)).toNat = 56 * r := by
            change (56 * r) % 2 ^ 64 = 56 * r
            exact Nat.mod_eq_of_lt (by omega)
          have h1 : (buf + 280 + UInt64.ofNat (56 * r)).toNat = buf.toNat + 280 + 56 * r := by
            rw [u64_add_toNat_noWrap (by omega), h280, h56r]
          have h2 : (buf + 280 + UInt64.ofNat (56 * r) + off).toNat =
              buf.toNat + 280 + 56 * r + off.toNat := by
            rw [u64_add_toNat_noWrap (by omega), h1]
          have h3 : (buf + 280 + UInt64.ofNat (56 * r) + off + UInt64.ofNat k).toNat =
              buf.toNat + 280 + 56 * r + off.toNat + k := by
            rw [u64_add_toNat_noWrap (by omega), h2, hK]
          exact hMemA _ (by omega) (by omega)
        exact ⟨j, hj, (hPres 8 (by decide)).trans hL, (hPres 16 (by decide)).trans hD⟩
      · have hFA' := hFA (r - 7) (Nat.zero_le _) (by omega)
        have hPtrEq : buf + 280 + 392 + UInt64.ofNat (56 * (r - 7)) =
            buf + 280 + UInt64.ofNat (56 * r) := by
          apply UInt64.toNat_inj.mp
          have hA : (UInt64.ofNat (56 * (r - 7))).toNat = 56 * (r - 7) := by
            change (56 * (r - 7)) % 2 ^ 64 = 56 * (r - 7)
            exact Nat.mod_eq_of_lt (by omega)
          have hB : (UInt64.ofNat (56 * r)).toNat = 56 * r := by
            change (56 * r) % 2 ^ 64 = 56 * r
            exact Nat.mod_eq_of_lt (by omega)
          rw [u64_add_toNat_noWrap (a := buf + 280 + 392) (b := UInt64.ofNat (56 * (r - 7))) (by omega),
            u64_add_toNat_noWrap (a := buf + 280) (b := UInt64.ofNat (56 * r)) (by omega),
            hI392, h280, hA, hB]
          omega
        rw [hPtrEq] at hFA'
        exact ⟨11 + (r - 7), ⟨by omega, by omega⟩, hFA'.1, hFA'.2⟩
    · rw [ite_eq_right hPosNT] at hRun
      have hNT0 : nTrail.toNat = 0 := by
        have : ¬ (0 < nTrail.toNat) := fun h => hPosNT (UInt64.lt_iff_toNat_lt.mpr h)
        omega
      exact ⟨sI6, WriteBox.refl _ _ sI6, fun r hr => hI7Facts r (by omega), hRun⟩
  obtain ⟨sTr, hTrBox1, hTrBox2, hRun⟩ := hAfterTrail
  have bPreTr : WriteBox (buf.toNat + 40) (buf.toNat + 1120) sAmt sTr :=
    (bM.widen (by omega) (by omega)).trans <|
    (bIAll.widen (by omega) (by omega)).trans (hTrBox1.widen (by omega) (by omega))
  exact cpiVaultTransfer7_invoke_tail S hpIdx hPos hBufBd hNTLe hTr hPriv hKeyP hOpAmt
    bData bPreTr hTrBox2 hRun

end Percolator.Vault.Proofs.SpotCpi7

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Vault.Proofs.SpotCpi7.")
