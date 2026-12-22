import Percolator.Vault.Proofs.VaultSpotFrames
import Percolator.Verify.PromiseVaultPayFwd

/-!
# Percolator.Vault.Proofs.VaultSpotEquity

Shared pre-state readback, stack-setup, and receipt/vault write-box helpers plus
**Half 1 (`S03.b`) — Op 3 (`WithdrawVault`)** spot-equity payout cap directly over REAL
compiled `Percolator.PercolatorVault.dispatch` under ANY `cpiH : VerifyCpiHandler`.
-/
namespace Percolator.Vault.Proofs.SpotEquity

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.CpiCallerFrame
open Percolator Percolator.PercolatorVault Percolator.Vault.Audit
open Percolator.Vault.Proofs.Cpi Percolator.Vault.Proofs.SpotCpiBase
open Percolator.Vault.Proofs.SpotCpi7 Percolator.Vault.Proofs.SpotFrames
open Percolator.Verify Percolator.Verify.PromiseVaultWithdrawStack Percolator.Verify.PromiseVaultPayFwd
open scoped LeanSVM.Verify.Query

/-! ### 1. Shared Pre-State Readback & `mCtx` / `accs7` Stack-Setup Helpers -/

theorem sPre_lamports_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {j : Nat} (hj : j < ms.length) :
    S.slots.sPre.readU64 (S.slots.slotPtr j + ABI.accLamportsOffset) =
      (c.acctOrEmpty (ms[j]'hj).key).lamports := by
  have h := (TxBuilderAuto.slotHeader S.slots (S.nonDup ⟨j, hj⟩)).lamports
  unfold AccountView.lamports rawLoadU64 at h
  exact (SvmStep.ok.inj h).1

theorem readU64_with_cpiH (s : SvmState) (h : VerifyCpiHandler) (p : UInt64) :
    ({ s with cpiHandler := h }).readU64 p = s.readU64 p := rfl

theorem spotEquityOf_eq_sPre {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    {pflIdx : Nat} (hpfl : pflIdx < ms.length)
    (hPflSz : (c.acctOrEmpty (ms[pflIdx]'hpfl).key).data.size = PflOff.size.toNat) :
    ((sPreCpi S cpiH).readU64 (AccountView.dataPtr (S.slots.slotPtr pflIdx) + PflOff.capital)).toNat +
      ((sPreCpi S cpiH).readU64
        (AccountView.dataPtr (S.slots.slotPtr pflIdx) + PflOff.totalLockedMm)).toNat =
      spotEquityOf (c.acctOrEmpty (ms[pflIdx]'hpfl).key).data := by
  have hCap := readData_u64_sPreCpi S cpiH hpfl (off := PflOff.capital.toNat) (by
    rw [hPflSz]
    decide)
  have hLock := readData_u64_sPreCpi S cpiH hpfl (off := PflOff.totalLockedMm.toNat) (by
    rw [hPflSz]
    decide)
  have hC1 : UInt64.ofNat PflOff.capital.toNat = PflOff.capital := rfl
  have hL1 : UInt64.ofNat PflOff.totalLockedMm.toNat = PflOff.totalLockedMm := rfl
  rw [hC1] at hCap
  rw [hL1] at hLock
  rw [hCap, hLock]
  rfl

theorem mCtx_setup_bind {α : Type} {mktStart percKey nMkts : UInt64}
    {cont : Ptr → SolanaM α} {s t : SvmState} {res : α}
    (hSp : 24 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : (do
      let m ← stackAlloc 24
      storeU64 m 0 mktStart
      storeU64 m 8 percKey
      storeU64 m 16 nMkts
      cont m) s = .ok res t) :
    ∃ mCtx sM,
      sM.stackSp.toNat = s.stackSp.toNat - 24 ∧
      sM.cpiTrace = s.cpiTrace ∧
      sM.callerSlotPrivileges = s.callerSlotPrivileges ∧
      sM.readU64 (mCtx + 16) = nMkts ∧
      (∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → sM.mem x = s.mem x) ∧
      cont mCtx sM = .ok res t := by
  have hStackLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have e0 : (0 : UInt64).toNat = 0 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e16 : (16 : UInt64).toNat = 16 := rfl
  have e24 : (24 : UInt64).toNat = 24 := rfl
  obtain ⟨m, s0, hAl, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hMEq, hs0⟩ := (stackAlloc_ok_iff ..).mp hAl
  subst hs0
  obtain ⟨_, s1, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s2, h2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s3, h3, hCont⟩ := (bind_ok_iff ..).mp hRun
  have hMNat : m.toNat = s.stackSp.toNat - 24 := by
    have hAlign : (24 + 7 &&& (18446744073709551608 : UInt64)) = 24 := by decide
    rw [hMEq, hAlign, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e24]
  have b1 : WriteBox m.toNat (m.toNat + 24) { s with stackSp := m } s1 :=
    (writeBox_storeU64 (by omega) h1).1.widen (by omega) (by omega)
  have b2 : WriteBox m.toNat (m.toNat + 24) s1 s2 :=
    (writeBox_storeU64 (by omega) h2).1.widen (by omega) (by omega)
  obtain ⟨b3, r3⟩ := writeBox_storeU64 (by omega) h3
  have bAll : WriteBox m.toNat (m.toNat + 24) { s with stackSp := m } s3 :=
    b1.trans (b2.trans (b3.widen (by omega) (by omega)))
  exact ⟨m, s3, by
    rw [bAll.sp]
    exact hMNat, bAll.tr, bAll.priv, r3,
    fun x hx => bAll.mem x (by omega), hCont⟩

theorem accs7_setup_bind {α : Type} {a0 a1 a2 a3 a4 a5 a6 : UInt64}
    {cont : Ptr → SolanaM α} {s t : SvmState} {res : α}
    (hSp : 56 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : (do
      let p ← stackAlloc 56
      storeU64 p 0 a0
      storeU64 p 8 a1
      storeU64 p 16 a2
      storeU64 p 24 a3
      storeU64 p 32 a4
      storeU64 p 40 a5
      storeU64 p 48 a6
      cont p) s = .ok res t) :
    ∃ accs7 sA,
      sA.stackSp.toNat = s.stackSp.toNat - 56 ∧
      sA.cpiTrace = s.cpiTrace ∧
      sA.callerSlotPrivileges = s.callerSlotPrivileges ∧
      sA.readU64 accs7 = a0 ∧
      sA.readU64 (accs7 + 8) = a1 ∧
      sA.readU64 (accs7 + 16) = a2 ∧
      sA.readU64 (accs7 + 24) = a3 ∧
      sA.readU64 (accs7 + 32) = a4 ∧
      sA.readU64 (accs7 + 40) = a5 ∧
      sA.readU64 (accs7 + 48) = a6 ∧
      (∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → sA.mem x = s.mem x) ∧
      cont accs7 sA = .ok res t := by
  have hStackLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have e0 : (0 : UInt64).toNat = 0 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e16 : (16 : UInt64).toNat = 16 := rfl
  have e24 : (24 : UInt64).toNat = 24 := rfl
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have e40 : (40 : UInt64).toNat = 40 := rfl
  have e48 : (48 : UInt64).toNat = 48 := rfl
  have e56 : (56 : UInt64).toNat = 56 := rfl
  obtain ⟨p, s0, hAl, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hPEq, hs0⟩ := (stackAlloc_ok_iff ..).mp hAl
  subst hs0
  obtain ⟨_, s1, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s2, h2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s3, h3, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s4, h4, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s5, h5, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s6, h6, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s7, h7, hCont⟩ := (bind_ok_iff ..).mp hRun
  have hPNat : p.toNat = s.stackSp.toNat - 56 := by
    have hAlign : (56 + 7 &&& (18446744073709551608 : UInt64)) = 56 := by decide
    rw [hPEq, hAlign, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e56]
  obtain ⟨b1, r1⟩ := writeBox_storeU64 (by omega) h1
  obtain ⟨b2, r2⟩ := writeBox_storeU64 (by omega) h2
  obtain ⟨b3, r3⟩ := writeBox_storeU64 (by omega) h3
  obtain ⟨b4, r4⟩ := writeBox_storeU64 (by omega) h4
  obtain ⟨b5, r5⟩ := writeBox_storeU64 (by omega) h5
  obtain ⟨b6, r6⟩ := writeBox_storeU64 (by omega) h6
  obtain ⟨b7, r7⟩ := writeBox_storeU64 (by omega) h7
  have t6 : WriteBox (p.toNat + 48) (p.toNat + 56) s6 s7 := b7.widen (by omega) (by omega)
  have t5 : WriteBox (p.toNat + 40) (p.toNat + 56) s5 s7 :=
    (b6.widen (by omega) (by omega)).trans (t6.widen (by omega) (by omega))
  have t4 : WriteBox (p.toNat + 32) (p.toNat + 56) s4 s7 :=
    (b5.widen (by omega) (by omega)).trans (t5.widen (by omega) (by omega))
  have t3 : WriteBox (p.toNat + 24) (p.toNat + 56) s3 s7 :=
    (b4.widen (by omega) (by omega)).trans (t4.widen (by omega) (by omega))
  have t2 : WriteBox (p.toNat + 16) (p.toNat + 56) s2 s7 :=
    (b3.widen (by omega) (by omega)).trans (t3.widen (by omega) (by omega))
  have t1 : WriteBox (p.toNat + 8) (p.toNat + 56) s1 s7 :=
    (b2.widen (by omega) (by omega)).trans (t2.widen (by omega) (by omega))
  have t0 : WriteBox p.toNat (p.toNat + 56) { s with stackSp := p } s7 :=
    (b1.widen (by omega) (by omega)).trans (t1.widen (by omega) (by omega))
  have hA (o : UInt64) (ho : o.toNat ≤ 48) : (p + o).toNat = p.toNat + o.toNat :=
    u64_add_toNat_noWrap (by omega)
  refine ⟨p, s7, by
    rw [t0.sp]
    exact hPNat, t0.tr, t0.priv, ?_, ?_, ?_, ?_, ?_, ?_, r7,
    fun x hx => t0.mem x (by omega), hCont⟩
  · rw [writeBox_readU64_outside t1 (by omega) (Or.inl (by omega))]
    simpa [u64_add_0] using r1
  · have := hA 8 (by decide)
    rw [writeBox_readU64_outside t2 (by omega) (Or.inl (by omega)), r2]
  · have := hA 16 (by decide)
    rw [writeBox_readU64_outside t3 (by omega) (Or.inl (by omega)), r3]
  · have := hA 24 (by decide)
    rw [writeBox_readU64_outside t4 (by omega) (Or.inl (by omega)), r4]
  · have := hA 32 (by decide)
    rw [writeBox_readU64_outside t5 (by omega) (Or.inl (by omega)), r5]
  · have := hA 40 (by decide)
    rw [writeBox_readU64_outside t6 (by omega) (Or.inl (by omega)), r6]

theorem pvDepositMktCount_ok_spec {vData : Ptr} {pfl : AccountView} {n nMk : UInt64}
    {s t : SvmState} (hN : 10 ≤ n.toNat)
    (hRun : pvDepositMktCount vData pfl n s = .ok nMk t) :
    t = s ∧ nMk.toNat ≤ n.toNat - 10 := by
  unfold pvDepositMktCount at hRun
  obtain ⟨_, s1, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hs1 : s1 = s := by
    rw [pubkeyEq_run] at h1
    exact (SvmStep.ok.inj h1).2.symm
  rw [hs1] at hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, _, hDL, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hDL
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  split at hRun
  · obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hRun
    have e10 : (10 : UInt64).toNat = 10 := rfl
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e10]
    exact ⟨rfl, Nat.le_refl _⟩
  · obtain ⟨hReq, hP⟩ := SvmPeel.bind_require_ok hRun
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hP
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hReq
    have h13 : 13 ≤ n.toNat := UInt64.le_iff_toNat_le.mp hReq.1
    have e11 : (11 : UInt64).toNat = 11 := rfl
    have hSub : (n - 11).toNat = n.toNat - 11 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    have hSh := Nat.shiftRight_le (n - 11).toNat ((1 : UInt64).toNat % 64)
    rw [UInt64.toNat_shiftRight]
    exact ⟨rfl, by omega⟩

private theorem slot01_disj_hdr {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (h2 : 2 ≤ ms.length) {s t : SvmState}
    (hV0Sz : ((txAccSpecs c ms sg)[0]'(txAccSpecs_length c ms sg ▸ by omega)).dataLen = PvOff.size)
    (hR1Sz : ((txAccSpecs c ms sg)[1]'(txAccSpecs_length c ms sg ▸ by omega)).dataLen = PvRecOff.size)
    (hMem : ∀ a : UInt64,
      ¬ ((S.slots.slotPtr 0).toNat + 88 ≤ a.toNat ∧
        a.toNat < (S.slots.slotPtr 0).toNat + 88 + PvOff.size.toNat) →
      ¬ ((S.slots.slotPtr 1).toNat + 88 ≤ a.toNat ∧
        a.toNat < (S.slots.slotPtr 1).toNat + 88 + PvRecOff.size.toNat) →
      t.mem a = s.mem a)
    {j : Nat} (hj : j < ms.length) {a : UInt64}
    (haLo : (S.slots.slotPtr j).toNat ≤ a.toNat) (haHi : a.toNat < (S.slots.slotPtr j).toNat + 88) :
    t.mem a = s.mem a := by
  have hv := S.slots.hB.valid_input pid
  have hB0 := slotPtr_bounds S (j := 0) (by omega)
  have hB1 := slotPtr_bounds S (j := 1) (by omega)
  have hBJ := slotPtr_bounds S hj
  dsimp only at hB0 hB1 hBJ
  rw [hV0Sz] at hB0
  rw [hR1Sz] at hB1
  have hPvN : PvOff.size.toNat = 304 := rfl
  have hRecN : PvRecOff.size.toNat = 152 := rfl
  have hNot0 : ¬ ((S.slots.slotPtr 0).toNat + 88 ≤ a.toNat ∧
      a.toNat < (S.slots.slotPtr 0).toNat + 88 + PvOff.size.toNat) := by
    by_cases hj0 : j = 0
    · subst hj0
      omega
    · have hD := hv.slots_disjoint (txAccSpecs_length c ms sg ▸ hj)
        (txAccSpecs_length c ms sg ▸ by omega) hj0
      unfold spansDisjoint at hD
      change (S.slots.slotPtr j).toNat + _ ≤ (S.slots.slotPtr 0).toNat ∨
        (S.slots.slotPtr 0).toNat + _ ≤ (S.slots.slotPtr j).toNat at hD
      omega
  have hNot1 : ¬ ((S.slots.slotPtr 1).toNat + 88 ≤ a.toNat ∧
      a.toNat < (S.slots.slotPtr 1).toNat + 88 + PvRecOff.size.toNat) := by
    by_cases hj1 : j = 1
    · subst hj1
      omega
    · have hD := hv.slots_disjoint (txAccSpecs_length c ms sg ▸ hj)
        (txAccSpecs_length c ms sg ▸ by omega) hj1
      unfold spansDisjoint at hD
      change (S.slots.slotPtr j).toNat + _ ≤ (S.slots.slotPtr 1).toNat ∨
        (S.slots.slotPtr 1).toNat + _ ≤ (S.slots.slotPtr j).toNat at hD
      omega
  exact hMem a hNot0 hNot1

private theorem readU64_slot_off_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {s t : SvmState} {j : Nat} (hj : j < ms.length) {off : UInt64} (hoff : off.toNat + 8 ≤ 88)
    (hDisj : ∀ {a : UInt64},
      (S.slots.slotPtr j).toNat ≤ a.toNat → a.toNat < (S.slots.slotPtr j).toNat + 88 →
      t.mem a = s.mem a) :
    t.readU64 (S.slots.slotPtr j + off) = s.readU64 (S.slots.slotPtr j + off) := by
  have hBJ := slotPtr_bounds S hj
  dsimp only at hBJ
  apply readU64_of_mem_eq
  intro k hk
  have hK : (UInt64.ofNat k).toNat = k := by
    change k % 2 ^ 64 = k
    exact Nat.mod_eq_of_lt (by omega)
  have hOff : (S.slots.slotPtr j + off).toNat = (S.slots.slotPtr j).toNat + off.toNat :=
    u64_add_toNat_noWrap (a := S.slots.slotPtr j) (b := off) (by omega)
  have hA : (S.slots.slotPtr j + off + UInt64.ofNat k).toNat =
      (S.slots.slotPtr j).toNat + off.toNat + k := by
    rw [u64_add_toNat_noWrap (a := S.slots.slotPtr j + off) (b := UInt64.ofNat k) (by omega),
      hOff, hK]
  exact hDisj (by omega) (by omega)

/-- Writing ONLY inside `slot 0` data (`[slotPtr 0 + 88, slotPtr 0 + 88 + 304)`) and/or
    `slot 1` data (`[slotPtr 1 + 88, slotPtr 1 + 88 + 152)`) preserves `SlotHdrAgree`,
    every slot's `keyPtr` (`+8..+40`), and `slot 0`'s `lamports` (`+72..+80`) and `dataLen` (`+80..+88`). -/
theorem slot01_data_writes_preserve {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (h2 : 2 ≤ ms.length) {pIdx : Nat} (hpIdx : pIdx < ms.length)
    {s t : SvmState}
    (hV0Sz : ((txAccSpecs c ms sg)[0]'(txAccSpecs_length c ms sg ▸ by omega)).dataLen = PvOff.size)
    (hR1Sz : ((txAccSpecs c ms sg)[1]'(txAccSpecs_length c ms sg ▸ by omega)).dataLen = PvRecOff.size)
    (hMem : ∀ a : UInt64,
      ¬ ((S.slots.slotPtr 0).toNat + 88 ≤ a.toNat ∧
        a.toNat < (S.slots.slotPtr 0).toNat + 88 + PvOff.size.toNat) →
      ¬ ((S.slots.slotPtr 1).toNat + 88 ≤ a.toNat ∧
        a.toNat < (S.slots.slotPtr 1).toNat + 88 + PvRecOff.size.toNat) →
      t.mem a = s.mem a) :
    (∀ (j : Nat) (_hj : j < ms.length),
      t.mem (S.slots.slotPtr j) = s.mem (S.slots.slotPtr j) ∧
      ∀ k : Nat, k < 8 →
        t.mem (S.slots.slotPtr j + ABI.accDataLenOffset + UInt64.ofNat k) =
          s.mem (S.slots.slotPtr j + ABI.accDataLenOffset + UInt64.ofNat k)) ∧
    (∀ k : Nat, k < 32 →
      t.mem (AccountView.keyPtr (S.slots.slotPtr pIdx) + UInt64.ofNat k) =
        s.mem (AccountView.keyPtr (S.slots.slotPtr pIdx) + UInt64.ofNat k)) ∧
    t.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) =
      s.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) ∧
    t.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) =
      s.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) := by
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hDisj01 := @slot01_disj_hdr c ms sg ix pid S h2 s t hV0Sz hR1Sz hMem
  refine ⟨fun j hj => ?_, fun k hk => ?_,
    readU64_slot_off_eq S (j := 0) (by omega) (by omega) (fun haLo haHi => hDisj01 (by omega) haLo haHi),
    readU64_slot_off_eq S (j := 0) (by omega) (by omega) (fun haLo haHi => hDisj01 (by omega) haLo haHi)⟩
  · have hBJ := slotPtr_bounds S hj
    dsimp only at hBJ
    refine ⟨hDisj01 hj (Nat.le_refl _) (by omega), fun k hk => ?_⟩
    have hK : (UInt64.ofNat k).toNat = k := by
      change k % 2 ^ 64 = k
      exact Nat.mod_eq_of_lt (by omega)
    have hA80 : (S.slots.slotPtr j + ABI.accDataLenOffset).toNat = (S.slots.slotPtr j).toNat + 80 :=
      u64_add_toNat_noWrap (a := S.slots.slotPtr j) (b := ABI.accDataLenOffset) (by omega)
    have hA : (S.slots.slotPtr j + ABI.accDataLenOffset + UInt64.ofNat k).toNat =
        (S.slots.slotPtr j).toNat + 80 + k := by
      rw [u64_add_toNat_noWrap (a := S.slots.slotPtr j + ABI.accDataLenOffset)
        (b := UInt64.ofNat k) (by omega), hA80, hK]
    exact hDisj01 hj (by omega) (by omega)
  · have hBP := slotPtr_bounds S hpIdx
    dsimp only at hBP
    have hK : (UInt64.ofNat k).toNat = k := by
      change k % 2 ^ 64 = k
      exact Nat.mod_eq_of_lt (by omega)
    have hKP : (AccountView.keyPtr (S.slots.slotPtr pIdx)).toNat = (S.slots.slotPtr pIdx).toNat + 8 := by
      unfold AccountView.keyPtr
      exact u64_add_toNat_noWrap (by
        change _ + 8 < _
        omega)
    have hA : (AccountView.keyPtr (S.slots.slotPtr pIdx) + UInt64.ofNat k).toNat =
        (S.slots.slotPtr pIdx).toNat + 8 + k := by
      rw [u64_add_toNat_noWrap (a := AccountView.keyPtr (S.slots.slotPtr pIdx))
        (b := UInt64.ofNat k) (by omega), hKP, hK]
    exact hDisj01 hpIdx (by omega) (by omega)

theorem slot_dataLen_eq_of_size {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {j : Nat} (hj : j < ms.length) {sz : UInt64}
    (hSz : UInt64.ofNat (c.acctOrEmpty (ms[j]'hj).key).data.size = sz) :
    ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).dataLen = sz := by
  have hv := S.slots.hB.valid_input pid
  have hV := hv.slotsValid j (txAccSpecs_length c ms sg ▸ hj)
  unfold ValidAccSlot at hV
  simp only [slot_isDup_false S hj, Bool.false_eq_true, ↓reduceIte] at hV
  have h2 := dataLen_sPreCpi S defaultCpiHandler hj
  unfold AccountView.dataLen rawLoadU64 at h2
  have h3 : S.slots.sPre.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty (ms[j]'hj).key).data.size := (SvmStep.ok.inj h2).1
  exact hV.2.2.2.2.2.2.2.1.symm.trans (h3.trans hSz)

theorem pvCloseReceipt_preserves_hdr_key_slot0 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (h3 : 3 ≤ ms.length) {pIdx : Nat} (hpIdx : pIdx < ms.length)
    (hR1Sz : ((txAccSpecs c ms sg)[1]'(txAccSpecs_length c ms sg ▸ by omega)).dataLen = PvRecOff.size)
    {s t : SvmState}
    (hRun : pvCloseReceipt (S.slots.slotPtr 1) (S.slots.slotPtr 2) s = .ok () t) :
    t.stackSp = s.stackSp ∧
    t.cpiTrace = s.cpiTrace ∧
    t.callerSlotPrivileges = s.callerSlotPrivileges ∧
    (∀ (j : Nat) (_hj : j < ms.length),
      t.mem (S.slots.slotPtr j) = s.mem (S.slots.slotPtr j) ∧
      ∀ k : Nat, k < 8 →
        t.mem (S.slots.slotPtr j + ABI.accDataLenOffset + UInt64.ofNat k) =
          s.mem (S.slots.slotPtr j + ABI.accDataLenOffset + UInt64.ofNat k)) ∧
    (∀ k : Nat, k < 32 →
      t.mem (AccountView.keyPtr (S.slots.slotPtr pIdx) + UInt64.ofNat k) =
        s.mem (AccountView.keyPtr (S.slots.slotPtr pIdx) + UInt64.ofNat k)) ∧
    (∀ a : UInt64,
      (S.slots.slotPtr 0).toNat ≤ a.toNat →
      a.toNat < (S.slots.slotPtr 0).toNat +
        ((txAccSpecs c ms sg)[0]'(txAccSpecs_length c ms sg ▸ by omega)).stride.toNat →
      t.mem a = s.mem a) := by
  obtain ⟨hSp, hTr, hPr, hMem⟩ := pvCloseReceipt_preserves S h3 hRun
  have hv := S.slots.hB.valid_input pid
  have hB0 := slotPtr_bounds S (j := 0) (by omega)
  have hB1 := slotPtr_bounds S (j := 1) (by omega)
  have hB2 := slotPtr_bounds S (j := 2) (by omega)
  dsimp only at hB0 hB1 hB2
  rw [hR1Sz] at hB1
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hRecN : PvRecOff.size.toNat = 152 := rfl
  have hNot12 : ∀ {j : Nat} (hj : j < ms.length) {a : UInt64},
      (S.slots.slotPtr j).toNat ≤ a.toNat →
      a.toNat < (S.slots.slotPtr j).toNat +
        ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).stride.toNat →
      (j = 1 → a.toNat < (S.slots.slotPtr 1).toNat + 72 ∨
        ((S.slots.slotPtr 1).toNat + 80 ≤ a.toNat ∧ a.toNat < (S.slots.slotPtr 1).toNat + 88)) →
      (j = 2 → a.toNat < (S.slots.slotPtr 2).toNat + 72 ∨ (S.slots.slotPtr 2).toNat + 80 ≤ a.toNat) →
      t.mem a = s.mem a := by
    intro j hj a haLo haHi hJ1 hJ2
    have hBJ := slotPtr_bounds S hj
    dsimp only at hBJ
    have hN1 : ¬ ((S.slots.slotPtr 1).toNat + 72 ≤ a.toNat ∧
        a.toNat < (S.slots.slotPtr 1).toNat + 88 + PvRecOff.size.toNat ∧
        ¬ ((S.slots.slotPtr 1).toNat + 80 ≤ a.toNat ∧ a.toNat < (S.slots.slotPtr 1).toNat + 88)) := by
      by_cases hEq : j = 1
      · have := hJ1 hEq
        omega
      · have hD := hv.slots_disjoint (txAccSpecs_length c ms sg ▸ hj)
          (txAccSpecs_length c ms sg ▸ by omega) hEq
        unfold spansDisjoint at hD
        change (S.slots.slotPtr j).toNat + _ ≤ (S.slots.slotPtr 1).toNat ∨
          (S.slots.slotPtr 1).toNat + _ ≤ (S.slots.slotPtr j).toNat at hD
        omega
    have hN2 : ¬ ((S.slots.slotPtr 2).toNat + 72 ≤ a.toNat ∧ a.toNat < (S.slots.slotPtr 2).toNat + 80) := by
      by_cases hEq : j = 2
      · have := hJ2 hEq
        omega
      · have hD := hv.slots_disjoint (txAccSpecs_length c ms sg ▸ hj)
          (txAccSpecs_length c ms sg ▸ by omega) hEq
        unfold spansDisjoint at hD
        change (S.slots.slotPtr j).toNat + _ ≤ (S.slots.slotPtr 2).toNat ∨
          (S.slots.slotPtr 2).toNat + _ ≤ (S.slots.slotPtr j).toNat at hD
        omega
    exact hMem a hN1 hN2
  refine ⟨hSp, hTr, hPr, fun j hj => ?_, fun k hk => ?_, fun a haLo haHi => ?_⟩
  · have hBJ := slotPtr_bounds S hj
    dsimp only at hBJ
    refine ⟨hNot12 hj (Nat.le_refl _) (by omega) (fun h => by
        subst h
        omega) (fun h => by
        subst h
        omega),
      fun k hk => ?_⟩
    have hK : (UInt64.ofNat k).toNat = k := by
      change k % 2 ^ 64 = k
      exact Nat.mod_eq_of_lt (by omega)
    have hA80 : (S.slots.slotPtr j + ABI.accDataLenOffset).toNat = (S.slots.slotPtr j).toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    have hA : (S.slots.slotPtr j + ABI.accDataLenOffset + UInt64.ofNat k).toNat =
        (S.slots.slotPtr j).toNat + 80 + k := by
      rw [u64_add_toNat_noWrap (by omega), hA80, hK]
    exact hNot12 hj (by omega) (by omega) (fun h => by
        subst h
        omega) (fun h => by
        subst h
        omega)
  · have hBP := slotPtr_bounds S hpIdx
    dsimp only at hBP
    have hK : (UInt64.ofNat k).toNat = k := by
      change k % 2 ^ 64 = k
      exact Nat.mod_eq_of_lt (by omega)
    have hKP : (AccountView.keyPtr (S.slots.slotPtr pIdx)).toNat = (S.slots.slotPtr pIdx).toNat + 8 := by
      unfold AccountView.keyPtr
      exact u64_add_toNat_noWrap (by
        change _ + 8 < _
        omega)
    have hA : (AccountView.keyPtr (S.slots.slotPtr pIdx) + UInt64.ofNat k).toNat =
        (S.slots.slotPtr pIdx).toNat + 8 + k := by
      rw [u64_add_toNat_noWrap (by omega), hKP, hK]
    exact hNot12 hpIdx (by omega) (by omega) (fun h => by
        subst h
        omega) (fun h => by
        subst h
        omega)
  · exact hNot12 (by omega) haLo haHi (fun h => by omega) (fun h => by omega)

/-! ### 2. Op 3 (`WithdrawVault`) Helper Lemmas (`withdrawClock`, `withdrawCompute`, Writes, `withdrawAfter`) -/

private theorem withdrawClock_frame {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    (h11 : 11 ≤ ms.length) {curSlot : UInt64} {sClk : SvmState}
    (hRun : withdrawClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5)
      (S.slots.slotPtr 10) (sPreCpi S cpiH) = .ok curSlot sClk) :
    sClk.cpiTrace = [] ∧
    sClk.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges ∧
    S.slots.sPre.stackSp.toNat ≤ sClk.stackSp.toNat + 104 ∧
    sClk.stackSp.toNat ≤ S.slots.sPre.stackSp.toNat ∧
    (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = S.slots.sPre.mem x) := by
  have hSpEq : (sPreCpi S cpiH).stackSp = STACK_MEM_HI := rfl
  have hSpEq0 : S.slots.sPre.stackSp = STACK_MEM_HI := rfl
  have hStackLo : 256 ≤ STACK_MEM_HI.toNat := by decide
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hCnt : ms.length ≤ MAX_TX_ACCOUNTS := S.count
  have hMaxA : MAX_TX_ACCOUNTS ≤ 256 := by decide
  have hNLen : (UInt64.ofNat ms.length).toNat = ms.length := by
    change ms.length % 2 ^ 64 = ms.length
    exact Nat.mod_eq_of_lt (by omega)
  have e1 : (1 : UInt64).toNat = 1 := rfl
  have hN1 : (UInt64.ofNat ms.length - 1).toNat = ms.length - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hNLen, e1]
  unfold withdrawClock at hRun
  obtain ⟨sl, s1, hClk, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, hTr1, hPr1, hSpLo1, hSpHi1, hMem1⟩ := getClockSlot_frame (by
    rw [hSpEq]
    omega) hClk
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  obtain ⟨nMk, s2, hMk, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hs2, _⟩ := pvDepositMktCount_ok_spec (by omega) hMk
  rw [hs2] at hRun
  have hAfterMkt : ∃ mktStart, (do
      let mCtx ← stackAlloc 24
      storeU64 mCtx 0 mktStart
      storeU64 mCtx 8 (AccountView.keyPtr (S.slots.slotPtr 10))
      storeU64 mCtx 16 nMk
      let loadedCount ← loadU64 mCtx 16
      SolanaM.require
        (s1.readU64 (AccountView.dataPtr (S.slots.slotPtr 5) + PflOff.totalIm) == 0 ||
          decide (loadedCount ≤ MAX_LEGS))
        Err.invalidInstructionData
      let nMkts :=
        if s1.readU64 (AccountView.dataPtr (S.slots.slotPtr 5) + PflOff.totalIm) == 0 then
          UInt64.ofNat ms.length - 11
        else loadedCount
      SolanaM.require (decide (UInt64.ofNat ms.length ≥ 11 + nMkts)) Err.notEnoughAccountKeys
      let _ ← loadFreshPvNav (AccountView.dataPtr (S.slots.slotPtr 0)) (S.slots.slotPtr 5)
        (S.slots.slotPtr 10) mCtx sl
      pvCheckDepositSpotAligned (AccountView.dataPtr (S.slots.slotPtr 0)) (S.slots.slotPtr 5)
        (S.slots.slotPtr 10) mCtx true
      pure sl) s1 = .ok curSlot sClk := by
    split at hRun
    · obtain ⟨mktStart, s3, hMkt, hCont⟩ := (bind_ok_iff ..).mp hRun
      have hs3 : s3 = s1 := PureM.nextCursor _ _ _ _ hMkt
      rw [hs3] at hCont
      exact ⟨mktStart, hCont⟩
    · obtain ⟨mktStart, s3, hMkt, hCont⟩ := (bind_ok_iff ..).mp hRun
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hMkt
      exact ⟨0, hCont⟩
  obtain ⟨mktStart, hRun⟩ := hAfterMkt
  obtain ⟨mCtx, s4, hSp4, hTr4, hPr4, _, hMem4, hRun⟩ :=
    mCtx_setup_bind (by
      rw [hSpEq] at hSpLo1 hSpHi1
      omega) hRun
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨nav, s5, hNav, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hs5 : s5 = s4 := pureM_loadFreshPvNav _ _ _ _ _ _ _ _ _ hNav
  rw [hs5] at hRun
  obtain ⟨_, s6, hAl, hRet⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hTr6, hPr6, hSpLo6, hSpHi6, hMem6⟩ :=
    pvCheckDepositSpotAligned_frame (by
      rw [hSpEq] at hSpLo1 hSpHi1
      omega) hAl
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hRet
  have hTr0 : (sPreCpi S cpiH).cpiTrace = [] := rfl
  refine ⟨hTr6.trans (hTr4.trans (hTr1.trans hTr0)),
    hPr6.trans (hPr4.trans hPr1),
    by
      rw [hSpEq] at hSpLo1
      rw [hSpEq0]
      omega,
    by
      rw [hSpEq] at hSpHi1
      rw [hSpEq0]
      omega,
    fun x hx => (hMem6 x (by
      rw [hSpEq] at hSpHi1
      omega)).trans
      ((hMem4 x (by
        rw [hSpEq] at hSpHi1
        omega)).trans
        (hMem1 x (by
          rw [hSpEq]
          omega)))⟩

private theorem withdrawComputeRun_spec {a : WithdrawRead} {slot : UInt64} {b : WithdrawPlan}
    {s t : SvmState} (hRun : withdrawComputeRun a slot s = .ok b t) :
    t = s ∧
    0 < a.burnSh ∧ a.burnSh ≤ a.curSh ∧ a.curSh ≤ a.totSh ∧
    a.freeCap.toNat + a.lockedMm.toNat < 2 ^ 64 ∧
    b.payout.toNat ≤ a.burnSh.toNat * (a.freeCap.toNat + a.lockedMm.toNat) / a.totSh.toNat ∧
    b.newTotSh = a.totSh - a.burnSh := by
  unfold withdrawComputeRun at hRun
  obtain ⟨_, s1, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, _, hs1⟩ := checkedAdd64_ok_spec h1
  rw [hs1] at hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, s2, h2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, _, hs2⟩ := checkedSub64_ok_spec h2
  rw [hs2] at hRun
  obtain ⟨hBnd, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨cap, s3, h3, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hCapFit, rfl, hs3⟩ := checkedAdd64_ok_spec h3
  rw [hs3] at hRun
  obtain ⟨livePayout, s4, h4, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hTotPos, hLiveEq, hs4⟩ := (Math.mulDiv64_ok_iff ..).mp h4
  rw [hs4] at hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨usedCap, s5, h5, hRet⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, _, hs5⟩ := (Math.mulDiv64_ok_iff ..).mp h5
  rw [hs5] at hRet
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hRet
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd
  have hCapSum : (a.freeCap + a.lockedMm).toNat = a.freeCap.toNat + a.lockedMm.toNat :=
    u64_add_toNat_noWrap hCapFit
  have hPayLe : (if a.delay > 0 then (if livePayout <= usedCap then livePayout else usedCap)
      else livePayout).toNat ≤ livePayout.toNat := by
    split
    · split
      · exact Nat.le_refl _
      · rename_i hNotLe
        have : ¬ (livePayout.toNat ≤ usedCap.toNat) := fun h => hNotLe (UInt64.le_iff_toNat_le.mpr h)
        omega
    · exact Nat.le_refl _
  rw [hCapSum] at hLiveEq
  have hPayBound : (if a.delay > 0 then (if livePayout <= usedCap then livePayout else usedCap)
      else livePayout).toNat ≤ a.burnSh.toNat * (a.freeCap.toNat + a.lockedMm.toNat) / a.totSh.toNat := by
    omega
  refine ⟨rfl, hBnd.1.1.1, hBnd.1.1.2, hBnd.1.2, hCapFit, hPayBound, rfl⟩

private theorem withdrawWrites_emit_box {vPtr rPtr : AccountView} {a : WithdrawRead}
    {slot : UInt64} {b : WithdrawPlan} {cont : SolanaM Unit} {s post : SvmState}
    (hvFit : (AccountView.dataPtr vPtr).toNat + PvOff.size.toNat < 2 ^ 64)
    (hrFit : (AccountView.dataPtr rPtr).toNat + PvRecOff.size.toNat < 2 ^ 64)
    (hRun : (withdrawVaultWrites a slot b).emit (AccountView.dataPtr vPtr)
      ((withdrawReceiptWrites a slot b).emit (AccountView.dataPtr rPtr) cont) s = .ok () post) :
    ∃ sV sR,
      WriteBox (AccountView.dataPtr vPtr).toNat ((AccountView.dataPtr vPtr).toNat + PvOff.size.toNat) s sV ∧
      sV.readU64 (AccountView.dataPtr vPtr + PvOff.totalShares) = b.newTotSh ∧
      WriteBox (AccountView.dataPtr rPtr).toNat ((AccountView.dataPtr rPtr).toNat + PvRecOff.size.toNat) sV sR ∧
      cont sR = .ok () post := by
  have hPvN : PvOff.size.toNat = 304 := rfl
  have hRecN : PvRecOff.size.toNat = 152 := rfl
  unfold withdrawVaultWrites withdrawReceiptWrites LeanSVM.Writes.emit at hRun
  obtain ⟨_, sv1, hv1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sv2, hv2, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hO1 : PvOff.totalPendingShares.toNat + 8 ≤ 304 := by decide
  have hO2 : PvOff.totalShares.toNat + 8 ≤ 304 := by decide
  obtain ⟨bv1, _⟩ := writeBox_storeU64 (by omega) hv1
  obtain ⟨bv2, rv2⟩ := writeBox_storeU64 (by omega) hv2
  have bvAll : WriteBox (AccountView.dataPtr vPtr).toNat ((AccountView.dataPtr vPtr).toNat + PvOff.size.toNat) s sv2 :=
    (bv1.widen (by omega) (by omega)).trans (bv2.widen (by omega) (by omega))
  obtain ⟨_, sr1, hr1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sr2, hr2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sr3, hr3, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sr4, hr4, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sr5, hr5, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sr6, hr6, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sr7, hr7, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sr8, hr8, hCont⟩ := (bind_ok_iff ..).mp hRun
  have ho1 : PvRecOff.cumShareSlots.toNat + 8 ≤ 152 := by decide
  have ho2 : PvRecOff.lastAccrualSlot.toNat + 8 ≤ 152 := by decide
  have ho3 : PvRecOff.shares.toNat + 8 ≤ 152 := by decide
  have ho4 : PvRecOff.minShares.toNat + 8 ≤ 152 := by decide
  have ho5 : PvRecOff.pendingWithdrawShares.toNat + 8 ≤ 152 := by decide
  have ho6 : PvRecOff.withdrawRequestSlot.toNat + 8 ≤ 152 := by decide
  have ho7 : PvRecOff.withdrawUnlockSlot.toNat + 8 ≤ 152 := by decide
  have ho8 : PvRecOff.exitCapPayout.toNat + 8 ≤ 152 := by decide
  have brAll : WriteBox (AccountView.dataPtr rPtr).toNat
      ((AccountView.dataPtr rPtr).toNat + PvRecOff.size.toNat) sv2 sr8 :=
    ((writeBox_storeU64 (by omega) hr1).1.widen (by omega) (by omega)).trans <|
    ((writeBox_storeU64 (by omega) hr2).1.widen (by omega) (by omega)).trans <|
    ((writeBox_storeU64 (by omega) hr3).1.widen (by omega) (by omega)).trans <|
    ((writeBox_storeU64 (by omega) hr4).1.widen (by omega) (by omega)).trans <|
    ((writeBox_storeU64 (by omega) hr5).1.widen (by omega) (by omega)).trans <|
    ((writeBox_storeU64 (by omega) hr6).1.widen (by omega) (by omega)).trans <|
    ((writeBox_storeU64 (by omega) hr7).1.widen (by omega) (by omega)).trans
      ((writeBox_storeU64 (by omega) hr8).1.widen (by omega) (by omega))
  exact ⟨sv2, sr8, bvAll, rv2, brAll, hCont⟩

private theorem withdrawAfter_spec {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (h11 : 11 ≤ ms.length)
    (hR1Sz : ((txAccSpecs c ms sg)[1]'(txAccSpecs_length c ms sg ▸ by omega)).dataLen = PvRecOff.size)
    {a : WithdrawRead} {slot : UInt64} {b : WithdrawPlan} {s post : SvmState}
    (hSp : 2600 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTr : s.cpiTrace = [])
    (hPriv : s.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hHdr : SlotHdrAgree S s)
    (hKey10 : ∀ k : Nat, k < 32 →
      s.mem (AccountView.keyPtr (S.slots.slotPtr 10) + UInt64.ofNat k) =
        S.slots.sPre.mem (AccountView.keyPtr (S.slots.slotPtr 10) + UInt64.ofNat k))
    (hRun : withdrawAfter (UInt64.ofNat ms.length) a slot b
      (Query.cursor S (withdrawVaultIndex h11)) s = .ok () post) :
    WithdrawCpiPayout post (ms[10]'(by omega)).key b.payout ∧
    (∀ x : UInt64,
      (S.slots.slotPtr 0).toNat ≤ x.toNat →
      x.toNat < (S.slots.slotPtr 0).toNat +
        ((txAccSpecs c ms sg)[0]'(txAccSpecs_length c ms sg ▸ by omega)).stride.toNat →
      post.mem x = s.mem x) := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAccLt : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  have hCnt : ms.length ≤ MAX_TX_ACCOUNTS := S.count
  have hMaxA : MAX_TX_ACCOUNTS ≤ 256 := by decide
  have hNLen : (UInt64.ofNat ms.length).toNat = ms.length := by
    change ms.length % 2 ^ 64 = ms.length
    exact Nat.mod_eq_of_lt (by omega)
  have hCurSlot : ∀ i : WithdrawPos,
      (Query.cursor S (withdrawVaultIndex h11)).slot i =
        S.slots.slotPtr (withdrawVaultIndex h11 i).val := fun _ => rfl
  unfold withdrawAfter at hRun
  simp only [hCurSlot, withdrawVaultIndex] at hRun
  have hAfterClose : ∃ s1,
      s1.stackSp = s.stackSp ∧ s1.cpiTrace = [] ∧
      s1.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges ∧
      SlotHdrAgree S s1 ∧
      (∀ k : Nat, k < 32 →
        s1.mem (AccountView.keyPtr (S.slots.slotPtr 10) + UInt64.ofNat k) =
          S.slots.sPre.mem (AccountView.keyPtr (S.slots.slotPtr 10) + UInt64.ofNat k)) ∧
      (∀ x : UInt64,
        (S.slots.slotPtr 0).toNat ≤ x.toNat →
        x.toNat < (S.slots.slotPtr 0).toNat +
          ((txAccSpecs c ms sg)[0]'(txAccSpecs_length c ms sg ▸ by omega)).stride.toNat →
        s1.mem x = s.mem x) ∧
      (if b.payout > 0 then do
          let nBox ← stackAlloc 8
          storeU64 nBox 0
            (if a.preIm == 0 then UInt64.ofNat ms.length - 11
             else (UInt64.ofNat ms.length - 12) >>> 1)
          let nMkts ← loadU64 nBox 0
          SolanaM.require (nMkts <= MAX_LEGS) PErr.invalidParams
          SolanaM.require (UInt64.ofNat ms.length >= 11 + nMkts) Err.notEnoughAccountKeys
          let accs7 ← stackAlloc 56
          storeU64 accs7 0 (S.slots.slotPtr 4)
          storeU64 accs7 8 (S.slots.slotPtr 5)
          storeU64 accs7 16 (S.slots.slotPtr 6)
          storeU64 accs7 24 (S.slots.slotPtr 3)
          storeU64 accs7 32 (S.slots.slotPtr 7)
          storeU64 accs7 40 (S.slots.slotPtr 8)
          storeU64 accs7 48 (S.slots.slotPtr 9)
          if UInt64.ofNat ms.length > 11 && nMkts > 0 then do
            let mktStart ← AccountView.nextCursor (S.slots.slotPtr 10)
            cpiVaultTransfer7 (S.slots.slotPtr 10) accs7 IxOp.withdrawCollateral b.payout
              (AccountView.keyPtr (S.slots.slotPtr 0)) a.bump 1 mktStart nMkts
            pvRequireExitGate (AccountView.dataPtr (S.slots.slotPtr 5)) b.payout
          else do
            cpiVaultTransfer7 (S.slots.slotPtr 10) accs7 IxOp.withdrawCollateral b.payout
              (AccountView.keyPtr (S.slots.slotPtr 0)) a.bump 1 0 0
            pvRequireExitGate (AccountView.dataPtr (S.slots.slotPtr 5)) b.payout
        else
          pvRequireExitGate (AccountView.dataPtr (S.slots.slotPtr 5)) b.payout) s1 = .ok () post := by
    split at hRun
    · obtain ⟨_, s1, hClose, hCont⟩ := (bind_ok_iff ..).mp hRun
      obtain ⟨hSp1, hTr1, hPr1, hDisj1, hK1, hS01⟩ :=
        pvCloseReceipt_preserves_hdr_key_slot0 S (by omega) (pIdx := 10) (by omega) hR1Sz hClose
      exact ⟨s1, hSp1, hTr1.trans hTr, hPr1.trans hPriv,
        slotHdrAgree_of_mem_outside_spans S hHdr hDisj1,
        fun k hk => (hK1 k hk).trans (hKey10 k hk), hS01, hCont⟩
    · exact ⟨s, rfl, hTr, hPriv, hHdr, hKey10, fun _ _ _ => rfl, hRun⟩
  obtain ⟨s1, hSp1, hTr1, hPr1, hHdr1, hK1, hS01, hPayStep⟩ := hAfterClose
  have hSp1N : s1.stackSp.toNat = s.stackSp.toNat := congrArg UInt64.toNat hSp1
  by_cases hPos : b.payout > 0
  · rw [ite_eq_left hPos] at hPayStep
    obtain ⟨nBox, sB0, hAl8, hPayStep⟩ := (bind_ok_iff ..).mp hPayStep
    obtain ⟨hNBoxEq, hsB0⟩ := (stackAlloc_ok_iff ..).mp hAl8
    subst hsB0
    obtain ⟨_, sB1, hSt8, hPayStep⟩ := (bind_ok_iff ..).mp hPayStep
    have e8 : (8 : UInt64).toNat = 8 := rfl
    have e0 : (0 : UInt64).toNat = 0 := rfl
    have hNBoxNat : nBox.toNat = s1.stackSp.toNat - 8 := by
      have hAlign : (8 + 7 &&& (18446744073709551608 : UInt64)) = 8 := by decide
      rw [hNBoxEq, hAlign, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e8]
    obtain ⟨bNBox, _⟩ := writeBox_storeU64 (by omega) hSt8
    have hSpB1 : sB1.stackSp.toNat = s1.stackSp.toNat - 8 := by
      rw [bNBox.sp]
      exact hNBoxNat
    replace hPayStep := SvmPeel.bind_loadU64_ok hPayStep
    obtain ⟨hMkLe, hPayStep⟩ := SvmPeel.bind_require_ok hPayStep
    obtain ⟨hNGe, hPayStep⟩ := SvmPeel.bind_require_ok hPayStep
    obtain ⟨accs7, sA, hSpA, hTrA, hPrA, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hMemA, hCpi⟩ :=
      accs7_setup_bind (by omega) hPayStep
    have hMemB1A : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s1.mem x := fun x hx =>
      (hMemA x (by omega)).trans (bNBox.mem x (by omega))
    have hHdrA : SlotHdrAgree S sA := slotHdrAgree_of_mem_outside_spans S hHdr1 (fun j hj => by
      have hBJ := slotPtr_bounds S hj
      dsimp only at hBJ
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      refine ⟨hMemB1A _ (by omega), fun k hk => ?_⟩
      have hK : (UInt64.ofNat k).toNat = k := by
        change k % 2 ^ 64 = k
        exact Nat.mod_eq_of_lt (by omega)
      have hA80 : (S.slots.slotPtr j + ABI.accDataLenOffset).toNat = (S.slots.slotPtr j).toNat + 80 :=
        u64_add_toNat_noWrap (a := S.slots.slotPtr j) (b := ABI.accDataLenOffset) (by omega)
      have hX : (S.slots.slotPtr j + ABI.accDataLenOffset + UInt64.ofNat k).toNat =
          (S.slots.slotPtr j).toNat + 80 + k := by
        rw [u64_add_toNat_noWrap (a := S.slots.slotPtr j + ABI.accDataLenOffset)
          (b := UInt64.ofNat k) (by omega), hA80, hK]
      exact hMemB1A _ (by omega))
    have hKeyA : ∀ k : Nat, k < 32 →
        sA.mem (AccountView.keyPtr (S.slots.slotPtr 10) + UInt64.ofNat k) =
          S.slots.sPre.mem (AccountView.keyPtr (S.slots.slotPtr 10) + UInt64.ofNat k) := by
      intro k hk
      have hB10 := slotPtr_bounds S (j := 10) (by omega)
      dsimp only at hB10
      have hKP : (AccountView.keyPtr (S.slots.slotPtr 10)).toNat = (S.slots.slotPtr 10).toNat + 8 := by
        unfold AccountView.keyPtr
        exact u64_add_toNat_noWrap (by
        change _ + 8 < _
        omega)
      have hK : (UInt64.ofNat k).toNat = k := by
        change k % 2 ^ 64 = k
        exact Nat.mod_eq_of_lt (by omega)
      have hX : (AccountView.keyPtr (S.slots.slotPtr 10) + UInt64.ofNat k).toNat =
          (S.slots.slotPtr 10).toNat + 8 + k := by
        rw [u64_add_toNat_noWrap (by omega), hKP, hK]
      exact (hMemB1A _ (by omega)).trans (hK1 k hk)
    have hCpiOut : (∃ inv, post.cpiTrace = [inv] ∧
        readPubkey post inv.progKeyPtr = (ms[10]'(by omega)).key ∧
        inv.dataLen = 9 ∧
        post.readU8 inv.dataPtr = IxOp.withdrawCollateral ∧
        post.readU64 (inv.dataPtr + 1) = b.payout) ∧
        (∀ x : UInt64,
          (S.slots.slotPtr 0).toNat ≤ x.toNat →
          x.toNat < (S.slots.slotPtr 0).toNat +
            ((txAccSpecs c ms sg)[0]'(txAccSpecs_length c ms sg ▸ by omega)).stride.toNat →
          post.mem x = sA.mem x) := by
      split at hCpi
      · rename_i hCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        have h11Lt : 11 < ms.length := by
          have := UInt64.lt_iff_toNat_lt.mp hCond.1
          change 11 < (UInt64.ofNat ms.length).toNat at this
          omega
        obtain ⟨mktStart, sNC, hNC, hCallGate⟩ := (bind_ok_iff ..).mp hCpi
        rw [nextCursor_of_agree S hHdrA (by omega)] at hNC
        obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hNC
        obtain ⟨_, s2, hCall, hGate⟩ := (bind_ok_iff ..).mp hCallGate
        have hGateEq : post = s2 := pvRequireExitGate_ok_eq hGate
        subst hGateEq
        have hNGe' : (11 : UInt64) + sB1.readU64 (nBox + 0) ≤ UInt64.ofNat ms.length := by
          simpa using hNGe
        have hMkLe' : (sB1.readU64 (nBox + 0)).toNat ≤ 8 := by
          have h := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hMkLe)
          exact h
        have hLenNT : 11 + (sB1.readU64 (nBox + 0)).toNat ≤ ms.length := by
          have hGeN := UInt64.le_iff_toNat_le.mp hNGe'
          have e11 : (11 : UInt64).toNat = 11 := rfl
          rw [u64_add_toNat_noWrap (by omega), e11, hNLen] at hGeN
          exact hGeN
        exact cpiVaultTransfer7_ok_spec S (pIdx := 10) (by omega) (by omega)
          (j0 := 4) (j1 := 5) (j2 := 6) (j3 := 3) (j4 := 7) (j5 := 8) (j6 := 9)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          hA0 hA1 hA2 hA3 hA4 hA5 hA6 (fun _ => ⟨rfl, hLenNT⟩)
          (by omega) (hTrA.trans (bNBox.tr.trans hTr1))
          (hPrA.trans (bNBox.priv.trans hPr1)) hHdrA hKeyA hCall
      · obtain ⟨_, s2, hCall, hGate⟩ := (bind_ok_iff ..).mp hCpi
        have hGateEq : post = s2 := pvRequireExitGate_ok_eq hGate
        subst hGateEq
        exact cpiVaultTransfer7_ok_spec S (pIdx := 10) (by omega) (by omega)
          (j0 := 4) (j1 := 5) (j2 := 6) (j3 := 3) (j4 := 7) (j5 := 8) (j6 := 9)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          hA0 hA1 hA2 hA3 hA4 hA5 hA6 (fun h => by
            exfalso
            exact Nat.not_lt_zero 0 h)
          (by omega) (hTrA.trans (bNBox.tr.trans hTr1))
          (hPrA.trans (bNBox.priv.trans hPr1)) hHdrA hKeyA hCall
    refine ⟨Or.inr ⟨hPos, hCpiOut.1⟩, fun x hxLo hxHi => ?_⟩
    have hB0 := slotPtr_bounds S (j := 0) (by omega)
    dsimp only at hB0
    exact (hCpiOut.2 x hxLo hxHi).trans ((hMemB1A x (by omega)).trans (hS01 x hxLo hxHi))
  · rw [ite_eq_right hPos] at hPayStep
    have hGateEq : post = s1 := pvRequireExitGate_ok_eq hPayStep
    subst hGateEq
    have hP0 : b.payout = 0 := UInt64.toNat_inj.mp (by
      have : ¬ (0 < b.payout.toNat) := fun h => hPos (UInt64.lt_iff_toNat_lt.mpr h)
      change b.payout.toNat = 0
      omega)
    exact ⟨Or.inl ⟨hP0, hTr1⟩, hS01⟩

/-! ### 3. Master Op 3 (`WithdrawVault`) Spot-Equity Cap Theorem (`S03.b`) -/

private theorem withdrawQuery_sizes {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    (h11 : 11 ≤ ms.length) {a : WithdrawRead} {sQ : SvmState}
    (hQRun : PercolatorVault.withdrawQuery.run (Query.cursor S (withdrawVaultIndex h11))
      (sPreCpi S cpiH) = .ok a sQ) :
    UInt64.ofNat (c.acctOrEmpty (ms[0]'(by omega)).key).data.size = PvOff.size ∧
    UInt64.ofNat (c.acctOrEmpty (ms[1]'(by omega)).key).data.size = PvRecOff.size ∧
    UInt64.ofNat (c.acctOrEmpty (ms[5]'(by omega)).key).data.size = PflOff.size := by
  have hDL : ∀ (j : Nat) (hj : j < ms.length),
      (sPreCpi S cpiH).readU64 (S.slots.slotPtr j + ABI.accDataLenOffset) =
        UInt64.ofNat (c.acctOrEmpty (ms[j]'hj).key).data.size := by
    intro j hj
    have h := dataLen_sPreCpi S cpiH hj
    unfold AccountView.dataLen rawLoadU64 at h
    exact (SvmStep.ok.inj h).1
  unfold PercolatorVault.withdrawQuery at hQRun
  dsimp only [Query.run, Bind.bind, Query.bind, Pure.pure, Query.pure, Query.check,
    Query.specialize, Query.signer, Query.writable, Query.same, Query.size, Query.tag,
    Query.word, Query.byte, Query.arg, PercolatorVault.pvCheckTokenProg,
    Query.cursor, Query.slotCursor, withdrawVaultIndex] at hQRun
  have hPurePeel : ∀ {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
      (hm : PureM m) {s t : SvmState} {r : β},
      (m >>= f) s = .ok r t → ∃ x, m s = .ok x s ∧ f x s = .ok r t := by
    intro α β m f hm s t r h
    obtain ⟨x, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
    have hs1 := hm s x s1 h1
    subst hs1
    exact ⟨x, h1, h2⟩
  have hCheckPv : PureM (checkPvVault (S.slots.slotPtr 0) S.slots.progIdPtr) := by
    unfold checkPvVault
    repeat' with_reducible first | exact PureOp.pureM | apply PureM.bind | intro _
  have hCheckTok : PureM (checkSplTokenProg (S.slots.slotPtr 9)) := by
    unfold checkSplTokenProg
    repeat' with_reducible first | exact PureOp.pureM | apply PureM.bind | intro _
  obtain ⟨_, _, hQRun⟩ := hPurePeel PureOp.pureM hQRun
  obtain ⟨_, hQRun⟩ := SvmPeel.bind_require_ok hQRun
  obtain ⟨_, _, hQRun⟩ := hPurePeel PureOp.pureM hQRun
  obtain ⟨_, hQRun⟩ := SvmPeel.bind_require_ok hQRun
  obtain ⟨_, _, hQRun⟩ := hPurePeel PureOp.pureM hQRun
  obtain ⟨_, hQRun⟩ := SvmPeel.bind_require_ok hQRun
  obtain ⟨_, _, hQRun⟩ := hPurePeel PureOp.pureM hQRun
  obtain ⟨_, hQRun⟩ := SvmPeel.bind_require_ok hQRun
  obtain ⟨_, _, hQRun⟩ := hPurePeel PureOp.pureM hQRun
  obtain ⟨_, hQRun⟩ := SvmPeel.bind_require_ok hQRun
  obtain ⟨_, _, hQRun⟩ := hPurePeel PureOp.pureM hQRun
  obtain ⟨_, hQRun⟩ := SvmPeel.bind_require_ok hQRun
  obtain ⟨_, hPv, hQRun⟩ := hPurePeel hCheckPv hQRun
  obtain ⟨_, _, hQRun⟩ := hPurePeel PureOp.pureM hQRun
  obtain ⟨_, hQRun⟩ := SvmPeel.bind_require_ok hQRun
  obtain ⟨_, _, hQRun⟩ := hPurePeel PureOp.pureM hQRun
  obtain ⟨_, hQRun⟩ := SvmPeel.bind_require_ok hQRun
  obtain ⟨_, _, hQRun⟩ := hPurePeel hCheckTok hQRun
  obtain ⟨_, _, hQRun⟩ := hPurePeel PureOp.pureM hQRun
  obtain ⟨_, hQRun⟩ := SvmPeel.bind_require_ok hQRun
  obtain ⟨rSz, hRecDL, hQRun⟩ := hPurePeel PureOp.pureM hQRun
  obtain ⟨hRSzEq, hQRun⟩ := SvmPeel.bind_require_ok hQRun
  obtain ⟨_, _, hQRun⟩ := hPurePeel PureOp.pureM hQRun
  obtain ⟨_, hQRun⟩ := SvmPeel.bind_require_ok hQRun
  obtain ⟨_, _, hQRun⟩ := hPurePeel PureOp.pureM hQRun
  obtain ⟨_, hQRun⟩ := SvmPeel.bind_require_ok hQRun
  obtain ⟨_, _, hQRun⟩ := hPurePeel PureOp.pureM hQRun
  obtain ⟨_, hQRun⟩ := SvmPeel.bind_require_ok hQRun
  obtain ⟨_, _, hQRun⟩ := hPurePeel PureOp.pureM hQRun
  obtain ⟨_, hQRun⟩ := SvmPeel.bind_require_ok hQRun
  obtain ⟨_, _, hQRun⟩ := hPurePeel PureOp.pureM hQRun
  obtain ⟨_, hQRun⟩ := SvmPeel.bind_require_ok hQRun
  obtain ⟨pSz, hPflDL, hQRun⟩ := hPurePeel PureOp.pureM hQRun
  obtain ⟨hPSzEq, _⟩ := SvmPeel.bind_require_ok hQRun
  have hVSz : UInt64.ofNat (c.acctOrEmpty (ms[0]'(by omega)).key).data.size = PvOff.size := by
    unfold checkPvVault at hPv
    obtain ⟨_, _, hPv⟩ := hPurePeel PureOp.pureM hPv
    obtain ⟨_, hPv⟩ := SvmPeel.bind_require_ok hPv
    obtain ⟨vSz, hVDL, hPv⟩ := hPurePeel PureOp.pureM hPv
    obtain ⟨hVSzEq, _⟩ := SvmPeel.bind_require_ok hPv
    unfold AccountView.dataLen rawLoadU64 at hVDL
    have hv1 := (SvmStep.ok.inj hVDL).1
    rw [← hDL 0 (by omega), hv1]
    exact beq_iff_eq.mp hVSzEq
  have hRSz : UInt64.ofNat (c.acctOrEmpty (ms[1]'(by omega)).key).data.size = PvRecOff.size := by
    unfold AccountView.dataLen rawLoadU64 at hRecDL
    have hr1 := (SvmStep.ok.inj hRecDL).1
    rw [← hDL 1 (by omega), hr1]
    exact beq_iff_eq.mp hRSzEq
  have hPSz : UInt64.ofNat (c.acctOrEmpty (ms[5]'(by omega)).key).data.size = PflOff.size := by
    unfold AccountView.dataLen rawLoadU64 at hPflDL
    have hp1 := (SvmStep.ok.inj hPflDL).1
    rw [← hDL 5 (by omega), hp1]
    exact beq_iff_eq.mp hPSzEq
  exact ⟨hVSz, hRSz, hPSz⟩

private theorem withdraw_slot0_readback {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (h2 : 2 ≤ ms.length) {sClk sV sR post : SvmState} {newTot : UInt64}
    (hVSz : UInt64.ofNat (c.acctOrEmpty (ms[0]'(by omega)).key).data.size = PvOff.size)
    (hV0DL : ((txAccSpecs c ms sg)[0]'(txAccSpecs_length c ms sg ▸ by omega)).dataLen = PvOff.size)
    (hR1DL : ((txAccSpecs c ms sg)[1]'(txAccSpecs_length c ms sg ▸ by omega)).dataLen = PvRecOff.size)
    (hMemClk : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = S.slots.sPre.mem x)
    (hReadTotV : sV.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares) = newTot)
    (bR : WriteBox (AccountView.dataPtr (S.slots.slotPtr 1)).toNat
      ((AccountView.dataPtr (S.slots.slotPtr 1)).toNat + PvRecOff.size.toNat) sV sR)
    (hLam0SR : sR.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) =
      sClk.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset))
    (hDL0SR : sR.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) =
      sClk.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset))
    (hSlot0Post : ∀ x : UInt64,
      (S.slots.slotPtr 0).toNat ≤ x.toNat →
      x.toNat < (S.slots.slotPtr 0).toNat +
        ((txAccSpecs c ms sg)[0]'(txAccSpecs_length c ms sg ▸ by omega)).stride.toNat →
      post.mem x = sR.mem x) :
    post.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) =
      S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) ∧
    post.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size ∧
    post.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares) = newTot := by
  have hv := S.slots.hB.valid_input pid
  have hB0 := slotPtr_bounds S (j := 0) (by omega)
  have hB1 := slotPtr_bounds S (j := 1) (by omega)
  dsimp only at hB0 hB1
  rw [hV0DL] at hB0
  rw [hR1DL] at hB1
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hPvN : PvOff.size.toNat = 304 := rfl
  have hRecN : PvRecOff.size.toNat = 152 := rfl
  have hMaxD : 304 ≤ MAX_ACCOUNT_DATA_LEN.toNat := by decide
  have hTotOff : PvOff.totalShares.toNat + 8 ≤ 304 := by decide
  have hD0 : (AccountView.dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 := by
    unfold AccountView.dataPtr
    exact u64_add_toNat_noWrap (by omega)
  have hD1 : (AccountView.dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 := by
    unfold AccountView.dataPtr
    exact u64_add_toNat_noWrap (by omega)
  have hLamEq : post.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) =
      sR.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) :=
    readU64_slot_off_eq S (j := 0) (by omega) (by omega) (fun haLo haHi => hSlot0Post _ haLo (by omega))
  have hDLEq : post.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) =
      sR.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) :=
    readU64_slot_off_eq S (j := 0) (by omega) (by omega) (fun haLo haHi => hSlot0Post _ haLo (by omega))
  have hLamClk : sClk.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) =
      S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) :=
    readU64_slot_off_eq S (j := 0) (by omega) (by omega) (fun haLo _ => hMemClk _ (by omega))
  have hDLPre : S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size := by
    have h2' := dataLen_sPreCpi S defaultCpiHandler (i := 0) (by omega)
    unfold AccountView.dataLen rawLoadU64 at h2'
    exact (SvmStep.ok.inj h2').1.trans hVSz
  have hDLClk : sClk.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size := by
    rw [← hDLPre]
    exact readU64_slot_off_eq S (j := 0) (by omega) (by omega) (fun haLo _ => hMemClk _ (by omega))
  have hTotEq : post.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares) =
      sV.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares) := by
    apply readU64_of_mem_eq
    intro k hk
    have hK : (UInt64.ofNat k).toNat = k := by
      change k % 2 ^ 64 = k
      exact Nat.mod_eq_of_lt (by omega)
    have hAT : (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares).toNat =
        (S.slots.slotPtr 0).toNat + 88 + PvOff.totalShares.toNat := by
      rw [u64_add_toNat_noWrap (by omega), hD0]
    have hX : (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares + UInt64.ofNat k).toNat =
        (S.slots.slotPtr 0).toNat + 88 + PvOff.totalShares.toNat + k := by
      rw [u64_add_toNat_noWrap (by omega), hAT, hK]
    have hD01 := hv.slots_disjoint (txAccSpecs_length c ms sg ▸ (by omega : 0 < ms.length))
      (txAccSpecs_length c ms sg ▸ (by omega : 1 < ms.length)) (by decide)
    unfold spansDisjoint at hD01
    change (S.slots.slotPtr 0).toNat + _ ≤ (S.slots.slotPtr 1).toNat ∨
      (S.slots.slotPtr 1).toNat + _ ≤ (S.slots.slotPtr 0).toNat at hD01
    exact (hSlot0Post _ (by omega) (by omega)).trans (bR.mem _ (by omega))
  exact ⟨hLamEq.trans (hLam0SR.trans hLamClk), hDLEq.trans (hDL0SR.trans hDLClk),
    hTotEq.trans hReadTotV⟩

private theorem handleWithdrawVault_peel_action {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpiH : VerifyCpiHandler} {post : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (h11 : 11 ≤ ms.length)
    (hRun : handleWithdrawVault ACC_MEM_LO (sPreCpi S cpiH) = .ok () post) :
    (withdrawAction (UInt64.ofNat ms.length)).run
      (withdrawClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5)
        (S.slots.slotPtr 10))
      (Query.cursor S (withdrawVaultIndex h11)) (sPreCpi S cpiH) = .ok () post := by
  unfold handleWithdrawVault at hRun
  rw [CheckedDispatch.bind_ok (parseIxOnly_sPreCpi S cpiH)] at hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 0) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 1) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 2) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 3) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 4) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 5) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 6) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 7) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 8) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 9) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 0) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 1) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 2) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 3) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 4) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 5) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 6) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 7) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 8) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 9) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 10) (by omega))] at hRun
  simp only [Nat.reduceAdd] at hRun
  have hCurEq : ∀ (slotFn : WithdrawPos → AccountView),
      (∀ i, slotFn i = S.slots.slotPtr (withdrawVaultIndex h11 i).val) →
      (⟨slotFn, TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr⟩ : Query.Cursor WithdrawPos) =
        Query.cursor S (withdrawVaultIndex h11) := by
    intro slotFn hS
    unfold Query.cursor Query.slotCursor
    congr 1
    funext i
    exact hS i
  have hRun' := hRun
  have hEq : (withdrawAction (UInt64.ofNat ms.length)).run
      (withdrawClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5)
        (S.slots.slotPtr 10))
      (Query.cursor S (withdrawVaultIndex h11)) (sPreCpi S cpiH) =
      (withdrawAction (UInt64.ofNat ms.length)).run
      (withdrawClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5)
        (S.slots.slotPtr 10))
      ⟨fun i : WithdrawPos => match i with
        | .vault => S.slots.slotPtr 0 | .receipt => S.slots.slotPtr 1
        | .owner => S.slots.slotPtr 2 | .destTok => S.slots.slotPtr 3
        | .dex => S.slots.slotPtr 4 | .vaultPfl => S.slots.slotPtr 5
        | .vaultAuthPda => S.slots.slotPtr 6 | .mint => S.slots.slotPtr 7
        | .dexVault => S.slots.slotPtr 8 | .tokProg => S.slots.slotPtr 9
        | .percProg => S.slots.slotPtr 10,
       TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr⟩ (sPreCpi S cpiH) :=
    congrArg (fun p => (withdrawAction (UInt64.ofNat ms.length)).run
      (withdrawClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5)
        (S.slots.slotPtr 10)) p (sPreCpi S cpiH))
      (hCurEq _ (fun i => by
        cases i
        all_goals rfl)).symm
  exact hEq.trans hRun'

/-- **Op 3 (`WithdrawVault`) Spot-Equity Payout Cap (`S03.b`):**
    Every passing Op 3 run on REAL `Percolator.PercolatorVault.dispatch` under ANY `cpiH`
    emits `WithdrawCpiPayout post percProg.key pay` bounded by `⌊burn · spotEquity / S⌋`
    and commits `v1.totalShares = v0.totalShares - burn` whenever `vault.lamports ≠ 0`. -/
theorem withdrawVault_spotEquityCap {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpiH : VerifyCpiHandler} {post : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hIx : 0 < ix.size) (hTag : byteArrayRead ix 0 = 3)
    (hOk : vaultDispatchWith c pid ms sg ix cpiH = .ok () post) :
    ∃ vault receipt owner destTok dex vaultPfl vaultAuthPda mint dexVault tokProg percProg rest pay,
      ms = vault :: receipt :: owner :: destTok :: dex :: vaultPfl :: vaultAuthPda ::
        mint :: dexVault :: tokProg :: percProg :: rest ∧
      let v0 := readVault (c.acctOrEmpty vault.key).data
      let r0 := readReceipt (c.acctOrEmpty receipt.key).data
      let c' := runVaultWith c pid ms sg ix cpiH
      let v1 := readVault (c'.acctOrEmpty vault.key).data
      let burn := byteArrayReadU64 ix 1
      let spotEquity := spotEquityOf (c.acctOrEmpty vaultPfl.key).data
      WithdrawCpiPayout post percProg.key pay ∧
      0 < burn ∧ burn ≤ r0.shares ∧ r0.shares ≤ v0.totalShares ∧
      spotEquity < 2 ^ 64 ∧
      pay.toNat ≤ burn.toNat * spotEquity / v0.totalShares.toNat ∧
      pay.toNat ≤ spotEquity ∧
      ((c.acctOrEmpty vault.key).lamports ≠ 0 → v1.totalShares = v0.totalShares - burn) := by
  obtain ⟨vault, receipt, owner, destTok, dex, vaultPfl, vaultAuthPda, mint, dexVault, tokProg,
    percProg, rest, hMsEq, h9, _, hWrV, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hBurnPos, hBurnLeR, hRLeV, _, _, _, _⟩ :=
    withdrawVaultSafetyAndExitGate_proved c pid ms sg ix cpiH post S hIx hTag hOk
  subst hMsEq
  let ms' := vault :: receipt :: owner :: destTok :: dex :: vaultPfl :: vaultAuthPda ::
    mint :: dexVault :: tokProg :: percProg :: rest
  have h11 : 11 ≤ ms'.length := by simp [ms']
  have hSpEq : S.slots.sPre.stackSp = STACK_MEM_HI := rfl
  have hStackLo : 3000 ≤ S.slots.sPre.stackSp.toNat := by
    rw [hSpEq]
    decide
  have hStackHi : S.slots.sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hSpEq]
    exact Nat.le_refl _
  have hOp := dispatch_op_eq_cpi S cpiH 3 hIx hTag
  have hRun := handleWithdrawVault_peel_action S h11
    ((TypedCertifiedPercolatorVault.dispatch_eq_of_opcode hOp).symm.trans hOk)
  dsimp only [Query.CpiUpdate2.run, PercolatorVault.withdrawAction] at hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨a, sQ, hQRun, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hsQ, _, _, _, _, _, haEq⟩ := AbstractCompanionSuite.withdrawQuery_run_ok hQRun
  have hSizes := withdrawQuery_sizes S cpiH h11 hQRun
  rw [hsQ] at hRun
  have hVSzNat : (c.acctOrEmpty vault.key).data.size = PvOff.size.toNat := by
    have hMax := S.sizes vault (by simp)
    have hMaxN : MAX_PERMITTED_DATA_LENGTH < 2 ^ 64 := by decide
    have hEqN := congrArg UInt64.toNat hSizes.1
    change (c.acctOrEmpty vault.key).data.size % 2 ^ 64 = PvOff.size.toNat at hEqN
    rw [Nat.mod_eq_of_lt (by omega)] at hEqN
    exact hEqN
  have hPflSzNat : (c.acctOrEmpty vaultPfl.key).data.size = PflOff.size.toNat := by
    have hMax := S.sizes vaultPfl (by simp)
    have hMaxN : MAX_PERMITTED_DATA_LENGTH < 2 ^ 64 := by decide
    have hEqN := congrArg UInt64.toNat hSizes.2.2
    change (c.acctOrEmpty vaultPfl.key).data.size % 2 ^ 64 = PflOff.size.toNat at hEqN
    rw [Nat.mod_eq_of_lt (by omega)] at hEqN
    exact hEqN
  have hV0DL := slot_dataLen_eq_of_size S (j := 0) (by simp) hSizes.1
  have hR1DL := slot_dataLen_eq_of_size S (j := 1) (by simp) hSizes.2.1
  -- Step `withdrawClock`
  obtain ⟨curSlot, sClk, hClk, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hTrClk, hPrClk, hSpLoClk, hSpHiClk, hMemClk⟩ := withdrawClock_frame S cpiH h11 hClk
  -- Step `withdrawComputeRun`
  obtain ⟨b, sCmp, hCmp, hRun⟩ := (bind_ok_iff ..).mp hRun
  change withdrawComputeRun a curSlot sClk = .ok b sCmp at hCmp
  obtain ⟨hsCmp, _, _, _, hCapFitA, hPayCapA, hNewTotEq⟩ := withdrawComputeRun_spec hCmp
  rw [hsCmp] at hRun
  -- Connect `a` fields to pre-state bytes (`burn`, `v0.totalShares`, `spotEquity`)
  have hBurnA : a.burnSh = byteArrayReadU64 ix 1 := by
    rw [haEq]
    dsimp only [Query.cursor, sPreCpi]
    rw [readU64_with_cpiH]
    exact TxBuilderAuto.readIxWord S.slots 1 (by
      change 1 + 8 ≤ ix.size
      omega)
  have hTotA : a.totSh = (readVault (c.acctOrEmpty vault.key).data).totalShares := by
    rw [haEq]
    dsimp only [Query.cursor, Query.slotCursor, withdrawVaultIndex]
    have h := readData_u64_sPreCpi S cpiH (i := 0) (by simp) (off := PvOff.totalShares.toNat) (by
      simp only [List.getElem_cons_zero]
      rw [hVSzNat]
      decide)
    have h1 : UInt64.ofNat PvOff.totalShares.toNat = PvOff.totalShares := rfl
    change (sPreCpi S cpiH).readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares) = _
    rw [← h1]
    exact h
  have hEqA : a.freeCap.toNat + a.lockedMm.toNat = spotEquityOf (c.acctOrEmpty vaultPfl.key).data := by
    rw [haEq]
    dsimp only [Query.cursor, Query.slotCursor, withdrawVaultIndex]
    exact spotEquityOf_eq_sPre S cpiH (pflIdx := 5) (by simp) hPflSzNat
  -- Step `withdrawVaultWrites` and `withdrawReceiptWrites`
  have hB0 := slotPtr_bounds S (j := 0) (by simp)
  have hB1 := slotPtr_bounds S (j := 1) (by simp)
  dsimp only at hB0 hB1
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hMaxD : 304 ≤ MAX_ACCOUNT_DATA_LEN.toNat := by decide
  have hD0 : (AccountView.dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 := by
    unfold AccountView.dataPtr
    exact u64_add_toNat_noWrap (by omega)
  have hD1 : (AccountView.dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 := by
    unfold AccountView.dataPtr
    exact u64_add_toNat_noWrap (by omega)
  have hPvN : PvOff.size.toNat = 304 := rfl
  have hRecN : PvRecOff.size.toNat = 152 := rfl
  have hV0Slot : (Query.cursor S (withdrawVaultIndex h11)).slot .vault = S.slots.slotPtr 0 := rfl
  have hR1Slot : (Query.cursor S (withdrawVaultIndex h11)).slot .receipt = S.slots.slotPtr 1 := rfl
  rw [hV0Slot, hR1Slot] at hRun
  obtain ⟨sV, sR, bV, hReadTotV, bR, hAft⟩ := withdrawWrites_emit_box (by omega) (by omega) hRun
  have hMemSR : ∀ x : UInt64,
      ¬ ((S.slots.slotPtr 0).toNat + 88 ≤ x.toNat ∧
        x.toNat < (S.slots.slotPtr 0).toNat + 88 + PvOff.size.toNat) →
      ¬ ((S.slots.slotPtr 1).toNat + 88 ≤ x.toNat ∧
        x.toNat < (S.slots.slotPtr 1).toNat + 88 + PvRecOff.size.toNat) →
      sR.mem x = sClk.mem x := fun x h0 h1 =>
    (bR.mem x (by omega)).trans (bV.mem x (by omega))
  obtain ⟨hDisjSR, hKeySR, hLam0SR, hDL0SR⟩ :=
    slot01_data_writes_preserve S (by simp) (pIdx := 10) (by simp) hV0DL hR1DL hMemSR
  have hHdrClk : SlotHdrAgree S sClk := slotHdrAgree_of_mem_ge S hMemClk
  have hHdrSR : SlotHdrAgree S sR := slotHdrAgree_of_mem_outside_spans S hHdrClk hDisjSR
  have hKeyClk : ∀ k : Nat, k < 32 →
      sClk.mem (AccountView.keyPtr (S.slots.slotPtr 10) + UInt64.ofNat k) =
        S.slots.sPre.mem (AccountView.keyPtr (S.slots.slotPtr 10) + UInt64.ofNat k) := by
    intro k hk
    have hB10 := slotPtr_bounds S (j := 10) (by simp)
    dsimp only at hB10
    have hKP : (AccountView.keyPtr (S.slots.slotPtr 10)).toNat = (S.slots.slotPtr 10).toNat + 8 := by
      unfold AccountView.keyPtr
      exact u64_add_toNat_noWrap (by
        change _ + 8 < _
        omega)
    have hK : (UInt64.ofNat k).toNat = k := by
      change k % 2 ^ 64 = k
      exact Nat.mod_eq_of_lt (by omega)
    have hX : (AccountView.keyPtr (S.slots.slotPtr 10) + UInt64.ofNat k).toNat =
        (S.slots.slotPtr 10).toNat + 8 + k := by
      rw [u64_add_toNat_noWrap (by omega), hKP, hK]
    exact hMemClk _ (by omega)
  -- Step `withdrawAfter`
  obtain ⟨hCpiPay, hSlot0Post⟩ := withdrawAfter_spec S h11 hR1DL
    (by
      rw [bR.sp, bV.sp]
      omega) (bR.tr.trans (bV.tr.trans hTrClk))
    (bR.priv.trans (bV.priv.trans hPrClk)) hHdrSR
    (fun k hk => (hKeySR k hk).trans (hKeyClk k hk)) hAft
  -- Prove committed `v1.totalShares = v0.totalShares - burn`
  have hReadTotV' : sV.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares) =
      (readVault (c.acctOrEmpty vault.key).data).totalShares - byteArrayReadU64 ix 1 := by
    rw [hReadTotV, hNewTotEq, hTotA, hBurnA]
  have hSlot0Fields := withdraw_slot0_readback S (by simp) hSizes.1 hV0DL hR1DL hMemClk
    hReadTotV' bR hLam0SR hDL0SR hSlot0Post
  rw [hEqA] at hCapFitA
  rw [hBurnA, hTotA, hEqA] at hPayCapA
  have hPayLeEq : b.payout.toNat ≤ spotEquityOf (c.acctOrEmpty vaultPfl.key).data :=
    payout_le_equity_of_cap
      (Nat.le_trans (UInt64.le_iff_toNat_le.mp hBurnLeR) (UInt64.le_iff_toNat_le.mp hRLeV))
      hPayCapA
  exact ⟨vault, receipt, owner, destTok, dex, vaultPfl, vaultAuthPda, mint, dexVault, tokProg,
    percProg, rest, b.payout, rfl, hCpiPay, hBurnPos, hBurnLeR, hRLeV, hCapFitA, hPayCapA,
    hPayLeEq, fun hLamNz =>
      commit_slot0_totalShares S cpiH (by simp) hOk hWrV hLamNz
        (hSlot0Fields.1.trans (sPre_lamports_eq S (by simp)))
        hSlot0Fields.2.1 hSlot0Fields.2.2⟩

end Percolator.Vault.Proofs.SpotEquity

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Vault.Proofs.SpotEquity.")
