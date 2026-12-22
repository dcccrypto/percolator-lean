/-
  Percolator.Insurance.Proofs.InsuranceCpiClean
  Shared Agave `CpiInfosClean` & `writeAccountInfo` 7-slot decoder lemmas reused across
  `InsuranceOp1Rec`, `InsuranceOp2Frame`, and `InsuranceExitFwd`.
-/
import Percolator.Insurance.Proofs.InsuranceFrameKit

set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

private theorem u64_add8_sub8 {a : UInt64} (h : a.toNat + 8 < 2 ^ 64) :
    a + 8 - 8 = a := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hAdd : (a + 8).toNat = a.toNat + 8 := u64_add_toNat_noWrap (by omega)
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hAdd]
  omega

private theorem nodup_getElem_ne {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ {a b : Nat} (ha : a < l.length) (hb : b < l.length),
      a ≠ b → l[a]'ha ≠ l[b]'hb
  | [], _, _, _, ha, _, _ => absurd ha (Nat.not_lt_zero _)
  | x :: xs, hNd, 0, 0, _, _, hNe => absurd rfl hNe
  | x :: xs, hNd, 0, b + 1, _, hb, _ => by
    rw [List.nodup_cons] at hNd
    intro hEq
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
    apply hNd.1
    rw [hEq]
    exact List.getElem_mem _
  | x :: xs, hNd, a + 1, 0, ha, _, _ => by
    rw [List.nodup_cons] at hNd
    intro hEq
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
    apply hNd.1
    rw [← hEq]
    exact List.getElem_mem _
  | x :: xs, hNd, a + 1, b + 1, ha, hb, hNe => by
    rw [List.nodup_cons] at hNd
    exact nodup_getElem_ne hNd.2 (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
      (fun h => hNe (congrArg Nat.succ h))

/-- A `CpiAccountInfo` decoded from a non-duplicate `LocalTxSetup` slot `j` with `infoPtr` below
    `STACK_MEM_HI` satisfies `CpiSlotLayout`. -/
theorem cpiSlotLayout_of_slot {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {mem : UInt64 → UInt8} {info : CpiAccountInfo} (j : Fin ms.length)
    (hMark : mem (S.slots.slotPtr j.val) = ABI.nonDupMarker)
    (hKey : info.keyPtr = S.slots.slotPtr j.val + 8)
    (hOwn : info.ownerPtr = S.slots.slotPtr j.val + 40)
    (hLam : info.lamportsPtr = S.slots.slotPtr j.val + 72)
    (hDat : info.dataPtr = S.slots.slotPtr j.val + 88)
    (hLen : info.dataLen = UInt64.ofNat (S.slots.acct j).data.size)
    (hStk : info.infoPtr.toNat + 56 ≤ STACK_MEM_HI.toNat) :
    CpiSlotLayout mem info := by
  have hLo : ACC_MEM_LO.toNat + 8 ≤ (S.slots.slotPtr j.val).toNat := by
    have hPtr := S.slots.validInput.accPtr_toNat (k := j.val) (by
      rw [TxSlotBundle.specs, txAccSpecs_length]
      exact Nat.le_of_lt j.isLt)
    change (accPtr ACC_MEM_LO S.slots.specs j.val).toNat = _ at hPtr
    change ACC_MEM_LO.toNat + 8 ≤ (accPtr ACC_MEM_LO S.slots.specs j.val).toNat
    omega
  have hInf := (S.slots.slot_info (S.nonDup j)).2.1
  have hSub : info.keyPtr - 8 = S.slots.slotPtr j.val := by
    rw [hKey]
    exact u64_add8_sub8 (by omega)
  have hSz : (UInt64.ofNat (S.slots.acct j).data.size).toNat = (S.slots.acct j).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  unfold CpiSlotLayout
  dsimp only
  rw [hSub, hLen, hSz]
  refine ⟨hLo, by omega, hMark, hKey, hOwn, hLam, hDat, hStk⟩

/-- Build `CpiInfosClean` from a list `infos` whose elements come from pairwise distinct
    `LocalTxSetup` slots `js` at consecutive 56-byte stack addresses `base + 56 * k`. -/
theorem cpiInfosClean_of_slots {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {mem : UInt64 → UInt8} {base : Ptr} {infos : List CpiAccountInfo} {js : List (Fin ms.length)}
    (hLenEq : infos.length = js.length)
    (hHi : base.toNat + 56 * js.length ≤ STACK_MEM_HI.toNat)
    (hNd : js.Nodup)
    (hMark : ∀ j : Fin ms.length, mem (S.slots.slotPtr j.val) = ABI.nonDupMarker)
    (hAt : ∀ (k : Fin infos.length),
      let info := infos[k.val]'k.isLt
      let j := js[k.val]'(hLenEq ▸ k.isLt)
      info.infoPtr = base + UInt64.ofNat (56 * k.val) ∧
      info.keyPtr = S.slots.slotPtr j.val + 8 ∧
      info.ownerPtr = S.slots.slotPtr j.val + 40 ∧
      info.lamportsPtr = S.slots.slotPtr j.val + 72 ∧
      info.dataPtr = S.slots.slotPtr j.val + 88 ∧
      info.dataLen = UInt64.ofNat (S.slots.acct j).data.size) :
    CpiInfosClean mem infos := by
  have hLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hIpNW (k : Fin infos.length) :
      (infos[k.val]'k.isLt).infoPtr.toNat = base.toNat + 56 * k.val := by
    obtain ⟨hIp, _, _, _, _, _⟩ := hAt k
    have hkLt : k.val < js.length := hLenEq ▸ k.isLt
    have hKNat : (UInt64.ofNat (56 * k.val)).toNat = 56 * k.val := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [hIp, u64_add_toNat_noWrap (by omega), hKNat]
  refine ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨idx, hIdx, rfl⟩ := List.getElem_of_mem ha
    let k : Fin infos.length := ⟨idx, hIdx⟩
    obtain ⟨_, hK, hO, hL, hD, hLn⟩ := hAt k
    have hIpK : (infos[idx]'hIdx).infoPtr.toNat = base.toNat + 56 * idx := hIpNW k
    have hkLt : idx < js.length := hLenEq ▸ hIdx
    exact cpiSlotLayout_of_slot S (js[idx]'hkLt) (hMark _) hK hO hL hD hLn (by omega)
  · intro a b hNe
    obtain ⟨_, hKa, _, _, _, hLa⟩ := hAt a
    obtain ⟨_, hKb, _, _, _, hLb⟩ := hAt b
    let ja := js[a.val]'(hLenEq ▸ a.isLt)
    let jb := js[b.val]'(hLenEq ▸ b.isLt)
    have hValNe : a.val ≠ b.val := fun h => hNe (Fin.ext h)
    have hNeJ : ja ≠ jb := nodup_getElem_ne hNd (hLenEq ▸ a.isLt) (hLenEq ▸ b.isLt) hValNe
    have hInfA := (S.slots.slot_info (S.nonDup (js[a.val]'(hLenEq ▸ a.isLt)))).2.1
    have hInfB := (S.slots.slot_info (S.nonDup (js[b.val]'(hLenEq ▸ b.isLt)))).2.1
    have hSubA : (infos[a.val]'a.isLt).keyPtr - 8 = S.slots.slotPtr (js[a.val]'(hLenEq ▸ a.isLt)).val := by
      rw [hKa]
      exact u64_add8_sub8 (by omega)
    have hSubB : (infos[b.val]'b.isLt).keyPtr - 8 = S.slots.slotPtr (js[b.val]'(hLenEq ▸ b.isLt)).val := by
      rw [hKb]
      exact u64_add8_sub8 (by omega)
    have hSzA : (infos[a.val]'a.isLt).dataLen.toNat = (S.slots.acct (js[a.val]'(hLenEq ▸ a.isLt))).data.size := by
      rw [hLa, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hSzB : (infos[b.val]'b.isLt).dataLen.toNat = (S.slots.acct (js[b.val]'(hLenEq ▸ b.isLt))).data.size := by
      rw [hLb, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_, ?_⟩
    · simp only [Fin.getElem_fin]
      rw [hSubA, hSubB, hSzA, hSzB]
      rcases TxCommitFrame.slotDisjoint hNeJ (S.nonDup ja) (S.nonDup jb) with hL | hR
      · left
        dsimp only [ja, jb] at hL
        omega
      · right
        dsimp only [ja, jb] at hR
        omega
    · have hIpA := hIpNW a
      have hIpB := hIpNW b
      simp only [Fin.getElem_fin]
      by_cases hLt : a.val < b.val
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)

/-- Read back the 5 pointer/length fields written by `writeAccountInfo p a`. -/
theorem writeAccountInfo_reads {p : Ptr} {a : AccountView} {s t : SvmState}
    (hRun : writeAccountInfo p a s = .ok () t) (hHi : p.toNat + 56 ≤ STACK_MEM_HI.toNat) :
    memReadU64 t.mem p = a + 8 ∧ memReadU64 t.mem (p + 8) = a + 72 ∧
    memReadU64 t.mem (p + 16) = s.readU64 (a + ABI.accDataLenOffset) ∧
    memReadU64 t.mem (p + 24) = a + 88 ∧ memReadU64 t.mem (p + 32) = a + 40 := by
  have hLt : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  unfold writeAccountInfo at hRun
  obtain ⟨_, hLenEq, hRun⟩ := ro_peel (ro_dataLen _) hRun
  obtain ⟨_, _, hRun⟩ := ro_peel (ro_rawLoadU8 _) hRun
  obtain ⟨_, _, hRun⟩ := ro_peel (ro_rawLoadU8 _) hRun
  obtain ⟨_, _, hRun⟩ := ro_peel (ro_rawLoadU8 _) hRun
  obtain ⟨_, s1, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s2, h2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s3, h3, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s4, h4, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s5, h5, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s6, h6, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s7, h7, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s8, h8, h9⟩ := (bind_ok_iff ..).mp hRun
  have hSpan (o : UInt64) (on : Nat) (hOn : o.toNat = on) (ho : on + 8 ≤ 56)
      {u v : SvmState} {w : UInt64} (h : storeU64 p o w u = .ok () v) :
      MemOnlyIn (fun x => p.toNat + on ≤ x.toNat ∧ x.toNat < p.toNat + on + 8) u v := by
    have hA : (p + o).toNat = p.toNat + on := by
      rw [u64_add_toNat_noWrap (by omega), hOn]
    exact moi_storeU64_span h (by omega) (fun x hx1 hx2 => by omega)
  have hU8 (o : UInt64) (on : Nat) (hOn : o.toNat = on) (ho : on < 56)
      {u v : SvmState} {w : UInt8} (h : storeU8 p o w u = .ok () v) :
      MemOnlyIn (fun x => x.toNat = p.toNat + on) u v := by
    have hA : (p + o).toNat = p.toNat + on := by
      rw [u64_add_toNat_noWrap (by omega), hOn]
    exact moi_storeU8 h hA
  have hAfter (lo : Nat) (hLo : lo ≤ 40) {u v : SvmState}
      (hM : MemOnlyIn (fun x => p.toNat + lo ≤ x.toNat ∧ x.toNat < p.toNat + 56) u v)
      (o : UInt64) (on : Nat) (hOn : o.toNat = on) (ho : on + 8 ≤ lo) :
      v.readU64 (p + o) = u.readU64 (p + o) := by
    refine readU64_eq_of_mem_eq fun k hk => ?_
    have hKNat : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hA1 : (p + o).toNat = p.toNat + on := by
      rw [u64_add_toNat_noWrap (by omega), hOn]
    have hA2 := u64_add_toNat_noWrap (a := p + o) (b := UInt64.ofNat k) (by omega)
    exact hM.memOut _ (by omega)
  have hM69 : MemOnlyIn (fun x => p.toNat + 40 ≤ x.toNat ∧ x.toNat < p.toNat + 56) s5 t :=
    moi_trans (moi_mono (hSpan 40 40 rfl (by omega) h6) fun _ hx => by omega)
      (moi_trans (moi_mono (hU8 48 48 rfl (by omega) h7) fun _ hx => by omega)
        (moi_trans (moi_mono (hU8 49 49 rfl (by omega) h8) fun _ hx => by omega)
          (moi_mono (hU8 50 50 rfl (by omega) h9) fun _ hx => by omega)))
  have hM59 : MemOnlyIn (fun x => p.toNat + 32 ≤ x.toNat ∧ x.toNat < p.toNat + 56) s4 t :=
    moi_trans (moi_mono (hSpan 32 32 rfl (by omega) h5) fun _ hx => by omega)
      (moi_mono hM69 fun _ hx => by omega)
  have hM49 : MemOnlyIn (fun x => p.toNat + 24 ≤ x.toNat ∧ x.toNat < p.toNat + 56) s3 t :=
    moi_trans (moi_mono (hSpan 24 24 rfl (by omega) h4) fun _ hx => by omega)
      (moi_mono hM59 fun _ hx => by omega)
  have hM39 : MemOnlyIn (fun x => p.toNat + 16 ≤ x.toNat ∧ x.toNat < p.toNat + 56) s2 t :=
    moi_trans (moi_mono (hSpan 16 16 rfl (by omega) h3) fun _ hx => by omega)
      (moi_mono hM49 fun _ hx => by omega)
  have hM29 : MemOnlyIn (fun x => p.toNat + 8 ≤ x.toNat ∧ x.toNat < p.toNat + 56) s1 t :=
    moi_trans (moi_mono (hSpan 8 8 rfl (by omega) h2) fun _ hx => by omega)
      (moi_mono hM39 fun _ hx => by omega)
  have hR1 : s1.readU64 (p + 0) = a + 8 := by
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h1
    exact readU64_writeU64_same' s (p + 0) (AccountView.keyPtr a)
  have hR2 : s2.readU64 (p + 8) = a + 72 := by
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h2
    exact readU64_writeU64_same' s1 (p + 8) (a + ABI.accLamportsOffset)
  have hR3 : s3.readU64 (p + 16) = s.readU64 (a + ABI.accDataLenOffset) := by
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h3
    rw [readU64_writeU64_same']
    obtain ⟨hL, _⟩ := SvmStep.ok.inj hLenEq
    exact hL.symm
  have hR4 : s4.readU64 (p + 24) = a + 88 := by
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h4
    exact readU64_writeU64_same' s3 (p + 24) (AccountView.dataPtr a)
  have hR5 : s5.readU64 (p + 32) = a + 40 := by
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h5
    exact readU64_writeU64_same' s4 (p + 32) (AccountView.ownerPtr a)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [memReadU64_eq_readU64, ← UInt64.add_zero p, hAfter 8 (by omega) hM29 0 0 rfl (by omega), hR1]
  · rw [memReadU64_eq_readU64, hAfter 16 (by omega) hM39 8 8 rfl (by omega), hR2]
  · rw [memReadU64_eq_readU64, hAfter 24 (by omega) hM49 16 16 rfl (by omega), hR3]
  · rw [memReadU64_eq_readU64, hAfter 32 (by omega) hM59 24 24 rfl (by omega), hR4]
  · rw [memReadU64_eq_readU64, hAfter 40 (by omega) hM69 32 32 rfl (by omega), hR5]

/-- Read back 5 `CpiAccountInfo` fields preserved across later writes disjoint from `[p, p + 56)`. -/
theorem decodeCpiInfo_of_writeAccountInfo {p : Ptr} {a : AccountView} {s u t : SvmState}
    (hW : writeAccountInfo p a s = .ok () u) (hHi : p.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (hPres : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + 56 → t.mem x = u.mem x) :
    memReadU64 t.mem p = a + 8 ∧ memReadU64 t.mem (p + 32) = a + 40 ∧
    memReadU64 t.mem (p + 8) = a + 72 ∧ memReadU64 t.mem (p + 24) = a + 88 ∧
    memReadU64 t.mem (p + 16) = s.readU64 (a + ABI.accDataLenOffset) := by
  have hLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  obtain ⟨r0, r8, r16, r24, r32⟩ := writeAccountInfo_reads hW hHi
  have hEq64 (o : UInt64) (on : Nat) (hOn : o.toNat = on) (ho : on + 8 ≤ 56) :
      memReadU64 t.mem (p + o) = memReadU64 u.mem (p + o) := by
    rw [memReadU64_eq_readU64 (s := t), memReadU64_eq_readU64 (s := u)]
    refine readU64_eq_of_mem_eq fun k hk => ?_
    have hKNat : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hA1 : (p + o).toNat = p.toNat + on := by
      rw [u64_add_toNat_noWrap (by omega), hOn]
    have hA2 := u64_add_toNat_noWrap (a := p + o) (b := UInt64.ofNat k) (by omega)
    exact hPres _ (by omega) (by omega)
  have h0 : memReadU64 t.mem p = memReadU64 u.mem p := by
    simpa only [UInt64.add_zero] using hEq64 0 0 rfl (by omega)
  exact ⟨h0.trans r0, (hEq64 32 32 rfl (by omega)).trans r32,
    (hEq64 8 8 rfl (by omega)).trans r8, (hEq64 24 24 rfl (by omega)).trans r24,
    (hEq64 16 16 rfl (by omega)).trans r16⟩

/-- Read back the 7 `UInt64` slot pointers written by 7 consecutive `storeU64 p (8*k)` calls. -/
theorem accs7_reads {p v0 v1 v2 v3 v4 v5 v6 : UInt64} {s0 s1 s2 s3 s4 s5 s6 s7 : SvmState}
    (hHi : p.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (h1 : storeU64 p 0 v0 s0 = .ok () s1) (h2 : storeU64 p 8 v1 s1 = .ok () s2)
    (h3 : storeU64 p 16 v2 s2 = .ok () s3) (h4 : storeU64 p 24 v3 s3 = .ok () s4)
    (h5 : storeU64 p 32 v4 s4 = .ok () s5) (h6 : storeU64 p 40 v5 s5 = .ok () s6)
    (h7 : storeU64 p 48 v6 s6 = .ok () s7) :
    s7.readU64 (p + 0) = v0 ∧ s7.readU64 (p + 8) = v1 ∧ s7.readU64 (p + 16) = v2 ∧
    s7.readU64 (p + 24) = v3 ∧ s7.readU64 (p + 32) = v4 ∧ s7.readU64 (p + 40) = v5 ∧
    s7.readU64 (p + 48) = v6 := by
  have hLt : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hSpan (o : UInt64) (on : Nat) (hOn : o.toNat = on) (ho : on + 8 ≤ 56)
      {u v : SvmState} {w : UInt64} (h : storeU64 p o w u = .ok () v) :
      MemOnlyIn (fun x => p.toNat + on ≤ x.toNat ∧ x.toNat < p.toNat + on + 8) u v := by
    have hA : (p + o).toNat = p.toNat + on := by
      rw [u64_add_toNat_noWrap (by omega), hOn]
    exact moi_storeU64_span h (by omega) (fun x hx1 hx2 => by omega)
  have hPres (lo : Nat) (hLo : lo ≤ 48) {u v : SvmState}
      (hM : MemOnlyIn (fun x => p.toNat + lo ≤ x.toNat ∧ x.toNat < p.toNat + 56) u v)
      (o : UInt64) (on : Nat) (hOn : o.toNat = on) (ho : on + 8 ≤ lo) :
      v.readU64 (p + o) = u.readU64 (p + o) := by
    refine readU64_eq_of_mem_eq fun k hk => ?_
    have hKNat : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hA1 : (p + o).toNat = p.toNat + on := by
      rw [u64_add_toNat_noWrap (by omega), hOn]
    have hA2 := u64_add_toNat_noWrap (a := p + o) (b := UInt64.ofNat k) (by omega)
    exact hM.memOut _ (by omega)
  have hM7 : MemOnlyIn (fun x => p.toNat + 48 ≤ x.toNat ∧ x.toNat < p.toNat + 56) s6 s7 :=
    moi_mono (hSpan 48 48 rfl (by omega) h7) fun _ hx => by omega
  have hM6 : MemOnlyIn (fun x => p.toNat + 40 ≤ x.toNat ∧ x.toNat < p.toNat + 56) s5 s7 :=
    moi_trans (moi_mono (hSpan 40 40 rfl (by omega) h6) fun _ hx => by omega)
      (moi_mono hM7 fun _ hx => by omega)
  have hM5 : MemOnlyIn (fun x => p.toNat + 32 ≤ x.toNat ∧ x.toNat < p.toNat + 56) s4 s7 :=
    moi_trans (moi_mono (hSpan 32 32 rfl (by omega) h5) fun _ hx => by omega)
      (moi_mono hM6 fun _ hx => by omega)
  have hM4 : MemOnlyIn (fun x => p.toNat + 24 ≤ x.toNat ∧ x.toNat < p.toNat + 56) s3 s7 :=
    moi_trans (moi_mono (hSpan 24 24 rfl (by omega) h4) fun _ hx => by omega)
      (moi_mono hM5 fun _ hx => by omega)
  have hM3 : MemOnlyIn (fun x => p.toNat + 16 ≤ x.toNat ∧ x.toNat < p.toNat + 56) s2 s7 :=
    moi_trans (moi_mono (hSpan 16 16 rfl (by omega) h3) fun _ hx => by omega)
      (moi_mono hM4 fun _ hx => by omega)
  have hM2 : MemOnlyIn (fun x => p.toNat + 8 ≤ x.toNat ∧ x.toNat < p.toNat + 56) s1 s7 :=
    moi_trans (moi_mono (hSpan 8 8 rfl (by omega) h2) fun _ hx => by omega)
      (moi_mono hM3 fun _ hx => by omega)
  have hR {o w : UInt64} {u v : SvmState} (h : storeU64 p o w u = .ok () v) :
      v.readU64 (p + o) = w := by
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h
    exact readU64_writeU64_same' u (p + o) w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPres 8 (by omega) hM2 0 0 rfl (by omega), hR h1]
  · rw [hPres 16 (by omega) hM3 8 8 rfl (by omega), hR h2]
  · rw [hPres 24 (by omega) hM4 16 16 rfl (by omega), hR h3]
  · rw [hPres 32 (by omega) hM5 24 24 rfl (by omega), hR h4]
  · rw [hPres 40 (by omega) hM6 32 32 rfl (by omega), hR h5]
  · rw [hPres 48 (by omega) hM7 40 40 rfl (by omega), hR h6]
  · exact hR h7

/-- Shared 7-info `CpiInfosClean` + per-slot `decodeCpiInfos` field decoder for Core CPI staging. -/
theorem cpi7_infos_clean {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {buf : Ptr} (hHi : buf.toNat + 544 ≤ STACK_MEM_HI.toNat)
    {j0 j1 j2 j3 j4 j5 j6 : Fin ms.length}
    (hNd : ([j0, j1, j2, j3, j4, j5, j6] : List (Fin ms.length)).Nodup)
    {sM6 sI0 sI1 sI2 sI3 sI4 sI5 sI6 t : SvmState}
    (hI0 : writeAccountInfo (buf + 152) (S.slots.slotPtr j0.val) sM6 = .ok () sI0)
    (hI1 : writeAccountInfo (buf + 152 + 56) (S.slots.slotPtr j1.val) sI0 = .ok () sI1)
    (hI2 : writeAccountInfo (buf + 152 + 112) (S.slots.slotPtr j2.val) sI1 = .ok () sI2)
    (hI3 : writeAccountInfo (buf + 152 + 168) (S.slots.slotPtr j3.val) sI2 = .ok () sI3)
    (hI4 : writeAccountInfo (buf + 152 + 224) (S.slots.slotPtr j4.val) sI3 = .ok () sI4)
    (hI5 : writeAccountInfo (buf + 152 + 280) (S.slots.slotPtr j5.val) sI4 = .ok () sI5)
    (hI6 : writeAccountInfo (buf + 152 + 336) (S.slots.slotPtr j6.val) sI5 = .ok () sI6)
    (hPost : ∀ x : Ptr, buf.toNat + 152 ≤ x.toNat → x.toNat < buf.toNat + 544 → t.mem x = sI6.mem x)
    (hDataLens : ∀ j : Fin ms.length,
      sM6.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
        UInt64.ofNat (S.slots.acct j).data.size)
    (hMark : ∀ j : Fin ms.length, t.mem (S.slots.slotPtr j.val) = ABI.nonDupMarker) :
    let infos := decodeCpiInfos t.mem (buf + 152) 7
    let js : List (Fin ms.length) := [j0, j1, j2, j3, j4, j5, j6]
    CpiInfosClean t.mem infos ∧
    ∀ k : Fin 7,
      let info := infos[k.val]'(by
        change k.val < 7
        exact k.isLt)
      let j := js[k.val]'k.isLt
      info.infoPtr = buf + 152 + UInt64.ofNat (56 * k.val) ∧
      info.keyPtr = S.slots.slotPtr j.val + 8 ∧
      info.ownerPtr = S.slots.slotPtr j.val + 40 ∧
      info.lamportsPtr = S.slots.slotPtr j.val + 72 ∧
      info.dataPtr = S.slots.slotPtr j.val + 88 ∧
      info.dataLen = UInt64.ofNat (S.slots.acct j).data.size := by
  have hLt : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := stackHi_le_accLo
  have h152 : (buf + 152).toNat = buf.toNat + 152 := u64_add_toNat_noWrap (by
    have : (152 : UInt64).toNat = 152 := rfl
    omega)
  have hOff (o : UInt64) (on : Nat) (hOn : o.toNat = on) (ho : on + 56 ≤ 392) :
      (buf + 152 + o).toNat = buf.toNat + 152 + on := by
    rw [u64_add_toNat_noWrap (by omega), h152, hOn]
  have hInfoM (o : UInt64) (on : Nat) (hOn : o.toNat = on) (ho : on + 56 ≤ 392)
      {a : AccountView} {u v : SvmState} (h : writeAccountInfo (buf + 152 + o) a u = .ok () v) :
      MemOnlyIn (fun x => buf.toNat + 152 + on ≤ x.toNat ∧ x.toNat < buf.toNat + 152 + on + 56) u v := by
    have hA := hOff o on hOn ho
    exact moi_mono (moi_writeAccountInfo h (by omega)) fun x hx => by omega
  have hM16 : MemOnlyIn (fun x => buf.toNat + 152 + 56 ≤ x.toNat ∧ x.toNat < buf.toNat + 544) sI0 sI6 :=
    moi_trans (moi_mono (hInfoM 56 56 rfl (by omega) hI1) fun _ hx => by omega)
      (moi_trans (moi_mono (hInfoM 112 112 rfl (by omega) hI2) fun _ hx => by omega)
        (moi_trans (moi_mono (hInfoM 168 168 rfl (by omega) hI3) fun _ hx => by omega)
          (moi_trans (moi_mono (hInfoM 224 224 rfl (by omega) hI4) fun _ hx => by omega)
            (moi_trans (moi_mono (hInfoM 280 280 rfl (by omega) hI5) fun _ hx => by omega)
              (moi_mono (hInfoM 336 336 rfl (by omega) hI6) fun _ hx => by omega)))))
  have hM26 : MemOnlyIn (fun x => buf.toNat + 152 + 112 ≤ x.toNat ∧ x.toNat < buf.toNat + 544) sI1 sI6 :=
    moi_trans (moi_mono (hInfoM 112 112 rfl (by omega) hI2) fun _ hx => by omega)
      (moi_trans (moi_mono (hInfoM 168 168 rfl (by omega) hI3) fun _ hx => by omega)
        (moi_trans (moi_mono (hInfoM 224 224 rfl (by omega) hI4) fun _ hx => by omega)
          (moi_trans (moi_mono (hInfoM 280 280 rfl (by omega) hI5) fun _ hx => by omega)
            (moi_mono (hInfoM 336 336 rfl (by omega) hI6) fun _ hx => by omega))))
  have hM36 : MemOnlyIn (fun x => buf.toNat + 152 + 168 ≤ x.toNat ∧ x.toNat < buf.toNat + 544) sI2 sI6 :=
    moi_trans (moi_mono (hInfoM 168 168 rfl (by omega) hI3) fun _ hx => by omega)
      (moi_trans (moi_mono (hInfoM 224 224 rfl (by omega) hI4) fun _ hx => by omega)
        (moi_trans (moi_mono (hInfoM 280 280 rfl (by omega) hI5) fun _ hx => by omega)
          (moi_mono (hInfoM 336 336 rfl (by omega) hI6) fun _ hx => by omega)))
  have hM46 : MemOnlyIn (fun x => buf.toNat + 152 + 224 ≤ x.toNat ∧ x.toNat < buf.toNat + 544) sI3 sI6 :=
    moi_trans (moi_mono (hInfoM 224 224 rfl (by omega) hI4) fun _ hx => by omega)
      (moi_trans (moi_mono (hInfoM 280 280 rfl (by omega) hI5) fun _ hx => by omega)
        (moi_mono (hInfoM 336 336 rfl (by omega) hI6) fun _ hx => by omega))
  have hM56 : MemOnlyIn (fun x => buf.toNat + 152 + 280 ≤ x.toNat ∧ x.toNat < buf.toNat + 544) sI4 sI6 :=
    moi_trans (moi_mono (hInfoM 280 280 rfl (by omega) hI5) fun _ hx => by omega)
      (moi_mono (hInfoM 336 336 rfl (by omega) hI6) fun _ hx => by omega)
  have hM66 : MemOnlyIn (fun x => buf.toNat + 152 + 336 ≤ x.toNat ∧ x.toNat < buf.toNat + 544) sI5 sI6 :=
    moi_mono (hInfoM 336 336 rfl (by omega) hI6) fun _ hx => by omega
  have hLenPres {u : SvmState} (hM : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) sM6 u)
      (j : Fin ms.length) :
      u.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
        UInt64.ofNat (S.slots.acct j).data.size := by
    rw [← hDataLens j]
    have hLo := (S.slots.slot_info (S.nonDup j)).1
    have hInf := (S.slots.slot_info (S.nonDup j)).2.1
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hNW : (S.slots.slotPtr j.val + ABI.accDataLenOffset).toNat =
        (S.slots.slotPtr j.val).toNat + 80 := u64_add_toNat_noWrap (by omega)
    refine readU64_eq_of_mem_eq fun m hm => ?_
    have hMNat : (UInt64.ofNat m).toNat = m := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hAdd := u64_add_toNat_noWrap (a := S.slots.slotPtr j.val + ABI.accDataLenOffset)
      (b := UInt64.ofNat m) (by omega)
    exact hM.memOut _ (by omega)
  have hS0 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) sM6 sI0 :=
    moi_stackWrite (by omega) (moi_writeAccountInfo hI0 (by omega))
  have hS1 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) sM6 sI1 :=
    moi_trans hS0 (moi_mono (hInfoM 56 56 rfl (by omega) hI1) fun _ hx => by omega)
  have hS2 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) sM6 sI2 :=
    moi_trans hS1 (moi_mono (hInfoM 112 112 rfl (by omega) hI2) fun _ hx => by omega)
  have hS3 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) sM6 sI3 :=
    moi_trans hS2 (moi_mono (hInfoM 168 168 rfl (by omega) hI3) fun _ hx => by omega)
  have hS4 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) sM6 sI4 :=
    moi_trans hS3 (moi_mono (hInfoM 224 224 rfl (by omega) hI4) fun _ hx => by omega)
  have hS5 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) sM6 sI5 :=
    moi_trans hS4 (moi_mono (hInfoM 280 280 rfl (by omega) hI5) fun _ hx => by omega)
  have hD0 := decodeCpiInfo_of_writeAccountInfo hI0 (by omega) fun x hx1 hx2 =>
    (hPost x (by omega) (by omega)).trans (hM16.memOut x (by omega))
  have hD1 := decodeCpiInfo_of_writeAccountInfo hI1 (by
    have := hOff 56 56 rfl (by omega)
    omega) fun x hx1 hx2 => by
    have := hOff 56 56 rfl (by omega)
    exact (hPost x (by omega) (by omega)).trans (hM26.memOut x (by omega))
  have hD2 := decodeCpiInfo_of_writeAccountInfo hI2 (by
    have := hOff 112 112 rfl (by omega)
    omega) fun x hx1 hx2 => by
    have := hOff 112 112 rfl (by omega)
    exact (hPost x (by omega) (by omega)).trans (hM36.memOut x (by omega))
  have hD3 := decodeCpiInfo_of_writeAccountInfo hI3 (by
    have := hOff 168 168 rfl (by omega)
    omega) fun x hx1 hx2 => by
    have := hOff 168 168 rfl (by omega)
    exact (hPost x (by omega) (by omega)).trans (hM46.memOut x (by omega))
  have hD4 := decodeCpiInfo_of_writeAccountInfo hI4 (by
    have := hOff 224 224 rfl (by omega)
    omega) fun x hx1 hx2 => by
    have := hOff 224 224 rfl (by omega)
    exact (hPost x (by omega) (by omega)).trans (hM56.memOut x (by omega))
  have hD5 := decodeCpiInfo_of_writeAccountInfo hI5 (by
    have := hOff 280 280 rfl (by omega)
    omega) fun x hx1 hx2 => by
    have := hOff 280 280 rfl (by omega)
    exact (hPost x (by omega) (by omega)).trans (hM66.memOut x (by omega))
  have hD6 := decodeCpiInfo_of_writeAccountInfo hI6 (by
    have := hOff 336 336 rfl (by omega)
    omega) fun x hx1 hx2 => by
    have := hOff 336 336 rfl (by omega)
    exact hPost x (by omega) (by omega)
  have hAt : ∀ k : Fin 7,
      let info := (decodeCpiInfos t.mem (buf + 152) 7)[k.val]'(by
        change k.val < 7
        exact k.isLt)
      let j := ([j0, j1, j2, j3, j4, j5, j6] : List (Fin ms.length))[k.val]'k.isLt
      info.infoPtr = buf + 152 + UInt64.ofNat (56 * k.val) ∧
      info.keyPtr = S.slots.slotPtr j.val + 8 ∧
      info.ownerPtr = S.slots.slotPtr j.val + 40 ∧
      info.lamportsPtr = S.slots.slotPtr j.val + 72 ∧
      info.dataPtr = S.slots.slotPtr j.val + 88 ∧
      info.dataLen = UInt64.ofNat (S.slots.acct j).data.size := by
    intro ⟨k, hk⟩
    match k with
    | 0 =>
      refine ⟨by
        rw [show UInt64.ofNat (56 * 0) = 0 from rfl, UInt64.add_zero]
        rfl, ?_⟩
      simpa only [decodeCpiInfos, List.getElem_cons_zero, hDataLens j0] using hD0
    | 1 =>
      refine ⟨rfl, ?_⟩
      simpa only [decodeCpiInfos, List.getElem_cons_succ, List.getElem_cons_zero,
        hLenPres hS0 j1] using hD1
    | 2 =>
      have hA : buf + 152 + 56 + 56 = buf + 152 + 112 := by
        rw [UInt64.add_assoc]
        rfl
      refine ⟨hA, ?_⟩
      simpa only [decodeCpiInfos, List.getElem_cons_succ, List.getElem_cons_zero, hA,
        hLenPres hS1 j2] using hD2
    | 3 =>
      have hA : buf + 152 + 56 + 56 + 56 = buf + 152 + 168 := by
        rw [UInt64.add_assoc, UInt64.add_assoc]
        rfl
      refine ⟨hA, ?_⟩
      simpa only [decodeCpiInfos, List.getElem_cons_succ, List.getElem_cons_zero, hA,
        hLenPres hS2 j3] using hD3
    | 4 =>
      have hA : buf + 152 + 56 + 56 + 56 + 56 = buf + 152 + 224 := by
        rw [UInt64.add_assoc, UInt64.add_assoc, UInt64.add_assoc]
        rfl
      refine ⟨hA, ?_⟩
      simpa only [decodeCpiInfos, List.getElem_cons_succ, List.getElem_cons_zero, hA,
        hLenPres hS3 j4] using hD4
    | 5 =>
      have hA : buf + 152 + 56 + 56 + 56 + 56 + 56 = buf + 152 + 280 := by
        rw [UInt64.add_assoc, UInt64.add_assoc, UInt64.add_assoc, UInt64.add_assoc]
        rfl
      refine ⟨hA, ?_⟩
      simpa only [decodeCpiInfos, List.getElem_cons_succ, List.getElem_cons_zero, hA,
        hLenPres hS4 j5] using hD5
    | 6 =>
      have hA : buf + 152 + 56 + 56 + 56 + 56 + 56 + 56 = buf + 152 + 336 := by
        rw [UInt64.add_assoc, UInt64.add_assoc, UInt64.add_assoc, UInt64.add_assoc, UInt64.add_assoc]
        rfl
      refine ⟨hA, ?_⟩
      simpa only [decodeCpiInfos, List.getElem_cons_succ, List.getElem_cons_zero, hA,
        hLenPres hS5 j6] using hD6
  refine ⟨cpiInfosClean_of_slots S (base := buf + 152) (js := [j0, j1, j2, j3, j4, j5, j6])
    rfl (by
      simp only [List.length_cons, List.length_nil]
      omega)
    hNd hMark fun k => hAt ⟨k.val, k.isLt⟩, hAt⟩

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
