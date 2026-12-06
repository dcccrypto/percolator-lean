/-
  Percolator.Verify.HandlerFramesB
  Unified single-pass `Spec.ChainStepSummary` theorems (including P1+P4 `mktShortfallFromSettle`
  and S1(a) `ChainMktNoBankruptcyNoAdl`) for compiled `Percolator.Program.handle*` + `commitTx`
  on Ops 10–17:
    - Op 10: `op10_refreshLeg_summary`     (`handleRefreshLeg`)
    - Op 11: `op11_trade_summary`          (`handleTrade`)
    - Op 12: `op12_liquidate_summary`      (`handleLiquidate`, S1(a) Pure ADL vs Solvent Takeover)
    - Op 13: `op13_clearDeadLeg_summary`   (`handleClearDeadLeg`)
    - Op 14: `op14_startWindDown_summary`  (`handleStartWindDown`)
    - Op 15: `op15_forceClosePair_summary` (`handleForceClosePair`)
    - Op 16: `op16_resolveMarket_summary`  (`handleResolveMarket`)
    - Op 17: `op17_claimResolved_summary`  (`handleClaimResolved`)

  Pure Lean 4 kernel: `[propext, Classical.choice, Quot.sound]` ONLY —
  0 `sorry`, 0 `bv_decide`, 0 `native_decide`, 0 heartbeat bumps, 0 warnings,
  0 `UserSecurity.*` references.
-/
import LeanSVM.Verify.HandlerFootprint
import Percolator.Verify.KernelSpecs

namespace Percolator.Verify.HandlerFramesB

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.Verify
open Percolator.Verify.Spec
open Percolator.Verify.KernelSpecs

/-! ===========================================================================
    SECTION 1: SHARED GEOMETRY, READBACK, `commitTx` FRAME & HELPER SPECS
    =========================================================================== -/

private theorem stackRoom_serializeTx (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) {n : Nat} (hn : n ≤ STACK_MEM_HI.toNat) :
    StackRoom (serializeTx c metas signers ix progId) n :=
  ⟨hn, Nat.le_refl _⟩

private theorem stack_le_accLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide

/-- Helper: `findLegLoop` returning `slot < 8` guarantees an active leg with `marketId = mid`. -/
private theorem findLegLoop_found_active (pflData mid idx : UInt64) {r : UInt64} {s s' : SvmState}
    (h : Program.findLegLoop pflData mid idx s = .ok r s')
    (hlt : r.toNat < MAX_LEGS.toNat) :
    s' = s ∧
    s.readU8 (Program.legPtrAt pflData r + LegOff.active) ≠ 0 ∧
    s.readU64 (Program.legPtrAt pflData r + LegOff.marketId) = mid := by
  unfold Program.findLegLoop at h
  by_cases hGe : idx >= MAX_LEGS
  · simp only [hGe, ↓reduceDIte, pure_ok_iff] at h
    rcases h with ⟨rfl, rfl⟩; exact absurd hlt (by decide)
  · simp only [hGe, ↓reduceDIte] at h
    have h1 := bind_loadU8_ok h
    by_cases hA : (s.readU8 (Program.legPtrAt pflData idx + LegOff.active) != 0) = true
    · simp only [hA, ↓reduceIte] at h1
      have h2 := bind_loadU64_ok h1
      by_cases hM : (s.readU64 (Program.legPtrAt pflData idx + LegOff.marketId) == mid) = true
      · simp only [hM, ↓reduceIte, pure_ok_iff] at h2
        rcases h2 with ⟨rfl, rfl⟩
        exact ⟨rfl, bne_iff_ne.mp hA, beq_iff_eq.mp hM⟩
      · simp only [hM, Bool.false_eq_true, ↓reduceIte] at h2
        exact findLegLoop_found_active pflData mid (idx + 1) h2 hlt
    · simp only [hA, Bool.false_eq_true, ↓reduceIte] at h1
      exact findLegLoop_found_active pflData mid (idx + 1) h1 hlt
termination_by (MAX_LEGS.toNat - idx.toNat)
decreasing_by
  all_goals
    have hlt' : idx.toNat < MAX_LEGS.toNat :=
      Nat.lt_of_not_ge (fun hge => hGe (UInt64.le_iff_toNat_le.mpr hge))
    have h8 : MAX_LEGS.toNat = 8 := rfl
    have h1n : (1 : UInt64).toNat = 1 := rfl
    have hadd : (idx + 1).toNat = idx.toNat + 1 := by
      rw [UInt64.toNat_add, h1n, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Disjointness of data buffers for two distinct non-duplicate slots. -/
private theorem slots_data_disjoint
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {lenI lenJ : UInt64}
    (hSzI : (c.acctOrEmpty (metas[i]'hi).key).data.size = lenI.toNat)
    (hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = lenJ.toNat) :
    spansDisjoint
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) lenI
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) lenJ := by
  have hD := serializeTx_nonDup_disj_slots c metas signers ix progId hB hi hj hne hndi hndj
  have hIi := serializeTx_slot_info c metas signers ix progId hB hi hndi
  have hIj := serializeTx_slot_info c metas signers ix progId hB hj hndj
  have hDPi := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by have := hIi.2.1; omega)
  have hDPj := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega)
  unfold spansDisjoint; rw [hDPi, hDPj]; rw [hSzI, hSzJ] at hD
  rcases hD with h | h
  · left; omega
  · right; omega

/-- Every address inside `inSpan (dataPtr p) len` lies in `inSlotFull p len.toNat`. -/
private theorem inSpan_data_sub_inSlotFull {p len x : UInt64}
    (hNW : p.toNat + 88 + len.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hx : inSpan (AccountView.dataPtr p) len x) : inSlotFull p len.toNat x := by
  have hDP := dataPtr_toNat_of_lt (a := p) (by omega)
  unfold inSpan at hx; unfold inSlotFull inSpanNat; rw [hDP] at hx; omega

/-- Every address inside `inSpan (dataPtr p + off) w` (with `off + w ≤ len`) lies in `inSlotFull p len.toNat`. -/
private theorem inSpan_field_sub_inSlotFull {p len off w x : UInt64}
    (hNW : p.toNat + 88 + len.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hfit : off.toNat + w.toNat ≤ len.toNat)
    (hx : inSpan (AccountView.dataPtr p + off) w x) : inSlotFull p len.toNat x := by
  have hDP := dataPtr_toNat_of_lt (a := p) (by omega)
  have hOff : (AccountView.dataPtr p + off).toNat = p.toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by rw [hDP]; omega), hDP]
  unfold inSpan at hx; unfold inSlotFull inSpanNat; rw [hOff] at hx; omega

/-- Every address inside `inSpan (dataPtr p) len` is disjoint from `inSlotOwnerDataLen p`. -/
private theorem inSlotOwnerDataLen_disj_data {p len x : UInt64}
    (hNW : p.toNat + 88 + len.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hMeta : inSlotOwnerDataLen p x) : ¬ inSpan (AccountView.dataPtr p) len x := by
  have hDP := dataPtr_toNat_of_lt (a := p) (by omega)
  have hP40 : (p + 40).toNat = p.toNat + 40 := u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hP80 : (p + 80).toNat = p.toNat + 80 := u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)
  intro hData; unfold inSpan at hData; rw [hDP] at hData
  rcases hMeta with h1 | h2
  · unfold inSpanNat at h1; rw [hP40] at h1; omega
  · unfold inSpanNat at h2; rw [hP80] at h2; omega

/-- **Core Dirty-Key Commit Frame (`commitTx_dirty_frame`)**:
    Delegates directly to `LeanSVM.Verify.HandlerFootprint` (`dirtyKeysWithNew`,
    `commitTx_eq_of_not_dirtyKeysWithNew`, `commitTx_unchanged_of_not_dirtyKey_some`,
    `commitTx_not_dirtyKey_pos_size_pre`). -/
private theorem commitTx_dirty_frame
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {sPost : SvmState} {W : UInt64 → Prop} {WrittenKey : Pubkey → Prop}
    (hB : AgaveTxBounds c metas signers ix)
    (hMem : memEqOutside sPost.mem (serializeTx c metas signers ix progId).mem (MemStackOr W))
    (hWSub : ∀ x : UInt64, W x →
      ∃ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false ∧
        WrittenKey (metas[i]'hi).key ∧
        inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
          (c.acctOrEmpty (metas[i]'hi).key).data.size x) :
    let c2 := commitTx c metas signers sPost
    (∀ k, ¬ dirtyKeysWithNew c metas WrittenKey k → c2.accts k = c.accts k) ∧
    (∀ k a, c.accts k = some a → ¬ WrittenKey k → c2.accts k = some a) ∧
    (∀ k a2, c2.accts k = some a2 → ¬ WrittenKey k → 0 < a2.data.size → c.accts k = some a2) := by
  have hMemDK : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        WrittenKey (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x := by
    intro x hx hDisj
    apply hMem x
    rintro (hSt | hWx)
    · have := stack_le_accLo; omega
    · obtain ⟨i, hi, hndi, hWi, hInI⟩ := hWSub x hWx
      exact hDisj i hi hndi hWi hInI
  exact ⟨fun _ h => commitTx_eq_of_not_dirtyKeysWithNew c metas signers ix progId sPost WrittenKey hB hMemDK h,
    fun _ _ hOld hNot => commitTx_unchanged_of_not_dirtyKey_some c metas signers ix progId sPost WrittenKey hB hMemDK hNot hOld,
    fun _ _ hPost hNot hPos => commitTx_not_dirtyKey_pos_size_pre c metas signers ix progId sPost WrittenKey hB hMemDK hNot hPost hPos⟩

/-- Derive both `hWSub` (for `commitTx_dirty_frame`) and `hMetaDisj` (for `commitTx_written_slot_read`)
    in one pass from a single data-span embedding `hSub`. -/
private theorem wSub_and_noHdr_of_subData
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {W : UInt64 → Prop} {WrittenKey : Pubkey → Prop}
    (hB : AgaveTxBounds c metas signers ix)
    (hSub : ∀ x, W x →
      ∃ (i : Nat) (hi : i < metas.length) (lenI : UInt64),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false ∧
        WrittenKey (metas[i]'hi).key ∧
        (c.acctOrEmpty (metas[i]'hi).key).data.size = lenI.toNat ∧
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) lenI x) :
    (∀ x, W x →
      ∃ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false ∧
        WrittenKey (metas[i]'hi).key ∧
        inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
          (c.acctOrEmpty (metas[i]'hi).key).data.size x) ∧
    (∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) x → ¬ W x) := by
  refine ⟨fun x hW => ?_, fun j hj hndj x hMeta hW => ?_⟩
  · obtain ⟨i, hi, lenI, hndi, hKey, hSzI, hInI⟩ := hSub x hW
    have hNW := (serializeTx_slot_info c metas signers ix progId hB hi hndi).2.1
    exact ⟨i, hi, hndi, hKey, by rw [hSzI]; exact inSpan_data_sub_inSlotFull (by rw [← hSzI]; exact hNW) hInI⟩
  · obtain ⟨i, hi, lenI, hndi, _, hSzI, hInI⟩ := hSub x hW
    have hNWi : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 88 + lenI.toNat +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
      rw [← hSzI]; exact (serializeTx_slot_info c metas signers ix progId hB hi hndi).2.1
    by_cases hij : i = j
    · subst hij; exact inSlotOwnerDataLen_disj_data hNWi hMeta hInI
    · have hIj := serializeTx_slot_info c metas signers ix progId hB hj hndj
      have hFullI : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
          (c.acctOrEmpty (metas[i]'hi).key).data.size x := by
        rw [hSzI]; exact inSpan_data_sub_inSlotFull hNWi hInI
      have hFullJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
          (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
        have hP40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
          u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; have := hIj.2.1; omega)
        have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 :=
          u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; have := hIj.2.1; omega)
        unfold inSlotFull inSpanNat
        rcases hMeta with h1 | h2
        · unfold inSpanNat at h1; rw [hP40] at h1; omega
        · unfold inSpanNat at h2; rw [hP80] at h2; omega
      exact inSlotFull_disjoint_of_ne c metas signers ix progId hB hi hj hij hndi hndj hFullJ hFullI

/-- Helper: readback of a writable non-dup slot whose `owner` & `dataLen` were untouched. -/
private theorem commitTx_written_slot_read
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {sPost : SvmState} {W : UInt64 → Prop} {k : Pubkey} {oldAcct : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some oldAcct)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hWrt : metaIsWritable metas k = true)
    (hMem : memEqOutside sPost.mem (serializeTx c metas signers ix progId).mem (MemStackOr W))
    (hMetaDisj : ∀ x : UInt64, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) x → ¬ W x) :
    let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
    ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧
      a'.owner = oldAcct.owner ∧ a'.data.size = oldAcct.data.size ∧ a'.executable = oldAcct.executable ∧
      (∀ i : Nat, i < oldAcct.data.size → byteArrayRead a'.data i = sPost.mem (AccountView.dataPtr p + UInt64.ofNat i)) ∧
      (∀ off : Nat, off + 4 ≤ oldAcct.data.size → byteArrayReadU32 a'.data off = sPost.readU32 (AccountView.dataPtr p + UInt64.ofNat off)) ∧
      (∀ off : Nat, off + 8 ≤ oldAcct.data.size → byteArrayReadU64 a'.data off = sPost.readU64 (AccountView.dataPtr p + UInt64.ofNat off)) ∧
      (∀ off : Nat, off + 32 ≤ oldAcct.data.size → byteArrayReadPubkey a'.data off = readPubkey sPost (AccountView.dataPtr p + UInt64.ofNat off)) := by
  intro p
  have hIj := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hOr : c.acctOrEmpty (metas[j]'hj).key = oldAcct := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
  have hNW : p.toNat + 88 + oldAcct.data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    rw [← hOr]; exact hIj.2.1
  obtain ⟨a', hC, hO, hS, hE, hB', _, hU32, hU64, hPk⟩ :=
    commitTx_writable_slot_read c metas signers ix progId sPost k oldAcct hB hOld j hj hkj hnd hWrt
      (fun x hx => hMem x (by
        rintro (hSt | hWx)
        · have := inSlotHeaderOrData_ge_accLo hIj.1 hNW (Or.inl hx); have := stack_le_accLo; omega
        · exact hMetaDisj x (Or.inl hx) hWx))
      (fun x hx => hMem x (by
        rintro (hSt | hWx)
        · have := inSlotHeaderOrData_ge_accLo hIj.1 hNW (Or.inr (Or.inl hx)); have := stack_le_accLo; omega
        · exact hMetaDisj x (Or.inr hx) hWx))
  exact ⟨a', hC, hO, hS, hE, hB', hU32, hU64, hPk⟩

/-- Helper: `byteArrayRead` preservation on a writable slot for offsets disjoint from `W`. -/
private theorem written_slot_frozen_bytes
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {sPost : SvmState} {W : UInt64 → Prop} {k : Pubkey} {a1 a2 : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a1)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hSz : a2.data.size = a1.data.size)
    (hByte : ∀ i : Nat, i < a1.data.size →
      byteArrayRead a2.data i = sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i))
    (hMem : memEqOutside sPost.mem (serializeTx c metas signers ix progId).mem (MemStackOr W))
    {Off : Nat → Prop}
    (hDisj : ∀ i : Nat, i < a1.data.size → Off i →
      ¬ W (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i)) :
    ∀ i : Nat, Off i → byteArrayRead a2.data i = byteArrayRead a1.data i := by
  intro i hi
  have hIj := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hOr : c.acctOrEmpty (metas[j]'hj).key = a1 := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
  have hNW : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + a1.data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by rw [← hOr]; exact hIj.2.1
  have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
  by_cases hlt : i < a1.data.size
  · rw [hByte i hlt]
    have hAddr : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + i := by
      rw [u64_add_ofNat_toNat_noWrap (by rw [hDP]; omega), hDP]
    rw [hMem _ (by
      rintro (hSt | hWx)
      · have := hIj.1; have := stack_le_accLo; omega
      · exact hDisj i hlt hi hWx)]
    have hb := hIj.2.2.2.2.2.2.2.2.2 i (by rw [hOr]; exact hlt); rw [hOr] at hb; exact hb
  · unfold byteArrayRead
    have hlt2 : ¬ (i < a2.data.size) := by rw [hSz]; exact hlt
    simp only [hlt, hlt2, ↓reduceDIte]

/-- Helper: `otherLegsBytesEq` when only leg `slotIdx` (and header fields) are written in `fData`. -/
private theorem otherLegsBytesEq_of_mem_agree
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {sPost : SvmState} {W : UInt64 → Prop} {k : Pubkey} {a1 a2 : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a1)
    (hSz2 : a2.data.size = a1.data.size)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hByte : ∀ i : Nat, i < a1.data.size →
      byteArrayRead a2.data i = sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i))
    (hMem : memEqOutside sPost.mem (serializeTx c metas signers ix progId).mem (MemStackOr W))
    {slotIdx : Nat}
    (hDisj : ∀ otherIdx : Nat, otherIdx < MAX_LEGS.toNat → otherIdx ≠ slotIdx →
      ∀ b : Nat, b < PflOff.legStride.toNat →
        ¬ W (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat (legOffNat otherIdx + b))) :
    otherLegsBytesEq a1 a2 slotIdx := by
  intro otherIdx hLt hNe b hb
  symm
  exact written_slot_frozen_bytes hB hOld hj hkj hnd hSz2 hByte hMem
    (Off := fun i => i = legOffNat otherIdx + b)
    (fun _ _ hEq => by subst hEq; exact hDisj otherIdx hLt hNe b hb)
    (legOffNat otherIdx + b) rfl

/-- Helper: single-byte disjointness `base + ofNat i ∉ inSpan (base + off) w` from integer bounds. -/
private theorem byte_not_inSpan_field {base len off w : UInt64} {i : Nat}
    (hv : SpanValid base len) (hfit : off.toNat + w.toNat ≤ len.toNat) (hi : i < len.toNat)
    (hout : i < off.toNat ∨ off.toNat + w.toNat ≤ i) :
    ¬ inSpan (base + off) w (base + UInt64.ofNat i) := by
  have h1 : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by have := hv.2; omega)
  have h2 : (base + UInt64.ofNat i).toNat = base.toNat + i := u64_add_ofNat_toNat_noWrap (by have := hv.2; omega)
  unfold inSpan; rw [h1, h2]; omega

/-- Helper: single-byte disjointness `base + ofNat i ∉ inSpan otherBase otherLen` when spans disjoint. -/
private theorem byte_not_inSpan_other {base len otherBase otherLen : UInt64} {i : Nat}
    (hv : SpanValid base len) (hi : i < len.toNat)
    (hDisj : spansDisjoint otherBase otherLen base len) :
    ¬ inSpan otherBase otherLen (base + UInt64.ofNat i) := by
  have h2 : (base + UInt64.ofNat i).toNat = base.toNat + i := u64_add_ofNat_toNat_noWrap (by have := hv.2; omega)
  unfold inSpan; rw [h2]; unfold spansDisjoint at hDisj; rcases hDisj with h | h <;> omega

/-- Helper: link a `SettleRecord` produced by `KernelSpecs.kernel_settleAndRefreshLeg_record_spec`
    directly to pre-state chain bytes (`SettleRecord.linkedToChain`) on `c`. Works for BOTH
    single-settlement handlers (`s = sClk`) and the 2nd leg in `handleForceClosePair` (`s = sSet1`)! -/
private theorem settleRecord_linkedToChain_of_slot
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    {jM jP : Nat} (hjM : jM < metas.length) (hjP : jP < metas.length)
    (hndM : ((txAccSpecs c metas signers)[jM]'(by rw [txAccSpecs_length]; exact hjM)).isDup = false)
    (hndP : ((txAccSpecs c metas signers)[jP]'(by rw [txAccSpecs_length]; exact hjP)).isDup = false)
    {mAcct pAcct : ChainAcct}
    (hM : c.accts (metas[jM]'hjM).key = some mAcct) (hLiveM : isLiveMktAcct progId mAcct)
    (hP : c.accts (metas[jP]'hjP).key = some pAcct) (hLiveP : isLivePflAcct progId pAcct)
    (_hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM)))
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)))
    {slotIdx : UInt64} (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hLegAct : acctLegActive pAcct slotIdx.toNat ≠ 0)
    (hLegMkt : acctLegMarket pAcct slotIdx.toNat = (metas[jM]'hjM).key)
    {s : SvmState}
    (hKLong : s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM) + MktOff.kLong) =
        (serializeTx c metas signers ix progId).readU64
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM) + MktOff.kLong))
    (hKShort : s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM) + MktOff.kShort) =
        (serializeTx c metas signers ix progId).readU64
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM) + MktOff.kShort))
    (hLegAg : ∀ x : UInt64,
        inSpan (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) slotIdx)
          PflOff.legStride x →
        s.mem x = (serializeTx c metas signers ix progId).mem x)
    {r : SettleRecord}
    (hPflKey : r.pflKey = (metas[jP]'hjP).key) (hMktKey : r.mktKey = (metas[jM]'hjM).key)
    (hIdxEq : r.slotIdx = slotIdx.toNat)
    (hSide : r.side = s.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) slotIdx + LegOff.side))
    (hRawB : r.rawB = (s.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) slotIdx + LegOff.rawBasis)).toNat)
    (hEntryK : r.entryK = (s.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) slotIdx + LegOff.entryK)).toNat)
    (hKSide : r.kSide = (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM) +
        (if s.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) slotIdx + LegOff.side) == SIDE_LONG
         then MktOff.kLong else MktOff.kShort))).toNat)
    (hPosPnl : r.posPnl = (s.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) slotIdx + LegOff.posPnl)).toNat)
    (hLocked : r.lockedMm = (s.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) slotIdx + LegOff.lockedMm)).toNat) :
    r.linkedToChain progId c := by
  let sPre := serializeTx c metas signers ix progId
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jM)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hOrM : c.acctOrEmpty (metas[jM]'hjM).key = mAcct := by unfold Chain.acctOrEmpty; rw [hM]
  have hOrP : c.acctOrEmpty (metas[jP]'hjP).key = pAcct := by unfold Chain.acctOrEmpty; rw [hP]
  have hLpN : lp.toNat = fData.toNat + legOffNat slotIdx.toNat := by
    have hl := legPtrAt_toNat hfV hSlotLt
    have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.legStride.toNat = 104 := rfl
    unfold legOffNat; rw [this]; dsimp only [lp, fData] at hl ⊢; omega
  have hLegBnd : legOffNat slotIdx.toNat + PflOff.legStride.toNat ≤ PflOff.size.toNat := by
    have hHdr : PflOff.headerSize.toNat = 144 := rfl; have hStr : PflOff.legStride.toNat = 104 := rfl
    have hSz : PflOff.size.toNat = 976 := rfl; have hMax : MAX_LEGS.toNat = 8 := rfl
    unfold legOffNat; rw [hHdr, hStr, hSz]
    have : slotIdx.toNat * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega); omega
  have hf2 : fData.toNat + PflOff.size.toNat < 2 ^ 64 := hfV.2
  have hPtrEq : ∀ off : UInt64, off.toNat ≤ PflOff.legStride.toNat →
      fData + UInt64.ofNat (legOffNat slotIdx.toNat + off.toNat) = lp + off := fun off ho =>
    UInt64.toNat_inj.mp (by
      rw [u64_add_ofNat_toNat_noWrap (by omega), u64_add_toNat_noWrap (by rw [hLpN]; omega), hLpN]; omega)
  have hReadLegU8 : ∀ off : UInt64, off.toNat + 1 ≤ PflOff.legStride.toNat →
      s.readU8 (lp + off) = byteArrayRead pAcct.data (legOffNat slotIdx.toNat + off.toNat) := fun off ho => by
    have h1 : s.readU8 (lp + off) = sPre.readU8 (lp + off) :=
      hLegAg (lp + off) (hLpV.inSpan_sub (w := 1) ho ⟨Nat.le_refl _, by
        have hNW := (hLpV.off_noWrap (w := 1) ho (by decide)).2.1
        dsimp only [lp, fData] at hNW ⊢
        have : (1 : UInt64).toNat = 1 := rfl; omega⟩)
    have hR := serializeTx_slot_readU8 c metas signers ix progId hB hjP hndP
      (off := legOffNat slotIdx.toNat + off.toNat) (by rw [hOrP, hLiveP.2.1]; omega)
    rw [hOrP] at hR; rw [h1, ← hPtrEq off (by omega)]; exact hR
  have hReadLegU64 : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.legStride.toNat →
      s.readU64 (lp + off) = byteArrayReadU64 pAcct.data (legOffNat slotIdx.toNat + off.toNat) := fun off ho => by
    have h1 : s.readU64 (lp + off) = sPre.readU64 (lp + off) :=
      readU64_eq_of_memEqRange (hLpV.off_noWrap ho (by decide)).2.1 fun x hx =>
        hLegAg x (hLpV.inSpan_sub ho hx)
    have hR := serializeTx_slot_readU64 c metas signers ix progId hB hjP hndP
      (off := legOffNat slotIdx.toNat + off.toNat) (by rw [hOrP, hLiveP.2.1]; omega)
    rw [hOrP] at hR; rw [h1, ← hPtrEq off (by omega)]; exact hR
  have hReadMktU64 : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      sPre.readU64 (mData + off) = byteArrayReadU64 mAcct.data off.toNat := fun off ho => by
    have hR := serializeTx_slot_readU64 c metas signers ix progId hB hjM hndM
      (off := off.toNat) (by rw [hOrM, hLiveM.2.1]; exact ho)
    rw [hOrM] at hR; simpa [UInt64.ofNat_toNat] using hR
  have hSideEq : r.side = acctLegSide pAcct slotIdx.toNat := hSide.trans (hReadLegU8 LegOff.side (by decide))
  refine ⟨by rw [hIdxEq]; exact hSlotLt, pAcct, mAcct,
    by rw [hPflKey]; exact hP, by rw [hMktKey]; exact hM, hLiveP, hLiveM,
    by rw [hIdxEq]; exact hLegAct, by rw [hIdxEq, hMktKey]; exact hLegMkt,
    by rw [hIdxEq]; exact hSideEq,
    by rw [hIdxEq, hRawB, hReadLegU64 LegOff.rawBasis (by decide)]; rfl,
    by rw [hIdxEq, hEntryK, hReadLegU64 LegOff.entryK (by decide)]; rfl,
    by rw [hIdxEq, hPosPnl, hReadLegU64 LegOff.posPnl (by decide)]; rfl,
    by rw [hIdxEq, hLocked, hReadLegU64 LegOff.lockedMm (by decide)]; rfl, ?_⟩
  rw [hKSide]
  by_cases hL : r.side = SIDE_LONG
  · have hLB : (s.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) slotIdx + LegOff.side) == SIDE_LONG) = true :=
      beq_iff_eq.mpr (hSide.symm.trans hL)
    simp only [hL, hLB, ↓reduceIte]
    rw [hKLong, hReadMktU64 MktOff.kLong (by decide)]; rfl
  · have hLB : (s.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jP)) slotIdx + LegOff.side) == SIDE_LONG) = false :=
      beq_false_of_ne (fun h => hL (hSide.trans h))
    simp only [hL, hLB, Bool.false_eq_true, ↓reduceIte]
    rw [hKShort, hReadMktU64 MktOff.kShort (by decide)]; rfl

/-! #### 1.1 Extra Portfolio Capital & Firewall Bounds on `settleAndRefreshLeg` -/

/-- Exact `totLock - legLock` preservation through `settleFirewallLoss`. -/
private theorem settleFirewallLoss_lock_diff
    (dData mData fData lp posPnl loss posPnl' sf : UInt64) (allowBankrupt : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (slotIdx : UInt64) (hIdx : slotIdx.toNat < 8) (hLpEq : lp = Program.legPtrAt fData slotIdx)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hok : Program.settleFirewallLoss dData mData fData lp posPnl loss allowBankrupt s = .ok (posPnl', sf) s') :
    (s.readU64 (fData + PflOff.totalLockedMm)).toNat - (s.readU64 (lp + LegOff.lockedMm)).toNat ≤
      (s'.readU64 (fData + PflOff.totalLockedMm)).toNat - (s'.readU64 (lp + LegOff.lockedMm)).toNat := by
  subst hLpEq
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hDisjDLp : spansDisjoint dData DexOff.size lp PflOff.legStride := by
    have hL := legPtrAt_toNat hf hIdx; have : PflOff.size.toNat = 976 := rfl; have : PflOff.legStride.toNat = 104 := rfl
    unfold spansDisjoint at hDF ⊢; dsimp only [lp]
    rcases hDF with h | h
    · left; omega
    · right; omega
  have hDisjMLp : spansDisjoint mData MktOff.size lp PflOff.legStride := by
    have hL := legPtrAt_toNat hf hIdx; have : PflOff.size.toNat = 976 := rfl; have : PflOff.legStride.toNat = 104 := rfl
    unfold spansDisjoint at hMF ⊢; dsimp only [lp]
    rcases hMF with h | h
    · left; omega
    · right; omega
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := (hLpV.off_noWrap (off := LegOff.lockedMm) (w := 8) (by decide) (by decide)).2.1
  unfold Program.settleFirewallLoss at hok
  let pnlBurned := if loss < posPnl then loss else posPnl
  rcases do_if_jp_ok hok with ⟨s1, h1, hok⟩
  have hS1Eq : s1.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) ∧
      s1.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) := by
    change (if pnlBurned > 0 then Program.subU64At mData MktOff.totalPosPnl pnlBurned else pure ()) s = .ok () s1 at h1
    by_cases hP : pnlBurned > 0
    · simp only [hP, ↓reduceIte] at h1
      have ⟨hM, _, _⟩ := subU64At_step hm (by decide) h1
      exact ⟨readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
               hM x (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx),
             readU64_eq_of_memEqRange hNW_L fun x hx =>
               hM x (spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hDisjMLp) hx)⟩
    · simp only [hP, ↓reduceIte, pure_ok_iff] at h1; rcases h1 with ⟨_, rfl⟩; exact ⟨rfl, rfl⟩
  have hok := bind_loadU64_ok hok
  let rem1 := loss - pnlBurned
  let freeDeb := if rem1 < s1.readU64 (fData + PflOff.capital) then rem1 else s1.readU64 (fData + PflOff.capital)
  rcases do_if_jp_ok hok with ⟨s2, h2, hok⟩
  have hS2Eq : s2.readU64 (fData + PflOff.totalLockedMm) = s1.readU64 (fData + PflOff.totalLockedMm) ∧
      s2.readU64 (lp + LegOff.lockedMm) = s1.readU64 (lp + LegOff.lockedMm) := by
    change (if freeDeb > 0 then storeU64 fData PflOff.capital (s1.readU64 (fData + PflOff.capital) - freeDeb) else pure ()) s1 = .ok () s2 at h2
    by_cases hF : freeDeb > 0
    · simp only [hF, ↓reduceIte, storeU64_ok_iff] at h2; subst s2
      exact ⟨readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
               mem_writeU64_outside_span s1 _ x _ (hNW_F PflOff.capital (by decide))
                 (spanValid_field_disj hf (by decide) (by decide) (by decide) hx),
             readU64_eq_of_memEqRange hNW_L fun x hx =>
               mem_writeU64_outside_span s1 _ x _ (hNW_F PflOff.capital (by decide)) fun hxC =>
                 not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hxC)⟩
    · simp only [hF, ↓reduceIte, pure_ok_iff] at h2; rcases h2 with ⟨_, rfl⟩; exact ⟨rfl, rfl⟩
  have hok := bind_loadU64_ok hok
  let rem2 := rem1 - freeDeb
  let lockDeb := if rem2 < s2.readU64 (lp + LegOff.lockedMm) then rem2 else s2.readU64 (lp + LegOff.lockedMm)
  have hLockDebLe : lockDeb.toNat ≤ (s2.readU64 (lp + LegOff.lockedMm)).toNat := by
    change (if rem2 < s2.readU64 (lp + LegOff.lockedMm) then rem2 else s2.readU64 (lp + LegOff.lockedMm)).toNat ≤ _
    by_cases h : rem2 < s2.readU64 (lp + LegOff.lockedMm)
    · simp only [h, ↓reduceIte]; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)
    · simp only [h, ↓reduceIte]; exact Nat.le_refl _
  rcases do_if2_jp_ok hok with ⟨s3, h3, hok⟩
  have hS3Diff : (s2.readU64 (fData + PflOff.totalLockedMm)).toNat - (s2.readU64 (lp + LegOff.lockedMm)).toNat ≤
      (s3.readU64 (fData + PflOff.totalLockedMm)).toNat - (s3.readU64 (lp + LegOff.lockedMm)).toNat := by
    change (if lockDeb > 0 then (storeU64 lp LegOff.lockedMm (s2.readU64 (lp + LegOff.lockedMm) - lockDeb) >>= fun _ => Program.subU64At fData PflOff.totalLockedMm lockDeb) else pure ()) s2 = .ok () s3 at h3
    by_cases hL : lockDeb > 0
    · simp only [hL, ↓reduceIte, bind_ok_iff, storeU64_ok_iff] at h3
      rcases h3 with ⟨_, s2a, rfl, hSubT⟩
      have ⟨hMT, _, hRT⟩ := subU64At_step hf (by decide) hSubT
      have hReadT2a : (s2.writeU64 (lp + LegOff.lockedMm) (s2.readU64 (lp + LegOff.lockedMm) - lockDeb)).readU64 (fData + PflOff.totalLockedMm) =
          s2.readU64 (fData + PflOff.totalLockedMm) :=
        readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
          mem_writeU64_outside_span s2 _ x _ hNW_L fun hxL =>
            not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxL) (hHdrV.inSpan_sub (by decide) hx)
      have hReadL3 : s3.readU64 (lp + LegOff.lockedMm) = s2.readU64 (lp + LegOff.lockedMm) - lockDeb := by
        have h1 : s3.readU64 (lp + LegOff.lockedMm) =
            (s2.writeU64 (lp + LegOff.lockedMm) (s2.readU64 (lp + LegOff.lockedMm) - lockDeb)).readU64 (lp + LegOff.lockedMm) :=
          readU64_eq_of_memEqRange hNW_L fun x hx =>
            hMT x fun hxT => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hxT)
        rw [h1, SvmState.readU64_writeU64_same]
      rw [hReadT2a] at hRT
      rw [hReadL3, u64_sub_toNat_noWrap hLockDebLe]; omega
    · simp only [hL, ↓reduceIte, pure_ok_iff] at h3; rcases h3 with ⟨_, rfl⟩; exact Nat.le_refl _
  rw [bind_ok_iff] at hok; rcases hok with ⟨sf1, s4, hWO, hok⟩
  have hMWo := writesWithin_writeOffShortfall mData _ allowBankrupt s3 sf1 s4 hWO
  have hS4Eq : s4.readU64 (fData + PflOff.totalLockedMm) = s3.readU64 (fData + PflOff.totalLockedMm) ∧
      s4.readU64 (lp + LegOff.lockedMm) = s3.readU64 (lp + LegOff.lockedMm) :=
    ⟨readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
       hMWo x (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx),
     readU64_eq_of_memEqRange hNW_L fun x hx =>
       hMWo x (spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hDisjMLp) hx)⟩
  rcases do_if2_jp_ok hok with ⟨s5, h5, hRet⟩
  rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩; subst s'
  have hS5Eq : s5.readU64 (fData + PflOff.totalLockedMm) = s4.readU64 (fData + PflOff.totalLockedMm) ∧
      s5.readU64 (lp + LegOff.lockedMm) = s4.readU64 (lp + LegOff.lockedMm) := by
    let capDeb := freeDeb + lockDeb
    change (if capDeb > 0 then (Program.subU64At dData DexOff.totalCapital capDeb >>= fun _ => Program.creditMarketFromLoser dData mData capDeb) else pure ()) s4 = .ok () s5 at h5
    by_cases hC : capDeb > 0
    · simp only [hC, ↓reduceIte, bind_ok_iff] at h5
      rcases h5 with ⟨_, s4a, hSubD, hCred⟩
      have ⟨hMD, _, _⟩ := subU64At_step hd (by decide) hSubD
      have ⟨hMC, _, _, _⟩ := kernel_creditMarketFromLoser_spec dData mData capDeb s4a s5 hd hm hDM hCred
      exact ⟨readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx => by
               rw [hMC x (by rintro (h | h | h | h | h)
                             · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
                             · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
                             · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
                             · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
                             · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h),
                   hMD x (spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx)],
             readU64_eq_of_memEqRange hNW_L fun x hx => by
               rw [hMC x (by rintro (h | h | h | h | h)
                             · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hDisjMLp) hx h
                             · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hDisjMLp) hx h
                             · exact spanValid_disj_other_acct hLpV hd (by decide) (by decide) (spansDisjoint_symm hDisjDLp) hx h
                             · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hDisjMLp) hx h
                             · exact spanValid_disj_other_acct hLpV hd (by decide) (by decide) (spansDisjoint_symm hDisjDLp) hx h),
                   hMD x (spanValid_disj_other_acct hLpV hd (by decide) (by decide) (spansDisjoint_symm hDisjDLp) hx)]⟩
    · simp only [hC, ↓reduceIte, pure_ok_iff] at h5; rcases h5 with ⟨_, rfl⟩; exact ⟨rfl, rfl⟩
  rw [hS5Eq.1, hS5Eq.2, hS4Eq.1, hS4Eq.2]
  rw [hS2Eq.1, hS2Eq.2, hS1Eq.1, hS1Eq.2] at hS3Diff
  exact hS3Diff

/-- Exact `totLock - legLock` preservation through `syncLegMargins`. -/
private theorem syncLegMargins_lock_diff (mData fData slotIdx curSlot : UInt64) (s s' : SvmState)
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8) (hSp : StackRoom s 40)
    (hok : Program.syncLegMargins mData fData slotIdx curSlot s = .ok () s') :
    let lp := Program.legPtrAt fData slotIdx
    (s.readU64 (fData + PflOff.totalLockedMm)).toNat - (s.readU64 (lp + LegOff.lockedMm)).toNat ≤
      (s'.readU64 (fData + PflOff.totalLockedMm)).toNat - (s'.readU64 (lp + LegOff.lockedMm)).toNat := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  unfold Program.syncLegMargins at hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨eff, s1, hEff, hok⟩
  have ⟨hAcc1, hSt1⟩ := legEffectiveQty_spec mData lp eff s s1 (hSp.mono (by omega)) hEff
  have hSp1 := hSt1.room_after (need := 32) hSp
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨newMm0, s2, hMm, hok⟩
  have ⟨_, hAcc2, hSt2⟩ := computeMarginWithFloor_spec eff _ _ _ newMm0 s1 s2 (hSp1.mono (by omega)) hMm
  have hSp2 := hSt2.room_after (need := 16) hSp1
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨newIm0, s3, hIm, hok⟩
  have ⟨_, hAcc3, _⟩ := computeMarginWithFloor_spec eff _ _ _ newIm0 s2 s3 hSp2 hIm
  have hAcc03 : AccMemUnchanged s s3 := (hAcc1.trans hAcc2).trans hAcc3
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, hA, hok⟩; rw [storeU64_ok_iff] at hA; subst sa
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sb, hB, hok⟩; rw [storeU64_ok_iff] at hB; subst sb
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sc, hC, hok⟩; rw [storeU64_ok_iff] at hC; subst sc
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sd, hD, hok⟩; rw [storeU64_ok_iff] at hD; subst sd
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, se, hE, hok⟩; rw [storeU64_ok_iff] at hE; subst se
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sf1, hF, hok⟩; rw [storeU8_ok_iff] at hF; subst sf1
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4, hG, hok⟩; rw [storeU8_ok_iff] at hG
  have hS4Out : memEqOutside s4.mem s3.mem (fun x =>
      inSpan (fData + PflOff.totalMm) 8 x ∨ inSpan (fData + PflOff.totalIm) 8 x ∨
      inSpan (lp + LegOff.cachedMm) 8 x ∨ inSpan (lp + LegOff.cachedIm) 8 x ∨
      inSpan (lp + LegOff.lastRefreshSlot) 8 x ∨ inSpan (lp + LegOff.bankruptMark) 1 x ∨
      inSpan (lp + LegOff.postOracle) 1 x) := by
    subst s4; intro x hx
    rw [mem_writeU8_outside _ _ x _ (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))),
        mem_writeU8_outside _ _ x _ (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
        mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lastRefreshSlot (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
        mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedIm (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
        mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedMm (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
        mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.totalIm (by decide)) (fun h => hx (Or.inr (Or.inl h))),
        mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.totalMm (by decide)) (fun h => hx (Or.inl h))]
  have hS4T : s4.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) := by
    rw [readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx => hS4Out x (by
          rintro (h | h | h | h | h | h | h)
          · exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h
          · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx)
          · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx)
          · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx)
          · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx)
          · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx)),
        hf.memEqOutside_readU64 (R := fun _ => False) (by decide) hAcc03.to_memStackOr (fun _ _ h => h)]
  have hS4L : s4.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) := by
    rw [readU64_eq_of_memEqRange (hNW_L LegOff.lockedMm (by decide)) fun x hx => hS4Out x (by
          rintro (h | h | h | h | h | h | h)
          · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)
          · exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx h),
        hLpV.memEqOutside_readU64 (R := fun _ => False) (by decide) hAcc03.to_memStackOr (fun _ _ h => h)]
  dsimp only
  change (s.readU64 (fData + PflOff.totalLockedMm)).toNat - (s.readU64 (lp + LegOff.lockedMm)).toNat ≤
      (s'.readU64 (fData + PflOff.totalLockedMm)).toNat - (s'.readU64 (lp + LegOff.lockedMm)).toNat
  rw [← hS4T, ← hS4L]
  have hok := bind_loadU64_ok hok
  generalize (if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) != SIDE_FLAT &&
      decide (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) > 0) &&
      decide (newMm0 < s1.readU64 (mData + MktOff.minMm))) = true then
      s1.readU64 (mData + MktOff.minMm) else newMm0) = newMm at hok
  by_cases hGt : s4.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) > newMm
  · simp only [hGt, ↓reduceIte] at hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4a, hStL, hok⟩; rw [storeU64_ok_iff] at hStL; subst s4a
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4b, hSubL, hAddC⟩
    have ⟨hML, _, hRL⟩ := subU64At_step hf (by decide) hSubL
    have ⟨hMC, _, _⟩ := addU64At_step hf (by decide) hAddC
    have hReadL4a : (s4.writeU64 (lp + LegOff.lockedMm) newMm).readU64 (fData + PflOff.totalLockedMm) =
        s4.readU64 (fData + PflOff.totalLockedMm) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
        mem_writeU64_outside_span s4 _ x _ (hNW_L LegOff.lockedMm (by decide)) fun hxL =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxL) (hHdrV.inSpan_sub (by decide) hx)
    have hReadT' : s'.readU64 (fData + PflOff.totalLockedMm) = s4b.readU64 (fData + PflOff.totalLockedMm) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
        hMC x (spanValid_field_disj hf (by decide) (by decide) (by decide) hx)
    have hReadL' : s'.readU64 (lp + LegOff.lockedMm) = newMm := by
      have h1 : s'.readU64 (lp + LegOff.lockedMm) =
          (s4.writeU64 (lp + LegOff.lockedMm) newMm).readU64 (lp + LegOff.lockedMm) :=
        readU64_eq_of_memEqRange (hNW_L LegOff.lockedMm (by decide)) fun x hx => by
          rw [hMC x fun hxC => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hxC),
              hML x fun hxT => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hxT)]
      rw [h1, SvmState.readU64_writeU64_same]
    have hLtN : newMm.toNat < (s4.readU64 (lp + LegOff.lockedMm)).toNat := UInt64.lt_iff_toNat_lt.mp hGt
    have hRelN : (s4.readU64 (lp + LegOff.lockedMm) - newMm).toNat =
        (s4.readU64 (lp + LegOff.lockedMm)).toNat - newMm.toNat := u64_sub_toNat_noWrap (Nat.le_of_lt hLtN)
    rw [hReadL4a, hRelN] at hRL
    rw [hReadT', hReadL']; omega
  · simp only [hGt, ↓reduceIte] at hok
    by_cases hLt : newMm > s4.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)
    · simp only [hLt, ↓reduceIte] at hok
      have hok := bind_loadU64_ok hok
      let need := newMm - s4.readU64 (lp + LegOff.lockedMm)
      let topUp := if need < s4.readU64 (fData + PflOff.capital) then need else s4.readU64 (fData + PflOff.capital)
      have hLtN : (s4.readU64 (lp + LegOff.lockedMm)).toNat < newMm.toNat := UInt64.lt_iff_toNat_lt.mp hLt
      have hNeedN : need.toNat = newMm.toNat - (s4.readU64 (lp + LegOff.lockedMm)).toNat :=
        u64_sub_toNat_noWrap (Nat.le_of_lt hLtN)
      have hTopLeNeed : topUp.toNat ≤ need.toNat := by
        change (if need < s4.readU64 (fData + PflOff.capital) then need else s4.readU64 (fData + PflOff.capital)).toNat ≤ _
        by_cases h : need < s4.readU64 (fData + PflOff.capital)
        · simp only [h, ↓reduceIte]; exact Nat.le_refl _
        · simp only [h, ↓reduceIte]
          have : ¬ need.toNat < (s4.readU64 (fData + PflOff.capital)).toNat := fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt)
          omega
      change (if topUp > 0 then (storeU64 fData PflOff.capital (s4.readU64 (fData + PflOff.capital) - topUp) >>= fun _ => Program.addU64At fData PflOff.totalLockedMm topUp >>= fun _ => storeU64 lp LegOff.lockedMm (s4.readU64 (lp + LegOff.lockedMm) + topUp)) else pure ()) s4 = .ok () s' at hok
      by_cases hPos : topUp > 0
      · simp only [hPos, ↓reduceIte] at hok
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4a, hStC, hok⟩; rw [storeU64_ok_iff] at hStC; subst s4a
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4b, hAddL, hStL⟩; rw [storeU64_ok_iff] at hStL; subst s'
        have ⟨_, _, hRL⟩ := addU64At_step hf (by decide) hAddL
        have hReadT4a : (s4.writeU64 (fData + PflOff.capital) (s4.readU64 (fData + PflOff.capital) - topUp)).readU64 (fData + PflOff.totalLockedMm) =
            s4.readU64 (fData + PflOff.totalLockedMm) :=
          readU64_writeU64_field_disj s4 fData PflOff.totalLockedMm PflOff.capital _ (by decide)
            (by have := hf.off_noWrap (off := PflOff.totalLockedMm) (w := 8) (by decide) (by decide); omega)
            (by have := hf.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide); omega)
        have hReadT' : (s4b.writeU64 (lp + LegOff.lockedMm) (s4.readU64 (lp + LegOff.lockedMm) + topUp)).readU64 (fData + PflOff.totalLockedMm) =
            s4b.readU64 (fData + PflOff.totalLockedMm) :=
          readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
            mem_writeU64_outside_span s4b _ x _ (hNW_L LegOff.lockedMm (by decide)) fun hxL =>
              not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxL) (hHdrV.inSpan_sub (by decide) hx)
        have hAddLNW : (s4.readU64 (lp + LegOff.lockedMm)).toNat + topUp.toNat < 2 ^ 64 := by
          have := newMm.toNat_lt; omega
        rw [hReadT4a] at hRL
        rw [hReadT', SvmState.readU64_writeU64_same, hRL, u64_add_toNat_noWrap hAddLNW]; omega
      · simp only [hPos, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, rfl⟩; exact Nat.le_refl _
    · simp only [hLt, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, rfl⟩; exact Nat.le_refl _

/-- Extra portfolio-collateral bounds on `settleAndRefreshLeg`:
    1. `freeCap1 + totLock1 ≤ freeCap2 + totLock2 + loss` (direct from `kernel_settleAndRefreshLeg_cap_and_entryK`),
    2. `totLock1 - legLock1 ≤ totLock2 - legLock2` (for `liquidation` fee firewall),
    3. `deficitMode ≠ 0 → deficitMode' = 0 → rawBasisLong = 0 ∧ rawBasisShort = 0`. -/
private theorem settleAndRefreshLeg_extra_bounds
    (dData mData fData slotIdx curSlot sf : UInt64)
    (forceHaircut allowBankrupt : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 56)
    (hok : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot forceHaircut allowBankrupt s = .ok sf s') :
    let lp := Program.legPtrAt fData slotIdx
    let side := s.readU8 (lp + LegOff.side)
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let entryK := s.readU64 (lp + LegOff.entryK)
    let kSide := s.readU64 (mData + (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
    let loss := if side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ kSide.toNat < entryK.toNat
      then mulDivCeilSatNat rawB.toNat (entryK.toNat - kSide.toNat) POS_SCALE.toNat else 0
    (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
      (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat + loss ∧
    (s.readU64 (fData + PflOff.totalLockedMm)).toNat - (s.readU64 (lp + LegOff.lockedMm)).toNat ≤
      (s'.readU64 (fData + PflOff.totalLockedMm)).toNat - (s'.readU64 (lp + LegOff.lockedMm)).toNat ∧
    (s.readU8 (mData + MktOff.deficitMode) ≠ 0 → s'.readU8 (mData + MktOff.deficitMode) = 0 →
      s.readU64 (mData + MktOff.rawBasisLong) = 0 ∧ s.readU64 (mData + MktOff.rawBasisShort) = 0) := by
  have hCapBound := (kernel_settleAndRefreshLeg_cap_and_entryK dData mData fData slotIdx curSlot sf forceHaircut allowBankrupt
    s s' hd hm hf hIdx hDM hDF hMF hSp hok).1
  have hMain := kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot sf forceHaircut allowBankrupt
    s s' hd hm hf hIdx hDM hDF hMF hSp hok
  have hDefClear : s.readU8 (mData + MktOff.deficitMode) ≠ 0 → s'.readU8 (mData + MktOff.deficitMode) = 0 →
      s.readU64 (mData + MktOff.rawBasisLong) = 0 ∧ s.readU64 (mData + MktOff.rawBasisShort) = 0 := by
    intro hNe h0
    have hNoOpen := hMain.2.2.2.2.2.2.2.2.2.1
    constructor
    · apply UInt64.toNat_inj.mp; change (s.readU64 (mData + MktOff.rawBasisLong)).toNat = 0
      exact Classical.byContradiction fun hPos => hNoOpen (Or.inl (Nat.pos_of_ne_zero hPos)) hNe h0
    · apply UInt64.toNat_inj.mp; change (s.readU64 (mData + MktOff.rawBasisShort)).toNat = 0
      exact Classical.byContradiction fun hPos => hNoOpen (Or.inr (Nat.pos_of_ne_zero hPos)) hNe h0
  clear hMain
  refine ⟨hCapBound, ?_, hDefClear⟩
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hDisjDLp : spansDisjoint dData DexOff.size lp PflOff.legStride := by
    have hL := legPtrAt_toNat hf hIdx; have : PflOff.size.toNat = 976 := rfl; have : PflOff.legStride.toNat = 104 := rfl
    unfold spansDisjoint at hDF ⊢; dsimp only [lp]
    rcases hDF with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hDisjMLp : spansDisjoint mData MktOff.size lp PflOff.legStride := by
    have hL := legPtrAt_toNat hf hIdx; have : PflOff.size.toNat = 976 := rfl; have : PflOff.legStride.toNat = 104 := rfl
    unfold spansDisjoint at hMF ⊢; dsimp only [lp]
    rcases hMF with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hP2 : ∀ (s1 : SvmState) (posPnl1 sf1 : UInt64),
      StackRoom s1 48 →
      (do
        let posPnl2 ← Program.realizeWinnerPnl dData mData fData posPnl1 curSlot forceHaircut
        storeU64 lp LegOff.posPnl posPnl2
        Program.syncLegMargins mData fData slotIdx curSlot
        return sf1) s1 = .ok sf s' →
      (s1.readU64 (fData + PflOff.totalLockedMm)).toNat - (s1.readU64 (lp + LegOff.lockedMm)).toNat ≤
        (s'.readU64 (fData + PflOff.totalLockedMm)).toNat - (s'.readU64 (lp + LegOff.lockedMm)).toNat := by
    intro s1 posPnl1 sf1 hSp1 h2
    rw [bind_ok_iff] at h2; rcases h2 with ⟨posPnl2, s2, hReal, h2⟩
    have hRSpec := kernel_realizeWinnerPnl_spec dData mData fData posPnl1 curSlot posPnl2 forceHaircut s1 s2 hd hm hf hDM hDF hMF (hSp1.mono (by omega)) hReal
    have hSp2 := hRSpec.2.1.room_after (need := 40) hSp1
    rw [bind_ok_iff] at h2; rcases h2 with ⟨_, s3, hStP, h2⟩; rw [storeU64_ok_iff] at hStP
    rw [bind_ok_iff] at h2; rcases h2 with ⟨_, s4, hSync, hRet⟩
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩
    have hSp3 : StackRoom s3 40 := by rw [hStP]; exact hSp2
    have hSDiff := syncLegMargins_lock_diff mData fData slotIdx curSlot s3 s4 hf hIdx hSp3 hSync
    have hT3 : s3.readU64 (fData + PflOff.totalLockedMm) = s2.readU64 (fData + PflOff.totalLockedMm) := by
      rw [hStP]
      exact readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
        mem_writeU64_outside_span s2 _ x _ (hNW_L LegOff.posPnl (by decide)) fun hxP =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxP) (hHdrV.inSpan_sub (by decide) hx)
    have hL3 : s3.readU64 (lp + LegOff.lockedMm) = s2.readU64 (lp + LegOff.lockedMm) := by
      rw [hStP]
      exact readU64_eq_of_memEqRange (hNW_L LegOff.lockedMm (by decide)) fun x hx =>
        mem_writeU64_outside_span s2 _ x _ (hNW_L LegOff.posPnl (by decide))
          (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)
    have hT2 : s2.readU64 (fData + PflOff.totalLockedMm) = s1.readU64 (fData + PflOff.totalLockedMm) :=
      hf.memEqOutside_readU64 (by decide) hRSpec.1 fun x hx hr => by
        rcases hr with h | h | h | h | h | h | h | h | h
        · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
        · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h
    have hL2 : s2.readU64 (lp + LegOff.lockedMm) = s1.readU64 (lp + LegOff.lockedMm) :=
      hLpV.memEqOutside_readU64 (by decide) hRSpec.1 fun x hx hr => by
        rcases hr with h | h | h | h | h | h | h | h | h
        · exact spanValid_disj_other_acct hLpV hd (by decide) (by decide) (spansDisjoint_symm hDisjDLp) hx h
        · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hDisjMLp) hx h
        · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hDisjMLp) hx h
        · exact spanValid_disj_other_acct hLpV hd (by decide) (by decide) (spansDisjoint_symm hDisjDLp) hx h
        · exact spanValid_disj_other_acct hLpV hd (by decide) (by decide) (spansDisjoint_symm hDisjDLp) hx h
        · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hDisjMLp) hx h
        · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hDisjMLp) hx h
        · exact spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hDisjMLp) hx h
        · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) h)
    dsimp only at hSDiff; rw [hs']; rw [hT3, hL3, hT2, hL2] at hSDiff; exact hSDiff
  have hWrEK : ∀ (st : SvmState) (v : UInt64),
      (st.writeU64 (lp + LegOff.entryK) v).readU64 (fData + PflOff.totalLockedMm) = st.readU64 (fData + PflOff.totalLockedMm) ∧
      (st.writeU64 (lp + LegOff.entryK) v).readU64 (lp + LegOff.lockedMm) = st.readU64 (lp + LegOff.lockedMm) := fun st v =>
    ⟨readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
       mem_writeU64_outside_span st _ x _ (hNW_L LegOff.entryK (by decide)) fun hxE =>
         not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxE) (hHdrV.inSpan_sub (by decide) hx),
     readU64_eq_of_memEqRange (hNW_L LegOff.lockedMm (by decide)) fun x hx =>
       mem_writeU64_outside_span st _ x _ (hNW_L LegOff.entryK (by decide))
         (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)⟩
  unfold Program.settleAndRefreshLeg at hok
  have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  by_cases hOpen : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) != SIDE_FLAT &&
      s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) > 0) = true
  · simp only [hOpen, ↓reduceIte] at hok
    have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
    by_cases hWin : s.readU64 (mData + if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort) >
        s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)
    · simp only [hWin, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨rawG, s1, hMd, hok⟩
      have ⟨_, hAcc1, hSt1⟩ := mulDiv64Sat_spec _ _ POS_SCALE rawG s s1 (hSp.mono (by omega)) (by decide) hMd
      rw [bind_ok_iff] at hok; rcases hok with ⟨pp1, s2, hCred, hok⟩
      have hCSpec := creditSatGain_spec mData _ rawG pp1 s1 s2 hm hCred
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hStE, hok⟩; rw [storeU64_ok_iff] at hStE
      have hSp3 : StackRoom s3 48 := by
        have h1 := hSt1.room_after (need := 48) hSp
        rw [hStE]; change StackRoom s2 48; unfold StackRoom at h1 ⊢; rw [hCSpec.2.2.2.1]; exact h1
      have hDiff2 := hP2 s3 pp1 0 hSp3 hok; rw [hStE] at hDiff2
      have hS2T : s2.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) :=
        (readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
          hCSpec.2.2.2.2 x (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx)).trans
         (hf.memEqOutside_readU64 (R := fun _ => False) (by decide) hAcc1.to_memStackOr (fun _ _ h => h))
      have hS2L : s2.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) :=
        (readU64_eq_of_memEqRange (hNW_L LegOff.lockedMm (by decide)) fun x hx =>
          hCSpec.2.2.2.2 x (spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hDisjMLp) hx)).trans
         (hLpV.memEqOutside_readU64 (R := fun _ => False) (by decide) hAcc1.to_memStackOr (fun _ _ h => h))
      rw [(hWrEK s2 _).1, (hWrEK s2 _).2, hS2T, hS2L] at hDiff2; exact hDiff2
    · simp only [hWin, ↓reduceIte] at hok
      by_cases hLoss : s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK) >
          s.readU64 (mData + if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)
      · simp only [hLoss, ↓reduceIte] at hok
        rw [bind_ok_iff] at hok; rcases hok with ⟨lossU, s1, hMd, hok⟩
        have ⟨_, hAcc1, hSt1⟩ := mulDiv64CeilSat_spec _ _ POS_SCALE lossU s s1 (hSp.mono (by omega)) (by decide) hMd
        rw [bind_ok_iff] at hok; rcases hok with ⟨⟨pp1, sf1⟩, s2, hFw, hok⟩
        have hFwSpec := kernel_settleFirewallLoss_spec dData mData fData lp _ lossU pp1 sf1 allowBankrupt s1 s2
          hd hm hf slotIdx hIdx rfl hDM hDF hMF hFw
        have hFwDiff := settleFirewallLoss_lock_diff dData mData fData lp _ lossU pp1 sf1 allowBankrupt s1 s2
          hd hm hf slotIdx hIdx rfl hDM hDF hMF hFw
        rcases do_if_jp_ok hok with ⟨s2b, hRamp, hok⟩
        have hS2bEq : s2b.stackSp = s2.stackSp ∧
            s2b.readU64 (fData + PflOff.totalLockedMm) = s2.readU64 (fData + PflOff.totalLockedMm) ∧
            s2b.readU64 (lp + LegOff.lockedMm) = s2.readU64 (lp + LegOff.lockedMm) := by
          by_cases hPos : sf1 > 0
          · simp only [hPos, ↓reduceIte, storeU64_ok_iff] at hRamp; subst s2b
            exact ⟨rfl,
              readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
                mem_writeU64_outside_span s2 _ x _ (hNW_M MktOff.lastRampSlot (by decide))
                  (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx),
              readU64_eq_of_memEqRange (hNW_L LegOff.lockedMm (by decide)) fun x hx =>
                mem_writeU64_outside_span s2 _ x _ (hNW_M MktOff.lastRampSlot (by decide))
                  (spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hDisjMLp) hx)⟩
          · simp only [hPos, ↓reduceIte, pure_ok_iff] at hRamp; rcases hRamp with ⟨_, rfl⟩; exact ⟨rfl, rfl, rfl⟩
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hStE, hok⟩; rw [storeU64_ok_iff] at hStE
        have hSp3 : StackRoom s3 48 := by
          have h1 := hSt1.room_after (need := 48) hSp
          rw [hStE]; change StackRoom s2b 48; unfold StackRoom at h1 ⊢; rw [hS2bEq.1, hFwSpec.2.1]; exact h1
        have hDiff2 := hP2 s3 pp1 sf1 hSp3 hok; rw [hStE] at hDiff2
        rw [(hWrEK s2b _).1, (hWrEK s2b _).2, hS2bEq.2.1, hS2bEq.2.2] at hDiff2
        have hS1T := hf.memEqOutside_readU64 (off := PflOff.totalLockedMm) (R := fun _ => False) (by decide) hAcc1.to_memStackOr (fun _ _ h => h)
        have hS1L := hLpV.memEqOutside_readU64 (off := LegOff.lockedMm) (R := fun _ => False) (by decide) hAcc1.to_memStackOr (fun _ _ h => h)
        rw [hS1T, hS1L] at hFwDiff
        exact Nat.le_trans hFwDiff hDiff2
      · simp only [hLoss, ↓reduceIte] at hok
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hStE, hok⟩; rw [storeU64_ok_iff] at hStE
        have hSp3 : StackRoom s3 48 := by rw [hStE]; exact hSp.mono (by omega)
        have hDiff2 := hP2 s3 _ 0 hSp3 hok; rw [hStE] at hDiff2
        rw [(hWrEK s _).1, (hWrEK s _).2] at hDiff2; exact hDiff2
  · simp only [hOpen, Bool.false_eq_true, ↓reduceIte] at hok
    exact hP2 s _ 0 (hSp.mono (by omega)) hok

private theorem inSpan_self_one (p : UInt64) : inSpan p 1 p :=
  ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩

/-! #### 1.2 Shared Account-Kind Separation & Offset Disjointness Lemmas -/

private theorem prog_ne_spl {df : DeploymentFacts} {a : ChainAcct} (hOwn : a.owner = df.percProgId) :
    ¬ a.isInitSplTokenV1 :=
  fun hSpl => not_owned_by_of_isInitSplTokenV1 df.percProgNeSpl hSpl hOwn

/-- Helper: `byteArrayReadU64` equality on a written slot when specific offset is outside `W`. -/
private theorem mkt_read_eq_of_not_in_W
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {sPost : SvmState} {W : UInt64 → Prop} {k : Pubkey} {a1 a2 : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a1)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hSz2 : a2.data.size = a1.data.size)
    (hByte : ∀ i : Nat, i < a1.data.size →
      byteArrayRead a2.data i = sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i))
    (hMem : memEqOutside sPost.mem (serializeTx c metas signers ix progId).mem (MemStackOr W))
    {off : UInt64}
    (hDisj : ∀ b : Nat, b < 8 →
      ¬ W (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat (off.toNat + b))) :
    byteArrayReadU64 a2.data off.toNat = byteArrayReadU64 a1.data off.toNat :=
  Spec.byteArrayReadU64_eq_of_bytes fun b hb =>
    written_slot_frozen_bytes hB hOld hj hkj hnd hSz2 hByte hMem
      (Off := fun i => i = off.toNat + b) (fun _ _ hEq => by subst hEq; exact hDisj b hb) (off.toNat + b) rfl

private abbrev pfl_read_u64_eq_of_not_in_W := @mkt_read_eq_of_not_in_W
private abbrev dex_read_u64_eq_of_not_in_W := @mkt_read_eq_of_not_in_W

private theorem pfl_read_pk_eq_of_not_in_W
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {sPost : SvmState} {W : UInt64 → Prop} {k : Pubkey} {a1 a2 : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a1)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hSz2 : a2.data.size = a1.data.size)
    (hByte : ∀ i : Nat, i < a1.data.size →
      byteArrayRead a2.data i = sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i))
    (hMem : memEqOutside sPost.mem (serializeTx c metas signers ix progId).mem (MemStackOr W))
    {off : UInt64}
    (hDisj : ∀ b : Nat, b < 32 →
      ¬ W (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat (off.toNat + b))) :
    byteArrayReadPubkey a2.data off.toNat = byteArrayReadPubkey a1.data off.toNat :=
  Spec.byteArrayReadPubkey_eq_of_bytes fun b hb =>
    written_slot_frozen_bytes hB hOld hj hkj hnd hSz2 hByte hMem
      (Off := fun i => i = off.toNat + b) (fun _ _ hEq => by subst hEq; exact hDisj b hb) (off.toNat + b) rfl

/-- Helper: any address in `SweepDustFootprint dData mData` lies in `inSpan dData DexOff.size` or `inSpan mData MktOff.size`. -/
private theorem sweepDustFootprint_sub {dData mData x : UInt64}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (h : SweepDustFootprint dData mData x) :
    inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x := by
  rcases h with h | h | h | h | h | h | h
  · exact Or.inr (hm.inSpan_sub (by decide) h)
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inr (hm.inSpan_sub (by decide) h)
  · exact Or.inr (hm.inSpan_sub (by decide) h)
  · exact Or.inr (hm.inSpan_sub (by decide) h)

/-- Helper: any address in `SettleRefreshFootprint dData mData fData slotIdx` lies in `dData`, `mData`, or `fData`. -/
private theorem settleRefreshFootprint_sub {dData mData fData slotIdx x : UInt64}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (h : SettleRefreshFootprint dData mData fData slotIdx x) :
    inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fData PflOff.size x := by
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inl (hd.inSpan_sub (by decide) h)
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
  · exact Or.inr (Or.inr ((syncLegFootprint_sub_pflMut hf hIdx h).subset_pfl hf))

/-- Helper: any address in `FreeLegFootprint fData slotIdx` lies in `inSpan fData PflOff.size`. -/
private theorem freeLegFootprint_sub {fData slotIdx x : UInt64}
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8) (h : FreeLegFootprint fData slotIdx x) :
    inSpan fData PflOff.size x := by
  rcases h with h | h
  · exact hf.inSpan_sub (by decide) h
  · exact legPtrAt_inSpan_pfl hf hIdx h

/-- Helper: `FreeLegFootprint fData slotIdx` is disjoint from `PflBirthFrozenOff` and `matcherCtx`. -/
private theorem freeLegFootprint_disj_pfl_hdr {fData slotIdx : UInt64} {i : Nat}
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8) (hi : i < PflOff.size.toNat)
    (hNotLc : i ≠ PflOff.legCount.toNat) (hInHdr : i < PflOff.headerSize.toNat) :
    ¬ FreeLegFootprint fData slotIdx (fData + UInt64.ofNat i) := by
  rintro (hLc | hLeg)
  · exact byte_not_inSpan_field hf (by decide) hi (by
      have : PflOff.legCount.toNat = 4 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega) hLc
  · have hLp := legPtrAt_toNat hf hIdx
    have hAi : (fData + UInt64.ofNat i).toNat = fData.toNat + i := u64_add_ofNat_toNat_noWrap (by have := hf.2; omega)
    have : PflOff.headerSize.toNat = 144 := rfl
    unfold inSpan at hLeg; rw [hAi, hLp] at hLeg; omega

/-- Helper: `SyncLegFootprint fData slotIdx` is disjoint from `PflBirthFrozenOff` and `matcherCtx`. -/
private theorem syncLegFootprint_disj_pfl_frozen {fData slotIdx : UInt64} {i : Nat}
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8) (hi : i < PflOff.size.toNat)
    (hF : PflBirthFrozenOff i ∨ (PflOff.matcherCtx.toNat ≤ i ∧ i < PflOff.matcherCtx.toNat + 32)) :
    ¬ SyncLegFootprint fData slotIdx (fData + UInt64.ofNat i) := by
  have hDisj : ∀ off w : UInt64, off.toNat + w.toNat ≤ PflOff.size.toNat →
      (i < off.toNat ∨ off.toNat + w.toNat ≤ i) → ¬ inSpan (fData + off) w (fData + UInt64.ofNat i) :=
    fun off w hfit hout => byte_not_inSpan_field hf hfit hi hout
  have hInHdr : i < 144 := by
    rcases hF with h1 | h2
    · unfold PflBirthFrozenOff at h1; omega
    · have : PflOff.matcherCtx.toNat = 112 := rfl; omega
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rintro (hCap | hLock | hMm | hIm | hLeg)
  · exact hDisj PflOff.capital 8 (by decide) (by
      have : PflOff.capital.toNat = 88 := rfl; have : PflOff.matcherCtx.toNat = 112 := rfl
      rcases hF with h1 | h2
      · unfold PflBirthFrozenOff at h1; omega
      · omega) hCap
  · exact hDisj PflOff.totalLockedMm 8 (by decide) (by
      have : PflOff.totalLockedMm.toNat = 16 := rfl; have : PflOff.matcherCtx.toNat = 112 := rfl
      rcases hF with h1 | h2
      · unfold PflBirthFrozenOff at h1; omega
      · omega) hLock
  · exact hDisj PflOff.totalMm 8 (by decide) (by
      have : PflOff.totalMm.toNat = 96 := rfl; have : PflOff.matcherCtx.toNat = 112 := rfl
      rcases hF with h1 | h2
      · unfold PflBirthFrozenOff at h1; omega
      · omega) hMm
  · exact hDisj PflOff.totalIm 8 (by decide) (by
      have : PflOff.totalIm.toNat = 104 := rfl; have : PflOff.matcherCtx.toNat = 112 := rfl
      rcases hF with h1 | h2
      · unfold PflBirthFrozenOff at h1; omega
      · omega) hIm
  · have hLp := legPtrAt_toNat hf hIdx
    have hAi : (fData + UInt64.ofNat i).toNat = fData.toNat + i := u64_add_ofNat_toNat_noWrap (by have := hf.2; omega)
    unfold inSpan at hLeg; rw [hAi, hLp] at hLeg; omega

/-- Helper: `SyncLegFootprint fData slotIdx` and `FreeLegFootprint fData slotIdx` are disjoint from other leg slots. -/
private theorem leg_other_disj_sync_free {fData slotIdx : UInt64} {otherIdx b : Nat}
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hLt : otherIdx < MAX_LEGS.toNat) (hNe : otherIdx ≠ slotIdx.toNat) (hb : b < PflOff.legStride.toNat) :
    ¬ SyncLegFootprint fData slotIdx (fData + UInt64.ofNat (legOffNat otherIdx + b)) ∧
    ¬ FreeLegFootprint fData slotIdx (fData + UInt64.ofNat (legOffNat otherIdx + b)) := by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hOffFit : legOffNat otherIdx + b < PflOff.size.toNat := by
    unfold legOffNat
    have hHdr : PflOff.headerSize.toNat = 144 := rfl
    have hStr : PflOff.legStride.toNat = 104 := rfl
    have hSz : PflOff.size.toNat = 976 := rfl
    have hMax : MAX_LEGS.toNat = 8 := rfl
    rw [hHdr, hStr, hSz]; rw [hMax] at hLt; rw [hStr] at hb
    have : otherIdx * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega)
    omega
  have hGe144 : 144 ≤ legOffNat otherIdx + b := by
    unfold legOffNat; have : PflOff.headerSize.toNat = 144 := rfl; omega
  have hNotLeg : ¬ inSpan (Program.legPtrAt fData slotIdx) PflOff.legStride (fData + UInt64.ofNat (legOffNat otherIdx + b)) := by
    have hLp := legPtrAt_toNat hf hIdx
    have hAi : (fData + UInt64.ofNat (legOffNat otherIdx + b)).toNat = fData.toNat + (legOffNat otherIdx + b) :=
      u64_add_ofNat_toNat_noWrap (by have := hf.2; omega)
    have hHdr : PflOff.headerSize.toNat = 144 := rfl
    have hStr : PflOff.legStride.toNat = 104 := rfl
    rw [show legOffNat otherIdx = 144 + otherIdx * 104 by unfold legOffNat; rw [hHdr, hStr]] at hAi ⊢
    rw [hStr] at hb
    unfold inSpan; rw [hAi, hLp, hStr]
    by_cases hlt : otherIdx < slotIdx.toNat
    · have : (otherIdx + 1) * 104 ≤ slotIdx.toNat * 104 := Nat.mul_le_mul_right 104 (by omega)
      omega
    · have : (slotIdx.toNat + 1) * 104 ≤ otherIdx * 104 := Nat.mul_le_mul_right 104 (by omega)
      omega
  constructor
  · rintro (h | h | h | h | h)
    · exact byte_not_inSpan_field hf (by decide) hOffFit (by have : PflOff.capital.toNat = 88 := rfl; omega) h
    · exact byte_not_inSpan_field hf (by decide) hOffFit (by have : PflOff.totalLockedMm.toNat = 16 := rfl; omega) h
    · exact byte_not_inSpan_field hf (by decide) hOffFit (by have : PflOff.totalMm.toNat = 96 := rfl; omega) h
    · exact byte_not_inSpan_field hf (by decide) hOffFit (by have : PflOff.totalIm.toNat = 104 := rfl; omega) h
    · exact hNotLeg h
  · rintro (h | h)
    · exact byte_not_inSpan_field hf (by decide) hOffFit (by have : PflOff.legCount.toNat = 4 := rfl; omega) h
    · exact hNotLeg h

/-- `SettleRefreshFootprint` excludes untouched DEX byte offsets (`< 96 ∨ ≥ 120`). -/
private theorem settleRefresh_dex_not_in
    {dData mData fData slotIdx : Ptr}
    (hdV : DexPtrValid dData) (hmV : MktPtrValid mData) (hfV : PflPtrValid fData)
    (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjDF : spansDisjoint dData DexOff.size fData PflOff.size)
    {i : Nat} (hi : i < DexOff.size.toNat) (h96 : i < 96 ∨ 120 ≤ i) :
    ¬ SettleRefreshFootprint dData mData fData slotIdx (dData + UInt64.ofNat i) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rintro (h | h | h | h | h | h | h | h | h | h)
  · exact byte_not_inSpan_field hdV (by decide) hi (by have : DexOff.totalInsurance.toNat = 104 := rfl; omega) h
  · exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h)
  · exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h)
  · exact byte_not_inSpan_field hdV (by decide) hi (by have : DexOff.totalCapital.toNat = 96 := rfl; omega) h
  · exact byte_not_inSpan_field hdV (by decide) hi (by have : DexOff.totalResidual.toNat = 112 := rfl; omega) h
  · exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h)
  · exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h)
  · exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h)
  · exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h)
  · exact byte_not_inSpan_other hdV hi hDisjDF.symm ((syncLegFootprint_sub_pflMut hfV hSlotLt h).subset_pfl hfV)

/-- `SettleRefreshFootprint` excludes untouched Market byte offsets (`≠ 5`, outside `[120,128)`, `[176,200)`, `[360,368)`). -/
private theorem settleRefresh_mkt_not_in
    {dData mData fData slotIdx : Ptr}
    (hdV : DexPtrValid dData) (hmV : MktPtrValid mData) (hfV : PflPtrValid fData)
    (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjMF : spansDisjoint mData MktOff.size fData PflOff.size)
    {i : Nat} (hi : i < MktOff.size.toNat)
    (h5 : i ≠ 5) (h120 : i < 120 ∨ 128 ≤ i) (h176 : i < 176 ∨ 200 ≤ i) (h360 : i < 360 ∨ 368 ≤ i) :
    ¬ SettleRefreshFootprint dData mData fData slotIdx (mData + UInt64.ofNat i) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
  rintro (h | h | h | h | h | h | h | h | h | h)
  · exact byte_not_inSpan_other hmV hi hDisjDM (hdV.inSpan_sub (by decide) h)
  · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.insurance.toNat = 184 := rfl; omega) h
  · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.insFronted.toNat = 360 := rfl; omega) h
  · exact byte_not_inSpan_other hmV hi hDisjDM (hdV.inSpan_sub (by decide) h)
  · exact byte_not_inSpan_other hmV hi hDisjDM (hdV.inSpan_sub (by decide) h)
  · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.realizedPool.toNat = 176 := rfl; omega) h
  · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.totalPosPnl.toNat = 192 := rfl; omega) h
  · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.deficitMode.toNat = 5 := rfl; omega) h
  · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.lastRampSlot.toNat = 120 := rfl; omega) h
  · exact byte_not_inSpan_other hmV hi hDisjMF.symm ((syncLegFootprint_sub_pflMut hfV hSlotLt h).subset_pfl hfV)

/-- Any byte `x` in an untouched Market field span is preserved across `SettleRefreshFootprint`. -/
private theorem settleRefresh_mkt_mem_eq
    {dData mData fData slotIdx : Ptr} {s1 s2 : SvmState}
    (hdV : DexPtrValid dData) (hmV : MktPtrValid mData) (hfV : PflPtrValid fData)
    (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hOut : memEqOutside s2.mem s1.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx)))
    {off w : UInt64} (hfit : off.toNat + w.toNat ≤ MktOff.size.toNat) (hw : 0 < w.toNat)
    (hDisj : ∀ i, off.toNat ≤ i → i < off.toNat + w.toNat →
      i ≠ 5 ∧ (i < 120 ∨ 128 ≤ i) ∧ (i < 176 ∨ 200 ≤ i) ∧ (i < 360 ∨ 368 ≤ i))
    {x : UInt64} (hx : inSpan (mData + off) w x) : s2.mem x = s1.mem x := by
  have hxM := hmV.inSpan_sub hfit hx
  have hAdd := (hmV.off_noWrap hfit hw).1
  have hEq : x = mData + UInt64.ofNat (x.toNat - mData.toNat) := UInt64.toNat_inj.mp (by
    rw [u64_add_ofNat_toNat_noWrap (by have := hmV.2; unfold inSpan at hxM; omega)]; unfold inSpan at hxM; omega)
  have hBnd : off.toNat ≤ x.toNat - mData.toNat ∧ x.toNat - mData.toNat < off.toNat + w.toNat := by
    unfold inSpan at hx hxM; rw [hAdd] at hx; omega
  have hD := hDisj (x.toNat - mData.toNat) hBnd.1 hBnd.2
  refine hOut x (fun h => h.elim (fun hSt => by have := hmV.1; unfold inSpan at hxM; omega) fun hSR => ?_)
  rw [hEq] at hSR
  exact settleRefresh_mkt_not_in hdV hmV hfV hSlotLt hDisjDM hDisjMF (by omega) hD.1 hD.2.1 hD.2.2.1 hD.2.2.2 hSR

/-- `SettleRefreshFootprint` never writes `mData.maxFrontBps@6`. -/
private theorem settleRefresh_maxFrontBps_eq
    {dData mData fData slotIdx : Ptr} {s1 s2 : SvmState}
    (hdV : DexPtrValid dData) (hmV : MktPtrValid mData) (hfV : PflPtrValid fData)
    (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hOut : memEqOutside s2.mem s1.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx))) :
    s2.readU16 (mData + MktOff.maxFrontBps) = s1.readU16 (mData + MktOff.maxFrontBps) :=
  readU16_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1
    fun _ hx => settleRefresh_mkt_mem_eq hdV hmV hfV hIdx hDisjDM hDisjMF hOut (by decide) (by decide)
      (fun _ h1 h2 => by have : MktOff.maxFrontBps.toNat = 6 := rfl; have : (2 : UInt64).toNat = 2 := rfl; omega) hx

/-- `SettleRefreshFootprint` never writes `mData.kLong@256` or `mData.kShort@264`. -/
private theorem settleRefresh_mkt_k_eq
    {dData mData fData slotIdx : Ptr} {s1 s2 : SvmState}
    (hdV : DexPtrValid dData) (hmV : MktPtrValid mData) (hfV : PflPtrValid fData)
    (hIdx : slotIdx.toNat < MAX_LEGS.toNat)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hOut : memEqOutside s2.mem s1.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx))) :
    ∀ x, (inSpan (mData + MktOff.kLong) 8 x ∨ inSpan (mData + MktOff.kShort) 8 x) → s2.mem x = s1.mem x :=
  fun _ hx => hx.elim
    (settleRefresh_mkt_mem_eq hdV hmV hfV hIdx hDisjDM hDisjMF hOut (by decide) (by decide)
      (fun _ h1 h2 => by have : MktOff.kLong.toNat = 256 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega))
    (settleRefresh_mkt_mem_eq hdV hmV hfV hIdx hDisjDM hDisjMF hOut (by decide) (by decide)
      (fun _ h1 h2 => by have : MktOff.kShort.toNat = 264 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega))

/-- Unified byte-exclusion bundle for `SettleRefreshFootprint` on `dex`, `mkt`, `pfl` frozen/matcherCtx, and other legs. -/
private theorem settleRefreshFootprint_disj_all
    {dData mData fData slotIdx : Ptr}
    (hdV : DexPtrValid dData) (hmV : MktPtrValid mData) (hfV : PflPtrValid fData)
    (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hDisjMF : spansDisjoint mData MktOff.size fData PflOff.size) :
    let SR := SettleRefreshFootprint dData mData fData slotIdx
    (∀ i, i < DexOff.size.toNat → (i < 96 ∨ 120 ≤ i) → ¬ SR (dData + UInt64.ofNat i)) ∧
    (∀ i, i < MktOff.size.toNat → i ≠ 5 → (i < 120 ∨ 128 ≤ i) → (i < 176 ∨ 200 ≤ i) → (i < 360 ∨ 368 ≤ i) →
      ¬ SR (mData + UInt64.ofNat i)) ∧
    (∀ i, i < PflOff.size.toNat →
      (PflBirthFrozenOff i ∨ (PflOff.matcherCtx.toNat ≤ i ∧ i < PflOff.matcherCtx.toNat + 32)) →
      ¬ SR (fData + UInt64.ofNat i)) ∧
    (∀ otherIdx, otherIdx < MAX_LEGS.toNat → otherIdx ≠ slotIdx.toNat →
      ∀ b, b < PflOff.legStride.toNat → ¬ SR (fData + UInt64.ofNat (legOffNat otherIdx + b))) := by
  refine ⟨fun _ hi h96 => settleRefresh_dex_not_in hdV hmV hfV hSlotLt hDisjDM hDisjDF hi h96,
    fun _ hi h5 h120 h176 h360 => settleRefresh_mkt_not_in hdV hmV hfV hSlotLt hDisjDM hDisjMF hi h5 h120 h176 h360,
    fun i hi hF hS => ?_, fun otherIdx hLt hNe b hb hS => ?_⟩
  · rcases hS with h | h | h | h | h | h | h | h | h | h
    · exact byte_not_inSpan_other hfV hi hDisjDF (hdV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hfV hi hDisjMF (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hfV hi hDisjMF (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hfV hi hDisjDF (hdV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hfV hi hDisjDF (hdV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hfV hi hDisjMF (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hfV hi hDisjMF (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hfV hi hDisjMF (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hfV hi hDisjMF (hmV.inSpan_sub (by decide) h)
    · exact syncLegFootprint_disj_pfl_frozen hfV hSlotLt hi hF h
  · have hOffFit : legOffNat otherIdx + b < PflOff.size.toNat := by
      unfold legOffNat; have hHdr : PflOff.headerSize.toNat = 144 := rfl; have hStr : PflOff.legStride.toNat = 104 := rfl
      have hSz : PflOff.size.toNat = 976 := rfl; have hMax : MAX_LEGS.toNat = 8 := rfl
      rw [hHdr, hStr, hSz]; rw [hMax] at hLt; rw [hStr] at hb
      have : otherIdx * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega); omega
    rcases hS with h | h | h | h | h | h | h | h | h | h
    · exact byte_not_inSpan_other hfV hOffFit hDisjDF (hdV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hfV hOffFit hDisjMF (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hfV hOffFit hDisjMF (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hfV hOffFit hDisjDF (hdV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hfV hOffFit hDisjDF (hdV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hfV hOffFit hDisjMF (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hfV hOffFit hDisjMF (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hfV hOffFit hDisjMF (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hfV hOffFit hDisjMF (hmV.inSpan_sub (by decide) h)
    · exact (leg_other_disj_sync_free hfV hSlotLt hLt hNe hb).1 h

/-! ### Section 1B: Shared Commit-Readback & `ChainStepSummary` Builders -/

/-- Read a `u64` from slot `idx` in a state `s` whose account memory agrees with `serializeTx`. -/
private theorem slot_readU64_of_accUnchanged
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {s : SvmState} {idx : Nat} {a1 : ChainAcct} {sz : UInt64}
    (hB : AgaveTxBounds c metas signers ix) (hi : idx < metas.length)
    (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hA : c.accts (metas[idx]'hi).key = some a1) (hSz : a1.data.size = sz.toNat)
    (hV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)) sz)
    (hOut : memEqOutside s.mem (serializeTx c metas signers ix progId).mem (MemStackOr fun _ => False))
    {off : UInt64} (hfit : off.toNat + 8 ≤ sz.toNat) :
    s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + off) =
      byteArrayReadU64 a1.data off.toNat := by
  rw [hV.memEqOutside_readU64 hfit hOut (fun _ _ h => h)]
  have hR := serializeTx_slot_readU64 c metas signers ix progId hB hi hnd (off := off.toNat)
    (by unfold Chain.acctOrEmpty; rw [hA, hSz]; exact hfit)
  have hOr : c.acctOrEmpty (metas[idx]'hi).key = a1 := by unfold Chain.acctOrEmpty; rw [hA]
  rw [hOr] at hR; simpa [UInt64.ofNat_toNat] using hR

/-- Read a `u8` from slot `idx` in a state `s` whose account memory agrees with `serializeTx`. -/
private theorem slot_readU8_of_accUnchanged
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {s : SvmState} {idx : Nat} {a1 : ChainAcct} {sz : UInt64}
    (hB : AgaveTxBounds c metas signers ix) (hi : idx < metas.length)
    (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hA : c.accts (metas[idx]'hi).key = some a1) (hSz : a1.data.size = sz.toNat)
    (hV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)) sz)
    (hOut : memEqOutside s.mem (serializeTx c metas signers ix progId).mem (MemStackOr fun _ => False))
    {off : UInt64} (hfit : off.toNat + 1 ≤ sz.toNat) :
    s.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + off) =
      byteArrayRead a1.data off.toNat := by
  rw [hV.memEqOutside_readU8 (R := fun _ => False) hfit hOut (fun h => h)]
  have hR := serializeTx_slot_readU8 c metas signers ix progId hB hi hnd (off := off.toNat)
    (by unfold Chain.acctOrEmpty; rw [hA, hSz]; omega)
  have hOr : c.acctOrEmpty (metas[idx]'hi).key = a1 := by unfold Chain.acctOrEmpty; rw [hA]
  rw [hOr] at hR; simpa [UInt64.ofNat_toNat] using hR

/-- Read `lp.lockedMm` from a portfolio slot in a state `s` whose account memory agrees with `serializeTx`. -/
private theorem slot_legLockedMm_eq
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {s : SvmState} {idx : Nat} {pAcct1 : ChainAcct} {slotIdx : UInt64}
    (hB : AgaveTxBounds c metas signers ix) (hi : idx < metas.length)
    (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hP : c.accts (metas[idx]'hi).key = some pAcct1) (hPSz : pAcct1.data.size = PflOff.size.toNat)
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)))
    (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hOut : memEqOutside s.mem (serializeTx c metas signers ix progId).mem (MemStackOr fun _ => False)) :
    (s.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)) slotIdx + LegOff.lockedMm)).toNat =
      (acctLegLockedMm pAcct1 slotIdx.toNat).toNat := by
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hFit : legOffNat slotIdx.toNat + LegOff.lockedMm.toNat + 8 ≤ PflOff.size.toNat := by
    unfold legOffNat; have hHdr : PflOff.headerSize.toNat = 144 := rfl; have hStr : PflOff.legStride.toNat = 104 := rfl
    have hSz : PflOff.size.toNat = 976 := rfl; have hMax : MAX_LEGS.toNat = 8 := rfl; have hLm : LegOff.lockedMm.toNat = 96 := rfl
    rw [hHdr, hStr, hSz, hLm]; rw [hMax] at hSlotLt
    have : slotIdx.toNat * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega); omega
  have hR := serializeTx_slot_readU64 c metas signers ix progId hB hi hnd
    (off := legOffNat slotIdx.toNat + LegOff.lockedMm.toNat) (by unfold Chain.acctOrEmpty; rw [hP, hPSz]; exact hFit)
  have hOr : c.acctOrEmpty (metas[idx]'hi).key = pAcct1 := by unfold Chain.acctOrEmpty; rw [hP]
  rw [hOr] at hR
  have hPtrEq : fData + UInt64.ofNat (legOffNat slotIdx.toNat + LegOff.lockedMm.toNat) = lp + LegOff.lockedMm := by
    apply UInt64.toNat_inj.mp
    have hl := legPtrAt_toNat hfV hSlotLt; have hf2 : fData.toNat + PflOff.size.toNat < 2 ^ 64 := hfV.2
    have hHdr : PflOff.headerSize.toNat = 144 := rfl; have hStr : PflOff.legStride.toNat = 104 := rfl
    have hLm : LegOff.lockedMm.toNat = 96 := rfl
    have hLpN : lp.toNat = fData.toNat + legOffNat slotIdx.toNat := by
      unfold legOffNat; rw [hHdr, hStr]; dsimp only [lp, fData] at hl ⊢; omega
    rw [u64_add_ofNat_toNat_noWrap (by omega), u64_add_toNat_noWrap (by rw [hLpN]; omega), hLpN]; omega
  rw [hLpV.memEqOutside_readU64 (by decide) hOut (fun _ _ h => h), ← hPtrEq, hR]; rfl

private theorem pfl_magic_frozen {b : Nat} (hb : b < 4) : PflBirthFrozenOff (0 + b) := by
  unfold PflBirthFrozenOff; omega

private theorem pfl_off_bounds_dex_own_mat {b : Nat} (hb : b < 32) :
    (PflOff.dex.toNat + b < PflOff.size.toNat ∧ PflBirthFrozenOff (PflOff.dex.toNat + b)) ∧
    (PflOff.owner.toNat + b < PflOff.size.toNat ∧ PflBirthFrozenOff (PflOff.owner.toNat + b)) ∧
    (PflOff.matcherCtx.toNat + b < PflOff.size.toNat ∧ PflOff.matcherCtx.toNat ≤ PflOff.matcherCtx.toNat + b ∧ PflOff.matcherCtx.toNat + b < PflOff.matcherCtx.toNat + 32) := by
  unfold PflBirthFrozenOff
  have : PflOff.dex.toNat = 24 := rfl; have : PflOff.owner.toNat = 56 := rfl
  have : PflOff.matcherCtx.toNat = 112 := rfl; have : PflOff.size.toNat = 976 := rfl; omega

private theorem dex_off_bounds_vb_ins_rew {b : Nat} (hb : b < 8) :
    (DexOff.vaultBalance.toNat + b < DexOff.size.toNat ∧ (DexOff.vaultBalance.toNat + b < 96 ∨ 104 ≤ DexOff.vaultBalance.toNat + b) ∧ (DexOff.vaultBalance.toNat + b < 112 ∨ 120 ≤ DexOff.vaultBalance.toNat + b)) ∧
    (DexOff.totalInsurance.toNat + b < DexOff.size.toNat ∧ (DexOff.totalInsurance.toNat + b < 96 ∨ 104 ≤ DexOff.totalInsurance.toNat + b) ∧ (DexOff.totalInsurance.toNat + b < 112 ∨ 120 ≤ DexOff.totalInsurance.toNat + b)) ∧
    (DexOff.totalRewards.toNat + b < DexOff.size.toNat ∧ (DexOff.totalRewards.toNat + b < 96 ∨ 104 ≤ DexOff.totalRewards.toNat + b) ∧ (DexOff.totalRewards.toNat + b < 112 ∨ 120 ≤ DexOff.totalRewards.toNat + b)) := by
  have : DexOff.vaultBalance.toNat = 88 := rfl; have : DexOff.totalInsurance.toNat = 104 := rfl
  have : DexOff.totalRewards.toNat = 120 := rfl; have : DexOff.size.toNat = 128 := rfl; omega

private theorem off_u64_byte_disj {off a b k : Nat} (h : off + 8 ≤ a ∨ b ≤ off) (hk : k < 8) : off + k < a ∨ b ≤ off + k := by omega

/-- Shared helper: lift a written `Portfolio` slot's frozen bytes into liveness + `dex`/`owner`/`matcherCtx` preservation. -/
private theorem commit_pfl_live_and_fields
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {sPost : SvmState} {W : UInt64 → Prop} {j : Nat} {pAcct1 pAcct2 : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix) (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hP1 : c.accts (metas[j]'hj).key = some pAcct1) (hLiveP1 : isLivePflAcct progId pAcct1)
    (hPOwn2 : pAcct2.owner = pAcct1.owner) (hPSz2 : pAcct2.data.size = pAcct1.data.size)
    (hPByte2 : ∀ k < pAcct1.data.size, byteArrayRead pAcct2.data k = sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat k))
    (hMem : memEqOutside sPost.mem (serializeTx c metas signers ix progId).mem (MemStackOr W))
    (hNotWP : ∀ i, i < PflOff.size.toNat → (PflBirthFrozenOff i ∨ (PflOff.matcherCtx.toNat ≤ i ∧ i < PflOff.matcherCtx.toNat + 32)) →
      ¬ W (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i)) :
    isLivePflAcct progId pAcct2 ∧ acctPflDex pAcct2 = acctPflDex pAcct1 ∧
      acctPflOwner pAcct2 = acctPflOwner pAcct1 ∧ acctPflMatcherCtx pAcct2 = acctPflMatcherCtx pAcct1 := by
  have hPFrozen : ∀ i, PflBirthFrozenOff i → byteArrayRead pAcct2.data i = byteArrayRead pAcct1.data i :=
    written_slot_frozen_bytes hB hP1 hj rfl hnd hPSz2 hPByte2 hMem fun i hi hF =>
      hNotWP i (by rw [hLiveP1.2.1] at hi; exact hi) (Or.inl hF)
  exact ⟨⟨hPOwn2.trans hLiveP1.1, hPSz2.trans hLiveP1.2.1, by
      rw [← hLiveP1.2.2]; unfold acctMagic; exact Spec.byteArrayReadU32_eq_of_bytes fun b hb => hPFrozen (0 + b) (pfl_magic_frozen hb)⟩,
    pfl_read_pk_eq_of_not_in_W hB hP1 hj rfl hnd hPSz2 hPByte2 hMem fun b hb =>
      hNotWP (PflOff.dex.toNat + b) (pfl_off_bounds_dex_own_mat hb).1.1 (Or.inl (pfl_off_bounds_dex_own_mat hb).1.2),
    pfl_read_pk_eq_of_not_in_W hB hP1 hj rfl hnd hPSz2 hPByte2 hMem fun b hb =>
      hNotWP (PflOff.owner.toNat + b) (pfl_off_bounds_dex_own_mat hb).2.1.1 (Or.inl (pfl_off_bounds_dex_own_mat hb).2.1.2),
    pfl_read_pk_eq_of_not_in_W hB hP1 hj rfl hnd hPSz2 hPByte2 hMem fun b hb =>
      hNotWP (PflOff.matcherCtx.toNat + b) (pfl_off_bounds_dex_own_mat hb).2.2.1 (Or.inr (pfl_off_bounds_dex_own_mat hb).2.2.2)⟩

/-- Shared helper: lift a written `Dex` slot's frozen bytes into `DexBirthFrozenOff` + `isLiveDexAcct`. -/
private theorem commit_dex_frozen_live
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {sPost : SvmState} {W : UInt64 → Prop} {j : Nat} {dAcct1 dAcct2 : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix) (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hD1 : c.accts (metas[j]'hj).key = some dAcct1) (hLiveD1 : isLiveDexAcct progId dAcct1)
    (hDOwn2 : dAcct2.owner = dAcct1.owner) (hDSz2 : dAcct2.data.size = dAcct1.data.size)
    (hDByte2 : ∀ k < dAcct1.data.size, byteArrayRead dAcct2.data k = sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat k))
    (hMem : memEqOutside sPost.mem (serializeTx c metas signers ix progId).mem (MemStackOr W))
    (hNotWD : ∀ i, i < DexOff.size.toNat → DexBirthFrozenOff i →
      ¬ W (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i)) :
    (∀ i, DexBirthFrozenOff i → byteArrayRead dAcct2.data i = byteArrayRead dAcct1.data i) ∧ isLiveDexAcct progId dAcct2 := by
  have hDF : ∀ i, DexBirthFrozenOff i → byteArrayRead dAcct2.data i = byteArrayRead dAcct1.data i :=
    written_slot_frozen_bytes hB hD1 hj rfl hnd hDSz2 hDByte2 hMem fun i hi hF => hNotWD i (by rw [hLiveD1.2.1] at hi; exact hi) hF
  exact ⟨hDF, hDOwn2.trans hLiveD1.1, hDSz2.trans hLiveD1.2.1, (dexBirthFrozen_preserves_fields hDF).1.trans hLiveD1.2.2⟩

/-- Shared helper: lift a written `Market` slot's frozen bytes into `MktBirthFrozenOff` + `isLiveMktAcct`. -/
private theorem commit_mkt_frozen_live
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {sPost : SvmState} {W : UInt64 → Prop} {j : Nat} {mAcct1 mAcct2 : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix) (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hM1 : c.accts (metas[j]'hj).key = some mAcct1) (hLiveM1 : isLiveMktAcct progId mAcct1)
    (hMOwn2 : mAcct2.owner = mAcct1.owner) (hMSz2 : mAcct2.data.size = mAcct1.data.size)
    (hMByte2 : ∀ k < mAcct1.data.size, byteArrayRead mAcct2.data k = sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat k))
    (hMem : memEqOutside sPost.mem (serializeTx c metas signers ix progId).mem (MemStackOr W))
    (hNotWM : ∀ i, i < MktOff.size.toNat → MktBirthFrozenOff i →
      ¬ W (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i)) :
    (∀ i, MktBirthFrozenOff i → byteArrayRead mAcct2.data i = byteArrayRead mAcct1.data i) ∧ isLiveMktAcct progId mAcct2 := by
  have hMF : ∀ i, MktBirthFrozenOff i → byteArrayRead mAcct2.data i = byteArrayRead mAcct1.data i :=
    written_slot_frozen_bytes hB hM1 hj rfl hnd hMSz2 hMByte2 hMem fun i hi hF => hNotWM i (by rw [hLiveM1.2.1] at hi; exact hi) hF
  exact ⟨hMF, hMOwn2.trans hLiveM1.1, hMSz2.trans hLiveM1.2.1, (mktBirthFrozen_preserves_fields hMF).1.trans hLiveM1.2.2⟩

/-- Disjointness of two fields inside a `SpanValid` struct from `Nat` range separation. -/
private theorem spanValid_field_disj_nat {base len o1 w1 o2 w2 : UInt64}
    (hV : SpanValid base len)
    (h1 : o1.toNat + w1.toNat ≤ len.toNat) (h2 : o2.toNat + w2.toNat ≤ len.toNat)
    (hDisj : o1.toNat + w1.toNat ≤ o2.toNat ∨ o2.toNat + w2.toNat ≤ o1.toNat)
    {x : UInt64} (hx1 : inSpan (base + o1) w1 x) (hx2 : inSpan (base + o2) w2 x) : False := by
  have hb2 : base.toNat + len.toNat < 2 ^ 64 := hV.2
  have hS := FieldSpan.disjoint_sound (f1 := ⟨o1, w1⟩) (f2 := ⟨o2, w2⟩) (base := base)
    (by unfold FieldSpan.disjoint; dsimp only; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hDisj)
    (by dsimp only; omega) (by dsimp only; omega)
  exact not_inSpan_of_spansDisjoint hS hx2 hx1

/-- Read a `u16` from slot `idx` in a state `s` whose account memory agrees with `serializeTx`. -/
private theorem slot_readU16_of_accUnchanged
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {s : SvmState} {idx : Nat} {a1 : ChainAcct} {sz : UInt64}
    (hB : AgaveTxBounds c metas signers ix) (hi : idx < metas.length)
    (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hA : c.accts (metas[idx]'hi).key = some a1) (hSz : a1.data.size = sz.toNat)
    (hV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)) sz)
    (hOut : memEqOutside s.mem (serializeTx c metas signers ix progId).mem (MemStackOr fun _ => False))
    {off : UInt64} (hfit : off.toNat + 2 ≤ sz.toNat) :
    s.readU16 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + off) =
      byteArrayReadU16 a1.data off.toNat := by
  rw [hV.memEqOutside_readU16 hfit hOut (fun _ _ h => h)]
  have hR := serializeTx_slot_readU16 c metas signers ix progId hB hi hnd (off := off.toNat)
    (by unfold Chain.acctOrEmpty; rw [hA, hSz]; exact hfit)
  have hOr : c.acctOrEmpty (metas[idx]'hi).key = a1 := by unfold Chain.acctOrEmpty; rw [hA]
  rw [hOr] at hR; simpa [UInt64.ofNat_toNat] using hR

/-- Lift SVM-level `SvmMktMaxFrontValid` preservation to chain-level `ChainMktMaxFrontValid` preservation. -/
private theorem chainMktMaxFrontValid_pres_of_svm
    {progId : Pubkey} {mData : Ptr} {s1 s2 : SvmState} {mAcct1 mAcct2 : ChainAcct}
    (hLiveM1 : isLiveMktAcct progId mAcct1)
    (hMax1 : s1.readU16 (mData + MktOff.maxFrontBps) = acctMktMaxFrontBps mAcct1)
    (hFr1  : s1.readU64 (mData + MktOff.insFronted) = acctMktInsFronted mAcct1)
    (hMax2 : acctMktMaxFrontBps mAcct2 = s2.readU16 (mData + MktOff.maxFrontBps))
    (hFr2  : acctMktInsFronted mAcct2 = s2.readU64 (mData + MktOff.insFronted))
    (hSvmPres : SvmMktMaxFrontValid mData s1 → SvmMktMaxFrontValid mData s2) :
    ChainMktMaxFrontValid progId mAcct1 → ChainMktMaxFrontValid progId mAcct2 := fun hC1 _ => by
  have hS1 : SvmMktMaxFrontValid mData s1 := by
    unfold SvmMktMaxFrontValid; rw [hMax1, hFr1]; exact hC1 hLiveM1
  have hS2 := hSvmPres hS1
  unfold SvmMktMaxFrontValid at hS2; rw [hMax2, hFr2]; exact hS2

/-- Lift SVM-level `SvmMktPotMutex` preservation to chain-level `ChainMktPotMutex` preservation. -/
private theorem chainMktPotMutex_pres_of_svm
    {progId : Pubkey} {mData : Ptr} {s1 s2 : SvmState} {mAcct1 mAcct2 : ChainAcct}
    (hLiveM1 : isLiveMktAcct progId mAcct1)
    (hR1 : s1.readU64 (mData + MktOff.realizedPool) = acctMktRealizedPool mAcct1)
    (hF1 : s1.readU64 (mData + MktOff.insFronted) = acctMktInsFronted mAcct1)
    (hR2 : acctMktRealizedPool mAcct2 = s2.readU64 (mData + MktOff.realizedPool))
    (hF2 : acctMktInsFronted mAcct2 = s2.readU64 (mData + MktOff.insFronted))
    (hSvmPres : SvmMktPotMutex mData s1 → SvmMktPotMutex mData s2) :
    ChainMktPotMutex progId mAcct1 → ChainMktPotMutex progId mAcct2 := fun hC1 _ => by
  have hS1 : SvmMktPotMutex mData s1 := by
    unfold SvmMktPotMutex; rw [hR1, hF1]; exact hC1 hLiveM1
  have hS2 := hSvmPres hS1
  unfold SvmMktPotMutex at hS2; rw [hR2, hF2]; exact hS2

/-- Chain-level `ChainMktPotMutex` preservation when neither `realizedPool` nor `insFronted` increases. -/
private theorem chainMktPotMutex_of_le
    {progId : Pubkey} {a1 a2 : ChainAcct}
    (hLive1 : isLiveMktAcct progId a1)
    (hR : (acctMktRealizedPool a2).toNat ≤ (acctMktRealizedPool a1).toNat)
    (hF : (acctMktInsFronted a2).toNat ≤ (acctMktInsFronted a1).toNat) :
    ChainMktPotMutex progId a1 → ChainMktPotMutex progId a2 := fun h _ => by
  have h0 : (0 : UInt64).toNat = 0 := rfl
  rcases h hLive1 with hR0 | hF0
  · left; rw [hR0, h0] at hR; exact UInt64.toNat_inj.mp (by omega)
  · right; rw [hF0, h0] at hF; exact UInt64.toNat_inj.mp (by omega)

/-- Standard 3-conjunct postcondition returned alongside `ChainStepSummary` across Ops 10–17. -/
private abbrev StepSummaryPost (df : DeploymentFacts) (c1 c2 : Chain) (signers : List Pubkey) : Prop :=
  ∃ sum : Spec.ChainStepSummary df c1 c2 signers,
    (∀ m a1, c1.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
      ∃ a2, c2.accts m = some a2 ∧
        (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
    (∀ m a1 a2, c1.accts m = some a1 → c2.accts m = some a2 →
      isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
      acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 →
      ∃ r ∈ sum.settleRecords, r.mktKey = m ∧ 0 < r.shortfall) ∧
    (∀ m a2, c1.accts m = none → c2.accts m = some a2 →
      ¬ isLiveMktAcct df.percProgId a2)

/-- Generic `ChainStepSummary` + 3-conjunct postcondition builder shared across Ops 10–17.
    Automatically discharges `oracleMarkClamped` (via `oracleMarkClamped_of_unchanged`) and
    `AdlScaleBound` inside `MktValueEvent.valid` (via `adlScaleBound_of_invs`)! -/
private theorem mkSummary_Generic
    {df : DeploymentFacts} {c1 c2 : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {WKey : Pubkey → Prop} {mKey : Pubkey} {mAcct1 mAcct2 : ChainAcct}
    (hM1 : c1.accts mKey = some mAcct1) (hM2 : c2.accts mKey = some mAcct2)
    (hLiveM2 : isLiveMktAcct df.percProgId mAcct2)
    (hMFrozen : ∀ i, MktBirthFrozenOff i → byteArrayRead mAcct2.data i = byteArrayRead mAcct1.data i)
    (hMktOracleEq : acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 ∧
      acctMktKLong mAcct2 = acctMktKLong mAcct1 ∧ acctMktKShort mAcct2 = acctMktKShort mAcct1)
    (hExist : ∀ k a, c1.accts k = some a → ¬ WKey k → c2.accts k = some a)
    (hNoNew : ∀ k a, c2.accts k = some a → ¬ WKey k → 0 < a.data.size → c1.accts k = some a)
    (hUnt : ∀ k, ¬ dirtyKeysWithNew c1 metas WKey k → c2.accts k = c1.accts k)
    (hWNotClosed : ∀ k a, WKey k → c1.accts k = some a → ¬ isClosedAcct df.percProgId a)
    (hWNotMkt : ∀ k a, WKey k → k ≠ mKey → (c1.accts k = some a ∨ c2.accts k = some a) → ¬ isLiveMktAcct df.percProgId a)
    (hWNoNewMkt : ∀ k a2, WKey k → c1.accts k = none → c2.accts k = some a2 → ¬ isLiveMktAcct df.percProgId a2)
    (hDexCon : ChainDexConserved df c1 → ChainDexConserved df c2)
    (hDexBirth : ∀ a1 a2, c1.accts df.dexKey = some a1 → c2.accts df.dexKey = some a2 →
      isLiveDexAcct df.percProgId a1 →
      isLiveDexAcct df.percProgId a2 ∧ ∀ i, DexBirthFrozenOff i → byteArrayRead a2.data i = byteArrayRead a1.data i)
    (hWPflGated : ∀ k a1, WKey k → c1.accts k = some a1 → isLivePflAcct df.percProgId a1 →
      ∃ a2, c2.accts k = some a2 ∧ isLivePflAcct df.percProgId a2 ∧
        acctPflOwner a2 = acctPflOwner a1 ∧ acctPflDex a2 = acctPflDex a1 ∧ acctPflMatcherCtx a2 = acctPflMatcherCtx a1)
    (hMktMaxFront : ChainMktMaxFrontValid df.percProgId mAcct1 → ChainMktMaxFrontValid df.percProgId mAcct2)
    (hMktPotMutex : ChainMktPotMutex df.percProgId mAcct1 → ChainMktPotMutex df.percProgId mAcct2)
    (hMktInsStep : ChainMktMaxFrontValid df.percProgId mAcct1 → MktInsStepLaw df.percProgId signers mAcct1 mAcct2)
    (settleRecords : List SettleRecord)
    (hSettleValid : ∀ r ∈ settleRecords, r.valid ∧ r.linkedToChain df.percProgId c1)
    (mktEvents : List MktValueEvent)
    (hSfFromSettle : ∀ e ∈ mktEvents, e.shortfall ≤ (settleRecords.filter (fun r => r.mktKey == e.mktKey)).foldl (fun acc r => acc + r.shortfall) 0)
    (hMktNb : ChainMktNoBankruptcyNoAdl df.percProgId mAcct1 → ChainMktAdlProRataInv df.percProgId mAcct1 →
      ChainMktNoBankruptcyNoAdl df.percProgId mAcct2)
    (hMktAdl : ChainMktNoBankruptcyNoAdl df.percProgId mAcct1 → ChainMktAdlProRataInv df.percProgId mAcct1 →
      ChainMktAdlProRataInv df.percProgId mAcct2)
    (hMktVal : ChainMktNoBankruptcyNoAdl df.percProgId mAcct1 →
      ChainMktAdlProRataInv df.percProgId mAcct1 → ChainMktMaxFrontValid df.percProgId mAcct1 →
      ∃ e : MktValueEvent, (e ∈ mktEvents ∨ e = MktValueEvent.zero mKey) ∧ e.mktKey = mKey ∧
        (e.adlTriggered = true → 0 < e.shortfall) ∧
        (e.haircut + e.frontWriteOff + (acctMktTotalPosPnl mAcct2).toNat + (acctMktRealizedPool mAcct1).toNat +
          (acctMktInsFronted mAcct2).toNat + e.loss =
          (acctMktTotalPosPnl mAcct1).toNat + (acctMktRealizedPool mAcct2).toNat +
            (acctMktInsFronted mAcct1).toNat + e.dust + e.gain + e.shortfall) ∧
        (e.shortfall = 0 → AdlScaleBound mAcct1 →
          (acctMktAdlLong mAcct1).toNat ≤ (acctMktAdlLong mAcct2).toNat ∧
          (acctMktAdlShort mAcct1).toNat ≤ (acctMktAdlShort mAcct2).toNat))
    (hWPflEv : ∀ u pk a1, WKey pk → c1.accts pk = some a1 → isLivePflAcct df.percProgId a1 →
      acctPflDex a1 = df.dexKey → acctPflOwner a1 = u →
      ∃ ev : BoundedStepEvent, BoundedEventValid df u pk c1 c2 signers ev)
    (hMktDef : acctMktDeficitMode mAcct1 = 0 → acctMktDeficitMode mAcct2 ≠ 0 →
      ∃ r ∈ settleRecords, r.mktKey = mKey ∧ 0 < r.shortfall) :
    StepSummaryPost df c1 c2 signers := by
  refine ⟨{
    dexConservedPres := hDexCon
    dirtyKeys := dirtyKeysWithNew c1 metas WKey
    untouchedPres := hUnt
    dexBirthFrozen := hDexBirth
    mktBirthFrozen := fun k a1 a2 h1' h2' hlm1 _ => by
      by_cases hk : WKey k
      · by_cases hkm : k = mKey
        · subst hkm; rw [hM1] at h1'; rw [hM2] at h2'; cases h1'; cases h2'; exact hMFrozen
        · exact absurd hlm1 (hWNotMkt k a1 hk hkm (Or.inl h1'))
      · rw [hExist k a1 h1' hk] at h2'; cases h2'; exact fun _ _ => rfl
    closedAbsorbing := fun k a1 h1' hcl =>
      ⟨a1, hExist k a1 h1' (fun hk => hWNotClosed k a1 hk h1' hcl), hcl⟩
    pflOwnerGated := fun k a1 h1' hlp _ => by
      by_cases hk : WKey k
      · exact hWPflGated k a1 hk h1' hlp
      · exact ⟨a1, hExist k a1 h1' hk, hlp, rfl, rfl, rfl⟩
    mktMaxFrontPres := fun k a1 a2 h1' h2' hMf1 => by
      by_cases hk : WKey k
      · by_cases hkm : k = mKey
        · subst hkm; rw [hM1] at h1'; rw [hM2] at h2'; cases h1'; cases h2'; exact hMktMaxFront hMf1
        · intro hlm; exact absurd hlm (hWNotMkt k a2 hk hkm (Or.inr h2'))
      · rw [hExist k a1 h1' hk] at h2'; cases h2'; exact hMf1
    mktPotMutexPres := fun k a1 a2 h1' h2' hPm1 => by
      by_cases hk : WKey k
      · by_cases hkm : k = mKey
        · subst hkm; rw [hM1] at h1'; rw [hM2] at h2'; cases h1'; cases h2'; exact hMktPotMutex hPm1
        · intro hlm; exact absurd hlm (hWNotMkt k a2 hk hkm (Or.inr h2'))
      · rw [hExist k a1 h1' hk] at h2'; cases h2'; exact hPm1
    mktInsStep := fun k a1 a2 h1' h2' hMf1 => by
      by_cases hk : WKey k
      · by_cases hkm : k = mKey
        · subst hkm; rw [hM1] at h1'; rw [hM2] at h2'; cases h1'; cases h2'; exact hMktInsStep hMf1
        · intro hlm1 _; exact absurd hlm1 (hWNotMkt k a1 hk hkm (Or.inl h1'))
      · rw [hExist k a1 h1' hk] at h2'; cases h2'; exact mktInsStepLaw_of_unchanged rfl rfl
    settleRecords := settleRecords
    settleRecordsValid := hSettleValid
    settleCrossMktIso := fun _ _ bKey _ hnd => hUnt bKey hnd
    oracleMarkClamped := oracleMarkClamped_of_unchanged fun k a1 a2 h1' h2' hlm1 _ => by
      by_cases hk : WKey k
      · by_cases hkm : k = mKey
        · subst hkm; rw [hM1] at h1'; rw [hM2] at h2'; cases h1'; cases h2'; exact hMktOracleEq
        · exact absurd hlm1 (hWNotMkt k a1 hk hkm (Or.inl h1'))
      · rw [hExist k a1 h1' hk] at h2'; cases h2'; exact ⟨rfl, rfl, rfl⟩
    mktEvents := mktEvents
    mktShortfallFromSettle := hSfFromSettle
    mktNoBankruptcyNoAdlPres := fun k a1 a2 h1' h2' hNb hAdl => by
      by_cases hk : WKey k
      · by_cases hkm : k = mKey
        · subst hkm; rw [hM1] at h1'; rw [hM2] at h2'; cases h1'; cases h2'; exact hMktNb hNb hAdl
        · intro hlm; exact absurd hlm (hWNotMkt k a2 hk hkm (Or.inr h2'))
      · rw [hExist k a1 h1' hk] at h2'; cases h2'; exact hNb
    mktAdlProRataPres := fun k a1 a2 h1' h2' hNb hAdl => by
      by_cases hk : WKey k
      · by_cases hkm : k = mKey
        · subst hkm; rw [hM1] at h1'; rw [hM2] at h2'; cases h1'; cases h2'; exact hMktAdl hNb hAdl
        · intro hlm; exact absurd hlm (hWNotMkt k a2 hk hkm (Or.inr h2'))
      · rw [hExist k a1 h1' hk] at h2'; cases h2'; exact hAdl
    mktValueConserved := fun k a1 a2 h1' h2' hlm1 _ _ hNb1 hAdl1 hMf1 => by
      by_cases hk : WKey k
      · by_cases hkm : k = mKey
        · subst hkm; rw [hM1] at h1'; rw [hM2] at h2'; cases h1'; cases h2'
          obtain ⟨e, hMemE, hKeyE, hS1a, hP4, hAdlMono⟩ := hMktVal hNb1 hAdl1 hMf1
          have hBnd2 : AdlScaleBound mAcct2 :=
            adlScaleBound_of_invs hLiveM2 (hMktNb hNb1 hAdl1) (hMktAdl hNb1 hAdl1)
          exact ⟨e, hMemE, hKeyE, hS1a, hP4, fun _ => hBnd2, fun _ => hBnd2, hAdlMono⟩
        · exact absurd hlm1 (hWNotMkt k a1 hk hkm (Or.inl h1'))
      · rw [hExist k a1 h1' hk] at h2'; cases h2'
        exact ⟨MktValueEvent.zero k, Or.inr rfl, rfl, MktValueEvent.zero_valid k a1⟩
    pflBoundedEvent := fun u pk ⟨a1, h1', hlp, hdex, hown⟩ => by
      by_cases hk : WKey pk
      · exact hWPflEv u pk a1 hk h1' hlp hdex hown
      · exact ⟨.noop, ⟨a1, a1, h1', hExist pk a1 h1' hk, hlp, hlp, hdex, hown, rfl, rfl, allLegsBytesEq_refl a1⟩⟩
  }, ?_, ?_, ?_⟩
  · intro m a1 h1' hlm1
    by_cases hm : WKey m
    · by_cases hmm : m = mKey
      · subst hmm; rw [hM1] at h1'; cases h1'; exact ⟨mAcct2, hM2, Or.inl hLiveM2⟩
      · exact absurd hlm1 (hWNotMkt m a1 hm hmm (Or.inl h1'))
    · exact ⟨a1, hExist m a1 h1' hm, Or.inl hlm1⟩
  · intro m a1 a2 h1' h2' hlm1 _ hDef1 hDef2
    by_cases hm : WKey m
    · by_cases hmm : m = mKey
      · subst hmm; rw [hM1] at h1'; rw [hM2] at h2'; cases h1'; cases h2'; exact hMktDef hDef1 hDef2
      · exact absurd hlm1 (hWNotMkt m a1 hm hmm (Or.inl h1'))
    · rw [hExist m a1 h1' hm] at h2'; cases h2'; exact absurd hDef1 hDef2
  · intro m a2 hNone h2' hlm2
    by_cases hm : WKey m
    · exact hWNoNewMkt m a2 hm hNone h2' hlm2
    · rw [hNoNew m a2 h2' hm (by rw [hlm2.2.1]; decide)] at hNone; cases hNone

/-- Helper: `ChainDexConserved` + `dexBirthFrozen` when `WKey` writes no SPL vault and preserves Dex vaultBalance & four-buckets. -/
private theorem dexConserved_and_birth_noSpl
    {df : DeploymentFacts} {c1 c2 : Chain} {WKey : Pubkey → Prop} {dKey : Pubkey} {dAcct1 dAcct2 : ChainAcct}
    (hD1 : c1.accts dKey = some dAcct1) (hD2 : c2.accts dKey = some dAcct2)
    (hLiveD2 : isLiveDexAcct df.percProgId dAcct2)
    (hDFrozen : ∀ i, DexBirthFrozenOff i → byteArrayRead dAcct2.data i = byteArrayRead dAcct1.data i)
    (hValEq : acctDexVaultBalance dAcct2 = acctDexVaultBalance dAcct1)
    (hFourEq : acctDexFourBuckets dAcct2 = acctDexFourBuckets dAcct1)
    (hExist : ∀ k a, c1.accts k = some a → ¬ WKey k → c2.accts k = some a)
    (hWNotSpl : ∀ k a, WKey k → c1.accts k = some a → ¬ a.isInitSplTokenV1)
    (hWNotDex : ∀ k a, WKey k → k ≠ dKey → c1.accts k = some a → ¬ isLiveDexAcct df.percProgId a) :
    (ChainDexConserved df c1 → ChainDexConserved df c2) ∧
    (∀ a1 a2, c1.accts df.dexKey = some a1 → c2.accts df.dexKey = some a2 →
      isLiveDexAcct df.percProgId a1 →
      isLiveDexAcct df.percProgId a2 ∧ ∀ i, DexBirthFrozenOff i → byteArrayRead a2.data i = byteArrayRead a1.data i) := by
  refine ⟨fun ⟨hVt, d, v, hd, hld, hm, hp, h4, hv, hinit, hvm, hvo, hdel, hle⟩ => ?_, fun a1 a2 h1' h2' hld => ?_⟩
  · have hV2 : c2.accts df.vaultTokKey = some v := hExist _ v hv (fun hk => hWNotSpl _ v hk hv hinit)
    by_cases hDEq : df.dexKey = dKey
    · rw [hDEq] at hd; rw [hD1] at hd; cases hd
      have hF := dexBirthFrozen_preserves_fields hDFrozen
      exact ⟨hVt, dAcct2, v, by rw [hDEq]; exact hD2, hLiveD2, hF.2.2.2.2.2.1.trans hm,
        hF.2.2.2.2.2.2.trans hp, by rw [hFourEq, hValEq]; exact h4, hV2, hinit, hvm, hvo, hdel, by rw [hValEq]; exact hle⟩
    · exact ⟨hVt, d, v, hExist _ d hd (fun hk => hWNotDex _ d hk hDEq hd hld), hld, hm, hp, h4, hV2, hinit, hvm, hvo, hdel, hle⟩
  · by_cases hDEq : df.dexKey = dKey
    · rw [hDEq] at h1' h2'; rw [hD1] at h1'; rw [hD2] at h2'; cases h1'; cases h2'; exact ⟨hLiveD2, hDFrozen⟩
    · rw [hExist _ a1 h1' (fun hk => hWNotDex _ a1 hk hDEq h1' hld)] at h2'; cases h2'; exact ⟨hld, fun _ _ => rfl⟩

/-- Specialized `ChainStepSummary` + 3-conjunct builder for `WKey k := k = dKey ∨ k = mKey ∨ k = pKey` (Ops 10, 13, 17). -/
private theorem mkSummary_DMP3
    {df : DeploymentFacts} {c1 c2 : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {dKey mKey pKey : Pubkey} {dAcct1 dAcct2 mAcct1 mAcct2 pAcct1 pAcct2 : ChainAcct}
    (hD1 : c1.accts dKey = some dAcct1) (hD2 : c2.accts dKey = some dAcct2)
    (hM1 : c1.accts mKey = some mAcct1) (hM2 : c2.accts mKey = some mAcct2)
    (hP1 : c1.accts pKey = some pAcct1) (hP2 : c2.accts pKey = some pAcct2)
    (hLiveD1 : isLiveDexAcct df.percProgId dAcct1) (hLiveD2 : isLiveDexAcct df.percProgId dAcct2)
    (hLiveM1 : isLiveMktAcct df.percProgId mAcct1) (hLiveM2 : isLiveMktAcct df.percProgId mAcct2)
    (hLiveP1 : isLivePflAcct df.percProgId pAcct1) (hLiveP2 : isLivePflAcct df.percProgId pAcct2)
    (hDFrozen : ∀ i, DexBirthFrozenOff i → byteArrayRead dAcct2.data i = byteArrayRead dAcct1.data i)
    (hMFrozen : ∀ i, MktBirthFrozenOff i → byteArrayRead mAcct2.data i = byteArrayRead mAcct1.data i)
    (hPDex2 : acctPflDex pAcct2 = acctPflDex pAcct1)
    (hPOwn2 : acctPflOwner pAcct2 = acctPflOwner pAcct1)
    (hPMatch2 : acctPflMatcherCtx pAcct2 = acctPflMatcherCtx pAcct1)
    (hValEq : acctDexVaultBalance dAcct2 = acctDexVaultBalance dAcct1)
    (hFourEq : acctDexFourBuckets dAcct2 = acctDexFourBuckets dAcct1)
    (hMktOracleEq : acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 ∧
      acctMktKLong mAcct2 = acctMktKLong mAcct1 ∧ acctMktKShort mAcct2 = acctMktKShort mAcct1)
    (hExist : ∀ k a, c1.accts k = some a → ¬ (k = dKey ∨ k = mKey ∨ k = pKey) → c2.accts k = some a)
    (hNoNew : ∀ k a, c2.accts k = some a → ¬ (k = dKey ∨ k = mKey ∨ k = pKey) → 0 < a.data.size → c1.accts k = some a)
    (hUnt : ∀ k, ¬ dirtyKeysWithNew c1 metas (fun k => k = dKey ∨ k = mKey ∨ k = pKey) k → c2.accts k = c1.accts k)
    (hMktMaxFront : ChainMktMaxFrontValid df.percProgId mAcct1 → ChainMktMaxFrontValid df.percProgId mAcct2)
    (hMktPotMutex : ChainMktPotMutex df.percProgId mAcct1 → ChainMktPotMutex df.percProgId mAcct2)
    (hMktInsStep : ChainMktMaxFrontValid df.percProgId mAcct1 → MktInsStepLaw df.percProgId signers mAcct1 mAcct2)
    (settleRecords : List SettleRecord)
    (hSettleValid : ∀ r ∈ settleRecords, r.valid ∧ r.linkedToChain df.percProgId c1)
    (mktEvents : List MktValueEvent)
    (hSfFromSettle : ∀ e ∈ mktEvents, e.shortfall ≤ (settleRecords.filter (fun r => r.mktKey == e.mktKey)).foldl (fun acc r => acc + r.shortfall) 0)
    (hMktNb : ChainMktNoBankruptcyNoAdl df.percProgId mAcct1 → ChainMktAdlProRataInv df.percProgId mAcct1 →
      ChainMktNoBankruptcyNoAdl df.percProgId mAcct2)
    (hMktAdl : ChainMktNoBankruptcyNoAdl df.percProgId mAcct1 → ChainMktAdlProRataInv df.percProgId mAcct1 →
      ChainMktAdlProRataInv df.percProgId mAcct2)
    (hMktVal : ChainMktNoBankruptcyNoAdl df.percProgId mAcct1 →
      ChainMktAdlProRataInv df.percProgId mAcct1 → ChainMktMaxFrontValid df.percProgId mAcct1 →
      ∃ e : MktValueEvent, (e ∈ mktEvents ∨ e = MktValueEvent.zero mKey) ∧ e.mktKey = mKey ∧
        (e.adlTriggered = true → 0 < e.shortfall) ∧
        (e.haircut + e.frontWriteOff + (acctMktTotalPosPnl mAcct2).toNat + (acctMktRealizedPool mAcct1).toNat +
          (acctMktInsFronted mAcct2).toNat + e.loss =
          (acctMktTotalPosPnl mAcct1).toNat + (acctMktRealizedPool mAcct2).toNat +
            (acctMktInsFronted mAcct1).toNat + e.dust + e.gain + e.shortfall) ∧
        (e.shortfall = 0 → AdlScaleBound mAcct1 →
          (acctMktAdlLong mAcct1).toNat ≤ (acctMktAdlLong mAcct2).toNat ∧
          (acctMktAdlShort mAcct1).toNat ≤ (acctMktAdlShort mAcct2).toNat))
    (hPflEv : ∀ u, acctPflDex pAcct1 = df.dexKey → acctPflOwner pAcct1 = u →
      ∃ ev : BoundedStepEvent, BoundedEventValid df u pKey c1 c2 signers ev)
    (hMktDef : acctMktDeficitMode mAcct1 = 0 → acctMktDeficitMode mAcct2 ≠ 0 →
      ∃ r ∈ settleRecords, r.mktKey = mKey ∧ 0 < r.shortfall) :
    ∃ sum : Spec.ChainStepSummary df c1 c2 signers,
      (∀ m a1, c1.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, c2.accts m = some a2 ∧ (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c1.accts m = some a1 → c2.accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 →
        ∃ r ∈ sum.settleRecords, r.mktKey = m ∧ 0 < r.shortfall) ∧
      (∀ m a2, c1.accts m = none → c2.accts m = some a2 → ¬ isLiveMktAcct df.percProgId a2) := by
  have ⟨hDC, hDB⟩ := dexConserved_and_birth_noSpl (WKey := fun k => k = dKey ∨ k = mKey ∨ k = pKey)
    hD1 hD2 hLiveD2 hDFrozen hValEq hFourEq hExist
    (fun k a hk h1 => by rcases hk with rfl | rfl | rfl
                         · rw [hD1] at h1; cases h1; exact prog_ne_spl hLiveD1.1
                         · rw [hM1] at h1; cases h1; exact prog_ne_spl hLiveM1.1
                         · rw [hP1] at h1; cases h1; exact prog_ne_spl hLiveP1.1)
    (fun k a hk hne h1 => by rcases hk with rfl | rfl | rfl
                             · exact absurd rfl hne
                             · rw [hM1] at h1; cases h1; exact isLiveMktAcct_not_dex hLiveM1
                             · rw [hP1] at h1; cases h1; exact isLivePflAcct_not_dex hLiveP1)
  exact mkSummary_Generic (WKey := fun k => k = dKey ∨ k = mKey ∨ k = pKey)
    hM1 hM2 hLiveM2 hMFrozen hMktOracleEq hExist hNoNew hUnt
    (fun k a hk h1 => by rcases hk with rfl | rfl | rfl
                         · rw [hD1] at h1; cases h1; exact isLiveDexAcct_not_closed hLiveD1
                         · rw [hM1] at h1; cases h1; exact isLiveMktAcct_not_closed hLiveM1
                         · rw [hP1] at h1; cases h1; exact isLivePflAcct_not_closed hLiveP1)
    (fun k a hk hne hA => by rcases hk with rfl | rfl | rfl <;> rcases hA with h1 | h2
                             · rw [hD1] at h1; cases h1; exact isLiveDexAcct_not_mkt hLiveD1
                             · rw [hD2] at h2; cases h2; exact isLiveDexAcct_not_mkt hLiveD2
                             · exact absurd rfl hne
                             · exact absurd rfl hne
                             · rw [hP1] at h1; cases h1; exact isLivePflAcct_not_mkt hLiveP1
                             · rw [hP2] at h2; cases h2; exact isLivePflAcct_not_mkt hLiveP2)
    (fun k _ hk hNone _ _ => by rcases hk with rfl | rfl | rfl
                                · rw [hD1] at hNone; cases hNone
                                · rw [hM1] at hNone; cases hNone
                                · rw [hP1] at hNone; cases hNone)
    hDC hDB
    (fun k a1 hk h1 hlp => by rcases hk with rfl | rfl | rfl
                              · rw [hD1] at h1; cases h1; exact absurd hlp (isLiveDexAcct_not_pfl hLiveD1)
                              · rw [hM1] at h1; cases h1; exact absurd hlp (isLiveMktAcct_not_pfl hLiveM1)
                              · rw [hP1] at h1; cases h1; exact ⟨pAcct2, hP2, hLiveP2, hPOwn2, hPDex2, hPMatch2⟩)
    hMktMaxFront hMktPotMutex hMktInsStep settleRecords hSettleValid mktEvents hSfFromSettle hMktNb hMktAdl hMktVal
    (fun u pk a1 hk h1 hlp hdex hown => by
      rcases hk with rfl | rfl | rfl
      · rw [hD1] at h1; cases h1; exact absurd hlp (isLiveDexAcct_not_pfl hLiveD1)
      · rw [hM1] at h1; cases h1; exact absurd hlp (isLiveMktAcct_not_pfl hLiveM1)
      · rw [hP1] at h1; cases h1; exact hPflEv u hdex hown)
    hMktDef

/-- Specialized `ChainStepSummary` + 3-conjunct builder for `WKey k := k = dKey ∨ k = mKey ∨ k = pLKey ∨ k = pSKey` (Ops 11, 15). -/
private theorem mkSummary_DMP4
    {df : DeploymentFacts} {c1 c2 : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {dKey mKey pLKey pSKey : Pubkey} {dAcct1 dAcct2 mAcct1 mAcct2 pLAcct1 pLAcct2 pSAcct1 pSAcct2 : ChainAcct}
    (hD1 : c1.accts dKey = some dAcct1) (hD2 : c2.accts dKey = some dAcct2)
    (hM1 : c1.accts mKey = some mAcct1) (hM2 : c2.accts mKey = some mAcct2)
    (hPL1 : c1.accts pLKey = some pLAcct1) (hPL2 : c2.accts pLKey = some pLAcct2)
    (hPS1 : c1.accts pSKey = some pSAcct1) (hPS2 : c2.accts pSKey = some pSAcct2)
    (hLiveD1 : isLiveDexAcct df.percProgId dAcct1) (hLiveD2 : isLiveDexAcct df.percProgId dAcct2)
    (hLiveM1 : isLiveMktAcct df.percProgId mAcct1) (hLiveM2 : isLiveMktAcct df.percProgId mAcct2)
    (hLivePL1 : isLivePflAcct df.percProgId pLAcct1) (hLivePL2 : isLivePflAcct df.percProgId pLAcct2)
    (hLivePS1 : isLivePflAcct df.percProgId pSAcct1) (hLivePS2 : isLivePflAcct df.percProgId pSAcct2)
    (hDFrozen : ∀ i, DexBirthFrozenOff i → byteArrayRead dAcct2.data i = byteArrayRead dAcct1.data i)
    (hMFrozen : ∀ i, MktBirthFrozenOff i → byteArrayRead mAcct2.data i = byteArrayRead mAcct1.data i)
    (hPLDex2 : acctPflDex pLAcct2 = acctPflDex pLAcct1)
    (hPLOwn2 : acctPflOwner pLAcct2 = acctPflOwner pLAcct1)
    (hPLMatch2 : acctPflMatcherCtx pLAcct2 = acctPflMatcherCtx pLAcct1)
    (hPSDex2 : acctPflDex pSAcct2 = acctPflDex pSAcct1)
    (hPSOwn2 : acctPflOwner pSAcct2 = acctPflOwner pSAcct1)
    (hPSMatch2 : acctPflMatcherCtx pSAcct2 = acctPflMatcherCtx pSAcct1)
    (hValEq : acctDexVaultBalance dAcct2 = acctDexVaultBalance dAcct1)
    (hFourEq : acctDexFourBuckets dAcct2 = acctDexFourBuckets dAcct1)
    (hMktOracleEq : acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 ∧
      acctMktKLong mAcct2 = acctMktKLong mAcct1 ∧ acctMktKShort mAcct2 = acctMktKShort mAcct1)
    (hExist : ∀ k a, c1.accts k = some a → ¬ (k = dKey ∨ k = mKey ∨ k = pLKey ∨ k = pSKey) → c2.accts k = some a)
    (hNoNew : ∀ k a, c2.accts k = some a → ¬ (k = dKey ∨ k = mKey ∨ k = pLKey ∨ k = pSKey) → 0 < a.data.size → c1.accts k = some a)
    (hUnt : ∀ k, ¬ dirtyKeysWithNew c1 metas (fun k => k = dKey ∨ k = mKey ∨ k = pLKey ∨ k = pSKey) k → c2.accts k = c1.accts k)
    (hMktMaxFront : ChainMktMaxFrontValid df.percProgId mAcct1 → ChainMktMaxFrontValid df.percProgId mAcct2)
    (hMktPotMutex : ChainMktPotMutex df.percProgId mAcct1 → ChainMktPotMutex df.percProgId mAcct2)
    (hMktInsStep : ChainMktMaxFrontValid df.percProgId mAcct1 → MktInsStepLaw df.percProgId signers mAcct1 mAcct2)
    (settleRecords : List SettleRecord)
    (hSettleValid : ∀ r ∈ settleRecords, r.valid ∧ r.linkedToChain df.percProgId c1)
    (mktEvents : List MktValueEvent)
    (hSfFromSettle : ∀ e ∈ mktEvents, e.shortfall ≤ (settleRecords.filter (fun r => r.mktKey == e.mktKey)).foldl (fun acc r => acc + r.shortfall) 0)
    (hMktNb : ChainMktNoBankruptcyNoAdl df.percProgId mAcct1 → ChainMktAdlProRataInv df.percProgId mAcct1 →
      ChainMktNoBankruptcyNoAdl df.percProgId mAcct2)
    (hMktAdl : ChainMktNoBankruptcyNoAdl df.percProgId mAcct1 → ChainMktAdlProRataInv df.percProgId mAcct1 →
      ChainMktAdlProRataInv df.percProgId mAcct2)
    (hMktVal : ChainMktNoBankruptcyNoAdl df.percProgId mAcct1 →
      ChainMktAdlProRataInv df.percProgId mAcct1 → ChainMktMaxFrontValid df.percProgId mAcct1 →
      ∃ e : MktValueEvent, (e ∈ mktEvents ∨ e = MktValueEvent.zero mKey) ∧ e.mktKey = mKey ∧
        (e.adlTriggered = true → 0 < e.shortfall) ∧
        (e.haircut + e.frontWriteOff + (acctMktTotalPosPnl mAcct2).toNat + (acctMktRealizedPool mAcct1).toNat +
          (acctMktInsFronted mAcct2).toNat + e.loss =
          (acctMktTotalPosPnl mAcct1).toNat + (acctMktRealizedPool mAcct2).toNat +
            (acctMktInsFronted mAcct1).toNat + e.dust + e.gain + e.shortfall) ∧
        (e.shortfall = 0 → AdlScaleBound mAcct1 →
          (acctMktAdlLong mAcct1).toNat ≤ (acctMktAdlLong mAcct2).toNat ∧
          (acctMktAdlShort mAcct1).toNat ≤ (acctMktAdlShort mAcct2).toNat))
    (hPflLEv : ∀ u, acctPflDex pLAcct1 = df.dexKey → acctPflOwner pLAcct1 = u →
      ∃ ev : BoundedStepEvent, BoundedEventValid df u pLKey c1 c2 signers ev)
    (hPflSEv : ∀ u, acctPflDex pSAcct1 = df.dexKey → acctPflOwner pSAcct1 = u →
      ∃ ev : BoundedStepEvent, BoundedEventValid df u pSKey c1 c2 signers ev)
    (hMktDef : acctMktDeficitMode mAcct1 = 0 → acctMktDeficitMode mAcct2 ≠ 0 →
      ∃ r ∈ settleRecords, r.mktKey = mKey ∧ 0 < r.shortfall) :
    ∃ sum : Spec.ChainStepSummary df c1 c2 signers,
      (∀ m a1, c1.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, c2.accts m = some a2 ∧ (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c1.accts m = some a1 → c2.accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 →
        ∃ r ∈ sum.settleRecords, r.mktKey = m ∧ 0 < r.shortfall) ∧
      (∀ m a2, c1.accts m = none → c2.accts m = some a2 → ¬ isLiveMktAcct df.percProgId a2) := by
  have ⟨hDC, hDB⟩ := dexConserved_and_birth_noSpl (WKey := fun k => k = dKey ∨ k = mKey ∨ k = pLKey ∨ k = pSKey)
    hD1 hD2 hLiveD2 hDFrozen hValEq hFourEq hExist
    (fun k a hk h1 => by rcases hk with rfl | rfl | rfl | rfl
                         · rw [hD1] at h1; cases h1; exact prog_ne_spl hLiveD1.1
                         · rw [hM1] at h1; cases h1; exact prog_ne_spl hLiveM1.1
                         · rw [hPL1] at h1; cases h1; exact prog_ne_spl hLivePL1.1
                         · rw [hPS1] at h1; cases h1; exact prog_ne_spl hLivePS1.1)
    (fun k a hk hne h1 => by rcases hk with rfl | rfl | rfl | rfl
                             · exact absurd rfl hne
                             · rw [hM1] at h1; cases h1; exact isLiveMktAcct_not_dex hLiveM1
                             · rw [hPL1] at h1; cases h1; exact isLivePflAcct_not_dex hLivePL1
                             · rw [hPS1] at h1; cases h1; exact isLivePflAcct_not_dex hLivePS1)
  exact mkSummary_Generic (WKey := fun k => k = dKey ∨ k = mKey ∨ k = pLKey ∨ k = pSKey)
    hM1 hM2 hLiveM2 hMFrozen hMktOracleEq hExist hNoNew hUnt
    (fun k a hk h1 => by rcases hk with rfl | rfl | rfl | rfl
                         · rw [hD1] at h1; cases h1; exact isLiveDexAcct_not_closed hLiveD1
                         · rw [hM1] at h1; cases h1; exact isLiveMktAcct_not_closed hLiveM1
                         · rw [hPL1] at h1; cases h1; exact isLivePflAcct_not_closed hLivePL1
                         · rw [hPS1] at h1; cases h1; exact isLivePflAcct_not_closed hLivePS1)
    (fun k a hk hne hA => by rcases hk with rfl | rfl | rfl | rfl <;> rcases hA with h1 | h2
                             · rw [hD1] at h1; cases h1; exact isLiveDexAcct_not_mkt hLiveD1
                             · rw [hD2] at h2; cases h2; exact isLiveDexAcct_not_mkt hLiveD2
                             · exact absurd rfl hne
                             · exact absurd rfl hne
                             · rw [hPL1] at h1; cases h1; exact isLivePflAcct_not_mkt hLivePL1
                             · rw [hPL2] at h2; cases h2; exact isLivePflAcct_not_mkt hLivePL2
                             · rw [hPS1] at h1; cases h1; exact isLivePflAcct_not_mkt hLivePS1
                             · rw [hPS2] at h2; cases h2; exact isLivePflAcct_not_mkt hLivePS2)
    (fun k _ hk hNone _ _ => by rcases hk with rfl | rfl | rfl | rfl
                                · rw [hD1] at hNone; cases hNone
                                · rw [hM1] at hNone; cases hNone
                                · rw [hPL1] at hNone; cases hNone
                                · rw [hPS1] at hNone; cases hNone)
    hDC hDB
    (fun k a1 hk h1 hlp => by rcases hk with rfl | rfl | rfl | rfl
                              · rw [hD1] at h1; cases h1; exact absurd hlp (isLiveDexAcct_not_pfl hLiveD1)
                              · rw [hM1] at h1; cases h1; exact absurd hlp (isLiveMktAcct_not_pfl hLiveM1)
                              · rw [hPL1] at h1; cases h1; exact ⟨pLAcct2, hPL2, hLivePL2, hPLOwn2, hPLDex2, hPLMatch2⟩
                              · rw [hPS1] at h1; cases h1; exact ⟨pSAcct2, hPS2, hLivePS2, hPSOwn2, hPSDex2, hPSMatch2⟩)
    hMktMaxFront hMktPotMutex hMktInsStep settleRecords hSettleValid mktEvents hSfFromSettle hMktNb hMktAdl hMktVal
    (fun u pk a1 hk h1 hlp hdex hown => by
      rcases hk with rfl | rfl | rfl | rfl
      · rw [hD1] at h1; cases h1; exact absurd hlp (isLiveDexAcct_not_pfl hLiveD1)
      · rw [hM1] at h1; cases h1; exact absurd hlp (isLiveMktAcct_not_pfl hLiveM1)
      · rw [hPL1] at h1; cases h1; exact hPflLEv u hdex hown
      · rw [hPS1] at h1; cases h1; exact hPflSEv u hdex hown)
    hMktDef

/-! ===========================================================================
    SECTION 2: OP 14 (`handleStartWindDown`)
    =========================================================================== -/

theorem op14_startWindDown_summary
    (df : DeploymentFacts) {vaultBump : UInt8}
    (_tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (_hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers,
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 →
        ∃ r ∈ sum.settleRecords, r.mktKey = m ∧ 0 < r.shortfall) ∧
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := hB.valid_input df.percProgId
  have hLenS : specs.length = metas.length := txAccSpecs_length c metas signers
  unfold Program.handleStartWindDown at hCall
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨⟨mkt, caller, ixSl, progId⟩, s0, hP, hCall⟩
  obtain ⟨rfl, h2S, rfl, rfl, _, rfl, hnd0, _⟩ := hv.parseStrict2_ok hP
  have h0 : 0 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, hWrtM, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hChkM, hCall⟩
  have hWrtMkt : metaIsWritable metas (metas[0]'h0).key = true :=
    (serializeTx_isWritable_iff c metas signers ix df.percProgId hB h0 hnd0).mp
      ((prog_requireWritable_ok_iff _ sPre sPre).mp hWrtM).1
  obtain ⟨mAcct1, hM1, hMOwn1, hMSz1, hMMag1, (hmV : MktPtrValid _), _, _, _⟩ :=
    requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hChkM
  have hLiveM1 : isLiveMktAcct df.percProgId mAcct1 := ⟨hMOwn1, hMSz1, hMMag1⟩
  let mKey := (metas[0]'h0).key
  let mPtr := accPtr ACC_MEM_LO specs 0
  let mData := AccountView.dataPtr mPtr
  have hCall := bind_loadU8_ok hCall
  have ⟨_, hCall⟩ := bind_require_ok hCall
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨curSlot, s1, hClk, hCall⟩
  have ⟨_, hAcc1, _⟩ := getClockSlot_step curSlot sPre s1 (stackRoom_serializeTx c metas signers ix df.percProgId (by decide)) hClk
  have hCall := bind_loadU64_ok hCall
  have hCall := bind_loadU64_ok hCall
  have hCall := bind_loadU8_ok hCall
  have ⟨_, hCall⟩ := bind_require_ok hCall
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨_, s2, hSt1, hSt2⟩
  rw [storeU8_ok_iff] at hSt1; rw [storeU64_ok_iff] at hSt2; subst s2; subst sPost
  let W : UInt64 → Prop := fun x => inSpan (mData + MktOff.status) 1 x ∨ inSpan (mData + MktOff.windDownSlot) 8 x
  have hMem : memEqOutside ((s1.writeU8 (mData + MktOff.status) STATUS_WINDDOWN).writeU64 (mData + MktOff.windDownSlot) curSlot).mem
      sPre.mem (MemStackOr W) := by
    intro x hx
    rw [mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := MktOff.windDownSlot) (w := 8) (by decide) (by decide)).2.1
          (fun h => hx (Or.inr (Or.inr h))),
        mem_writeU8_outside _ _ x _ (fun h => hx (Or.inr (Or.inl h))),
        hAcc1 x (fun h => hx (Or.inl h))]
  have hOrM : (c.acctOrEmpty mKey).data.size = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hM1]; exact hMSz1
  have ⟨hWSub, hNoHdr⟩ := wSub_and_noHdr_of_subData (progId := df.percProgId) (W := W) (WrittenKey := fun k => k = mKey) hB fun _ hx =>
    ⟨0, h0, MktOff.size, hnd0, rfl, hOrM, hx.elim (hmV.inSpan_sub (by decide)) (hmV.inSpan_sub (by decide))⟩
  obtain ⟨hUnt, hExist, hNoNew⟩ := commitTx_dirty_frame (WrittenKey := fun k => k = mKey) hB hMem hWSub
  obtain ⟨mAcct2, hM2, hMOwn2, hMSz2, _, hMByte2, _, _, _⟩ :=
    commitTx_written_slot_read hB hM1 h0 rfl hnd0 hWrtMkt hMem (hNoHdr 0 h0 hnd0)
  have hMNotStatusOrWd : ∀ i : Nat, i < MktOff.size.toNat →
      i ≠ MktOff.status.toNat → (i < MktOff.windDownSlot.toNat ∨ MktOff.windDownSlot.toNat + 8 ≤ i) →
      ¬ W (mData + UInt64.ofNat i) := by
    intro i hi h1 h2; have h1u : (1 : UInt64).toNat = 1 := rfl; have h8u : (8 : UInt64).toNat = 8 := rfl
    rintro (h | h)
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.status.toNat = 4 := rfl; omega) h
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.windDownSlot.toNat = 96 := rfl; omega) h
  have ⟨hMFrozen, hLiveM2⟩ := commit_mkt_frozen_live hB h0 hnd0 hM1 hLiveM1 hMOwn2 hMSz2 hMByte2 hMem
    fun i hi hF => hMNotStatusOrWd i hi
      (by unfold MktBirthFrozenOff at hF; have : MktOff.status.toNat = 4 := rfl; omega)
      (by unfold MktBirthFrozenOff at hF; have : MktOff.windDownSlot.toNat = 96 := rfl; omega)
  have hMFieldEq : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      (off.toNat + 8 ≤ 4 ∨ 5 ≤ off.toNat) → (off.toNat + 8 ≤ 96 ∨ 104 ≤ off.toNat) →
      byteArrayReadU64 mAcct2.data off.toNat = byteArrayReadU64 mAcct1.data off.toNat :=
    fun off hfit h1 h2 => mkt_read_eq_of_not_in_W hB hM1 h0 rfl hnd0 hMSz2 hMByte2 hMem
      fun b hb => hMNotStatusOrWd (off.toNat + b) (by omega) (by have : MktOff.status.toNat = 4 := rfl; omega)
        (by have : MktOff.windDownSlot.toNat = 96 := rfl; omega)
  have hMDefEq : acctMktDeficitMode mAcct2 = acctMktDeficitMode mAcct1 :=
    written_slot_frozen_bytes hB hM1 h0 rfl hnd0 hMSz2 hMByte2 hMem (Off := fun i => i = MktOff.deficitMode.toNat)
      (fun _ _ hEq => by subst hEq; exact hMNotStatusOrWd _ (by decide) (by decide) (by decide)) _ rfl
  have hMktOracleEq : acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 ∧
      acctMktKLong mAcct2 = acctMktKLong mAcct1 ∧ acctMktKShort mAcct2 = acctMktKShort mAcct1 :=
    ⟨hMFieldEq MktOff.markPrice (by decide) (by decide) (by decide),
     hMFieldEq MktOff.kLong (by decide) (by decide) (by decide),
     hMFieldEq MktOff.kShort (by decide) (by decide) (by decide)⟩
  have hInsEq : acctMktInsurance mAcct2 = acctMktInsurance mAcct1 :=
    hMFieldEq MktOff.insurance (by decide) (by decide) (by decide)
  have hFrEq : acctMktInsFronted mAcct2 = acctMktInsFronted mAcct1 :=
    hMFieldEq MktOff.insFronted (by decide) (by decide) (by decide)
  have hMaxEq : acctMktMaxFrontBps mAcct2 = acctMktMaxFrontBps mAcct1 :=
    (mktBirthFrozen_preserves_fields hMFrozen).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMktMaxFront : ChainMktMaxFrontValid df.percProgId mAcct1 → ChainMktMaxFrontValid df.percProgId mAcct2 :=
    fun hMf _ => by have h1 := hMf hLiveM1; rw [hMaxEq, hFrEq]; exact h1
  exact mkSummary_Generic (WKey := fun k => k = mKey)
    hM1 hM2 hLiveM2 hMFrozen hMktOracleEq hExist hNoNew hUnt
    (fun k a hk h1 => by subst hk; rw [hM1] at h1; cases h1; exact isLiveMktAcct_not_closed hLiveM1)
    (fun _ _ hk hne _ => absurd hk hne)
    (fun k _ hk hNone _ _ => by subst hk; rw [hM1] at hNone; cases hNone)
    (fun ⟨hVt, d, v, hd, hld, hm, hp, h4, hv, hinit, hvm, hvo, hdel, hle⟩ =>
      ⟨hVt, d, v, hExist _ d hd (fun hEq => by rw [hEq, hM1] at hd; cases hd; exact isLiveDexAcct_not_mkt hld hLiveM1),
       hld, hm, hp, h4, hExist _ v hv (fun hEq => by rw [hEq, hM1] at hv; cases hv; exact prog_ne_spl hMOwn1 hinit),
       hinit, hvm, hvo, hdel, hle⟩)
    (fun a1 a2 h1 h2 hld => by
      have hNe : df.dexKey ≠ mKey := fun hEq => by rw [hEq, hM1] at h1; cases h1; exact isLiveDexAcct_not_mkt hld hLiveM1
      rw [hExist _ a1 h1 hNe] at h2; cases h2; exact ⟨hld, fun _ _ => rfl⟩)
    (fun k a1 hk h1 hlp => by subst hk; rw [hM1] at h1; cases h1; exact absurd hlp (isLiveMktAcct_not_pfl hLiveM1))
    hMktMaxFront
    (chainMktPotMutex_of_unchanged hLiveM1 (hMFieldEq MktOff.realizedPool (by decide) (by decide) (by decide)) hFrEq)
    (fun _ => mktInsStepLaw_of_unchanged hInsEq hFrEq)
    [] (fun _ h => by cases h) [] (fun _ h => by cases h)
    (fun hNb _ _ => by
      have hEqs := hNb hLiveM1
      unfold acctMktOiLong acctMktOiShort acctMktRawBasisLong acctMktRawBasisShort acctMktAdlLong acctMktAdlShort at hEqs ⊢
      rw [hMDefEq,
          hMFieldEq MktOff.oiLong (by decide) (by decide) (by decide),
          hMFieldEq MktOff.oiShort (by decide) (by decide) (by decide),
          hMFieldEq MktOff.rawBasisLong (by decide) (by decide) (by decide),
          hMFieldEq MktOff.rawBasisShort (by decide) (by decide) (by decide),
          hMFieldEq MktOff.adlLong (by decide) (by decide) (by decide),
          hMFieldEq MktOff.adlShort (by decide) (by decide) (by decide)]
      exact hEqs)
    (fun _ hAdl _ => by
      have hEqs := hAdl hLiveM1
      unfold acctMktOiLong acctMktOiShort acctMktRawBasisLong acctMktRawBasisShort acctMktAdlLong acctMktAdlShort at hEqs ⊢
      rw [hMFieldEq MktOff.oiLong (by decide) (by decide) (by decide),
          hMFieldEq MktOff.oiShort (by decide) (by decide) (by decide),
          hMFieldEq MktOff.rawBasisLong (by decide) (by decide) (by decide),
          hMFieldEq MktOff.rawBasisShort (by decide) (by decide) (by decide),
          hMFieldEq MktOff.adlLong (by decide) (by decide) (by decide),
          hMFieldEq MktOff.adlShort (by decide) (by decide) (by decide)]
      exact hEqs)
    (fun _ _ _ => ⟨MktValueEvent.zero mKey, Or.inr rfl, rfl, by
      unfold MktValueEvent.zero acctMktTotalPosPnl acctMktRealizedPool acctMktAdlLong acctMktAdlShort; dsimp only
      rw [hMFieldEq MktOff.totalPosPnl (by decide) (by decide) (by decide),
          hMFieldEq MktOff.realizedPool (by decide) (by decide) (by decide), hFrEq,
          hMFieldEq MktOff.adlLong (by decide) (by decide) (by decide),
          hMFieldEq MktOff.adlShort (by decide) (by decide) (by decide)]
      exact ⟨fun h => False.elim (by cases h), by omega, fun _ _ => ⟨Nat.le_refl _, Nat.le_refl _⟩⟩⟩)
    (fun _ pk a1 hk h1 hlp _ _ => by subst hk; rw [hM1] at h1; cases h1; exact absurd hlp (isLiveMktAcct_not_pfl hLiveM1))
    (fun hD1 hD2 => by rw [hMDefEq] at hD2; exact absurd hD1 hD2)

/-! ===========================================================================
    SECTION 3: OP 16 (`handleResolveMarket`)
    =========================================================================== -/

theorem op16_resolveMarket_summary
    (df : DeploymentFacts) {vaultBump : UInt8}
    (_tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (_hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers,
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 →
        ∃ r ∈ sum.settleRecords, r.mktKey = m ∧ 0 < r.shortfall) ∧
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := hB.valid_input df.percProgId
  have hLenS : specs.length = metas.length := txAccSpecs_length c metas signers
  unfold Program.handleResolveMarket at hCall
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨⟨dex, mkt, ixSl, progId⟩, s0, hP, hCall⟩
  obtain ⟨rfl, h2S, rfl, rfl, _, rfl, hnd0, hnd1⟩ := hv.parseStrict2_ok hP
  have h0 : 0 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h1 : 1 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, hWrtD, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, hWrtM, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hChkD, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hChkM, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, hMDexEq, hCall⟩
  have hWrtDex : metaIsWritable metas (metas[0]'h0).key = true :=
    (serializeTx_isWritable_iff c metas signers ix df.percProgId hB h0 hnd0).mp ((prog_requireWritable_ok_iff _ sPre sPre).mp hWrtD).1
  have hWrtMkt : metaIsWritable metas (metas[1]'h1).key = true :=
    (serializeTx_isWritable_iff c metas signers ix df.percProgId hB h1 hnd1).mp ((prog_requireWritable_ok_iff _ sPre sPre).mp hWrtM).1
  obtain ⟨dAcct1, hD1, hLiveD1, (hdV : DexPtrValid _), _, _, _⟩ := requireDexAcct_ok rfl hB h0 hnd0 hChkD
  obtain ⟨mAcct1, hM1, hLiveM1, _, (hmV : MktPtrValid _), _, _, _⟩ := requireMktAcct_ok rfl hB h0 h1 hnd0 hnd1 hChkM hMDexEq
  have hDOwn1 : dAcct1.owner = df.percProgId := hLiveD1.1
  have hDSz1 : dAcct1.data.size = DexOff.size.toNat := hLiveD1.2.1
  have hMOwn1 : mAcct1.owner = df.percProgId := hLiveM1.1
  have hMSz1 : mAcct1.data.size = MktOff.size.toNat := hLiveM1.2.1
  let dKey := (metas[0]'h0).key; let mKey := (metas[1]'h1).key
  let dPtr := accPtr ACC_MEM_LO specs 0; let mPtr := accPtr ACC_MEM_LO specs 1
  let dData := AccountView.dataPtr dPtr; let mData := AccountView.dataPtr mPtr
  have hKeyNeDM : dKey ≠ mKey := txAccSpecs_nonDup_key_ne c metas signers h0 h1 (by decide) hnd0 hnd1
  have hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size :=
    slots_data_disjoint (progId := df.percProgId) hB h0 h1 (by decide) hnd0 hnd1
      (by unfold Chain.acctOrEmpty; rw [hD1, hDSz1]) (by unfold Chain.acctOrEmpty; rw [hM1, hMSz1])
  -- Peel status, zero-OI, resolvedNum/Den/status stores, sweepResolvedDust, log64
  have hCall := bind_loadU8_ok hCall
  have ⟨_, hCall⟩ := bind_require_ok hCall
  have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall
  have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall
  have hCall := bind_loadU64_ok hCall
  have ⟨_, hCall⟩ := bind_require_ok hCall
  have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨_, sa, hSa, hCall⟩; rw [storeU64_ok_iff] at hSa
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨_, sb, hSb, hCall⟩; rw [storeU64_ok_iff] at hSb
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨_, s1, hS1, hCall⟩; rw [storeU8_ok_iff] at hS1
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨_, s2, hSw, hCall⟩
  have hCall := bind_loadU64_ok hCall
  have ⟨hLogMem, _⟩ := log64_spec _ _ _ _ _ s2 sPost hCall
  have hSwSpec := kernel_sweepResolvedDust_spec dData mData s1 s2 hdV hmV hDisjDM hSw
  have hS1Out : memEqOutside s1.mem sPre.mem (fun x =>
      inSpan (mData + MktOff.resolvedNum) 8 x ∨ inSpan (mData + MktOff.resolvedDen) 8 x ∨
      inSpan (mData + MktOff.status) 1 x) := by
    rw [hS1, hSb, hSa]; intro x hx
    rw [mem_writeU8_outside _ _ x _ (fun h => hx (Or.inr (Or.inr h))),
        mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := MktOff.resolvedDen) (w := 8) (by decide) (by decide)).2.1
          (fun h => hx (Or.inr (Or.inl h))),
        mem_writeU64_outside_span _ _ x _ (hmV.off_noWrap (off := MktOff.resolvedNum) (w := 8) (by decide) (by decide)).2.1
          (fun h => hx (Or.inl h))]
  let W : UInt64 → Prop := fun x =>
    SweepDustFootprint dData mData x ∨
    inSpan (mData + MktOff.resolvedNum) 8 x ∨ inSpan (mData + MktOff.resolvedDen) 8 x ∨
    inSpan (mData + MktOff.status) 1 x
  have hMem : memEqOutside sPost.mem sPre.mem (MemStackOr W) := by
    intro x hx; rw [hLogMem]
    rw [hSwSpec.1 x (fun h => hx (Or.inr (Or.inl h))),
        hS1Out x (fun h => hx (Or.inr (Or.inr h)))]
  have hOrD : (c.acctOrEmpty dKey).data.size = DexOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hD1]; exact hDSz1
  have hOrM : (c.acctOrEmpty mKey).data.size = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hM1]; exact hMSz1
  have ⟨hWSub, hNoHdr⟩ := wSub_and_noHdr_of_subData (progId := df.percProgId) (W := W) (WrittenKey := fun k => k = dKey ∨ k = mKey) hB fun _ hx => by
    rcases hx with hSw | h | h | h
    · rcases sweepDustFootprint_sub hdV hmV hSw with hInD | hInM
      · exact ⟨0, h0, DexOff.size, hnd0, Or.inl rfl, hOrD, hInD⟩
      · exact ⟨1, h1, MktOff.size, hnd1, Or.inr rfl, hOrM, hInM⟩
    all_goals exact ⟨1, h1, MktOff.size, hnd1, Or.inr rfl, hOrM, hmV.inSpan_sub (by decide) h⟩
  obtain ⟨hUnt, hExist, hNoNew⟩ := commitTx_dirty_frame (WrittenKey := fun k => k = dKey ∨ k = mKey) hB hMem hWSub
  obtain ⟨dAcct2, hD2, hDOwn2, hDSz2, _, hDByte2, _, hDU64_2, _⟩ :=
    commitTx_written_slot_read hB hD1 h0 rfl hnd0 hWrtDex hMem (hNoHdr 0 h0 hnd0)
  obtain ⟨mAcct2, hM2, hMOwn2, hMSz2, _, hMByte2, _, hMU64_2, _⟩ :=
    commitTx_written_slot_read hB hM1 h1 rfl hnd1 hWrtMkt hMem (hNoHdr 1 h1 hnd1)
  have hNotWD : ∀ i : Nat, i < DexOff.size.toNat → i < 104 → ¬ W (dData + UInt64.ofNat i) := by
    intro i hi hlt hWx; have h8u : (8 : UInt64).toNat = 8 := rfl
    rcases hWx with hSw | h | h | h
    · rcases hSw with h | h | h | h | h | h | h
      · exact byte_not_inSpan_other hdV hi (spansDisjoint_symm hDisjDM) (hmV.inSpan_sub (by decide) h)
      · exact byte_not_inSpan_field hdV (by decide) hi (by have : DexOff.totalResidual.toNat = 112 := rfl; omega) h
      · exact byte_not_inSpan_field hdV (by decide) hi (by have : DexOff.totalInsurance.toNat = 104 := rfl; omega) h
      · exact byte_not_inSpan_field hdV (by decide) hi (by have : DexOff.totalRewards.toNat = 120 := rfl; omega) h
      all_goals exact byte_not_inSpan_other hdV hi (spansDisjoint_symm hDisjDM) (hmV.inSpan_sub (by decide) h)
    all_goals exact byte_not_inSpan_other hdV hi (spansDisjoint_symm hDisjDM) (hmV.inSpan_sub (by decide) h)
  have ⟨hDFrozen, hLiveD2⟩ := commit_dex_frozen_live hB h0 hnd0 hD1 hLiveD1 hDOwn2 hDSz2 hDByte2 hMem
    fun i hi hF => hNotWD i hi (by unfold DexBirthFrozenOff at hF; omega)
  have hNotWM : ∀ i : Nat, i < MktOff.size.toNat →
      i ≠ 4 → (i < 176 ∨ 192 ≤ i) → (i < 272 ∨ 288 ≤ i) → (i < 304 ∨ 312 ≤ i) → (i < 360 ∨ 368 ≤ i) →
      ¬ W (mData + UInt64.ofNat i) := by
    intro i hi h4 h176 h272 h304 h360 hWx; have h1u : (1 : UInt64).toNat = 1 := rfl; have h8u : (8 : UInt64).toNat = 8 := rfl
    rcases hWx with hSw | h1' | h2' | h3'
    · rcases hSw with h | h | h | h | h | h | h
      · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.insFronted.toNat = 360 := rfl; omega) h
      · exact byte_not_inSpan_other hmV hi hDisjDM (hdV.inSpan_sub (by decide) h)
      · exact byte_not_inSpan_other hmV hi hDisjDM (hdV.inSpan_sub (by decide) h)
      · exact byte_not_inSpan_other hmV hi hDisjDM (hdV.inSpan_sub (by decide) h)
      · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.realizedPool.toNat = 176 := rfl; omega) h
      · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.insurance.toNat = 184 := rfl; omega) h
      · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.rewardAccrued.toNat = 304 := rfl; omega) h
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.resolvedNum.toNat = 272 := rfl; omega) h1'
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.resolvedDen.toNat = 280 := rfl; omega) h2'
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.status.toNat = 4 := rfl; omega) h3'
  have ⟨hMFrozen, hLiveM2⟩ := commit_mkt_frozen_live hB h1 hnd1 hM1 hLiveM1 hMOwn2 hMSz2 hMByte2 hMem
    fun i hi hF => hNotWM i hi (by unfold MktBirthFrozenOff at hF; omega) (by unfold MktBirthFrozenOff at hF; omega)
      (by unfold MktBirthFrozenOff at hF; omega) (by unfold MktBirthFrozenOff at hF; omega)
      (by unfold MktBirthFrozenOff at hF; omega)
  have hMFieldEq : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      (off.toNat + 8 ≤ 4 ∨ 5 ≤ off.toNat) → (off.toNat + 8 ≤ 176 ∨ 192 ≤ off.toNat) →
      (off.toNat + 8 ≤ 272 ∨ 288 ≤ off.toNat) → (off.toNat + 8 ≤ 304 ∨ 312 ≤ off.toNat) →
      (off.toNat + 8 ≤ 360 ∨ 368 ≤ off.toNat) →
      byteArrayReadU64 mAcct2.data off.toNat = byteArrayReadU64 mAcct1.data off.toNat :=
    fun off hfit h4 h176 h272 h304 h360 => mkt_read_eq_of_not_in_W hB hM1 h1 rfl hnd1 hMSz2 hMByte2 hMem
      fun b hb => hNotWM (off.toNat + b) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hMDefEq : acctMktDeficitMode mAcct2 = acctMktDeficitMode mAcct1 :=
    written_slot_frozen_bytes hB hM1 h1 rfl hnd1 hMSz2 hMByte2 hMem (Off := fun i => i = MktOff.deficitMode.toNat)
      (fun _ _ hEq => by subst hEq; exact hNotWM _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _ rfl
  -- Readback of DEX buckets & Market realizedPool/insurance/insFronted/status across sPre → s1 → s2 → sPost
  have hS1D : ∀ off : UInt64, off.toNat + 8 ≤ DexOff.size.toNat → s1.readU64 (dData + off) = sPre.readU64 (dData + off) := by
    intro off hfit
    exact readU64_eq_of_memEqRange (hdV.off_noWrap hfit (by decide)).2.1 fun x hx =>
      hS1Out x (by rintro (h | h | h)
                   · exact spanValid_disj_other_acct hdV hmV hfit (by decide) hDisjDM hx h
                   · exact spanValid_disj_other_acct hdV hmV hfit (by decide) hDisjDM hx h
                   · exact spanValid_disj_other_acct hdV hmV hfit (by decide) hDisjDM hx h)
  have hS1M : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      (off.toNat + 8 ≤ 4 ∨ 5 ≤ off.toNat) → (off.toNat + 8 ≤ 272 ∨ 288 ≤ off.toNat) →
      s1.readU64 (mData + off) = sPre.readU64 (mData + off) := fun off hfit h4 h272 =>
    readU64_eq_of_memEqRange (hmV.off_noWrap hfit (by decide)).2.1 fun x hx =>
      hS1Out x (by rintro (h | h | h)
                   · exact spanValid_field_disj_nat hmV hfit (by decide) (by have : MktOff.resolvedNum.toNat = 272 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega) hx h
                   · exact spanValid_field_disj_nat hmV hfit (by decide) (by have : MktOff.resolvedDen.toNat = 280 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega) hx h
                   · exact spanValid_field_disj_nat hmV hfit (by decide) (by have : MktOff.status.toNat = 4 := rfl; have : (8 : UInt64).toNat = 8 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega) hx h)
  have hPreD : ∀ off : UInt64, off.toNat + 8 ≤ DexOff.size.toNat →
      sPre.readU64 (dData + off) = byteArrayReadU64 dAcct1.data off.toNat := fun off hfit =>
    slot_readU64_of_accUnchanged hB h0 hnd0 hD1 hDSz1 hdV (fun _ _ => rfl) hfit
  have hPreM : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      sPre.readU64 (mData + off) = byteArrayReadU64 mAcct1.data off.toNat := fun off hfit =>
    slot_readU64_of_accUnchanged hB h1 hnd1 hM1 hMSz1 hmV (fun _ _ => rfl) hfit
  have hPostD : ∀ off : UInt64, off.toNat + 8 ≤ DexOff.size.toNat →
      byteArrayReadU64 dAcct2.data off.toNat = s2.readU64 (dData + off) := fun off hfit => by
    have hR := hDU64_2 off.toNat (by rw [hDSz1]; exact hfit)
    rw [UInt64.ofNat_toNat] at hR; rw [hR]
    exact readU64_eq_of_memEqRange (hdV.off_noWrap hfit (by decide)).2.1 (fun x _ => by rw [hLogMem])
  have hPostM : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      byteArrayReadU64 mAcct2.data off.toNat = s2.readU64 (mData + off) := fun off hfit => by
    have hR := hMU64_2 off.toNat (by rw [hMSz1]; exact hfit)
    rw [UInt64.ofNat_toNat] at hR; rw [hR]
    exact readU64_eq_of_memEqRange (hmV.off_noWrap hfit (by decide)).2.1 (fun x _ => by rw [hLogMem])
  have hMax1_s1 : s1.readU16 (mData + MktOff.maxFrontBps) = acctMktMaxFrontBps mAcct1 := by
    have hEq := readU16_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1
      fun x hx => hS1Out x (by rintro (h | h | h)
                               · exact spanValid_field_disj_nat hmV (by decide) (by decide) (by decide) hx h
                               · exact spanValid_field_disj_nat hmV (by decide) (by decide) (by decide) hx h
                               · exact spanValid_field_disj_nat hmV (by decide) (by decide) (by decide) hx h)
    rw [hEq]
    exact slot_readU16_of_accUnchanged hB h1 hnd1 hM1 hMSz1 hmV (fun _ _ => rfl) (by decide)
  have hMax2_s2 : acctMktMaxFrontBps mAcct2 = s2.readU16 (mData + MktOff.maxFrontBps) := by
    have hMaxEq : acctMktMaxFrontBps mAcct2 = acctMktMaxFrontBps mAcct1 :=
      (mktBirthFrozen_preserves_fields hMFrozen).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hMaxEq, ← hMax1_s1]
    symm
    exact readU16_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1
      fun x hx => hSwSpec.1 x (by rintro (h | h | h | h | h | h | h)
                                  · exact spanValid_field_disj_nat hmV (by decide) (by decide) (by decide) hx h
                                  · exact spanValid_disj_other_acct hmV hdV (by decide) (by decide) hDisjDM.symm hx h
                                  · exact spanValid_disj_other_acct hmV hdV (by decide) (by decide) hDisjDM.symm hx h
                                  · exact spanValid_disj_other_acct hmV hdV (by decide) (by decide) hDisjDM.symm hx h
                                  · exact spanValid_field_disj_nat hmV (by decide) (by decide) (by decide) hx h
                                  · exact spanValid_field_disj_nat hmV (by decide) (by decide) (by decide) hx h
                                  · exact spanValid_field_disj_nat hmV (by decide) (by decide) (by decide) hx h)
  have hAuth_s1 : readPubkey s1 (mData + MktOff.insuranceAuth) = acctMktInsuranceAuth mAcct1 := by
    have hEq := readPubkey_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.insuranceAuth) (w := 32) (by decide) (by decide)).2.1
      fun x hx => hS1Out x (by rintro (h | h | h)
                               · exact spanValid_field_disj_nat hmV (by decide) (by decide) (by decide) hx h
                               · exact spanValid_field_disj_nat hmV (by decide) (by decide) (by decide) hx h
                               · exact spanValid_field_disj_nat hmV (by decide) (by decide) (by decide) hx h)
    rw [hEq]
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.insuranceAuth.toNat)
      (by unfold Chain.acctOrEmpty; rw [hM1, hMSz1]; decide)
    have hOr : c.acctOrEmpty (metas[1]'h1).key = mAcct1 := by unfold Chain.acctOrEmpty; rw [hM1]
    have hOf : UInt64.ofNat MktOff.insuranceAuth.toNat = MktOff.insuranceAuth := rfl
    rw [hOr, hOf] at hR; unfold acctMktInsuranceAuth; exact hR
  have hStRes2 : acctMktStatus mAcct2 = STATUS_RESOLVED := by
    unfold acctMktStatus
    rw [hMByte2 MktOff.status.toNat (by rw [hMSz1]; decide)]
    have hOff : UInt64.ofNat MktOff.status.toNat = MktOff.status := rfl
    rw [hOff, hLogMem, hSwSpec.1 _ (by
      rintro (h | h | h | h | h | h | h)
      · exact byte_not_inSpan_field hmV (by decide) (by decide) (by decide) h
      · exact byte_not_inSpan_other hmV (by decide) hDisjDM (hdV.inSpan_sub (by decide) h)
      · exact byte_not_inSpan_other hmV (by decide) hDisjDM (hdV.inSpan_sub (by decide) h)
      · exact byte_not_inSpan_other hmV (by decide) hDisjDM (hdV.inSpan_sub (by decide) h)
      · exact byte_not_inSpan_field hmV (by decide) (by decide) (by decide) h
      · exact byte_not_inSpan_field hmV (by decide) (by decide) (by decide) h
      · exact byte_not_inSpan_field hmV (by decide) (by decide) (by decide) h), hS1]
    simp [SvmState.writeU8]
  have hMktMaxFront : ChainMktMaxFrontValid df.percProgId mAcct1 → ChainMktMaxFrontValid df.percProgId mAcct2 :=
    chainMktMaxFrontValid_pres_of_svm hLiveM1 hMax1_s1
      (by rw [hS1M MktOff.insFronted (by decide) (by decide) (by decide), hPreM MktOff.insFronted (by decide)]; rfl)
      hMax2_s2 (hPostM MktOff.insFronted (by decide))
      hSwSpec.2.2.2.2.2.2.2.2.2.2
  have hMktPotMutex : ChainMktPotMutex df.percProgId mAcct1 → ChainMktPotMutex df.percProgId mAcct2 :=
    chainMktPotMutex_pres_of_svm hLiveM1
      (by rw [hS1M MktOff.realizedPool (by decide) (by decide) (by decide), hPreM MktOff.realizedPool (by decide)]; rfl)
      (by rw [hS1M MktOff.insFronted (by decide) (by decide) (by decide), hPreM MktOff.insFronted (by decide)]; rfl)
      (hPostM MktOff.realizedPool (by decide)) (hPostM MktOff.insFronted (by decide))
      (svmMktPotMutex_of_le (by have := hSwSpec.2.2.2.1; omega) (by have := hSwSpec.2.2.2.2.1; omega))
  let dust := (acctMktRealizedPool mAcct1).toNat - (acctMktRealizedPool mAcct2).toNat
  let frontWriteOff := (acctMktInsFronted mAcct1).toNat - (acctMktInsFronted mAcct2).toNat
  let ev : MktValueEvent := ⟨mKey, 0, 0, 0, 0, dust, false, 0, frontWriteOff⟩
  have hEvValid : (ev.adlTriggered = true → 0 < ev.shortfall) ∧
      ev.haircut + ev.frontWriteOff + (acctMktTotalPosPnl mAcct2).toNat + (acctMktRealizedPool mAcct1).toNat +
        (acctMktInsFronted mAcct2).toNat + ev.loss =
        (acctMktTotalPosPnl mAcct1).toNat + (acctMktRealizedPool mAcct2).toNat +
          (acctMktInsFronted mAcct1).toNat + ev.dust + ev.gain + ev.shortfall := by
    dsimp only [ev, dust, frontWriteOff]
    have hDust := hSwSpec.2.2.2.1
    rw [hS1M MktOff.realizedPool (by decide) (by decide) (by decide), hPreM MktOff.realizedPool (by decide)] at hDust
    have hFrWo := hSwSpec.2.2.2.2.1
    rw [hS1M MktOff.insFronted (by decide) (by decide) (by decide), hPreM MktOff.insFronted (by decide)] at hFrWo
    have hR2 : (acctMktRealizedPool mAcct2).toNat = (s2.readU64 (mData + MktOff.realizedPool)).toNat := by
      unfold acctMktRealizedPool; rw [hPostM MktOff.realizedPool (by decide)]
    have hF2 : (acctMktInsFronted mAcct2).toNat = (s2.readU64 (mData + MktOff.insFronted)).toNat := by
      unfold acctMktInsFronted; rw [hPostM MktOff.insFronted (by decide)]
    have hPeq : acctMktTotalPosPnl mAcct2 = acctMktTotalPosPnl mAcct1 :=
      hMFieldEq MktOff.totalPosPnl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact ⟨fun h => False.elim (by cases h), by rw [hPeq, hR2, hF2]; unfold acctMktRealizedPool acctMktInsFronted; omega⟩
  have hCapEq : acctDexTotalCapital dAcct2 = acctDexTotalCapital dAcct1 :=
    dex_read_u64_eq_of_not_in_W hB hD1 h0 rfl hnd0 hDSz2 hDByte2 hMem fun b hb =>
      hNotWD (DexOff.totalCapital.toNat + b)
        (by have : DexOff.totalCapital.toNat = 96 := rfl; have : DexOff.size.toNat = 128 := rfl; omega)
        (by have : DexOff.totalCapital.toNat = 96 := rfl; omega)
  have hValEq : acctDexVaultBalance dAcct2 = acctDexVaultBalance dAcct1 :=
    dex_read_u64_eq_of_not_in_W hB hD1 h0 rfl hnd0 hDSz2 hDByte2 hMem fun b hb =>
      hNotWD (DexOff.vaultBalance.toNat + b)
        (by have : DexOff.vaultBalance.toNat = 88 := rfl; have : DexOff.size.toNat = 128 := rfl; omega)
        (by have : DexOff.vaultBalance.toNat = 88 := rfl; omega)
  have hFourEq : acctDexFourBuckets dAcct2 = acctDexFourBuckets dAcct1 := by
    have hSw3 := hSwSpec.2.2.1
    rw [hS1D DexOff.totalInsurance (by decide), hS1D DexOff.totalResidual (by decide),
        hS1D DexOff.totalRewards (by decide), hPreD DexOff.totalInsurance (by decide),
        hPreD DexOff.totalResidual (by decide), hPreD DexOff.totalRewards (by decide)] at hSw3
    unfold acctDexFourBuckets; rw [hCapEq]
    unfold acctDexTotalInsurance acctDexTotalResidual acctDexTotalRewards
    rw [hPostD DexOff.totalInsurance (by decide), hPostD DexOff.totalResidual (by decide),
        hPostD DexOff.totalRewards (by decide)]; omega
  have hMktOracleEq : acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 ∧
      acctMktKLong mAcct2 = acctMktKLong mAcct1 ∧ acctMktKShort mAcct2 = acctMktKShort mAcct1 :=
    ⟨hMFieldEq MktOff.markPrice (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     hMFieldEq MktOff.kLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     hMFieldEq MktOff.kShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  have ⟨hDC, hDB⟩ := dexConserved_and_birth_noSpl (WKey := fun k => k = dKey ∨ k = mKey)
    hD1 hD2 hLiveD2 hDFrozen hValEq hFourEq hExist
    (fun k a hk h1' => by rcases hk with rfl | rfl
                          · rw [hD1] at h1'; cases h1'; exact prog_ne_spl hDOwn1
                          · rw [hM1] at h1'; cases h1'; exact prog_ne_spl hMOwn1)
    (fun k a hk hne h1' => by rcases hk with rfl | rfl
                              · exact absurd rfl hne
                              · rw [hM1] at h1'; cases h1'; exact isLiveMktAcct_not_dex hLiveM1)
  exact mkSummary_Generic (WKey := fun k => k = dKey ∨ k = mKey)
    hM1 hM2 hLiveM2 hMFrozen hMktOracleEq hExist hNoNew hUnt
    (fun k a hk h1' => by rcases hk with rfl | rfl
                          · rw [hD1] at h1'; cases h1'; exact isLiveDexAcct_not_closed hLiveD1
                          · rw [hM1] at h1'; cases h1'; exact isLiveMktAcct_not_closed hLiveM1)
    (fun k a hk hne hA => by rcases hk with rfl | rfl <;> rcases hA with h1' | h2'
                             · rw [hD1] at h1'; cases h1'; exact isLiveDexAcct_not_mkt hLiveD1
                             · rw [hD2] at h2'; cases h2'; exact isLiveDexAcct_not_mkt hLiveD2
                             · exact absurd rfl hne
                             · exact absurd rfl hne)
    (fun k _ hk hNone _ _ => by rcases hk with rfl | rfl
                                · rw [hD1] at hNone; cases hNone
                                · rw [hM1] at hNone; cases hNone)
    hDC hDB
    (fun k a1 hk h1' hlp => by rcases hk with rfl | rfl
                               · rw [hD1] at h1'; cases h1'; exact absurd hlp (isLiveDexAcct_not_pfl hLiveD1)
                               · rw [hM1] at h1'; cases h1'; exact absurd hlp (isLiveMktAcct_not_pfl hLiveM1))
    hMktMaxFront hMktPotMutex
    (fun _ => mktInsStepLaw_of_resolved hStRes2 fun hAuthNZ => by
      have hInsLe := hSwSpec.2.2.2.2.2.2.2.2.2.1 (by rw [hAuth_s1]; exact hAuthNZ)
      rw [hS1M MktOff.insurance (by decide) (by decide) (by decide), hPreM MktOff.insurance (by decide)] at hInsLe
      unfold acctMktInsurance; rw [hPostM MktOff.insurance (by decide)]; exact hInsLe)
    [] (fun _ h => by cases h) [ev]
    (fun e he => by have hEq : e = ev := List.mem_singleton.mp he; subst hEq; exact Nat.zero_le _)
    (fun hNb _ _ => by
      have hEqs := hNb hLiveM1
      unfold acctMktOiLong acctMktOiShort acctMktRawBasisLong acctMktRawBasisShort acctMktAdlLong acctMktAdlShort at hEqs ⊢
      rw [hMDefEq,
          hMFieldEq MktOff.oiLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hMFieldEq MktOff.oiShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hMFieldEq MktOff.rawBasisLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hMFieldEq MktOff.rawBasisShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hMFieldEq MktOff.adlLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hMFieldEq MktOff.adlShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hEqs)
    (fun _ hAdl _ => by
      have hEqs := hAdl hLiveM1
      unfold acctMktOiLong acctMktOiShort acctMktRawBasisLong acctMktRawBasisShort acctMktAdlLong acctMktAdlShort at hEqs ⊢
      rw [hMFieldEq MktOff.oiLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hMFieldEq MktOff.oiShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hMFieldEq MktOff.rawBasisLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hMFieldEq MktOff.rawBasisShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hMFieldEq MktOff.adlLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hMFieldEq MktOff.adlShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hEqs)
    (fun _ _ _ => ⟨ev, Or.inl (by simp), rfl, hEvValid.1, hEvValid.2, fun _ _ => by
      unfold acctMktAdlLong acctMktAdlShort
      rw [hMFieldEq MktOff.adlLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hMFieldEq MktOff.adlShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩⟩)
    (fun _ pk a1 hk h1' hlp _ _ => by rcases hk with rfl | rfl
                                      · rw [hD1] at h1'; cases h1'; exact absurd hlp (isLiveDexAcct_not_pfl hLiveD1)
                                      · rw [hM1] at h1'; cases h1'; exact absurd hlp (isLiveMktAcct_not_pfl hLiveM1))
    (fun hDef1 hDef2 => by rw [hMDefEq] at hDef2; exact absurd hDef1 hDef2)

-- ══════════════════════════════════════════════════════════════════════════════
-- Section 4: Op 17 — `handleClaimResolved`
-- ══════════════════════════════════════════════════════════════════════════════

private theorem slot_leg_active_and_market
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {pAcct : ChainAcct} (hP : c.accts (metas[j]'hj).key = some pAcct) (hPSz : pAcct.data.size = PflOff.size.toNat)
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)))
    {slotIdx : UInt64} (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    {mKey : Pubkey}
    (hActPre : (serializeTx c metas signers ix progId).readU8
      (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) slotIdx + LegOff.active) ≠ 0)
    (hMktPre : readPubkey (serializeTx c metas signers ix progId)
      (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) slotIdx + LegOff.market) = mKey) :
    acctLegActive pAcct slotIdx.toNat ≠ 0 ∧ acctLegMarket pAcct slotIdx.toNat = mKey := by
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
  have hOr : c.acctOrEmpty (metas[j]'hj).key = pAcct := by unfold Chain.acctOrEmpty; rw [hP]
  have hLegPtrNat : (Program.legPtrAt fData slotIdx).toNat = fData.toNat + legOffNat slotIdx.toNat := by
    have hl := legPtrAt_toNat hfV hSlotLt
    have hHdr : PflOff.headerSize.toNat = 144 := rfl
    have hStr : PflOff.legStride.toNat = 104 := rfl
    unfold legOffNat; rw [hHdr, hStr]; dsimp only [fData] at hl ⊢; omega
  have hLegBound : legOffNat slotIdx.toNat + PflOff.legStride.toNat ≤ PflOff.size.toNat := by
    have hHdr : PflOff.headerSize.toNat = 144 := rfl; have hStr : PflOff.legStride.toNat = 104 := rfl
    have hSz : PflOff.size.toNat = 976 := rfl; have hMax : MAX_LEGS.toNat = 8 := rfl
    unfold legOffNat; rw [hHdr, hStr, hSz]; rw [hMax] at hSlotLt
    have : slotIdx.toNat * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega); omega
  have hf2 : fData.toNat + PflOff.size.toNat < 2 ^ 64 := hfV.2
  constructor
  · have hFit : legOffNat slotIdx.toNat + LegOff.active.toNat < PflOff.size.toNat := by
      have : LegOff.active.toNat = 0 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega
    have hR := serializeTx_slot_readU8 c metas signers ix progId hB hj hndj
      (off := legOffNat slotIdx.toNat + LegOff.active.toNat) (by rw [hOr, hPSz]; exact hFit)
    rw [hOr] at hR
    have hPtrEq : fData + UInt64.ofNat (legOffNat slotIdx.toNat + LegOff.active.toNat) =
        Program.legPtrAt fData slotIdx + LegOff.active := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by omega), u64_add_toNat_noWrap (by rw [hLegPtrNat]; omega), hLegPtrNat]; omega
    unfold acctLegActive; rw [← hR, hPtrEq]; exact hActPre
  · have hFit : legOffNat slotIdx.toNat + LegOff.market.toNat + 32 ≤ PflOff.size.toNat := by
      have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega
    have hR := serializeTx_slot_readPubkey c metas signers ix progId hB hj hndj
      (off := legOffNat slotIdx.toNat + LegOff.market.toNat) (by rw [hOr, hPSz]; exact hFit)
    rw [hOr] at hR
    have hPtrEq : fData + UInt64.ofNat (legOffNat slotIdx.toNat + LegOff.market.toNat) =
        Program.legPtrAt fData slotIdx + LegOff.market := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by omega), u64_add_toNat_noWrap (by rw [hLegPtrNat]; omega), hLegPtrNat]; omega
    unfold acctLegMarket; rw [← hR, hPtrEq]; exact hMktPre

private def ClaimResolvedW (dData mData fData slotIdx : Ptr) (x : UInt64) : Prop :=
  inSpan (dData + DexOff.totalResidual) 8 x ∨ inSpan (dData + DexOff.totalCapital) 8 x ∨
  inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (mData + MktOff.totalPosPnl) 8 x ∨
  inSpan (Program.legPtrAt fData slotIdx + LegOff.posPnl) 8 x ∨ inSpan (fData + PflOff.capital) 8 x ∨
  FreeLegFootprint fData slotIdx x ∨ SweepDustFootprint dData mData x

theorem op17_claimResolved_summary
    (df : DeploymentFacts) {vaultBump : UInt8}
    (_tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (_hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleClaimResolved ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers,
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 →
        ∃ r ∈ sum.settleRecords, r.mktKey = m ∧ 0 < r.shortfall) ∧
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := hB.valid_input df.percProgId
  unfold Program.handleClaimResolved at hCall
  rcases (bind_ok_iff _ _ _ sPre sPost).mp hCall with ⟨⟨dex, mkt, pfl, ixSl, progId⟩, s0, hParse, hRest⟩
  rcases hv.parseStrict3_ok hParse with ⟨rfl, h3, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2⟩
  have hLenM : 3 ≤ metas.length := by rw [← txAccSpecs_length c metas signers]; exact h3
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h2 : 2 < metas.length := by omega
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRest with ⟨_, hW0, hRest⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRest with ⟨_, hW1, hRest⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRest with ⟨_, hW2, hRest⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRest with ⟨_, hDchk, hRest⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRest with ⟨_, hMchk, hRest⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRest with ⟨_, hPchk, hRest⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRest with ⟨_, hMDexEqRaw, hRest⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRest with ⟨_, hPDexEqRaw, hRest⟩
  have hDWrit : metaIsWritable metas (metas[0]'h0).key = true :=
    (serializeTx_isWritable_iff c metas signers ix df.percProgId hB h0 hnd0).mp ((prog_requireWritable_ok_iff _ sPre sPre).mp hW0).1
  have hMWrit : metaIsWritable metas (metas[1]'h1).key = true :=
    (serializeTx_isWritable_iff c metas signers ix df.percProgId hB h1 hnd1).mp ((prog_requireWritable_ok_iff _ sPre sPre).mp hW1).1
  have hPWrit : metaIsWritable metas (metas[2]'h2).key = true :=
    (serializeTx_isWritable_iff c metas signers ix df.percProgId hB h2 hnd2).mp ((prog_requireWritable_ok_iff _ sPre sPre).mp hW2).1
  obtain ⟨dAcct1, hD1, hLiveD1, (hdV : DexPtrValid _), _, _, _⟩ := requireDexAcct_ok rfl hB h0 hnd0 hDchk
  obtain ⟨mAcct1, hM1, hLiveM1, _, (hmV : MktPtrValid _), _, _, hMKeyEq⟩ := requireMktAcct_ok rfl hB h0 h1 hnd0 hnd1 hMchk hMDexEqRaw
  obtain ⟨pAcct1, hP1, hLiveP1, _, (hfV : PflPtrValid _), _, _, _⟩ := requirePflAcct_ok rfl hB h0 h2 hnd0 hnd2 hPchk hPDexEqRaw
  have hDSz1 : dAcct1.data.size = DexOff.size.toNat := hLiveD1.2.1
  have hMSz1 : mAcct1.data.size = MktOff.size.toNat := hLiveM1.2.1
  have hPSz1 : pAcct1.data.size = PflOff.size.toNat := hLiveP1.2.1
  let dPtr := accPtr ACC_MEM_LO specs 0
  let mPtr := accPtr ACC_MEM_LO specs 1
  let fPtr := accPtr ACC_MEM_LO specs 2
  let dData := AccountView.dataPtr dPtr
  let mData := AccountView.dataPtr mPtr
  let fData := AccountView.dataPtr fPtr
  let dKey := (metas[0]'h0).key
  let mKey := (metas[1]'h1).key
  let pKey := (metas[2]'h2).key
  have hOrD : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hD1, hDSz1]
  have hOrM : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hM1, hMSz1]
  have hOrP : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hP1, hPSz1]
  have hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size := slots_data_disjoint (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 hOrD hOrM
  have hDisjDF : spansDisjoint dData DexOff.size fData PflOff.size := slots_data_disjoint (progId := df.percProgId) hB h0 h2 (by omega) hnd0 hnd2 hOrD hOrP
  have hDisjMF : spansDisjoint mData MktOff.size fData PflOff.size := slots_data_disjoint (progId := df.percProgId) hB h1 h2 (by omega) hnd1 hnd2 hOrM hOrP
  have hPreD : ∀ off : UInt64, off.toNat + 8 ≤ DexOff.size.toNat →
      sPre.readU64 (dData + off) = byteArrayReadU64 dAcct1.data off.toNat := fun off hfit => by
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 (off := off.toNat) (by unfold Chain.acctOrEmpty; rw [hD1, hDSz1]; exact hfit)
    have hOr : c.acctOrEmpty (metas[0]'h0).key = dAcct1 := by unfold Chain.acctOrEmpty; rw [hD1]
    rw [hOr] at hR; simpa [UInt64.ofNat_toNat] using hR
  have hPreM : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      sPre.readU64 (mData + off) = byteArrayReadU64 mAcct1.data off.toNat := fun off hfit => by
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 (off := off.toNat) (by unfold Chain.acctOrEmpty; rw [hM1, hMSz1]; exact hfit)
    have hOr : c.acctOrEmpty (metas[1]'h1).key = mAcct1 := by unfold Chain.acctOrEmpty; rw [hM1]
    rw [hOr] at hR; simpa [UInt64.ofNat_toNat] using hR
  have hPreF : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
      sPre.readU64 (fData + off) = byteArrayReadU64 pAcct1.data off.toNat := fun off hfit => by
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h2 hnd2 (off := off.toNat) (by unfold Chain.acctOrEmpty; rw [hP1, hPSz1]; exact hfit)
    have hOr : c.acctOrEmpty (metas[2]'h2).key = pAcct1 := by unfold Chain.acctOrEmpty; rw [hP1]
    rw [hOr] at hR; simpa [UInt64.ofNat_toNat] using hR
  -- Peel `status == STATUS_RESOLVED`, `findLegLoop`, `leg.market`, `side == SIDE_FLAT && rawBasis == 0`
  have hRest := bind_loadU8_ok hRest
  rcases bind_require_ok hRest with ⟨hStRes, hRest⟩
  have hM1Status : acctMktStatus mAcct1 = STATUS_RESOLVED := by
    have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.status.toNat)
      (by unfold Chain.acctOrEmpty; rw [hM1, hMSz1]; decide)
    have hOr : c.acctOrEmpty (metas[1]'h1).key = mAcct1 := by unfold Chain.acctOrEmpty; rw [hM1]
    rw [hOr] at hR; unfold acctMktStatus; rw [← hR]; exact beq_iff_eq.mp hStRes
  have hRest := bind_loadU64_ok hRest
  rcases (bind_ok_iff _ _ _ sPre sPost).mp hRest with ⟨slotIdx, sF, hFind, hRest⟩
  have hsF : sF = sPre := findLegLoop_pure fData (sPre.readU64 (mData + MktOff.marketId)) 0 sPre slotIdx sF hFind
  subst hsF
  rcases bind_require_ok hRest with ⟨hSlotLtB, hRest⟩
  have hSlotLt : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotLtB)
  have hLegActPre : sPre.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 :=
    (findLegLoop_found_active fData (sPre.readU64 (mData + MktOff.marketId)) 0 hFind hSlotLt).2.1
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRest with ⟨_, hLegMktRaw, hRest⟩
  have hLegMktEq : readPubkey sPre (AccountView.keyPtr mPtr) = readPubkey sPre (Program.legPtrAt fData slotIdx + LegOff.market) :=
    ((prog_requireKeyEq_ok_iff _ _ _ sPre sPre).mp hLegMktRaw).1
  obtain ⟨hLegAct1, hLegMkt1⟩ := slot_leg_active_and_market hB h2 hnd2 hP1 hPSz1 hfV hSlotLt hLegActPre (hLegMktEq.symm.trans hMKeyEq)
  have hRest := bind_loadU8_ok hRest
  have hRest := bind_loadU64_ok hRest
  rcases bind_require_ok hRest with ⟨_, hRest⟩
  have hRest := bind_loadU64_ok hRest
  have hRest := bind_loadU64_ok hRest
  have hRest := bind_loadU64_ok hRest
  let posPnl := sPre.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl)
  let resNum := sPre.readU64 (mData + MktOff.resolvedNum)
  let resDen := sPre.readU64 (mData + MktOff.resolvedDen)
  rcases (do_if_val_jp_ok (s := sPre) hRest) with ⟨pay, sPay, hPayExec, hRest⟩
  have hSpPre : StackRoom sPre 1024 := stackRoom_serializeTx c metas signers ix df.percProgId (by decide)
  have hPaySpec : pay.toNat = (if resDen.toNat = 0 ∨ posPnl.toNat = 0 then 0 else mulDivNat posPnl.toNat resNum.toNat resDen.toNat) ∧
      StackStep sPre sPay 8 ∧ memEqOutside sPay.mem sPre.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
    split at hPayExec
    · next hZero =>
      rcases (pure_ok_iff ..).mp hPayExec with ⟨rfl, rfl⟩
      have hOr : resDen.toNat = 0 ∨ posPnl.toNat = 0 := by
        rcases Bool.or_eq_true_iff.mp hZero with h | h
        · exact Or.inl (by dsimp only [resDen, mData, mPtr, specs]; rw [beq_iff_eq.mp h]; rfl)
        · exact Or.inr (by dsimp only [posPnl, fData, fPtr, specs]; rw [beq_iff_eq.mp h]; rfl)
      exact ⟨by split; rfl; next h => exact absurd hOr h, StackStep.refl sPre 8, fun _ _ => rfl⟩
    · next hZero =>
      have hBoth : resDen.toNat ≠ 0 ∧ posPnl.toNat ≠ 0 := by
        constructor <;> intro hZ <;> apply hZero <;> simp only [Bool.or_eq_true, beq_iff_eq]
        · exact Or.inl (UInt64.toNat_inj.mp hZ)
        · exact Or.inr (UInt64.toNat_inj.mp hZ)
      have ⟨_, hEq, hSp', hMemP⟩ := Math.mulDiv64_ok_spec posPnl resNum resDen pay sPre sPay (by have := hSpPre.1; omega) hPayExec
      refine ⟨?_, StackStep.of_mulDiv (hSpPre.mono (by omega)) hSp',
        fun x hx => hMemP x (Or.inr (UInt64.le_iff_toNat_le.mpr (by have := hSpPre.2; omega)))⟩
      split
      · next h => exact False.elim (h.elim hBoth.1 hBoth.2)
      · exact hEq
  rcases hPaySpec with ⟨hPayNat, hStepPay, hPayOut⟩
  have hPayOut' : memEqOutside sPay.mem sPre.mem (MemStackOr (fun _ => False)) :=
    fun x hx => hPayOut x (fun hlt => hx (Or.inl hlt))
  have hPayD : ∀ off : UInt64, off.toNat + 8 ≤ DexOff.size.toNat → sPay.readU64 (dData + off) = sPre.readU64 (dData + off) :=
    fun off hfit => hdV.memEqOutside_readU64 hfit hPayOut' (fun _ _ h => h)
  have hPayM : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat → sPay.readU64 (mData + off) = sPre.readU64 (mData + off) :=
    fun off hfit => hmV.memEqOutside_readU64 hfit hPayOut' (fun _ _ h => h)
  have hPayF : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat → sPay.readU64 (fData + off) = sPre.readU64 (fData + off) :=
    fun off hfit => hfV.memEqOutside_readU64 hfit hPayOut' (fun _ _ h => h)
  -- Step A: `if pay > 0 then ...`
  rcases (do_if4_jp_ok (s := sPay) hRest) with ⟨sA, hPayBr, hRest⟩
  have hStepA : sA.stackSp = sPay.stackSp ∧
      memEqOutside sA.mem sPay.mem (fun x => inSpan (mData + MktOff.realizedPool) 8 x ∨
        inSpan (dData + DexOff.totalResidual) 8 x ∨ inSpan (fData + PflOff.capital) 8 x ∨
        inSpan (dData + DexOff.totalCapital) 8 x) ∧
      (sA.readU64 (mData + MktOff.realizedPool)).toNat + pay.toNat = (sPay.readU64 (mData + MktOff.realizedPool)).toNat ∧
      (sA.readU64 (dData + DexOff.totalResidual)).toNat + pay.toNat = (sPay.readU64 (dData + DexOff.totalResidual)).toNat ∧
      (sA.readU64 (fData + PflOff.capital)).toNat = (sPay.readU64 (fData + PflOff.capital)).toNat + pay.toNat ∧
      (sA.readU64 (dData + DexOff.totalCapital)).toNat = (sPay.readU64 (dData + DexOff.totalCapital)).toNat + pay.toNat := by
    by_cases hPos : pay > 0
    · simp only [hPos, ↓reduceIte] at hPayBr
      rcases (bind_ok_iff _ _ _ sPay sA).mp hPayBr with ⟨_, sA1, h1s, hPayBr⟩
      rcases (bind_ok_iff _ _ _ sA1 sA).mp hPayBr with ⟨_, sA2, h2s, hPayBr⟩
      rcases (bind_ok_iff _ _ _ sA2 sA).mp hPayBr with ⟨_, sA3, h3s, h4s⟩
      rcases subU64At_step hmV (by decide) h1s with ⟨hOut1, hSp1, hEq1⟩
      rcases subU64At_step hdV (by decide) h2s with ⟨hOut2, hSp2, hEq2⟩
      rcases addU64At_step hfV (by decide) h3s with ⟨hOut3, hSp3, hEq3⟩
      rcases addU64At_step hdV (by decide) h4s with ⟨hOut4, hSp4, hEq4⟩
      have hDisjDRDC : ∀ x, inSpan (dData + DexOff.totalResidual) 8 x → ¬ inSpan (dData + DexOff.totalCapital) 8 x :=
        fun x h1 h2 => spanValid_field_disj hdV (by decide) (by decide) (by decide) h1 h2
      have hMR_A : sA.readU64 (mData + MktOff.realizedPool) = sA1.readU64 (mData + MktOff.realizedPool) :=
        readU64_eq_of_memEqRange (hmV.off_noWrap (by decide) (by decide)).2.1 fun x hx => by
          rw [hOut4 x (fun h => spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM h hx),
              hOut3 x (fun h => spanValid_disj_other_acct hmV hfV (by decide) (by decide) hDisjMF hx h),
              hOut2 x (fun h => spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM h hx)]
      have hDR_A : sA.readU64 (dData + DexOff.totalResidual) = sA2.readU64 (dData + DexOff.totalResidual) :=
        readU64_eq_of_memEqRange (hdV.off_noWrap (by decide) (by decide)).2.1 fun x hx => by
          rw [hOut4 x (hDisjDRDC x hx),
              hOut3 x (fun h => spanValid_disj_other_acct hdV hfV (by decide) (by decide) hDisjDF hx h)]
      have hDR_1 : sA1.readU64 (dData + DexOff.totalResidual) = sPay.readU64 (dData + DexOff.totalResidual) :=
        readU64_eq_of_memEqRange (hdV.off_noWrap (by decide) (by decide)).2.1 fun x hx =>
          hOut1 x (fun h => spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM hx h)
      have hFC_A : sA.readU64 (fData + PflOff.capital) = sA3.readU64 (fData + PflOff.capital) :=
        readU64_eq_of_memEqRange (hfV.off_noWrap (by decide) (by decide)).2.1 fun x hx =>
          hOut4 x (fun h => spanValid_disj_other_acct hdV hfV (by decide) (by decide) hDisjDF h hx)
      have hFC_2 : sA2.readU64 (fData + PflOff.capital) = sPay.readU64 (fData + PflOff.capital) :=
        readU64_eq_of_memEqRange (hfV.off_noWrap (by decide) (by decide)).2.1 fun x hx => by
          rw [hOut2 x (fun h => spanValid_disj_other_acct hdV hfV (by decide) (by decide) hDisjDF h hx),
              hOut1 x (fun h => spanValid_disj_other_acct hmV hfV (by decide) (by decide) hDisjMF h hx)]
      have hDC_3 : sA3.readU64 (dData + DexOff.totalCapital) = sPay.readU64 (dData + DexOff.totalCapital) :=
        readU64_eq_of_memEqRange (hdV.off_noWrap (by decide) (by decide)).2.1 fun x hx => by
          rw [hOut3 x (fun h => spanValid_disj_other_acct hdV hfV (by decide) (by decide) hDisjDF hx h),
              hOut2 x (fun h => hDisjDRDC x h hx),
              hOut1 x (fun h => spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM hx h)]
      refine ⟨by rw [hSp4, hSp3, hSp2, hSp1], fun x hx => by
        rw [hOut4 x (fun h => hx (Or.inr (Or.inr (Or.inr h)))),
            hOut3 x (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
            hOut2 x (fun h => hx (Or.inr (Or.inl h))),
            hOut1 x (fun h => hx (Or.inl h))], ?_, ?_, ?_, ?_⟩
      · rw [hMR_A]; exact hEq1
      · rw [hDR_A, ← hDR_1]; exact hEq2
      · rw [hFC_A, ← hFC_2]; exact hEq3
      · rw [← hDC_3]; exact hEq4
    · simp only [hPos, ↓reduceIte] at hPayBr
      rcases (pure_ok_iff ..).mp hPayBr with ⟨_, rfl⟩
      have hPay0 : pay.toNat = 0 := by
        have hGe : ¬ (0 < pay.toNat) := fun h => hPos (UInt64.lt_iff_toNat_lt.mpr h)
        omega
      exact ⟨rfl, fun _ _ => rfl, by omega, by omega, by omega, by omega⟩
  rcases hStepA with ⟨hSpA, hOutA, hMR_A, hDR_A, hFC_A, hDC_A⟩
  -- Step B: `if posPnl > 0 then subU64At mData MktOff.totalPosPnl posPnl`
  rcases (do_if_jp_ok (s := sA) hRest) with ⟨sB, hPnlBr, hRest⟩
  have hStepB : sB.stackSp = sA.stackSp ∧
      memEqOutside sB.mem sA.mem (fun x => inSpan (mData + MktOff.totalPosPnl) 8 x) ∧
      (sB.readU64 (mData + MktOff.totalPosPnl)).toNat + posPnl.toNat = (sA.readU64 (mData + MktOff.totalPosPnl)).toNat := by
    by_cases hPos : sPre.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl) > 0
    · dsimp only [fData, fPtr, specs] at hPos
      simp only [hPos, ↓reduceIte] at hPnlBr
      rcases subU64At_step hmV (by decide) hPnlBr with ⟨hOutB, hSpB, hEqB⟩
      exact ⟨hSpB, hOutB, hEqB⟩
    · dsimp only [fData, fPtr, specs] at hPos
      simp only [hPos, ↓reduceIte] at hPnlBr
      rcases (pure_ok_iff ..).mp hPnlBr with ⟨_, rfl⟩
      have hP0 : posPnl.toNat = 0 := by
        have hGe : ¬ (0 < posPnl.toNat) := fun h => hPos (UInt64.lt_iff_toNat_lt.mpr h)
        omega
      exact ⟨rfl, fun _ _ => rfl, by omega⟩
  rcases hStepB with ⟨hSpB, hOutB, hMP_B⟩
  -- Step C: `storeU64 lp LegOff.posPnl 0`, `freeLegIfEmpty`, `sweepResolvedDust`
  rcases (bind_ok_iff _ _ _ sB sPost).mp hRest with ⟨_, sC, hStoreP, hRest⟩
  rcases (bind_ok_iff _ _ _ sC sPost).mp hRest with ⟨_, sD, hFree, hSweep⟩
  have hSpC : sC.stackSp = sB.stackSp := by unfold storeU64 at hStoreP; cases hStoreP; rfl
  have hOutC : memEqOutside sC.mem sB.mem (fun x => inSpan (Program.legPtrAt fData slotIdx + LegOff.posPnl) 8 x) := by
    unfold storeU64 at hStoreP; cases hStoreP
    intro x hx
    exact mem_writeU64_outside_span sB (Program.legPtrAt fData slotIdx + LegOff.posPnl) x 0
      ((legPtrAt_spanValid hfV hSlotLt).off_noWrap (by decide) (by decide)).2.1
      (by intro hlt; exact hx hlt)
  have hFreeSpec := kernel_freeLegIfEmpty_spec fData slotIdx sC sD hfV hSlotLt hFree
  have hSwSpec := kernel_sweepResolvedDust_spec dData mData sD sPost hdV hmV hDisjDM hSweep
  -- Combined footprint `MemStackOr (ClaimResolvedW dData mData fData slotIdx)`
  have hMem : memEqOutside sPost.mem sPre.mem (MemStackOr (ClaimResolvedW dData mData fData slotIdx)) := by
    intro x hx
    have hxStack : ¬ (x.toNat < STACK_MEM_HI.toNat) := fun h => hx (Or.inl h)
    have hxW : ¬ ClaimResolvedW dData mData fData slotIdx x := fun h => hx (Or.inr h)
    rw [hSwSpec.1 x (fun h => hxW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))),
        hFreeSpec.1 x (fun h => hxW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))),
        hOutC x (fun h => hxW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
        hOutB x (fun h => hxW (Or.inr (Or.inr (Or.inr (Or.inl h))))),
        hOutA x (by rintro (h | h | h | h)
                    · exact hxW (Or.inr (Or.inr (Or.inl h)))
                    · exact hxW (Or.inl h)
                    · exact hxW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                    · exact hxW (Or.inr (Or.inl h))),
        hPayOut x hxStack]
  -- Embed ClaimResolvedW into data spans of slots 0, 1, 2
  let WKey : Pubkey → Prop := fun k => k = dKey ∨ k = mKey ∨ k = pKey
  have ⟨hWSub, hNoHdr⟩ := wSub_and_noHdr_of_subData (progId := df.percProgId) (W := ClaimResolvedW dData mData fData slotIdx) (WrittenKey := WKey) hB fun x hW => by
    rcases hW with h | h | h | h | h | h | h | h
    · exact ⟨0, h0, DexOff.size, hnd0, Or.inl rfl, hOrD, hdV.inSpan_sub (by decide) h⟩
    · exact ⟨0, h0, DexOff.size, hnd0, Or.inl rfl, hOrD, hdV.inSpan_sub (by decide) h⟩
    · exact ⟨1, h1, MktOff.size, hnd1, Or.inr (Or.inl rfl), hOrM, hmV.inSpan_sub (by decide) h⟩
    · exact ⟨1, h1, MktOff.size, hnd1, Or.inr (Or.inl rfl), hOrM, hmV.inSpan_sub (by decide) h⟩
    · exact ⟨2, h2, PflOff.size, hnd2, Or.inr (Or.inr rfl), hOrP, legPtrAt_inSpan_pfl hfV hSlotLt ((legPtrAt_spanValid hfV hSlotLt).inSpan_sub (by decide) h)⟩
    · exact ⟨2, h2, PflOff.size, hnd2, Or.inr (Or.inr rfl), hOrP, hfV.inSpan_sub (by decide) h⟩
    · exact ⟨2, h2, PflOff.size, hnd2, Or.inr (Or.inr rfl), hOrP, freeLegFootprint_sub hfV hSlotLt h⟩
    · rcases sweepDustFootprint_sub hdV hmV h with hD | hM
      · exact ⟨0, h0, DexOff.size, hnd0, Or.inl rfl, hOrD, hD⟩
      · exact ⟨1, h1, MktOff.size, hnd1, Or.inr (Or.inl rfl), hOrM, hM⟩
  rcases commitTx_dirty_frame hB hMem hWSub with ⟨hUnt, hExist, hNoNew⟩
  rcases commitTx_written_slot_read hB hD1 h0 rfl hnd0 hDWrit hMem (hNoHdr 0 h0 hnd0) with
    ⟨dAcct2, hD2, hDOwn2, hDSz2, _, hDByte2, _, hDU64_2, _⟩
  rcases commitTx_written_slot_read hB hM1 h1 rfl hnd1 hMWrit hMem (hNoHdr 1 h1 hnd1) with
    ⟨mAcct2, hM2, hMOwn2, hMSz2, _, hMByte2, _, hMU64_2, _⟩
  rcases commitTx_written_slot_read hB hP1 h2 rfl hnd2 hPWrit hMem (hNoHdr 2 h2 hnd2) with
    ⟨pAcct2, hP2, hPOwn2, hPSz2, _, hPByte2, _, hPU64_2, _⟩
  -- Byte exclusion helpers for DEX, Market, Portfolio
  have hNotWD : ∀ i, i < DexOff.size.toNat → i < 96 → ¬ ClaimResolvedW dData mData fData slotIdx (dData + UInt64.ofNat i) := by
    intro i hi h96 hW; have h8 : (8 : UInt64).toNat = 8 := rfl
    rcases hW with h | h | h | h | h | h | h | h
    · exact byte_not_inSpan_field hdV (by decide) hi (by have : DexOff.totalResidual.toNat = 112 := rfl; omega) h
    · exact byte_not_inSpan_field hdV (by decide) hi (by have : DexOff.totalCapital.toNat = 96 := rfl; omega) h
    · exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hdV hi hDisjDF.symm (legPtrAt_inSpan_pfl hfV hSlotLt ((legPtrAt_spanValid hfV hSlotLt).inSpan_sub (by decide) h))
    · exact byte_not_inSpan_other hdV hi hDisjDF.symm (hfV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hdV hi hDisjDF.symm (freeLegFootprint_sub hfV hSlotLt h)
    · rcases h with h1 | h1 | h1 | h1 | h1 | h1 | h1
      · exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h1)
      · exact byte_not_inSpan_field hdV (by decide) hi (by have : DexOff.totalResidual.toNat = 112 := rfl; omega) h1
      · exact byte_not_inSpan_field hdV (by decide) hi (by have : DexOff.totalInsurance.toNat = 104 := rfl; omega) h1
      · exact byte_not_inSpan_field hdV (by decide) hi (by have : DexOff.totalRewards.toNat = 120 := rfl; omega) h1
      all_goals exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h1)
  have hNotWM : ∀ i, i < MktOff.size.toNat → (i < 176 ∨ 200 ≤ i) → (i < 304 ∨ 312 ≤ i) → (i < 360 ∨ 368 ≤ i) →
      ¬ ClaimResolvedW dData mData fData slotIdx (mData + UInt64.ofNat i) := by
    intro i hi h176 h304 h360 hW; have h8 : (8 : UInt64).toNat = 8 := rfl
    rcases hW with h | h | h | h | h | h | h | h
    · exact byte_not_inSpan_other hmV hi hDisjDM (hdV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hmV hi hDisjDM (hdV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.realizedPool.toNat = 176 := rfl; omega) h
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.totalPosPnl.toNat = 192 := rfl; omega) h
    · exact byte_not_inSpan_other hmV hi hDisjMF.symm (legPtrAt_inSpan_pfl hfV hSlotLt ((legPtrAt_spanValid hfV hSlotLt).inSpan_sub (by decide) h))
    · exact byte_not_inSpan_other hmV hi hDisjMF.symm (hfV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hmV hi hDisjMF.symm (freeLegFootprint_sub hfV hSlotLt h)
    · rcases h with h1 | h1 | h1 | h1 | h1 | h1 | h1
      · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.insFronted.toNat = 360 := rfl; omega) h1
      · exact byte_not_inSpan_other hmV hi hDisjDM (hdV.inSpan_sub (by decide) h1)
      · exact byte_not_inSpan_other hmV hi hDisjDM (hdV.inSpan_sub (by decide) h1)
      · exact byte_not_inSpan_other hmV hi hDisjDM (hdV.inSpan_sub (by decide) h1)
      · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.realizedPool.toNat = 176 := rfl; omega) h1
      · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.insurance.toNat = 184 := rfl; omega) h1
      · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.rewardAccrued.toNat = 304 := rfl; omega) h1
  have hNotWFHdr : ∀ i, i < PflOff.size.toNat → i ≠ PflOff.legCount.toNat → (i < 88 ∨ 96 ≤ i) → i < PflOff.headerSize.toNat →
      ¬ ClaimResolvedW dData mData fData slotIdx (fData + UInt64.ofNat i) := by
    intro i hi hNotLc h88 hHdr hW
    rcases hW with h | h | h | h | h | h | h | h
    · exact byte_not_inSpan_other hfV hi hDisjDF (hdV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hfV hi hDisjDF (hdV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hfV hi hDisjMF (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hfV hi hDisjMF (hmV.inSpan_sub (by decide) h)
    · have hIn := (legPtrAt_spanValid hfV hSlotLt).inSpan_sub (by decide) h
      have hLp := legPtrAt_toNat hfV hSlotLt
      have hf2 : fData.toNat + PflOff.size.toNat < 2 ^ 64 := hfV.2
      have hAi : (fData + UInt64.ofNat i).toNat = fData.toNat + i := u64_add_ofNat_toNat_noWrap (by omega)
      have : PflOff.headerSize.toNat = 144 := rfl
      unfold inSpan at hIn; rw [hAi, hLp] at hIn; dsimp only [fData, fPtr, specs] at hIn hAi ⊢; omega
    · exact byte_not_inSpan_field hfV (by decide) hi (by have : PflOff.capital.toNat = 88 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega) h
    · exact freeLegFootprint_disj_pfl_hdr hfV hSlotLt hi hNotLc hHdr h
    · rcases sweepDustFootprint_sub hdV hmV h with hD | hM
      · exact byte_not_inSpan_other hfV hi hDisjDF hD
      · exact byte_not_inSpan_other hfV hi hDisjMF hM
  -- Frozen fields & liveness of DEX, Market, Portfolio
  have ⟨hDFrozen, hLiveD2⟩ := commit_dex_frozen_live hB h0 hnd0 hD1 hLiveD1 hDOwn2 hDSz2 hDByte2 hMem
    fun i hi hF => hNotWD i hi (by unfold DexBirthFrozenOff at hF; omega)
  have ⟨hMFrozen, hLiveM2⟩ := commit_mkt_frozen_live hB h1 hnd1 hM1 hLiveM1 hMOwn2 hMSz2 hMByte2 hMem
    fun i hi hF => hNotWM i hi (by unfold MktBirthFrozenOff at hF; omega) (by unfold MktBirthFrozenOff at hF; omega)
      (by unfold MktBirthFrozenOff at hF; omega)
  have ⟨hLiveP2, hPDex2, hPOwn2Pk, hPMatch2⟩ := commit_pfl_live_and_fields hB h2 hnd2 hP1 hLiveP1 hPOwn2 hPSz2 hPByte2 hMem
    fun i hi hF => hNotWFHdr i hi
      (by have : PflOff.legCount.toNat = 4 := rfl; have : PflOff.matcherCtx.toNat = 112 := rfl; rcases hF with h1 | h2; unfold PflBirthFrozenOff at h1; omega; omega)
      (by have : PflOff.matcherCtx.toNat = 112 := rfl; rcases hF with h1 | h2; unfold PflBirthFrozenOff at h1; omega; exact Or.inr (by omega))
      (by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.matcherCtx.toNat = 112 := rfl; rcases hF with h1 | h2; unfold PflBirthFrozenOff at h1; omega; omega)
  have hPLock2 : acctPflTotalLockedMm pAcct2 = acctPflTotalLockedMm pAcct1 :=
    pfl_read_u64_eq_of_not_in_W hB hP1 h2 rfl hnd2 hPSz2 hPByte2 hMem fun b hb =>
      hNotWFHdr (PflOff.totalLockedMm.toNat + b)
        (by have : PflOff.totalLockedMm.toNat = 16 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
        (by have : PflOff.totalLockedMm.toNat = 16 := rfl; have : PflOff.legCount.toNat = 4 := rfl; omega)
        (Or.inl (by have : PflOff.totalLockedMm.toNat = 16 := rfl; omega))
        (by have : PflOff.totalLockedMm.toNat = 16 := rfl; have : PflOff.headerSize.toNat = 144 := rfl; omega)
  have hOtherLegs : otherLegsBytesEq pAcct1 pAcct2 slotIdx.toNat :=
    otherLegsBytesEq_of_mem_agree hB hP1 hPSz2 h2 rfl hnd2 hPByte2 hMem fun otherIdx hLt hNe b hb => by
      have ⟨hNotSync, hNotFree⟩ := leg_other_disj_sync_free hfV hSlotLt hLt hNe hb
      have hOffFit : legOffNat otherIdx + b < PflOff.size.toNat := by
        unfold legOffNat; have hHdr : PflOff.headerSize.toNat = 144 := rfl; have hStr : PflOff.legStride.toNat = 104 := rfl
        have hSz : PflOff.size.toNat = 976 := rfl; have hMax : MAX_LEGS.toNat = 8 := rfl
        rw [hHdr, hStr, hSz]; rw [hMax] at hLt; rw [hStr] at hb
        have : otherIdx * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega); omega
      rintro (h | h | h | h | h | h | h | h)
      · exact byte_not_inSpan_other hfV hOffFit hDisjDF (hdV.inSpan_sub (by decide) h)
      · exact byte_not_inSpan_other hfV hOffFit hDisjDF (hdV.inSpan_sub (by decide) h)
      · exact byte_not_inSpan_other hfV hOffFit hDisjMF (hmV.inSpan_sub (by decide) h)
      · exact byte_not_inSpan_other hfV hOffFit hDisjMF (hmV.inSpan_sub (by decide) h)
      · exact hNotFree (Or.inr ((legPtrAt_spanValid hfV hSlotLt).inSpan_sub (by decide) h))
      · exact hNotSync (Or.inl h)
      · exact hNotFree h
      · exact (sweepDustFootprint_sub hdV hmV h).elim (byte_not_inSpan_other hfV hOffFit hDisjDF) (byte_not_inSpan_other hfV hOffFit hDisjMF)
  -- Market untouched fields + post-state readbacks
  have hMFieldEq : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      (off.toNat + 8 ≤ 176 ∨ 200 ≤ off.toNat) → (off.toNat + 8 ≤ 304 ∨ 312 ≤ off.toNat) →
      (off.toNat + 8 ≤ 360 ∨ 368 ≤ off.toNat) →
      byteArrayReadU64 mAcct2.data off.toNat = byteArrayReadU64 mAcct1.data off.toNat :=
    fun off hfit h176 h304 h360 => mkt_read_eq_of_not_in_W hB hM1 h1 rfl hnd1 hMSz2 hMByte2 hMem
      fun b hb => hNotWM (off.toNat + b) (by omega) (by omega) (by omega) (by omega)
  have hMDefEq : acctMktDeficitMode mAcct2 = acctMktDeficitMode mAcct1 :=
    written_slot_frozen_bytes hB hM1 h1 rfl hnd1 hMSz2 hMByte2 hMem (Off := fun i => i = MktOff.deficitMode.toNat)
      (fun _ _ hEq => by subst hEq; exact hNotWM _ (by decide) (by decide) (by decide) (by decide)) _ rfl
  have hMStEq : acctMktStatus mAcct2 = acctMktStatus mAcct1 :=
    written_slot_frozen_bytes hB hM1 h1 rfl hnd1 hMSz2 hMByte2 hMem (Off := fun i => i = MktOff.status.toNat)
      (fun _ _ hEq => by subst hEq; exact hNotWM _ (by decide) (by decide) (by decide) (by decide)) _ rfl
  have hPostD : ∀ off : UInt64, off.toNat + 8 ≤ DexOff.size.toNat →
      byteArrayReadU64 dAcct2.data off.toNat = sPost.readU64 (dData + off) := fun off hfit => by
    have hR := hDU64_2 off.toNat (by rw [hDSz1]; exact hfit); rw [UInt64.ofNat_toNat] at hR; exact hR
  have hPostM : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      byteArrayReadU64 mAcct2.data off.toNat = sPost.readU64 (mData + off) := fun off hfit => by
    have hR := hMU64_2 off.toNat (by rw [hMSz1]; exact hfit); rw [UInt64.ofNat_toNat] at hR; exact hR
  have hPostF : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
      byteArrayReadU64 pAcct2.data off.toNat = sPost.readU64 (fData + off) := fun off hfit => by
    have hR := hPU64_2 off.toNat (by rw [hPSz1]; exact hfit); rw [UInt64.ofNat_toNat] at hR; exact hR
  -- Connect sD reads back to sA / sB / sPre
  have hD_sD_eq_sA : ∀ off : UInt64, off.toNat + 8 ≤ DexOff.size.toNat →
      sD.readU64 (dData + off) = sA.readU64 (dData + off) := fun off hfit =>
    readU64_eq_of_memEqRange (hdV.off_noWrap hfit (by decide)).2.1 fun x hx => by
      have hxD := hdV.inSpan_sub hfit hx
      rw [hFreeSpec.1 x (fun h => not_inSpan_of_spansDisjoint hDisjDF (freeLegFootprint_sub hfV hSlotLt h) hxD),
          hOutC x (fun h => not_inSpan_of_spansDisjoint hDisjDF (legPtrAt_inSpan_pfl hfV hSlotLt ((legPtrAt_spanValid hfV hSlotLt).inSpan_sub (by decide) h)) hxD),
          hOutB x (fun h => not_inSpan_of_spansDisjoint hDisjDM (hmV.inSpan_sub (by decide) h) hxD)]
  have hM_sD_eq_sB : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      sD.readU64 (mData + off) = sB.readU64 (mData + off) := fun off hfit =>
    readU64_eq_of_memEqRange (hmV.off_noWrap hfit (by decide)).2.1 fun x hx => by
      have hxM := hmV.inSpan_sub hfit hx
      rw [hFreeSpec.1 x (fun h => not_inSpan_of_spansDisjoint hDisjMF (freeLegFootprint_sub hfV hSlotLt h) hxM),
          hOutC x (fun h => not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hfV hSlotLt ((legPtrAt_spanValid hfV hSlotLt).inSpan_sub (by decide) h)) hxM)]
  have hM_D_pre : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      (off.toNat + 8 ≤ 176 ∨ 184 ≤ off.toNat) → (off.toNat + 8 ≤ 192 ∨ 200 ≤ off.toNat) →
      sD.readU64 (mData + off) = byteArrayReadU64 mAcct1.data off.toNat := fun off hfit h176 h192 => by
    rw [hM_sD_eq_sB off hfit]
    have hB' : sB.readU64 (mData + off) = sA.readU64 (mData + off) :=
      readU64_eq_of_memEqRange (hmV.off_noWrap hfit (by decide)).2.1 fun x hx =>
        hOutB x (fun h => spanValid_field_disj_nat hmV hfit (by decide) (by have : MktOff.totalPosPnl.toNat = 192 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega) hx h)
    have hA' : sA.readU64 (mData + off) = sPay.readU64 (mData + off) :=
      readU64_eq_of_memEqRange (hmV.off_noWrap hfit (by decide)).2.1 fun x hx =>
        hOutA x (by rintro (h | h | h | h)
                    · exact spanValid_field_disj_nat hmV hfit (by decide) (by have : MktOff.realizedPool.toNat = 176 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega) hx h
                    · exact spanValid_disj_other_acct hdV hmV (by decide) hfit hDisjDM h hx
                    · exact spanValid_disj_other_acct hmV hfV hfit (by decide) hDisjMF hx h
                    · exact spanValid_disj_other_acct hdV hmV (by decide) hfit hDisjDM h hx)
    rw [hB', hA', hPayM off hfit, hPreM off hfit]
  have hFC_post : (acctPflCapital pAcct2).toNat = (acctPflCapital pAcct1).toNat + pay.toNat := by
    unfold acctPflCapital; rw [hPostF PflOff.capital (by decide)]
    have hEq : sPost.readU64 (fData + PflOff.capital) = sA.readU64 (fData + PflOff.capital) :=
      readU64_eq_of_memEqRange (hfV.off_noWrap (by decide) (by decide)).2.1 fun x hx => by
        have hxF := hfV.inSpan_sub (by decide) hx
        have hF88 : inSpan (fData + PflOff.capital) 8 x := hx
        have hf2 : fData.toNat + PflOff.size.toNat < 2 ^ 64 := hfV.2
        have hInHdr : x.toNat < fData.toNat + PflOff.headerSize.toNat := by
          unfold inSpan at hF88; have : PflOff.capital.toNat = 88 := rfl
          have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl
          have : (8 : UInt64).toNat = 8 := rfl
          rw [u64_add_toNat_noWrap (by omega)] at hF88; omega
        rw [hSwSpec.1 x (fun h => by
              rcases sweepDustFootprint_sub hdV hmV h with hD | hM
              · exact not_inSpan_of_spansDisjoint hDisjDF hxF hD
              · exact not_inSpan_of_spansDisjoint hDisjMF hxF hM),
            hFreeSpec.1 x (by rintro (h | h)
                              · exact spanValid_field_disj hfV (by decide) (by decide) (by decide) hF88 h
                              · have hLp := legPtrAt_toNat hfV hSlotLt; unfold inSpan at h; rw [hLp] at h
                                have : PflOff.headerSize.toNat = 144 := rfl; dsimp only [fData, fPtr, specs] at hInHdr h; omega),
            hOutC x (fun h => by
              have hIn := (legPtrAt_spanValid hfV hSlotLt).inSpan_sub (by decide) h
              have hLp := legPtrAt_toNat hfV hSlotLt; unfold inSpan at hIn; rw [hLp] at hIn
              have : PflOff.headerSize.toNat = 144 := rfl; dsimp only [fData, fPtr, specs] at hInHdr hIn; omega),
            hOutB x (fun h => not_inSpan_of_spansDisjoint hDisjMF hxF (hmV.inSpan_sub (by decide) h))]
    rw [hEq, hFC_A, hPayF PflOff.capital (by decide), hPreF PflOff.capital (by decide)]
  have hMR_B : sB.readU64 (mData + MktOff.realizedPool) = sA.readU64 (mData + MktOff.realizedPool) :=
    readU64_eq_of_memEqRange (hmV.off_noWrap (by decide) (by decide)).2.1 fun x hx =>
      hOutB x (fun h => spanValid_field_disj hmV (by decide) (by decide) (by decide) hx h)
  have hMP_A : sA.readU64 (mData + MktOff.totalPosPnl) = sPay.readU64 (mData + MktOff.totalPosPnl) :=
    readU64_eq_of_memEqRange (hmV.off_noWrap (by decide) (by decide)).2.1 fun x hx =>
      hOutA x (by rintro (h | h | h | h)
                  · exact spanValid_field_disj hmV (by decide) (by decide) (by decide) hx h
                  · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM h hx
                  · exact spanValid_disj_other_acct hmV hfV (by decide) (by decide) hDisjMF hx h
                  · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM h hx)
  have hMP_post : (acctMktTotalPosPnl mAcct2).toNat + posPnl.toNat = (acctMktTotalPosPnl mAcct1).toNat := by
    unfold acctMktTotalPosPnl; rw [hPostM MktOff.totalPosPnl (by decide)]
    have hEq : sPost.readU64 (mData + MktOff.totalPosPnl) = sD.readU64 (mData + MktOff.totalPosPnl) :=
      readU64_eq_of_memEqRange (hmV.off_noWrap (by decide) (by decide)).2.1 fun x hx =>
        hSwSpec.1 x (by rintro (h1 | h1 | h1 | h1 | h1 | h1 | h1)
                        · exact spanValid_field_disj hmV (by decide) (by decide) (by decide) hx h1
                        · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM h1 hx
                        · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM h1 hx
                        · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM h1 hx
                        · exact spanValid_field_disj hmV (by decide) (by decide) (by decide) hx h1
                        · exact spanValid_field_disj hmV (by decide) (by decide) (by decide) hx h1
                        · exact spanValid_field_disj hmV (by decide) (by decide) (by decide) hx h1)
    rw [hEq, hM_sD_eq_sB MktOff.totalPosPnl (by decide), hMP_B, hMP_A,
        hPayM MktOff.totalPosPnl (by decide), hPreM MktOff.totalPosPnl (by decide)]
  have hMR_D : (sD.readU64 (mData + MktOff.realizedPool)).toNat + pay.toNat = (acctMktRealizedPool mAcct1).toNat := by
    rw [hM_sD_eq_sB MktOff.realizedPool (by decide), hMR_B, hMR_A,
        hPayM MktOff.realizedPool (by decide), hPreM MktOff.realizedPool (by decide)]; rfl
  have hMR_sw : (acctMktRealizedPool mAcct2).toNat ≤ (sD.readU64 (mData + MktOff.realizedPool)).toNat := by
    unfold acctMktRealizedPool; rw [hPostM MktOff.realizedPool (by decide)]; have := hSwSpec.2.2.2.1; omega
  have hMax_sD : sD.readU16 (mData + MktOff.maxFrontBps) = acctMktMaxFrontBps mAcct1 := by
    have hEq : sD.readU16 (mData + MktOff.maxFrontBps) = sPre.readU16 (mData + MktOff.maxFrontBps) :=
      readU16_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 fun x hx => by
        have hxM := hmV.inSpan_sub (by decide) hx
        rw [hFreeSpec.1 x (fun h => not_inSpan_of_spansDisjoint hDisjMF (freeLegFootprint_sub hfV hSlotLt h) hxM),
            hOutC x (fun h => not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hfV hSlotLt ((legPtrAt_spanValid hfV hSlotLt).inSpan_sub (by decide) h)) hxM),
            hOutB x (fun h => spanValid_field_disj_nat hmV (by decide) (by decide) (by decide) hx h),
            hOutA x (by rintro (h | h | h | h)
                        · exact spanValid_field_disj_nat hmV (by decide) (by decide) (by decide) hx h
                        · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM h hx
                        · exact spanValid_disj_other_acct hmV hfV (by decide) (by decide) hDisjMF hx h
                        · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM h hx),
            hPayOut x (fun h => by
              have hGe := hmV.1; unfold inSpan at hxM; have := stack_le_accLo; omega)]
    rw [hEq]
    exact slot_readU16_of_accUnchanged hB h1 hnd1 hM1 hMSz1 hmV (fun _ _ => rfl) (by decide)
  have hMax_post : acctMktMaxFrontBps mAcct2 = sPost.readU16 (mData + MktOff.maxFrontBps) := by
    have hMaxEq : acctMktMaxFrontBps mAcct2 = acctMktMaxFrontBps mAcct1 :=
      (mktBirthFrozen_preserves_fields hMFrozen).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hMaxEq, ← hMax_sD]
    symm
    exact readU16_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1
      fun x hx => hSwSpec.1 x (by rintro (h | h | h | h | h | h | h)
                                  · exact spanValid_field_disj_nat hmV (by decide) (by decide) (by decide) hx h
                                  · exact spanValid_disj_other_acct hmV hdV (by decide) (by decide) hDisjDM.symm hx h
                                  · exact spanValid_disj_other_acct hmV hdV (by decide) (by decide) hDisjDM.symm hx h
                                  · exact spanValid_disj_other_acct hmV hdV (by decide) (by decide) hDisjDM.symm hx h
                                  · exact spanValid_field_disj_nat hmV (by decide) (by decide) (by decide) hx h
                                  · exact spanValid_field_disj_nat hmV (by decide) (by decide) (by decide) hx h
                                  · exact spanValid_field_disj_nat hmV (by decide) (by decide) (by decide) hx h)
  have hAuth_sD : readPubkey sD (mData + MktOff.insuranceAuth) = acctMktInsuranceAuth mAcct1 := by
    have hEq : readPubkey sD (mData + MktOff.insuranceAuth) = readPubkey sPre (mData + MktOff.insuranceAuth) :=
      readPubkey_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.insuranceAuth) (w := 32) (by decide) (by decide)).2.1 fun x hx => by
      have hxM := hmV.inSpan_sub (by decide) hx
      rw [hFreeSpec.1 x (fun h => not_inSpan_of_spansDisjoint hDisjMF (freeLegFootprint_sub hfV hSlotLt h) hxM),
          hOutC x (fun h => not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hfV hSlotLt ((legPtrAt_spanValid hfV hSlotLt).inSpan_sub (by decide) h)) hxM),
          hOutB x (fun h => spanValid_field_disj_nat hmV (by decide) (by decide) (by decide) hx h),
          hOutA x (by rintro (h | h | h | h)
                      · exact spanValid_field_disj_nat hmV (by decide) (by decide) (by decide) hx h
                      · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM h hx
                      · exact spanValid_disj_other_acct hmV hfV (by decide) (by decide) hDisjMF hx h
                      · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM h hx),
          hPayOut x (fun h => by have hGe := hmV.1; unfold inSpan at hxM; have := stack_le_accLo; omega)]
    rw [hEq]
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.insuranceAuth.toNat)
      (by unfold Chain.acctOrEmpty; rw [hM1, hMSz1]; decide)
    have hOr : c.acctOrEmpty (metas[1]'h1).key = mAcct1 := by unfold Chain.acctOrEmpty; rw [hM1]
    have hOf : UInt64.ofNat MktOff.insuranceAuth.toNat = MktOff.insuranceAuth := rfl
    rw [hOr, hOf] at hR; unfold acctMktInsuranceAuth; exact hR
  have hMktMaxFront : ChainMktMaxFrontValid df.percProgId mAcct1 → ChainMktMaxFrontValid df.percProgId mAcct2 :=
    chainMktMaxFrontValid_pres_of_svm hLiveM1 hMax_sD
      (hM_D_pre MktOff.insFronted (by decide) (by decide) (by decide))
      hMax_post (hPostM MktOff.insFronted (by decide))
      hSwSpec.2.2.2.2.2.2.2.2.2.2
  have hMktPotMutex : ChainMktPotMutex df.percProgId mAcct1 → ChainMktPotMutex df.percProgId mAcct2 :=
    chainMktPotMutex_of_le hLiveM1 (by omega) (by
      have hFrWo := hSwSpec.2.2.2.2.1
      rw [hM_D_pre MktOff.insFronted (by decide) (by decide) (by decide)] at hFrWo
      unfold acctMktInsFronted; rw [hPostM MktOff.insFronted (by decide)]; omega)
  let dust := (sD.readU64 (mData + MktOff.realizedPool)).toNat - (acctMktRealizedPool mAcct2).toNat
  let frontWriteOff := (acctMktInsFronted mAcct1).toNat - (acctMktInsFronted mAcct2).toNat
  let haircut := if pay.toNat ≤ posPnl.toNat then posPnl.toNat - pay.toNat else 0
  let gain := if pay.toNat ≤ posPnl.toNat then 0 else pay.toNat - posPnl.toNat
  let ev : MktValueEvent := ⟨mKey, gain, 0, 0, haircut, dust, false, 0, frontWriteOff⟩
  have hEvValid : (ev.adlTriggered = true → 0 < ev.shortfall) ∧
      ev.haircut + ev.frontWriteOff + (acctMktTotalPosPnl mAcct2).toNat + (acctMktRealizedPool mAcct1).toNat +
        (acctMktInsFronted mAcct2).toNat + ev.loss =
        (acctMktTotalPosPnl mAcct1).toNat + (acctMktRealizedPool mAcct2).toNat +
          (acctMktInsFronted mAcct1).toNat + ev.dust + ev.gain + ev.shortfall := by
    dsimp only [ev, dust, frontWriteOff, haircut, gain]
    have hFrWo := hSwSpec.2.2.2.2.1
    rw [hM_D_pre MktOff.insFronted (by decide) (by decide) (by decide)] at hFrWo
    have hF2 : (acctMktInsFronted mAcct2).toNat = (sPost.readU64 (mData + MktOff.insFronted)).toNat := by
      unfold acctMktInsFronted; rw [hPostM MktOff.insFronted (by decide)]
    exact ⟨fun h => False.elim (by cases h), by rw [hF2]; unfold acctMktInsFronted; split <;> omega⟩
  have hValEq : acctDexVaultBalance dAcct2 = acctDexVaultBalance dAcct1 :=
    dex_read_u64_eq_of_not_in_W hB hD1 h0 rfl hnd0 hDSz2 hDByte2 hMem fun b hb =>
      hNotWD (DexOff.vaultBalance.toNat + b)
        (by have : DexOff.vaultBalance.toNat = 88 := rfl; have : DexOff.size.toNat = 128 := rfl; omega)
        (by have : DexOff.vaultBalance.toNat = 88 := rfl; omega)
  have hFourEq : acctDexFourBuckets dAcct2 = acctDexFourBuckets dAcct1 := by
    have hCapPost : (acctDexTotalCapital dAcct2).toNat = (acctDexTotalCapital dAcct1).toNat + pay.toNat := by
      unfold acctDexTotalCapital; rw [hPostD DexOff.totalCapital (by decide)]
      have hSwC : sPost.readU64 (dData + DexOff.totalCapital) = sD.readU64 (dData + DexOff.totalCapital) :=
        readU64_eq_of_memEqRange (hdV.off_noWrap (by decide) (by decide)).2.1 fun x hx =>
          hSwSpec.1 x (by rintro (h1 | h1 | h1 | h1 | h1 | h1 | h1)
                          · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM hx h1
                          · exact spanValid_field_disj hdV (by decide) (by decide) (by decide) hx h1
                          · exact spanValid_field_disj hdV (by decide) (by decide) (by decide) hx h1
                          · exact spanValid_field_disj hdV (by decide) (by decide) (by decide) hx h1
                          · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM hx h1
                          · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM hx h1
                          · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM hx h1)
      rw [hSwC, hD_sD_eq_sA DexOff.totalCapital (by decide), hDC_A,
          hPayD DexOff.totalCapital (by decide), hPreD DexOff.totalCapital (by decide)]
    have hSw3 := hSwSpec.2.2.1
    rw [hD_sD_eq_sA DexOff.totalInsurance (by decide), hD_sD_eq_sA DexOff.totalResidual (by decide),
        hD_sD_eq_sA DexOff.totalRewards (by decide)] at hSw3
    have hDI_A : sA.readU64 (dData + DexOff.totalInsurance) = sPay.readU64 (dData + DexOff.totalInsurance) :=
      readU64_eq_of_memEqRange (hdV.off_noWrap (by decide) (by decide)).2.1 fun x hx =>
        hOutA x (by rintro (h | h | h | h)
                    · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM hx h
                    · exact spanValid_field_disj hdV (by decide) (by decide) (by decide) hx h
                    · exact spanValid_disj_other_acct hdV hfV (by decide) (by decide) hDisjDF hx h
                    · exact spanValid_field_disj hdV (by decide) (by decide) (by decide) hx h)
    have hDF_A : sA.readU64 (dData + DexOff.totalRewards) = sPay.readU64 (dData + DexOff.totalRewards) :=
      readU64_eq_of_memEqRange (hdV.off_noWrap (by decide) (by decide)).2.1 fun x hx =>
        hOutA x (by rintro (h | h | h | h)
                    · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM hx h
                    · exact spanValid_field_disj hdV (by decide) (by decide) (by decide) hx h
                    · exact spanValid_disj_other_acct hdV hfV (by decide) (by decide) hDisjDF hx h
                    · exact spanValid_field_disj hdV (by decide) (by decide) (by decide) hx h)
    rw [hDI_A, hDF_A, hPayD DexOff.totalInsurance (by decide), hPayD DexOff.totalRewards (by decide),
        hPreD DexOff.totalInsurance (by decide), hPreD DexOff.totalRewards (by decide)] at hSw3
    rw [hPayD DexOff.totalResidual (by decide), hPreD DexOff.totalResidual (by decide)] at hDR_A
    unfold acctDexFourBuckets; rw [hCapPost]
    unfold acctDexTotalInsurance acctDexTotalResidual acctDexTotalRewards
    rw [hPostD DexOff.totalInsurance (by decide), hPostD DexOff.totalResidual (by decide),
        hPostD DexOff.totalRewards (by decide)]; omega
  have hMktOracleEq : acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 ∧
      acctMktKLong mAcct2 = acctMktKLong mAcct1 ∧ acctMktKShort mAcct2 = acctMktKShort mAcct1 :=
    ⟨hMFieldEq MktOff.markPrice (by decide) (by decide) (by decide) (by decide),
     hMFieldEq MktOff.kLong (by decide) (by decide) (by decide) (by decide),
     hMFieldEq MktOff.kShort (by decide) (by decide) (by decide) (by decide)⟩
  exact mkSummary_DMP3 hD1 hD2 hM1 hM2 hP1 hP2 hLiveD1 hLiveD2 hLiveM1 hLiveM2 hLiveP1 hLiveP2
    hDFrozen hMFrozen hPDex2 hPOwn2Pk hPMatch2 hValEq hFourEq hMktOracleEq hExist hNoNew hUnt
    hMktMaxFront hMktPotMutex
    (fun _ => mktInsStepLaw_of_resolved (hMStEq.trans hM1Status) fun hAuthNZ => by
      have hInsLe := hSwSpec.2.2.2.2.2.2.2.2.2.1 (by rw [hAuth_sD]; exact hAuthNZ)
      rw [hM_D_pre MktOff.insurance (by decide) (by decide) (by decide)] at hInsLe
      unfold acctMktInsurance; rw [hPostM MktOff.insurance (by decide)]; exact hInsLe)
    [] (fun _ h => by cases h) [ev]
    (fun e he => by have hEq : e = ev := List.mem_singleton.mp he; subst hEq; dsimp only [ev]; exact Nat.zero_le _)
    (fun hNb _ _ => by
      have hEqs := hNb hLiveM1
      unfold acctMktOiLong acctMktOiShort acctMktRawBasisLong acctMktRawBasisShort acctMktAdlLong acctMktAdlShort at hEqs ⊢
      rw [hMDefEq,
          hMFieldEq MktOff.oiLong (by decide) (by decide) (by decide) (by decide),
          hMFieldEq MktOff.oiShort (by decide) (by decide) (by decide) (by decide),
          hMFieldEq MktOff.rawBasisLong (by decide) (by decide) (by decide) (by decide),
          hMFieldEq MktOff.rawBasisShort (by decide) (by decide) (by decide) (by decide),
          hMFieldEq MktOff.adlLong (by decide) (by decide) (by decide) (by decide),
          hMFieldEq MktOff.adlShort (by decide) (by decide) (by decide) (by decide)]
      exact hEqs)
    (fun _ hAdl _ => by
      have hEqs := hAdl hLiveM1
      unfold acctMktOiLong acctMktOiShort acctMktRawBasisLong acctMktRawBasisShort acctMktAdlLong acctMktAdlShort at hEqs ⊢
      rw [hMFieldEq MktOff.oiLong (by decide) (by decide) (by decide) (by decide),
          hMFieldEq MktOff.oiShort (by decide) (by decide) (by decide) (by decide),
          hMFieldEq MktOff.rawBasisLong (by decide) (by decide) (by decide) (by decide),
          hMFieldEq MktOff.rawBasisShort (by decide) (by decide) (by decide) (by decide),
          hMFieldEq MktOff.adlLong (by decide) (by decide) (by decide) (by decide),
          hMFieldEq MktOff.adlShort (by decide) (by decide) (by decide) (by decide)]
      exact hEqs)
    (fun _ _ _ => ⟨ev, Or.inl (by simp), rfl, hEvValid.1, hEvValid.2, fun _ _ => by
      unfold acctMktAdlLong acctMktAdlShort
      rw [hMFieldEq MktOff.adlLong (by decide) (by decide) (by decide) (by decide),
          hMFieldEq MktOff.adlShort (by decide) (by decide) (by decide) (by decide)]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩⟩)
    (fun u hdex hown => ⟨.claimResolved mKey slotIdx.toNat posPnl.toNat resNum.toNat resDen.toNat pay.toNat,
      hSlotLt, hPayNat, mAcct1, hM1, hLiveM1, hM1Status,
      by unfold acctMktResolvedNum; rw [← hPreM MktOff.resolvedNum (by decide)],
      by unfold acctMktResolvedDen; rw [← hPreM MktOff.resolvedDen (by decide)],
      pAcct1, pAcct2, hP1, hP2, hLiveP1, hLiveP2,
      hPDex2.trans hdex, hPOwn2Pk.trans hown, hLegAct1, hLegMkt1, hOtherLegs, hFC_post, hPLock2⟩)
    (fun hDef1 hDef2 => by rw [hMDefEq] at hDef2; exact absurd hDef1 hDef2)

-- ══════════════════════════════════════════════════════════════════════════════
-- Section 5: Op 10 — `handleRefreshLeg`
-- ══════════════════════════════════════════════════════════════════════════════

private def RefreshW (dData mData fData slotIdx : Ptr) (x : UInt64) : Prop :=
  SettleRefreshFootprint dData mData fData slotIdx x ∨ FreeLegFootprint fData slotIdx x

theorem op10_refreshLeg_summary
    (df : DeploymentFacts) {vaultBump : UInt8}
    (_tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (_hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleRefreshLeg ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers,
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 →
        ∃ r ∈ sum.settleRecords, r.mktKey = m ∧ 0 < r.shortfall) ∧
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := hB.valid_input df.percProgId
  unfold Program.handleRefreshLeg at hCall
  rcases (bind_ok_iff _ _ _ sPre sPost).mp hCall with ⟨⟨n, dex, ixSl, progId⟩, s0, hParse, hRest⟩
  rw [hv.parseIxOnly_valid] at hParse; cases hParse
  rcases bind_require_ok hRest with ⟨hGe3B, hRest⟩
  have h3 : 3 ≤ (txAccSpecs c metas signers).length := by
    have hle : (3 : UInt64) ≤ UInt64.ofNat (txAccSpecs c metas signers).length := of_decide_eq_true hGe3B
    have hnat := UInt64.le_iff_toNat_le.mp hle
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64] at hnat
    have : (3 : UInt64).toNat = 3 := rfl; omega
  have hLenM : 3 ≤ metas.length := by rw [← txAccSpecs_length c metas signers]; exact h3
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h2 : 2 < metas.length := by omega
  rcases (bind_ok_iff _ _ _ sPre sPost).mp hRest with ⟨mkt, s0a, hNc0, hRest⟩
  rw [hv.nextCursor_at (k := 0) (by omega)] at hNc0; cases hNc0
  rcases (bind_ok_iff _ _ _ sPre sPost).mp hRest with ⟨pfl, s0b, hNc1, hRest⟩
  rw [hv.nextCursor_at (k := 1) (by omega)] at hNc1; cases hNc1
  rcases (bind_ok_iff _ _ _ sPre sPost).mp hRest with ⟨_, s0c, hND0, hRest⟩
  rcases (prog_requireNonDup_ok_iff _ sPre s0c).mp hND0 with ⟨hM0, rfl⟩
  rcases (bind_ok_iff _ _ _ sPre sPost).mp hRest with ⟨_, s0d, hND1, hRest⟩
  rcases (prog_requireNonDup_ok_iff _ sPre s0d).mp hND1 with ⟨hM1nd, rfl⟩
  rcases (bind_ok_iff _ _ _ sPre sPost).mp hRest with ⟨_, s0e, hND2, hRest⟩
  rcases (prog_requireNonDup_ok_iff _ sPre s0e).mp hND2 with ⟨hM2nd, rfl⟩
  have hnd0 : ((txAccSpecs c metas signers)[0]'(by omega)).isDup = false := nonDup_of_marker_on_validInput hv (by omega) hM0
  have hnd1 : ((txAccSpecs c metas signers)[1]'(by omega)).isDup = false := nonDup_of_marker_on_validInput hv (by omega) hM1nd
  have hnd2 : ((txAccSpecs c metas signers)[2]'(by omega)).isDup = false := nonDup_of_marker_on_validInput hv (by omega) hM2nd
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRest with ⟨_, hW0, hRest⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRest with ⟨_, hW1, hRest⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRest with ⟨_, hW2, hRest⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRest with ⟨_, hDchk, hRest⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRest with ⟨_, hMchk, hRest⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hRest with ⟨_, hPchk, hRest⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRest with ⟨_, hMDexEqRaw, hRest⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRest with ⟨_, hPDexEqRaw, hRest⟩
  have hDWrit : metaIsWritable metas (metas[0]'h0).key = true :=
    (serializeTx_isWritable_iff c metas signers ix df.percProgId hB h0 hnd0).mp ((prog_requireWritable_ok_iff _ sPre sPre).mp hW0).1
  have hMWrit : metaIsWritable metas (metas[1]'h1).key = true :=
    (serializeTx_isWritable_iff c metas signers ix df.percProgId hB h1 hnd1).mp ((prog_requireWritable_ok_iff _ sPre sPre).mp hW1).1
  have hPWrit : metaIsWritable metas (metas[2]'h2).key = true :=
    (serializeTx_isWritable_iff c metas signers ix df.percProgId hB h2 hnd2).mp ((prog_requireWritable_ok_iff _ sPre sPre).mp hW2).1
  obtain ⟨dAcct1, hD1, hLiveD1, (hdV : DexPtrValid _), _, _, _⟩ := requireDexAcct_ok rfl hB h0 hnd0 hDchk
  obtain ⟨mAcct1, hM1, hLiveM1, _, (hmV : MktPtrValid _), _, _, hMKeyEq⟩ := requireMktAcct_ok rfl hB h0 h1 hnd0 hnd1 hMchk hMDexEqRaw
  obtain ⟨pAcct1, hP1, hLiveP1, _, (hfV : PflPtrValid _), _, _, _⟩ := requirePflAcct_ok rfl hB h0 h2 hnd0 hnd2 hPchk hPDexEqRaw
  have hDSz1 : dAcct1.data.size = DexOff.size.toNat := hLiveD1.2.1
  have hMSz1 : mAcct1.data.size = MktOff.size.toNat := hLiveM1.2.1
  have hPOwn1 : pAcct1.owner = df.percProgId := hLiveP1.1
  have hPSz1 : pAcct1.data.size = PflOff.size.toNat := hLiveP1.2.1
  have hPMag1 : acctMagic pAcct1 = MAGIC_PORTFOLIO := hLiveP1.2.2
  let dPtr := accPtr ACC_MEM_LO specs 0
  let mPtr := accPtr ACC_MEM_LO specs 1
  let fPtr := accPtr ACC_MEM_LO specs 2
  let dData := AccountView.dataPtr dPtr
  let mData := AccountView.dataPtr mPtr
  let fData := AccountView.dataPtr fPtr
  let dKey := (metas[0]'h0).key
  let mKey := (metas[1]'h1).key
  let pKey := (metas[2]'h2).key
  have hOrD : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hD1, hDSz1]
  have hOrM : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hM1, hMSz1]
  have hOrP : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hP1, hPSz1]
  have hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size := slots_data_disjoint (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 hOrD hOrM
  have hDisjDF : spansDisjoint dData DexOff.size fData PflOff.size := slots_data_disjoint (progId := df.percProgId) hB h0 h2 (by omega) hnd0 hnd2 hOrD hOrP
  have hDisjMF : spansDisjoint mData MktOff.size fData PflOff.size := slots_data_disjoint (progId := df.percProgId) hB h1 h2 (by omega) hnd1 hnd2 hOrM hOrP
  -- Status check & `getClockSlot`
  have hR1 := bind_loadU8_ok hRest
  rcases bind_require_ok hR1 with ⟨hStB, hR2⟩
  have hM1NotRes : acctMktStatus mAcct1 ≠ STATUS_RESOLVED := by
    have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.status.toNat)
      (by unfold Chain.acctOrEmpty; rw [hM1, hMSz1]; decide)
    have hOr : c.acctOrEmpty (metas[1]'h1).key = mAcct1 := by unfold Chain.acctOrEmpty; rw [hM1]
    have hOf : UInt64.ofNat MktOff.status.toNat = MktOff.status := rfl
    rw [hOr, hOf] at hR; unfold acctMktStatus; rw [← hR]
    rcases Bool.or_eq_true_iff.mp hStB with h | h <;> (rw [beq_iff_eq.mp h]; decide)
  have hSpPre : StackRoom sPre 1024 := stackRoom_serializeTx c metas signers ix df.percProgId (by decide)
  rw [bind_ok_iff] at hR2; rcases hR2 with ⟨curSlot, sClk, hClk, hR3⟩
  rcases getClockSlot_step curSlot sPre sClk (hSpPre.mono (by omega)) hClk with ⟨_, hClkAcc, hStepClk⟩
  have hSpClk : StackRoom sClk 512 := hStepClk.room_after (hSpPre.mono (by omega))
  have hClkOutM : memEqOutside sClk.mem sPre.mem (MemStackOr (fun _ => False)) := hClkAcc.to_memStackOr
  have hClkOut : ∀ x, ¬ x.toNat < STACK_MEM_HI.toNat → sClk.mem x = sPre.mem x := fun x hx =>
    hClkAcc x (by have := stack_le_accLo; omega)
  -- `findLegLoop` & `leg.market == mkt.key`
  have hR4 := bind_loadU64_ok hR3
  rw [bind_ok_iff] at hR4; rcases hR4 with ⟨slotIdx, sF, hFind, hR5⟩
  have hsF : sF = sClk := findLegLoop_pure fData (sClk.readU64 (mData + MktOff.marketId)) 0 sClk slotIdx sF hFind
  rw [hsF] at hFind hR5
  rcases bind_require_ok hR5 with ⟨hSlotLtB, hR6⟩
  have hSlotLt : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotLtB)
  have hLegActClk : sClk.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 :=
    (findLegLoop_found_active fData (sClk.readU64 (mData + MktOff.marketId)) 0 hFind hSlotLt).2.1
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hR6 with ⟨_, hLegMktRaw, hR7⟩
  have hLegMktClk : readPubkey sClk (AccountView.keyPtr mPtr) = readPubkey sClk (Program.legPtrAt fData slotIdx + LegOff.market) :=
    ((prog_requireKeyEq_ok_iff _ _ _ sClk sClk).mp hLegMktRaw).1
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hLegActPre : sPre.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 := by
    rw [← hLpV.memEqOutside_readU8 (off := LegOff.active) (R := fun _ => False) (by decide) hClkOutM (fun h => h)]; exact hLegActClk
  have hLegMktPre : readPubkey sPre (Program.legPtrAt fData slotIdx + LegOff.market) = mKey := by
    have hLm1 := hLpV.memEqOutside_readPubkey (off := LegOff.market) (R := fun _ => False) (by decide) hClkOutM (fun _ _ h => h)
    have hLm2 : readPubkey sClk (AccountView.keyPtr mPtr) = readPubkey sPre (AccountView.keyPtr mPtr) := by
      have hIm := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
      have hP8 : (mPtr + 8).toNat = mPtr.toNat + 8 := u64_add_toNat_noWrap (by
        have : (8 : UInt64).toNat = 8 := rfl; have := hIm.2.1; dsimp only [mPtr, specs]; omega)
      exact readPubkey_eq_of_memEqRange (by unfold AccountView.keyPtr; rw [hP8]; have := hIm.2.1; dsimp only [mPtr, specs]; omega) fun x hx =>
        hClkAcc x (by unfold AccountView.keyPtr inSpan at hx; rw [hP8] at hx; have := hIm.1; have := stack_le_accLo; dsimp only [mPtr, specs] at hx ⊢; omega)
    rw [← hLm1, ← hLegMktClk, hLm2]; exact hMKeyEq
  obtain ⟨hLegAct1, hLegMkt1⟩ := slot_leg_active_and_market hB h2 hnd2 hP1 hPSz1 hfV hSlotLt hLegActPre hLegMktPre
  -- Read `optFlag` (pure!)
  rcases (do_if_val_jp_ok (s := sClk) hR7) with ⟨optFlag, sOpt, hOptExec, hR8⟩
  have hsOpt : sOpt = sClk := by
    split at hOptExec
    · exact ((loadU8_ok_iff _ _ _ _ _).mp hOptExec).2
    · exact ((pure_ok_iff ..).mp hOptExec).2
  rw [hsOpt] at hR8
  -- Branch on `optFlag == 2` (`probeBankrupt`) vs `optFlag != 2` (`settleAndRefreshLeg` + `freeLegIfEmpty`)
  by_cases hProbe : optFlag == 2
  · -- Branch 1: `probeBankrupt` (ONLY writes `lp.bankruptMark` and `lp.lastRefreshSlot`!)
    simp only [hProbe, ↓reduceIte] at hR8
    have hP1r := bind_loadU8_ok hR8
    have hP2r := bind_loadU64_ok hP1r
    rcases bind_require_ok hP2r with ⟨_, hP3r⟩
    have hP4r := bind_loadU64_ok hP3r
    have hP5r := bind_loadU64_ok hP4r
    rcases bind_require_ok hP5r with ⟨_, hP6r⟩
    rw [bind_ok_iff] at hP6r; rcases hP6r with ⟨loss, sL, hMul, hP7r⟩
    have hMulAcc : AccMemUnchanged sClk sL :=
      (mulDiv64CeilSat_spec _ _ _ loss sClk sL (hSpClk.mono (by omega)) (by decide) hMul).2.1
    have hP8r := bind_loadU64_ok hP7r
    have hP9r := bind_loadU64_ok hP8r
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hP9r with ⟨avail1, _, hP10r⟩
    have hP11r := bind_loadU64_ok hP10r
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hP11r with ⟨availTot, _, hP12r⟩
    rcases bind_require_ok hP12r with ⟨_, hP13r⟩
    rw [bind_ok_iff] at hP13r; rcases hP13r with ⟨_, sBm, hStBm, hStSl⟩
    rw [storeU8_ok_iff] at hStBm; subst sBm
    rw [storeU64_ok_iff] at hStSl; subst sPost
    let ProbeW : UInt64 → Prop := fun x => inSpan (Program.legPtrAt fData slotIdx) PflOff.legStride x
    have hMem : memEqOutside ((sL.writeU8 (Program.legPtrAt fData slotIdx + LegOff.bankruptMark) 1).writeU64
        (Program.legPtrAt fData slotIdx + LegOff.lastRefreshSlot) curSlot).mem sPre.mem (MemStackOr ProbeW) := by
      intro x hx
      have hxStack : ¬ (x.toNat < STACK_MEM_HI.toNat) := fun h => hx (Or.inl h)
      have hxLeg : ¬ ProbeW x := fun h => hx (Or.inr h)
      rw [mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1
            (fun h => hxLeg (hLpV.inSpan_sub (by decide) h)),
          mem_writeU8_outside _ _ x _ (fun h => hxLeg (hLpV.inSpan_sub (by decide) h)),
          hMulAcc x (by have := stack_le_accLo; omega),
          hClkOut x hxStack]
    have ⟨hWSub, hNoHdr⟩ := wSub_and_noHdr_of_subData (progId := df.percProgId) (W := ProbeW) (WrittenKey := fun k => k = pKey) hB
      fun _ h => ⟨2, h2, PflOff.size, hnd2, rfl, hOrP, legPtrAt_inSpan_pfl hfV hSlotLt h⟩
    rcases commitTx_dirty_frame (WrittenKey := fun k => k = pKey) hB hMem hWSub with ⟨hUnt, hExist, hNoNew⟩
    rcases commitTx_written_slot_read hB hP1 h2 rfl hnd2 hPWrit hMem (hNoHdr 2 h2 hnd2) with
      ⟨pAcct2, hP2, hPOwn2, hPSz2, _, hPByte2, _, _, _⟩
    have hNotHdr : ∀ i, i < PflOff.headerSize.toNat → ¬ ProbeW (fData + UInt64.ofNat i) := by
      intro i hi hW
      have hf2 : fData.toNat + PflOff.size.toNat < 2 ^ 64 := hfV.2
      have hSz : PflOff.size.toNat = 976 := rfl; have hHdr : PflOff.headerSize.toNat = 144 := rfl
      have hAi : (fData + UInt64.ofNat i).toNat = fData.toNat + i := u64_add_ofNat_toNat_noWrap (by omega)
      have hLp := legPtrAt_toNat hfV hSlotLt
      unfold ProbeW inSpan at hW; rw [hAi, hLp] at hW; dsimp only [fData, fPtr, specs] at hW; omega
    have hPBytesHdr : ∀ i, i < PflOff.headerSize.toNat → byteArrayRead pAcct2.data i = byteArrayRead pAcct1.data i :=
      written_slot_frozen_bytes hB hP1 h2 rfl hnd2 hPSz2 hPByte2 hMem fun i _ hi => hNotHdr i hi
    have hPMag2 : acctMagic pAcct2 = MAGIC_PORTFOLIO := by
      rw [← hPMag1]; unfold acctMagic
      apply Spec.byteArrayReadU32_eq_of_bytes; intro b hb
      exact hPBytesHdr (0 + b) (by have : PflOff.headerSize.toNat = 144 := rfl; omega)
    have hLiveP2 : isLivePflAcct df.percProgId pAcct2 := ⟨hPOwn2.trans hPOwn1, hPSz2.trans hPSz1, hPMag2⟩
    have hPDex2 : acctPflDex pAcct2 = acctPflDex pAcct1 :=
      pfl_read_pk_eq_of_not_in_W hB hP1 h2 rfl hnd2 hPSz2 hPByte2 hMem fun b hb =>
        hNotHdr (PflOff.dex.toNat + b) (by have : PflOff.dex.toNat = 24 := rfl; have : PflOff.headerSize.toNat = 144 := rfl; omega)
    have hPOwn2Pk : acctPflOwner pAcct2 = acctPflOwner pAcct1 :=
      pfl_read_pk_eq_of_not_in_W hB hP1 h2 rfl hnd2 hPSz2 hPByte2 hMem fun b hb =>
        hNotHdr (PflOff.owner.toNat + b) (by have : PflOff.owner.toNat = 56 := rfl; have : PflOff.headerSize.toNat = 144 := rfl; omega)
    have hPMatch2 : acctPflMatcherCtx pAcct2 = acctPflMatcherCtx pAcct1 :=
      pfl_read_pk_eq_of_not_in_W hB hP1 h2 rfl hnd2 hPSz2 hPByte2 hMem fun b hb =>
        hNotHdr (PflOff.matcherCtx.toNat + b) (by have : PflOff.matcherCtx.toNat = 112 := rfl; have : PflOff.headerSize.toNat = 144 := rfl; omega)
    have hPCap2 : acctPflCapital pAcct2 = acctPflCapital pAcct1 :=
      pfl_read_u64_eq_of_not_in_W hB hP1 h2 rfl hnd2 hPSz2 hPByte2 hMem fun b hb =>
        hNotHdr (PflOff.capital.toNat + b) (by have : PflOff.capital.toNat = 88 := rfl; have : PflOff.headerSize.toNat = 144 := rfl; omega)
    have hPLock2 : acctPflTotalLockedMm pAcct2 = acctPflTotalLockedMm pAcct1 :=
      pfl_read_u64_eq_of_not_in_W hB hP1 h2 rfl hnd2 hPSz2 hPByte2 hMem fun b hb =>
        hNotHdr (PflOff.totalLockedMm.toNat + b) (by have : PflOff.totalLockedMm.toNat = 16 := rfl; have : PflOff.headerSize.toNat = 144 := rfl; omega)
    have hOtherLegs : otherLegsBytesEq pAcct1 pAcct2 slotIdx.toNat :=
      otherLegsBytesEq_of_mem_agree hB hP1 hPSz2 h2 rfl hnd2 hPByte2 hMem fun otherIdx hLt hNe b hb hW =>
        (leg_other_disj_sync_free hfV hSlotLt hLt hNe hb).2 (Or.inr hW)
    refine ⟨{
      dexConservedPres := fun hCon => by
        rcases hCon with ⟨hVt, d, v, hd, hld, hm, hp, h4, hv, hinit, hvm, hvo, hdel, hle⟩
        have hDNeP : df.dexKey ≠ pKey := fun hEq => by rw [hEq] at hd; rw [hP1] at hd; cases hd; exact isLiveDexAcct_not_pfl hld hLiveP1
        have hVNeP : df.vaultTokKey ≠ pKey := fun hEq => by rw [hEq] at hv; rw [hP1] at hv; cases hv; exact prog_ne_spl hPOwn1 hinit
        exact ⟨hVt, d, v, hExist _ d hd hDNeP, hld, hm, hp, h4, hExist _ v hv hVNeP, hinit, hvm, hvo, hdel, hle⟩
      dirtyKeys := dirtyKeysWithNew c metas (fun k => k = pKey)
      untouchedPres := hUnt
      dexBirthFrozen := fun a1 a2 h1' h2' hld => by
        have hNe : df.dexKey ≠ pKey := fun hEq => by rw [hEq] at h1'; rw [hP1] at h1'; cases h1'; exact isLiveDexAcct_not_pfl hld hLiveP1
        rw [hExist _ a1 h1' hNe] at h2'; cases h2'; exact ⟨hld, fun _ _ => rfl⟩
      mktBirthFrozen := fun k a1 a2 h1' h2' hlm1 _ => by
        have hNe : k ≠ pKey := fun hEq => by subst hEq; rw [hP1] at h1'; cases h1'; exact isLiveMktAcct_not_pfl hlm1 hLiveP1
        rw [hExist k a1 h1' hNe] at h2'; cases h2'; exact fun _ _ => rfl
      closedAbsorbing := fun k a1 h1' hcl => by
        have hNe : k ≠ pKey := fun hEq => by subst hEq; rw [hP1] at h1'; cases h1'; exact isLivePflAcct_not_closed hLiveP1 hcl
        exact ⟨a1, hExist k a1 h1' hNe, hcl⟩
      pflOwnerGated := fun k a1 h1' hlp _ => by
        by_cases hk : k = pKey
        · subst hk; rw [hP1] at h1'; cases h1'; exact ⟨pAcct2, hP2, hLiveP2, hPOwn2Pk, hPDex2, hPMatch2⟩
        · exact ⟨a1, hExist k a1 h1' hk, hlp, rfl, rfl, rfl⟩
      mktMaxFrontPres := fun k a1 a2 h1' h2' hMf1 => by
        by_cases hk : k = pKey
        · subst hk; rw [hP2] at h2'; cases h2'; intro hlm; exact absurd hlm (isLivePflAcct_not_mkt hLiveP2)
        · rw [hExist k a1 h1' hk] at h2'; cases h2'; exact hMf1
      mktPotMutexPres := fun k a1 a2 h1' h2' hPm1 => by
        by_cases hk : k = pKey
        · subst hk; rw [hP2] at h2'; cases h2'; intro hlm; exact absurd hlm (isLivePflAcct_not_mkt hLiveP2)
        · rw [hExist k a1 h1' hk] at h2'; cases h2'; exact hPm1
      mktInsStep := fun k a1 a2 h1' h2' _ => by
        by_cases hk : k = pKey
        · subst hk; rw [hP1] at h1'; cases h1'; intro hlm _; exact absurd hlm (isLivePflAcct_not_mkt hLiveP1)
        · rw [hExist k a1 h1' hk] at h2'; cases h2'; exact mktInsStepLaw_of_unchanged rfl rfl
      settleRecords := []
      settleRecordsValid := fun _ h => by cases h
      settleCrossMktIso := fun _ h => by cases h
      oracleMarkClamped := oracleMarkClamped_of_unchanged fun k a1 a2 h1' h2' hlm1 _ => by
        have hNe : k ≠ pKey := fun hEq => by subst hEq; rw [hP1] at h1'; cases h1'; exact isLiveMktAcct_not_pfl hlm1 hLiveP1
        rw [hExist k a1 h1' hNe] at h2'; cases h2'; exact ⟨rfl, rfl, rfl⟩
      mktEvents := []
      mktShortfallFromSettle := fun _ h => by cases h
      mktNoBankruptcyNoAdlPres := fun k a1 a2 h1' h2' hNb _ => by
        by_cases hk : k = pKey
        · subst hk; rw [hP2] at h2'; cases h2'; intro hlm; exact absurd hlm (isLivePflAcct_not_mkt hLiveP2)
        · rw [hExist k a1 h1' hk] at h2'; cases h2'; exact hNb
      mktAdlProRataPres := fun k a1 a2 h1' h2' _ hAdl => by
        by_cases hk : k = pKey
        · subst hk; rw [hP2] at h2'; cases h2'; intro hlm; exact absurd hlm (isLivePflAcct_not_mkt hLiveP2)
        · rw [hExist k a1 h1' hk] at h2'; cases h2'; exact hAdl
      mktValueConserved := fun k a1 a2 h1' h2' hlm1 _ _ _ _ _ => by
        have hNe : k ≠ pKey := fun hEq => by subst hEq; rw [hP1] at h1'; cases h1'; exact isLiveMktAcct_not_pfl hlm1 hLiveP1
        rw [hExist k a1 h1' hNe] at h2'; cases h2'
        exact ⟨MktValueEvent.zero k, Or.inr rfl, rfl, MktValueEvent.zero_valid k a1⟩
      pflBoundedEvent := fun u pk hOk => by
        rcases hOk with ⟨a1, h1', hlp, hdex, hown⟩
        by_cases hk : pk = pKey
        · subst hk; rw [hP1] at h1'; cases h1'
          let zRec := SettleRecord.zero pKey mKey slotIdx.toNat (acctLegSide pAcct1 slotIdx.toNat)
            (acctLegRawBasis pAcct1 slotIdx.toNat).toNat (acctLegEntryK pAcct1 slotIdx.toNat).toNat
            (if acctLegSide pAcct1 slotIdx.toNat = SIDE_LONG then acctMktKLong mAcct1 else acctMktKShort mAcct1).toNat
            (acctLegPosPnl pAcct1 slotIdx.toNat).toNat (acctLegLockedMm pAcct1 slotIdx.toNat).toNat
          have hZLinked : zRec.linkedToChain df.percProgId c :=
            ⟨hSlotLt, pAcct1, mAcct1, hP1, hM1, hLiveP1, hLiveM1, hLegAct1, hLegMkt1,
             rfl, rfl, rfl, rfl, rfl, rfl⟩
          refine ⟨.refreshLeg mKey slotIdx.toNat zRec 0,
            hSlotLt, rfl, rfl, rfl, SettleRecord.zero_valid .., hZLinked,
            pAcct1, pAcct2, hP1, hP2, hLiveP1, hLiveP2,
            hPDex2.trans hdex, hPOwn2Pk.trans hown, hLegAct1, hLegMkt1, hOtherLegs, ?_, ?_⟩
          · unfold acctPflTotalCap; rw [hPCap2, hPLock2]; omega
          · unfold acctPflTotalCap; rw [hPCap2, hPLock2]; omega
        · exact ⟨.noop, ⟨a1, a1, h1', hExist pk a1 h1' hk, hlp, hlp, hdex, hown, rfl, rfl, allLegsBytesEq_refl a1⟩⟩
    }, ?_, ?_, ?_⟩
    · intro m a1 h1' hlm1
      have hNe : m ≠ pKey := fun hEq => by subst hEq; rw [hP1] at h1'; cases h1'; exact isLiveMktAcct_not_pfl hlm1 hLiveP1
      exact ⟨a1, hExist m a1 h1' hNe, Or.inl hlm1⟩
    · intro m a1 a2 h1' h2' hlm1 _ hDef1 hDef2
      have hNe : m ≠ pKey := fun hEq => by subst hEq; rw [hP1] at h1'; cases h1'; exact isLiveMktAcct_not_pfl hlm1 hLiveP1
      rw [hExist m a1 h1' hNe] at h2'; cases h2'; exact absurd hDef1 hDef2
    · intro m a2 hNone h2' hlm2
      by_cases hm : m = pKey
      · subst hm; rw [hP1] at hNone; cases hNone
      · rw [hNoNew m a2 h2' hm (by rw [hlm2.2.1]; decide)] at hNone; cases hNone
  · -- Branch 2: `optFlag != 2` (`settleAndRefreshLeg(..., false)` + `freeLegIfEmpty`)
    simp only [hProbe, Bool.false_eq_true, ↓reduceIte] at hR8
    let forceHaircut := optFlag != 0
    have hR9 : (do
        let _ ← Program.settleAndRefreshLeg dData mData fData slotIdx curSlot forceHaircut false
        Program.freeLegIfEmpty fData slotIdx) sClk = .ok () sPost := by
      split at hR8
      · rcases bind_require_ok hR8 with ⟨_, hFH1⟩
        rw [bind_ok_iff] at hFH1; rcases hFH1 with ⟨own, s1a, hNc, hFH2⟩
        have hs1a := PureM.nextCursor _ sClk own s1a hNc; rw [hs1a] at hFH2
        rw [bind_ok_iff] at hFH2; rcases hFH2 with ⟨_, s1b, hND, hFH3⟩
        rcases (prog_requireNonDup_ok_iff _ sClk s1b).mp hND with ⟨_, hs1b⟩; rw [hs1b] at hFH3
        rcases bind_pureM_ok (pureM_prog_requireSigner _) hFH3 with ⟨_, _, hFH4⟩
        rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hFH4 with ⟨_, _, hFH5⟩
        have hFH6 := bind_loadU64_ok hFH5
        exact (bind_require_ok hFH6).2
      · exact hR8
    rw [bind_ok_iff] at hR9; rcases hR9 with ⟨sf, sSet, hSet, hFree⟩
    have hSetSpec := kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot sf forceHaircut false
      sClk sSet hdV hmV hfV hSlotLt hDisjDM hDisjDF hDisjMF (hSpClk.mono (by omega)) hSet
    have hExtra := settleAndRefreshLeg_extra_bounds dData mData fData slotIdx curSlot sf forceHaircut false
      sClk sSet hdV hmV hfV hSlotLt hDisjDM hDisjDF hDisjMF (hSpClk.mono (by omega)) hSet
    have hFreeSpec := kernel_freeLegIfEmpty_spec fData slotIdx sSet sPost hfV hSlotLt hFree
    have hSf0 : sf = 0 := hSetSpec.2.2.2.2.2.2.2.1 rfl
    have hMem : memEqOutside sPost.mem sPre.mem (MemStackOr (RefreshW dData mData fData slotIdx)) := by
      intro x hx
      have hxStack : ¬ (x.toNat < STACK_MEM_HI.toNat) := fun h => hx (Or.inl h)
      have hxW : ¬ RefreshW dData mData fData slotIdx x := fun h => hx (Or.inr h)
      rw [hFreeSpec.1 x (fun h => hxW (Or.inr h)),
          hSetSpec.1 x (by rintro (h | h); exact hxStack h; exact hxW (Or.inl h)),
          hClkOut x hxStack]
    -- Embed RefreshW into data spans & slots 0, 1, 2
    let WKey : Pubkey → Prop := fun k => k = dKey ∨ k = mKey ∨ k = pKey
    have ⟨hWSub, hNoHdr⟩ := wSub_and_noHdr_of_subData (progId := df.percProgId) (W := RefreshW dData mData fData slotIdx) (WrittenKey := WKey) hB fun _ hW => by
      rcases hW with hS | hF
      · rcases settleRefreshFootprint_sub hdV hmV hfV hSlotLt hS with hD | hM | hP
        · exact ⟨0, h0, DexOff.size, hnd0, Or.inl rfl, hOrD, hD⟩
        · exact ⟨1, h1, MktOff.size, hnd1, Or.inr (Or.inl rfl), hOrM, hM⟩
        · exact ⟨2, h2, PflOff.size, hnd2, Or.inr (Or.inr rfl), hOrP, hP⟩
      · exact ⟨2, h2, PflOff.size, hnd2, Or.inr (Or.inr rfl), hOrP, freeLegFootprint_sub hfV hSlotLt hF⟩
    rcases commitTx_dirty_frame (WrittenKey := WKey) hB hMem hWSub with ⟨hUnt, hExist, hNoNew⟩
    rcases commitTx_written_slot_read hB hD1 h0 rfl hnd0 hDWrit hMem (hNoHdr 0 h0 hnd0) with
      ⟨dAcct2, hD2, hDOwn2, hDSz2, _, hDByte2, _, hDU64_2, _⟩
    rcases commitTx_written_slot_read hB hM1 h1 rfl hnd1 hMWrit hMem (hNoHdr 1 h1 hnd1) with
      ⟨mAcct2, hM2, hMOwn2, hMSz2, _, hMByte2, _, hMU64_2, _⟩
    rcases commitTx_written_slot_read hB hP1 h2 rfl hnd2 hPWrit hMem (hNoHdr 2 h2 hnd2) with
      ⟨pAcct2, hP2, hPOwn2, hPSz2, _, hPByte2, _, hPU64_2, _⟩
    -- Byte exclusion helpers
    have ⟨hSRD, hSRM, hSRF, hSRO⟩ := settleRefreshFootprint_disj_all hdV hmV hfV hSlotLt hDisjDM hDisjDF hDisjMF
    have hNotWD : ∀ i, i < DexOff.size.toNat → (i < 96 ∨ 120 ≤ i) →
        ¬ RefreshW dData mData fData slotIdx (dData + UInt64.ofNat i) := fun i hi h96 hW =>
      hW.elim (hSRD i hi h96) (fun hF => byte_not_inSpan_other hdV hi hDisjDF.symm (freeLegFootprint_sub hfV hSlotLt hF))
    have hNotWM : ∀ i, i < MktOff.size.toNat → i ≠ 5 → (i < 120 ∨ 128 ≤ i) → (i < 176 ∨ 200 ≤ i) → (i < 360 ∨ 368 ≤ i) →
        ¬ RefreshW dData mData fData slotIdx (mData + UInt64.ofNat i) := fun i hi h5 h120 h176 h360 hW =>
      hW.elim (hSRM i hi h5 h120 h176 h360) (fun hF => byte_not_inSpan_other hmV hi hDisjMF.symm (freeLegFootprint_sub hfV hSlotLt hF))
    have hNotWF : ∀ i, i < PflOff.size.toNat →
        (PflBirthFrozenOff i ∨ (PflOff.matcherCtx.toNat ≤ i ∧ i < PflOff.matcherCtx.toNat + 32)) →
        ¬ RefreshW dData mData fData slotIdx (fData + UInt64.ofNat i) := fun i hi hF hW =>
      hW.elim (hSRF i hi hF) (freeLegFootprint_disj_pfl_hdr hfV hSlotLt hi
        (by have : PflOff.legCount.toNat = 4 := rfl; have : PflOff.matcherCtx.toNat = 112 := rfl
            rcases hF with h1 | h2; unfold PflBirthFrozenOff at h1; omega; omega)
        (by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.matcherCtx.toNat = 112 := rfl
            rcases hF with h1 | h2; unfold PflBirthFrozenOff at h1; omega; omega))
    -- Frozen bytes & liveness
    have ⟨hDFrozen, hLiveD2⟩ := commit_dex_frozen_live hB h0 hnd0 hD1 hLiveD1 hDOwn2 hDSz2 hDByte2 hMem
      fun i hi hF => hNotWD i hi (Or.inl (by unfold DexBirthFrozenOff at hF; omega))
    have ⟨hMFrozen, hLiveM2⟩ := commit_mkt_frozen_live hB h1 hnd1 hM1 hLiveM1 hMOwn2 hMSz2 hMByte2 hMem
      fun i hi hF => hNotWM i hi (by unfold MktBirthFrozenOff at hF; omega)
        (by unfold MktBirthFrozenOff at hF; omega) (by unfold MktBirthFrozenOff at hF; omega) (by unfold MktBirthFrozenOff at hF; omega)
    have ⟨hLiveP2, hPDex2, hPOwn2Pk, hPMatch2⟩ := commit_pfl_live_and_fields hB h2 hnd2 hP1 hLiveP1 hPOwn2 hPSz2 hPByte2 hMem
      fun i hi hF => hNotWF i hi hF
    have hOtherLegs : otherLegsBytesEq pAcct1 pAcct2 slotIdx.toNat :=
      otherLegsBytesEq_of_mem_agree hB hP1 hPSz2 h2 rfl hnd2 hPByte2 hMem fun otherIdx hLt hNe b hb hW =>
        hW.elim (hSRO otherIdx hLt hNe b hb) (leg_other_disj_sync_free hfV hSlotLt hLt hNe hb).2
    -- Readback helpers between `ChainAcct` and `sClk` / `sSet`
    have hMFieldEq : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
        (off.toNat + 8 ≤ 5 ∨ 6 ≤ off.toNat) → (off.toNat + 8 ≤ 120 ∨ 128 ≤ off.toNat) →
        (off.toNat + 8 ≤ 176 ∨ 200 ≤ off.toNat) → (off.toNat + 8 ≤ 360 ∨ 368 ≤ off.toNat) →
        byteArrayReadU64 mAcct2.data off.toNat = byteArrayReadU64 mAcct1.data off.toNat :=
      fun off hfit h5 h120 h176 h360 => mkt_read_eq_of_not_in_W hB hM1 h1 rfl hnd1 hMSz2 hMByte2 hMem
        fun b hb => hNotWM (off.toNat + b) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hClkD : ∀ off : UInt64, off.toNat + 8 ≤ DexOff.size.toNat →
        sClk.readU64 (dData + off) = byteArrayReadU64 dAcct1.data off.toNat := fun off hfit =>
      slot_readU64_of_accUnchanged hB h0 hnd0 hD1 hDSz1 hdV hClkOutM hfit
    have hClkM : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
        sClk.readU64 (mData + off) = byteArrayReadU64 mAcct1.data off.toNat := fun off hfit =>
      slot_readU64_of_accUnchanged hB h1 hnd1 hM1 hMSz1 hmV hClkOutM hfit
    have hClkF : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
        sClk.readU64 (fData + off) = byteArrayReadU64 pAcct1.data off.toNat := fun off hfit =>
      slot_readU64_of_accUnchanged hB h2 hnd2 hP1 hPSz1 hfV hClkOutM hfit
    have hPostD : ∀ off : UInt64, off.toNat + 8 ≤ DexOff.size.toNat →
        byteArrayReadU64 dAcct2.data off.toNat = sSet.readU64 (dData + off) := fun off hfit => by
      have hR := hDU64_2 off.toNat (by rw [hDSz1]; exact hfit); rw [UInt64.ofNat_toNat] at hR; rw [hR]
      exact readU64_eq_of_memEqRange (hdV.off_noWrap hfit (by decide)).2.1 fun x hx =>
        hFreeSpec.1 x (fun h => not_inSpan_of_spansDisjoint hDisjDF (freeLegFootprint_sub hfV hSlotLt h) (hdV.inSpan_sub hfit hx))
    have hPostM : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
        byteArrayReadU64 mAcct2.data off.toNat = sSet.readU64 (mData + off) := fun off hfit => by
      have hR := hMU64_2 off.toNat (by rw [hMSz1]; exact hfit); rw [UInt64.ofNat_toNat] at hR; rw [hR]
      exact readU64_eq_of_memEqRange (hmV.off_noWrap hfit (by decide)).2.1 fun x hx =>
        hFreeSpec.1 x (fun h => not_inSpan_of_spansDisjoint hDisjMF (freeLegFootprint_sub hfV hSlotLt h) (hmV.inSpan_sub hfit hx))
    have hPostF : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
        byteArrayReadU64 pAcct2.data off.toNat = sPost.readU64 (fData + off) := fun off hfit => by
      have hR := hPU64_2 off.toNat (by rw [hPSz1]; exact hfit); rw [UInt64.ofNat_toNat] at hR; exact hR
    have hDefPre : sClk.readU8 (mData + MktOff.deficitMode) = acctMktDeficitMode mAcct1 :=
      slot_readU8_of_accUnchanged hB h1 hnd1 hM1 hMSz1 hmV hClkOutM (by decide)
    have hDefPost : acctMktDeficitMode mAcct2 = sSet.readU8 (mData + MktOff.deficitMode) := by
      unfold acctMktDeficitMode
      rw [hMByte2 MktOff.deficitMode.toNat (by rw [hMSz1]; decide)]
      have hEq : UInt64.ofNat MktOff.deficitMode.toNat = MktOff.deficitMode := rfl
      rw [hEq]
      exact hFreeSpec.1 _ (fun h => not_inSpan_of_spansDisjoint hDisjMF (freeLegFootprint_sub hfV hSlotLt h)
        (hmV.inSpan_sub (off := MktOff.deficitMode) (w := 1) (by decide) (by unfold inSpan; have : (1 : UInt64).toNat = 1 := rfl; omega)))
    -- Build linked SettleRecord & MktValueEvent
    obtain ⟨sRec, hRecP, hRecM, hRecIdx, hRecSide, hRecRawB, hRecEK, hRecKS, hRecPos, hRecLock, hRecSf, hRecValid, _, haircut, hP4Eq⟩ :=
      kernel_settleAndRefreshLeg_record_spec pKey mKey dData mData fData slotIdx curSlot sf forceHaircut false
        sClk sSet hdV hmV hfV hSlotLt hDisjDM hDisjDF hDisjMF (hSpClk.mono (by omega)) hSet
    have hRecLinked : sRec.linkedToChain df.percProgId c :=
      settleRecord_linkedToChain_of_slot hB h1 h2 hnd1 hnd2 hM1 hLiveM1 hP1 hLiveP1 hmV hfV hSlotLt hLegAct1 hLegMkt1
        (hmV.memEqOutside_readU64 (R := fun _ => False) (by decide) (AccMemUnchanged.to_memStackOr hClkOut) (fun _ _ h => h))
        (hmV.memEqOutside_readU64 (R := fun _ => False) (by decide) (AccMemUnchanged.to_memStackOr hClkOut) (fun _ _ h => h))
        (fun x hx => hClkOut x (fun hlt => by have := (legPtrAt_inSpan_pfl hfV hSlotLt hx).1; have := hfV.1; omega))
        hRecP hRecM hRecIdx hRecSide hRecRawB hRecEK hRecKS hRecPos hRecLock
    have hRecLoss : sRec.loss = (if sClk.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) ≠ SIDE_FLAT ∧
        0 < (sClk.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat ∧
        (sClk.readU64 (mData + (if sClk.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort))).toNat <
          (sClk.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)).toNat
      then mulDivCeilSatNat (sClk.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat
        ((sClk.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)).toNat -
         (sClk.readU64 (mData + (if sClk.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort))).toNat)
        POS_SCALE.toNat else 0) := by
      have hL := hRecValid.1
      rw [hRecSide, hRecRawB, hRecEK, hRecKS] at hL; exact hL
    let ev : MktValueEvent := ⟨mKey, sRec.gain, sRec.loss, 0, haircut, 0, false, 0, 0⟩
    have hEvValid : (ev.adlTriggered = true → 0 < ev.shortfall) ∧
        ev.haircut + ev.frontWriteOff + (acctMktTotalPosPnl mAcct2).toNat + (acctMktRealizedPool mAcct1).toNat +
          (acctMktInsFronted mAcct2).toNat + ev.loss =
          (acctMktTotalPosPnl mAcct1).toNat + (acctMktRealizedPool mAcct2).toNat +
            (acctMktInsFronted mAcct1).toNat + ev.dust + ev.gain + ev.shortfall := by
      dsimp only [ev]
      refine ⟨fun h => False.elim (by cases h), ?_⟩
      unfold acctMktTotalPosPnl acctMktRealizedPool acctMktInsFronted
      rw [hPostM MktOff.totalPosPnl (by decide), hPostM MktOff.realizedPool (by decide), hPostM MktOff.insFronted (by decide),
          ← hClkM MktOff.totalPosPnl (by decide), ← hClkM MktOff.realizedPool (by decide), ← hClkM MktOff.insFronted (by decide)]
      rw [hSf0] at hRecSf; have : (0 : UInt64).toNat = 0 := rfl; omega
    have hLegLock1Eq : (sClk.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat =
        (acctLegLockedMm pAcct1 slotIdx.toNat).toNat :=
      slot_legLockedMm_eq hB h2 hnd2 hP1 hPSz1 hfV hSlotLt hClkOutM
    have hValEq : acctDexVaultBalance dAcct2 = acctDexVaultBalance dAcct1 :=
      dex_read_u64_eq_of_not_in_W hB hD1 h0 rfl hnd0 hDSz2 hDByte2 hMem fun b hb =>
        hNotWD (DexOff.vaultBalance.toNat + b)
          (by have : DexOff.vaultBalance.toNat = 88 := rfl; have : DexOff.size.toNat = 128 := rfl; omega)
          (Or.inl (by have : DexOff.vaultBalance.toNat = 88 := rfl; omega))
    have hFourEq : acctDexFourBuckets dAcct2 = acctDexFourBuckets dAcct1 := by
      have hRewEq : acctDexTotalRewards dAcct2 = acctDexTotalRewards dAcct1 :=
        dex_read_u64_eq_of_not_in_W hB hD1 h0 rfl hnd0 hDSz2 hDByte2 hMem fun b hb =>
          hNotWD (DexOff.totalRewards.toNat + b)
            (by have : DexOff.totalRewards.toNat = 120 := rfl; have : DexOff.size.toNat = 128 := rfl; omega)
            (Or.inr (by have : DexOff.totalRewards.toNat = 120 := rfl; omega))
      have hCIR := hSetSpec.2.2.1
      rw [hClkD DexOff.totalCapital (by decide), hClkD DexOff.totalInsurance (by decide),
          hClkD DexOff.totalResidual (by decide)] at hCIR
      unfold acctDexFourBuckets; rw [hRewEq]
      unfold acctDexTotalCapital acctDexTotalInsurance acctDexTotalResidual
      rw [hPostD DexOff.totalCapital (by decide), hPostD DexOff.totalInsurance (by decide),
          hPostD DexOff.totalResidual (by decide)]; omega
    have hMktOracleEq : acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 ∧
        acctMktKLong mAcct2 = acctMktKLong mAcct1 ∧ acctMktKShort mAcct2 = acctMktKShort mAcct1 :=
      ⟨hMFieldEq MktOff.markPrice (by decide) (by decide) (by decide) (by decide) (by decide),
       hMFieldEq MktOff.kLong (by decide) (by decide) (by decide) (by decide) (by decide),
       hMFieldEq MktOff.kShort (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    have hMStEq : acctMktStatus mAcct2 = acctMktStatus mAcct1 :=
      written_slot_frozen_bytes hB hM1 h1 rfl hnd1 hMSz2 hMByte2 hMem (Off := fun i => i = MktOff.status.toNat)
        (fun _ _ hEq => by subst hEq; exact hNotWM _ (by decide) (by decide) (by decide) (by decide) (by decide)) _ rfl
    have hMaxEq : acctMktMaxFrontBps mAcct2 = acctMktMaxFrontBps mAcct1 :=
      (mktBirthFrozen_preserves_fields hMFrozen).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hMaxClk : sClk.readU16 (mData + MktOff.maxFrontBps) = acctMktMaxFrontBps mAcct1 :=
      slot_readU16_of_accUnchanged hB h1 hnd1 hM1 hMSz1 hmV hClkOutM (by decide)
    have hMaxSet : acctMktMaxFrontBps mAcct2 = sSet.readU16 (mData + MktOff.maxFrontBps) := by
      rw [hMaxEq, ← hMaxClk, settleRefresh_maxFrontBps_eq hdV hmV hfV hSlotLt hDisjDM hDisjMF hSetSpec.1]
    have hMktMaxFront : ChainMktMaxFrontValid df.percProgId mAcct1 → ChainMktMaxFrontValid df.percProgId mAcct2 :=
      chainMktMaxFrontValid_pres_of_svm hLiveM1 hMaxClk
        (hClkM MktOff.insFronted (by decide))
        hMaxSet (hPostM MktOff.insFronted (by decide))
        hSetSpec.2.2.2.1.2.2.1
    have hMktPotMutex : ChainMktPotMutex df.percProgId mAcct1 → ChainMktPotMutex df.percProgId mAcct2 :=
      chainMktPotMutex_pres_of_svm hLiveM1
        (hClkM MktOff.realizedPool (by decide)) (hClkM MktOff.insFronted (by decide))
        (hPostM MktOff.realizedPool (by decide)) (hPostM MktOff.insFronted (by decide))
        hSetSpec.2.2.2.1.2.2.2.2
    have hNavEq : (acctMktInsurance mAcct2).toNat + (acctMktInsFronted mAcct2).toNat =
        (acctMktInsurance mAcct1).toNat + (acctMktInsFronted mAcct1).toNat := by
      unfold acctMktInsurance acctMktInsFronted
      rw [hPostM MktOff.insurance (by decide), hPostM MktOff.insFronted (by decide),
          ← hClkM MktOff.insurance (by decide), ← hClkM MktOff.insFronted (by decide)]
      exact hSetSpec.2.2.2.1.1
    have hInsCap : (acctMktInsurance mAcct1).toNat ≤ (acctMktInsurance mAcct2).toNat ∨
        (acctMktInsFronted mAcct2).toNat * BPS_DEN.toNat ≤
          ((acctMktInsurance mAcct2).toNat + (acctMktInsFronted mAcct2).toNat) * (acctMktMaxFrontBps mAcct1).toNat := by
      unfold acctMktInsurance acctMktInsFronted
      rw [hPostM MktOff.insurance (by decide), hPostM MktOff.insFronted (by decide),
          ← hClkM MktOff.insurance (by decide), ← hMaxClk]
      exact hSetSpec.2.2.2.1.2.2.2.1
    exact mkSummary_DMP3 hD1 hD2 hM1 hM2 hP1 hP2 hLiveD1 hLiveD2 hLiveM1 hLiveM2 hLiveP1 hLiveP2
      hDFrozen hMFrozen hPDex2 hPOwn2Pk hPMatch2 hValEq hFourEq hMktOracleEq hExist hNoNew hUnt
      hMktMaxFront hMktPotMutex (fun _ => mktInsStepLaw_of_settle (by rw [hMStEq]; exact hM1NotRes) hNavEq hInsCap)
      [sRec] (fun r hr => by have hEq := List.mem_singleton.mp hr; subst hEq; exact ⟨hRecValid, hRecLinked⟩)
      [ev] (fun e he => by have hEq := List.mem_singleton.mp he; subst hEq; dsimp only [ev]; exact Nat.zero_le _)
      (fun hNb _ _ => by
        have hEqs := hNb hLiveM1
        have hOiL := hMFieldEq MktOff.oiLong (by decide) (by decide) (by decide) (by decide) (by decide)
        have hOiS := hMFieldEq MktOff.oiShort (by decide) (by decide) (by decide) (by decide) (by decide)
        have hRL := hMFieldEq MktOff.rawBasisLong (by decide) (by decide) (by decide) (by decide) (by decide)
        have hRS := hMFieldEq MktOff.rawBasisShort (by decide) (by decide) (by decide) (by decide) (by decide)
        have hAL := hMFieldEq MktOff.adlLong (by decide) (by decide) (by decide) (by decide) (by decide)
        have hAS := hMFieldEq MktOff.adlShort (by decide) (by decide) (by decide) (by decide) (by decide)
        unfold acctMktOiLong acctMktOiShort acctMktRawBasisLong acctMktRawBasisShort acctMktAdlLong acctMktAdlShort at hEqs ⊢
        rw [hOiL, hOiS, hRL, hRS, hAL, hAS]
        refine ⟨?_, hEqs.2.1, hEqs.2.2⟩
        intro hDef2
        by_cases hDef1 : acctMktDeficitMode mAcct1 = 0
        · exact hEqs.1 hDef1
        · have ⟨hRL0, hRS0⟩ := hExtra.2.2 (by rw [hDefPre]; exact hDef1) (by rw [← hDefPost]; exact hDef2)
          rw [hClkM MktOff.rawBasisLong (by decide)] at hRL0
          rw [hClkM MktOff.rawBasisShort (by decide)] at hRS0
          have ⟨hO1, hA1⟩ := hEqs.2.1 hRL0; have ⟨hO2, hA2⟩ := hEqs.2.2 hRS0
          exact ⟨by rw [hO1, hRL0], by rw [hO2, hRS0], hA1, hA2⟩)
      (fun _ hAdl _ => by
        have hEqs := hAdl hLiveM1
        unfold acctMktOiLong acctMktOiShort acctMktRawBasisLong acctMktRawBasisShort acctMktAdlLong acctMktAdlShort at hEqs ⊢
        rw [hMFieldEq MktOff.oiLong (by decide) (by decide) (by decide) (by decide) (by decide),
            hMFieldEq MktOff.oiShort (by decide) (by decide) (by decide) (by decide) (by decide),
            hMFieldEq MktOff.rawBasisLong (by decide) (by decide) (by decide) (by decide) (by decide),
            hMFieldEq MktOff.rawBasisShort (by decide) (by decide) (by decide) (by decide) (by decide),
            hMFieldEq MktOff.adlLong (by decide) (by decide) (by decide) (by decide) (by decide),
            hMFieldEq MktOff.adlShort (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hEqs)
      (fun _ _ _ => ⟨ev, Or.inl (by simp), rfl, hEvValid.1, hEvValid.2, fun _ _ => by
        unfold acctMktAdlLong acctMktAdlShort
        rw [hMFieldEq MktOff.adlLong (by decide) (by decide) (by decide) (by decide) (by decide),
            hMFieldEq MktOff.adlShort (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact ⟨Nat.le_refl _, Nat.le_refl _⟩⟩)
      (fun u hdex hown => by
        have hCap2 : (acctPflCapital pAcct2).toNat = (sSet.readU64 (fData + PflOff.capital)).toNat := by
          unfold acctPflCapital; rw [hPostF PflOff.capital (by decide), hFreeSpec.2.2.1]
        have hLock2 : (acctPflTotalLockedMm pAcct2).toNat = (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat := by
          unfold acctPflTotalLockedMm; rw [hPostF PflOff.totalLockedMm (by decide), hFreeSpec.2.2.2]
        have hCap1 : (acctPflCapital pAcct1).toNat = (sClk.readU64 (fData + PflOff.capital)).toNat := by
          unfold acctPflCapital; rw [hClkF PflOff.capital (by decide)]
        have hLock1 : (acctPflTotalLockedMm pAcct1).toNat = (sClk.readU64 (fData + PflOff.totalLockedMm)).toNat := by
          unfold acctPflTotalLockedMm; rw [hClkF PflOff.totalLockedMm (by decide)]
        refine ⟨.refreshLeg mKey slotIdx.toNat sRec 0,
          hSlotLt, hRecP, hRecM, hRecIdx, hRecValid, hRecLinked,
          pAcct1, pAcct2, hP1, hP2, hLiveP1, hLiveP2,
          hPDex2.trans hdex, hPOwn2Pk.trans hown, hLegAct1, hLegMkt1, hOtherLegs, ?_, ?_⟩
        · unfold acctPflTotalCap; rw [hCap1, hLock1, hCap2, hLock2, hRecLoss]; have := hExtra.1; omega
        · unfold acctPflTotalCap; rw [hCap1, hLock1, hCap2, hLock2, ← hLegLock1Eq]; exact hSetSpec.2.2.2.2.2.1)
      (fun hDef1 hDef2 => by
        have hDef0 := hSetSpec.2.2.2.2.2.2.2.2.1 (hSetSpec.2.2.2.2.2.2.2.1 rfl) (by rw [hDefPre]; exact hDef1)
        rw [← hDefPost] at hDef0; exact absurd hDef0 hDef2)

-- ══════════════════════════════════════════════════════════════════════════════
-- Section 6: Op 13 — `handleClearDeadLeg`
-- ══════════════════════════════════════════════════════════════════════════════

private theorem deriveAdlNat_props (oi rawB : UInt64) (hle : oi.toNat ≤ rawB.toNat) :
    deriveAdlNat oi.toNat rawB.toNat ≤ ADL_ONE.toNat ∧
    deriveAdlNat oi.toNat rawB.toNat * rawB.toNat ≤ ADL_ONE.toNat * oi.toNat ∧
    (rawB = 0 → oi = 0 ∧ deriveAdlNat oi.toNat rawB.toNat = ADL_ONE.toNat) ∧
    (oi = rawB → deriveAdlNat oi.toNat rawB.toNat = ADL_ONE.toNat) ∧
    (0 < rawB.toNat → ADL_ONE.toNat * oi.toNat < (deriveAdlNat oi.toNat rawB.toNat + 1) * rawB.toNat) := by
  have hBr := deriveAdlNat_bracket hle
  refine ⟨deriveAdlNat_le_adlOne _ _, hBr.1, ?_, ?_, hBr.2⟩
  · intro hr0; subst hr0
    exact ⟨UInt64.toNat_inj.mp (by change oi.toNat = 0; change oi.toNat ≤ 0 at hle; omega),
           by unfold deriveAdlNat; simp⟩
  · intro hEq; subst hEq; unfold deriveAdlNat; simp

private theorem clearDead_cap_jp {rawB oi r : UInt64} {s sPost : SvmState} {jp : UInt64 → SolanaM Unit}
    (hSp : StackRoom s 8)
    (h : (if (oi == 0 || r == 0) = true then (pure 0 >>= jp)
          else if (oi == r) = true then (pure (if rawB < oi then rawB else oi) >>= jp)
          else (Math.mulDiv64 rawB oi r >>= jp)) s = .ok () sPost) :
    ∃ cap s1, AccMemUnchanged s s1 ∧ StackStep s s1 8 ∧ jp cap s1 = .ok () sPost := by
  split at h
  · rw [bind_ok_iff] at h; rcases h with ⟨cap, s1, hp, hk⟩; rw [pure_ok_iff] at hp; rcases hp with ⟨rfl, hs1⟩; subst s1
    exact ⟨_, s, AccMemUnchanged.refl s, StackStep.refl s 8, hk⟩
  · split at h
    · rw [bind_ok_iff] at h; rcases h with ⟨cap, s1, hp, hk⟩; rw [pure_ok_iff] at hp; rcases hp with ⟨rfl, hs1⟩; subst s1
      exact ⟨_, s, AccMemUnchanged.refl s, StackStep.refl s 8, hk⟩
    · rw [bind_ok_iff] at h; rcases h with ⟨cap, s1, hmd, hk⟩
      have ⟨_, _, _, _, hSt, hAcc, _, _⟩ := MathSpecs.mulDiv64_full_spec rawB oi r cap s s1 hSp hmd
      exact ⟨cap, s1, hAcc, hSt, hk⟩

private def ClearDeadLegW (dData mData fData slotIdx : Ptr) (x : UInt64) : Prop :=
  SettleRefreshFootprint dData mData fData slotIdx x ∨
  FreeLegFootprint fData slotIdx x ∨
  inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.adlLong) 8 x ∨
  inSpan (mData + MktOff.rawBasisShort) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x ∨
  inSpan (mData + MktOff.activeLegs) 8 x

theorem op13_clearDeadLeg_summary
    (df : DeploymentFacts) {vaultBump : UInt8}
    (_tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (_hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleClearDeadLeg ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers,
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 →
        ∃ r ∈ sum.settleRecords, r.mktKey = m ∧ 0 < r.shortfall) ∧
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := hB.valid_input df.percProgId
  unfold Program.handleClearDeadLeg at hCall
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨⟨dex, mkt, pfl, ixSl, progId⟩, s0, hParse, hRest⟩
  rcases hv.parseStrict3_ok hParse with ⟨rfl, h3, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2⟩
  have hLenM : 3 ≤ metas.length := by rw [← txAccSpecs_length c metas signers]; exact h3
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h2 : 2 < metas.length := by omega
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hRest with ⟨_, hW0, hR1⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hR1 with ⟨_, hW1, hR2⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hR2 with ⟨_, hW2, hR3⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hR3 with ⟨_, hDchk, hR4⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hR4 with ⟨_, hMchk, hR5⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hR5 with ⟨_, hPchk, hR6⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hR6 with ⟨_, hMDexEqRaw, hR7⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hR7 with ⟨_, hPDexEqRaw, hR8⟩
  have hDWrit : metaIsWritable metas (metas[0]'h0).key = true :=
    (serializeTx_isWritable_iff c metas signers ix df.percProgId hB h0 hnd0).mp ((prog_requireWritable_ok_iff _ sPre sPre).mp hW0).1
  have hMWrit : metaIsWritable metas (metas[1]'h1).key = true :=
    (serializeTx_isWritable_iff c metas signers ix df.percProgId hB h1 hnd1).mp ((prog_requireWritable_ok_iff _ sPre sPre).mp hW1).1
  have hPWrit : metaIsWritable metas (metas[2]'h2).key = true :=
    (serializeTx_isWritable_iff c metas signers ix df.percProgId hB h2 hnd2).mp ((prog_requireWritable_ok_iff _ sPre sPre).mp hW2).1
  obtain ⟨dAcct1, hD1, hLiveD1, (hdV : DexPtrValid _), _, _, _⟩ := requireDexAcct_ok rfl hB h0 hnd0 hDchk
  obtain ⟨mAcct1, hM1, hLiveM1, _, (hmV : MktPtrValid _), _, _, hMKeyEq⟩ := requireMktAcct_ok rfl hB h0 h1 hnd0 hnd1 hMchk hMDexEqRaw
  obtain ⟨pAcct1, hP1, hLiveP1, _, (hfV : PflPtrValid _), _, _, _⟩ := requirePflAcct_ok rfl hB h0 h2 hnd0 hnd2 hPchk hPDexEqRaw
  have hDSz1 : dAcct1.data.size = DexOff.size.toNat := hLiveD1.2.1
  have hMSz1 : mAcct1.data.size = MktOff.size.toNat := hLiveM1.2.1
  have hPSz1 : pAcct1.data.size = PflOff.size.toNat := hLiveP1.2.1
  let dPtr := accPtr ACC_MEM_LO specs 0
  let mPtr := accPtr ACC_MEM_LO specs 1
  let fPtr := accPtr ACC_MEM_LO specs 2
  let dData := AccountView.dataPtr dPtr
  let mData := AccountView.dataPtr mPtr
  let fData := AccountView.dataPtr fPtr
  let dKey := (metas[0]'h0).key
  let mKey := (metas[1]'h1).key
  let pKey := (metas[2]'h2).key
  have hOrD : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hD1, hDSz1]
  have hOrM : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hM1, hMSz1]
  have hOrP : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hP1, hPSz1]
  have hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size := slots_data_disjoint (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 hOrD hOrM
  have hDisjDF : spansDisjoint dData DexOff.size fData PflOff.size := slots_data_disjoint (progId := df.percProgId) hB h0 h2 (by omega) hnd0 hnd2 hOrD hOrP
  have hDisjMF : spansDisjoint mData MktOff.size fData PflOff.size := slots_data_disjoint (progId := df.percProgId) hB h1 h2 (by omega) hnd1 hnd2 hOrM hOrP
  -- Status, `getClockSlot`, `findLegLoop`, `leg.market`, `side != SIDE_FLAT && rawB > 0`
  have hR9 := bind_loadU8_ok hR8
  rcases bind_require_ok hR9 with ⟨hStB, hR10⟩
  have hM1NotRes : acctMktStatus mAcct1 ≠ STATUS_RESOLVED := by
    have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.status.toNat)
      (by unfold Chain.acctOrEmpty; rw [hM1, hMSz1]; decide)
    have hOr : c.acctOrEmpty (metas[1]'h1).key = mAcct1 := by unfold Chain.acctOrEmpty; rw [hM1]
    have hOf : UInt64.ofNat MktOff.status.toNat = MktOff.status := rfl
    rw [hOr, hOf] at hR; unfold acctMktStatus; rw [← hR]
    rcases Bool.or_eq_true_iff.mp hStB with h | h <;> (rw [beq_iff_eq.mp h]; decide)
  have hSpPre : StackRoom sPre 1024 := stackRoom_serializeTx c metas signers ix df.percProgId (by decide)
  rw [bind_ok_iff] at hR10; rcases hR10 with ⟨curSlot, sClk, hClk, hR11⟩
  rcases getClockSlot_step curSlot sPre sClk (hSpPre.mono (by omega)) hClk with ⟨_, hClkAcc, hStepClk⟩
  have hSpClk : StackRoom sClk 512 := hStepClk.room_after (hSpPre.mono (by omega))
  have hClkOutM : memEqOutside sClk.mem sPre.mem (MemStackOr (fun _ => False)) := hClkAcc.to_memStackOr
  have hClkOut : ∀ x, ¬ x.toNat < STACK_MEM_HI.toNat → sClk.mem x = sPre.mem x := fun x hx =>
    hClkAcc x (by have := stack_le_accLo; omega)
  have hR12 := bind_loadU64_ok hR11
  rw [bind_ok_iff] at hR12; rcases hR12 with ⟨slotIdx, sF, hFind, hR13⟩
  have hsF : sF = sClk := findLegLoop_pure fData (sClk.readU64 (mData + MktOff.marketId)) 0 sClk slotIdx sF hFind
  rw [hsF] at hFind hR13
  rcases bind_require_ok hR13 with ⟨hSlotLtB, hR14⟩
  have hSlotLt : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotLtB)
  have hLegActClk : sClk.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 :=
    (findLegLoop_found_active fData (sClk.readU64 (mData + MktOff.marketId)) 0 hFind hSlotLt).2.1
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hR14 with ⟨_, hLegMktRaw, hR15⟩
  have hLegMktClk : readPubkey sClk (AccountView.keyPtr mPtr) = readPubkey sClk (Program.legPtrAt fData slotIdx + LegOff.market) :=
    ((prog_requireKeyEq_ok_iff _ _ _ sClk sClk).mp hLegMktRaw).1
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hLegActPre : sPre.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) ≠ 0 := by
    rw [← hLpV.memEqOutside_readU8 (off := LegOff.active) (R := fun _ => False) (by decide) hClkOutM (fun h => h)]; exact hLegActClk
  have hLegMktPre : readPubkey sPre (Program.legPtrAt fData slotIdx + LegOff.market) = mKey := by
    have hLm1 := hLpV.memEqOutside_readPubkey (off := LegOff.market) (R := fun _ => False) (by decide) hClkOutM (fun _ _ h => h)
    have hLm2 : readPubkey sClk (AccountView.keyPtr mPtr) = readPubkey sPre (AccountView.keyPtr mPtr) := by
      have hIm := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
      have hP8 : (mPtr + 8).toNat = mPtr.toNat + 8 := u64_add_toNat_noWrap (by
        have : (8 : UInt64).toNat = 8 := rfl; have := hIm.2.1; dsimp only [mPtr, specs]; omega)
      exact readPubkey_eq_of_memEqRange (by unfold AccountView.keyPtr; rw [hP8]; have := hIm.2.1; dsimp only [mPtr, specs]; omega) fun x hx =>
        hClkAcc x (by unfold AccountView.keyPtr inSpan at hx; rw [hP8] at hx; have := hIm.1; have := stack_le_accLo; dsimp only [mPtr, specs] at hx ⊢; omega)
    rw [← hLm1, ← hLegMktClk, hLm2]; exact hMKeyEq
  obtain ⟨hLegAct1, hLegMkt1⟩ := slot_leg_active_and_market hB h2 hnd2 hP1 hPSz1 hfV hSlotLt hLegActPre hLegMktPre
  have hR16 := bind_loadU8_ok hR15
  have hR17 := bind_loadU64_ok hR16
  rcases bind_require_ok hR17 with ⟨hSideRawB, hR18⟩
  let lp := Program.legPtrAt fData slotIdx
  let side := sClk.readU8 (lp + LegOff.side)
  let rawB := sClk.readU64 (lp + LegOff.rawBasis)
  have hRawBPos : 0 < rawB.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp hSideRawB).2)
  -- Step 1: `settleAndRefreshLeg dData mData fData slotIdx curSlot false true`
  rw [bind_ok_iff] at hR18; rcases hR18 with ⟨sf, sSet, hSet, hR19⟩
  have hSetSpec := kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot sf false true
    sClk sSet hdV hmV hfV hSlotLt hDisjDM hDisjDF hDisjMF (hSpClk.mono (by omega)) hSet
  have hExtra := settleAndRefreshLeg_extra_bounds dData mData fData slotIdx curSlot sf false true
    sClk sSet hdV hmV hfV hSlotLt hDisjDM hDisjDF hDisjMF (hSpClk.mono (by omega)) hSet
  have hSpSet : StackRoom sSet 256 := hSetSpec.2.1.room_after (hSpClk.mono (by omega))
  -- Step 2: `if side == SIDE_LONG` branch updating `(rawBasisSide, adlSide)` and handing off to `jp`
  have hBrAll : ∃ sBr : SvmState,
      memEqOutside sBr.mem sSet.mem (MemStackOr (fun x =>
        inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.adlLong) 8 x ∨
        inSpan (mData + MktOff.rawBasisShort) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x)) ∧
      StackStep sSet sBr 16 ∧
      (((side == SIDE_LONG) = true ∧
        (sSet.readU64 (mData + MktOff.oiLong)).toNat ≤ (sBr.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
        rawB.toNat ≤ (sSet.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
        sBr.readU64 (mData + MktOff.rawBasisLong) = sSet.readU64 (mData + MktOff.rawBasisLong) - rawB ∧
        (sBr.readU64 (mData + MktOff.adlLong)).toNat =
          deriveAdlNat (sSet.readU64 (mData + MktOff.oiLong)).toNat (sBr.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
        sBr.readU64 (mData + MktOff.rawBasisShort) = sSet.readU64 (mData + MktOff.rawBasisShort) ∧
        sBr.readU64 (mData + MktOff.adlShort) = sSet.readU64 (mData + MktOff.adlShort)) ∨
       ((side == SIDE_LONG) = false ∧
        (sSet.readU64 (mData + MktOff.oiShort)).toNat ≤ (sBr.readU64 (mData + MktOff.rawBasisShort)).toNat ∧
        rawB.toNat ≤ (sSet.readU64 (mData + MktOff.rawBasisShort)).toNat ∧
        sBr.readU64 (mData + MktOff.rawBasisShort) = sSet.readU64 (mData + MktOff.rawBasisShort) - rawB ∧
        (sBr.readU64 (mData + MktOff.adlShort)).toNat =
          deriveAdlNat (sSet.readU64 (mData + MktOff.oiShort)).toNat (sBr.readU64 (mData + MktOff.rawBasisShort)).toNat ∧
        sBr.readU64 (mData + MktOff.rawBasisLong) = sSet.readU64 (mData + MktOff.rawBasisLong) ∧
        sBr.readU64 (mData + MktOff.adlLong) = sSet.readU64 (mData + MktOff.adlLong))) ∧
      ((do
        storeU8 lp LegOff.side SIDE_FLAT
        storeU64 lp LegOff.rawBasis 0
        Program.subU64At mData MktOff.activeLegs 1
        Program.syncLegMargins mData fData slotIdx curSlot
        Program.freeLegIfEmpty fData slotIdx
        let rL2 ← loadU64 mData MktOff.rawBasisLong
        let rS2 ← loadU64 mData MktOff.rawBasisShort
        let p2 ← loadU64 mData MktOff.totalPosPnl
        if (rL2 == 0 && rS2 == 0 && p2 == 0) = true then storeU8 mData MktOff.deficitMode 0 else pure ()) sBr = .ok () sPost) := by
    have hNW := fun o hf' => (hmV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
    split at hR19
    · next hSideL =>
      have h1b := bind_loadU64_ok hR19
      have h2b := bind_loadU64_ok h1b
      rcases bind_pureM_ok (PureM.checkedSub64 _ _) h2b with ⟨rL', hSub, h3b⟩
      rcases (checkedSub64_ok_iff _ _ _ _ _ _).mp hSub with ⟨hLe, hRL'Eq, _, _⟩
      obtain ⟨_, sCap, hCapAcc, hCapSt, h3b⟩ := clearDead_cap_jp (hSpSet.mono (by omega)) h3b
      have hSpCap : StackRoom sCap 240 := hCapSt.room_after (hSpSet.mono (by omega))
      rcases bind_require_ok h3b with ⟨hReqB, h4b⟩
      have hOiLeRL' : (sSet.readU64 (mData + MktOff.oiLong)).toNat ≤ rL'.toNat := by
        rcases Bool.or_eq_true_iff.mp hReqB with h0 | hWd
        · rw [beq_iff_eq.mp h0]; exact Nat.zero_le _
        · exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp hWd).2)
      rw [bind_ok_iff] at h4b; rcases h4b with ⟨_, sB1, hStR, h5b⟩
      rw [storeU64_ok_iff] at hStR; subst sB1
      rw [bind_ok_iff] at h5b; rcases h5b with ⟨adlL', sB2, hAdl, h6b⟩
      have hSpB1 : StackRoom (sCap.writeU64 (mData + MktOff.rawBasisLong) rL') 8 :=
        ⟨by simp only [writeU64_stackSp]; exact (hSpCap.mono (n1 := 8) (by decide)).1,
         by simp only [writeU64_stackSp]; exact (hSpCap.mono (n1 := 8) (by decide)).2⟩
      have ⟨hAdlNat, hAdlAcc, hAdlSt⟩ := deriveAdlU64_spec (sSet.readU64 (mData + MktOff.oiLong)) rL' adlL' _ sB2 hSpB1 hAdl
      rw [bind_ok_iff] at h6b; rcases h6b with ⟨_, sBr, hStA, hTail⟩
      rw [storeU64_ok_iff] at hStA; subst sBr
      have hAdlSt' : StackStep sCap (sB2.writeU64 (mData + MktOff.adlLong) adlL') 8 :=
        ⟨by simp only [writeU64_stackSp]; have := hAdlSt.1; simp only [writeU64_stackSp] at this; exact this,
         by simp only [writeU64_stackSp]; have := hAdlSt.2; simp only [writeU64_stackSp] at this; exact this⟩
      have hBrStep : StackStep sSet (sB2.writeU64 (mData + MktOff.adlLong) adlL') 16 := hCapSt.trans hAdlSt'
      have hOut : memEqOutside ((sB2.writeU64 (mData + MktOff.adlLong) adlL').mem) sSet.mem
          (MemStackOr (fun x => inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.adlLong) 8 x ∨
            inSpan (mData + MktOff.rawBasisShort) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x)) := by
        intro x hx
        have hxSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
        rw [mem_writeU64_outside_span _ _ x _ (hNW MktOff.adlLong (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
            hAdlAcc x hxSt,
            mem_writeU64_outside_span _ _ x _ (hNW MktOff.rawBasisLong (by decide)) (fun h => hx (Or.inr (Or.inl h))),
            hCapAcc x hxSt]
      have hRLPost : (sB2.writeU64 (mData + MktOff.adlLong) adlL').readU64 (mData + MktOff.rawBasisLong) = rL' := by
        rw [readU64_eq_of_memEqRange (hNW MktOff.rawBasisLong (by decide)) (fun x hx =>
              mem_writeU64_outside_span sB2 (mData + MktOff.adlLong) x adlL' (hNW MktOff.adlLong (by decide))
                (spanValid_field_disj hmV (by decide) (by decide) (by decide) hx)),
            hmV.memEqOutside_readU64 (by decide) hAdlAcc.to_memStackOr (fun _ _ h => h),
            SvmState.readU64_writeU64_same]
      have hAdlPost : (sB2.writeU64 (mData + MktOff.adlLong) adlL').readU64 (mData + MktOff.adlLong) = adlL' :=
        SvmState.readU64_writeU64_same _ _ _
      refine ⟨sB2.writeU64 (mData + MktOff.adlLong) adlL', hOut, hBrStep, Or.inl ⟨hSideL,
        by rw [hRLPost]; exact hOiLeRL', hLe,
        by rw [hRLPost, hRL'Eq], by rw [hAdlPost, hRLPost]; exact hAdlNat, ?_, ?_⟩, hTail⟩
      · exact readU64_eq_of_memEqRange (hNW MktOff.rawBasisShort (by decide)) fun x hx => by
          have hxSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun hlt => by have := hmV.1; have hxM := hmV.inSpan_sub (by decide) hx; unfold inSpan at hxM; omega
          rw [mem_writeU64_outside_span _ _ x _ (hNW MktOff.adlLong (by decide)) (spanValid_field_disj hmV (by decide) (by decide) (by decide) hx),
              hAdlAcc x hxSt,
              mem_writeU64_outside_span _ _ x _ (hNW MktOff.rawBasisLong (by decide)) (spanValid_field_disj hmV (by decide) (by decide) (by decide) hx),
              hCapAcc x hxSt]
      · exact readU64_eq_of_memEqRange (hNW MktOff.adlShort (by decide)) fun x hx => by
          have hxSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun hlt => by have := hmV.1; have hxM := hmV.inSpan_sub (by decide) hx; unfold inSpan at hxM; omega
          rw [mem_writeU64_outside_span _ _ x _ (hNW MktOff.adlLong (by decide)) (spanValid_field_disj hmV (by decide) (by decide) (by decide) hx),
              hAdlAcc x hxSt,
              mem_writeU64_outside_span _ _ x _ (hNW MktOff.rawBasisLong (by decide)) (spanValid_field_disj hmV (by decide) (by decide) (by decide) hx),
              hCapAcc x hxSt]
    · next hSideL =>
      have hSideF : (side == SIDE_LONG) = false := Bool.eq_false_iff.mpr hSideL
      have h1b := bind_loadU64_ok hR19
      have h2b := bind_loadU64_ok h1b
      rcases bind_pureM_ok (PureM.checkedSub64 _ _) h2b with ⟨rS', hSub, h3b⟩
      rcases (checkedSub64_ok_iff _ _ _ _ _ _).mp hSub with ⟨hLe, hRS'Eq, _, _⟩
      obtain ⟨_, sCap, hCapAcc, hCapSt, h3b⟩ := clearDead_cap_jp (hSpSet.mono (by omega)) h3b
      have hSpCap : StackRoom sCap 240 := hCapSt.room_after (hSpSet.mono (by omega))
      rcases bind_require_ok h3b with ⟨hReqB, h4b⟩
      have hOiLeRS' : (sSet.readU64 (mData + MktOff.oiShort)).toNat ≤ rS'.toNat := by
        rcases Bool.or_eq_true_iff.mp hReqB with h0 | hWd
        · rw [beq_iff_eq.mp h0]; exact Nat.zero_le _
        · exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp hWd).2)
      rw [bind_ok_iff] at h4b; rcases h4b with ⟨_, sB1, hStR, h5b⟩
      rw [storeU64_ok_iff] at hStR; subst sB1
      rw [bind_ok_iff] at h5b; rcases h5b with ⟨adlS', sB2, hAdl, h6b⟩
      have hSpB1 : StackRoom (sCap.writeU64 (mData + MktOff.rawBasisShort) rS') 8 :=
        ⟨by simp only [writeU64_stackSp]; exact (hSpCap.mono (n1 := 8) (by decide)).1,
         by simp only [writeU64_stackSp]; exact (hSpCap.mono (n1 := 8) (by decide)).2⟩
      have ⟨hAdlNat, hAdlAcc, hAdlSt⟩ := deriveAdlU64_spec (sSet.readU64 (mData + MktOff.oiShort)) rS' adlS' _ sB2 hSpB1 hAdl
      rw [bind_ok_iff] at h6b; rcases h6b with ⟨_, sBr, hStA, hTail⟩
      rw [storeU64_ok_iff] at hStA; subst sBr
      have hAdlSt' : StackStep sCap (sB2.writeU64 (mData + MktOff.adlShort) adlS') 8 :=
        ⟨by simp only [writeU64_stackSp]; have := hAdlSt.1; simp only [writeU64_stackSp] at this; exact this,
         by simp only [writeU64_stackSp]; have := hAdlSt.2; simp only [writeU64_stackSp] at this; exact this⟩
      have hBrStep : StackStep sSet (sB2.writeU64 (mData + MktOff.adlShort) adlS') 16 := hCapSt.trans hAdlSt'
      have hOut : memEqOutside ((sB2.writeU64 (mData + MktOff.adlShort) adlS').mem) sSet.mem
          (MemStackOr (fun x => inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.adlLong) 8 x ∨
            inSpan (mData + MktOff.rawBasisShort) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x)) := by
        intro x hx
        have hxSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
        rw [mem_writeU64_outside_span _ _ x _ (hNW MktOff.adlShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr h))))),
            hAdlAcc x hxSt,
            mem_writeU64_outside_span _ _ x _ (hNW MktOff.rawBasisShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
            hCapAcc x hxSt]
      have hRSPost : (sB2.writeU64 (mData + MktOff.adlShort) adlS').readU64 (mData + MktOff.rawBasisShort) = rS' := by
        rw [readU64_eq_of_memEqRange (hNW MktOff.rawBasisShort (by decide)) (fun x hx =>
              mem_writeU64_outside_span sB2 (mData + MktOff.adlShort) x adlS' (hNW MktOff.adlShort (by decide))
                (spanValid_field_disj hmV (by decide) (by decide) (by decide) hx)),
            hmV.memEqOutside_readU64 (by decide) hAdlAcc.to_memStackOr (fun _ _ h => h),
            SvmState.readU64_writeU64_same]
      have hAdlPost : (sB2.writeU64 (mData + MktOff.adlShort) adlS').readU64 (mData + MktOff.adlShort) = adlS' :=
        SvmState.readU64_writeU64_same _ _ _
      refine ⟨sB2.writeU64 (mData + MktOff.adlShort) adlS', hOut, hBrStep, Or.inr ⟨hSideF,
        by rw [hRSPost]; exact hOiLeRS', hLe,
        by rw [hRSPost, hRS'Eq], by rw [hAdlPost, hRSPost]; exact hAdlNat, ?_, ?_⟩, hTail⟩
      · exact readU64_eq_of_memEqRange (hNW MktOff.rawBasisLong (by decide)) fun x hx => by
          have hxSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun hlt => by have := hmV.1; have hxM := hmV.inSpan_sub (by decide) hx; unfold inSpan at hxM; omega
          rw [mem_writeU64_outside_span _ _ x _ (hNW MktOff.adlShort (by decide)) (spanValid_field_disj hmV (by decide) (by decide) (by decide) hx),
              hAdlAcc x hxSt,
              mem_writeU64_outside_span _ _ x _ (hNW MktOff.rawBasisShort (by decide)) (spanValid_field_disj hmV (by decide) (by decide) (by decide) hx),
              hCapAcc x hxSt]
      · exact readU64_eq_of_memEqRange (hNW MktOff.adlLong (by decide)) fun x hx => by
          have hxSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun hlt => by have := hmV.1; have hxM := hmV.inSpan_sub (by decide) hx; unfold inSpan at hxM; omega
          rw [mem_writeU64_outside_span _ _ x _ (hNW MktOff.adlShort (by decide)) (spanValid_field_disj hmV (by decide) (by decide) (by decide) hx),
              hAdlAcc x hxSt,
              mem_writeU64_outside_span _ _ x _ (hNW MktOff.rawBasisShort (by decide)) (spanValid_field_disj hmV (by decide) (by decide) (by decide) hx),
              hCapAcc x hxSt]
  rcases hBrAll with ⟨sBr, hBrOut, hBrSt, hBrSide, hR20⟩
  have hSpBr : StackRoom sBr 200 := hBrSt.room_after (hSpSet.mono (by omega))
  -- Step 3: `storeU8 lp.side SIDE_FLAT`, `storeU64 lp.rawBasis 0`, `subU64At m.activeLegs 1`, `syncLegMargins`, `freeLegIfEmpty`, optional `deficitMode := 0`
  rw [bind_ok_iff] at hR20; rcases hR20 with ⟨_, s1a, hStS, hR21⟩; rw [storeU8_ok_iff] at hStS; subst s1a
  rw [bind_ok_iff] at hR21; rcases hR21 with ⟨_, s1b, hStRB, hR22⟩; rw [storeU64_ok_iff] at hStRB; subst s1b
  rw [bind_ok_iff] at hR22; rcases hR22 with ⟨_, sAct, hSubAct, hR23⟩
  rcases subU64At_step hmV (by decide) hSubAct with ⟨hActOut, hActSp, _⟩
  rw [bind_ok_iff] at hR23; rcases hR23 with ⟨_, sSync, hSync, hR24⟩
  have hSpAct : StackRoom sAct 128 := ⟨by rw [hActSp]; simp only [writeU64_stackSp, writeU8_stackSp]; exact (hSpBr.mono (n1 := 128) (by decide)).1,
    by rw [hActSp]; simp only [writeU64_stackSp, writeU8_stackSp]; exact (hSpBr.mono (n1 := 128) (by decide)).2⟩
  have hSyncSpec := kernel_syncLegMargins_spec mData fData slotIdx curSlot sAct sSync hfV hSlotLt (hSpAct.mono (by omega)) hSync
  rw [bind_ok_iff] at hR24; rcases hR24 with ⟨_, sFree, hFree, hR25⟩
  have hFreeSpec := kernel_freeLegIfEmpty_spec fData slotIdx sSync sFree hfV hSlotLt hFree
  -- Optional `deficitMode := 0` check
  have hR26 := bind_loadU64_ok hR25
  have hR27 := bind_loadU64_ok hR26
  have hR28 := bind_loadU64_ok hR27
  have hDefClearSpec :
      memEqOutside sPost.mem sFree.mem (inSpan (mData + MktOff.deficitMode) 1) ∧
      (sPost.readU8 (mData + MktOff.deficitMode) = 0 →
        sFree.readU8 (mData + MktOff.deficitMode) = 0 ∨
        (sFree.readU64 (mData + MktOff.rawBasisLong) = 0 ∧ sFree.readU64 (mData + MktOff.rawBasisShort) = 0)) ∧
      (sFree.readU8 (mData + MktOff.deficitMode) = 0 → sPost.readU8 (mData + MktOff.deficitMode) = 0) := by
    split at hR28
    · next hCond =>
      rw [storeU8_ok_iff] at hR28; subst sPost
      have hRL0 : sFree.readU64 (mData + MktOff.rawBasisLong) = 0 :=
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hCond).1).1
      have hRS0 : sFree.readU64 (mData + MktOff.rawBasisShort) = 0 :=
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hCond).1).2
      exact ⟨fun x hx => mem_writeU8_outside _ _ x _ hx, fun _ => Or.inr ⟨hRL0, hRS0⟩,
        fun _ => mem_writeU8_same _ _ _⟩
    · rcases (pure_ok_iff ..).mp hR28 with ⟨_, rfl⟩
      exact ⟨fun _ _ => rfl, fun h0 => Or.inl h0, fun h0 => h0⟩
  rcases hDefClearSpec with ⟨hDefOut, hDefClear, hDef0PresPost⟩
  -- Combined footprint `MemStackOr (ClearDeadLegW dData mData fData slotIdx)`
  have hMem : memEqOutside sPost.mem sPre.mem (MemStackOr (ClearDeadLegW dData mData fData slotIdx)) := by
    intro x hx
    have hxSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
    have hxW : ¬ ClearDeadLegW dData mData fData slotIdx x := fun h => hx (Or.inr h)
    rw [hDefOut x (fun h => hxW (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))),
        hFreeSpec.1 x (fun h => hxW (Or.inr (Or.inl h))),
        hSyncSpec.1 x (by rintro (h | h); exact hxSt h; exact hxW (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))),
        hActOut x (fun h => hxW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))),
        mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1
          (fun h => hxW (Or.inr (Or.inl (Or.inr (hLpV.inSpan_sub (by decide) h))))),
        mem_writeU8_outside _ _ x _ (fun h => hxW (Or.inr (Or.inl (Or.inr (hLpV.inSpan_sub (by decide) h))))),
        hBrOut x (by rintro (h | (h | h | h | h))
                     · exact hxSt h
                     · exact hxW (Or.inr (Or.inr (Or.inl h)))
                     · exact hxW (Or.inr (Or.inr (Or.inr (Or.inl h))))
                     · exact hxW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                     · exact hxW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
        hSetSpec.1 x (by rintro (h | h); exact hxSt h; exact hxW (Or.inl h)),
        hClkOut x hxSt]
  -- Embed ClearDeadLegW into data spans & slots 0, 1, 2
  let WKey : Pubkey → Prop := fun k => k = dKey ∨ k = mKey ∨ k = pKey
  have ⟨hWSub, hNoHdr⟩ := wSub_and_noHdr_of_subData (progId := df.percProgId) (W := ClearDeadLegW dData mData fData slotIdx) (WrittenKey := WKey) hB fun _ hW => by
    rcases hW with hS | hF | h | h | h | h | h
    · rcases settleRefreshFootprint_sub hdV hmV hfV hSlotLt hS with hD | hM | hP
      · exact ⟨0, h0, DexOff.size, hnd0, Or.inl rfl, hOrD, hD⟩
      · exact ⟨1, h1, MktOff.size, hnd1, Or.inr (Or.inl rfl), hOrM, hM⟩
      · exact ⟨2, h2, PflOff.size, hnd2, Or.inr (Or.inr rfl), hOrP, hP⟩
    · exact ⟨2, h2, PflOff.size, hnd2, Or.inr (Or.inr rfl), hOrP, freeLegFootprint_sub hfV hSlotLt hF⟩
    all_goals exact ⟨1, h1, MktOff.size, hnd1, Or.inr (Or.inl rfl), hOrM, hmV.inSpan_sub (by decide) h⟩
  rcases commitTx_dirty_frame (WrittenKey := WKey) hB hMem hWSub with ⟨hUnt, hExist, hNoNew⟩
  rcases commitTx_written_slot_read hB hD1 h0 rfl hnd0 hDWrit hMem (hNoHdr 0 h0 hnd0) with
    ⟨dAcct2, hD2, hDOwn2, hDSz2, _, hDByte2, _, hDU64_2, _⟩
  rcases commitTx_written_slot_read hB hM1 h1 rfl hnd1 hMWrit hMem (hNoHdr 1 h1 hnd1) with
    ⟨mAcct2, hM2, hMOwn2, hMSz2, _, hMByte2, _, hMU64_2, _⟩
  rcases commitTx_written_slot_read hB hP1 h2 rfl hnd2 hPWrit hMem (hNoHdr 2 h2 hnd2) with
    ⟨pAcct2, hP2, hPOwn2, hPSz2, _, hPByte2, _, hPU64_2, _⟩
  -- Byte exclusion helpers
  have ⟨hSRD, hSRM, hSRF, hSRO⟩ := settleRefreshFootprint_disj_all hdV hmV hfV hSlotLt hDisjDM hDisjDF hDisjMF
  have hNotWD : ∀ i, i < DexOff.size.toNat → (i < 96 ∨ 120 ≤ i) →
      ¬ ClearDeadLegW dData mData fData slotIdx (dData + UInt64.ofNat i) := fun i hi h96 hW => by
    rcases hW with hS | hF | h | h | h | h | h
    · exact hSRD i hi h96 hS
    · exact byte_not_inSpan_other hdV hi hDisjDF.symm (freeLegFootprint_sub hfV hSlotLt hF)
    all_goals exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h)
  have hNotWM : ∀ i, i < MktOff.size.toNat → i ≠ 5 → (i < 120 ∨ 128 ≤ i) → (i < 176 ∨ 200 ≤ i) →
      (i < 224 ∨ 256 ≤ i) → (i < 288 ∨ 296 ≤ i) → (i < 360 ∨ 368 ≤ i) →
      ¬ ClearDeadLegW dData mData fData slotIdx (mData + UInt64.ofNat i) := fun i hi h5 h120 h176 h224 h288 h360 hW => by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rcases hW with hS | hF | h1 | h2 | h3 | h4 | h5
    · exact hSRM i hi h5 h120 h176 h360 hS
    · exact byte_not_inSpan_other hmV hi hDisjMF.symm (freeLegFootprint_sub hfV hSlotLt hF)
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.rawBasisLong.toNat = 224 := rfl; omega) h1
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.adlLong.toNat = 240 := rfl; omega) h2
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.rawBasisShort.toNat = 232 := rfl; omega) h3
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.adlShort.toNat = 248 := rfl; omega) h4
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.activeLegs.toNat = 288 := rfl; omega) h5
  have hNotWF : ∀ i, i < PflOff.size.toNat →
      (PflBirthFrozenOff i ∨ (PflOff.matcherCtx.toNat ≤ i ∧ i < PflOff.matcherCtx.toNat + 32)) →
      ¬ ClearDeadLegW dData mData fData slotIdx (fData + UInt64.ofNat i) := fun i hi hF hW => by
    rcases hW with hS | hFr | h | h | h | h | h
    · exact hSRF i hi hF hS
    · exact freeLegFootprint_disj_pfl_hdr hfV hSlotLt hi
        (by have : PflOff.legCount.toNat = 4 := rfl; have : PflOff.matcherCtx.toNat = 112 := rfl
            rcases hF with h1' | h2'; unfold PflBirthFrozenOff at h1'; omega; omega)
        (by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.matcherCtx.toNat = 112 := rfl
            rcases hF with h1' | h2'; unfold PflBirthFrozenOff at h1'; omega; omega) hFr
    all_goals exact byte_not_inSpan_other hfV hi hDisjMF (hmV.inSpan_sub (by decide) h)
  -- Frozen bytes & liveness
  have ⟨hDFrozen, hLiveD2⟩ := commit_dex_frozen_live hB h0 hnd0 hD1 hLiveD1 hDOwn2 hDSz2 hDByte2 hMem
    fun i hi hF => hNotWD i hi (Or.inl (by unfold DexBirthFrozenOff at hF; omega))
  have ⟨hMFrozen, hLiveM2⟩ := commit_mkt_frozen_live hB h1 hnd1 hM1 hLiveM1 hMOwn2 hMSz2 hMByte2 hMem
    fun i hi hF => hNotWM i hi (by unfold MktBirthFrozenOff at hF; omega)
      (by unfold MktBirthFrozenOff at hF; omega) (by unfold MktBirthFrozenOff at hF; omega)
      (by unfold MktBirthFrozenOff at hF; omega) (by unfold MktBirthFrozenOff at hF; omega)
      (by unfold MktBirthFrozenOff at hF; omega)
  have ⟨hLiveP2, hPDex2, hPOwn2Pk, hPMatch2⟩ := commit_pfl_live_and_fields hB h2 hnd2 hP1 hLiveP1 hPOwn2 hPSz2 hPByte2 hMem
    fun i hi hF => hNotWF i hi hF
  have hOtherLegs : otherLegsBytesEq pAcct1 pAcct2 slotIdx.toNat :=
    otherLegsBytesEq_of_mem_agree hB hP1 hPSz2 h2 rfl hnd2 hPByte2 hMem fun otherIdx hLt hNe b hb hW => by
      have hOffFit : legOffNat otherIdx + b < PflOff.size.toNat := by
        unfold legOffNat; have hHdr : PflOff.headerSize.toNat = 144 := rfl; have hStr : PflOff.legStride.toNat = 104 := rfl
        have hSz : PflOff.size.toNat = 976 := rfl; have hMax : MAX_LEGS.toNat = 8 := rfl
        rw [hHdr, hStr, hSz]; rw [hMax] at hLt; rw [hStr] at hb
        have : otherIdx * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega); omega
      rcases hW with hS | hFr | h | h | h | h | h
      · exact hSRO otherIdx hLt hNe b hb hS
      · exact (leg_other_disj_sync_free hfV hSlotLt hLt hNe hb).2 hFr
      all_goals exact byte_not_inSpan_other hfV hOffFit hDisjMF (hmV.inSpan_sub (by decide) h)
  -- Exact readback bridges across `sClk → sSet → sBr → sAct → sSync → sFree → sPost`
  have hMFieldEq : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      (off.toNat + 8 ≤ 5 ∨ 6 ≤ off.toNat) → (off.toNat + 8 ≤ 120 ∨ 128 ≤ off.toNat) →
      (off.toNat + 8 ≤ 176 ∨ 200 ≤ off.toNat) → (off.toNat + 8 ≤ 224 ∨ 256 ≤ off.toNat) →
      (off.toNat + 8 ≤ 288 ∨ 296 ≤ off.toNat) → (off.toNat + 8 ≤ 360 ∨ 368 ≤ off.toNat) →
      byteArrayReadU64 mAcct2.data off.toNat = byteArrayReadU64 mAcct1.data off.toNat :=
    fun off hfit h5 h120 h176 h224 h288 h360 => mkt_read_eq_of_not_in_W hB hM1 h1 rfl hnd1 hMSz2 hMByte2 hMem
      fun b hb => hNotWM (off.toNat + b) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hClkD : ∀ off : UInt64, off.toNat + 8 ≤ DexOff.size.toNat →
      sClk.readU64 (dData + off) = byteArrayReadU64 dAcct1.data off.toNat := fun off hfit =>
    slot_readU64_of_accUnchanged hB h0 hnd0 hD1 hDSz1 hdV hClkOutM hfit
  have hClkM : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      sClk.readU64 (mData + off) = byteArrayReadU64 mAcct1.data off.toNat := fun off hfit =>
    slot_readU64_of_accUnchanged hB h1 hnd1 hM1 hMSz1 hmV hClkOutM hfit
  have hClkF : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
      sClk.readU64 (fData + off) = byteArrayReadU64 pAcct1.data off.toNat := fun off hfit =>
    slot_readU64_of_accUnchanged hB h2 hnd2 hP1 hPSz1 hfV hClkOutM hfit
  -- Post-sSet steps do NOT touch DEX, nor `m.{realizedPool, totalPosPnl}`
  have hPostSetOut : memEqOutside sPost.mem sSet.mem (MemStackOr (fun x =>
      inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.adlLong) 8 x ∨
      inSpan (mData + MktOff.rawBasisShort) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x ∨
      inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (mData + MktOff.deficitMode) 1 x ∨
      SyncLegFootprint fData slotIdx x ∨ FreeLegFootprint fData slotIdx x)) := by
    intro x hx
    have hxSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
    have hxR : ¬ (inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.adlLong) 8 x ∨
        inSpan (mData + MktOff.rawBasisShort) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x ∨
        inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (mData + MktOff.deficitMode) 1 x ∨
        SyncLegFootprint fData slotIdx x ∨ FreeLegFootprint fData slotIdx x) := fun h => hx (Or.inr h)
    rw [hDefOut x (fun h => hxR (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
        hFreeSpec.1 x (fun h => hxR (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))),
        hSyncSpec.1 x (by rintro (h | h); exact hxSt h; exact hxR (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))),
        hActOut x (fun h => hxR (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
        mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1
          (fun h => hxR (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) h)))))))))),
        mem_writeU8_outside _ _ x _
          (fun h => hxR (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) h)))))))))),
        hBrOut x (by rintro (h | (h | h | h | h))
                     · exact hxSt h
                     · exact hxR (Or.inl h)
                     · exact hxR (Or.inr (Or.inl h))
                     · exact hxR (Or.inr (Or.inr (Or.inl h)))
                     · exact hxR (Or.inr (Or.inr (Or.inr (Or.inl h)))))]
  have hPostD : ∀ off : UInt64, off.toNat + 8 ≤ DexOff.size.toNat →
      byteArrayReadU64 dAcct2.data off.toNat = sSet.readU64 (dData + off) := fun off hfit => by
    have hR := hDU64_2 off.toNat (by rw [hDSz1]; exact hfit); rw [UInt64.ofNat_toNat] at hR; rw [hR]
    exact hdV.memEqOutside_readU64 hfit hPostSetOut fun _ hx => by
      have hxD := hdV.inSpan_sub hfit hx
      rintro (h | h | h | h | h | h | h | h)
      · exact not_inSpan_of_spansDisjoint hDisjDM (hmV.inSpan_sub (by decide) h) hxD
      · exact not_inSpan_of_spansDisjoint hDisjDM (hmV.inSpan_sub (by decide) h) hxD
      · exact not_inSpan_of_spansDisjoint hDisjDM (hmV.inSpan_sub (by decide) h) hxD
      · exact not_inSpan_of_spansDisjoint hDisjDM (hmV.inSpan_sub (by decide) h) hxD
      · exact not_inSpan_of_spansDisjoint hDisjDM (hmV.inSpan_sub (by decide) h) hxD
      · exact not_inSpan_of_spansDisjoint hDisjDM (hmV.inSpan_sub (by decide) h) hxD
      · exact not_inSpan_of_spansDisjoint hDisjDF ((syncLegFootprint_sub_pflMut hfV hSlotLt h).subset_pfl hfV) hxD
      · exact not_inSpan_of_spansDisjoint hDisjDF (freeLegFootprint_sub hfV hSlotLt h) hxD
  have hPostM_set : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      (off.toNat + 8 ≤ 5 ∨ 6 ≤ off.toNat) → (off.toNat + 8 ≤ 224 ∨ 256 ≤ off.toNat) → (off.toNat + 8 ≤ 288 ∨ 296 ≤ off.toNat) →
      byteArrayReadU64 mAcct2.data off.toNat = sSet.readU64 (mData + off) := fun off hfit h5 h224 h288 => by
    have hR := hMU64_2 off.toNat (by rw [hMSz1]; exact hfit); rw [UInt64.ofNat_toNat] at hR; rw [hR]
    have h8u : (8 : UInt64).toNat = 8 := rfl; have h1u : (1 : UInt64).toNat = 1 := rfl
    exact hmV.memEqOutside_readU64 hfit hPostSetOut fun x hx => by
      have hxM := hmV.inSpan_sub hfit hx
      rintro (h | h | h | h | h | h | h | h)
      · exact spanValid_field_disj_nat hmV hfit (by decide) (by have : MktOff.rawBasisLong.toNat = 224 := rfl; omega) hx h
      · exact spanValid_field_disj_nat hmV hfit (by decide) (by have : MktOff.adlLong.toNat = 240 := rfl; omega) hx h
      · exact spanValid_field_disj_nat hmV hfit (by decide) (by have : MktOff.rawBasisShort.toNat = 232 := rfl; omega) hx h
      · exact spanValid_field_disj_nat hmV hfit (by decide) (by have : MktOff.adlShort.toNat = 248 := rfl; omega) hx h
      · exact spanValid_field_disj_nat hmV hfit (by decide) (by have : MktOff.activeLegs.toNat = 288 := rfl; omega) hx h
      · exact spanValid_field_disj_nat hmV hfit (by decide) (by have : MktOff.deficitMode.toNat = 5 := rfl; omega) hx h
      · exact not_inSpan_of_spansDisjoint hDisjMF ((syncLegFootprint_sub_pflMut hfV hSlotLt h).subset_pfl hfV) hxM
      · exact not_inSpan_of_spansDisjoint hDisjMF (freeLegFootprint_sub hfV hSlotLt h) hxM
  -- Post-sBr steps do NOT touch `m.{rawBasisLong, rawBasisShort, adlLong, adlShort}`!
  have hPostBrM : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      (off.toNat + 8 ≤ 5 ∨ 6 ≤ off.toNat) → (off.toNat + 8 ≤ 288 ∨ 296 ≤ off.toNat) →
      sPost.readU64 (mData + off) = sBr.readU64 (mData + off) ∧ sFree.readU64 (mData + off) = sBr.readU64 (mData + off) := by
    intro off hfit h5 h288
    have h8u : (8 : UInt64).toNat = 8 := rfl; have h1u : (1 : UInt64).toNat = 1 := rfl
    have hFreeBr : sFree.readU64 (mData + off) = sBr.readU64 (mData + off) :=
      readU64_eq_of_memEqRange (hmV.off_noWrap hfit (by decide)).2.1 fun x hx => by
        have hxM := hmV.inSpan_sub hfit hx
        rw [hFreeSpec.1 x (fun h => not_inSpan_of_spansDisjoint hDisjMF (freeLegFootprint_sub hfV hSlotLt h) hxM),
            hSyncSpec.1 x (by rintro (h | h)
                              · have := hmV.1; unfold inSpan at hxM; omega
                              · exact not_inSpan_of_spansDisjoint hDisjMF ((syncLegFootprint_sub_pflMut hfV hSlotLt h).subset_pfl hfV) hxM),
            hActOut x (fun h => spanValid_field_disj_nat hmV hfit (by decide) (by have : MktOff.activeLegs.toNat = 288 := rfl; omega) hx h),
            mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1
              (fun h => not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h)) hxM),
            mem_writeU8_outside _ _ x _
              (fun h => not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h)) hxM)]
    have hPostFree : sPost.readU64 (mData + off) = sFree.readU64 (mData + off) :=
      readU64_eq_of_memEqRange (hmV.off_noWrap hfit (by decide)).2.1 fun x hx =>
        hDefOut x (fun h => spanValid_field_disj_nat hmV hfit (by decide) (by have : MktOff.deficitMode.toNat = 5 := rfl; omega) hx h)
    exact ⟨hPostFree.trans hFreeBr, hFreeBr⟩
  -- `settleAndRefreshLeg` does NOT touch `m.{oiLong, oiShort, rawBasisLong, rawBasisShort, adlLong, adlShort}`!
  have hSetM_oi : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat → 208 ≤ off.toNat → off.toNat + 8 ≤ 256 →
      sSet.readU64 (mData + off) = byteArrayReadU64 mAcct1.data off.toNat := fun off hfit h208 h256 => by
    rw [← hClkM off hfit]
    exact readU64_eq_of_memEqRange (hmV.off_noWrap hfit (by decide)).2.1 fun _ hx =>
      settleRefresh_mkt_mem_eq hdV hmV hfV hSlotLt hDisjDM hDisjMF hSetSpec.1 hfit (by decide)
        (fun _ h1 h2 => by have : (8 : UInt64).toNat = 8 := rfl; omega) hx
  -- `sFree.readU8 (mData + MktOff.deficitMode) = sSet.readU8 (mData + MktOff.deficitMode)`
  have hDefFreeEqSet : sFree.readU8 (mData + MktOff.deficitMode) = sSet.readU8 (mData + MktOff.deficitMode) := by
    have hIn5 : inSpan mData MktOff.size (mData + MktOff.deficitMode) :=
      hmV.inSpan_sub (off := MktOff.deficitMode) (w := 1) (by decide) (by
        unfold inSpan; have : (1 : UInt64).toNat = 1 := rfl; dsimp only [mData, mPtr, specs]; omega)
    have h5d : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat → 8 ≤ off.toNat →
        ¬ inSpan (mData + off) 8 (mData + MktOff.deficitMode) := fun off hfit h8 => by
      have hm2 : mData.toNat + MktOff.size.toNat < 2 ^ 64 := hmV.2
      have hSzM : MktOff.size.toNat = 400 := rfl; have h8u : (8 : UInt64).toNat = 8 := rfl
      have h5n : MktOff.deficitMode.toNat = 5 := rfl
      unfold inSpan; rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)]; omega
    change sFree.mem (mData + MktOff.deficitMode) = sSet.mem (mData + MktOff.deficitMode)
    rw [hFreeSpec.1 _ (fun h => not_inSpan_of_spansDisjoint hDisjMF (freeLegFootprint_sub hfV hSlotLt h) hIn5),
        hSyncSpec.1 _ (by rintro (h | h)
                          · have := hmV.1; unfold inSpan at hIn5; dsimp only [mData, mPtr, specs] at hIn5 h ⊢; omega
                          · exact not_inSpan_of_spansDisjoint hDisjMF ((syncLegFootprint_sub_pflMut hfV hSlotLt h).subset_pfl hfV) hIn5),
        hActOut _ (h5d MktOff.activeLegs (by decide) (by decide)),
        mem_writeU64_outside_span _ _ _ _ (hLpV.off_noWrap (by decide) (by decide)).2.1
          (fun h => not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h)) hIn5),
        mem_writeU8_outside _ _ _ _
          (fun h => not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h)) hIn5),
        hBrOut _ (by rintro (h | (h | h | h | h))
                     · have := hmV.1; unfold inSpan at hIn5; dsimp only [mData, mPtr, specs] at hIn5 h ⊢; omega
                     · exact h5d MktOff.rawBasisLong (by decide) (by decide) h
                     · exact h5d MktOff.adlLong (by decide) (by decide) h
                     · exact h5d MktOff.rawBasisShort (by decide) (by decide) h
                     · exact h5d MktOff.adlShort (by decide) (by decide) h)]
  -- Portfolio `freeCap + totLock` preserved from `sSet` through `sPost`!
  have hPflCapEq : (acctPflCapital pAcct2).toNat + (acctPflTotalLockedMm pAcct2).toNat =
      (sSet.readU64 (fData + PflOff.capital)).toNat + (sSet.readU64 (fData + PflOff.totalLockedMm)).toNat := by
    have hPostF : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
        byteArrayReadU64 pAcct2.data off.toNat = sFree.readU64 (fData + off) := fun off hfit => by
      have hR := hPU64_2 off.toNat (by rw [hPSz1]; exact hfit); rw [UInt64.ofNat_toNat] at hR; rw [hR]
      exact readU64_eq_of_memEqRange (hfV.off_noWrap hfit (by decide)).2.1 fun x hx =>
        hDefOut x (fun h => not_inSpan_of_spansDisjoint hDisjMF (hfV.inSpan_sub hfit hx) (hmV.inSpan_sub (by decide) h))
    have hActEqSet : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.headerSize.toNat →
        sAct.readU64 (fData + off) = sSet.readU64 (fData + off) := fun off hfit => by
      have hfitF : off.toNat + 8 ≤ PflOff.size.toNat := by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
      have hHdrV : SpanValid fData PflOff.headerSize :=
        ⟨hfV.1, by have hf2 : fData.toNat + PflOff.size.toNat < 2 ^ 64 := hfV.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
      exact readU64_eq_of_memEqRange (hfV.off_noWrap hfitF (by decide)).2.1 fun x hx => by
        have hxF := hfV.inSpan_sub hfitF hx
        have hxHdr := hHdrV.inSpan_sub hfit hx
        rw [hActOut x (fun h => not_inSpan_of_spansDisjoint hDisjMF hxF (hmV.inSpan_sub (by decide) h)),
            mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1
              (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfV hSlotLt) (hLpV.inSpan_sub (by decide) h) hxHdr),
            mem_writeU8_outside _ _ x _
              (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfV hSlotLt) (hLpV.inSpan_sub (by decide) h) hxHdr),
            hBrOut x (by rintro (h | (h | h | h | h))
                         · have := hfV.1; unfold inSpan at hxF; omega
                         · exact not_inSpan_of_spansDisjoint hDisjMF hxF (hmV.inSpan_sub (by decide) h)
                         · exact not_inSpan_of_spansDisjoint hDisjMF hxF (hmV.inSpan_sub (by decide) h)
                         · exact not_inSpan_of_spansDisjoint hDisjMF hxF (hmV.inSpan_sub (by decide) h)
                         · exact not_inSpan_of_spansDisjoint hDisjMF hxF (hmV.inSpan_sub (by decide) h))]
    unfold acctPflCapital acctPflTotalLockedMm
    rw [hPostF PflOff.capital (by decide), hPostF PflOff.totalLockedMm (by decide),
        hFreeSpec.2.2.1, hFreeSpec.2.2.2, hSyncSpec.2.2,
        hActEqSet PflOff.capital (by decide), hActEqSet PflOff.totalLockedMm (by decide)]
  -- Build linked SettleRecord & MktValueEvent
  obtain ⟨sRec, hRecP, hRecM, hRecIdx, hRecSide, hRecRawB, hRecEK, hRecKS, hRecPos, hRecLock, hRecSf, hRecValid, _, haircut, hP4Eq⟩ :=
    kernel_settleAndRefreshLeg_record_spec pKey mKey dData mData fData slotIdx curSlot sf false true
      sClk sSet hdV hmV hfV hSlotLt hDisjDM hDisjDF hDisjMF (hSpClk.mono (by omega)) hSet
  have hRecLinked : sRec.linkedToChain df.percProgId c :=
    settleRecord_linkedToChain_of_slot hB h1 h2 hnd1 hnd2 hM1 hLiveM1 hP1 hLiveP1 hmV hfV hSlotLt hLegAct1 hLegMkt1
      (hmV.memEqOutside_readU64 (R := fun _ => False) (by decide) (AccMemUnchanged.to_memStackOr hClkOut) (fun _ _ h => h))
      (hmV.memEqOutside_readU64 (R := fun _ => False) (by decide) (AccMemUnchanged.to_memStackOr hClkOut) (fun _ _ h => h))
      (fun x hx => hClkOut x (fun hlt => by have := (legPtrAt_inSpan_pfl hfV hSlotLt hx).1; have := hfV.1; omega))
      hRecP hRecM hRecIdx hRecSide hRecRawB hRecEK hRecKS hRecPos hRecLock
  have hRecLoss : sRec.loss = (if side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧
      (sClk.readU64 (mData + (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))).toNat < (sClk.readU64 (lp + LegOff.entryK)).toNat
    then mulDivCeilSatNat rawB.toNat ((sClk.readU64 (lp + LegOff.entryK)).toNat -
      (sClk.readU64 (mData + (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))).toNat) POS_SCALE.toNat else 0) := by
    have hL := hRecValid.1; rw [hRecSide, hRecRawB, hRecEK, hRecKS] at hL; exact hL
  let ev : MktValueEvent := ⟨mKey, sRec.gain, sRec.loss, sf.toNat, haircut, 0, false, 0, 0⟩
  have hEvValid : (ev.adlTriggered = true → 0 < ev.shortfall) ∧
      ev.haircut + ev.frontWriteOff + (acctMktTotalPosPnl mAcct2).toNat + (acctMktRealizedPool mAcct1).toNat +
        (acctMktInsFronted mAcct2).toNat + ev.loss =
        (acctMktTotalPosPnl mAcct1).toNat + (acctMktRealizedPool mAcct2).toNat +
          (acctMktInsFronted mAcct1).toNat + ev.dust + ev.gain + ev.shortfall := by
    dsimp only [ev]
    refine ⟨fun h => False.elim (by cases h), ?_⟩
    unfold acctMktTotalPosPnl acctMktRealizedPool acctMktInsFronted
    rw [hPostM_set MktOff.totalPosPnl (by decide) (by decide) (by decide) (by decide),
        hPostM_set MktOff.realizedPool (by decide) (by decide) (by decide) (by decide),
        hPostM_set MktOff.insFronted (by decide) (by decide) (by decide) (by decide),
        ← hClkM MktOff.totalPosPnl (by decide), ← hClkM MktOff.realizedPool (by decide), ← hClkM MktOff.insFronted (by decide)]
    omega
  have hLegLock1Eq : (sClk.readU64 (lp + LegOff.lockedMm)).toNat = (acctLegLockedMm pAcct1 slotIdx.toNat).toNat :=
    slot_legLockedMm_eq hB h2 hnd2 hP1 hPSz1 hfV hSlotLt hClkOutM
  -- Helper: post-state reads of Market OI/rawBasis/ADL
  have hPostMU64 : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      byteArrayReadU64 mAcct2.data off.toNat = sPost.readU64 (mData + off) := fun off hfit => by
    have hR := hMU64_2 off.toNat (by rw [hMSz1]; exact hfit); rw [UInt64.ofNat_toNat] at hR; exact hR
  have hDefPre : sClk.readU8 (mData + MktOff.deficitMode) = acctMktDeficitMode mAcct1 :=
    slot_readU8_of_accUnchanged hB h1 hnd1 hM1 hMSz1 hmV hClkOutM (by decide)
  have hDefPost : acctMktDeficitMode mAcct2 = sPost.readU8 (mData + MktOff.deficitMode) := by
    unfold acctMktDeficitMode
    rw [hMByte2 MktOff.deficitMode.toNat (by rw [hMSz1]; decide)]; rfl
  have hValEq : acctDexVaultBalance dAcct2 = acctDexVaultBalance dAcct1 :=
    dex_read_u64_eq_of_not_in_W hB hD1 h0 rfl hnd0 hDSz2 hDByte2 hMem fun b hb =>
      hNotWD (DexOff.vaultBalance.toNat + b)
        (by have : DexOff.vaultBalance.toNat = 88 := rfl; have : DexOff.size.toNat = 128 := rfl; omega)
        (Or.inl (by have : DexOff.vaultBalance.toNat = 88 := rfl; omega))
  have hFourEq : acctDexFourBuckets dAcct2 = acctDexFourBuckets dAcct1 := by
    have hRewEq : acctDexTotalRewards dAcct2 = acctDexTotalRewards dAcct1 :=
      dex_read_u64_eq_of_not_in_W hB hD1 h0 rfl hnd0 hDSz2 hDByte2 hMem fun b hb =>
        hNotWD (DexOff.totalRewards.toNat + b)
          (by have : DexOff.totalRewards.toNat = 120 := rfl; have : DexOff.size.toNat = 128 := rfl; omega)
          (Or.inr (by have : DexOff.totalRewards.toNat = 120 := rfl; omega))
    have hCIR := hSetSpec.2.2.1
    rw [hClkD DexOff.totalCapital (by decide), hClkD DexOff.totalInsurance (by decide),
        hClkD DexOff.totalResidual (by decide)] at hCIR
    unfold acctDexFourBuckets; rw [hRewEq]
    unfold acctDexTotalCapital acctDexTotalInsurance acctDexTotalResidual
    rw [hPostD DexOff.totalCapital (by decide), hPostD DexOff.totalInsurance (by decide),
        hPostD DexOff.totalResidual (by decide)]; omega
  have hMktOracleEq : acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 ∧
      acctMktKLong mAcct2 = acctMktKLong mAcct1 ∧ acctMktKShort mAcct2 = acctMktKShort mAcct1 :=
    ⟨hMFieldEq MktOff.markPrice (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     hMFieldEq MktOff.kLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     hMFieldEq MktOff.kShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  have hMStEq : acctMktStatus mAcct2 = acctMktStatus mAcct1 :=
    written_slot_frozen_bytes hB hM1 h1 rfl hnd1 hMSz2 hMByte2 hMem (Off := fun i => i = MktOff.status.toNat)
      (fun _ _ hEq => by subst hEq; exact hNotWM _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _ rfl
  have hMaxEq : acctMktMaxFrontBps mAcct2 = acctMktMaxFrontBps mAcct1 :=
    (mktBirthFrozen_preserves_fields hMFrozen).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMaxClk : sClk.readU16 (mData + MktOff.maxFrontBps) = acctMktMaxFrontBps mAcct1 :=
    slot_readU16_of_accUnchanged hB h1 hnd1 hM1 hMSz1 hmV hClkOutM (by decide)
  have hMaxSet : acctMktMaxFrontBps mAcct2 = sSet.readU16 (mData + MktOff.maxFrontBps) := by
    rw [hMaxEq, ← hMaxClk, settleRefresh_maxFrontBps_eq hdV hmV hfV hSlotLt hDisjDM hDisjMF hSetSpec.1]
  have hMktMaxFront : ChainMktMaxFrontValid df.percProgId mAcct1 → ChainMktMaxFrontValid df.percProgId mAcct2 :=
    chainMktMaxFrontValid_pres_of_svm hLiveM1 hMaxClk
      (hClkM MktOff.insFronted (by decide))
      hMaxSet (hPostM_set MktOff.insFronted (by decide) (by decide) (by decide) (by decide))
      hSetSpec.2.2.2.1.2.2.1
  have hMktPotMutex : ChainMktPotMutex df.percProgId mAcct1 → ChainMktPotMutex df.percProgId mAcct2 :=
    chainMktPotMutex_pres_of_svm hLiveM1
      (hClkM MktOff.realizedPool (by decide)) (hClkM MktOff.insFronted (by decide))
      (hPostM_set MktOff.realizedPool (by decide) (by decide) (by decide) (by decide))
      (hPostM_set MktOff.insFronted (by decide) (by decide) (by decide) (by decide))
      hSetSpec.2.2.2.1.2.2.2.2
  have hNavEq : (acctMktInsurance mAcct2).toNat + (acctMktInsFronted mAcct2).toNat =
      (acctMktInsurance mAcct1).toNat + (acctMktInsFronted mAcct1).toNat := by
    unfold acctMktInsurance acctMktInsFronted
    rw [hPostM_set MktOff.insurance (by decide) (by decide) (by decide) (by decide),
        hPostM_set MktOff.insFronted (by decide) (by decide) (by decide) (by decide),
        ← hClkM MktOff.insurance (by decide), ← hClkM MktOff.insFronted (by decide)]
    exact hSetSpec.2.2.2.1.1
  have hInsCap : (acctMktInsurance mAcct1).toNat ≤ (acctMktInsurance mAcct2).toNat ∨
      (acctMktInsFronted mAcct2).toNat * BPS_DEN.toNat ≤
        ((acctMktInsurance mAcct2).toNat + (acctMktInsFronted mAcct2).toNat) * (acctMktMaxFrontBps mAcct1).toNat := by
    unfold acctMktInsurance acctMktInsFronted
    rw [hPostM_set MktOff.insurance (by decide) (by decide) (by decide) (by decide),
        hPostM_set MktOff.insFronted (by decide) (by decide) (by decide) (by decide),
        ← hClkM MktOff.insurance (by decide), ← hMaxClk]
    exact hSetSpec.2.2.2.1.2.2.2.1
  exact mkSummary_DMP3 hD1 hD2 hM1 hM2 hP1 hP2 hLiveD1 hLiveD2 hLiveM1 hLiveM2 hLiveP1 hLiveP2
    hDFrozen hMFrozen hPDex2 hPOwn2Pk hPMatch2 hValEq hFourEq hMktOracleEq hExist hNoNew hUnt
    hMktMaxFront hMktPotMutex (fun _ => mktInsStepLaw_of_settle (by rw [hMStEq]; exact hM1NotRes) hNavEq hInsCap)
    [sRec] (fun r hr => by have hEq := List.mem_singleton.mp hr; subst hEq; exact ⟨hRecValid, hRecLinked⟩)
    [ev] (fun e he => by
      have hEq := List.mem_singleton.mp he; subst hEq
      have hFilt : List.filter (fun r => r.mktKey == mKey) [sRec] = [sRec] := by simp only [List.filter, hRecM, beq_self_eq_true]
      change sf.toNat ≤ List.foldl (fun acc r => acc + r.shortfall) 0 (List.filter (fun r => r.mktKey == mKey) [sRec])
      rw [hFilt]; simp only [List.foldl, hRecSf]; omega)
    (fun hNb _ _ => by
      have hNb1 := hNb hLiveM1
      have hOiLEq : acctMktOiLong mAcct2 = acctMktOiLong mAcct1 :=
        hMFieldEq MktOff.oiLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hOiSEq : acctMktOiShort mAcct2 = acctMktOiShort mAcct1 :=
        hMFieldEq MktOff.oiShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hRL2 : acctMktRawBasisLong mAcct2 = sBr.readU64 (mData + MktOff.rawBasisLong) := by
        unfold acctMktRawBasisLong; rw [hPostMU64 MktOff.rawBasisLong (by decide), (hPostBrM MktOff.rawBasisLong (by decide) (by decide) (by decide)).1]
      have hRS2 : acctMktRawBasisShort mAcct2 = sBr.readU64 (mData + MktOff.rawBasisShort) := by
        unfold acctMktRawBasisShort; rw [hPostMU64 MktOff.rawBasisShort (by decide), (hPostBrM MktOff.rawBasisShort (by decide) (by decide) (by decide)).1]
      have hAL2 : acctMktAdlLong mAcct2 = sBr.readU64 (mData + MktOff.adlLong) := by
        unfold acctMktAdlLong; rw [hPostMU64 MktOff.adlLong (by decide), (hPostBrM MktOff.adlLong (by decide) (by decide) (by decide)).1]
      have hAS2 : acctMktAdlShort mAcct2 = sBr.readU64 (mData + MktOff.adlShort) := by
        unfold acctMktAdlShort; rw [hPostMU64 MktOff.adlShort (by decide), (hPostBrM MktOff.adlShort (by decide) (by decide) (by decide)).1]
      rcases hBrSide with ⟨_, hOiLe, hLe, hRLSub, hAdlN, hRSBr, hASBr⟩ | ⟨_, hOiLe, hLe, hRSSub, hAdlN, hRLBr, hALBr⟩
      · rw [hSetM_oi MktOff.oiLong (by decide) (by decide) (by decide)] at hOiLe hAdlN
        rw [hSetM_oi MktOff.rawBasisLong (by decide) (by decide) (by decide)] at hLe hRLSub
        have hRL1Pos : 0 < (acctMktRawBasisLong mAcct1).toNat := by unfold acctMktRawBasisLong; omega
        have hRL2Sub : (acctMktRawBasisLong mAcct2).toNat = (acctMktRawBasisLong mAcct1).toNat - rawB.toNat := by
          rw [hRL2, hRLSub]; exact u64_sub_toNat_noWrap hLe
        have hOiLe2 : (acctMktOiLong mAcct1).toNat ≤ (acctMktRawBasisLong mAcct2).toNat := by
          rw [hRL2]; exact hOiLe
        have hDef1Ne : acctMktDeficitMode mAcct1 ≠ 0 := by
          intro h0; have hEq := congrArg UInt64.toNat (hNb1.1 h0).1; omega
        have hSetDefNe : sSet.readU8 (mData + MktOff.deficitMode) ≠ 0 := fun h0 => by
          have hRL0 := (hExtra.2.2 (by rw [hDefPre]; exact hDef1Ne) h0).1
          rw [hClkM MktOff.rawBasisLong (by decide)] at hRL0; unfold acctMktRawBasisLong at hRL1Pos
          rw [hRL0] at hRL1Pos; exact absurd hRL1Pos (by decide)
        have hRS2Eq : acctMktRawBasisShort mAcct2 = acctMktRawBasisShort mAcct1 := by
          rw [hRS2, hRSBr, hSetM_oi MktOff.rawBasisShort (by decide) (by decide) (by decide)]; rfl
        have hAS2Eq : acctMktAdlShort mAcct2 = acctMktAdlShort mAcct1 := by
          rw [hAS2, hASBr, hSetM_oi MktOff.adlShort (by decide) (by decide) (by decide)]; rfl
        have hFlatL : acctMktRawBasisLong mAcct2 = 0 → acctMktOiLong mAcct2 = 0 ∧ acctMktAdlLong mAcct2 = ADL_ONE := fun h0 => by
          have hOi0 : acctMktOiLong mAcct1 = 0 := UInt64.toNat_inj.mp (by rw [h0] at hOiLe2; exact Nat.eq_zero_of_le_zero hOiLe2)
          exact ⟨by rw [hOiLEq]; exact hOi0,
            UInt64.toNat_inj.mp (by rw [hAL2, hAdlN, ← hRL2, h0]; exact (deriveAdlNat_props _ 0 (by rw [h0] at hOiLe2; exact hOiLe2)).2.2.1 rfl |>.2)⟩
        have hFlatS : acctMktRawBasisShort mAcct2 = 0 → acctMktOiShort mAcct2 = 0 ∧ acctMktAdlShort mAcct2 = ADL_ONE := fun h0 => by
          rw [hOiSEq, hAS2Eq]; exact hNb1.2.2 (by rw [← hRS2Eq]; exact h0)
        refine ⟨fun hDef2 => ?_, hFlatL, hFlatS⟩
        rcases hDefClear (by rw [← hDefPost]; exact hDef2) with hFree0 | ⟨hFL0, hFS0⟩
        · rw [hDefFreeEqSet] at hFree0; exact absurd hFree0 hSetDefNe
        · rw [(hPostBrM MktOff.rawBasisLong (by decide) (by decide) (by decide)).2] at hFL0
          rw [(hPostBrM MktOff.rawBasisShort (by decide) (by decide) (by decide)).2] at hFS0
          have hRL20 : acctMktRawBasisLong mAcct2 = 0 := by rw [hRL2]; exact hFL0
          have hRS20 : acctMktRawBasisShort mAcct2 = 0 := by rw [hRS2]; exact hFS0
          exact ⟨by rw [(hFlatL hRL20).1, hRL20], by rw [(hFlatS hRS20).1, hRS20], (hFlatL hRL20).2, (hFlatS hRS20).2⟩
      · rw [hSetM_oi MktOff.oiShort (by decide) (by decide) (by decide)] at hOiLe hAdlN
        rw [hSetM_oi MktOff.rawBasisShort (by decide) (by decide) (by decide)] at hLe hRSSub
        have hRS1Pos : 0 < (acctMktRawBasisShort mAcct1).toNat := by unfold acctMktRawBasisShort; omega
        have hRS2Sub : (acctMktRawBasisShort mAcct2).toNat = (acctMktRawBasisShort mAcct1).toNat - rawB.toNat := by
          rw [hRS2, hRSSub]; exact u64_sub_toNat_noWrap hLe
        have hOiLe2 : (acctMktOiShort mAcct1).toNat ≤ (acctMktRawBasisShort mAcct2).toNat := by
          rw [hRS2]; exact hOiLe
        have hDef1Ne : acctMktDeficitMode mAcct1 ≠ 0 := by
          intro h0; have hEq := congrArg UInt64.toNat (hNb1.1 h0).2.1; omega
        have hSetDefNe : sSet.readU8 (mData + MktOff.deficitMode) ≠ 0 := fun h0 => by
          have hRS0 := (hExtra.2.2 (by rw [hDefPre]; exact hDef1Ne) h0).2
          rw [hClkM MktOff.rawBasisShort (by decide)] at hRS0; unfold acctMktRawBasisShort at hRS1Pos
          rw [hRS0] at hRS1Pos; exact absurd hRS1Pos (by decide)
        have hRL2Eq : acctMktRawBasisLong mAcct2 = acctMktRawBasisLong mAcct1 := by
          rw [hRL2, hRLBr, hSetM_oi MktOff.rawBasisLong (by decide) (by decide) (by decide)]; rfl
        have hAL2Eq : acctMktAdlLong mAcct2 = acctMktAdlLong mAcct1 := by
          rw [hAL2, hALBr, hSetM_oi MktOff.adlLong (by decide) (by decide) (by decide)]; rfl
        have hFlatS : acctMktRawBasisShort mAcct2 = 0 → acctMktOiShort mAcct2 = 0 ∧ acctMktAdlShort mAcct2 = ADL_ONE := fun h0 => by
          have hOi0 : acctMktOiShort mAcct1 = 0 := UInt64.toNat_inj.mp (by rw [h0] at hOiLe2; exact Nat.eq_zero_of_le_zero hOiLe2)
          exact ⟨by rw [hOiSEq]; exact hOi0,
            UInt64.toNat_inj.mp (by rw [hAS2, hAdlN, ← hRS2, h0]; exact (deriveAdlNat_props _ 0 (by rw [h0] at hOiLe2; exact hOiLe2)).2.2.1 rfl |>.2)⟩
        have hFlatL : acctMktRawBasisLong mAcct2 = 0 → acctMktOiLong mAcct2 = 0 ∧ acctMktAdlLong mAcct2 = ADL_ONE := fun h0 => by
          rw [hOiLEq, hAL2Eq]; exact hNb1.2.1 (by rw [← hRL2Eq]; exact h0)
        refine ⟨fun hDef2 => ?_, hFlatL, hFlatS⟩
        rcases hDefClear (by rw [← hDefPost]; exact hDef2) with hFree0 | ⟨hFL0, hFS0⟩
        · rw [hDefFreeEqSet] at hFree0; exact absurd hFree0 hSetDefNe
        · rw [(hPostBrM MktOff.rawBasisLong (by decide) (by decide) (by decide)).2] at hFL0
          rw [(hPostBrM MktOff.rawBasisShort (by decide) (by decide) (by decide)).2] at hFS0
          have hRL20 : acctMktRawBasisLong mAcct2 = 0 := by rw [hRL2]; exact hFL0
          have hRS20 : acctMktRawBasisShort mAcct2 = 0 := by rw [hRS2]; exact hFS0
          exact ⟨by rw [(hFlatL hRL20).1, hRL20], by rw [(hFlatS hRS20).1, hRS20], (hFlatL hRL20).2, (hFlatS hRS20).2⟩)
    (fun _ hAdl _ => by
      have hA1 := hAdl hLiveM1
      have hOiLEq : acctMktOiLong mAcct2 = acctMktOiLong mAcct1 :=
        hMFieldEq MktOff.oiLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hOiSEq : acctMktOiShort mAcct2 = acctMktOiShort mAcct1 :=
        hMFieldEq MktOff.oiShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hRL2 : acctMktRawBasisLong mAcct2 = sBr.readU64 (mData + MktOff.rawBasisLong) := by
        unfold acctMktRawBasisLong; rw [hPostMU64 MktOff.rawBasisLong (by decide), (hPostBrM MktOff.rawBasisLong (by decide) (by decide) (by decide)).1]
      have hRS2 : acctMktRawBasisShort mAcct2 = sBr.readU64 (mData + MktOff.rawBasisShort) := by
        unfold acctMktRawBasisShort; rw [hPostMU64 MktOff.rawBasisShort (by decide), (hPostBrM MktOff.rawBasisShort (by decide) (by decide) (by decide)).1]
      have hAL2 : acctMktAdlLong mAcct2 = sBr.readU64 (mData + MktOff.adlLong) := by
        unfold acctMktAdlLong; rw [hPostMU64 MktOff.adlLong (by decide), (hPostBrM MktOff.adlLong (by decide) (by decide) (by decide)).1]
      have hAS2 : acctMktAdlShort mAcct2 = sBr.readU64 (mData + MktOff.adlShort) := by
        unfold acctMktAdlShort; rw [hPostMU64 MktOff.adlShort (by decide), (hPostBrM MktOff.adlShort (by decide) (by decide) (by decide)).1]
      rcases hBrSide with ⟨_, hOiLe, _, _, hAdlN, hRSBr, hASBr⟩ | ⟨_, hOiLe, _, _, hAdlN, hRLBr, hALBr⟩
      · rw [hSetM_oi MktOff.oiLong (by decide) (by decide) (by decide)] at hOiLe hAdlN
        have hRS2Eq : acctMktRawBasisShort mAcct2 = acctMktRawBasisShort mAcct1 := by
          rw [hRS2, hRSBr, hSetM_oi MktOff.rawBasisShort (by decide) (by decide) (by decide)]; rfl
        have hAS2Eq : acctMktAdlShort mAcct2 = acctMktAdlShort mAcct1 := by
          rw [hAS2, hASBr, hSetM_oi MktOff.adlShort (by decide) (by decide) (by decide)]; rfl
        have hOiLe2 : (acctMktOiLong mAcct1).toNat ≤ (acctMktRawBasisLong mAcct2).toNat := by
          rw [hRL2]; exact hOiLe
        have hP := deriveAdlNat_props (acctMktOiLong mAcct1) (acctMktRawBasisLong mAcct2) hOiLe2
        rw [hOiLEq, hOiSEq, hRS2Eq, hAS2Eq, hAL2, hAdlN, ← hRL2]
        exact ⟨hOiLe2, hA1.2.1, hP.1, hA1.2.2.2.1, hP.2.1, hA1.2.2.2.2.2.1, hP.2.2.2.2, hA1.2.2.2.2.2.2.2⟩
      · rw [hSetM_oi MktOff.oiShort (by decide) (by decide) (by decide)] at hOiLe hAdlN
        have hRL2Eq : acctMktRawBasisLong mAcct2 = acctMktRawBasisLong mAcct1 := by
          rw [hRL2, hRLBr, hSetM_oi MktOff.rawBasisLong (by decide) (by decide) (by decide)]; rfl
        have hAL2Eq : acctMktAdlLong mAcct2 = acctMktAdlLong mAcct1 := by
          rw [hAL2, hALBr, hSetM_oi MktOff.adlLong (by decide) (by decide) (by decide)]; rfl
        have hOiLe2 : (acctMktOiShort mAcct1).toNat ≤ (acctMktRawBasisShort mAcct2).toNat := by
          rw [hRS2]; exact hOiLe
        have hP := deriveAdlNat_props (acctMktOiShort mAcct1) (acctMktRawBasisShort mAcct2) hOiLe2
        rw [hOiLEq, hOiSEq, hRL2Eq, hAL2Eq, hAS2, hAdlN, ← hRS2]
        exact ⟨hA1.1, hOiLe2, hA1.2.2.1, hP.1, hA1.2.2.2.2.1, hP.2.1, hA1.2.2.2.2.2.2.1, hP.2.2.2.2⟩)
    (fun _ _ _ => ⟨ev, Or.inl (by simp), rfl, hEvValid.1, hEvValid.2, fun _ hBnd1 => by
      have hRL2 : acctMktRawBasisLong mAcct2 = sBr.readU64 (mData + MktOff.rawBasisLong) := by
        unfold acctMktRawBasisLong; rw [hPostMU64 MktOff.rawBasisLong (by decide), (hPostBrM MktOff.rawBasisLong (by decide) (by decide) (by decide)).1]
      have hRS2 : acctMktRawBasisShort mAcct2 = sBr.readU64 (mData + MktOff.rawBasisShort) := by
        unfold acctMktRawBasisShort; rw [hPostMU64 MktOff.rawBasisShort (by decide), (hPostBrM MktOff.rawBasisShort (by decide) (by decide) (by decide)).1]
      have hAL2 : acctMktAdlLong mAcct2 = sBr.readU64 (mData + MktOff.adlLong) := by
        unfold acctMktAdlLong; rw [hPostMU64 MktOff.adlLong (by decide), (hPostBrM MktOff.adlLong (by decide) (by decide) (by decide)).1]
      have hAS2 : acctMktAdlShort mAcct2 = sBr.readU64 (mData + MktOff.adlShort) := by
        unfold acctMktAdlShort; rw [hPostMU64 MktOff.adlShort (by decide), (hPostBrM MktOff.adlShort (by decide) (by decide) (by decide)).1]
      rcases hBrSide with ⟨_, _, hLe, hRLSub, hAdlN, _, hASBr⟩ | ⟨_, _, hLe, hRSSub, hAdlN, _, hALBr⟩
      · rw [hSetM_oi MktOff.oiLong (by decide) (by decide) (by decide)] at hAdlN
        rw [hSetM_oi MktOff.rawBasisLong (by decide) (by decide) (by decide)] at hLe hRLSub
        have hRL2Le1 : (acctMktRawBasisLong mAcct2).toNat ≤ (acctMktRawBasisLong mAcct1).toNat := by
          rw [hRL2, hRLSub, u64_sub_toNat_noWrap hLe]; exact Nat.sub_le _ _
        have hRL1Pos : 0 < (acctMktRawBasisLong mAcct1).toNat := by unfold acctMktRawBasisLong; omega
        have hMonoL : (acctMktAdlLong mAcct1).toNat ≤ (acctMktAdlLong mAcct2).toNat := by
          rw [hAL2, hAdlN, ← hRL2]
          exact deriveAdlNat_mono_of_ratio hBnd1.1 (fun hP => ⟨(hBnd1.2.1 hP).1, (hBnd1.2.1 hP).2.1⟩)
            (fun h0 => by omega) (fun _ => Nat.mul_le_mul_left _ hRL2Le1)
        have hAS2Eq : acctMktAdlShort mAcct2 = acctMktAdlShort mAcct1 := by
          rw [hAS2, hASBr, hSetM_oi MktOff.adlShort (by decide) (by decide) (by decide)]; rfl
        exact ⟨hMonoL, by rw [hAS2Eq]; exact Nat.le_refl _⟩
      · rw [hSetM_oi MktOff.oiShort (by decide) (by decide) (by decide)] at hAdlN
        rw [hSetM_oi MktOff.rawBasisShort (by decide) (by decide) (by decide)] at hLe hRSSub
        have hRS2Le1 : (acctMktRawBasisShort mAcct2).toNat ≤ (acctMktRawBasisShort mAcct1).toNat := by
          rw [hRS2, hRSSub, u64_sub_toNat_noWrap hLe]; exact Nat.sub_le _ _
        have hRS1Pos : 0 < (acctMktRawBasisShort mAcct1).toNat := by unfold acctMktRawBasisShort; omega
        have hMonoS : (acctMktAdlShort mAcct1).toNat ≤ (acctMktAdlShort mAcct2).toNat := by
          rw [hAS2, hAdlN, ← hRS2]
          exact deriveAdlNat_mono_of_ratio hBnd1.2.2.1 (fun hP => ⟨(hBnd1.2.2.2 hP).1, (hBnd1.2.2.2 hP).2.1⟩)
            (fun h0 => by omega) (fun _ => Nat.mul_le_mul_left _ hRS2Le1)
        have hAL2Eq : acctMktAdlLong mAcct2 = acctMktAdlLong mAcct1 := by
          rw [hAL2, hALBr, hSetM_oi MktOff.adlLong (by decide) (by decide) (by decide)]; rfl
        exact ⟨by rw [hAL2Eq]; exact Nat.le_refl _, hMonoS⟩⟩)
    (fun u hdex hown => by
      have hCap1 : (acctPflCapital pAcct1).toNat = (sClk.readU64 (fData + PflOff.capital)).toNat := by
        unfold acctPflCapital; rw [hClkF PflOff.capital (by decide)]
      have hLock1 : (acctPflTotalLockedMm pAcct1).toNat = (sClk.readU64 (fData + PflOff.totalLockedMm)).toNat := by
        unfold acctPflTotalLockedMm; rw [hClkF PflOff.totalLockedMm (by decide)]
      refine ⟨.clearDeadLeg mKey slotIdx.toNat sRec 0,
        hSlotLt, hRecP, hRecM, hRecIdx, hRecValid, hRecLinked,
        pAcct1, pAcct2, hP1, hP2, hLiveP1, hLiveP2,
        hPDex2.trans hdex, hPOwn2Pk.trans hown, hLegAct1, hLegMkt1, hOtherLegs, ?_, ?_⟩
      · unfold acctPflTotalCap; rw [hCap1, hLock1, hPflCapEq, hRecLoss]
        have := hExtra.1; dsimp only [side, rawB, lp]; omega
      · unfold acctPflTotalCap; rw [hCap1, hLock1, hPflCapEq, ← hLegLock1Eq]; exact hSetSpec.2.2.2.2.2.1)
    (fun hDef1 hDef2 => by
      have hSfNe : sf ≠ 0 := fun hSf0 => by
        have hSet0 := hSetSpec.2.2.2.2.2.2.2.2.1 hSf0 (by rw [hDefPre]; exact hDef1)
        have hPost0 := hDef0PresPost (by rw [hDefFreeEqSet]; exact hSet0)
        rw [← hDefPost] at hPost0; exact absurd hPost0 hDef2
      refine ⟨sRec, by simp, hRecM, ?_⟩
      rw [hRecSf]; exact Nat.pos_of_ne_zero fun h0 => hSfNe (UInt64.toNat_inj.mp h0))

-- ══════════════════════════════════════════════════════════════════════════════
-- Section 7: Op 15 — `handleForceClosePair`
-- ══════════════════════════════════════════════════════════════════════════════

private theorem fc_cap_jp {rLeg oi rMkt : UInt64} {s sPost : SvmState} {jp : UInt64 → SolanaM Unit}
    (hSp : StackRoom s 8)
    (h : (do
      let cap ←
        if oi == rMkt then pure (if rLeg < oi then rLeg else oi)
        else do let c ← Math.mulDiv64 rLeg oi rMkt; pure (if c < oi then c else oi)
      jp cap) s = .ok () sPost) :
    ∃ cap s1, AccMemUnchanged s s1 ∧ StackStep s s1 8 ∧ jp cap s1 = .ok () sPost := by
  dsimp only at h
  split at h
  · rw [bind_ok_iff] at h; rcases h with ⟨cap, s1, hp, hk⟩; rw [pure_ok_iff] at hp; rcases hp with ⟨rfl, hs1⟩; subst s1
    exact ⟨_, s, AccMemUnchanged.refl s, StackStep.refl s 8, hk⟩
  · rw [bind_ok_iff] at h; rcases h with ⟨c, s1a, hmd, hk⟩
    rw [bind_ok_iff] at hk; rcases hk with ⟨cap, s2, hp, hk⟩; rw [pure_ok_iff] at hp; rcases hp with ⟨rfl, hs2⟩; subst s2
    have ⟨_, _, _, _, hSt, hAcc, _, _⟩ := MathSpecs.mulDiv64_full_spec rLeg oi rMkt c s s1a hSp hmd
    exact ⟨_, s1a, hAcc, hSt, hk⟩

private def ForceCloseTailW (mData fLData fSData slotL slotS : Ptr) (x : UInt64) : Prop :=
  inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨
  inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨
  inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x ∨
  inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (mData + MktOff.deficitMode) 1 x ∨
  SyncLegFootprint fLData slotL x ∨ SyncLegFootprint fSData slotS x ∨
  FreeLegFootprint fLData slotL x ∨ FreeLegFootprint fSData slotS x

private def ForceCloseW (dData mData fLData fSData slotL slotS : Ptr) (x : UInt64) : Prop :=
  SettleRefreshFootprint dData mData fLData slotL x ∨
  SettleRefreshFootprint dData mData fSData slotS x ∨
  FreeLegFootprint fLData slotL x ∨
  FreeLegFootprint fSData slotS x ∨
  inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨
  inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨
  inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x ∨
  inSpan (mData + MktOff.activeLegs) 8 x

/-- Pure SVM specification for the post-settlement tail of `handleForceClosePair` (`sSet2 → sPost`),
    factored directly onto `kernel_sideCapAndRedU64_spec` and `kernel_bilateralReduceCore_spec`. -/
private theorem forceClosePair_tail_spec
    (mData fLData fSData slotL slotS curSlot mid : UInt64) (sSet2 sPost : SvmState)
    (hmV : MktPtrValid mData) (hfLV : PflPtrValid fLData) (hfSV : PflPtrValid fSData)
    (hSlotLLt : slotL.toNat < MAX_LEGS.toNat) (hSlotSLt : slotS.toNat < MAX_LEGS.toNat)
    (hDisjML : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hDisjMS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hDisjLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSpSet2 : StackRoom sSet2 320)
    (hTail : (do
      let lpL := Program.legPtrAt fLData slotL
      let lpS := Program.legPtrAt fSData slotS
      let rLegL ← loadU64 lpL LegOff.rawBasis
      let rLegS ← loadU64 lpS LegOff.rawBasis
      let oiL ← loadU64 mData MktOff.oiLong
      let oiS ← loadU64 mData MktOff.oiShort
      let rMktL ← loadU64 mData MktOff.rawBasisLong
      let rMktS ← loadU64 mData MktOff.rawBasisShort
      SolanaM.require (rLegL > 0 && rLegS > 0 && rMktL > 0 && rMktS > 0 && oiL > 0 && oiS > 0) PErr.nonzeroOi
      let capL ←
        if oiL == rMktL then pure (if rLegL < oiL then rLegL else oiL)
        else do let c ← Math.mulDiv64 rLegL oiL rMktL; pure (if c < oiL then c else oiL)
      let capS ←
        if oiS == rMktS then pure (if rLegS < oiS then rLegS else oiS)
        else do let c ← Math.mulDiv64 rLegS oiS rMktS; pure (if c < oiS then c else oiS)
      let q := if capL < capS then capL else capS
      SolanaM.require (q > 0) PErr.invalidParams
      let redL ← Program.sideCapAndRedU64 oiL rMktL rLegL q
      let redS ← Program.sideCapAndRedU64 oiS rMktS rLegS q
      Program.bilateralReduceCore mData fLData fSData slotL slotS q redL redS curSlot false true
      Program.freeLegIfEmpty fLData slotL
      Program.freeLegIfEmpty fSData slotS
      log64 EvtTag.forceClose mid q (oiL - q) curSlot) sSet2 = .ok () sPost) :
    ∃ (oiL' oiS' rMktL' rMktS' adlL' adlS' : UInt64),
      memEqOutside sPost.mem sSet2.mem (MemStackOr (ForceCloseTailW mData fLData fSData slotL slotS)) ∧
      0 < (sSet2.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
      oiL'.toNat ≤ rMktL'.toNat ∧ oiS'.toNat ≤ rMktS'.toNat ∧
      adlL'.toNat = deriveAdlNat oiL'.toNat rMktL'.toNat ∧ adlS'.toNat = deriveAdlNat oiS'.toNat rMktS'.toNat ∧
      sPost.readU64 (mData + MktOff.oiLong) = oiL' ∧
      sPost.readU64 (mData + MktOff.oiShort) = oiS' ∧
      sPost.readU64 (mData + MktOff.rawBasisLong) = rMktL' ∧
      sPost.readU64 (mData + MktOff.rawBasisShort) = rMktS' ∧
      sPost.readU64 (mData + MktOff.adlLong) = adlL' ∧
      sPost.readU64 (mData + MktOff.adlShort) = adlS' ∧
      (sPost.readU8 (mData + MktOff.deficitMode) = 0 →
        sSet2.readU8 (mData + MktOff.deficitMode) = 0 ∨ (rMktL' = 0 ∧ rMktS' = 0)) ∧
      (sSet2.readU8 (mData + MktOff.deficitMode) = 0 → sPost.readU8 (mData + MktOff.deficitMode) = 0) ∧
      (sSet2.readU64 (mData + MktOff.oiLong) = sSet2.readU64 (mData + MktOff.rawBasisLong) →
       sSet2.readU64 (mData + MktOff.oiShort) = sSet2.readU64 (mData + MktOff.rawBasisShort) →
       oiL' = rMktL' ∧ oiS' = rMktS') ∧
      (SvmAdlScaleBound mData sSet2 →
       (sSet2.readU64 (mData + MktOff.adlLong)).toNat ≤ adlL'.toNat ∧
       (sSet2.readU64 (mData + MktOff.adlShort)).toNat ≤ adlS'.toNat) ∧
      (sPost.readU64 (fLData + PflOff.capital)).toNat + (sPost.readU64 (fLData + PflOff.totalLockedMm)).toNat =
        (sSet2.readU64 (fLData + PflOff.capital)).toNat + (sSet2.readU64 (fLData + PflOff.totalLockedMm)).toNat ∧
      (sPost.readU64 (fSData + PflOff.capital)).toNat + (sPost.readU64 (fSData + PflOff.totalLockedMm)).toNat =
        (sSet2.readU64 (fSData + PflOff.capital)).toNat + (sSet2.readU64 (fSData + PflOff.totalLockedMm)).toNat := by
  have h := bind_loadU64_ok hTail; have h := bind_loadU64_ok h
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  rcases bind_require_ok h with ⟨_, h⟩
  obtain ⟨capL, sC1, hAcc1, hSt1, h⟩ := fc_cap_jp (hSpSet2.mono (by omega)) h
  have hSp1 : StackRoom sC1 312 := hSt1.room_after (hSpSet2.mono (by omega))
  obtain ⟨capS, sC2, hAcc2, hSt2, h⟩ := fc_cap_jp (hSp1.mono (by omega)) h
  have hSp2 : StackRoom sC2 304 := hSt2.room_after (hSp1.mono (by omega))
  rcases bind_require_ok h with ⟨_, h⟩
  let q := if capL < capS then capL else capS
  rw [bind_ok_iff] at h; rcases h with ⟨redL, sR1, hRedL, h⟩
  have ⟨hAccR1, hStR1, _, _, hRMktLPos, _, _, _, hEqL, hRatioL⟩ :=
    kernel_sideCapAndRedU64_spec _ _ _ q redL sC2 sR1 (hSp2.mono (by omega)) hRedL
  have hSpR1 : StackRoom sR1 288 := hStR1.room_after (hSp2.mono (by omega))
  rw [bind_ok_iff] at h; rcases h with ⟨redS, sR2, hRedS, h⟩
  have ⟨hAccR2, hStR2, _, _, _, _, _, _, hEqS, hRatioS⟩ :=
    kernel_sideCapAndRedU64_spec _ _ _ q redS sR1 sR2 (hSpR1.mono (by omega)) hRedS
  have hSpR2 : StackRoom sR2 272 := hStR2.room_after (hSpR1.mono (by omega))
  have hAccPre : AccMemUnchanged sSet2 sR2 := ((hAcc1.trans hAcc2).trans hAccR1).trans hAccR2
  rw [bind_ok_iff] at h; rcases h with ⟨_, sBi, hBiCall, h⟩
  have hBi := kernel_bilateralReduceCore_spec mData fLData fSData slotL slotS q redL redS curSlot false true
    sR2 sBi hmV hfLV hfSV hSlotLLt hSlotSLt hDisjML hDisjMS hDisjLS (hSpR2.mono (by omega)) hBiCall
  rw [bind_ok_iff] at h; rcases h with ⟨_, sFrL, hFrL, h⟩
  have hFrLSpec := kernel_freeLegIfEmpty_spec fLData slotL sBi sFrL hfLV hSlotLLt hFrL
  rw [bind_ok_iff] at h; rcases h with ⟨_, sFrS, hFrS, hLog⟩
  have hFrSSpec := kernel_freeLegIfEmpty_spec fSData slotS sFrL sFrS hfSV hSlotSLt hFrS
  have hLogMem : sPost.mem = sFrS.mem := (log64_spec _ _ _ _ _ sFrS sPost hLog).1
  have hR2EqM : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      sR2.readU64 (mData + off) = sSet2.readU64 (mData + off) := fun off hfit =>
    hmV.memEqOutside_readU64 hfit hAccPre.to_memStackOr (fun _ _ h => h)
  have hR2EqM8 : sR2.readU8 (mData + MktOff.deficitMode) = sSet2.readU8 (mData + MktOff.deficitMode) :=
    hmV.memEqOutside_readU8 (R := fun _ => False) (off := MktOff.deficitMode) (by decide) hAccPre.to_memStackOr (fun h => h)
  have hPostBiM : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      sPost.readU64 (mData + off) = sBi.readU64 (mData + off) := fun off hfit =>
    readU64_eq_of_memEqRange (hmV.off_noWrap hfit (by decide)).2.1 fun x hx => by
      have hxM := hmV.inSpan_sub hfit hx
      rw [hLogMem,
          hFrSSpec.1 x (fun h => not_inSpan_of_spansDisjoint hDisjMS (freeLegFootprint_sub hfSV hSlotSLt h) hxM),
          hFrLSpec.1 x (fun h => not_inSpan_of_spansDisjoint hDisjML (freeLegFootprint_sub hfLV hSlotLLt h) hxM)]
  have hPostBiDef : sPost.readU8 (mData + MktOff.deficitMode) = sBi.readU8 (mData + MktOff.deficitMode) := by
    have hIn5 : inSpan mData MktOff.size (mData + MktOff.deficitMode) :=
      hmV.inSpan_sub (off := MktOff.deficitMode) (w := 1) (by decide) (inSpan_self_one _)
    change sPost.mem (mData + MktOff.deficitMode) = sBi.mem (mData + MktOff.deficitMode)
    rw [hLogMem,
        hFrSSpec.1 _ (fun h => not_inSpan_of_spansDisjoint hDisjMS (freeLegFootprint_sub hfSV hSlotSLt h) hIn5),
        hFrLSpec.1 _ (fun h => not_inSpan_of_spansDisjoint hDisjML (freeLegFootprint_sub hfLV hSlotLLt h) hIn5)]
  have hTailOut : memEqOutside sPost.mem sSet2.mem (MemStackOr (ForceCloseTailW mData fLData fSData slotL slotS)) := by
    intro x hx
    have hxSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
    have hxT : ¬ ForceCloseTailW mData fLData fSData slotL slotS x := fun h => hx (Or.inr h)
    rw [hLogMem,
        hFrSSpec.1 x (fun h => hxT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))),
        hFrLSpec.1 x (fun h => hxT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))),
        hBi.memOut x (by
          rintro (h | (h | h | h | h | h | h | ⟨_, h⟩ | (h | h) | (h | h)))
          · exact hxSt h
          · exact hxT (Or.inl h)
          · exact hxT (Or.inr (Or.inl h))
          · exact hxT (Or.inr (Or.inr (Or.inl h)))
          · exact hxT (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact hxT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact hxT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          · exact hxT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
          · exact hxT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
          · exact hxT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
          · exact hxT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
          · exact hxT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))),
        hAccPre x hxSt]
  have hPflLCapEq : (sPost.readU64 (fLData + PflOff.capital)).toNat + (sPost.readU64 (fLData + PflOff.totalLockedMm)).toNat =
      (sSet2.readU64 (fLData + PflOff.capital)).toNat + (sSet2.readU64 (fLData + PflOff.totalLockedMm)).toNat := by
    have hPostFL : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat → sPost.readU64 (fLData + off) = sFrL.readU64 (fLData + off) := fun off hfit =>
      readU64_eq_of_memEqRange (hfLV.off_noWrap hfit (by decide)).2.1 fun x hx => by
        rw [hLogMem, hFrSSpec.1 x (fun h => not_inSpan_of_spansDisjoint hDisjLS (freeLegFootprint_sub hfSV hSlotSLt h) (hfLV.inSpan_sub hfit hx))]
    rw [hPostFL PflOff.capital (by decide), hPostFL PflOff.totalLockedMm (by decide),
        hFrLSpec.2.2.1, hFrLSpec.2.2.2, hBi.capL',
        hfLV.memEqOutside_readU64 (R := fun _ => False) (by decide) hAccPre.to_memStackOr (fun _ _ h => h),
        hfLV.memEqOutside_readU64 (R := fun _ => False) (by decide) hAccPre.to_memStackOr (fun _ _ h => h)]
  have hPflSCapEq : (sPost.readU64 (fSData + PflOff.capital)).toNat + (sPost.readU64 (fSData + PflOff.totalLockedMm)).toNat =
      (sSet2.readU64 (fSData + PflOff.capital)).toNat + (sSet2.readU64 (fSData + PflOff.totalLockedMm)).toNat := by
    have hFrLEqBi : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat → sFrL.readU64 (fSData + off) = sBi.readU64 (fSData + off) := fun off hfit =>
      readU64_eq_of_memEqRange (hfSV.off_noWrap hfit (by decide)).2.1 fun x hx =>
        hFrLSpec.1 x (fun h => not_inSpan_of_spansDisjoint hDisjLS (hfSV.inSpan_sub hfit hx) (freeLegFootprint_sub hfLV hSlotLLt h))
    have hPostFS : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat → sPost.readU64 (fSData + off) = sFrS.readU64 (fSData + off) := fun off hfit =>
      readU64_eq_of_memEqRange (hfSV.off_noWrap hfit (by decide)).2.1 fun _ _ => by rw [hLogMem]
    rw [hPostFS PflOff.capital (by decide), hPostFS PflOff.totalLockedMm (by decide),
        hFrSSpec.2.2.1, hFrSSpec.2.2.2, hFrLEqBi PflOff.capital (by decide), hFrLEqBi PflOff.totalLockedMm (by decide), hBi.capS',
        hfSV.memEqOutside_readU64 (R := fun _ => False) (by decide) hAccPre.to_memStackOr (fun _ _ h => h),
        hfSV.memEqOutside_readU64 (R := fun _ => False) (by decide) hAccPre.to_memStackOr (fun _ _ h => h)]
  refine ⟨sBi.readU64 (mData + MktOff.oiLong), sBi.readU64 (mData + MktOff.oiShort),
    sBi.readU64 (mData + MktOff.rawBasisLong), sBi.readU64 (mData + MktOff.rawBasisShort),
    sBi.readU64 (mData + MktOff.adlLong), sBi.readU64 (mData + MktOff.adlShort),
    hTailOut, hRMktLPos, hBi.oiLLeR', hBi.oiSLeR', hBi.adlL', hBi.adlS',
    hPostBiM MktOff.oiLong (by decide), hPostBiM MktOff.oiShort (by decide),
    hPostBiM MktOff.rawBasisLong (by decide), hPostBiM MktOff.rawBasisShort (by decide),
    hPostBiM MktOff.adlLong (by decide), hPostBiM MktOff.adlShort (by decide),
    fun h0 => by
      rw [hPostBiDef, hBi.defMode', hR2EqM8] at h0
      split at h0
      · next hc => exact Or.inr ⟨hc.2.1, hc.2.2.1⟩
      · exact Or.inl h0,
    fun h0 => by
      rw [hPostBiDef, hBi.defMode', hR2EqM8, h0]; split <;> rfl,
    fun hL hS => ⟨by rw [hBi.oiL', hBi.rMktL', hR2EqM MktOff.oiLong (by decide), hR2EqM MktOff.rawBasisLong (by decide), hL, hEqL hL],
                  by rw [hBi.oiS', hBi.rMktS', hR2EqM MktOff.oiShort (by decide), hR2EqM MktOff.rawBasisShort (by decide), hS, hEqS hS]⟩,
    fun hBnd2 => by
      have hBndR2 : SvmAdlScaleBound mData sR2 := by
        unfold SvmAdlScaleBound
        rw [hR2EqM MktOff.oiLong (by decide), hR2EqM MktOff.oiShort (by decide),
            hR2EqM MktOff.rawBasisLong (by decide), hR2EqM MktOff.rawBasisShort (by decide),
            hR2EqM MktOff.adlLong (by decide), hR2EqM MktOff.adlShort (by decide)]
        exact hBnd2
      have hM := hBi.adlMono
        (by rw [hR2EqM MktOff.rawBasisLong (by decide), hR2EqM MktOff.oiLong (by decide)]; exact hRatioL)
        (by rw [hR2EqM MktOff.rawBasisShort (by decide), hR2EqM MktOff.oiShort (by decide)]; exact hRatioS)
        hBndR2
      rw [hR2EqM MktOff.adlLong (by decide), hR2EqM MktOff.adlShort (by decide)] at hM
      exact hM,
    hPflLCapEq, hPflSCapEq⟩

private theorem dex_frozen_lt96_120 {i : Nat} (h : DexBirthFrozenOff i) : i < 96 ∨ 120 ≤ i := by
  unfold DexBirthFrozenOff at h; omega

private theorem mkt_frozen_not_mut {i : Nat} (h : MktBirthFrozenOff i) :
    i ≠ 5 ∧ (i < 120 ∨ 128 ≤ i) ∧ (i < 176 ∨ 200 ≤ i) ∧ (i < 208 ∨ 256 ≤ i) ∧ (i < 288 ∨ 296 ≤ i) ∧ (i < 360 ∨ 368 ≤ i) := by
  unfold MktBirthFrozenOff at h; omega
private theorem off_u64_byte_ne5 {off k : Nat} (h : off + 8 ≤ 5 ∨ 6 ≤ off) (hk : k < 8) : off + k ≠ 5 := by omega

private theorem forceCloseTailW_disj_mkt_off
    {mData fLData fSData slotL slotS off x : UInt64}
    (hmV : MktPtrValid mData) (hfLV : PflPtrValid fLData) (hfSV : PflPtrValid fSData)
    (hSlotLLt : slotL.toNat < MAX_LEGS.toNat) (hSlotSLt : slotS.toNat < MAX_LEGS.toNat)
    (hDisjML : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hDisjMS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hfit : off.toNat + 8 ≤ MktOff.size.toNat)
    (h5 : off.toNat + 8 ≤ 5 ∨ 6 ≤ off.toNat)
    (h208 : off.toNat + 8 ≤ 208 ∨ 256 ≤ off.toNat)
    (h288 : off.toNat + 8 ≤ 288 ∨ 296 ≤ off.toNat)
    (hx : inSpan (mData + off) 8 x) :
    ¬ ForceCloseTailW mData fLData fSData slotL slotS x := by
  have hxM := hmV.inSpan_sub hfit hx
  have h8u : (8 : UInt64).toNat = 8 := rfl; have h1u : (1 : UInt64).toNat = 1 := rfl
  rintro (h | h | h | h | h | h | h | h | h | h | h | h)
  · exact spanValid_field_disj_nat hmV hfit (by decide) (by have : MktOff.oiLong.toNat = 208 := rfl; omega) hx h
  · exact spanValid_field_disj_nat hmV hfit (by decide) (by have : MktOff.oiShort.toNat = 216 := rfl; omega) hx h
  · exact spanValid_field_disj_nat hmV hfit (by decide) (by have : MktOff.rawBasisLong.toNat = 224 := rfl; omega) hx h
  · exact spanValid_field_disj_nat hmV hfit (by decide) (by have : MktOff.rawBasisShort.toNat = 232 := rfl; omega) hx h
  · exact spanValid_field_disj_nat hmV hfit (by decide) (by have : MktOff.adlLong.toNat = 240 := rfl; omega) hx h
  · exact spanValid_field_disj_nat hmV hfit (by decide) (by have : MktOff.adlShort.toNat = 248 := rfl; omega) hx h
  · exact spanValid_field_disj_nat hmV hfit (by decide) (by have : MktOff.activeLegs.toNat = 288 := rfl; omega) hx h
  · exact spanValid_field_disj_nat hmV hfit (by decide) (by have : MktOff.deficitMode.toNat = 5 := rfl; omega) hx h
  · exact not_inSpan_of_spansDisjoint hDisjML ((syncLegFootprint_sub_pflMut hfLV hSlotLLt h).subset_pfl hfLV) hxM
  · exact not_inSpan_of_spansDisjoint hDisjMS ((syncLegFootprint_sub_pflMut hfSV hSlotSLt h).subset_pfl hfSV) hxM
  · exact not_inSpan_of_spansDisjoint hDisjML (freeLegFootprint_sub hfLV hSlotLLt h) hxM
  · exact not_inSpan_of_spansDisjoint hDisjMS (freeLegFootprint_sub hfSV hSlotSLt h) hxM

/-- Byte-exclusion helpers for `ForceCloseW` on all 4 touched accounts (`dex`, `mkt`, `pflL`, `pflS`). -/
private theorem forceCloseW_disj
    {dData mData fLData fSData slotL slotS : Ptr}
    (hdV : DexPtrValid dData) (hmV : MktPtrValid mData) (hfLV : PflPtrValid fLData) (hfSV : PflPtrValid fSData)
    (hSlotLLt : slotL.toNat < MAX_LEGS.toNat) (hSlotSLt : slotS.toNat < MAX_LEGS.toNat)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjDL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDisjDS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hDisjML : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hDisjMS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hDisjLS : spansDisjoint fLData PflOff.size fSData PflOff.size) :
    (∀ i, i < DexOff.size.toNat → (i < 96 ∨ 120 ≤ i) →
      ¬ ForceCloseW dData mData fLData fSData slotL slotS (dData + UInt64.ofNat i)) ∧
    (∀ i, i < MktOff.size.toNat → i ≠ 5 → (i < 120 ∨ 128 ≤ i) → (i < 176 ∨ 200 ≤ i) →
      (i < 208 ∨ 256 ≤ i) → (i < 288 ∨ 296 ≤ i) → (i < 360 ∨ 368 ≤ i) →
      ¬ ForceCloseW dData mData fLData fSData slotL slotS (mData + UInt64.ofNat i)) ∧
    (∀ i, i < PflOff.size.toNat →
      (PflBirthFrozenOff i ∨ (PflOff.matcherCtx.toNat ≤ i ∧ i < PflOff.matcherCtx.toNat + 32)) →
      ¬ ForceCloseW dData mData fLData fSData slotL slotS (fLData + UInt64.ofNat i)) ∧
    (∀ i, i < PflOff.size.toNat →
      (PflBirthFrozenOff i ∨ (PflOff.matcherCtx.toNat ≤ i ∧ i < PflOff.matcherCtx.toNat + 32)) →
      ¬ ForceCloseW dData mData fLData fSData slotL slotS (fSData + UInt64.ofNat i)) ∧
    (∀ otherIdx, otherIdx < MAX_LEGS.toNat → otherIdx ≠ slotL.toNat →
      ∀ b, b < PflOff.legStride.toNat →
        ¬ ForceCloseW dData mData fLData fSData slotL slotS (fLData + UInt64.ofNat (legOffNat otherIdx + b))) ∧
    (∀ otherIdx, otherIdx < MAX_LEGS.toNat → otherIdx ≠ slotS.toNat →
      ∀ b, b < PflOff.legStride.toNat →
        ¬ ForceCloseW dData mData fLData fSData slotL slotS (fSData + UInt64.ofNat (legOffNat otherIdx + b))) := by
  have ⟨hSRLD, hSRLM, hSRLF, hSRLO⟩ := settleRefreshFootprint_disj_all hdV hmV hfLV hSlotLLt hDisjDM hDisjDL hDisjML
  have ⟨hSRSD, hSRSM, hSRSF, hSRSO⟩ := settleRefreshFootprint_disj_all hdV hmV hfSV hSlotSLt hDisjDM hDisjDS hDisjMS
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi h96 hW
    rcases hW with hSL | hSS | hFL | hFS | h | h | h | h | h | h | h
    · exact hSRLD i hi h96 hSL
    · exact hSRSD i hi h96 hSS
    · exact byte_not_inSpan_other hdV hi hDisjDL.symm (freeLegFootprint_sub hfLV hSlotLLt hFL)
    · exact byte_not_inSpan_other hdV hi hDisjDS.symm (freeLegFootprint_sub hfSV hSlotSLt hFS)
    all_goals exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h)
  · intro i hi h5 h120 h176 h208 h288 h360 hW
    rcases hW with hSL | hSS | hFL | hFS | ha | hb | hc | hd | he | hf | hg
    · exact hSRLM i hi h5 h120 h176 h360 hSL
    · exact hSRSM i hi h5 h120 h176 h360 hSS
    · exact byte_not_inSpan_other hmV hi hDisjML.symm (freeLegFootprint_sub hfLV hSlotLLt hFL)
    · exact byte_not_inSpan_other hmV hi hDisjMS.symm (freeLegFootprint_sub hfSV hSlotSLt hFS)
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.oiLong.toNat = 208 := rfl; omega) ha
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.oiShort.toNat = 216 := rfl; omega) hb
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.rawBasisLong.toNat = 224 := rfl; omega) hc
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.rawBasisShort.toNat = 232 := rfl; omega) hd
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.adlLong.toNat = 240 := rfl; omega) he
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.adlShort.toNat = 248 := rfl; omega) hf
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.activeLegs.toNat = 288 := rfl; omega) hg
  · intro i hi hF hW
    rcases hW with hSL | hSS | hFL | hFS | h | h | h | h | h | h | h
    · exact hSRLF i hi hF hSL
    · rcases settleRefreshFootprint_sub hdV hmV hfSV hSlotSLt hSS with hD | hM | hP
      · exact byte_not_inSpan_other hfLV hi hDisjDL hD
      · exact byte_not_inSpan_other hfLV hi hDisjML hM
      · exact byte_not_inSpan_other hfLV hi hDisjLS.symm hP
    · exact freeLegFootprint_disj_pfl_hdr hfLV hSlotLLt hi
        (by have : PflOff.legCount.toNat = 4 := rfl; have : PflOff.matcherCtx.toNat = 112 := rfl
            rcases hF with h1' | h2'; unfold PflBirthFrozenOff at h1'; omega; omega)
        (by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.matcherCtx.toNat = 112 := rfl
            rcases hF with h1' | h2'; unfold PflBirthFrozenOff at h1'; omega; omega) hFL
    · exact byte_not_inSpan_other hfLV hi hDisjLS.symm (freeLegFootprint_sub hfSV hSlotSLt hFS)
    all_goals exact byte_not_inSpan_other hfLV hi hDisjML (hmV.inSpan_sub (by decide) h)
  · intro i hi hF hW
    rcases hW with hSL | hSS | hFL | hFS | h | h | h | h | h | h | h
    · rcases settleRefreshFootprint_sub hdV hmV hfLV hSlotLLt hSL with hD | hM | hP
      · exact byte_not_inSpan_other hfSV hi hDisjDS hD
      · exact byte_not_inSpan_other hfSV hi hDisjMS hM
      · exact byte_not_inSpan_other hfSV hi hDisjLS hP
    · exact hSRSF i hi hF hSS
    · exact byte_not_inSpan_other hfSV hi hDisjLS (freeLegFootprint_sub hfLV hSlotLLt hFL)
    · exact freeLegFootprint_disj_pfl_hdr hfSV hSlotSLt hi
        (by have : PflOff.legCount.toNat = 4 := rfl; have : PflOff.matcherCtx.toNat = 112 := rfl
            rcases hF with h1' | h2'; unfold PflBirthFrozenOff at h1'; omega; omega)
        (by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.matcherCtx.toNat = 112 := rfl
            rcases hF with h1' | h2'; unfold PflBirthFrozenOff at h1'; omega; omega) hFS
    all_goals exact byte_not_inSpan_other hfSV hi hDisjMS (hmV.inSpan_sub (by decide) h)
  · intro otherIdx hLt hNe b hb hW
    have hOffFit : legOffNat otherIdx + b < PflOff.size.toNat := by
      unfold legOffNat; have hHdr : PflOff.headerSize.toNat = 144 := rfl; have hStr : PflOff.legStride.toNat = 104 := rfl
      have hSz : PflOff.size.toNat = 976 := rfl; have hMax : MAX_LEGS.toNat = 8 := rfl
      rw [hHdr, hStr, hSz]; rw [hMax] at hLt; rw [hStr] at hb
      have : otherIdx * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega); omega
    rcases hW with hSL | hSS | hFL | hFS | h | h | h | h | h | h | h
    · exact hSRLO otherIdx hLt hNe b hb hSL
    · rcases settleRefreshFootprint_sub hdV hmV hfSV hSlotSLt hSS with hD | hM | hP
      · exact byte_not_inSpan_other hfLV hOffFit hDisjDL hD
      · exact byte_not_inSpan_other hfLV hOffFit hDisjML hM
      · exact byte_not_inSpan_other hfLV hOffFit hDisjLS.symm hP
    · exact (leg_other_disj_sync_free hfLV hSlotLLt hLt hNe hb).2 hFL
    · exact byte_not_inSpan_other hfLV hOffFit hDisjLS.symm (freeLegFootprint_sub hfSV hSlotSLt hFS)
    all_goals exact byte_not_inSpan_other hfLV hOffFit hDisjML (hmV.inSpan_sub (by decide) h)
  · intro otherIdx hLt hNe b hb hW
    have hOffFit : legOffNat otherIdx + b < PflOff.size.toNat := by
      unfold legOffNat; have hHdr : PflOff.headerSize.toNat = 144 := rfl; have hStr : PflOff.legStride.toNat = 104 := rfl
      have hSz : PflOff.size.toNat = 976 := rfl; have hMax : MAX_LEGS.toNat = 8 := rfl
      rw [hHdr, hStr, hSz]; rw [hMax] at hLt; rw [hStr] at hb
      have : otherIdx * 104 ≤ 7 * 104 := Nat.mul_le_mul_right 104 (by omega); omega
    rcases hW with hSL | hSS | hFL | hFS | h | h | h | h | h | h | h
    · rcases settleRefreshFootprint_sub hdV hmV hfLV hSlotLLt hSL with hD | hM | hP
      · exact byte_not_inSpan_other hfSV hOffFit hDisjDS hD
      · exact byte_not_inSpan_other hfSV hOffFit hDisjMS hM
      · exact byte_not_inSpan_other hfSV hOffFit hDisjLS hP
    · exact hSRSO otherIdx hLt hNe b hb hSS
    · exact byte_not_inSpan_other hfSV hOffFit hDisjLS (freeLegFootprint_sub hfLV hSlotLLt hFL)
    · exact (leg_other_disj_sync_free hfSV hSlotSLt hLt hNe hb).2 hFS
    all_goals exact byte_not_inSpan_other hfSV hOffFit hDisjMS (hmV.inSpan_sub (by decide) h)

theorem op15_forceClosePair_summary
    (df : DeploymentFacts) {vaultBump : UInt8}
    (_tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (_hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleForceClosePair ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers,
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 →
        ∃ r ∈ sum.settleRecords, r.mktKey = m ∧ 0 < r.shortfall) ∧
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := hB.valid_input df.percProgId
  unfold Program.handleForceClosePair at hCall
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨⟨dex, mkt, pflL, pflS, ixSl, progId⟩, s0, hParse, hR0⟩
  rcases hv.parseStrict4_ok hParse with ⟨rfl, h4, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3⟩
  have hLenM : 4 ≤ metas.length := by rw [← txAccSpecs_length c metas signers]; exact h4
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h2 : 2 < metas.length := by omega
  have h3 : 3 < metas.length := by omega
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hR0 with ⟨_, hW0, hR1⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hR1 with ⟨_, hW1, hR2⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hR2 with ⟨_, hW2, hR3⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hR3 with ⟨_, hW3, hR4⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hR4 with ⟨_, hNeLSraw, hR5⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hR5 with ⟨_, hDchk, hR6⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hR6 with ⟨_, hMchk, hR7⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hR7 with ⟨_, hPLchk, hR8⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hR8 with ⟨_, hPSchk, hR9⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hR9 with ⟨_, hMDexEqRaw, hR10⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hR10 with ⟨_, hPLDexEqRaw, hR11⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hR11 with ⟨_, hPSDexEqRaw, hR12⟩
  have hDWrit : metaIsWritable metas (metas[0]'h0).key = true :=
    (serializeTx_isWritable_iff c metas signers ix df.percProgId hB h0 hnd0).mp ((prog_requireWritable_ok_iff _ sPre sPre).mp hW0).1
  have hMWrit : metaIsWritable metas (metas[1]'h1).key = true :=
    (serializeTx_isWritable_iff c metas signers ix df.percProgId hB h1 hnd1).mp ((prog_requireWritable_ok_iff _ sPre sPre).mp hW1).1
  have hPLWrit : metaIsWritable metas (metas[2]'h2).key = true :=
    (serializeTx_isWritable_iff c metas signers ix df.percProgId hB h2 hnd2).mp ((prog_requireWritable_ok_iff _ sPre sPre).mp hW2).1
  have hPSWrit : metaIsWritable metas (metas[3]'h3).key = true :=
    (serializeTx_isWritable_iff c metas signers ix df.percProgId hB h3 hnd3).mp ((prog_requireWritable_ok_iff _ sPre sPre).mp hW3).1
  obtain ⟨dAcct1, hD1, hLiveD1, (hdV : DexPtrValid _), _, _, _⟩ := requireDexAcct_ok rfl hB h0 hnd0 hDchk
  obtain ⟨mAcct1, hM1, hLiveM1, _, (hmV : MktPtrValid _), _, _, hMKeyEq⟩ := requireMktAcct_ok rfl hB h0 h1 hnd0 hnd1 hMchk hMDexEqRaw
  obtain ⟨pLAcct1, hPL1, hLivePL1, _, (hfLV : PflPtrValid _), _, _, hPLKeyEq⟩ := requirePflAcct_ok rfl hB h0 h2 hnd0 hnd2 hPLchk hPLDexEqRaw
  obtain ⟨pSAcct1, hPS1, hLivePS1, _, (hfSV : PflPtrValid _), _, _, hPSKeyEq⟩ := requirePflAcct_ok rfl hB h0 h3 hnd0 hnd3 hPSchk hPSDexEqRaw
  have hDSz1 : dAcct1.data.size = DexOff.size.toNat := hLiveD1.2.1
  have hMSz1 : mAcct1.data.size = MktOff.size.toNat := hLiveM1.2.1
  have hPLSz1 : pLAcct1.data.size = PflOff.size.toNat := hLivePL1.2.1
  have hPSSz1 : pSAcct1.data.size = PflOff.size.toNat := hLivePS1.2.1
  let dPtr := accPtr ACC_MEM_LO specs 0
  let mPtr := accPtr ACC_MEM_LO specs 1
  let fLPtr := accPtr ACC_MEM_LO specs 2
  let fSPtr := accPtr ACC_MEM_LO specs 3
  let dData := AccountView.dataPtr dPtr
  let mData := AccountView.dataPtr mPtr
  let fLData := AccountView.dataPtr fLPtr
  let fSData := AccountView.dataPtr fSPtr
  let dKey := (metas[0]'h0).key
  let mKey := (metas[1]'h1).key
  let pLKey := (metas[2]'h2).key
  let pSKey := (metas[3]'h3).key
  have hPLNePS : pLKey ≠ pSKey := by
    have hNe := ((prog_requireKeyNe_ok_iff _ _ _ sPre sPre).mp hNeLSraw).1
    intro hEq; apply hNe; change accKey sPre fLPtr = accKey sPre fSPtr; rw [hPLKeyEq, hPSKeyEq]; exact hEq
  have hOrD : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hD1, hDSz1]
  have hOrM : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hM1, hMSz1]
  have hOrPL : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hPL1, hPLSz1]
  have hOrPS : (c.acctOrEmpty (metas[3]'h3).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hPS1, hPSSz1]
  have hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size := slots_data_disjoint (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 hOrD hOrM
  have hDisjDL : spansDisjoint dData DexOff.size fLData PflOff.size := slots_data_disjoint (progId := df.percProgId) hB h0 h2 (by omega) hnd0 hnd2 hOrD hOrPL
  have hDisjDS : spansDisjoint dData DexOff.size fSData PflOff.size := slots_data_disjoint (progId := df.percProgId) hB h0 h3 (by omega) hnd0 hnd3 hOrD hOrPS
  have hDisjML : spansDisjoint mData MktOff.size fLData PflOff.size := slots_data_disjoint (progId := df.percProgId) hB h1 h2 (by omega) hnd1 hnd2 hOrM hOrPL
  have hDisjMS : spansDisjoint mData MktOff.size fSData PflOff.size := slots_data_disjoint (progId := df.percProgId) hB h1 h3 (by omega) hnd1 hnd3 hOrM hOrPS
  have hDisjLS : spansDisjoint fLData PflOff.size fSData PflOff.size := slots_data_disjoint (progId := df.percProgId) hB h2 h3 (by omega) hnd2 hnd3 hOrPL hOrPS
  -- WindDown status, `getClockSlot`, `curSlot >= windDownSlot + exitWindow`, `findLegLoop` × 2
  have hR13 := bind_loadU8_ok hR12
  rcases bind_require_ok hR13 with ⟨hStWdB, hR14⟩
  have hM1Status : acctMktStatus mAcct1 = STATUS_WINDDOWN := by
    have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.status.toNat)
      (by unfold Chain.acctOrEmpty; rw [hM1, hMSz1]; decide)
    have hOr : c.acctOrEmpty (metas[1]'h1).key = mAcct1 := by unfold Chain.acctOrEmpty; rw [hM1]
    rw [hOr] at hR; unfold acctMktStatus; rw [← hR]; exact beq_iff_eq.mp hStWdB
  have hSpPre : StackRoom sPre 1024 := stackRoom_serializeTx c metas signers ix df.percProgId (by decide)
  rw [bind_ok_iff] at hR14; rcases hR14 with ⟨curSlot, sClk, hClk, hR15⟩
  rcases getClockSlot_step curSlot sPre sClk (hSpPre.mono (by omega)) hClk with ⟨hCurSlotEq, hClkAcc, hStepClk⟩
  have hSpClk : StackRoom sClk 512 := hStepClk.room_after (hSpPre.mono (by omega))
  have hClkOutM : memEqOutside sClk.mem sPre.mem (MemStackOr (fun _ => False)) := hClkAcc.to_memStackOr
  have hClkOut : ∀ x, ¬ x.toNat < STACK_MEM_HI.toNat → sClk.mem x = sPre.mem x := fun x hx =>
    hClkAcc x (by have := stack_le_accLo; omega)
  have hClkD : ∀ off : UInt64, off.toNat + 8 ≤ DexOff.size.toNat →
      sClk.readU64 (dData + off) = byteArrayReadU64 dAcct1.data off.toNat := fun off hfit => by
    rw [hdV.memEqOutside_readU64 hfit hClkOutM (fun _ _ h => h)]
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 (off := off.toNat) (by unfold Chain.acctOrEmpty; rw [hD1, hDSz1]; exact hfit)
    have hOr : c.acctOrEmpty (metas[0]'h0).key = dAcct1 := by unfold Chain.acctOrEmpty; rw [hD1]
    rw [hOr] at hR; simpa [UInt64.ofNat_toNat] using hR
  have hClkM : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      sClk.readU64 (mData + off) = byteArrayReadU64 mAcct1.data off.toNat := fun off hfit => by
    rw [hmV.memEqOutside_readU64 hfit hClkOutM (fun _ _ h => h)]
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 (off := off.toNat) (by unfold Chain.acctOrEmpty; rw [hM1, hMSz1]; exact hfit)
    have hOr : c.acctOrEmpty (metas[1]'h1).key = mAcct1 := by unfold Chain.acctOrEmpty; rw [hM1]
    rw [hOr] at hR; simpa [UInt64.ofNat_toNat] using hR
  have hClkFL : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
      sClk.readU64 (fLData + off) = byteArrayReadU64 pLAcct1.data off.toNat := fun off hfit => by
    rw [hfLV.memEqOutside_readU64 hfit hClkOutM (fun _ _ h => h)]
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h2 hnd2 (off := off.toNat) (by unfold Chain.acctOrEmpty; rw [hPL1, hPLSz1]; exact hfit)
    have hOr : c.acctOrEmpty (metas[2]'h2).key = pLAcct1 := by unfold Chain.acctOrEmpty; rw [hPL1]
    rw [hOr] at hR; simpa [UInt64.ofNat_toNat] using hR
  have hClkFS : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
      sClk.readU64 (fSData + off) = byteArrayReadU64 pSAcct1.data off.toNat := fun off hfit => by
    rw [hfSV.memEqOutside_readU64 hfit hClkOutM (fun _ _ h => h)]
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h3 hnd3 (off := off.toNat) (by unfold Chain.acctOrEmpty; rw [hPS1, hPSSz1]; exact hfit)
    have hOr : c.acctOrEmpty (metas[3]'h3).key = pSAcct1 := by unfold Chain.acctOrEmpty; rw [hPS1]
    rw [hOr] at hR; simpa [UInt64.ofNat_toNat] using hR
  have hR16 := bind_loadU64_ok hR15
  have hR17 := bind_loadU64_ok hR16
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hR17 with ⟨unlockSlot, hUnlock, hR18⟩
  rcases (checkedAdd64_ok_iff _ _ _ _ _).mp hUnlock with ⟨_, _, hUnlockNat, _⟩
  rcases bind_require_ok hR18 with ⟨hSlotGeB, hR19⟩
  have hWindDownLe : (acctMktWindDownSlot mAcct1).toNat + (acctMktExitWindow mAcct1).toNat ≤ c.slot.toNat := by
    have hGe : unlockSlot.toNat ≤ curSlot.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hSlotGeB)
    have hSPreSlot : sPre.slot = c.slot := rfl
    rw [hCurSlotEq, hSPreSlot] at hGe
    unfold acctMktWindDownSlot acctMktExitWindow
    rw [← hClkM MktOff.windDownSlot (by decide), ← hClkM MktOff.exitWindow (by decide)]
    dsimp only [mData, mPtr, specs]; omega
  have hR20 := bind_loadU64_ok hR19
  rw [bind_ok_iff] at hR20; rcases hR20 with ⟨slotL, sFL, hFindL, hR21⟩
  have hsFL : sFL = sClk := findLegLoop_pure fLData _ 0 sClk slotL sFL hFindL
  rw [hsFL] at hFindL hR21
  rw [bind_ok_iff] at hR21; rcases hR21 with ⟨slotS, sFS, hFindS, hR22⟩
  have hsFS : sFS = sClk := findLegLoop_pure fSData _ 0 sClk slotS sFS hFindS
  rw [hsFS] at hFindS hR22
  rcases bind_require_ok hR22 with ⟨hSlotsLtB, hR23⟩
  have hSlotLLt : slotL.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp hSlotsLtB).1)
  have hSlotSLt : slotS.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp hSlotsLtB).2)
  have hLegLActClk : sClk.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0 :=
    (findLegLoop_found_active fLData _ 0 hFindL hSlotLLt).2.1
  have hLegSActClk : sClk.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 :=
    (findLegLoop_found_active fSData _ 0 hFindS hSlotSLt).2.1
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hR23 with ⟨_, hLegLMktRaw, hR24⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hR24 with ⟨_, hLegSMktRaw, hR25⟩
  have hLpLV := legPtrAt_spanValid hfLV hSlotLLt
  have hLpSV := legPtrAt_spanValid hfSV hSlotSLt
  have hMKeyClk : readPubkey sClk (AccountView.keyPtr mPtr) = mKey := by
    have hIm := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
    have hP8 : (mPtr + 8).toNat = mPtr.toNat + 8 := u64_add_toNat_noWrap (by
      have : (8 : UInt64).toNat = 8 := rfl; have := hIm.2.1; dsimp only [mPtr, specs]; omega)
    have hLm2 : readPubkey sClk (AccountView.keyPtr mPtr) = readPubkey sPre (AccountView.keyPtr mPtr) :=
      readPubkey_eq_of_memEqRange (by unfold AccountView.keyPtr; rw [hP8]; have := hIm.2.1; dsimp only [mPtr, specs]; omega) fun x hx =>
        hClkAcc x (by unfold AccountView.keyPtr inSpan at hx; rw [hP8] at hx; have := hIm.1; have := stack_le_accLo; dsimp only [mPtr, specs] at hx ⊢; omega)
    exact hLm2.trans hMKeyEq
  have hLegLMktClk : readPubkey sClk (AccountView.keyPtr mPtr) = readPubkey sClk (Program.legPtrAt fLData slotL + LegOff.market) :=
    ((prog_requireKeyEq_ok_iff _ _ _ sClk sClk).mp hLegLMktRaw).1
  have hLegSMktClk : readPubkey sClk (AccountView.keyPtr mPtr) = readPubkey sClk (Program.legPtrAt fSData slotS + LegOff.market) :=
    ((prog_requireKeyEq_ok_iff _ _ _ sClk sClk).mp hLegSMktRaw).1
  obtain ⟨hLegLAct1, hLegLMkt1⟩ := slot_leg_active_and_market (mKey := mKey) hB h2 hnd2 hPL1 hPLSz1 hfLV hSlotLLt
    (by rw [← hLpLV.memEqOutside_readU8 (off := LegOff.active) (R := fun _ => False) (by decide) hClkOutM (fun h => h)]; exact hLegLActClk)
    (by rw [← hLpLV.memEqOutside_readPubkey (off := LegOff.market) (R := fun _ => False) (by decide) hClkOutM (fun _ _ h => h),
            ← hLegLMktClk]; exact hMKeyClk)
  obtain ⟨hLegSAct1, hLegSMkt1⟩ := slot_leg_active_and_market (mKey := mKey) hB h3 hnd3 hPS1 hPSSz1 hfSV hSlotSLt
    (by rw [← hLpSV.memEqOutside_readU8 (off := LegOff.active) (R := fun _ => False) (by decide) hClkOutM (fun h => h)]; exact hLegSActClk)
    (by rw [← hLpSV.memEqOutside_readPubkey (off := LegOff.market) (R := fun _ => False) (by decide) hClkOutM (fun _ _ h => h),
            ← hLegSMktClk]; exact hMKeyClk)
  have hR26 := bind_loadU8_ok hR25
  have hR27 := bind_loadU8_ok hR26
  rcases bind_require_ok hR27 with ⟨_, hR28⟩
  -- Two sequential `settleAndRefreshLeg` calls (`allowBankrupt = true`)
  rw [bind_ok_iff] at hR28; rcases hR28 with ⟨sfL, sSet1, hSetL, hR29⟩
  have hSetLSpec := kernel_settleAndRefreshLeg_spec dData mData fLData slotL curSlot sfL false true
    sClk sSet1 hdV hmV hfLV hSlotLLt hDisjDM hDisjDL hDisjML (hSpClk.mono (by omega)) hSetL
  have hExtraL := settleAndRefreshLeg_extra_bounds dData mData fLData slotL curSlot sfL false true
    sClk sSet1 hdV hmV hfLV hSlotLLt hDisjDM hDisjDL hDisjML (hSpClk.mono (by omega)) hSetL
  have hSpSet1 : StackRoom sSet1 400 := hSetLSpec.2.1.room_after (hSpClk.mono (by omega))
  rw [bind_ok_iff] at hR29; rcases hR29 with ⟨sfS, sSet2, hSetS, hR30⟩
  have hSetSSpec := kernel_settleAndRefreshLeg_spec dData mData fSData slotS curSlot sfS false true
    sSet1 sSet2 hdV hmV hfSV hSlotSLt hDisjDM hDisjDS hDisjMS (hSpSet1.mono (by omega)) hSetS
  have hExtraS := settleAndRefreshLeg_extra_bounds dData mData fSData slotS curSlot sfS false true
    sSet1 sSet2 hdV hmV hfSV hSlotSLt hDisjDM hDisjDS hDisjMS (hSpSet1.mono (by omega)) hSetS
  have hSpSet2 : StackRoom sSet2 320 := hSetSSpec.2.1.room_after (hSpSet1.mono (by omega))
  -- `sSet1` does not touch `fSData`; `sSet2` does not touch `fLData`; neither touches `m.{oiL, oiS, rL, rS, adlL, adlS}`!
  have hSet1_noFS : ∀ x, inSpan fSData PflOff.size x → sSet1.mem x = sClk.mem x := fun x hx =>
    hSetLSpec.1 x (by rintro (hSt | hS)
                      · have := hfSV.1; unfold inSpan at hx; dsimp only [fSData, fSPtr, specs] at hx; omega
                      · rcases settleRefreshFootprint_sub hdV hmV hfLV hSlotLLt hS with hD | hM | hP
                        · exact not_inSpan_of_spansDisjoint hDisjDS hx hD
                        · exact not_inSpan_of_spansDisjoint hDisjMS hx hM
                        · exact not_inSpan_of_spansDisjoint hDisjLS hx hP)
  have hSet2_noFL : ∀ x, inSpan fLData PflOff.size x → sSet2.mem x = sSet1.mem x := fun x hx =>
    hSetSSpec.1 x (by rintro (hSt | hS)
                      · have := hfLV.1; unfold inSpan at hx; dsimp only [fLData, fLPtr, specs] at hx; omega
                      · rcases settleRefreshFootprint_sub hdV hmV hfSV hSlotSLt hS with hD | hM | hP
                        · exact not_inSpan_of_spansDisjoint hDisjDL hx hD
                        · exact not_inSpan_of_spansDisjoint hDisjML hx hM
                        · exact not_inSpan_of_spansDisjoint hDisjLS hP hx)
  have hSetM_unt : ∀ (sA sB : SvmState) (fD sl : Ptr),
      PflPtrValid fD → sl.toNat < 8 → spansDisjoint mData MktOff.size fD PflOff.size →
      memEqOutside sB.mem sA.mem (MemStackOr (SettleRefreshFootprint dData mData fD sl)) →
      ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat → 208 ≤ off.toNat → off.toNat + 8 ≤ 272 →
      sB.readU64 (mData + off) = sA.readU64 (mData + off) := fun _ _ _ _ hfD hsl hDisjMD hOut off hfit h208 h272 =>
    readU64_eq_of_memEqRange (hmV.off_noWrap hfit (by decide)).2.1 fun _ hx =>
      settleRefresh_mkt_mem_eq hdV hmV hfD hsl hDisjDM hDisjMD hOut hfit (by decide)
        (fun _ h1 h2 => by have : (8 : UInt64).toNat = 8 := rfl; omega) hx
  have hSet2M_oi : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat → 208 ≤ off.toNat → off.toNat + 8 ≤ 272 →
      sSet2.readU64 (mData + off) = byteArrayReadU64 mAcct1.data off.toNat := fun off hfit h208 h272 => by
    rw [hSetM_unt sSet1 sSet2 fSData slotS hfSV hSlotSLt hDisjMS hSetSSpec.1 off hfit h208 h272,
        hSetM_unt sClk sSet1 fLData slotL hfLV hSlotLLt hDisjML hSetLSpec.1 off hfit h208 h272,
        hClkM off hfit]
  -- Delegate the entire post-settlement tail (`sSet2 → sPost`) to `forceClosePair_tail_spec`
  let lpL := Program.legPtrAt fLData slotL
  let lpS := Program.legPtrAt fSData slotS
  rcases forceClosePair_tail_spec mData fLData fSData slotL slotS curSlot
      (sClk.readU64 (mData + MktOff.marketId)) sSet2 sPost
      hmV hfLV hfSV hSlotLLt hSlotSLt hDisjML hDisjMS hDisjLS hSpSet2 hR30 with
    ⟨oiL', oiS', rMktL', rMktS', adlL', adlS',
     hTailOut, hRMktLPosSet2, hOiL'Le, hOiS'Le, hAdlLNat, hAdlSNat,
     hPostOiL_s, hPostOiS_s, hPostRL_s, hPostRS_s, hPostAL_s, hPostAS_s,
     hDefClear, hDef0PresTail, hDef0Eq, hAdlMonoTail, hPflLCap_s, hPflSCap_s⟩
  -- Combined full footprint `MemStackOr (ForceCloseW ...)`
  have hMem : memEqOutside sPost.mem sPre.mem (MemStackOr (ForceCloseW dData mData fLData fSData slotL slotS)) := by
    intro x hx
    have hxSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
    have hxW : ¬ ForceCloseW dData mData fLData fSData slotL slotS x := fun h => hx (Or.inr h)
    rw [hTailOut x (by
          rintro (h | (h | h | h | h | h | h | h | h | h | h | h | h))
          · exact hxSt h
          · exact hxW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact hxW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          · exact hxW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
          · exact hxW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
          · exact hxW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
          · exact hxW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
          · exact hxW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))
          · exact hxW (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
          · exact hxW (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))
          · exact hxW (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))
          · exact hxW (Or.inr (Or.inr (Or.inl h)))
          · exact hxW (Or.inr (Or.inr (Or.inr (Or.inl h))))),
        hSetSSpec.1 x (by rintro (h | h); exact hxSt h; exact hxW (Or.inr (Or.inl h))),
        hSetLSpec.1 x (by rintro (h | h); exact hxSt h; exact hxW (Or.inl h)),
        hClkOut x hxSt]
  -- Embed ForceCloseW into data spans & slots 0, 1, 2, 3
  let WKey : Pubkey → Prop := fun k => k = dKey ∨ k = mKey ∨ k = pLKey ∨ k = pSKey
  have ⟨hWSub, hNoHdr⟩ := wSub_and_noHdr_of_subData (progId := df.percProgId) (W := ForceCloseW dData mData fLData fSData slotL slotS) (WrittenKey := WKey) hB fun _ hW => by
    rcases hW with hSL | hSS | hFL | hFS | h | h | h | h | h | h | h
    · rcases settleRefreshFootprint_sub hdV hmV hfLV hSlotLLt hSL with hD | hM | hP
      · exact ⟨0, h0, DexOff.size, hnd0, Or.inl rfl, hOrD, hD⟩
      · exact ⟨1, h1, MktOff.size, hnd1, Or.inr (Or.inl rfl), hOrM, hM⟩
      · exact ⟨2, h2, PflOff.size, hnd2, Or.inr (Or.inr (Or.inl rfl)), hOrPL, hP⟩
    · rcases settleRefreshFootprint_sub hdV hmV hfSV hSlotSLt hSS with hD | hM | hP
      · exact ⟨0, h0, DexOff.size, hnd0, Or.inl rfl, hOrD, hD⟩
      · exact ⟨1, h1, MktOff.size, hnd1, Or.inr (Or.inl rfl), hOrM, hM⟩
      · exact ⟨3, h3, PflOff.size, hnd3, Or.inr (Or.inr (Or.inr rfl)), hOrPS, hP⟩
    · exact ⟨2, h2, PflOff.size, hnd2, Or.inr (Or.inr (Or.inl rfl)), hOrPL, freeLegFootprint_sub hfLV hSlotLLt hFL⟩
    · exact ⟨3, h3, PflOff.size, hnd3, Or.inr (Or.inr (Or.inr rfl)), hOrPS, freeLegFootprint_sub hfSV hSlotSLt hFS⟩
    all_goals exact ⟨1, h1, MktOff.size, hnd1, Or.inr (Or.inl rfl), hOrM, hmV.inSpan_sub (by decide) h⟩
  rcases commitTx_dirty_frame (WrittenKey := WKey) hB hMem hWSub with ⟨hUnt, hExist, hNoNew⟩
  rcases commitTx_written_slot_read hB hD1 h0 rfl hnd0 hDWrit hMem (hNoHdr 0 h0 hnd0) with
    ⟨dAcct2, hD2, hDOwn2, hDSz2, _, hDByte2, _, hDU64_2, _⟩
  rcases commitTx_written_slot_read hB hM1 h1 rfl hnd1 hMWrit hMem (hNoHdr 1 h1 hnd1) with
    ⟨mAcct2, hM2, hMOwn2, hMSz2, _, hMByte2, _, hMU64_2, _⟩
  rcases commitTx_written_slot_read hB hPL1 h2 rfl hnd2 hPLWrit hMem (hNoHdr 2 h2 hnd2) with
    ⟨pLAcct2, hPL2, hPLOwn2, hPLSz2, _, hPLByte2, _, hPLU64_2, _⟩
  rcases commitTx_written_slot_read hB hPS1 h3 rfl hnd3 hPSWrit hMem (hNoHdr 3 h3 hnd3) with
    ⟨pSAcct2, hPS2, hPSOwn2, hPSSz2, _, hPSByte2, _, hPSU64_2, _⟩
  -- Byte exclusion helpers for DEX, Market, PflL, PflS (from `forceCloseW_disj`)
  obtain ⟨hNotWD, hNotWM, hNotWFL, hNotWFS, hNotOtherL, hNotOtherS⟩ :=
    forceCloseW_disj hdV hmV hfLV hfSV hSlotLLt hSlotSLt hDisjDM hDisjDL hDisjDS hDisjML hDisjMS hDisjLS
  -- Frozen bytes & liveness
  have ⟨hDFrozen, hLiveD2⟩ := commit_dex_frozen_live hB h0 hnd0 hD1 hLiveD1 hDOwn2 hDSz2 hDByte2 hMem
    fun i hi hF => hNotWD i hi (dex_frozen_lt96_120 hF)
  have ⟨hMFrozen, hLiveM2⟩ := commit_mkt_frozen_live hB h1 hnd1 hM1 hLiveM1 hMOwn2 hMSz2 hMByte2 hMem
    fun i hi hF =>
      have hmF := mkt_frozen_not_mut hF
      hNotWM i hi hmF.1 hmF.2.1 hmF.2.2.1 hmF.2.2.2.1 hmF.2.2.2.2.1 hmF.2.2.2.2.2
  have ⟨hLivePL2, hPLDex2, hPLOwn2Pk, hPLMatch2⟩ := commit_pfl_live_and_fields hB h2 hnd2 hPL1 hLivePL1 hPLOwn2 hPLSz2 hPLByte2 hMem
    fun i hi hF => hNotWFL i hi hF
  have ⟨hLivePS2, hPSDex2, hPSOwn2Pk, hPSMatch2⟩ := commit_pfl_live_and_fields hB h3 hnd3 hPS1 hLivePS1 hPSOwn2 hPSSz2 hPSByte2 hMem
    fun i hi hF => hNotWFS i hi hF
  have hOtherLegsL : otherLegsBytesEq pLAcct1 pLAcct2 slotL.toNat :=
    otherLegsBytesEq_of_mem_agree hB hPL1 hPLSz2 h2 rfl hnd2 hPLByte2 hMem fun otherIdx hLt hNe b hb =>
      hNotOtherL otherIdx hLt hNe b hb
  have hOtherLegsS : otherLegsBytesEq pSAcct1 pSAcct2 slotS.toNat :=
    otherLegsBytesEq_of_mem_agree hB hPS1 hPSSz2 h3 rfl hnd3 hPSByte2 hMem fun otherIdx hLt hNe b hb =>
      hNotOtherS otherIdx hLt hNe b hb
  -- Readbacks for DEX, Market (`totalPosPnl`, `realizedPool`, `oiL/S`, `rL/S`, `adlL/S`, `deficitMode`), and PflL/PflS capitals
  have hMFieldEq : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      (off.toNat + 8 ≤ 5 ∨ 6 ≤ off.toNat) → (off.toNat + 8 ≤ 120 ∨ 128 ≤ off.toNat) →
      (off.toNat + 8 ≤ 176 ∨ 200 ≤ off.toNat) → (off.toNat + 8 ≤ 208 ∨ 256 ≤ off.toNat) →
      (off.toNat + 8 ≤ 288 ∨ 296 ≤ off.toNat) → (off.toNat + 8 ≤ 360 ∨ 368 ≤ off.toNat) →
      byteArrayReadU64 mAcct2.data off.toNat = byteArrayReadU64 mAcct1.data off.toNat :=
    fun off hfit h5 h120 h176 h208 h288 h360 => mkt_read_eq_of_not_in_W hB hM1 h1 rfl hnd1 hMSz2 hMByte2 hMem
      fun b hb => hNotWM (off.toNat + b)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _) hfit)
        (off_u64_byte_ne5 h5 hb) (off_u64_byte_disj h120 hb) (off_u64_byte_disj h176 hb)
        (off_u64_byte_disj h208 hb) (off_u64_byte_disj h288 hb) (off_u64_byte_disj h360 hb)
  have hPostD : ∀ off : UInt64, off.toNat + 8 ≤ DexOff.size.toNat →
      byteArrayReadU64 dAcct2.data off.toNat = sSet2.readU64 (dData + off) := fun off hfit => by
    have hR := hDU64_2 off.toNat (by rw [hDSz1]; exact hfit); rw [UInt64.ofNat_toNat] at hR; rw [hR]
    exact hdV.memEqOutside_readU64 hfit hTailOut fun _ hx => by
      have hxD := hdV.inSpan_sub hfit hx
      rintro (h | h | h | h | h | h | h | h | h | h | h | h)
      · exact not_inSpan_of_spansDisjoint hDisjDM (hmV.inSpan_sub (by decide) h) hxD
      · exact not_inSpan_of_spansDisjoint hDisjDM (hmV.inSpan_sub (by decide) h) hxD
      · exact not_inSpan_of_spansDisjoint hDisjDM (hmV.inSpan_sub (by decide) h) hxD
      · exact not_inSpan_of_spansDisjoint hDisjDM (hmV.inSpan_sub (by decide) h) hxD
      · exact not_inSpan_of_spansDisjoint hDisjDM (hmV.inSpan_sub (by decide) h) hxD
      · exact not_inSpan_of_spansDisjoint hDisjDM (hmV.inSpan_sub (by decide) h) hxD
      · exact not_inSpan_of_spansDisjoint hDisjDM (hmV.inSpan_sub (by decide) h) hxD
      · exact not_inSpan_of_spansDisjoint hDisjDM (hmV.inSpan_sub (by decide) h) hxD
      · exact not_inSpan_of_spansDisjoint hDisjDL ((syncLegFootprint_sub_pflMut hfLV hSlotLLt h).subset_pfl hfLV) hxD
      · exact not_inSpan_of_spansDisjoint hDisjDS ((syncLegFootprint_sub_pflMut hfSV hSlotSLt h).subset_pfl hfSV) hxD
      · exact not_inSpan_of_spansDisjoint hDisjDL (freeLegFootprint_sub hfLV hSlotLLt h) hxD
      · exact not_inSpan_of_spansDisjoint hDisjDS (freeLegFootprint_sub hfSV hSlotSLt h) hxD
  have hPostM_set2 : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      (off.toNat + 8 ≤ 5 ∨ 6 ≤ off.toNat) → (off.toNat + 8 ≤ 208 ∨ 256 ≤ off.toNat) → (off.toNat + 8 ≤ 288 ∨ 296 ≤ off.toNat) →
      byteArrayReadU64 mAcct2.data off.toNat = sSet2.readU64 (mData + off) := fun off hfit h5 h208 h288 => by
    have hR := hMU64_2 off.toNat (by rw [hMSz1]; exact hfit); rw [UInt64.ofNat_toNat] at hR; rw [hR]
    exact hmV.memEqOutside_readU64 hfit hTailOut fun x hx =>
      forceCloseTailW_disj_mkt_off hmV hfLV hfSV hSlotLLt hSlotSLt hDisjML hDisjMS hfit h5 h208 h288 hx
  -- Exact post-state Market OI/rawBasis/ADL values (directly from `forceClosePair_tail_spec`)
  have hPostOiL : acctMktOiLong mAcct2 = oiL' := by
    unfold acctMktOiLong; have hR := hMU64_2 MktOff.oiLong.toNat (by rw [hMSz1]; decide); rw [UInt64.ofNat_toNat] at hR; exact hR.trans hPostOiL_s
  have hPostOiS : acctMktOiShort mAcct2 = oiS' := by
    unfold acctMktOiShort; have hR := hMU64_2 MktOff.oiShort.toNat (by rw [hMSz1]; decide); rw [UInt64.ofNat_toNat] at hR; exact hR.trans hPostOiS_s
  have hPostRL : acctMktRawBasisLong mAcct2 = rMktL' := by
    unfold acctMktRawBasisLong; have hR := hMU64_2 MktOff.rawBasisLong.toNat (by rw [hMSz1]; decide); rw [UInt64.ofNat_toNat] at hR; exact hR.trans hPostRL_s
  have hPostRS : acctMktRawBasisShort mAcct2 = rMktS' := by
    unfold acctMktRawBasisShort; have hR := hMU64_2 MktOff.rawBasisShort.toNat (by rw [hMSz1]; decide); rw [UInt64.ofNat_toNat] at hR; exact hR.trans hPostRS_s
  have hPostAL : acctMktAdlLong mAcct2 = adlL' := by
    unfold acctMktAdlLong; have hR := hMU64_2 MktOff.adlLong.toNat (by rw [hMSz1]; decide); rw [UInt64.ofNat_toNat] at hR; exact hR.trans hPostAL_s
  have hPostAS : acctMktAdlShort mAcct2 = adlS' := by
    unfold acctMktAdlShort; have hR := hMU64_2 MktOff.adlShort.toNat (by rw [hMSz1]; decide); rw [UInt64.ofNat_toNat] at hR; exact hR.trans hPostAS_s
  -- Portfolio totalCap preservation for BOTH `pflL` (`sSet1 → sPost`) and `pflS` (`sSet2 → sPost`)!
  have hPflLCapEq : (acctPflCapital pLAcct2).toNat + (acctPflTotalLockedMm pLAcct2).toNat =
      (sSet1.readU64 (fLData + PflOff.capital)).toNat + (sSet1.readU64 (fLData + PflOff.totalLockedMm)).toNat := by
    have hR1 := hPLU64_2 PflOff.capital.toNat (by rw [hPLSz1]; decide); rw [UInt64.ofNat_toNat] at hR1
    have hR2 := hPLU64_2 PflOff.totalLockedMm.toNat (by rw [hPLSz1]; decide); rw [UInt64.ofNat_toNat] at hR2
    have hEq1 : sSet2.readU64 (fLData + PflOff.capital) = sSet1.readU64 (fLData + PflOff.capital) :=
      readU64_eq_of_memEqRange (hfLV.off_noWrap (by decide) (by decide)).2.1 fun x hx => hSet2_noFL x (hfLV.inSpan_sub (by decide) hx)
    have hEq2 : sSet2.readU64 (fLData + PflOff.totalLockedMm) = sSet1.readU64 (fLData + PflOff.totalLockedMm) :=
      readU64_eq_of_memEqRange (hfLV.off_noWrap (by decide) (by decide)).2.1 fun x hx => hSet2_noFL x (hfLV.inSpan_sub (by decide) hx)
    unfold acctPflCapital acctPflTotalLockedMm; rw [hR1, hR2, hPflLCap_s, hEq1, hEq2]
  have hPflSCapEq : (acctPflCapital pSAcct2).toNat + (acctPflTotalLockedMm pSAcct2).toNat =
      (sSet2.readU64 (fSData + PflOff.capital)).toNat + (sSet2.readU64 (fSData + PflOff.totalLockedMm)).toNat := by
    have hR1 := hPSU64_2 PflOff.capital.toNat (by rw [hPSSz1]; decide); rw [UInt64.ofNat_toNat] at hR1
    have hR2 := hPSU64_2 PflOff.totalLockedMm.toNat (by rw [hPSSz1]; decide); rw [UInt64.ofNat_toNat] at hR2
    unfold acctPflCapital acctPflTotalLockedMm; rw [hR1, hR2, hPflSCap_s]
  -- Build the two linked `SettleRecord`s and composed `MktValueEvent`
  obtain ⟨sRecL, hRecLP, hRecLM, hRecLIdx, hRecLSide, hRecLRawB, hRecLEK, hRecLKS, hRecLPos, hRecLLock, hRecLSf, hRecLValid, _, haircutL, hP4L⟩ :=
    kernel_settleAndRefreshLeg_record_spec pLKey mKey dData mData fLData slotL curSlot sfL false true
      sClk sSet1 hdV hmV hfLV hSlotLLt hDisjDM hDisjDL hDisjML (hSpClk.mono (by omega)) hSetL
  have hRecLLinked : sRecL.linkedToChain df.percProgId c :=
    settleRecord_linkedToChain_of_slot hB h1 h2 hnd1 hnd2 hM1 hLiveM1 hPL1 hLivePL1 hmV hfLV hSlotLLt hLegLAct1 hLegLMkt1
      (hmV.memEqOutside_readU64 (R := fun _ => False) (by decide) (AccMemUnchanged.to_memStackOr hClkOut) (fun _ _ h => h))
      (hmV.memEqOutside_readU64 (R := fun _ => False) (by decide) (AccMemUnchanged.to_memStackOr hClkOut) (fun _ _ h => h))
      (fun x hx => hClkOut x (fun hlt => by have := (legPtrAt_inSpan_pfl hfLV hSlotLLt hx).1; have := hfLV.1; omega))
      hRecLP hRecLM hRecLIdx hRecLSide hRecLRawB hRecLEK hRecLKS hRecLPos hRecLLock
  obtain ⟨sRecS, hRecSP, hRecSM, hRecSIdx, hRecSSide, hRecSRawB, hRecSEK, hRecSKS, hRecSPos, hRecSLock, hRecSSf, hRecSValid, _, haircutS, hP4S⟩ :=
    kernel_settleAndRefreshLeg_record_spec pSKey mKey dData mData fSData slotS curSlot sfS false true
      sSet1 sSet2 hdV hmV hfSV hSlotSLt hDisjDM hDisjDS hDisjMS (hSpSet1.mono (by omega)) hSetS
  have hRecSLinked : sRecS.linkedToChain df.percProgId c :=
    settleRecord_linkedToChain_of_slot hB h1 h3 hnd1 hnd3 hM1 hLiveM1 hPS1 hLivePS1 hmV hfSV hSlotSLt hLegSAct1 hLegSMkt1
      (readU64_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.kLong) (w := 8) (by decide) (by decide)).2.1 fun x hx => by
        rw [settleRefresh_mkt_k_eq hdV hmV hfLV hSlotLLt hDisjDM hDisjML hSetLSpec.1 x (Or.inl hx)]
        have hxM := hmV.inSpan_sub (by decide) hx
        exact hClkOut x (fun hlt => by have := hmV.1; unfold inSpan at hxM; omega))
      (readU64_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.kShort) (w := 8) (by decide) (by decide)).2.1 fun x hx => by
        rw [settleRefresh_mkt_k_eq hdV hmV hfLV hSlotLLt hDisjDM hDisjML hSetLSpec.1 x (Or.inr hx)]
        have hxM := hmV.inSpan_sub (by decide) hx
        exact hClkOut x (fun hlt => by have := hmV.1; unfold inSpan at hxM; omega))
      (fun x hx => by
        have hxS : inSpan fSData PflOff.size x := legPtrAt_inSpan_pfl hfSV hSlotSLt hx
        rw [hSet1_noFS x hxS]
        exact hClkOut x (fun hlt => by have := hfSV.1; dsimp only [fSData, fSPtr, specs] at hxS; unfold inSpan at hxS; omega))
      hRecSP hRecSM hRecSIdx hRecSSide hRecSRawB hRecSEK hRecSKS hRecSPos hRecSLock
  have hRecLLoss : sRecL.loss = (if sClk.readU8 (lpL + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (sClk.readU64 (lpL + LegOff.rawBasis)).toNat ∧
      (sClk.readU64 (mData + (if sClk.readU8 (lpL + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort))).toNat < (sClk.readU64 (lpL + LegOff.entryK)).toNat
    then mulDivCeilSatNat (sClk.readU64 (lpL + LegOff.rawBasis)).toNat ((sClk.readU64 (lpL + LegOff.entryK)).toNat -
      (sClk.readU64 (mData + (if sClk.readU8 (lpL + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort))).toNat) POS_SCALE.toNat else 0) := by
    have hL := hRecLValid.1; rw [hRecLSide, hRecLRawB, hRecLEK, hRecLKS] at hL; exact hL
  have hRecSLoss : sRecS.loss = (if sSet1.readU8 (lpS + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (sSet1.readU64 (lpS + LegOff.rawBasis)).toNat ∧
      (sSet1.readU64 (mData + (if sSet1.readU8 (lpS + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort))).toNat < (sSet1.readU64 (lpS + LegOff.entryK)).toNat
    then mulDivCeilSatNat (sSet1.readU64 (lpS + LegOff.rawBasis)).toNat ((sSet1.readU64 (lpS + LegOff.entryK)).toNat -
      (sSet1.readU64 (mData + (if sSet1.readU8 (lpS + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort))).toNat) POS_SCALE.toNat else 0) := by
    have hL := hRecSValid.1; rw [hRecSSide, hRecSRawB, hRecSEK, hRecSKS] at hL; exact hL
  let ev : MktValueEvent := ⟨mKey, sRecL.gain + sRecS.gain, sRecL.loss + sRecS.loss, sfL.toNat + sfS.toNat, haircutL + haircutS, 0, false, 0, 0⟩
  have hEvValid : (ev.adlTriggered = true → 0 < ev.shortfall) ∧
      ev.haircut + ev.frontWriteOff + (acctMktTotalPosPnl mAcct2).toNat + (acctMktRealizedPool mAcct1).toNat +
        (acctMktInsFronted mAcct2).toNat + ev.loss =
        (acctMktTotalPosPnl mAcct1).toNat + (acctMktRealizedPool mAcct2).toNat +
          (acctMktInsFronted mAcct1).toNat + ev.dust + ev.gain + ev.shortfall := by
    dsimp only [ev]
    refine ⟨fun h => False.elim (by cases h), ?_⟩
    unfold acctMktTotalPosPnl acctMktRealizedPool acctMktInsFronted
    rw [hPostM_set2 MktOff.totalPosPnl (by decide) (by decide) (by decide) (by decide),
        hPostM_set2 MktOff.realizedPool (by decide) (by decide) (by decide) (by decide),
        hPostM_set2 MktOff.insFronted (by decide) (by decide) (by decide) (by decide),
        ← hClkM MktOff.totalPosPnl (by decide), ← hClkM MktOff.realizedPool (by decide), ← hClkM MktOff.insFronted (by decide)]
    omega
  -- Helper for `legLock1 = acctLegLockedMm` on both portfolios
  have hLegLockLEq : (sClk.readU64 (lpL + LegOff.lockedMm)).toNat = (acctLegLockedMm pLAcct1 slotL.toNat).toNat :=
    slot_legLockedMm_eq hB h2 hnd2 hPL1 hPLSz1 hfLV hSlotLLt hClkOutM
  have hLegLockSEq : (sSet1.readU64 (lpS + LegOff.lockedMm)).toNat = (acctLegLockedMm pSAcct1 slotS.toNat).toNat := by
    have hS1EqClk : sSet1.readU64 (lpS + LegOff.lockedMm) = sClk.readU64 (lpS + LegOff.lockedMm) :=
      readU64_eq_of_memEqRange (hLpSV.off_noWrap (by decide) (by decide)).2.1 fun x hx =>
        hSet1_noFS x (legPtrAt_inSpan_pfl hfSV hSlotSLt (hLpSV.inSpan_sub (by decide) hx))
    rw [hS1EqClk]; exact slot_legLockedMm_eq hB h3 hnd3 hPS1 hPSSz1 hfSV hSlotSLt hClkOutM
  have hDefPre : sClk.readU8 (mData + MktOff.deficitMode) = acctMktDeficitMode mAcct1 :=
    slot_readU8_of_accUnchanged hB h1 hnd1 hM1 hMSz1 hmV hClkOutM (by decide)
  have hDefPost : acctMktDeficitMode mAcct2 = sPost.readU8 (mData + MktOff.deficitMode) := by
    unfold acctMktDeficitMode; rw [hMByte2 MktOff.deficitMode.toNat (by rw [hMSz1]; decide)]; rfl
  have hValEq : acctDexVaultBalance dAcct2 = acctDexVaultBalance dAcct1 :=
    dex_read_u64_eq_of_not_in_W hB hD1 h0 rfl hnd0 hDSz2 hDByte2 hMem fun b hb =>
      hNotWD (DexOff.vaultBalance.toNat + b) (dex_off_bounds_vb_ins_rew hb).1.1
        (Or.inl (by have : DexOff.vaultBalance.toNat = 88 := rfl; omega))
  have hFourEq : acctDexFourBuckets dAcct2 = acctDexFourBuckets dAcct1 := by
    have hRewEq : acctDexTotalRewards dAcct2 = acctDexTotalRewards dAcct1 :=
      dex_read_u64_eq_of_not_in_W hB hD1 h0 rfl hnd0 hDSz2 hDByte2 hMem fun b hb =>
        hNotWD (DexOff.totalRewards.toNat + b) (dex_off_bounds_vb_ins_rew hb).2.2.1
          (Or.inr (by have : DexOff.totalRewards.toNat = 120 := rfl; omega))
    have hCIRL := hSetLSpec.2.2.1; have hCIRS := hSetSSpec.2.2.1
    rw [hClkD DexOff.totalCapital (by decide), hClkD DexOff.totalInsurance (by decide),
        hClkD DexOff.totalResidual (by decide)] at hCIRL
    unfold acctDexFourBuckets; rw [hRewEq]
    unfold acctDexTotalCapital acctDexTotalInsurance acctDexTotalResidual
    rw [hPostD DexOff.totalCapital (by decide), hPostD DexOff.totalInsurance (by decide),
        hPostD DexOff.totalResidual (by decide)]; omega
  have hMktOracleEq : acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 ∧
      acctMktKLong mAcct2 = acctMktKLong mAcct1 ∧ acctMktKShort mAcct2 = acctMktKShort mAcct1 :=
    ⟨hMFieldEq MktOff.markPrice (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     hMFieldEq MktOff.kLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     hMFieldEq MktOff.kShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  have hMStEq : acctMktStatus mAcct2 = acctMktStatus mAcct1 :=
    written_slot_frozen_bytes hB hM1 h1 rfl hnd1 hMSz2 hMByte2 hMem (Off := fun i => i = MktOff.status.toNat)
      (fun _ _ hEq => by subst hEq; exact hNotWM _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _ rfl
  have hMaxEq : acctMktMaxFrontBps mAcct2 = acctMktMaxFrontBps mAcct1 :=
    (mktBirthFrozen_preserves_fields hMFrozen).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMaxClk : sClk.readU16 (mData + MktOff.maxFrontBps) = acctMktMaxFrontBps mAcct1 :=
    slot_readU16_of_accUnchanged hB h1 hnd1 hM1 hMSz1 hmV hClkOutM (by decide)
  have hMaxSet1 : sSet1.readU16 (mData + MktOff.maxFrontBps) = sClk.readU16 (mData + MktOff.maxFrontBps) :=
    settleRefresh_maxFrontBps_eq hdV hmV hfLV hSlotLLt hDisjDM hDisjML hSetLSpec.1
  have hMaxSet2 : acctMktMaxFrontBps mAcct2 = sSet2.readU16 (mData + MktOff.maxFrontBps) := by
    rw [hMaxEq, ← hMaxClk,
        settleRefresh_maxFrontBps_eq hdV hmV hfSV hSlotSLt hDisjDM hDisjMS hSetSSpec.1, hMaxSet1]
  have hMktMaxFront : ChainMktMaxFrontValid df.percProgId mAcct1 → ChainMktMaxFrontValid df.percProgId mAcct2 :=
    chainMktMaxFrontValid_pres_of_svm hLiveM1 hMaxClk
      (hClkM MktOff.insFronted (by decide))
      hMaxSet2 (hPostM_set2 MktOff.insFronted (by decide) (by decide) (by decide) (by decide))
      (fun h => hSetSSpec.2.2.2.1.2.2.1 (hSetLSpec.2.2.2.1.2.2.1 h))
  have hMktPotMutex : ChainMktPotMutex df.percProgId mAcct1 → ChainMktPotMutex df.percProgId mAcct2 :=
    chainMktPotMutex_pres_of_svm hLiveM1
      (hClkM MktOff.realizedPool (by decide)) (hClkM MktOff.insFronted (by decide))
      (hPostM_set2 MktOff.realizedPool (by decide) (by decide) (by decide) (by decide))
      (hPostM_set2 MktOff.insFronted (by decide) (by decide) (by decide) (by decide))
      (fun h => hSetSSpec.2.2.2.1.2.2.2.2 (hSetLSpec.2.2.2.1.2.2.2.2 h))
  have ⟨hNavEq, hInsCap⟩ := mktInsStepLaw_settle_trans
    hSetLSpec.2.2.2.1.1 hSetSSpec.2.2.2.1.1
    hSetLSpec.2.2.2.1.2.2.2.1 (by rw [hMaxSet1] at hSetSSpec; exact hSetSSpec.2.2.2.1.2.2.2.1)
  have hMktInsStep : ChainMktMaxFrontValid df.percProgId mAcct1 → MktInsStepLaw df.percProgId signers mAcct1 mAcct2 :=
    fun _ => mktInsStepLaw_of_settle (by rw [hMStEq, hM1Status]; decide)
      (by unfold acctMktInsurance acctMktInsFronted
          rw [hPostM_set2 MktOff.insurance (by decide) (by decide) (by decide) (by decide),
              hPostM_set2 MktOff.insFronted (by decide) (by decide) (by decide) (by decide),
              ← hClkM MktOff.insurance (by decide), ← hClkM MktOff.insFronted (by decide)]
          exact hNavEq)
      (by unfold acctMktInsurance acctMktInsFronted
          rw [hPostM_set2 MktOff.insurance (by decide) (by decide) (by decide) (by decide),
              hPostM_set2 MktOff.insFronted (by decide) (by decide) (by decide) (by decide),
              ← hClkM MktOff.insurance (by decide), ← hMaxClk]
          exact hInsCap)
  exact mkSummary_DMP4 hD1 hD2 hM1 hM2 hPL1 hPL2 hPS1 hPS2
    hLiveD1 hLiveD2 hLiveM1 hLiveM2 hLivePL1 hLivePL2 hLivePS1 hLivePS2
    hDFrozen hMFrozen hPLDex2 hPLOwn2Pk hPLMatch2 hPSDex2 hPSOwn2Pk hPSMatch2
    hValEq hFourEq hMktOracleEq hExist hNoNew hUnt hMktMaxFront hMktPotMutex hMktInsStep
    [sRecL, sRecS]
    (fun r hr => by rcases List.mem_cons.mp hr with rfl | hr2
                    · exact ⟨hRecLValid, hRecLLinked⟩
                    · have hEq := List.mem_singleton.mp hr2; subst hEq; exact ⟨hRecSValid, hRecSLinked⟩)
    [ev]
    (fun e he => by
      have hEq := List.mem_singleton.mp he; subst hEq
      have hFilt : List.filter (fun r => r.mktKey == mKey) [sRecL, sRecS] = [sRecL, sRecS] := by simp only [List.filter, hRecLM, hRecSM, beq_self_eq_true]
      change sfL.toNat + sfS.toNat ≤ List.foldl (fun acc r => acc + r.shortfall) 0 (List.filter (fun r => r.mktKey == mKey) [sRecL, sRecS])
      rw [hFilt]; simp only [List.foldl, hRecLSf, hRecSSf]; omega)
    (fun hNb _ _ => by
      have hNb1 := hNb hLiveM1
      have hPLp := deriveAdlNat_props oiL' rMktL' hOiL'Le
      have hPSp := deriveAdlNat_props oiS' rMktS' hOiS'Le
      have hFlatL : acctMktRawBasisLong mAcct2 = 0 → acctMktOiLong mAcct2 = 0 ∧ acctMktAdlLong mAcct2 = ADL_ONE := fun h0 => by
        rw [hPostRL] at h0; rw [hPostOiL, hPostAL]
        exact ⟨(hPLp.2.2.1 h0).1, UInt64.toNat_inj.mp (hAdlLNat.trans (hPLp.2.2.1 h0).2)⟩
      have hFlatS : acctMktRawBasisShort mAcct2 = 0 → acctMktOiShort mAcct2 = 0 ∧ acctMktAdlShort mAcct2 = ADL_ONE := fun h0 => by
        rw [hPostRS] at h0; rw [hPostOiS, hPostAS]
        exact ⟨(hPSp.2.2.1 h0).1, UInt64.toNat_inj.mp (hAdlSNat.trans (hPSp.2.2.1 h0).2)⟩
      refine ⟨fun hDef2 => ?_, hFlatL, hFlatS⟩
      rcases hDefClear (by rw [← hDefPost]; exact hDef2) with hSet2Def0 | ⟨hRL0, hRS0⟩
      · have hRMktL1Pos : 0 < (acctMktRawBasisLong mAcct1).toNat := by
          unfold acctMktRawBasisLong; rw [← hSet2M_oi MktOff.rawBasisLong (by decide) (by decide) (by decide)]; exact hRMktLPosSet2
        have hDefSet10 : sSet1.readU8 (mData + MktOff.deficitMode) = 0 := Classical.byContradiction fun hNe => by
          have h0 := (hExtraS.2.2 hNe hSet2Def0).1
          rw [hSetM_unt sClk sSet1 fLData slotL hfLV hSlotLLt hDisjML hSetLSpec.1 MktOff.rawBasisLong (by decide) (by decide) (by decide),
              hClkM MktOff.rawBasisLong (by decide)] at h0
          unfold acctMktRawBasisLong at hRMktL1Pos; rw [h0] at hRMktL1Pos; exact absurd hRMktL1Pos (by decide)
        have hDef10 : acctMktDeficitMode mAcct1 = 0 := Classical.byContradiction fun hNe => by
          have h0 := (hExtraL.2.2 (by rw [hDefPre]; exact hNe) hDefSet10).1
          rw [hClkM MktOff.rawBasisLong (by decide)] at h0
          unfold acctMktRawBasisLong at hRMktL1Pos; rw [h0] at hRMktL1Pos; exact absurd hRMktL1Pos (by decide)
        obtain ⟨hOiL1, hOiS1, _, _⟩ := hNb1.1 hDef10
        obtain ⟨hOiL'Eq, hOiS'Eq⟩ := hDef0Eq
          (by rw [hSet2M_oi MktOff.oiLong (by decide) (by decide) (by decide), hSet2M_oi MktOff.rawBasisLong (by decide) (by decide) (by decide)]; exact hOiL1)
          (by rw [hSet2M_oi MktOff.oiShort (by decide) (by decide) (by decide), hSet2M_oi MktOff.rawBasisShort (by decide) (by decide) (by decide)]; exact hOiS1)
        rw [hPostOiL, hPostOiS, hPostRL, hPostRS, hPostAL, hPostAS]
        exact ⟨hOiL'Eq, hOiS'Eq,
          UInt64.toNat_inj.mp (hAdlLNat.trans (hPLp.2.2.2.1 hOiL'Eq)),
          UInt64.toNat_inj.mp (hAdlSNat.trans (hPSp.2.2.2.1 hOiS'Eq))⟩
      · have hRL20 : acctMktRawBasisLong mAcct2 = 0 := by rw [hPostRL]; exact hRL0
        have hRS20 : acctMktRawBasisShort mAcct2 = 0 := by rw [hPostRS]; exact hRS0
        exact ⟨by rw [(hFlatL hRL20).1, hRL20], by rw [(hFlatS hRS20).1, hRS20], (hFlatL hRL20).2, (hFlatS hRS20).2⟩)
    (fun _ _ _ => by
      have hPLp := deriveAdlNat_props oiL' rMktL' hOiL'Le
      have hPSp := deriveAdlNat_props oiS' rMktS' hOiS'Le
      rw [hPostOiL, hPostOiS, hPostRL, hPostRS, hPostAL, hPostAS, hAdlLNat, hAdlSNat]
      exact ⟨hOiL'Le, hOiS'Le, hPLp.1, hPSp.1, hPLp.2.1, hPSp.2.1, hPLp.2.2.2.2, hPSp.2.2.2.2⟩)
    (fun _ _ _ => ⟨ev, Or.inl (by simp), rfl, hEvValid.1, hEvValid.2, fun _ hBnd1 => by
      have hSvmBnd2 : SvmAdlScaleBound mData sSet2 := by
        unfold SvmAdlScaleBound
        rw [hSet2M_oi MktOff.oiLong (by decide) (by decide) (by decide),
            hSet2M_oi MktOff.oiShort (by decide) (by decide) (by decide),
            hSet2M_oi MktOff.rawBasisLong (by decide) (by decide) (by decide),
            hSet2M_oi MktOff.rawBasisShort (by decide) (by decide) (by decide),
            hSet2M_oi MktOff.adlLong (by decide) (by decide) (by decide),
            hSet2M_oi MktOff.adlShort (by decide) (by decide) (by decide)]
        exact hBnd1
      have hM := hAdlMonoTail hSvmBnd2
      rw [hSet2M_oi MktOff.adlLong (by decide) (by decide) (by decide),
          hSet2M_oi MktOff.adlShort (by decide) (by decide) (by decide)] at hM
      rw [hPostAL, hPostAS]
      exact hM⟩)
    (fun u hdex hown => by
      have hCap1 : (acctPflCapital pLAcct1).toNat = (sClk.readU64 (fLData + PflOff.capital)).toNat := by
        unfold acctPflCapital; rw [hClkFL PflOff.capital (by decide)]
      have hLock1 : (acctPflTotalLockedMm pLAcct1).toNat = (sClk.readU64 (fLData + PflOff.totalLockedMm)).toNat := by
        unfold acctPflTotalLockedMm; rw [hClkFL PflOff.totalLockedMm (by decide)]
      refine ⟨.forceClosePair mKey slotL.toNat sRecL 0 (acctMktWindDownSlot mAcct1).toNat (acctMktExitWindow mAcct1).toNat,
        hSlotLLt, hRecLP, hRecLM, hRecLIdx, hRecLValid, hRecLLinked, hWindDownLe,
        mAcct1, hM1, hLiveM1, hM1Status, rfl, rfl,
        pLAcct1, pLAcct2, hPL1, hPL2, hLivePL1, hLivePL2,
        hPLDex2.trans hdex, hPLOwn2Pk.trans hown, hLegLAct1, hLegLMkt1, hOtherLegsL, ?_, ?_⟩
      · unfold acctPflTotalCap; rw [hCap1, hLock1, hPflLCapEq, hRecLLoss]
        have := hExtraL.1; dsimp only [lpL]; omega
      · unfold acctPflTotalCap; rw [hCap1, hLock1, hPflLCapEq, ← hLegLockLEq]; exact hSetLSpec.2.2.2.2.2.1)
    (fun u hdex hown => by
      have hCap1 : (acctPflCapital pSAcct1).toNat = (sSet1.readU64 (fSData + PflOff.capital)).toNat := by
        unfold acctPflCapital; rw [← hClkFS PflOff.capital (by decide)]
        exact congrArg UInt64.toNat (readU64_eq_of_memEqRange (hfSV.off_noWrap (off := PflOff.capital) (by decide) (by decide)).2.1 fun x hx =>
          (hSet1_noFS x (hfSV.inSpan_sub (off := PflOff.capital) (by decide) hx)).symm)
      have hLock1 : (acctPflTotalLockedMm pSAcct1).toNat = (sSet1.readU64 (fSData + PflOff.totalLockedMm)).toNat := by
        unfold acctPflTotalLockedMm; rw [← hClkFS PflOff.totalLockedMm (by decide)]
        exact congrArg UInt64.toNat (readU64_eq_of_memEqRange (hfSV.off_noWrap (off := PflOff.totalLockedMm) (by decide) (by decide)).2.1 fun x hx =>
          (hSet1_noFS x (hfSV.inSpan_sub (off := PflOff.totalLockedMm) (by decide) hx)).symm)
      refine ⟨.forceClosePair mKey slotS.toNat sRecS 0 (acctMktWindDownSlot mAcct1).toNat (acctMktExitWindow mAcct1).toNat,
        hSlotSLt, hRecSP, hRecSM, hRecSIdx, hRecSValid, hRecSLinked, hWindDownLe,
        mAcct1, hM1, hLiveM1, hM1Status, rfl, rfl,
        pSAcct1, pSAcct2, hPS1, hPS2, hLivePS1, hLivePS2,
        hPSDex2.trans hdex, hPSOwn2Pk.trans hown, hLegSAct1, hLegSMkt1, hOtherLegsS, ?_, ?_⟩
      · unfold acctPflTotalCap; rw [hCap1, hLock1, hPflSCapEq, hRecSLoss]
        have := hExtraS.1; dsimp only [lpS]; omega
      · unfold acctPflTotalCap; rw [hCap1, hLock1, hPflSCapEq, ← hLegLockSEq]; exact hSetSSpec.2.2.2.2.2.1)
    (fun hDef1 hDef2 => by
      by_cases hSfL0 : sfL = 0
      · have hSet1Def0 := hSetLSpec.2.2.2.2.2.2.2.2.1 hSfL0 (by rw [hDefPre]; exact hDef1)
        have hSfSNe : sfS ≠ 0 := fun hSfS0 => by
          have hSet2Def0 := hSetSSpec.2.2.2.2.2.2.2.2.1 hSfS0 hSet1Def0
          have hPost0 := hDef0PresTail hSet2Def0
          rw [← hDefPost] at hPost0; exact absurd hPost0 hDef2
        refine ⟨sRecS, by simp, hRecSM, ?_⟩
        rw [hRecSSf]; exact Nat.pos_of_ne_zero fun h0 => hSfSNe (UInt64.toNat_inj.mp h0)
      · refine ⟨sRecL, by simp, hRecLM, ?_⟩
        rw [hRecLSf]; exact Nat.pos_of_ne_zero fun h0 => hSfL0 (UInt64.toNat_inj.mp h0))

-- ══════════════════════════════════════════════════════════════════════════════
-- Section 8: Op 11 — `handleTrade`
-- ══════════════════════════════════════════════════════════════════════════════

private theorem ite_sol_cases {P : Prop} [Decidable P] {α : Type} {t e : SolanaM α}
    {r : α} {s s' : SvmState} (h : (if P then t else e) s = .ok r s') :
    t s = .ok r s' ∨ e s = .ok r s' := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h; exact Or.inl h
  · simp only [hp, ↓reduceIte] at h; exact Or.inr h

private theorem if_unit2_jp_elim {α : Type} {c : Prop} [Decidable c] {a b : SolanaM Unit} {k : Unit → SolanaM α}
    {s s' : SvmState} {r : α} (h : (if c then (a >>= fun _ => b >>= k) else k ()) s = .ok r s') :
    ∃ s1, ((∃ sa, a s = .ok () sa ∧ b sa = .ok () s1) ∨ s1 = s) ∧ k () s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h
    rcases h with ⟨_, sa, ha, _, s1, hb, hk⟩; exact ⟨s1, Or.inl ⟨sa, ha, hb⟩, hk⟩
  · simp only [hc, ↓reduceIte] at h; exact ⟨s, Or.inr rfl, h⟩

private theorem stackStep_of_sp_eq_or_sub8 {s1 s2 : SvmState}
    (h8 : 8 ≤ s1.stackSp.toNat) (h : s2.stackSp = s1.stackSp ∨ s2.stackSp = s1.stackSp - 8) :
    StackStep s1 s2 8 := by
  rcases h with he | hs
  · exact ⟨by rw [he]; omega, by rw [he]; exact Nat.le_refl _⟩
  · have h8u : (8 : UInt64).toNat = 8 := rfl
    have hsub : (s1.stackSp - 8).toNat = s1.stackSp.toNat - 8 := by rw [u64_sub_toNat_noWrap (by omega), h8u]
    exact ⟨by rw [hs, hsub]; omega, by rw [hs, hsub]; omega⟩

private theorem findMktInArrLoop_pure (mktArr lpKey i count : UInt64) :
    PureM (Program.findMktInArrLoop mktArr lpKey i count) := by
  intro s r s' h; unfold Program.findMktInArrLoop at h
  by_cases hlt : i < count
  · simp only [hlt, ↓reduceDIte] at h
    have h := bind_loadU64_ok h
    rcases bind_pureM_ok (PureM.pubkeyEq _ _) h with ⟨_, _, h⟩
    rcases ite_sol_cases h with hF | hN
    · rw [pure_ok_iff] at hF; exact hF.2
    · exact findMktInArrLoop_pure mktArr lpKey (i + 1) count s r s' hN
  · simp only [hlt, ↓reduceDIte] at h; rw [pure_ok_iff] at h; exact h.2
termination_by (count.toNat - i.toNat)
decreasing_by
  have hlt' : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hlt
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
  omega

private theorem findMktInTrailLoop_pure (cur lpKey rem : UInt64) :
    PureM (Program.findMktInTrailLoop cur lpKey rem) := by
  intro s r s' h; unfold Program.findMktInTrailLoop at h
  by_cases hpos : rem > 0
  · simp only [hpos, ↓reduceDIte] at h
    rw [bind_ok_iff] at h; rcases h with ⟨_, _, hLd, h⟩; unfold rawLoadU8 at hLd; cases hLd
    have hNext : (do let nxt ← AccountView.nextCursor cur; Program.findMktInTrailLoop nxt lpKey (rem - 1)) s = .ok r s' ∨ s' = s := by
      rcases ite_sol_cases h with hNd | hDup
      · rcases bind_pureM_ok (PureM.pubkeyEq _ _) hNd with ⟨_, _, hNd⟩
        rcases ite_sol_cases hNd with hRet | hCont
        · rw [pure_ok_iff] at hRet; exact Or.inr hRet.2
        · exact Or.inl hCont
      · exact Or.inl hDup
    rcases hNext with hCont | hEq
    · rcases bind_pureM_ok (PureM.nextCursor cur) hCont with ⟨nxt, _, hRec⟩
      exact findMktInTrailLoop_pure nxt lpKey (rem - 1) s r s' hRec
    · exact hEq
  · simp only [hpos, ↓reduceDIte] at h; rw [pure_ok_iff] at h; exact h.2
termination_by rem.toNat
decreasing_by
  have hpos' : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp hpos
  have h1 : (1 : UInt64).toNat = 1 := rfl
  change (rem - 1).toNat < rem.toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega

private theorem readU8_writeU64_same_b (s : SvmState) (p v : UInt64) (hNW : p.toNat + 8 ≤ 2 ^ 64) :
    (s.writeU64 p v).readU8 p = v.toUInt8 := by
  have hNe : ∀ k : UInt64, 0 < k.toNat → k.toNat < 8 → p + k ≠ p := fun k hk1 hk2 heq => by
    have hAdd : (p + k).toNat = p.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
    have hNat := congrArg UInt64.toNat heq; rw [hAdd] at hNat; omega
  have hNe41 : p + 4 + 1 ≠ p := by rw [UInt64.add_assoc]; exact hNe 5 (by decide) (by decide)
  have hNe42 : p + 4 + 2 ≠ p := by rw [UInt64.add_assoc]; exact hNe 6 (by decide) (by decide)
  have hNe421 : p + 4 + 2 + 1 ≠ p := by rw [UInt64.add_assoc, UInt64.add_assoc]; exact hNe 7 (by decide) (by decide)
  have hNe21 : p + 2 + 1 ≠ p := by rw [UInt64.add_assoc]; exact hNe 3 (by decide) (by decide)
  unfold SvmState.readU8 SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only [beq_eq_false_iff_ne.mpr (hNe 1 (by decide) (by decide)).symm,
    beq_eq_false_iff_ne.mpr (hNe 2 (by decide) (by decide)).symm,
    beq_eq_false_iff_ne.mpr (hNe 4 (by decide) (by decide)).symm,
    beq_eq_false_iff_ne.mpr hNe41.symm, beq_eq_false_iff_ne.mpr hNe42.symm,
    beq_eq_false_iff_ne.mpr hNe421.symm, beq_eq_false_iff_ne.mpr hNe21.symm,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  apply UInt8.toNat_inj.mp
  simp only [UInt16.toNat_toUInt8, UInt32.toNat_toUInt16, UInt64.toNat_toUInt32, UInt64.toNat_toUInt8]
  rw [Nat.mod_mod_of_dvd _ (by decide), Nat.mod_mod_of_dvd _ (by decide)]

/-- Every succeeding `Program.tradeCore` enforces `mkt.status ∈ {ACTIVE, WINDDOWN}`, hence `≠ STATUS_RESOLVED`. -/
private theorem tradeCore_status_ne_resolved (dData mData fLData fSData argsPtr : UInt64) (s s' : SvmState)
    (hok : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    s.readU8 (mData + MktOff.status) ≠ STATUS_RESOLVED := by
  unfold Program.tradeCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok; have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok
  have hok := bind_loadU8_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨curSlot, sClk, hClk, hok⟩
  have hok := bind_loadU64_ok hok
  by_cases h0 : (s.readU8 (argsPtr + 8) == 0) = true
  · simp only [h0, ↓reduceIte] at hok
    have ⟨hSt, _⟩ := bind_require_ok hok
    rw [beq_iff_eq.mp hSt]; decide
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h1 : (s.readU8 (argsPtr + 8) == 1) = true
    · simp only [h1, ↓reduceIte] at hok
      have ⟨hSt, _⟩ := bind_require_ok hok
      simp only [Bool.or_eq_true, beq_iff_eq] at hSt
      rcases hSt with h | h <;> (rw [h]; decide)
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h23 : ((s.readU8 (argsPtr + 8) == 2) || (s.readU8 (argsPtr + 8) == 3)) = true
      · simp only [h23, ↓reduceIte] at hok
        have ⟨hSt, _⟩ := bind_require_ok hok
        simp only [Bool.or_eq_true, beq_iff_eq] at hSt
        rcases hSt with h | h <;> (rw [h]; decide)
      · simp only [h23, Bool.false_eq_true, ↓reduceIte] at hok; cases hok

/-- Every succeeding `Program.tradeNettedCore` (`qty > 0`) executes at least one `tradeCore` sub-call
    after stack-only setup, hence `mkt.status ≠ STATUS_RESOLVED`. -/
private theorem tradeNettedCore_status_ne_resolved (dData mData fBuyer fSeller argsPtr : UInt64) (s s' : SvmState)
    (hm : MktPtrValid mData) (hSp : StackRoom s 2232)
    (hok : Program.tradeNettedCore dData mData fBuyer fSeller argsPtr s = .ok () s') :
    s.readU8 (mData + MktOff.status) ≠ STATUS_RESOLVED := by
  have hStEq : ∀ {sa sb : SvmState}, AccMemUnchanged sa sb →
      sb.readU8 (mData + MktOff.status) = sa.readU8 (mData + MktOff.status) := fun hA =>
    hA (mData + MktOff.status) (by have := hm.off_noWrap (off := MktOff.status) (w := 1) (by decide) (by decide); have := hm.1; omega)
  have hS64 : ∀ (subArgs off val : UInt64) (st : SvmState), subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat → off.toNat + 8 ≤ 40 →
      AccMemUnchanged st (st.writeU64 (subArgs + off) val) := fun subArgs off val st hB ho x hx =>
    mem_writeU64_outside_span st _ x _ (by have := STACK_MEM_HI.toNat_lt; rw [u64_add_toNat_noWrap (by omega)]; omega) fun hin => by
      unfold inSpan at hin; have := STACK_MEM_HI.toNat_lt; rw [u64_add_toNat_noWrap (by omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega
  have hS8 : ∀ (subArgs off : UInt64) (val : UInt8) (st : SvmState), subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat → off.toNat < 40 →
      AccMemUnchanged st (st.writeU8 (subArgs + off) val) := fun subArgs off val st hB ho x hx =>
    mem_writeU8_ne st _ x _ fun hEq => by have := STACK_MEM_HI.toNat_lt; have hNat := congrArg UInt64.toNat hEq; rw [u64_add_toNat_noWrap (by omega)] at hNat; omega
  unfold Program.tradeNettedCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨hQtyB, hok⟩ := bind_require_ok hok
  have hQtyPos : 0 < (s.readU64 (argsPtr + 16)).toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hQtyB)
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨closeB, s1, hCB, hok⟩
  have ⟨hA1, hSt1⟩ := kernel_legCloseCapU64_spec mData fBuyer _ SIDE_SHORT closeB s s1 (hSp.mono (by omega)) hCB
  have hSp1 : StackRoom s1 2224 := hSt1.room_after (need := 2224) hSp
  rw [bind_ok_iff] at hok; rcases hok with ⟨closeS, s2, hCS, hok⟩
  have ⟨hA2, hSt2⟩ := kernel_legCloseCapU64_spec mData fSeller _ SIDE_LONG closeS s1 s2 (hSp1.mono (by omega)) hCS
  have hSp2 : StackRoom s2 2216 := hSt2.room_after (need := 2216) hSp1
  rw [bind_ok_iff] at hok; rcases hok with ⟨subArgs, s3a, hAlloc, hok⟩
  rw [stackAlloc_ok_iff] at hAlloc; rcases hAlloc with ⟨hSubEq, hs3a⟩; subst s3a
  have hAlign40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  rw [hAlign40] at hSubEq; subst hSubEq
  let subArgs := s2.stackSp - 40
  have hSubBound : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    have : (40 : UInt64).toNat = 40 := rfl; have := hSp2.1; have := hSp2.2; dsimp only [subArgs]; rw [u64_sub_toNat_noWrap (by omega)]; omega
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3b, hW1, hok⟩; rw [storeU64_ok_iff] at hW1
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3c, hW2, hok⟩; rw [storeU64_ok_iff] at hW2
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hW3, hok⟩; rw [storeU64_ok_iff] at hW3
  have hA03 : AccMemUnchanged s s3 := (hA1.trans hA2).trans
    (((show AccMemUnchanged s2 s3b by rw [hW1]; exact hS64 subArgs 0 _ _ hSubBound (by decide)).trans
      (show AccMemUnchanged s3b s3c by rw [hW2]; exact hS64 subArgs 24 _ _ hSubBound (by decide))).trans
      (show AccMemUnchanged s3c s3 by rw [hW3]; exact hS64 subArgs 32 _ _ hSubBound (by decide)))
  have hSp3 : StackRoom s3 2176 := by
    have : (40 : UInt64).toNat = 40 := rfl; have := hSp2.1; have := hSp2.2
    unfold StackRoom; rw [show s3.stackSp = subArgs by rw [hW3, hW2, hW1]; rfl]; dsimp only [subArgs]; rw [u64_sub_toNat_noWrap (by omega)]; omega
  have hTail2 : ∀ {f1 f2 : Ptr} {sb sc sd sr : SvmState} {v1 v2 : UInt64}, AccMemUnchanged s sb →
      storeU64 subArgs 8 v1 sb = .ok () sc → storeU64 subArgs 16 v2 sc = .ok () sd →
      Program.tradeCore dData mData f1 f2 subArgs sd = .ok () sr →
      s.readU8 (mData + MktOff.status) ≠ STATUS_RESOLVED := fun {f1 f2 sb sc sd _ _ _} hAsb hWc hWd hTC => by
    rw [storeU64_ok_iff] at hWc hWd
    have hAbd : AccMemUnchanged sb sd :=
      (show AccMemUnchanged sb sc by rw [hWc]; exact hS64 subArgs 8 _ _ hSubBound (by decide)).trans
      (show AccMemUnchanged sc sd by rw [hWd]; exact hS64 subArgs 16 _ _ hSubBound (by decide))
    rw [← hStEq (hAsb.trans hAbd)]; exact tradeCore_status_ne_resolved _ _ f1 f2 _ _ _ hTC
  let qty := s.readU64 (argsPtr + 16); let minCS := if closeB < closeS then closeB else closeS
  let cBoth := if qty < minCS then qty else minCS
  by_cases hBoth : cBoth > 0
  · have hBoth' := hBoth; dsimp only [cBoth, minCS, qty] at hBoth'
    simp only [hBoth', ↓reduceIte] at hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4a, hWa, hok⟩; rw [storeU64_ok_iff] at hWa
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4b, hWb, hok⟩; rw [storeU8_ok_iff] at hWb
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4c, hWc, hok⟩; rw [storeU64_ok_iff] at hWc
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, _, hTC, _⟩
    have hA3c : AccMemUnchanged s3 s4c :=
      ((show AccMemUnchanged s3 s4a by rw [hWa]; exact hS64 subArgs 8 _ _ hSubBound (by decide)).trans
       (show AccMemUnchanged s4a s4b by rw [hWb]; exact hS8 subArgs 9 _ _ hSubBound (by decide))).trans
       (show AccMemUnchanged s4b s4c by rw [hWc]; exact hS64 subArgs 16 _ _ hSubBound (by decide))
    rw [← hStEq (hA03.trans hA3c)]; exact tradeCore_status_ne_resolved _ _ _ _ _ _ _ hTC
  · have hBoth' := hBoth; dsimp only [cBoth, minCS, qty] at hBoth'
    simp only [hBoth', ↓reduceIte] at hok
    have hCB0 : cBoth = 0 := UInt64.toNat_inj.mp (by
      have : ¬ (0 < cBoth.toNat) := fun h => hBoth (UInt64.lt_iff_toNat_lt.mpr h); have : (0 : UInt64).toNat = 0 := rfl; omega)
    have hRem1Pos' : qty - cBoth > 0 := by rw [hCB0, show qty - 0 = qty from by simp]; exact UInt64.lt_iff_toNat_lt.mpr hQtyPos
    dsimp only [cBoth, minCS, qty] at hRem1Pos'
    simp only [hRem1Pos', ↓reduceIte] at hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨remS, sa, hRS, hok⟩
    have ⟨hA3a, hSt3a⟩ := kernel_legCloseCapU64_spec mData fSeller _ SIDE_LONG remS s3 sa (hSp3.mono (by omega)) hRS
    rw [bind_ok_iff] at hok; rcases hok with ⟨remB, sb, hRB, hok⟩
    have ⟨hAab, _⟩ := kernel_legCloseCapU64_spec mData fBuyer _ SIDE_SHORT remB sa sb ((hSt3a.room_after (need := 2168) hSp3).mono (by omega)) hRB
    have hA0b : AccMemUnchanged s sb := (hA03.trans hA3a).trans hAab
    by_cases hS : remS > 0
    · simp only [hS, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, _, hWc, hok⟩
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, _, hWd, hok⟩
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, _, hTC, _⟩
      exact hTail2 hA0b hWc hWd hTC
    · simp only [hS, ↓reduceIte] at hok
      by_cases hB : remB > 0
      · simp only [hB, ↓reduceIte] at hok
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, _, hWc, hok⟩
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, _, hWd, hok⟩
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, _, hTC, _⟩
        exact hTail2 hA0b hWc hWd hTC
      · simp only [hB, ↓reduceIte] at hok
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, _, hWc, hok⟩
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, _, hWd, hok⟩
        exact hTail2 hA0b hWc hWd hok

/-- Lift `TradeCorePost` across a stack-only prefix `AccMemUnchanged s sa` + `StackStep s sa n0`. -/
private theorem tradeCorePost_pre_accMem {dData mData fLData fSData : Ptr} {n0 n1 : Nat}
    {mode : UInt8} {qty execPrice : Nat} {allowWide : UInt8} {s sa s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hAcc : AccMemUnchanged s sa) (hSt0 : StackStep s sa n0)
    (hPost : TradeCorePost dData mData fLData fSData n1 mode qty execPrice allowWide sa s') :
    TradeCoreCorePost dData mData fLData fSData (n0 + n1) s s' ∧
    TradeCoreCapPost mData fLData fSData mode qty execPrice allowWide s s' := by
  have hCore : TradeCoreCorePost dData mData fLData fSData (n0 + n1) s s' :=
    (TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hAcc hSt0).trans hPost.core
  have hM : memEqOutside sa.mem s.mem (MemStackOr (fun _ => False)) := memEqOutside_weaken hAcc fun _ h => Or.inl h
  have hMR64 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sa.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho =>
    hm.memEqOutside_readU64 ho hM (fun _ _ h => h)
  have hPflCap : ∀ {fX : Ptr}, PflPtrValid fX → svmPflTotalCap fX sa = svmPflTotalCap fX s := fun {fX} hf => by
    unfold svmPflTotalCap
    rw [hf.memEqOutside_readU64 (by decide) hM (fun _ _ h => h),
        hf.memEqOutside_readU64 (by decide) hM (fun _ _ h => h)]
  have hPflCl : ∀ {fX : Ptr}, PflPtrValid fX → (SvmPflLegsClean fX s → SvmPflLegsClean fX sa) := fun {fX} hf hCl j hj hAct hRaw => by
    have hLpV := legPtrAt_spanValid hf hj
    have hA : sa.readU8 (Program.legPtrAt fX j + LegOff.active) = s.readU8 (Program.legPtrAt fX j + LegOff.active) :=
      hLpV.memEqOutside_readU8 (by decide) hM (fun h => h)
    have hS : sa.readU8 (Program.legPtrAt fX j + LegOff.side) = s.readU8 (Program.legPtrAt fX j + LegOff.side) :=
      hLpV.memEqOutside_readU8 (by decide) hM (fun h => h)
    have hR : sa.readU64 (Program.legPtrAt fX j + LegOff.rawBasis) = s.readU64 (Program.legPtrAt fX j + LegOff.rawBasis) :=
      hLpV.memEqOutside_readU64 (by decide) hM (fun _ _ h => h)
    rw [hS]; exact hCl j hj (by rw [← hA]; exact hAct) (by rw [← hR]; exact hRaw)
  have hPflLoss : ∀ {fX : Ptr}, PflPtrValid fX → svmPflMktLossSum mData fX sa = svmPflMktLossSum mData fX s := fun {fX} hf => by
    apply svmPflMktLossSum_eq_of_slots; intro j hj
    have hLpV := legPtrAt_spanValid hf hj
    exact svmLegLossAt_eq_of_fields (hMR64 MktOff.marketId (by decide)) (hMR64 MktOff.kLong (by decide)) (hMR64 MktOff.kShort (by decide))
      (hLpV.memEqOutside_readU8 (by decide) hM (fun h => h))
      (hLpV.memEqOutside_readU8 (by decide) hM (fun h => h))
      (hLpV.memEqOutside_readU64 (by decide) hM (fun _ _ h => h))
      (hLpV.memEqOutside_readU64 (by decide) hM (fun _ _ h => h))
      (hLpV.memEqOutside_readU64 (by decide) hM (fun _ _ h => h))
  refine ⟨hCore, ?_⟩
  rcases hPost.cap with ⟨h1, h2, h3, h4, h5, sL, sS, fL, fS, spL, spS, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩
  rw [hMR64 MktOff.markPrice (by decide), hMR64 MktOff.maxMoveBps (by decide)] at h3
  rw [hMR64 MktOff.markPrice (by decide), hMR64 MktOff.tradeFeeBps (by decide)] at c1 c2
  rw [hMR64 MktOff.rewardAccrued (by decide)] at c3
  rw [hMR64 MktOff.markPrice (by decide)] at c4
  rw [hPflCap hfL] at c5; rw [hPflCap hfS] at c6
  rw [hPflLoss hfL] at c7 c9; rw [hPflLoss hfS] at c8 c10
  exact ⟨h1, h2, h3, fun hc => h4 (hPflCl hfL hc), fun hc => h5 (hPflCl hfS hc),
    sL, sS, fL, fS, spL, spS, c1, c2, c3, c4, c5, c6,
    fun h => c7 (h.elim Or.inl (fun hc => Or.inr (hPflCl hfL hc))),
    fun h => c8 (h.elim Or.inl (fun hc => Or.inr (hPflCl hfS hc))),
    fun hc => c9 (hPflCl hfL hc), fun hc => c10 (hPflCl hfS hc)⟩

private theorem pflMutableFootprint_disj_frozen {fData : Ptr} {i : Nat}
    (hf : PflPtrValid fData) (hi : i < PflOff.size.toNat)
    (hF : PflBirthFrozenOff i ∨ (PflOff.matcherCtx.toNat ≤ i ∧ i < PflOff.matcherCtx.toNat + 32)) :
    ¬ PflMutableFootprint fData (fData + UInt64.ofNat i) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
  rintro (h | h | h | h | h | h)
  · exact byte_not_inSpan_field hf (by decide) hi (by
      have : PflOff.legCount.toNat = 4 := rfl; have : PflOff.matcherCtx.toNat = 112 := rfl
      rcases hF with h1' | h2'; unfold PflBirthFrozenOff at h1'; omega; omega) h
  · exact byte_not_inSpan_field hf (by decide) hi (by
      have : PflOff.totalLockedMm.toNat = 16 := rfl; have : PflOff.matcherCtx.toNat = 112 := rfl
      rcases hF with h1' | h2'; unfold PflBirthFrozenOff at h1'; omega; omega) h
  · exact byte_not_inSpan_field hf (by decide) hi (by
      have : PflOff.capital.toNat = 88 := rfl; have : PflOff.matcherCtx.toNat = 112 := rfl
      rcases hF with h1' | h2'; unfold PflBirthFrozenOff at h1'; omega; omega) h
  · exact byte_not_inSpan_field hf (by decide) hi (by
      have : PflOff.totalMm.toNat = 96 := rfl; have : PflOff.matcherCtx.toNat = 112 := rfl
      rcases hF with h1' | h2'; unfold PflBirthFrozenOff at h1'; omega; omega) h
  · exact byte_not_inSpan_field hf (by decide) hi (by
      have : PflOff.totalIm.toNat = 104 := rfl; have : PflOff.matcherCtx.toNat = 112 := rfl
      rcases hF with h1' | h2'; unfold PflBirthFrozenOff at h1'; omega; omega) h
  · exact byte_not_inSpan_field hf (by decide) hi (by
      have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.matcherCtx.toNat = 112 := rfl
      rcases hF with h1' | h2'; unfold PflBirthFrozenOff at h1'; omega; omega) h

/-- Byte-exclusion helpers for `TradeCoreFootprint` on all 4 touched accounts (`dex`, `mkt`, `pflL`, `pflS`). -/
private theorem tradeCoreW_disj
    {dData mData fLData fSData : Ptr}
    (hdV : DexPtrValid dData) (hmV : MktPtrValid mData) (hfLV : PflPtrValid fLData) (hfSV : PflPtrValid fSData)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjDL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDisjDS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hDisjML : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hDisjMS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hDisjLS : spansDisjoint fLData PflOff.size fSData PflOff.size) :
    (∀ i, i < DexOff.size.toNat → i < 96 → ¬ TradeCoreFootprint dData mData fLData fSData (dData + UInt64.ofNat i)) ∧
    (∀ i, i < MktOff.size.toNat → i ≠ 5 → (i < 120 ∨ 128 ≤ i) → (i < 176 ∨ 200 ≤ i) →
      (i < 208 ∨ 256 ≤ i) → (i < 288 ∨ 296 ≤ i) → (i < 304 ∨ 312 ≤ i) → (i < 352 ∨ 368 ≤ i) →
      ¬ TradeCoreFootprint dData mData fLData fSData (mData + UInt64.ofNat i)) ∧
    (∀ i, i < PflOff.size.toNat →
      (PflBirthFrozenOff i ∨ (PflOff.matcherCtx.toNat ≤ i ∧ i < PflOff.matcherCtx.toNat + 32)) →
      ¬ TradeCoreFootprint dData mData fLData fSData (fLData + UInt64.ofNat i)) ∧
    (∀ i, i < PflOff.size.toNat →
      (PflBirthFrozenOff i ∨ (PflOff.matcherCtx.toNat ≤ i ∧ i < PflOff.matcherCtx.toNat + 32)) →
      ¬ TradeCoreFootprint dData mData fLData fSData (fSData + UInt64.ofNat i)) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
  have hSplit : ∀ {x}, TradeCoreFootprint dData mData fLData fSData x →
      inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨
      PflMutableFootprint fLData x ∨ PflMutableFootprint fSData x := fun {x} hW => by
    rcases hW with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inl (hdV.inSpan_sub (by decide) h)
    · exact Or.inr (Or.inl (hmV.inSpan_sub (by decide) h))
    · exact Or.inr (Or.inl (hmV.inSpan_sub (by decide) h))
    · exact Or.inl (hdV.inSpan_sub (by decide) h)
    · exact Or.inl (hdV.inSpan_sub (by decide) h)
    · exact Or.inl (hdV.inSpan_sub (by decide) h)
    · exact Or.inr (Or.inl (hmV.inSpan_sub (by decide) h))
    · exact Or.inr (Or.inl (hmV.inSpan_sub (by decide) h))
    · exact Or.inr (Or.inl (hmV.inSpan_sub (by decide) h))
    · exact Or.inr (Or.inl (hmV.inSpan_sub (by decide) h))
    · exact Or.inr (Or.inl (hmV.inSpan_sub (by decide) h))
    · exact Or.inr (Or.inl (hmV.inSpan_sub (by decide) h))
    · exact Or.inr (Or.inl (hmV.inSpan_sub (by decide) h))
    · exact Or.inr (Or.inl (hmV.inSpan_sub (by decide) h))
    · exact Or.inr (Or.inl (hmV.inSpan_sub (by decide) h))
    · exact Or.inr (Or.inl (hmV.inSpan_sub (by decide) h))
    · exact Or.inr (Or.inl (hmV.inSpan_sub (by decide) h))
    · exact Or.inr (Or.inl (hmV.inSpan_sub (by decide) h))
    · exact Or.inr (Or.inl (hmV.inSpan_sub (by decide) h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi h96 hW
    rcases hW with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact byte_not_inSpan_field hdV (by decide) hi (by have : DexOff.totalInsurance.toNat = 104 := rfl; omega) h
    · exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_field hdV (by decide) hi (by have : DexOff.totalCapital.toNat = 96 := rfl; omega) h
    · exact byte_not_inSpan_field hdV (by decide) hi (by have : DexOff.totalResidual.toNat = 112 := rfl; omega) h
    · exact byte_not_inSpan_field hdV (by decide) hi (by have : DexOff.totalRewards.toNat = 120 := rfl; omega) h
    · exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hdV hi hDisjDM.symm (hmV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hdV hi hDisjDL.symm (h.subset_pfl hfLV)
    · exact byte_not_inSpan_other hdV hi hDisjDS.symm (h.subset_pfl hfSV)
  · intro i hi h5 h120 h176 h208 h288 h304 h352 hW
    rcases hW with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact byte_not_inSpan_other hmV hi hDisjDM (hdV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.insurance.toNat = 184 := rfl; omega) h
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.insFronted.toNat = 360 := rfl; omega) h
    · exact byte_not_inSpan_other hmV hi hDisjDM (hdV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hmV hi hDisjDM (hdV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_other hmV hi hDisjDM (hdV.inSpan_sub (by decide) h)
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.realizedPool.toNat = 176 := rfl; omega) h
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.totalPosPnl.toNat = 192 := rfl; omega) h
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.oiLong.toNat = 208 := rfl; omega) h
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.oiShort.toNat = 216 := rfl; omega) h
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.rawBasisLong.toNat = 224 := rfl; omega) h
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.rawBasisShort.toNat = 232 := rfl; omega) h
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.adlLong.toNat = 240 := rfl; omega) h
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.adlShort.toNat = 248 := rfl; omega) h
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.activeLegs.toNat = 288 := rfl; omega) h
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.rewardAccrued.toNat = 304 := rfl; omega) h
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.deficitMode.toNat = 5 := rfl; omega) h
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.lastRampSlot.toNat = 120 := rfl; omega) h
    · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.premiumEwma.toNat = 352 := rfl; omega) h
    · exact byte_not_inSpan_other hmV hi hDisjML.symm (h.subset_pfl hfLV)
    · exact byte_not_inSpan_other hmV hi hDisjMS.symm (h.subset_pfl hfSV)
  · intro i hi hF hW
    rcases hSplit hW with h | h | h | h
    · exact byte_not_inSpan_other hfLV hi hDisjDL h
    · exact byte_not_inSpan_other hfLV hi hDisjML h
    · exact pflMutableFootprint_disj_frozen hfLV hi hF h
    · exact byte_not_inSpan_other hfLV hi hDisjLS.symm (h.subset_pfl hfSV)
  · intro i hi hF hW
    rcases hSplit hW with h | h | h | h
    · exact byte_not_inSpan_other hfSV hi hDisjDS h
    · exact byte_not_inSpan_other hfSV hi hDisjMS h
    · exact byte_not_inSpan_other hfSV hi hDisjLS (h.subset_pfl hfLV)
    · exact pflMutableFootprint_disj_frozen hfSV hi hF h

private theorem mkt_frozen_not_trade_mut {i : Nat} (h : MktBirthFrozenOff i) :
    i ≠ 5 ∧ (i < 120 ∨ 128 ≤ i) ∧ (i < 176 ∨ 200 ≤ i) ∧ (i < 208 ∨ 256 ≤ i) ∧
    (i < 288 ∨ 296 ≤ i) ∧ (i < 304 ∨ 312 ≤ i) ∧ (i < 352 ∨ 368 ≤ i) := by
  unfold MktBirthFrozenOff at h; omega

/-- Helper for Op 11 (`handleTrade`): peels `mode`/`qty`/`execPrice`/trailing-cursor/stack-args
    setup and dispatches `tradeNettedCore` (`mode = 4`) vs `tradeCore` (`mode ∈ {0,1,2,3}`). -/
private theorem trade_setup_and_dispatch_spec
    (input mktPtr ownSRawPtr ixPtr ixLen pidPtr dData mData fLData fSData : Ptr)
    (sPre sPost : SvmState)
    (hdV : DexPtrValid dData) (hmV : MktPtrValid mData) (hfLV : PflPtrValid fLData) (hfSV : PflPtrValid fSData)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjDL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDisjDS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hDisjML : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hDisjMS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hDisjLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSpPre : StackRoom sPre 4096)
    (hBody : (do
      let mode ← loadU8 ixPtr 1
      let qty  ← loadU64 ixPtr 2
      let execPrice ← if ixLen >= 18 then loadU64 ixPtr 10 else pure 0
      SolanaM.require (execPrice <= MAX_PRICE) PErr.invalidParams
      let nAccs ← Input.numAccounts input
      let trailCnt := if nAccs > 6 then nAccs - 6 else 0
      let trailStart ← if trailCnt > 0 then AccountView.nextCursor ownSRawPtr else pure 0
      let mktArr ← stackAlloc 8
      storeU64 mktArr 0 mktPtr
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 pidPtr
      storeU64 freshCtx 8 mktArr
      storeU64 freshCtx 16 1
      storeU64 freshCtx 24 trailStart
      storeU64 freshCtx 32 trailCnt
      let args ← stackAlloc 40
      storeU64 args 0 (AccountView.keyPtr mktPtr)
      storeU64 args 8 mode.toUInt64
      storeU8  args 9 1
      storeU64 args 16 qty
      storeU64 args 24 execPrice
      storeU64 args 32 freshCtx
      if mode == 4 then
        Program.tradeNettedCore dData mData fLData fSData args
      else
        Program.tradeCore dData mData fLData fSData args) sPre = .ok () sPost) :
    ∃ (mode : UInt8) (qty execPrice : UInt64),
      0 < qty.toNat ∧
      (mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4) ∧
      sPre.readU8 (mData + MktOff.status) ≠ STATUS_RESOLVED ∧
      TradeCoreCorePost dData mData fLData fSData 2320 sPre sPost ∧
      TradeCoreCapPost mData fLData fSData mode qty.toNat execPrice.toNat 1 sPre sPost := by
  have hR25 := bind_loadU8_ok hBody
  have hR26 := bind_loadU64_ok hR25
  let mode := sPre.readU8 (ixPtr + 1)
  let qty  := sPre.readU64 (ixPtr + 2)
  rcases do_if_val_jp_ok hR26 with ⟨execPrice, sEP, hEP, hR27⟩
  have hsEP : sEP = sPre := by
    rcases ite_sol_cases hEP with h | h
    · rw [loadU64_ok_iff] at h; exact h.2
    · rw [pure_ok_iff] at h; exact h.2
  subst sEP
  rcases bind_require_ok hR27 with ⟨_, hR28⟩
  rw [bind_ok_iff] at hR28; rcases hR28 with ⟨nAccs, sNA, hNA, hR29⟩
  have hsNA : sNA = sPre := by unfold Input.numAccounts rawLoadU64 at hNA; cases hNA; rfl
  subst sNA
  rcases do_if_val_jp_ok hR29 with ⟨trailStart, sTS, hTS, hR30⟩
  have hsTS : sTS = sPre := by
    rcases ite_sol_cases hTS with h | h
    · exact PureM.nextCursor _ sPre trailStart sTS h
    · rw [pure_ok_iff] at h; exact h.2
  subst sTS
  have hStackWrite : ∀ (base off w : UInt64) (sz : Nat),
      base.toNat + sz ≤ STACK_MEM_HI.toNat → off.toNat + w.toNat ≤ sz → 0 < w.toNat →
      ∀ x : UInt64, inSpan (base + off) w x → x.toNat < STACK_MEM_HI.toNat := by
    intro base off w sz hSub hFit hw x hx
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    have hAdd : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    unfold inSpan at hx; rw [hAdd] at hx; omega
  have hStackStore64 : ∀ (base off v : UInt64) (sz : Nat) (st : SvmState),
      base.toNat + sz ≤ STACK_MEM_HI.toNat → off.toNat + 8 ≤ sz →
      AccMemUnchanged st (st.writeU64 (base + off) v) := by
    intro base off v sz st hSub hFit x hx
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    have hNW : (base + off).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega)]; omega
    exact mem_writeU64_outside_span st (base + off) x v hNW fun hin => hx (hStackWrite base off 8 sz hSub hFit (by decide) x hin)
  have hStackStore8 : ∀ (base off : UInt64) (v : UInt8) (sz : Nat) (st : SvmState),
      base.toNat + sz ≤ STACK_MEM_HI.toNat → off.toNat + 1 ≤ sz →
      AccMemUnchanged st (st.writeU8 (base + off) v) := by
    intro base off v sz st hSub hFit x hx
    exact mem_writeU8_outside st (base + off) x v fun hin => hx (hStackWrite base off 1 sz hSub hFit (by decide) x hin)
  have h8u : (8 : UInt64).toNat = 8 := rfl
  have h40u : (40 : UInt64).toNat = 40 := rfl
  have hAlign8  : ((8  : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 8  := by decide
  have hAlign40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  rw [bind_ok_iff] at hR30; rcases hR30 with ⟨mktArr, sM1, hAl1, hR31⟩
  rw [stackAlloc_ok_iff] at hAl1; rcases hAl1 with ⟨hMktArrEq, hsM1⟩; rw [hAlign8] at hMktArrEq
  have hGePre8 : (8 : UInt64).toNat ≤ sPre.stackSp.toNat := by have := hSpPre.1; omega
  have hMktArr8 : mktArr.toNat + 8 ≤ STACK_MEM_HI.toNat := by
    rw [hMktArrEq, u64_sub_toNat_noWrap hGePre8, h8u]; have := hSpPre.1; have := hSpPre.2; omega
  rw [bind_ok_iff] at hR31; rcases hR31 with ⟨_, sM2, hStM0, hR32⟩; rw [storeU64_ok_iff] at hStM0
  rw [bind_ok_iff] at hR32; rcases hR32 with ⟨freshCtx, sF0, hAl2, hR33⟩
  rw [stackAlloc_ok_iff] at hAl2; rcases hAl2 with ⟨hFreshEq, hsF0⟩; rw [hAlign40] at hFreshEq
  have hSpM2 : StackRoom sM2 4088 := by
    have hEqSp : sM2.stackSp = sPre.stackSp - 8 := by rw [hStM0, hsM1]; simp only [writeU64_stackSp]; exact hMktArrEq
    exact ⟨by rw [hEqSp, u64_sub_toNat_noWrap hGePre8, h8u]; have := hSpPre.1; omega,
           by rw [hEqSp, u64_sub_toNat_noWrap hGePre8, h8u]; have := hSpPre.2; omega⟩
  have hGeM2_40 : (40 : UInt64).toNat ≤ sM2.stackSp.toNat := by have := hSpM2.1; omega
  have hFresh40 : freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    rw [hFreshEq, u64_sub_toNat_noWrap hGeM2_40, h40u]; have := hSpM2.1; have := hSpM2.2; omega
  rw [bind_ok_iff] at hR33; rcases hR33 with ⟨_, sF1, hStF0, hR34⟩; rw [storeU64_ok_iff] at hStF0
  rw [bind_ok_iff] at hR34; rcases hR34 with ⟨_, sF2, hStF1, hR35⟩; rw [storeU64_ok_iff] at hStF1
  rw [bind_ok_iff] at hR35; rcases hR35 with ⟨_, sF3, hStF2, hR36⟩; rw [storeU64_ok_iff] at hStF2
  rw [bind_ok_iff] at hR36; rcases hR36 with ⟨_, sF4, hStF3, hR37⟩; rw [storeU64_ok_iff] at hStF3
  rw [bind_ok_iff] at hR37; rcases hR37 with ⟨_, sF5, hStF4, hR38⟩; rw [storeU64_ok_iff] at hStF4
  rw [bind_ok_iff] at hR38; rcases hR38 with ⟨args, sA0, hAl3, hR39⟩
  rw [stackAlloc_ok_iff] at hAl3; rcases hAl3 with ⟨hArgsEq, hsA0⟩; rw [hAlign40] at hArgsEq
  have hSpF5 : StackRoom sF5 4048 := by
    have hEqSp : sF5.stackSp = sM2.stackSp - 40 := by
      rw [hStF4, hStF3, hStF2, hStF1, hStF0, hsF0]; simp only [writeU64_stackSp]; exact hFreshEq
    exact ⟨by rw [hEqSp, u64_sub_toNat_noWrap hGeM2_40, h40u]; have := hSpM2.1; omega,
           by rw [hEqSp, u64_sub_toNat_noWrap hGeM2_40, h40u]; have := hSpM2.2; omega⟩
  have hGeF5_40 : (40 : UInt64).toNat ≤ sF5.stackSp.toNat := by have := hSpF5.1; omega
  have hArgs40 : args.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    rw [hArgsEq, u64_sub_toNat_noWrap hGeF5_40, h40u]; have := hSpF5.1; have := hSpF5.2; omega
  rw [bind_ok_iff] at hR39; rcases hR39 with ⟨_, sA1, hStA0, hR40⟩; rw [storeU64_ok_iff] at hStA0
  rw [bind_ok_iff] at hR40; rcases hR40 with ⟨_, sA2, hStA1, hR41⟩; rw [storeU64_ok_iff] at hStA1
  rw [bind_ok_iff] at hR41; rcases hR41 with ⟨_, sA3, hStA2, hR42⟩; rw [storeU8_ok_iff] at hStA2
  rw [bind_ok_iff] at hR42; rcases hR42 with ⟨_, sA4, hStA3, hR43⟩; rw [storeU64_ok_iff] at hStA3
  rw [bind_ok_iff] at hR43; rcases hR43 with ⟨_, sA5, hStA4, hR44⟩; rw [storeU64_ok_iff] at hStA4
  rw [bind_ok_iff] at hR44; rcases hR44 with ⟨_, sArgs, hStA5, hCore⟩; rw [storeU64_ok_iff] at hStA5
  have hAccArgs : AccMemUnchanged sPre sArgs := by
    have h01 : AccMemUnchanged sPre sM1 := fun _ _ => by rw [hsM1]
    have h12 : AccMemUnchanged sM1 sM2 := by rw [hStM0]; exact hStackStore64 mktArr 0 _ 8 sM1 hMktArr8 (by decide)
    have h2f : AccMemUnchanged sM2 sF0 := fun _ _ => by rw [hsF0]
    have hf1 : AccMemUnchanged sF0 sF1 := by rw [hStF0]; exact hStackStore64 freshCtx 0 _ 40 sF0 hFresh40 (by decide)
    have hf2 : AccMemUnchanged sF1 sF2 := by rw [hStF1]; exact hStackStore64 freshCtx 8 _ 40 sF1 hFresh40 (by decide)
    have hf3 : AccMemUnchanged sF2 sF3 := by rw [hStF2]; exact hStackStore64 freshCtx 16 _ 40 sF2 hFresh40 (by decide)
    have hf4 : AccMemUnchanged sF3 sF4 := by rw [hStF3]; exact hStackStore64 freshCtx 24 _ 40 sF3 hFresh40 (by decide)
    have hf5 : AccMemUnchanged sF4 sF5 := by rw [hStF4]; exact hStackStore64 freshCtx 32 _ 40 sF4 hFresh40 (by decide)
    have h5a : AccMemUnchanged sF5 sA0 := fun _ _ => by rw [hsA0]
    have ha1 : AccMemUnchanged sA0 sA1 := by rw [hStA0]; exact hStackStore64 args 0 _ 40 sA0 hArgs40 (by decide)
    have ha2 : AccMemUnchanged sA1 sA2 := by rw [hStA1]; exact hStackStore64 args 8 _ 40 sA1 hArgs40 (by decide)
    have ha3 : AccMemUnchanged sA2 sA3 := by rw [hStA2]; exact hStackStore8 args 9 _ 40 sA2 hArgs40 (by decide)
    have ha4 : AccMemUnchanged sA3 sA4 := by rw [hStA3]; exact hStackStore64 args 16 _ 40 sA3 hArgs40 (by decide)
    have ha5 : AccMemUnchanged sA4 sA5 := by rw [hStA4]; exact hStackStore64 args 24 _ 40 sA4 hArgs40 (by decide)
    have ha6 : AccMemUnchanged sA5 sArgs := by rw [hStA5]; exact hStackStore64 args 32 _ 40 sA5 hArgs40 (by decide)
    exact (((((((((((((h01.trans h12).trans h2f).trans hf1).trans hf2).trans hf3).trans hf4).trans hf5).trans h5a).trans ha1).trans ha2).trans ha3).trans ha4).trans ha5).trans ha6
  have hSpArgs : StackRoom sArgs 4008 := by
    have hEqSp : sArgs.stackSp = sF5.stackSp - 40 := by
      rw [hStA5, hStA4, hStA3, hStA2, hStA1, hStA0, hsA0]; simp only [writeU64_stackSp, writeU8_stackSp]; exact hArgsEq
    exact ⟨by rw [hEqSp, u64_sub_toNat_noWrap hGeF5_40, h40u]; have := hSpF5.1; omega,
           by rw [hEqSp, u64_sub_toNat_noWrap hGeF5_40, h40u]; have := hSpF5.2; omega⟩
  have hArgsNW : ∀ o : UInt64, o.toNat + 8 ≤ 40 → (args + o).toNat = args.toNat + o.toNat ∧ (args + o).toNat + 8 ≤ 2 ^ 64 := by
    intro o ho; have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    have h1 : (args + o).toNat = args.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    exact ⟨h1, by omega⟩
  have hArgsDisj : ∀ o1 w1 o2 w2 : UInt64, o1.toNat + w1.toNat ≤ 40 → o2.toNat + w2.toNat ≤ 40 →
      (o1.toNat + w1.toNat ≤ o2.toNat ∨ o2.toNat + w2.toNat ≤ o1.toNat) →
      ∀ x, inSpan (args + o1) w1 x → ¬ inSpan (args + o2) w2 x := by
    intro o1 w1 o2 w2 h1 h2 hd x hx1 hx2
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    have ha1 : (args + o1).toNat = args.toNat + o1.toNat := u64_add_toNat_noWrap (by omega)
    have ha2 : (args + o2).toNat = args.toNat + o2.toNat := u64_add_toNat_noWrap (by omega)
    unfold inSpan at hx1 hx2; rw [ha1] at hx1; rw [ha2] at hx2; omega
  have hArgsQty : sArgs.readU64 (args + 16) = qty := by
    have hEq := readU64_eq_of_memEqRange (s1 := sArgs) (s2 := sA4) (hArgsNW 16 (by decide)).2 fun x hx => by
      rw [hStA5, mem_writeU64_outside_span _ _ x _ (hArgsNW 32 (by decide)).2 (hArgsDisj 16 8 32 8 (by decide) (by decide) (by decide) x hx),
          hStA4, mem_writeU64_outside_span _ _ x _ (hArgsNW 24 (by decide)).2 (hArgsDisj 16 8 24 8 (by decide) (by decide) (by decide) x hx)]
    rw [hEq, hStA3, SvmState.readU64_writeU64_same]
  have hArgsExec : sArgs.readU64 (args + 24) = execPrice := by
    have hEq := readU64_eq_of_memEqRange (s1 := sArgs) (s2 := sA5) (hArgsNW 24 (by decide)).2 fun x hx => by
      rw [hStA5, mem_writeU64_outside_span _ _ x _ (hArgsNW 32 (by decide)).2 (hArgsDisj 24 8 32 8 (by decide) (by decide) (by decide) x hx)]
    rw [hEq, hStA4, SvmState.readU64_writeU64_same]
  have hArgsAllow : sArgs.readU8 (args + 9) = 1 := by
    change sArgs.mem (args + 9) = 1
    rw [hStA5, mem_writeU64_outside_span _ _ _ _ (hArgsNW 32 (by decide)).2 (hArgsDisj 9 1 32 8 (by decide) (by decide) (by decide) _ (inSpan_self_one _)),
        hStA4, mem_writeU64_outside_span _ _ _ _ (hArgsNW 24 (by decide)).2 (hArgsDisj 9 1 24 8 (by decide) (by decide) (by decide) _ (inSpan_self_one _)),
        hStA3, mem_writeU64_outside_span _ _ _ _ (hArgsNW 16 (by decide)).2 (hArgsDisj 9 1 16 8 (by decide) (by decide) (by decide) _ (inSpan_self_one _)),
        hStA2, mem_writeU8_same]
  have hArgsMode : sArgs.readU8 (args + 8) = mode := by
    have hEq : sArgs.readU8 (args + 8) = sA2.readU8 (args + 8) := by
      change sArgs.mem (args + 8) = sA2.mem (args + 8)
      rw [hStA5, mem_writeU64_outside_span _ _ _ _ (hArgsNW 32 (by decide)).2 (hArgsDisj 8 1 32 8 (by decide) (by decide) (by decide) _ (inSpan_self_one _)),
          hStA4, mem_writeU64_outside_span _ _ _ _ (hArgsNW 24 (by decide)).2 (hArgsDisj 8 1 24 8 (by decide) (by decide) (by decide) _ (inSpan_self_one _)),
          hStA3, mem_writeU64_outside_span _ _ _ _ (hArgsNW 16 (by decide)).2 (hArgsDisj 8 1 16 8 (by decide) (by decide) (by decide) _ (inSpan_self_one _)),
          hStA2, mem_writeU8_ne _ _ _ _ fun hEq' => hArgsDisj 8 1 9 1 (by decide) (by decide) (by decide) _ (inSpan_self_one _) (by rw [← hEq']; exact inSpan_self_one _)]
    rw [hEq, hStA1, readU8_writeU64_same_b sA1 (args + 8) mode.toUInt64 (hArgsNW 8 (by decide)).2]
    exact UInt8.toNat_inj.mp (by rw [UInt64.toNat_toUInt8, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt mode.toNat_lt])
  have hCoreRes :
      sArgs.readU8 (mData + MktOff.status) ≠ STATUS_RESOLVED ∧
      TradeCorePost dData mData fLData fSData 2232 mode qty.toNat execPrice.toNat 1 sArgs sPost := by
    by_cases hM4 : (mode == 4) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hM4)] at hCore
      have hM4Eq : mode = 4 := beq_iff_eq.mp hM4
      have hPost := kernel_tradeNettedCore_spec dData mData fLData fSData args sArgs sPost
        hdV hmV hfLV hfSV hDisjDM hDisjDL hDisjDS hDisjML hDisjMS hDisjLS (hSpArgs.mono (by omega)) hCore
      have hNotRes := tradeNettedCore_status_ne_resolved dData mData fLData fSData args sArgs sPost
        hmV (hSpArgs.mono (by omega)) hCore
      rw [hArgsQty, hArgsExec, hArgsAllow] at hPost
      exact ⟨hNotRes, by rw [hM4Eq]; exact hPost⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hM4)] at hCore
      have hPost := kernel_tradeCore_spec dData mData fLData fSData args sArgs sPost
        hdV hmV hfLV hfSV hDisjDM hDisjDL hDisjDS hDisjML hDisjMS hDisjLS (hSpArgs.mono (by omega)) hCore
      have hNotRes := tradeCore_status_ne_resolved dData mData fLData fSData args sArgs sPost hCore
      rw [hArgsMode, hArgsQty, hArgsExec, hArgsAllow] at hPost
      exact ⟨hNotRes, hPost.mono (by omega)⟩
  rcases hCoreRes with ⟨hNotResArgs, hPostArgs⟩
  have hStPreArgs : StackStep sPre sArgs 88 := by
    have hEqSp : sArgs.stackSp.toNat + 88 = sPre.stackSp.toNat := by
      have hSp1 : sM2.stackSp = sPre.stackSp - 8 := by rw [hStM0, hsM1]; exact hMktArrEq
      have hSp2 : sF5.stackSp = sM2.stackSp - 40 := by rw [hStF4, hStF3, hStF2, hStF1, hStF0, hsF0]; exact hFreshEq
      have hSp3 : sArgs.stackSp = sF5.stackSp - 40 := by rw [hStA5, hStA4, hStA3, hStA2, hStA1, hStA0, hsA0]; exact hArgsEq
      rw [hSp3, u64_sub_toNat_noWrap hGeF5_40, hSp2, u64_sub_toNat_noWrap hGeM2_40, hSp1, u64_sub_toNat_noWrap hGePre8, h40u, h8u]
      have := hSpPre.1; have := hSpM2.1; have := hSpF5.1; omega
    exact ⟨by omega, by omega⟩
  have ⟨hCore, hCap⟩ := tradeCorePost_pre_accMem hdV hmV hfLV hfSV hDisjDL hDisjDS hDisjML hDisjMS hAccArgs hStPreArgs hPostArgs
  have hNotResPre : sPre.readU8 (mData + MktOff.status) ≠ STATUS_RESOLVED := by
    have hEq : sArgs.readU8 (mData + MktOff.status) = sPre.readU8 (mData + MktOff.status) :=
      hAccArgs (mData + MktOff.status) (by have := hmV.off_noWrap (off := MktOff.status) (w := 1) (by decide) (by decide); have := hmV.1; omega)
    rw [← hEq]; exact hNotResArgs
  exact ⟨mode, qty, execPrice, hCap.1, hCap.2.1, hNotResPre, hCore.mono (by omega), hCap⟩

/-- Pure SVM-to-chain portfolio bridge: equates `svmPflTotalCap`, `SvmPflLegsClean`, and
    `svmPflMktLossSum` to `acctPflTotalCap`, `PflLegsClean`, and `acctPflMktLossSum`. -/
private theorem pfl_svm_chain_bridge (s : SvmState) (fD : Ptr) (a1 : ChainAcct)
    (hf : PflPtrValid fD)
    (hRd8 : ∀ o : Nat, o < 976 → s.readU8 (fD + UInt64.ofNat o) = byteArrayRead a1.data o)
    (hRd64 : ∀ o : Nat, o + 8 ≤ 976 → s.readU64 (fD + UInt64.ofNat o) = byteArrayReadU64 a1.data o) :
    svmPflTotalCap fD s = acctPflTotalCap a1 ∧
    (PflLegsClean a1 → SvmPflLegsClean fD s) ∧
    (∀ (mD : Ptr) (m1 : ChainAcct),
      s.readU64 (mD + MktOff.marketId) = acctMktMarketId m1 →
      s.readU64 (mD + MktOff.kLong) = acctMktKLong m1 →
      s.readU64 (mD + MktOff.kShort) = acctMktKShort m1 →
      svmPflMktLossSum mD fD s = acctPflMktLossSum m1 a1) := by
  have hLegPtr : ∀ (i : UInt64) (_ : i.toNat < 8) (o : UInt64) (_ : o.toNat ≤ 104),
      Program.legPtrAt fD i + o = fD + UInt64.ofNat (legOffNat i.toNat + o.toNat) := fun i hi o ho => by
    have hLP := legPtrAt_toNat hf hi
    have hPflSz : PflOff.size.toNat = 976 := rfl
    have hLegOff : legOffNat i.toNat = 144 + i.toNat * 104 := rfl
    apply UInt64.toNat_inj.mp
    rw [u64_add_toNat_noWrap (by rw [hLP]; have := hf.2; omega), hLP,
        u64_add_ofNat_toNat_noWrap (by have := hf.2; omega), hLegOff]; omega
  have hLegRd8 : ∀ (i : UInt64) (_ : i.toNat < 8) (o : UInt64) (_ : o.toNat < 104),
      s.readU8 (Program.legPtrAt fD i + o) = byteArrayRead a1.data (legOffNat i.toNat + o.toNat) := fun i hi o ho => by
    have hLegOff : legOffNat i.toNat = 144 + i.toNat * 104 := rfl
    rw [hLegPtr i hi o (by omega)]; exact hRd8 _ (by rw [hLegOff]; omega)
  have hLegRd64 : ∀ (i : UInt64) (_ : i.toNat < 8) (o : UInt64) (_ : o.toNat + 8 ≤ 104),
      s.readU64 (Program.legPtrAt fD i + o) = byteArrayReadU64 a1.data (legOffNat i.toNat + o.toNat) := fun i hi o ho => by
    have hLegOff : legOffNat i.toNat = 144 + i.toNat * 104 := rfl
    rw [hLegPtr i hi o (by omega)]; exact hRd64 _ (by rw [hLegOff]; omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold svmPflTotalCap acctPflTotalCap acctPflCapital acctPflTotalLockedMm
    have hC : s.readU64 (fD + PflOff.capital) = byteArrayReadU64 a1.data PflOff.capital.toNat := hRd64 88 (by decide)
    have hL : s.readU64 (fD + PflOff.totalLockedMm) = byteArrayReadU64 a1.data PflOff.totalLockedMm.toNat := hRd64 16 (by decide)
    rw [hC, hL]
  · intro hClean i hi hAct hRaw
    rw [hLegRd8 i hi LegOff.active (by decide)] at hAct
    rw [hLegRd64 i hi LegOff.rawBasis (by decide)] at hRaw
    rw [hLegRd8 i hi LegOff.side (by decide)]
    exact hClean i.toNat hi hAct hRaw
  · intro mD m1 hMidM hKLM hKSM
    have hSlotEq : ∀ (i : UInt64) (_ : i.toNat < 8), svmLegLossAt mD fD i s = acctLegSettleLoss m1 a1 i.toNat := fun i hi => by
      unfold svmLegLossAt acctLegSettleLoss acctLegSide acctLegRawBasis acctLegEntryK acctLegActive acctLegMarketId
      dsimp only
      rw [hLegRd8 i hi LegOff.side (by decide), hLegRd64 i hi LegOff.rawBasis (by decide),
          hLegRd64 i hi LegOff.entryK (by decide), hLegRd8 i hi LegOff.active (by decide),
          hLegRd64 i hi LegOff.marketId (by decide), hMidM]
      by_cases hSide : byteArrayRead a1.data (legOffNat i.toNat + LegOff.side.toNat) = SIDE_LONG
      · simp only [hSide, beq_self_eq_true, ↓reduceIte]; rw [hKLM]
      · have hBeq : (byteArrayRead a1.data (legOffNat i.toNat + LegOff.side.toNat) == SIDE_LONG) = false := beq_false_of_ne hSide
        simp only [hSide, hBeq, Bool.false_eq_true, ↓reduceIte]; rw [hKSM]
    unfold svmPflMktLossSum acctPflMktLossSum
    rw [hSlotEq 0 (by decide), hSlotEq 1 (by decide), hSlotEq 2 (by decide), hSlotEq 3 (by decide),
        hSlotEq 4 (by decide), hSlotEq 5 (by decide), hSlotEq 6 (by decide), hSlotEq 7 (by decide)]; rfl

/-- Pure `Chain`-level `ChainStepSummary` assembler for Op 11 (`handleTrade`), decoupled from
    `serializeTx` / `SvmState` abbreviations for fast kernel typechecking. -/
private theorem trade_build_summary
    (df : DeploymentFacts) (c1 c2 : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (dKey mKey pLKey oLKey pSKey oSKey : Pubkey)
    (dAcct1 dAcct2 mAcct1 mAcct2 pLAcct1 pLAcct2 pSAcct1 pSAcct2 : ChainAcct)
    (mode : UInt8) (qty execPrice : UInt64)
    (hQtyPos : 0 < qty.toNat)
    (hModeValid : mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4)
    (hOwnLSig : oLKey ∈ signers) (hOwnSSig : oSKey ∈ signers)
    (hD1 : c1.accts dKey = some dAcct1) (hD2 : c2.accts dKey = some dAcct2)
    (hM1 : c1.accts mKey = some mAcct1) (hM2 : c2.accts mKey = some mAcct2)
    (hPL1 : c1.accts pLKey = some pLAcct1) (hPL2 : c2.accts pLKey = some pLAcct2)
    (hPS1 : c1.accts pSKey = some pSAcct1) (hPS2 : c2.accts pSKey = some pSAcct2)
    (hLiveD1 : isLiveDexAcct df.percProgId dAcct1) (hLiveD2 : isLiveDexAcct df.percProgId dAcct2)
    (hLiveM1 : isLiveMktAcct df.percProgId mAcct1) (hLiveM2 : isLiveMktAcct df.percProgId mAcct2)
    (hLivePL1 : isLivePflAcct df.percProgId pLAcct1) (hLivePL2 : isLivePflAcct df.percProgId pLAcct2)
    (hLivePS1 : isLivePflAcct df.percProgId pSAcct1) (hLivePS2 : isLivePflAcct df.percProgId pSAcct2)
    (hMDexEq1 : acctMktDex mAcct1 = dKey)
    (hFLDexEq1 : acctPflDex pLAcct1 = dKey) (hFSDexEq1 : acctPflDex pSAcct1 = dKey)
    (hFLOwnEq1 : acctPflOwner pLAcct1 = oLKey) (hFSOwnEq1 : acctPflOwner pSAcct1 = oSKey)
    (hDFrozen : ∀ i, DexBirthFrozenOff i → byteArrayRead dAcct2.data i = byteArrayRead dAcct1.data i)
    (hMFrozen : ∀ i, MktBirthFrozenOff i → byteArrayRead mAcct2.data i = byteArrayRead mAcct1.data i)
    (hPLDex2 : acctPflDex pLAcct2 = acctPflDex pLAcct1)
    (hPLOwn2Pk : acctPflOwner pLAcct2 = acctPflOwner pLAcct1)
    (hPLMatch2 : acctPflMatcherCtx pLAcct2 = acctPflMatcherCtx pLAcct1)
    (hPSDex2 : acctPflDex pSAcct2 = acctPflDex pSAcct1)
    (hPSOwn2Pk : acctPflOwner pSAcct2 = acctPflOwner pSAcct1)
    (hPSMatch2 : acctPflMatcherCtx pSAcct2 = acctPflMatcherCtx pSAcct1)
    (hValEq : acctDexVaultBalance dAcct2 = acctDexVaultBalance dAcct1)
    (hMktOracleEq : acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 ∧
      acctMktKLong mAcct2 = acctMktKLong mAcct1 ∧ acctMktKShort mAcct2 = acctMktKShort mAcct1)
    (hFourEq : acctDexFourBuckets dAcct2 = acctDexFourBuckets dAcct1)
    (hMktMaxFront : ChainMktMaxFrontValid df.percProgId mAcct1 → ChainMktMaxFrontValid df.percProgId mAcct2)
    (hMktPotMutex : ChainMktPotMutex df.percProgId mAcct1 → ChainMktPotMutex df.percProgId mAcct2)
    (hMktInsStep : ChainMktMaxFrontValid df.percProgId mAcct1 → MktInsStepLaw df.percProgId signers mAcct1 mAcct2)
    (hNbAdl : ChainMktNoBankruptcyNoAdl df.percProgId mAcct1 →
      ChainMktAdlProRataInv df.percProgId mAcct1 →
      ChainMktNoBankruptcyNoAdl df.percProgId mAcct2 ∧
      ChainMktAdlProRataInv df.percProgId mAcct2)
    (hAdlMono : AdlScaleBound mAcct1 →
      (acctMktAdlLong mAcct1).toNat ≤ (acctMktAdlLong mAcct2).toNat ∧
      (acctMktAdlShort mAcct1).toNat ≤ (acctMktAdlShort mAcct2).toNat)
    (hDef0Pres : acctMktDeficitMode mAcct1 = 0 → acctMktDeficitMode mAcct2 = 0)
    (hCapChain :
      ((mode = 0 ∨ mode = 2 ∨ mode = 3) → execPrice.toNat ≠ 0 →
        natAbsDiff execPrice.toNat (acctMktMarkPrice mAcct1).toNat ≤
          mulDivNat (acctMktMarkPrice mAcct1).toNat (acctMktMaxMoveBps mAcct1).toNat BPS_DEN.toNat) ∧
      ∃ settleLossL settleLossS feeL feeS spreadLPaid spreadSPaid : Nat,
        feeL ≤ maxTradeFeeNat mode qty.toNat (acctMktMarkPrice mAcct1).toNat (acctMktTradeFeeBps mAcct1).toNat ∧
        feeS ≤ maxTradeFeeNat mode qty.toNat (acctMktMarkPrice mAcct1).toNat (acctMktTradeFeeBps mAcct1).toNat ∧
        spreadLPaid + spreadSPaid ≤ maxTradeSpreadNat mode qty.toNat execPrice.toNat (acctMktMarkPrice mAcct1).toNat ∧
        acctPflTotalCap pLAcct1 ≤ acctPflTotalCap pLAcct2 + settleLossL + feeL + spreadLPaid ∧
        acctPflTotalCap pSAcct1 ≤ acctPflTotalCap pSAcct2 + settleLossS + feeS + spreadSPaid ∧
        ((mode ≠ 4 ∨ PflLegsClean pLAcct1) → settleLossL ≤ acctPflMktLossSum mAcct1 pLAcct1) ∧
        ((mode ≠ 4 ∨ PflLegsClean pSAcct1) → settleLossS ≤ acctPflMktLossSum mAcct1 pSAcct1))
    (hExist : ∀ k a, c1.accts k = some a → ¬ (k = dKey ∨ k = mKey ∨ k = pLKey ∨ k = pSKey) → c2.accts k = some a)
    (hNoNew : ∀ k a, c2.accts k = some a → ¬ (k = dKey ∨ k = mKey ∨ k = pLKey ∨ k = pSKey) → 0 < a.data.size → c1.accts k = some a)
    (hUnt : ∀ k, ¬ dirtyKeysWithNew c1 metas (fun k => k = dKey ∨ k = mKey ∨ k = pLKey ∨ k = pSKey) k → c2.accts k = c1.accts k) :
    StepSummaryPost df c1 c2 signers := by
  let lhs := (acctMktTotalPosPnl mAcct2).toNat + (acctMktRealizedPool mAcct1).toNat + (acctMktInsFronted mAcct2).toNat
  let rhs := (acctMktTotalPosPnl mAcct1).toNat + (acctMktRealizedPool mAcct2).toNat + (acctMktInsFronted mAcct1).toNat
  let ev : MktValueEvent := ⟨mKey, lhs - rhs, rhs - lhs, 0, 0, 0, false, 0, 0⟩
  rcases hCapChain with ⟨hClamp, sL, sS, fL, fS, spL, spS, hfL, hfS, hSpSum, hCapL, hCapS, hLossL, hLossS⟩
  exact mkSummary_DMP4 hD1 hD2 hM1 hM2 hPL1 hPL2 hPS1 hPS2
    hLiveD1 hLiveD2 hLiveM1 hLiveM2 hLivePL1 hLivePL2 hLivePS1 hLivePS2
    hDFrozen hMFrozen hPLDex2 hPLOwn2Pk hPLMatch2 hPSDex2 hPSOwn2Pk hPSMatch2
    hValEq hFourEq hMktOracleEq hExist hNoNew hUnt hMktMaxFront hMktPotMutex hMktInsStep
    [] (fun _ hr => by cases hr) [ev]
    (fun e he => by have hEq := List.mem_singleton.mp he; subst hEq; exact Nat.zero_le _)
    (fun hNb hAdl => (hNbAdl hNb hAdl).1)
    (fun hNb hAdl => (hNbAdl hNb hAdl).2)
    (fun _ _ _ => ⟨ev, Or.inl (by simp), rfl, (fun h => by cases h), by dsimp only [ev, lhs, rhs]; omega,
      fun _ hBnd1 => hAdlMono hBnd1⟩)
    (fun u hdex hown => ⟨.signedTrade mKey mode qty.toNat execPrice.toNat sL fL spL 0,
      by rw [← hown, hFLOwnEq1]; exact hOwnLSig, hQtyPos, hModeValid,
      pLAcct1, pLAcct2, hPL1, hPL2, hLivePL1, hLivePL2,
      hPLDex2.trans hdex, hPLOwn2Pk.trans hown, mAcct1, hM1, hLiveM1, hMDexEq1.trans (hFLDexEq1.symm.trans hdex),
      hfL, by omega, Nat.zero_le _, hClamp, hCapL, hLossL⟩)
    (fun u hdex hown => ⟨.signedTrade mKey mode qty.toNat execPrice.toNat sS fS spS 0,
      by rw [← hown, hFSOwnEq1]; exact hOwnSSig, hQtyPos, hModeValid,
      pSAcct1, pSAcct2, hPS1, hPS2, hLivePS1, hLivePS2,
      hPSDex2.trans hdex, hPSOwn2Pk.trans hown, mAcct1, hM1, hLiveM1, hMDexEq1.trans (hFSDexEq1.symm.trans hdex),
      hfS, by omega, Nat.zero_le _, hClamp, hCapS, hLossS⟩)
    (fun hDef1 hDef2 => absurd (hDef0Pres hDef1) hDef2)

/-- Post-commit `ChainAcct` extraction for Op 11 (`handleTrade`), decoupled from `handleTrade`
    pre-parsing so kernel typechecking stays fast and well under default heartbeat limits. -/
private theorem trade_commit_and_build_summary
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length) (h4 : 4 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd4 : ((txAccSpecs c metas signers)[4]'(by rw [txAccSpecs_length]; exact h4)).isDup = false)
    (hDWrit : metaIsWritable metas (metas[0]'h0).key = true)
    (hMWrit : metaIsWritable metas (metas[1]'h1).key = true)
    (hPLWrit : metaIsWritable metas (metas[2]'h2).key = true)
    (hPSWrit : metaIsWritable metas (metas[4]'h4).key = true)
    (oLKey oSKey : Pubkey) (hOwnLSig : oLKey ∈ signers) (hOwnSSig : oSKey ∈ signers)
    (dAcct1 mAcct1 pLAcct1 pSAcct1 : ChainAcct)
    (hD1 : c.accts (metas[0]'h0).key = some dAcct1)
    (hM1 : c.accts (metas[1]'h1).key = some mAcct1)
    (hPL1 : c.accts (metas[2]'h2).key = some pLAcct1)
    (hPS1 : c.accts (metas[4]'h4).key = some pSAcct1)
    (hLiveD1 : isLiveDexAcct df.percProgId dAcct1) (hLiveM1 : isLiveMktAcct df.percProgId mAcct1)
    (hLivePL1 : isLivePflAcct df.percProgId pLAcct1) (hLivePS1 : isLivePflAcct df.percProgId pSAcct1)
    (hMDexEq1 : acctMktDex mAcct1 = (metas[0]'h0).key)
    (hFLDexEq1 : acctPflDex pLAcct1 = (metas[0]'h0).key)
    (hFSDexEq1 : acctPflDex pSAcct1 = (metas[0]'h0).key)
    (hFLOwnEq1 : acctPflOwner pLAcct1 = oLKey) (hFSOwnEq1 : acctPflOwner pSAcct1 = oSKey)
    (_hDNW : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 + DexOff.size.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (_hMNW : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 88 + MktOff.size.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (_hPLNW : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2).toNat + 88 + PflOff.size.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (_hPSNW : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4).toNat + 88 + PflOff.size.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)))
    (hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)))
    (hfLV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)))
    (hfSV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)))
    (hDisjDM : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size)
    (hDisjDL : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    (hDisjDS : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) PflOff.size)
    (hDisjML : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    (hDisjMS : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) PflOff.size)
    (hDisjLS : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)) PflOff.size)
    (mode : UInt8) (qty execPrice : UInt64)
    (hQtyPos : 0 < qty.toNat)
    (hModeValid : mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4)
    (hNotResPre : (serializeTx c metas signers ix df.percProgId).readU8
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.status) ≠ STATUS_RESOLVED)
    (hCorePost : TradeCoreCorePost
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4))
      2320 (serializeTx c metas signers ix df.percProgId) sPost)
    (hCapPost : TradeCoreCapPost
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4))
      mode qty.toNat execPrice.toNat 1 (serializeTx c metas signers ix df.percProgId) sPost) :
    StepSummaryPost df c (commitTx c metas signers sPost) signers := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  let dKey  := (metas[0]'h0).key; let mKey  := (metas[1]'h1).key
  let pLKey := (metas[2]'h2).key; let pSKey := (metas[4]'h4).key
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  let fLData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
  let fSData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 4)
  have ⟨hDOwn1, hDSz1, hDMag1⟩ := hLiveD1
  have ⟨hMOwn1, hMSz1, hMMag1⟩ := hLiveM1
  have ⟨hPLOwn1, hPLSz1, hPLMag1⟩ := hLivePL1
  have ⟨hPSOwn1, hPSSz1, hPSMag1⟩ := hLivePS1
  have hOrD  : (c.acctOrEmpty dKey).data.size  = DexOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hD1]; exact hDSz1
  have hOrM  : (c.acctOrEmpty mKey).data.size  = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hM1]; exact hMSz1
  have hOrPL : (c.acctOrEmpty pLKey).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hPL1]; exact hPLSz1
  have hOrPS : (c.acctOrEmpty pSKey).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hPS1]; exact hPSSz1
  have hMem : memEqOutside sPost.mem sPre.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) := hCorePost.memOut
  let WKey : Pubkey → Prop := fun k => k = dKey ∨ k = mKey ∨ k = pLKey ∨ k = pSKey
  have ⟨hWSub, hNoHdr⟩ := wSub_and_noHdr_of_subData (progId := df.percProgId) (W := TradeCoreFootprint dData mData fLData fSData) (WrittenKey := WKey) hB fun _ hW => by
    rcases hW with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact ⟨0, h0, DexOff.size, hnd0, Or.inl rfl, hOrD, hdV.inSpan_sub (by decide) h⟩
    · exact ⟨1, h1, MktOff.size, hnd1, Or.inr (Or.inl rfl), hOrM, hmV.inSpan_sub (by decide) h⟩
    · exact ⟨1, h1, MktOff.size, hnd1, Or.inr (Or.inl rfl), hOrM, hmV.inSpan_sub (by decide) h⟩
    · exact ⟨0, h0, DexOff.size, hnd0, Or.inl rfl, hOrD, hdV.inSpan_sub (by decide) h⟩
    · exact ⟨0, h0, DexOff.size, hnd0, Or.inl rfl, hOrD, hdV.inSpan_sub (by decide) h⟩
    · exact ⟨0, h0, DexOff.size, hnd0, Or.inl rfl, hOrD, hdV.inSpan_sub (by decide) h⟩
    · exact ⟨1, h1, MktOff.size, hnd1, Or.inr (Or.inl rfl), hOrM, hmV.inSpan_sub (by decide) h⟩
    · exact ⟨1, h1, MktOff.size, hnd1, Or.inr (Or.inl rfl), hOrM, hmV.inSpan_sub (by decide) h⟩
    · exact ⟨1, h1, MktOff.size, hnd1, Or.inr (Or.inl rfl), hOrM, hmV.inSpan_sub (by decide) h⟩
    · exact ⟨1, h1, MktOff.size, hnd1, Or.inr (Or.inl rfl), hOrM, hmV.inSpan_sub (by decide) h⟩
    · exact ⟨1, h1, MktOff.size, hnd1, Or.inr (Or.inl rfl), hOrM, hmV.inSpan_sub (by decide) h⟩
    · exact ⟨1, h1, MktOff.size, hnd1, Or.inr (Or.inl rfl), hOrM, hmV.inSpan_sub (by decide) h⟩
    · exact ⟨1, h1, MktOff.size, hnd1, Or.inr (Or.inl rfl), hOrM, hmV.inSpan_sub (by decide) h⟩
    · exact ⟨1, h1, MktOff.size, hnd1, Or.inr (Or.inl rfl), hOrM, hmV.inSpan_sub (by decide) h⟩
    · exact ⟨1, h1, MktOff.size, hnd1, Or.inr (Or.inl rfl), hOrM, hmV.inSpan_sub (by decide) h⟩
    · exact ⟨1, h1, MktOff.size, hnd1, Or.inr (Or.inl rfl), hOrM, hmV.inSpan_sub (by decide) h⟩
    · exact ⟨1, h1, MktOff.size, hnd1, Or.inr (Or.inl rfl), hOrM, hmV.inSpan_sub (by decide) h⟩
    · exact ⟨1, h1, MktOff.size, hnd1, Or.inr (Or.inl rfl), hOrM, hmV.inSpan_sub (by decide) h⟩
    · exact ⟨1, h1, MktOff.size, hnd1, Or.inr (Or.inl rfl), hOrM, hmV.inSpan_sub (by decide) h⟩
    · exact ⟨2, h2, PflOff.size, hnd2, Or.inr (Or.inr (Or.inl rfl)), hOrPL, h.subset_pfl hfLV⟩
    · exact ⟨4, h4, PflOff.size, hnd4, Or.inr (Or.inr (Or.inr rfl)), hOrPS, h.subset_pfl hfSV⟩
  rcases commitTx_dirty_frame (WrittenKey := WKey) hB hMem hWSub with ⟨hUnt, hExist, hNoNew⟩
  rcases commitTx_written_slot_read hB hD1 h0 rfl hnd0 hDWrit hMem (hNoHdr 0 h0 hnd0) with
    ⟨dAcct2, hD2, hDOwn2, hDSz2, _, hDByte2, _, hDU64_2, _⟩
  rcases commitTx_written_slot_read hB hM1 h1 rfl hnd1 hMWrit hMem (hNoHdr 1 h1 hnd1) with
    ⟨mAcct2, hM2, hMOwn2, hMSz2, _, hMByte2, _, hMU64_2, _⟩
  rcases commitTx_written_slot_read hB hPL1 h2 rfl hnd2 hPLWrit hMem (hNoHdr 2 h2 hnd2) with
    ⟨pLAcct2, hPL2, hPLOwn2, hPLSz2, _, hPLByte2, _, hPLU64_2, _⟩
  rcases commitTx_written_slot_read hB hPS1 h4 rfl hnd4 hPSWrit hMem (hNoHdr 4 h4 hnd4) with
    ⟨pSAcct2, hPS2, hPSOwn2, hPSSz2, _, hPSByte2, _, hPSU64_2, _⟩
  obtain ⟨hNotWD, hNotWM, hNotWFL, hNotWFS⟩ := tradeCoreW_disj hdV hmV hfLV hfSV hDisjDM hDisjDL hDisjDS hDisjML hDisjMS hDisjLS
  have ⟨hDFrozen, hLiveD2⟩ := commit_dex_frozen_live hB h0 hnd0 hD1 hLiveD1 hDOwn2 hDSz2 hDByte2 hMem
    fun i hi hF => hNotWD i hi (by unfold DexBirthFrozenOff at hF; omega)
  have ⟨hMFrozen, hLiveM2⟩ := commit_mkt_frozen_live hB h1 hnd1 hM1 hLiveM1 hMOwn2 hMSz2 hMByte2 hMem
    fun i hi hF =>
      have hmF := mkt_frozen_not_trade_mut hF
      hNotWM i hi hmF.1 hmF.2.1 hmF.2.2.1 hmF.2.2.2.1 hmF.2.2.2.2.1 hmF.2.2.2.2.2.1 hmF.2.2.2.2.2.2
  have ⟨hLivePL2, hPLDex2, hPLOwn2Pk, hPLMatch2⟩ := commit_pfl_live_and_fields hB h2 hnd2 hPL1 hLivePL1 hPLOwn2 hPLSz2 hPLByte2 hMem
    fun i hi hF => hNotWFL i hi hF
  have ⟨hLivePS2, hPSDex2, hPSOwn2Pk, hPSMatch2⟩ := commit_pfl_live_and_fields hB h4 hnd4 hPS1 hLivePS1 hPSOwn2 hPSSz2 hPSByte2 hMem
    fun i hi hF => hNotWFS i hi hF
  have hPreD : ∀ off : UInt64, off.toNat + 8 ≤ DexOff.size.toNat →
      sPre.readU64 (dData + off) = byteArrayReadU64 dAcct1.data off.toNat := fun off hfit =>
    slot_readU64_of_accUnchanged hB h0 hnd0 hD1 hDSz1 hdV (fun _ _ => rfl) hfit
  have hPreM : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      sPre.readU64 (mData + off) = byteArrayReadU64 mAcct1.data off.toNat := fun off hfit =>
    slot_readU64_of_accUnchanged hB h1 hnd1 hM1 hMSz1 hmV (fun _ _ => rfl) hfit
  have hPreM8 : sPre.readU8 (mData + MktOff.deficitMode) = acctMktDeficitMode mAcct1 :=
    slot_readU8_of_accUnchanged hB h1 hnd1 hM1 hMSz1 hmV (fun _ _ => rfl) (by decide)
  have hPreMSt : sPre.readU8 (mData + MktOff.status) = acctMktStatus mAcct1 :=
    slot_readU8_of_accUnchanged hB h1 hnd1 hM1 hMSz1 hmV (fun _ _ => rfl) (by decide)
  have hPreM16 : sPre.readU16 (mData + MktOff.maxFrontBps) = acctMktMaxFrontBps mAcct1 :=
    slot_readU16_of_accUnchanged hB h1 hnd1 hM1 hMSz1 hmV (fun _ _ => rfl) (by decide)
  have hPostD : ∀ off : UInt64, off.toNat + 8 ≤ DexOff.size.toNat →
      byteArrayReadU64 dAcct2.data off.toNat = sPost.readU64 (dData + off) := fun off hfit => by
    have hR := hDU64_2 off.toNat (by rw [hDSz1]; exact hfit); rw [UInt64.ofNat_toNat] at hR; exact hR
  have hPostM : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      byteArrayReadU64 mAcct2.data off.toNat = sPost.readU64 (mData + off) := fun off hfit => by
    have hR := hMU64_2 off.toNat (by rw [hMSz1]; exact hfit); rw [UInt64.ofNat_toNat] at hR; exact hR
  have hPostM8 : acctMktDeficitMode mAcct2 = sPost.readU8 (mData + MktOff.deficitMode) := by
    unfold acctMktDeficitMode; rw [hMByte2 MktOff.deficitMode.toNat (by rw [hMSz1]; decide)]; rfl
  have hMStEq : acctMktStatus mAcct2 = acctMktStatus mAcct1 :=
    written_slot_frozen_bytes hB hM1 h1 rfl hnd1 hMSz2 hMByte2 hMem (Off := fun i => i = MktOff.status.toNat)
      (fun _ _ hEq => by subst hEq; exact hNotWM _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _ rfl
  have hPostM16 : acctMktMaxFrontBps mAcct2 = sPost.readU16 (mData + MktOff.maxFrontBps) := by
    have hMaxEq : acctMktMaxFrontBps mAcct2 = acctMktMaxFrontBps mAcct1 :=
      (mktBirthFrozen_preserves_fields hMFrozen).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hMaxEq, ← hPreM16, hCorePost.maxFrEq]
  have hMFieldEq : ∀ (off : UInt64), off.toNat + 8 ≤ MktOff.size.toNat →
      (∀ b < 8, off.toNat + b ≠ 5 ∧ (off.toNat + b < 120 ∨ 128 ≤ off.toNat + b) ∧
        (off.toNat + b < 176 ∨ 200 ≤ off.toNat + b) ∧ (off.toNat + b < 208 ∨ 256 ≤ off.toNat + b) ∧
        (off.toNat + b < 288 ∨ 296 ≤ off.toNat + b) ∧ (off.toNat + b < 304 ∨ 312 ≤ off.toNat + b) ∧
        (off.toNat + b < 352 ∨ 368 ≤ off.toNat + b)) →
      byteArrayReadU64 mAcct2.data off.toNat = byteArrayReadU64 mAcct1.data off.toNat := fun off hfit hEx =>
    mkt_read_eq_of_not_in_W hB hM1 h1 rfl hnd1 hMSz2 hMByte2 hMem fun b hb => by
      have ⟨h5, h120, h176, h208, h288, h304, h352⟩ := hEx b hb
      exact hNotWM (off.toNat + b) (by omega) h5 h120 h176 h208 h288 h304 h352
  have hMktOracleEq : acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 ∧
      acctMktKLong mAcct2 = acctMktKLong mAcct1 ∧ acctMktKShort mAcct2 = acctMktKShort mAcct1 :=
    ⟨hMFieldEq MktOff.markPrice (by decide) (fun b hb => by have : MktOff.markPrice.toNat = 80 := rfl; omega),
     hMFieldEq MktOff.kLong (by decide) (fun b hb => by have : MktOff.kLong.toNat = 256 := rfl; omega),
     hMFieldEq MktOff.kShort (by decide) (fun b hb => by have : MktOff.kShort.toNat = 264 := rfl; omega)⟩
  have hValEq : acctDexVaultBalance dAcct2 = acctDexVaultBalance dAcct1 :=
    dex_read_u64_eq_of_not_in_W hB hD1 h0 rfl hnd0 hDSz2 hDByte2 hMem fun b hb =>
      hNotWD (DexOff.vaultBalance.toNat + b) (dex_off_bounds_vb_ins_rew hb).1.1
        (by have : DexOff.vaultBalance.toNat = 88 := rfl; omega)
  have hFourEq : acctDexFourBuckets dAcct2 = acctDexFourBuckets dAcct1 := by
    unfold acctDexFourBuckets acctDexTotalCapital acctDexTotalInsurance acctDexTotalResidual acctDexTotalRewards
    rw [hPostD DexOff.totalCapital (by decide), hPostD DexOff.totalInsurance (by decide),
        hPostD DexOff.totalResidual (by decide), hPostD DexOff.totalRewards (by decide),
        hCorePost.cons4, hPreD DexOff.totalCapital (by decide), hPreD DexOff.totalInsurance (by decide),
        hPreD DexOff.totalResidual (by decide), hPreD DexOff.totalRewards (by decide)]
  have hNavEq : (acctMktInsurance mAcct2).toNat + (acctMktInsFronted mAcct2).toNat =
      (acctMktInsurance mAcct1).toNat + (acctMktInsFronted mAcct1).toNat := by
    unfold acctMktInsurance acctMktInsFronted
    rw [hPostM MktOff.insurance (by decide), hPostM MktOff.insFronted (by decide),
        hCorePost.navEq, hPreM MktOff.insurance (by decide), hPreM MktOff.insFronted (by decide)]
  have hMktMaxFront : ChainMktMaxFrontValid df.percProgId mAcct1 → ChainMktMaxFrontValid df.percProgId mAcct2 :=
    chainMktMaxFrontValid_pres_of_svm hLiveM1 hPreM16
      (hPreM MktOff.insFronted (by decide)) hPostM16
      (hPostM MktOff.insFronted (by decide)) hCorePost.maxFrValid
  have hMktPotMutex : ChainMktPotMutex df.percProgId mAcct1 → ChainMktPotMutex df.percProgId mAcct2 :=
    chainMktPotMutex_pres_of_svm hLiveM1
      (hPreM MktOff.realizedPool (by decide)) (hPreM MktOff.insFronted (by decide))
      (hPostM MktOff.realizedPool (by decide)) (hPostM MktOff.insFronted (by decide))
      hCorePost.potMutexPres
  have hMktInsStep : ChainMktMaxFrontValid df.percProgId mAcct1 → MktInsStepLaw df.percProgId signers mAcct1 mAcct2 :=
    fun _ => mktInsStepLaw_of_settle (by rw [hMStEq, ← hPreMSt]; exact hNotResPre) hNavEq (by
      unfold acctMktInsurance acctMktInsFronted
      rw [hPostM MktOff.insurance (by decide), hPostM MktOff.insFronted (by decide),
          ← hPreM MktOff.insurance (by decide), ← hPreM16]
      exact hCorePost.insCap)
  have hNbAdl : ChainMktNoBankruptcyNoAdl df.percProgId mAcct1 →
      ChainMktAdlProRataInv df.percProgId mAcct1 →
      ChainMktNoBankruptcyNoAdl df.percProgId mAcct2 ∧
      ChainMktAdlProRataInv df.percProgId mAcct2 := fun hNb hAdl => by
    have hNb1 := hNb hLiveM1; have hAdl1 := hAdl hLiveM1
    have hSvmNb1 : SvmMktNoBankruptcyNoAdl mData sPre := by
      unfold SvmMktNoBankruptcyNoAdl
      rw [hPreM8, hPreM MktOff.oiLong (by decide), hPreM MktOff.oiShort (by decide),
          hPreM MktOff.rawBasisLong (by decide), hPreM MktOff.rawBasisShort (by decide),
          hPreM MktOff.adlLong (by decide), hPreM MktOff.adlShort (by decide)]
      exact hNb1
    have hSvmAdl1 : SvmMktAdlProRataInv mData sPre := by
      unfold SvmMktAdlProRataInv
      rw [hPreM MktOff.oiLong (by decide), hPreM MktOff.oiShort (by decide),
          hPreM MktOff.rawBasisLong (by decide), hPreM MktOff.rawBasisShort (by decide),
          hPreM MktOff.adlLong (by decide), hPreM MktOff.adlShort (by decide)]
      exact hAdl1
    have ⟨hSvmNb2, hSvmAdl2⟩ := hCorePost.nbAdl hSvmNb1 hSvmAdl1
    constructor
    · intro _
      unfold SvmMktNoBankruptcyNoAdl at hSvmNb2
      rw [hPostM8]
      unfold acctMktOiLong acctMktOiShort acctMktRawBasisLong acctMktRawBasisShort acctMktAdlLong acctMktAdlShort
      rw [hPostM MktOff.oiLong (by decide), hPostM MktOff.oiShort (by decide),
          hPostM MktOff.rawBasisLong (by decide), hPostM MktOff.rawBasisShort (by decide),
          hPostM MktOff.adlLong (by decide), hPostM MktOff.adlShort (by decide)]
      exact hSvmNb2
    · intro _
      unfold SvmMktAdlProRataInv at hSvmAdl2
      unfold acctMktOiLong acctMktOiShort acctMktRawBasisLong acctMktRawBasisShort acctMktAdlLong acctMktAdlShort
      rw [hPostM MktOff.oiLong (by decide), hPostM MktOff.oiShort (by decide),
          hPostM MktOff.rawBasisLong (by decide), hPostM MktOff.rawBasisShort (by decide),
          hPostM MktOff.adlLong (by decide), hPostM MktOff.adlShort (by decide)]
      exact hSvmAdl2
  have hAdlMono : AdlScaleBound mAcct1 →
      (acctMktAdlLong mAcct1).toNat ≤ (acctMktAdlLong mAcct2).toNat ∧
      (acctMktAdlShort mAcct1).toNat ≤ (acctMktAdlShort mAcct2).toNat := fun hBnd1 => by
    have hSvmBnd1 : SvmAdlScaleBound mData sPre := by
      unfold SvmAdlScaleBound
      rw [hPreM MktOff.oiLong (by decide), hPreM MktOff.oiShort (by decide),
          hPreM MktOff.rawBasisLong (by decide), hPreM MktOff.rawBasisShort (by decide),
          hPreM MktOff.adlLong (by decide), hPreM MktOff.adlShort (by decide)]
      exact hBnd1
    have hM := hCorePost.adlMono hSvmBnd1
    rw [hPreM MktOff.adlLong (by decide), hPreM MktOff.adlShort (by decide)] at hM
    unfold acctMktAdlLong acctMktAdlShort
    rw [hPostM MktOff.adlLong (by decide), hPostM MktOff.adlShort (by decide)]
    exact hM
  have hDef0Pres : acctMktDeficitMode mAcct1 = 0 → acctMktDeficitMode mAcct2 = 0 := fun h0 => by
    rw [hPostM8]; exact hCorePost.def0 (by rw [hPreM8]; exact h0)
  have hBrPL1 := pfl_svm_chain_bridge sPre fLData pLAcct1 hfLV
    (fun o ho => by
      have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h2 hnd2 o
        (by unfold Chain.acctOrEmpty; rw [hPL1, hPLSz1]; exact ho)
      unfold Chain.acctOrEmpty at hR; rw [hPL1] at hR; exact hR)
    (fun o ho => by
      have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h2 hnd2 o
        (by unfold Chain.acctOrEmpty; rw [hPL1, hPLSz1]; exact ho)
      unfold Chain.acctOrEmpty at hR; rw [hPL1] at hR; exact hR)
  have hBrPS1 := pfl_svm_chain_bridge sPre fSData pSAcct1 hfSV
    (fun o ho => by
      have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h4 hnd4 o
        (by unfold Chain.acctOrEmpty; rw [hPS1, hPSSz1]; exact ho)
      unfold Chain.acctOrEmpty at hR; rw [hPS1] at hR; exact hR)
    (fun o ho => by
      have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h4 hnd4 o
        (by unfold Chain.acctOrEmpty; rw [hPS1, hPSSz1]; exact ho)
      unfold Chain.acctOrEmpty at hR; rw [hPS1] at hR; exact hR)
  have hCapPL2 : svmPflTotalCap fLData sPost = acctPflTotalCap pLAcct2 := by
    unfold svmPflTotalCap acctPflTotalCap acctPflCapital acctPflTotalLockedMm
    have hC := hPLU64_2 PflOff.capital.toNat (by rw [hPLSz1]; decide); rw [UInt64.ofNat_toNat] at hC
    have hL := hPLU64_2 PflOff.totalLockedMm.toNat (by rw [hPLSz1]; decide); rw [UInt64.ofNat_toNat] at hL
    rw [hC, hL]
  have hCapPS2 : svmPflTotalCap fSData sPost = acctPflTotalCap pSAcct2 := by
    unfold svmPflTotalCap acctPflTotalCap acctPflCapital acctPflTotalLockedMm
    have hC := hPSU64_2 PflOff.capital.toNat (by rw [hPSSz1]; decide); rw [UInt64.ofNat_toNat] at hC
    have hL := hPSU64_2 PflOff.totalLockedMm.toNat (by rw [hPSSz1]; decide); rw [UInt64.ofNat_toNat] at hL
    rw [hC, hL]
  have hLossEqL := hBrPL1.2.2 mData mAcct1 (hPreM MktOff.marketId (by decide)) (hPreM MktOff.kLong (by decide)) (hPreM MktOff.kShort (by decide))
  have hLossEqS := hBrPS1.2.2 mData mAcct1 (hPreM MktOff.marketId (by decide)) (hPreM MktOff.kLong (by decide)) (hPreM MktOff.kShort (by decide))
  have hCapChain :
      ((mode = 0 ∨ mode = 2 ∨ mode = 3) → execPrice.toNat ≠ 0 →
        natAbsDiff execPrice.toNat (acctMktMarkPrice mAcct1).toNat ≤
          mulDivNat (acctMktMarkPrice mAcct1).toNat (acctMktMaxMoveBps mAcct1).toNat BPS_DEN.toNat) ∧
      ∃ settleLossL settleLossS feeL feeS spreadLPaid spreadSPaid : Nat,
        feeL ≤ maxTradeFeeNat mode qty.toNat (acctMktMarkPrice mAcct1).toNat (acctMktTradeFeeBps mAcct1).toNat ∧
        feeS ≤ maxTradeFeeNat mode qty.toNat (acctMktMarkPrice mAcct1).toNat (acctMktTradeFeeBps mAcct1).toNat ∧
        spreadLPaid + spreadSPaid ≤ maxTradeSpreadNat mode qty.toNat execPrice.toNat (acctMktMarkPrice mAcct1).toNat ∧
        acctPflTotalCap pLAcct1 ≤ acctPflTotalCap pLAcct2 + settleLossL + feeL + spreadLPaid ∧
        acctPflTotalCap pSAcct1 ≤ acctPflTotalCap pSAcct2 + settleLossS + feeS + spreadSPaid ∧
        ((mode ≠ 4 ∨ PflLegsClean pLAcct1) → settleLossL ≤ acctPflMktLossSum mAcct1 pLAcct1) ∧
        ((mode ≠ 4 ∨ PflLegsClean pSAcct1) → settleLossS ≤ acctPflMktLossSum mAcct1 pSAcct1) := by
    rcases hCapPost with ⟨_, _, hcl, _, _, sL, sS, fL, fS, spL, spS, hfL, hfS, _, hSp', hCL, hCS, hLeL, hLeS, _, _⟩
    have hMP := hPreM MktOff.markPrice (by decide)
    have hTF := hPreM MktOff.tradeFeeBps (by decide)
    have hMM := hPreM MktOff.maxMoveBps (by decide)
    dsimp only [sPre, mData, fLData, fSData, specs] at hMP hTF hMM hBrPL1 hBrPS1 hCapPL2 hCapPS2 hLossEqL hLossEqS
    rw [hMP, hMM] at hcl; rw [hMP, hTF] at hfL hfS; rw [hMP] at hSp'
    rw [hBrPL1.1, hCapPL2] at hCL; rw [hBrPS1.1, hCapPS2] at hCS
    rw [hLossEqL] at hLeL; rw [hLossEqS] at hLeS
    exact ⟨fun hm023 hne => hcl (Or.inl hm023) hne, sL, sS, fL, fS, spL, spS, hfL, hfS, hSp', hCL, hCS,
      fun h => hLeL (h.elim Or.inl (fun hc => Or.inr (hBrPL1.2.1 hc))),
      fun h => hLeS (h.elim Or.inl (fun hc => Or.inr (hBrPS1.2.1 hc)))⟩
  exact trade_build_summary df c (commitTx c metas signers sPost) metas signers
    dKey mKey pLKey oLKey pSKey oSKey
    dAcct1 dAcct2 mAcct1 mAcct2 pLAcct1 pLAcct2 pSAcct1 pSAcct2
    mode qty execPrice hQtyPos hModeValid hOwnLSig hOwnSSig
    hD1 hD2 hM1 hM2 hPL1 hPL2 hPS1 hPS2
    hLiveD1 hLiveD2 hLiveM1 hLiveM2 hLivePL1 hLivePL2 hLivePS1 hLivePS2
    hMDexEq1 hFLDexEq1 hFSDexEq1 hFLOwnEq1 hFSOwnEq1
    hDFrozen hMFrozen hPLDex2 hPLOwn2Pk hPLMatch2 hPSDex2 hPSOwn2Pk hPSMatch2
    hValEq hMktOracleEq hFourEq hMktMaxFront hMktPotMutex hMktInsStep hNbAdl hAdlMono hDef0Pres hCapChain hExist hNoNew hUnt

/-- Peels `Program.handleTrade` header checks on an abstract `SvmState`, keeping `serializeTx`
    completely outside the monad-unfolding proof term for fast kernel typechecking. -/
private theorem handleTrade_peel_ok (input : Ptr) (sPre sPost : SvmState)
    (hCall : Program.handleTrade input sPre = .ok () sPost) :
    ∃ (dexP mktP pflLP ownLP pflSP ownSRawP ownSP pidP : Ptr) (ixSl : LeanSVM.ByteSlice),
      Input.parse6 input sPre = .ok (dexP, mktP, pflLP, ownLP, pflSP, ownSRawP, ixSl, pidP) sPre ∧
      sPre.readU8 dexP = 0xFF ∧
      sPre.readU8 mktP = 0xFF ∧
      sPre.readU8 pflLP = 0xFF ∧
      sPre.readU8 ownLP = 0xFF ∧
      sPre.readU8 pflSP = 0xFF ∧
      AccountView.resolveDup ownSRawP 3 ownLP PErr.aliasedAccounts sPre = .ok ownSP sPre ∧
      Program.requireSigner ownLP sPre = .ok () sPre ∧
      Program.requireSigner ownSP sPre = .ok () sPre ∧
      Program.requireWritable dexP sPre = .ok () sPre ∧
      Program.requireWritable mktP sPre = .ok () sPre ∧
      Program.requireWritable pflLP sPre = .ok () sPre ∧
      Program.requireWritable pflSP sPre = .ok () sPre ∧
      Program.checkOwnedMagic dexP pidP DexOff.size MAGIC_DEX sPre = .ok () sPre ∧
      Program.checkOwnedMagic mktP pidP MktOff.size MAGIC_MARKET sPre = .ok () sPre ∧
      Program.checkOwnedMagic pflLP pidP PflOff.size MAGIC_PORTFOLIO sPre = .ok () sPre ∧
      Program.checkOwnedMagic pflSP pidP PflOff.size MAGIC_PORTFOLIO sPre = .ok () sPre ∧
      Program.requireKeyEq (AccountView.keyPtr dexP) (AccountView.dataPtr mktP + MktOff.dex) PErr.dexMismatch sPre = .ok () sPre ∧
      Program.requireKeyEq (AccountView.keyPtr dexP) (AccountView.dataPtr pflLP + PflOff.dex) PErr.dexMismatch sPre = .ok () sPre ∧
      Program.requireKeyEq (AccountView.keyPtr dexP) (AccountView.dataPtr pflSP + PflOff.dex) PErr.dexMismatch sPre = .ok () sPre ∧
      Program.requireKeyEq (AccountView.keyPtr ownLP) (AccountView.dataPtr pflLP + PflOff.owner) PErr.ownerMismatch sPre = .ok () sPre ∧
      Program.requireKeyEq (AccountView.keyPtr ownSP) (AccountView.dataPtr pflSP + PflOff.owner) PErr.ownerMismatch sPre = .ok () sPre ∧
      (do
        let mode ← loadU8 ixSl.ptr 1
        let qty  ← loadU64 ixSl.ptr 2
        let execPrice ← if ixSl.len >= 18 then loadU64 ixSl.ptr 10 else pure 0
        SolanaM.require (execPrice <= MAX_PRICE) PErr.invalidParams
        let nAccs ← Input.numAccounts input
        let trailCnt := if nAccs > 6 then nAccs - 6 else 0
        let trailStart ← if trailCnt > 0 then AccountView.nextCursor ownSRawP else pure 0
        let mktArr ← stackAlloc 8
        storeU64 mktArr 0 mktP
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 pidP
        storeU64 freshCtx 8 mktArr
        storeU64 freshCtx 16 1
        storeU64 freshCtx 24 trailStart
        storeU64 freshCtx 32 trailCnt
        let args ← stackAlloc 40
        storeU64 args 0 (AccountView.keyPtr mktP)
        storeU64 args 8 mode.toUInt64
        storeU8  args 9 1
        storeU64 args 16 qty
        storeU64 args 24 execPrice
        storeU64 args 32 freshCtx
        if mode == 4 then
          Program.tradeNettedCore (AccountView.dataPtr dexP) (AccountView.dataPtr mktP)
            (AccountView.dataPtr pflLP) (AccountView.dataPtr pflSP) args
        else
          Program.tradeCore (AccountView.dataPtr dexP) (AccountView.dataPtr mktP)
            (AccountView.dataPtr pflLP) (AccountView.dataPtr pflSP) args) sPre = .ok () sPost := by
  unfold Program.handleTrade at hCall
  rw [bind_ok_iff] at hCall
  rcases hCall with ⟨⟨dexP, mktP, pflLP, ownLP, pflSP, ownSRawP, ixSl, pidP⟩, sP, hParse, hR1⟩
  have hsP : sP = sPre := by
    unfold Input.parse6 at hParse
    rw [bind_ok_iff] at hParse; rcases hParse with ⟨_, s0, h0, h1⟩
    have hs0 : s0 = sPre := by unfold Input.numAccounts rawLoadU64 at h0; cases h0; rfl
    subst s0; rcases bind_require_ok h1 with ⟨_, h1⟩
    rw [bind_ok_iff] at h1; rcases h1 with ⟨_, s1, h1a, h2⟩
    have hs1 : s1 = sPre := PureM.nextCursor _ _ _ _ h1a; subst s1
    rw [bind_ok_iff] at h2; rcases h2 with ⟨_, s2, h2a, h3⟩
    have hs2 : s2 = sPre := PureM.nextCursor _ _ _ _ h2a; subst s2
    rw [bind_ok_iff] at h3; rcases h3 with ⟨_, s3, h3a, h4⟩
    have hs3 : s3 = sPre := PureM.nextCursor _ _ _ _ h3a; subst s3
    rw [bind_ok_iff] at h4; rcases h4 with ⟨_, s4, h4a, h5⟩
    have hs4 : s4 = sPre := PureM.nextCursor _ _ _ _ h4a; subst s4
    rw [bind_ok_iff] at h5; rcases h5 with ⟨_, s5, h5a, h6⟩
    have hs5 : s5 = sPre := PureM.nextCursor _ _ _ _ h5a; subst s5
    rw [bind_ok_iff] at h6; rcases h6 with ⟨_, s6, h6a, h7⟩
    have hs6 : s6 = sPre := PureM.nextCursor _ _ _ _ h6a; subst s6
    rw [bind_ok_iff] at h7; rcases h7 with ⟨_, s7, h7a, h8⟩
    have hs7 : s7 = sPre := by
      have hSkip : ∀ (k : Nat) (cur n cur' : UInt64) (s s' : SvmState), n.toNat = k →
          Input.skipAccounts cur n s = .ok cur' s' → s' = s := by
        intro k; induction k with
        | zero =>
          intro cur n cur' s s' hkn h
          have hn0 : n = 0 := UInt64.toNat_inj.mp hkn
          subst hn0; unfold Input.skipAccounts at h; split at h
          · cases h; rfl
          · exfalso; next hne => exact hne rfl
        | succ k ih =>
          intro cur n cur' s s' hkn h
          unfold Input.skipAccounts at h; split at h
          · exfalso; next h0 => rw [h0] at hkn; cases hkn
          · rw [bind_ok_iff] at h; rcases h with ⟨c1, s1', h1', h2'⟩
            have hs1' : s1' = s := PureM.nextCursor _ _ _ _ h1'; subst s1'
            have hSub : (n - 1).toNat = k := by
              rw [u64_sub_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl; omega)]
              have : (1 : UInt64).toNat = 1 := rfl; omega
            exact ih c1 (n - 1) cur' s s' hSub h2'
      exact hSkip _ _ _ _ _ _ rfl h7a
    subst s7; rw [bind_ok_iff] at h8; rcases h8 with ⟨_, s8, h8a, h9⟩
    have hs8 : s8 = sPre := by unfold rawLoadU64 at h8a; cases h8a; rfl
    subst s8; cases h9; rfl
  subst sP
  rw [bind_ok_iff] at hR1; rcases hR1 with ⟨_, s1, hND0, hR2⟩
  rcases (requireNonDup_ok_iff _ _ _ _).mp hND0 with ⟨hM0, hs1⟩; subst s1
  rw [bind_ok_iff] at hR2; rcases hR2 with ⟨_, s2, hND1, hR3⟩
  rcases (requireNonDup_ok_iff _ _ _ _).mp hND1 with ⟨hM1, hs2⟩; subst s2
  rw [bind_ok_iff] at hR3; rcases hR3 with ⟨_, s3, hND2, hR4⟩
  rcases (requireNonDup_ok_iff _ _ _ _).mp hND2 with ⟨hM2, hs3⟩; subst s3
  rw [bind_ok_iff] at hR4; rcases hR4 with ⟨_, s4, hND3, hR5⟩
  rcases (requireNonDup_ok_iff _ _ _ _).mp hND3 with ⟨hM3, hs4⟩; subst s4
  rw [bind_ok_iff] at hR5; rcases hR5 with ⟨_, s5, hND4, hR6⟩
  rcases (requireNonDup_ok_iff _ _ _ _).mp hND4 with ⟨hM4, hs5⟩; subst s5
  rw [bind_ok_iff] at hR6; rcases hR6 with ⟨ownSP, s6, hRes, hR7⟩
  have hs6 : s6 = sPre := by
    unfold AccountView.resolveDup rawLoadU8 at hRes
    rw [bind_ok_iff] at hRes; rcases hRes with ⟨_, s', h', h''⟩; cases h'
    split at h''
    · cases h''; rfl
    · rcases bind_require_ok h'' with ⟨_, h'''⟩; cases h'''; rfl
  subst s6
  rcases bind_require_ok hR7 with ⟨_, hR8⟩
  rw [bind_ok_iff] at hR8; rcases hR8 with ⟨_, s7, hSigL, hR9⟩
  have hs7 : s7 = sPre := by unfold Program.requireSigner AccountView.isSigner rawLoadU8 at hSigL; rw [bind_ok_iff] at hSigL; rcases hSigL with ⟨_, _, h1, h2⟩; cases h1; unfold SolanaM.require at h2; split at h2 <;> cases h2; rfl
  subst s7
  rw [bind_ok_iff] at hR9; rcases hR9 with ⟨_, s8, hSigS, hR10⟩
  have hs8 : s8 = sPre := by unfold Program.requireSigner AccountView.isSigner rawLoadU8 at hSigS; rw [bind_ok_iff] at hSigS; rcases hSigS with ⟨_, _, h1, h2⟩; cases h1; unfold SolanaM.require at h2; split at h2 <;> cases h2; rfl
  subst s8
  rw [bind_ok_iff] at hR10; rcases hR10 with ⟨_, s9, hWr0, hR11⟩
  have hs9 : s9 = sPre := by unfold Program.requireWritable AccountView.isWritable rawLoadU8 at hWr0; rw [bind_ok_iff] at hWr0; rcases hWr0 with ⟨_, _, h1, h2⟩; cases h1; unfold SolanaM.require at h2; split at h2 <;> cases h2; rfl
  subst s9
  rw [bind_ok_iff] at hR11; rcases hR11 with ⟨_, s10, hWr1, hR12⟩
  have hs10 : s10 = sPre := by unfold Program.requireWritable AccountView.isWritable rawLoadU8 at hWr1; rw [bind_ok_iff] at hWr1; rcases hWr1 with ⟨_, _, h1, h2⟩; cases h1; unfold SolanaM.require at h2; split at h2 <;> cases h2; rfl
  subst s10
  rw [bind_ok_iff] at hR12; rcases hR12 with ⟨_, s11, hWr2, hR13⟩
  have hs11 : s11 = sPre := by unfold Program.requireWritable AccountView.isWritable rawLoadU8 at hWr2; rw [bind_ok_iff] at hWr2; rcases hWr2 with ⟨_, _, h1, h2⟩; cases h1; unfold SolanaM.require at h2; split at h2 <;> cases h2; rfl
  subst s11
  rw [bind_ok_iff] at hR13; rcases hR13 with ⟨_, s12, hWr4, hR14⟩
  have hs12 : s12 = sPre := by unfold Program.requireWritable AccountView.isWritable rawLoadU8 at hWr4; rw [bind_ok_iff] at hWr4; rcases hWr4 with ⟨_, _, h1, h2⟩; cases h1; unfold SolanaM.require at h2; split at h2 <;> cases h2; rfl
  subst s12
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hR14 with ⟨_, _, hR15⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hR15 with ⟨_, hChkD, hR16⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hR16 with ⟨_, hChkM, hR17⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hR17 with ⟨_, hChkPL, hR18⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hR18 with ⟨_, hChkPS, hR19⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hR19 with ⟨_, hMDexRaw, hR20⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hR20 with ⟨_, hFLDexRaw, hR21⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hR21 with ⟨_, hFSDexRaw, hR22⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hR22 with ⟨_, hFLOwnRaw, hR23⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hR23 with ⟨_, hFSOwnRaw, hR24⟩
  exact ⟨dexP, mktP, pflLP, ownLP, pflSP, ownSRawP, ownSP, pidP, ixSl,
    hParse, hM0, hM1, hM2, hM3, hM4, hRes, hSigL, hSigS, hWr0, hWr1, hWr2, hWr4,
    hChkD, hChkM, hChkPL, hChkPS, hMDexRaw, hFLDexRaw, hFSDexRaw, hFLOwnRaw, hFSOwnRaw, hR24⟩

theorem op11_trade_summary
    (df : DeploymentFacts) {vaultBump : UInt8}
    (_tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (_hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleTrade ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers,
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 →
        ∃ r ∈ sum.settleRecords, r.mktKey = m ∧ 0 < r.shortfall) ∧
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := hB.valid_input df.percProgId
  obtain ⟨dexP, mktP, pflLP, ownLP, pflSP, ownSRawP, ownSP, pidP, ixSl,
    hParse, hM0, hM1, hM2, hM3, hM4, hRes, hSigL, hSigS, hWr0, hWr1, hWr2, hWr4,
    hChkD, hChkM, hChkPL, hChkPS, hMDexRaw, hFLDexRaw, hFSDexRaw, hFLOwnRaw, hFSOwnRaw, hR24⟩ :=
    handleTrade_peel_ok ACC_MEM_LO sPre sPost hCall
  rcases hv.parse6_ok hParse with ⟨_, h6, hEq0, hEq1, hEq2, hEq3, hEq4, hEq5, hEqIx, hEqPid⟩
  subst hEq0; subst hEq1; subst hEq2; subst hEq3; subst hEq4; subst hEq5; subst hEqIx; subst hEqPid
  have hLen : 6 ≤ metas.length := by rw [← txAccSpecs_length (c := c) (signers := signers)]; exact h6
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h2 : 2 < metas.length := by omega
  have h3 : 3 < metas.length := by omega
  have h4 : 4 < metas.length := by omega
  have h5 : 5 < metas.length := by omega
  have hnd0 : (specs[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false := nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h0) hM0
  have hnd1 : (specs[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false := nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h1) hM1
  have hnd2 : (specs[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false := nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h2) hM2
  have hnd3 : (specs[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false := nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h3) hM3
  have hnd4 : (specs[4]'(by rw [txAccSpecs_length]; exact h4)).isDup = false := nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h4) hM4
  rcases resolveDup_txAccSpecs_ok hB rfl h5 h3 hRes with ⟨_, idxS, hIdxS, _, hOwnSP, hndIdxS, _⟩
  subst hOwnSP
  have hOwnLSig : (metas[3]'h3).key ∈ signers := (requireSigner_mem_signers_of_serializeTx hB rfl h3 hnd3 hSigL).1
  have hOwnSSig : (metas[idxS]'hIdxS).key ∈ signers := (requireSigner_mem_signers_of_serializeTx hB rfl hIdxS hndIdxS hSigS).1
  have hDWrit  := (requireWritable_metaIsWritable_of_serializeTx hB rfl h0 hnd0 hWr0).1
  have hMWrit  := (requireWritable_metaIsWritable_of_serializeTx hB rfl h1 hnd1 hWr1).1
  have hPLWrit := (requireWritable_metaIsWritable_of_serializeTx hB rfl h2 hnd2 hWr2).1
  have hPSWrit := (requireWritable_metaIsWritable_of_serializeTx hB rfl h4 hnd4 hWr4).1
  let dKey  := (metas[0]'h0).key; let mKey  := (metas[1]'h1).key
  let pLKey := (metas[2]'h2).key; let oLKey := (metas[3]'h3).key
  let pSKey := (metas[4]'h4).key; let oSKey := (metas[idxS]'hIdxS).key
  let dPtr  := accPtr ACC_MEM_LO specs 0; let mPtr  := accPtr ACC_MEM_LO specs 1
  let fLPtr := accPtr ACC_MEM_LO specs 2; let oLPtr := accPtr ACC_MEM_LO specs 3
  let fSPtr := accPtr ACC_MEM_LO specs 4; let oSPtr := accPtr ACC_MEM_LO specs idxS
  let dData := AccountView.dataPtr dPtr; let mData := AccountView.dataPtr mPtr
  let fLData := AccountView.dataPtr fLPtr; let fSData := AccountView.dataPtr fSPtr
  obtain ⟨dAcct1, hD1, hLiveD1, (hdV : DexPtrValid _), _, hDNW, _⟩ := requireDexAcct_ok rfl hB h0 hnd0 hChkD
  obtain ⟨mAcct1, hM1, hLiveM1, hMDexEq1, (hmV : MktPtrValid _), _, hMNW, _⟩ := requireMktAcct_ok rfl hB h0 h1 hnd0 hnd1 hChkM hMDexRaw
  obtain ⟨pLAcct1, hPL1, hLivePL1, hFLDexEq1, (hfLV : PflPtrValid _), _, hPLNW, _⟩ := requirePflAcct_ok rfl hB h0 h2 hnd0 hnd2 hChkPL hFLDexRaw
  obtain ⟨pSAcct1, hPS1, hLivePS1, hFSDexEq1, (hfSV : PflPtrValid _), _, hPSNW, _⟩ := requirePflAcct_ok rfl hB h0 h4 hnd0 hnd4 hChkPS hFSDexRaw
  have hOrD  : (c.acctOrEmpty dKey).data.size  = DexOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hD1]; exact hLiveD1.2.1
  have hOrM  : (c.acctOrEmpty mKey).data.size  = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hM1]; exact hLiveM1.2.1
  have hOrPL : (c.acctOrEmpty pLKey).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hPL1]; exact hLivePL1.2.1
  have hOrPS : (c.acctOrEmpty pSKey).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hPS1]; exact hLivePS1.2.1
  have hOLKeyEq : readPubkey sPre (AccountView.keyPtr oLPtr) = oLKey :=
    (serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3).2.2.2.1
  have hOSKeyEq : readPubkey sPre (AccountView.keyPtr oSPtr) = oSKey :=
    (serializeTx_slot_info c metas signers ix df.percProgId hB hIdxS hndIdxS).2.2.2.1
  have hFLOwnEq1 : acctPflOwner pLAcct1 = oLKey := by
    have hEq := ((prog_requireKeyEq_ok_iff _ _ _ sPre sPre).mp hFLOwnRaw).1
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h2 hnd2 (off := PflOff.owner.toNat) (by unfold Chain.acctOrEmpty; rw [hPL1, hLivePL1.2.1]; decide)
    have hOr : c.acctOrEmpty (metas[2]'h2).key = pLAcct1 := by unfold Chain.acctOrEmpty; rw [hPL1]
    rw [hOr] at hR; unfold acctPflOwner; rw [← hR]; exact hEq.symm.trans hOLKeyEq
  have hFSOwnEq1 : acctPflOwner pSAcct1 = oSKey := by
    have hEq := ((prog_requireKeyEq_ok_iff _ _ _ sPre sPre).mp hFSOwnRaw).1
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h4 hnd4 (off := PflOff.owner.toNat) (by unfold Chain.acctOrEmpty; rw [hPS1, hLivePS1.2.1]; decide)
    have hOr : c.acctOrEmpty (metas[4]'h4).key = pSAcct1 := by unfold Chain.acctOrEmpty; rw [hPS1]
    rw [hOr] at hR; unfold acctPflOwner; rw [← hR]; exact hEq.symm.trans hOSKeyEq
  have hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size := slots_data_disjoint (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 hOrD hOrM
  have hDisjDL : spansDisjoint dData DexOff.size fLData PflOff.size := slots_data_disjoint (progId := df.percProgId) hB h0 h2 (by omega) hnd0 hnd2 hOrD hOrPL
  have hDisjDS : spansDisjoint dData DexOff.size fSData PflOff.size := slots_data_disjoint (progId := df.percProgId) hB h0 h4 (by omega) hnd0 hnd4 hOrD hOrPS
  have hDisjML : spansDisjoint mData MktOff.size fLData PflOff.size := slots_data_disjoint (progId := df.percProgId) hB h1 h2 (by omega) hnd1 hnd2 hOrM hOrPL
  have hDisjMS : spansDisjoint mData MktOff.size fSData PflOff.size := slots_data_disjoint (progId := df.percProgId) hB h1 h4 (by omega) hnd1 hnd4 hOrM hOrPS
  have hDisjLS : spansDisjoint fLData PflOff.size fSData PflOff.size := slots_data_disjoint (progId := df.percProgId) hB h2 h4 (by omega) hnd2 hnd4 hOrPL hOrPS
  have hSpPre : StackRoom sPre 4096 := stackRoom_serializeTx c metas signers ix df.percProgId (by decide)
  obtain ⟨mode, qty, execPrice, hQtyPos, hModeValid, hNotResPre, hCorePost, hCapPost⟩ :=
    trade_setup_and_dispatch_spec ACC_MEM_LO mPtr (accPtr ACC_MEM_LO specs 5)
      (afterAccsPtr ACC_MEM_LO specs + 8) (UInt64.ofNat ix.size)
      (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size)
      dData mData fLData fSData sPre sPost
      hdV hmV hfLV hfSV hDisjDM hDisjDL hDisjDS hDisjML hDisjMS hDisjLS hSpPre hR24
  exact trade_commit_and_build_summary df c metas signers ix sPost hB h0 h1 h2 h4
    hnd0 hnd1 hnd2 hnd4 hDWrit hMWrit hPLWrit hPSWrit oLKey oSKey hOwnLSig hOwnSSig
    dAcct1 mAcct1 pLAcct1 pSAcct1 hD1 hM1 hPL1 hPS1
    hLiveD1 hLiveM1 hLivePL1 hLivePS1 hMDexEq1 hFLDexEq1 hFSDexEq1 hFLOwnEq1 hFSOwnEq1
    hDNW hMNW hPLNW hPSNW hdV hmV hfLV hfSV hDisjDM hDisjDL hDisjDS hDisjML hDisjMS hDisjLS
    mode qty execPrice hQtyPos hModeValid hNotResPre hCorePost hCapPost

-- ══════════════════════════════════════════════════════════════════════════════
-- Section 9: Op 12 — `handleLiquidate` (S1(a) Centerpiece: Mode 0 Pure ADL & Mode 1 Takeover)
-- ══════════════════════════════════════════════════════════════════════════════

/-! #### 9.1 Compact SPL `tokenTransferCheckedSigned` CPI Spec (via `InputCpiSpecs` + `SplTokenSpecs` Style) -/

private theorem readU32_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64}
    (hNW : p.toNat + 4 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, inSpanNat p 4 x → s1.mem x = s2.mem x) :
    s1.readU32 p = s2.readU32 p :=
  readU32_eq_of_memEqRange hNW fun x hx =>
    h x ⟨hx.1, by have : (4 : UInt64).toNat = 4 := rfl; have := hx.2; omega⟩

private theorem readU64_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64}
    (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, inSpanNat p 8 x → s1.mem x = s2.mem x) :
    s1.readU64 p = s2.readU64 p :=
  readU64_eq_of_memEqRange hNW fun x hx =>
    h x ⟨hx.1, by have : (8 : UInt64).toNat = 8 := rfl; have := hx.2; omega⟩

private theorem readPubkey_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64}
    (hNW : p.toNat + 32 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, inSpanNat p 32 x → s1.mem x = s2.mem x) :
    readPubkey s1 p = readPubkey s2 p :=
  readPubkey_eq_of_memEqRange hNW fun x hx =>
    h x ⟨hx.1, by have : (32 : UInt64).toNat = 32 := rfl; have := hx.2; omega⟩

private theorem cpi_ptr_add {b : UInt64} (c : UInt64) (n : Nat) (h : b.toNat + n < 2 ^ 64)
    (hc : c.toNat = n := by rfl) : (b + c).toNat = b.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), hc]

private theorem cpi_byte_of_u32 (b0 b1 b2 b3 : UInt8) :
    let v : UInt32 := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    v.toUInt8 = b0 ∧ (v >>> 8).toUInt8 = b1 ∧ (v >>> 16).toUInt8 = b2 ∧ (v >>> 24).toUInt8 = b3 := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_⟩
  · apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  · apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 16 by omega, show 8 + i < 24 by omega, show 8 + i < 32 by omega, show ¬ (8 + i < 8) by omega]
  · apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ (16 + i < 8) by omega, show ¬ (16 + i < 16) by omega, show 16 + i < 24 by omega, show 16 + i < 32 by omega,
          BitVec.getLsbD_of_ge b0.toBitVec (16 + i) (by omega), BitVec.getLsbD_of_ge b1.toBitVec (16 + i - 8) (by omega)]
  · apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ (24 + i < 8) by omega, show ¬ (24 + i < 16) by omega, show ¬ (24 + i < 24) by omega, show 24 + i < 32 by omega,
          BitVec.getLsbD_of_ge b0.toBitVec (24 + i) (by omega), BitVec.getLsbD_of_ge b1.toBitVec (24 + i - 8) (by omega),
          BitVec.getLsbD_of_ge b2.toBitVec (24 + i - 16) (by omega)]

private theorem cpi_memReadBytes_4 (mem : UInt64 → UInt8) (p : UInt64) :
    memReadBytes mem p 4 = u32ToLeBytes (memReadU32 mem p) := by
  have hb := cpi_byte_of_u32 (mem p) (mem (p + 1)) (mem (p + 2)) (mem (p + 3))
  simp only [memReadBytes, u32ToLeBytes, memReadU32, u64_add_assoc]; rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]; rfl

private theorem cpi_memReadBytes_8 (mem : UInt64 → UInt8) (p : UInt64) :
    memReadBytes mem p 8 = u64ToLeBytes (memReadU64 mem p) := by
  have h32 : ∀ lo hi : UInt32,
      (lo.toUInt64 ||| (hi.toUInt64 <<< 32)).toUInt32 = lo ∧ ((lo.toUInt64 ||| (hi.toUInt64 <<< 32)) >>> 32).toUInt32 = hi := fun lo hi => by
    refine ⟨?_, ?_⟩
    · apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i h; simp [h]
    · apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i h
      simp [h, show ¬ (32 + i < 32) by omega, show 32 + i < 64 by omega]
  have hs : ∀ v : UInt64, v.toUInt8 = v.toUInt32.toUInt8 ∧ (v >>> 8).toUInt8 = (v.toUInt32 >>> 8).toUInt8 ∧
      (v >>> 16).toUInt8 = (v.toUInt32 >>> 16).toUInt8 ∧ (v >>> 24).toUInt8 = (v.toUInt32 >>> 24).toUInt8 ∧
      (v >>> 32).toUInt8 = (v >>> 32).toUInt32.toUInt8 ∧ (v >>> 40).toUInt8 = ((v >>> 32).toUInt32 >>> 8).toUInt8 ∧
      (v >>> 48).toUInt8 = ((v >>> 32).toUInt32 >>> 16).toUInt8 ∧ (v >>> 56).toUInt8 = ((v >>> 32).toUInt32 >>> 24).toUInt8 := fun v => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
      apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi, show 8 + i < 32 by omega, show 16 + i < 32 by omega, show 24 + i < 32 by omega,
            show 32 + (8 + i) = 40 + i by omega, show 32 + (16 + i) = 48 + i by omega, show 32 + (24 + i) = 56 + i by omega])
  have hS := hs (memReadU64 mem p); have hSplit := h32 (memReadU32 mem p) (memReadU32 mem (p + 4))
  have hbL := cpi_byte_of_u32 (mem p) (mem (p + 1)) (mem (p + 2)) (mem (p + 3))
  have hbH := cpi_byte_of_u32 (mem (p + 4)) (mem (p + 5)) (mem (p + 6)) (mem (p + 7))
  simp only [memReadBytes, u64ToLeBytes, u64_add_assoc]
  rw [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2,
      show memReadU64 mem p = (memReadU32 mem p).toUInt64 ||| ((memReadU32 mem (p + 4)).toUInt64 <<< 32) from rfl, hSplit.1, hSplit.2]
  simp only [memReadU32, u64_add_assoc, show (4 : UInt64) + 1 = 5 from rfl,
    show (4 : UInt64) + 2 = 6 from rfl, show (4 : UInt64) + 3 = 7 from rfl] at hbL hbH ⊢
  rw [hbL.1, hbL.2.1, hbL.2.2.1, hbL.2.2.2, hbH.1, hbH.2.1, hbH.2.2.1, hbH.2.2.2]; rfl

private theorem cpi_memReadBytes_add (mem : UInt64 → UInt8) (p : UInt64) :
    ∀ n m : Nat, memReadBytes mem p (n + m) = memReadBytes mem p n ++ memReadBytes mem (p + UInt64.ofNat n) m
  | 0, m => by simp [memReadBytes]
  | n + 1, m => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [memReadBytes, List.cons_append, cpi_memReadBytes_add mem (p + 1) n m]
    congr 2; rw [u64_add_assoc]; congr 1
    apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, UInt64.toNat_ofNat']; omega

private theorem cpi_memReadBytes_32 (s : SvmState) (p : UInt64) :
    memReadBytes s.mem p 32 = pubkeyToBytes (readPubkey s p) := by
  have h1 := cpi_memReadBytes_add s.mem p 8 24; have h2 := cpi_memReadBytes_add s.mem (p + 8) 8 16
  have h3 := cpi_memReadBytes_add s.mem (p + 16) 8 8
  simp only [show (8 : Nat) + 24 = 32 from rfl, show (8 : Nat) + 16 = 24 from rfl, show (8 : Nat) + 8 = 16 from rfl,
    show UInt64.ofNat 8 = 8 from rfl, u64_add_assoc, show (8 : UInt64) + 8 = 16 from rfl,
    show (16 : UInt64) + 8 = 24 from rfl] at h1 h2 h3
  rw [h1, h2, h3, cpi_memReadBytes_8, cpi_memReadBytes_8, cpi_memReadBytes_8, cpi_memReadBytes_8]
  simp only [pubkeyToBytes, readPubkey, memReadU64_eq_readU64, List.append_assoc]

private theorem defaultCpiHandler_splTransferChecked_both_ok
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 10) (hOp : mem inv.dataPtr = 12)
    (hInfos : inv.infos = src :: mint :: dst :: auth :: rest)
    (hNotSelf : memEq32 mem src.keyPtr dst.keyPtr = false)
    (hSrcDNW : (src.dataPtr + 64).toNat + 65 ≤ 2 ^ 64) (hDstDNW : (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (hSrcLNW : src.lamportsPtr.toNat + 8 ≤ 2 ^ 64) (hDstLNW : dst.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (hDisjSD : spansDisjoint (src.dataPtr + 64) 65 (dst.dataPtr + 64) 8)
    (hDisjSL_SD : spansDisjoint src.lamportsPtr 8 (src.dataPtr + 64) 8)
    (hDisjSL_DD : spansDisjoint src.lamportsPtr 8 (dst.dataPtr + 64) 8)
    (hDisjDL_SD : spansDisjoint dst.lamportsPtr 8 (src.dataPtr + 64) 8)
    (hDisjDL_DD : spansDisjoint dst.lamportsPtr 8 (dst.dataPtr + 64) 8)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    let amt := memReadU64 mem (inv.dataPtr + 1)
    cpiCalleeIsWritable mem inv 0 src = true ∧ cpiCalleeIsWritable mem inv 2 dst = true ∧
    cpiCalleeIsSigner mem inv 3 auth = true ∧
    memEq32 mem src.ownerPtr inv.progKeyPtr = true ∧ memEq32 mem dst.ownerPtr inv.progKeyPtr = true ∧
    src.dataLen = 165 ∧ dst.dataLen = 165 ∧
    (memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∨ memReadU32 mem (src.dataPtr + 72) = 1) ∧
    amt.toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat ∧
    (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 ∧
    memReadU64 mem' (src.dataPtr + 64) = memReadU64 mem (src.dataPtr + 64) - amt ∧
    memReadU64 mem' (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) + amt ∧
    (∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 65 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
      ¬ inSpan src.lamportsPtr 8 x → ¬ inSpan dst.lamportsPtr 8 x → mem' x = mem x) ∧
    (memReadU32 mem (src.dataPtr + 72) = 0 →
      memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∧
      ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 8 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
        ¬ inSpan src.lamportsPtr 8 x → ¬ inSpan dst.lamportsPtr 8 x → mem' x = mem x) := by
  have hBase := defaultCpiHandler_splTransferChecked_ok mem mem' inv src mint dst auth rest hProg hLen hOp hInfos hOk
  have hGen := defaultCpiHandler_splTransferChecked_general_frame mem mem' inv src mint dst auth rest hProg hLen hOp hInfos hOk hSrcDNW hDstDNW hSrcLNW hDstLNW
  rcases hBase with ⟨hW0, hW2, hS3, hSrcOwn, _, hDstOwn, hSrcSz, hDstSz, _, _, _, _, _, _, _, hAmtLe, _, hNonNatSpec⟩
  rcases hGen with ⟨_, hAuth, hGenFrame⟩
  have hNatSpec :
      (memReadU64 mem (dst.dataPtr + 64)).toNat + (memReadU64 mem (inv.dataPtr + 1)).toNat < 2 ^ 64 ∧
      memReadU64 mem' (src.dataPtr + 64) = memReadU64 mem (src.dataPtr + 64) - memReadU64 mem (inv.dataPtr + 1) ∧
      memReadU64 mem' (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) + memReadU64 mem (inv.dataPtr + 1) ∧
      (memReadU32 mem (src.dataPtr + 72) = 0 →
        ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 8 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
          ¬ inSpan src.lamportsPtr 8 x → ¬ inSpan dst.lamportsPtr 8 x → mem' x = mem x) := by
    by_cases hNN : memReadU32 mem (src.dataPtr + 109) = 0
    · rcases hNonNatSpec hNotSelf hNN hDisjSD hSrcDNW hDstDNW with ⟨hOv, hS', hD', _⟩
      exact ⟨hOv, hS', hD', fun hDel0 x hx1 hx2 _ _ =>
        (defaultCpiHandler_splTransferChecked_delZero_frame mem mem' inv src mint dst auth rest
          hProg hLen hOp hInfos hOk hDel0 hNN (by omega) hDstDNW).2 x hx1 hx2⟩
    · have hNatT : (memReadU32 mem (src.dataPtr + 109) != 0) = true := bne_iff_ne.mpr hNN
      rcases hProg with ⟨hw0, hw1, hw2, hw3⟩
      have hNotSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
          memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by rw [hw0, hw1, hw2, hw3]; decide
      have hIsTok : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 && memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
          memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c && memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by rw [hw0, hw1, hw2, hw3]; decide
      have hLen1 : ¬ (inv.dataLen < 1) := fun hlt => by have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; have : (1 : UInt64).toNat = 1 := rfl; have : (10 : UInt64).toNat = 10 := rfl; omega
      have hLen10 : ¬ (inv.dataLen < 10) := fun hlt => by have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
      unfold defaultCpiHandler at hOk
      simp only [hNotSys, hIsTok, hLen1, hLen10, hOp, hInfos, Bool.false_eq_true, ↓reduceIte,
        show ((12 : UInt8) == 3) = false by decide, show ((12 : UInt8) == 12) = true by decide] at hOk
      by_cases hMintBad : (!memEq32 mem mint.ownerPtr inv.progKeyPtr || !(mint.dataLen == 82) ||
          mem (mint.dataPtr + 45) != 1 || mem (mint.dataPtr + 44) != mem (inv.dataPtr + 9) ||
          !memEq32 mem src.dataPtr mint.keyPtr) = true
      · simp only [hMintBad, ↓reduceIte] at hOk; cases hOk
      simp only [hMintBad, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hVABad : (!(cpiCalleeIsWritable mem inv 0 src && cpiCalleeIsWritable mem inv 2 dst &&
          cpiCalleeIsSigner mem inv 3 auth && memEq32 mem src.ownerPtr inv.progKeyPtr &&
          memEq32 mem dst.ownerPtr inv.progKeyPtr && (src.dataLen == 165) && (dst.dataLen == 165) &&
          (mem (src.dataPtr + 108) == 1) && (mem (dst.dataPtr + 108) == 1) &&
          memEq32 mem src.dataPtr dst.dataPtr)) = true
      · simp only [hVABad, ↓reduceIte] at hOk; cases hOk
      simp only [hVABad, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hNatMis : ((memReadU32 mem (src.dataPtr + 109) != 0) != (memReadU32 mem (dst.dataPtr + 109) != 0)) = true
      · simp only [hNatMis, ↓reduceIte] at hOk; cases hOk
      simp only [hNatMis, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hNoAuth : (!memEq32 mem (src.dataPtr + 32) auth.keyPtr &&
          !(!memEq32 mem (src.dataPtr + 32) auth.keyPtr && memReadU32 mem (src.dataPtr + 72) == 1 &&
            memEq32 mem (src.dataPtr + 76) auth.keyPtr && decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1)))) = true
      · simp only [hNoAuth, ↓reduceIte] at hOk; cases hOk
      simp only [hNoAuth, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hLowBal : memReadU64 mem (src.dataPtr + 64) < memReadU64 mem (inv.dataPtr + 1)
      · simp only [hLowBal, ↓reduceIte] at hOk; cases hOk
      simp only [hLowBal, hNotSelf, Bool.false_eq_true, ↓reduceIte] at hOk
      let amt := memReadU64 mem (inv.dataPtr + 1)
      let isDel := !memEq32 mem (src.dataPtr + 32) auth.keyPtr && (memReadU32 mem (src.dataPtr + 72) == 1) &&
        memEq32 mem (src.dataPtr + 76) auth.keyPtr && decide (memReadU64 mem (src.dataPtr + 121) ≥ amt)
      let m0 := if isDel then
          let newDel := memReadU64 mem (src.dataPtr + 121) - amt
          let md := memWriteU64 mem (src.dataPtr + 121) newDel
          if newDel == 0 then memZeroBytes md (src.dataPtr + 72) 36 else md
        else mem
      let m1 := memWriteU64 m0 (src.dataPtr + 64) (memReadU64 mem (src.dataPtr + 64) - amt)
      let dstAmt := memReadU64 m1 (dst.dataPtr + 64)
      let m2 := memWriteU64 m1 (dst.dataPtr + 64) (dstAmt + amt)
      change (if dstAmt + amt < dstAmt then (1, mem)
        else if (memReadU32 mem (src.dataPtr + 109) != 0) = true then
          if (decide (memReadU64 m2 src.lamportsPtr < amt) || decide (memReadU64 m2 dst.lamportsPtr + amt < memReadU64 m2 dst.lamportsPtr)) = true then (1, mem)
          else (0, memWriteU64 (memWriteU64 m2 src.lamportsPtr (memReadU64 m2 src.lamportsPtr - amt)) dst.lamportsPtr (memReadU64 m2 dst.lamportsPtr + amt))
        else (0, m2)) = (0, mem') at hOk
      by_cases hOv : dstAmt + amt < dstAmt
      · simp -zeta only [hOv, ↓reduceIte] at hOk; cases hOk
      · simp -zeta only [hOv, hNatT, ↓reduceIte] at hOk
        by_cases hLamBad : (decide (memReadU64 m2 src.lamportsPtr < amt) ||
            decide (memReadU64 m2 dst.lamportsPtr + amt < memReadU64 m2 dst.lamportsPtr)) = true
        · simp -zeta only [hLamBad, ↓reduceIte] at hOk; cases hOk
        simp -zeta only [hLamBad, Bool.false_eq_true, ↓reduceIte] at hOk
        injection hOk with _ hm'; subst hm'
        have h8 : (8 : UInt64).toNat = 8 := rfl; have h57 : (57 : UInt64).toNat = 57 := rfl; have h65 : (65 : UInt64).toNat = 65 := rfl
        have h72Eq : src.dataPtr + 72 = src.dataPtr + 64 + 8 := by rw [u64_add_assoc]; rfl
        have h121Eq : src.dataPtr + 121 = src.dataPtr + 64 + 57 := by rw [u64_add_assoc]; rfl
        have h72NW : (src.dataPtr + 72).toNat + 36 ≤ 2 ^ 64 := by rw [h72Eq, u64_add_toNat_noWrap (by omega), h8]; omega
        have h121NW : (src.dataPtr + 121).toNat + 8 ≤ 2 ^ 64 := by rw [h121Eq, u64_add_toNat_noWrap (by omega), h57]; omega
        have hm0_out : ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 65 x → m0 x = mem x := fun x hx => by
          dsimp only [m0]; split
          · have hx121 : ¬ inSpan (src.dataPtr + 121) 8 x := fun hin => hx <| by unfold inSpan at hin ⊢; rw [h121Eq, u64_add_toNat_noWrap (by omega), h57] at hin; omega
            have hx72 : ¬ inSpanNat (src.dataPtr + 72) 36 x := fun hin => hx <| by unfold inSpanNat at hin; unfold inSpan; rw [h72Eq, u64_add_toNat_noWrap (by omega), h8] at hin; omega
            split
            · rw [memZeroBytes_outside _ _ x 36 h72NW hx72, memWriteU64_outside mem _ x _ h121NW hx121]
            · exact memWriteU64_outside mem _ x _ h121NW hx121
          · rfl
        have hSubDisj : spansDisjoint (src.dataPtr + 64) 8 (dst.dataPtr + 64) 8 := by
          unfold spansDisjoint at hDisjSD ⊢; exact hDisjSD.elim (fun h1 => Or.inl (by omega)) (fun h2 => Or.inr (by omega))
        have hDstEq : dstAmt = memReadU64 mem (dst.dataPtr + 64) := by
          dsimp only [dstAmt, m1]
          rw [memReadU64_writeU64_disjoint m0 (src.dataPtr + 64) (dst.dataPtr + 64) _ (by omega) hDstDNW hSubDisj]
          exact readU64_eq_of_memEqRange (s1 := { SvmState.empty with mem := m0 }) (s2 := { SvmState.empty with mem := mem }) hDstDNW
            (fun x hx => hm0_out x (not_inSpan_of_spansDisjoint hDisjSD hx))
        refine ⟨by rw [hDstEq] at hOv; exact (u64_add_ge_self_iff _ _).mp (UInt64.not_lt.mp hOv), ?_, ?_, fun hDel0 x hxS hxD hxSL hxDL => ?_⟩
        · rw [memReadU64_writeU64_disjoint _ _ _ _ hDstLNW (by omega) hDisjDL_SD,
              memReadU64_writeU64_disjoint _ _ _ _ hSrcLNW (by omega) hDisjSL_SD,
              memReadU64_writeU64_disjoint _ _ _ _ hDstDNW (by omega) (spansDisjoint_symm hSubDisj), memReadU64_writeU64_same]
        · rw [memReadU64_writeU64_disjoint _ _ _ _ hDstLNW hDstDNW hDisjDL_DD,
              memReadU64_writeU64_disjoint _ _ _ _ hSrcLNW hDstDNW hDisjSL_DD, memReadU64_writeU64_same, hDstEq]
        · have hDelF : isDel = false := by dsimp only [isDel]; rw [hDel0, show ((0 : UInt32) == 1) = false by decide]; simp
          rw [memWriteU64_outside _ _ x _ hDstLNW hxDL, memWriteU64_outside _ _ x _ hSrcLNW hxSL]
          dsimp only [m2, m1]; rw [memWriteU64_outside _ _ x _ hDstDNW hxD, memWriteU64_outside _ _ x _ (by omega) hxS]
          dsimp only [m0]; rw [hDelF]; simp
  refine ⟨hW0, hW2, hS3, hSrcOwn, hDstOwn, hSrcSz, hDstSz, hAuth, hAmtLe, hNatSpec.1, hNatSpec.2.1, hNatSpec.2.2.1, hGenFrame, fun hDel0 => ?_⟩
  exact ⟨hAuth.elim id (fun hd => by rw [hDel0] at hd; exact absurd hd (by decide)), hNatSpec.2.2.2 hDel0⟩

private theorem writeMeta_slot {m : Ptr} {acc : AccountView} {w sg : UInt8} {s s' : SvmState}
    (h : CPI.writeMeta m acc w sg s = .ok () s') : s'.slot = s.slot := by
  unfold CPI.writeMeta storeU64 storeU8 rawStoreU64 rawStoreU8 at h; simp only [Bind.bind, SolanaM.bind] at h; cases h; rfl

private theorem writeAccountInfo_slot {p : Ptr} {acc : AccountView} {s s' : SvmState}
    (h : CPI.writeAccountInfo p acc s = .ok () s') : s'.slot = s.slot := by
  unfold CPI.writeAccountInfo AccountView.dataLen storeU64 storeU8 rawStoreU64 rawStoreU8 rawLoadU64 rawLoadU8 at h; simp only [Bind.bind, SolanaM.bind] at h; cases h; rfl

private theorem writeInstruction_slot {ix pk mp nm dp dl : UInt64} {s s' : SvmState}
    (h : CPI.writeInstruction ix pk mp nm dp dl s = .ok () s') : s'.slot = s.slot := by
  unfold CPI.writeInstruction storeU64 rawStoreU64 at h; simp only [Bind.bind, SolanaM.bind] at h; cases h; rfl

private def Pda3BufAtB (s : SvmState) (sbuf : Ptr) (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) : Prop :=
  s.readU32 sbuf = tagU32 ∧ s.mem (sbuf + 4) = bump ∧
  s.readU64 (sbuf + 8) = sbuf ∧ s.readU64 (sbuf + 16) = 4 ∧
  s.readU64 (sbuf + 24) = keySeedPtr ∧ s.readU64 (sbuf + 32) = 32 ∧
  s.readU64 (sbuf + 40) = sbuf + 4 ∧ s.readU64 (sbuf + 48) = 1 ∧
  s.readU64 (sbuf + 56) = sbuf + 8 ∧ s.readU64 (sbuf + 64) = 3

private theorem pda3_stores_bind_ok_b {k : SolanaM Unit} {sbuf keySeedPtr : Ptr} {tagU32 : UInt32} {bump : UInt8}
    {s sPost : SvmState} (hNW : sbuf.toNat + 72 ≤ 2 ^ 64)
    (hOk : (do storeU32 sbuf 0 tagU32; storeU8 sbuf 4 bump
               storeU64 (sbuf + 8) 0 sbuf; storeU64 (sbuf + 8) 8 4; storeU64 (sbuf + 8) 16 keySeedPtr
               storeU64 (sbuf + 8) 24 32; storeU64 (sbuf + 8) 32 (sbuf + 4); storeU64 (sbuf + 8) 40 1
               storeU64 (sbuf + 56) 0 (sbuf + 8); storeU64 (sbuf + 56) 8 3; k) s = .ok () sPost) :
    ∃ s', s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
      s'.slot = s.slot ∧ Pda3BufAtB s' sbuf tagU32 keySeedPtr bump ∧
      (∀ x : UInt64, ¬ inSpanNat sbuf 72 x → s'.mem x = s.mem x) ∧ k s' = .ok () sPost := by
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s1, h1, hOk⟩; rw [storeU32_ok_iff] at h1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s2, h2, hOk⟩; rw [storeU8_ok_iff] at h2
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s3, h3, hOk⟩; rw [storeU64_ok_iff] at h3
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s4, h4, hOk⟩; rw [storeU64_ok_iff] at h4
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s5, h5, hOk⟩; rw [storeU64_ok_iff] at h5
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s6, h6, hOk⟩; rw [storeU64_ok_iff] at h6
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s7, h7, hOk⟩; rw [storeU64_ok_iff] at h7
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s8, h8, hOk⟩; rw [storeU64_ok_iff] at h8
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s9, h9, hOk⟩; rw [storeU64_ok_iff] at h9
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s10, h10, hK⟩; rw [storeU64_ok_iff] at h10
  simp only [u64_add_0, u64_add_assoc, show (8 : UInt64) + 8 = 16 from rfl, show (8 : UInt64) + 16 = 24 from rfl,
    show (8 : UInt64) + 24 = 32 from rfl, show (8 : UInt64) + 32 = 40 from rfl,
    show (8 : UInt64) + 40 = 48 from rfl, show (56 : UInt64) + 8 = 64 from rfl] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hD : ∀ (st : SvmState) (p q v : UInt64), p.toNat + 8 ≤ 72 → q.toNat + 8 ≤ 72 →
      (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) → (st.writeU64 (sbuf + q) v).readU64 (sbuf + p) = st.readU64 (sbuf + p) :=
    fun st p q v hp hq hd => by
      have hpn := u64_add_toNat_noWrap (a := sbuf) (b := p) (by omega); have hqn := u64_add_toNat_noWrap (a := sbuf) (b := q) (by omega)
      exact readU64_writeU64_disjoint_span st _ _ v (by omega) (by omega) (by unfold spansDisjoint; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hO : ∀ (st : SvmState) (off v x : UInt64), off.toNat + 8 ≤ 72 → ¬ inSpanNat sbuf 72 x → (st.writeU64 (sbuf + off) v).mem x = st.mem x :=
    fun st off v x hf hx => by
      have ho := u64_add_toNat_noWrap (a := sbuf) (b := off) (by omega)
      exact mem_writeU64_outside_span st _ x v (by omega) fun hin => hx ⟨by unfold inSpan at hin; omega, by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega⟩
  have hM : ∀ (st : SvmState) (off v x : UInt64), 8 ≤ off.toNat → off.toNat + 8 ≤ 72 → x.toNat < sbuf.toNat + 8 → (st.writeU64 (sbuf + off) v).mem x = st.mem x :=
    fun st off v x h1' h2' hx => by
      have ho := u64_add_toNat_noWrap (a := sbuf) (b := off) (by omega)
      exact mem_writeU64_outside_span st _ x v (by omega) fun hin => by unfold inSpan at hin; omega
  have h4p := cpi_ptr_add (b := sbuf) 4 4 (by omega)
  have hS2_10 : ∀ x : UInt64, x.toNat < sbuf.toNat + 8 → s10.mem x = s2.mem x := fun x hx => by
    rw [h10, hM _ 64 _ x (by decide) (by decide) hx, h9, hM _ 56 _ x (by decide) (by decide) hx,
        h8, hM _ 48 _ x (by decide) (by decide) hx, h7, hM _ 40 _ x (by decide) (by decide) hx,
        h6, hM _ 32 _ x (by decide) (by decide) hx, h5, hM _ 24 _ x (by decide) (by decide) hx,
        h4, hM _ 16 _ x (by decide) (by decide) hx, h3, hM _ 8 _ x (by decide) (by decide) hx]
  refine ⟨s10, by rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl,
    by rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl,
    by rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl,
    by rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [h10, SvmState.readU64_writeU64_same]⟩, fun x hx => ?_, hK⟩
  · rw [readU32_eq_of_mem_agree (s2 := s1) (by omega) (fun x hx => by
      unfold inSpanNat at hx; rw [hS2_10 x (by omega), h2, mem_writeU8_ne _ _ x _ (fun heq => by subst heq; omega)]),
      h1, readU32_writeU32_same]
  · rw [hS2_10 _ (by omega), h2, mem_writeU8_same]
  · rw [h10, hD _ 8 64 _ (by decide) (by decide) (by decide), h9, hD _ 8 56 _ (by decide) (by decide) (by decide),
        h8, hD _ 8 48 _ (by decide) (by decide) (by decide), h7, hD _ 8 40 _ (by decide) (by decide) (by decide),
        h6, hD _ 8 32 _ (by decide) (by decide) (by decide), h5, hD _ 8 24 _ (by decide) (by decide) (by decide),
        h4, hD _ 8 16 _ (by decide) (by decide) (by decide), h3, SvmState.readU64_writeU64_same]
  · rw [h10, hD _ 16 64 _ (by decide) (by decide) (by decide), h9, hD _ 16 56 _ (by decide) (by decide) (by decide),
        h8, hD _ 16 48 _ (by decide) (by decide) (by decide), h7, hD _ 16 40 _ (by decide) (by decide) (by decide),
        h6, hD _ 16 32 _ (by decide) (by decide) (by decide), h5, hD _ 16 24 _ (by decide) (by decide) (by decide),
        h4, SvmState.readU64_writeU64_same]
  · rw [h10, hD _ 24 64 _ (by decide) (by decide) (by decide), h9, hD _ 24 56 _ (by decide) (by decide) (by decide),
        h8, hD _ 24 48 _ (by decide) (by decide) (by decide), h7, hD _ 24 40 _ (by decide) (by decide) (by decide),
        h6, hD _ 24 32 _ (by decide) (by decide) (by decide), h5, SvmState.readU64_writeU64_same]
  · rw [h10, hD _ 32 64 _ (by decide) (by decide) (by decide), h9, hD _ 32 56 _ (by decide) (by decide) (by decide),
        h8, hD _ 32 48 _ (by decide) (by decide) (by decide), h7, hD _ 32 40 _ (by decide) (by decide) (by decide),
        h6, SvmState.readU64_writeU64_same]
  · rw [h10, hD _ 40 64 _ (by decide) (by decide) (by decide), h9, hD _ 40 56 _ (by decide) (by decide) (by decide),
        h8, hD _ 40 48 _ (by decide) (by decide) (by decide), h7, SvmState.readU64_writeU64_same]
  · rw [h10, hD _ 48 64 _ (by decide) (by decide) (by decide), h9, hD _ 48 56 _ (by decide) (by decide) (by decide),
        h8, SvmState.readU64_writeU64_same]
  · rw [h10, hD _ 56 64 _ (by decide) (by decide) (by decide), h9, SvmState.readU64_writeU64_same]
  · rw [h10, hO _ 64 _ x (by decide) hx, h9, hO _ 56 _ x (by decide) hx, h8, hO _ 48 _ x (by decide) hx,
        h7, hO _ 40 _ x (by decide) hx, h6, hO _ 32 _ x (by decide) hx, h5, hO _ 24 _ x (by decide) hx,
        h4, hO _ 16 _ x (by decide) hx, h3, hO _ 8 _ x (by decide) hx,
        h2, mem_writeU8_ne _ _ x _ (fun heq => hx ⟨by rw [heq, h4p]; omega, by rw [heq, h4p]; omega⟩),
        h1, mem_writeU32_outside _ _ x _ (by omega) (fun hin => hx ⟨hin.1, by have := hin.2; have : (4 : UInt64).toNat = 4 := rfl; omega⟩)]

private theorem pda3_derive_from_buf_b {s s0 : SvmState} {sbuf keySeedPtr keyPtr : Ptr}
    {tagU32 : UInt32} {bump : UInt8} {progBytes : List UInt8}
    (hSbufPos : 0 < sbuf.toNat) (hSbufNW : sbuf.toNat + 72 < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 ≤ 2 ^ 64)
    (hKeyLo : ACC_MEM_LO.toNat ≤ keyPtr.toNat) (hKeyNW : keyPtr.toNat + 32 ≤ 2 ^ 64)
    (hAbv : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s.mem x = s0.mem x)
    (hBuf : Pda3BufAtB s sbuf tagU32 keySeedPtr bump)
    (hSigned : cpiSignedBySeeds s.mem progBytes keyPtr (sbuf + 56) 1 = true) :
    pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) progBytes =
      pubkeyToBytes (readPubkey s0 keyPtr) := by
  have hHiLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  rcases hBuf with ⟨hTag, hBump, hA0, hL0, hA1, hL1, hA2, hL2, hS0, hSL⟩
  have hNe : ∀ c : UInt64, c.toNat ≤ 64 → sbuf + c ≠ 0 := fun c hc h => by
    have := congrArg UInt64.toNat h; rw [u64_add_toNat_noWrap (by omega)] at this; change _ = 0 at this; omega
  have hSeedNe : keySeedPtr ≠ 0 := fun h => by
    have := congrArg UInt64.toNat h; change keySeedPtr.toNat = 0 at this
    have : 0 < ACC_MEM_LO.toNat := by decide
    omega
  have hSbufNe : sbuf ≠ 0 := fun h => by have := congrArg UInt64.toNat h; change sbuf.toNat = 0 at this; omega
  unfold cpiSignedBySeeds cpiSignedBySeedsLoop at hSigned
  simp only [show ((1 : UInt64) == 0) = false by decide, show decide ((1 : UInt64) > MAX_CPI_SIGNERS) = false by decide,
    beq_false_of_ne (hNe 56 (by decide)), Bool.false_or, show (1 : UInt64).toNat = 1 from rfl, cpiSignedBySeedsLoop] at hSigned
  have hS0' : memReadU64 s.mem (sbuf + 56) = sbuf + 8 := hS0
  have hSL' : memReadU64 s.mem (sbuf + 56 + 8) = 3 := by rw [u64_add_assoc, show (56 : UInt64) + 8 = 64 from rfl]; exact hSL
  simp only [hS0', hSL', show decide ((3 : UInt64) > MAX_PDA_SEEDS) = false by decide,
    show ((3 : UInt64) != 0) = true by decide, beq_false_of_ne (hNe 8 (by decide)), Bool.true_and, Bool.false_or, Bool.or_false] at hSigned
  by_cases hPL : (progBytes.length != 32) = true
  · simp [hPL] at hSigned
  · simp only [hPL, Bool.false_eq_true, ↓reduceIte, show (3 : UInt64).toNat = 3 from rfl] at hSigned
    have hA0' : memReadU64 s.mem (sbuf + 8) = sbuf := hA0
    have hL0' : memReadU64 s.mem (sbuf + 8 + 8) = 4 := by rw [u64_add_assoc, show (8 : UInt64) + 8 = 16 from rfl]; exact hL0
    have hA1' : memReadU64 s.mem (sbuf + 8 + 16) = keySeedPtr := by rw [u64_add_assoc, show (8 : UInt64) + 16 = 24 from rfl]; exact hA1
    have hL1' : memReadU64 s.mem (sbuf + 8 + 16 + 8) = 32 := by rw [u64_add_assoc, u64_add_assoc, show (8 : UInt64) + (16 + 8) = 32 from rfl]; exact hL1
    have hA2' : memReadU64 s.mem (sbuf + 8 + 16 + 16) = sbuf + 4 := by rw [u64_add_assoc, u64_add_assoc, show (8 : UInt64) + (16 + 16) = 40 from rfl]; exact hA2
    have hL2' : memReadU64 s.mem (sbuf + 8 + 16 + 16 + 8) = 1 := by rw [u64_add_assoc, u64_add_assoc, u64_add_assoc, show (8 : UInt64) + (16 + (16 + 8)) = 48 from rfl]; exact hL2
    have hDec : decodeSignerSeedGroup s.mem (sbuf + 8) 3 =
        some (memReadBytes s.mem sbuf 4 ++ (memReadBytes s.mem keySeedPtr 32 ++ memReadBytes s.mem (sbuf + 4) 1)) := by
      simp only [decodeSignerSeedGroup, hA0', hL0', hA1', hL1', hA2', hL2',
        show decide ((4 : UInt64) > MAX_PDA_SEED_LEN) = false by decide, show decide ((32 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
        show decide ((1 : UInt64) > MAX_PDA_SEED_LEN) = false by decide, show ((4 : UInt64) != 0) = true by decide,
        show ((32 : UInt64) != 0) = true by decide, show ((1 : UInt64) != 0) = true by decide,
        beq_false_of_ne hSbufNe, beq_false_of_ne hSeedNe, beq_false_of_ne (hNe 4 (by decide)),
        Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        show (4 : UInt64).toNat = 4 from rfl, show (32 : UInt64).toNat = 32 from rfl, show (1 : UInt64).toNat = 1 from rfl, List.append_nil]
    rw [hDec] at hSigned; dsimp only at hSigned
    have hSigned := (Bool.and_eq_true_iff.mp hSigned).1
    rw [beq_iff_eq, cpi_memReadBytes_4, cpi_memReadBytes_32, cpi_memReadBytes_32,
        show memReadU32 s.mem sbuf = s.readU32 sbuf from rfl, hTag,
        readPubkey_eq_of_mem_agree (s2 := s0) hSeedNW (fun x hx => hAbv x (by unfold inSpanNat at hx; omega)),
        readPubkey_eq_of_mem_agree (s2 := s0) hKeyNW (fun x hx => hAbv x (by unfold inSpanNat at hx; omega))] at hSigned
    simp only [memReadBytes, hBump] at hSigned
    unfold pdaDerive pda3SeedsBytes; simp only [List.append_assoc] at hSigned ⊢; simpa using hSigned

private theorem cpi_decodeInfo_eq {sPrep sInfo s0 : SvmState} {ptr : Ptr} {acc : AccountView}
    (hNW : ptr.toNat + 51 < 2 ^ 64) (hEq : ∀ x, inSpanNat ptr 51 x → sPrep.mem x = sInfo.mem x)
    (h0 : sInfo.readU64 ptr = AccountView.keyPtr acc) (h1 : sInfo.readU64 (ptr + 8) = acc + ABI.accLamportsOffset)
    (h2 : sInfo.readU64 (ptr + 16) = s0.readU64 (acc + ABI.accDataLenOffset))
    (h3 : sInfo.readU64 (ptr + 24) = AccountView.dataPtr acc) (h4 : sInfo.readU64 (ptr + 32) = AccountView.ownerPtr acc)
    (h5 : sInfo.mem (ptr + 48) = s0.mem (acc + ABI.accIsSignerOffset))
    (h6 : sInfo.mem (ptr + 49) = s0.mem (acc + ABI.accIsWritableOffset)) :
    ({ infoPtr := ptr, keyPtr := memReadU64 sPrep.mem ptr, lamportsPtr := memReadU64 sPrep.mem (ptr + 8),
       dataLen := memReadU64 sPrep.mem (ptr + 16), dataPtr := memReadU64 sPrep.mem (ptr + 24),
       ownerPtr := memReadU64 sPrep.mem (ptr + 32), isSigner := sPrep.mem (ptr + 48) != 0,
       isWritable := sPrep.mem (ptr + 49) != 0 } : CpiAccountInfo) =
    { infoPtr := ptr, keyPtr := AccountView.keyPtr acc, lamportsPtr := acc + ABI.accLamportsOffset,
      dataLen := s0.readU64 (acc + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr acc,
      ownerPtr := AccountView.ownerPtr acc, isSigner := s0.mem (acc + ABI.accIsSignerOffset) != 0,
      isWritable := s0.mem (acc + ABI.accIsWritableOffset) != 0 } := by
  have hR64 : ∀ off : UInt64, off.toNat + 8 ≤ 51 → memReadU64 sPrep.mem (ptr + off) = sInfo.readU64 (ptr + off) := fun off ho => by
    have hO := u64_add_toNat_noWrap (a := ptr) (b := off) (by omega); rw [memReadU64_eq_readU64]
    exact readU64_eq_of_mem_agree (by omega) fun x hx => hEq x ⟨by unfold inSpanNat at hx; omega, by unfold inSpanNat at hx; omega⟩
  have hR8 : ∀ off : UInt64, off.toNat < 51 → sPrep.mem (ptr + off) = sInfo.mem (ptr + off) := fun off ho =>
    hEq _ ⟨by rw [u64_add_toNat_noWrap (by omega)]; omega, by rw [u64_add_toNat_noWrap (by omega)]; omega⟩
  rw [show memReadU64 sPrep.mem ptr = sInfo.readU64 ptr from by simpa [u64_add_0] using hR64 0 (by decide),
      hR64 8 (by decide), hR64 16 (by decide), hR64 24 (by decide), hR64 32 (by decide),
      hR8 48 (by decide), hR8 49 (by decide), h0, h1, h2, h3, h4, h5, h6]

private theorem cpi_tokenTransferCheckedSigned_ok
    (tokProg src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8)
    (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) (s s' : SvmState)
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hTok : accKey s tokProg = splTokenProgId)
    (hSrcNeDst : accKey s src ≠ accKey s dst)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 88 + SPL_TOKEN_SIZE.toNat < 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 88 + SPL_TOKEN_SIZE.toNat < 2 ^ 64)
    (hTokOk : ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 < 2 ^ 64)
    (hPdaOk : ACC_MEM_LO.toNat ≤ pda.toNat ∧ pda.toNat + 88 < 2 ^ 64)
    (hKeyOk : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat ∧ keySeedPtr.toNat + 32 ≤ 2 ^ 64)
    (hSrcDstDisj : src.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ dst.toNat ∨
                   dst.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ src.toNat)
    (hOk : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s = .ok () s') :
    s'.cpiHandler = defaultCpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot ∧
    StackStep s s' 448 ∧
    accOwner s src = splTokenProgId ∧ accOwner s dst = splTokenProgId ∧
    s.readU64 (src + ABI.accDataLenOffset) = 165 ∧ s.readU64 (dst + ABI.accDataLenOffset) = 165 ∧
    s.mem (src + ABI.accIsWritableOffset) ≠ 0 ∧ s.mem (dst + ABI.accIsWritableOffset) ≠ 0 ∧
    (s.mem (pda + ABI.accIsSignerOffset) ≠ 0 ∨
      pdaDerive (pda3SeedsBytes tagU32 (readPubkey s keySeedPtr) bump) s.callerProgramId =
        pubkeyToBytes (accKey s pda)) ∧
    (readPubkey s (AccountView.dataPtr src + 32) = accKey s pda ∨
      s.readU32 (AccountView.dataPtr src + 72) = 1) ∧
    amt.toNat ≤ (s.readU64 (AccountView.dataPtr src + 64)).toNat ∧
    (s.readU64 (AccountView.dataPtr dst + 64)).toNat + amt.toNat < 2 ^ 64 ∧
    s'.readU64 (AccountView.dataPtr src + 64) = s.readU64 (AccountView.dataPtr src + 64) - amt ∧
    s'.readU64 (AccountView.dataPtr dst + 64) = s.readU64 (AccountView.dataPtr dst + 64) + amt ∧
    (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr src + 64) 65 x →
      ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
      ¬ inSpan (src + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (dst + ABI.accLamportsOffset) 8 x →
      s'.mem x = s.mem x) ∧
    (s.readU32 (AccountView.dataPtr src + 72) = 0 →
      readPubkey s (AccountView.dataPtr src + 32) = accKey s pda ∧
      ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr src + 64) 8 x →
        ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
        ¬ inSpan (src + ABI.accLamportsOffset) 8 x →
        ¬ inSpan (dst + ABI.accLamportsOffset) 8 x →
        s'.mem x = s.mem x) := by
  have hDef : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump =
      (do let sbuf ← stackAlloc 104
          storeU64 sbuf 0 src; storeU64 sbuf 8 mint; storeU64 sbuf 16 dst; storeU64 sbuf 24 pda
          storeU32 (sbuf + 32) 0 tagU32; storeU8 (sbuf + 32) 4 bump
          storeU64 (sbuf + 40) 0 (sbuf + 32); storeU64 (sbuf + 40) 8 4; storeU64 (sbuf + 40) 16 keySeedPtr
          storeU64 (sbuf + 40) 24 32; storeU64 (sbuf + 40) 32 (sbuf + 32 + 4); storeU64 (sbuf + 40) 40 1
          storeU64 (sbuf + 88) 0 (sbuf + 40); storeU64 (sbuf + 88) 8 3
          let source ← loadU64 sbuf 0; let m ← loadU64 sbuf 8; let dest ← loadU64 sbuf 16; let auth ← loadU64 sbuf 24
          let buf ← stackAlloc 344; let metas := buf + 40; let infos := buf + 104; let data := buf + 328
          storeU8 data 0 12; storeU64 data 1 amt; storeU8 data 9 dec
          CPI.writeMeta metas source 1 0; CPI.writeMeta (metas + 16) m 0 0
          CPI.writeMeta (metas + 32) dest 1 0; CPI.writeMeta (metas + 48) auth 0 1
          CPI.writeAccountInfo infos source; CPI.writeAccountInfo (infos + 56) m
          CPI.writeAccountInfo (infos + 112) dest; CPI.writeAccountInfo (infos + 168) auth
          CPI.writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10
          let signersLen : UInt64 := if (sbuf + 88) == 0 then 0 else 1
          let rc ← sysInvokeSignedC buf infos 4 (sbuf + 88) signersLen; SolanaM.require (rc == 0) rc) := rfl
  rw [hDef] at hOk
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨a, s1, hAl1, hOk⟩
  rw [stackAlloc_ok_iff, show ((104 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 104 by decide] at hAl1
  rcases hAl1 with ⟨hAEq, hs1⟩; subst hs1
  have hANat : a.toNat = s.stackSp.toNat - 104 := by rw [hAEq]; exact u64_sub_toNat_noWrap (by change 104 ≤ s.stackSp.toNat; omega)
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sW0, hW0, hOk⟩; rw [storeU64_ok_iff] at hW0
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sW1, hW1, hOk⟩; rw [storeU64_ok_iff] at hW1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sW2, hW2, hOk⟩; rw [storeU64_ok_iff] at hW2
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sA0, hW3, hOk⟩; rw [storeU64_ok_iff] at hW3
  have hsA0 : sA0 = writePubkey { s with stackSp := a } a ⟨src, mint, dst, pda⟩ := by rw [hW3, hW2, hW1, hW0, u64_add_0]; rfl
  have ha32 := cpi_ptr_add (b := a) 32 32 (by omega)
  rw [show a + 40 = a + 32 + 8 by rw [u64_add_assoc]; rfl, show a + 88 = a + 32 + 56 by rw [u64_add_assoc]; rfl] at hOk
  obtain ⟨sA, hASp, hACpi, hACal, hASlot, hPdaBuf, hPdaOut, hOk⟩ := pda3_stores_bind_ok_b (by omega) hOk
  have hS4r := readPubkey_writePubkey_same { s with stackSp := a } a ⟨src, mint, dst, pda⟩ (by omega)
  unfold readPubkey at hS4r; injection hS4r with hS4_0 hS4_1 hS4_2 hS4_3
  have hEqA0 : ∀ p : UInt64, p.toNat + 8 ≤ a.toNat + 32 → sA.readU64 p = sA0.readU64 p := fun p hp =>
    readU64_eq_of_mem_agree (by omega) fun x hx => hPdaOut x (fun hin => by unfold inSpanNat at hx hin; omega)
  have hAOut : ∀ x : UInt64, ¬ inSpanNat a 104 x → sA.mem x = s.mem x := fun x hx => by
    rw [hPdaOut x (fun hin => hx ⟨by unfold inSpanNat at hin; omega, by unfold inSpanNat at hin; omega⟩), hsA0,
        mem_writePubkey_outside_span _ a x _ (by omega) (fun hin => hx ⟨hin.1, by have := hin.2; have : (32 : UInt64).toNat = 32 := rfl; omega⟩)]
  have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk
  have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk
  rw [u64_add_0, hEqA0 a (by omega), hEqA0 _ (by rw [cpi_ptr_add 8 8 (by omega)]; omega),
      hEqA0 _ (by rw [cpi_ptr_add 16 16 (by omega)]; omega), hEqA0 _ (by rw [cpi_ptr_add 24 24 (by omega)]; omega),
      hsA0, hS4_0, hS4_1, hS4_2, hS4_3] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨b, sB, hAl2, hOk⟩
  rw [stackAlloc_ok_iff, show ((344 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 344 by decide] at hAl2
  rcases hAl2 with ⟨hBEq, hsB⟩; subst hsB
  have hASpEq : sA.stackSp = a := by rw [hASp, hsA0]; rfl
  have hBNat : b.toNat = a.toNat - 344 := by rw [hBEq, hASpEq]; exact u64_sub_toNat_noWrap (by change 344 ≤ a.toNat; omega)
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD0, hD0, hOk⟩; rw [storeU8_ok_iff] at hD0
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD1, hD1, hOk⟩; rw [storeU64_ok_iff] at hD1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD2, hD2, hOk⟩; rw [storeU8_ok_iff] at hD2
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM0, hM0, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM1, hM1, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM2, hM2, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM3, hM3, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI0, hI0, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI1, hI1, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI2, hI2, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI3, hI3, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sPrep, hIx, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨rc, sSys, hSys, hReq⟩
  rw [require_ok_iff] at hReq; rcases hReq with ⟨hRcB, hs'⟩; subst hs'; have hRc0 : rc = 0 := beq_iff_eq.mp hRcB; subst hRc0
  simp only [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, show (40 : UInt64) + 32 = 72 from rfl,
    show (40 : UInt64) + 48 = 88 from rfl, show (104 : UInt64) + 56 = 160 from rfl,
    show (104 : UInt64) + 112 = 216 from rfl, show (104 : UInt64) + 168 = 272 from rfl] at hM1 hM2 hM3 hI1 hI2 hI3
  have hP : ∀ c : UInt64, c.toNat ≤ 344 → (b + c).toNat = b.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  have h328 := cpi_ptr_add (b := b) 328 328 (by omega)
  have h329 : (b + 328 + 1).toNat = b.toNat + 329 := by rw [cpi_ptr_add 1 1 (by omega), h328]
  have h337 : (b + 328 + 9).toNat = b.toNat + 337 := by rw [cpi_ptr_add 9 9 (by omega), h328]
  have hWData : ∀ x, ¬ inSpanNat (b + 328) 10 x → sD2.mem x = sA.mem x := fun x hx => by
    rw [hD2, hD1, hD0, u64_add_0,
        mem_writeU8_ne _ _ x _ (fun h => hx ⟨by rw [h, h337]; omega, by rw [h, h337]; omega⟩),
        mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => hx ⟨by have := hin.1; omega, by have := hin.2; have : (8 : UInt64).toNat = 8 := rfl; omega⟩),
        mem_writeU8_ne _ _ x _ (fun h => hx ⟨by rw [h]; omega, by rw [h]; omega⟩)]
  have hS_M0 := writeMeta_ok_spec _ _ _ _ _ _ (by rw [cpi_ptr_add 40 40 (by omega)]; omega) hM0
  have hS_M1 := writeMeta_ok_spec _ _ _ _ _ _ (by rw [cpi_ptr_add 56 56 (by omega)]; omega) hM1
  have hS_M2 := writeMeta_ok_spec _ _ _ _ _ _ (by rw [cpi_ptr_add 72 72 (by omega)]; omega) hM2
  have hS_M3 := writeMeta_ok_spec _ _ _ _ _ _ (by rw [cpi_ptr_add 88 88 (by omega)]; omega) hM3
  have hS_I0 := writeAccountInfo_ok_spec _ _ _ _ (by rw [cpi_ptr_add 104 104 (by omega)]; omega) hI0
  have hS_I1 := writeAccountInfo_ok_spec _ _ _ _ (by rw [cpi_ptr_add 160 160 (by omega)]; omega) hI1
  have hS_I2 := writeAccountInfo_ok_spec _ _ _ _ (by rw [cpi_ptr_add 216 216 (by omega)]; omega) hI2
  have hS_I3 := writeAccountInfo_ok_spec _ _ _ _ (by rw [cpi_ptr_add 272 272 (by omega)]; omega) hI3
  have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
  have hSub : ∀ (c : UInt64) (len : Nat) (x : UInt64), c.toNat + len ≤ 344 → ¬ inSpanNat b 344 x → ¬ inSpanNat (b + c) len x :=
    fun c len x hcl hx hin => hx ⟨by have := hin.1; rw [hP c (by omega)] at this; omega, by have := hin.2; rw [hP c (by omega)] at this; omega⟩
  have hPrepOutB : ∀ x, ¬ inSpanNat b 344 x → sPrep.mem x = sA.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => hx ⟨hin.1, by unfold inSpanNat at hin; omega⟩),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hSub 272 51 x (by decide) hx), hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hSub 216 51 x (by decide) hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hSub 160 51 x (by decide) hx), hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hSub 104 51 x (by decide) hx),
        hS_M3.2.2.2.2.2.2.2 x (hSub 88 10 x (by decide) hx), hS_M2.2.2.2.2.2.2.2 x (hSub 72 10 x (by decide) hx),
        hS_M1.2.2.2.2.2.2.2 x (hSub 56 10 x (by decide) hx), hS_M0.2.2.2.2.2.2.2 x (hSub 40 10 x (by decide) hx),
        hWData x (hSub 328 10 x (by decide) hx)]
  have hAbv : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sPrep.mem x = s.mem x := fun x hx =>
    (hPrepOutB x (fun hin => by unfold inSpanNat at hin; omega)).trans (hAOut x (fun hin => by unfold inSpanNat at hin; omega))
  have hStepAbv : ∀ (st1 st2 : SvmState) (c : UInt64) (len : Nat), c.toNat + len ≤ 344 →
      (∀ x, ¬ inSpanNat (b + c) len x → st2.mem x = st1.mem x) →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → st1.mem x = s.mem x) →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → st2.mem x = s.mem x) := fun st1 st2 c len hcl h1 h2 x hx => by
    rw [h1 x fun hin => by unfold inSpanNat at hin; rw [hP c (by omega)] at hin; omega]; exact h2 x hx
  have hAbvD2 : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sD2.mem x = s.mem x := fun x hx =>
    (hWData x (fun hin => by unfold inSpanNat at hin; omega)).trans (hAOut x (fun hin => by unfold inSpanNat at hin; omega))
  have hAbvM3 := hStepAbv _ _ 88 10 (by decide) hS_M3.2.2.2.2.2.2.2 (hStepAbv _ _ 72 10 (by decide) hS_M2.2.2.2.2.2.2.2
    (hStepAbv _ _ 56 10 (by decide) hS_M1.2.2.2.2.2.2.2 (hStepAbv _ _ 40 10 (by decide) hS_M0.2.2.2.2.2.2.2 hAbvD2)))
  have hAbvI0 := hStepAbv _ _ 104 51 (by decide) hS_I0.2.2.2.2.2.2.2.2.2.2.2 hAbvM3
  have hAbvI1 := hStepAbv _ _ 160 51 (by decide) hS_I1.2.2.2.2.2.2.2.2.2.2.2 hAbvI0
  have hAbvI2 := hStepAbv _ _ 216 51 (by decide) hS_I2.2.2.2.2.2.2.2.2.2.2.2 hAbvI1
  have hAccHdr : ∀ (st : SvmState) (acc : AccountView), ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 < 2 ^ 64 →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → st.mem x = s.mem x) →
      st.readU64 (acc + ABI.accDataLenOffset) = s.readU64 (acc + ABI.accDataLenOffset) ∧
      st.mem (acc + ABI.accIsSignerOffset) = s.mem (acc + ABI.accIsSignerOffset) ∧
      st.mem (acc + ABI.accIsWritableOffset) = s.mem (acc + ABI.accIsWritableOffset) := fun st acc hLo hNW hE => by
    have h80 := cpi_ptr_add (b := acc) ABI.accDataLenOffset 80 (by omega)
    have h1 := cpi_ptr_add (b := acc) ABI.accIsSignerOffset 1 (by omega)
    have h2 := cpi_ptr_add (b := acc) ABI.accIsWritableOffset 2 (by omega)
    exact ⟨readU64_eq_of_mem_agree (by omega) (fun x hx => hE x (by unfold inSpanNat at hx; omega)), hE _ (by omega), hE _ (by omega)⟩
  have hRSub : ∀ (c1 : UInt64) (l1 : Nat) (c2 : UInt64) (l2 : Nat), c1.toNat + l1 ≤ 344 → c2.toNat + l2 ≤ 344 →
      (c1.toNat + l1 ≤ c2.toNat ∨ c2.toNat + l2 ≤ c1.toNat) → ∀ x, inSpanNat (b + c1) l1 x → ¬ inSpanNat (b + c2) l2 x :=
    fun c1 l1 c2 l2 h1 h2 hd x hx hin => by unfold inSpanNat at hx hin; rw [hP c1 (by omega)] at hx; rw [hP c2 (by omega)] at hin; omega
  have hDataEq : ∀ x, inSpanNat (b + 328) 10 x → sPrep.mem x = sD2.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 272 51 (by decide) (by decide) (by decide) x hx),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 216 51 (by decide) (by decide) (by decide) x hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 160 51 (by decide) (by decide) (by decide) x hx),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 104 51 (by decide) (by decide) (by decide) x hx),
        hS_M3.2.2.2.2.2.2.2 x (hRSub 328 10 88 10 (by decide) (by decide) (by decide) x hx),
        hS_M2.2.2.2.2.2.2.2 x (hRSub 328 10 72 10 (by decide) (by decide) (by decide) x hx),
        hS_M1.2.2.2.2.2.2.2 x (hRSub 328 10 56 10 (by decide) (by decide) (by decide) x hx),
        hS_M0.2.2.2.2.2.2.2 x (hRSub 328 10 40 10 (by decide) (by decide) (by decide) x hx)]
  have hOp12 : sPrep.mem (b + 328) = 12 := by
    rw [hDataEq _ ⟨Nat.le_refl _, by omega⟩, hD2, hD1, hD0, u64_add_0,
        mem_writeU8_ne _ _ _ _ (fun h => by have := congrArg UInt64.toNat h; omega),
        mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => by unfold inSpan at hin; omega), mem_writeU8_same]
  have hAmt : memReadU64 sPrep.mem (b + 328 + 1) = amt := by
    rw [memReadU64_eq_readU64, readU64_eq_of_mem_agree (s2 := sD1) (by omega) (fun x hx => by
      unfold inSpanNat at hx; rw [hDataEq x ⟨by omega, by omega⟩, hD2, mem_writeU8_ne _ _ x _ (fun h => by subst h; omega)]),
      hD1, SvmState.readU64_writeU64_same]
  have hSpS : SPL_TOKEN_SIZE.toNat = 165 := rfl
  have hRS0 := hAccHdr sM3 src hSrcOk.1 (by omega) hAbvM3
  have hRS2 := hAccHdr sI1 dst hDstOk.1 (by omega) hAbvI1
  have hRS3 := hAccHdr sI2 pda hPdaOk.1 hPdaOk.2 hAbvI2
  have hInfo0 := cpi_decodeInfo_eq (sPrep := sPrep) (sInfo := sI0) (s0 := s) (ptr := b + 104) (acc := src) (by rw [cpi_ptr_add 104 104 (by omega)]; omega)
    (fun x hx => by rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [cpi_ptr_add 104 104 (by omega)] at hx; omega),
      hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 272 51 (by decide) (by decide) (by decide) x hx),
      hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 216 51 (by decide) (by decide) (by decide) x hx),
      hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 160 51 (by decide) (by decide) (by decide) x hx)])
    hS_I0.2.2.2.2.1 hS_I0.2.2.2.2.2.1 (hS_I0.2.2.2.2.2.2.1.trans hRS0.1) hS_I0.2.2.2.2.2.2.2.1 hS_I0.2.2.2.2.2.2.2.2.1
    (hS_I0.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.1) (hS_I0.2.2.2.2.2.2.2.2.2.2.1.trans hRS0.2.2)
  have hInfo2 := cpi_decodeInfo_eq (sPrep := sPrep) (sInfo := sI2) (s0 := s) (ptr := b + 216) (acc := dst) (by rw [cpi_ptr_add 216 216 (by omega)]; omega)
    (fun x hx => by rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [cpi_ptr_add 216 216 (by omega)] at hx; omega),
      hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 216 51 272 51 (by decide) (by decide) (by decide) x hx)])
    hS_I2.2.2.2.2.1 hS_I2.2.2.2.2.2.1 (hS_I2.2.2.2.2.2.2.1.trans hRS2.1) hS_I2.2.2.2.2.2.2.2.1 hS_I2.2.2.2.2.2.2.2.2.1
    (hS_I2.2.2.2.2.2.2.2.2.2.1.trans hRS2.2.1) (hS_I2.2.2.2.2.2.2.2.2.2.2.1.trans hRS2.2.2)
  have hInfo3 := cpi_decodeInfo_eq (sPrep := sPrep) (sInfo := sI3) (s0 := s) (ptr := b + 272) (acc := pda) (by rw [cpi_ptr_add 272 272 (by omega)]; omega)
    (fun x hx => hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [cpi_ptr_add 272 272 (by omega)] at hx; omega))
    hS_I3.2.2.2.2.1 hS_I3.2.2.2.2.2.1 (hS_I3.2.2.2.2.2.2.1.trans hRS3.1) hS_I3.2.2.2.2.2.2.2.1 hS_I3.2.2.2.2.2.2.2.2.1
    (hS_I3.2.2.2.2.2.2.2.2.2.1.trans hRS3.2.1) (hS_I3.2.2.2.2.2.2.2.2.2.2.1.trans hRS3.2.2)
  obtain ⟨_, _, _, propMem, hCall, hSpPost, hCpiPost, hCallerPost, hSlotPost, hMemPost⟩ :=
    sysInvokeSignedC_ok0_elim b (b + 104) 4 (a + 32 + 56) (if a + 32 + 56 == 0 then 0 else 1) sPrep s' hSys
  have hPrepSp : sPrep.stackSp = b := by rw [hS_Ix.1, hS_I3.1, hS_I2.1, hS_I1.1, hS_I0.1, hS_M3.1, hS_M2.1, hS_M1.1, hS_M0.1, hD2, hD1, hD0]; rfl
  have hPrepCpi : sPrep.cpiHandler = defaultCpiHandler := by
    rw [hS_Ix.2.1, hS_I3.2.1, hS_I2.2.1, hS_I1.2.1, hS_I0.2.1, hS_M3.2.1, hS_M2.2.1, hS_M1.2.1, hS_M0.2.1, hD2, hD1, hD0]
    exact hACpi.trans (by rw [hsA0]; exact hCpi)
  have hPrepCaller : sPrep.callerProgramId = s.callerProgramId := by
    rw [hS_Ix.2.2.1, hS_I3.2.2.1, hS_I2.2.2.1, hS_I1.2.2.1, hS_I0.2.2.1, hS_M3.2.2.1, hS_M2.2.2.1, hS_M1.2.2.1, hS_M0.2.2.1, hD2, hD1, hD0]
    exact hACal.trans (by rw [hsA0]; rfl)
  have hPrepSlot : sPrep.slot = s.slot := by
    rw [writeInstruction_slot hIx, writeAccountInfo_slot hI3, writeAccountInfo_slot hI2, writeAccountInfo_slot hI1, writeAccountInfo_slot hI0,
        writeMeta_slot hM3, writeMeta_slot hM2, writeMeta_slot hM1, writeMeta_slot hM0, hD2, hD1, hD0]
    exact hASlot.trans (by rw [hsA0]; rfl)
  rw [hPrepCpi] at hCall
  let inv := decodeCpiInvocation sPrep.mem b (b + 104) 4 (a + 32 + 56) (if a + 32 + 56 == 0 then 0 else 1) sPrep.callerProgramId sPrep.txDataAllocated
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr tokProg := hS_Ix.2.2.2.2.1
  have hInvDP : inv.dataPtr = b + 328 := hS_Ix.2.2.2.2.2.2.2.1
  have hInvDL : inv.dataLen = 10 := hS_Ix.2.2.2.2.2.2.2.2.1
  let i0 : CpiAccountInfo :=
    { infoPtr := b + 104, keyPtr := AccountView.keyPtr src, lamportsPtr := src + ABI.accLamportsOffset,
      dataLen := s.readU64 (src + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr src, ownerPtr := AccountView.ownerPtr src,
      isSigner := s.mem (src + ABI.accIsSignerOffset) != 0, isWritable := s.mem (src + ABI.accIsWritableOffset) != 0 }
  let i1 : CpiAccountInfo :=
    { infoPtr := b + 160, keyPtr := memReadU64 sPrep.mem (b + 160), lamportsPtr := memReadU64 sPrep.mem (b + 160 + 8),
      dataLen := memReadU64 sPrep.mem (b + 160 + 16), dataPtr := memReadU64 sPrep.mem (b + 160 + 24),
      ownerPtr := memReadU64 sPrep.mem (b + 160 + 32), isSigner := sPrep.mem (b + 160 + 48) != 0, isWritable := sPrep.mem (b + 160 + 49) != 0 }
  let i2 : CpiAccountInfo :=
    { infoPtr := b + 216, keyPtr := AccountView.keyPtr dst, lamportsPtr := dst + ABI.accLamportsOffset,
      dataLen := s.readU64 (dst + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr dst, ownerPtr := AccountView.ownerPtr dst,
      isSigner := s.mem (dst + ABI.accIsSignerOffset) != 0, isWritable := s.mem (dst + ABI.accIsWritableOffset) != 0 }
  let i3 : CpiAccountInfo :=
    { infoPtr := b + 272, keyPtr := AccountView.keyPtr pda, lamportsPtr := pda + ABI.accLamportsOffset,
      dataLen := s.readU64 (pda + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr pda, ownerPtr := AccountView.ownerPtr pda,
      isSigner := s.mem (pda + ABI.accIsSignerOffset) != 0, isWritable := s.mem (pda + ABI.accIsWritableOffset) != 0 }
  have hInfos : inv.infos = [i0, i1, i2, i3] := by
    change decodeCpiInfos sPrep.mem (b + 104) 4 = _
    unfold decodeCpiInfos; rw [hInfo0, show b + 104 + 56 = b + 160 by rw [u64_add_assoc]; rfl]
    unfold decodeCpiInfos; rw [show b + 160 + 56 = b + 216 by rw [u64_add_assoc]; rfl]
    unfold decodeCpiInfos; rw [hInfo2, show b + 216 + 56 = b + 272 by rw [u64_add_assoc]; rfl]
    unfold decodeCpiInfos; rw [hInfo3]; rfl
  have hProgSpl : isSplTokenV1Inv sPrep.mem inv := by
    rw [isSplTokenV1Inv_iff_readPubkey sPrep inv, hInvProg]
    have hK := keyPtr_toNat_of_lt (a := tokProg) (by omega)
    exact (readPubkey_eq_of_mem_agree (by omega) (fun x hx => hAbv x (by unfold inSpanNat at hx; omega))).trans hTok
  have hSrcD := dataPtr_toNat_of_lt (a := src) (by omega); have hDstD := dataPtr_toNat_of_lt (a := dst) (by omega)
  have hSrcL := cpi_ptr_add (b := src) ABI.accLamportsOffset 72 (by omega)
  have hDstL := cpi_ptr_add (b := dst) ABI.accLamportsOffset 72 (by omega)
  have hS64 : (AccountView.dataPtr src + 64).toNat = src.toNat + 152 := by rw [cpi_ptr_add 64 64 (by omega), hSrcD]
  have hD64 : (AccountView.dataPtr dst + 64).toNat = dst.toNat + 152 := by rw [cpi_ptr_add 64 64 (by omega), hDstD]
  have hNotSelf : memEq32 sPrep.mem i0.keyPtr i2.keyPtr = false := by
    cases hq : memEq32 sPrep.mem i0.keyPtr i2.keyPtr
    · rfl
    · exfalso; apply hSrcNeDst
      have hEq : readPubkey sPrep (AccountView.keyPtr src) = readPubkey sPrep (AccountView.keyPtr dst) :=
        (memEq32_iff_readPubkey sPrep _ _).mp hq
      have hKS := keyPtr_toNat_of_lt (a := src) (by omega); have hKD := keyPtr_toNat_of_lt (a := dst) (by omega)
      rw [readPubkey_eq_of_mem_agree (s2 := s) (by omega) (fun x hx => hAbv x (by unfold inSpanNat at hx; omega)),
          readPubkey_eq_of_mem_agree (s2 := s) (by omega) (fun x hx => hAbv x (by unfold inSpanNat at hx; omega))] at hEq
      exact hEq
  have hCpiOk := defaultCpiHandler_splTransferChecked_both_ok sPrep.mem propMem inv i0 i1 i2 i3 []
    hProgSpl (by rw [hInvDL]; decide) (by rw [hInvDP]; exact hOp12) hInfos hNotSelf
    (by dsimp only [i0]; rw [hS64]; omega) (by dsimp only [i2]; rw [hD64]; omega)
    (by dsimp only [i0]; rw [hSrcL]; omega) (by dsimp only [i2]; rw [hDstL]; omega)
    (by dsimp only [i0, i2]; unfold spansDisjoint; rw [hS64, hD64]; have : (65 : UInt64).toNat = 65 := rfl; have : (8 : UInt64).toNat = 8 := rfl; exact hSrcDstDisj.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    (by dsimp only [i0]; unfold spansDisjoint; rw [hSrcL, hS64]; have : (8 : UInt64).toNat = 8 := rfl; left; omega)
    (by dsimp only [i0, i2]; unfold spansDisjoint; rw [hSrcL, hD64]; have : (8 : UInt64).toNat = 8 := rfl; exact hSrcDstDisj.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    (by dsimp only [i0, i2]; unfold spansDisjoint; rw [hDstL, hS64]; have : (8 : UInt64).toNat = 8 := rfl; exact hSrcDstDisj.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
    (by dsimp only [i2]; unfold spansDisjoint; rw [hDstL, hD64]; have : (8 : UInt64).toNat = 8 := rfl; left; omega) hCall
  rcases hCpiOk with ⟨hW0, hW2, hS3, hSrcOwnM, hDstOwnM, hSrcSzM, hDstSzM, hAuthM, hAmtLeM, hNoOvM, hPropSrc, hPropDst, hPropFrame, hPropDel0⟩
  rw [hInvDP, hAmt] at hAmtLeM hNoOvM hPropSrc hPropDst
  have hPrepS64 : memReadU64 sPrep.mem (AccountView.dataPtr src + 64) = s.readU64 (AccountView.dataPtr src + 64) :=
    readU64_eq_of_mem_agree (by omega) fun x hx => hAbv x (by unfold inSpanNat at hx; omega)
  have hPrepD64 : memReadU64 sPrep.mem (AccountView.dataPtr dst + 64) = s.readU64 (AccountView.dataPtr dst + 64) :=
    readU64_eq_of_mem_agree (by omega) fun x hx => hAbv x (by unfold inSpanNat at hx; omega)
  have hS72 : (AccountView.dataPtr src + 72).toNat = src.toNat + 160 := by rw [cpi_ptr_add 72 72 (by omega), hSrcD]
  have hS32 : (AccountView.dataPtr src + 32).toNat = src.toNat + 120 := by rw [cpi_ptr_add 32 32 (by omega), hSrcD]
  have hPrepDel : memReadU32 sPrep.mem (AccountView.dataPtr src + 72) = s.readU32 (AccountView.dataPtr src + 72) :=
    readU32_eq_of_mem_agree (by omega) fun x hx => hAbv x (by unfold inSpanNat at hx; omega)
  have hPrepSplOwn : memEq32 sPrep.mem (AccountView.dataPtr src + 32) (AccountView.keyPtr pda) = true →
      readPubkey s (AccountView.dataPtr src + 32) = accKey s pda := fun h => by
    have hEq := (memEq32_iff_readPubkey sPrep _ _).mp h; have hKP := keyPtr_toNat_of_lt (a := pda) (by omega)
    rw [readPubkey_eq_of_mem_agree (s2 := s) (by omega) (fun x hx => hAbv x (by unfold inSpanNat at hx; omega)),
        readPubkey_eq_of_mem_agree (s2 := s) (by omega) (fun x hx => hAbv x (by unfold inSpanNat at hx; omega))] at hEq; exact hEq
  have hOwn0 : ∀ (acc : AccountView), ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 < 2 ^ 64 →
      memEq32 sPrep.mem (AccountView.ownerPtr acc) inv.progKeyPtr = true → accOwner s acc = splTokenProgId := fun acc hLo hNW hO => by
    have hEq := (memEq32_iff_readPubkey sPrep _ _).mp hO; rw [hInvProg] at hEq
    have hOP := ownerPtr_toNat_of_lt (a := acc) (by omega); have hKT := keyPtr_toNat_of_lt (a := tokProg) (by omega)
    rw [readPubkey_eq_of_mem_agree (s2 := s) (by omega) (fun x hx => hAbv x (by unfold inSpanNat at hx; omega)),
        readPubkey_eq_of_mem_agree (s2 := s) (by omega) (fun x hx => hAbv x (by unfold inSpanNat at hx; omega))] at hEq
    exact hEq.trans hTok
  have hLift64 : ∀ (info : CpiAccountInfo) (p : AccountView) (idx : Nat), info ∈ inv.infos →
      cpiCalleeIsWritable sPrep.mem inv idx info = true → memEq32 sPrep.mem info.ownerPtr inv.progKeyPtr = true →
      info.dataLen = 165 → info.dataPtr = AccountView.dataPtr p → p.toNat + 88 + 165 < 2 ^ 64 →
      s'.readU64 (AccountView.dataPtr p + 64) = memReadU64 propMem (info.dataPtr + 64) := fun info p idx hMemI hWI hOwnI hDL hDP hP => by
    have hD := dataPtr_toNat_of_lt (a := p) (by omega)
    have h64 : (AccountView.dataPtr p + 64).toNat = p.toNat + 152 := by rw [cpi_ptr_add 64 64 (by omega), hD]
    rw [hDP, memReadU64_eq_readU64 (s := { SvmState.empty with mem := propMem })]
    refine readU64_eq_of_mem_agree (by rw [h64]; omega) fun x hx => ?_
    rw [hMemPost x]; have hIn : x - info.dataPtr < info.dataLen := by
      rw [hDP, hDL]; unfold inSpanNat at hx; have : (165 : UInt64).toNat = 165 := rfl
      exact UInt64.lt_iff_toNat_lt.mpr (by rw [u64_sub_toNat_noWrap (by omega)]; omega)
    rw [cpiAddrWritable_of_owned_data sPrep.mem propMem inv info x hMemI (cpiMetaAllowsWrite_of_calleeWritable _ _ idx info hWI) hOwnI (by rw [hDL]; decide) hIn]; rfl
  have hSigOrPda : s.mem (pda + ABI.accIsSignerOffset) ≠ 0 ∨
      pdaDerive (pda3SeedsBytes tagU32 (readPubkey s keySeedPtr) bump) s.callerProgramId = pubkeyToBytes (accKey s pda) := by
    by_cases hSig : s.mem (pda + ABI.accIsSignerOffset) ≠ 0
    · exact Or.inl hSig
    · right
      have hSig0 : s.mem (pda + ABI.accIsSignerOffset) = 0 := Classical.not_not.mp hSig
      unfold cpiCalleeIsSigner at hS3; simp only [i3, hSig0, bne_self_eq_false, Bool.false_or] at hS3
      split at hS3
      · cases hS3
      cases hm : (decodeCpiMetas sPrep.mem inv.metasPtr inv.metasLen.toNat)[3]? with
      | none => rw [hm] at hS3; cases hS3
      | some m =>
        rw [hm] at hS3; simp only [Bool.and_eq_true] at hS3
        have h88 : (a + 32 + 56).toNat = a.toNat + 88 := by rw [cpi_ptr_add 56 56 (by omega), ha32]
        have hNe0 : a + 32 + 56 ≠ 0 := fun h => by have := congrArg UInt64.toNat h; change (a + 32 + 56).toNat = 0 at this; omega
        have hSd := hS3.2; change cpiSignedBySeeds sPrep.mem sPrep.callerProgramId (AccountView.keyPtr pda) (a + 32 + 56) (if a + 32 + 56 == 0 then 0 else 1) = true at hSd
        rw [beq_false_of_ne hNe0, hPrepCaller] at hSd; simp only [Bool.false_eq_true, ↓reduceIte] at hSd
        have hAgrPda : ∀ x, inSpanNat (a + 32) 72 x → sPrep.mem x = sA.mem x := fun x hx =>
          hPrepOutB x (fun hin => by unfold inSpanNat at hx hin; omega)
        have hPdaPrep : Pda3BufAtB sPrep (a + 32) tagU32 keySeedPtr bump := by
          have hR64 : ∀ c : UInt64, c.toNat + 8 ≤ 72 → sPrep.readU64 (a + 32 + c) = sA.readU64 (a + 32 + c) := fun c hc => by
            have hcN := u64_add_toNat_noWrap (a := a + 32) (b := c) (by omega)
            exact readU64_eq_of_mem_agree (by omega) fun x hx => hAgrPda x ⟨by unfold inSpanNat at hx; omega, by unfold inSpanNat at hx; omega⟩
          have h4 := cpi_ptr_add (b := a + 32) 4 4 (by omega); rcases hPdaBuf with ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9⟩
          exact ⟨(readU32_eq_of_mem_agree (by omega) fun x hx => hAgrPda x ⟨hx.1, by have := hx.2; omega⟩).trans p0,
            (hAgrPda _ ⟨by omega, by omega⟩).trans p1, (hR64 8 (by decide)).trans p2, (hR64 16 (by decide)).trans p3,
            (hR64 24 (by decide)).trans p4, (hR64 32 (by decide)).trans p5, (hR64 40 (by decide)).trans p6,
            (hR64 48 (by decide)).trans p7, (hR64 56 (by decide)).trans p8, (hR64 64 (by decide)).trans p9⟩
        have hKP := keyPtr_toNat_of_lt (a := pda) (by omega)
        exact pda3_derive_from_buf_b (s := sPrep) (s0 := s) (by omega) (by omega) hKeyOk.1 hKeyOk.2 (by omega) (by omega) hAbv hPdaPrep hSd
  have hWrtOf : ∀ (acc : AccountView) (idx : Nat) (info : CpiAccountInfo), info.isWritable = (s.mem (acc + ABI.accIsWritableOffset) != 0) →
      cpiCalleeIsWritable sPrep.mem inv idx info = true → s.mem (acc + ABI.accIsWritableOffset) ≠ 0 := fun acc idx info hIW hW h0 => by
    unfold cpiCalleeIsWritable at hW; simp [hIW, h0] at hW
  refine ⟨hCpiPost.trans hPrepCpi, hCallerPost.trans hPrepCaller, hSlotPost.trans hPrepSlot,
    by unfold StackStep; rw [hSpPost, hPrepSp, hBNat, hANat]; exact ⟨by omega, by omega⟩,
    hOwn0 src hSrcOk.1 (by omega) hSrcOwnM, hOwn0 dst hDstOk.1 (by omega) hDstOwnM, hSrcSzM, hDstSzM,
    hWrtOf src 0 i0 rfl hW0, hWrtOf dst 2 i2 rfl hW2, hSigOrPda,
    hAuthM.elim (Or.inl ∘ hPrepSplOwn) (fun h => Or.inr (hPrepDel.symm.trans h)),
    by rwa [hPrepS64] at hAmtLeM, by rwa [hPrepD64] at hNoOvM,
    by rw [hLift64 i0 src 0 (by rw [hInfos]; simp) hW0 hSrcOwnM hSrcSzM rfl (by omega), hPropSrc, hPrepS64],
    by rw [hLift64 i2 dst 2 (by rw [hInfos]; simp) hW2 hDstOwnM hDstSzM rfl (by omega), hPropDst, hPrepD64],
    fun x hx h1 h2 h3 h4 => by rw [hMemPost x, hPropFrame x h1 h2 h3 h4, ite_self]; exact hAbv x hx,
    fun hDel0 => by
      have ⟨hO, hF⟩ := hPropDel0 (hPrepDel.trans hDel0)
      exact ⟨hPrepSplOwn hO, fun x hx h1 h2 h3 h4 => by rw [hMemPost x, hF x h1 h2 h3 h4, ite_self]; exact hAbv x hx⟩⟩

private theorem prog_checkDexVaultAndMint_ok (dData : Ptr) (mint vaultPda tokProg : AccountView)
    (s s' : SvmState) (h : Program.checkDexVaultAndMint dData mint vaultPda tokProg s = .ok () s') :
    s' = s ∧ accKey s tokProg = splTokenProgId ∧
    accKey s mint = readPubkey s (dData + DexOff.quoteMint) ∧
    accKey s vaultPda = readPubkey s (dData + DexOff.vaultPda) := by
  unfold Program.checkDexVaultAndMint at h
  have peelRaw : ∀ (p : Ptr) (f : UInt8 → SolanaM Unit),
      (rawLoadU8 p >>= f) s = .ok () s' → f (s.mem p) s = .ok () s' := fun p f h0 => by
    rw [bind_ok_iff] at h0; rcases h0 with ⟨v, sv, hv, hf⟩
    unfold rawLoadU8 at hv; cases hv; exact hf
  have h := peelRaw tokProg _ h; rcases bind_require_ok h with ⟨_, h⟩
  have h := peelRaw mint _ h; rcases bind_require_ok h with ⟨_, h⟩
  have h := peelRaw vaultPda _ h; rcases bind_require_ok h with ⟨_, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, s4, hTok, h⟩
  have hTokRes : s4 = s ∧ accKey s tokProg = splTokenProgId := by
    unfold Program.checkTokenProg at hTok
    have hTok := bind_loadU64_ok hTok; rcases bind_require_ok hTok with ⟨hw0Eq, hTok⟩
    have hTok := bind_loadU64_ok hTok; rcases bind_require_ok hTok with ⟨hw1Eq, hTok⟩
    have hTok := bind_loadU64_ok hTok; rcases bind_require_ok hTok with ⟨hw2Eq, hTok⟩
    have hTok := bind_loadU64_ok hTok; rw [require_ok_iff] at hTok; rcases hTok with ⟨hw3Eq, hs4⟩
    refine ⟨hs4, ?_⟩
    unfold accKey readPubkey splTokenProgId
    have e0 := beq_iff_eq.mp hw0Eq; rw [u64_add_0] at e0
    have e1 := beq_iff_eq.mp hw1Eq; have e2 := beq_iff_eq.mp hw2Eq; have e3 := beq_iff_eq.mp hw3Eq
    rw [e0, e1, e2, e3]; rfl
  rcases hTokRes with ⟨hs4, hTokKey⟩; subst s4
  rw [bind_ok_iff] at h; rcases h with ⟨_, s5, hM, hV⟩
  rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp hM with ⟨hMEq, hs5⟩; subst s5
  rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp hV with ⟨hVEq, hs'⟩
  exact ⟨hs', hTokKey, hMEq, hVEq⟩

private theorem proportionalOiForRawU64_spec (rawClose oiSide rawSide ret : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8)
    (hok : Program.proportionalOiForRawU64 rawClose oiSide rawSide s = .ok ret s') :
    AccMemUnchanged s s' ∧ StackStep s s' 8 := by
  unfold Program.proportionalOiForRawU64 at hok
  by_cases h0 : (oiSide == 0 || rawSide == 0) = true
  · simp only [h0, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, rfl⟩
    exact ⟨fun _ _ => rfl, ⟨Nat.sub_le _ _, Nat.le_refl _⟩⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hEq : oiSide == rawSide
    · simp only [hEq, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, rfl⟩
      exact ⟨fun _ _ => rfl, ⟨Nat.sub_le _ _, Nat.le_refl _⟩⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨c, s1, hMul, hRet⟩
      rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩; subst s'
      have hM := Math.mulDiv64Ceil_ok_spec rawClose oiSide rawSide c s s1 (by have := hSp.1; omega) hMul
      have hGe8 : (8 : UInt64).toNat ≤ s.stackSp.toNat := by
        have := hSp.1; have : (8 : UInt64).toNat = 8 := rfl; omega
      exact ⟨fun x hx => hM.2.2.2 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by have := hSp.2; omega))),
        stackStep_of_sp_eq_or_sub8 hGe8 hM.2.2.1⟩

private theorem loadOptU8_ok (ixPtr ixLen off : UInt64) (v : UInt8) (s s' : SvmState)
    (h : Program.loadOptU8 ixPtr ixLen off s = .ok v s') : s' = s := by
  unfold Program.loadOptU8 at h
  rcases ite_sol_cases h with h1 | h2
  · exact (loadU8_ok_iff _ _ _ _ _).mp h1 |>.2
  · exact (pure_ok_iff _ _ _ _).mp h2 |>.2

private theorem loadOptU64_ok (ixPtr ixLen off : UInt64) (v : UInt64) (s s' : SvmState)
    (h : Program.loadOptU64 ixPtr ixLen off s = .ok v s') : s' = s := by
  unfold Program.loadOptU64 at h
  rcases ite_sol_cases h with h1 | h2
  · exact (loadU64_ok_iff _ _ _ _ _).mp h1 |>.2
  · exact (pure_ok_iff _ _ _ _).mp h2 |>.2

private theorem getClockSlot_meta {curSlot : UInt64} {s s' : SvmState}
    (h : Program.getClockSlot s = .ok curSlot s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot := by
  unfold Program.getClockSlot at h
  rw [bind_ok_iff] at h; rcases h with ⟨buf, s1, hAl, h⟩
  rw [stackAlloc_ok_iff] at hAl; rcases hAl with ⟨_, rfl⟩
  rw [bind_ok_iff] at h; rcases h with ⟨rc, s2, hSys, h⟩
  rcases bind_require_ok h with ⟨_, hLd⟩
  rw [loadU64_ok_iff] at hLd; rcases hLd with ⟨_, rfl⟩
  unfold sysGetClock at hSys; split at hSys
  · cases hSys; exact ⟨rfl, rfl, rfl⟩
  · cases hSys; exact ⟨rfl, rfl, rfl⟩

/-- Named sub-programs of `Program.handleLiquidate` (definitionally identical to its `do` tails)
    to eliminate repeated 70–130-line `do`-blocks across Op 12's modular specs. -/
private def liqVictimTailProg (mData fData slotIdx curSlot _remRaw mid rawClose liqFee shortfall : UInt64)
    (mode : UInt8) : SolanaM Unit :=
  do
    Program.debitLegRaw mData fData slotIdx rawClose curSlot
    Program.freeLegIfEmpty fData slotIdx
    log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall

private def liqFeeProg (dex pfl liqTok mint vaultPda tokProg : AccountView)
    (slotIdx freeCap legLock liqFee : UInt64) : SolanaM Unit :=
  let dData := AccountView.dataPtr dex; let fData := AccountView.dataPtr pfl
  let lp := Program.legPtrAt fData slotIdx
  if liqFee > 0 then do
    let feeFree := if liqFee < freeCap then liqFee else freeCap
    let feeLock := liqFee - feeFree
    if feeFree > 0 then
      storeU64 fData PflOff.capital (freeCap - feeFree)
    if feeLock > 0 then
      storeU64 lp LegOff.lockedMm (legLock - feeLock)
      Program.subU64At fData PflOff.totalLockedMm feeLock
    Program.subU64At dData DexOff.totalCapital liqFee
    Program.subU64At dData DexOff.vaultBalance liqFee
    let dec  ← loadU8 dData DexOff.decimals
    let bump ← loadU8 dData DexOff.vaultBump
    CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec
      TAG_DEX_VAULT (AccountView.keyPtr dex) bump
  else pure ()

private def liqMode0Prog (mData fData slotIdx curSlot mid rawClose remRaw liqFee shortfall : UInt64)
    (side : UInt8) : SolanaM Unit :=
  do
    let oiL ← loadU64 mData MktOff.oiLong
    let oiS ← loadU64 mData MktOff.oiShort
    let rL  ← loadU64 mData MktOff.rawBasisLong
    let rS  ← loadU64 mData MktOff.rawBasisShort
    let minOi := if oiL < oiS then oiL else oiS
    let oiSide  := if side == SIDE_LONG then oiL else oiS
    let rawSide := if side == SIDE_LONG then rL  else rS
    let effProp ← Program.proportionalOiForRawU64 rawClose oiSide rawSide
    let mut eff := if effProp < minOi then effProp else minOi
    let rL' ← checkedSub64 rL (if side == SIDE_LONG  then rawClose else 0)
    let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
    if eff < minOi then
      let remOi := minOi - eff
      if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then
        eff := minOi
    let oiL' := oiL - eff
    let oiS' := oiS - eff
    SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
    storeU64 mData MktOff.oiLong oiL'
    storeU64 mData MktOff.oiShort oiS'
    storeU64 mData MktOff.rawBasisLong rL'
    storeU64 mData MktOff.rawBasisShort rS'
    storeU64 mData MktOff.adlLong  (← Program.deriveAdlU64 oiL' rL')
    storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
    if rL' == 0 && rS' == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then
      storeU8 mData MktOff.deficitMode 0
    liqVictimTailProg mData fData slotIdx curSlot remRaw mid rawClose liqFee shortfall 0

private def liqMode1CoreProg (dData mData fData lData curSlot slotIdx liqSlot mid rawClose remRaw liqFee freshCtx : UInt64)
    (side _liqSide : UInt8) : SolanaM Unit :=
  do
    let _ ← Program.settleAndRefreshLeg dData mData lData liqSlot curSlot false false
    Program.creditLegRaw mData lData liqSlot side rawClose curSlot
    Program.requirePortfolioIm lData freshCtx curSlot
    liqVictimTailProg mData fData slotIdx curSlot remRaw mid rawClose liqFee 0 1

private def liqMode1Prog (n : UInt64) (dex mkt pfl tokProg : AccountView)
    (progId curSlot slotIdx mid rawClose remRaw liqFee freshCtx : UInt64) (side : UInt8) : SolanaM Unit :=
  let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt
  let fData := AccountView.dataPtr pfl
  do
    SolanaM.require ((0 : UInt64) == 0) PErr.insufficientMargin
    SolanaM.require (n >= 9) Err.notEnoughAccountKeys
    let liqPfl   ← AccountView.nextCursor tokProg
    let liqOwner ← AccountView.nextCursor liqPfl
    Program.requireNonDup liqPfl; Program.requireNonDup liqOwner
    Program.requireSigner liqOwner; Program.requireWritable liqPfl
    Program.requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
    Program.checkOwnedMagic liqPfl progId PflOff.size MAGIC_PORTFOLIO
    let lData := AccountView.dataPtr liqPfl
    Program.requireKeyEq (AccountView.keyPtr dex)      (lData + PflOff.dex)   PErr.dexMismatch
    Program.requireKeyEq (AccountView.keyPtr liqOwner) (lData + PflOff.owner) PErr.ownerMismatch
    let oiSide ← loadU64 mData (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
    SolanaM.require (oiSide > 0) PErr.adlHaircutActive
    let liqSlot ← Program.findOrAllocLegSlot lData (AccountView.keyPtr mkt) mid
    let liqLp := Program.legPtrAt lData liqSlot
    let liqSide ← loadU8 liqLp LegOff.side
    SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
    liqMode1CoreProg dData mData fData lData curSlot slotIdx liqSlot mid rawClose remRaw liqFee freshCtx side liqSide

private def liqAfterFeeProg (n : UInt64) (dex mkt pfl tokProg : AccountView)
    (progId curSlot slotIdx mid rawClose remRaw liqFee shortfall freshCtx : UInt64)
    (mode side : UInt8) : SolanaM Unit :=
  let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt
  let fData := AccountView.dataPtr pfl
  do
    if mode == 1 then
      SolanaM.require (shortfall == 0) PErr.insufficientMargin
      SolanaM.require (n >= 9) Err.notEnoughAccountKeys
      let liqPfl   ← AccountView.nextCursor tokProg
      let liqOwner ← AccountView.nextCursor liqPfl
      Program.requireNonDup liqPfl; Program.requireNonDup liqOwner
      Program.requireSigner liqOwner; Program.requireWritable liqPfl
      Program.requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
      Program.checkOwnedMagic liqPfl progId PflOff.size MAGIC_PORTFOLIO
      let lData := AccountView.dataPtr liqPfl
      Program.requireKeyEq (AccountView.keyPtr dex)      (lData + PflOff.dex)   PErr.dexMismatch
      Program.requireKeyEq (AccountView.keyPtr liqOwner) (lData + PflOff.owner) PErr.ownerMismatch
      let oiSide ← loadU64 mData (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
      SolanaM.require (oiSide > 0) PErr.adlHaircutActive
      let liqSlot ← Program.findOrAllocLegSlot lData (AccountView.keyPtr mkt) mid
      let liqLp := Program.legPtrAt lData liqSlot
      let liqSide ← loadU8 liqLp LegOff.side
      SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData lData liqSlot curSlot false false
      Program.creditLegRaw mData lData liqSlot side rawClose curSlot
      Program.requirePortfolioIm lData freshCtx curSlot
    else
      let oiL ← loadU64 mData MktOff.oiLong
      let oiS ← loadU64 mData MktOff.oiShort
      let rL  ← loadU64 mData MktOff.rawBasisLong
      let rS  ← loadU64 mData MktOff.rawBasisShort
      let minOi := if oiL < oiS then oiL else oiS
      let oiSide  := if side == SIDE_LONG then oiL else oiS
      let rawSide := if side == SIDE_LONG then rL  else rS
      let effProp ← Program.proportionalOiForRawU64 rawClose oiSide rawSide
      let mut eff := if effProp < minOi then effProp else minOi
      let rL' ← checkedSub64 rL (if side == SIDE_LONG  then rawClose else 0)
      let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
      if eff < minOi then
        let remOi := minOi - eff
        if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then
          eff := minOi
      let oiL' := oiL - eff
      let oiS' := oiS - eff
      SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
      storeU64 mData MktOff.oiLong oiL'
      storeU64 mData MktOff.oiShort oiS'
      storeU64 mData MktOff.rawBasisLong rL'
      storeU64 mData MktOff.rawBasisShort rS'
      storeU64 mData MktOff.adlLong  (← Program.deriveAdlU64 oiL' rL')
      storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
      if rL' == 0 && rS' == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then
        storeU8 mData MktOff.deficitMode 0
    liqVictimTailProg mData fData slotIdx curSlot remRaw mid rawClose liqFee shortfall mode

private def liqAfterRemProg (n : UInt64) (dex mkt pfl liqTok mint vaultPda tokProg : AccountView)
    (progId curSlot slotIdx mid rawClose remRaw freeCap legLock liqFee shortfall freshCtx : UInt64)
    (mode side : UInt8) : SolanaM Unit :=
  let dData := AccountView.dataPtr dex; let fData := AccountView.dataPtr pfl
  let lp := Program.legPtrAt fData slotIdx
  do
    if liqFee > 0 then
      let feeFree := if liqFee < freeCap then liqFee else freeCap
      let feeLock := liqFee - feeFree
      if feeFree > 0 then
        storeU64 fData PflOff.capital (freeCap - feeFree)
      if feeLock > 0 then
        storeU64 lp LegOff.lockedMm (legLock - feeLock)
        Program.subU64At fData PflOff.totalLockedMm feeLock
      Program.subU64At dData DexOff.totalCapital liqFee
      Program.subU64At dData DexOff.vaultBalance liqFee
      let dec  ← loadU8 dData DexOff.decimals
      let bump ← loadU8 dData DexOff.vaultBump
      CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec
        TAG_DEX_VAULT (AccountView.keyPtr dex) bump
    liqAfterFeeProg n dex mkt pfl tokProg progId curSlot slotIdx mid rawClose remRaw liqFee shortfall freshCtx mode side

private def liqFreshTailProg (n : UInt64) (dex mkt pfl liqTok mint vaultPda tokProg : AccountView)
    (progId curSlot slotIdx mid rawClose remRaw freeCap legLock legMm posPnl shortfall mktArr trailStart trailCnt : UInt64)
    (mode side : UInt8) : SolanaM Unit :=
  let mData := AccountView.dataPtr mkt; let fData := AccountView.dataPtr pfl
  do
    let freshCtx ← stackAlloc 40
    storeU64 freshCtx 0  progId
    storeU64 freshCtx 8  mktArr
    storeU64 freshCtx 16 1
    storeU64 freshCtx 24 trailStart
    storeU64 freshCtx 32 trailCnt
    Program.checkAllLegsFreshLoop fData freshCtx curSlot 0 false
    let availCap ← checkedAdd64 freeCap legLock
    let eq ← checkedAdd64 availCap posPnl
    SolanaM.require (shortfall > 0 || eq < legMm) PErr.positionHealthy
    SolanaM.require (mode == 1 || shortfall > 0) PErr.invalidParams
    let markP ← loadU64 mData MktOff.markPrice
    let adlSide ← loadU64 mData (if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
    let closeEff ← Math.mulDiv64 rawClose adlSide ADL_ONE
    let notional ← Math.mulDiv64Ceil closeEff markP POS_SCALE
    let maxFee ← Math.mulDiv64 notional (← loadU64 mData MktOff.liqFeeBps) BPS_DEN
    let deficit := if legMm > eq then legMm - eq else 0
    let feeFloor := maxFee >>> 2
    let targetFee :=
      if shortfall > 0 then maxFee
      else
        let g := if deficit > feeFloor then deficit else feeFloor
        if g < maxFee then g else maxFee
    let liqFee := if targetFee < availCap then targetFee else availCap
    if remRaw > 0 then
      let minMm  ← loadU64 mData MktOff.minMm
      let mmBps  ← loadU64 mData MktOff.mmBps
      let remEff ← Math.mulDiv64 remRaw adlSide ADL_ONE
      let remMm  ← Program.computeMarginWithFloor remEff markP mmBps minMm
      let postAvail := availCap - liqFee
      let postEq ← checkedAdd64 postAvail posPnl
      SolanaM.require (remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm) PErr.invalidParams
    liqAfterRemProg n dex mkt pfl liqTok mint vaultPda tokProg progId curSlot slotIdx
      mid rawClose remRaw freeCap legLock liqFee shortfall freshCtx mode side

private def liqSettleBodyProg (n : UInt64) (dex mkt pfl liqTok mint vaultPda tokProg : AccountView)
    (progId curSlot slotIdx reqQty : UInt64) (mode : UInt8) (sClk : SvmState) : SolanaM Unit :=
  let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt
  let fData := AccountView.dataPtr pfl; let lp := Program.legPtrAt fData slotIdx
  let side := sClk.readU8 (lp + LegOff.side); let rawB := sClk.readU64 (lp + LegOff.rawBasis)
  do
    let shortfall ← Program.settleAndRefreshLeg dData mData fData slotIdx curSlot false
    let freeCap ← loadU64 fData PflOff.capital
    let legLock ← loadU64 lp LegOff.lockedMm
    let legMm   ← loadU64 lp LegOff.cachedMm
    let posPnl  ← loadU64 lp LegOff.posPnl
    let rawClose := if shortfall > 0 || (freeCap == 0 && legLock == 0) || reqQty == 0 || reqQty >= rawB then rawB else reqQty
    let remRaw   := rawB - rawClose
    let mktArr ← stackAlloc 8
    storeU64 mktArr 0 mkt
    let (trailStart, trailCnt) ← if mode == 1 then do
        SolanaM.require (n >= 9) Err.notEnoughAccountKeys
        let lpTmp ← AccountView.nextCursor tokProg
        let loTmp ← AccountView.nextCursor lpTmp
        let tc := if n > 9 then n - 9 else 0
        let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure 0
        pure (ts, tc)
      else do
        let tc := if n > 7 then n - 7 else 0
        let ts ← if tc > 0 then AccountView.nextCursor tokProg else pure 0
        pure (ts, tc)
    liqFreshTailProg n dex mkt pfl liqTok mint vaultPda tokProg progId curSlot slotIdx
      (sClk.readU64 (mData + MktOff.marketId)) rawClose remRaw freeCap legLock legMm posPnl shortfall mktArr trailStart trailCnt mode side

/-- Peels lines 1695–1734 of `Program.handleLiquidate` on an abstract `SvmState`, keeping
    `serializeTx` completely outside the monad-unfolding proof term. -/
private theorem handleLiquidate_peel_ok (input : Ptr) (sPre sPost : SvmState)
    (hSpPre : StackRoom sPre 4096)
    (hCall : Program.handleLiquidate input sPre = .ok () sPost) :
    ∃ (n : UInt64) (dex mkt pfl liqTok mint vaultPda tokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId curSlot slotIdx : UInt64) (mode : UInt8) (reqQty : UInt64)
      (sClk : SvmState),
      Input.parseIxOnly input sPre = .ok (n, dex, ix, progId) sPre ∧
      7 ≤ n.toNat ∧
      AccountView.nextCursor dex sPre = .ok mkt sPre ∧
      AccountView.nextCursor mkt sPre = .ok pfl sPre ∧
      AccountView.nextCursor pfl sPre = .ok liqTok sPre ∧
      AccountView.nextCursor liqTok sPre = .ok mint sPre ∧
      AccountView.nextCursor mint sPre = .ok vaultPda sPre ∧
      AccountView.nextCursor vaultPda sPre = .ok tokProg sPre ∧
      sPre.readU8 dex = 0xFF ∧ sPre.readU8 mkt = 0xFF ∧ sPre.readU8 pfl = 0xFF ∧
      sPre.readU8 liqTok = 0xFF ∧ sPre.readU8 mint = 0xFF ∧ sPre.readU8 vaultPda = 0xFF ∧
      sPre.readU8 tokProg = 0xFF ∧
      (mode = 0 ∨ mode = 1) ∧
      Program.requireWritable dex sPre = .ok () sPre ∧
      Program.requireWritable mkt sPre = .ok () sPre ∧
      Program.requireWritable pfl sPre = .ok () sPre ∧
      Program.checkOwnedMagic dex progId DexOff.size MAGIC_DEX sPre = .ok () sPre ∧
      Program.checkOwnedMagic mkt progId MktOff.size MAGIC_MARKET sPre = .ok () sPre ∧
      Program.checkOwnedMagic pfl progId PflOff.size MAGIC_PORTFOLIO sPre = .ok () sPre ∧
      Program.requireKeyEq (AccountView.keyPtr dex) (AccountView.dataPtr mkt + MktOff.dex) PErr.dexMismatch sPre = .ok () sPre ∧
      Program.requireKeyEq (AccountView.keyPtr dex) (AccountView.dataPtr pfl + PflOff.dex) PErr.dexMismatch sPre = .ok () sPre ∧
      accKey sPre tokProg = splTokenProgId ∧
      accKey sPre mint = readPubkey sPre (AccountView.dataPtr dex + DexOff.quoteMint) ∧
      accKey sPre vaultPda = readPubkey sPre (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      accKey sPre liqTok ≠ accKey sPre vaultPda ∧
      sPre.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
      AccMemUnchanged sPre sClk ∧ StackStep sPre sClk 40 ∧
      sClk.cpiHandler = sPre.cpiHandler ∧ sClk.callerProgramId = sPre.callerProgramId ∧ sClk.slot = sPre.slot ∧
      slotIdx.toNat < MAX_LEGS.toNat ∧
      Program.findLegLoop (AccountView.dataPtr pfl) (sClk.readU64 (AccountView.dataPtr mkt + MktOff.marketId)) 0 sClk = .ok slotIdx sClk ∧
      readPubkey sClk (AccountView.keyPtr mkt) = readPubkey sClk (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.market) ∧
      sClk.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.side) ≠ SIDE_FLAT ∧
      0 < (sClk.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.rawBasis)).toNat ∧
      liqSettleBodyProg n dex mkt pfl liqTok mint vaultPda tokProg progId curSlot slotIdx reqQty mode sClk sClk = .ok () sPost := by
  unfold Program.handleLiquidate at hCall
  rw [bind_ok_iff] at hCall; rcases hCall with ⟨⟨n, dex, ix, progId⟩, sP, hParse, h⟩
  have hsP : sP = sPre := (parseIxOnly_ok_elim input sPre sP _ hParse).1
  subst sP
  rcases bind_require_ok h with ⟨hGe7, h⟩
  have hn7 : 7 ≤ n.toNat := by
    have := of_decide_eq_true hGe7; have := UInt64.le_iff_toNat_le.mp this
    have : (7 : UInt64).toNat = 7 := rfl; omega
  rw [bind_ok_iff] at h; rcases h with ⟨mkt, s1, hN1, h⟩; have := PureM.nextCursor _ _ _ _ hN1; subst s1
  rw [bind_ok_iff] at h; rcases h with ⟨pfl, s2, hN2, h⟩; have := PureM.nextCursor _ _ _ _ hN2; subst s2
  rw [bind_ok_iff] at h; rcases h with ⟨liqTok, s3, hN3, h⟩; have := PureM.nextCursor _ _ _ _ hN3; subst s3
  rw [bind_ok_iff] at h; rcases h with ⟨mint, s4, hN4, h⟩; have := PureM.nextCursor _ _ _ _ hN4; subst s4
  rw [bind_ok_iff] at h; rcases h with ⟨vaultPda, s5, hN5, h⟩; have := PureM.nextCursor _ _ _ _ hN5; subst s5
  rw [bind_ok_iff] at h; rcases h with ⟨tokProg, s6, hN6, h⟩; have := PureM.nextCursor _ _ _ _ hN6; subst s6
  rw [bind_ok_iff] at h; rcases h with ⟨_, s7, hD0, h⟩; rcases (requireNonDup_ok_iff _ _ _ _).mp hD0 with ⟨hM0, hs7⟩; subst s7
  rw [bind_ok_iff] at h; rcases h with ⟨_, s8, hD1, h⟩; rcases (requireNonDup_ok_iff _ _ _ _).mp hD1 with ⟨hM1, hs8⟩; subst s8
  rw [bind_ok_iff] at h; rcases h with ⟨_, s9, hD2, h⟩; rcases (requireNonDup_ok_iff _ _ _ _).mp hD2 with ⟨hM2, hs9⟩; subst s9
  rw [bind_ok_iff] at h; rcases h with ⟨_, s10, hD3, h⟩; rcases (requireNonDup_ok_iff _ _ _ _).mp hD3 with ⟨hM3, hs10⟩; subst s10
  rw [bind_ok_iff] at h; rcases h with ⟨_, s11, hD4, h⟩; rcases (requireNonDup_ok_iff _ _ _ _).mp hD4 with ⟨hM4, hs11⟩; subst s11
  rw [bind_ok_iff] at h; rcases h with ⟨_, s12, hD5, h⟩; rcases (requireNonDup_ok_iff _ _ _ _).mp hD5 with ⟨hM5, hs12⟩; subst s12
  rw [bind_ok_iff] at h; rcases h with ⟨_, s13, hD6, h⟩; rcases (requireNonDup_ok_iff _ _ _ _).mp hD6 with ⟨hM6, hs13⟩; subst s13
  rw [bind_ok_iff] at h; rcases h with ⟨mode, s14, hMd, h⟩; have := loadOptU8_ok _ _ _ _ _ _ hMd; subst s14
  rcases bind_require_ok h with ⟨hMdLe, h⟩
  have hMode01 : mode = 0 ∨ mode = 1 := by
    have hle := UInt8.le_iff_toNat_le.mp (of_decide_eq_true hMdLe)
    have : (1 : UInt8).toNat = 1 := rfl
    have hnat : mode.toNat = 0 ∨ mode.toNat = 1 := by omega
    exact hnat.elim (fun h0 => Or.inl (UInt8.toNat_inj.mp h0)) (fun h1 => Or.inr (UInt8.toNat_inj.mp h1))
  rw [bind_ok_iff] at h; rcases h with ⟨reqQty, s15, hRq, h⟩; have := loadOptU64_ok _ _ _ _ _ _ hRq; subst s15
  rw [bind_ok_iff] at h; rcases h with ⟨_, s16, hWr0, h⟩
  have hs16 : s16 = sPre := by unfold Program.requireWritable AccountView.isWritable rawLoadU8 at hWr0; rw [bind_ok_iff] at hWr0; rcases hWr0 with ⟨_, _, ha, hb⟩; cases ha; unfold SolanaM.require at hb; split at hb <;> cases hb; rfl
  subst s16
  rw [bind_ok_iff] at h; rcases h with ⟨_, s17, hWr1, h⟩
  have hs17 : s17 = sPre := by unfold Program.requireWritable AccountView.isWritable rawLoadU8 at hWr1; rw [bind_ok_iff] at hWr1; rcases hWr1 with ⟨_, _, ha, hb⟩; cases ha; unfold SolanaM.require at hb; split at hb <;> cases hb; rfl
  subst s17
  rw [bind_ok_iff] at h; rcases h with ⟨_, s18, hWr2, h⟩
  have hs18 : s18 = sPre := by unfold Program.requireWritable AccountView.isWritable rawLoadU8 at hWr2; rw [bind_ok_iff] at hWr2; rcases hWr2 with ⟨_, _, ha, hb⟩; cases ha; unfold SolanaM.require at hb; split at hb <;> cases hb; rfl
  subst s18
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) h with ⟨_, hChkD, h⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) h with ⟨_, hChkM, h⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) h with ⟨_, hChkP, h⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) h with ⟨_, hMDex, h⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) h with ⟨_, hFDex, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, s19, hDV, h⟩
  rcases prog_checkDexVaultAndMint_ok _ _ _ _ _ _ hDV with ⟨hs19, hTokKey, hMintEq, hVaultEq⟩
  subst s19
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) h with ⟨_, hNeLV, h⟩
  have hLiqNeVault : accKey sPre liqTok ≠ accKey sPre vaultPda := ((prog_requireKeyNe_ok_iff _ _ _ _ _).mp hNeLV).1
  have h := bind_loadU8_ok h
  rcases bind_require_ok h with ⟨hStActB, h⟩
  have hStAct : sPre.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE := beq_iff_eq.mp hStActB
  rw [bind_ok_iff] at h; rcases h with ⟨curSlot, sClk, hClk, h⟩
  rcases getClockSlot_step curSlot sPre sClk (hSpPre.mono (by omega)) hClk with ⟨_, hClkAcc, hStepClk⟩
  have hClkMeta := getClockSlot_meta hClk
  rcases bind_pureM_ok (checkOracleFresh_pure _ _) h with ⟨_, _, h⟩
  have h := bind_loadU64_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨slotIdx, s21, hFind, h⟩
  have hs21 : s21 = sClk := findLegLoop_pure _ _ _ _ _ _ hFind; subst s21
  rcases bind_require_ok h with ⟨hSlotLtB, h⟩
  have hSlotLt : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotLtB)
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) h with ⟨_, hLpMkt, h⟩
  have hLpMktEq := ((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hLpMkt).1
  have h := bind_loadU8_ok h
  have h := bind_loadU64_ok h
  rcases bind_require_ok h with ⟨hSideRawB, h⟩
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hSideRawB
  have hRawPos : 0 < (sClk.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.rawBasis)).toNat :=
    UInt64.lt_iff_toNat_lt.mp hSideRawB.2
  exact ⟨n, dex, mkt, pfl, liqTok, mint, vaultPda, tokProg, ix, progId, curSlot, slotIdx, mode, reqQty, sClk,
    hParse, hn7, hN1, hN2, hN3, hN4, hN5, hN6, hM0, hM1, hM2, hM3, hM4, hM5, hM6,
    hMode01, hWr0, hWr1, hWr2, hChkD, hChkM, hChkP, hMDex, hFDex, hTokKey, hMintEq, hVaultEq, hLiqNeVault, hStAct,
    hClkAcc, hStepClk, hClkMeta.1, hClkMeta.2.1, hClkMeta.2.2, hSlotLt, hFind, hLpMktEq, hSideRawB.1, hRawPos, h⟩

/-! #### 9.2 `SvmMetaEq` Preservation & Modular Op 12 Body Specs -/

private def SvmMetaEq (s s' : SvmState) : Prop :=
  s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot

private theorem SvmMetaEq.refl (s : SvmState) : SvmMetaEq s s := ⟨rfl, rfl, rfl⟩
private theorem SvmMetaEq.trans {s1 s2 s3 : SvmState} (h1 : SvmMetaEq s1 s2) (h2 : SvmMetaEq s2 s3) :
    SvmMetaEq s1 s3 := ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

private def SvmMetaPres {α : Type} (m : SolanaM α) : Prop := ∀ s r s', m s = .ok r s' → SvmMetaEq s s'
private theorem SvmMetaPres.of_pm {α} {m : SolanaM α} (hp : PreservesMeta m) : SvmMetaPres m :=
  fun s r s' h => let m := hp s r s' h; ⟨m.2.2.2.2.2.2.2, m.2.2.2.2.2.2.1, m.1⟩
private theorem SvmMetaPres.pure {α} (a : α) : SvmMetaPres (Pure.pure a) := fun _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl⟩
private theorem SvmMetaPres.fail {α} (e : UInt64) : SvmMetaPres (SolanaM.fail (α := α) e) := fun _ _ _ h => by cases h
private theorem SvmMetaPres.of_pureM {α} {m : SolanaM α} (hp : PureM m) : SvmMetaPres m :=
  fun s r s' h => by rw [hp s r s' h]; exact ⟨rfl, rfl, rfl⟩
private theorem SvmMetaPres.bind {α β} {m : SolanaM α} {f : α → SolanaM β}
    (hm : SvmMetaPres m) (hf : ∀ a, SvmMetaPres (f a)) : SvmMetaPres (m >>= f) :=
  fun s b s' h => by rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨a, s1, h1, h2⟩; exact (hm _ _ _ h1).trans (hf a _ _ _ h2)
private theorem SvmMetaPres.ite {α} (p : Prop) [Decidable p] {a b : SolanaM α}
    (ha : SvmMetaPres a) (hb : SvmMetaPres b) : SvmMetaPres (if p then a else b) := by split <;> assumption
private theorem SvmMetaPres.storeU64 (p o v : UInt64) : SvmMetaPres (storeU64 p o v) := fun _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl⟩
private theorem SvmMetaPres.storeU8 (p o : UInt64) (v : UInt8) : SvmMetaPres (storeU8 p o v) := fun _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl⟩
private theorem SvmMetaPres.loadU64 (p o : UInt64) : SvmMetaPres (loadU64 p o) := SvmMetaPres.of_pureM (PureM.loadU64 p o)
private theorem SvmMetaPres.loadU32 (p o : UInt64) : SvmMetaPres (loadU32 p o) := SvmMetaPres.of_pureM (PureM.loadU32 p o)
private theorem SvmMetaPres.loadU8 (p o : UInt64) : SvmMetaPres (loadU8 p o) := SvmMetaPres.of_pureM (PureM.loadU8 p o)
private theorem SvmMetaPres.require (c : Bool) (e : UInt64) : SvmMetaPres (SolanaM.require c e) := SvmMetaPres.of_pureM (PureM.require c e)

private theorem mulDiv64_meta (a b denom q : UInt64) (s s' : SvmState)
    (h : Math.mulDiv64 a b denom s = .ok q s') : SvmMetaEq s s' :=
  SvmMetaPres.of_pm (MathSpecs.mulDiv64_preservesMeta a b denom) s q s' h

private theorem mulDiv64Ceil_meta (a b denom q : UInt64) (s s' : SvmState)
    (h : Math.mulDiv64Ceil a b denom s = .ok q s') : SvmMetaEq s s' :=
  SvmMetaPres.of_pm (MathSpecs.mulDiv64Ceil_preservesMeta a b denom) s q s' h

private theorem addU64At_meta {base off delta : UInt64} {s s' : SvmState}
    (h : Program.addU64At base off delta s = .ok () s') : SvmMetaEq s s' :=
  (SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.of_pureM (PureM.checkedAdd64 _ _)) fun _ => SvmMetaPres.storeU64 _ _ _) s () s' h

private theorem subU64At_meta {base off delta : UInt64} {s s' : SvmState}
    (h : Program.subU64At base off delta s = .ok () s') : SvmMetaEq s s' :=
  (SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.of_pureM (PureM.checkedSub64 _ _)) fun _ => SvmMetaPres.storeU64 _ _ _) s () s' h

private theorem SvmMetaPres.add64 (b o d : UInt64) : SvmMetaPres (Program.addU64At b o d) := fun _ _ _ => addU64At_meta
private theorem SvmMetaPres.sub64 (b o d : UInt64) : SvmMetaPres (Program.subU64At b o d) := fun _ _ _ => subU64At_meta
private theorem SvmMetaPres.cadd (a b : UInt64) : SvmMetaPres (checkedAdd64 a b) := SvmMetaPres.of_pureM (PureM.checkedAdd64 a b)
private theorem SvmMetaPres.md (a b d : UInt64) : SvmMetaPres (Math.mulDiv64 a b d) := SvmMetaPres.of_pm (MathSpecs.mulDiv64_preservesMeta a b d)
private theorem SvmMetaPres.mdc (a b d : UInt64) : SvmMetaPres (Math.mulDiv64Ceil a b d) := SvmMetaPres.of_pm (MathSpecs.mulDiv64Ceil_preservesMeta a b d)

private theorem mulDiv64Sat_pres (a b denom : UInt64) : SvmMetaPres (Program.mulDiv64Sat a b denom) :=
  SvmMetaPres.ite _ (SvmMetaPres.pure _) (SvmMetaPres.md _ _ _)

private theorem mulDiv64CeilSat_pres (a b denom : UInt64) : SvmMetaPres (Program.mulDiv64CeilSat a b denom) :=
  SvmMetaPres.ite _ (SvmMetaPres.pure _) <| SvmMetaPres.bind (SvmMetaPres.md _ _ _) fun _ =>
    SvmMetaPres.ite _ (SvmMetaPres.pure _) <| SvmMetaPres.ite _
      (SvmMetaPres.ite _ (SvmMetaPres.pure _) (SvmMetaPres.pure _))
      (SvmMetaPres.ite _ (SvmMetaPres.pure _) (SvmMetaPres.pure _))

private theorem computeMarginWithFloor_pres (effQty markPrice bps floor : UInt64) :
    SvmMetaPres (Program.computeMarginWithFloor effQty markPrice bps floor) :=
  SvmMetaPres.ite _ (SvmMetaPres.pure _) <| SvmMetaPres.bind
    (SvmMetaPres.ite _ (SvmMetaPres.pure _) (SvmMetaPres.bind (SvmMetaPres.mdc _ _ _) fun _ => SvmMetaPres.mdc _ _ _))
    fun _ => SvmMetaPres.pure _

private theorem computeMarginWithFloor_meta (effQty markPrice bps floor ret : UInt64) (s s' : SvmState)
    (h : Program.computeMarginWithFloor effQty markPrice bps floor s = .ok ret s') : SvmMetaEq s s' :=
  computeMarginWithFloor_pres effQty markPrice bps floor s ret s' h

private theorem syncLegMargins_pres (mData fData slotIdx curSlot : UInt64) :
    SvmMetaPres (Program.syncLegMargins mData fData slotIdx curSlot) := by
  unfold Program.syncLegMargins Program.legEffectiveQty
  refine SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ =>
      SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
      SvmMetaPres.ite _ (SvmMetaPres.pure _) (SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.md _ _ _)) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (computeMarginWithFloor_pres _ _ _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (computeMarginWithFloor_pres _ _ _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.cadd _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.cadd _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.storeU8 _ _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.storeU8 _ _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
    SvmMetaPres.ite _
      (SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.sub64 _ _ _) fun _ => SvmMetaPres.add64 _ _ _)
      (SvmMetaPres.ite _
        (SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.ite _
          (SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.add64 _ _ _) fun _ => SvmMetaPres.storeU64 _ _ _)
          (SvmMetaPres.pure _))
        (SvmMetaPres.pure _))

private theorem realizeFrontedPnl_pres (dData mData fData posPnl rPool totPnl availIns : UInt64) :
    SvmMetaPres (Program.realizeFrontedPnl dData mData fData posPnl rPool totPnl availIns) := by
  intro s r s' h
  unfold Program.realizeFrontedPnl at h
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) h with ⟨_, _, h⟩
  rcases ite_sol_cases h with hDo | hRet
  · rcases if_unit2_jp_elim hDo with ⟨s1, h1, hDo⟩
    have m1 : SvmMetaEq s s1 := by
      rcases h1 with ⟨sa, ha, hb⟩ | rfl
      · exact (subU64At_meta ha).trans (subU64At_meta hb)
      · exact SvmMetaEq.refl _
    have h2 : ∃ s2, SvmMetaEq s1 s2 ∧
        (Program.addU64At fData PflOff.capital posPnl >>= fun _ =>
          Program.addU64At dData DexOff.totalCapital posPnl >>= fun _ =>
          Program.subU64At mData MktOff.totalPosPnl posPnl >>= fun _ => pure 0) s2 = .ok r s' := by
      rcases ite_sol_cases hDo with hI | hN
      · rw [bind_ok_iff] at hI; rcases hI with ⟨_, sa, ha, hI⟩
        rw [bind_ok_iff] at hI; rcases hI with ⟨_, sb, hb, hI⟩
        rw [bind_ok_iff] at hI; rcases hI with ⟨_, sc, hc, ht⟩
        exact ⟨sc, ((subU64At_meta ha).trans (subU64At_meta hb)).trans (addU64At_meta hc), ht⟩
      · exact ⟨s1, SvmMetaEq.refl _, hN⟩
    rcases h2 with ⟨s2, m2, hDo⟩
    rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sa, ha, hDo⟩
    rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sb, hb, hDo⟩
    rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sc, hc, hR⟩
    rw [pure_ok_iff] at hR; rcases hR with ⟨_, rfl⟩
    exact (m1.trans m2).trans (((addU64At_meta ha).trans (addU64At_meta hb)).trans (subU64At_meta hc))
  · rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, rfl⟩; exact SvmMetaEq.refl _

private theorem realizeWinnerPnl_pres (dData mData fData posPnl curSlot : UInt64) (forceHaircut : Bool) :
    SvmMetaPres (Program.realizeWinnerPnl dData mData fData posPnl curSlot forceHaircut) := by
  intro s r s' h
  unfold Program.realizeWinnerPnl at h
  have hHC : ∀ (a b c q : UInt64) (st st' : SvmState), Program.haircutPayoutU64 a b c st = .ok q st' → SvmMetaEq st st' :=
    fun a b c q st st' hh => by
      unfold Program.haircutPayoutU64 at hh
      rcases ite_sol_cases hh with h0 | h1
      · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, rfl⟩; exact SvmMetaEq.refl _
      · exact mulDiv64_meta _ _ _ _ _ _ h1
  rcases ite_sol_cases h with h0 | h1
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, rfl⟩; exact SvmMetaEq.refl _
  · have h1 := bind_loadU64_ok h1; have h1 := bind_loadU64_ok h1; have h1 := bind_loadU8_ok h1
    rcases ite_sol_cases h1 with hDef | hNorm
    · have hDef := bind_loadU64_ok hDef; have hDef := bind_loadU64_ok hDef
      rcases ite_sol_cases hDef with hOpen | hFlat
      · rw [pure_ok_iff] at hOpen; rcases hOpen with ⟨_, rfl⟩; exact SvmMetaEq.refl _
      · rw [bind_ok_iff] at hFlat; rcases hFlat with ⟨pay, s1, hHc, hFlat⟩
        have m1 := hHC _ _ _ pay s s1 hHc
        have hTailDef : ∀ (st : SvmState),
            (do Program.subU64At mData MktOff.totalPosPnl posPnl
                if (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0
                return 0) st = .ok r s' → SvmMetaEq st s' := fun st hf1 => by
          rw [bind_ok_iff] at hf1; rcases hf1 with ⟨_, s3, hSubP, hf1⟩
          have hf1 := bind_loadU64_ok hf1
          have m4 : SvmMetaEq s3 s' := by
            rcases ite_sol_cases hf1 with h0 | hNz
            · rw [bind_ok_iff] at h0; rcases h0 with ⟨_, sa, hw, hRet⟩
              rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, rfl⟩; exact SvmMetaPres.storeU8 _ _ _ _ _ _ hw
            · rw [pure_ok_iff] at hNz; rcases hNz with ⟨_, rfl⟩; exact SvmMetaEq.refl _
          exact (subU64At_meta hSubP).trans m4
        have m24 : SvmMetaEq s1 s' := by
          rcases ite_sol_cases hFlat with hP | hZ
          · rw [bind_ok_iff] at hP; rcases hP with ⟨_, a, ha, hP⟩
            rw [bind_ok_iff] at hP; rcases hP with ⟨_, b, hb, hP⟩
            rw [bind_ok_iff] at hP; rcases hP with ⟨_, c, hc, hP⟩
            rw [bind_ok_iff] at hP; rcases hP with ⟨_, s2, hd, hR⟩
            exact ((((subU64At_meta ha).trans (subU64At_meta hb)).trans (addU64At_meta hc)).trans (addU64At_meta hd)).trans (hTailDef s2 hR)
          · exact hTailDef s1 hZ
        exact m1.trans m24
    · rcases ite_sol_cases hNorm with hFull | hFront
      · rw [bind_ok_iff] at hFull; rcases hFull with ⟨pay, s1, hHc, hFull⟩
        have m1 := hHC _ _ _ pay s s1 hHc
        have hTailNorm : ∀ (st : SvmState), (do Program.subU64At mData MktOff.totalPosPnl posPnl; return 0) st = .ok r s' → SvmMetaEq st s' :=
          fun st hf1 => by
            rw [bind_ok_iff] at hf1; rcases hf1 with ⟨_, sa, hSubP, hRet⟩
            rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, rfl⟩; exact subU64At_meta hSubP
        have m23 : SvmMetaEq s1 s' := by
          rcases ite_sol_cases hFull with hP | hZ
          · rw [bind_ok_iff] at hP; rcases hP with ⟨_, a, ha, hP⟩
            rw [bind_ok_iff] at hP; rcases hP with ⟨_, b, hb, hP⟩
            rw [bind_ok_iff] at hP; rcases hP with ⟨_, c, hc, hP⟩
            rw [bind_ok_iff] at hP; rcases hP with ⟨_, s2, hd, hR⟩
            exact ((((subU64At_meta ha).trans (subU64At_meta hb)).trans (addU64At_meta hc)).trans (addU64At_meta hd)).trans (hTailNorm s2 hR)
          · exact hTailNorm s1 hZ
        exact m1.trans m23
      · have hFront := bind_loadU16_ok hFront; have hFront := bind_loadU64_ok hFront
        have hFront := bind_loadU8_ok hFront; have hFront := bind_loadU64_ok hFront; have hFront := bind_loadU64_ok hFront
        rcases ite_sol_cases hFront with hFr | hPend
        · have hFr := bind_loadU64_ok hFr; have hFr := bind_loadU64_ok hFr
          rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hFr with ⟨nav, _, hFr⟩
          rcases do_if_val_jp_ok hFr with ⟨capIns, s1, hCap, hRF⟩
          have m1 : SvmMetaEq s s1 := by
            rcases ite_sol_cases hCap with hP | hMd
            · rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩; exact SvmMetaEq.refl _
            · exact mulDiv64_meta _ _ _ _ _ _ hMd
          exact m1.trans (realizeFrontedPnl_pres _ _ _ _ _ _ _ _ _ _ hRF)
        · rw [pure_ok_iff] at hPend; rcases hPend with ⟨_, rfl⟩; exact SvmMetaEq.refl _

private theorem settleAndRefreshLeg_meta (dData mData fData slotIdx curSlot sf : UInt64)
    (forceHaircut allowBankrupt : Bool) (s s' : SvmState)
    (h : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot forceHaircut allowBankrupt s = .ok sf s') :
    SvmMetaEq s s' := by
  have hWo : ∀ u, SvmMetaPres (Program.writeOffShortfall mData u allowBankrupt) := fun _ =>
    SvmMetaPres.ite _ (SvmMetaPres.pure _) <|
      SvmMetaPres.ite _
        (SvmMetaPres.bind (SvmMetaPres.fail _) fun _ => SvmMetaPres.bind (SvmMetaPres.storeU8 _ _ _) fun _ => SvmMetaPres.pure _)
        (SvmMetaPres.bind (SvmMetaPres.storeU8 _ _ _) fun _ => SvmMetaPres.pure _)
  have hCr : ∀ a, SvmMetaPres (Program.creditMarketFromLoser dData mData a) := fun a st r st' hc => by
    unfold Program.creditMarketFromLoser at hc
    have hc := bind_loadU64_ok hc
    have h1 : ∃ s1, SvmMetaEq st s1 ∧
        (if a - (if a < st.readU64 (mData + MktOff.insFronted) then a else st.readU64 (mData + MktOff.insFronted)) > 0 then
          Program.addU64At mData MktOff.realizedPool (a - (if a < st.readU64 (mData + MktOff.insFronted) then a else st.readU64 (mData + MktOff.insFronted))) >>= fun _ =>
          Program.addU64At dData DexOff.totalResidual (a - (if a < st.readU64 (mData + MktOff.insFronted) then a else st.readU64 (mData + MktOff.insFronted)))
        else pure ()) s1 = .ok r st' := by
      rcases ite_sol_cases hc with hR | hN
      · rw [bind_ok_iff] at hR; rcases hR with ⟨_, sa, ha, hR⟩
        rw [bind_ok_iff] at hR; rcases hR with ⟨_, sb, hb, hR⟩
        rw [bind_ok_iff] at hR; rcases hR with ⟨_, sc, hc', ht⟩
        exact ⟨sc, ((subU64At_meta ha).trans (addU64At_meta hb)).trans (addU64At_meta hc'), ht⟩
      · exact ⟨st, SvmMetaEq.refl _, hN⟩
    rcases h1 with ⟨s1, m1, hc⟩
    have m2 : SvmMetaEq s1 st' := by
      rcases ite_sol_cases hc with hP | hZ
      · rw [bind_ok_iff] at hP; rcases hP with ⟨_, sa, ha, hb⟩
        exact (addU64At_meta ha).trans (addU64At_meta hb)
      · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, rfl⟩; exact SvmMetaEq.refl _
    exact m1.trans m2
  have hCg : ∀ p g, SvmMetaPres (Program.creditSatGain mData p g) := fun _ _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ => SvmMetaPres.pure _
  have hFw : ∀ lp pp loss, SvmMetaPres (Program.settleFirewallLoss dData mData fData lp pp loss allowBankrupt) := fun lp pp loss => by
    unfold Program.settleFirewallLoss
    have hK3 : ∀ (capDeb : UInt64) (sf' : UInt64), SvmMetaPres (if capDeb > 0 then (do
        Program.subU64At dData DexOff.totalCapital capDeb
        Program.creditMarketFromLoser dData mData capDeb
        pure (pp - if loss < pp then loss else pp, sf')) else pure (pp - if loss < pp then loss else pp, sf')) :=
      fun _ _ => SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.sub64 _ _ _) fun _ =>
        SvmMetaPres.bind (hCr _) fun _ => SvmMetaPres.pure _) (SvmMetaPres.pure _)
    have hK2 : ∀ (freeCap legLock : UInt64), SvmMetaPres (
        let pnlB := if loss < pp then loss else pp
        let rem1 := loss - pnlB
        let freeDeb := if rem1 < freeCap then rem1 else freeCap
        let rem2 := rem1 - freeDeb
        let lockDeb := if rem2 < legLock then rem2 else legLock
        let jp := fun (_ : Unit) => do
          let sf' ← Program.writeOffShortfall mData (rem2 - lockDeb) allowBankrupt
          let capDeb := freeDeb + lockDeb
          if capDeb > 0 then (do Program.subU64At dData DexOff.totalCapital capDeb; Program.creditMarketFromLoser dData mData capDeb; pure (pp - pnlB, sf'))
          else pure (pp - pnlB, sf')
        if lockDeb > 0 then (do storeU64 lp LegOff.lockedMm (legLock - lockDeb); let r ← Program.subU64At fData PflOff.totalLockedMm lockDeb; jp r)
        else jp ()) := fun _ _ =>
      let hjp : ∀ _ : Unit, SvmMetaPres _ := fun _ => SvmMetaPres.bind (hWo _) fun sf' => hK3 _ sf'
      SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.sub64 _ _ _) hjp) (hjp ())
    have hK1 : SvmMetaPres (
        let pnlB := if loss < pp then loss else pp
        let rem1 := loss - pnlB
        do let freeCap ← loadU64 fData PflOff.capital
           let freeDeb := if rem1 < freeCap then rem1 else freeCap
           let jp := fun (_ : Unit) => do
             let legLock ← loadU64 lp LegOff.lockedMm
             let rem2 := rem1 - freeDeb
             let lockDeb := if rem2 < legLock then rem2 else legLock
             let jp2 := fun (_ : Unit) => do
               let sf' ← Program.writeOffShortfall mData (rem2 - lockDeb) allowBankrupt
               let capDeb := freeDeb + lockDeb
               if capDeb > 0 then (do Program.subU64At dData DexOff.totalCapital capDeb; Program.creditMarketFromLoser dData mData capDeb; pure (pp - pnlB, sf'))
               else pure (pp - pnlB, sf')
             if lockDeb > 0 then (do storeU64 lp LegOff.lockedMm (legLock - lockDeb); let r ← Program.subU64At fData PflOff.totalLockedMm lockDeb; jp2 r)
             else jp2 ()
           if freeDeb > 0 then (do let r ← storeU64 fData PflOff.capital (freeCap - freeDeb); jp r) else jp ()) :=
      SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun freeCap =>
        let hjp : ∀ _ : Unit, SvmMetaPres _ := fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun legLock => hK2 freeCap legLock
        SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) hjp) (hjp ())
    exact SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.sub64 _ _ _) fun _ => hK1) hK1
  have hTail : ∀ pp sh : UInt64, SvmMetaPres (do
      let pp' ← Program.realizeWinnerPnl dData mData fData pp curSlot forceHaircut
      storeU64 (Program.legPtrAt fData slotIdx) LegOff.posPnl pp'
      Program.syncLegMargins mData fData slotIdx curSlot
      pure sh) := fun _ _ =>
    SvmMetaPres.bind (realizeWinnerPnl_pres _ _ _ _ _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ =>
    SvmMetaPres.bind (syncLegMargins_pres _ _ _ _) fun _ => SvmMetaPres.pure _
  have hMain : SvmMetaPres (Program.settleAndRefreshLeg dData mData fData slotIdx curSlot forceHaircut allowBankrupt) := by
    unfold Program.settleAndRefreshLeg
    refine SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ =>
      SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
      SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
      SvmMetaPres.ite _
        (SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun kSide =>
         SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
         let hJp2 := fun (_ : Unit) (pp sh : UInt64) => SvmMetaPres.bind (SvmMetaPres.storeU64 (Program.legPtrAt fData slotIdx) LegOff.entryK kSide) fun _ => hTail pp sh
         SvmMetaPres.ite _
           (SvmMetaPres.bind (mulDiv64Sat_pres _ _ _) fun _ => SvmMetaPres.bind (hCg _ _) fun pp => hJp2 () pp 0)
           (SvmMetaPres.ite _
             (SvmMetaPres.bind (mulDiv64CeilSat_pres _ _ _) fun _ =>
              SvmMetaPres.bind (hFw _ _ _) fun ⟨pp', sf'⟩ =>
              SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.storeU64 _ _ _) fun _ => hJp2 () pp' sf') (hJp2 () pp' sf'))
             (hJp2 () _ 0)))
        (hTail _ 0)
  exact hMain s sf s' h

private theorem checkAllLegsFreshLoop_meta (fData freshCtx curSlot idx : UInt64) (requireLocked : Bool)
    (s s' : SvmState)
    (h : Program.checkAllLegsFreshLoop fData freshCtx curSlot idx requireLocked s = .ok () s') :
    SvmMetaEq s s' := by
  have hDL : ∀ a, SvmMetaPres (AccountView.dataLen a) := fun _ _ _ _ hdl => by
    unfold AccountView.dataLen rawLoadU64 at hdl; cases hdl; exact ⟨rfl, rfl, rfl⟩
  have hVerMkt : ∀ lp mkt progId, SvmMetaPres (Program.verifyLegFreshAgainstMkt fData lp mkt progId curSlot requireLocked) := fun _ _ _ =>
    SvmMetaPres.bind (SvmMetaPres.of_pureM (pureM_prog_requireKeyEq _ _ _)) fun _ =>
    SvmMetaPres.bind (hDL _) fun _ => SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU32 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ =>
    SvmMetaPres.ite _
      (SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.md _ _ _) fun _ => SvmMetaPres.bind (computeMarginWithFloor_pres _ _ _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.require _ _)
      (SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
       SvmMetaPres.bind (mulDiv64CeilSat_pres _ _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.cadd _ _) fun _ =>
       SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.cadd _ _) fun _ =>
       SvmMetaPres.require _ _)
  have hVerCtx : ∀ lp, SvmMetaPres (Program.verifyLegMktFresh fData lp freshCtx curSlot requireLocked) := fun lp =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun progId => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun mktArr =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun nArr => SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun trailStart =>
    SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun trailCnt =>
    let hJp2 : ∀ mFound : UInt64, SvmMetaPres (do SolanaM.require (mFound != 0) PErr.stalePortfolioLeg; Program.verifyLegFreshAgainstMkt fData lp mFound progId curSlot requireLocked) :=
      fun mFound => SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ => hVerMkt lp mFound progId
    let hJp1 : ∀ m1 : UInt64, SvmMetaPres _ := fun m1 =>
      SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.pure m1) hJp2)
        (SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.of_pureM (findMktInTrailLoop_pure trailStart (lp + LegOff.market) trailCnt)) hJp2)
          (SvmMetaPres.bind (SvmMetaPres.pure 0) hJp2))
    SvmMetaPres.ite _ (SvmMetaPres.bind (SvmMetaPres.of_pureM (findMktInArrLoop_pure mktArr (lp + LegOff.market) 0 nArr)) hJp1)
      (SvmMetaPres.bind (SvmMetaPres.pure 0) hJp1)
  have hLoop : ∀ (n : Nat) (i : UInt64), (MAX_LEGS - i).toNat = n →
      SvmMetaPres (Program.checkAllLegsFreshLoop fData freshCtx curSlot i requireLocked) := by
    intro n; induction n with
    | zero =>
      intro i hn; unfold Program.checkAllLegsFreshLoop
      by_cases hge : i ≥ MAX_LEGS
      · simp only [hge, ↓reduceDIte]; exact SvmMetaPres.pure ()
      · exfalso; have hlt : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge fun h => hge (UInt64.le_iff_toNat_le.mpr h)
        rw [u64_sub_toNat_noWrap (by omega)] at hn; omega
    | succ k ih =>
      intro i hn; unfold Program.checkAllLegsFreshLoop
      by_cases hge : i ≥ MAX_LEGS
      · simp only [hge, ↓reduceDIte]; exact SvmMetaPres.pure ()
      · simp only [hge, ↓reduceDIte]
        have hlt : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge fun h => hge (UInt64.le_iff_toNat_le.mpr h)
        have hSub : (MAX_LEGS - (i + 1)).toNat = k := by
          have h1 : (1 : UInt64).toNat = 1 := rfl; have h8 : MAX_LEGS.toNat = 8 := rfl
          have hAdd : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by omega)
          rw [u64_sub_toNat_noWrap (by omega)] at hn; rw [u64_sub_toNat_noWrap (by omega), hAdd]; omega
        let hNext := ih (i + 1) hSub
        let hFresh := SvmMetaPres.ite (freshCtx != 0) (SvmMetaPres.bind (hVerCtx (Program.legPtrAt fData i)) fun _ => hNext) hNext
        exact SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ =>
          SvmMetaPres.ite _
            (SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ => SvmMetaPres.ite _
              (SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ => SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ =>
               SvmMetaPres.ite _
                 (SvmMetaPres.bind (SvmMetaPres.loadU8 _ _) fun _ =>
                  SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
                  SvmMetaPres.bind (SvmMetaPres.loadU64 _ _) fun _ =>
                  SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ => hFresh)
                 hFresh)
              hNext)
            hNext
  exact hLoop _ idx rfl s () s' h

/-- Op 12 Step 1 (lines 1735–1798): peels `settleAndRefreshLeg`, `checkAllLegsFreshLoop`,
    `availCap`/`eq`/trigger/S1(a) check, gradual deficit-scaled `liqFee` formula, and
    partial-liquidation (`remRaw > 0`) post-fee solvency check. -/
private theorem liq_settle_trigger_spec
    (n : UInt64) (dex mkt pfl liqTok mint vaultPda tokProg : AccountView)
    (progId curSlot slotIdx reqQty : UInt64) (mode : UInt8)
    (sClk sPost : SvmState)
    (hdV : DexPtrValid (AccountView.dataPtr dex))
    (hmV : MktPtrValid (AccountView.dataPtr mkt))
    (hfV : PflPtrValid (AccountView.dataPtr pfl))
    (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hDisjDM : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size)
    (hDisjDF : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pfl) PflOff.size)
    (hDisjMF : spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr pfl) PflOff.size)
    (hSpClk : StackRoom sClk 3900)
    (hMode01 : mode = 0 ∨ mode = 1)
    (_hSideNe : sClk.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.side) ≠ SIDE_FLAT)
    (hRawPos : 0 < (sClk.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.rawBasis)).toNat)
    (hBody : liqSettleBodyProg n dex mkt pfl liqTok mint vaultPda tokProg progId curSlot slotIdx reqQty mode sClk sClk = .ok () sPost) :
    let dData := AccountView.dataPtr dex
    let mData := AccountView.dataPtr mkt
    let fData := AccountView.dataPtr pfl
    let lp := Program.legPtrAt fData slotIdx
    let side := sClk.readU8 (lp + LegOff.side)
    let rawB := sClk.readU64 (lp + LegOff.rawBasis)
    ∃ (sSet sPreFee : SvmState) (shortfall freeCap legLock _legMm _posPnl rawClose remRaw liqFee freshCtx : UInt64)
      (liqObj : CompiledLiqTriggerAndFee),
      Program.settleAndRefreshLeg dData mData fData slotIdx curSlot false true sClk = .ok shortfall sSet ∧
      AccMemUnchanged sSet sPreFee ∧
      StackStep sClk sPreFee 400 ∧
      SvmMetaEq sClk sPreFee ∧
      freeCap = sSet.readU64 (fData + PflOff.capital) ∧
      legLock = sSet.readU64 (lp + LegOff.lockedMm) ∧
      0 < rawClose.toNat ∧ rawClose.toNat ≤ rawB.toNat ∧ remRaw = rawB - rawClose ∧
      liqFee.toNat ≤ freeCap.toNat + legLock.toNat ∧
      (mode = 1 ∨ 0 < shortfall.toNat) ∧
      liqObj.mode = mode ∧ liqObj.shortfall = shortfall.toNat ∧ liqObj.liqFee = liqFee.toNat ∧
      ((mode = 1 → shortfall = 0) → liqObj.valid) ∧
      liqAfterRemProg n dex mkt pfl liqTok mint vaultPda tokProg progId curSlot slotIdx
        (sClk.readU64 (mData + MktOff.marketId)) rawClose remRaw freeCap legLock liqFee shortfall freshCtx mode side sPreFee = .ok () sPost := by
  unfold liqSettleBodyProg at hBody
  dsimp only at hBody ⊢
  let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt; let fData := AccountView.dataPtr pfl
  let lp := Program.legPtrAt fData slotIdx
  let side := sClk.readU8 (lp + LegOff.side); let rawB := sClk.readU64 (lp + LegOff.rawBasis)
  rw [bind_ok_iff] at hBody; rcases hBody with ⟨shortfall, sSet, hSet, h⟩
  have hSetSpec := kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot shortfall false true
    sClk sSet hdV hmV hfV hSlotLt hDisjDM hDisjDF hDisjMF (hSpClk.mono (by omega)) hSet
  have hMetaSet := settleAndRefreshLeg_meta dData mData fData slotIdx curSlot shortfall false true sClk sSet hSet
  have hSpSet : StackRoom sSet 3844 := hSetSpec.2.1.room_after (need := 3844) hSpClk
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  let freeCap := sSet.readU64 (fData + PflOff.capital)
  let legLock := sSet.readU64 (lp + LegOff.lockedMm)
  let legMm   := sSet.readU64 (lp + LegOff.cachedMm)
  let posPnl  := sSet.readU64 (lp + LegOff.posPnl)
  let rawClose := if (decide (shortfall > 0) || freeCap == 0 && legLock == 0 || reqQty == 0 || decide (reqQty ≥ rawB)) = true then rawB else reqQty
  let remRaw := rawB - rawClose
  have hRawClosePos : 0 < rawClose.toNat ∧ rawClose.toNat ≤ rawB.toNat := by
    dsimp only [rawClose]; split
    · exact ⟨hRawPos, Nat.le_refl _⟩
    · next hF =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hF
      have hReqNe0 : reqQty ≠ 0 := hF.1.2
      have hReqLt : reqQty.toNat < rawB.toNat := Nat.lt_of_not_ge (fun hle => hF.2 (UInt64.le_iff_toNat_le.mpr hle))
      have hReqPos : 0 < reqQty.toNat := Nat.pos_of_ne_zero (fun h0 => hReqNe0 (UInt64.toNat_inj.mp h0))
      exact ⟨hReqPos, Nat.le_of_lt hReqLt⟩
  have hStackWrite : ∀ (base off w : UInt64) (sz : Nat),
      base.toNat + sz ≤ STACK_MEM_HI.toNat → off.toNat + w.toNat ≤ sz → 0 < w.toNat →
      ∀ x : UInt64, inSpan (base + off) w x → x.toNat < STACK_MEM_HI.toNat := by
    intro base off w sz hSub hFit hw x hx
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    have hAdd : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    unfold inSpan at hx; rw [hAdd] at hx; omega
  have hStackStore64 : ∀ (base off v : UInt64) (sz : Nat) (st : SvmState),
      base.toNat + sz ≤ STACK_MEM_HI.toNat → off.toNat + 8 ≤ sz →
      AccMemUnchanged st (st.writeU64 (base + off) v) := by
    intro base off v sz st hSub hFit x hx
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    have hNW : (base + off).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by omega)]; omega
    exact mem_writeU64_outside_span st (base + off) x v hNW fun hin => hx (hStackWrite base off 8 sz hSub hFit (by decide) x hin)
  have h8u : (8 : UInt64).toNat = 8 := rfl; have h40u : (40 : UInt64).toNat = 40 := rfl
  have hAlign8  : ((8  : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 8  := by decide
  have hAlign40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  rw [bind_ok_iff] at h; rcases h with ⟨mktArr, sM1, hAl1, h⟩
  rw [stackAlloc_ok_iff] at hAl1; rcases hAl1 with ⟨hMAEq, hsM1⟩; rw [hAlign8] at hMAEq
  have hGeSet8 : (8 : UInt64).toNat ≤ sSet.stackSp.toNat := by have := hSpSet.1; omega
  have hMA8 : mktArr.toNat + 8 ≤ STACK_MEM_HI.toNat := by
    rw [hMAEq, u64_sub_toNat_noWrap hGeSet8, h8u]; have := hSpSet.1; have := hSpSet.2; omega
  rw [bind_ok_iff] at h; rcases h with ⟨_, sM2, hStM, h⟩; rw [storeU64_ok_iff] at hStM
  have hAccM2 : AccMemUnchanged sSet sM2 := fun x hx => by
    rw [hStM]; exact (hStackStore64 mktArr 0 mkt 8 sM1 hMA8 (by decide) x hx).trans (by rw [hsM1])
  have hStM2 : StackStep sSet sM2 8 := by
    have hSp : sM2.stackSp = sSet.stackSp - 8 := by rw [hStM, hsM1]; simp only [writeU64_stackSp]; exact hMAEq
    exact ⟨by rw [hSp, u64_sub_toNat_noWrap hGeSet8, h8u]; exact Nat.le_refl _,
           by rw [hSp, u64_sub_toNat_noWrap hGeSet8, h8u]; omega⟩
  have hMetaM2 : SvmMetaEq sSet sM2 := by rw [hStM, hsM1]; exact ⟨rfl, rfl, rfl⟩
  have hSpM2 : StackRoom sM2 3836 := hStM2.room_after (need := 3836) hSpSet
  have hTrEx : ∃ trailStart trailCnt : UInt64,
      liqFreshTailProg n dex mkt pfl liqTok mint vaultPda tokProg progId curSlot slotIdx
        (sClk.readU64 (mData + MktOff.marketId)) rawClose remRaw freeCap legLock legMm posPnl shortfall mktArr trailStart trailCnt mode side sM2 = .ok () sPost := by
    have hPurePair : ∀ {a b : UInt64} {k : UInt64 × UInt64 → SolanaM Unit},
        (pure (a, b) >>= k) sM2 = .ok () sPost → ∃ ts tc, k (ts, tc) sM2 = .ok () sPost := fun h0 => by
      rw [bind_ok_iff] at h0; rcases h0 with ⟨⟨ts, tc⟩, _, hP, hc⟩; rw [pure_ok_iff] at hP; cases hP.2; exact ⟨ts, tc, hc⟩
    have hOptCur : ∀ {acc : AccountView} {tc : UInt64} {P : Prop} [Decidable P] {k : UInt64 × UInt64 → SolanaM Unit},
        (if P then (AccountView.nextCursor acc >>= fun ts => pure (ts, tc) >>= k)
         else (pure 0 >>= fun ts => pure (ts, tc) >>= k)) sM2 = .ok () sPost →
        ∃ ts tc', k (ts, tc') sM2 = .ok () sPost := fun h0 => by
      rcases ite_sol_cases h0 with hc | hd
      · rcases bind_pureM_ok (PureM.nextCursor _) hc with ⟨_, _, hc⟩; exact hPurePair hc
      · rw [bind_ok_iff] at hd; rcases hd with ⟨_, _, hP0, hd⟩; rw [pure_ok_iff] at hP0; cases hP0.2; exact hPurePair hd
    rcases ite_sol_cases h with ha | hb
    · rcases bind_require_ok ha with ⟨_, ha⟩
      rcases bind_pureM_ok (PureM.nextCursor _) ha with ⟨_, _, ha⟩
      rcases bind_pureM_ok (PureM.nextCursor _) ha with ⟨_, _, ha⟩
      exact hOptCur ha
    · exact hOptCur hb
  rcases hTrEx with ⟨trailStart, trailCnt, h⟩
  unfold liqFreshTailProg at h; dsimp only at h
  rw [bind_ok_iff] at h; rcases h with ⟨freshCtx, sF0, hAl2, h⟩
  rw [stackAlloc_ok_iff] at hAl2; rcases hAl2 with ⟨hFEq, hsF0⟩; rw [hAlign40] at hFEq
  have hGeM2_40 : (40 : UInt64).toNat ≤ sM2.stackSp.toNat := by have := hSpM2.1; omega
  have hF40 : freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    rw [hFEq, u64_sub_toNat_noWrap hGeM2_40, h40u]; have := hSpM2.1; have := hSpM2.2; omega
  rw [bind_ok_iff] at h; rcases h with ⟨_, sF1, hStF0, h⟩; rw [storeU64_ok_iff] at hStF0
  rw [bind_ok_iff] at h; rcases h with ⟨_, sF2, hStF1, h⟩; rw [storeU64_ok_iff] at hStF1
  rw [bind_ok_iff] at h; rcases h with ⟨_, sF3, hStF2, h⟩; rw [storeU64_ok_iff] at hStF2
  rw [bind_ok_iff] at h; rcases h with ⟨_, sF4, hStF3, h⟩; rw [storeU64_ok_iff] at hStF3
  rw [bind_ok_iff] at h; rcases h with ⟨_, sF5, hStF4, h⟩; rw [storeU64_ok_iff] at hStF4
  have hAccF5 : AccMemUnchanged sM2 sF5 := by
    have h0 : AccMemUnchanged sM2 sF1 := fun x hx => by rw [hStF0]; exact (hStackStore64 freshCtx 0 progId 40 sF0 hF40 (by decide) x hx).trans (by rw [hsF0])
    have h1 : AccMemUnchanged sF1 sF2 := by rw [hStF1]; exact hStackStore64 freshCtx 8 mktArr 40 sF1 hF40 (by decide)
    have h2 : AccMemUnchanged sF2 sF3 := by rw [hStF2]; exact hStackStore64 freshCtx 16 1 40 sF2 hF40 (by decide)
    have h3 : AccMemUnchanged sF3 sF4 := by rw [hStF3]; exact hStackStore64 freshCtx 24 trailStart 40 sF3 hF40 (by decide)
    have h4 : AccMemUnchanged sF4 sF5 := by rw [hStF4]; exact hStackStore64 freshCtx 32 trailCnt 40 sF4 hF40 (by decide)
    exact (((h0.trans h1).trans h2).trans h3).trans h4
  have hStF5 : StackStep sM2 sF5 40 := by
    have hSp : sF5.stackSp = sM2.stackSp - 40 := by
      rw [hStF4, hStF3, hStF2, hStF1, hStF0, hsF0]; simp only [writeU64_stackSp]; exact hFEq
    exact ⟨by rw [hSp, u64_sub_toNat_noWrap hGeM2_40, h40u]; exact Nat.le_refl _,
           by rw [hSp, u64_sub_toNat_noWrap hGeM2_40, h40u]; omega⟩
  have hMetaF5 : SvmMetaEq sM2 sF5 := by rw [hStF4, hStF3, hStF2, hStF1, hStF0, hsF0]; exact ⟨rfl, rfl, rfl⟩
  have hSpF5 : StackRoom sF5 3796 := hStF5.room_after (need := 3796) hSpM2
  rw [bind_ok_iff] at h; rcases h with ⟨_, sFr, hFr, h⟩
  have h192 : (MAX_LEGS - 0).toNat * 24 = 192 := by decide
  have ⟨hAccFr, hStFr0⟩ := kernel_checkAllLegsFreshLoop_spec fData freshCtx curSlot 0 false sF5 sFr
    (by rw [h192]; exact hSpF5.mono (by omega)) hFr
  have hStFr : StackStep sF5 sFr 192 := by rw [h192] at hStFr0; exact hStFr0
  have hMetaFr := checkAllLegsFreshLoop_meta fData freshCtx curSlot 0 false sF5 sFr hFr
  have hSpFr : StackRoom sFr 3604 := hStFr.room_after (need := 3604) hSpF5
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) h with ⟨availCap, hAv, h⟩
  have hAvNat : availCap.toNat = freeCap.toNat + legLock.toNat := by
    have := (checkedAdd64_ok_iff _ _ _ _ _).mp hAv
    rw [this.2.1]; exact u64_add_toNat_noWrap this.1
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) h with ⟨eq, hEqA, h⟩
  have hEqNat : eq.toNat = freeCap.toNat + legLock.toNat + posPnl.toNat := by
    have := (checkedAdd64_ok_iff _ _ _ _ _).mp hEqA
    rw [this.2.1, u64_add_toNat_noWrap this.1, hAvNat]
  rcases bind_require_ok h with ⟨hTrigB, h⟩
  have hTrig : 0 < shortfall.toNat ∨ eq.toNat < legMm.toNat := by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hTrigB
    exact hTrigB.elim (fun h1 => Or.inl (UInt64.lt_iff_toNat_lt.mp h1))
      (fun h2 => Or.inr (UInt64.lt_iff_toNat_lt.mp h2))
  rcases bind_require_ok h with ⟨hS1aB, h⟩
  have hS1a : mode = 1 ∨ 0 < shortfall.toNat := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hS1aB
    exact hS1aB.elim Or.inl (fun h2 => Or.inr (UInt64.lt_iff_toNat_lt.mp h2))
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  let markP := sFr.readU64 (mData + MktOff.markPrice)
  let adlSide := sFr.readU64 (mData + if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
  rw [bind_ok_iff] at h; rcases h with ⟨closeEff, sM3, hCE, h⟩
  have hCEs := Math.mulDiv64_ok_spec rawClose adlSide ADL_ONE closeEff sFr sM3 (by have := hSpFr.1; omega) hCE
  have hMetaM3 := mulDiv64_meta _ _ _ _ _ _ hCE
  have hAccM3 : AccMemUnchanged sFr sM3 := fun x hx => hCEs.2.2.2 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by have := hSpFr.2; omega)))
  have hStM3 : StackStep sFr sM3 8 := stackStep_of_sp_eq_or_sub8 (by have := hSpFr.1; have : (8 : UInt64).toNat = 8 := rfl; omega) hCEs.2.2.1
  have hSpM3 : StackRoom sM3 3596 := hStM3.room_after (need := 3596) hSpFr
  rw [bind_ok_iff] at h; rcases h with ⟨notional, sM4, hNot, h⟩
  have hNots := Math.mulDiv64Ceil_ok_spec closeEff markP POS_SCALE notional sM3 sM4 (by have := hSpM3.1; omega) hNot
  have hMetaM4 := mulDiv64Ceil_meta _ _ _ _ _ _ hNot
  have hAccM4 : AccMemUnchanged sM3 sM4 := fun x hx => hNots.2.2.2 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by have := hSpM3.2; omega)))
  have hStM4 : StackStep sM3 sM4 8 := stackStep_of_sp_eq_or_sub8 (by have := hSpM3.1; have : (8 : UInt64).toNat = 8 := rfl; omega) hNots.2.2.1
  have hSpM4 : StackRoom sM4 3588 := hStM4.room_after (need := 3588) hSpM3
  have h := bind_loadU64_ok h
  let liqFeeBps := sM4.readU64 (mData + MktOff.liqFeeBps)
  rw [bind_ok_iff] at h; rcases h with ⟨maxFee, sM5, hMF, h⟩
  have hMFs := Math.mulDiv64_ok_spec notional liqFeeBps BPS_DEN maxFee sM4 sM5 (by have := hSpM4.1; omega) hMF
  have hMetaM5 := mulDiv64_meta _ _ _ _ _ _ hMF
  have hAccM5 : AccMemUnchanged sM4 sM5 := fun x hx => hMFs.2.2.2 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by have := hSpM4.2; omega)))
  have hStM5 : StackStep sM4 sM5 8 := stackStep_of_sp_eq_or_sub8 (by have := hSpM4.1; have : (8 : UInt64).toNat = 8 := rfl; omega) hMFs.2.2.1
  have hSpM5 : StackRoom sM5 3580 := hStM5.room_after (need := 3580) hSpM4
  let deficit := if legMm > eq then legMm - eq else 0
  let feeFloor := maxFee >>> 2
  let targetFee := if shortfall > 0 then maxFee else (let g := if deficit > feeFloor then deficit else feeFloor; if g < maxFee then g else maxFee)
  let liqFee := if targetFee < availCap then targetFee else availCap
  have hRemEx : ∃ sPreFee : SvmState,
      AccMemUnchanged sM5 sPreFee ∧ StackStep sM5 sPreFee 24 ∧ SvmMetaEq sM5 sPreFee ∧
      liqAfterRemProg n dex mkt pfl liqTok mint vaultPda tokProg progId curSlot slotIdx
        (sClk.readU64 (mData + MktOff.marketId)) rawClose remRaw freeCap legLock liqFee shortfall freshCtx mode side sPreFee = .ok () sPost := by
    rcases ite_sol_cases h with ha | hb
    · have ha := bind_loadU64_ok ha; have ha := bind_loadU64_ok ha
      rw [bind_ok_iff] at ha; rcases ha with ⟨remEff, sR1, hRE, ha⟩
      have hREs := Math.mulDiv64_ok_spec remRaw adlSide ADL_ONE remEff sM5 sR1 (by have := hSpM5.1; omega) hRE
      have hAccR1 : AccMemUnchanged sM5 sR1 := fun x hx => hREs.2.2.2 x (Or.inr (UInt64.le_iff_toNat_le.mpr (by have := hSpM5.2; omega)))
      have hStR1 : StackStep sM5 sR1 8 := stackStep_of_sp_eq_or_sub8 (by have := hSpM5.1; have : (8 : UInt64).toNat = 8 := rfl; omega) hREs.2.2.1
      have hSpR1 : StackRoom sR1 3572 := hStR1.room_after (need := 3572) hSpM5
      rw [bind_ok_iff] at ha; rcases ha with ⟨remMm, sR2, hRM, ha⟩
      have ⟨_, hAccR2, hStR2⟩ := computeMarginWithFloor_spec remEff markP _ _ remMm sR1 sR2 (hSpR1.mono (by omega)) hRM
      rcases bind_pureM_ok (PureM.checkedAdd64 _ _) ha with ⟨_, _, ha⟩
      rcases bind_require_ok ha with ⟨_, ha⟩
      exact ⟨sR2, hAccR1.trans hAccR2, hStR1.trans hStR2,
        (mulDiv64_meta _ _ _ _ _ _ hRE).trans (computeMarginWithFloor_meta _ _ _ _ _ _ _ hRM), ha⟩
    · exact ⟨sM5, AccMemUnchanged.refl _, StackStep.refl _ _, SvmMetaEq.refl _, hb⟩
  rcases hRemEx with ⟨sPreFee, hRemAcc, hRemSt, hRemMeta, hAfterRem⟩
  have hRemSpec : AccMemUnchanged sM5 sPreFee ∧ StackStep sM5 sPreFee 24 ∧ SvmMetaEq sM5 sPreFee :=
    ⟨hRemAcc, hRemSt, hRemMeta⟩
  have hDefNat : deficit.toNat = legMm.toNat - eq.toNat := by
    dsimp only [deficit]; split
    · next hgt => exact u64_sub_toNat_noWrap (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hgt))
    · next hng =>
      have := Nat.le_of_not_lt fun hlt => hng (UInt64.lt_iff_toNat_lt.mpr hlt)
      have : (0 : UInt64).toNat = 0 := rfl; omega
  have hFloorNat : feeFloor.toNat = maxFee.toNat / 4 := by
    dsimp only [feeFloor]; rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have hTgtNat : targetFee.toNat = if 0 < shortfall.toNat then maxFee.toNat
      else min maxFee.toNat (max (legMm.toNat - eq.toNat) (maxFee.toNat / 4)) := by
    dsimp only [targetFee]
    by_cases hsf : 0 < shortfall.toNat
    · have hsfU : shortfall > 0 := UInt64.lt_iff_toNat_lt.mpr hsf
      simp only [hsf, hsfU, ↓reduceIte]
    · have hsfU : ¬ (shortfall > 0) := fun h => hsf (UInt64.lt_iff_toNat_lt.mp h)
      simp only [hsf, hsfU, ↓reduceIte]
      by_cases hdg : deficit > feeFloor
      · have hdgN : feeFloor.toNat < deficit.toNat := UInt64.lt_iff_toNat_lt.mp hdg
        simp only [hdg, ↓reduceIte]; split
        · next hlt => have := UInt64.lt_iff_toNat_lt.mp hlt; omega
        · next hnl => have := Nat.le_of_not_lt fun h => hnl (UInt64.lt_iff_toNat_lt.mpr h); omega
      · have hdgN : deficit.toNat ≤ feeFloor.toNat := Nat.le_of_not_lt fun h => hdg (UInt64.lt_iff_toNat_lt.mpr h)
        simp only [hdg, ↓reduceIte]; split
        · next hlt => have := UInt64.lt_iff_toNat_lt.mp hlt; omega
        · next hnl => have := Nat.le_of_not_lt fun h => hnl (UInt64.lt_iff_toNat_lt.mpr h); omega
  have hLiqFeeNat : liqFee.toNat = min targetFee.toNat (freeCap.toNat + legLock.toNat) := by
    dsimp only [liqFee]; split
    · next hlt => have := UInt64.lt_iff_toNat_lt.mp hlt; rw [hAvNat] at this; omega
    · next hnl => have := Nat.le_of_not_lt fun h => hnl (UInt64.lt_iff_toNat_lt.mpr h); rw [hAvNat] at this ⊢; omega
  let liqObj : CompiledLiqTriggerAndFee :=
    ⟨mode, rawClose.toNat, adlSide.toNat, markP.toNat, liqFeeBps.toNat,
     freeCap.toNat, legLock.toNat, posPnl.toNat, legMm.toNat, shortfall.toNat, liqFee.toNat⟩
  have hLiqValid : (mode = 1 → shortfall = 0) → liqObj.valid := fun hM1Sf0 => by
    unfold CompiledLiqTriggerAndFee.valid; dsimp only [liqObj]
    have hCEq : mulDivNat rawClose.toNat adlSide.toNat ADL_ONE.toNat = closeEff.toNat := by
      unfold mulDivNat; exact hCEs.2.1.symm
    have hNotEq : mulDivCeilNat closeEff.toNat markP.toNat POS_SCALE.toNat = notional.toNat := by
      unfold mulDivCeilNat; rw [hNots.2.1]; congr 1
    have hMaxEq : mulDivNat notional.toNat liqFeeBps.toNat BPS_DEN.toNat = maxFee.toNat := by
      unfold mulDivNat; exact hMFs.2.1.symm
    rw [hCEq, hNotEq, hMaxEq, ← hEqNat]
    refine ⟨hMode01, hTrig, hS1a, fun h1 => by rw [hM1Sf0 h1]; rfl, by rw [hLiqFeeNat, hTgtNat], ?_, ?_⟩
    · rw [hLiqFeeNat, hTgtNat]; split <;> omega
    · rw [hLiqFeeNat]; omega
  have hAccAll : AccMemUnchanged sSet sPreFee :=
    (((((hAccM2.trans hAccF5).trans hAccFr).trans hAccM3).trans hAccM4).trans hAccM5).trans hRemSpec.1
  have hStAll : StackStep sClk sPreFee 400 :=
    stackStep_mono (((((((hSetSpec.2.1.trans hStM2).trans hStF5).trans hStFr).trans hStM3).trans hStM4).trans hStM5).trans hRemSpec.2.1) (by omega)
  have hMetaAll : SvmMetaEq sClk sPreFee :=
    ((((((hMetaSet.trans hMetaM2).trans hMetaF5).trans hMetaFr).trans hMetaM3).trans hMetaM4).trans hMetaM5).trans hRemSpec.2.2
  exact ⟨sSet, sPreFee, shortfall, freeCap, legLock, legMm, posPnl, rawClose, remRaw, liqFee, freshCtx, liqObj,
    hSet, hAccAll, hStAll, hMetaAll, rfl, rfl, hRawClosePos.1, hRawClosePos.2, rfl,
    by rw [hLiqFeeNat]; omega, hS1a, rfl, rfl, rfl, hLiqValid, hAfterRem⟩

/-- Op 12 Step 2 (lines 1799–1812): peels optional liquidation fee debit + PDA-signed SPL
    `tokenTransferCheckedSigned` (`vaultPda → liqTok`). -/
private abbrev LiqFeeFrame (dex pfl liqTok vaultPda : AccountView) (slotIdx liqFee : UInt64)
    (sPreFee sFee : SvmState) : Prop :=
  ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
    ¬ inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x →
    ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x →
    ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x →
    ¬ inSpan (AccountView.dataPtr pfl + PflOff.totalLockedMm) 8 x →
    ¬ inSpan (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm) 8 x →
    (0 < liqFee.toNat →
      ¬ inSpan (AccountView.dataPtr vaultPda + 64) 65 x ∧
      ¬ inSpan (AccountView.dataPtr liqTok + 64) 8 x ∧
      ¬ inSpan (vaultPda + ABI.accLamportsOffset) 8 x ∧
      ¬ inSpan (liqTok + ABI.accLamportsOffset) 8 x) →
    sFee.mem x = sPreFee.mem x

private abbrev LiqFeeSpl (dex pfl liqTok vaultPda : AccountView) (slotIdx liqFee : UInt64)
    (sPreFee sFee : SvmState) : Prop :=
  0 < liqFee.toNat →
    accOwner sPreFee vaultPda = splTokenProgId ∧
    accOwner sPreFee liqTok = splTokenProgId ∧
    sPreFee.readU64 (vaultPda + ABI.accDataLenOffset) = 165 ∧
    sPreFee.readU64 (liqTok + ABI.accDataLenOffset) = 165 ∧
    sPreFee.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0 ∧
    sPreFee.mem (liqTok + ABI.accIsWritableOffset) ≠ 0 ∧
    (sPreFee.mem (vaultPda + ABI.accIsSignerOffset) ≠ 0 ∨
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey sPreFee dex)
        (sPreFee.readU8 (AccountView.dataPtr dex + DexOff.vaultBump)))
        sPreFee.callerProgramId = pubkeyToBytes (accKey sPreFee vaultPda)) ∧
    liqFee.toNat ≤ (sPreFee.readU64 (AccountView.dataPtr vaultPda + 64)).toNat ∧
    (sPreFee.readU64 (AccountView.dataPtr liqTok + 64)).toNat + liqFee.toNat < 2 ^ 64 ∧
    sFee.readU64 (AccountView.dataPtr vaultPda + 64) =
      sPreFee.readU64 (AccountView.dataPtr vaultPda + 64) - liqFee ∧
    sFee.readU64 (AccountView.dataPtr liqTok + 64) =
      sPreFee.readU64 (AccountView.dataPtr liqTok + 64) + liqFee ∧
    (sPreFee.readU32 (AccountView.dataPtr vaultPda + 72) = 0 →
      ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x →
        ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x →
        ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x →
        ¬ inSpan (AccountView.dataPtr pfl + PflOff.totalLockedMm) 8 x →
        ¬ inSpan (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm) 8 x →
        ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x →
        ¬ inSpan (AccountView.dataPtr liqTok + 64) 8 x →
        ¬ inSpan (vaultPda + ABI.accLamportsOffset) 8 x →
        ¬ inSpan (liqTok + ABI.accLamportsOffset) 8 x →
        sFee.mem x = sPreFee.mem x)

private abbrev LiqMode0TailW (mData fData slotIdx : Ptr) (x : UInt64) : Prop :=
  inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨
  inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨
  inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x ∨
  inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (mData + MktOff.deficitMode) 1 x ∨
  inSpan (fData + PflOff.legCount) 1 x ∨ inSpan (fData + PflOff.capital) 8 x ∨
  inSpan (fData + PflOff.totalLockedMm) 8 x ∨ inSpan (fData + PflOff.totalMm) 8 x ∨
  inSpan (fData + PflOff.totalIm) 8 x ∨ inSpan (Program.legPtrAt fData slotIdx) PflOff.legStride x

private theorem liq_fee_block_spec
    (dex pfl liqTok mint vaultPda tokProg : AccountView)
    (slotIdx freeCap legLock liqFee : UInt64)
    (sPreFee sFee : SvmState)
    (hdV : DexPtrValid (AccountView.dataPtr dex))
    (hfV : PflPtrValid (AccountView.dataPtr pfl))
    (hDexLo : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr dex).toNat)
    (hPflLo : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr pfl).toNat)
    (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hDisjDF : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pfl) PflOff.size)
    (hDisjD_S : spansDisjoint (AccountView.dataPtr dex) DexOff.size vaultPda (88 + SPL_TOKEN_SIZE))
    (hDisjD_L : spansDisjoint (AccountView.dataPtr dex) DexOff.size liqTok (88 + SPL_TOKEN_SIZE))
    (hDisjF_S : spansDisjoint (AccountView.dataPtr pfl) PflOff.size vaultPda (88 + SPL_TOKEN_SIZE))
    (hDisjF_L : spansDisjoint (AccountView.dataPtr pfl) PflOff.size liqTok (88 + SPL_TOKEN_SIZE))
    (hDisjD_K : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.keyPtr dex) 32)
    (hDisjF_K : spansDisjoint (AccountView.dataPtr pfl) PflOff.size (AccountView.keyPtr dex) 32)
    (hDisjD_T : spansDisjoint (AccountView.dataPtr dex) DexOff.size tokProg 88)
    (hDisjF_T : spansDisjoint (AccountView.dataPtr pfl) PflOff.size tokProg 88)
    (hSp : StackRoom sPreFee 500)
    (hCpi : sPreFee.cpiHandler = defaultCpiHandler)
    (hTok : accKey sPreFee tokProg = splTokenProgId)
    (hVaultNeLiq : accKey sPreFee vaultPda ≠ accKey sPreFee liqTok)
    (hVaultOk : ACC_MEM_LO.toNat ≤ vaultPda.toNat ∧ vaultPda.toNat + 88 + SPL_TOKEN_SIZE.toNat < 2 ^ 64)
    (hLiqTokOk : ACC_MEM_LO.toNat ≤ liqTok.toNat ∧ liqTok.toNat + 88 + SPL_TOKEN_SIZE.toNat < 2 ^ 64)
    (hTokOk : ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 < 2 ^ 64)
    (hDexKeyOk : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr dex).toNat ∧ (AccountView.keyPtr dex).toNat + 32 ≤ 2 ^ 64)
    (hSrcDstDisj : vaultPda.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ liqTok.toNat ∨
                   liqTok.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ vaultPda.toNat)
    (hFreeEq : freeCap = sPreFee.readU64 (AccountView.dataPtr pfl + PflOff.capital))
    (hLockEq : legLock = sPreFee.readU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm))
    (hFeeLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (hFeeBlk : liqFeeProg dex pfl liqTok mint vaultPda tokProg slotIdx freeCap legLock liqFee sPreFee = .ok () sFee) :
    let dData := AccountView.dataPtr dex
    let fData := AccountView.dataPtr pfl
    let lp := Program.legPtrAt fData slotIdx
    StackStep sPreFee sFee 448 ∧
    (sFee.readU64 (dData + DexOff.totalCapital)).toNat + liqFee.toNat =
      (sPreFee.readU64 (dData + DexOff.totalCapital)).toNat ∧
    (sFee.readU64 (dData + DexOff.vaultBalance)).toNat + liqFee.toNat =
      (sPreFee.readU64 (dData + DexOff.vaultBalance)).toNat ∧
    (sPreFee.readU64 (fData + PflOff.totalLockedMm)).toNat - (sPreFee.readU64 (lp + LegOff.lockedMm)).toNat ≤
      (sFee.readU64 (fData + PflOff.totalLockedMm)).toNat - (sFee.readU64 (lp + LegOff.lockedMm)).toNat ∧
    LiqFeeFrame dex pfl liqTok vaultPda slotIdx liqFee sPreFee sFee ∧
    LiqFeeSpl dex pfl liqTok vaultPda slotIdx liqFee sPreFee sFee := by
  unfold liqFeeProg at hFeeBlk
  dsimp only at hFeeBlk ⊢
  let dData := AccountView.dataPtr dex; let fData := AccountView.dataPtr pfl
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hfV.1, by dsimp only [fData]; have := hfV.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hfV hSlotLt
  have hNW_D := fun o hf' => (hdV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_F := fun o hf' => (hfV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := (hLpV.off_noWrap (off := LegOff.lockedMm) (w := 8) (by decide) (by decide)).2.1
  by_cases hPos : liqFee > 0
  · simp only [hPos, ↓reduceIte] at hFeeBlk
    have hPosN : 0 < liqFee.toNat := UInt64.lt_iff_toNat_lt.mp hPos
    let feeFree := if liqFee < freeCap then liqFee else freeCap
    let feeLock := liqFee - feeFree
    have hFFLe : feeFree.toNat ≤ freeCap.toNat ∧ feeFree.toNat ≤ liqFee.toNat := by
      dsimp only [feeFree]; split
      · next hlt => have := UInt64.lt_iff_toNat_lt.mp hlt; omega
      · next hnl => have := Nat.le_of_not_lt fun h => hnl (UInt64.lt_iff_toNat_lt.mpr h); omega
    have hFLNat : feeLock.toNat = liqFee.toNat - feeFree.toNat := u64_sub_toNat_noWrap hFFLe.2
    have hFLLe : feeLock.toNat ≤ legLock.toNat := by
      dsimp only [feeFree] at hFFLe hFLNat; split at hFLNat
      · next hlt => omega
      · next hnl => omega
    have hS1Ex : ∃ s1 : SvmState,
        memEqOutside s1.mem sPreFee.mem (inSpan (fData + PflOff.capital) 8) ∧
        s1.stackSp = sPreFee.stackSp ∧ SvmMetaEq sPreFee s1 ∧
        (do
          if feeLock > 0 then
            storeU64 lp LegOff.lockedMm (legLock - feeLock)
            Program.subU64At fData PflOff.totalLockedMm feeLock
          Program.subU64At dData DexOff.totalCapital liqFee
          Program.subU64At dData DexOff.vaultBalance liqFee
          let dec  ← loadU8 dData DexOff.decimals
          let bump ← loadU8 dData DexOff.vaultBump
          CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec
            TAG_DEX_VAULT (AccountView.keyPtr dex) bump) s1 = .ok () sFee := by
      rcases ite_sol_cases hFeeBlk with ha | hb
      · rw [bind_ok_iff] at ha; rcases ha with ⟨_, s1, hSt, ha⟩; rw [storeU64_ok_iff] at hSt; subst s1
        exact ⟨_, fun x hx => mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.capital (by decide)) hx, rfl, ⟨rfl, rfl, rfl⟩, ha⟩
      · exact ⟨sPreFee, memEqOutside_refl _ _, rfl, SvmMetaEq.refl _, hb⟩
    rcases hS1Ex with ⟨s1, h1Mem, h1Sp, h1Meta, h⟩
    have h1Spec : memEqOutside s1.mem sPreFee.mem (inSpan (fData + PflOff.capital) 8) ∧
        s1.stackSp = sPreFee.stackSp ∧ SvmMetaEq sPreFee s1 := ⟨h1Mem, h1Sp, h1Meta⟩
    have hS2Ex : ∃ s2 : SvmState,
        memEqOutside s2.mem s1.mem (fun x => inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x) ∧
        s2.stackSp = s1.stackSp ∧ SvmMetaEq s1 s2 ∧
        (sPreFee.readU64 (fData + PflOff.totalLockedMm)).toNat - (sPreFee.readU64 (lp + LegOff.lockedMm)).toNat ≤
          (s2.readU64 (fData + PflOff.totalLockedMm)).toNat - (s2.readU64 (lp + LegOff.lockedMm)).toNat ∧
        (do
          Program.subU64At dData DexOff.totalCapital liqFee
          Program.subU64At dData DexOff.vaultBalance liqFee
          let dec  ← loadU8 dData DexOff.decimals
          let bump ← loadU8 dData DexOff.vaultBump
          CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec
            TAG_DEX_VAULT (AccountView.keyPtr dex) bump) s2 = .ok () sFee := by
      have hTot1 : s1.readU64 (fData + PflOff.totalLockedMm) = sPreFee.readU64 (fData + PflOff.totalLockedMm) :=
        readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
          h1Spec.1 x (spanValid_field_disj hfV (by decide) (by decide) (by decide) hx)
      have hLeg1 : s1.readU64 (lp + LegOff.lockedMm) = sPreFee.readU64 (lp + LegOff.lockedMm) :=
        readU64_eq_of_memEqRange hNW_L fun x hx =>
          h1Spec.1 x (fun hc => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hc))
      rcases ite_sol_cases h with ha | hb
      · rw [bind_ok_iff] at ha; rcases ha with ⟨_, s2a, hStL, ha⟩; rw [storeU64_ok_iff] at hStL; subst s2a
        rw [bind_ok_iff] at ha; rcases ha with ⟨_, s2, hSubT, ha⟩
        have ⟨hMT, hSpT, hTotEq⟩ := subU64At_step hfV (by decide) hSubT
        have hMetaT := subU64At_meta hSubT
        have hTot2a : (s1.writeU64 (lp + LegOff.lockedMm) (legLock - feeLock)).readU64 (fData + PflOff.totalLockedMm) =
            s1.readU64 (fData + PflOff.totalLockedMm) :=
          readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
            mem_writeU64_outside_span s1 _ x _ hNW_L fun hxL =>
              not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxL) (hHdrV.inSpan_sub (by decide) hx)
        rw [hTot2a, hTot1] at hTotEq
        have hLeg2 : s2.readU64 (lp + LegOff.lockedMm) = legLock - feeLock := by
          rw [readU64_eq_of_memEqRange hNW_L fun x hx =>
                hMT x (fun hc => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx) (hHdrV.inSpan_sub (by decide) hc)),
              SvmState.readU64_writeU64_same]
        refine ⟨s2, fun x hx => by
            rw [hMT x (fun h => hx (Or.inr h)),
                mem_writeU64_outside_span s1 _ x _ hNW_L (fun h => hx (Or.inl h))],
          hSpT, hMetaT, ?_, ha⟩
        rw [hLeg2, ← hLockEq, u64_sub_toNat_noWrap hFLLe]
        have hTotN : (s2.readU64 (fData + PflOff.totalLockedMm)).toNat + feeLock.toNat =
            (sPreFee.readU64 (fData + PflOff.totalLockedMm)).toNat := hTotEq
        omega
      · exact ⟨s1, memEqOutside_refl _ _, rfl, SvmMetaEq.refl _, by rw [hTot1, hLeg1]; exact Nat.le_refl _, hb⟩
    rcases hS2Ex with ⟨s2, h2Mem, h2Sp, h2Meta, h2Lock, h⟩
    have h2Spec : memEqOutside s2.mem s1.mem (fun x => inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x) ∧
        s2.stackSp = s1.stackSp ∧ SvmMetaEq s1 s2 ∧
        (sPreFee.readU64 (fData + PflOff.totalLockedMm)).toNat - (sPreFee.readU64 (lp + LegOff.lockedMm)).toNat ≤
          (s2.readU64 (fData + PflOff.totalLockedMm)).toNat - (s2.readU64 (lp + LegOff.lockedMm)).toNat :=
      ⟨h2Mem, h2Sp, h2Meta, h2Lock⟩
    rw [bind_ok_iff] at h; rcases h with ⟨_, s3, hSubC, h⟩
    have ⟨hMC, hSpC, hDC3⟩ := subU64At_step hdV (by decide) hSubC
    have hMeta3 := subU64At_meta hSubC
    rw [bind_ok_iff] at h; rcases h with ⟨_, s4, hSubV, h⟩
    have ⟨hMV, hSpV, hDV4⟩ := subU64At_step hdV (by decide) hSubV
    have hMeta4 := subU64At_meta hSubV
    have h := bind_loadU8_ok h; have h := bind_loadU8_ok h
    have hS4Out : memEqOutside s4.mem sPreFee.mem (fun x =>
        inSpan (dData + DexOff.totalCapital) 8 x ∨ inSpan (dData + DexOff.vaultBalance) 8 x ∨
        inSpan (fData + PflOff.capital) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨
        inSpan (lp + LegOff.lockedMm) 8 x) := fun x hx => by
      rw [hMV x (fun h => hx (Or.inr (Or.inl h))),
          hMC x (fun h => hx (Or.inl h)),
          h2Spec.1 x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inr h)))); exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
          h1Spec.1 x (fun h => hx (Or.inr (Or.inr (Or.inl h))))]
    have hInS4_sub : ∀ x, (inSpan (dData + DexOff.totalCapital) 8 x ∨ inSpan (dData + DexOff.vaultBalance) 8 x ∨
        inSpan (fData + PflOff.capital) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨
        inSpan (lp + LegOff.lockedMm) 8 x) → inSpan dData DexOff.size x ∨ inSpan fData PflOff.size x := by
      intro x hx; rcases hx with h | h | h | h | h
      · exact Or.inl (hdV.inSpan_sub (by decide) h)
      · exact Or.inl (hdV.inSpan_sub (by decide) h)
      · exact Or.inr (hfV.inSpan_sub (by decide) h)
      · exact Or.inr (hfV.inSpan_sub (by decide) h)
      · exact Or.inr (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h))
    have hS4AgreeSpan : ∀ (p w : UInt64),
        spansDisjoint dData DexOff.size p w → spansDisjoint fData PflOff.size p w →
        ∀ x, inSpan p w x → s4.mem x = sPreFee.mem x := fun p w hD hF x hx =>
      hS4Out x fun hin => (hInS4_sub x hin).elim (fun hd => not_inSpan_of_spansDisjoint hD hx hd) (fun hf => not_inSpan_of_spansDisjoint hF hx hf)
    have hSp4 : s4.stackSp = sPreFee.stackSp := hSpV.trans (hSpC.trans (h2Spec.2.1.trans h1Spec.2.1))
    have hMeta4All : SvmMetaEq sPreFee s4 := ((h1Spec.2.2.trans h2Spec.2.2.1).trans hMeta3).trans hMeta4
    have hS4Tok : accKey s4 tokProg = splTokenProgId := by
      have hK := keyPtr_toNat_of_lt (a := tokProg) (by omega)
      have hSub : ∀ x, inSpanNat (AccountView.keyPtr tokProg) 32 x → inSpan tokProg 88 x := fun x hx =>
        ⟨by unfold inSpanNat at hx; omega, by unfold inSpanNat at hx; have : (88 : UInt64).toNat = 88 := rfl; omega⟩
      unfold accKey; rw [readPubkey_eq_of_mem_agree (s2 := sPreFee) (by rw [hK]; omega)
        (fun x hx => hS4AgreeSpan tokProg 88 hDisjD_T hDisjF_T x (hSub x hx))]; exact hTok
    have hS4VaultK : accKey s4 vaultPda = accKey sPreFee vaultPda := by
      have hK := keyPtr_toNat_of_lt (a := vaultPda) (by omega)
      have h253 : (88 + SPL_TOKEN_SIZE).toNat = 253 := by decide
      have hSub : ∀ x, inSpanNat (AccountView.keyPtr vaultPda) 32 x → inSpan vaultPda (88 + SPL_TOKEN_SIZE) x := fun x hx =>
        ⟨by unfold inSpanNat at hx; omega, by unfold inSpanNat at hx; omega⟩
      unfold accKey; exact readPubkey_eq_of_mem_agree (by rw [hK]; omega)
        (fun x hx => hS4AgreeSpan vaultPda (88 + SPL_TOKEN_SIZE) hDisjD_S hDisjF_S x (hSub x hx))
    have hS4LiqK : accKey s4 liqTok = accKey sPreFee liqTok := by
      have hK := keyPtr_toNat_of_lt (a := liqTok) (by omega)
      have h253 : (88 + SPL_TOKEN_SIZE).toNat = 253 := by decide
      have hSub : ∀ x, inSpanNat (AccountView.keyPtr liqTok) 32 x → inSpan liqTok (88 + SPL_TOKEN_SIZE) x := fun x hx =>
        ⟨by unfold inSpanNat at hx; omega, by unfold inSpanNat at hx; omega⟩
      unfold accKey; exact readPubkey_eq_of_mem_agree (by rw [hK]; omega)
        (fun x hx => hS4AgreeSpan liqTok (88 + SPL_TOKEN_SIZE) hDisjD_L hDisjF_L x (hSub x hx))
    have hS4DexK : readPubkey s4 (AccountView.keyPtr dex) = accKey sPreFee dex := by
      unfold accKey; exact readPubkey_eq_of_mem_agree hDexKeyOk.2
        (fun x hx => hS4AgreeSpan (AccountView.keyPtr dex) 32 hDisjD_K hDisjF_K x ⟨hx.1, by have : (32 : UInt64).toNat = 32 := rfl; exact hx.2⟩)
    have hS4Bump : s4.readU8 (dData + DexOff.vaultBump) = sPreFee.readU8 (dData + DexOff.vaultBump) := by
      unfold SvmState.readU8
      exact hS4Out _ fun hin => by
        have hInB : inSpan (dData + DexOff.vaultBump) 1 (dData + DexOff.vaultBump) := ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
        rcases hin with h | h | h | h | h
        · exact spanValid_field_disj hdV (by decide) (by decide) (by decide) hInB h
        · exact spanValid_field_disj hdV (by decide) (by decide) (by decide) hInB h
        · exact not_inSpan_of_spansDisjoint hDisjDF (hfV.inSpan_sub (by decide) h) (hdV.inSpan_sub (by decide) hInB)
        · exact not_inSpan_of_spansDisjoint hDisjDF (hfV.inSpan_sub (by decide) h) (hdV.inSpan_sub (by decide) hInB)
        · exact not_inSpan_of_spansDisjoint hDisjDF (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h)) (hdV.inSpan_sub (by decide) hInB)
    have hCpiSpec := cpi_tokenTransferCheckedSigned_ok tokProg vaultPda mint liqTok vaultPda liqFee
      (s4.readU8 (dData + DexOff.decimals)) TAG_DEX_VAULT (AccountView.keyPtr dex)
      (s4.readU8 (dData + DexOff.vaultBump)) s4 sFee
      (by rw [hSp4]; have := hSp.1; omega) (by rw [hSp4]; exact hSp.2)
      (hMeta4All.1.trans hCpi) hS4Tok (by rw [hS4VaultK, hS4LiqK]; exact hVaultNeLiq)
      hVaultOk hLiqTokOk hTokOk ⟨hVaultOk.1, by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega⟩
      hDexKeyOk hSrcDstDisj h
    rcases hCpiSpec with ⟨_, _, _, hStCpi, hOwnV4, hOwnL4, hDLV4, hDLL4, hWrV4, hWrL4, hSigPda4, _,
      hAmtLe4, hNoOv4, hVAmt', hLAmt', hCpiFrame, hCpiDel0⟩
    have hSpS : SPL_TOKEN_SIZE.toNat = 165 := rfl
    have h253 : (88 + SPL_TOKEN_SIZE).toNat = 253 := by decide
    have hVSub : ∀ (p w : UInt64), vaultPda.toNat ≤ p.toNat → p.toNat + w.toNat ≤ vaultPda.toNat + 253 →
        ∀ x, inSpan p w x → inSpan vaultPda (88 + SPL_TOKEN_SIZE) x := fun p w h1 h2 x hx =>
      ⟨by unfold inSpan at hx; omega, by unfold inSpan at hx; omega⟩
    have hLSub : ∀ (p w : UInt64), liqTok.toNat ≤ p.toNat → p.toNat + w.toNat ≤ liqTok.toNat + 253 →
        ∀ x, inSpan p w x → inSpan liqTok (88 + SPL_TOKEN_SIZE) x := fun p w h1 h2 x hx =>
      ⟨by unfold inSpan at hx; omega, by unfold inSpan at hx; omega⟩
    have hVAgree : ∀ x, inSpan vaultPda (88 + SPL_TOKEN_SIZE) x → s4.mem x = sPreFee.mem x :=
      hS4AgreeSpan vaultPda (88 + SPL_TOKEN_SIZE) hDisjD_S hDisjF_S
    have hLAgree : ∀ x, inSpan liqTok (88 + SPL_TOKEN_SIZE) x → s4.mem x = sPreFee.mem x :=
      hS4AgreeSpan liqTok (88 + SPL_TOKEN_SIZE) hDisjD_L hDisjF_L
    have hVDT := dataPtr_toNat_of_lt (a := vaultPda) (by omega)
    have hLDT := dataPtr_toNat_of_lt (a := liqTok) (by omega)
    have hV64 : (AccountView.dataPtr vaultPda + 64).toNat = vaultPda.toNat + 152 := by
      rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hVDT]; rfl
    have hL64 : (AccountView.dataPtr liqTok + 64).toNat = liqTok.toNat + 152 := by
      rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hLDT]; rfl
    have hVLam : (vaultPda + ABI.accLamportsOffset).toNat = vaultPda.toNat + 72 :=
      u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
    have hLLam : (liqTok + ABI.accLamportsOffset).toNat = liqTok.toNat + 72 :=
      u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
    have hFeeAgreeDF : ∀ x, inSpan dData DexOff.size x ∨ inSpan fData PflOff.size x → sFee.mem x = s4.mem x := by
      intro x hx
      have hxLo : STACK_MEM_HI.toNat ≤ x.toNat := by
        have := stack_le_accLo
        rcases hx with h | h
        · have := h.1; dsimp only [dData] at this; omega
        · have := h.1; dsimp only [fData] at this; omega
      apply hCpiFrame x hxLo
      · intro hV; have := hVSub _ 65 (by rw [hV64]; omega) (by rw [hV64]; have : (65 : UInt64).toNat = 65 := rfl; omega) x hV
        rcases hx with hd | hf
        · exact not_inSpan_of_spansDisjoint hDisjD_S this hd
        · exact not_inSpan_of_spansDisjoint hDisjF_S this hf
      · intro hL; have := hLSub _ 8 (by rw [hL64]; omega) (by rw [hL64]; have : (8 : UInt64).toNat = 8 := rfl; omega) x hL
        rcases hx with hd | hf
        · exact not_inSpan_of_spansDisjoint hDisjD_L this hd
        · exact not_inSpan_of_spansDisjoint hDisjF_L this hf
      · intro hV; have := hVSub _ 8 (by rw [hVLam]; omega) (by rw [hVLam]; have : (8 : UInt64).toNat = 8 := rfl; omega) x hV
        rcases hx with hd | hf
        · exact not_inSpan_of_spansDisjoint hDisjD_S this hd
        · exact not_inSpan_of_spansDisjoint hDisjF_S this hf
      · intro hL; have := hLSub _ 8 (by rw [hLLam]; omega) (by rw [hLLam]; have : (8 : UInt64).toNat = 8 := rfl; omega) x hL
        rcases hx with hd | hf
        · exact not_inSpan_of_spansDisjoint hDisjD_L this hd
        · exact not_inSpan_of_spansDisjoint hDisjF_L this hf
    have hFeeD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → sFee.readU64 (dData + o) = s4.readU64 (dData + o) := fun o hf' =>
      readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hFeeAgreeDF x (Or.inl (hdV.inSpan_sub hf' hx))
    have hFeeF : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → sFee.readU64 (fData + o) = s4.readU64 (fData + o) := fun o hf' =>
      readU64_eq_of_memEqRange (hNW_F o hf') fun x hx => hFeeAgreeDF x (Or.inr (hfV.inSpan_sub hf' hx))
    have hFeeLp : sFee.readU64 (lp + LegOff.lockedMm) = s4.readU64 (lp + LegOff.lockedMm) :=
      readU64_eq_of_memEqRange hNW_L fun x hx => hFeeAgreeDF x (Or.inr (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) hx)))
    have hS4DC : s4.readU64 (dData + DexOff.totalCapital) = s3.readU64 (dData + DexOff.totalCapital) :=
      readU64_eq_of_memEqRange (hNW_D DexOff.totalCapital (by decide)) fun x hx =>
        hMV x (spanValid_field_disj hdV (by decide) (by decide) (by decide) hx)
    have hS2DC : s2.readU64 (dData + DexOff.totalCapital) = sPreFee.readU64 (dData + DexOff.totalCapital) :=
      readU64_eq_of_memEqRange (hNW_D DexOff.totalCapital (by decide)) fun x hx => by
        rw [h2Spec.1 x (by rintro (h | h); exact not_inSpan_of_spansDisjoint hDisjDF (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h)) (hdV.inSpan_sub (by decide) hx); exact spanValid_disj_other_acct hdV hfV (by decide) (by decide) hDisjDF hx h),
            h1Spec.1 x (spanValid_disj_other_acct hdV hfV (by decide) (by decide) hDisjDF hx)]
    have hS3DV : s3.readU64 (dData + DexOff.vaultBalance) = sPreFee.readU64 (dData + DexOff.vaultBalance) :=
      readU64_eq_of_memEqRange (hNW_D DexOff.vaultBalance (by decide)) fun x hx => by
        rw [hMC x (spanValid_field_disj hdV (by decide) (by decide) (by decide) hx),
            h2Spec.1 x (by rintro (h | h); exact not_inSpan_of_spansDisjoint hDisjDF (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h)) (hdV.inSpan_sub (by decide) hx); exact spanValid_disj_other_acct hdV hfV (by decide) (by decide) hDisjDF hx h),
            h1Spec.1 x (spanValid_disj_other_acct hdV hfV (by decide) (by decide) hDisjDF hx)]
    have hS4Tot : s4.readU64 (fData + PflOff.totalLockedMm) = s2.readU64 (fData + PflOff.totalLockedMm) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx => by
        rw [hMV x (spanValid_disj_other_acct hfV hdV (by decide) (by decide) (spansDisjoint_symm hDisjDF) hx),
            hMC x (spanValid_disj_other_acct hfV hdV (by decide) (by decide) (spansDisjoint_symm hDisjDF) hx)]
    have hS4Leg : s4.readU64 (lp + LegOff.lockedMm) = s2.readU64 (lp + LegOff.lockedMm) :=
      readU64_eq_of_memEqRange hNW_L fun x hx => by
        rw [hMV x (fun hd => not_inSpan_of_spansDisjoint hDisjDF (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) hx)) (hdV.inSpan_sub (by decide) hd)),
            hMC x (fun hd => not_inSpan_of_spansDisjoint hDisjDF (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) hx)) (hdV.inSpan_sub (by decide) hd))]
    have hV64Pre : s4.readU64 (AccountView.dataPtr vaultPda + 64) = sPreFee.readU64 (AccountView.dataPtr vaultPda + 64) :=
      readU64_eq_of_memEqRange (by rw [hV64]; omega) fun x hx =>
        hVAgree x (hVSub _ 8 (by rw [hV64]; omega) (by rw [hV64]; have : (8 : UInt64).toNat = 8 := rfl; omega) x hx)
    have hL64Pre : s4.readU64 (AccountView.dataPtr liqTok + 64) = sPreFee.readU64 (AccountView.dataPtr liqTok + 64) :=
      readU64_eq_of_memEqRange (by rw [hL64]; omega) fun x hx =>
        hLAgree x (hLSub _ 8 (by rw [hL64]; omega) (by rw [hL64]; have : (8 : UInt64).toNat = 8 := rfl; omega) x hx)
    have hVDelPre : s4.readU32 (AccountView.dataPtr vaultPda + 72) = sPreFee.readU32 (AccountView.dataPtr vaultPda + 72) := by
      have hV72 : (AccountView.dataPtr vaultPda + 72).toNat = vaultPda.toNat + 160 := by
        rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega), hVDT]; rfl
      exact readU32_eq_of_mem_agree (by rw [hV72]; omega) fun x hx =>
        hVAgree x (hVSub _ 4 (by rw [hV72]; omega) (by rw [hV72]; have : (4 : UInt64).toNat = 4 := rfl; omega) x ⟨hx.1, by have : (4 : UInt64).toNat = 4 := rfl; exact hx.2⟩)
    refine ⟨by unfold StackStep at hStCpi ⊢; rw [hSp4] at hStCpi; exact hStCpi,
      by rw [hFeeD DexOff.totalCapital (by decide), hS4DC, ← hS2DC]; exact hDC3,
      by rw [hFeeD DexOff.vaultBalance (by decide), ← hS3DV]; exact hDV4,
      by rw [hFeeF PflOff.totalLockedMm (by decide), hFeeLp, hS4Tot, hS4Leg]; exact h2Spec.2.2.2,
      fun x hxLo h1 h2 h3 h4 h5 h6 => ?_, fun _ => ?_⟩
    · have ⟨hV1, hL1, hVL1, hLL1⟩ := h6 hPosN
      rw [hCpiFrame x hxLo hV1 hL1 hVL1 hLL1,
          hS4Out x (by rintro (h | h | h | h | h); exact h1 h; exact h2 h; exact h3 h; exact h4 h; exact h5 h)]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [← hV64Pre]; exact hAmtLe4, by rw [← hL64Pre]; exact hNoOv4,
        by rw [hVAmt', hV64Pre], by rw [hLAmt', hL64Pre], fun hDel0 x hxLo h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_⟩
      · have hO := ownerPtr_toNat_of_lt (a := vaultPda) (by omega)
        rw [← hOwnV4]; unfold accOwner; symm
        exact readPubkey_eq_of_mem_agree (by rw [hO]; omega) fun x hx =>
          hVAgree x (hVSub _ 32 (by rw [hO]; omega) (by rw [hO]; have : (32 : UInt64).toNat = 32 := rfl; omega) x ⟨hx.1, by have : (32 : UInt64).toNat = 32 := rfl; exact hx.2⟩)
      · have hO := ownerPtr_toNat_of_lt (a := liqTok) (by omega)
        rw [← hOwnL4]; unfold accOwner; symm
        exact readPubkey_eq_of_mem_agree (by rw [hO]; omega) fun x hx =>
          hLAgree x (hLSub _ 32 (by rw [hO]; omega) (by rw [hO]; have : (32 : UInt64).toNat = 32 := rfl; omega) x ⟨hx.1, by have : (32 : UInt64).toNat = 32 := rfl; exact hx.2⟩)
      · have h80 : (vaultPda + ABI.accDataLenOffset).toNat = vaultPda.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
        rw [← hDLV4]; symm
        exact readU64_eq_of_mem_agree (by rw [h80]; omega) fun x hx =>
          hVAgree x (hVSub _ 8 (by rw [h80]; omega) (by rw [h80]; have : (8 : UInt64).toNat = 8 := rfl; omega) x ⟨hx.1, by have : (8 : UInt64).toNat = 8 := rfl; exact hx.2⟩)
      · have h80 : (liqTok + ABI.accDataLenOffset).toNat = liqTok.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
        rw [← hDLL4]; symm
        exact readU64_eq_of_mem_agree (by rw [h80]; omega) fun x hx =>
          hLAgree x (hLSub _ 8 (by rw [h80]; omega) (by rw [h80]; have : (8 : UInt64).toNat = 8 := rfl; omega) x ⟨hx.1, by have : (8 : UInt64).toNat = 8 := rfl; exact hx.2⟩)
      · have h2 : (vaultPda + ABI.accIsWritableOffset).toNat = vaultPda.toNat + 2 := u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)
        rw [← hVAgree _ (hVSub _ _ (by rw [h2]; omega) (by rw [h2]; have : (1 : UInt64).toNat = 1 := rfl; omega) _ (inSpan_self_one _))]; exact hWrV4
      · have h2 : (liqTok + ABI.accIsWritableOffset).toNat = liqTok.toNat + 2 := u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)
        rw [← hLAgree _ (hLSub _ _ (by rw [h2]; omega) (by rw [h2]; have : (1 : UInt64).toNat = 1 := rfl; omega) _ (inSpan_self_one _))]; exact hWrL4
      · rcases hSigPda4 with hS | hP
        · left; have h1 : (vaultPda + ABI.accIsSignerOffset).toNat = vaultPda.toNat + 1 := u64_add_toNat_noWrap (by have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)
          rw [← hVAgree _ (hVSub _ _ (by rw [h1]; omega) (by rw [h1]; have : (1 : UInt64).toNat = 1 := rfl; omega) _ (inSpan_self_one _))]; exact hS
        · right; rw [hS4DexK, hS4Bump, hMeta4All.2.1, hS4VaultK] at hP; exact hP
      · rw [(hCpiDel0 (hVDelPre.trans hDel0)).2 x hxLo h6 h7 h8 h9,
            hS4Out x (by rintro (h | h | h | h | h); exact h1 h; exact h2 h; exact h3 h; exact h4 h; exact h5 h)]
  · simp only [hPos, ↓reduceIte, pure_ok_iff] at hFeeBlk
    rcases hFeeBlk with ⟨_, rfl⟩
    have h0 : liqFee.toNat = 0 := by
      have : ¬ 0 < liqFee.toNat := fun h => hPos (UInt64.lt_iff_toNat_lt.mpr h); omega
    refine ⟨StackStep.refl _ _, by omega, by omega, Nat.le_refl _, fun _ _ _ _ _ _ _ _ => rfl, fun h => by omega⟩

/-- Op 12 Step 3: shared victim leg close tail (`debitLegRaw`, `freeLegIfEmpty`, `log64`),
    factored directly onto `kernel_debitLegRaw_spec`. -/
private theorem liq_victim_tail_spec
    (mData fData slotIdx curSlot remRaw mid rawClose liqFee shortfall : UInt64) (mode : UInt8)
    (s0 sPost : SvmState)
    (hmV : MktPtrValid mData) (hfV : PflPtrValid fData)
    (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hDisjMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s0 64)
    (hTail : liqVictimTailProg mData fData slotIdx curSlot remRaw mid rawClose liqFee shortfall mode s0 = .ok () sPost) :
    let lp := Program.legPtrAt fData slotIdx
    memEqOutside sPost.mem s0.mem (MemStackOr fun x =>
      inSpan (mData + MktOff.activeLegs) 8 x ∨
      inSpan (fData + PflOff.legCount) 1 x ∨
      inSpan (fData + PflOff.capital) 8 x ∨
      inSpan (fData + PflOff.totalLockedMm) 8 x ∨
      inSpan (fData + PflOff.totalMm) 8 x ∨
      inSpan (fData + PflOff.totalIm) 8 x ∨
      inSpan lp PflOff.legStride x) ∧
    (sPost.readU64 (fData + PflOff.capital)).toNat + (sPost.readU64 (fData + PflOff.totalLockedMm)).toNat =
      (s0.readU64 (fData + PflOff.capital)).toNat + (s0.readU64 (fData + PflOff.totalLockedMm)).toNat := by
  unfold liqVictimTailProg at hTail; dsimp only at hTail ⊢
  have hNW_F := fun o hf' => (hfV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s1, hDeb, h⟩
  have hDebSpec := kernel_debitLegRaw_spec mData fData slotIdx rawClose curSlot s0 s1 hmV hfV hSlotLt hDisjMF (hSp.mono (by omega)) hDeb
  rw [bind_ok_iff] at h; rcases h with ⟨_, s2, hFree, hLog⟩
  have hFreeSpec := kernel_freeLegIfEmpty_spec fData slotIdx s1 s2 hfV hSlotLt hFree
  have hMLog := (log64_spec _ _ _ _ _ s2 sPost hLog).1
  have hCapPost : sPost.readU64 (fData + PflOff.capital) = s2.readU64 (fData + PflOff.capital) :=
    readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun _ _ => by rw [hMLog]
  have hLockPost : sPost.readU64 (fData + PflOff.totalLockedMm) = s2.readU64 (fData + PflOff.totalLockedMm) :=
    readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun _ _ => by rw [hMLog]
  refine ⟨fun x hx => ?_, by rw [hCapPost, hLockPost, hFreeSpec.2.2.1, hFreeSpec.2.2.2, hDebSpec.2.2.2.2.2.2.2.2.1]⟩
  rw [hMLog,
      hFreeSpec.1 x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inl h))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))),
      hDebSpec.1 x (by rintro (h | h | (h | h | h | h | h))
                       · exact hx (Or.inl h)
                       · exact hx (Or.inr (Or.inl h))
                       · exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
                       · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                       · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                       · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
                       · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))]

/-- Op 12 Step 4A (lines 1851–1888): Mode 0 Pure ADL branch + victim close tail. -/
private theorem liq_mode0_tail_spec
    (mData fData slotIdx curSlot mid rawClose remRaw liqFee shortfall : UInt64) (side : UInt8)
    (sFee sPost : SvmState)
    (hmV : MktPtrValid mData) (hfV : PflPtrValid fData)
    (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hDisjMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom sFee 128)
    (hDef1 : sFee.readU8 (mData + MktOff.deficitMode) = 1)
    (hMode0 : liqMode0Prog mData fData slotIdx curSlot mid rawClose remRaw liqFee shortfall side sFee = .ok () sPost) :
    memEqOutside sPost.mem sFee.mem (MemStackOr (LiqMode0TailW mData fData slotIdx)) ∧
    (sPost.readU64 (fData + PflOff.capital)).toNat + (sPost.readU64 (fData + PflOff.totalLockedMm)).toNat =
      (sFee.readU64 (fData + PflOff.capital)).toNat + (sFee.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
    SvmMktNoBankruptcyNoAdl mData sPost ∧
    SvmMktAdlProRataInv mData sPost := by
  unfold liqMode0Prog at hMode0
  dsimp only at hMode0 ⊢
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hNW_M := fun o hf' => (hmV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_F := fun o hf' => (hfV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have h := bind_loadU64_ok hMode0; have h := bind_loadU64_ok h
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨effProp, s1, hProp, h⟩
  have ⟨hAcc1, hSt1⟩ := proportionalOiForRawU64_spec rawClose _ _ effProp sFee s1 (hSp.mono (by omega)) hProp
  have hSp1 : StackRoom s1 120 := hSt1.room_after (need := 120) hSp
  rcases bind_pureM_ok (PureM.checkedSub64 _ _) h with ⟨rL', _, h⟩
  rcases bind_pureM_ok (PureM.checkedSub64 _ _) h with ⟨rS', _, h⟩
  -- Peel `let mut eff` dust-snap `if` (inlined continuation!)
  have hSnapEx : ∃ (effFinal : UInt64) (s2 : SvmState),
      AccMemUnchanged s1 s2 ∧ StackStep s1 s2 16 ∧
      (do
        let oiL' := sFee.readU64 (mData + MktOff.oiLong) - effFinal
        let oiS' := sFee.readU64 (mData + MktOff.oiShort) - effFinal
        SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
        storeU64 mData MktOff.oiLong oiL'
        storeU64 mData MktOff.oiShort oiS'
        storeU64 mData MktOff.rawBasisLong rL'
        storeU64 mData MktOff.rawBasisShort rS'
        storeU64 mData MktOff.adlLong  (← Program.deriveAdlU64 oiL' rL')
        storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
        if rL' == 0 && rS' == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then
          storeU8 mData MktOff.deficitMode 0
        liqVictimTailProg mData fData slotIdx curSlot remRaw mid rawClose liqFee shortfall 0) s2 = .ok () sPost := by
    rcases ite_sol_cases h with ha | hb
    · rw [bind_ok_iff] at ha; rcases ha with ⟨aL, sa, hAL, ha⟩
      have ⟨_, hAccA, hStA⟩ := deriveAdlU64_spec _ rL' aL s1 sa (hSp1.mono (by omega)) hAL
      have hSpA : StackRoom sa 112 := hStA.room_after (need := 112) hSp1
      rw [bind_ok_iff] at ha; rcases ha with ⟨aS, sb, hAS, ha⟩
      have ⟨_, hAccB, hStB⟩ := deriveAdlU64_spec _ rS' aS sa sb (hSpA.mono (by omega)) hAS
      rcases ite_sol_cases ha with hc | hd
      · exact ⟨_, sb, hAccA.trans hAccB, hStA.trans hStB, hc⟩
      · exact ⟨_, sb, hAccA.trans hAccB, hStA.trans hStB, hd⟩
    · exact ⟨_, s1, AccMemUnchanged.refl _, StackStep.refl _ _, hb⟩
  rcases hSnapEx with ⟨effFinal, s2, hS2Acc, hS2St, h⟩
  have hS2Spec : AccMemUnchanged s1 s2 ∧ StackStep s1 s2 16 := ⟨hS2Acc, hS2St⟩
  have hSp2 : StackRoom s2 104 := hS2Spec.2.room_after (need := 104) hSp1
  have hAcc02 : AccMemUnchanged sFee s2 := hAcc1.trans hS2Spec.1
  rcases bind_require_ok h with ⟨hLeB, h⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hLeB
  have hOiL'Le : (sFee.readU64 (mData + MktOff.oiLong) - effFinal).toNat ≤ rL'.toNat := UInt64.le_iff_toNat_le.mp hLeB.1
  have hOiS'Le : (sFee.readU64 (mData + MktOff.oiShort) - effFinal).toNat ≤ rS'.toNat := UInt64.le_iff_toNat_le.mp hLeB.2
  let oiL' := sFee.readU64 (mData + MktOff.oiLong) - effFinal
  let oiS' := sFee.readU64 (mData + MktOff.oiShort) - effFinal
  rw [bind_ok_iff] at h; rcases h with ⟨_, s3, hSt1_, h⟩; rw [storeU64_ok_iff] at hSt1_
  rw [bind_ok_iff] at h; rcases h with ⟨_, s4, hSt2_, h⟩; rw [storeU64_ok_iff] at hSt2_
  rw [bind_ok_iff] at h; rcases h with ⟨_, s5, hSt3_, h⟩; rw [storeU64_ok_iff] at hSt3_
  rw [bind_ok_iff] at h; rcases h with ⟨_, s6, hSt4_, h⟩; rw [storeU64_ok_iff] at hSt4_
  have hSp6 : StackRoom s6 104 := by unfold StackRoom at hSp2 ⊢; rw [hSt4_, hSt3_, hSt2_, hSt1_]; exact hSp2
  rw [bind_ok_iff] at h; rcases h with ⟨adlL', s7, hDerL, h⟩
  have ⟨hAdlLNat, hAcc7, hSt7⟩ := deriveAdlU64_spec oiL' rL' adlL' s6 s7 (hSp6.mono (by omega)) hDerL
  have hSp7 : StackRoom s7 96 := hSt7.room_after (need := 96) hSp6
  rw [bind_ok_iff] at h; rcases h with ⟨_, s8, hSt5_, h⟩; rw [storeU64_ok_iff] at hSt5_
  have hSp8 : StackRoom s8 96 := by unfold StackRoom at hSp7 ⊢; rw [hSt5_]; exact hSp7
  rw [bind_ok_iff] at h; rcases h with ⟨adlS', s9, hDerS, h⟩
  have ⟨hAdlSNat, hAcc9, hSt9⟩ := deriveAdlU64_spec oiS' rS' adlS' s8 s9 (hSp8.mono (by omega)) hDerS
  have hSp9 : StackRoom s9 88 := hSt9.room_after (need := 88) hSp8
  rw [bind_ok_iff] at h; rcases h with ⟨_, s10, hSt6_, h⟩; rw [storeU64_ok_iff] at hSt6_
  have hSp10 : s10.stackSp = s9.stackSp := by rw [hSt6_]; rfl
  have h := bind_loadU64_ok h
  have hS10Out : memEqOutside s10.mem sFee.mem (MemStackOr fun x =>
      inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨
      inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨
      inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x) := fun x hx => by
    rw [hSt6_, mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.adlShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))),
        hAcc9 x (fun h => hx (Or.inl h)),
        hSt5_, mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.adlLong (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
        hAcc7 x (fun h => hx (Or.inl h)),
        hSt4_, mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.rawBasisShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
        hSt3_, mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.rawBasisLong (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
        hSt2_, mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.oiShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
        hSt1_, mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.oiLong (by decide)) (fun h => hx (Or.inr (Or.inl h))),
        hAcc02 x (fun h => hx (Or.inl h))]
  have hS10Def : s10.readU8 (mData + MktOff.deficitMode) = 1 := by
    have hEq := hmV.memEqOutside_readU8 (off := MktOff.deficitMode) (by decide) hS10Out fun hr => by
      have hIn := inSpan_self_one (mData + MktOff.deficitMode)
      rcases hr with h | h | h | h | h | h <;> exact spanValid_field_disj hmV (by decide) (by decide) (by decide) hIn h
    exact hEq.trans hDef1
  have hS11Ex : ∃ s11 : SvmState,
      memEqOutside s11.mem s10.mem (inSpan (mData + MktOff.deficitMode) 1) ∧
      s11.stackSp = s10.stackSp ∧
      (s11.readU8 (mData + MktOff.deficitMode) = 0 → rL' = 0 ∧ rS' = 0) ∧
      liqVictimTailProg mData fData slotIdx curSlot remRaw mid rawClose liqFee shortfall 0 s11 = .ok () sPost := by
    by_cases hCond : (rL' == 0 && rS' == 0 && s10.readU64 (mData + MktOff.totalPosPnl) == 0) = true
    · simp only [hCond, ↓reduceIte] at h
      rw [bind_ok_iff] at h; rcases h with ⟨_, s11, hStD, hTail⟩; rw [storeU8_ok_iff] at hStD
      simp only [Bool.and_eq_true, beq_iff_eq] at hCond
      exact ⟨s11, fun x hx => by rw [hStD]; exact mem_writeU8_outside _ _ x _ hx, by rw [hStD]; rfl, fun _ => hCond.1, hTail⟩
    · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨s10, memEqOutside_refl _ _, rfl, fun h0 => by rw [hS10Def] at h0; exact absurd h0 (by decide), h⟩
  rcases hS11Ex with ⟨s11, hS11M_, hS11Sp_, hS11Def_, hTail⟩
  have hS11Spec : memEqOutside s11.mem s10.mem (inSpan (mData + MktOff.deficitMode) 1) ∧
      s11.stackSp = s10.stackSp ∧
      (s11.readU8 (mData + MktOff.deficitMode) = 0 → rL' = 0 ∧ rS' = 0) :=
    ⟨hS11M_, hS11Sp_, hS11Def_⟩
  have hS11Out : memEqOutside s11.mem sFee.mem (MemStackOr fun x =>
      inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨
      inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨
      inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x ∨
      inSpan (mData + MktOff.deficitMode) 1 x) := fun x hx => by
    rw [hS11Spec.1 x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))),
        hS10Out x (by rintro (h | h | h | h | h | h | h); exact hx (Or.inl h); exact hx (Or.inr (Or.inl h)); exact hx (Or.inr (Or.inr (Or.inl h))); exact hx (Or.inr (Or.inr (Or.inr (Or.inl h)))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))]
  have ⟨hTailOut, hTailCap⟩ := liq_victim_tail_spec mData fData slotIdx curSlot remRaw mid rawClose liqFee shortfall 0
    s11 sPost hmV hfV hSlotLt hDisjMF
    (by unfold StackRoom at hSp9 ⊢; rw [hS11Spec.2.1, hSp10]; exact ⟨by have := hSp9.1; omega, hSp9.2⟩) hTail
  have hFullOut : memEqOutside sPost.mem sFee.mem (MemStackOr (LiqMode0TailW mData fData slotIdx)) := fun x hx => by
    rw [hTailOut x (by rintro (h | h | h | h | h | h | h | h); exact hx (Or.inl h); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))))),
        hS11Out x (by rintro (h | h | h | h | h | h | h | h); exact hx (Or.inl h); exact hx (Or.inr (Or.inl h)); exact hx (Or.inr (Or.inr (Or.inl h))); exact hx (Or.inr (Or.inr (Or.inr (Or.inl h)))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))]
  have hS11F : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → s11.readU64 (fData + o) = sFee.readU64 (fData + o) := fun o hf' =>
    hfV.memEqOutside_readU64 hf' hS11Out fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h <;> exact spanValid_disj_other_acct hfV hmV hf' (by decide) (spansDisjoint_symm hDisjMF) hx h
  have hTailM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      (o.toNat + 8 ≤ MktOff.activeLegs.toNat ∨ MktOff.activeLegs.toNat + 8 ≤ o.toNat) →
      sPost.readU64 (mData + o) = s11.readU64 (mData + o) := fun o hf' hne =>
    hmV.memEqOutside_readU64 hf' hTailOut fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h
      · exact spanValid_field_disj hmV hf' (by decide) (by unfold FieldSpan.disjoint; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hne) hx h
      case inr.inr.inr.inr.inr.inr => exact not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hfV hSlotLt h) (hmV.inSpan_sub hf' hx)
      all_goals exact spanValid_disj_other_acct hmV hfV hf' (by decide) hDisjMF hx h
  have hTailDef : sPost.readU8 (mData + MktOff.deficitMode) = s11.readU8 (mData + MktOff.deficitMode) :=
    hmV.memEqOutside_readU8 (off := MktOff.deficitMode) (by decide) hTailOut fun hr => by
      have hIn := inSpan_self_one (mData + MktOff.deficitMode)
      rcases hr with h | h | h | h | h | h | h
      · exact spanValid_field_disj hmV (by decide) (by decide) (by decide) hIn h
      case inr.inr.inr.inr.inr.inr => exact not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hfV hSlotLt h) (hmV.inSpan_sub (by decide) hIn)
      all_goals exact spanValid_disj_other_acct hmV hfV (by decide) (by decide) hDisjMF hIn h
  have hS11M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → (o.toNat + 8 ≤ 5 ∨ 6 ≤ o.toNat) →
      s11.readU64 (mData + o) = s10.readU64 (mData + o) := fun o hf' hne =>
    readU64_eq_of_memEqRange (hNW_M o hf') fun x hx =>
      hS11Spec.1 x (spanValid_field_disj hmV hf' (by decide)
        (by unfold FieldSpan.disjoint; simp only [Bool.or_eq_true, decide_eq_true_eq]
            have : MktOff.deficitMode.toNat = 5 := rfl; have : (8 : UInt64).toNat = 8 := rfl
            have : (1 : UInt64).toNat = 1 := rfl; omega) hx)
  have hRdS10 : s10.readU64 (mData + MktOff.oiLong) = oiL' ∧ s10.readU64 (mData + MktOff.oiShort) = oiS' ∧
      s10.readU64 (mData + MktOff.rawBasisLong) = rL' ∧ s10.readU64 (mData + MktOff.rawBasisShort) = rS' ∧
      s10.readU64 (mData + MktOff.adlLong) = adlL' ∧ s10.readU64 (mData + MktOff.adlShort) = adlS' := by
    have hDisjF := fun (o1 o2 : UInt64) (h1 : o1.toNat + 8 ≤ MktOff.size.toNat) (h2 : o2.toNat + 8 ≤ MktOff.size.toNat)
        (hd : o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat) (st : SvmState) (v : UInt64) =>
      readU64_eq_of_memEqRange (hNW_M o1 h1) fun x hx =>
        mem_writeU64_outside_span st _ x v (hNW_M o2 h2)
          (spanValid_field_disj hmV h1 h2 (by unfold FieldSpan.disjoint; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hd) hx)
    have hAccR := fun (o : UInt64) (hf' : o.toNat + 8 ≤ MktOff.size.toNat) {sa sb : SvmState} (hA : AccMemUnchanged sa sb) =>
      hmV.memEqOutside_readU64 (R := fun _ => False) hf' hA.to_memStackOr (fun _ _ h => h)
    refine ⟨?_, ?_, ?_, ?_, ?_, by rw [hSt6_, SvmState.readU64_writeU64_same]⟩
    · rw [hSt6_, hDisjF _ _ (by decide) (by decide) (by decide), hAccR _ (by decide) hAcc9,
          hSt5_, hDisjF _ _ (by decide) (by decide) (by decide), hAccR _ (by decide) hAcc7,
          hSt4_, hDisjF _ _ (by decide) (by decide) (by decide), hSt3_, hDisjF _ _ (by decide) (by decide) (by decide),
          hSt2_, hDisjF _ _ (by decide) (by decide) (by decide), hSt1_, SvmState.readU64_writeU64_same]
    · rw [hSt6_, hDisjF _ _ (by decide) (by decide) (by decide), hAccR _ (by decide) hAcc9,
          hSt5_, hDisjF _ _ (by decide) (by decide) (by decide), hAccR _ (by decide) hAcc7,
          hSt4_, hDisjF _ _ (by decide) (by decide) (by decide), hSt3_, hDisjF _ _ (by decide) (by decide) (by decide),
          hSt2_, SvmState.readU64_writeU64_same]
    · rw [hSt6_, hDisjF _ _ (by decide) (by decide) (by decide), hAccR _ (by decide) hAcc9,
          hSt5_, hDisjF _ _ (by decide) (by decide) (by decide), hAccR _ (by decide) hAcc7,
          hSt4_, hDisjF _ _ (by decide) (by decide) (by decide), hSt3_, SvmState.readU64_writeU64_same]
    · rw [hSt6_, hDisjF _ _ (by decide) (by decide) (by decide), hAccR _ (by decide) hAcc9,
          hSt5_, hDisjF _ _ (by decide) (by decide) (by decide), hAccR _ (by decide) hAcc7,
          hSt4_, SvmState.readU64_writeU64_same]
    · rw [hSt6_, hDisjF _ _ (by decide) (by decide) (by decide), hAccR _ (by decide) hAcc9,
          hSt5_, SvmState.readU64_writeU64_same]
  have hPostOiL : sPost.readU64 (mData + MktOff.oiLong) = oiL' := (hTailM _ (by decide) (by decide)).trans ((hS11M _ (by decide) (by decide)).trans hRdS10.1)
  have hPostOiS : sPost.readU64 (mData + MktOff.oiShort) = oiS' := (hTailM _ (by decide) (by decide)).trans ((hS11M _ (by decide) (by decide)).trans hRdS10.2.1)
  have hPostRL  : sPost.readU64 (mData + MktOff.rawBasisLong) = rL' := (hTailM _ (by decide) (by decide)).trans ((hS11M _ (by decide) (by decide)).trans hRdS10.2.2.1)
  have hPostRS  : sPost.readU64 (mData + MktOff.rawBasisShort) = rS' := (hTailM _ (by decide) (by decide)).trans ((hS11M _ (by decide) (by decide)).trans hRdS10.2.2.2.1)
  have hPostAL  : sPost.readU64 (mData + MktOff.adlLong) = adlL' := (hTailM _ (by decide) (by decide)).trans ((hS11M _ (by decide) (by decide)).trans hRdS10.2.2.2.2.1)
  have hPostAS  : sPost.readU64 (mData + MktOff.adlShort) = adlS' := (hTailM _ (by decide) (by decide)).trans ((hS11M _ (by decide) (by decide)).trans hRdS10.2.2.2.2.2)
  have hPL := deriveAdlNat_props oiL' rL' hOiL'Le
  have hPS := deriveAdlNat_props oiS' rS' hOiS'Le
  refine ⟨hFullOut, by rw [hTailCap, hS11F PflOff.capital (by decide), hS11F PflOff.totalLockedMm (by decide)], ?_, ?_⟩
  · unfold SvmMktNoBankruptcyNoAdl
    rw [hTailDef, hPostOiL, hPostOiS, hPostRL, hPostRS, hPostAL, hPostAS]
    refine ⟨fun h0 => ?_,
      fun h0 => ⟨(hPL.2.2.1 h0).1, UInt64.toNat_inj.mp (hAdlLNat.trans (hPL.2.2.1 h0).2)⟩,
      fun h0 => ⟨(hPS.2.2.1 h0).1, UInt64.toNat_inj.mp (hAdlSNat.trans (hPS.2.2.1 h0).2)⟩⟩
    obtain ⟨hRL0, hRS0⟩ := hS11Spec.2.2 h0
    have hL := hPL.2.2.1 hRL0; have hS := hPS.2.2.1 hRS0
    exact ⟨hL.1.trans hRL0.symm, hS.1.trans hRS0.symm,
      UInt64.toNat_inj.mp (hAdlLNat.trans hL.2), UInt64.toNat_inj.mp (hAdlSNat.trans hS.2)⟩
  · unfold SvmMktAdlProRataInv
    rw [hPostOiL, hPostOiS, hPostRL, hPostRS, hPostAL, hPostAS]
    exact ⟨hOiL'Le, hOiS'Le, by rw [hAdlLNat]; exact hPL.1, by rw [hAdlSNat]; exact hPS.1,
      by rw [hAdlLNat]; exact hPL.2.1, by rw [hAdlSNat]; exact hPS.2.1,
      fun hPos => by rw [hAdlLNat]; exact hPL.2.2.2.2 hPos,
      fun hPos => by rw [hAdlSNat]; exact hPS.2.2.2.2 hPos⟩

/-- Op 12 Step 4B-1 (lines 1818–1842): Mode 1 checks + `findOrAllocLegSlot` peel. -/
private theorem liq_mode1_peel
    (n : UInt64) (dex mkt pfl tokProg liqPfl liqOwner : AccountView)
    (progId curSlot slotIdx mid rawClose remRaw liqFee freshCtx : UInt64) (side : UInt8)
    (sFee sPost : SvmState)
    (hlV : sFee.readU8 liqPfl = 0xFF → PflPtrValid (AccountView.dataPtr liqPfl))
    (hNext7 : AccountView.nextCursor tokProg sFee = .ok liqPfl sFee)
    (hNext8 : AccountView.nextCursor liqPfl sFee = .ok liqOwner sFee)
    (hMode1 : liqMode1Prog n dex mkt pfl tokProg progId curSlot slotIdx mid rawClose remRaw liqFee freshCtx side sFee = .ok () sPost) :
    let dData := AccountView.dataPtr dex
    let mData := AccountView.dataPtr mkt
    let fData := AccountView.dataPtr pfl
    let lData := AccountView.dataPtr liqPfl
    ∃ (liqSlot : UInt64) (sPreSet2 : SvmState),
      liqSlot.toNat < MAX_LEGS.toNat ∧
      sPreSet2.stackSp = sFee.stackSp ∧
      0 < (sFee.readU64 (mData + if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)).toNat ∧
      sFee.readU8 liqPfl = 0xFF ∧ sFee.readU8 liqOwner = 0xFF ∧
      Program.requireSigner liqOwner sFee = .ok () sFee ∧
      Program.requireWritable liqPfl sFee = .ok () sFee ∧
      Program.checkOwnedMagic liqPfl progId PflOff.size MAGIC_PORTFOLIO sFee = .ok () sFee ∧
      Program.requireKeyEq (AccountView.keyPtr dex) (lData + PflOff.dex) PErr.dexMismatch sFee = .ok () sFee ∧
      Program.requireKeyEq (AccountView.keyPtr liqOwner) (lData + PflOff.owner) PErr.ownerMismatch sFee = .ok () sFee ∧
      memEqOutside sPreSet2.mem sFee.mem (fun x => inSpan (lData + PflOff.legCount) 1 x ∨ inSpan (Program.legPtrAt lData liqSlot) PflOff.legStride x) ∧
      (let liqLp := Program.legPtrAt lData liqSlot
       sPreSet2.readU8 (liqLp + LegOff.active) ≠ 0 ∧
       sPreSet2.readU64 (liqLp + LegOff.marketId) = mid ∧
       (sPreSet2 = sFee ∨ (sFee.readU8 (liqLp + LegOff.active) = 0 ∧
         sPreSet2.readU8 (liqLp + LegOff.side) = SIDE_FLAT ∧
         sPreSet2.readU64 (liqLp + LegOff.rawBasis) = 0))) ∧
      liqMode1CoreProg dData mData fData lData curSlot slotIdx liqSlot mid rawClose remRaw liqFee freshCtx side
        (sPreSet2.readU8 (Program.legPtrAt lData liqSlot + LegOff.side)) sPreSet2 = .ok () sPost := by
  unfold liqMode1Prog at hMode1
  dsimp only at hMode1 ⊢
  let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt
  let lData := AccountView.dataPtr liqPfl
  rcases bind_require_ok hMode1 with ⟨_, h⟩
  rcases bind_require_ok h with ⟨_, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨lp', s1, hN1, h⟩; rw [hNext7] at hN1; cases hN1
  rw [bind_ok_iff] at h; rcases h with ⟨lo', s2, hN2, h⟩; rw [hNext8] at hN2; cases hN2
  rw [bind_ok_iff] at h; rcases h with ⟨_, s3, hD7, h⟩; rcases (requireNonDup_ok_iff _ _ _ _).mp hD7 with ⟨hM7, hs3⟩; subst s3
  rw [bind_ok_iff] at h; rcases h with ⟨_, s4, hD8, h⟩; rcases (requireNonDup_ok_iff _ _ _ _).mp hD8 with ⟨hM8, hs4⟩; subst s4
  rw [bind_ok_iff] at h; rcases h with ⟨_, s5, hSig8, h⟩
  have hs5 : s5 = sFee := by unfold Program.requireSigner AccountView.isSigner rawLoadU8 at hSig8; rw [bind_ok_iff] at hSig8; rcases hSig8 with ⟨_, _, ha, hb⟩; cases ha; unfold SolanaM.require at hb; split at hb <;> cases hb; rfl
  subst s5
  rw [bind_ok_iff] at h; rcases h with ⟨_, s6, hWr7, h⟩
  have hs6 : s6 = sFee := by unfold Program.requireWritable AccountView.isWritable rawLoadU8 at hWr7; rw [bind_ok_iff] at hWr7; rcases hWr7 with ⟨_, _, ha, hb⟩; cases ha; unfold SolanaM.require at hb; split at hb <;> cases hb; rfl
  subst s6
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) h with ⟨_, _, h⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) h with ⟨_, hChk7, h⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) h with ⟨_, hLDex, h⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) h with ⟨_, hLOwn, h⟩
  have h := bind_loadU64_ok h
  rcases bind_require_ok h with ⟨hOiPosB, h⟩
  have hOiPos : 0 < (sFee.readU64 (mData + if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)).toNat :=
    UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hOiPosB)
  rw [bind_ok_iff] at h; rcases h with ⟨liqSlot, sPreSet2, hAlloc, h⟩
  have ⟨hLSlotLt, hSpPS2, hMAlloc⟩ := findOrAllocLegSlot_spec lData (AccountView.keyPtr mkt) mid liqSlot sFee sPreSet2 (hlV hM7) hAlloc
  have ⟨_, hActP2, hMidP2, hReuse⟩ := findOrAllocLegSlot_leg_props lData (AccountView.keyPtr mkt) mid liqSlot sFee sPreSet2 (hlV hM7) hAlloc
  have h := bind_loadU8_ok h
  rcases bind_require_ok h with ⟨_, h⟩
  exact ⟨liqSlot, sPreSet2, hLSlotLt, hSpPS2, hOiPos, hM7, hM8, hSig8, hWr7, hChk7, hLDex, hLOwn, hMAlloc, ⟨hActP2, hMidP2, hReuse⟩, h⟩

/-- Op 12 Step 4B-2 (lines 1842–1888): Mode 1 `settleAndRefreshLeg` + liquidator leg update + victim close tail. -/
private theorem liq_mode1_core_tail
    (dData mData fData lData : UInt64)
    (curSlot slotIdx liqSlot mid rawClose remRaw liqFee freshCtx : UInt64) (side liqSide : UInt8)
    (sFee sPreSet2 sPost : SvmState)
    (hdV : DexPtrValid dData) (hmV : MktPtrValid mData)
    (hfV : PflPtrValid fData) (hlV : PflPtrValid lData)
    (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat) (hLSlotLt : liqSlot.toNat < MAX_LEGS.toNat)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hDisjDL : spansDisjoint dData DexOff.size lData PflOff.size)
    (hDisjMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hDisjML : spansDisjoint mData MktOff.size lData PflOff.size)
    (hDisjFL : spansDisjoint fData PflOff.size lData PflOff.size)
    (hSpPre2 : StackRoom sPreSet2 400)
    (hMAlloc : memEqOutside sPreSet2.mem sFee.mem (fun x => inSpan (lData + PflOff.legCount) 1 x ∨ inSpan (Program.legPtrAt lData liqSlot) PflOff.legStride x))
    (hActP2 : sPreSet2.readU8 (Program.legPtrAt lData liqSlot + LegOff.active) ≠ 0)
    (hMidP2 : sPreSet2.readU64 (Program.legPtrAt lData liqSlot + LegOff.marketId) = sFee.readU64 (mData + MktOff.marketId))
    (hReuse : sPreSet2 = sFee ∨ (sFee.readU8 (Program.legPtrAt lData liqSlot + LegOff.active) = 0 ∧
      sPreSet2.readU8 (Program.legPtrAt lData liqSlot + LegOff.side) = SIDE_FLAT ∧
      sPreSet2.readU64 (Program.legPtrAt lData liqSlot + LegOff.rawBasis) = 0))
    (hCore : liqMode1CoreProg dData mData fData lData curSlot slotIdx liqSlot mid rawClose remRaw liqFee freshCtx side liqSide sPreSet2 = .ok () sPost) :
    ∃ sSet2 : SvmState,
      Program.settleAndRefreshLeg dData mData lData liqSlot curSlot false false sPreSet2 = .ok 0 sSet2 ∧
      memEqOutside sPost.mem sFee.mem (MemStackOr fun x =>
        SettleRefreshFootprint dData mData fData slotIdx x ∨
        inSpan (mData + MktOff.activeLegs) 8 x ∨
        inSpan (fData + PflOff.legCount) 1 x ∨
        PflMutableFootprint lData x) ∧
      (sPost.readU64 (dData + DexOff.totalCapital)).toNat +
        (sPost.readU64 (dData + DexOff.totalInsurance)).toNat +
        (sPost.readU64 (dData + DexOff.totalResidual)).toNat =
      (sFee.readU64 (dData + DexOff.totalCapital)).toNat +
        (sFee.readU64 (dData + DexOff.totalInsurance)).toNat +
        (sFee.readU64 (dData + DexOff.totalResidual)).toNat ∧
      (sPost.readU64 (fData + PflOff.capital)).toNat + (sPost.readU64 (fData + PflOff.totalLockedMm)).toNat =
        (sFee.readU64 (fData + PflOff.capital)).toNat + (sFee.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
        (o.toNat + 8 ≤ MktOff.activeLegs.toNat ∨ MktOff.activeLegs.toNat + 8 ≤ o.toNat) →
        sPost.readU64 (mData + o) = sSet2.readU64 (mData + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sPreSet2.readU64 (mData + o) = sFee.readU64 (mData + o)) ∧
      sPreSet2.readU16 (mData + MktOff.maxFrontBps) = sFee.readU16 (mData + MktOff.maxFrontBps) ∧
      sPreSet2.readU8 (mData + MktOff.deficitMode) = sFee.readU8 (mData + MktOff.deficitMode) ∧
      sPost.readU8 (mData + MktOff.deficitMode) = sSet2.readU8 (mData + MktOff.deficitMode) ∧
      (∃ liqLoss : Nat,
        svmPflTotalCap lData sFee ≤ svmPflTotalCap lData sPost + liqLoss ∧
        liqLoss ≤ svmPflMktLossSum mData lData sFee) := by
  unfold liqMode1CoreProg at hCore
  have hNW_D := fun o hf' => (hdV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_M := fun o hf' => (hmV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_F := fun o hf' => (hfV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := fun o hf' => (hlV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  rw [bind_ok_iff] at hCore; rcases hCore with ⟨sf2, sSet2, hSet2, h⟩
  have hSet2Spec := kernel_settleAndRefreshLeg_spec dData mData lData liqSlot curSlot sf2 false false
    sPreSet2 sSet2 hdV hmV hlV hLSlotLt hDisjDM hDisjDL hDisjML (hSpPre2.mono (by omega)) hSet2
  have hSf2Eq0 : sf2 = 0 := hSet2Spec.2.2.2.2.2.2.2.1 rfl
  subst hSf2Eq0
  have hSet2Cap := kernel_settleAndRefreshLeg_cap_and_entryK dData mData lData liqSlot curSlot 0 false false
    sPreSet2 sSet2 hdV hmV hlV hLSlotLt hDisjDM hDisjDL hDisjML (hSpPre2.mono (by omega)) hSet2
  have hSpSet2 : StackRoom sSet2 344 := hSet2Spec.2.1.room_after (need := 344) hSpPre2
  rw [bind_ok_iff] at h; rcases h with ⟨_, sC, hCred, h⟩
  have hCredSpec := kernel_creditLegRaw_spec mData lData liqSlot side rawClose curSlot sSet2 sC
    hmV hlV hLSlotLt hDisjML (hSpSet2.mono (by omega)) hCred
  have hSpC : StackRoom sC 304 := hCredSpec.2.1.room_after (need := 304) hSpSet2
  rw [bind_ok_iff] at h; rcases h with ⟨_, sD, hImL, hTail⟩
  have ⟨hAccD, hStD, _⟩ := kernel_requirePortfolioIm_spec lData freshCtx curSlot sC sD hlV (hSpC.mono (by omega)) hImL
  have hSpD : StackRoom sD 112 := hStD.room_after (need := 112) hSpC
  have ⟨hTailOut, hTailCap⟩ := liq_victim_tail_spec mData fData slotIdx curSlot remRaw mid rawClose liqFee 0 1
    sD sPost hmV hfV hSlotLt hDisjMF (hSpD.mono (by omega)) hTail
  have hLSub : ∀ x, inSpan (Program.legPtrAt lData liqSlot) PflOff.legStride x → PflMutableFootprint lData x := fun x hx =>
    syncLegFootprint_sub_pflMut hlV hLSlotLt (Or.inr (Or.inr (Or.inr (Or.inr hx))))
  have hSet2ToPost : memEqOutside sPost.mem sSet2.mem (MemStackOr fun x =>
      inSpan (mData + MktOff.activeLegs) 8 x ∨
      inSpan (fData + PflOff.legCount) 1 x ∨ SyncLegFootprint fData slotIdx x ∨
      PflMutableFootprint lData x) := fun x hx => by
    rw [hTailOut x (by
          rintro (h | h | h | h | h | h | h | h)
          · exact hx (Or.inl h)
          · exact hx (Or.inr (Or.inl h))
          · exact hx (Or.inr (Or.inr (Or.inl h)))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h)))))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl h))))))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h)))))))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))))))),
        hAccD x (fun h => hx (Or.inl h)),
        hCredSpec.1 x (by
          rintro (h | h | h)
          · exact hx (Or.inl h)
          · exact hx (Or.inr (Or.inl h))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (syncLegFootprint_sub_pflMut hlV hLSlotLt h))))))]
  have hFeeToSet2 : memEqOutside sSet2.mem sFee.mem (MemStackOr fun x =>
      SettleRefreshFootprint dData mData fData slotIdx x ∨ PflMutableFootprint lData x) := fun x hx => by
    rw [hSet2Spec.1 x (fun h => h.elim (fun hs => hx (Or.inl hs)) fun hS => by
          rcases hS with h | h | h | h | h | h | h | h | h | h
          · exact hx (Or.inr (Or.inl (Or.inl h)))
          · exact hx (Or.inr (Or.inl (Or.inr (Or.inl h))))
          · exact hx (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h)))))
          · exact hx (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          · exact hx (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
          · exact hx (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
          · exact hx (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
          · exact hx (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
          · exact hx (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
          · exact hx (Or.inr (Or.inr (syncLegFootprint_sub_pflMut hlV hLSlotLt h)))),
        hMAlloc x (fun h => h.elim (fun hl => hx (Or.inr (Or.inr (Or.inl hl)))) fun hlp => hx (Or.inr (Or.inr (hLSub x hlp))))]
  have hSyncFSub : ∀ x, SyncLegFootprint fData slotIdx x → inSpan fData PflOff.size x := fun x h =>
    (syncLegFootprint_sub_pflMut hfV hSlotLt h).subset_pfl hfV
  have hS2PostD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → sPost.readU64 (dData + o) = sSet2.readU64 (dData + o) := fun o hf' =>
    hdV.memEqOutside_readU64 hf' hSet2ToPost fun x hx hr => by
      rcases hr with h | h | h | h
      · exact spanValid_disj_other_acct hdV hmV hf' (by decide) hDisjDM hx h
      · exact spanValid_disj_other_acct hdV hfV hf' (by decide) hDisjDF hx h
      · exact not_inSpan_of_spansDisjoint hDisjDF (hSyncFSub x h) (hdV.inSpan_sub hf' hx)
      · exact not_inSpan_of_spansDisjoint hDisjDL (h.subset_pfl hlV) (hdV.inSpan_sub hf' hx)
  have hPS2D : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → sPreSet2.readU64 (dData + o) = sFee.readU64 (dData + o) := fun o hf' =>
    readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hMAlloc x (by
      rintro (h | h)
      · exact spanValid_disj_other_acct hdV hlV hf' (by decide) hDisjDL hx h
      · exact not_inSpan_of_spansDisjoint hDisjDL (legPtrAt_inSpan_pfl hlV hLSlotLt h) (hdV.inSpan_sub hf' hx))
  have hPS2M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sPreSet2.readU64 (mData + o) = sFee.readU64 (mData + o) := fun o hf' =>
    readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hMAlloc x (by
      rintro (h | h)
      · exact spanValid_disj_other_acct hmV hlV hf' (by decide) hDisjML hx h
      · exact not_inSpan_of_spansDisjoint hDisjML (legPtrAt_inSpan_pfl hlV hLSlotLt h) (hmV.inSpan_sub hf' hx))
  have hPS2Max : sPreSet2.readU16 (mData + MktOff.maxFrontBps) = sFee.readU16 (mData + MktOff.maxFrontBps) :=
    DoStep.readU16_eq_of_mem_eq_outside (hmV.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hMAlloc fun x hx => by
      rintro (h | h)
      · exact spanValid_disj_other_acct hmV hlV (by decide) (by decide) hDisjML hx h
      · exact not_inSpan_of_spansDisjoint hDisjML (legPtrAt_inSpan_pfl hlV hLSlotLt h) (hmV.inSpan_sub (by decide) hx)
  have hPS2Def : sPreSet2.readU8 (mData + MktOff.deficitMode) = sFee.readU8 (mData + MktOff.deficitMode) := by
    unfold SvmState.readU8
    exact hMAlloc _ (by
      have hIn := inSpan_self_one (mData + MktOff.deficitMode)
      rintro (h | h)
      · exact spanValid_disj_other_acct hmV hlV (by decide) (by decide) hDisjML hIn h
      · exact not_inSpan_of_spansDisjoint hDisjML (legPtrAt_inSpan_pfl hlV hLSlotLt h) (hmV.inSpan_sub (by decide) hIn))
  have hS2PostM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      (o.toNat + 8 ≤ MktOff.activeLegs.toNat ∨ MktOff.activeLegs.toNat + 8 ≤ o.toNat) →
      sPost.readU64 (mData + o) = sSet2.readU64 (mData + o) := fun o hf' hne =>
    hmV.memEqOutside_readU64 hf' hSet2ToPost fun x hx hr => by
      rcases hr with h | h | h | h
      · exact spanValid_field_disj hmV hf' (by decide) (by unfold FieldSpan.disjoint; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hne) hx h
      · exact spanValid_disj_other_acct hmV hfV hf' (by decide) hDisjMF hx h
      · exact not_inSpan_of_spansDisjoint hDisjMF (hSyncFSub x h) (hmV.inSpan_sub hf' hx)
      · exact not_inSpan_of_spansDisjoint hDisjML (h.subset_pfl hlV) (hmV.inSpan_sub hf' hx)
  have hS2PostDef : sPost.readU8 (mData + MktOff.deficitMode) = sSet2.readU8 (mData + MktOff.deficitMode) :=
    hmV.memEqOutside_readU8 (off := MktOff.deficitMode) (by decide) hSet2ToPost fun hr => by
      have hIn := inSpan_self_one (mData + MktOff.deficitMode)
      rcases hr with h | h | h | h
      · exact spanValid_field_disj hmV (by decide) (by decide) (by decide) hIn h
      · exact spanValid_disj_other_acct hmV hfV (by decide) (by decide) hDisjMF hIn h
      · exact not_inSpan_of_spansDisjoint hDisjMF (hSyncFSub _ h) (hmV.inSpan_sub (by decide) hIn)
      · exact not_inSpan_of_spansDisjoint hDisjML (h.subset_pfl hlV) (hmV.inSpan_sub (by decide) hIn)
  have hDFee : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → sD.readU64 (fData + o) = sPreSet2.readU64 (fData + o) := fun o hf' => by
    have hDSet2 : sD.readU64 (fData + o) = sSet2.readU64 (fData + o) :=
      readU64_eq_of_memEqRange (hNW_F o hf') fun x hx => by
        have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := fun hlt => by
          have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
          have := (hfV.inSpan_sub hf' hx).1; have := hfV.1; omega
        rw [hAccD x hxSt,
            hCredSpec.1 x (by
              rintro (h | h | h)
              · exact hxSt h
              · exact spanValid_disj_other_acct hfV hmV hf' (by decide) (spansDisjoint_symm hDisjMF) hx h
              · exact not_inSpan_of_spansDisjoint hDisjFL ((syncLegFootprint_sub_pflMut hlV hLSlotLt h).subset_pfl hlV) (hfV.inSpan_sub hf' hx))]
    rw [hDSet2]
    exact hfV.memEqOutside_readU64 hf' hSet2Spec.1 fun x hx hr => by
      rcases settleRefreshFootprint_sub hdV hmV hlV hLSlotLt hr with h | h | h
      · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjDF) h (hfV.inSpan_sub hf' hx)
      · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjMF) h (hfV.inSpan_sub hf' hx)
      · exact not_inSpan_of_spansDisjoint hDisjFL h (hfV.inSpan_sub hf' hx)
  have hDFee' : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → sD.readU64 (fData + o) = sFee.readU64 (fData + o) := fun o hf' => by
    rw [hDFee o hf']
    exact readU64_eq_of_memEqRange (hNW_F o hf') fun x hx => hMAlloc x (by
      rintro (h | h)
      · exact spanValid_disj_other_acct hfV hlV hf' (by decide) hDisjFL hx h
      · exact not_inSpan_of_spansDisjoint hDisjFL (legPtrAt_inSpan_pfl hlV hLSlotLt h) (hfV.inSpan_sub hf' hx))
  -- Liquidator totalCap bound (Audit Item 2)
  have hLiqCap : ∃ liqLoss : Nat,
      svmPflTotalCap lData sFee ≤ svmPflTotalCap lData sPost + liqLoss ∧
      liqLoss ≤ svmPflMktLossSum mData lData sFee := by
    have hLDisjHdr : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.headerSize.toNat →
        (o = PflOff.capital ∨ o = PflOff.totalLockedMm) →
        sPreSet2.readU64 (lData + o) = sFee.readU64 (lData + o) ∧
        sPost.readU64 (lData + o) = sC.readU64 (lData + o) := fun o ho hCL => by
      have hf' : o.toNat + 8 ≤ PflOff.size.toNat := by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
      have hDisjHdrLp := legPtrAt_disj_hdr hlV hLSlotLt
      have hHdrSub : ∀ x, inSpan (lData + o) 8 x → inSpan lData PflOff.headerSize x := fun x hx =>
        ⟨Nat.le_trans (by rw [(hlV.off_noWrap hf' (by decide)).1]; omega) hx.1,
         Nat.lt_of_lt_of_le hx.2 (by rw [(hlV.off_noWrap hf' (by decide)).1]; have : (8 : UInt64).toNat = 8 := rfl; omega)⟩
      refine ⟨readU64_eq_of_memEqRange (hNW_L o hf') fun x hx => hMAlloc x (fun h => h.elim
          (spanValid_field_disj hlV hf' (by decide) (by rcases hCL with rfl | rfl <;> decide) hx)
          (fun hlp => not_inSpan_of_spansDisjoint hDisjHdrLp hlp (hHdrSub x hx))),
        by rw [hlV.memEqOutside_readU64 hf' hTailOut fun x hx hr => by
                rcases hr with h | h | h | h | h | h | h
                · exact spanValid_disj_other_acct hlV hmV hf' (by decide) (spansDisjoint_symm hDisjML) hx h
                case inr.inr.inr.inr.inr.inr => exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjFL) (legPtrAt_inSpan_pfl hfV hSlotLt h) (hlV.inSpan_sub hf' hx)
                all_goals exact spanValid_disj_other_acct hlV hfV hf' (by decide) (spansDisjoint_symm hDisjFL) hx h,
              hlV.memEqOutside_readU64 (R := fun _ => False) hf' hAccD.to_memStackOr (fun _ _ h => h)]⟩
    have hCap1 := hLDisjHdr PflOff.capital (by decide) (Or.inl rfl)
    have hLock1 := hLDisjHdr PflOff.totalLockedMm (by decide) (Or.inr rfl)
    refine ⟨svmLegLossAt mData lData liqSlot sPreSet2, ?_, ?_⟩
    · unfold svmPflTotalCap
      rw [← hCap1.1, ← hLock1.1, hCap1.2, hLock1.2, hCredSpec.2.2.2.2.2.2.2.2.1]
      have hMidEq : sPreSet2.readU64 (Program.legPtrAt lData liqSlot + LegOff.marketId) =
          sPreSet2.readU64 (mData + MktOff.marketId) := hMidP2.trans (hPS2M MktOff.marketId (by decide)).symm
      have hLossEq : svmLegLossAt mData lData liqSlot sPreSet2 =
          if sPreSet2.readU8 (Program.legPtrAt lData liqSlot + LegOff.side) ≠ SIDE_FLAT ∧
             0 < (sPreSet2.readU64 (Program.legPtrAt lData liqSlot + LegOff.rawBasis)).toNat ∧
             (sPreSet2.readU64 (mData + if sPreSet2.readU8 (Program.legPtrAt lData liqSlot + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat <
               (sPreSet2.readU64 (Program.legPtrAt lData liqSlot + LegOff.entryK)).toNat
          then mulDivCeilSatNat (sPreSet2.readU64 (Program.legPtrAt lData liqSlot + LegOff.rawBasis)).toNat
            ((sPreSet2.readU64 (Program.legPtrAt lData liqSlot + LegOff.entryK)).toNat -
             (sPreSet2.readU64 (mData + if sPreSet2.readU8 (Program.legPtrAt lData liqSlot + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat) POS_SCALE.toNat
          else 0 := by
        unfold svmLegLossAt; dsimp only
        have hActEq : (sPreSet2.readU8 (Program.legPtrAt lData liqSlot + LegOff.active) ≠ 0) = True := eq_true hActP2
        simp only [hActEq, hMidEq, true_and]
      rw [hLossEq]; exact hSet2Cap.1
    · rcases hReuse with rfl | ⟨_, hFlat, _⟩
      · exact svmLegLossAt_le_sum hLSlotLt
      · unfold svmLegLossAt; simp only [hFlat, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte]; exact Nat.zero_le _
  refine ⟨sSet2, hSet2, fun x hx => ?_,
    by rw [hS2PostD DexOff.totalCapital (by decide), hS2PostD DexOff.totalInsurance (by decide), hS2PostD DexOff.totalResidual (by decide),
           hSet2Spec.2.2.1, hPS2D DexOff.totalCapital (by decide), hPS2D DexOff.totalInsurance (by decide), hPS2D DexOff.totalResidual (by decide)],
    by rw [hTailCap, hDFee' PflOff.capital (by decide), hDFee' PflOff.totalLockedMm (by decide)],
    hS2PostM, hPS2M, hPS2Max, hPS2Def, hS2PostDef, hLiqCap⟩
  rw [hSet2ToPost x (by
        rintro (h | h | h | h | h)
        · exact hx (Or.inl h)
        · exact hx (Or.inr (Or.inr (Or.inl h)))
        · exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact hx (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))
        · exact hx (Or.inr (Or.inr (Or.inr (Or.inr h))))),
      hFeeToSet2 x (by
        rintro (h | h | h)
        · exact hx (Or.inl h)
        · exact hx (Or.inr (Or.inl h))
        · exact hx (Or.inr (Or.inr (Or.inr (Or.inr h)))))]

/-! #### 9.3 Pure `Chain`-level `ChainStepSummary` Assemblers, Commit Lifts & `op12_liquidate_summary` -/

/-- Shared pure-`Chain` proof of `ChainDexConserved` preservation for Op 12 (`Liquidate`),
    covering both `liqFee = 0` (no SPL transfer) and `0 < liqFee` (PDA-signed SPL vault debit,
    with `tcb.vaultPdaTargetSeedUnique` + `hVaultNotSig` ruling out unauthorized `df.vaultPdaKey`
    debit when `dKey ≠ df.dexKey`, and handling `liqTokKey = df.vaultTokKey` credit!). -/
private theorem liq_dexConserved_pres
    (df : DeploymentFacts) (c1 c2 : Chain)
    (dKey vaultPdaKey liqTokKey : Pubkey) (liqFee : UInt64)
    (dAcct1 dAcct2 : ChainAcct)
    (hD1 : c1.accts dKey = some dAcct1) (hD2 : c2.accts dKey = some dAcct2)
    (hLiveD2 : isLiveDexAcct df.percProgId dAcct2)
    (hDFrozen : ∀ i, DexBirthFrozenOff i → byteArrayRead dAcct2.data i = byteArrayRead dAcct1.data i)
    (hDVaultKey : acctDexVaultPda dAcct1 = vaultPdaKey)
    (hD4 : acctDexFourBuckets dAcct2 + liqFee.toNat = acctDexFourBuckets dAcct1)
    (hDVB : (acctDexVaultBalance dAcct2).toNat + liqFee.toNat = (acctDexVaultBalance dAcct1).toNat)
    (hDexOther : dKey ≠ df.dexKey → ∀ d : ChainAcct, c1.accts df.dexKey = some d →
      isLiveDexAcct df.percProgId d → c2.accts df.dexKey = some d)
    (hVaultOther : (0 < liqFee.toNat → df.vaultTokKey ≠ vaultPdaKey ∧ df.vaultTokKey ≠ liqTokKey) →
      ∀ v : ChainAcct, c1.accts df.vaultTokKey = some v → v.isInitSplTokenV1 →
      c2.accts df.vaultTokKey = some v)
    (hNoUnauthDebit : 0 < liqFee.toNat → dKey ≠ df.dexKey → vaultPdaKey ≠ df.vaultPdaKey)
    (hVaultDebit : 0 < liqFee.toNat → ∀ v1 : ChainAcct,
      c1.accts vaultPdaKey = some v1 → v1.isInitSplTokenV1 → v1.splDelegateOpt = 0 →
      ∃ v2 : ChainAcct, c2.accts vaultPdaKey = some v2 ∧ v2.isInitSplTokenV1 ∧
        v2.splMint = v1.splMint ∧ v2.splOwner = v1.splOwner ∧ v2.splDelegateOpt = 0 ∧
        v2.splAmount.toNat + liqFee.toNat = v1.splAmount.toNat)
    (hLiqCredit : 0 < liqFee.toNat → ∀ v1 : ChainAcct,
      c1.accts liqTokKey = some v1 → v1.isInitSplTokenV1 → v1.splDelegateOpt = 0 →
      ∃ v2 : ChainAcct, c2.accts liqTokKey = some v2 ∧ v2.isInitSplTokenV1 ∧
        v2.splMint = v1.splMint ∧ v2.splOwner = v1.splOwner ∧ v2.splDelegateOpt = 0 ∧
        v2.splAmount.toNat = v1.splAmount.toNat + liqFee.toNat) :
    ChainDexConserved df c1 → ChainDexConserved df c2 := by
  rintro ⟨hVt, d, v, hd, hlive, hm, hp, h4, hv, hinit, hvm, hvo, hdel, hle⟩
  have hDF := dexBirthFrozen_preserves_fields hDFrozen
  by_cases hDEq : dKey = df.dexKey
  · subst hDEq
    rw [hD1] at hd; cases hd
    have hVKey : vaultPdaKey = df.vaultTokKey := by rw [hVt, ← hp, hDVaultKey]
    by_cases hFeePos : 0 < liqFee.toNat
    · obtain ⟨v2, hv2, hinit2, hvm2, hvo2, hdel2, hamt2⟩ :=
        hVaultDebit hFeePos v (by rw [hVKey]; exact hv) hinit hdel
      exact ⟨hVt, dAcct2, v2, hD2, hLiveD2, hDF.2.2.2.2.2.1.trans hm, hDF.2.2.2.2.2.2.trans hp,
        by omega, by rw [← hVKey]; exact hv2, hinit2, hvm2.trans hvm, hvo2.trans hvo, hdel2, by omega⟩
    · have hFee0 : liqFee.toNat = 0 := by omega
      exact ⟨hVt, dAcct2, v, hD2, hLiveD2, hDF.2.2.2.2.2.1.trans hm, hDF.2.2.2.2.2.2.trans hp,
        by omega, hVaultOther (fun h => absurd h hFeePos) v hv hinit,
        hinit, hvm, hvo, hdel, by omega⟩
  · have hD2' : c2.accts df.dexKey = some d := hDexOther hDEq d hd hlive
    by_cases hFeePos : 0 < liqFee.toNat
    · have hVNe : df.vaultTokKey ≠ vaultPdaKey := fun heq => hNoUnauthDebit hFeePos hDEq (heq.symm.trans hVt)
      by_cases hLEq : df.vaultTokKey = liqTokKey
      · obtain ⟨v2, hv2, hinit2, hvm2, hvo2, hdel2, hamt2⟩ :=
          hLiqCredit hFeePos v (by rw [← hLEq]; exact hv) hinit hdel
        exact ⟨hVt, d, v2, hD2', hlive, hm, hp, h4, by rw [hLEq]; exact hv2,
          hinit2, hvm2.trans hvm, hvo2.trans hvo, hdel2, by omega⟩
      · exact ⟨hVt, d, v, hD2', hlive, hm, hp, h4,
          hVaultOther (fun _ => ⟨hVNe, hLEq⟩) v hv hinit,
          hinit, hvm, hvo, hdel, hle⟩
    · exact ⟨hVt, d, v, hD2', hlive, hm, hp, h4,
        hVaultOther (fun h => absurd h hFeePos) v hv hinit,
        hinit, hvm, hvo, hdel, hle⟩

/-- Unified pure `Chain`-level `ChainStepSummary` assembler for Op 12 Mode 0 (`extraPfl = none`)
    AND Mode 1 (`extraPfl = some (lKey, lAcct1, lAcct2)`). -/
private theorem liq_build_summary
    (df : DeploymentFacts) (c1 c2 : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (dKey mKey pKey vaultPdaKey liqTokKey : Pubkey) (slotIdx liqFee : UInt64)
    (dAcct1 dAcct2 mAcct1 mAcct2 pAcct1 pAcct2 : ChainAcct)
    (extraPfl : Option (Pubkey × ChainAcct × ChainAcct))
    (hD1 : c1.accts dKey = some dAcct1) (hD2 : c2.accts dKey = some dAcct2)
    (hM1 : c1.accts mKey = some mAcct1) (hM2 : c2.accts mKey = some mAcct2)
    (hP1 : c1.accts pKey = some pAcct1) (hP2 : c2.accts pKey = some pAcct2)
    (hLiveD1 : isLiveDexAcct df.percProgId dAcct1) (hLiveD2 : isLiveDexAcct df.percProgId dAcct2)
    (hLiveM1 : isLiveMktAcct df.percProgId mAcct1) (hLiveM2 : isLiveMktAcct df.percProgId mAcct2)
    (hLiveP1 : isLivePflAcct df.percProgId pAcct1) (hLiveP2 : isLivePflAcct df.percProgId pAcct2)
    (hExtra : ∀ lKey l1 l2, extraPfl = some (lKey, l1, l2) →
      c1.accts lKey = some l1 ∧ c2.accts lKey = some l2 ∧
      isLivePflAcct df.percProgId l1 ∧ isLivePflAcct df.percProgId l2 ∧
      acctPflDex l2 = acctPflDex l1 ∧ acctPflOwner l2 = acctPflOwner l1 ∧
      acctPflMatcherCtx l2 = acctPflMatcherCtx l1 ∧
      (∀ u, acctPflDex l1 = df.dexKey → acctPflOwner l1 = u →
        ∃ ev : BoundedStepEvent, BoundedEventValid df u lKey c1 c2 signers ev))
    (hSplOwners : 0 < liqFee.toNat →
      (∀ a, c1.accts vaultPdaKey = some a → a.owner = splTokenProgId) ∧
      (∀ a, c2.accts vaultPdaKey = some a → a.owner = splTokenProgId) ∧
      (∀ a, c1.accts liqTokKey = some a → a.owner = splTokenProgId) ∧
      (∀ a, c2.accts liqTokKey = some a → a.owner = splTokenProgId))
    (hDFrozen : ∀ i, DexBirthFrozenOff i → byteArrayRead dAcct2.data i = byteArrayRead dAcct1.data i)
    (hMFrozen : ∀ i, MktBirthFrozenOff i → byteArrayRead mAcct2.data i = byteArrayRead mAcct1.data i)
    (hPDex2 : acctPflDex pAcct2 = acctPflDex pAcct1)
    (hPOwn2 : acctPflOwner pAcct2 = acctPflOwner pAcct1)
    (hPMatch2 : acctPflMatcherCtx pAcct2 = acctPflMatcherCtx pAcct1)
    (hMktOracleEq : acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 ∧
      acctMktKLong mAcct2 = acctMktKLong mAcct1 ∧ acctMktKShort mAcct2 = acctMktKShort mAcct1)
    (hMktMaxFront : ChainMktMaxFrontValid df.percProgId mAcct1 → ChainMktMaxFrontValid df.percProgId mAcct2)
    (hMktPotMutex : ChainMktPotMutex df.percProgId mAcct1 → ChainMktPotMutex df.percProgId mAcct2)
    (hMktInsStep : ChainMktMaxFrontValid df.percProgId mAcct1 → MktInsStepLaw df.percProgId signers mAcct1 mAcct2)
    (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hLegAct : acctLegActive pAcct1 slotIdx.toNat ≠ 0)
    (hLegMkt : acctLegMarket pAcct1 slotIdx.toNat = mKey)
    (hOtherLegs : otherLegsBytesEq pAcct1 pAcct2 slotIdx.toNat)
    (hPflFw : acctPflTotalCap pAcct1 - ((acctPflCapital pAcct1).toNat + (acctLegLockedMm pAcct1 slotIdx.toNat).toNat) ≤
      acctPflTotalCap pAcct2)
    (hDexCons : ChainDexConserved df c1 → ChainDexConserved df c2)
    (hNb2 : ChainMktNoBankruptcyNoAdl df.percProgId mAcct1 → ChainMktAdlProRataInv df.percProgId mAcct1 →
      ChainMktNoBankruptcyNoAdl df.percProgId mAcct2)
    (hAdl2 : ChainMktNoBankruptcyNoAdl df.percProgId mAcct1 → ChainMktAdlProRataInv df.percProgId mAcct1 →
      ChainMktAdlProRataInv df.percProgId mAcct2)
    (sRec : SettleRecord) (hSRecPfl : sRec.pflKey = pKey) (hSRecMkt : sRec.mktKey = mKey)
    (hSRecIdx : sRec.slotIdx = slotIdx.toNat) (hSRecVal : sRec.valid)
    (hSRecLink : sRec.linkedToChain df.percProgId c1)
    (ev : MktValueEvent) (hEvMkt : ev.mktKey = mKey) (hEvSfLe : ev.shortfall ≤ sRec.shortfall)
    (hEvAdl : ev.adlTriggered = true → 0 < ev.shortfall)
    (hEvEq : ev.haircut + ev.frontWriteOff + (acctMktTotalPosPnl mAcct2).toNat + (acctMktRealizedPool mAcct1).toNat +
      (acctMktInsFronted mAcct2).toNat + ev.loss =
      (acctMktTotalPosPnl mAcct1).toNat + (acctMktRealizedPool mAcct2).toNat +
        (acctMktInsFronted mAcct1).toNat + ev.dust + ev.gain + ev.shortfall)
    (hEvAdlMono : ev.shortfall = 0 → AdlScaleBound mAcct1 →
      (acctMktAdlLong mAcct1).toNat ≤ (acctMktAdlLong mAcct2).toNat ∧
      (acctMktAdlShort mAcct1).toNat ≤ (acctMktAdlShort mAcct2).toNat)
    (hDef0 : acctMktDeficitMode mAcct1 = 0 → acctMktDeficitMode mAcct2 ≠ 0 → 0 < sRec.shortfall)
    (liqObj : CompiledLiqTriggerAndFee) (hLiqVal : liqObj.valid)
    (WKey : Pubkey → Prop)
    (hWKeyEq : ∀ k, WKey k ↔
      k = dKey ∨ k = mKey ∨ k = pKey ∨
      (∃ lKey l1 l2, extraPfl = some (lKey, l1, l2) ∧ k = lKey) ∨
      (0 < liqFee.toNat ∧ (k = vaultPdaKey ∨ k = liqTokKey)))
    (hUnt : ∀ k, ¬ dirtyKeysWithNew c1 metas WKey k → c2.accts k = c1.accts k)
    (hExist : ∀ k a1, c1.accts k = some a1 → ¬ WKey k → c2.accts k = some a1)
    (hNoNew : ∀ k a2, c2.accts k = some a2 → ¬ WKey k → 0 < a2.data.size → c1.accts k = some a2) :
    StepSummaryPost df c1 c2 signers := by
  have hSplNotPerc : ∀ (k : Pubkey) (a : ChainAcct),
      (0 < liqFee.toNat ∧ (k = vaultPdaKey ∨ k = liqTokKey)) →
      (c1.accts k = some a ∨ c2.accts k = some a) → a.owner ≠ df.percProgId := by
    rintro k a ⟨hPos, rfl | rfl⟩ (h1 | h2) hEq
    · exact df.percProgNeSpl (hEq.symm.trans ((hSplOwners hPos).1 a h1))
    · exact df.percProgNeSpl (hEq.symm.trans ((hSplOwners hPos).2.1 a h2))
    · exact df.percProgNeSpl (hEq.symm.trans ((hSplOwners hPos).2.2.1 a h1))
    · exact df.percProgNeSpl (hEq.symm.trans ((hSplOwners hPos).2.2.2 a h2))
  exact mkSummary_Generic (WKey := WKey)
    hM1 hM2 hLiveM2 hMFrozen hMktOracleEq hExist hNoNew hUnt
    (fun k a hk h1' hcl => by
      rcases (hWKeyEq k).mp hk with rfl | rfl | rfl | ⟨lKey, l1, l2, hEx, hEq⟩ | hSpl
      · rw [hD1] at h1'; cases h1'; exact isLiveDexAcct_not_closed hLiveD1 hcl
      · rw [hM1] at h1'; cases h1'; exact isLiveMktAcct_not_closed hLiveM1 hcl
      · rw [hP1] at h1'; cases h1'; exact isLivePflAcct_not_closed hLiveP1 hcl
      · obtain ⟨hL1, _, hLiveL1, _⟩ := hExtra lKey l1 l2 hEx
        rw [hEq, hL1] at h1'; cases h1'; exact isLivePflAcct_not_closed hLiveL1 hcl
      · exact hSplNotPerc k a hSpl (Or.inl h1') hcl.1)
    (fun k a hk hne hIn hlm => by
      rcases (hWKeyEq k).mp hk with rfl | rfl | rfl | ⟨lKey, l1, l2, hEx, hEq⟩ | hSpl
      · exact hIn.elim (fun h => by rw [hD1] at h; cases h; exact isLiveDexAcct_not_mkt hLiveD1 hlm)
                       (fun h => by rw [hD2] at h; cases h; exact isLiveDexAcct_not_mkt hLiveD2 hlm)
      · exact absurd rfl hne
      · exact hIn.elim (fun h => by rw [hP1] at h; cases h; exact isLivePflAcct_not_mkt hLiveP1 hlm)
                       (fun h => by rw [hP2] at h; cases h; exact isLivePflAcct_not_mkt hLiveP2 hlm)
      · obtain ⟨hL1, hL2, hLiveL1, hLiveL2, _⟩ := hExtra lKey l1 l2 hEx
        exact hIn.elim (fun h => by rw [hEq, hL1] at h; cases h; exact isLivePflAcct_not_mkt hLiveL1 hlm)
                       (fun h => by rw [hEq, hL2] at h; cases h; exact isLivePflAcct_not_mkt hLiveL2 hlm)
      · exact hSplNotPerc k a hSpl hIn hlm.1)
    (fun m a2 hm hNone h2' hlm2 => by
      rcases (hWKeyEq m).mp hm with rfl | rfl | rfl | ⟨lKey, l1, l2, hEx, hEq⟩ | hSpl
      · rw [hD1] at hNone; cases hNone
      · rw [hM1] at hNone; cases hNone
      · rw [hP1] at hNone; cases hNone
      · obtain ⟨hL1, _⟩ := hExtra lKey l1 l2 hEx; rw [hEq, hL1] at hNone; cases hNone
      · exact hSplNotPerc m a2 hSpl (Or.inr h2') hlm2.1)
    hDexCons
    (fun a1 a2 h1' h2' hld1 => by
      by_cases hk : WKey df.dexKey
      · rcases (hWKeyEq df.dexKey).mp hk with hEq | hEq | hEq | ⟨lKey, l1, l2, hEx, hEq⟩ | hSpl
        · rw [hEq, hD1] at h1'; rw [hEq, hD2] at h2'; cases h1'; cases h2'; exact ⟨hLiveD2, hDFrozen⟩
        · rw [hEq, hM1] at h1'; cases h1'; exact absurd hld1 (isLiveMktAcct_not_dex hLiveM1)
        · rw [hEq, hP1] at h1'; cases h1'; exact absurd hld1 (isLivePflAcct_not_dex hLiveP1)
        · obtain ⟨hL1, _, hLiveL1, _⟩ := hExtra lKey l1 l2 hEx
          rw [hEq, hL1] at h1'; cases h1'; exact absurd hld1 (isLivePflAcct_not_dex hLiveL1)
        · exact absurd hld1.1 (hSplNotPerc df.dexKey a1 hSpl (Or.inl h1'))
      · rw [hExist df.dexKey a1 h1' hk] at h2'; cases h2'; exact ⟨hld1, fun _ _ => rfl⟩)
    (fun pk a1 hk h1' hlp1 => by
      rcases (hWKeyEq pk).mp hk with rfl | rfl | rfl | ⟨lKey, l1, l2, hEx, hEq⟩ | hSpl
      · rw [hD1] at h1'; cases h1'; exact absurd hlp1 (isLiveDexAcct_not_pfl hLiveD1)
      · rw [hM1] at h1'; cases h1'; exact absurd hlp1 (isLiveMktAcct_not_pfl hLiveM1)
      · rw [hP1] at h1'; cases h1'; exact ⟨pAcct2, hP2, hLiveP2, hPOwn2, hPDex2, hPMatch2⟩
      · obtain ⟨hL1, hL2, _, hLiveL2, hLDex2, hLOwn2, hLMatch2, _⟩ := hExtra lKey l1 l2 hEx
        rw [hEq, hL1] at h1'; cases h1'; rw [hEq]; exact ⟨l2, hL2, hLiveL2, hLOwn2, hLDex2, hLMatch2⟩
      · exact absurd hlp1.1 (hSplNotPerc pk a1 hSpl (Or.inl h1')))
    hMktMaxFront hMktPotMutex hMktInsStep
    [sRec] (fun r hr => by simp only [List.mem_singleton] at hr; rw [hr]; exact ⟨hSRecVal, hSRecLink⟩)
    [ev] (fun e he => by simp only [List.mem_singleton] at he; subst e; simp [hSRecMkt, hEvMkt, hEvSfLe])
    hNb2 hAdl2
    (fun _ _ _ => ⟨ev, Or.inl (by simp), hEvMkt, hEvAdl, hEvEq, hEvAdlMono⟩)
    (fun u pk a1 hk h1' hlp hdex hown => by
      rcases (hWKeyEq pk).mp hk with rfl | rfl | rfl | ⟨lKey, l1, l2, hEx, hEq⟩ | hSpl
      · rw [hD1] at h1'; cases h1'; exact absurd hlp (isLiveDexAcct_not_pfl hLiveD1)
      · rw [hM1] at h1'; cases h1'; exact absurd hlp (isLiveMktAcct_not_pfl hLiveM1)
      · rw [hP1] at h1'; cases h1'
        exact ⟨.liquidation mKey slotIdx.toNat sRec liqObj,
          hSlotLt, hSRecPfl, hSRecMkt, hSRecIdx, hSRecVal, hSRecLink, hLiqVal,
          pAcct1, pAcct2, hP1, hP2, hLiveP1, hLiveP2,
          hPDex2.trans hdex, hPOwn2.trans hown, hLegAct, hLegMkt, hOtherLegs, hPflFw⟩
      · obtain ⟨hL1, _, _, _, _, _, _, hLEv⟩ := hExtra lKey l1 l2 hEx
        rw [hEq, hL1] at h1'; cases h1'; rw [hEq]; exact hLEv u hdex hown
      · exact absurd hlp.1 (hSplNotPerc pk a1 hSpl (Or.inl h1')))
    (fun hDef1 hDef2 => ⟨sRec, by simp, hSRecMkt, hDef0 hDef1 hDef2⟩)

/-- Shared SPL Token slot commit helper for Op 12 (`vaultPda` at slot 5 or `liqTok` at slot 3)
    when `0 < liqFee.toNat`: lifts `owner = splTokenProgId`, `dataLen = 165`, `isWritable`,
    and tight `[0..64) ∪ [72..165)` byte preservation across `commitTx`. -/
private theorem liq_spl_slot_commit
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {sPost : SvmState} {W : UInt64 → Prop}
    (hB : AgaveTxBounds c metas signers ix)
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hMem : memEqOutside sPost.mem (serializeTx c metas signers ix progId).mem (MemStackOr W))
    (hMetaDisj : ∀ x : UInt64, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) x → ¬ W x)
    (hOwnPre : accOwner (serializeTx c metas signers ix progId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = splTokenProgId)
    (hDLPre : (serializeTx c metas signers ix progId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = 165)
    (hWrtPre : (serializeTx c metas signers ix progId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accIsWritableOffset) ≠ 0)
    (hTight : ∀ (v1 : ChainAcct), c.accts (metas[j]'hj).key = some v1 → v1.splDelegateOpt = 0 →
      ∀ i : Nat, i < 165 → (i < 64 ∨ 72 ≤ i) →
        sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i) =
          (serializeTx c metas signers ix progId).mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i)) :
    let k := (metas[j]'hj).key
    let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
    let c2 := commitTx c metas signers sPost
    (c.acctOrEmpty k).data.size = 165 ∧
    (∀ a, c.accts k = some a → a.owner = splTokenProgId) ∧
    (∀ a, c2.accts k = some a → a.owner = splTokenProgId) ∧
    (∀ v1 : ChainAcct, c.accts k = some v1 → v1.isInitSplTokenV1 → v1.splDelegateOpt = 0 →
      ∃ v2 : ChainAcct, c2.accts k = some v2 ∧ v2.isInitSplTokenV1 ∧
        v2.splMint = v1.splMint ∧ v2.splOwner = v1.splOwner ∧ v2.splDelegateOpt = 0 ∧
        v2.splAmount = sPost.readU64 (AccountView.dataPtr p + 64)) := by
  intro k p c2
  have hInfo := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hOwnOr : (c.acctOrEmpty k).owner = splTokenProgId := hInfo.2.2.2.2.1.symm.trans hOwnPre
  have hSzOr : (c.acctOrEmpty k).data.size = 165 := by
    have hEq := hInfo.2.2.2.2.2.2.1.symm.trans hDLPre
    have hSzLt : (c.acctOrEmpty k).data.size < 2 ^ 64 := by have := hInfo.2.1; dsimp only [k]; omega
    have := congrArg UInt64.toNat hEq
    rw [UInt64.toNat_ofNat_of_lt' hSzLt] at this; exact this
  have hWrt : metaIsWritable metas k = true := hInfo.2.2.2.2.2.2.2.2.1.mp hWrtPre
  have hExist1 : ∃ a1, c.accts k = some a1 := by
    cases h : c.accts k with
    | none =>
      exfalso; unfold Chain.acctOrEmpty at hOwnOr; rw [h] at hOwnOr
      exact (by decide : Pubkey.zero ≠ splTokenProgId) hOwnOr
    | some a1 => exact ⟨a1, rfl⟩
  rcases hExist1 with ⟨a1, hA1⟩
  have hOwn1 : a1.owner = splTokenProgId := by unfold Chain.acctOrEmpty at hOwnOr; rw [hA1] at hOwnOr; exact hOwnOr
  have hSz1 : a1.data.size = 165 := by unfold Chain.acctOrEmpty at hSzOr; rw [hA1] at hSzOr; exact hSzOr
  rcases commitTx_written_slot_read hB hA1 hj rfl hnd hWrt hMem hMetaDisj with
    ⟨a2, hA2, hOwn2, hSz2, _, hByte2, hU32_2, hU64_2, hPk2⟩
  refine ⟨hSzOr,
    fun a ha => by rw [hA1] at ha; cases ha; exact hOwn1,
    fun a ha => by rw [hA2] at ha; cases ha; exact hOwn2.trans hOwn1,
    fun v1 hv1 hInit hDel0 => ?_⟩
  rw [hA1] at hv1; cases hv1
  have hByteEq : ∀ i : Nat, i < 165 → (i < 64 ∨ 72 ≤ i) → byteArrayRead a2.data i = byteArrayRead a1.data i := by
    intro i hi hne
    rw [hByte2 i (by rw [hSz1]; exact hi), hTight a1 hA1 hDel0 i hi hne]
    have hPreB := hInfo.2.2.2.2.2.2.2.2.2 i (by rw [hSzOr]; exact hi)
    unfold Chain.acctOrEmpty at hPreB; rw [hA1] at hPreB; exact hPreB
  refine ⟨a2, hA2, ⟨hOwn2.trans hInit.1, hSz2.trans hInit.2.1, ?_⟩, ?_, ?_, ?_, ?_⟩
  · unfold ChainAcct.splState; rw [hByteEq 108 (by decide) (Or.inr (by decide))]; exact hInit.2.2
  · unfold ChainAcct.splMint; exact Spec.byteArrayReadPubkey_eq_of_bytes fun b hb => hByteEq (0 + b) (by omega) (Or.inl (by omega))
  · unfold ChainAcct.splOwner; exact Spec.byteArrayReadPubkey_eq_of_bytes fun b hb => hByteEq (32 + b) (by omega) (Or.inl (by omega))
  · rw [← hDel0]; unfold ChainAcct.splDelegateOpt
    exact Spec.byteArrayReadU32_eq_of_bytes fun b hb => hByteEq (72 + b) (by omega) (Or.inr (by omega))
  · unfold ChainAcct.splAmount; exact hU64_2 64 (by rw [hSz1]; decide)

/-- Helper: any address inside `inSpan p w` of a non-dup slot `j` with `p + w ≤ accPtr j + 88 + data.size + 10240`
    is disjoint from `inSlotOwnerDataLen (accPtr i)` for every other non-dup slot `i ≠ j`. -/
private theorem inSlotOwnerDataLen_disj_other_slot
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {p w x : UInt64}
    (hLo : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ p.toNat)
    (hHi : p.toNat + w.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 +
      (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat)
    (hInI : inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) x)
    (hInW : inSpan p w x) : False := by
  have hDisj := serializeTx_nonDup_disj_slots c metas signers ix Pubkey.zero hB hi hj hne hndi hndj
  have hInfoI := serializeTx_slot_info c metas signers ix Pubkey.zero hB hi hndi
  have hNW := hInfoI.2.1
  have hOwn : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + ABI.accOwnerOffset).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 40 :=
    u64_add_toNat_noWrap (by have : ABI.accOwnerOffset.toNat = 40 := rfl; omega)
  have hDL : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + ABI.accDataLenOffset).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 80 :=
    u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
  rcases hInI with hO | hD
  · unfold inSpanNat at hO; unfold inSpan at hInW; rw [hOwn] at hO; omega
  · unfold inSpanNat at hD; unfold inSpan at hInW; rw [hDL] at hD; omega

/-- Helper: `inSlotOwnerDataLen p x` is disjoint from `p + ABI.accLamportsOffset` (8 B) and
    `AccountView.dataPtr p + off` (any `w`). -/
private theorem inSlotOwnerDataLen_disj_same_slot
    {p : AccountView} (hNW : p.toNat + 88 + 165 < 2 ^ 64) {x : UInt64}
    (hIn : inSlotOwnerDataLen p x) :
    ¬ inSpan (p + ABI.accLamportsOffset) 8 x ∧
    ∀ (off w : UInt64), p.toNat + 88 + off.toNat + w.toNat < 2 ^ 64 →
      ¬ inSpan (AccountView.dataPtr p + off) w x := by
  have hOwn : (p + ABI.accOwnerOffset).toNat = p.toNat + 40 :=
    u64_add_toNat_noWrap (by have : ABI.accOwnerOffset.toNat = 40 := rfl; omega)
  have hDL : (p + ABI.accDataLenOffset).toNat = p.toNat + 80 :=
    u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
  have hLam : (p + ABI.accLamportsOffset).toNat = p.toNat + 72 :=
    u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  have hDP := dataPtr_toNat_of_lt (a := p) (by omega)
  constructor
  · intro hL; rcases hIn with hO | hD
    · unfold inSpanNat at hO; unfold inSpan at hL; rw [hOwn] at hO; rw [hLam] at hL
      have : (8 : UInt64).toNat = 8 := rfl; omega
    · unfold inSpanNat at hD; unfold inSpan at hL; rw [hDL] at hD; rw [hLam] at hL
      have : (8 : UInt64).toNat = 8 := rfl; omega
  · intro off w hFit hW
    have hPO : (AccountView.dataPtr p + off).toNat = p.toNat + 88 + off.toNat := by
      rw [u64_add_toNat_noWrap (by omega), hDP]
    rcases hIn with hO | hD
    · unfold inSpanNat at hO; unfold inSpan at hW; rw [hOwn] at hO; rw [hPO] at hW; omega
    · unfold inSpanNat at hD; unfold inSpan at hW; rw [hDL] at hD; rw [hPO] at hW; omega

/-- Helper: `inSpan (p + ABI.accLamportsOffset) 8 x` is inside `inSlotFull p dataSize x`. -/
private theorem inSpan_lamports_sub_inSlotFull {p x : UInt64} {dataSize : Nat}
    (hNW : p.toNat + 88 + dataSize + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hx : inSpan (p + ABI.accLamportsOffset) 8 x) : inSlotFull p dataSize x := by
  have hLam : (p + ABI.accLamportsOffset).toNat = p.toNat + 72 :=
    u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega)
  unfold inSlotFull inSpanNat; unfold inSpan at hx; rw [hLam] at hx
  have : (8 : UInt64).toNat = 8 := rfl; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega

/-- Unified Op 12 memory footprint predicate on `sPre → sPost` for Mode 0 (`lDataOpt = none`)
    AND Mode 1 (`lDataOpt = some lData`). -/
private def LiqFootprint (dData mData fData slotIdx : UInt64) (lDataOpt : Option Ptr)
    (vaultPda liqTok : AccountView) (liqFee : UInt64) (x : UInt64) : Prop :=
  SettleRefreshFootprint dData mData fData slotIdx x ∨
  inSpan (dData + DexOff.vaultBalance) 8 x ∨
  inSpan (mData + MktOff.activeLegs) 8 x ∨
  inSpan (fData + PflOff.legCount) 1 x ∨
  (match lDataOpt with
   | none =>
     inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨
     inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨
     inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x
   | some lData => PflMutableFootprint lData x) ∨
  (0 < liqFee.toNat ∧ (
    inSpan (AccountView.dataPtr vaultPda + 64) 65 x ∨ inSpan (AccountView.dataPtr liqTok + 64) 8 x ∨
    inSpan (vaultPda + ABI.accLamportsOffset) 8 x ∨ inSpan (liqTok + ABI.accLamportsOffset) 8 x))

/-- Helper: any address `x` inside slot `p`'s full region is disjoint from slot `q`'s SPL writes. -/
private theorem not_inSpan_spl_writes_of_disj_slot
    {p q x : UInt64} {szP szQ : Nat}
    (hDisj : p.toNat + 88 + szP + ABI.maxPermittedDataIncrease.toNat ≤ q.toNat ∨
             q.toNat + 88 + szQ + ABI.maxPermittedDataIncrease.toNat ≤ p.toNat)
    (hNWq : q.toNat + 88 + szQ + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hInP : p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 88 + szP + ABI.maxPermittedDataIncrease.toNat) :
    ¬ inSpan (AccountView.dataPtr q + 64) 65 x ∧
    ¬ inSpan (AccountView.dataPtr q + 64) 8 x ∧
    ¬ inSpan (q + ABI.accLamportsOffset) 8 x := by
  have h10240 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDPq := dataPtr_toNat_of_lt (a := q) (by omega)
  have hQ64 : (AccountView.dataPtr q + 64).toNat = q.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by rw [hDPq]; have : (64 : UInt64).toNat = 64 := rfl; omega), hDPq]; rfl
  have hQLam : (q + ABI.accLamportsOffset).toNat = q.toNat + 72 :=
    u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · unfold inSpan at h; rw [hQ64] at h; have : (65 : UInt64).toNat = 65 := rfl; omega
  · unfold inSpan at h; rw [hQ64] at h; have : (8 : UInt64).toNat = 8 := rfl; omega
  · unfold inSpan at h; rw [hQLam] at h; have : (8 : UInt64).toNat = 8 := rfl; omega

/-- Helper: any address `x` inside slot `p`'s full region is disjoint from slot `q`'s data buffer. -/
private theorem not_inSpan_data_of_disj_slot
    {p q x : UInt64} {szP : Nat} {szQ : UInt64}
    (hDisj : p.toNat + 88 + szP + ABI.maxPermittedDataIncrease.toNat ≤ q.toNat ∨
             q.toNat + 88 + szQ.toNat + ABI.maxPermittedDataIncrease.toNat ≤ p.toNat)
    (hNWq : q.toNat + 88 + szQ.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hInP : p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 88 + szP + ABI.maxPermittedDataIncrease.toNat) :
    ¬ inSpan (AccountView.dataPtr q) szQ x := by
  have hDPq := dataPtr_toNat_of_lt (a := q) (by omega)
  intro h; unfold inSpan at h; rw [hDPq] at h; omega

/-- Helper: byte `i < 64 ∨ 72 ≤ i` of SPL account `q` is disjoint from its amount (64..71) and lamports. -/
private theorem not_inSpan_same_spl_writes {q : UInt64} {i : Nat}
    (hNWq : q.toNat + 88 + 165 < 2 ^ 64) (hi : i < 165) (hne : i < 64 ∨ 72 ≤ i) :
    let x := AccountView.dataPtr q + UInt64.ofNat i
    ¬ inSpan (AccountView.dataPtr q + 64) 8 x ∧ ¬ inSpan (q + ABI.accLamportsOffset) 8 x := by
  intro x
  have hDPq := dataPtr_toNat_of_lt (a := q) (by omega)
  have hPi : x.toNat = q.toNat + 88 + i := by
    dsimp only [x]; rw [u64_add_ofNat_toNat_noWrap (by rw [hDPq]; omega), hDPq]
  have hQ64 : (AccountView.dataPtr q + 64).toNat = q.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by rw [hDPq]; have : (64 : UInt64).toNat = 64 := rfl; omega), hDPq]; rfl
  have hQLam : (q + ABI.accLamportsOffset).toNat = q.toNat + 72 :=
    u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold inSpan at h; rw [hPi, hQ64] at h; have : (8 : UInt64).toNat = 8 := rfl; omega
  · unfold inSpan at h; rw [hPi, hQLam] at h; have : (8 : UInt64).toNat = 8 := rfl; omega

/-- Helper: any address `x` inside `inSpan (dataPtr p) szP` is disjoint from SPL fee writes on `(v, l)`. -/
private theorem not_inSpan_spl_pair_of_inSpan_data
    {p v l x : UInt64} {szP : UInt64} {szV szL : Nat}
    (hDisjPV : p.toNat + 88 + szP.toNat + ABI.maxPermittedDataIncrease.toNat ≤ v.toNat ∨
               v.toNat + 88 + szV + ABI.maxPermittedDataIncrease.toNat ≤ p.toNat)
    (hDisjPL : p.toNat + 88 + szP.toNat + ABI.maxPermittedDataIncrease.toNat ≤ l.toNat ∨
               l.toNat + 88 + szL + ABI.maxPermittedDataIncrease.toNat ≤ p.toNat)
    (hNWp : p.toNat + 88 + szP.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hNWv : v.toNat + 88 + szV + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hNWl : l.toNat + 88 + szL + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hInP : inSpan (AccountView.dataPtr p) szP x) :
    ¬ inSpan (AccountView.dataPtr v + 64) 65 x ∧
    ¬ inSpan (AccountView.dataPtr l + 64) 8 x ∧
    ¬ inSpan (v + ABI.accLamportsOffset) 8 x ∧
    ¬ inSpan (l + ABI.accLamportsOffset) 8 x := by
  have hDPp := dataPtr_toNat_of_lt (a := p) (by omega)
  have hInSlot : p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 88 + szP.toNat + ABI.maxPermittedDataIncrease.toNat := by
    unfold inSpan at hInP; rw [hDPp] at hInP; omega
  have hV := not_inSpan_spl_writes_of_disj_slot hDisjPV hNWv hInSlot
  have hL := not_inSpan_spl_writes_of_disj_slot hDisjPL hNWl hInSlot
  exact ⟨hV.1, hL.2.1, hV.2.2, hL.2.2⟩

/-- Shared Op 12 SPL fee-transfer commit proof for slots 5 (`vaultPda`) & 3 (`liqTok`). -/
private theorem liq_spl_commit_pair
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPreFee sFee sPost : SvmState)
    (hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (h3 : 3 < metas.length) (h5 : 5 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    (hOrD : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat)
    (hOrM : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat)
    (hOrP : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat)
    (hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)))
    (hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)))
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)))
    (slotIdx liqFee : UInt64) (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    {W : UInt64 → Prop}
    (hMem : memEqOutside sPost.mem (serializeTx c metas signers ix df.percProgId).mem (MemStackOr W))
    (hMetaDisj5 : ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) x → ¬ W x)
    (hMetaDisj3 : ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) x → ¬ W x)
    (hPreFeeToPre : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ SettleRefreshFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx x →
      sPreFee.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hPre5 : ∀ x, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (88 + SPL_TOKEN_SIZE) x →
      sPreFee.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hPre3 : ∀ x, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (88 + SPL_TOKEN_SIZE) x →
      sPreFee.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hPost5 : ∀ x, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (88 + SPL_TOKEN_SIZE) x →
      sPost.mem x = sFee.mem x)
    (hPost3 : ∀ x, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (88 + SPL_TOKEN_SIZE) x →
      sPost.mem x = sFee.mem x)
    (hFeeFrame : LiqFeeFrame (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) slotIdx liqFee sPreFee sFee)
    (hFeeSpl : LiqFeeSpl (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) slotIdx liqFee sPreFee sFee)
    (hMetaPreFee : sPreFee.callerProgramId = (serializeTx c metas signers ix df.percProgId).callerProgramId)
    (hPos : 0 < liqFee.toNat) :
    (c.acctOrEmpty (metas[5]'h5).key).data.size = 165 ∧ (c.acctOrEmpty (metas[3]'h3).key).data.size = 165 ∧
    (∀ a, c.accts (metas[5]'h5).key = some a → a.owner = splTokenProgId) ∧
    (∀ a, (commitTx c metas signers sPost).accts (metas[5]'h5).key = some a → a.owner = splTokenProgId) ∧
    (∀ a, c.accts (metas[3]'h3).key = some a → a.owner = splTokenProgId) ∧
    (∀ a, (commitTx c metas signers sPost).accts (metas[3]'h3).key = some a → a.owner = splTokenProgId) ∧
    ((metas[0]'h0).key ≠ df.dexKey → (metas[5]'h5).key ≠ df.vaultPdaKey) ∧
    (∀ v1 : ChainAcct, c.accts (metas[5]'h5).key = some v1 → v1.isInitSplTokenV1 → v1.splDelegateOpt = 0 →
      ∃ v2 : ChainAcct, (commitTx c metas signers sPost).accts (metas[5]'h5).key = some v2 ∧ v2.isInitSplTokenV1 ∧
        v2.splMint = v1.splMint ∧ v2.splOwner = v1.splOwner ∧ v2.splDelegateOpt = 0 ∧
        v2.splAmount.toNat + liqFee.toNat = v1.splAmount.toNat) ∧
    (∀ v1 : ChainAcct, c.accts (metas[3]'h3).key = some v1 → v1.isInitSplTokenV1 → v1.splDelegateOpt = 0 →
      ∃ v2 : ChainAcct, (commitTx c metas signers sPost).accts (metas[3]'h3).key = some v2 ∧ v2.isInitSplTokenV1 ∧
        v2.splMint = v1.splMint ∧ v2.splOwner = v1.splOwner ∧ v2.splDelegateOpt = 0 ∧
        v2.splAmount.toNat = v1.splAmount.toNat + liqFee.toNat) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let dex := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0
  let mkt := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1
  let pfl := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2
  let liqTok := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3
  let vaultPda := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5
  let dKey := (metas[0]'h0).key; let liqTokKey := (metas[3]'h3).key; let vaultPdaKey := (metas[5]'h5).key
  have hInfo0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hInfo1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hInfo2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hInfo3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hInfo5 := serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5
  have hDexToN : dex.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat := rfl
  have hMktToN : mkt.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat := rfl
  have hPflToN : pfl.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2).toNat := rfl
  have hLiqTokToN : liqTok.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat := rfl
  have hVaultToN : vaultPda.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat := rfl
  have hDDataToN' : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)).toNat = (AccountView.dataPtr dex).toNat := rfl
  have hMDataToN' : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)).toNat = (AccountView.dataPtr mkt).toNat := rfl
  have hFDataToN' : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat = (AccountView.dataPtr pfl).toNat := rfl
  have hVKeySz : (c.acctOrEmpty vaultPdaKey).data.size = (c.acctOrEmpty (metas[5]'h5).key).data.size := rfl
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  obtain ⟨hOwnV5, hOwnL3, hDLV5, hDLL3, hWrV5, hWrL3, hSigPda5, hAmtLe5, hNoOv3, hVAmt', hLAmt', hDel0Frame⟩ := hFeeSpl hPos
  have h253 : (88 + SPL_TOKEN_SIZE).toNat = 253 := by decide
  have hDP5 := dataPtr_toNat_of_lt (a := vaultPda) (by have := hInfo5.2.1; omega)
  have hDP3 := dataPtr_toNat_of_lt (a := liqTok) (by have := hInfo3.2.1; omega)
  have hIn5 : ∀ (p w : UInt64), vaultPda.toNat ≤ p.toNat → p.toNat + w.toNat ≤ vaultPda.toNat + 253 →
      ∀ x, inSpan p w x → inSpan vaultPda (88 + SPL_TOKEN_SIZE) x := fun p w h1' h2' x hx =>
    ⟨by unfold inSpan at hx; omega, by unfold inSpan at hx; omega⟩
  have hIn3 : ∀ (p w : UInt64), liqTok.toNat ≤ p.toNat → p.toNat + w.toNat ≤ liqTok.toNat + 253 →
      ∀ x, inSpan p w x → inSpan liqTok (88 + SPL_TOKEN_SIZE) x := fun p w h1' h2' x hx =>
    ⟨by unfold inSpan at hx; omega, by unfold inSpan at hx; omega⟩
  have hOwnVPre : accOwner sPre vaultPda = splTokenProgId := by
    have hO := ownerPtr_toNat_of_lt (a := vaultPda) (by have := hInfo5.2.1; omega)
    rw [← hOwnV5]; unfold accOwner; symm
    exact readPubkey_eq_of_mem_agree (by rw [hO]; have := hInfo5.2.1; omega) fun x hx =>
      hPre5 x (hIn5 _ 32 (by rw [hO]; omega) (by rw [hO]; have : (32 : UInt64).toNat = 32 := rfl; omega) x ⟨hx.1, by have : (32 : UInt64).toNat = 32 := rfl; exact hx.2⟩)
  have hOwnLPre : accOwner sPre liqTok = splTokenProgId := by
    have hO := ownerPtr_toNat_of_lt (a := liqTok) (by have := hInfo3.2.1; omega)
    rw [← hOwnL3]; unfold accOwner; symm
    exact readPubkey_eq_of_mem_agree (by rw [hO]; have := hInfo3.2.1; omega) fun x hx =>
      hPre3 x (hIn3 _ 32 (by rw [hO]; omega) (by rw [hO]; have : (32 : UInt64).toNat = 32 := rfl; omega) x ⟨hx.1, by have : (32 : UInt64).toNat = 32 := rfl; exact hx.2⟩)
  have hDLVPre : sPre.readU64 (vaultPda + ABI.accDataLenOffset) = 165 := by
    have h80 : (vaultPda + ABI.accDataLenOffset).toNat = vaultPda.toNat + 80 :=
      u64_add_toNat_noWrap (by have := hInfo5.2.1; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    rw [← hDLV5]; symm
    exact readU64_eq_of_mem_agree (by rw [h80]; have := hInfo5.2.1; omega) fun x hx =>
      hPre5 x (hIn5 _ 8 (by rw [h80]; omega) (by rw [h80]; have : (8 : UInt64).toNat = 8 := rfl; omega) x ⟨hx.1, by have : (8 : UInt64).toNat = 8 := rfl; exact hx.2⟩)
  have hDLLPre : sPre.readU64 (liqTok + ABI.accDataLenOffset) = 165 := by
    have h80 : (liqTok + ABI.accDataLenOffset).toNat = liqTok.toNat + 80 :=
      u64_add_toNat_noWrap (by have := hInfo3.2.1; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    rw [← hDLL3]; symm
    exact readU64_eq_of_mem_agree (by rw [h80]; have := hInfo3.2.1; omega) fun x hx =>
      hPre3 x (hIn3 _ 8 (by rw [h80]; omega) (by rw [h80]; have : (8 : UInt64).toNat = 8 := rfl; omega) x ⟨hx.1, by have : (8 : UInt64).toNat = 8 := rfl; exact hx.2⟩)
  have hWrVPre : sPre.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0 := by
    have h2' : (vaultPda + ABI.accIsWritableOffset).toNat = vaultPda.toNat + 2 :=
      u64_add_toNat_noWrap (by have := hInfo5.2.1; have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)
    rw [← hPre5 _ (hIn5 _ 1 (by rw [h2']; omega) (by rw [h2']; have : (1 : UInt64).toNat = 1 := rfl; omega) _ (inSpan_self_one _))]; exact hWrV5
  have hWrLPre : sPre.mem (liqTok + ABI.accIsWritableOffset) ≠ 0 := by
    have h2' : (liqTok + ABI.accIsWritableOffset).toNat = liqTok.toNat + 2 :=
      u64_add_toNat_noWrap (by have := hInfo3.2.1; have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)
    rw [← hPre3 _ (hIn3 _ 1 (by rw [h2']; omega) (by rw [h2']; have : (1 : UInt64).toNat = 1 := rfl; omega) _ (inSpan_self_one _))]; exact hWrL3
  have hDisj05 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h5 (by decide) hnd0 hnd5
  have hDisj25 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h2 h5 (by decide) hnd2 hnd5
  have hDisj35 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h3 h5 (by decide) hnd3 hnd5
  have hDisj03 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h3 (by decide) hnd0 hnd3
  have hDisj23 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h2 h3 (by decide) hnd2 hnd3
  have hDP0 := dataPtr_toNat_of_lt (a := dex) (by have := hInfo0.2.1; omega)
  have hDP2 := dataPtr_toNat_of_lt (a := pfl) (by have := hInfo2.2.1; omega)
  have h10240 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hTight5 : ∀ (v1 : ChainAcct), c.accts vaultPdaKey = some v1 → v1.splDelegateOpt = 0 →
      ∀ i : Nat, i < 165 → (i < 64 ∨ 72 ≤ i) →
        sPost.mem (AccountView.dataPtr vaultPda + UInt64.ofNat i) = sPre.mem (AccountView.dataPtr vaultPda + UInt64.ofNat i) := by
    intro v1 hv1 hDel0 i hi hne
    have hPi : (AccountView.dataPtr vaultPda + UInt64.ofNat i).toNat = vaultPda.toNat + 88 + i := by
      rw [u64_add_ofNat_toNat_noWrap (by rw [hDP5]; have := hInfo5.2.1; omega), hDP5]
    have hIn5i : inSpan vaultPda (88 + SPL_TOKEN_SIZE) (AccountView.dataPtr vaultPda + UInt64.ofNat i) :=
      ⟨by rw [hPi]; omega, by rw [hPi]; omega⟩
    have hDel0S : sPreFee.readU32 (AccountView.dataPtr vaultPda + 72) = 0 := by
      have hV72 : (AccountView.dataPtr vaultPda + 72).toNat = vaultPda.toNat + 160 := by
        rw [u64_add_toNat_noWrap (by rw [hDP5]; have := hInfo5.2.1; have : (72 : UInt64).toNat = 72 := rfl; omega), hDP5]; rfl
      rw [readU32_eq_of_mem_agree (s2 := sPre) (by rw [hV72]; have := hInfo5.2.1; omega) fun x hx =>
            hPre5 x (hIn5 _ 4 (by rw [hV72]; omega) (by rw [hV72]; have : (4 : UInt64).toNat = 4 := rfl; omega) x ⟨hx.1, by have : (4 : UInt64).toNat = 4 := rfl; exact hx.2⟩)]
      have hSzV : (c.acctOrEmpty vaultPdaKey).data.size = 165 := by
        have hEq := hInfo5.2.2.2.2.2.2.1.symm.trans hDLVPre
        have hLt : (c.acctOrEmpty vaultPdaKey).data.size < 2 ^ 64 := by have := hInfo5.2.1; omega
        have := congrArg UInt64.toNat hEq; rw [UInt64.toNat_ofNat_of_lt' hLt] at this; exact this
      have hR := serializeTx_slot_readU32 c metas signers ix df.percProgId hB h5 hnd5 72 (by rw [hSzV]; decide)
      unfold Chain.acctOrEmpty at hR; rw [hv1] at hR; exact hR.trans hDel0
    have hIn5Full : vaultPda.toNat ≤ (AccountView.dataPtr vaultPda + UInt64.ofNat i).toNat ∧
        (AccountView.dataPtr vaultPda + UInt64.ofNat i).toNat < vaultPda.toNat + 88 + (c.acctOrEmpty (metas[5]'h5).key).data.size + ABI.maxPermittedDataIncrease.toNat := by
      rw [hPi]; omega
    have hNotD5 := not_inSpan_data_of_disj_slot (szQ := DexOff.size) (by rw [hOrD] at hDisj05; exact hDisj05.symm) (by rw [← hOrD]; exact hInfo0.2.1) hIn5Full
    have hNotP5 := not_inSpan_data_of_disj_slot (szQ := PflOff.size) (by rw [hOrP] at hDisj25; exact hDisj25.symm) (by rw [← hOrP]; exact hInfo2.2.1) hIn5Full
    have hNotL5 := not_inSpan_spl_writes_of_disj_slot hDisj35.symm hInfo3.2.1 hIn5Full
    have hNotS5 := not_inSpan_same_spl_writes (q := vaultPda) (by have := hInfo5.2.1; omega) hi hne
    rw [hPost5 _ hIn5i, hDel0Frame hDel0S _ (by rw [hPi]; have := hInfo5.1; have := stack_le_accLo; omega)
          (fun h => hNotD5 (hdV.inSpan_sub (by decide) h))
          (fun h => hNotD5 (hdV.inSpan_sub (by decide) h))
          (fun h => hNotP5 (hfV.inSpan_sub (by decide) h))
          (fun h => hNotP5 (hfV.inSpan_sub (by decide) h))
          (fun h => hNotP5 (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h)))
          hNotS5.1 hNotL5.2.1 hNotS5.2 hNotL5.2.2,
        hPre5 _ hIn5i]
  have hTight3 : ∀ (v1 : ChainAcct), c.accts liqTokKey = some v1 → v1.splDelegateOpt = 0 →
      ∀ i : Nat, i < 165 → (i < 64 ∨ 72 ≤ i) →
        sPost.mem (AccountView.dataPtr liqTok + UInt64.ofNat i) = sPre.mem (AccountView.dataPtr liqTok + UInt64.ofNat i) := by
    intro _ _ _ i hi hne
    have hPi : (AccountView.dataPtr liqTok + UInt64.ofNat i).toNat = liqTok.toNat + 88 + i := by
      rw [u64_add_ofNat_toNat_noWrap (by rw [hDP3]; have := hInfo3.2.1; omega), hDP3]
    have hIn3i : inSpan liqTok (88 + SPL_TOKEN_SIZE) (AccountView.dataPtr liqTok + UInt64.ofNat i) :=
      ⟨by rw [hPi]; omega, by rw [hPi]; omega⟩
    have hIn3Full : liqTok.toNat ≤ (AccountView.dataPtr liqTok + UInt64.ofNat i).toNat ∧
        (AccountView.dataPtr liqTok + UInt64.ofNat i).toNat < liqTok.toNat + 88 + (c.acctOrEmpty (metas[3]'h3).key).data.size + ABI.maxPermittedDataIncrease.toNat := by
      rw [hPi]; omega
    have hNotD3 := not_inSpan_data_of_disj_slot (szQ := DexOff.size) (by rw [hOrD] at hDisj03; exact hDisj03.symm) (by rw [← hOrD]; exact hInfo0.2.1) hIn3Full
    have hNotP3 := not_inSpan_data_of_disj_slot (szQ := PflOff.size) (by rw [hOrP] at hDisj23; exact hDisj23.symm) (by rw [← hOrP]; exact hInfo2.2.1) hIn3Full
    have hNotV3 := not_inSpan_spl_writes_of_disj_slot hDisj35 hInfo5.2.1 hIn3Full
    have hNotS3 := not_inSpan_same_spl_writes (q := liqTok) (by have := hInfo3.2.1; omega) hi hne
    rw [hPost3 _ hIn3i, hFeeFrame _ (by rw [hPi]; have := hInfo3.1; have := stack_le_accLo; omega)
          (fun h => hNotD3 (hdV.inSpan_sub (by decide) h))
          (fun h => hNotD3 (hdV.inSpan_sub (by decide) h))
          (fun h => hNotP3 (hfV.inSpan_sub (by decide) h))
          (fun h => hNotP3 (hfV.inSpan_sub (by decide) h))
          (fun h => hNotP3 (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h)))
          (fun _ => ⟨hNotV3.1, hNotS3.1, hNotV3.2.2, hNotS3.2⟩),
        hPre3 _ hIn3i]
  obtain ⟨hSz5, hO5a, hO5b, hV2Spec⟩ := liq_spl_slot_commit hB h5 hnd5 hMem hMetaDisj5 hOwnVPre hDLVPre hWrVPre hTight5
  obtain ⟨hSz3, hO3a, hO3b, hL2Spec⟩ := liq_spl_slot_commit hB h3 hnd3 hMem hMetaDisj3 hOwnLPre hDLLPre hWrLPre hTight3
  have hV64Post : sPost.readU64 (AccountView.dataPtr vaultPda + 64) = sPre.readU64 (AccountView.dataPtr vaultPda + 64) - liqFee := by
    have hV64 : (AccountView.dataPtr vaultPda + 64).toNat = vaultPda.toNat + 152 := by
      rw [u64_add_toNat_noWrap (by rw [hDP5]; have := hInfo5.2.1; have : (64 : UInt64).toNat = 64 := rfl; omega), hDP5]; rfl
    rw [readU64_eq_of_mem_agree (s2 := sFee) (by rw [hV64]; have := hInfo5.2.1; omega) fun x hx =>
          hPost5 x (hIn5 _ 8 (by rw [hV64]; omega) (by rw [hV64]; have : (8 : UInt64).toNat = 8 := rfl; omega) x ⟨hx.1, by have : (8 : UInt64).toNat = 8 := rfl; exact hx.2⟩),
        hVAmt',
        readU64_eq_of_mem_agree (s2 := sPre) (by rw [hV64]; have := hInfo5.2.1; omega) fun x hx =>
          hPre5 x (hIn5 _ 8 (by rw [hV64]; omega) (by rw [hV64]; have : (8 : UInt64).toNat = 8 := rfl; omega) x ⟨hx.1, by have : (8 : UInt64).toNat = 8 := rfl; exact hx.2⟩)]
  have hL64Post : sPost.readU64 (AccountView.dataPtr liqTok + 64) = sPre.readU64 (AccountView.dataPtr liqTok + 64) + liqFee := by
    have hL64 : (AccountView.dataPtr liqTok + 64).toNat = liqTok.toNat + 152 := by
      rw [u64_add_toNat_noWrap (by rw [hDP3]; have := hInfo3.2.1; have : (64 : UInt64).toNat = 64 := rfl; omega), hDP3]; rfl
    rw [readU64_eq_of_mem_agree (s2 := sFee) (by rw [hL64]; have := hInfo3.2.1; omega) fun x hx =>
          hPost3 x (hIn3 _ 8 (by rw [hL64]; omega) (by rw [hL64]; have : (8 : UInt64).toNat = 8 := rfl; omega) x ⟨hx.1, by have : (8 : UInt64).toNat = 8 := rfl; exact hx.2⟩),
        hLAmt',
        readU64_eq_of_mem_agree (s2 := sPre) (by rw [hL64]; have := hInfo3.2.1; omega) fun x hx =>
          hPre3 x (hIn3 _ 8 (by rw [hL64]; omega) (by rw [hL64]; have : (8 : UInt64).toNat = 8 := rfl; omega) x ⟨hx.1, by have : (8 : UInt64).toNat = 8 := rfl; exact hx.2⟩)]
  have hV64PreEq : sPreFee.readU64 (AccountView.dataPtr vaultPda + 64) = sPre.readU64 (AccountView.dataPtr vaultPda + 64) := by
    have hV64 : (AccountView.dataPtr vaultPda + 64).toNat = vaultPda.toNat + 152 := by
      rw [u64_add_toNat_noWrap (by rw [hDP5]; have := hInfo5.2.1; have : (64 : UInt64).toNat = 64 := rfl; omega), hDP5]; rfl
    exact readU64_eq_of_mem_agree (by rw [hV64]; have := hInfo5.2.1; omega) fun x hx =>
      hPre5 x (hIn5 _ 8 (by rw [hV64]; omega) (by rw [hV64]; have : (8 : UInt64).toNat = 8 := rfl; omega) x ⟨hx.1, by have : (8 : UInt64).toNat = 8 := rfl; exact hx.2⟩)
  have hL64PreEq : sPreFee.readU64 (AccountView.dataPtr liqTok + 64) = sPre.readU64 (AccountView.dataPtr liqTok + 64) := by
    have hL64 : (AccountView.dataPtr liqTok + 64).toNat = liqTok.toNat + 152 := by
      rw [u64_add_toNat_noWrap (by rw [hDP3]; have := hInfo3.2.1; have : (64 : UInt64).toNat = 64 := rfl; omega), hDP3]; rfl
    exact readU64_eq_of_mem_agree (by rw [hL64]; have := hInfo3.2.1; omega) fun x hx =>
      hPre3 x (hIn3 _ 8 (by rw [hL64]; omega) (by rw [hL64]; have : (8 : UInt64).toNat = 8 := rfl; omega) x ⟨hx.1, by have : (8 : UInt64).toNat = 8 := rfl; exact hx.2⟩)
  have hNoUnauth : dKey ≠ df.dexKey → vaultPdaKey ≠ df.vaultPdaKey := fun hDNe hVEq => by
    rcases hSigPda5 with hSig5 | hPda5
    · have h1' : (vaultPda + ABI.accIsSignerOffset).toNat = vaultPda.toNat + 1 :=
        u64_add_toNat_noWrap (by have := hInfo5.2.1; have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)
      have hSigPre : sPre.mem (vaultPda + ABI.accIsSignerOffset) ≠ 0 := by
        rw [← hPre5 _ (hIn5 _ 1 (by rw [h1']; omega) (by rw [h1']; have : (1 : UInt64).toNat = 1 := rfl; omega) _ (inSpan_self_one _))]; exact hSig5
      have hInSig := hInfo5.2.2.2.2.2.2.2.1.mp hSigPre
      change vaultPdaKey ∈ signers at hInSig; rw [hVEq] at hInSig; exact hVaultNotSig hInSig
    · have hK0Pre : accKey sPreFee (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) = dKey := by
        have hK0 := keyPtr_toNat_of_lt (a := dex) (by have := hInfo0.2.1; omega)
        have hD01 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h1 (by decide) hnd0 hnd1
        have hD02 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h2 (by decide) hnd0 hnd2
        have hDP1 := dataPtr_toNat_of_lt (a := mkt) (by have := hInfo1.2.1; omega)
        unfold accKey
        rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [hK0]; have := hInfo0.2.1; omega) fun x hx =>
              hPreFeeToPre x (by unfold inSpanNat at hx; rw [hK0] at hx; have := hInfo0.1; have := stack_le_accLo; omega) fun hS => by
                rcases settleRefreshFootprint_sub hdV hmV hfV hSlotLt hS with h | h | h
                · unfold inSpan at h; unfold inSpanNat at hx; rw [hK0] at hx; omega
                · unfold inSpan at h; unfold inSpanNat at hx; rw [hK0] at hx; rw [hOrM] at hD01; omega
                · unfold inSpan at h; unfold inSpanNat at hx; rw [hK0] at hx; rw [hOrP] at hD02; omega]
        exact hInfo0.2.2.2.1
      have hK5Pre : accKey sPreFee (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) = vaultPdaKey := by
        have hK5 := keyPtr_toNat_of_lt (a := vaultPda) (by have := hInfo5.2.1; omega)
        unfold accKey
        rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [hK5]; have := hInfo5.2.1; omega) fun x hx =>
              hPre5 x (hIn5 _ 32 (by rw [hK5]; omega) (by rw [hK5]; have : (32 : UInt64).toNat = 32 := rfl; omega) x ⟨hx.1, by have : (32 : UInt64).toNat = 32 := rfl; exact hx.2⟩)]
        exact hInfo5.2.2.2.1
      rw [hK0Pre, hK5Pre, hVEq, hMetaPreFee] at hPda5
      have hCaller : sPre.callerProgramId = pubkeyToBytes df.percProgId := rfl
      rw [hCaller] at hPda5
      exact hDNe (tcb.vaultPdaTargetSeedUnique dKey _ (hPda5.trans tcb.vaultPdaDerived.symm)).1
  refine ⟨hSz5, hSz3, hO5a, hO5b, hO3a, hO3b, hNoUnauth, fun v1 hv1 hInit hDel0 => ?_, fun v1 hv1 hInit hDel0 => ?_⟩
  · obtain ⟨v2, hv2, hInit2, hM2, hO2, hD2, hA2⟩ := hV2Spec v1 hv1 hInit hDel0
    have hPreAmt : sPre.readU64 (AccountView.dataPtr vaultPda + 64) = v1.splAmount := by
      have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h5 hnd5 64 (by rw [hSz5]; decide)
      unfold Chain.acctOrEmpty at hR; rw [hv1] at hR; exact hR
    rw [hV64PreEq, hPreAmt] at hAmtLe5
    exact ⟨v2, hv2, hInit2, hM2, hO2, hD2, by rw [hA2, hV64Post, hPreAmt, u64_sub_toNat_noWrap hAmtLe5]; omega⟩
  · obtain ⟨v2, hv2, hInit2, hM2, hO2, hD2, hA2⟩ := hL2Spec v1 hv1 hInit hDel0
    have hPreAmt : sPre.readU64 (AccountView.dataPtr liqTok + 64) = v1.splAmount := by
      have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h3 hnd3 64 (by rw [hSz3]; decide)
      unfold Chain.acctOrEmpty at hR; rw [hv1] at hR; exact hR
    rw [hL64PreEq, hPreAmt] at hNoOv3
    exact ⟨v2, hv2, hInit2, hM2, hO2, hD2, by rw [hA2, hL64Post, hPreAmt, u64_add_toNat_noWrap hNoOv3]⟩

/-- Shared `SettleRefreshFootprint` non-membership bundle for Op 12 Mode 0 & Mode 1. -/
private theorem settleRefreshFootprint_notW_bundle
    (dData mData fData slotIdx : UInt64)
    (hdV : DexPtrValid dData) (hmV : MktPtrValid mData) (hfV : PflPtrValid fData)
    (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hDisjMF : spansDisjoint mData MktOff.size fData PflOff.size) :
    let SR := SettleRefreshFootprint dData mData fData slotIdx
    (∀ i : Nat, i < DexOff.size.toNat → (i < 88 ∨ 120 ≤ i) → ¬ SR (dData + UInt64.ofNat i)) ∧
    (∀ i : Nat, i < MktOff.size.toNat →
      (i < 5 ∨ (6 ≤ i ∧ i < 120) ∨ (128 ≤ i ∧ i < 176) ∨ (200 ≤ i ∧ i < 288) ∨ (296 ≤ i ∧ i < 352) ∨ (368 ≤ i ∧ i < 400)) →
      ¬ SR (mData + UInt64.ofNat i)) ∧
    (∀ i : Nat, i < PflOff.size.toNat → (PflBirthFrozenOff i ∨ (112 ≤ i ∧ i < 144)) → ¬ SR (fData + UInt64.ofNat i)) ∧
    (∀ otherIdx : Nat, otherIdx < MAX_LEGS.toNat → otherIdx ≠ slotIdx.toNat →
      ∀ b : Nat, b < PflOff.legStride.toNat → ¬ SR (fData + UInt64.ofNat (legOffNat otherIdx + b))) := by
  have ⟨hD, hM, hP, hO⟩ := settleRefreshFootprint_disj_all hdV hmV hfV hSlotLt hDisjDM hDisjDF hDisjMF
  exact ⟨fun i hi hOff => hD i hi (by omega),
    fun i hi hOff => hM i hi (by omega) (by omega) (by omega) (by omega),
    fun i hi hOff => hP i hi hOff, hO⟩

private theorem liq_spl_not_in_data {vaultPda liqTok p : AccountView} {sz liqFee x : UInt64} {szV szL : Nat}
    (h1' : p.toNat + 88 + sz.toNat + ABI.maxPermittedDataIncrease.toNat ≤ vaultPda.toNat ∨ vaultPda.toNat + 88 + szV + ABI.maxPermittedDataIncrease.toNat ≤ p.toNat)
    (h2' : p.toNat + 88 + sz.toNat + ABI.maxPermittedDataIncrease.toNat ≤ liqTok.toNat ∨ liqTok.toNat + 88 + szL + ABI.maxPermittedDataIncrease.toNat ≤ p.toNat)
    (hN : p.toNat + 88 + sz.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hNW5 : vaultPda.toNat + 88 + szV + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hNW3 : liqTok.toNat + 88 + szL + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hIn : inSpan (AccountView.dataPtr p) sz x) :
    ¬ (0 < liqFee.toNat ∧ (inSpan (AccountView.dataPtr vaultPda + 64) 65 x ∨ inSpan (AccountView.dataPtr liqTok + 64) 8 x ∨
        inSpan (vaultPda + ABI.accLamportsOffset) 8 x ∨ inSpan (liqTok + ABI.accLamportsOffset) 8 x)) := fun ⟨_, hs⟩ => by
  have hS := not_inSpan_spl_pair_of_inSpan_data h1' h2' hN hNW5 hNW3 hIn
  rcases hs with h | h | h | h; exact hS.1 h; exact hS.2.1 h; exact hS.2.2.1 h; exact hS.2.2.2 h

/-- Unified pointer-arithmetic footprint disjointness bundle for Op 12 Mode 0 (`lOpt = none`)
    AND Mode 1 (`lOpt = some liqPfl`). -/
private theorem liq_notW_bundle
    (dex mkt pfl liqTok vaultPda : AccountView) (lOpt : Option AccountView) (slotIdx liqFee : UInt64)
    (szL szV : Nat)
    (hdV : DexPtrValid (AccountView.dataPtr dex))
    (hmV : MktPtrValid (AccountView.dataPtr mkt))
    (hfV : PflPtrValid (AccountView.dataPtr pfl))
    (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hDisjDM : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size)
    (hDisjDF : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pfl) PflOff.size)
    (hDisjMF : spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr pfl) PflOff.size)
    (hDisj05 : dex.toNat + 88 + DexOff.size.toNat + ABI.maxPermittedDataIncrease.toNat ≤ vaultPda.toNat ∨
               vaultPda.toNat + 88 + szV + ABI.maxPermittedDataIncrease.toNat ≤ dex.toNat)
    (hDisj03 : dex.toNat + 88 + DexOff.size.toNat + ABI.maxPermittedDataIncrease.toNat ≤ liqTok.toNat ∨
               liqTok.toNat + 88 + szL + ABI.maxPermittedDataIncrease.toNat ≤ dex.toNat)
    (hDisj15 : mkt.toNat + 88 + MktOff.size.toNat + ABI.maxPermittedDataIncrease.toNat ≤ vaultPda.toNat ∨
               vaultPda.toNat + 88 + szV + ABI.maxPermittedDataIncrease.toNat ≤ mkt.toNat)
    (hDisj13 : mkt.toNat + 88 + MktOff.size.toNat + ABI.maxPermittedDataIncrease.toNat ≤ liqTok.toNat ∨
               liqTok.toNat + 88 + szL + ABI.maxPermittedDataIncrease.toNat ≤ mkt.toNat)
    (hDisj25 : pfl.toNat + 88 + PflOff.size.toNat + ABI.maxPermittedDataIncrease.toNat ≤ vaultPda.toNat ∨
               vaultPda.toNat + 88 + szV + ABI.maxPermittedDataIncrease.toNat ≤ pfl.toNat)
    (hDisj23 : pfl.toNat + 88 + PflOff.size.toNat + ABI.maxPermittedDataIncrease.toNat ≤ liqTok.toNat ∨
               liqTok.toNat + 88 + szL + ABI.maxPermittedDataIncrease.toNat ≤ pfl.toNat)
    (hNW0 : dex.toNat + 88 + DexOff.size.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hNW1 : mkt.toNat + 88 + MktOff.size.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hNW2 : pfl.toNat + 88 + PflOff.size.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hNW3 : liqTok.toNat + 88 + szL + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hNW5 : vaultPda.toNat + 88 + szV + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hLInfo : ∀ lp, lOpt = some lp →
      PflPtrValid (AccountView.dataPtr lp) ∧
      spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr lp) PflOff.size ∧
      spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr lp) PflOff.size ∧
      spansDisjoint (AccountView.dataPtr pfl) PflOff.size (AccountView.dataPtr lp) PflOff.size ∧
      (lp.toNat + 88 + PflOff.size.toNat + ABI.maxPermittedDataIncrease.toNat ≤ vaultPda.toNat ∨
       vaultPda.toNat + 88 + szV + ABI.maxPermittedDataIncrease.toNat ≤ lp.toNat) ∧
      (lp.toNat + 88 + PflOff.size.toNat + ABI.maxPermittedDataIncrease.toNat ≤ liqTok.toNat ∨
       liqTok.toNat + 88 + szL + ABI.maxPermittedDataIncrease.toNat ≤ lp.toNat) ∧
      lp.toNat + 88 + PflOff.size.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64) :
    let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt; let fData := AccountView.dataPtr pfl
    let W := LiqFootprint dData mData fData slotIdx (lOpt.map AccountView.dataPtr) vaultPda liqTok liqFee
    (∀ i : Nat, i < DexOff.size.toNat → (i < 88 ∨ 120 ≤ i) → ¬ W (dData + UInt64.ofNat i)) ∧
    (∀ i : Nat, i < MktOff.size.toNat →
      (MktBirthFrozenOff i ∨ i = 4 ∨ (80 ≤ i ∧ i < 88) ∨ (256 ≤ i ∧ i < 272) ∨ (lOpt.isSome ∧ 208 ≤ i ∧ i < 256)) →
      ¬ W (mData + UInt64.ofNat i)) ∧
    (∀ i : Nat, i < PflOff.size.toNat → (PflBirthFrozenOff i ∨ (112 ≤ i ∧ i < 144)) → ¬ W (fData + UInt64.ofNat i)) ∧
    (∀ otherIdx : Nat, otherIdx < MAX_LEGS.toNat → otherIdx ≠ slotIdx.toNat →
      ∀ b : Nat, b < PflOff.legStride.toNat → ¬ W (fData + UInt64.ofNat (legOffNat otherIdx + b))) ∧
    (∀ lp, lOpt = some lp → ∀ i : Nat, i < PflOff.size.toNat →
      (PflBirthFrozenOff i ∨ (112 ≤ i ∧ i < 144)) → ¬ W (AccountView.dataPtr lp + UInt64.ofNat i)) := by
  intro dData mData fData W
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have ⟨hSRD, hSRM, hSRP, hSRO⟩ := settleRefreshFootprint_notW_bundle dData mData fData slotIdx hdV hmV hfV hSlotLt hDisjDM hDisjDF hDisjMF
  refine ⟨fun i hi hOff hW => ?_, fun i hi hOff hW => ?_, fun i hi hOff hW => ?_, fun otherIdx hLt hNe b hb hW => ?_, fun lp hEq i hi hOff hW => ?_⟩
  · have hPi : (dData + UInt64.ofNat i).toNat = dData.toNat + i := u64_add_ofNat_toNat_noWrap (by have := hdV.2; dsimp only [dData]; omega)
    have hInD : inSpan dData DexOff.size (dData + UInt64.ofNat i) := ⟨by rw [hPi]; omega, by rw [hPi]; omega⟩
    rcases hW with h | h | h | h | h | h
    · exact hSRD i hi hOff h
    · exact byte_not_inSpan_field hdV (by decide) hi (by have : DexOff.vaultBalance.toNat = 88 := rfl; omega) h
    · exact not_inSpan_of_spansDisjoint hDisjDM (hmV.inSpan_sub (by decide) h) hInD
    · exact not_inSpan_of_spansDisjoint hDisjDF (hfV.inSpan_sub (by decide) h) hInD
    · cases hL : lOpt with
      | none =>
        rw [hL] at h; dsimp only [Option.map] at h
        rcases h with h | h | h | h | h | h <;> exact not_inSpan_of_spansDisjoint hDisjDM (hmV.inSpan_sub (by decide) h) hInD
      | some lp =>
        rw [hL] at h; dsimp only [Option.map] at h
        obtain ⟨hlV, hDisjDL, _⟩ := hLInfo lp hL
        exact not_inSpan_of_spansDisjoint hDisjDL (h.subset_pfl hlV) hInD
    · exact liq_spl_not_in_data (liqFee := liqFee) hDisj05 hDisj03 hNW0 hNW5 hNW3 hInD h
  · have hPi : (mData + UInt64.ofNat i).toNat = mData.toNat + i := u64_add_ofNat_toNat_noWrap (by have := hmV.2; dsimp only [mData]; omega)
    have hInM : inSpan mData MktOff.size (mData + UInt64.ofNat i) := ⟨by rw [hPi]; omega, by rw [hPi]; omega⟩
    have hOffR : i < 5 ∨ (6 ≤ i ∧ i < 120) ∨ (128 ≤ i ∧ i < 176) ∨ (200 ≤ i ∧ i < 288) ∨ (296 ≤ i ∧ i < 352) ∨ (368 ≤ i ∧ i < 400) := by
      rcases hOff with h | h | h | h | h
      · unfold MktBirthFrozenOff at h; omega
      all_goals omega
    rcases hW with h | h | h | h | h | h
    · exact hSRM i hi hOffR h
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjDM) (hdV.inSpan_sub (by decide) h) hInM
    · exact byte_not_inSpan_field hmV (by decide) hi (by
        have : MktOff.activeLegs.toNat = 288 := rfl
        rcases hOff with h0 | h0 | h0 | h0 | ⟨_, h0⟩
        · unfold MktBirthFrozenOff at h0; omega
        all_goals omega) h
    · exact not_inSpan_of_spansDisjoint hDisjMF (hfV.inSpan_sub (by decide) h) hInM
    · cases hL : lOpt with
      | none =>
        rw [hL] at h hOff; dsimp only [Option.map, Option.isSome] at h hOff
        have hNo208 : i < 208 ∨ 256 ≤ i := by
          rcases hOff with h0 | h0 | h0 | h0 | ⟨hF, _⟩
          · unfold MktBirthFrozenOff at h0; omega
          · omega
          · omega
          · omega
          · cases hF
        rcases h with h | h | h | h | h | h
        · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.oiLong.toNat = 208 := rfl; omega) h
        · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.oiShort.toNat = 216 := rfl; omega) h
        · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.rawBasisLong.toNat = 224 := rfl; omega) h
        · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.rawBasisShort.toNat = 232 := rfl; omega) h
        · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.adlLong.toNat = 240 := rfl; omega) h
        · exact byte_not_inSpan_field hmV (by decide) hi (by have : MktOff.adlShort.toNat = 248 := rfl; omega) h
      | some lp =>
        rw [hL] at h; dsimp only [Option.map] at h
        obtain ⟨hlV, _, hDisjML, _⟩ := hLInfo lp hL
        exact not_inSpan_of_spansDisjoint hDisjML (h.subset_pfl hlV) hInM
    · exact liq_spl_not_in_data (liqFee := liqFee) hDisj15 hDisj13 hNW1 hNW5 hNW3 hInM h
  · have hPi : (fData + UInt64.ofNat i).toNat = fData.toNat + i := u64_add_ofNat_toNat_noWrap (by have := hfV.2; dsimp only [fData]; omega)
    have hInP : inSpan fData PflOff.size (fData + UInt64.ofNat i) := ⟨by rw [hPi]; omega, by rw [hPi]; omega⟩
    have hOffR : i < 4 ∨ (8 ≤ i ∧ i < 16) ∨ (24 ≤ i ∧ i < 88) ∨ (112 ≤ i ∧ i < 144) := by
      rcases hOff with h | h
      · unfold PflBirthFrozenOff at h; omega
      · omega
    rcases hW with h | h | h | h | h | h
    · exact hSRP i hi hOff h
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjDF) (hdV.inSpan_sub (by decide) h) hInP
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjMF) (hmV.inSpan_sub (by decide) h) hInP
    · exact byte_not_inSpan_field hfV (by decide) hi (by have : PflOff.legCount.toNat = 4 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega) h
    · cases hL : lOpt with
      | none =>
        rw [hL] at h; dsimp only [Option.map] at h
        rcases h with h | h | h | h | h | h <;> exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjMF) (hmV.inSpan_sub (by decide) h) hInP
      | some lp =>
        rw [hL] at h; dsimp only [Option.map] at h
        obtain ⟨hlV, _, _, hDisjFL, _⟩ := hLInfo lp hL
        exact not_inSpan_of_spansDisjoint hDisjFL (h.subset_pfl hlV) hInP
    · exact liq_spl_not_in_data (liqFee := liqFee) hDisj25 hDisj23 hNW2 hNW5 hNW3 hInP h
  · have hLegDef : legOffNat otherIdx = 144 + otherIdx * 104 := rfl
    have hb104 : b < 104 := by have : PflOff.legStride.toNat = 104 := rfl; omega
    have hPi : (fData + UInt64.ofNat (legOffNat otherIdx + b)).toNat = fData.toNat + (legOffNat otherIdx + b) :=
      u64_add_ofNat_toNat_noWrap (by rw [hLegDef]; have := hfV.2; dsimp only [fData]; have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega)
    have hInP : inSpan fData PflOff.size (fData + UInt64.ofNat (legOffNat otherIdx + b)) :=
      ⟨by rw [hPi]; omega, by rw [hPi, hLegDef]; have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega⟩
    have hGe144 : 144 ≤ legOffNat otherIdx + b := by rw [hLegDef]; omega
    have hLt976 : legOffNat otherIdx + b < PflOff.size.toNat := by rw [hLegDef]; have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega
    rcases hW with h | h | h | h | h | h
    · exact hSRO otherIdx hLt hNe b hb h
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjDF) (hdV.inSpan_sub (by decide) h) hInP
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjMF) (hmV.inSpan_sub (by decide) h) hInP
    · exact byte_not_inSpan_field hfV (by decide) hLt976 (by have : PflOff.legCount.toNat = 4 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega) h
    · cases hL : lOpt with
      | none =>
        rw [hL] at h; dsimp only [Option.map] at h
        rcases h with h | h | h | h | h | h <;> exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjMF) (hmV.inSpan_sub (by decide) h) hInP
      | some lp =>
        rw [hL] at h; dsimp only [Option.map] at h
        obtain ⟨hlV, _, _, hDisjFL, _⟩ := hLInfo lp hL
        exact not_inSpan_of_spansDisjoint hDisjFL (h.subset_pfl hlV) hInP
    · exact liq_spl_not_in_data (liqFee := liqFee) hDisj25 hDisj23 hNW2 hNW5 hNW3 hInP h
  · obtain ⟨hlV, hDisjDL, hDisjML, hDisjFL, hDisj75, hDisj73, hNW7⟩ := hLInfo lp hEq
    have hPi : (AccountView.dataPtr lp + UInt64.ofNat i).toNat = (AccountView.dataPtr lp).toNat + i :=
      u64_add_ofNat_toNat_noWrap (by have := hlV.2; omega)
    have hInL : inSpan (AccountView.dataPtr lp) PflOff.size (AccountView.dataPtr lp + UInt64.ofNat i) :=
      ⟨by rw [hPi]; omega, by rw [hPi]; omega⟩
    dsimp only [W, LiqFootprint] at hW; rw [hEq] at hW; dsimp only [Option.map] at hW
    rcases hW with h | h | h | h | h | h
    · rcases settleRefreshFootprint_sub hdV hmV hfV hSlotLt h with h | h | h
      · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjDL) h hInL
      · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjML) h hInL
      · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjFL) h hInL
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjDL) (hdV.inSpan_sub (by decide) h) hInL
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjML) (hmV.inSpan_sub (by decide) h) hInL
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjFL) (hfV.inSpan_sub (by decide) h) hInL
    · exact pflMutableFootprint_disj_frozen hlV hi hOff h
    · exact liq_spl_not_in_data (liqFee := liqFee) hDisj75 hDisj73 hNW7 hNW5 hNW3 hInL h

private theorem nat_fw_chain {a b c d e f g h : Nat}
    (h1 : b - c ≤ d - e) (h2 : d - e ≤ f - g) :
    (a + b) - (a + c) ≤ h + f := by omega

/-- Disjointness of `inSlotOwnerDataLen` of slot `i` from full data span of non-dup slot `j`. -/
private theorem inSlotOwnerDataLen_disj_slot_data
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i j : Nat} {lenJ : UInt64} {x : UInt64}
    (hi : i < metas.length) (hj : j < metas.length)
    (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hOrJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = lenJ.toNat)
    (hIn : inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) x)
    (hx : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) lenJ x) : False := by
  have hInfoJ := serializeTx_slot_info c metas signers ix progId hB hj hndj
  have h10240 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  by_cases heq : i = j
  · subst heq
    exact (inSlotOwnerDataLen_disj_same_slot (by have := hInfoJ.2.1; omega) hIn).2 0 lenJ
      (by have := hInfoJ.2.1; rw [hOrJ] at this; have : (0 : UInt64).toNat = 0 := rfl; omega)
      (by simpa [u64_add_0] using hx)
  · have hDPJ := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hInfoJ.2.1; omega)
    exact inSlotOwnerDataLen_disj_other_slot hB hi hj heq hndi hndj (by rw [hDPJ]; omega) (by rw [hDPJ, hOrJ]; omega) hIn hx

/-- Disjointness of `inSlotOwnerDataLen` of slot `i` from a data sub-span `(off, w)` inside non-dup slot `j`. -/
private theorem inSlotOwnerDataLen_disj_slot_off
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i j : Nat} {off w : UInt64} {x : UInt64}
    (hi : i < metas.length) (hj : j < metas.length)
    (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hFit : off.toNat + w.toNat ≤ ABI.maxPermittedDataIncrease.toNat)
    (hIn : inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) x)
    (hx : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) w x) : False := by
  have hInfoJ := serializeTx_slot_info c metas signers ix progId hB hj hndj
  have h10240 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  by_cases heq : i = j
  · subst heq
    exact (inSlotOwnerDataLen_disj_same_slot (by have := hInfoJ.2.1; omega) hIn).2 off w
      (by have := hInfoJ.2.1; omega) hx
  · have hDPJ := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hInfoJ.2.1; omega)
    have hOff : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + (88 + off.toNat) := by
      rw [u64_add_toNat_noWrap (by rw [hDPJ]; have := hInfoJ.2.1; omega), hDPJ]; omega
    exact inSlotOwnerDataLen_disj_other_slot hB hi hj heq hndi hndj (by rw [hOff]; omega) (by rw [hOff]; omega) hIn hx

/-- Disjointness of `inSlotOwnerDataLen` of slot `i` from the lamports field of non-dup slot `j`. -/
private theorem inSlotOwnerDataLen_disj_slot_lamports
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i j : Nat} {x : UInt64}
    (hi : i < metas.length) (hj : j < metas.length)
    (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hIn : inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) x)
    (hx : inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) 8 x) : False := by
  have hInfoJ := serializeTx_slot_info c metas signers ix progId hB hj hndj
  have h10240 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  by_cases heq : i = j
  · subst heq; exact (inSlotOwnerDataLen_disj_same_slot (by have := hInfoJ.2.1; omega) hIn).1 hx
  · have hL : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 72 :=
      u64_add_toNat_noWrap (by have := hInfoJ.2.1; have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
    exact inSlotOwnerDataLen_disj_other_slot hB hi hj heq hndi hndj (by rw [hL]; omega)
      (by rw [hL]; have : (8 : UInt64).toNat = 8 := rfl; omega) hIn hx

/-- Shared helper for Op 12 Mode 0 & Mode 1: any non-dup slot `j ∉ {0, 1, 2}` is unchanged between `sPre` and `sPreFee`. -/
private theorem liq_preAgreeSlot_of_settle
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {sPreFee : SvmState} {slotIdx : UInt64}
    (hB : AgaveTxBounds c metas signers ix)
    (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hOrD : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat)
    (hOrM : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat)
    (hOrP : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat)
    (hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)))
    (hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)))
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)))
    (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hPreFeeToPre : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ SettleRefreshFootprint
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx x →
      sPreFee.mem x = (serializeTx c metas signers ix progId).mem x)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hne0 : j ≠ 0) (hne1 : j ≠ 1) (hne2 : j ≠ 2)
    (x : UInt64) (hx : inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + SPL_TOKEN_SIZE) x) :
    sPreFee.mem x = (serializeTx c metas signers ix progId).mem x := by
  have hInfo0 := serializeTx_slot_info c metas signers ix progId hB h0 hnd0
  have hInfo1 := serializeTx_slot_info c metas signers ix progId hB h1 hnd1
  have hInfo2 := serializeTx_slot_info c metas signers ix progId hB h2 hnd2
  have hIj := serializeTx_slot_info c metas signers ix progId hB hj hndj
  have h253 : (88 + SPL_TOKEN_SIZE).toNat = 253 := by decide
  have hD0 := serializeTx_nonDup_disj_slots c metas signers ix progId hB h0 hj hne0.symm hnd0 hndj
  have hD1' := serializeTx_nonDup_disj_slots c metas signers ix progId hB h1 hj hne1.symm hnd1 hndj
  have hD2' := serializeTx_nonDup_disj_slots c metas signers ix progId hB h2 hj hne2.symm hnd2 hndj
  have hDP0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hInfo0.2.1; omega)
  have hDP1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hInfo1.2.1; omega)
  have hDP2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hInfo2.2.1; omega)
  apply hPreFeeToPre x (by have := hIj.1; have := stack_le_accLo; unfold inSpan at hx; omega)
  intro hS
  rcases settleRefreshFootprint_sub hdV hmV hfV hSlotLt hS with h | h | h
  · unfold inSpan at hx h; rw [hOrD] at hD0; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
  · unfold inSpan at hx h; rw [hOrM] at hD1'; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
  · unfold inSpan at hx h; rw [hOrP] at hD2'; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega

/-- Shared helper for Op 12 Mode 0 & Mode 1: `dex.{totalInsurance, totalResidual}` unchanged across fee block and `dex.vaultBalance` unchanged through `sPreFee`. -/
private theorem liq_dex_feeSetRes_preFeeVB
    {dex mkt pfl liqTok vaultPda : Ptr} {slotIdx liqFee : UInt64} {sz3 sz5 : Nat}
    {sPre sClk sSet sPreFee sFee : SvmState}
    (hdV : DexPtrValid (AccountView.dataPtr dex)) (hmV : MktPtrValid (AccountView.dataPtr mkt))
    (hfV : PflPtrValid (AccountView.dataPtr pfl)) (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hDisjDM : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size)
    (hDisjDF : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pfl) PflOff.size)
    (hDisj05 : dex.toNat + 88 + DexOff.size.toNat + ABI.maxPermittedDataIncrease.toNat ≤ vaultPda.toNat ∨
      vaultPda.toNat + 88 + sz5 + ABI.maxPermittedDataIncrease.toNat ≤ dex.toNat)
    (hDisj03 : dex.toNat + 88 + DexOff.size.toNat + ABI.maxPermittedDataIncrease.toNat ≤ liqTok.toNat ∨
      liqTok.toNat + 88 + sz3 + ABI.maxPermittedDataIncrease.toNat ≤ dex.toNat)
    (hNW0 : dex.toNat + 88 + DexOff.size.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hNW3 : liqTok.toNat + 88 + sz3 + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hNW5 : vaultPda.toNat + 88 + sz5 + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hAccPreClk : AccMemUnchanged sPre sClk) (hAccSetPre : AccMemUnchanged sSet sPreFee)
    (hSetOut : memEqOutside sSet.mem sClk.mem (MemStackOr (SettleRefreshFootprint (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx)))
    (hFeeFrame : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x →
      ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x →
      ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x →
      ¬ inSpan (AccountView.dataPtr pfl + PflOff.totalLockedMm) 8 x →
      ¬ inSpan (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.lockedMm) 8 x →
      (0 < liqFee.toNat →
        ¬ inSpan (AccountView.dataPtr vaultPda + 64) 65 x ∧
        ¬ inSpan (AccountView.dataPtr liqTok + 64) 8 x ∧
        ¬ inSpan (vaultPda + ABI.accLamportsOffset) 8 x ∧
        ¬ inSpan (liqTok + ABI.accLamportsOffset) 8 x) →
      sFee.mem x = sPreFee.mem x) :
    sFee.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) = sSet.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) ∧
    sFee.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) = sSet.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) ∧
    sPreFee.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) = sPre.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) := by
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hPreFeeSetD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat →
      sPreFee.readU64 (AccountView.dataPtr dex + o) = sSet.readU64 (AccountView.dataPtr dex + o) := fun o hf' =>
    hdV.memEqOutside_readU64 (R := fun _ => False) hf' hAccSetPre.to_memStackOr (fun _ _ h => h)
  have hClkD : sClk.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) = sPre.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) :=
    hdV.memEqOutside_readU64 (R := fun _ => False) (by decide) hAccPreClk.to_memStackOr (fun _ _ h => h)
  have hFeeUnchD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalCapital, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.vaultBalance, size := 8 } = true →
      sFee.readU64 (AccountView.dataPtr dex + o) = sSet.readU64 (AccountView.dataPtr dex + o) := fun o hf' d1 d2 => by
    rw [← hPreFeeSetD o hf']
    exact readU64_eq_of_memEqRange (hdV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1 fun x hx =>
      hFeeFrame x (Nat.le_trans hdV.1 (hdV.inSpan_sub hf' hx).1)
        (spanValid_field_disj hdV hf' (by decide) d1 hx)
        (spanValid_field_disj hdV hf' (by decide) d2 hx)
        (spanValid_disj_other_acct hdV hfV hf' (by decide) hDisjDF hx)
        (spanValid_disj_other_acct hdV hfV hf' (by decide) hDisjDF hx)
        (fun h => not_inSpan_of_spansDisjoint hDisjDF (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h)) (hdV.inSpan_sub hf' hx))
        (fun _ => not_inSpan_spl_pair_of_inSpan_data hDisj05 hDisj03 hNW0 hNW5 hNW3 (hdV.inSpan_sub hf' hx))
  refine ⟨hFeeUnchD DexOff.totalInsurance (by decide) (by decide) (by decide),
    hFeeUnchD DexOff.totalResidual (by decide) (by decide) (by decide), ?_⟩
  rw [hPreFeeSetD DexOff.vaultBalance (by decide), ← hClkD]
  exact hdV.memEqOutside_readU64 (by decide) hSetOut fun x hx hr => by
    rcases hr with h | h | h | h | h | h | h | h | h | h
    · exact spanValid_field_disj hdV (by decide) (by decide) (by decide) hx h
    · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM hx h
    · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM hx h
    · exact spanValid_field_disj hdV (by decide) (by decide) (by decide) hx h
    · exact spanValid_field_disj hdV (by decide) (by decide) (by decide) hx h
    · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM hx h
    · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM hx h
    · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM hx h
    · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM hx h
    · exact not_inSpan_of_spansDisjoint hDisjDF ((syncLegFootprint_sub_pflMut hfV hSlotLt h).subset_pfl hfV) (hdV.inSpan_sub (by decide) hx)

/-- Optional slot-7 (`liqPfl`) descriptor for Op 12 Mode 1 (`none` in Mode 0). -/
private structure LiqMode1Slot (percProgId : Pubkey) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) where
  h7 : 7 < metas.length
  hnd7 : ((txAccSpecs c metas signers)[7]'(by rw [txAccSpecs_length]; exact h7)).isDup = false
  hLWrit : metaIsWritable metas (metas[7]'h7).key = true
  lAcct1 : ChainAcct
  hL1 : c.accts (metas[7]'h7).key = some lAcct1
  hLiveL1 : isLivePflAcct percProgId lAcct1
  hlV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))
  hDisjDL : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) PflOff.size
  hDisjML : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) PflOff.size
  hDisjFL : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) PflOff.size

/-- Shared Op 12 liquidation proof hypotheses (`Prop`-valued so `txAccSpecs c metas signers`
    never suffers dependent structure-projection `whnf` blowup!). -/
private structure LiqCommitHyps
    (df : DeploymentFacts) (vaultBump : UInt8)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sClk sSet sPreFee sFee sPost : SvmState)
    (dAcct1 mAcct1 pAcct1 : ChainAcct) (slotIdx curSlot liqFee shortfall : UInt64)
    (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (h3 : 3 < metas.length) (h5 : 5 < metas.length) : Prop where
  hVaultNotSig : df.vaultPdaKey ∉ signers
  hB : AgaveTxBounds c metas signers ix
  hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false
  hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false
  hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false
  hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false
  hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false
  hDWrit : metaIsWritable metas (metas[0]'h0).key = true
  hMWrit : metaIsWritable metas (metas[1]'h1).key = true
  hPWrit : metaIsWritable metas (metas[2]'h2).key = true
  hD1 : c.accts (metas[0]'h0).key = some dAcct1
  hM1 : c.accts (metas[1]'h1).key = some mAcct1
  hP1 : c.accts (metas[2]'h2).key = some pAcct1
  hLiveD1 : isLiveDexAcct df.percProgId dAcct1
  hLiveM1 : isLiveMktAcct df.percProgId mAcct1
  hLiveP1 : isLivePflAcct df.percProgId pAcct1
  hDVaultKey : acctDexVaultPda dAcct1 = (metas[5]'h5).key
  hStAct : acctMktStatus mAcct1 = STATUS_ACTIVE
  hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
  hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
  hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
  hDisjDM : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size
  hDisjDF : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size
  hDisjMF : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size
  hSlotLt : slotIdx.toNat < MAX_LEGS.toNat
  hLegAct : acctLegActive pAcct1 slotIdx.toNat ≠ 0
  hLegMkt : acctLegMarket pAcct1 slotIdx.toNat = (metas[1]'h1).key
  hAccPreClk : AccMemUnchanged (serializeTx c metas signers ix df.percProgId) sClk
  hSpClk : StackRoom sClk 56
  hSet : Program.settleAndRefreshLeg
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
      slotIdx curSlot false true sClk = .ok shortfall sSet
  hAccSetPre : AccMemUnchanged sSet sPreFee
  hFeeDC : (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital)).toNat + liqFee.toNat =
      (sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital)).toNat
  hFeeVB : (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance)).toNat + liqFee.toNat =
      (sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance)).toNat
  hFeeLock : (sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm)).toNat -
      (sPreFee.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.lockedMm)).toNat ≤
      (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm)).toNat -
      (sFee.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.lockedMm)).toNat
  hFeeFrame : LiqFeeFrame (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) slotIdx liqFee sPreFee sFee
  hFeeSpl : LiqFeeSpl (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) slotIdx liqFee sPreFee sFee
  hMetaPreFee : sPreFee.callerProgramId = (serializeTx c metas signers ix df.percProgId).callerProgramId

/-- Shared commit-lift core for Op 12 Mode 0 (`extra = none`) AND Mode 1 (`extra = some e`). -/
private theorem op12_commit_base
    {df : DeploymentFacts} {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sClk sSet sPreFee sFee sPost : SvmState}
    {dAcct1 mAcct1 pAcct1 : ChainAcct} {slotIdx curSlot liqFee shortfall : UInt64}
    {h0 : 0 < metas.length} {h1 : 1 < metas.length} {h2 : 2 < metas.length}
    {h3 : 3 < metas.length} {h5 : 5 < metas.length}
    (hCtx : LiqCommitHyps df vaultBump c metas signers ix sClk sSet sPreFee sFee sPost
      dAcct1 mAcct1 pAcct1 slotIdx curSlot liqFee shortfall h0 h1 h2 h3 h5)
    (extra : Option (LiqMode1Slot df.percProgId c metas signers))
    (hMem : memEqOutside sPost.mem (serializeTx c metas signers ix df.percProgId).mem (MemStackOr
      (LiqFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
        slotIdx ((extra.map fun _ => accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7).map AccountView.dataPtr)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) liqFee)))
    (hPostAgreeSpl5 : ∀ x, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (88 + SPL_TOKEN_SIZE) x → sPost.mem x = sFee.mem x)
    (hPostAgreeSpl3 : ∀ x, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (88 + SPL_TOKEN_SIZE) x → sPost.mem x = sFee.mem x)
    (hPostFeeD4 : (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital)).toNat +
      (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalInsurance)).toNat +
      (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalResidual)).toNat =
      (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital)).toNat +
      (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalInsurance)).toNat +
      (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalResidual)).toNat)
    (hPostFeeVB : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) =
      sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance))
    (hPostCapP : (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital)).toNat +
      (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm)).toNat =
      (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital)).toNat +
      (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm)).toNat) :
    let sPre := serializeTx c metas signers ix df.percProgId
    let specs := txAccSpecs c metas signers
    let c2 := commitTx c metas signers sPost
    let dKey := (metas[0]'h0).key; let mKey := (metas[1]'h1).key; let pKey := (metas[2]'h2).key
    let liqTokKey := (metas[3]'h3).key; let vaultPdaKey := (metas[5]'h5).key
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
    let WKey : Pubkey → Prop := fun k =>
      k = dKey ∨ k = mKey ∨ k = pKey ∨
      (∃ e, extra = some e ∧ k = (metas[7]'e.h7).key) ∨
      (0 < liqFee.toNat ∧ (k = vaultPdaKey ∨ k = liqTokKey))
    ∃ (dAcct2 mAcct2 pAcct2 : ChainAcct) (sRec : SettleRecord) (haircut : Nat),
      c2.accts dKey = some dAcct2 ∧ c2.accts mKey = some mAcct2 ∧ c2.accts pKey = some pAcct2 ∧
      isLiveDexAcct df.percProgId dAcct2 ∧ isLiveMktAcct df.percProgId mAcct2 ∧ isLivePflAcct df.percProgId pAcct2 ∧
      (∀ i, DexBirthFrozenOff i → byteArrayRead dAcct2.data i = byteArrayRead dAcct1.data i) ∧
      (∀ i, MktBirthFrozenOff i → byteArrayRead mAcct2.data i = byteArrayRead mAcct1.data i) ∧
      acctPflDex pAcct2 = acctPflDex pAcct1 ∧ acctPflOwner pAcct2 = acctPflOwner pAcct1 ∧ acctPflMatcherCtx pAcct2 = acctPflMatcherCtx pAcct1 ∧
      (acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 ∧ acctMktKLong mAcct2 = acctMktKLong mAcct1 ∧ acctMktKShort mAcct2 = acctMktKShort mAcct1) ∧
      acctMktStatus mAcct2 ≠ STATUS_RESOLVED ∧
      acctMktMaxFrontBps mAcct2 = acctMktMaxFrontBps mAcct1 ∧
      otherLegsBytesEq pAcct1 pAcct2 slotIdx.toNat ∧
      (0 < liqFee.toNat →
        (∀ a, c.accts vaultPdaKey = some a → a.owner = splTokenProgId) ∧
        (∀ a, c2.accts vaultPdaKey = some a → a.owner = splTokenProgId) ∧
        (∀ a, c.accts liqTokKey = some a → a.owner = splTokenProgId) ∧
        (∀ a, c2.accts liqTokKey = some a → a.owner = splTokenProgId)) ∧
      (ChainDexConserved df c → ChainDexConserved df c2) ∧
      acctPflTotalCap pAcct1 - ((acctPflCapital pAcct1).toNat + (acctLegLockedMm pAcct1 slotIdx.toNat).toNat) ≤ acctPflTotalCap pAcct2 ∧
      (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sPre.readU64 (mData + o) = byteArrayReadU64 mAcct1.data o.toNat) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sClk.readU64 (mData + o) = sPre.readU64 (mData + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → byteArrayReadU64 mAcct2.data o.toNat = sPost.readU64 (mData + o)) ∧
      sPre.readU8 (mData + MktOff.deficitMode) = acctMktDeficitMode mAcct1 ∧
      sClk.readU8 (mData + MktOff.deficitMode) = sPre.readU8 (mData + MktOff.deficitMode) ∧
      acctMktDeficitMode mAcct2 = sPost.readU8 (mData + MktOff.deficitMode) ∧
      sClk.readU16 (mData + MktOff.maxFrontBps) = acctMktMaxFrontBps mAcct1 ∧
      (∀ x, inSpan mData MktOff.size x → sFee.mem x = sSet.mem x) ∧
      (extra.isSome → ∀ o : UInt64, 208 ≤ o.toNat → o.toNat + 8 ≤ 256 → byteArrayReadU64 mAcct2.data o.toNat = byteArrayReadU64 mAcct1.data o.toNat) ∧
      sRec.pflKey = pKey ∧ sRec.mktKey = mKey ∧ sRec.slotIdx = slotIdx.toNat ∧
      sRec.shortfall = shortfall.toNat ∧ sRec.valid ∧ sRec.linkedToChain df.percProgId c ∧
      haircut + (sSet.readU64 (mData + MktOff.totalPosPnl)).toNat + (sClk.readU64 (mData + MktOff.realizedPool)).toNat +
        (sSet.readU64 (mData + MktOff.insFronted)).toNat + sRec.loss =
        (sClk.readU64 (mData + MktOff.totalPosPnl)).toNat + (sSet.readU64 (mData + MktOff.realizedPool)).toNat +
          (sClk.readU64 (mData + MktOff.insFronted)).toNat + sRec.gain + shortfall.toNat ∧
      (∀ k, ¬ dirtyKeysWithNew c metas WKey k → c2.accts k = c.accts k) ∧
      (∀ k a1, c.accts k = some a1 → ¬ WKey k → c2.accts k = some a1) ∧
      (∀ k a2, c2.accts k = some a2 → ¬ WKey k → 0 < a2.data.size → c.accts k = some a2) ∧
      (∀ e, extra = some e →
        ∃ lAcct2 : ChainAcct,
          c2.accts (metas[7]'e.h7).key = some lAcct2 ∧
          isLivePflAcct df.percProgId lAcct2 ∧
          acctPflDex lAcct2 = acctPflDex e.lAcct1 ∧
          acctPflOwner lAcct2 = acctPflOwner e.lAcct1 ∧
          acctPflMatcherCtx lAcct2 = acctPflMatcherCtx e.lAcct1 ∧
          (∀ o : Nat, o + 8 ≤ PflOff.size.toNat →
            byteArrayReadU64 lAcct2.data o = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 7) + UInt64.ofNat o))) := by
  rcases hCtx with ⟨hVaultNotSig, hB, hnd0, hnd1, hnd2, hnd3, hnd5, hDWrit, hMWrit, hPWrit,
    hD1, hM1, hP1, hLiveD1, hLiveM1, hLiveP1, hDVaultKey, hStAct, hdV, hmV, hfV, hDisjDM, hDisjDF, hDisjMF,
    hSlotLt, hLegAct, hLegMkt, hAccPreClk, hSpClk, hSet, hAccSetPre, hFeeDC, hFeeVB, hFeeLock, hFeeFrame, hFeeSpl, hMetaPreFee⟩
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  let dex := accPtr ACC_MEM_LO specs 0; let mkt := accPtr ACC_MEM_LO specs 1
  let pfl := accPtr ACC_MEM_LO specs 2; let liqTok := accPtr ACC_MEM_LO specs 3
  let vaultPda := accPtr ACC_MEM_LO specs 5
  let dKey := (metas[0]'h0).key; let mKey := (metas[1]'h1).key; let pKey := (metas[2]'h2).key
  let liqTokKey := (metas[3]'h3).key; let vaultPdaKey := (metas[5]'h5).key
  let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt; let fData := AccountView.dataPtr pfl
  let lp := Program.legPtrAt fData slotIdx
  let lOpt := extra.map fun _ => accPtr ACC_MEM_LO specs 7
  let W := LiqFootprint dData mData fData slotIdx (lOpt.map AccountView.dataPtr) vaultPda liqTok liqFee
  let WKey : Pubkey → Prop := fun k =>
    k = dKey ∨ k = mKey ∨ k = pKey ∨
    (∃ e, extra = some e ∧ k = (metas[7]'e.h7).key) ∨
    (0 < liqFee.toNat ∧ (k = vaultPdaKey ∨ k = liqTokKey))
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have ⟨hDOwn1, hDSz1, hDMag1⟩ := hLiveD1; have ⟨hMOwn1, hMSz1, hMMag1⟩ := hLiveM1; have ⟨hPOwn1, hPSz1, hPMag1⟩ := hLiveP1
  have hInfo0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hInfo1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hInfo2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hInfo3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hInfo5 := serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5
  have hOrD : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hD1]; exact hDSz1
  have hOrM : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hM1]; exact hMSz1
  have hOrP : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hP1]; exact hPSz1
  have hSetSpec := kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot shortfall false true
    sClk sSet hdV hmV hfV hSlotLt hDisjDM hDisjDF hDisjMF hSpClk hSet
  have hExtra1 := settleAndRefreshLeg_extra_bounds dData mData fData slotIdx curSlot shortfall false true
    sClk sSet hdV hmV hfV hSlotLt hDisjDM hDisjDF hDisjMF hSpClk hSet
  have hPreFeeToPre : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ SettleRefreshFootprint dData mData fData slotIdx x → sPreFee.mem x = sPre.mem x := fun x hxLo hNotS => by
    have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := by omega
    rw [hAccSetPre x hxSt, hSetSpec.1 x (fun h => h.elim hxSt hNotS), hAccPreClk x hxSt]
  have hW_in_slot : ∀ x, W x →
      inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fData PflOff.size x ∨
      (∃ e, extra = some e ∧ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 7)) PflOff.size x) ∨
      (0 < liqFee.toNat ∧ (inSpan (AccountView.dataPtr vaultPda + 64) 65 x ∨ inSpan (vaultPda + ABI.accLamportsOffset) 8 x)) ∨
      (0 < liqFee.toNat ∧ (inSpan (AccountView.dataPtr liqTok + 64) 8 x ∨ inSpan (liqTok + ABI.accLamportsOffset) 8 x)) := by
    intro x hW
    rcases hW with h | h | h | h | h | ⟨hPos, h | h | h | h⟩
    · rcases settleRefreshFootprint_sub hdV hmV hfV hSlotLt h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl (hdV.inSpan_sub (by decide) h)
    · exact Or.inr (Or.inl (hmV.inSpan_sub (by decide) h))
    · exact Or.inr (Or.inr (Or.inl (hfV.inSpan_sub (by decide) h)))
    · dsimp only [W, LiqFootprint, lOpt] at h
      cases hE : extra with
      | none =>
        rw [hE] at h; dsimp only [Option.map] at h
        rcases h with h | h | h | h | h | h <;> exact Or.inr (Or.inl (hmV.inSpan_sub (by decide) h))
      | some e =>
        rw [hE] at h; dsimp only [Option.map] at h
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, rfl, h.subset_pfl e.hlV⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hPos, Or.inl h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hPos, Or.inl h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hPos, Or.inr h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hPos, Or.inr h⟩))))
  have hMetaDisjAll : ∀ (i : Nat) (hi : i < metas.length)
      (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false),
      ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO specs i) x → ¬ W x := fun _ hi hndi x hIn hW => by
    rcases hW_in_slot x hW with h | h | h | ⟨e, _, h⟩ | ⟨_, h | h⟩ | ⟨_, h | h⟩
    · exact inSlotOwnerDataLen_disj_slot_data (progId := df.percProgId) hB hi h0 hndi hnd0 hOrD hIn h
    · exact inSlotOwnerDataLen_disj_slot_data (progId := df.percProgId) hB hi h1 hndi hnd1 hOrM hIn h
    · exact inSlotOwnerDataLen_disj_slot_data (progId := df.percProgId) hB hi h2 hndi hnd2 hOrP hIn h
    · have hOrL : (c.acctOrEmpty (metas[7]'e.h7).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [e.hL1]; exact e.hLiveL1.2.1
      exact inSlotOwnerDataLen_disj_slot_data (progId := df.percProgId) hB hi e.h7 hndi e.hnd7 hOrL hIn h
    · exact inSlotOwnerDataLen_disj_slot_off (progId := df.percProgId) hB hi h5 hndi hnd5 (by decide) hIn h
    · exact inSlotOwnerDataLen_disj_slot_lamports (progId := df.percProgId) hB hi h5 hndi hnd5 hIn h
    · exact inSlotOwnerDataLen_disj_slot_off (progId := df.percProgId) hB hi h3 hndi hnd3 (by decide) hIn h
    · exact inSlotOwnerDataLen_disj_slot_lamports (progId := df.percProgId) hB hi h3 hndi hnd3 hIn h
  have hSplCommit := liq_spl_commit_pair df tcb c metas signers ix sPreFee sFee sPost hVaultNotSig hB
    h0 h1 h2 h3 h5 hnd0 hnd1 hnd2 hnd3 hnd5 hOrD hOrM hOrP hdV hmV hfV slotIdx liqFee hSlotLt
    hMem (hMetaDisjAll 5 h5 hnd5) (hMetaDisjAll 3 h3 hnd3) hPreFeeToPre
    (liq_preAgreeSlot_of_settle hB h0 h1 h2 hnd0 hnd1 hnd2 hOrD hOrM hOrP hdV hmV hfV hSlotLt hPreFeeToPre h5 hnd5 (by decide) (by decide) (by decide))
    (liq_preAgreeSlot_of_settle hB h0 h1 h2 hnd0 hnd1 hnd2 hOrD hOrM hOrP hdV hmV hfV hSlotLt hPreFeeToPre h3 hnd3 (by decide) (by decide) (by decide))
    hPostAgreeSpl5 hPostAgreeSpl3 hFeeFrame hFeeSpl hMetaPreFee
  have hWSub : ∀ x, W x →
      ∃ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false ∧
        WKey (metas[i]'hi).key ∧
        inSlotFull (accPtr ACC_MEM_LO specs i) (c.acctOrEmpty (metas[i]'hi).key).data.size x := by
    intro x hW
    rcases hW_in_slot x hW with h | h | h | ⟨e, hE, h⟩ | ⟨hPos, h | h⟩ | ⟨hPos, h | h⟩
    · exact ⟨0, h0, hnd0, Or.inl rfl, by rw [hOrD]; exact inSpan_data_sub_inSlotFull (by rw [← hOrD]; exact hInfo0.2.1) h⟩
    · exact ⟨1, h1, hnd1, Or.inr (Or.inl rfl), by rw [hOrM]; exact inSpan_data_sub_inSlotFull (by rw [← hOrM]; exact hInfo1.2.1) h⟩
    · exact ⟨2, h2, hnd2, Or.inr (Or.inr (Or.inl rfl)), by rw [hOrP]; exact inSpan_data_sub_inSlotFull (by rw [← hOrP]; exact hInfo2.2.1) h⟩
    · have hInfo7 := serializeTx_slot_info c metas signers ix df.percProgId hB e.h7 e.hnd7
      have hOrL : (c.acctOrEmpty (metas[7]'e.h7).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [e.hL1]; exact e.hLiveL1.2.1
      exact ⟨7, e.h7, e.hnd7, Or.inr (Or.inr (Or.inr (Or.inl ⟨e, hE, rfl⟩))), by rw [hOrL]; exact inSpan_data_sub_inSlotFull (by rw [← hOrL]; exact hInfo7.2.1) h⟩
    · have hSz5' : (c.acctOrEmpty (metas[5]'h5).key).data.size = SPL_TOKEN_SIZE.toNat := (hSplCommit hPos).1
      exact ⟨5, h5, hnd5, Or.inr (Or.inr (Or.inr (Or.inr ⟨hPos, Or.inl rfl⟩))), by
        rw [hSz5']; exact inSpan_field_sub_inSlotFull (len := SPL_TOKEN_SIZE) (by rw [← hSz5']; exact hInfo5.2.1) (by decide) h⟩
    · exact ⟨5, h5, hnd5, Or.inr (Or.inr (Or.inr (Or.inr ⟨hPos, Or.inl rfl⟩))), inSpan_lamports_sub_inSlotFull hInfo5.2.1 h⟩
    · have hSz3' : (c.acctOrEmpty (metas[3]'h3).key).data.size = SPL_TOKEN_SIZE.toNat := (hSplCommit hPos).2.1
      exact ⟨3, h3, hnd3, Or.inr (Or.inr (Or.inr (Or.inr ⟨hPos, Or.inr rfl⟩))), by
        rw [hSz3']; exact inSpan_field_sub_inSlotFull (len := SPL_TOKEN_SIZE) (by rw [← hSz3']; exact hInfo3.2.1) (by decide) h⟩
    · exact ⟨3, h3, hnd3, Or.inr (Or.inr (Or.inr (Or.inr ⟨hPos, Or.inr rfl⟩))), inSpan_lamports_sub_inSlotFull hInfo3.2.1 h⟩
  rcases commitTx_dirty_frame (WrittenKey := WKey) hB hMem hWSub with ⟨hUnt, hExist, hNoNew⟩
  rcases commitTx_written_slot_read hB hD1 h0 rfl hnd0 hDWrit hMem (hMetaDisjAll 0 h0 hnd0) with
    ⟨dAcct2, hD2, hDOwn2, hDSz2, _, hDByte2, _, hDU64_2, _⟩
  rcases commitTx_written_slot_read hB hM1 h1 rfl hnd1 hMWrit hMem (hMetaDisjAll 1 h1 hnd1) with
    ⟨mAcct2, hM2, hMOwn2, hMSz2, _, hMByte2, _, hMU64_2, _⟩
  rcases commitTx_written_slot_read hB hP1 h2 rfl hnd2 hPWrit hMem (hMetaDisjAll 2 h2 hnd2) with
    ⟨pAcct2, hP2, hPOwn2, hPSz2, _, hPByte2, _, hPU64_2, _⟩
  have hDisj03 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h3 (by decide) hnd0 hnd3
  have hDisj05 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h5 (by decide) hnd0 hnd5
  have hDisj13 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 h3 (by decide) hnd1 hnd3
  have hDisj15 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 h5 (by decide) hnd1 hnd5
  have hDisj23 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h2 h3 (by decide) hnd2 hnd3
  have hDisj25 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h2 h5 (by decide) hnd2 hnd5
  obtain ⟨hNotWD, hNotWM, hNotWP, hNotOtherLeg, hNotWL⟩ := liq_notW_bundle dex mkt pfl liqTok vaultPda lOpt slotIdx liqFee
    (c.acctOrEmpty (metas[3]'h3).key).data.size (c.acctOrEmpty (metas[5]'h5).key).data.size
    hdV hmV hfV hSlotLt hDisjDM hDisjDF hDisjMF
    (by rw [hOrD] at hDisj05; exact hDisj05) (by rw [hOrD] at hDisj03; exact hDisj03)
    (by rw [hOrM] at hDisj15; exact hDisj15) (by rw [hOrM] at hDisj13; exact hDisj13)
    (by rw [hOrP] at hDisj25; exact hDisj25) (by rw [hOrP] at hDisj23; exact hDisj23)
    (by rw [← hOrD]; exact hInfo0.2.1) (by rw [← hOrM]; exact hInfo1.2.1)
    (by rw [← hOrP]; exact hInfo2.2.1) hInfo3.2.1 hInfo5.2.1
    (fun lp hEq => by
      dsimp only [lOpt] at hEq
      cases hE : extra with
      | none => rw [hE] at hEq; cases hEq
      | some e =>
        rw [hE] at hEq; simp only [Option.map, Option.some.injEq] at hEq; subst lp
        have hInfo7 := serializeTx_slot_info c metas signers ix df.percProgId hB e.h7 e.hnd7
        have hOrL : (c.acctOrEmpty (metas[7]'e.h7).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [e.hL1]; exact e.hLiveL1.2.1
        have hD73 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB e.h7 h3 (by decide) e.hnd7 hnd3
        have hD75 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB e.h7 h5 (by decide) e.hnd7 hnd5
        exact ⟨e.hlV, e.hDisjDL, e.hDisjML, e.hDisjFL,
          by rw [hOrL] at hD75; exact hD75, by rw [hOrL] at hD73; exact hD73, by rw [← hOrL]; exact hInfo7.2.1⟩)
  have ⟨hDFrozen, hLiveD2⟩ := commit_dex_frozen_live hB h0 hnd0 hD1 hLiveD1 hDOwn2 hDSz2 hDByte2 hMem
    fun i hi hF => hNotWD i hi (Or.inl (by unfold DexBirthFrozenOff at hF; omega))
  have ⟨hMFrozen, hLiveM2⟩ := commit_mkt_frozen_live hB h1 hnd1 hM1 hLiveM1 hMOwn2 hMSz2 hMByte2 hMem
    fun i hi hF => hNotWM i hi (Or.inl hF)
  have ⟨hLiveP2, hPDex2, hPOwn2Pk, hPMatch2⟩ := commit_pfl_live_and_fields hB h2 hnd2 hP1 hLiveP1 hPOwn2 hPSz2 hPByte2 hMem
    fun i hi hF => hNotWP i hi hF
  have hMktOracleEq : acctMktMarkPrice mAcct2 = acctMktMarkPrice mAcct1 ∧
      acctMktKLong mAcct2 = acctMktKLong mAcct1 ∧ acctMktKShort mAcct2 = acctMktKShort mAcct1 :=
    ⟨mkt_read_eq_of_not_in_W hB hM1 h1 rfl hnd1 hMSz2 hMByte2 hMem fun b hb =>
        hNotWM (MktOff.markPrice.toNat + b) (by have : MktOff.markPrice.toNat = 80 := rfl; have : MktOff.size.toNat = 400 := rfl; omega)
          (Or.inr (Or.inr (Or.inl (by have : MktOff.markPrice.toNat = 80 := rfl; omega)))),
     mkt_read_eq_of_not_in_W hB hM1 h1 rfl hnd1 hMSz2 hMByte2 hMem fun b hb =>
        hNotWM (MktOff.kLong.toNat + b) (by have : MktOff.kLong.toNat = 256 := rfl; have : MktOff.size.toNat = 400 := rfl; omega)
          (Or.inr (Or.inr (Or.inr (Or.inl (by have : MktOff.kLong.toNat = 256 := rfl; omega))))),
     mkt_read_eq_of_not_in_W hB hM1 h1 rfl hnd1 hMSz2 hMByte2 hMem fun b hb =>
        hNotWM (MktOff.kShort.toNat + b) (by have : MktOff.kShort.toNat = 264 := rfl; have : MktOff.size.toNat = 400 := rfl; omega)
          (Or.inr (Or.inr (Or.inr (Or.inl (by have : MktOff.kShort.toNat = 264 := rfl; omega)))))⟩
  have hM2NotRes : acctMktStatus mAcct2 ≠ STATUS_RESOLVED := by
    have hStEq : acctMktStatus mAcct2 = acctMktStatus mAcct1 := by
      unfold acctMktStatus
      rw [hMByte2 MktOff.status.toNat (by rw [hMSz1]; decide)]
      have hNW : (mData + UInt64.ofNat 4).toNat = mData.toNat + 4 := u64_add_ofNat_toNat_noWrap (by have := hmV.2; have : MktOff.size.toNat = 400 := rfl; dsimp only [mData, mkt, specs]; omega)
      have hNotSt : ¬ (mData + UInt64.ofNat 4).toNat < STACK_MEM_HI.toNat := by have := hmV.1; dsimp only [mData, mkt, specs] at hNW ⊢; omega
      have hMem4 := hMem (mData + UInt64.ofNat 4) (fun h => h.elim hNotSt (hNotWM 4 (by decide) (Or.inr (Or.inl rfl))))
      have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h1 hnd1 4 (by rw [hOrM]; decide)
      unfold Chain.acctOrEmpty at hR; rw [hM1] at hR
      change sPost.mem (mData + UInt64.ofNat 4) = byteArrayRead mAcct1.data 4
      rw [hMem4]; exact hR
    rw [hStEq, hStAct]; decide
  have hMaxEq : acctMktMaxFrontBps mAcct2 = acctMktMaxFrontBps mAcct1 :=
    (mktBirthFrozen_preserves_fields hMFrozen).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hOtherLegs : otherLegsBytesEq pAcct1 pAcct2 slotIdx.toNat :=
    otherLegsBytesEq_of_mem_agree hB hP1 hPSz2 h2 rfl hnd2 hPByte2 hMem hNotOtherLeg
  have hPreD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → sPre.readU64 (dData + o) = byteArrayReadU64 dAcct1.data o.toNat := fun o hf' =>
    slot_readU64_of_accUnchanged hB h0 hnd0 hD1 hDSz1 hdV (fun _ _ => rfl) hf'
  have hPreM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sPre.readU64 (mData + o) = byteArrayReadU64 mAcct1.data o.toNat := fun o hf' =>
    slot_readU64_of_accUnchanged hB h1 hnd1 hM1 hMSz1 hmV (fun _ _ => rfl) hf'
  have hPreP : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → sPre.readU64 (fData + o) = byteArrayReadU64 pAcct1.data o.toNat := fun o hf' =>
    slot_readU64_of_accUnchanged hB h2 hnd2 hP1 hPSz1 hfV (fun _ _ => rfl) hf'
  have hPostD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → byteArrayReadU64 dAcct2.data o.toNat = sPost.readU64 (dData + o) := fun o hf' => by
    have hR := hDU64_2 o.toNat (by rw [hDSz1]; exact hf'); rw [UInt64.ofNat_toNat] at hR; exact hR
  have hPostM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → byteArrayReadU64 mAcct2.data o.toNat = sPost.readU64 (mData + o) := fun o hf' => by
    have hR := hMU64_2 o.toNat (by rw [hMSz1]; exact hf'); rw [UInt64.ofNat_toNat] at hR; exact hR
  have hPostP : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → byteArrayReadU64 pAcct2.data o.toNat = sPost.readU64 (fData + o) := fun o hf' => by
    have hR := hPU64_2 o.toNat (by rw [hPSz1]; exact hf'); rw [UInt64.ofNat_toNat] at hR; exact hR
  have hPreM8 : sPre.readU8 (mData + MktOff.deficitMode) = acctMktDeficitMode mAcct1 :=
    slot_readU8_of_accUnchanged hB h1 hnd1 hM1 hMSz1 hmV (fun _ _ => rfl) (by decide)
  have hClkM8 : sClk.readU8 (mData + MktOff.deficitMode) = sPre.readU8 (mData + MktOff.deficitMode) :=
    hmV.memEqOutside_readU8 (R := fun _ => False) (off := MktOff.deficitMode) (by decide) hAccPreClk.to_memStackOr (fun h => h)
  have hPostM8 : acctMktDeficitMode mAcct2 = sPost.readU8 (mData + MktOff.deficitMode) := by
    unfold acctMktDeficitMode; rw [hMByte2 MktOff.deficitMode.toNat (by rw [hMSz1]; decide)]; rfl
  have hClkD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → sClk.readU64 (dData + o) = sPre.readU64 (dData + o) := fun o hf' =>
    hdV.memEqOutside_readU64 (R := fun _ => False) hf' hAccPreClk.to_memStackOr (fun _ _ h => h)
  have hClkM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sClk.readU64 (mData + o) = sPre.readU64 (mData + o) := fun o hf' =>
    hmV.memEqOutside_readU64 (R := fun _ => False) hf' hAccPreClk.to_memStackOr (fun _ _ h => h)
  have hClkP : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → sClk.readU64 (fData + o) = sPre.readU64 (fData + o) := fun o hf' =>
    hfV.memEqOutside_readU64 (R := fun _ => False) hf' hAccPreClk.to_memStackOr (fun _ _ h => h)
  have hClkMax : sClk.readU16 (mData + MktOff.maxFrontBps) = acctMktMaxFrontBps mAcct1 :=
    slot_readU16_of_accUnchanged hB h1 hnd1 hM1 hMSz1 hmV hAccPreClk.to_memStackOr (by decide)
  have hPreFeeSetD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → sPreFee.readU64 (dData + o) = sSet.readU64 (dData + o) := fun o hf' =>
    hdV.memEqOutside_readU64 (R := fun _ => False) hf' hAccSetPre.to_memStackOr (fun _ _ h => h)
  have hPreFeeSetP : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → sPreFee.readU64 (fData + o) = sSet.readU64 (fData + o) := fun o hf' =>
    hfV.memEqOutside_readU64 (R := fun _ => False) hf' hAccSetPre.to_memStackOr (fun _ _ h => h)
  have ⟨hFeeSetIns, hFeeSetRes, hPreFeeVB⟩ := liq_dex_feeSetRes_preFeeVB (liqFee := liqFee) hdV hmV hfV hSlotLt hDisjDM hDisjDF
    (by rw [hOrD] at hDisj05; exact hDisj05) (by rw [hOrD] at hDisj03; exact hDisj03)
    (by rw [← hOrD]; exact hInfo0.2.1) hInfo3.2.1 hInfo5.2.1 hAccPreClk hAccSetPre hSetSpec.1 hFeeFrame
  have hDRewEq : acctDexTotalRewards dAcct2 = acctDexTotalRewards dAcct1 :=
    dex_read_u64_eq_of_not_in_W hB hD1 h0 rfl hnd0 hDSz2 hDByte2 hMem fun b hb =>
      hNotWD (DexOff.totalRewards.toNat + b) (dex_off_bounds_vb_ins_rew hb).2.2.1
        (Or.inr (by have : DexOff.totalRewards.toNat = 120 := rfl; omega))
  have hD4 : acctDexFourBuckets dAcct2 + liqFee.toNat = acctDexFourBuckets dAcct1 := by
    unfold acctDexFourBuckets acctDexTotalCapital acctDexTotalInsurance acctDexTotalResidual
    rw [hDRewEq, hPostD DexOff.totalCapital (by decide), hPostD DexOff.totalInsurance (by decide), hPostD DexOff.totalResidual (by decide),
        ← hPreD DexOff.totalCapital (by decide), ← hPreD DexOff.totalInsurance (by decide), ← hPreD DexOff.totalResidual (by decide),
        ← hClkD DexOff.totalCapital (by decide), ← hClkD DexOff.totalInsurance (by decide), ← hClkD DexOff.totalResidual (by decide)]
    have h1' := hSetSpec.2.2.1
    have h2' : (sFee.readU64 (dData + DexOff.totalCapital)).toNat + liqFee.toNat = (sPreFee.readU64 (dData + DexOff.totalCapital)).toNat := hFeeDC
    rw [hPreFeeSetD DexOff.totalCapital (by decide)] at h2'
    have h3' := hPostFeeD4; rw [hFeeSetIns, hFeeSetRes] at h3'
    dsimp only [dData, dex, specs] at h1' h2' h3' ⊢; omega
  have hDVB : (acctDexVaultBalance dAcct2).toNat + liqFee.toNat = (acctDexVaultBalance dAcct1).toNat := by
    unfold acctDexVaultBalance
    rw [hPostD DexOff.vaultBalance (by decide), hPostFeeVB, ← hPreD DexOff.vaultBalance (by decide), ← hPreFeeVB]
    exact hFeeVB
  have hDexCons : ChainDexConserved df c → ChainDexConserved df (commitTx c metas signers sPost) :=
    liq_dexConserved_pres df c (commitTx c metas signers sPost) dKey vaultPdaKey liqTokKey liqFee
      dAcct1 dAcct2 hD1 hD2 hLiveD2 hDFrozen hDVaultKey hD4 hDVB
      (fun hNe d hd hld => by
        by_cases hk : WKey df.dexKey
        · rcases hk with hEq | hEq | hEq | ⟨e, _, hEq⟩ | ⟨hPos, hEq | hEq⟩
          · exact absurd hEq.symm hNe
          · rw [hEq, hM1] at hd; cases hd; exact absurd hld (isLiveMktAcct_not_dex hLiveM1)
          · rw [hEq, hP1] at hd; cases hd; exact absurd hld (isLivePflAcct_not_dex hLiveP1)
          · rw [hEq, e.hL1] at hd; cases hd; exact absurd hld (isLivePflAcct_not_dex e.hLiveL1)
          · rw [hEq] at hd; exact absurd (hld.1.symm.trans ((hSplCommit hPos).2.2.1 d hd)) df.percProgNeSpl
          · rw [hEq] at hd; exact absurd (hld.1.symm.trans ((hSplCommit hPos).2.2.2.2.1 d hd)) df.percProgNeSpl
        · exact hExist df.dexKey d hd hk)
      (fun hNotSpl v hv hInit => by
        by_cases hk : WKey df.vaultTokKey
        · rcases hk with hEq | hEq | hEq | ⟨e, _, hEq⟩ | ⟨hPos, hEq | hEq⟩
          · rw [hEq, hD1] at hv; cases hv; exact absurd (hDOwn1.symm.trans hInit.1) df.percProgNeSpl
          · rw [hEq, hM1] at hv; cases hv; exact absurd (hMOwn1.symm.trans hInit.1) df.percProgNeSpl
          · rw [hEq, hP1] at hv; cases hv; exact absurd (hPOwn1.symm.trans hInit.1) df.percProgNeSpl
          · rw [hEq, e.hL1] at hv; cases hv; exact absurd (e.hLiveL1.1.symm.trans hInit.1) df.percProgNeSpl
          · exact absurd hEq (hNotSpl hPos).1
          · exact absurd hEq (hNotSpl hPos).2
        · exact hExist df.vaultTokKey v hv hk)
      (fun hPos => (hSplCommit hPos).2.2.2.2.2.2.1)
      (fun hPos => (hSplCommit hPos).2.2.2.2.2.2.2.1)
      (fun hPos => (hSplCommit hPos).2.2.2.2.2.2.2.2)
  have hPreLpLock : (sClk.readU64 (lp + LegOff.lockedMm)).toNat = (acctLegLockedMm pAcct1 slotIdx.toNat).toNat :=
    slot_legLockedMm_eq hB h2 hnd2 hP1 hPSz1 hfV hSlotLt hAccPreClk.to_memStackOr
  have hPreFeeLpLock : sPreFee.readU64 (lp + LegOff.lockedMm) = sSet.readU64 (lp + LegOff.lockedMm) :=
    readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.lockedMm) (w := 8) (by decide) (by decide)).2.1
      fun x hx => hAccSetPre x (by have := (hLpV.inSpan_sub (by decide) hx).1; have := legPtrAt_toNat hfV hSlotLt; have := hfV.1; omega)
  have hPflFw : acctPflTotalCap pAcct1 - ((acctPflCapital pAcct1).toNat + (acctLegLockedMm pAcct1 slotIdx.toNat).toNat) ≤
      acctPflTotalCap pAcct2 := by
    unfold acctPflTotalCap acctPflCapital acctPflTotalLockedMm
    rw [hPostP PflOff.capital (by decide), hPostP PflOff.totalLockedMm (by decide), hPostCapP,
        ← hPreP PflOff.capital (by decide), ← hPreP PflOff.totalLockedMm (by decide),
        ← hClkP PflOff.capital (by decide), ← hClkP PflOff.totalLockedMm (by decide), ← hPreLpLock]
    have h1' := hExtra1.2.1
    have h2' : (sPreFee.readU64 (fData + PflOff.totalLockedMm)).toNat - (sPreFee.readU64 (lp + LegOff.lockedMm)).toNat ≤
        (sFee.readU64 (fData + PflOff.totalLockedMm)).toNat - (sFee.readU64 (lp + LegOff.lockedMm)).toNat := hFeeLock
    rw [hPreFeeSetP PflOff.totalLockedMm (by decide), hPreFeeLpLock] at h2'
    exact nat_fw_chain h1' h2'
  have hFeeSetM : ∀ x, inSpan mData MktOff.size x → sFee.mem x = sSet.mem x := fun x hx => by
    have hxLo : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans hmV.1 hx.1
    have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := by omega
    rw [hFeeFrame x hxLo
          (fun h => not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjDM) (hdV.inSpan_sub (by decide) h) hx)
          (fun h => not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjDM) (hdV.inSpan_sub (by decide) h) hx)
          (fun h => not_inSpan_of_spansDisjoint hDisjMF (hfV.inSpan_sub (by decide) h) hx)
          (fun h => not_inSpan_of_spansDisjoint hDisjMF (hfV.inSpan_sub (by decide) h) hx)
          (fun h => not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h)) hx)
          (fun _ => not_inSpan_spl_pair_of_inSpan_data (by rw [hOrM] at hDisj15; exact hDisj15) (by rw [hOrM] at hDisj13; exact hDisj13) (by rw [← hOrM]; exact hInfo1.2.1) hInfo5.2.1 hInfo3.2.1 hx),
        hAccSetPre x hxSt]
  have hMktFieldUnch : extra.isSome → ∀ (o : UInt64), 208 ≤ o.toNat → o.toNat + 8 ≤ 256 →
      byteArrayReadU64 mAcct2.data o.toNat = byteArrayReadU64 mAcct1.data o.toNat := fun hSome o hLo hHi =>
    mkt_read_eq_of_not_in_W hB hM1 h1 rfl hnd1 hMSz2 hMByte2 hMem fun b hb =>
      hNotWM (o.toNat + b) (by have : MktOff.size.toNat = 400 := rfl; omega)
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [lOpt, hSome], by omega, by omega⟩))))
  obtain ⟨sRec, hSRecPfl, hSRecMkt, hSRecIdx, hSRecSide, hSRecRaw, hSRecEK, hSRecKS, hSRecPp, hSRecLm, hSRecSf, hSRecVal, _, haircut, hP4Eq⟩ :=
    kernel_settleAndRefreshLeg_record_spec pKey mKey dData mData fData slotIdx curSlot shortfall false true
      sClk sSet hdV hmV hfV hSlotLt hDisjDM hDisjDF hDisjMF hSpClk hSet
  have hSRecLink : sRec.linkedToChain df.percProgId c :=
    settleRecord_linkedToChain_of_slot hB h1 h2 hnd1 hnd2 hM1 hLiveM1 hP1 hLiveP1 hmV hfV
      hSlotLt hLegAct hLegMkt (hClkM MktOff.kLong (by decide)) (hClkM MktOff.kShort (by decide))
      (fun x hx => hAccPreClk x (by have := (legPtrAt_inSpan_pfl hfV hSlotLt hx).1; have := hfV.1; omega))
      hSRecPfl hSRecMkt hSRecIdx hSRecSide hSRecRaw hSRecEK hSRecKS hSRecPp hSRecLm
  have hExtraCommit : ∀ e, extra = some e →
      ∃ lAcct2 : ChainAcct,
        (commitTx c metas signers sPost).accts (metas[7]'e.h7).key = some lAcct2 ∧
        isLivePflAcct df.percProgId lAcct2 ∧
        acctPflDex lAcct2 = acctPflDex e.lAcct1 ∧
        acctPflOwner lAcct2 = acctPflOwner e.lAcct1 ∧
        acctPflMatcherCtx lAcct2 = acctPflMatcherCtx e.lAcct1 ∧
        (∀ o : Nat, o + 8 ≤ PflOff.size.toNat →
          byteArrayReadU64 lAcct2.data o = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 7) + UInt64.ofNat o)) := by
    intro e hE
    rcases commitTx_written_slot_read hB e.hL1 e.h7 rfl e.hnd7 e.hLWrit hMem (hMetaDisjAll 7 e.h7 e.hnd7) with
      ⟨lAcct2, hL2, hLOwn2, hLSz2, _, hLByte2, _, hLU64_2, _⟩
    have ⟨hLiveL2, hLDex2, hLOwn2Pk, hLMatch2⟩ := commit_pfl_live_and_fields hB e.h7 e.hnd7 e.hL1 e.hLiveL1 hLOwn2 hLSz2 hLByte2 hMem
      fun i hi hF => hNotWL (accPtr ACC_MEM_LO specs 7) (by simp [lOpt, hE]) i hi hF
    exact ⟨lAcct2, hL2, hLiveL2, hLDex2, hLOwn2Pk, hLMatch2, fun o ho => hLU64_2 o (by rw [e.hLiveL1.2.1]; exact ho)⟩
  exact ⟨dAcct2, mAcct2, pAcct2, sRec, haircut, hD2, hM2, hP2, hLiveD2, hLiveM2, hLiveP2,
    hDFrozen, hMFrozen, hPDex2, hPOwn2Pk, hPMatch2, hMktOracleEq, hM2NotRes, hMaxEq, hOtherLegs,
    (fun hPos => ⟨(hSplCommit hPos).2.2.1, (hSplCommit hPos).2.2.2.1, (hSplCommit hPos).2.2.2.2.1, (hSplCommit hPos).2.2.2.2.2.1⟩),
    hDexCons, hPflFw, hPreM, hClkM, hPostM, hPreM8, hClkM8, hPostM8, hClkMax, hFeeSetM, hMktFieldUnch,
    hSRecPfl, hSRecMkt, hSRecIdx, hSRecSf, hSRecVal, hSRecLink, (by rw [← hSRecSf]; exact hP4Eq), hUnt, hExist, hNoNew, hExtraCommit⟩

/-- Op 12 Mode 0 commit wrapper: thin specialization of `op12_commit_base` (`extra = none`) + `liq_build_summary`. -/
private theorem op12_commit_mode0
    {df : DeploymentFacts} {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sClk sSet sPreFee sFee sPost : SvmState}
    {dAcct1 mAcct1 pAcct1 : ChainAcct} {slotIdx curSlot liqFee shortfall : UInt64}
    (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (h3 : 3 < metas.length) (h5 : 5 < metas.length)
    (hCtx : LiqCommitHyps df vaultBump c metas signers ix sClk sSet sPreFee sFee sPost
      dAcct1 mAcct1 pAcct1 slotIdx curSlot liqFee shortfall h0 h1 h2 h3 h5)
    (liqObj : CompiledLiqTriggerAndFee) (hSfPos : 0 < shortfall.toNat) (hLiqVal : liqObj.valid)
    (hMode0Out : memEqOutside sPost.mem sFee.mem (MemStackOr (LiqMode0TailW
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx)))
    (hMode0Cap : (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital)).toNat +
      (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm)).toNat =
      (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital)).toNat +
      (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm)).toNat)
    (hMode0Nb : SvmMktNoBankruptcyNoAdl (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) sPost)
    (hMode0Adl : SvmMktAdlProRataInv (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) sPost) :
    StepSummaryPost df c (commitTx c metas signers sPost) signers := by
  have ⟨_, hB, _, hnd1, hnd2, hnd3, hnd5, _, _, _, hD1, hM1, hP1, hLiveD1, hLiveM1, hLiveP1, _, _,
    hdV, hmV, hfV, hDisjDM, hDisjDF, hDisjMF, hSlotLt, hLegAct, hLegMkt, hAccPreClk, hSpClk, hSet, hAccSetPre,
    _, _, _, hFeeFrame, _, _⟩ := hCtx
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  let dex := accPtr ACC_MEM_LO specs 0; let mkt := accPtr ACC_MEM_LO specs 1
  let pfl := accPtr ACC_MEM_LO specs 2; let liqTok := accPtr ACC_MEM_LO specs 3
  let vaultPda := accPtr ACC_MEM_LO specs 5
  let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt; let fData := AccountView.dataPtr pfl
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hInfo1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hInfo2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hOrM : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hM1]; exact hLiveM1.2.1
  have hOrP : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hP1]; exact hLiveP1.2.1
  have hSetSpec := kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot shortfall false true
    sClk sSet hdV hmV hfV hSlotLt hDisjDM hDisjDF hDisjMF hSpClk hSet
  have hMem : memEqOutside sPost.mem sPre.mem (MemStackOr (LiqFootprint dData mData fData slotIdx none vaultPda liqTok liqFee)) := by
    intro x hx
    have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := fun h => hx (Or.inl h)
    have hNotW : ¬ LiqFootprint dData mData fData slotIdx none vaultPda liqTok liqFee x := fun h => hx (Or.inr h)
    have hxLo : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt hxSt
    rw [hMode0Out x (fun h => h.elim hxSt fun h => by
          rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> apply hNotW
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl h))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h)))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))))),
        hFeeFrame x hxLo
          (fun h => hNotW (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          (fun h => hNotW (Or.inr (Or.inl h)))
          (fun h => hNotW (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
          (fun h => hNotW (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
          (fun h => hNotW (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) h))))))))))))))))
          (fun hPos => ⟨fun h => hNotW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hPos, Or.inl h⟩))))),
            fun h => hNotW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hPos, Or.inr (Or.inl h)⟩))))),
            fun h => hNotW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hPos, Or.inr (Or.inr (Or.inl h))⟩))))),
            fun h => hNotW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hPos, Or.inr (Or.inr (Or.inr h))⟩)))))⟩),
        hAccSetPre x hxSt, hSetSpec.1 x (fun h => h.elim hxSt (fun hs => hNotW (Or.inl hs))), hAccPreClk x hxSt]
  have hMode0Sub : ∀ x, LiqMode0TailW mData fData slotIdx x → inSpan mData MktOff.size x ∨ inSpan fData PflOff.size x := fun x h => by
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inl (hmV.inSpan_sub (by decide) h)
    · exact Or.inl (hmV.inSpan_sub (by decide) h)
    · exact Or.inl (hmV.inSpan_sub (by decide) h)
    · exact Or.inl (hmV.inSpan_sub (by decide) h)
    · exact Or.inl (hmV.inSpan_sub (by decide) h)
    · exact Or.inl (hmV.inSpan_sub (by decide) h)
    · exact Or.inl (hmV.inSpan_sub (by decide) h)
    · exact Or.inl (hmV.inSpan_sub (by decide) h)
    · exact Or.inr (hfV.inSpan_sub (by decide) h)
    · exact Or.inr (hfV.inSpan_sub (by decide) h)
    · exact Or.inr (hfV.inSpan_sub (by decide) h)
    · exact Or.inr (hfV.inSpan_sub (by decide) h)
    · exact Or.inr (hfV.inSpan_sub (by decide) h)
    · exact Or.inr (legPtrAt_inSpan_pfl hfV hSlotLt h)
  have hPostAgreeSpl : ∀ (j : Nat) (hj : j < metas.length)
      (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ 1 → j ≠ 2 → ∀ x, inSpan (accPtr ACC_MEM_LO specs j) (88 + SPL_TOKEN_SIZE) x → sPost.mem x = sFee.mem x := by
    intro j hj hndj hne1 hne2 x hx
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
    have hD1' := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 hj hne1.symm hnd1 hndj
    have hD2' := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h2 hj hne2.symm hnd2 hndj
    have hDP1 := dataPtr_toNat_of_lt (a := mkt) (by have := hInfo1.2.1; dsimp only [mkt, specs]; omega)
    have hDP2 := dataPtr_toNat_of_lt (a := pfl) (by have := hInfo2.2.1; dsimp only [pfl, specs]; omega)
    have h253 : (88 + SPL_TOKEN_SIZE).toNat = 253 := by decide
    have h10240 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    apply hMode0Out x; rintro (hSt | h)
    · have := hIj.1; have := stack_le_accLo; unfold inSpan at hx; dsimp only [specs] at hx; omega
    · rcases hMode0Sub x h with h | h
      · unfold inSpan at hx h; rw [hOrM] at hD1'; dsimp only [mData, mkt, specs] at h hDP1 hx; omega
      · unfold inSpan at hx h; rw [hOrP] at hD2'; dsimp only [fData, pfl, specs] at h hDP2 hx; omega
  have hPostFeeD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → sPost.readU64 (dData + o) = sFee.readU64 (dData + o) := fun o hf' =>
    hdV.memEqOutside_readU64 hf' hMode0Out fun x hx hr =>
      (hMode0Sub x hr).elim (fun h => not_inSpan_of_spansDisjoint hDisjDM h (hdV.inSpan_sub hf' hx))
        (fun h => not_inSpan_of_spansDisjoint hDisjDF h (hdV.inSpan_sub hf' hx))
  obtain ⟨dAcct2, mAcct2, pAcct2, sRec, haircut, hD2, hM2, hP2, hLiveD2, hLiveM2, hLiveP2,
    hDFrozen, hMFrozen, hPDex2, hPOwn2Pk, hPMatch2, hMktOracleEq, hM2NotRes, hMaxEq, hOtherLegs, hSplOwners,
    hDexCons, hPflFw, hPreM, hClkM, hPostM, _, _, hPostM8, hClkMax, hFeeSetM, _,
    hSRecPfl, hSRecMkt, hSRecIdx, hSRecSf, hSRecVal, hSRecLink, hP4Eq, hUnt, hExist, hNoNew, _⟩ :=
    op12_commit_base tcb hCtx none hMem (hPostAgreeSpl 5 h5 hnd5 (by decide) (by decide)) (hPostAgreeSpl 3 h3 hnd3 (by decide) (by decide))
      (by rw [hPostFeeD DexOff.totalCapital (by decide), hPostFeeD DexOff.totalInsurance (by decide), hPostFeeD DexOff.totalResidual (by decide)])
      (hPostFeeD DexOff.vaultBalance (by decide)) hMode0Cap
  have hMPostSet : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      (o = MktOff.realizedPool ∨ o = MktOff.totalPosPnl ∨ o = MktOff.insurance ∨ o = MktOff.insFronted) →
      sPost.readU64 (mData + o) = sSet.readU64 (mData + o) := fun o hf' hRP => by
    have hPostFeeM : sPost.readU64 (mData + o) = sFee.readU64 (mData + o) :=
      hmV.memEqOutside_readU64 hf' hMode0Out fun _ hx hr => by
        rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h
        · exact spanValid_field_disj hmV hf' (by decide) (by rcases hRP with rfl | rfl | rfl | rfl <;> decide) hx h
        · exact spanValid_field_disj hmV hf' (by decide) (by rcases hRP with rfl | rfl | rfl | rfl <;> decide) hx h
        · exact spanValid_field_disj hmV hf' (by decide) (by rcases hRP with rfl | rfl | rfl | rfl <;> decide) hx h
        · exact spanValid_field_disj hmV hf' (by decide) (by rcases hRP with rfl | rfl | rfl | rfl <;> decide) hx h
        · exact spanValid_field_disj hmV hf' (by decide) (by rcases hRP with rfl | rfl | rfl | rfl <;> decide) hx h
        · exact spanValid_field_disj hmV hf' (by decide) (by rcases hRP with rfl | rfl | rfl | rfl <;> decide) hx h
        · exact spanValid_field_disj hmV hf' (by decide) (by rcases hRP with rfl | rfl | rfl | rfl <;> decide) hx h
        · exact spanValid_field_disj hmV hf' (by decide) (by rcases hRP with rfl | rfl | rfl | rfl <;> decide) hx h
        · exact spanValid_disj_other_acct hmV hfV hf' (by decide) hDisjMF hx h
        · exact spanValid_disj_other_acct hmV hfV hf' (by decide) hDisjMF hx h
        · exact spanValid_disj_other_acct hmV hfV hf' (by decide) hDisjMF hx h
        · exact spanValid_disj_other_acct hmV hfV hf' (by decide) hDisjMF hx h
        · exact spanValid_disj_other_acct hmV hfV hf' (by decide) hDisjMF hx h
        · exact not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hfV hSlotLt h) (hmV.inSpan_sub hf' hx)
    rw [hPostFeeM]
    exact readU64_eq_of_memEqRange (hmV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1 fun x hx => hFeeSetM x (hmV.inSpan_sub hf' hx)
  have hIns2Eq : acctMktInsurance mAcct2 = sSet.readU64 (mData + MktOff.insurance) :=
    (hPostM MktOff.insurance (by decide)).trans (hMPostSet MktOff.insurance (by decide) (Or.inr (Or.inr (Or.inl rfl))))
  have hFr2Eq : acctMktInsFronted mAcct2 = sSet.readU64 (mData + MktOff.insFronted) :=
    (hPostM MktOff.insFronted (by decide)).trans (hMPostSet MktOff.insFronted (by decide) (Or.inr (Or.inr (Or.inr rfl))))
  have hIns1Eq : sClk.readU64 (mData + MktOff.insurance) = acctMktInsurance mAcct1 :=
    (hClkM MktOff.insurance (by decide)).trans (hPreM MktOff.insurance (by decide))
  have hFr1Eq : sClk.readU64 (mData + MktOff.insFronted) = acctMktInsFronted mAcct1 :=
    (hClkM MktOff.insFronted (by decide)).trans (hPreM MktOff.insFronted (by decide))
  have hMktMaxFront : ChainMktMaxFrontValid df.percProgId mAcct1 → ChainMktMaxFrontValid df.percProgId mAcct2 :=
    chainMktMaxFrontValid_pres_of_svm hLiveM1 hClkMax hFr1Eq
      (by rw [hMaxEq, ← hClkMax]; exact (settleRefresh_maxFrontBps_eq hdV hmV hfV hSlotLt hDisjDM hDisjMF hSetSpec.1).symm)
      hFr2Eq hSetSpec.2.2.2.1.2.2.1
  have hMktPotMutex : ChainMktPotMutex df.percProgId mAcct1 → ChainMktPotMutex df.percProgId mAcct2 :=
    chainMktPotMutex_pres_of_svm hLiveM1
      ((hClkM MktOff.realizedPool (by decide)).trans (hPreM MktOff.realizedPool (by decide))) hFr1Eq
      ((hPostM MktOff.realizedPool (by decide)).trans (hMPostSet MktOff.realizedPool (by decide) (Or.inl rfl))) hFr2Eq
      hSetSpec.2.2.2.1.2.2.2.2
  have hMktInsStep : ChainMktMaxFrontValid df.percProgId mAcct1 → MktInsStepLaw df.percProgId signers mAcct1 mAcct2 := fun _ =>
    mktInsStepLaw_of_settle hM2NotRes
      (by rw [hIns2Eq, hFr2Eq, ← hIns1Eq, ← hFr1Eq]; exact hSetSpec.2.2.2.1.1)
      (by rw [hIns2Eq, hFr2Eq, ← hIns1Eq, ← hClkMax]; exact hSetSpec.2.2.2.1.2.2.2.1)
  let ev : MktValueEvent := {
    mktKey := (metas[1]'h1).key, gain := sRec.gain, loss := sRec.loss, shortfall := shortfall.toNat,
    haircut := haircut, frontWriteOff := 0, dust := 0, adlTriggered := true, effRemoved := 0 }
  have hEvEq : ev.haircut + ev.frontWriteOff + (acctMktTotalPosPnl mAcct2).toNat + (acctMktRealizedPool mAcct1).toNat +
      (acctMktInsFronted mAcct2).toNat + ev.loss =
      (acctMktTotalPosPnl mAcct1).toNat + (acctMktRealizedPool mAcct2).toNat +
        (acctMktInsFronted mAcct1).toNat + ev.dust + ev.gain + ev.shortfall := by
    dsimp only [ev]; unfold acctMktTotalPosPnl acctMktRealizedPool acctMktInsFronted
    rw [hPostM MktOff.totalPosPnl (by decide), hPostM MktOff.realizedPool (by decide), hPostM MktOff.insFronted (by decide),
        hMPostSet MktOff.totalPosPnl (by decide) (Or.inr (Or.inl rfl)),
        hMPostSet MktOff.realizedPool (by decide) (Or.inl rfl),
        hMPostSet MktOff.insFronted (by decide) (Or.inr (Or.inr (Or.inr rfl))),
        ← hPreM MktOff.totalPosPnl (by decide), ← hPreM MktOff.realizedPool (by decide), ← hPreM MktOff.insFronted (by decide),
        ← hClkM MktOff.totalPosPnl (by decide), ← hClkM MktOff.realizedPool (by decide), ← hClkM MktOff.insFronted (by decide)]
    omega
  have hNb2 : ChainMktNoBankruptcyNoAdl df.percProgId mAcct2 := fun _ => by
    unfold SvmMktNoBankruptcyNoAdl at hMode0Nb; rw [hPostM8]
    unfold acctMktOiLong acctMktOiShort acctMktRawBasisLong acctMktRawBasisShort acctMktAdlLong acctMktAdlShort
    rw [hPostM MktOff.oiLong (by decide), hPostM MktOff.oiShort (by decide),
        hPostM MktOff.rawBasisLong (by decide), hPostM MktOff.rawBasisShort (by decide),
        hPostM MktOff.adlLong (by decide), hPostM MktOff.adlShort (by decide)]
    exact hMode0Nb
  have hAdl2 : ChainMktAdlProRataInv df.percProgId mAcct2 := fun _ => by
    unfold SvmMktAdlProRataInv at hMode0Adl
    unfold acctMktOiLong acctMktOiShort acctMktRawBasisLong acctMktRawBasisShort acctMktAdlLong acctMktAdlShort
    rw [hPostM MktOff.oiLong (by decide), hPostM MktOff.oiShort (by decide),
        hPostM MktOff.rawBasisLong (by decide), hPostM MktOff.rawBasisShort (by decide),
        hPostM MktOff.adlLong (by decide), hPostM MktOff.adlShort (by decide)]
    exact hMode0Adl
  exact liq_build_summary df c (commitTx c metas signers sPost) metas signers
    (metas[0]'h0).key (metas[1]'h1).key (metas[2]'h2).key (metas[5]'h5).key (metas[3]'h3).key slotIdx liqFee
    dAcct1 dAcct2 mAcct1 mAcct2 pAcct1 pAcct2 none
    hD1 hD2 hM1 hM2 hP1 hP2 hLiveD1 hLiveD2 hLiveM1 hLiveM2 hLiveP1 hLiveP2
    (fun _ _ _ h => by cases h) hSplOwners hDFrozen hMFrozen hPDex2 hPOwn2Pk hPMatch2
    hMktOracleEq hMktMaxFront hMktPotMutex hMktInsStep hSlotLt hLegAct hLegMkt hOtherLegs hPflFw hDexCons
    (fun _ _ => hNb2) (fun _ _ => hAdl2) sRec hSRecPfl hSRecMkt hSRecIdx hSRecVal hSRecLink
    ev rfl (Nat.le_of_eq hSRecSf.symm) (fun _ => hSfPos) hEvEq
    (fun h0 _ => absurd h0 (by dsimp only [ev]; omega))
    (fun _ _ => by rw [hSRecSf]; exact hSfPos)
    liqObj hLiqVal _
    (fun k =>
      ⟨fun h => h.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inl)
          fun h => h.elim (fun ⟨_, hE, _⟩ => nomatch hE) (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr),
       fun h => h.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inl)
          fun h => h.elim (fun ⟨_, _, _, hE, _⟩ => nomatch hE) (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr)⟩)
    hUnt hExist hNoNew

/-- Pure `SvmState` market-invariant & value-event builder for Op 12 Mode 1 (keeps `op12_commit_mode1`
    well within 200k heartbeats). -/
private theorem liq_mode1_mkt_post
    (percProgId mKey : Pubkey) (signers : List Pubkey) (mAcct1 mAcct2 : ChainAcct)
    (dData mData fData lData slotIdx liqSlot curSlot : UInt64) (side : UInt8)
    (sPre sClk sSet sFee sPreSet2 sSet2 sPost : SvmState)
    (hLiveM1 : isLiveMktAcct percProgId mAcct1)
    (hM2NotRes : acctMktStatus mAcct2 ≠ STATUS_RESOLVED)
    (hMaxEq : acctMktMaxFrontBps mAcct2 = acctMktMaxFrontBps mAcct1)
    (hdV : DexPtrValid dData) (hmV : MktPtrValid mData) (hfV : PflPtrValid fData) (hlV : PflPtrValid lData)
    (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat) (hLSlotLt : liqSlot.toNat < MAX_LEGS.toNat)
    (hDisjDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDisjDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hDisjDL : spansDisjoint dData DexOff.size lData PflOff.size)
    (hDisjMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hDisjML : spansDisjoint mData MktOff.size lData PflOff.size)
    (hSpClk : StackRoom sClk 56) (hSpPre2 : StackRoom sPreSet2 56)
    (hSet1 : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot false true sClk = .ok 0 sSet)
    (hSet2 : Program.settleAndRefreshLeg dData mData lData liqSlot curSlot false false sPreSet2 = .ok 0 sSet2)
    (hOiPos : 0 < (sFee.readU64 (mData + if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)).toNat)
    (hFeeSetM : ∀ x, inSpan mData MktOff.size x → sFee.mem x = sSet.mem x)
    (hPreM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sPre.readU64 (mData + o) = byteArrayReadU64 mAcct1.data o.toNat)
    (hClkM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sClk.readU64 (mData + o) = sPre.readU64 (mData + o))
    (hClkMax : sClk.readU16 (mData + MktOff.maxFrontBps) = acctMktMaxFrontBps mAcct1)
    (hPostM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → byteArrayReadU64 mAcct2.data o.toNat = sPost.readU64 (mData + o))
    (hPreM8 : sPre.readU8 (mData + MktOff.deficitMode) = acctMktDeficitMode mAcct1)
    (hClkM8 : sClk.readU8 (mData + MktOff.deficitMode) = sPre.readU8 (mData + MktOff.deficitMode))
    (hPostM8 : acctMktDeficitMode mAcct2 = sPost.readU8 (mData + MktOff.deficitMode))
    (hMktFieldUnch : ∀ o : UInt64, 208 ≤ o.toNat → o.toNat + 8 ≤ 256 →
      byteArrayReadU64 mAcct2.data o.toNat = byteArrayReadU64 mAcct1.data o.toNat)
    (hPostSet2M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      (o.toNat + 8 ≤ MktOff.activeLegs.toNat ∨ MktOff.activeLegs.toNat + 8 ≤ o.toNat) →
      sPost.readU64 (mData + o) = sSet2.readU64 (mData + o))
    (hPreSet2FeeM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sPreSet2.readU64 (mData + o) = sFee.readU64 (mData + o))
    (hPreSet2FeeMax : sPreSet2.readU16 (mData + MktOff.maxFrontBps) = sFee.readU16 (mData + MktOff.maxFrontBps))
    (hPreSet2FeeDef : sPreSet2.readU8 (mData + MktOff.deficitMode) = sFee.readU8 (mData + MktOff.deficitMode))
    (hPostSet2Def : sPost.readU8 (mData + MktOff.deficitMode) = sSet2.readU8 (mData + MktOff.deficitMode)) :
    (ChainMktNoBankruptcyNoAdl percProgId mAcct1 → ChainMktNoBankruptcyNoAdl percProgId mAcct2) ∧
    (ChainMktAdlProRataInv percProgId mAcct1 → ChainMktAdlProRataInv percProgId mAcct2) ∧
    (acctMktDeficitMode mAcct1 = 0 → acctMktDeficitMode mAcct2 = 0) ∧
    (ChainMktMaxFrontValid percProgId mAcct1 → ChainMktMaxFrontValid percProgId mAcct2) ∧
    (ChainMktPotMutex percProgId mAcct1 → ChainMktPotMutex percProgId mAcct2) ∧
    (ChainMktMaxFrontValid percProgId mAcct1 → MktInsStepLaw percProgId signers mAcct1 mAcct2) ∧
    ∃ ev : MktValueEvent,
      ev.mktKey = mKey ∧ ev.shortfall = 0 ∧ (ev.adlTriggered = true → 0 < ev.shortfall) ∧
      ev.haircut + ev.frontWriteOff + (acctMktTotalPosPnl mAcct2).toNat + (acctMktRealizedPool mAcct1).toNat +
        (acctMktInsFronted mAcct2).toNat + ev.loss =
        (acctMktTotalPosPnl mAcct1).toNat + (acctMktRealizedPool mAcct2).toNat +
          (acctMktInsFronted mAcct1).toNat + ev.dust + ev.gain + ev.shortfall := by
  have hSet1Spec := kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot 0 false true
    sClk sSet hdV hmV hfV hSlotLt hDisjDM hDisjDF hDisjMF hSpClk hSet1
  have hExtra1 := settleAndRefreshLeg_extra_bounds dData mData fData slotIdx curSlot 0 false true
    sClk sSet hdV hmV hfV hSlotLt hDisjDM hDisjDF hDisjMF hSpClk hSet1
  have hSet2Spec := kernel_settleAndRefreshLeg_spec dData mData lData liqSlot curSlot 0 false false
    sPreSet2 sSet2 hdV hmV hlV hLSlotLt hDisjDM hDisjDL hDisjML hSpPre2 hSet2
  have hExtra2 := settleAndRefreshLeg_extra_bounds dData mData lData liqSlot curSlot 0 false false
    sPreSet2 sSet2 hdV hmV hlV hLSlotLt hDisjDM hDisjDL hDisjML hSpPre2 hSet2
  have hFeeSetMU64 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sFee.readU64 (mData + o) = sSet.readU64 (mData + o) := fun o hf' =>
    readU64_eq_of_memEqRange (hmV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1 fun x hx => hFeeSetM x (hmV.inSpan_sub hf' hx)
  have hFeeSetMDef : sFee.readU8 (mData + MktOff.deficitMode) = sSet.readU8 (mData + MktOff.deficitMode) :=
    hFeeSetM _ (hmV.inSpan_sub (by decide) (inSpan_self_one _))
  have hFeeSetMMax : sFee.readU16 (mData + MktOff.maxFrontBps) = sSet.readU16 (mData + MktOff.maxFrontBps) :=
    DoStep.readU16_eq_of_mem_eq_outside (W := fun x => ¬ inSpan mData MktOff.size x)
      (hmV.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1
      (fun x hx => hFeeSetM x (Classical.byContradiction hx))
      (fun x hx hNot => hNot (hmV.inSpan_sub (by decide) hx))
  have hSetClkM216 : ∀ o : UInt64, 208 ≤ o.toNat → o.toNat + 8 ≤ 256 → sSet.readU64 (mData + o) = sClk.readU64 (mData + o) := fun o hLo hHi => by
    have hfit : o.toNat + (8 : UInt64).toNat ≤ MktOff.size.toNat := by have : MktOff.size.toNat = 400 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
    exact readU64_eq_of_memEqRange (hmV.off_noWrap hfit (by decide)).2.1 fun _ hx =>
      settleRefresh_mkt_mem_eq hdV hmV hfV hSlotLt hDisjDM hDisjMF hSet1Spec.1 hfit (by decide)
        (fun _ h1 h2 => by have : (8 : UInt64).toNat = 8 := rfl; omega) hx
  have hOiLEq := hMktFieldUnch MktOff.oiLong (by decide) (by decide)
  have hOiSEq := hMktFieldUnch MktOff.oiShort (by decide) (by decide)
  have hRLEq  := hMktFieldUnch MktOff.rawBasisLong (by decide) (by decide)
  have hRSEq  := hMktFieldUnch MktOff.rawBasisShort (by decide) (by decide)
  have hAdlLEq := hMktFieldUnch MktOff.adlLong (by decide) (by decide)
  have hAdlSEq := hMktFieldUnch MktOff.adlShort (by decide) (by decide)
  have hAdlPres : ChainMktAdlProRataInv percProgId mAcct1 → ChainMktAdlProRataInv percProgId mAcct2 := fun hAdl _ => by
    have h1' := hAdl hLiveM1
    unfold acctMktOiLong acctMktOiShort acctMktRawBasisLong acctMktRawBasisShort acctMktAdlLong acctMktAdlShort at h1' ⊢
    rw [hOiLEq, hOiSEq, hRLEq, hRSEq, hAdlLEq, hAdlSEq]; exact h1'
  have hNbPres : ChainMktNoBankruptcyNoAdl percProgId mAcct1 → ChainMktNoBankruptcyNoAdl percProgId mAcct2 := fun hNb _ => by
    have h1' := hNb hLiveM1
    unfold acctMktOiLong acctMktOiShort acctMktRawBasisLong acctMktRawBasisShort acctMktAdlLong acctMktAdlShort at h1' ⊢
    rw [hOiLEq, hOiSEq, hRLEq, hRSEq, hAdlLEq, hAdlSEq]
    refine ⟨fun hDef2 => ?_, h1'.2.1, h1'.2.2⟩
    by_cases hDef1 : acctMktDeficitMode mAcct1 = 0
    · exact h1'.1 hDef1
    · exfalso
      have hOiSideM1 : 0 < (byteArrayReadU64 mAcct1.data (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort).toNat).toNat := by
        rw [← hPreM _ (by split <;> decide), ← hClkM _ (by split <;> decide),
            ← hSetClkM216 _ (by split <;> decide) (by split <;> decide), ← hFeeSetMU64 _ (by split <;> decide)]
        exact hOiPos
      have hContraRaw : byteArrayReadU64 mAcct1.data MktOff.rawBasisLong.toNat = 0 →
          byteArrayReadU64 mAcct1.data MktOff.rawBasisShort.toNat = 0 → False := fun hRL0 hRS0 => by
        by_cases hS : side == SIDE_LONG
        · simp only [hS, ↓reduceIte] at hOiSideM1; rw [(h1'.2.1 hRL0).1] at hOiSideM1; exact absurd hOiSideM1 (by decide)
        · simp only [hS, Bool.false_eq_true, ↓reduceIte] at hOiSideM1; rw [(h1'.2.2 hRS0).1] at hOiSideM1; exact absurd hOiSideM1 (by decide)
      by_cases hDefSet : sSet.readU8 (mData + MktOff.deficitMode) = 0
      · have hClkNe : sClk.readU8 (mData + MktOff.deficitMode) ≠ 0 := by rw [hClkM8, hPreM8]; exact hDef1
        have ⟨hRL0, hRS0⟩ := hExtra1.2.2 hClkNe hDefSet
        rw [hClkM MktOff.rawBasisLong (by decide), hPreM MktOff.rawBasisLong (by decide)] at hRL0
        rw [hClkM MktOff.rawBasisShort (by decide), hPreM MktOff.rawBasisShort (by decide)] at hRS0
        exact hContraRaw hRL0 hRS0
      · have hPS2Ne : sPreSet2.readU8 (mData + MktOff.deficitMode) ≠ 0 := by
          rw [hPreSet2FeeDef, hFeeSetMDef]; exact hDefSet
        have hSet2Zero : sSet2.readU8 (mData + MktOff.deficitMode) = 0 := by
          rw [← hPostSet2Def, ← hPostM8]; exact hDef2
        have ⟨hRL0, hRS0⟩ := hExtra2.2.2 hPS2Ne hSet2Zero
        have hPS2Raw : ∀ o : UInt64, 208 ≤ o.toNat → o.toNat + 8 ≤ 256 →
            sPreSet2.readU64 (mData + o) = byteArrayReadU64 mAcct1.data o.toNat := fun o hLo hHi => by
          rw [hPreSet2FeeM o (by have : MktOff.size.toNat = 400 := rfl; omega),
              hFeeSetMU64 o (by have : MktOff.size.toNat = 400 := rfl; omega),
              hSetClkM216 o hLo hHi, hClkM o (by have : MktOff.size.toNat = 400 := rfl; omega),
              hPreM o (by have : MktOff.size.toNat = 400 := rfl; omega)]
        rw [hPS2Raw MktOff.rawBasisLong (by decide) (by decide)] at hRL0
        rw [hPS2Raw MktOff.rawBasisShort (by decide) (by decide)] at hRS0
        exact hContraRaw hRL0 hRS0
  have hMidM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      sPreSet2.readU64 (mData + o) = sSet.readU64 (mData + o) := fun o hf' =>
    (hPreSet2FeeM o hf').trans (hFeeSetMU64 o hf')
  have hMaxSet : sSet.readU16 (mData + MktOff.maxFrontBps) = sClk.readU16 (mData + MktOff.maxFrontBps) :=
    settleRefresh_maxFrontBps_eq hdV hmV hfV hSlotLt hDisjDM hDisjMF hSet1Spec.1
  have hMaxPS2 : sPreSet2.readU16 (mData + MktOff.maxFrontBps) = sSet.readU16 (mData + MktOff.maxFrontBps) :=
    hPreSet2FeeMax.trans hFeeSetMMax
  have hMaxSet2 : sSet2.readU16 (mData + MktOff.maxFrontBps) = sPreSet2.readU16 (mData + MktOff.maxFrontBps) :=
    settleRefresh_maxFrontBps_eq hdV hmV hlV hLSlotLt hDisjDM hDisjML hSet2Spec.1
  have hMax2 : acctMktMaxFrontBps mAcct2 = sSet2.readU16 (mData + MktOff.maxFrontBps) := by
    rw [hMaxSet2, hMaxPS2, hMaxSet, hClkMax]; exact hMaxEq
  have hIns2Eq : acctMktInsurance mAcct2 = sSet2.readU64 (mData + MktOff.insurance) :=
    (hPostM MktOff.insurance (by decide)).trans (hPostSet2M MktOff.insurance (by decide) (by decide))
  have hFr2Eq : acctMktInsFronted mAcct2 = sSet2.readU64 (mData + MktOff.insFronted) :=
    (hPostM MktOff.insFronted (by decide)).trans (hPostSet2M MktOff.insFronted (by decide) (by decide))
  have hIns1Eq : sClk.readU64 (mData + MktOff.insurance) = acctMktInsurance mAcct1 :=
    (hClkM MktOff.insurance (by decide)).trans (hPreM MktOff.insurance (by decide))
  have hFr1Eq : sClk.readU64 (mData + MktOff.insFronted) = acctMktInsFronted mAcct1 :=
    (hClkM MktOff.insFronted (by decide)).trans (hPreM MktOff.insFronted (by decide))
  have hMktMaxFront : ChainMktMaxFrontValid percProgId mAcct1 → ChainMktMaxFrontValid percProgId mAcct2 :=
    chainMktMaxFrontValid_pres_of_svm hLiveM1 hClkMax hFr1Eq hMax2 hFr2Eq
      (fun hFr => hSet2Spec.2.2.2.1.2.2.1
        (svmMktMaxFrontValid_of_fields_eq hMaxPS2 (hMidM MktOff.insFronted (by decide))
          (hSet1Spec.2.2.2.1.2.2.1 hFr)))
  have hMktPotMutex : ChainMktPotMutex percProgId mAcct1 → ChainMktPotMutex percProgId mAcct2 :=
    chainMktPotMutex_pres_of_svm hLiveM1
      ((hClkM MktOff.realizedPool (by decide)).trans (hPreM MktOff.realizedPool (by decide))) hFr1Eq
      ((hPostM MktOff.realizedPool (by decide)).trans (hPostSet2M MktOff.realizedPool (by decide) (by decide))) hFr2Eq
      (fun hPm => hSet2Spec.2.2.2.1.2.2.2.2
        (svmMktPotMutex_of_fields_eq (hMidM MktOff.realizedPool (by decide)) (hMidM MktOff.insFronted (by decide))
          (hSet1Spec.2.2.2.1.2.2.2.2 hPm)))
  have hMktInsStep : ChainMktMaxFrontValid percProgId mAcct1 → MktInsStepLaw percProgId signers mAcct1 mAcct2 := fun _ => by
    have hStep1 := hSet1Spec.2.2.2.1.2.2.2.1
    have hSum2 := hSet2Spec.2.2.2.1.1
    have hStep2 := hSet2Spec.2.2.2.1.2.2.2.1
    rw [hMidM MktOff.insurance (by decide)] at hSum2 hStep2
    rw [hMidM MktOff.insFronted (by decide)] at hSum2
    rw [hMaxPS2, hMaxSet] at hStep2
    have ⟨hSum, hCap⟩ := mktInsStepLaw_settle_trans hSet1Spec.2.2.2.1.1 hSum2 hStep1 hStep2
    exact mktInsStepLaw_of_settle hM2NotRes
      (by rw [hIns2Eq, hFr2Eq, ← hIns1Eq, ← hFr1Eq]; exact hSum)
      (by rw [hIns2Eq, hFr2Eq, ← hIns1Eq, ← hClkMax]; exact hCap)
  rcases hSet1Spec.2.2.2.2.2.2.2.2.2.2 with ⟨gain1, haircut1, _, hValEq1⟩
  rcases hSet2Spec.2.2.2.2.2.2.2.2.2.2 with ⟨gain2, haircut2, _, hValEq2⟩
  let lp := Program.legPtrAt fData slotIdx; let liqLp := Program.legPtrAt lData liqSlot
  let loss1 := if sClk.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (sClk.readU64 (lp + LegOff.rawBasis)).toNat ∧
      (sClk.readU64 (mData + if sClk.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat < (sClk.readU64 (lp + LegOff.entryK)).toNat
    then mulDivCeilSatNat (sClk.readU64 (lp + LegOff.rawBasis)).toNat
      ((sClk.readU64 (lp + LegOff.entryK)).toNat - (sClk.readU64 (mData + if sClk.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat) POS_SCALE.toNat else 0
  let loss2 := if sPreSet2.readU8 (liqLp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (sPreSet2.readU64 (liqLp + LegOff.rawBasis)).toNat ∧
      (sPreSet2.readU64 (mData + if sPreSet2.readU8 (liqLp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat < (sPreSet2.readU64 (liqLp + LegOff.entryK)).toNat
    then mulDivCeilSatNat (sPreSet2.readU64 (liqLp + LegOff.rawBasis)).toNat
      ((sPreSet2.readU64 (liqLp + LegOff.entryK)).toNat - (sPreSet2.readU64 (mData + if sPreSet2.readU8 (liqLp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat) POS_SCALE.toNat else 0
  let ev : MktValueEvent := {
    mktKey := mKey, gain := gain1 + gain2, loss := loss1 + loss2,
    shortfall := 0, haircut := haircut1 + haircut2, frontWriteOff := 0, dust := 0, adlTriggered := false, effRemoved := 0 }
  have hEvEq : ev.haircut + ev.frontWriteOff + (acctMktTotalPosPnl mAcct2).toNat + (acctMktRealizedPool mAcct1).toNat +
      (acctMktInsFronted mAcct2).toNat + ev.loss =
      (acctMktTotalPosPnl mAcct1).toNat + (acctMktRealizedPool mAcct2).toNat +
        (acctMktInsFronted mAcct1).toNat + ev.dust + ev.gain + ev.shortfall := by
    dsimp only [ev]; unfold acctMktTotalPosPnl acctMktRealizedPool acctMktInsFronted
    rw [hPostM MktOff.totalPosPnl (by decide), hPostM MktOff.realizedPool (by decide), hPostM MktOff.insFronted (by decide),
        hPostSet2M MktOff.totalPosPnl (by decide) (by decide), hPostSet2M MktOff.realizedPool (by decide) (by decide),
        hPostSet2M MktOff.insFronted (by decide) (by decide),
        ← hPreM MktOff.totalPosPnl (by decide), ← hPreM MktOff.realizedPool (by decide), ← hPreM MktOff.insFronted (by decide),
        ← hClkM MktOff.totalPosPnl (by decide), ← hClkM MktOff.realizedPool (by decide), ← hClkM MktOff.insFronted (by decide)]
    rw [hMidM MktOff.realizedPool (by decide), hMidM MktOff.totalPosPnl (by decide), hMidM MktOff.insFronted (by decide)] at hValEq2
    dsimp only [loss1, loss2, lp, liqLp] at hValEq1 hValEq2 ⊢
    have : (0 : UInt64).toNat = 0 := rfl; omega
  have hDef0Pres : acctMktDeficitMode mAcct1 = 0 → acctMktDeficitMode mAcct2 = 0 := fun h0 => by
    have hSet1Def0 := hSet1Spec.2.2.2.2.2.2.2.2.1 rfl (by rw [hClkM8, hPreM8]; exact h0)
    have hPS2Def0 : sPreSet2.readU8 (mData + MktOff.deficitMode) = 0 := by rw [hPreSet2FeeDef, hFeeSetMDef]; exact hSet1Def0
    have hSet2Def0 := hSet2Spec.2.2.2.2.2.2.2.2.1 rfl hPS2Def0
    rw [hPostM8, hPostSet2Def]; exact hSet2Def0
  exact ⟨hNbPres, hAdlPres, hDef0Pres, hMktMaxFront, hMktPotMutex, hMktInsStep, ev, rfl, rfl, (fun h => by cases h), hEvEq⟩

/-- Op 12 Mode 1 commit wrapper: thin specialization of `op12_commit_base` (`extra = some ...`) + `liq_mode1_mkt_post` + `liq_build_summary`. -/
private theorem op12_commit_mode1
    {df : DeploymentFacts} {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sClk sSet sPreFee sFee sPost : SvmState}
    {dAcct1 mAcct1 pAcct1 : ChainAcct} {slotIdx curSlot liqFee : UInt64}
    (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (h3 : 3 < metas.length) (h5 : 5 < metas.length)
    (hCtx : LiqCommitHyps df vaultBump c metas signers ix sClk sSet sPreFee sFee sPost
      dAcct1 mAcct1 pAcct1 slotIdx curSlot liqFee 0 h0 h1 h2 h3 h5)
    (e1 : LiqMode1Slot df.percProgId c metas signers)
    (oLiqKey : Pubkey) (sPreSet2 sSet2 : SvmState)
    (hMDexEq1 : acctMktDex mAcct1 = (metas[0]'h0).key)
    (hLDexEq1 : acctPflDex e1.lAcct1 = (metas[0]'h0).key)
    (hLOwnEq1 : acctPflOwner e1.lAcct1 = oLiqKey) (hOwnLiqSig : oLiqKey ∈ signers)
    (liqSlot rawClose : UInt64) (side : UInt8) (liqObj : CompiledLiqTriggerAndFee)
    (hLSlotLt : liqSlot.toNat < MAX_LEGS.toNat) (hRawClosePos : 0 < rawClose.toNat) (hLiqVal : liqObj.valid)
    (hOiPos : 0 < (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) +
      if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)).toNat)
    (hSpPre2 : StackRoom sPreSet2 56)
    (hSet2 : Program.settleAndRefreshLeg
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))
      liqSlot curSlot false false sPreSet2 = .ok 0 sSet2)
    (hMode1Out : memEqOutside sPost.mem sFee.mem (MemStackOr fun x =>
      SettleRefreshFootprint
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.activeLegs) 8 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.legCount) 1 x ∨
      PflMutableFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) x))
    (hMode1Dex : (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital)).toNat +
      (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalInsurance)).toNat +
      (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalResidual)).toNat =
      (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital)).toNat +
      (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalInsurance)).toNat +
      (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalResidual)).toNat)
    (hMode1Cap : (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital)).toNat +
      (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm)).toNat =
      (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital)).toNat +
      (sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.totalLockedMm)).toNat)
    (hPostSet2M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      (o.toNat + 8 ≤ MktOff.activeLegs.toNat ∨ MktOff.activeLegs.toNat + 8 ≤ o.toNat) →
      sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + o) =
        sSet2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + o))
    (hPreSet2FeeM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      sPreSet2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + o) =
        sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + o))
    (hPreSet2FeeMax : sPreSet2.readU16 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.maxFrontBps) =
      sFee.readU16 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.maxFrontBps))
    (hPreSet2FeeDef : sPreSet2.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.deficitMode) =
      sFee.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.deficitMode))
    (hPostSet2Def : sPost.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.deficitMode) =
      sSet2.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.deficitMode))
    (hFeeAgreeL : ∀ x : UInt64, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) PflOff.size x →
      sFee.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hLiqCap : ∃ liqLoss : Nat,
      svmPflTotalCap (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) sFee ≤
        svmPflTotalCap (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) sPost + liqLoss ∧
      liqLoss ≤ svmPflMktLossSum (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) sFee) :
    StepSummaryPost df c (commitTx c metas signers sPost) signers := by
  have ⟨_, hB, hnd0, hnd1, hnd2, hnd3, hnd5, _, _, _, hD1, hM1, hP1, hLiveD1, hLiveM1, hLiveP1, _, _,
    hdV, hmV, hfV, hDisjDM, hDisjDF, hDisjMF, hSlotLt, hLegAct, hLegMkt, hAccPreClk, hSpClk, hSet1, hAccSetPre,
    _, _, _, hFeeFrame, _, _⟩ := hCtx
  rcases e1 with ⟨h7, hnd7, hLWrit, lAcct1, hL1, hLiveL1, hlV, hDisjDL, hDisjML, hDisjFL⟩
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  let dex := accPtr ACC_MEM_LO specs 0; let mkt := accPtr ACC_MEM_LO specs 1
  let pfl := accPtr ACC_MEM_LO specs 2; let liqTok := accPtr ACC_MEM_LO specs 3
  let vaultPda := accPtr ACC_MEM_LO specs 5; let liqPfl := accPtr ACC_MEM_LO specs 7
  let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt
  let fData := AccountView.dataPtr pfl; let lData := AccountView.dataPtr liqPfl
  let e1 : LiqMode1Slot df.percProgId c metas signers :=
    ⟨h7, hnd7, hLWrit, lAcct1, hL1, hLiveL1, hlV, hDisjDL, hDisjML, hDisjFL⟩
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hInfo0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hInfo1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hInfo2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hInfo7 := serializeTx_slot_info c metas signers ix df.percProgId hB h7 hnd7
  have hOrD : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hD1]; exact hLiveD1.2.1
  have hOrM : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hM1]; exact hLiveM1.2.1
  have hOrP : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hP1]; exact hLiveP1.2.1
  have hOrL : (c.acctOrEmpty (metas[7]'h7).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hL1]; exact hLiveL1.2.1
  have hSet1Spec := kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot 0 false true
    sClk sSet hdV hmV hfV hSlotLt hDisjDM hDisjDF hDisjMF hSpClk hSet1
  have hMem : memEqOutside sPost.mem sPre.mem (MemStackOr (LiqFootprint dData mData fData slotIdx (some lData) vaultPda liqTok liqFee)) := by
    intro x hx
    have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := fun h => hx (Or.inl h)
    have hNotW : ¬ LiqFootprint dData mData fData slotIdx (some lData) vaultPda liqTok liqFee x := fun h => hx (Or.inr h)
    have hxLo : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt hxSt
    rw [hMode1Out x (fun h => h.elim hxSt fun h => by
          rcases h with h | h | h | h
          · exact hNotW (Or.inl h)
          · exact hNotW (Or.inr (Or.inr (Or.inl h)))
          · exact hNotW (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact hNotW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
        hFeeFrame x hxLo
          (fun h => hNotW (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          (fun h => hNotW (Or.inr (Or.inl h)))
          (fun h => hNotW (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
          (fun h => hNotW (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
          (fun h => hNotW (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) h))))))))))))))))
          (fun hPos => ⟨fun h => hNotW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hPos, Or.inl h⟩))))),
            fun h => hNotW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hPos, Or.inr (Or.inl h)⟩))))),
            fun h => hNotW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hPos, Or.inr (Or.inr (Or.inl h))⟩))))),
            fun h => hNotW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hPos, Or.inr (Or.inr (Or.inr h))⟩)))))⟩),
        hAccSetPre x hxSt, hSet1Spec.1 x (fun h => h.elim hxSt (fun hs => hNotW (Or.inl hs))), hAccPreClk x hxSt]
  have hPostAgreeSpl : ∀ (j : Nat) (hj : j < metas.length)
      (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 7 →
      ∀ x, inSpan (accPtr ACC_MEM_LO specs j) (88 + SPL_TOKEN_SIZE) x → sPost.mem x = sFee.mem x := by
    intro j hj hndj hne0 hne1 hne2 hne7 x hx
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
    have hD0 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 hj hne0.symm hnd0 hndj
    have hD1' := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 hj hne1.symm hnd1 hndj
    have hD2' := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h2 hj hne2.symm hnd2 hndj
    have hD7 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h7 hj hne7.symm hnd7 hndj
    have hDP0 := dataPtr_toNat_of_lt (a := dex) (by have := hInfo0.2.1; dsimp only [dex, specs]; omega)
    have hDP1 := dataPtr_toNat_of_lt (a := mkt) (by have := hInfo1.2.1; dsimp only [mkt, specs]; omega)
    have hDP2 := dataPtr_toNat_of_lt (a := pfl) (by have := hInfo2.2.1; dsimp only [pfl, specs]; omega)
    have hDP7 := dataPtr_toNat_of_lt (a := liqPfl) (by have := hInfo7.2.1; dsimp only [liqPfl, specs]; omega)
    have h253 : (88 + SPL_TOKEN_SIZE).toNat = 253 := by decide
    have h10240 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    apply hMode1Out x; rintro (hSt | h)
    · have := hIj.1; have := stack_le_accLo; unfold inSpan at hx; dsimp only [specs] at hx; omega
    · have hSub : inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fData PflOff.size x ∨ inSpan lData PflOff.size x := by
        rcases h with h | h | h | h
        · rcases settleRefreshFootprint_sub hdV hmV hfV hSlotLt h with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl (hmV.inSpan_sub (by decide) h))
        · exact Or.inr (Or.inr (Or.inl (hfV.inSpan_sub (by decide) h)))
        · exact Or.inr (Or.inr (Or.inr (h.subset_pfl hlV)))
      rcases hSub with h | h | h | h
      · unfold inSpan at hx h; rw [hOrD] at hD0; dsimp only [dData, dex, specs] at h hDP0 hx; omega
      · unfold inSpan at hx h; rw [hOrM] at hD1'; dsimp only [mData, mkt, specs] at h hDP1 hx; omega
      · unfold inSpan at hx h; rw [hOrP] at hD2'; dsimp only [fData, pfl, specs] at h hDP2 hx; omega
      · unfold inSpan at hx h; rw [hOrL] at hD7; dsimp only [lData, liqPfl, specs] at h hDP7 hx; omega
  have hPostFeeVB : sPost.readU64 (dData + DexOff.vaultBalance) = sFee.readU64 (dData + DexOff.vaultBalance) :=
    hdV.memEqOutside_readU64 (by decide) hMode1Out fun _ hx hr => by
      rcases hr with h | h | h | h
      · rcases h with h | h | h | h | h | h | h | h | h | h
        · exact spanValid_field_disj hdV (by decide) (by decide) (by decide) hx h
        · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM hx h
        · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM hx h
        · exact spanValid_field_disj hdV (by decide) (by decide) (by decide) hx h
        · exact spanValid_field_disj hdV (by decide) (by decide) (by decide) hx h
        · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM hx h
        · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM hx h
        · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM hx h
        · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM hx h
        · exact not_inSpan_of_spansDisjoint hDisjDF ((syncLegFootprint_sub_pflMut hfV hSlotLt h).subset_pfl hfV) (hdV.inSpan_sub (by decide) hx)
      · exact spanValid_disj_other_acct hdV hmV (by decide) (by decide) hDisjDM hx h
      · exact spanValid_disj_other_acct hdV hfV (by decide) (by decide) hDisjDF hx h
      · exact not_inSpan_of_spansDisjoint hDisjDL (h.subset_pfl hlV) (hdV.inSpan_sub (by decide) hx)
  obtain ⟨dAcct2, mAcct2, pAcct2, sRec1, _, hD2, hM2, hP2, hLiveD2, hLiveM2, hLiveP2,
    hDFrozen, hMFrozen, hPDex2, hPOwn2Pk, hPMatch2, hMktOracleEq, hM2NotRes, hMaxEq, hOtherLegs, hSplOwners,
    hDexCons, hPflFw, hPreM, hClkM, hPostM, hPreM8, hClkM8, hPostM8, hClkMax, hFeeSetM, hMktFieldUnch,
    hSRec1Pfl, hSRec1Mkt, hSRec1Idx, _, hSRec1Val, hSRec1Link, _, hUnt, hExist, hNoNew, hExtraCommit⟩ :=
    op12_commit_base tcb hCtx (some e1) hMem (hPostAgreeSpl 5 h5 hnd5 (by decide) (by decide) (by decide) (by decide))
      (hPostAgreeSpl 3 h3 hnd3 (by decide) (by decide) (by decide) (by decide))
      hMode1Dex hPostFeeVB hMode1Cap
  obtain ⟨lAcct2, hL2, hLiveL2, hLDex2, hLOwn2Pk, hLMatch2, hLU64_2⟩ := hExtraCommit e1 rfl
  obtain ⟨hNbPres, hAdlPres, hDef0Pres, hMktMaxFront, hMktPotMutex, hMktInsStep, ev, hEvMkt, hEvSf0, hEvAdl, hEvEq⟩ :=
    liq_mode1_mkt_post df.percProgId (metas[1]'h1).key signers mAcct1 mAcct2 dData mData fData lData slotIdx liqSlot curSlot side
      sPre sClk sSet sFee sPreSet2 sSet2 sPost hLiveM1 hM2NotRes hMaxEq hdV hmV hfV hlV hSlotLt hLSlotLt
      hDisjDM hDisjDF hDisjDL hDisjMF hDisjML hSpClk hSpPre2 hSet1 hSet2 hOiPos hFeeSetM
      hPreM hClkM hClkMax hPostM hPreM8 hClkM8 hPostM8 (hMktFieldUnch rfl) hPostSet2M hPreSet2FeeM hPreSet2FeeMax hPreSet2FeeDef hPostSet2Def
  have hLiqBridge : ∃ liqSettleLoss : Nat,
      acctPflTotalCap lAcct1 ≤ acctPflTotalCap lAcct2 + liqSettleLoss ∧
      liqSettleLoss ≤ acctPflMktLossSum mAcct1 lAcct1 := by
    have hLPre8 : ∀ o : Nat, o < 976 → sFee.readU8 (lData + UInt64.ofNat o) = byteArrayRead lAcct1.data o := fun o ho => by
      have hOf : (lData + UInt64.ofNat o).toNat = lData.toNat + o := u64_add_ofNat_toNat_noWrap (by have := hlV.2; have : PflOff.size.toNat = 976 := rfl; dsimp only [lData, liqPfl, specs]; omega)
      have hAg : sFee.readU8 (lData + UInt64.ofNat o) = sPre.readU8 (lData + UInt64.ofNat o) :=
        hFeeAgreeL _ ⟨by rw [hOf]; dsimp only [lData, liqPfl, specs]; omega, by rw [hOf]; have : PflOff.size.toNat = 976 := rfl; dsimp only [lData, liqPfl, specs]; omega⟩
      rw [hAg]
      have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h7 hnd7 o (by rw [hOrL]; exact ho)
      unfold Chain.acctOrEmpty at hR; rw [hL1] at hR; exact hR
    have hLPre64 : ∀ o : Nat, o + 8 ≤ 976 → sFee.readU64 (lData + UInt64.ofNat o) = byteArrayReadU64 lAcct1.data o := fun o ho => by
      have hNW : (lData + UInt64.ofNat o).toNat + 8 ≤ 2 ^ 64 := by
        rw [u64_add_ofNat_toNat_noWrap (by have := hlV.2; have : PflOff.size.toNat = 976 := rfl; dsimp only [lData, liqPfl, specs]; omega)]
        have := hlV.2; have : PflOff.size.toNat = 976 := rfl; dsimp only [lData, liqPfl, specs]; omega
      have hAg : sFee.readU64 (lData + UInt64.ofNat o) = sPre.readU64 (lData + UInt64.ofNat o) :=
        readU64_eq_of_memEqRange hNW fun x hx => hFeeAgreeL x (by
          have hOf := u64_add_ofNat_toNat_noWrap (a := lData) (k := o) (by have := hlV.2; have : PflOff.size.toNat = 976 := rfl; dsimp only [lData, liqPfl, specs]; omega)
          have : PflOff.size.toNat = 976 := rfl; have : (8 : UInt64).toNat = 8 := rfl
          unfold inSpan at hx; dsimp only [lData, liqPfl, specs] at hx hOf ⊢; exact ⟨by rw [hOf] at hx; omega, by rw [hOf] at hx; omega⟩)
      rw [hAg]
      have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h7 hnd7 o (by rw [hOrL]; exact ho)
      unfold Chain.acctOrEmpty at hR; rw [hL1] at hR; exact hR
    have hBr1 := pfl_svm_chain_bridge sFee lData lAcct1 hlV hLPre8 hLPre64
    have hFeePreM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
        (o = MktOff.marketId ∨ o = MktOff.kLong ∨ o = MktOff.kShort) →
        sFee.readU64 (mData + o) = byteArrayReadU64 mAcct1.data o.toNat := fun o hf' hMK => by
      have hFeeS : sFee.readU64 (mData + o) = sSet.readU64 (mData + o) :=
        readU64_eq_of_memEqRange (hmV.off_noWrap hf' (by decide)).2.1 fun x hx => hFeeSetM x (hmV.inSpan_sub hf' hx)
      have hSetC : sSet.readU64 (mData + o) = sClk.readU64 (mData + o) :=
        hmV.memEqOutside_readU64 hf' hSet1Spec.1 fun x hx hr => by
          rcases hr with h | h | h | h | h | h | h | h | h | h
          · exact spanValid_disj_other_acct hmV hdV hf' (by decide) (spansDisjoint_symm hDisjDM) hx h
          · exact spanValid_field_disj hmV hf' (by decide) (by rcases hMK with rfl | rfl | rfl <;> decide) hx h
          · exact spanValid_field_disj hmV hf' (by decide) (by rcases hMK with rfl | rfl | rfl <;> decide) hx h
          · exact spanValid_disj_other_acct hmV hdV hf' (by decide) (spansDisjoint_symm hDisjDM) hx h
          · exact spanValid_disj_other_acct hmV hdV hf' (by decide) (spansDisjoint_symm hDisjDM) hx h
          · exact spanValid_field_disj hmV hf' (by decide) (by rcases hMK with rfl | rfl | rfl <;> decide) hx h
          · exact spanValid_field_disj hmV hf' (by decide) (by rcases hMK with rfl | rfl | rfl <;> decide) hx h
          · exact spanValid_field_disj hmV hf' (by decide) (by rcases hMK with rfl | rfl | rfl <;> decide) hx h
          · exact spanValid_field_disj hmV hf' (by decide) (by rcases hMK with rfl | rfl | rfl <;> decide) hx h
          · exact not_inSpan_of_spansDisjoint hDisjMF ((syncLegFootprint_sub_pflMut hfV hSlotLt h).subset_pfl hfV) (hmV.inSpan_sub hf' hx)
      rw [hFeeS, hSetC, hClkM o hf', hPreM o hf']
    have hLossEq := hBr1.2.2 mData mAcct1
      (hFeePreM MktOff.marketId (by decide) (Or.inl rfl))
      (hFeePreM MktOff.kLong (by decide) (Or.inr (Or.inl rfl)))
      (hFeePreM MktOff.kShort (by decide) (Or.inr (Or.inr rfl)))
    have hPostCapL : acctPflTotalCap lAcct2 = svmPflTotalCap lData sPost := by
      unfold acctPflTotalCap acctPflCapital acctPflTotalLockedMm svmPflTotalCap
      have hC := hLU64_2 PflOff.capital.toNat (by decide)
      have hL := hLU64_2 PflOff.totalLockedMm.toNat (by decide)
      rw [UInt64.ofNat_toNat] at hC hL; rw [hC, hL]
    rcases hLiqCap with ⟨liqLoss, hCapL, hLossL⟩
    exact ⟨liqLoss, by rw [← hBr1.1, hPostCapL]; exact hCapL, by rw [← hLossEq]; exact hLossL⟩
  rcases hLiqBridge with ⟨liqSettleLoss, hLiqCapBnd, hLiqLossBnd⟩
  exact liq_build_summary df c (commitTx c metas signers sPost) metas signers
    (metas[0]'h0).key (metas[1]'h1).key (metas[2]'h2).key (metas[5]'h5).key (metas[3]'h3).key slotIdx liqFee
    dAcct1 dAcct2 mAcct1 mAcct2 pAcct1 pAcct2 (some ((metas[7]'h7).key, lAcct1, lAcct2))
    hD1 hD2 hM1 hM2 hP1 hP2 hLiveD1 hLiveD2 hLiveM1 hLiveM2 hLiveP1 hLiveP2
    (fun lKey l1 l2 hEq => by
      cases hEq
      refine ⟨hL1, hL2, hLiveL1, hLiveL2, hLDex2, hLOwn2Pk, hLMatch2, fun u hdex hown => ?_⟩
      have hSigU : u ∈ signers := by rw [← hown, hLOwnEq1]; exact hOwnLiqSig
      have hMDexDf : acctMktDex mAcct1 = df.dexKey := hMDexEq1.trans (hLDexEq1.symm.trans hdex)
      exact ⟨.signedTrade (metas[1]'h1).key 0 rawClose.toNat 0 liqSettleLoss 0 0 0,
        hSigU, hRawClosePos, Or.inl rfl, lAcct1, lAcct2, hL1, hL2, hLiveL1, hLiveL2,
        hLDex2.trans hdex, hLOwn2Pk.trans hown, mAcct1, hM1, hLiveM1, hMDexDf,
        Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun _ h0 => absurd rfl h0, by omega, fun _ => hLiqLossBnd⟩)
    hSplOwners hDFrozen hMFrozen hPDex2 hPOwn2Pk hPMatch2
    hMktOracleEq hMktMaxFront hMktPotMutex hMktInsStep hSlotLt hLegAct hLegMkt hOtherLegs hPflFw hDexCons
    (fun hNb _ => hNbPres hNb) (fun _ hAdl => hAdlPres hAdl)
    sRec1 hSRec1Pfl hSRec1Mkt hSRec1Idx hSRec1Val hSRec1Link
    ev hEvMkt (by omega) hEvAdl hEvEq
    (fun _ _ => by
      unfold acctMktAdlLong acctMktAdlShort
      rw [hMktFieldUnch rfl MktOff.adlLong (by decide) (by decide),
          hMktFieldUnch rfl MktOff.adlShort (by decide) (by decide)]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩)
    (fun hDef1 hDef2 => absurd (hDef0Pres hDef1) hDef2)
    liqObj hLiqVal _
    (fun k =>
      ⟨fun h => h.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inl)
          fun h => h.elim (fun ⟨e, hE, hEq⟩ => by cases hE; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, hEq⟩))))
            (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr),
       fun h => h.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inl)
          fun h => h.elim (fun ⟨_, _, _, hE, hEq⟩ => by cases hE; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e1, rfl, hEq⟩))))
            (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr)⟩)
    hUnt hExist hNoNew

/-- Abstract-`SvmState` split of `hAfterRem` (from `liq_settle_trigger_spec`) into the optional
    fee block (`sPreFee → sFee`) and either the Mode 0 or Mode 1 tail (`sFee → sPost`), keeping
    `serializeTx` completely out of monad-peeling terms. -/
private theorem liq_split_fee_and_mode
    (n : UInt64) (dex mkt pfl liqTok mint vaultPda tokProg : AccountView)
    (progId curSlot slotIdx mid rawClose remRaw freeCap legLock liqFee shortfall freshCtx : UInt64)
    (mode side : UInt8) (sPreFee sPost : SvmState)
    (hAfterRem : liqAfterRemProg n dex mkt pfl liqTok mint vaultPda tokProg progId curSlot slotIdx mid rawClose remRaw freeCap legLock liqFee shortfall freshCtx mode side sPreFee = .ok () sPost) :
    ∃ sFee : SvmState,
      liqFeeProg dex pfl liqTok mint vaultPda tokProg slotIdx freeCap legLock liqFee sPreFee = .ok () sFee ∧
      (mode = 0 → liqMode0Prog (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx curSlot mid rawClose remRaw liqFee shortfall side sFee = .ok () sPost) ∧
      (mode = 1 → shortfall = 0 ∧ 9 ≤ n.toNat ∧
        liqMode1Prog n dex mkt pfl tokProg progId curSlot slotIdx mid rawClose remRaw liqFee freshCtx side sFee = .ok () sPost) := by
  unfold liqAfterRemProg at hAfterRem; dsimp only at hAfterRem
  let dData := AccountView.dataPtr dex; let fData := AccountView.dataPtr pfl
  let lp := Program.legPtrAt fData slotIdx
  let rest := liqAfterFeeProg n dex mkt pfl tokProg progId curSlot slotIdx mid rawClose remRaw liqFee shortfall freshCtx mode side
  have hSplit1 : ∃ sFee : SvmState,
      liqFeeProg dex pfl liqTok mint vaultPda tokProg slotIdx freeCap legLock liqFee sPreFee = .ok () sFee ∧
      rest sFee = .ok () sPost := by
    unfold liqFeeProg; dsimp only
    by_cases hPos : liqFee > 0
    · simp only [hPos, ↓reduceIte] at hAfterRem ⊢
      let feeFree := if liqFee < freeCap then liqFee else freeCap
      let feeLock := liqFee - feeFree
      have hStep1 : ∃ s1 : SvmState,
          (if feeFree > 0 then storeU64 fData PflOff.capital (freeCap - feeFree) else pure ()) sPreFee = .ok () s1 ∧
          (do
            if feeLock > 0 then
              storeU64 lp LegOff.lockedMm (legLock - feeLock)
              Program.subU64At fData PflOff.totalLockedMm feeLock
            Program.subU64At dData DexOff.totalCapital liqFee
            Program.subU64At dData DexOff.vaultBalance liqFee
            let dec  ← loadU8 dData DexOff.decimals
            let bump ← loadU8 dData DexOff.vaultBump
            let _ ← CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec
              TAG_DEX_VAULT (AccountView.keyPtr dex) bump
            rest) s1 = .ok () sPost := by
        by_cases hFF : (if liqFee < freeCap then liqFee else freeCap) > 0
        · have hFF' : feeFree > 0 := hFF
          simp only [hFF, ↓reduceIte] at hAfterRem
          rw [bind_ok_iff] at hAfterRem; rcases hAfterRem with ⟨_, s1, hSt, hC⟩
          exact ⟨s1, by simp only [hFF', ↓reduceIte]; exact hSt, hC⟩
        · have hFF' : ¬ feeFree > 0 := hFF
          simp only [hFF, ↓reduceIte] at hAfterRem
          exact ⟨sPreFee, by simp only [hFF', ↓reduceIte]; rfl, hAfterRem⟩
      rcases hStep1 with ⟨s1, hFF1, h1⟩
      have hStep2 : ∃ s2 : SvmState,
          (if feeLock > 0 then do storeU64 lp LegOff.lockedMm (legLock - feeLock); Program.subU64At fData PflOff.totalLockedMm feeLock else pure ()) s1 = .ok () s2 ∧
          (do
            Program.subU64At dData DexOff.totalCapital liqFee
            Program.subU64At dData DexOff.vaultBalance liqFee
            let dec  ← loadU8 dData DexOff.decimals
            let bump ← loadU8 dData DexOff.vaultBump
            let _ ← CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec
              TAG_DEX_VAULT (AccountView.keyPtr dex) bump
            rest) s2 = .ok () sPost := by
        by_cases hFL : feeLock > 0
        · simp only [hFL, ↓reduceIte] at h1
          rw [bind_ok_iff] at h1; rcases h1 with ⟨_, s1a, hStL, h1⟩
          rw [bind_ok_iff] at h1; rcases h1 with ⟨_, s2, hSubT, hC⟩
          exact ⟨s2, by simp only [hFL, ↓reduceIte, bind_ok_iff]; exact ⟨(), s1a, hStL, hSubT⟩, hC⟩
        · simp only [hFL, ↓reduceIte] at h1
          exact ⟨s1, by simp only [hFL, ↓reduceIte]; rfl, h1⟩
      rcases hStep2 with ⟨s2, hFL2, h2⟩
      rw [bind_ok_iff] at h2; rcases h2 with ⟨_, s3, hSubC, h2⟩
      rw [bind_ok_iff] at h2; rcases h2 with ⟨_, s4, hSubV, h2⟩
      rw [bind_ok_iff] at h2; rcases h2 with ⟨dec, s4a, hDec, h2⟩
      rw [bind_ok_iff] at h2; rcases h2 with ⟨bump, s4b, hBump, h2⟩
      rw [bind_ok_iff] at h2; rcases h2 with ⟨_, sFee, hCpi, hRest⟩
      refine ⟨sFee, ?_, hRest⟩
      have hTail2 : (do
          Program.subU64At dData DexOff.totalCapital liqFee
          Program.subU64At dData DexOff.vaultBalance liqFee
          let dec  ← loadU8 dData DexOff.decimals
          let bump ← loadU8 dData DexOff.vaultBump
          CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec
            TAG_DEX_VAULT (AccountView.keyPtr dex) bump) s2 = .ok () sFee := by
        rw [bind_ok_iff]; refine ⟨(), s3, hSubC, ?_⟩
        rw [bind_ok_iff]; refine ⟨(), s4, hSubV, ?_⟩
        rw [bind_ok_iff]; refine ⟨dec, s4a, hDec, ?_⟩
        rw [bind_ok_iff]; refine ⟨bump, s4b, hBump, hCpi⟩
      by_cases hFF : (if liqFee < freeCap then liqFee else freeCap) > 0 <;>
        by_cases hFL : (liqFee - if liqFee < freeCap then liqFee else freeCap) > 0
      · have hFF' : feeFree > 0 := hFF; have hFL' : feeLock > 0 := hFL
        simp only [hFF', ↓reduceIte] at hFF1; simp only [hFL', ↓reduceIte] at hFL2
        simp only [hFF, hFL, ↓reduceIte]
        rw [bind_ok_iff]; refine ⟨(), s1, hFF1, ?_⟩
        rw [bind_ok_iff] at hFL2; rcases hFL2 with ⟨_, s1a, hStL, hSubT⟩
        rw [bind_ok_iff]; refine ⟨(), s1a, hStL, ?_⟩
        rw [bind_ok_iff]; exact ⟨(), s2, hSubT, hTail2⟩
      · have hFF' : feeFree > 0 := hFF; have hFL' : ¬ feeLock > 0 := hFL
        simp only [hFF', ↓reduceIte] at hFF1; simp only [hFL', ↓reduceIte] at hFL2
        simp only [hFF, hFL, ↓reduceIte]
        rw [pure_ok_iff] at hFL2; rcases hFL2 with ⟨_, hEq⟩; subst hEq
        rw [bind_ok_iff]; exact ⟨(), s2, hFF1, hTail2⟩
      · have hFF' : ¬ feeFree > 0 := hFF; have hFL' : feeLock > 0 := hFL
        simp only [hFF', ↓reduceIte] at hFF1; simp only [hFL', ↓reduceIte] at hFL2
        simp only [hFF, hFL, ↓reduceIte]
        rw [pure_ok_iff] at hFF1; rcases hFF1 with ⟨_, hEq⟩; subst hEq
        rw [bind_ok_iff] at hFL2; rcases hFL2 with ⟨_, s1a, hStL, hSubT⟩
        rw [bind_ok_iff]; refine ⟨(), s1a, hStL, ?_⟩
        rw [bind_ok_iff]; exact ⟨(), s2, hSubT, hTail2⟩
      · have hFF' : ¬ feeFree > 0 := hFF; have hFL' : ¬ feeLock > 0 := hFL
        simp only [hFF', ↓reduceIte] at hFF1; simp only [hFL', ↓reduceIte] at hFL2
        simp only [hFF, hFL, ↓reduceIte]
        rw [pure_ok_iff] at hFF1 hFL2; rcases hFF1 with ⟨_, hEq1⟩; rcases hFL2 with ⟨_, hEq2⟩
        subst hEq1; subst hEq2; exact hTail2
    · simp only [hPos, ↓reduceIte] at hAfterRem ⊢
      exact ⟨sPreFee, rfl, hAfterRem⟩
  rcases hSplit1 with ⟨sFee, hFeeBlk, hMode⟩
  refine ⟨sFee, hFeeBlk, fun hm0 => ?_, fun hm1 => ?_⟩
  · subst hm0; unfold rest liqAfterFeeProg at hMode; unfold liqMode0Prog; simpa using hMode
  · subst hm1; unfold rest liqAfterFeeProg at hMode; dsimp only at hMode
    simp only [beq_self_eq_true, ↓reduceIte] at hMode
    rcases bind_require_ok hMode with ⟨hSf0B, h1⟩
    have hSf0 : shortfall = 0 := beq_iff_eq.mp hSf0B
    subst hSf0
    rcases bind_require_ok h1 with ⟨hN9B, _⟩
    have hN9 : 9 ≤ n.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hN9B)
    exact ⟨rfl, hN9, hMode⟩

/-- Helper for `liq_op12_mode1`: proves `sFee.mem x = sPre.mem x` for every `x ≥ accPtr 6` AND
    that `dex`'s pubkey header is unchanged in `sFee`, isolating the `hFeeFrame`/`hSetSpec` rewrites. -/
private theorem liq_op12_fee_agree_ge6_and_k0
    (percProgId : Pubkey)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sClk sSet sPreFee sFee : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (h3 : 3 < metas.length) (h5 : 5 < metas.length) (h6 : 6 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    (hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false)
    (hDKeyEq : readPubkey (serializeTx c metas signers ix percProgId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) = (metas[0]'h0).key)
    (hOrD : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat)
    (hOrM : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat)
    (hOrP : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat)
    (hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)))
    (hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)))
    (hfV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)))
    (hDisjDM : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size)
    (hDisjDF : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    (hDisjMF : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size)
    (slotIdx curSlot liqFee : UInt64) (hSlotLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hAccPreClk : ∀ x : UInt64, ¬ (x.toNat < STACK_MEM_HI.toNat) → sClk.mem x = (serializeTx c metas signers ix percProgId).mem x)
    (hSpClk : StackRoom sClk 56)
    (hSet : Program.settleAndRefreshLeg (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx curSlot false true sClk = .ok 0 sSet)
    (hAccSetPre : ∀ x : UInt64, ¬ (x.toNat < STACK_MEM_HI.toNat) → sPreFee.mem x = sSet.mem x)
    (hFeeFrame : LiqFeeFrame (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) slotIdx liqFee sPreFee sFee) :
    (∀ x : UInt64, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat ≤ x.toNat →
      sFee.mem x = (serializeTx c metas signers ix percProgId).mem x) ∧
    readPubkey sFee (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) = (metas[0]'h0).key := by
  let sPre := serializeTx c metas signers ix percProgId
  have hv := hB.valid_input percProgId
  have hInfo0 := serializeTx_slot_info c metas signers ix percProgId hB h0 hnd0
  have hInfo1 := serializeTx_slot_info c metas signers ix percProgId hB h1 hnd1
  have hInfo2 := serializeTx_slot_info c metas signers ix percProgId hB h2 hnd2
  have hInfo3 := serializeTx_slot_info c metas signers ix percProgId hB h3 hnd3
  have hInfo5 := serializeTx_slot_info c metas signers ix percProgId hB h5 hnd5
  have hInfo6 := serializeTx_slot_info c metas signers ix percProgId hB h6 hnd6
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have hSetSpec := kernel_settleAndRefreshLeg_spec (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
    slotIdx curSlot 0 false true sClk sSet hdV hmV hfV hSlotLt hDisjDM hDisjDF hDisjMF hSpClk hSet
  constructor
  · intro x hx6
    have hGeLo : STACK_MEM_HI.toNat ≤ x.toNat := by have := hInfo6.1; have := stack_le_accLo; omega
    have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := by have := stack_le_accLo; omega
    have hSlotLt6 : ∀ (j : Nat) (hj : j < 6) (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; omega)).isDup = false),
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'(by omega)).key).data.size + ABI.maxPermittedDataIncrease.toNat ≤
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat := by
      intro j hj hndj
      have hD := serializeTx_nonDup_disj_slots c metas signers ix percProgId hB (by omega : j < metas.length) h6 (by omega) hndj hnd6
      have hpj := hv.accPtr_toNat (Nat.le_of_lt (show j < (txAccSpecs c metas signers).length by rw [txAccSpecs_length]; omega))
      have hp6 := hv.accPtr_toNat (Nat.le_of_lt (show 6 < (txAccSpecs c metas signers).length by rw [txAccSpecs_length]; omega))
      have hLe := accOffsetNat_mono (accs := (txAccSpecs c metas signers)) (Nat.le_of_lt hj) (by rw [txAccSpecs_length]; omega)
      omega
    have hB0 := hSlotLt6 0 (by decide) hnd0; rw [hOrD] at hB0
    have hB1 := hSlotLt6 1 (by decide) hnd1; rw [hOrM] at hB1
    have hB2 := hSlotLt6 2 (by decide) hnd2; rw [hOrP] at hB2
    have hB3 := hSlotLt6 3 (by decide) hnd3
    have hB5 := hSlotLt6 5 (by decide) hnd5
    have hNotInB : ∀ (p sz : UInt64), p.toNat + 88 + sz.toNat + ABI.maxPermittedDataIncrease.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat →
        p.toNat + 88 < 2 ^ 64 → ¬ inSpan (AccountView.dataPtr p) sz x := fun p sz hBnd hNW h => by
      have hDP := dataPtr_toNat_of_lt (a := p) hNW; unfold inSpan at h; rw [hDP] at h; omega
    have hNotD := hNotInB _ DexOff.size hB0 (by have := hInfo0.2.1; omega)
    have hNotM := hNotInB _ MktOff.size hB1 (by have := hInfo1.2.1; omega)
    have hNotP := hNotInB _ PflOff.size hB2 (by have := hInfo2.2.1; omega)
    have hNotV := not_inSpan_spl_writes_of_disj_slot (p := x) (szP := 0) (Or.inr (by omega)) hInfo5.2.1 ⟨Nat.le_refl _, by have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega⟩
    have hNotL := not_inSpan_spl_writes_of_disj_slot (p := x) (szP := 0) (Or.inr (by omega)) hInfo3.2.1 ⟨Nat.le_refl _, by have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega⟩
    rw [hFeeFrame x hGeLo
          (fun h => hNotD (hdV.inSpan_sub (by decide) h))
          (fun h => hNotD (hdV.inSpan_sub (by decide) h))
          (fun h => hNotP (hfV.inSpan_sub (by decide) h))
          (fun h => hNotP (hfV.inSpan_sub (by decide) h))
          (fun h => hNotP (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h)))
          (fun _ => ⟨hNotV.1, hNotL.2.1, hNotV.2.2, hNotL.2.2⟩),
        hAccSetPre x hxSt,
        hSetSpec.1 x (fun h => h.elim hxSt fun hS => by
          rcases settleRefreshFootprint_sub hdV hmV hfV hSlotLt hS with h | h | h
          · exact hNotD h
          · exact hNotM h
          · exact hNotP h),
        hAccPreClk x hxSt]
  · have hK0 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hInfo0.2.1; omega)
    have hDP0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hInfo0.2.1; omega)
    have hDisj01 := serializeTx_nonDup_disj_slots c metas signers ix percProgId hB h0 h1 (by decide) hnd0 hnd1
    have hDisj02 := serializeTx_nonDup_disj_slots c metas signers ix percProgId hB h0 h2 (by decide) hnd0 hnd2
    have hDisj03 := serializeTx_nonDup_disj_slots c metas signers ix percProgId hB h0 h3 (by decide) hnd0 hnd3
    have hDisj05 := serializeTx_nonDup_disj_slots c metas signers ix percProgId hB h0 h5 (by decide) hnd0 hnd5
    rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [hK0]; have := hInfo0.2.1; omega) fun x hx => by
      have hxLo : STACK_MEM_HI.toNat ≤ x.toNat := by unfold inSpanNat at hx; rw [hK0] at hx; have := hInfo0.1; have := stack_le_accLo; omega
      have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := by have := stack_le_accLo; omega
      have hIn0 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat ≤ x.toNat ∧
          x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 + (c.acctOrEmpty (metas[0]'h0).key).data.size + ABI.maxPermittedDataIncrease.toNat := by
        unfold inSpanNat at hx; rw [hK0] at hx; omega
      have hNotM0 := not_inSpan_data_of_disj_slot (szQ := MktOff.size) (by rw [hOrM] at hDisj01; exact hDisj01) (by rw [← hOrM]; exact hInfo1.2.1) hIn0
      have hNotP0 := not_inSpan_data_of_disj_slot (szQ := PflOff.size) (by rw [hOrP] at hDisj02; exact hDisj02) (by rw [← hOrP]; exact hInfo2.2.1) hIn0
      have hNotV0 := not_inSpan_spl_writes_of_disj_slot hDisj05 hInfo5.2.1 hIn0
      have hNotL0 := not_inSpan_spl_writes_of_disj_slot hDisj03 hInfo3.2.1 hIn0
      have hNotD0 : ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size x := fun h => by
        unfold inSpan at h; unfold inSpanNat at hx; rw [hK0] at hx; rw [hDP0] at h; omega
      rw [hFeeFrame x hxLo
            (fun h => hNotD0 (hdV.inSpan_sub (by decide) h))
            (fun h => hNotD0 (hdV.inSpan_sub (by decide) h))
            (fun h => hNotP0 (hfV.inSpan_sub (by decide) h))
            (fun h => hNotP0 (hfV.inSpan_sub (by decide) h))
            (fun h => hNotP0 (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h)))
            (fun _ => ⟨hNotV0.1, hNotL0.2.1, hNotV0.2.2, hNotL0.2.2⟩),
          hAccSetPre x hxSt,
          hSetSpec.1 x (fun h => h.elim hxSt fun hS => by
            rcases settleRefreshFootprint_sub hdV hmV hfV hSlotLt hS with h | h | h
            · exact hNotD0 h
            · exact hNotM0 h
            · exact hNotP0 h),
          hAccPreClk x hxSt]]
    exact hDKeyEq

/-- Helper for `liq_op12_mode1`: lifts the slot-7 (`liqPfl`) and slot-8 (`liqOwner`) checks from
    `sFee` back to `sPre = serializeTx ...` using `hFeeAgreeGe6`, keeping `liq_op12_mode1` well
    within 200k heartbeats. -/
private theorem liq_op12_lift_slot78
    (percProgId : Pubkey)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sFee : SvmState) (hB : AgaveTxBounds c metas signers ix)
    (h0 : 0 < metas.length) (h6 : 6 < metas.length) (h7 : 7 < metas.length) (h8 : 8 < metas.length)
    (hProgIdEq : readPubkey (serializeTx c metas signers ix percProgId) (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) = percProgId)
    (hFeeAgreeGe6 : ∀ x : UInt64, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat ≤ x.toNat →
      sFee.mem x = (serializeTx c metas signers ix percProgId).mem x)
    (hK0F : readPubkey sFee (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) = (metas[0]'h0).key)
    (hP6Le7 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7).toNat)
    (hP6Le8 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 8).toNat)
    (hM7 : sFee.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) = 0xFF)
    (hM8 : sFee.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 8) = 0xFF)
    (hSig8 : Program.requireSigner (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 8) sFee = .ok () sFee)
    (hWr7 : Program.requireWritable (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) sFee = .ok () sFee)
    (hChk7 : Program.checkOwnedMagic (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) PflOff.size MAGIC_PORTFOLIO sFee = .ok () sFee)
    (hLDexRaw : Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) + PflOff.dex) PErr.dexMismatch sFee = .ok () sFee)
    (hLOwnKeyRaw : Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 8))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) + PflOff.owner) PErr.ownerMismatch sFee = .ok () sFee) :
    ((txAccSpecs c metas signers)[7]'(by rw [txAccSpecs_length]; exact h7)).isDup = false ∧
    (metas[8]'h8).key ∈ signers ∧
    metaIsWritable metas (metas[7]'h7).key = true ∧
    ∃ lAcct1 : ChainAcct,
      c.accts (metas[7]'h7).key = some lAcct1 ∧
      isLivePflAcct percProgId lAcct1 ∧
      (c.acctOrEmpty (metas[7]'h7).key).data.size = PflOff.size.toNat ∧
      PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) ∧
      acctPflDex lAcct1 = (metas[0]'h0).key ∧
      acctPflOwner lAcct1 = (metas[8]'h8).key := by
  let sPre := serializeTx c metas signers ix percProgId
  have hv := hB.valid_input percProgId
  have hM7Pre : sPre.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) = 0xFF := by unfold SvmState.readU8 at hM7 ⊢; rw [← hFeeAgreeGe6 _ hP6Le7]; exact hM7
  have hM8Pre : sPre.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 8) = 0xFF := by unfold SvmState.readU8 at hM8 ⊢; rw [← hFeeAgreeGe6 _ hP6Le8]; exact hM8
  have hnd7 : ((txAccSpecs c metas signers)[7]'(by rw [txAccSpecs_length]; exact h7)).isDup = false := nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h7) hM7Pre
  have hnd8 : ((txAccSpecs c metas signers)[8]'(by rw [txAccSpecs_length]; exact h8)).isDup = false := nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h8) hM8Pre
  have hInfo7 := serializeTx_slot_info c metas signers ix percProgId hB h7 hnd7
  have hInfo8 := serializeTx_slot_info c metas signers ix percProgId hB h8 hnd8
  have hOwnLiqSig : (metas[8]'h8).key ∈ signers := by
    unfold Program.requireSigner AccountView.isSigner rawLoadU8 at hSig8
    rw [bind_ok_iff] at hSig8; rcases hSig8 with ⟨v, _, h1', h2'⟩; cases h1'
    unfold SolanaM.require at h2'; split at h2'
    · next hnz =>
      have h1Off : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 8 + ABI.accIsSignerOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 8).toNat + 1 :=
        u64_add_toNat_noWrap (by have := hInfo8.2.1; have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)
      have hEq := hFeeAgreeGe6 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 8 + ABI.accIsSignerOffset) (by rw [h1Off]; omega)
      apply hInfo8.2.2.2.2.2.2.2.1.mp; rw [← hEq]; exact bne_iff_ne.mp hnz
    · cases h2'
  have hLWrit : metaIsWritable metas (metas[7]'h7).key = true := by
    unfold Program.requireWritable AccountView.isWritable rawLoadU8 at hWr7
    rw [bind_ok_iff] at hWr7; rcases hWr7 with ⟨v, _, h1', h2'⟩; cases h1'
    unfold SolanaM.require at h2'; split at h2'
    · next hnz =>
      have h2Off : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 + ABI.accIsWritableOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7).toNat + 2 :=
        u64_add_toNat_noWrap (by have := hInfo7.2.1; have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)
      have hEq := hFeeAgreeGe6 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 + ABI.accIsWritableOffset) (by rw [h2Off]; omega)
      apply hInfo7.2.2.2.2.2.2.2.2.1.mp; rw [← hEq]; exact bne_iff_ne.mp hnz
    · cases h2'
  have hAfter : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) :=
    hv.accPtr_toNat (k := (txAccSpecs c metas signers).length) (Nat.le_refl _)
  have hPidGe6 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat ≤ (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size).toNat := by
    have hp6 := hv.accPtr_toNat (k := 6) (by rw [txAccSpecs_length]; omega)
    have hTot := accOffsetNat_add_stride_le_total (accs := (txAccSpecs c metas signers)) (k := 6) (by rw [txAccSpecs_length]; omega)
    have hNo := hB.2.2
    have hIxLt : ix.size < 2 ^ 64 := by omega
    rw [u64_add_toNat_noWrap (by rw [u64_add_toNat_noWrap (by rw [hAfter]; have : (8 : UInt64).toNat = 8 := rfl; omega), hAfter, UInt64.toNat_ofNat_of_lt' hIxLt]; have : (8 : UInt64).toNat = 8 := rfl; omega),
        u64_add_toNat_noWrap (by rw [hAfter]; have : (8 : UInt64).toNat = 8 := rfl; omega), hAfter]
    omega
  rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ sFee sFee).mp hChk7 with ⟨hLOwnRawF, hLLenRawF, hLMagRawF, _⟩
  have hLOwnRaw : readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) = percProgId := by
    have hO7 := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) (by have := hInfo7.2.1; omega)
    have hPidEqF : readPubkey sFee (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) = percProgId := by
      have hPidNW : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size).toNat + 32 ≤ 2 ^ 64 := by
        have hNo := hB.2.2; have hIxLt : ix.size < 2 ^ 64 := by omega
        rw [u64_add_toNat_noWrap (by rw [u64_add_toNat_noWrap (by rw [hAfter]; have : (8 : UInt64).toNat = 8 := rfl; omega), hAfter, UInt64.toNat_ofNat_of_lt' hIxLt]; have : (8 : UInt64).toNat = 8 := rfl; omega),
            u64_add_toNat_noWrap (by rw [hAfter]; have : (8 : UInt64).toNat = 8 := rfl; omega), hAfter, UInt64.toNat_ofNat_of_lt' hIxLt]
        have : (8 : UInt64).toNat = 8 := rfl; omega
      rw [readPubkey_eq_of_mem_agree (s2 := sPre) hPidNW fun x hx => hFeeAgreeGe6 x (by unfold inSpanNat at hx; omega)]
      exact hProgIdEq
    rw [hPidEqF] at hLOwnRawF
    rw [← hLOwnRawF]; symm
    exact readPubkey_eq_of_mem_agree (by rw [hO7]; have := hInfo7.2.1; omega) fun x hx =>
      hFeeAgreeGe6 x (by unfold inSpanNat at hx; rw [hO7] at hx; omega)
  have hLLenRaw : sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 + ABI.accDataLenOffset) = PflOff.size := by
    have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7).toNat + 80 :=
      u64_add_toNat_noWrap (by have := hInfo7.2.1; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    rw [← hLLenRawF]; symm
    exact readU64_eq_of_mem_agree (by rw [h80]; have := hInfo7.2.1; omega) fun x hx =>
      hFeeAgreeGe6 x (by unfold inSpanNat at hx; rw [h80] at hx; omega)
  have hDP7 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) (by have := hInfo7.2.1; omega)
  have hLMagRaw : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) + 0) = MAGIC_PORTFOLIO := by
    rw [u64_add_0] at hLMagRawF ⊢
    rw [← hLMagRawF]; symm
    exact readU32_eq_of_mem_agree (by rw [hDP7]; have := hInfo7.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega) fun x hx =>
      hFeeAgreeGe6 x (by unfold inSpanNat at hx; rw [hDP7] at hx; omega)
  have hChk7Pre : Program.checkOwnedMagic (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) PflOff.size MAGIC_PORTFOLIO sPre = .ok () sPre :=
    (prog_checkOwnedMagic_ok_iff _ _ _ _ sPre sPre).mpr ⟨by rw [hProgIdEq]; exact hLOwnRaw, hLLenRaw, hLMagRaw, rfl⟩
  obtain ⟨lAcct1, hL1, hLOwn1, hLSz1, hLMag1, (hlV : PflPtrValid _), _, _, _⟩ :=
    requireOwnedMagicAcct_ok rfl hB h7 hnd7 (by decide) hChk7Pre
  have hLiveL1 : isLivePflAcct percProgId lAcct1 := ⟨hLOwn1, hLSz1, hLMag1⟩
  have hOrL : (c.acctOrEmpty (metas[7]'h7).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hL1]; exact hLSz1
  have hLDexEq1 : acctPflDex lAcct1 = (metas[0]'h0).key := by
    have hEq := ((prog_requireKeyEq_ok_iff _ _ _ sFee sFee).mp hLDexRaw).1
    have hLDexNW := (hlV.off_noWrap (off := PflOff.dex) (w := 32) (by decide) (by decide))
    have hLDexF : readPubkey sFee (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) + PflOff.dex) =
        readPubkey sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) + PflOff.dex) :=
      readPubkey_eq_of_mem_agree hLDexNW.2.1 fun x hx =>
        hFeeAgreeGe6 x (by unfold inSpanNat at hx; rw [hLDexNW.1, hDP7] at hx; omega)
    have hR := serializeTx_slot_readPubkey c metas signers ix percProgId hB h7 hnd7 (off := PflOff.dex.toNat) (by rw [hOrL]; decide)
    have hOfD : UInt64.ofNat PflOff.dex.toNat = PflOff.dex := rfl
    unfold Chain.acctOrEmpty at hR; rw [hL1, hOfD] at hR; unfold acctPflDex
    exact hR.symm.trans (hLDexF.symm.trans (hEq.symm.trans hK0F))
  have hLOwnEq1 : acctPflOwner lAcct1 = (metas[8]'h8).key := by
    have hEq := ((prog_requireKeyEq_ok_iff _ _ _ sFee sFee).mp hLOwnKeyRaw).1
    have hK8 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 8) (by have := hInfo8.2.1; omega)
    have hK8F : readPubkey sFee (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 8)) = (metas[8]'h8).key := by
      rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [hK8]; have := hInfo8.2.1; omega) fun x hx =>
            hFeeAgreeGe6 x (by unfold inSpanNat at hx; rw [hK8] at hx; omega)]
      exact hInfo8.2.2.2.1
    have hLOwnNW := (hlV.off_noWrap (off := PflOff.owner) (w := 32) (by decide) (by decide))
    have hLOwnF : readPubkey sFee (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) + PflOff.owner) =
        readPubkey sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) + PflOff.owner) :=
      readPubkey_eq_of_mem_agree hLOwnNW.2.1 fun x hx =>
        hFeeAgreeGe6 x (by unfold inSpanNat at hx; rw [hLOwnNW.1, hDP7] at hx; omega)
    have hR := serializeTx_slot_readPubkey c metas signers ix percProgId hB h7 hnd7 (off := PflOff.owner.toNat) (by rw [hOrL]; decide)
    have hOfO : UInt64.ofNat PflOff.owner.toNat = PflOff.owner := rfl
    unfold Chain.acctOrEmpty at hR; rw [hL1, hOfO] at hR; unfold acctPflOwner
    exact hR.symm.trans (hLOwnF.symm.trans (hEq.symm.trans hK8F))
  exact ⟨hnd7, hOwnLiqSig, hLWrit, lAcct1, hL1, hLiveL1, hOrL, hlV, hLDexEq1, hLOwnEq1⟩

/-- Op 12 Mode 1 (`Solvent Takeover`) branch extracted from `op12_liquidate_summary` to stay well
    within default 200k Lean heartbeats. -/
private theorem liq_op12_mode1
    {df : DeploymentFacts} {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sClk sSet sPreFee sFee sPost : SvmState}
    {dAcct1 mAcct1 pAcct1 : ChainAcct} {slotIdx curSlot liqFee : UInt64}
    (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length)
    (h3 : 3 < metas.length) (h5 : 5 < metas.length)
    (hCtx : LiqCommitHyps df vaultBump c metas signers ix sClk sSet sPreFee sFee sPost
      dAcct1 mAcct1 pAcct1 slotIdx curSlot liqFee 0 h0 h1 h2 h3 h5)
    (h6 : 6 < metas.length)
    (hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false)
    (hDKeyEq : readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) = (metas[0]'h0).key)
    (hProgIdEq : readPubkey (serializeTx c metas signers ix df.percProgId) (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) = df.percProgId)
    (hOrD : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat)
    (hOrM : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat)
    (hOrP : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat)
    (hMDexEq1 : acctMktDex mAcct1 = (metas[0]'h0).key)
    (rawClose remRaw freshCtx : UInt64) (liqObj : CompiledLiqTriggerAndFee)
    (hRawClosePos : 0 < rawClose.toNat) (hLiqVal : liqObj.valid)
    (hSpClkBig : StackRoom sClk 3900) (hSpFee : StackRoom sFee 3052)
    (hN9 : 9 ≤ (UInt64.ofNat (txAccSpecs c metas signers).length).toNat)
    (hMode1 : liqMode1Prog (UInt64.ofNat (txAccSpecs c metas signers).length)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) curSlot slotIdx
      (sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId))
      rawClose remRaw liqFee freshCtx
      (sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.side))
      sFee = .ok () sPost) :
    StepSummaryPost df c (commitTx c metas signers sPost) signers := by
  have ⟨_, hB, hnd0, hnd1, hnd2, hnd3, hnd5, _, _, _, _, _, _, _, _, _, _, _,
    hdV, hmV, hfV, hDisjDM, hDisjDF, hDisjMF, hSlotLt, _, _, hAccPreClk, _, hSet, hAccSetPre,
    _, _, _, hFeeFrame, _, _⟩ := hCtx
  have hSpClk := hSpClkBig
  let sPre := serializeTx c metas signers ix df.percProgId
  have hv := hB.valid_input df.percProgId
  have hSpecsLt64 : (txAccSpecs c metas signers).length < 2 ^ 64 := by have := hB.1; rw [txAccSpecs_length]; omega
  have hInfo6 := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
  have hLen9 : 9 ≤ metas.length := by
    rw [UInt64.toNat_ofNat_of_lt' hSpecsLt64, txAccSpecs_length] at hN9; exact hN9
  have h7 : 7 < metas.length := by omega
  have h8 : 8 < metas.length := by omega
  obtain ⟨hFeeAgreeGe6, hK0F⟩ := liq_op12_fee_agree_ge6_and_k0 df.percProgId c metas signers ix sClk sSet sPreFee sFee
    hB h0 h1 h2 h3 h5 h6 hnd0 hnd1 hnd2 hnd3 hnd5 hnd6 hDKeyEq hOrD hOrM hOrP hdV hmV hfV hDisjDM hDisjDF hDisjMF
    slotIdx curSlot liqFee hSlotLt hAccPreClk (hSpClk.mono (by omega)) hSet hAccSetPre hFeeFrame
  have hP6Le7 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7).toNat := by
    have hp6 := hv.accPtr_toNat (k := 6) (by rw [txAccSpecs_length]; omega)
    have hp7 := hv.accPtr_toNat (k := 7) (by rw [txAccSpecs_length]; omega)
    have hLe := accOffsetNat_mono (accs := (txAccSpecs c metas signers)) (i := 6) (j := 7) (by decide) (by rw [txAccSpecs_length]; omega)
    omega
  have hP6Le8 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 8).toNat := by
    have hp6 := hv.accPtr_toNat (k := 6) (by rw [txAccSpecs_length]; omega)
    have hp8 := hv.accPtr_toNat (k := 8) (by rw [txAccSpecs_length]; omega)
    have hLe := accOffsetNat_mono (accs := (txAccSpecs c metas signers)) (i := 6) (j := 8) (by decide) (by rw [txAccSpecs_length]; omega)
    omega
  have hNext7 : AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) sFee = .ok (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) sFee := by
    have hN := (nextCursor_ok_iff _ _ _ _).mp (hv.nextCursor_at (k := 6) (by rw [txAccSpecs_length]; omega))
    rw [nextCursor_ok_iff]; refine ⟨rfl, ?_⟩
    have hM : sFee.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) = sPre.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) := hFeeAgreeGe6 _ (Nat.le_refl _)
    have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6).toNat + 80 :=
      u64_add_toNat_noWrap (by have := hInfo6.2.1; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    have hDL : sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 + ABI.accDataLenOffset) = sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_agree (by rw [h80]; have := hInfo6.2.1; omega) fun x hx =>
        hFeeAgreeGe6 x (by unfold inSpanNat at hx; rw [h80] at hx; omega)
    rw [hM, hDL]; exact hN.2
  have hNext8 : AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) sFee = .ok (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 8) sFee := by
    have hN := (nextCursor_ok_iff _ _ _ _).mp (hv.nextCursor_at (k := 7) (by rw [txAccSpecs_length]; omega))
    rw [nextCursor_ok_iff]; refine ⟨rfl, ?_⟩
    have hM : sFee.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) = sPre.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) := hFeeAgreeGe6 _ hP6Le7
    rw [hM]
    by_cases hDup7 : sPre.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) = ABI.nonDupMarker
    · have hnd7' : ((txAccSpecs c metas signers)[7]'(by rw [txAccSpecs_length]; exact h7)).isDup = false :=
        nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h7) hDup7
      have hI7 := serializeTx_slot_info c metas signers ix df.percProgId hB h7 hnd7'
      have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7).toNat + 80 :=
        u64_add_toNat_noWrap (by have := hI7.2.1; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      have hDL : sFee.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 + ABI.accDataLenOffset) = sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 + ABI.accDataLenOffset) :=
        readU64_eq_of_mem_agree (by rw [h80]; have := hI7.2.1; omega) fun x hx =>
          hFeeAgreeGe6 x (by unfold inSpanNat at hx; rw [h80] at hx; omega)
      rw [hDL]; exact hN.2
    · have hBne := beq_false_of_ne hDup7; dsimp only [sPre] at hBne ⊢; have hN2 := hN.2; simp only [hBne, Bool.false_eq_true, ↓reduceIte] at hN2 ⊢; exact hN2
  have hlV_of_m7 : sFee.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) = 0xFF →
      PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) := fun hM7 => by
    have hM7Pre : sPre.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) = 0xFF := by unfold SvmState.readU8 at hM7 ⊢; rw [← hFeeAgreeGe6 _ hP6Le7]; exact hM7
    have hnd7' : ((txAccSpecs c metas signers)[7]'(by rw [txAccSpecs_length]; exact h7)).isDup = false :=
      nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h7) hM7Pre
    have hI7 := serializeTx_slot_info c metas signers ix df.percProgId hB h7 hnd7'
    have hDP7 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) (by have := hI7.2.1; omega)
    exact ⟨by rw [hDP7]; have := stack_le_accLo; have := hI7.1; omega,
      by rw [hDP7]; have := hI7.2.1; have : PflOff.size.toNat = 976 := rfl; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega⟩
  obtain ⟨liqSlot, sPreSet2, hLSlotLt, hSpPS2, hOiPos, hM7, hM8, hSig8, hWr7, hChk7, hLDexRaw, hLOwnRaw, hMAlloc, ⟨hActP2, hMidP2Raw, hReuse⟩, hCore⟩ :=
    liq_mode1_peel (UInt64.ofNat (txAccSpecs c metas signers).length) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 8)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) curSlot slotIdx
      (sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId))
      rawClose remRaw liqFee freshCtx
      (sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.side))
      sFee sPost hlV_of_m7 hNext7 hNext8 hMode1
  -- Lift slot 7 & slot 8 checks from `sFee` to `sPre` via `liq_op12_lift_slot78`
  obtain ⟨hnd7, hOwnLiqSig, hLWrit, lAcct1, hL1, hLiveL1, hOrL, hlV, hLDexEq1, hLOwnEq1⟩ :=
    liq_op12_lift_slot78 df.percProgId c metas signers ix sFee hB h0 h6 h7 h8
      hProgIdEq hFeeAgreeGe6 hK0F hP6Le7 hP6Le8 hM7 hM8 hSig8 hWr7 hChk7 hLDexRaw hLOwnRaw
  have hDisjDL : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) PflOff.size :=
    slots_data_disjoint (progId := df.percProgId) hB h0 h7 (by decide) hnd0 hnd7 (by rw [hOrD]) (by rw [hOrL])
  have hDisjML : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) PflOff.size :=
    slots_data_disjoint (progId := df.percProgId) hB h1 h7 (by decide) hnd1 hnd7 (by rw [hOrM]) (by rw [hOrL])
  have hDisjFL : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) PflOff.size :=
    slots_data_disjoint (progId := df.percProgId) hB h2 h7 (by decide) hnd2 hnd7 (by rw [hOrP]) (by rw [hOrL])
  have hMidFeeEqClk : sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId) =
      sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId) := by
    have hSet1Spec := kernel_settleAndRefreshLeg_spec (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
      slotIdx curSlot 0 false true sClk sSet hdV hmV hfV hSlotLt hDisjDM hDisjDF hDisjMF (hSpClk.mono (by omega)) hSet
    have hInfo1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
    have hInfo3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
    have hInfo5 := serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5
    have hDisj13 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 h3 (by decide) hnd1 hnd3
    have hDisj15 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 h5 (by decide) hnd1 hnd5
    have hLpV := legPtrAt_spanValid hfV hSlotLt
    have hFeeSetMid : sFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId) =
        sSet.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId) :=
      readU64_eq_of_memEqRange (hmV.off_noWrap (off := MktOff.marketId) (w := 8) (by decide) (by decide)).2.1 fun x hx => by
        have hxM := hmV.inSpan_sub (by decide) hx
        have hxLo : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans hmV.1 hxM.1
        have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := by omega
        rw [hFeeFrame x hxLo
              (fun h => not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjDM) (hdV.inSpan_sub (by decide) h) hxM)
              (fun h => not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjDM) (hdV.inSpan_sub (by decide) h) hxM)
              (fun h => not_inSpan_of_spansDisjoint hDisjMF (hfV.inSpan_sub (by decide) h) hxM)
              (fun h => not_inSpan_of_spansDisjoint hDisjMF (hfV.inSpan_sub (by decide) h) hxM)
              (fun h => not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h)) hxM)
              (fun _ => not_inSpan_spl_pair_of_inSpan_data (by rw [hOrM] at hDisj15; exact hDisj15) (by rw [hOrM] at hDisj13; exact hDisj13) (by rw [← hOrM]; exact hInfo1.2.1) hInfo5.2.1 hInfo3.2.1 hxM),
            hAccSetPre x hxSt]
    rw [hFeeSetMid]
    exact hmV.memEqOutside_readU64 (by decide) hSet1Spec.1 fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h | h | h | h
      · exact spanValid_disj_other_acct hmV hdV (by decide) (by decide) (spansDisjoint_symm hDisjDM) hx h
      · exact spanValid_field_disj hmV (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hmV (by decide) (by decide) (by decide) hx h
      · exact spanValid_disj_other_acct hmV hdV (by decide) (by decide) (spansDisjoint_symm hDisjDM) hx h
      · exact spanValid_disj_other_acct hmV hdV (by decide) (by decide) (spansDisjoint_symm hDisjDM) hx h
      · exact spanValid_field_disj hmV (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hmV (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hmV (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hmV (by decide) (by decide) (by decide) hx h
      · exact not_inSpan_of_spansDisjoint hDisjMF ((syncLegFootprint_sub_pflMut hfV hSlotLt h).subset_pfl hfV) (hmV.inSpan_sub (by decide) hx)
  have hFeeAgreeL : ∀ x : UInt64, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) PflOff.size x →
      sFee.mem x = sPre.mem x := fun x hx => by
    have hI7 := serializeTx_slot_info c metas signers ix df.percProgId hB h7 hnd7
    have hDP7 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) (by have := hI7.2.1; omega)
    exact hFeeAgreeGe6 x (by unfold inSpan at hx; rw [hDP7] at hx; omega)
  have hSpPre2 : StackRoom sPreSet2 400 := by unfold StackRoom at hSpFee ⊢; rw [hSpPS2]; exact ⟨by have := hSpFee.1; omega, hSpFee.2⟩
  obtain ⟨sSet2, hSet2, hMode1Out, hMode1Dex, hMode1Cap, hPostSet2M, hPreSet2FeeM, hPreSet2FeeMax, hPreSet2FeeDef, hPostSet2Def, hLiqCap⟩ :=
    liq_mode1_core_tail (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7))
      curSlot slotIdx liqSlot (sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId))
      rawClose remRaw liqFee freshCtx
      (sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.side))
      (sPreSet2.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)) liqSlot + LegOff.side))
      sFee sPreSet2 sPost hdV hmV hfV hlV hSlotLt hLSlotLt
      hDisjDM hDisjDF hDisjDL hDisjMF hDisjML hDisjFL hSpPre2 hMAlloc hActP2 (hMidP2Raw.trans hMidFeeEqClk.symm) hReuse hCore
  exact op12_commit_mode1 tcb h0 h1 h2 h3 h5 hCtx
    ⟨h7, hnd7, hLWrit, lAcct1, hL1, hLiveL1, hlV, hDisjDL, hDisjML, hDisjFL⟩
    (metas[8]'h8).key sPreSet2 sSet2 hMDexEq1 hLDexEq1 hLOwnEq1 hOwnLiqSig
    liqSlot rawClose (sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.side))
    liqObj hLSlotLt hRawClosePos hLiqVal hOiPos (hSpPre2.mono (by omega)) hSet2 hMode1Out hMode1Dex hMode1Cap
    hPostSet2M hPreSet2FeeM hPreSet2FeeMax hPreSet2FeeDef hPostSet2Def hFeeAgreeL hLiqCap


/-- **Op 12 (`Liquidate` — S1(a) centerpiece!)**: Unified `ChainStepSummary` on compiled
    `Program.handleLiquidate` + `commitTx`, covering BOTH Mode 0 (S1(a) Pure ADL with
    `0 < shortfall` enforced, `ChainMktNoBankruptcyNoAdl` + `ChainMktAdlProRataInv` preserved,
    P1/P4 shortfall coupling) and Mode 1 (Solvent Takeover with `shortfall = 0`, `liqOwner ∈ signers`,
    and `.signedTrade` for the liquidator), plus PDA-signed SPL fee transfer conservation! -/
theorem op12_liquidate_summary
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers,
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 →
        ∃ r ∈ sum.settleRecords, r.mktKey = m ∧ 0 < r.shortfall) ∧
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hv := hB.valid_input df.percProgId
  have hSpPre : StackRoom sPre 4096 := ⟨by change (4096 : Nat) ≤ STACK_MEM_HI.toNat; decide, Nat.le_refl _⟩
  obtain ⟨n, dex, mkt, pfl, liqTok, mint, vaultPda, tokProg, ixSlice, progId, curSlot, slotIdx, mode, reqQty, sClk,
    hParse, hN7, hNxt1, hNxt2, hNxt3, hNxt4, hNxt5, hNxt6,
    hM0, hM1, hM2, hM3, hM4, hM5, hM6, hMode01,
    hWr0, hWr1, hWr2, hChk0, hChk1, hChk2, hMDexRaw, hPDexRaw, hTokKey, _, hVaultKey, hLiqNeVault, hStActPre,
    hAccPreClk, hStPreClk, hCpiClk, hCallerClk, hSlotClk, hSlotLt, hFindLeg, hLegMktKey, hSideNe, hRawPos, hBody⟩ :=
    handleLiquidate_peel_ok ACC_MEM_LO sPre sPost hSpPre hCall
  -- 1. Pin slots `0..6` via `hv.parseIxOnly_valid` + `hv.nextCursor_at`
  rw [hv.parseIxOnly_valid] at hParse; cases hParse
  have hSpecsLt64 : (txAccSpecs c metas signers).length < 2 ^ 64 := by
    have := hB.1; rw [txAccSpecs_length]; omega
  have hLen7 : 7 ≤ metas.length := by
    rw [UInt64.toNat_ofNat_of_lt' hSpecsLt64, txAccSpecs_length] at hN7; exact hN7
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h2 : 2 < metas.length := by omega
  have h3 : 3 < metas.length := by omega
  have h4 : 4 < metas.length := by omega
  have h5 : 5 < metas.length := by omega
  have h6 : 6 < metas.length := by omega
  rw [hv.nextCursor_at (k := 0) (by rw [txAccSpecs_length]; omega)] at hNxt1; cases hNxt1
  rw [hv.nextCursor_at (k := 1) (by rw [txAccSpecs_length]; omega)] at hNxt2; cases hNxt2
  rw [hv.nextCursor_at (k := 2) (by rw [txAccSpecs_length]; omega)] at hNxt3; cases hNxt3
  rw [hv.nextCursor_at (k := 3) (by rw [txAccSpecs_length]; omega)] at hNxt4; cases hNxt4
  rw [hv.nextCursor_at (k := 4) (by rw [txAccSpecs_length]; omega)] at hNxt5; cases hNxt5
  rw [hv.nextCursor_at (k := 5) (by rw [txAccSpecs_length]; omega)] at hNxt6; cases hNxt6
  have hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false := nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h0) hM0
  have hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false := nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h1) hM1
  have hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false := nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h2) hM2
  have hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false := nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h3) hM3
  have hnd4 : ((txAccSpecs c metas signers)[4]'(by rw [txAccSpecs_length]; exact h4)).isDup = false := nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h4) hM4
  have hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false := nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h5) hM5
  have hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false := nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h6) hM6
  have hDWrit := (requireWritable_metaIsWritable_of_serializeTx hB rfl h0 hnd0 hWr0).1
  have hMWrit := (requireWritable_metaIsWritable_of_serializeTx hB rfl h1 hnd1 hWr1).1
  have hPWrit := (requireWritable_metaIsWritable_of_serializeTx hB rfl h2 hnd2 hWr2).1
  have hProgIdEq : readPubkey sPre (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) = df.percProgId :=
    serializeTx_progId_eq c metas signers ix df.percProgId hB
  obtain ⟨dAcct1, hD1, hLiveD1, (hdV : DexPtrValid _), _, _, hDKeyEq⟩ := requireDexAcct_ok rfl hB h0 hnd0 hChk0
  obtain ⟨mAcct1, hM1, hLiveM1, hMDexEq1, (hmV : MktPtrValid _), _, _, hMKeyEq⟩ := requireMktAcct_ok rfl hB h0 h1 hnd0 hnd1 hChk1 hMDexRaw
  obtain ⟨pAcct1, hP1, hLiveP1, _, (hfV : PflPtrValid _), _, _, _⟩ := requirePflAcct_ok rfl hB h0 h2 hnd0 hnd2 hChk2 hPDexRaw
  have hDSz1 : dAcct1.data.size = DexOff.size.toNat := hLiveD1.2.1
  have hMSz1 : mAcct1.data.size = MktOff.size.toNat := hLiveM1.2.1
  have hPSz1 : pAcct1.data.size = PflOff.size.toNat := hLiveP1.2.1
  have hInfo0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hInfo1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hInfo2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hInfo3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hInfo5 := serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5
  have hInfo6 := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
  have hOrD : (c.acctOrEmpty (metas[0]'h0).key).data.size = DexOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hD1]; exact hDSz1
  have hOrM : (c.acctOrEmpty (metas[1]'h1).key).data.size = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hM1]; exact hMSz1
  have hOrP : (c.acctOrEmpty (metas[2]'h2).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hP1]; exact hPSz1
  have h10240 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h253 : (88 + SPL_TOKEN_SIZE).toNat = 253 := by decide
  have hSpS : SPL_TOKEN_SIZE.toNat = 165 := rfl
  have hStAct : acctMktStatus mAcct1 = STATUS_ACTIVE := by
    have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h1 hnd1 (off := MktOff.status.toNat) (by rw [hOrM]; decide)
    unfold Chain.acctOrEmpty at hR; rw [hM1] at hR; unfold acctMktStatus; rw [← hR]; exact hStActPre
  have hDVaultKey : acctDexVaultPda dAcct1 = (metas[5]'h5).key := by
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h0 hnd0 (off := DexOff.vaultPda.toNat) (by rw [hOrD]; decide)
    unfold Chain.acctOrEmpty at hR; rw [hD1, UInt64.ofNat_toNat] at hR; unfold acctDexVaultPda; rw [← hR, ← hVaultKey]; exact hInfo5.2.2.2.1
  -- Slot data disjointness
  have hDisjDM : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size :=
    slots_data_disjoint (progId := df.percProgId) hB h0 h1 (by decide) hnd0 hnd1 (by rw [hOrD]) (by rw [hOrM])
  have hDisjDF : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size :=
    slots_data_disjoint (progId := df.percProgId) hB h0 h2 (by decide) hnd0 hnd2 (by rw [hOrD]) (by rw [hOrP])
  have hDisjMF : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) PflOff.size :=
    slots_data_disjoint (progId := df.percProgId) hB h1 h2 (by decide) hnd1 hnd2 (by rw [hOrM]) (by rw [hOrP])
  have hLpV := legPtrAt_spanValid hfV hSlotLt
  have ⟨hLegAct, hLegMkt⟩ := slot_leg_active_and_market (mKey := (metas[1]'h1).key) hB h2 hnd2 hP1 hPSz1 hfV hSlotLt
    (by
      have hActClk := (findLegLoop_found_active (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) _ 0 hFindLeg hSlotLt).2.1
      unfold SvmState.readU8 at hActClk ⊢
      rw [← hAccPreClk _ (by have := (hLpV.off_noWrap (off := LegOff.active) (w := 1) (by decide) (by decide)).1; have := legPtrAt_toNat hfV hSlotLt; have := hfV.1; omega)]
      exact hActClk)
    (by
      have hK := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hInfo1.2.1; omega)
      have hK1 : readPubkey sClk (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) = (metas[1]'h1).key :=
        (readPubkey_eq_of_mem_agree (by rw [hK]; have := hInfo1.2.1; omega) fun x hx =>
          hAccPreClk x (by unfold inSpanNat at hx; rw [hK] at hx; have := hInfo1.1; have := stack_le_accLo; omega)).trans hMKeyEq
      rw [← readPubkey_eq_of_mem_agree (s1 := sClk) (s2 := sPre) (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).2.1
            fun x hx => hAccPreClk x (by unfold inSpanNat at hx; have := (hLpV.off_noWrap (off := LegOff.market) (w := 32) (by decide) (by decide)).1; have := legPtrAt_toNat hfV hSlotLt; have := hfV.1; omega),
          ← hLegMktKey, hK1])
  -- 2. Peel settle + trigger + fee computation (`liq_settle_trigger_spec`)
  have hSpClk : StackRoom sClk 3900 := hStPreClk.room_after (need := 3900) (hSpPre.mono (by omega))
  obtain ⟨sSet, sPreFee, shortfall, freeCap, legLock, _, _, rawClose, remRaw, liqFee, freshCtx, liqObj,
    hSet, hAccSetPre, hStClkPreFee, hMetaClkPreFee, hFreeEq, hLockEq, hRawClosePos, _, _,
    hFeeLe, hS1a, _, _, _, hLiqValidFn, hAfterRem⟩ :=
    liq_settle_trigger_spec (UInt64.ofNat (txAccSpecs c metas signers).length) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) curSlot slotIdx reqQty mode sClk sPost
      hdV hmV hfV hSlotLt hDisjDM hDisjDF hDisjMF hSpClk hMode01 hSideNe hRawPos hBody
  -- 3. Split fee block & mode branches (`liq_split_fee_and_mode`) + apply `liq_fee_block_spec`
  obtain ⟨sFee, hFeeBlk, hMode0Fn, hMode1Fn⟩ :=
    liq_split_fee_and_mode (UInt64.ofNat (txAccSpecs c metas signers).length) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) curSlot slotIdx
      (sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId))
      rawClose remRaw freeCap legLock liqFee shortfall freshCtx mode
      (sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.side))
      sPreFee sPost hAfterRem
  -- Pre-fee facts needed by `liq_fee_block_spec`
  have hDP0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hInfo0.2.1; omega)
  have hDP1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hInfo1.2.1; omega)
  have hDP2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hInfo2.2.1; omega)
  have hDisjSlotToData : ∀ (i j : Nat) (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
      (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
      (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) (szI wJ : UInt64),
      (c.acctOrEmpty (metas[i]'hi).key).data.size = szI.toNat → wJ.toNat ≤ 88 + ABI.maxPermittedDataIncrease.toNat →
      spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) szI (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) wJ := by
    intro i j hi hj hne hndi hndj szI wJ hSzI hwJ
    have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hi hj hne hndi hndj
    have hIi := serializeTx_slot_info c metas signers ix df.percProgId hB hi hndi
    have hDPi := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by have := hIi.2.1; omega)
    unfold spansDisjoint; rw [hDPi]; rw [hSzI] at hD; rcases hD with h | h
    · left; omega
    · right; omega
  have hSetSpec := kernel_settleAndRefreshLeg_spec (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
    slotIdx curSlot shortfall false true sClk sSet hdV hmV hfV hSlotLt hDisjDM hDisjDF hDisjMF (hSpClk.mono (by omega)) hSet
  have hPreFeeAgreeOther : ∀ (j : Nat) (hj : j < metas.length)
      (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ 0 → j ≠ 1 → j ≠ 2 →
      ∀ x, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + SPL_TOKEN_SIZE) x → sPreFee.mem x = sPre.mem x := by
    intro j hj hndj hne0 hne1 hne2 x hx
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
    have hD0 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 hj hne0.symm hnd0 hndj
    have hD1' := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 hj hne1.symm hnd1 hndj
    have hD2' := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h2 hj hne2.symm hnd2 hndj
    have hxSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := by have := hIj.1; have := stack_le_accLo; unfold inSpan at hx; omega
    rw [hAccSetPre x hxSt, hSetSpec.1 x (fun h => h.elim hxSt fun hS => by
      rcases settleRefreshFootprint_sub hdV hmV hfV hSlotLt hS with h | h | h
      · unfold inSpan at hx h; rw [hOrD] at hD0; omega
      · unfold inSpan at hx h; rw [hOrM] at hD1'; omega
      · unfold inSpan at hx h; rw [hOrP] at hD2'; omega), hAccPreClk x hxSt]
  have hPreFeeKey : ∀ (j : Nat) (hj : j < metas.length)
      (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ 0 → j ≠ 1 → j ≠ 2 → accKey sPreFee (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = accKey sPre (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) := by
    intro j hj hndj hne0 hne1 hne2
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
    have hK := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega)
    unfold accKey
    exact readPubkey_eq_of_mem_agree (by rw [hK]; have := hIj.2.1; omega) fun x hx =>
      hPreFeeAgreeOther j hj hndj hne0 hne1 hne2 x ⟨by unfold inSpanNat at hx; rw [hK] at hx; omega, by unfold inSpanNat at hx; rw [hK] at hx; omega⟩
  have hSpPreFee : StackRoom sPreFee 3500 := hStClkPreFee.room_after (need := 3500) hSpClk
  have hK0NW := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hInfo0.2.1; omega)
  have hDisj02 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h2 (by decide) hnd0 hnd2
  have hDisj35 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h3 h5 (by decide) hnd3 hnd5
  have hFreePreFee : freeCap = sPreFee.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + PflOff.capital) := by
    rw [hFreeEq]; exact (hfV.memEqOutside_readU64 (R := fun _ => False) (by decide) hAccSetPre.to_memStackOr (fun _ _ h => h)).symm
  have hLockPreFee : legLock = sPreFee.readU64 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.lockedMm) := by
    rw [hLockEq]; symm
    exact readU64_eq_of_memEqRange (hLpV.off_noWrap (off := LegOff.lockedMm) (w := 8) (by decide) (by decide)).2.1
      fun x hx => hAccSetPre x (by have := (hLpV.inSpan_sub (by decide) hx).1; have := legPtrAt_toNat hfV hSlotLt; have := hfV.1; omega)
  obtain ⟨hFeeSt, hFeeDC, hFeeVB, hFeeLock, hFeeFrame, hFeeSpl⟩ :=
    liq_fee_block_spec (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
      slotIdx freeCap legLock liqFee sPreFee sFee hdV hfV
      (by rw [hDP0]; have := hInfo0.1; omega) (by rw [hDP2]; have := hInfo2.1; omega) hSlotLt hDisjDF
      (hDisjSlotToData 0 5 h0 h5 (by decide) hnd0 hnd5 DexOff.size (88 + SPL_TOKEN_SIZE) hOrD (by omega))
      (hDisjSlotToData 0 3 h0 h3 (by decide) hnd0 hnd3 DexOff.size (88 + SPL_TOKEN_SIZE) hOrD (by omega))
      (hDisjSlotToData 2 5 h2 h5 (by decide) hnd2 hnd5 PflOff.size (88 + SPL_TOKEN_SIZE) hOrP (by omega))
      (hDisjSlotToData 2 3 h2 h3 (by decide) hnd2 hnd3 PflOff.size (88 + SPL_TOKEN_SIZE) hOrP (by omega))
      (by unfold spansDisjoint; right; rw [hDP0, hK0NW]; have : (32 : UInt64).toNat = 32 := rfl; omega)
      (by unfold spansDisjoint; rw [hDP2, hK0NW]; rw [hOrD, hOrP] at hDisj02; have : (32 : UInt64).toNat = 32 := rfl; exact hDisj02.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      (hDisjSlotToData 0 6 h0 h6 (by decide) hnd0 hnd6 DexOff.size 88 hOrD (by decide))
      (hDisjSlotToData 2 6 h2 h6 (by decide) hnd2 hnd6 PflOff.size 88 hOrP (by decide))
      (hSpPreFee.mono (by omega)) (hMetaClkPreFee.1.trans hCpiClk)
      ((hPreFeeKey 6 h6 hnd6 (by decide) (by decide) (by decide)).trans hTokKey)
      (by rw [hPreFeeKey 5 h5 hnd5 (by decide) (by decide) (by decide), hPreFeeKey 3 h3 hnd3 (by decide) (by decide) (by decide)]; exact Ne.symm hLiqNeVault)
      ⟨hInfo5.1, by have := hInfo5.2.1; omega⟩ ⟨hInfo3.1, by have := hInfo3.2.1; omega⟩
      ⟨hInfo6.1, by have := hInfo6.2.1; omega⟩ ⟨by rw [hK0NW]; have := hInfo0.1; omega, by rw [hK0NW]; have := hInfo0.2.1; omega⟩
      (hDisj35.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      hFreePreFee hLockPreFee hFeeLe hFeeBlk
  have hSpFee : StackRoom sFee 3052 := hFeeSt.room_after (need := 3052) hSpPreFee
  -- 4. Branch on `mode = 0` (S1(a) Pure ADL) vs `mode = 1` (Solvent Takeover)
  rcases hMode01 with rfl | rfl
  · -- Mode 0: S1(a) enforces `0 < shortfall.toNat` → `deficitMode = 1`
    have hSfPos : 0 < shortfall.toNat := hS1a.resolve_left (by decide)
    have hSfNe0 : shortfall ≠ 0 := fun h0' => by rw [h0'] at hSfPos; exact Nat.lt_irrefl 0 hSfPos
    have hSetDef1 : sSet.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.deficitMode) = 1 :=
      (hSetSpec.2.2.2.2.2.2.1 hSfNe0).2
    have hFeeDef1 : sFee.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.deficitMode) = 1 := by
      have hInM := hmV.inSpan_sub (off := MktOff.deficitMode) (w := 1) (by decide) (inSpan_self_one _)
      have hDisj13 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 h3 (by decide) hnd1 hnd3
      have hDisj15 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 h5 (by decide) hnd1 hnd5
      have hDP3 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (by have := hInfo3.2.1; omega)
      have hDP5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (by have := hInfo5.2.1; omega)
      unfold SvmState.readU8 at hSetDef1 ⊢
      rw [hFeeFrame _ (by have := hInfo1.1; have := hInM.1; have := stack_le_accLo; omega)
            (fun h => not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjDM) (hdV.inSpan_sub (by decide) h) hInM)
            (fun h => not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjDM) (hdV.inSpan_sub (by decide) h) hInM)
            (fun h => not_inSpan_of_spansDisjoint hDisjMF (hfV.inSpan_sub (by decide) h) hInM)
            (fun h => not_inSpan_of_spansDisjoint hDisjMF (hfV.inSpan_sub (by decide) h) hInM)
            (fun h => not_inSpan_of_spansDisjoint hDisjMF (legPtrAt_inSpan_pfl hfV hSlotLt (hLpV.inSpan_sub (by decide) h)) hInM)
            (fun _ => not_inSpan_spl_pair_of_inSpan_data (by rw [hOrM] at hDisj15; exact hDisj15) (by rw [hOrM] at hDisj13; exact hDisj13) (by rw [← hOrM]; exact hInfo1.2.1) hInfo5.2.1 hInfo3.2.1 hInM),
          hAccSetPre _ (by have := hInfo1.1; have := hInM.1; have := stack_le_accLo; omega)]
      exact hSetDef1
    obtain ⟨hMode0Out, hMode0Cap, hMode0Nb, hMode0Adl⟩ :=
      liq_mode0_tail_spec (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
        slotIdx curSlot (sClk.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId))
        rawClose remRaw liqFee shortfall
        (sClk.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx + LegOff.side))
        sFee sPost hmV hfV hSlotLt hDisjMF (hSpFee.mono (by omega)) hFeeDef1 (hMode0Fn rfl)
    exact op12_commit_mode0 tcb h0 h1 h2 h3 h5 ⟨hVaultNotSig, hB, hnd0, hnd1, hnd2, hnd3, hnd5, hDWrit, hMWrit, hPWrit,
        hD1, hM1, hP1, hLiveD1, hLiveM1, hLiveP1, hDVaultKey, hStAct, hdV, hmV, hfV, hDisjDM, hDisjDF, hDisjMF,
        hSlotLt, hLegAct, hLegMkt, hAccPreClk, hSpClk.mono (by omega), hSet, hAccSetPre,
        hFeeDC, hFeeVB, hFeeLock, hFeeFrame, hFeeSpl, hMetaClkPreFee.2.1.trans hCallerClk⟩
      liqObj hSfPos (hLiqValidFn (fun h => by cases h)) hMode0Out hMode0Cap hMode0Nb hMode0Adl
  · -- Mode 1: Solvent Takeover (`shortfall = 0`, `9 ≤ metas.length`)
    obtain ⟨hSf0, hN9, hMode1⟩ := hMode1Fn rfl
    subst hSf0
    exact liq_op12_mode1 tcb h0 h1 h2 h3 h5 ⟨hVaultNotSig, hB, hnd0, hnd1, hnd2, hnd3, hnd5, hDWrit, hMWrit, hPWrit,
        hD1, hM1, hP1, hLiveD1, hLiveM1, hLiveP1, hDVaultKey, hStAct, hdV, hmV, hfV, hDisjDM, hDisjDF, hDisjMF,
        hSlotLt, hLegAct, hLegMkt, hAccPreClk, hSpClk.mono (by omega), hSet, hAccSetPre,
        hFeeDC, hFeeVB, hFeeLock, hFeeFrame, hFeeSpl, hMetaClkPreFee.2.1.trans hCallerClk⟩
      h6 hnd6 hDKeyEq hProgIdEq hOrD hOrM hOrP hMDexEq1 rawClose remRaw freshCtx liqObj
      hRawClosePos (hLiqValidFn (fun _ => rfl)) hSpClk hSpFee hN9 hMode1
end Percolator.Verify.HandlerFramesB
