/-
  Percolator.Insurance.Proofs.InsuranceExitWriteback
  Shared `.committed`-mode CPI writeback, `CoreAccepts` obligation builder, and `pool`/`receipt`
  slot-preservation helpers for `InsuranceExitFwd` (`WithdrawLive` & `DelayedExitLive`).
-/
import LeanSVM.Verify.CpiCommitted
import LeanSVM.Verify.CalleeGrant
import Percolator.Insurance.Proofs.InsuranceCpiClean
import Percolator.Verify.TypedInsCpiForward

set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiCommitted
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit
open Percolator.Verify.TypedInsCpiForward

private theorem readByteArray_congr_mem {s1 s2 : SvmState} {base : Ptr} {n : Nat}
    (h : ∀ k < n, s1.mem (base + UInt64.ofNat k) = s2.mem (base + UInt64.ofNat k)) :
    readByteArray s1 base n = readByteArray s2 base n := by
  unfold readByteArray
  congr 1
  apply Array.ext
  · simp [Array.size_ofFn]
  · intro i hi1 _
    simp only [Array.getElem_ofFn]
    exact h i (by simpa [Array.size_ofFn] using hi1)

private theorem acct_some_of_size_pos' {c : Chain} {k : Pubkey}
    (h : 0 < (c.acctOrEmpty k).data.size) :
    ∃ a, c.accts k = some a ∧ c.acctOrEmpty k = a := by
  unfold Chain.acctOrEmpty at h ⊢
  cases hLk : c.accts k with
  | none =>
    rw [hLk] at h
    cases h
  | some a => exact ⟨a, rfl, rfl⟩

/-! ### Committed-Mode `lamports` & `dataLen` Readback -/

private theorem committed_lamports_read64 {call : CpiCallArgs} {u t : SvmState}
    {info : CpiAccountInfo}
    (run : SignedCpiCallSpec call u t) (mode : cpiModeOf u (call.inv u) = .committed)
    (active : info ∈ cpiActiveInfos u.mem (call.inv u))
    (wr : cpiMetaAllowsWrite u.mem (call.inv u) info = true) :
    t.readU64 info.lamportsPtr = memReadU64 (proposal call u) info.lamportsPtr := by
  rw [← memReadU64_eq_readU64]
  apply word_eq
  intro k hk
  rw [run.writeback, mode, ite_eq_left]
  refine List.any_eq_true.mpr ⟨info, active, ?_⟩
  have hSub : info.lamportsPtr + UInt64.ofNat k - info.lamportsPtr = UInt64.ofNat k := by
    rw [UInt64.add_comm info.lamportsPtr, UInt64.add_sub_cancel]
  have hLt8 : info.lamportsPtr + UInt64.ofNat k - info.lamportsPtr < 8 := by
    rw [hSub, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hk
  have hCom : (CpiWritebackMode.committed == CpiWritebackMode.committed) = true := rfl
  simp [cpiAccountWritable, cpiWriteWindowOf, CpiWriteWindow.contains, wr, hCom, hLt8]

private theorem committed_dataLen_read64 {call : CpiCallArgs} {u t : SvmState}
    {info : CpiAccountInfo}
    (run : SignedCpiCallSpec call u t) (mode : cpiModeOf u (call.inv u) = .committed)
    (active : info ∈ cpiActiveInfos u.mem (call.inv u))
    (wr : cpiMetaAllowsWrite u.mem (call.inv u) info = true) :
    t.readU64 (info.lamportsPtr + 8) = memReadU64 (proposal call u) (info.lamportsPtr + 8) := by
  rw [← memReadU64_eq_readU64]
  apply word_eq
  intro k hk
  rw [run.writeback, mode, ite_eq_left]
  refine List.any_eq_true.mpr ⟨info, active, ?_⟩
  have hSub : info.lamportsPtr + 8 + UInt64.ofNat k - (info.lamportsPtr + 8) = UInt64.ofNat k := by
    rw [UInt64.add_comm (info.lamportsPtr + 8), UInt64.add_sub_cancel]
  have hLt8 : info.lamportsPtr + 8 + UInt64.ofNat k - (info.lamportsPtr + 8) < 8 := by
    rw [hSub, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hk
  have hCom : (CpiWritebackMode.committed == CpiWritebackMode.committed) = true := rfl
  simp [cpiAccountWritable, cpiWriteWindowOf, CpiWriteWindow.contains, wr, hCom, hLt8]

/-- Lift a committed writable CPI account satisfying `CpiBalOk` directly through `commitTx`,
    proving exact `data.size` and every `UInt64` word committed in `a'.data`. -/
theorem wd_cpi_committed_bal_commit {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {v u t post : SvmState} {L : CpiBufLayout} {program : AccountView}
    {ixSlice : LeanSVM.ByteSlice} {reserve i : Nat} {w sg8 : UInt8} {infoPtr off sz lam bal : UInt64}
    (j : Fin ms.length)
    (hSpec : CpiForwardSpec v u t L.call program ixSlice L.entries L.views reserve)
    (hCom : cpiModeOf u (L.call.inv u) = .committed)
    (hPostMem : post.mem = t.mem)
    (hHi : v.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMems : ∀ a ∈ L.views, inAccMem a 88)
    (hInViews : S.slots.slotPtr j.val ∈ L.views)
    (hIdx : (expectedCpiMetasList L.entries)[i]? = some (expectedCpiMeta (S.slots.slotPtr j.val) w sg8))
    (hFound : resolveKey (cpiInfoKey v.mem) (expectedCpiInfosList v L.call.infosPtr L.views)
      (accKey v (S.slots.slotPtr j.val)) = some (expectedCpiInfo v infoPtr (S.slots.slotPtr j.val)))
    (hWnz : w ≠ 0)
    (hWrtMeta : metaIsWritable ms (ms[j.val]'j.isLt).key = true)
    (hWrtCaller : SplTokenSpecs.accCallerWritable v (S.slots.slotPtr j.val) = true)
    (hSzEq : v.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) = sz)
    (hSzMax : sz ≤ MAX_ACCOUNT_DATA_LEN)
    (hBal : CpiBalOk (proposal L.call u) (expectedCpiInfo v infoPtr (S.slots.slotPtr j.val)) off sz lam bal)
    (hLamNz : lam ≠ 0)
    (hOffFit : off.toNat + 8 ≤ sz.toNat) :
    ∃ a', (commitTx c ms sg post).accts (ms[j.val]'j.isLt).key = some a' ∧
      a'.data.size = sz.toNat ∧
      byteArrayReadU64 a'.data off.toNat = bal ∧
      (∀ off2 bal2, off2.toNat + 8 ≤ sz.toNat →
        memReadU64 (proposal L.call u) (S.slots.dataPtr j.val + off2) = bal2 →
        byteArrayReadU64 a'.data off2.toNat = bal2) := by
  let b : AccountView := S.slots.slotPtr j.val
  let info := expectedCpiInfo v infoPtr b
  have hWb : AccWindow b := AccWindow.of_inAccMem88 (hMems b hInViews)
  have hWin : ∀ a ∈ L.views, AccWindow a := fun a ha => AccWindow.of_inAccMem88 (hMems a ha)
  have hWrt := hSpec.ok.writable_view (infoPtr := infoPtr) hSpec.wire hHi hWb hIdx hWnz hWrtCaller
  have hFind : ((L.call.inv u).infos.find? fun q => memEq32 u.mem q.keyPtr info.keyPtr) = some info :=
    hSpec.wire.find_infos_of_resolve hHi hWb hWin hFound
  have hActive : info ∈ cpiActiveInfos u.mem (L.call.inv u) :=
    mem_cpiActiveInfos_of_writable_find? u.mem (L.call.inv u) info hSpec.ok.privileges hWrt hFind
  have hLamT : t.readU64 (b + ABI.accLamportsOffset) = lam :=
    (committed_lamports_read64 hSpec.ok hCom hActive hWrt).trans hBal.2.2.2
  have hLen80 : info.lamportsPtr + 8 = b + ABI.accDataLenOffset := by
    change b + ABI.accLamportsOffset + 8 = b + ABI.accDataLenOffset
    rw [UInt64.add_assoc]
    rfl
  have hLenT : t.readU64 (b + ABI.accDataLenOffset) = sz := by
    rw [← hLen80]
    exact (committed_dataLen_read64 hSpec.ok hCom hActive hWrt).trans hBal.2.2.1
  have hLamPost : post.readU64 (b + ABI.accLamportsOffset) = lam := by
    rw [← memReadU64_eq_readU64, hPostMem, memReadU64_eq_readU64]
    exact hLamT
  have hLenPost : post.readU64 (b + ABI.accDataLenOffset) = sz := by
    rw [← memReadU64_eq_readU64, hPostMem, memReadU64_eq_readU64]
    exact hLenT
  have hComSlot := commitTx_writable_slot S post j hWrtMeta
  dsimp only at hComSlot
  let a' := readChainAcctFromSlot post (ms[j.val]'j.isLt).key b
    (c.acctOrEmpty (ms[j.val]'j.isLt).key).executable
  have hA'Lam : a'.lamports = lam := hLamPost
  have hA'Eq : (commitTx c ms sg post).accts (ms[j.val]'j.isLt).key = some a' := by
    rw [hComSlot, show (a'.lamports == 0) = false from by
      rw [hA'Lam]
      exact beq_false_of_ne hLamNz]
    rfl
  have hA'Sz : a'.data.size = sz.toNat := by
    change (readByteArray post (b + ABI.accDataOffset) (post.readU64 (b + ABI.accDataLenOffset)).toNat).size =
      sz.toNat
    rw [readByteArray_size, hLenPost]
  have hWordOf : ∀ (o : UInt64) (val : UInt64), o.toNat + 8 ≤ sz.toNat →
      memReadU64 (proposal L.call u) (S.slots.dataPtr j.val + o) = val →
      byteArrayReadU64 a'.data o.toNat = val := by
    intro o val ho hPropW
    have hTWord : t.readU64 (AccountView.dataPtr b + o) = val :=
      (committed_view_u64 hSpec hHi hWb hWin hIdx hFound hWnz hWrtCaller hCom
        (hSzEq.symm ▸ hSzMax) (hSzEq.symm ▸ ho)).trans hPropW
    have hPostWord : post.readU64 (S.slots.dataPtr j.val + o) = val := by
      rw [← memReadU64_eq_readU64, hPostMem, memReadU64_eq_readU64]
      exact hTWord
    have hByte (m : Nat) (hm : m < 8) :
        byteArrayRead a'.data (o.toNat + m) = post.mem (S.slots.dataPtr j.val + o + UInt64.ofNat m) := by
      have hB := readChainAcctFromSlot_byte post (ms[j.val]'j.isLt).key b
        (c.acctOrEmpty (ms[j.val]'j.isLt).key).executable (o.toNat + m) (by
          rw [hLenPost]
          omega)
      rw [hB, UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.add_assoc]
      rfl
    have h0 : byteArrayRead a'.data o.toNat = post.mem (S.slots.dataPtr j.val + o) := by
      simpa only [Nat.add_zero, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using hByte 0 (by decide)
    rw [← hPostWord]
    unfold byteArrayReadU64 byteArrayReadU32 SvmState.readU64 SvmState.readU32
    simp only [Nat.add_assoc, UInt64.add_assoc]
    rw [h0, hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide),
      hByte 4 (by decide), hByte 5 (by decide), hByte 6 (by decide), hByte 7 (by decide)]
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    rfl
  exact ⟨a', hA'Eq, hA'Sz, hWordOf off bal hOffFit hBal.1, hWordOf⟩

/-! ### `CoreAccepts` Pre-Call Obligations Builder -/

/-- Build `CpiInfoMatches u.mem (expectedCpiInfo v infoPtr (S.slots.slotPtr j.val)) key (c.acctOrEmpty key)`
    for any untouched non-`{0, 1}` slot `j` in `withdrawMetas`. -/
theorem wd_cpi_info_matches_untouched {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hLen2 : 2 ≤ ms.length)
    (hRecSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = InsRecOff.size.toNat)
    (hPoolSz0 : InsPoolOff.size.toNat ≤ (S.slots.acct ⟨0, by omega⟩).data.size)
    {v u : SvmState} {infoPtr : Ptr} (j : Fin ms.length) (hj2 : 2 ≤ j.val)
    {key : Pubkey} (hKeyEq : (ms[j.val]'j.isLt).key = key)
    (hVHi : v.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAbove : ∀ p : Ptr, v.stackSp.toNat ≤ p.toNat → u.mem p = v.mem p)
    (hFrameSV : memEqOutside v.mem S.slots.sPre.mem
      (fun x => x.toNat < STACK_MEM_HI.toNat ∨
        (inSpan (S.slots.dataPtr 1) InsRecOff.size x ∨
          inSpan (S.slots.dataPtr 0 + InsPoolOff.totalShares) 8 x)))
    (hSelfLen : memReadU64 u.mem (infoPtr + 16) = (expectedCpiInfo v infoPtr (S.slots.slotPtr j.val)).dataLen) :
    CpiInfoMatches u.mem (expectedCpiInfo v infoPtr (S.slots.slotPtr j.val)) key (c.acctOrEmpty key) := by
  have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := stackHi_le_accLo
  have hLoJ := (S.slots.slot_info (S.nonDup j)).1
  have hInfJ := (S.slots.slot_info (S.nonDup j)).2.1
  have hInf0 := (S.slots.slot_info (S.nonDup ⟨0, by omega⟩)).2.1
  have hInf1 := (S.slots.slot_info (S.nonDup ⟨1, by omega⟩)).2.1
  dsimp only at hInf0 hInf1
  have hA : S.slots.acct j = c.acctOrEmpty key := congrArg c.acctOrEmpty hKeyEq
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hD0 : (S.slots.dataPtr 0).toNat = (S.slots.slotPtr 0).toNat + 88 := u64_add_toNat_noWrap (by omega)
  have hD1 : (S.slots.dataPtr 1).toNat = (S.slots.slotPtr 1).toNat + 88 := u64_add_toNat_noWrap (by omega)
  have hDJ : (S.slots.dataPtr j.val).toNat = (S.slots.slotPtr j.val).toNat + 88 := u64_add_toNat_noWrap (by omega)
  have hDisj0 := TxCommitFrame.slotDisjoint (Fin.ne_of_val_ne (by omega : j.val ≠ 0))
    (S.nonDup j) (S.nonDup ⟨0, by omega⟩)
  have hDisj1 := TxCommitFrame.slotDisjoint (Fin.ne_of_val_ne (by omega : j.val ≠ 1))
    (S.nonDup j) (S.nonDup ⟨1, by omega⟩)
  have hSlotEq : ∀ x : Ptr, (S.slots.slotPtr j.val).toNat ≤ x.toNat →
      x.toNat < (S.slots.slotPtr j.val).toNat + 88 + (S.slots.acct j).data.size →
      u.mem x = S.slots.sPre.mem x := by
    intro x hx1 hx2
    have hUV : u.mem x = v.mem x := hAbove x (by omega)
    refine hUV.trans (hFrameSV x ?_)
    rintro (hStk | hR1 | hP0)
    · omega
    · have h1 : (S.slots.dataPtr 1).toNat ≤ x.toNat := hR1.1
      have h2 : x.toNat < (S.slots.dataPtr 1).toNat + InsRecOff.size.toNat := hR1.2
      rcases hDisj1 with hL | hR
      · dsimp only at hL
        omega
      · dsimp only at hR
        omega
    · have h16 : InsPoolOff.totalShares.toNat = 16 := rfl
      have hSz168 : InsPoolOff.size.toNat = 168 := rfl
      have hP16 : (S.slots.dataPtr 0 + InsPoolOff.totalShares).toNat = (S.slots.slotPtr 0).toNat + 88 + 16 := by
        rw [u64_add_toNat_noWrap (by omega), hD0, h16]
      have h1 : (S.slots.dataPtr 0 + InsPoolOff.totalShares).toNat ≤ x.toNat := hP0.1
      have h2 : x.toNat < (S.slots.dataPtr 0 + InsPoolOff.totalShares).toNat + (8 : UInt64).toNat := hP0.2
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rcases hDisj0 with hL | hR
      · dsimp only at hL
        omega
      · dsimp only at hR
        omega
  have hEq64 (o : UInt64) (on : Nat) (hOn : o.toNat = on) (ho : on + 8 ≤ 88) :
      memReadU64 u.mem (S.slots.slotPtr j.val + o) = S.slots.sPre.readU64 (S.slots.slotPtr j.val + o) := by
    rw [← memReadU64_eq_readU64 (s := S.slots.sPre)]
    refine word_eq fun k hk => ?_
    have hKNat : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hA1 : (S.slots.slotPtr j.val + o).toNat = (S.slots.slotPtr j.val).toNat + on := by
      rw [u64_add_toNat_noWrap (by omega), hOn]
    have hA2 := u64_add_toNat_noWrap (a := S.slots.slotPtr j.val + o) (b := UInt64.ofNat k) (by omega)
    exact hSlotEq _ (by omega) (by omega)
  have hEqPk (o : UInt64) (on : Nat) (hOn : o.toNat = on) (ho : on + 32 ≤ 88) :
      memReadPubkey u.mem (S.slots.slotPtr j.val + o) =
        memReadPubkey S.slots.sPre.mem (S.slots.slotPtr j.val + o) := by
    have hW (m : Nat) (hm : m + 8 ≤ 32) :
        memReadU64 u.mem (S.slots.slotPtr j.val + o + UInt64.ofNat m) =
          memReadU64 S.slots.sPre.mem (S.slots.slotPtr j.val + o + UInt64.ofNat m) := by
      refine word_eq fun k hk => ?_
      have hKNat : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hMNat : (UInt64.ofNat m).toNat = m := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hA1 : (S.slots.slotPtr j.val + o).toNat = (S.slots.slotPtr j.val).toNat + on := by
        rw [u64_add_toNat_noWrap (by omega), hOn]
      have hA2 := u64_add_toNat_noWrap (a := S.slots.slotPtr j.val + o) (b := UInt64.ofNat m) (by omega)
      have hA3 := u64_add_toNat_noWrap (a := S.slots.slotPtr j.val + o + UInt64.ofNat m)
        (b := UInt64.ofNat k) (by omega)
      exact hSlotEq _ (by omega) (by omega)
    have h0 : memReadU64 u.mem (S.slots.slotPtr j.val + o) =
        memReadU64 S.slots.sPre.mem (S.slots.slotPtr j.val + o) := by
      simpa only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using hW 0 (by decide)
    have h8 : memReadU64 u.mem (S.slots.slotPtr j.val + o + 8) =
        memReadU64 S.slots.sPre.mem (S.slots.slotPtr j.val + o + 8) := hW 8 (by decide)
    have h16 : memReadU64 u.mem (S.slots.slotPtr j.val + o + 16) =
        memReadU64 S.slots.sPre.mem (S.slots.slotPtr j.val + o + 16) := hW 16 (by decide)
    have h24 : memReadU64 u.mem (S.slots.slotPtr j.val + o + 24) =
        memReadU64 S.slots.sPre.mem (S.slots.slotPtr j.val + o + 24) := hW 24 (by decide)
    unfold memReadPubkey
    rw [h0, h8, h16, h24]
  have hLenV : v.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty key).data.size := by
    rw [← hA, ← (S.facts j.val j.isLt).dataLen, ← memReadU64_eq_readU64 (s := v)]
    have hEqV : memReadU64 v.mem (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
        memReadU64 u.mem (S.slots.slotPtr j.val + ABI.accDataLenOffset) := by
      refine word_eq fun k hk => ?_
      have hKNat : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have hA1 : (S.slots.slotPtr j.val + ABI.accDataLenOffset).toNat =
          (S.slots.slotPtr j.val).toNat + 80 := u64_add_toNat_noWrap (by omega)
      have hA2 := u64_add_toNat_noWrap (a := S.slots.slotPtr j.val + ABI.accDataLenOffset)
        (b := UInt64.ofNat k) (by omega)
      exact (hAbove _ (by omega)).symm
    exact hEqV.trans (hEq64 ABI.accDataLenOffset 80 rfl (by omega))
  have hSub8 : S.slots.slotPtr j.val + ABI.accKeyOffset - 8 = S.slots.slotPtr j.val := by
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    have hAdd : (S.slots.slotPtr j.val + ABI.accKeyOffset).toNat = (S.slots.slotPtr j.val).toNat + 8 :=
      u64_add_toNat_noWrap (by omega)
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      have : (8 : UInt64).toNat = 8 := rfl
      omega)), hAdd]
    have : (8 : UInt64).toNat = 8 := rfl
    omega
  have hLam8 : S.slots.slotPtr j.val + ABI.accLamportsOffset + 8 =
      S.slots.slotPtr j.val + ABI.accDataLenOffset := by
    rw [UInt64.add_assoc]
    rfl
  have hExecPre : S.slots.sPre.mem (S.slots.slotPtr j.val + 3) =
      (if (c.acctOrEmpty key).executable then 1 else 0) := by
    have hjS : j.val < S.slots.specs.length := by
      rw [TxSlotBundle.specs, txAccSpecs_length]
      exact j.isLt
    have hSlotJ := S.slots.validInput.slotsValid j.val hjS
    unfold ValidAccSlot at hSlotJ
    have hNdSpec : (S.slots.specs[j.val]'hjS).isDup = false := by
      cases hD : (S.slots.specs[j.val]'hjS).isDup with
      | false => rfl
      | true =>
        rw [hD] at hSlotJ
        simp only [↓reduceIte] at hSlotJ
        exact absurd (hSlotJ.1.symm.trans (S.facts j.val j.isLt).marker) hSlotJ.2
    rw [hNdSpec] at hSlotJ
    simp only [Bool.false_eq_true, ↓reduceIte] at hSlotJ
    rcases hSlotJ with ⟨_, _, _, hEx3, _, _, _, _, _⟩
    have hSpecEx := (txAccSpecs_nonDup_fields c ms sg j.isLt hNdSpec).2.2.2.2.2.1
    change S.slots.sPre.readU8 (S.slots.slotPtr j.val + ABI.accIsExecutableOffset) =
      ((txAccSpecs c ms sg)[j.val]'hjS).isExecutable at hEx3
    rw [hKeyEq] at hSpecEx
    exact hEx3.trans hSpecEx
  unfold CpiInfoMatches expectedCpiInfo
  dsimp only [AccountView.keyPtr, AccountView.ownerPtr, AccountView.dataPtr]
  refine ⟨?_, ?_, ?_, ?_, hLenV, hSelfLen, ?_, ?_⟩
  · exact (hEqPk ABI.accKeyOffset 8 rfl (by omega)).trans ((S.facts j.val j.isLt).key.trans hKeyEq)
  · rw [← hA]
    exact (hEqPk ABI.accOwnerOffset 40 rfl (by omega)).trans (S.facts j.val j.isLt).owner
  · rw [hSub8]
    have h3 : (3 : UInt64).toNat = 3 := rfl
    have hA3 : (S.slots.slotPtr j.val + 3).toNat = (S.slots.slotPtr j.val).toNat + 3 :=
      u64_add_toNat_noWrap (by omega)
    exact (hSlotEq _ (by omega) (by omega)).trans hExecPre
  · rw [← hA]
    exact (hEq64 ABI.accLamportsOffset 72 rfl (by omega)).trans (S.facts j.val j.isLt).lamports
  · rw [hLam8, hLenV]
    exact (hEq64 ABI.accDataLenOffset 80 rfl (by omega)).trans ((S.facts j.val j.isLt).dataLen.trans (by rw [hA]))
  · intro m hm
    have hMNat : (UInt64.ofNat m).toNat = m := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
        rw [← hA] at hm
        omega)]
    have hAdd := u64_add_toNat_noWrap (a := S.slots.dataPtr j.val) (b := UInt64.ofNat m) (by
      rw [← hA] at hm
      omega)
    have hSPre : S.slots.sPre.mem (S.slots.dataPtr j.val + UInt64.ofNat m) =
        byteArrayRead (c.acctOrEmpty key).data m := by
      have hR := (S.facts j.val j.isLt).readU8 (UInt64.ofNat m) (by
        rw [hA, hMNat]
        omega)
      rw [hA, hMNat] at hR
      exact hR
    change u.mem (S.slots.dataPtr j.val + UInt64.ofNat m) = byteArrayRead (c.acctOrEmpty key).data m
    exact (hSlotEq _ (by omega) (by
      rw [← hA] at hm
      omega)).trans hSPre

/-! ### Slot 0 (`pool`) & Slot 1 (`receipt`) Preservation Across Committed CPI -/

/-- Lift preserved `mid` memory on writable slots `0` (`pool`) and `1` (`receipt`) into `commitTx`. -/
theorem wd_commit_slot01_of_pres {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid pool receipt : Pubkey}
    (S : LocalTxSetup c ms sg ix pid) (hLive : InsLive c ms) (hLen2 : 2 ≤ ms.length)
    (hK0 : (ms[0]'(by omega)).key = pool) (hK1 : (ms[1]'(by omega)).key = receipt)
    (hWr0 : metaIsWritable ms pool = true) (hWr1 : metaIsWritable ms receipt = true)
    (hPoolSz : InsPoolOff.size.toNat ≤ (c.acctOrEmpty pool).data.size)
    (hRecSz : (c.acctOrEmpty receipt).data.size = InsRecOff.size.toNat)
    {mid post : SvmState} {pExp : InsPoolView} {rExp : InsReceiptView}
    (hPoolMid : mid.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) = (c.acctOrEmpty pool).lamports ∧
      mid.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty pool).data.size ∧
      InsPoolView.readBytes (readByteArray mid (S.slots.dataPtr 0) (c.acctOrEmpty pool).data.size) = pExp)
    (hRecMid : mid.readU64 (S.slots.slotPtr 1 + ABI.accLamportsOffset) = (c.acctOrEmpty receipt).lamports ∧
      mid.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty receipt).data.size ∧
      InsReceiptView.readBytes (readByteArray mid (S.slots.dataPtr 1) (c.acctOrEmpty receipt).data.size) = rExp)
    (hPres0 : ∀ x : Ptr, (S.slots.slotPtr 0).toNat ≤ x.toNat →
      x.toNat < (S.slots.slotPtr 0).toNat + 88 + (c.acctOrEmpty pool).data.size → post.mem x = mid.mem x)
    (hPres1 : ∀ x : Ptr, (S.slots.slotPtr 1).toNat ≤ x.toNat →
      x.toNat < (S.slots.slotPtr 1).toNat + 88 + (c.acctOrEmpty receipt).data.size → post.mem x = mid.mem x) :
    ∃ p' r', (commitTx c ms sg post).accts pool = some p' ∧
      (commitTx c ms sg post).accts receipt = some r' ∧
      InsPoolView.readBytes p'.data = pExp ∧ InsReceiptView.readBytes r'.data = rExp := by
  have hCommitOne : ∀ (j : Fin ms.length) (key : Pubkey),
      (ms[j.val]'j.isLt).key = key → metaIsWritable ms key = true →
      0 < (c.acctOrEmpty key).data.size →
      mid.readU64 (S.slots.slotPtr j.val + ABI.accLamportsOffset) = (c.acctOrEmpty key).lamports →
      mid.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty key).data.size →
      (∀ x : Ptr, (S.slots.slotPtr j.val).toNat ≤ x.toNat →
        x.toNat < (S.slots.slotPtr j.val).toNat + 88 + (c.acctOrEmpty key).data.size →
        post.mem x = mid.mem x) →
      ∃ a', (commitTx c ms sg post).accts key = some a' ∧
        a'.data = readByteArray mid (S.slots.dataPtr j.val) (c.acctOrEmpty key).data.size := by
    intro j key hKj hWr hPos hLamM hLenM hPres
    have hA : S.slots.acct j = c.acctOrEmpty key := congrArg c.acctOrEmpty hKj
    have hInf := (S.slots.slot_info (S.nonDup j)).2.1
    rw [hA] at hInf
    have hLamNz : (c.acctOrEmpty key).lamports ≠ 0 := by
      obtain ⟨acc0, hLk0, hEq0⟩ := acct_some_of_size_pos' hPos
      rw [hEq0]
      exact hLive key hWr acc0 hLk0
    have hEq64 (o : UInt64) (on : Nat) (hOn : o.toNat = on) (ho : on + 8 ≤ 88) :
        post.readU64 (S.slots.slotPtr j.val + o) = mid.readU64 (S.slots.slotPtr j.val + o) := by
      refine readU64_eq_of_mem_eq fun k hk => ?_
      have hKNat : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hA1 : (S.slots.slotPtr j.val + o).toNat = (S.slots.slotPtr j.val).toNat + on := by
        rw [u64_add_toNat_noWrap (by omega), hOn]
      have hA2 := u64_add_toNat_noWrap (a := S.slots.slotPtr j.val + o) (b := UInt64.ofNat k) (by omega)
      exact hPres _ (by omega) (by omega)
    have hLamP : post.readU64 (S.slots.slotPtr j.val + ABI.accLamportsOffset) = (c.acctOrEmpty key).lamports :=
      (hEq64 ABI.accLamportsOffset 72 rfl (by omega)).trans hLamM
    have hLenP : post.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
        UInt64.ofNat (c.acctOrEmpty key).data.size :=
      (hEq64 ABI.accDataLenOffset 80 rfl (by omega)).trans hLenM
    have hCom := commitTx_writable_slot S post j (hKj.symm ▸ hWr)
    dsimp only at hCom
    rw [hKj] at hCom
    let a' := readChainAcctFromSlot post key (S.slots.slotPtr j.val) (c.acctOrEmpty key).executable
    have hA'Eq : (commitTx c ms sg post).accts key = some a' := by
      rw [hCom, show (a'.lamports == 0) = false from by
        change (post.readU64 (S.slots.slotPtr j.val + ABI.accLamportsOffset) == 0) = false
        rw [hLamP]
        exact beq_false_of_ne hLamNz]
      rfl
    have hLenNat : (post.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset)).toNat =
        (c.acctOrEmpty key).data.size := by
      rw [hLenP, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hDatEq : a'.data = readByteArray mid (S.slots.dataPtr j.val) (c.acctOrEmpty key).data.size := by
      change readByteArray post (S.slots.dataPtr j.val)
          (post.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset)).toNat =
        readByteArray mid (S.slots.dataPtr j.val) (c.acctOrEmpty key).data.size
      rw [hLenNat]
      have h88 : ABI.accDataOffset.toNat = 88 := rfl
      have hDJ : (S.slots.dataPtr j.val).toNat = (S.slots.slotPtr j.val).toNat + 88 :=
        u64_add_toNat_noWrap (by omega)
      refine readByteArray_congr_mem fun k hk => ?_
      have hKNat : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hAdd := u64_add_toNat_noWrap (a := S.slots.dataPtr j.val) (b := UInt64.ofNat k) (by omega)
      exact hPres _ (by omega) (by omega)
    exact ⟨a', hA'Eq, hDatEq⟩
  obtain ⟨p', hP'Eq, hP'Dat⟩ := hCommitOne ⟨0, by omega⟩ pool hK0 hWr0 (by
    have : InsPoolOff.size.toNat = 168 := rfl
    omega) hPoolMid.1 hPoolMid.2.1 hPres0
  obtain ⟨r', hR'Eq, hR'Dat⟩ := hCommitOne ⟨1, by omega⟩ receipt hK1 hWr1 (by
    rw [hRecSz]
    decide) hRecMid.1 hRecMid.2.1 hPres1
  exact ⟨p', r', hP'Eq, hR'Eq, hP'Dat ▸ hPoolMid.2.2, hR'Dat ▸ hRecMid.2.2⟩

/-! ### Conditional `CoreAccepts` Invocation & 4-Account Committed Settlement -/

private theorem add56_0 (p : Ptr) : p = p + UInt64.ofNat (56 * 0) := by
  rw [show UInt64.ofNat (56 * 0) = 0 from rfl, UInt64.add_zero]

private theorem add56_2 (p : Ptr) : p + 56 + 56 = p + UInt64.ofNat (56 * 2) := by
  rw [UInt64.add_assoc]
  rfl

private theorem add56_3 (p : Ptr) : p + 56 + 56 + 56 = p + UInt64.ofNat (56 * 3) := by
  rw [UInt64.add_assoc, UInt64.add_assoc]
  rfl

private theorem add56_4 (p : Ptr) : p + 56 + 56 + 56 + 56 = p + UInt64.ofNat (56 * 4) := by
  rw [UInt64.add_assoc, UInt64.add_assoc, UInt64.add_assoc]
  rfl

private theorem add56_5 (p : Ptr) : p + 56 + 56 + 56 + 56 + 56 = p + UInt64.ofNat (56 * 5) := by
  rw [UInt64.add_assoc, UInt64.add_assoc, UInt64.add_assoc, UInt64.add_assoc]
  rfl

private theorem add56_6 (p : Ptr) : p + 56 + 56 + 56 + 56 + 56 + 56 = p + UInt64.ofNat (56 * 6) := by
  rw [UInt64.add_assoc, UInt64.add_assoc, UInt64.add_assoc, UInt64.add_assoc, UInt64.add_assoc]
  rfl

private theorem wd_cpi_hdr_facts {c : Chain} {pid pool owner : Pubkey}
    {ms : List TxAccMeta} {ix : ByteArray}
    (S : LocalTxSetup c ms [owner] ix pid)
    (hMsLen : ms.length = 10)
    (hK0 : (ms[0]'(by omega)).key = pool)
    (hPoolSz0 : InsPoolOff.size.toNat ≤ (S.slots.acct ⟨0, by omega⟩).data.size)
    (hRecSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = InsRecOff.size.toNat)
    (hPoolOwn : (c.acctOrEmpty pool).owner = pid)
    {v u : SvmState}
    (hVHi : v.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAbove : ∀ x : Ptr, v.stackSp.toNat ≤ x.toNat → u.mem x = v.mem x)
    (hFrameSV : memEqOutside v.mem S.slots.sPre.mem
      (fun x => x.toNat < STACK_MEM_HI.toNat ∨
        (inSpan (S.slots.dataPtr 1) InsRecOff.size x ∨
          inSpan (S.slots.dataPtr 0 + InsPoolOff.totalShares) 8 x))) :
    (∀ (j : Fin ms.length) (x : Ptr),
      (S.slots.slotPtr j.val).toNat ≤ x.toNat → x.toNat < (S.slots.slotPtr j.val).toNat + 88 →
      u.mem x = S.slots.sPre.mem x) ∧
    (∀ j : Fin ms.length, memReadPubkey u.mem (S.slots.slotPtr j.val + 8) = (ms[j.val]'j.isLt).key) ∧
    (memReadPubkey u.mem (S.slots.slotPtr 0 + 40) = pid) ∧
    (∀ j : Fin ms.length,
      v.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
        UInt64.ofNat (S.slots.acct j).data.size) := by
  have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := stackHi_le_accLo
  have hHdrU : ∀ (j : Fin ms.length) (x : Ptr),
      (S.slots.slotPtr j.val).toNat ≤ x.toNat → x.toNat < (S.slots.slotPtr j.val).toNat + 88 →
      u.mem x = S.slots.sPre.mem x := by
    intro j x hx1 hx2
    have hLoJ := (S.slots.slot_info (S.nonDup j)).1
    have hInf0 := (S.slots.slot_info (S.nonDup ⟨0, by omega⟩)).2.1
    have hInf1 := (S.slots.slot_info (S.nonDup ⟨1, by omega⟩)).2.1
    dsimp only at hInf0 hInf1
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    have hD0 : (S.slots.dataPtr 0).toNat = (S.slots.slotPtr 0).toNat + 88 := u64_add_toNat_noWrap (by omega)
    have hD1 : (S.slots.dataPtr 1).toNat = (S.slots.slotPtr 1).toNat + 88 := u64_add_toNat_noWrap (by omega)
    refine (hAbove x (by omega)).trans (hFrameSV x ?_)
    rintro (hStk | hR1 | hP0)
    · omega
    · have h1 : (S.slots.dataPtr 1).toNat ≤ x.toNat := hR1.1
      have h2 : x.toNat < (S.slots.dataPtr 1).toNat + InsRecOff.size.toNat := hR1.2
      by_cases hj1 : j.val = 1
      · rw [hj1] at hx2
        omega
      · rcases TxCommitFrame.slotDisjoint (Fin.ne_of_val_ne hj1) (S.nonDup j) (S.nonDup ⟨1, by omega⟩) with hL | hR
        · dsimp only at hL
          omega
        · dsimp only at hR
          omega
    · have h16 : InsPoolOff.totalShares.toNat = 16 := rfl
      have hSz168 : InsPoolOff.size.toNat = 168 := rfl
      have hP16 : (S.slots.dataPtr 0 + InsPoolOff.totalShares).toNat = (S.slots.slotPtr 0).toNat + 88 + 16 := by
        rw [u64_add_toNat_noWrap (by omega), hD0, h16]
      have h1 : (S.slots.dataPtr 0 + InsPoolOff.totalShares).toNat ≤ x.toNat := hP0.1
      have h2 : x.toNat < (S.slots.dataPtr 0 + InsPoolOff.totalShares).toNat + (8 : UInt64).toNat := hP0.2
      have h8 : (8 : UInt64).toNat = 8 := rfl
      by_cases hj0 : j.val = 0
      · rw [hj0] at hx2
        omega
      · rcases TxCommitFrame.slotDisjoint (Fin.ne_of_val_ne hj0) (S.nonDup j) (S.nonDup ⟨0, by omega⟩) with hL | hR
        · dsimp only at hL
          omega
        · dsimp only at hR
          omega
  have hKeyU (j : Fin ms.length) : memReadPubkey u.mem (S.slots.slotPtr j.val + 8) = (ms[j.val]'j.isLt).key := by
    have hInfJ := (S.slots.slot_info (S.nonDup j)).2.1
    have hW (m : Nat) (hm : m + 8 ≤ 32) :
        memReadU64 u.mem (S.slots.slotPtr j.val + 8 + UInt64.ofNat m) =
          memReadU64 S.slots.sPre.mem (S.slots.slotPtr j.val + 8 + UInt64.ofNat m) := by
      refine word_eq fun k hk => ?_
      have hKNat : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hMNat : (UInt64.ofNat m).toNat = m := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hA1 : (S.slots.slotPtr j.val + 8).toNat = (S.slots.slotPtr j.val).toNat + 8 :=
        u64_add_toNat_noWrap (by omega)
      have hA2 := u64_add_toNat_noWrap (a := S.slots.slotPtr j.val + 8) (b := UInt64.ofNat m) (by omega)
      have hA3 := u64_add_toNat_noWrap (a := S.slots.slotPtr j.val + 8 + UInt64.ofNat m)
        (b := UInt64.ofNat k) (by omega)
      exact hHdrU j _ (by omega) (by omega)
    have h0 : memReadU64 u.mem (S.slots.slotPtr j.val + 8) =
        memReadU64 S.slots.sPre.mem (S.slots.slotPtr j.val + 8) := by
      simpa only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using hW 0 (by decide)
    have h8 : memReadU64 u.mem (S.slots.slotPtr j.val + 8 + 8) =
        memReadU64 S.slots.sPre.mem (S.slots.slotPtr j.val + 8 + 8) := hW 8 (by decide)
    have h16 : memReadU64 u.mem (S.slots.slotPtr j.val + 8 + 16) =
        memReadU64 S.slots.sPre.mem (S.slots.slotPtr j.val + 8 + 16) := hW 16 (by decide)
    have h24 : memReadU64 u.mem (S.slots.slotPtr j.val + 8 + 24) =
        memReadU64 S.slots.sPre.mem (S.slots.slotPtr j.val + 8 + 24) := hW 24 (by decide)
    have hEq : memReadPubkey u.mem (S.slots.slotPtr j.val + 8) =
        memReadPubkey S.slots.sPre.mem (S.slots.slotPtr j.val + 8) := by
      unfold memReadPubkey
      rw [h0, h8, h16, h24]
    exact hEq.trans (S.facts j.val j.isLt).key
  have hOwn0 : memReadPubkey u.mem (S.slots.slotPtr 0 + 40) = pid := by
    have hInf0 := (S.slots.slot_info (S.nonDup ⟨0, by omega⟩)).2.1
    dsimp only at hInf0
    have hW (m : Nat) (hm : m + 8 ≤ 32) :
        memReadU64 u.mem (S.slots.slotPtr 0 + 40 + UInt64.ofNat m) =
          memReadU64 S.slots.sPre.mem (S.slots.slotPtr 0 + 40 + UInt64.ofNat m) := by
      refine word_eq fun k hk => ?_
      have hKNat : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hMNat : (UInt64.ofNat m).toNat = m := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have h40 : (40 : UInt64).toNat = 40 := rfl
      have hA1 : (S.slots.slotPtr 0 + 40).toNat = (S.slots.slotPtr 0).toNat + 40 :=
        u64_add_toNat_noWrap (by omega)
      have hA2 := u64_add_toNat_noWrap (a := S.slots.slotPtr 0 + 40) (b := UInt64.ofNat m) (by omega)
      have hA3 := u64_add_toNat_noWrap (a := S.slots.slotPtr 0 + 40 + UInt64.ofNat m)
        (b := UInt64.ofNat k) (by omega)
      have hHdr0 := hHdrU ⟨0, by omega⟩
      dsimp only at hHdr0
      exact hHdr0 _ (by omega) (by omega)
    have h0 : memReadU64 u.mem (S.slots.slotPtr 0 + 40) =
        memReadU64 S.slots.sPre.mem (S.slots.slotPtr 0 + 40) := by
      simpa only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using hW 0 (by decide)
    have h8 : memReadU64 u.mem (S.slots.slotPtr 0 + 40 + 8) =
        memReadU64 S.slots.sPre.mem (S.slots.slotPtr 0 + 40 + 8) := hW 8 (by decide)
    have h16 : memReadU64 u.mem (S.slots.slotPtr 0 + 40 + 16) =
        memReadU64 S.slots.sPre.mem (S.slots.slotPtr 0 + 40 + 16) := hW 16 (by decide)
    have h24 : memReadU64 u.mem (S.slots.slotPtr 0 + 40 + 24) =
        memReadU64 S.slots.sPre.mem (S.slots.slotPtr 0 + 40 + 24) := hW 24 (by decide)
    have hEq : memReadPubkey u.mem (S.slots.slotPtr 0 + 40) =
        memReadPubkey S.slots.sPre.mem (S.slots.slotPtr 0 + 40) := by
      unfold memReadPubkey
      rw [h0, h8, h16, h24]
    have hA0 : S.slots.acct ⟨0, by omega⟩ = c.acctOrEmpty pool := congrArg c.acctOrEmpty hK0
    exact hEq.trans ((S.facts 0 (by omega)).owner.trans (hA0.symm ▸ hPoolOwn))
  have hLenV (j : Fin ms.length) :
      v.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
        UInt64.ofNat (S.slots.acct j).data.size := by
    rw [← (S.facts j.val j.isLt).dataLen, ← memReadU64_eq_readU64 (s := v),
      ← memReadU64_eq_readU64 (s := S.slots.sPre)]
    have hInfJ := (S.slots.slot_info (S.nonDup j)).2.1
    have hLoJ := (S.slots.slot_info (S.nonDup j)).1
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hA1 : (S.slots.slotPtr j.val + ABI.accDataLenOffset).toNat = (S.slots.slotPtr j.val).toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    refine word_eq fun k hk => ?_
    have hKNat : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hA2 := u64_add_toNat_noWrap (a := S.slots.slotPtr j.val + ABI.accDataLenOffset)
      (b := UInt64.ofNat k) (by omega)
    exact (hAbove _ (by omega)).symm.trans (hHdrU j _ (by omega) (by omega))
  exact ⟨hHdrU, hKeyU, hOwn0, hLenV⟩

private theorem wd_cpi_priv_bundle
    {dex mkt pool dest mint vault : Pubkey}
    {v u : SvmState} {sp0 sp3 sp4 sp5 sp6 sp7 sp8 sp9 : Ptr}
    (hVHi : v.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wire : CpiInvokeSpec v u
      (withdrawLayout v.stackSp sp3 sp4 sp0 sp5 sp6 sp7 sp8).call
      sp9 ⟨v.stackSp - 736 + 544, 9⟩
      (withdrawLayout v.stackSp sp3 sp4 sp0 sp5 sp6 sp7 sp8).entries
      (withdrawLayout v.stackSp sp3 sp4 sp0 sp5 sp6 sp7 sp8).views)
    (hNdKeys : [dex, mkt, pool, dest, mint, vault, splTokenProgId].Nodup)
    (hPriv : cpiPrivilegesValid u.mem
      ((withdrawLayout v.stackSp sp3 sp4 sp0 sp5 sp6 sp7 sp8).call.inv u) = true)
    (hSlots : ∀ e ∈ withdrawEntries sp3 sp4 sp0 sp5 sp6 sp7 sp8,
      AgaveAuto.CallerSlotConsistent v e.1 (e.2.1 != 0))
    (hK3 : memReadPubkey u.mem
      (expectedCpiInfo v (withdrawLayout v.stackSp sp3 sp4 sp0 sp5 sp6 sp7 sp8).call.infosPtr sp3).keyPtr = dex)
    (hK4 : memReadPubkey u.mem
      (expectedCpiInfo v ((withdrawLayout v.stackSp sp3 sp4 sp0 sp5 sp6 sp7 sp8).call.infosPtr + 56) sp4).keyPtr = mkt)
    (hK0 : memReadPubkey u.mem
      (expectedCpiInfo v
        ((withdrawLayout v.stackSp sp3 sp4 sp0 sp5 sp6 sp7 sp8).call.infosPtr + 56 + 56) sp0).keyPtr = pool)
    (hK5 : memReadPubkey u.mem
      (expectedCpiInfo v
        ((withdrawLayout v.stackSp sp3 sp4 sp0 sp5 sp6 sp7 sp8).call.infosPtr + 56 + 56 + 56) sp5).keyPtr = dest)
    (hK6 : memReadPubkey u.mem
      (expectedCpiInfo v
        ((withdrawLayout v.stackSp sp3 sp4 sp0 sp5 sp6 sp7 sp8).call.infosPtr + 56 + 56 + 56 + 56) sp6).keyPtr =
        mint)
    (hK7 : memReadPubkey u.mem
      (expectedCpiInfo v
        ((withdrawLayout v.stackSp sp3 sp4 sp0 sp5 sp6 sp7 sp8).call.infosPtr +
          56 + 56 + 56 + 56 + 56) sp7).keyPtr = vault)
    (hK8 : memReadPubkey u.mem
      (expectedCpiInfo v
        ((withdrawLayout v.stackSp sp3 sp4 sp0 sp5 sp6 sp7 sp8).call.infosPtr +
          56 + 56 + 56 + 56 + 56 + 56) sp8).keyPtr = splTokenProgId) :
    let L := withdrawLayout v.stackSp sp3 sp4 sp0 sp5 sp6 sp7 sp8
    let inv := L.call.inv u
    let p0 := L.call.infosPtr
    let iDex := expectedCpiInfo v p0 sp3
    let iMkt := expectedCpiInfo v (p0 + 56) sp4
    let iPool := expectedCpiInfo v (p0 + 56 + 56) sp0
    let iDest := expectedCpiInfo v (p0 + 56 + 56 + 56) sp5
    let iVault := expectedCpiInfo v (p0 + 56 + 56 + 56 + 56 + 56) sp7
    [iDex, iMkt, iDest, iVault].all (cpiMetaAllowsWrite u.mem inv) = true ∧
      cpiCalleeIsSigner u.mem inv 2 iPool = true := by
  let L := withdrawLayout v.stackSp sp3 sp4 sp0 sp5 sp6 sp7 sp8
  let inv := L.call.inv u
  let p0 := L.call.infosPtr
  let iDex := expectedCpiInfo v p0 sp3
  let iMkt := expectedCpiInfo v (p0 + 56) sp4
  let iPool := expectedCpiInfo v (p0 + 56 + 56) sp0
  let iDest := expectedCpiInfo v (p0 + 56 + 56 + 56) sp5
  let iMint := expectedCpiInfo v (p0 + 56 + 56 + 56 + 56) sp6
  let iVault := expectedCpiInfo v (p0 + 56 + 56 + 56 + 56 + 56) sp7
  let iTok := expectedCpiInfo v (p0 + 56 + 56 + 56 + 56 + 56 + 56) sp8
  have hInfosList : expectedCpiInfosList v p0 L.views =
      [iDex, iMkt, iPool, iDest, iMint, iVault, iTok] := rfl
  have hInfosEq : inv.infos = [iDex, iMkt, iPool, iDest, iMint, iVault, iTok] :=
    wire.infos.trans hInfosList
  have hResInfos : resolveCpiInfos u.mem inv = some [iDex, iMkt, iPool, iDest, iMint, iVault, iTok] := by
    have hK7Nd : [dex, mkt, pool, dest, mint, vault, splTokenProgId].Nodup := hNdKeys
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hK7Nd
    obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩,
      ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56, _⟩ := hK7Nd
    have hEq (a : CpiAccountInfo) (xs : List CpiAccountInfo) (k : Pubkey)
        (h : memReadPubkey u.mem a.keyPtr = k) :
        resolveKey (cpiInfoKey u.mem) (a :: xs) k = some a := by
      unfold resolveKey
      have hT : @BEq.beq Pubkey instBEqOfDecidableEq (cpiInfoKey u.mem a) k = true :=
        (@beq_iff_eq Pubkey instBEqOfDecidableEq _).mpr h
      simp [hT]
    have hNe (a : CpiAccountInfo) (xs : List CpiAccountInfo) (k : Pubkey)
        (h : memReadPubkey u.mem a.keyPtr ≠ k) :
        resolveKey (cpiInfoKey u.mem) (a :: xs) k = resolveKey (cpiInfoKey u.mem) xs k := by
      unfold resolveKey
      have hF : @BEq.beq Pubkey instBEqOfDecidableEq (cpiInfoKey u.mem a) k = false :=
        (@beq_eq_false_iff_ne Pubkey instBEqOfDecidableEq _).mpr h
      simp [hF]
    have hStep {a : CpiAccountInfo} {k : Pubkey} {ks : List Pubkey} {rs : List CpiAccountInfo}
        (h1 : resolveKey (cpiInfoKey u.mem) (cpiInfoPool inv) k = some a)
        (h2 : resolveKeys (cpiInfoKey u.mem) (cpiInfoPool inv) ks = some rs) :
        resolveKeys (cpiInfoKey u.mem) (cpiInfoPool inv) (k :: ks) = some (a :: rs) := by
      simp [resolveKeys, h1, h2]
    have hPoolEq : cpiInfoPool inv =
        iDex :: iMkt :: iPool :: iDest :: iMint :: iVault :: iTok :: cpiExecSlotInfos inv := by
      rw [cpiInfoPool, hInfosEq]
      rfl
    unfold resolveCpiInfos
    rw [wire.metas]
    simp only [withdrawLayout, metasFirstLayout, withdrawEntries, expectedCpiMetasList, expectedCpiMeta,
      List.map_cons, List.map_nil, cpiMetaKey]
    change resolveKeys (cpiInfoKey u.mem) (cpiInfoPool inv)
      [memReadPubkey u.mem iDex.keyPtr, memReadPubkey u.mem iMkt.keyPtr, memReadPubkey u.mem iPool.keyPtr,
       memReadPubkey u.mem iDest.keyPtr, memReadPubkey u.mem iMint.keyPtr, memReadPubkey u.mem iVault.keyPtr,
       memReadPubkey u.mem iTok.keyPtr] = some [iDex, iMkt, iPool, iDest, iMint, iVault, iTok]
    rw [hK3, hK4, hK0, hK5, hK6, hK7, hK8]
    refine hStep (hPoolEq ▸ hEq _ _ _ hK3) (hStep ?_ (hStep ?_ (hStep ?_ (hStep ?_ (hStep ?_ (hStep ?_ rfl))))))
    · rw [hPoolEq, hNe _ _ _ (hK3.symm ▸ n01)]
      exact hEq _ _ _ hK4
    · rw [hPoolEq, hNe _ _ _ (hK3.symm ▸ n02), hNe _ _ _ (hK4.symm ▸ n12)]
      exact hEq _ _ _ hK0
    · rw [hPoolEq, hNe _ _ _ (hK3.symm ▸ n03), hNe _ _ _ (hK4.symm ▸ n13), hNe _ _ _ (hK0.symm ▸ n23)]
      exact hEq _ _ _ hK5
    · rw [hPoolEq, hNe _ _ _ (hK3.symm ▸ n04), hNe _ _ _ (hK4.symm ▸ n14), hNe _ _ _ (hK0.symm ▸ n24),
        hNe _ _ _ (hK5.symm ▸ n34)]
      exact hEq _ _ _ hK6
    · rw [hPoolEq, hNe _ _ _ (hK3.symm ▸ n05), hNe _ _ _ (hK4.symm ▸ n15), hNe _ _ _ (hK0.symm ▸ n25),
        hNe _ _ _ (hK5.symm ▸ n35), hNe _ _ _ (hK6.symm ▸ n45)]
      exact hEq _ _ _ hK7
    · rw [hPoolEq, hNe _ _ _ (hK3.symm ▸ n06), hNe _ _ _ (hK4.symm ▸ n16), hNe _ _ _ (hK0.symm ▸ n26),
        hNe _ _ _ (hK5.symm ▸ n36), hNe _ _ _ (hK6.symm ▸ n46), hNe _ _ _ (hK7.symm ▸ n56)]
      exact hEq _ _ _ hK8
  have hWr0 : cpiMetaAllowsWrite u.mem inv iDex = true :=
    (CpiCallerTransport.permissions wire hVHi hPriv hResInfos (i := 0) rfl rfl
      (hSlots (sp3, 1, 0) List.mem_cons_self)).1 (by decide)
  have hWr1 : cpiMetaAllowsWrite u.mem inv iMkt = true :=
    (CpiCallerTransport.permissions wire hVHi hPriv hResInfos (i := 1) rfl rfl
      (hSlots (sp4, 1, 0) (List.mem_cons_of_mem _ List.mem_cons_self))).1 (by decide)
  have hWr3 : cpiMetaAllowsWrite u.mem inv iDest = true :=
    (CpiCallerTransport.permissions wire hVHi hPriv hResInfos (i := 3) rfl rfl
      (hSlots (sp5, 1, 0) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))).1 (by decide)
  have hWr5 : cpiMetaAllowsWrite u.mem inv iVault = true :=
    (CpiCallerTransport.permissions wire hVHi hPriv hResInfos (i := 5) rfl rfl
      (hSlots (sp7, 1, 0) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))))).1 (by decide)
  have hSg2Allow : cpiMetaAllowsSign u.mem inv iPool = true :=
    (CpiCallerTransport.permissions wire hVHi hPriv hResInfos (i := 2) rfl rfl
      (hSlots (sp0, 0, 1) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).2 (by decide)
  have hSg2 : cpiCalleeIsSigner u.mem inv 2 iPool = true := by
    unfold cpiMetaAllowsSign at hSg2Allow
    unfold cpiCalleeIsSigner
    cases hBad : (inv.metasLen == 0 || inv.metasPtr == 0) with
    | true => simp [hBad] at hSg2Allow
    | false =>
      simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hSg2Allow ⊢
      have hM2 : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat)[2]? =
          some (expectedCpiMeta sp0 0 1) := by
        rw [wire.metas]
        rfl
      rw [hM2]
      have hEq : memEq32 u.mem iPool.keyPtr (expectedCpiMeta sp0 0 1).pubkeyPtr = true :=
        (memEq32_iff_memReadPubkey ..).mpr rfl
      simpa only [hEq, Bool.true_and] using hSg2Allow
  have hAll : [iDex, iMkt, iDest, iVault].all (cpiMetaAllowsWrite u.mem inv) = true := by
    simp only [List.all_cons, List.all_nil, Bool.and_true, hWr0, hWr1, hWr3, hWr5]
  exact ⟨hAll, hSg2⟩

/-- Invoke conditional `CoreAccepts` from a `CpiInvokeSpec` over `withdrawLayout`, discharging all
    metadata, `CpiInfosClean`, and 7-slot `CpiInfoMatches` obligations cleanly. -/
theorem wd_cpi_core_accepts_call {c : Chain}
    {pid pool receipt owner dex mkt dest mint vault core : Pubkey}
    {ms : List TxAccMeta} {ix : ByteArray} {cpi : VerifyCpiHandler} {pay : UInt64}
    (S : LocalTxSetup c ms [owner] ix pid)
    (hMs : ms = Audit.withdrawMetas pool receipt owner dex mkt dest mint vault splTokenProgId core)
    (hPool : PoolBound c pid pool core dex mkt mint)
    (hRec : RecBound c pid receipt pool owner)
    (hPayPos : 0 < pay)
    (hCorePre : CoreWithdrawPre c pool dex mkt dest mint vault core pay)
    (hCoreAcc : CoreAccepts c pid pool dex mkt dest mint vault core pay cpi)
    {v u : SvmState}
    (hVHi : v.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hFrameSV : memEqOutside v.mem S.slots.sPre.mem
      (fun x => x.toNat < STACK_MEM_HI.toNat ∨
        (inSpan (S.slots.dataPtr 1) InsRecOff.size x ∨
          inSpan (S.slots.dataPtr 0 + InsPoolOff.totalShares) 8 x)))
    (wire : CpiInvokeSpec v u
      (withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call
      (S.slots.slotPtr 9) ⟨v.stackSp - 736 + 544, 9⟩
      (withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).entries
      (withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).views)
    (hProgKey : memReadPubkey u.mem
      ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u).progKeyPtr = core)
    (hOpByte : u.mem
      ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u).dataPtr =
      poolWithdrawOp (InsPoolView.readBytes (c.acctOrEmpty pool).data).kind)
    (hAmtWord : memReadU64 u.mem
      (((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u).dataPtr + 1) = pay)
    (hPriv : cpiPrivilegesValid u.mem
      ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u) = true)
    (hSelfLens : cpiDataLensValid u.mem u.mem
      ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u)
      (cpiActiveInfos u.mem
        ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
          (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u)) = true)
    (hInfoSelf : ∀ info ∈
      ((withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
        (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)).call.inv u).infos,
      memReadU64 u.mem (info.infoPtr + 16) = info.dataLen)
    (hSlotOk : ∀ j : Fin ms.length,
      memReadU64 u.mem (S.slots.slotPtr j.val + ABI.accLamportsOffset + 8) =
        v.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) ∧
      v.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (hSlots : ∀ e ∈ withdrawEntries (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
      (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8),
      AgaveAuto.CallerSlotConsistent v e.1 (e.2.1 != 0))
    (hTxAlloc : u.txDataAllocated ≤ MAX_TX_DATA_ALLOC) :
    let L := withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
      (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)
    let inv := L.call.inv u
    let p0 := L.call.infosPtr
    let iDex := expectedCpiInfo v p0 (S.slots.slotPtr 3)
    let iMkt := expectedCpiInfo v (p0 + 56) (S.slots.slotPtr 4)
    let iDest := expectedCpiInfo v (p0 + 56 + 56 + 56) (S.slots.slotPtr 5)
    let iVault := expectedCpiInfo v (p0 + 56 + 56 + 56 + 56 + 56) (S.slots.slotPtr 7)
    let kind := (InsPoolView.readBytes (c.acctOrEmpty pool).data).kind
    let cashOff := if kind == 0 then MktOff.insurance else MktOff.buffer
    let totOff := if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer
    let res := cpi u.mem inv
    res.1 = 0 ∧ cpiDataLensValid u.mem res.2 inv (cpiActiveInfos u.mem inv) = true ∧
    cpiCommittedWritebackOk u.mem res.2 inv = true ∧
    cpiTotalDataIncrease u.mem res.2 inv (cpiActiveInfos u.mem inv) ≤ MAX_TX_DATA_ALLOC ∧
    CpiBalOk res.2 iDest 64 165 (c.acctOrEmpty dest).lamports ((c.acctOrEmpty dest).splAmount + pay) ∧
    CpiBalOk res.2 iVault 64 165 (c.acctOrEmpty vault).lamports ((c.acctOrEmpty vault).splAmount - pay) ∧
    CpiBalOk res.2 iMkt cashOff Market.size (c.acctOrEmpty mkt).lamports
      (byteArrayReadU64 (c.acctOrEmpty mkt).data cashOff.toNat - pay) ∧
    CpiBalOk res.2 iDex totOff Dex.size (c.acctOrEmpty dex).lamports
      (byteArrayReadU64 (c.acctOrEmpty dex).data totOff.toNat - pay) ∧
    memReadU64 res.2 (iDex.dataPtr + DexOff.vaultBalance) =
      (Dex.readBytes (c.acctOrEmpty dex).data).vaultBalance - pay := by
  have hMsLen : ms.length = 10 := by
    rw [hMs]
    rfl
  have hKeys : (ms[0]'(by omega)).key = pool ∧ (ms[1]'(by omega)).key = receipt ∧
      (ms[2]'(by omega)).key = owner ∧ (ms[3]'(by omega)).key = dex ∧
      (ms[4]'(by omega)).key = mkt ∧ (ms[5]'(by omega)).key = dest ∧
      (ms[6]'(by omega)).key = mint ∧ (ms[7]'(by omega)).key = vault ∧
      (ms[8]'(by omega)).key = splTokenProgId ∧ (ms[9]'(by omega)).key = core := by
    subst hMs
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hPoolSz0 : InsPoolOff.size.toNat ≤ (S.slots.acct ⟨0, by omega⟩).data.size := by
    change InsPoolOff.size.toNat ≤ (c.acctOrEmpty (ms[0]'(by omega)).key).data.size
    rw [hKeys.1]
    exact hPool.2.1
  have hRecSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = InsRecOff.size.toNat := by
    change (c.acctOrEmpty (ms[1]'(by omega)).key).data.size = InsRecOff.size.toNat
    rw [hKeys.2.1]
    exact hRec.2.1
  obtain ⟨hHdrU, hKeyU, hOwn0, hLenV⟩ := wd_cpi_hdr_facts
    S hMsLen hKeys.1 hPoolSz0 hRecSz1 hPool.1 hVHi wire.above hFrameSV
  let L := withdrawLayout v.stackSp (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 0)
    (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)
  let inv := L.call.inv u
  have hMetLen : inv.metasLen = 7 := by
    have hL := congrArg List.length wire.metas
    have hDecLen : ∀ (m : UInt64 → UInt8) (p : Ptr) (n : Nat), (decodeCpiMetas m p n).length = n := by
      intro m p n
      induction n generalizing p with
      | zero => rfl
      | succ n ih =>
        unfold decodeCpiMetas
        simp [ih]
    rw [hDecLen] at hL
    have hExp : (expectedCpiMetasList L.entries).length = 7 := rfl
    rw [hExp] at hL
    exact UInt64.toNat_inj.mp hL
  have hMetasOk : CoreWithdrawMetasOk u.mem inv dex mkt pool dest mint vault := by
    refine ⟨hMetLen, ?_⟩
    have hM := wire.metas
    rw [hMetLen] at hM
    change decodeCpiMetas u.mem inv.metasPtr 7 = expectedCpiMetasList L.entries at hM
    rw [hM]
    dsimp only [L, withdrawLayout, metasFirstLayout, withdrawEntries, expectedCpiMetasList,
      expectedCpiMeta, AccountView.keyPtr, ABI.accKeyOffset]
    simp only [List.map_cons, List.map_nil]
    have hK3 : memReadPubkey u.mem (S.slots.slotPtr 3 + 8) = dex :=
      (hKeyU ⟨3, by omega⟩).trans hKeys.2.2.2.1
    have hK4 : memReadPubkey u.mem (S.slots.slotPtr 4 + 8) = mkt :=
      (hKeyU ⟨4, by omega⟩).trans hKeys.2.2.2.2.1
    have hK0 : memReadPubkey u.mem (S.slots.slotPtr 0 + 8) = pool :=
      (hKeyU ⟨0, by omega⟩).trans hKeys.1
    have hK5 : memReadPubkey u.mem (S.slots.slotPtr 5 + 8) = dest :=
      (hKeyU ⟨5, by omega⟩).trans hKeys.2.2.2.2.2.1
    have hK6 : memReadPubkey u.mem (S.slots.slotPtr 6 + 8) = mint :=
      (hKeyU ⟨6, by omega⟩).trans hKeys.2.2.2.2.2.2.1
    have hK7 : memReadPubkey u.mem (S.slots.slotPtr 7 + 8) = vault :=
      (hKeyU ⟨7, by omega⟩).trans hKeys.2.2.2.2.2.2.2.1
    have hK8 : memReadPubkey u.mem (S.slots.slotPtr 8 + 8) = splTokenProgId :=
      (hKeyU ⟨8, by omega⟩).trans hKeys.2.2.2.2.2.2.2.2.1
    rw [hK3, hK4, hK0, hK5, hK6, hK7, hK8]
    rfl
  have hNdKeys : [dex, mkt, pool, dest, mint, vault, splTokenProgId].Nodup := by
    have hNd := S.keys
    rw [hMs] at hNd
    simp only [Audit.withdrawMetas, Audit.depositMetas, List.map_cons, List.map_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true] at hNd ⊢
    obtain ⟨⟨_, _, h03, h04, h05, h06, h07, h08, _⟩, _, _,
      ⟨h34, h35, h36, h37, h38, _⟩, ⟨h45, h46, h47, h48, _⟩,
      ⟨h56, h57, h58, _⟩, ⟨h67, h68, _⟩, ⟨h78, _⟩, _⟩ := hNd
    exact ⟨⟨h34, Ne.symm h03, h35, h36, h37, h38⟩, ⟨Ne.symm h04, h45, h46, h47, h48⟩,
      ⟨h05, h06, h07, h08⟩, ⟨h56, h57, h58⟩, ⟨h67, h68⟩, ⟨h78, not_false⟩⟩
  have hJsNd : ([⟨3, by omega⟩, ⟨4, by omega⟩, ⟨0, by omega⟩, ⟨5, by omega⟩,
      ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩] : List (Fin ms.length)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, Fin.mk.injEq]
    decide
  have hMarkU : ∀ j : Fin ms.length, u.mem (S.slots.slotPtr j.val) = ABI.nonDupMarker := fun j =>
    (hHdrU j _ (Nat.le_refl _) (by omega)).trans (S.facts j.val j.isLt).marker
  have hClean : CpiInfosClean u.mem (expectedCpiInfosList v L.call.infosPtr L.views) := by
    refine cpiInfosClean_of_slots S (base := L.call.infosPtr)
      (js := [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨0, by omega⟩, ⟨5, by omega⟩,
        ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩])
      rfl (by
        have hEnd := wire.infosEnd
        simp only [L, withdrawLayout, metasFirstLayout, List.length_cons, List.length_nil] at hEnd ⊢
        omega)
      hJsNd hMarkU ?_
    rintro ⟨k, hk⟩
    have hL3 := hLenV ⟨3, by omega⟩
    have hL4 := hLenV ⟨4, by omega⟩
    have hL0 := hLenV ⟨0, by omega⟩
    have hL5 := hLenV ⟨5, by omega⟩
    have hL6 := hLenV ⟨6, by omega⟩
    have hL7 := hLenV ⟨7, by omega⟩
    have hL8 := hLenV ⟨8, by omega⟩
    have hk7 : k < 7 := hk
    have hCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨add56_0 L.call.infosPtr, rfl, rfl, rfl, rfl, hL3⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, hL4⟩
    · exact ⟨add56_2 L.call.infosPtr, rfl, rfl, rfl, rfl, hL0⟩
    · exact ⟨add56_3 L.call.infosPtr, rfl, rfl, rfl, rfl, hL5⟩
    · exact ⟨add56_4 L.call.infosPtr, rfl, rfl, rfl, rfl, hL6⟩
    · exact ⟨add56_5 L.call.infosPtr, rfl, rfl, rfl, rfl, hL7⟩
    · exact ⟨add56_6 L.call.infosPtr, rfl, rfl, rfl, rfl, hL8⟩
  let p0 := L.call.infosPtr
  let iDex := expectedCpiInfo v p0 (S.slots.slotPtr 3)
  let iMkt := expectedCpiInfo v (p0 + 56) (S.slots.slotPtr 4)
  let iPool := expectedCpiInfo v (p0 + 56 + 56) (S.slots.slotPtr 0)
  let iDest := expectedCpiInfo v (p0 + 56 + 56 + 56) (S.slots.slotPtr 5)
  let iMint := expectedCpiInfo v (p0 + 56 + 56 + 56 + 56) (S.slots.slotPtr 6)
  let iVault := expectedCpiInfo v (p0 + 56 + 56 + 56 + 56 + 56) (S.slots.slotPtr 7)
  let iTok := expectedCpiInfo v (p0 + 56 + 56 + 56 + 56 + 56 + 56) (S.slots.slotPtr 8)
  have hInfosList : expectedCpiInfosList v p0 L.views =
      [iDex, iMkt, iPool, iDest, iMint, iVault, iTok] := rfl
  have hInfosEq : inv.infos = [iDex, iMkt, iPool, iDest, iMint, iVault, iTok] :=
    wire.infos.trans hInfosList
  have hClean' : CpiInfosClean u.mem [iDex, iMkt, iPool, iDest, iMint, iVault, iTok] :=
    hInfosList ▸ hClean
  have hS3 : memReadU64 u.mem (iDex.infoPtr + 16) = iDex.dataLen :=
    hInfoSelf iDex (hInfosEq.symm ▸ List.mem_cons_self)
  have hS4 : memReadU64 u.mem (iMkt.infoPtr + 16) = iMkt.dataLen :=
    hInfoSelf iMkt (hInfosEq.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  have hS0 : memReadU64 u.mem (iPool.infoPtr + 16) = iPool.dataLen :=
    hInfoSelf iPool (hInfosEq.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hS5 : memReadU64 u.mem (iDest.infoPtr + 16) = iDest.dataLen :=
    hInfoSelf iDest (hInfosEq.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hS6 : memReadU64 u.mem (iMint.infoPtr + 16) = iMint.dataLen :=
    hInfoSelf iMint (hInfosEq.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hS7 : memReadU64 u.mem (iVault.infoPtr + 16) = iVault.dataLen :=
    hInfoSelf iVault (hInfosEq.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have hS8 : memReadU64 u.mem (iTok.infoPtr + 16) = iTok.dataLen :=
    hInfoSelf iTok (hInfosEq.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))))
  have hM3 : CpiInfoMatches u.mem iDex dex (c.acctOrEmpty dex) :=
    wd_cpi_info_matches_untouched S (by omega) hRecSz1 hPoolSz0 ⟨3, by omega⟩ (show 2 ≤ 3 by decide)
      hKeys.2.2.2.1 hVHi wire.above hFrameSV hS3
  have hM4 : CpiInfoMatches u.mem iMkt mkt (c.acctOrEmpty mkt) :=
    wd_cpi_info_matches_untouched S (by omega) hRecSz1 hPoolSz0 ⟨4, by omega⟩ (show 2 ≤ 4 by decide)
      hKeys.2.2.2.2.1 hVHi wire.above hFrameSV hS4
  have hM5 : CpiInfoMatches u.mem iDest dest (c.acctOrEmpty dest) :=
    wd_cpi_info_matches_untouched S (by omega) hRecSz1 hPoolSz0 ⟨5, by omega⟩ (show 2 ≤ 5 by decide)
      hKeys.2.2.2.2.2.1 hVHi wire.above hFrameSV hS5
  have hM6 : CpiInfoMatches u.mem iMint mint (c.acctOrEmpty mint) :=
    wd_cpi_info_matches_untouched S (by omega) hRecSz1 hPoolSz0 ⟨6, by omega⟩ (show 2 ≤ 6 by decide)
      hKeys.2.2.2.2.2.2.1 hVHi wire.above hFrameSV hS6
  have hM7 : CpiInfoMatches u.mem iVault vault (c.acctOrEmpty vault) :=
    wd_cpi_info_matches_untouched S (by omega) hRecSz1 hPoolSz0 ⟨7, by omega⟩ (show 2 ≤ 7 by decide)
      hKeys.2.2.2.2.2.2.2.1 hVHi wire.above hFrameSV hS7
  have hM8 : CpiInfoMatches u.mem iTok splTokenProgId (c.acctOrEmpty splTokenProgId) :=
    wd_cpi_info_matches_untouched S (by omega) hRecSz1 hPoolSz0 ⟨8, by omega⟩ (show 2 ≤ 8 by decide)
      hKeys.2.2.2.2.2.2.2.2.1 hVHi wire.above hFrameSV hS8
  have hPrivBundle := wd_cpi_priv_bundle hVHi wire hNdKeys hPriv hSlots
    hM3.1 hM4.1 ((hKeyU ⟨0, by omega⟩).trans hKeys.1) hM5.1 hM6.1 hM7.1 hM8.1
  exact hCoreAcc hPayPos hCorePre u.mem inv iDex iMkt iPool iDest iMint iVault iTok
    hInfosEq hMetasOk hNdKeys hClean' hProgKey wire.dataLen hOpByte hAmtWord hPriv hSelfLens
    hTxAlloc hPrivBundle
    hM3 hM4 ⟨(hKeyU ⟨0, by omega⟩).trans hKeys.1, hOwn0, (hSlotOk ⟨0, by omega⟩).2, hS0,
      (hSlotOk ⟨0, by omega⟩).1⟩
    hM5 hM6 hM7 hM8 (hSlotOk ⟨8, by omega⟩).2

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
