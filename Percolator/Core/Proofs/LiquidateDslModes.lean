import Percolator.Core.Proofs.LiquidateDsl
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Core.Proofs.LiquidateDslModes

Kernel-pure Mode 0, Mode 1, and Guard-Rejection promises over compiled `Percolator.Core.dispatch`
(`Impl.handleLiquidateDsl`):
- `liquidateRejectsInvalid_proved : LiquidateRejectsInvalid`
- `liquidateMode0BankruptcySafety_proved : LiquidateMode0BankruptcySafety`
- `liquidateMode1TakeoverAndPartial_proved : LiquidateMode1TakeoverAndPartial`
-/
namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Math
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.MathSpecs (StackStep StackRoom)
open LeanSVM.Verify.SymExec
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs
  (PFrame Ctx DexOp DexTrace DexStep bucketSum legLayout findLegLoop_spec FirstRes
   proportionalOiForRawU64_spec)
open Percolator.Verify.PromiseCoreKernelFootprints
  (closeSingleLegSide_foot deriveAdlU64_foot freeLegIfEmpty_foot findOrAllocLegSlot_foot
   requirePortfolioIm_foot syncLegMargins_foot wspan_range wspan_off wspan_leg Rec BankruptW)
open Percolator.Verify.PromiseCoreWaveHandlersTrade (DM settle_dm)
open Percolator.Verify.PromiseCoreWaveHandlersLiqFee (others)
open Percolator.Core.Proofs.LiqHelpers

/-! ### 1. Shared Commit Readback & Slot 7-8 Helpers -/

theorem wspan_sub_off {m off base : Ptr} {k tot : Nat} {x : Ptr}
    (h1 : off.toNat + k < 2 ^ 64) (h2 : base.toNat + tot < 2 ^ 64)
    (hLo : base.toNat ≤ off.toNat) (hHi : off.toNat + k ≤ base.toNat + tot)
    (hW : WSpan (m + off) k x) : WSpan (m + base) tot x := by
  have hx := (wspan_off (m := m) (c := off) (k := k) (x := x) (Nat.le_of_lt h1)).mp hW
  exact (wspan_off (m := m) (c := base) (k := tot) (x := x) (Nat.le_of_lt h2)).mpr ⟨by omega, by omega⟩

private theorem proportionalOiForRawU64_foot {rawClose oiSide rawSide r : UInt64} {s t : SvmState}
    (hr : 8 ≤ s.stackSp.toNat) (h : proportionalOiForRawU64 rawClose oiSide rawSide s = .ok r t) :
    SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  open Percolator.Verify.PromiseCoreKernelFootprints in
  foot_run h unfolding proportionalOiForRawU64 using []

private theorem slot_hdr_unchanged {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {sPost : SvmState}
    {dirtyData : List Nat} {j : Fin n} (hNd : b.nonDup j = true) (hNot53 : j.val ∉ ([5, 3] : List Nat))
    (hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ b.inDirtyDataSlots dirtyData x → ¬ b.inDirtySlots [5, 3] x → sPost.mem x = b.sPre.mem x)
    {x : Ptr} (hx : inSpanNat (b.slotPtr j.val) 88 x) :
    sPost.mem x = b.sPre.mem x := by
  have hInfo := b.slot_info hNd
  have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by
    unfold inSpanNat at hx
    have := hInfo.1
    omega
  have hjLt : j.val < ms.length := Nat.lt_of_lt_of_le j.isLt b.hLen
  have hInFullJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j.val)
      (c.acctOrEmpty (ms[j.val]'hjLt).key).data.size x := by
    have hEqSlot : accPtr ACC_MEM_LO (txAccSpecs c ms sg) j.val = b.slotPtr j.val := rfl
    have hEqSz : (c.acctOrEmpty (ms[j.val]'hjLt).key).data.size = (b.acct j).data.size := rfl
    unfold inSlotFull
    rw [hEqSlot, hEqSz]
    unfold inSpanNat at hx
    exact ⟨by omega, by omega⟩
  refine hFr x hLo ?_ ?_
  · rintro ⟨i, _, hNdI, hInData⟩
    by_cases hEq : i = j
    · subst hEq
      have hP88 : (b.slotPtr i.val + 88).toNat = (b.slotPtr i.val).toNat + 88 := by
        have h88 : (88 : UInt64).toNat = 88 := rfl
        have := hInfo.2.1
        exact u64_add_toNat_noWrap (by omega)
      unfold inSpanNat at hx hInData
      change (b.slotPtr i.val + 88).toNat ≤ x.toNat ∧
        x.toNat < (b.slotPtr i.val + 88).toNat + ((b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat) at hInData
      omega
    · have hiLt : i.val < ms.length := Nat.lt_of_lt_of_le i.isLt b.hLen
      have hInfoI := b.slot_info hNdI
      have hP88I : (b.slotPtr i.val + 88).toNat = (b.slotPtr i.val).toNat + 88 := by
        have h88 : (88 : UInt64).toNat = 88 := rfl
        have := hInfoI.2.1
        exact u64_add_toNat_noWrap (by omega)
      have hInFullI : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i.val)
          (c.acctOrEmpty (ms[i.val]'hiLt).key).data.size x := by
        have hEqSlot : accPtr ACC_MEM_LO (txAccSpecs c ms sg) i.val = b.slotPtr i.val := rfl
        have hEqSz : (c.acctOrEmpty (ms[i.val]'hiLt).key).data.size = (b.acct i).data.size := rfl
        unfold inSlotFull
        rw [hEqSlot, hEqSz]
        unfold inSpanNat at hInData
        have hD : b.dataPtr i.val = b.slotPtr i.val + 88 := rfl
        rw [hD, hP88I] at hInData
        exact ⟨by omega, by omega⟩
      exact inSlotFull_disjoint_of_ne c ms sg ix pid b.hB hiLt hjLt (fun h => hEq (Fin.ext h))
        (b.hNonDup i hNdI) (b.hNonDup j hNd) hInFullJ hInFullI
  · rintro ⟨i, hiM, hNdI, hInSlot⟩
    have hiLt : i.val < ms.length := Nat.lt_of_lt_of_le i.isLt b.hLen
    have hNe : i.val ≠ j.val := fun e => hNot53 (e ▸ hiM)
    exact inSlotFull_disjoint_of_ne c ms sg ix pid b.hB hiLt hjLt hNe
      (b.hNonDup i hNdI) (b.hNonDup j hNd) hInFullJ hInSlot

theorem commit_slot_readback {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {sPost : SvmState}
    {dirtyData : List Nat} {j : Fin n} (hNd : b.nonDup j = true) (hNot53 : j.val ∉ ([5, 3] : List Nat))
    (hWrt : metaIsWritable ms (b.key j) = true) (hLive : Live c ms)
    (hPosSz : 0 < (b.acct j).data.size)
    (hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ b.inDirtyDataSlots dirtyData x → ¬ b.inDirtySlots [5, 3] x → sPost.mem x = b.sPre.mem x) :
    ∃ a', (commitTx c ms sg sPost).accts (b.key j) = some a' ∧
      a'.data.size = (b.acct j).data.size ∧
      (∀ i : Nat, i < (b.acct j).data.size →
        byteArrayRead a'.data i = sPost.mem (b.dataPtr j.val + UInt64.ofNat i)) ∧
      (∀ off : Nat, off + 2 ≤ (b.acct j).data.size →
        byteArrayReadU16 a'.data off = sPost.readU16 (b.dataPtr j.val + UInt64.ofNat off)) ∧
      (∀ off : Nat, off + 4 ≤ (b.acct j).data.size →
        byteArrayReadU32 a'.data off = sPost.readU32 (b.dataPtr j.val + UInt64.ofNat off)) ∧
      (∀ off : Nat, off + 8 ≤ (b.acct j).data.size →
        byteArrayReadU64 a'.data off = sPost.readU64 (b.dataPtr j.val + UInt64.ofNat off)) ∧
      (∀ off : Nat, off + 32 ≤ (b.acct j).data.size →
        byteArrayReadPubkey a'.data off = readPubkey sPost (b.dataPtr j.val + UInt64.ofNat off)) := by
  have hjLt : j.val < ms.length := Nat.lt_of_lt_of_le j.isLt b.hLen
  have hOldEx : ∃ old, c.accts (b.key j) = some old ∧ old = b.acct j := by
    cases hLk : c.accts (b.key j) with
    | none =>
      have hEmp : (b.acct j).data.size = 0 := by
        change (c.acctOrEmpty (b.key j)).data.size = 0
        unfold Chain.acctOrEmpty
        rw [hLk]
        rfl
      omega
    | some old =>
      refine ⟨old, rfl, ?_⟩
      change old = c.acctOrEmpty (b.key j)
      unfold Chain.acctOrEmpty
      rw [hLk]
  obtain ⟨old, hOld, hOldEq⟩ := hOldEx
  have hInfo := b.slot_info hNd
  have hLamNz0 : old.lamports ≠ 0 := hLive (b.key j) hWrt old hOld
  have hLamNz : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j.val + ABI.accLamportsOffset) ≠ 0 := by
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have hAdd : (b.slotPtr j.val + ABI.accLamportsOffset).toNat = (b.slotPtr j.val).toNat + 72 :=
      u64_add_toNat_noWrap (by have := hInfo.2.1
                               omega)
    have hEqLam : sPost.readU64 (b.slotPtr j.val + ABI.accLamportsOffset) =
        b.sPre.readU64 (b.slotPtr j.val + ABI.accLamportsOffset) :=
      readU64_eq_of_mem_agree (by have := hInfo.2.1
                                  omega) fun x hx =>
        slot_hdr_unchanged b hNd hNot53 hFr (by
          unfold inSpanNat at hx ⊢
          omega)
    have hPreLam : b.sPre.readU64 (b.slotPtr j.val + ABI.accLamportsOffset) = old.lamports := by
      have h1 := hInfo.2.2.2.2.2.1
      rw [hOldEq]
      exact h1
    change sPost.readU64 (b.slotPtr j.val + ABI.accLamportsOffset) ≠ 0
    rw [hEqLam, hPreLam]
    exact hLamNz0
  have hOwnUnch : ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j.val + 40) 32 x →
      sPost.mem x = (serializeTx c ms sg ix pid).mem x := fun x hx => by
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have hAdd : (b.slotPtr j.val + 40).toNat = (b.slotPtr j.val).toNat + 40 :=
      u64_add_toNat_noWrap (by have := hInfo.2.1
                               omega)
    exact slot_hdr_unchanged b hNd hNot53 hFr (by
      unfold inSpanNat at hx ⊢
      change (b.slotPtr j.val + 40).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr j.val + 40).toNat + 32 at hx
      omega)
  have hLenUnch : ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j.val + 80) 8 x →
      sPost.mem x = (serializeTx c ms sg ix pid).mem x := fun x hx => by
    have h80 : (80 : UInt64).toNat = 80 := rfl
    have hAdd : (b.slotPtr j.val + 80).toNat = (b.slotPtr j.val).toNat + 80 :=
      u64_add_toNat_noWrap (by have := hInfo.2.1
                               omega)
    exact slot_hdr_unchanged b hNd hNot53 hFr (by
      unfold inSpanNat at hx ⊢
      change (b.slotPtr j.val + 80).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr j.val + 80).toNat + 8 at hx
      omega)
  obtain ⟨a', hAcc, _, hSz, _, hR1, hR2, hR4, hR8, hR32⟩ :=
    commitTx_writable_slot_read c ms sg ix pid sPost (b.key j) old b.hB hOld j.val hjLt rfl
      (b.hNonDup j hNd) hWrt hLamNz hOwnUnch hLenUnch
  subst hOldEq
  exact ⟨a', hAcc, hSz, hR1, hR2, hR4, hR8, hR32⟩

theorem dex_readBytes_eq_read {s : SvmState} {p : Ptr} {d : ByteArray}
    (hSz : d.size = Dex.size.toNat)
    (h1 : ∀ i < d.size, byteArrayRead d i = s.mem (p + UInt64.ofNat i))
    (h4 : ∀ off, off + 4 ≤ d.size → byteArrayReadU32 d off = s.readU32 (p + UInt64.ofNat off))
    (h8 : ∀ off, off + 8 ≤ d.size → byteArrayReadU64 d off = s.readU64 (p + UInt64.ofNat off))
    (h32 : ∀ off, off + 32 ≤ d.size → byteArrayReadPubkey d off = readPubkey s (p + UInt64.ofNat off)) :
    Dex.readBytes d = Dex.read s p := by
  have h136 : d.size = 136 := hSz.trans (by decide)
  have r1 (off : UInt64) (h : off.toNat < 136) : byteArrayRead d off.toNat = s.readU8 (p + off) := by
    rw [h1 off.toNat (h136 ▸ h), UInt64.ofNat_toNat]
    rfl
  have r4 (off : UInt64) (h : off.toNat + 4 ≤ 136) : byteArrayReadU32 d off.toNat = s.readU32 (p + off) := by
    rw [h4 off.toNat (h136 ▸ h), UInt64.ofNat_toNat]
  have r8 (off : UInt64) (h : off.toNat + 8 ≤ 136) : byteArrayReadU64 d off.toNat = s.readU64 (p + off) := by
    rw [h8 off.toNat (h136 ▸ h), UInt64.ofNat_toNat]
  have r32 (off : UInt64) (h : off.toNat + 32 ≤ 136) : byteArrayReadPubkey d off.toNat = readPubkey s (p + off) := by
    rw [h32 off.toNat (h136 ▸ h), UInt64.ofNat_toNat]
  unfold Dex.readBytes Dex.read
  congr 1
  all_goals first
    | exact r1 _ (by decide)
    | exact r4 _ (by decide)
    | exact r8 _ (by decide)
    | exact r32 _ (by decide)

theorem mkt_readBytes_eq_read {s : SvmState} {p : Ptr} {d : ByteArray}
    (hSz : d.size = Market.size.toNat)
    (h1 : ∀ i < d.size, byteArrayRead d i = s.mem (p + UInt64.ofNat i))
    (h2 : ∀ off, off + 2 ≤ d.size → byteArrayReadU16 d off = s.readU16 (p + UInt64.ofNat off))
    (h4 : ∀ off, off + 4 ≤ d.size → byteArrayReadU32 d off = s.readU32 (p + UInt64.ofNat off))
    (h8 : ∀ off, off + 8 ≤ d.size → byteArrayReadU64 d off = s.readU64 (p + UInt64.ofNat off))
    (h32 : ∀ off, off + 32 ≤ d.size → byteArrayReadPubkey d off = readPubkey s (p + UInt64.ofNat off)) :
    Market.readBytes d = Market.read s p := by
  have h464 : d.size = 464 := hSz.trans (by decide)
  have r1 (off : UInt64) (h : off.toNat < 464) : byteArrayRead d off.toNat = s.readU8 (p + off) := by
    rw [h1 off.toNat (h464 ▸ h), UInt64.ofNat_toNat]
    rfl
  have r2 (off : UInt64) (h : off.toNat + 2 ≤ 464) : byteArrayReadU16 d off.toNat = s.readU16 (p + off) := by
    rw [h2 off.toNat (h464 ▸ h), UInt64.ofNat_toNat]
  have r4 (off : UInt64) (h : off.toNat + 4 ≤ 464) : byteArrayReadU32 d off.toNat = s.readU32 (p + off) := by
    rw [h4 off.toNat (h464 ▸ h), UInt64.ofNat_toNat]
  have r8 (off : UInt64) (h : off.toNat + 8 ≤ 464) : byteArrayReadU64 d off.toNat = s.readU64 (p + off) := by
    rw [h8 off.toNat (h464 ▸ h), UInt64.ofNat_toNat]
  have r32 (off : UInt64) (h : off.toNat + 32 ≤ 464) : byteArrayReadPubkey d off.toNat = readPubkey s (p + off) := by
    rw [h32 off.toNat (h464 ▸ h), UInt64.ofNat_toNat]
  unfold Market.readBytes Market.read
  congr 1
  all_goals first
    | exact r1 _ (by decide)
    | exact r2 _ (by decide)
    | exact r4 _ (by decide)
    | exact r8 _ (by decide)
    | exact r32 _ (by decide)

theorem pfl_readBytes_eq_read {s : SvmState} {p : Ptr} {d : ByteArray}
    (hSz : d.size = PflOff.size.toNat)
    (h1 : ∀ i < d.size, byteArrayRead d i = s.mem (p + UInt64.ofNat i))
    (h4 : ∀ off, off + 4 ≤ d.size → byteArrayReadU32 d off = s.readU32 (p + UInt64.ofNat off))
    (h8 : ∀ off, off + 8 ≤ d.size → byteArrayReadU64 d off = s.readU64 (p + UInt64.ofNat off))
    (h32 : ∀ off, off + 32 ≤ d.size → byteArrayReadPubkey d off = readPubkey s (p + UInt64.ofNat off)) :
    PortfolioHeader.readBytes d = PortfolioHeader.read s p := by
  have h976 : d.size = 976 := hSz.trans (by decide)
  have r1 (off : UInt64) (h : off.toNat < 976) : byteArrayRead d off.toNat = s.readU8 (p + off) := by
    rw [h1 off.toNat (h976 ▸ h), UInt64.ofNat_toNat]
    rfl
  have r4 (off : UInt64) (h : off.toNat + 4 ≤ 976) : byteArrayReadU32 d off.toNat = s.readU32 (p + off) := by
    rw [h4 off.toNat (h976 ▸ h), UInt64.ofNat_toNat]
  have r8 (off : UInt64) (h : off.toNat + 8 ≤ 976) : byteArrayReadU64 d off.toNat = s.readU64 (p + off) := by
    rw [h8 off.toNat (h976 ▸ h), UInt64.ofNat_toNat]
  have r32 (off : UInt64) (h : off.toNat + 32 ≤ 976) : byteArrayReadPubkey d off.toNat = readPubkey s (p + off) := by
    rw [h32 off.toNat (h976 ▸ h), UInt64.ofNat_toNat]
  unfold PortfolioHeader.readBytes PortfolioHeader.read
  congr 1
  all_goals first
    | exact r1 _ (by decide)
    | exact r4 _ (by decide)
    | exact r8 _ (by decide)
    | exact r32 _ (by decide)

theorem nodup_isDup_false {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    (hNodup : (ms.map TxAccMeta.key).Nodup) {j : Nat} (hj : j < ms.length) :
    ((txAccSpecs c ms sg)[j]'(by rw [txAccSpecs_length]
                                 exact hj)).isDup = false :=
  ChainLiveness.txAccSpecs_all_nonDup_of_nodup c ms sg hNodup j hj

theorem freeLegIfEmpty_no_change {fData slotIdx : UInt64} {s t : SvmState}
    (hPos : 0 < s.readU64 (legPtrAt fData slotIdx + Leg.rawBasisOff))
    (hFree : freeLegIfEmpty fData slotIdx s = .ok () t) :
    t = s := by
  unfold freeLegIfEmpty at hFree
  obtain ⟨act, s1, h1, hFree⟩ := (bind_ok_iff ..).mp hFree
  obtain ⟨_, hS1⟩ := (loadU8_ok_iff ..).mp h1
  subst s1
  by_cases hAct : (act != 0) = true
  · simp only [hAct, ↓reduceIte] at hFree
    obtain ⟨_, s2, h2, hFree⟩ := (bind_ok_iff ..).mp hFree
    obtain ⟨_, hS2⟩ := (loadU8_ok_iff ..).mp h2
    subst s2
    obtain ⟨rawB, s3, h3, hFree⟩ := (bind_ok_iff ..).mp hFree
    obtain ⟨hRaw, hS3⟩ := (loadU64_ok_iff ..).mp h3
    subst s3
    obtain ⟨_, s4, h4, hFree⟩ := (bind_ok_iff ..).mp hFree
    obtain ⟨_, hS4⟩ := (loadU64_ok_iff ..).mp h4
    subst s4
    obtain ⟨_, s5, h5, hFree⟩ := (bind_ok_iff ..).mp hFree
    obtain ⟨_, hS5⟩ := (loadU64_ok_iff ..).mp h5
    subst s5
    have hNe0 : (rawB == 0) = false := by
      rw [hRaw]
      exact beq_false_of_ne (by
        intro hEq
        have := UInt64.lt_iff_toNat_lt.mp hPos
        rw [hEq] at this
        omega)
    simp only [hNe0, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hFree
    exact (pure_ok_iff ..).mp hFree |>.2
  · simp only [hAct] at hFree
    exact (pure_ok_iff ..).mp hFree |>.2

/-! ### 2. Guard Coverage (`LiquidateRejectsInvalid`) -/

theorem mode1_slot_unch {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (M : PreModeOut c ms sg ix pid sPost) (hNodup : (ms.map TxAccMeta.key).Nodup)
    (h9 : 9 ≤ ms.length) :
    let b9 : TxSlotBundle c ms sg ix pid 9 :=
      mkStrictBundle M.P.b.hB h9 (fun i => nodup_isDup_false hNodup (Nat.lt_of_lt_of_le i.isLt h9))
    ∀ (k : Fin 9), 6 ≤ k.val →
      ∀ x, inSlotFull (b9.slotPtr k.val) (b9.acct k).data.size x →
        M.sM.mem x = b9.sPre.mem x := by
  intro b9 k hk6 x hx
  have hInfoK := b9.slot_info (i := k) rfl
  have hkLt : k.val < ms.length := Nat.lt_of_lt_of_le k.isLt h9
  have hInFullK : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k.val)
      (c.acctOrEmpty (ms[k.val]'hkLt).key).data.size x := hx
  have hAccLo : ACC_MEM_LO.toNat ≤ x.toNat := by
    unfold inSlotFull inSpanNat at hx
    have := hInfoK.1
    omega
  refine M.hFrame x hAccLo ?_ ?_
  · rintro ⟨i, hiM, hNdI, hInData⟩
    have hiLt3 : i.val < 3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hiM
      omega
    have hiLt : i.val < ms.length := Nat.lt_of_lt_of_le i.isLt M.P.b.hLen
    have hInfoI := M.P.b.slot_info hNdI
    have hP88 : (M.P.b.slotPtr i.val + 88).toNat = (M.P.b.slotPtr i.val).toNat + 88 := by
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have := hInfoI.2.1
      exact u64_add_toNat_noWrap (by omega)
    have hInFullI : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i.val)
        (c.acctOrEmpty (ms[i.val]'hiLt).key).data.size x := by
      have hEqSlot : accPtr ACC_MEM_LO (txAccSpecs c ms sg) i.val = M.P.b.slotPtr i.val := rfl
      have hEqSz : (c.acctOrEmpty (ms[i.val]'hiLt).key).data.size = (M.P.b.acct i).data.size := rfl
      unfold inSlotFull
      rw [hEqSlot, hEqSz]
      unfold inSpanNat at hInData
      have hD : M.P.b.dataPtr i.val = M.P.b.slotPtr i.val + 88 := rfl
      rw [hD, hP88] at hInData
      exact ⟨by omega, by omega⟩
    exact inSlotFull_disjoint_of_ne c ms sg ix pid M.P.b.hB hiLt hkLt (by omega)
      (M.P.b.hNonDup i hNdI) (nodup_isDup_false hNodup hkLt) hInFullK hInFullI
  · rintro ⟨i, hiM, hNdI, hInSlot⟩
    have hiLt6 : i.val < 6 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hiM
      omega
    have hiLt : i.val < ms.length := Nat.lt_of_lt_of_le i.isLt M.P.b.hLen
    exact inSlotFull_disjoint_of_ne c ms sg ix pid M.P.b.hB hiLt hkLt (by omega)
      (M.P.b.hNonDup i hNdI) (nodup_isDup_false hNodup hkLt) hInFullK hInSlot

theorem mode1_nextCursor_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (M : PreModeOut c ms sg ix pid sPost) (hNodup : (ms.map TxAccMeta.key).Nodup)
    (h9 : 9 ≤ ms.length) (k : Fin 9) (hk6 : 6 ≤ k.val) (hkLt8 : k.val < 8) :
    AccountView.nextCursor (M.P.b.slotPtr k.val) M.sM = .ok (M.P.b.slotPtr (k.val + 1)) M.sM := by
  let b9 : TxSlotBundle c ms sg ix pid 9 :=
    mkStrictBundle M.P.b.hB h9 (fun i => nodup_isDup_false hNodup (Nat.lt_of_lt_of_le i.isLt h9))
  have hUnch : ∀ x, inSlotFull (b9.slotPtr k.val) (b9.acct k).data.size x →
      M.sM.mem x = b9.sPre.mem x := mode1_slot_unch M hNodup h9 k hk6
  have hInfoK := b9.slot_info (i := k) rfl
  have hPre := b9.validInput.nextCursor_at (k := k.val) (by
    rw [TxSlotBundle.specs, txAccSpecs_length]
    omega)
  have hAgree8 : M.sM.readU8 (b9.slotPtr k.val) = b9.sPre.readU8 (b9.slotPtr k.val) :=
    hUnch (b9.slotPtr k.val) (by
      unfold inSlotFull inSpanNat
      exact ⟨Nat.le_refl _, by omega⟩)
  have hAgree64 : M.sM.readU64 (b9.slotPtr k.val + ABI.accDataLenOffset) =
      b9.sPre.readU64 (b9.slotPtr k.val + ABI.accDataLenOffset) := by
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hAdd : (b9.slotPtr k.val + ABI.accDataLenOffset).toNat = (b9.slotPtr k.val).toNat + 80 :=
      u64_add_toNat_noWrap (by have := hInfoK.2.1
                               omega)
    exact readU64_eq_of_mem_agree (by have := hInfoK.2.1
                                      omega) fun x hx =>
      hUnch x (by
        unfold inSpanNat at hx
        unfold inSlotFull inSpanNat
        exact ⟨by omega, by omega⟩)
  have hEq : AccountView.nextCursor (b9.slotPtr k.val) M.sM =
      .ok (b9.slotPtr (k.val + 1)) M.sM := by
    have h1 := (nextCursor_ok_iff (b9.slotPtr k.val) (b9.slotPtr (k.val + 1)) b9.sPre b9.sPre).mp hPre
    refine (nextCursor_ok_iff (b9.slotPtr k.val) (b9.slotPtr (k.val + 1)) M.sM M.sM).mpr ⟨rfl, ?_⟩
    rw [hAgree8, hAgree64]
    exact h1.2
  exact hEq

private theorem slot_ge_not_dirty {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {k : Nat} (hn : n ≤ k) (hk : k < ms.length)
    (l : List Nat) {x : Ptr} (hx : (b.slotPtr k).toNat ≤ x.toNat) :
    ACC_MEM_LO.toNat ≤ x.toNat ∧ ¬ b.inDirtySlots l x := by
  have hl : b.specs.length = ms.length := txAccSpecs_length ..
  have pk := b.validInput.accPtr_toNat (k := k) (by omega)
  unfold TxSlotBundle.slotPtr at pk hx
  refine ⟨by omega, ?_⟩
  rintro ⟨i, -, hnd, hIn⟩
  have hi : i.val < b.specs.length := by omega
  have hSlot := b.validInput.slotsValid i.val hi
  have info := b.slot_info hnd
  have hNd : (b.specs[i.val]'hi).isDup = false := b.hNonDup i hnd
  unfold ValidAccSlot at hSlot
  simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hSlot
  have hlen : (b.specs[i.val]'hi).dataLen.toNat = (b.acct i).data.size := by
    rw [hSlot.2.2.2.2.2.2.2.1.symm.trans info.2.2.2.2.2.2.1, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega)]
  have bound := accStride_bounds _ hSlot.2.2.2.2.2.2.2.2
  have hStride : 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat ≤
      (b.specs[i.val]'hi).stride.toNat := by
    unfold SerializedAccSpec.stride
    simp only [hNd, Bool.false_eq_true, ↓reduceIte]
    dsimp only at bound
    omega
  have := b.validInput.accPtr_toNat (Nat.le_of_lt hi)
  have mono := accOffsetNat_mono (accs := b.specs) (i := i.val + 1) (j := k) (by omega) (by omega)
  rw [accOffsetNat_succ hi] at mono
  unfold inSlotFull inSpanNat TxSlotBundle.slotPtr at hIn
  omega

private theorem nonDup_of_marker_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {k : Nat} (hk : k < b.specs.length)
    (hMark : b.sPre.mem (b.slotPtr k) = ABI.nonDupMarker) :
    (b.specs[k]'hk).isDup = false := by
  have hSlot := b.validInput.slotsValid k hk
  unfold ValidAccSlot at hSlot
  cases hD : (b.specs[k]'hk).isDup with
  | false => rfl
  | true =>
    simp only [hD, ↓reduceIte] at hSlot
    exact absurd (hSlot.1.symm.trans hMark) hSlot.2

theorem liquidateRejectsInvalid_proved : LiquidateRejectsInvalid := by
  intro c pid dex mkt pfl liqTok mint vault tok rest sg ix ms hB hPos hOp hBad
  apply coreFail_of_no_ok_op12
  intro sPost hRun
  have hH := dispatch_op12 hB hOp hRun
  rcases hBad with ⟨_, hBadMode⟩ | hNotAct | hAlias | ⟨_, hMode1, hM1Bad⟩
  · obtain ⟨P, _⟩ := peel_liq_prefix hB hH
    have hLe := P.hModeLe
    have : 1 < (byteArrayRead ix 1).toNat := UInt8.lt_iff_toNat_lt.mp hBadMode
    have : (byteArrayRead ix 1).toNat ≤ 1 := UInt8.le_iff_toNat_le.mp hLe
    omega
  · obtain ⟨P, _⟩ := peel_liq_prefix hB hH
    have hEq := P.hMs
    change dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest = _ at hEq
    injection hEq with _ hEq
    injection hEq with hm _
    exact hNotAct (hm ▸ P.hLink.2.2.1)
  · obtain ⟨P, _⟩ := peel_liq_prefix hB hH
    have hEq := P.hMs
    change dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest = _ at hEq
    injection hEq with _ hEq
    injection hEq with _ hEq
    injection hEq with _ hEq
    injection hEq with hl hEq
    injection hEq with _ hEq
    injection hEq with hv _
    exact P.hLink.2.2.2.2.2.1 (hl ▸ hv ▸ hAlias)
  · obtain ⟨M⟩ := peel_to_mode hB hH
    have hTail := M.hTail
    unfold liqModeTail at hTail
    simp only [hMode1, beq_self_eq_true, ↓reduceIte] at hTail
    obtain ⟨_, hTail⟩ := bind_require_ok hTail
    obtain ⟨hGe9, hTail⟩ := bind_require_ok hTail
    have hLenGe9 : 9 ≤ ms.length := by
      have hBnd : ms.length ≤ MAX_TX_ACCOUNTS := hB.1
      have hN : (UInt64.ofNat ms.length).toNat = ms.length :=
        UInt64.toNat_ofNat_of_lt' (by
          have : MAX_TX_ACCOUNTS < UInt64.size := by decide
          omega)
      have h9 : (9 : UInt64).toNat = 9 := rfl
      have hLe := UInt64.le_iff_toNat_le.mp (by simpa using hGe9)
      omega
    rcases rest with _ | ⟨liqPfl, _ | ⟨liqOwner, tail⟩⟩
    · simp [ms] at hLenGe9
    · simp [ms] at hLenGe9
    · rcases hM1Bad with hLt2 | hNoSig
      · exact absurd hLt2 (by simp)
      · have hNotIn : liqOwner.key ∉ sg := hNoSig liqPfl liqOwner tail rfl
        let b := M.P.b
        have hFrameSlots : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
            ¬ b.inDirtySlots [0, 1, 2, 5, 3] x → M.sM.mem x = b.sPre.mem x := fun x hLo hN =>
          M.hFrame x hLo
            (fun hD => hN (b.inDirtyDataSlots_sub_inDirtySlots (by
              obtain ⟨i, hi, hNd, hIn⟩ := hD
              exact ⟨i, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
                           omega, hNd, hIn⟩)))
            (fun ⟨i, hi, hNd, hIn⟩ => hN ⟨i, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
                                                omega, hNd, hIn⟩)
        have hUnch6 : ∀ x, inSpanNat (b.slotPtr 6) 88 x → M.sM.mem x = b.sPre.mem x := fun x hx =>
          slot_hdr_unchanged b (j := 6) (M.P.nd 6) (by decide) M.hFrame hx
        have hInfo6 := b.slot_info (M.P.nd 6)
        have hPre6 := b.validInput.nextCursor_at (k := 6) (by
          rw [TxSlotBundle.specs, txAccSpecs_length]
          omega)
        have hN6 : AccountView.nextCursor (b.slotPtr 6) M.sM = .ok (b.slotPtr 7) M.sM := by
          have hA8 : M.sM.readU8 (b.slotPtr 6) = b.sPre.readU8 (b.slotPtr 6) :=
            hUnch6 (b.slotPtr 6) (by
              unfold inSpanNat
              omega)
          have hA64 : M.sM.readU64 (b.slotPtr 6 + ABI.accDataLenOffset) =
              b.sPre.readU64 (b.slotPtr 6 + ABI.accDataLenOffset) := by
            have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
            have h6Lo : (b.slotPtr 6).toNat + 88 + (b.acct 6).data.size +
                ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo6.2.1
            have hAdd : (b.slotPtr 6 + ABI.accDataLenOffset).toNat = (b.slotPtr 6).toNat + 80 :=
              u64_add_toNat_noWrap (by omega)
            exact readU64_eq_of_mem_agree (by omega) fun x hx =>
              hUnch6 x (by
                unfold inSpanNat at hx ⊢
                omega)
          have h1 := (nextCursor_ok_iff (b.slotPtr 6) (b.slotPtr 7) b.sPre b.sPre).mp hPre6
          refine (nextCursor_ok_iff (b.slotPtr 6) (b.slotPtr 7) M.sM M.sM).mpr ⟨rfl, ?_⟩
          rw [hA8, hA64]
          exact h1.2
        obtain ⟨liqPflV, sN1, hC1, hTail⟩ := (bind_ok_iff ..).mp hTail
        have hEq1 := hC1.symm.trans hN6
        injection hEq1 with hP7 hS1
        subst hP7
        subst sN1
        obtain ⟨liqOwnV, sN2, hC2, hTail⟩ := (bind_ok_iff ..).mp hTail
        have hS2 : sN2 = M.sM := ((nextCursor_ok_iff ..).mp hC2).1
        subst sN2
        obtain ⟨_, sND1, hND1, hTail⟩ := (bind_ok_iff ..).mp hTail
        obtain ⟨hMark7M, hS3⟩ := (requireNonDup_ok_iff ..).mp hND1
        subst sND1
        obtain ⟨_, sND2, hND2, hTail⟩ := (bind_ok_iff ..).mp hTail
        obtain ⟨hMark8M, hS4⟩ := (requireNonDup_ok_iff ..).mp hND2
        subst sND2
        obtain ⟨_, sSg, hSg, _⟩ := (bind_ok_iff ..).mp hTail
        obtain ⟨hSig8Raw, _⟩ := (requireSigner_ok_iff ..).mp hSg
        have hGe7Unch : ∀ x, (b.slotPtr 7).toNat ≤ x.toNat → M.sM.mem x = b.sPre.mem x := fun x hx => by
          obtain ⟨hLo, hND⟩ := slot_ge_not_dirty b (by decide : 7 ≤ 7) (by omega) [0, 1, 2, 5, 3] hx
          exact hFrameSlots x hLo hND
        have hSpLen : b.specs.length = ms.length := txAccSpecs_length ..
        have hMark7Pre : b.sPre.mem (b.slotPtr 7) = ABI.nonDupMarker :=
          (hGe7Unch (b.slotPtr 7) (Nat.le_refl _)).symm.trans hMark7M
        have hNd7 : (b.specs[7]'(by omega)).isDup = false :=
          nonDup_of_marker_eq b (by omega) hMark7Pre
        have hN7 : AccountView.nextCursor (b.slotPtr 7) M.sM = .ok (b.slotPtr 8) M.sM := by
          have hPre7 := b.validInput.nextCursor_at (k := 7) (by omega)
          have hSlot7 := b.validInput.slotsValid 7 (by omega)
          unfold ValidAccSlot at hSlot7
          simp only [hNd7, Bool.false_eq_true, ↓reduceIte] at hSlot7
          have hP7Nat := b.validInput.accPtr_toNat (k := 7) (by omega)
          have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
          have hLen7NW : (b.slotPtr 7).toNat + 88 < 2 ^ 64 := by
            let b8 : TxSlotBundle c ms sg ix pid 8 :=
              mkStrictBundle hB (by omega : 8 ≤ ms.length) fun i => by
                rcases Nat.lt_or_ge i.val 7 with hLt7 | hGe7
                · exact b.hNonDup ⟨i.val, hLt7⟩ (M.P.nd ⟨i.val, hLt7⟩)
                · cases i with
                  | mk v hv =>
                    dsimp only at hGe7
                    have h7 : v = 7 := by omega
                    subst h7
                    exact hNd7
            have hI7 : (b.slotPtr 7).toNat + 88 + (b8.acct ⟨7, by decide⟩).data.size +
                ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
              (b8.slot_info (i := ⟨7, by decide⟩) rfl).2.1
            omega
          have hAdd80 : (b.slotPtr 7 + ABI.accDataLenOffset).toNat = (b.slotPtr 7).toNat + 80 :=
            u64_add_toNat_noWrap (by omega)
          have hA8 : M.sM.readU8 (b.slotPtr 7) = b.sPre.readU8 (b.slotPtr 7) :=
            hGe7Unch (b.slotPtr 7) (Nat.le_refl _)
          have hA64 : M.sM.readU64 (b.slotPtr 7 + ABI.accDataLenOffset) =
              b.sPre.readU64 (b.slotPtr 7 + ABI.accDataLenOffset) :=
            readU64_eq_of_mem_agree (by omega) fun x hx =>
              hGe7Unch x (by
                unfold inSpanNat at hx
                omega)
          have h1 := (nextCursor_ok_iff (b.slotPtr 7) (b.slotPtr 8) b.sPre b.sPre).mp hPre7
          refine (nextCursor_ok_iff (b.slotPtr 7) (b.slotPtr 8) M.sM M.sM).mpr ⟨rfl, ?_⟩
          rw [hA8, hA64]
          exact h1.2
        have hEq2 := hC2.symm.trans hN7
        injection hEq2 with hP8 _
        subst hP8
        have hP7Le8 : (b.slotPtr 7).toNat ≤ (b.slotPtr 8).toNat := by
          have h7 := b.validInput.accPtr_toNat (k := 7) (by omega)
          have h8 := b.validInput.accPtr_toNat (k := 8) (by omega)
          have hM := accOffsetNat_mono (accs := b.specs) (i := 7) (j := 8) (by decide) (by omega)
          unfold TxSlotBundle.slotPtr at h7 h8 ⊢
          omega
        have hMark8Pre : b.sPre.mem (b.slotPtr 8) = ABI.nonDupMarker :=
          (hGe7Unch (b.slotPtr 8) hP7Le8).symm.trans hMark8M
        have hNd8 : (b.specs[8]'(by omega)).isDup = false :=
          nonDup_of_marker_eq b (by omega) hMark8Pre
        let b9 : TxSlotBundle c ms sg ix pid 9 :=
          mkStrictBundle hB hLenGe9 fun i => by
            rcases Nat.lt_or_ge i.val 7 with hLt7 | hGe7
            · exact b.hNonDup ⟨i.val, hLt7⟩ (M.P.nd ⟨i.val, hLt7⟩)
            · have h78 : i.val = 7 ∨ i.val = 8 := by omega
              rcases h78 with h7 | h8
              · cases i with
                | mk v hv =>
                  dsimp only at h7
                  subst h7
                  exact hNd7
              · cases i with
                | mk v hv =>
                  dsimp only at h8
                  subst h8
                  exact hNd8
        have hInfo8 := b9.slot_info (i := ⟨8, by decide⟩) rfl
        have h8Lo : (b9.slotPtr 8).toNat + 88 + (b9.acct ⟨8, by decide⟩).data.size +
            ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo8.2.1
        have h1 : ABI.accIsSignerOffset.toNat = 1 := rfl
        have hP8Eq : b9.slotPtr 8 = b.slotPtr 8 := rfl
        have hAdd : (b9.slotPtr 8 + ABI.accIsSignerOffset).toNat = (b.slotPtr 8).toNat + 1 := by
          rw [← hP8Eq]
          exact u64_add_toNat_noWrap (by omega)
        have hSigEq : M.sM.mem (b9.slotPtr 8 + ABI.accIsSignerOffset) =
            b9.sPre.mem (b9.slotPtr 8 + ABI.accIsSignerOffset) :=
          hGe7Unch (b9.slotPtr 8 + ABI.accIsSignerOffset) (by omega)
        have hSigPre : b9.sPre.mem (b9.slotPtr 8 + ABI.accIsSignerOffset) ≠ 0 := by
          change M.sM.mem (b9.slotPtr 8 + ABI.accIsSignerOffset) ≠ 0 at hSig8Raw
          rwa [← hSigEq]
        have hInSg := hInfo8.2.2.2.2.2.2.2.1.mp hSigPre
        exact hNotIn hInSg

/-! ### 3. Mode 0 Bankruptcy Safety (`LiquidateMode0BankruptcySafety`) -/

theorem sf_trans {P : Ptr → Prop} {s1 s2 s3 : SvmState}
    (h1 : SymFrame P s1 s2) (h2 : SymFrame P s2 s3) : SymFrame P s1 s3 :=
  SymFrame.weaken (SymFrame.trans h1 h2) (fun _ h => h.elim id id)

private theorem mode0_branch_spec {dData mData fData : Ptr} {side : UInt8}
    {rawClose : UInt64} {sM sPost : SvmState} {k : SolanaM Unit} (pf : PFrame dData mData fData)
    (hRoom : StackRoom sM 700)
    (hM0 :
      let mM := Market.read sM mData
      (mM.status = STATUS_ACTIVE ∨ mM.status = STATUS_WINDDOWN))
    (hBranch :
      (do
        if (← Market.get_status mData) == STATUS_WINDDOWN then
          if side == SIDE_LONG then
            closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
          else
            closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
        else
          let oiL ← Market.get_oiLong mData
          let oiS ← Market.get_oiShort mData
          let rL ← Market.get_rawBasisLong mData
          let rS ← Market.get_rawBasisShort mData
          let minOi := if oiL < oiS then oiL else oiS
          let oiSide := if side == SIDE_LONG then oiL else oiS
          let rawSide := if side == SIDE_LONG then rL else rS
          let effProp ← proportionalOiForRawU64 rawClose oiSide rawSide
          let eff := if effProp < minOi then effProp else minOi
          let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
          let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
          let remOi := minOi - eff
          let sameSideRem := if side == SIDE_LONG then rL' else rS'
          let belowFloor :=
            (eff == minOi && sameSideRem > 0) ||
            (eff < minOi &&
             ((rL' > 0 && (← deriveAdlU64 remOi rL') < ADL_MIN) ||
              (rS' > 0 && (← deriveAdlU64 remOi rS') < ADL_MIN)))
          if belowFloor then
            Market.set_status mData STATUS_WINDDOWN
            if side == SIDE_LONG then
              closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
            else
              closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
          else
            let oiL' := oiL - eff
            let oiS' := oiS - eff
            SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
            Market.set_oiLong mData oiL'
            Market.set_oiShort mData oiS'
            Market.set_rawBasisLong mData rL'
            Market.set_rawBasisShort mData rS'
            Market.set_adlLong mData (← deriveAdlU64 oiL' rL')
            Market.set_adlShort mData (← deriveAdlU64 oiS' rS')
        k) sM = .ok () sPost) :
    ∃ s1,
      let m0 := Market.read sM mData
      let m1 := Market.read s1 mData
      SymFrame (fun x => WSpan (mData + Market.statusOff) 1 x ∨ WSpan (mData + Market.oiLongOff) 48 x) sM s1 ∧
      StackRoom s1 500 ∧
      (m1.status = STATUS_ACTIVE ∨ m1.status = STATUS_WINDDOWN) ∧
      (m1.status = STATUS_ACTIVE → 0 < m1.oiLong ∧ 0 < m1.oiShort →
        ADL_MIN ≤ m1.adlLong ∧ ADL_MIN ≤ m1.adlShort) ∧
      (m0.oiLong ≤ m0.rawBasisLong ∧ m0.oiShort ≤ m0.rawBasisShort →
        m1.oiLong ≤ m1.rawBasisLong ∧ m1.oiShort ≤ m1.rawBasisShort) ∧
      k s1 = .ok () sPost := by
  have hCloseSide (st : SvmState) (hR : StackRoom st 600)
      (hSt : (Market.read st mData).status = STATUS_WINDDOWN)
      (hC : (do
        if side == SIDE_LONG then
          closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
        else
          closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
        k) st = .ok () sPost) :
      ∃ s1,
        SymFrame (WSpan (mData + Market.oiLongOff) 48) st s1 ∧
        StackRoom s1 500 ∧
        (Market.read s1 mData).status = STATUS_WINDDOWN ∧
        ((Market.read st mData).oiLong ≤ (Market.read st mData).rawBasisLong ∧
         (Market.read st mData).oiShort ≤ (Market.read st mData).rawBasisShort →
          (Market.read s1 mData).oiLong ≤ (Market.read s1 mData).rawBasisLong ∧
          (Market.read s1 mData).oiShort ≤ (Market.read s1 mData).rawBasisShort) ∧
        k s1 = .ok () sPost := by
    by_cases hL : (side == SIDE_LONG) = true
    · simp only [hL, ↓reduceIte] at hC
      obtain ⟨_, s1, hC, hk⟩ := (bind_ok_iff ..).mp hC
      obtain ⟨hF, hS, hOi⟩ := closeSingleLegSide_oi_le (.inl ⟨rfl, rfl, rfl⟩)
        (by have := hR.1
            omega) hR.2 pf.vm hC
      have hFw : SymFrame (WSpan (mData + Market.oiLongOff) 48) st s1 :=
        SymFrame.weaken hF fun _ h => by
          rcases h with h1 | h2 | h3
          · exact wspan_sub_off (by decide) (by decide) (by decide) (by decide) h1
          · exact wspan_sub_off (by decide) (by decide) (by decide) (by decide) h2
          · exact wspan_sub_off (by decide) (by decide) (by decide) (by decide) h3
      have hMso := hFw.mem.to_memStackOr hR.2
      have hStEq : (Market.read s1 mData).status = (Market.read st mData).status :=
        rd8_of_mso (sub_span_valid pf.vm (off := Market.statusOff) (len := 1) (by decide)).1 hMso fun hW => by
          have hW4 := (wspan_off (m := mData) (c := Market.statusOff) (k := 1)
            (x := mData + Market.statusOff) (by decide)).mp
            (inSpan_to_wspan (sub_span_valid pf.vm (off := Market.statusOff) (len := 1) (by decide)).2
              (by unfold inSpanNat
                  omega))
          have hW208 := (wspan_off (m := mData) (c := Market.oiLongOff) (k := 48)
            (x := mData + Market.statusOff) (by decide)).mp hW
          have hO4 : Market.statusOff.toNat = 4 := rfl
          have hO208 : Market.oiLongOff.toNat = 208 := rfl
          omega
      have hOther (off : UInt64) (hLo : 216 = off.toNat ∨ 232 = off.toNat) :
          s1.readU64 (mData + off) = st.readU64 (mData + off) := by
        have hSp : SpanValid (mData + off) 8 := sub_span_valid pf.vm (len := 8) (by
          have : Market.size.toNat = 464 := by decide
          have : (8 : UInt64).toNat = 8 := rfl
          omega)
        refine rd64_of_mso hSp (hF.mem.to_memStackOr hR.2) fun x hx hW => ?_
        have hWx := (wspan_off (m := mData) (c := off) (k := 8) (x := x) (by
          have : Market.size.toNat = 464 := by decide
          omega)).mp (inSpan_to_wspan hSp.2 hx)
        have hO1 : Market.oiLongOff.toNat = 208 := rfl
        have hO2 : Market.rawBasisLongOff.toNat = 224 := rfl
        have hO3 : Market.adlLongOff.toNat = 240 := rfl
        rcases hW with hW1 | hW2 | hW3
        · have := (wspan_off (m := mData) (c := Market.oiLongOff) (k := 8) (x := x) (by decide)).mp hW1
          omega
        · have := (wspan_off (m := mData) (c := Market.rawBasisLongOff) (k := 8) (x := x) (by decide)).mp hW2
          omega
        · have := (wspan_off (m := mData) (c := Market.adlLongOff) (k := 8) (x := x) (by decide)).mp hW3
          omega
      have hR1 : StackRoom s1 500 := ⟨by
        have := hS.1
        have := hR.1
        omega, Nat.le_trans hS.2 hR.2⟩
      refine ⟨s1, hFw, hR1, hStEq ▸ hSt, fun hPre => ?_, hk⟩
      refine ⟨hOi hPre.1, ?_⟩
      change s1.readU64 (mData + Market.oiShortOff) ≤ s1.readU64 (mData + Market.rawBasisShortOff)
      rw [hOther Market.oiShortOff (.inl rfl), hOther Market.rawBasisShortOff (.inr rfl)]
      exact hPre.2
    · simp only [hL] at hC
      obtain ⟨_, s1, hC, hk⟩ := (bind_ok_iff ..).mp hC
      obtain ⟨hF, hS, hOi⟩ := closeSingleLegSide_oi_le (.inr ⟨rfl, rfl, rfl⟩)
        (by have := hR.1
            omega) hR.2 pf.vm hC
      have hFw : SymFrame (WSpan (mData + Market.oiLongOff) 48) st s1 :=
        SymFrame.weaken hF fun _ h => by
          rcases h with h1 | h2 | h3
          · exact wspan_sub_off (by decide) (by decide) (by decide) (by decide) h1
          · exact wspan_sub_off (by decide) (by decide) (by decide) (by decide) h2
          · exact wspan_sub_off (by decide) (by decide) (by decide) (by decide) h3
      have hMso := hFw.mem.to_memStackOr hR.2
      have hStEq : (Market.read s1 mData).status = (Market.read st mData).status :=
        rd8_of_mso (sub_span_valid pf.vm (off := Market.statusOff) (len := 1) (by decide)).1 hMso fun hW => by
          have hW4 := (wspan_off (m := mData) (c := Market.statusOff) (k := 1)
            (x := mData + Market.statusOff) (by decide)).mp
            (inSpan_to_wspan (sub_span_valid pf.vm (off := Market.statusOff) (len := 1) (by decide)).2
              (by unfold inSpanNat
                  omega))
          have hW208 := (wspan_off (m := mData) (c := Market.oiLongOff) (k := 48)
            (x := mData + Market.statusOff) (by decide)).mp hW
          have hO4 : Market.statusOff.toNat = 4 := rfl
          have hO208 : Market.oiLongOff.toNat = 208 := rfl
          omega
      have hOther (off : UInt64) (hLo : 208 = off.toNat ∨ 224 = off.toNat) :
          s1.readU64 (mData + off) = st.readU64 (mData + off) := by
        have hSp : SpanValid (mData + off) 8 := sub_span_valid pf.vm (len := 8) (by
          have : Market.size.toNat = 464 := by decide
          have : (8 : UInt64).toNat = 8 := rfl
          omega)
        refine rd64_of_mso hSp (hF.mem.to_memStackOr hR.2) fun x hx hW => ?_
        have hWx := (wspan_off (m := mData) (c := off) (k := 8) (x := x) (by
          have : Market.size.toNat = 464 := by decide
          omega)).mp (inSpan_to_wspan hSp.2 hx)
        have hO1 : Market.oiShortOff.toNat = 216 := rfl
        have hO2 : Market.rawBasisShortOff.toNat = 232 := rfl
        have hO3 : Market.adlShortOff.toNat = 248 := rfl
        rcases hW with hW1 | hW2 | hW3
        · have := (wspan_off (m := mData) (c := Market.oiShortOff) (k := 8) (x := x) (by decide)).mp hW1
          omega
        · have := (wspan_off (m := mData) (c := Market.rawBasisShortOff) (k := 8) (x := x) (by decide)).mp hW2
          omega
        · have := (wspan_off (m := mData) (c := Market.adlShortOff) (k := 8) (x := x) (by decide)).mp hW3
          omega
      have hR1 : StackRoom s1 500 := ⟨by
        have := hS.1
        have := hR.1
        omega, Nat.le_trans hS.2 hR.2⟩
      refine ⟨s1, hFw, hR1, hStEq ▸ hSt, fun hPre => ?_, hk⟩
      refine ⟨?_, hOi hPre.2⟩
      change s1.readU64 (mData + Market.oiLongOff) ≤ s1.readU64 (mData + Market.rawBasisLongOff)
      rw [hOther Market.oiLongOff (.inl rfl), hOther Market.rawBasisLongOff (.inr rfl)]
      exact hPre.1
  obtain ⟨st0, sSt, hStLoad, hBranch⟩ := (bind_ok_iff ..).mp hBranch
  obtain ⟨hStVal, hStEq⟩ := (loadU8_ok_iff ..).mp hStLoad
  subst sSt
  by_cases hWd : (st0 == STATUS_WINDDOWN) = true
  · simp only [hWd] at hBranch
    have hStWd : (Market.read sM mData).status = STATUS_WINDDOWN :=
      hStVal.symm.trans (beq_iff_eq.mp hWd)
    obtain ⟨s1, hFw, hR1, hSt1, hOi1, hk⟩ := hCloseSide sM (hRoom.mono (by decide)) hStWd hBranch
    exact ⟨s1, SymFrame.weaken hFw (fun _ h => .inr h), hR1, .inr hSt1,
      fun hAct => absurd (hSt1.symm.trans hAct) (by decide), hOi1, hk⟩
  · simp only [hWd] at hBranch
    obtain ⟨oiL, s2, h2, hBranch⟩ := (bind_ok_iff ..).mp hBranch
    obtain ⟨_, hE2⟩ := (loadU64_ok_iff ..).mp h2
    subst s2
    obtain ⟨oiS, s3, h3, hBranch⟩ := (bind_ok_iff ..).mp hBranch
    obtain ⟨_, hE3⟩ := (loadU64_ok_iff ..).mp h3
    subst s3
    obtain ⟨rL, s4, h4, hBranch⟩ := (bind_ok_iff ..).mp hBranch
    obtain ⟨_, hE4⟩ := (loadU64_ok_iff ..).mp h4
    subst s4
    obtain ⟨rS, s5, h5, hBranch⟩ := (bind_ok_iff ..).mp hBranch
    obtain ⟨_, hE5⟩ := (loadU64_ok_iff ..).mp h5
    subst s5
    obtain ⟨effProp, s6, h6, hBranch⟩ := (bind_ok_iff ..).mp hBranch
    have hRoom8 : 8 ≤ sM.stackSp.toNat := by
      have := hRoom.1
      omega
    obtain ⟨hF6, hS6⟩ := proportionalOiForRawU64_foot hRoom8 h6
    have hR6 : StackRoom s6 680 := ⟨by have := hS6.1
                                       have := hRoom.1
                                       omega, Nat.le_trans hS6.2 hRoom.2⟩
    obtain ⟨rL', s7, h7, hBranch⟩ := (bind_ok_iff ..).mp hBranch
    obtain ⟨_, _, _, hE7⟩ := (checkedSub64_ok_iff ..).mp h7
    subst s7
    obtain ⟨rS', s8, h8, hBranch⟩ := (bind_ok_iff ..).mp hBranch
    obtain ⟨_, _, _, hE8⟩ := (checkedSub64_ok_iff ..).mp h8
    subst s8
    obtain ⟨aL, sB1, hB1, hBranch⟩ := (bind_ok_iff ..).mp hBranch
    have hR68 : 8 ≤ s6.stackSp.toNat := by
      have := hR6.1
      omega
    obtain ⟨hFB1, hSB1⟩ := deriveAdlU64_foot hR68 hB1
    have hRB1 : StackRoom sB1 660 := ⟨(by have := hSB1.1
                                          have := hR6.1
                                          omega), Nat.le_trans hSB1.2 hR6.2⟩
    obtain ⟨aS, sB, hB2, hAfter⟩ := (bind_ok_iff ..).mp hBranch
    have hRB18 : 8 ≤ sB1.stackSp.toNat := by
      have := hRB1.1
      omega
    obtain ⟨hFB2, hSB2⟩ := deriveAdlU64_foot hRB18 hB2
    have hRB : StackRoom sB 640 := ⟨(by have := hSB2.1
                                        have := hRB1.1
                                        omega), Nat.le_trans hSB2.2 hRB1.2⟩
    have hFMB : SymFrame (fun _ => False) sM sB := sf_trans hF6 (sf_trans hFB1 hFB2)
    have hMktB : Market.read sB mData = Market.read sM mData :=
      Market.read_eq_of_memStackOr pf.vm (hFMB.mem.to_memStackOr hRoom.2) fun _ _ h => h
    let minOi := if oiL < oiS then oiL else oiS
    let eff := if effProp < minOi then effProp else minOi
    by_cases hBf :
        ((eff == minOi && decide ((if (side == SIDE_LONG) = true then rL' else rS') > 0)) ||
          (decide (eff < minOi) &&
            (decide (rL' > 0) && decide (aL < ADL_MIN) ||
             decide (rS' > 0) && decide (aS < ADL_MIN)))) = true
    · simp only [eff, minOi] at hBf
      simp only [hBf, ↓reduceIte] at hAfter
      obtain ⟨_, sW, hW, hAfter⟩ := (bind_ok_iff ..).mp hAfter
      have hSW := (storeU8_ok_iff ..).mp hW
      have hFW : SymFrame (WSpan (mData + Market.statusOff) 1) sB sW := by
        rw [hSW]
        exact SymFrame.of_writeU8 ..
      have hRW : StackRoom sW 600 := by
        rw [hSW]
        exact hRB.mono (by decide)
      have hStW : (Market.read sW mData).status = STATUS_WINDDOWN := by
        change sW.readU8 (mData + Market.statusOff) = STATUS_WINDDOWN
        rw [hSW]
        exact readU8_writeU8_same ..
      obtain ⟨s1, hFC, hRC, hStC, hOiC, hk⟩ := hCloseSide sW hRW hStW hAfter
      have hW_oi (off : UInt64) (hOff : 208 ≤ off.toNat ∧ off.toNat + 8 ≤ 256) :
          sW.readU64 (mData + off) = sM.readU64 (mData + off) := by
        have hSp : SpanValid (mData + off) 8 := sub_span_valid pf.vm (len := 8) (by
          have : Market.size.toNat = 464 := by decide
          have : (8 : UInt64).toNat = 8 := rfl
          omega)
        have h1 : sW.readU64 (mData + off) = sB.readU64 (mData + off) := by
          rw [hSW]
          exact readU64_writeU8_disj sB (mData + Market.statusOff) (mData + off) STATUS_WINDDOWN
            (Nat.le_of_lt hSp.2) (by
              have h4 : Market.statusOff.toNat = 4 := rfl
              have hM2 := pf.vm.2
              have hMkt : Market.size.toNat = 464 := by decide
              have hA1 : (mData + Market.statusOff).toNat = mData.toNat + 4 := u64_add_toNat_noWrap (by omega)
              have hA2 : (mData + off).toNat = mData.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
              omega)
        rw [h1]
        exact rd64_of_mso hSp (hFMB.mem.to_memStackOr hRoom.2) fun _ _ h => h
      let P0 : Ptr → Prop := fun x => WSpan (mData + Market.statusOff) 1 x ∨ WSpan (mData + Market.oiLongOff) 48 x
      have hFAll : SymFrame P0 sM s1 :=
        sf_trans (SymFrame.weaken hFMB (fun _ h => False.elim h))
          (sf_trans (SymFrame.weaken hFW (fun _ h => Or.inl h))
            (SymFrame.weaken hFC (fun _ h => Or.inr h)))
      refine ⟨s1, hFAll, hRC, .inr hStC, fun hAct => absurd (hStC.symm.trans hAct) (by decide), fun hPre => ?_, hk⟩
      apply hOiC
      change sW.readU64 (mData + Market.oiLongOff) ≤ sW.readU64 (mData + Market.rawBasisLongOff) ∧
        sW.readU64 (mData + Market.oiShortOff) ≤ sW.readU64 (mData + Market.rawBasisShortOff)
      rw [hW_oi Market.oiLongOff (by decide), hW_oi Market.rawBasisLongOff (by decide),
        hW_oi Market.oiShortOff (by decide), hW_oi Market.rawBasisShortOff (by decide)]
      exact hPre
    · simp only [eff, minOi] at hBf
      simp only [hBf] at hAfter
      obtain ⟨hReqOi, hAfter⟩ := bind_require_ok hAfter
      obtain ⟨_, sW1, hW1, hAfter⟩ := (bind_ok_iff ..).mp hAfter
      have hSW1 := (storeU64_ok_iff ..).mp hW1
      obtain ⟨_, sW2, hW2, hAfter⟩ := (bind_ok_iff ..).mp hAfter
      have hSW2 := (storeU64_ok_iff ..).mp hW2
      obtain ⟨_, sW3, hW3, hAfter⟩ := (bind_ok_iff ..).mp hAfter
      have hSW3 := (storeU64_ok_iff ..).mp hW3
      obtain ⟨_, sW4, hW4, hAfter⟩ := (bind_ok_iff ..).mp hAfter
      have hSW4 := (storeU64_ok_iff ..).mp hW4
      have hRW4 : StackRoom sW4 640 := by
        rw [hSW4, hSW3, hSW2, hSW1]
        exact hRB
      obtain ⟨aL', sD1, hD1, hAfter⟩ := (bind_ok_iff ..).mp hAfter
      have hRW48 : 8 ≤ sW4.stackSp.toNat := by
        have := hRW4.1
        omega
      obtain ⟨hFD1, hSD1⟩ := deriveAdlU64_foot hRW48 hD1
      obtain ⟨_, sW5, hW5, hAfter⟩ := (bind_ok_iff ..).mp hAfter
      have hSW5 := (storeU64_ok_iff ..).mp hW5
      have hRW5 : StackRoom sW5 600 := by
        rw [hSW5]
        have hSpEq : (sD1.writeU64 (mData + Market.adlLongOff) aL').stackSp = sD1.stackSp := rfl
        exact ⟨by rw [hSpEq]
                  have := hSD1.1
                  have := hRW4.1
                  omega, by rw [hSpEq]
                            exact Nat.le_trans hSD1.2 hRW4.2⟩
      obtain ⟨aS', sD2, hD2, hAfter⟩ := (bind_ok_iff ..).mp hAfter
      have hRW58 : 8 ≤ sW5.stackSp.toNat := by
        have := hRW5.1
        omega
      obtain ⟨hFD2, hSD2⟩ := deriveAdlU64_foot hRW58 hD2
      obtain ⟨_, s1, hW6, hk⟩ := (bind_ok_iff ..).mp hAfter
      have hSW6 := (storeU64_ok_iff ..).mp hW6
      have hF48 : SymFrame (WSpan (mData + Market.oiLongOff) 48) sB s1 := by
        have f1 : SymFrame (WSpan (mData + Market.oiLongOff) 48) sB sW1 :=
          SymFrame.weaken (by rw [hSW1]
                              exact SymFrame.of_writeU64 ..)
            (fun _ h => wspan_sub_off (by decide) (by decide) (by decide) (by decide) h)
        have f2 : SymFrame (WSpan (mData + Market.oiLongOff) 48) sW1 sW2 :=
          SymFrame.weaken (by rw [hSW2]
                              exact SymFrame.of_writeU64 ..)
            (fun _ h => wspan_sub_off (by decide) (by decide) (by decide) (by decide) h)
        have f3 : SymFrame (WSpan (mData + Market.oiLongOff) 48) sW2 sW3 :=
          SymFrame.weaken (by rw [hSW3]
                              exact SymFrame.of_writeU64 ..)
            (fun _ h => wspan_sub_off (by decide) (by decide) (by decide) (by decide) h)
        have f4 : SymFrame (WSpan (mData + Market.oiLongOff) 48) sW3 sW4 :=
          SymFrame.weaken (by rw [hSW4]
                              exact SymFrame.of_writeU64 ..)
            (fun _ h => wspan_sub_off (by decide) (by decide) (by decide) (by decide) h)
        have f5 : SymFrame (WSpan (mData + Market.oiLongOff) 48) sD1 sW5 :=
          SymFrame.weaken (by rw [hSW5]
                              exact SymFrame.of_writeU64 ..)
            (fun _ h => wspan_sub_off (by decide) (by decide) (by decide) (by decide) h)
        have f6 : SymFrame (WSpan (mData + Market.oiLongOff) 48) sD2 s1 :=
          SymFrame.weaken (by rw [hSW6]
                              exact SymFrame.of_writeU64 ..)
            (fun _ h => wspan_sub_off (by decide) (by decide) (by decide) (by decide) h)
        exact sf_trans (sf_trans f1 f2)
          (sf_trans (sf_trans f3 f4)
            (sf_trans (sf_trans (SymFrame.weaken hFD1 (fun _ h => False.elim h)) f5)
              (sf_trans (SymFrame.weaken hFD2 (fun _ h => False.elim h)) f6)))
      have hSt1 : (Market.read s1 mData).status = (Market.read sB mData).status :=
        rd8_of_mso (sub_span_valid pf.vm (off := Market.statusOff) (len := 1) (by decide)).1
          (hF48.mem.to_memStackOr hRB.2) fun hW => by
            have hW4 := (wspan_off (m := mData) (c := Market.statusOff) (k := 1)
              (x := mData + Market.statusOff) (by decide)).mp
              (inSpan_to_wspan (sub_span_valid pf.vm (off := Market.statusOff) (len := 1) (by decide)).2
                (by unfold inSpanNat
                    omega))
            have hW208 := (wspan_off (m := mData) (c := Market.oiLongOff) (k := 48)
              (x := mData + Market.statusOff) (by decide)).mp hW
            have hO4 : Market.statusOff.toNat = 4 := rfl
            have hO208 : Market.oiLongOff.toNat = 208 := rfl
            omega
      have hAfterW4 (off : UInt64) (hLo : 208 ≤ off.toNat ∧ off.toNat + 8 ≤ 240) :
          s1.readU64 (mData + off) = sW4.readU64 (mData + off) := by
        have hSp : SpanValid (mData + off) 8 := sub_span_valid pf.vm (len := 8) (by
          have : Market.size.toNat = 464 := by decide
          have : (8 : UInt64).toNat = 8 := rfl
          omega)
        have fTail : SymFrame (WSpan (mData + Market.adlLongOff) 16) sW4 s1 := by
          have f5 : SymFrame (WSpan (mData + Market.adlLongOff) 16) sD1 sW5 :=
            SymFrame.weaken (by rw [hSW5]
                                exact SymFrame.of_writeU64 ..)
              (fun _ h => wspan_sub_off (by decide) (by decide) (by decide) (by decide) h)
          have f6 : SymFrame (WSpan (mData + Market.adlLongOff) 16) sD2 s1 :=
            SymFrame.weaken (by rw [hSW6]
                                exact SymFrame.of_writeU64 ..)
              (fun _ h => wspan_sub_off (by decide) (by decide) (by decide) (by decide) h)
          exact sf_trans (sf_trans (SymFrame.weaken hFD1 (fun _ h => False.elim h)) f5)
            (sf_trans (SymFrame.weaken hFD2 (fun _ h => False.elim h)) f6)
        refine rd64_of_mso hSp (fTail.mem.to_memStackOr hRW4.2) fun x hx hW => ?_
        have hWx := (wspan_off (m := mData) (c := off) (k := 8) (x := x) (by
          have : Market.size.toNat = 464 := by decide
          omega)).mp (inSpan_to_wspan hSp.2 hx)
        have hWa := (wspan_off (m := mData) (c := Market.adlLongOff) (k := 16) (x := x) (by decide)).mp hW
        have hO240 : Market.adlLongOff.toNat = 240 := rfl
        omega
      have hSp1 := sub_span_valid pf.vm (off := Market.oiLongOff) (len := 8) (by decide)
      have hSp2 := sub_span_valid pf.vm (off := Market.oiShortOff) (len := 8) (by decide)
      have hSp3 := sub_span_valid pf.vm (off := Market.rawBasisLongOff) (len := 8) (by decide)
      have hSp4 := sub_span_valid pf.vm (off := Market.rawBasisShortOff) (len := 8) (by decide)
      have hOiL1 : s1.readU64 (mData + Market.oiLongOff) =
          oiL - (if effProp < (if oiL < oiS then oiL else oiS) then effProp else (if oiL < oiS then oiL else oiS)) := by
        rw [hAfterW4 Market.oiLongOff (by decide), hSW4,
          readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSp4.2) (Nat.le_of_lt hSp1.2)
            (off_disj Market.rawBasisShortOff 8 Market.oiLongOff 8 pf.vm (by decide) (by decide) (by decide)),
          hSW3, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSp3.2) (Nat.le_of_lt hSp1.2)
            (off_disj Market.rawBasisLongOff 8 Market.oiLongOff 8 pf.vm (by decide) (by decide) (by decide)),
          hSW2, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSp2.2) (Nat.le_of_lt hSp1.2)
            (off_disj Market.oiShortOff 8 Market.oiLongOff 8 pf.vm (by decide) (by decide) (by decide)),
          hSW1, readU64_writeU64_same']
      have hOiS1 : s1.readU64 (mData + Market.oiShortOff) =
          oiS - (if effProp < (if oiL < oiS then oiL else oiS) then effProp else (if oiL < oiS then oiL else oiS)) := by
        rw [hAfterW4 Market.oiShortOff (by decide), hSW4,
          readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSp4.2) (Nat.le_of_lt hSp2.2)
            (off_disj Market.rawBasisShortOff 8 Market.oiShortOff 8 pf.vm (by decide) (by decide) (by decide)),
          hSW3, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSp3.2) (Nat.le_of_lt hSp2.2)
            (off_disj Market.rawBasisLongOff 8 Market.oiShortOff 8 pf.vm (by decide) (by decide) (by decide)),
          hSW2, readU64_writeU64_same']
      have hRL1 : s1.readU64 (mData + Market.rawBasisLongOff) = rL' := by
        rw [hAfterW4 Market.rawBasisLongOff (by decide), hSW4,
          readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSp4.2) (Nat.le_of_lt hSp3.2)
            (off_disj Market.rawBasisShortOff 8 Market.rawBasisLongOff 8 pf.vm (by decide) (by decide) (by decide)),
          hSW3, readU64_writeU64_same']
      have hRS1 : s1.readU64 (mData + Market.rawBasisShortOff) = rS' := by
        rw [hAfterW4 Market.rawBasisShortOff (by decide), hSW4, readU64_writeU64_same']
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hReqOi
      let P0 : Ptr → Prop := fun x => WSpan (mData + Market.statusOff) 1 x ∨ WSpan (mData + Market.oiLongOff) 48 x
      have hFAll : SymFrame P0 sM s1 :=
        sf_trans (SymFrame.weaken hFMB (fun _ h => False.elim h))
          (SymFrame.weaken hF48 (fun _ h => Or.inr h))
      have hR1End : StackRoom s1 500 := by
        rw [hSW6]
        have hSpEq : (sD2.writeU64 (mData + Market.adlShortOff) aS').stackSp = sD2.stackSp := rfl
        exact ⟨by rw [hSpEq]
                  have := hSD2.1
                  have := hRW5.1
                  omega, by rw [hSpEq]
                            exact Nat.le_trans hSD2.2 hRW5.2⟩
      have hAdlL1 : s1.readU64 (mData + Market.adlLongOff) = aL' := by
        have hSp5 := sub_span_valid pf.vm (off := Market.adlLongOff) (len := 8) (by decide)
        have hSp6 := sub_span_valid pf.vm (off := Market.adlShortOff) (len := 8) (by decide)
        have hD2Mem : sD2.readU64 (mData + Market.adlLongOff) = sW5.readU64 (mData + Market.adlLongOff) :=
          rd64_of_mso hSp5 (hFD2.mem.to_memStackOr hRW5.2) fun _ _ h => h
        rw [hSW6, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSp6.2) (Nat.le_of_lt hSp5.2)
          (off_disj Market.adlShortOff 8 Market.adlLongOff 8 pf.vm (by decide) (by decide) (by decide)),
          hD2Mem, hSW5, readU64_writeU64_same']
      have hAdlS1 : s1.readU64 (mData + Market.adlShortOff) = aS' := by
        rw [hSW6, readU64_writeU64_same']
      have hAdlFloor : 0 < s1.readU64 (mData + Market.oiLongOff) ∧
          0 < s1.readU64 (mData + Market.oiShortOff) →
          ADL_MIN ≤ s1.readU64 (mData + Market.adlLongOff) ∧
          ADL_MIN ≤ s1.readU64 (mData + Market.adlShortOff) := by
        intro ⟨hPosL, hPosS⟩
        rw [hOiL1] at hPosL
        rw [hOiS1] at hPosS
        rw [hAdlL1, hAdlS1]
        have hEffLeMin : eff ≤ minOi := by
          dsimp only [eff]
          split
          · exact UInt64.le_of_lt ‹_›
          · exact UInt64.le_refl _
        have hEffLtMin : eff < minOi := by
          dsimp only [minOi] at hEffLeMin ⊢
          by_cases hLs : oiL < oiS
          · simp only [hLs, ↓reduceIte] at hEffLeMin ⊢
            have hPosN : 0 < (oiL - eff).toNat := UInt64.lt_iff_toNat_lt.mp hPosL
            have hSubN := UInt64.toNat_sub_of_le _ _ hEffLeMin
            exact UInt64.lt_iff_toNat_lt.mpr (by omega)
          · simp only [hLs, ↓reduceIte] at hEffLeMin ⊢
            have hPosN : 0 < (oiS - eff).toNat := UInt64.lt_iff_toNat_lt.mp hPosS
            have hSubN := UInt64.toNat_sub_of_le _ _ hEffLeMin
            exact UInt64.lt_iff_toNat_lt.mpr (by omega)
        have hNotLt : ¬ ((rL' > 0 ∧ aL < ADL_MIN) ∨ (rS' > 0 ∧ aS < ADL_MIN)) := by
          intro hBad
          apply hBf
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          exact Or.inr ⟨hEffLtMin, hBad⟩
        have hAdlMinLeOne : ADL_MIN.toNat ≤ 1000000000 := by decide
        have hMinLeL : minOi ≤ oiL := by
          dsimp only [minOi]
          split
          · exact UInt64.le_refl _
          · exact UInt64.not_lt.mp ‹_›
        have hMinLeS : minOi ≤ oiS := by
          dsimp only [minOi]
          split
          · exact UInt64.le_of_lt ‹_›
          · exact UInt64.le_refl _
        have hSpecL' : aL'.toNat =
            if rL' = 0 ∨ rL' ≤ oiL - eff then 1000000000
            else 1000000000 * (oiL - eff).toNat / rL'.toNat :=
          (Percolator.Core.Kernels.Specs.deriveAdlU64_spec (hRW4.mono (by decide)) hD1).1
        have hSpecS' : aS'.toNat =
            if rS' = 0 ∨ rS' ≤ oiS - eff then 1000000000
            else 1000000000 * (oiS - eff).toNat / rS'.toNat :=
          (Percolator.Core.Kernels.Specs.deriveAdlU64_spec (hRW5.mono (by decide)) hD2).1
        have hSpecL : aL.toNat =
            if rL' = 0 ∨ rL' ≤ minOi - eff then 1000000000
            else 1000000000 * (minOi - eff).toNat / rL'.toNat :=
          (Percolator.Core.Kernels.Specs.deriveAdlU64_spec (hR6.mono (by decide)) hB1).1
        have hSpecS : aS.toNat =
            if rS' = 0 ∨ rS' ≤ minOi - eff then 1000000000
            else 1000000000 * (minOi - eff).toNat / rS'.toNat :=
          (Percolator.Core.Kernels.Specs.deriveAdlU64_spec (hRB1.mono (by decide)) hB2).1
        have h0N : (0 : UInt64).toNat = 0 := rfl
        refine ⟨UInt64.le_iff_toNat_le.mpr ?_, UInt64.le_iff_toNat_le.mpr ?_⟩
        · rw [hSpecL']
          split
          · exact hAdlMinLeOne
          · rename_i hNot
            have hNe0 : rL' ≠ 0 := fun e => hNot (.inl e)
            have hLtROi : oiL - eff < rL' := UInt64.lt_iff_toNat_lt.mpr (by
              have : ¬ (rL'.toNat ≤ (oiL - eff).toNat) := fun e => hNot (.inr (UInt64.le_iff_toNat_le.mpr e))
              omega)
            have hRPos : rL' > 0 := UInt64.lt_iff_toNat_lt.mpr (by
              have : rL'.toNat ≠ 0 := fun e => hNe0 (UInt64.toNat_inj.mp e)
              omega)
            have hGeMin : ADL_MIN.toNat ≤ aL.toNat :=
              UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp fun hLt => hNotLt (.inl ⟨hRPos, hLt⟩))
            have hSubLe : (minOi - eff).toNat ≤ (oiL - eff).toNat := by
              have h1 := UInt64.toNat_sub_of_le _ _ hEffLeMin
              have h2 := UInt64.toNat_sub_of_le _ _ (UInt64.le_trans hEffLeMin hMinLeL)
              have h3 := UInt64.le_iff_toNat_le.mp hMinLeL
              omega
            have hLtR : (minOi - eff).toNat < rL'.toNat :=
              Nat.lt_of_le_of_lt hSubLe (UInt64.lt_iff_toNat_lt.mp hLtROi)
            have hNotB : ¬ (rL' = 0 ∨ rL' ≤ minOi - eff) := by
              rintro (h0 | hLe)
              · exact hNe0 h0
              · have := UInt64.le_iff_toNat_le.mp hLe
                omega
            have hAL : aL.toNat = 1000000000 * (minOi - eff).toNat / rL'.toNat := by
              rw [hSpecL, ite_eq_right hNotB]
            have hDivLe : 1000000000 * (minOi - eff).toNat / rL'.toNat ≤
                1000000000 * (oiL - eff).toNat / rL'.toNat :=
              Nat.div_le_div_right (Nat.mul_le_mul_left 1000000000 hSubLe)
            omega
        · rw [hSpecS']
          split
          · exact hAdlMinLeOne
          · rename_i hNot
            have hNe0 : rS' ≠ 0 := fun e => hNot (.inl e)
            have hLtROi : oiS - eff < rS' := UInt64.lt_iff_toNat_lt.mpr (by
              have : ¬ (rS'.toNat ≤ (oiS - eff).toNat) := fun e => hNot (.inr (UInt64.le_iff_toNat_le.mpr e))
              omega)
            have hRPos : rS' > 0 := UInt64.lt_iff_toNat_lt.mpr (by
              have : rS'.toNat ≠ 0 := fun e => hNe0 (UInt64.toNat_inj.mp e)
              omega)
            have hGeMin : ADL_MIN.toNat ≤ aS.toNat :=
              UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp fun hLt => hNotLt (.inr ⟨hRPos, hLt⟩))
            have hSubLe : (minOi - eff).toNat ≤ (oiS - eff).toNat := by
              have h1 := UInt64.toNat_sub_of_le _ _ hEffLeMin
              have h2 := UInt64.toNat_sub_of_le _ _ (UInt64.le_trans hEffLeMin hMinLeS)
              have h3 := UInt64.le_iff_toNat_le.mp hMinLeS
              omega
            have hLtR : (minOi - eff).toNat < rS'.toNat :=
              Nat.lt_of_le_of_lt hSubLe (UInt64.lt_iff_toNat_lt.mp hLtROi)
            have hNotB : ¬ (rS' = 0 ∨ rS' ≤ minOi - eff) := by
              rintro (h0 | hLe)
              · exact hNe0 h0
              · have := UInt64.le_iff_toNat_le.mp hLe
                omega
            have hAS : aS.toNat = 1000000000 * (minOi - eff).toNat / rS'.toNat := by
              rw [hSpecS, ite_eq_right hNotB]
            have hDivLe : 1000000000 * (minOi - eff).toNat / rS'.toNat ≤
                1000000000 * (oiS - eff).toNat / rS'.toNat :=
              Nat.div_le_div_right (Nat.mul_le_mul_left 1000000000 hSubLe)
            omega
      refine ⟨s1, hFAll, hR1End, hSt1.symm ▸ hMktB ▸ hM0, fun _ => hAdlFloor, fun _ => ?_, hk⟩
      change s1.readU64 (mData + Market.oiLongOff) ≤ s1.readU64 (mData + Market.rawBasisLongOff) ∧
        s1.readU64 (mData + Market.oiShortOff) ≤ s1.readU64 (mData + Market.rawBasisShortOff)
      rw [hOiL1, hOiS1, hRL1, hRS1]
      exact hReqOi

theorem debitLegRaw_activeLegs_foot {m p i sub cur : UInt64} {s t : SvmState}
    (hi : i < MAX_LEGS) (hr : 64 ≤ s.stackSp.toNat) (h : debitLegRaw m p i sub cur s = .ok () t) :
    SymFrame (fun x => WSpan (m + Market.activeLegsOff) 8 x ∨ Rec p 976 x) s t ∧ StackStep s t 64 := by
  open Percolator.Verify.PromiseCoreKernelFootprints in
  foot_run h unfolding debitLegRaw using [syncLegMargins_foot]

theorem mkt_read_field_unch {m p : Ptr} {s t : SvmState}
    (vm : SpanValid m Market.size) (vp : SpanValid p PflOff.size)
    (dmp : spansDisjoint m Market.size p PflOff.size) (hTop : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hF : SymFrame (fun x => WSpan (m + Market.statusOff) 1 x ∨ WSpan (m + Market.oiLongOff) 48 x ∨
      WSpan (m + Market.activeLegsOff) 8 x ∨ Rec p 976 x) s t)
    (off len : UInt64) (hFit : off.toNat + len.toNat ≤ Market.size.toNat)
    (hNo4 : off.toNat + len.toNat ≤ 4 ∨ 5 ≤ off.toNat)
    (hNo208 : off.toNat + len.toNat ≤ 208 ∨ 256 ≤ off.toNat)
    (hNoAct : off.toNat + len.toNat ≤ Market.activeLegsOff.toNat ∨ Market.activeLegsOff.toNat + 8 ≤ off.toNat) :
    ∀ x, inSpanNat (m + off) len.toNat x → t.mem x = s.mem x := by
  intro x hx
  have hSp : SpanValid (m + off) len := sub_span_valid vm hFit
  have hMso := hF.mem.to_memStackOr hTop
  refine hMso x fun hW => hW.elim
    (fun hSt => by
      have := hSp.1
      unfold inSpanNat at hx
      omega)
    (fun hIn => by
      have hMkt : Market.size.toNat = 464 := by decide
      have hWx := (wspan_off (m := m) (c := off) (k := len.toNat) (x := x) (by omega)).mp
        (inSpan_to_wspan hSp.2 hx)
      rcases hIn with h4 | h48 | hAct | hP
      · have := (wspan_off (m := m) (c := Market.statusOff) (k := 1) (x := x) (by decide)).mp h4
        have hOff4 : Market.statusOff.toNat = 4 := rfl
        omega
      · have := (wspan_off (m := m) (c := Market.oiLongOff) (k := 48) (x := x) (by decide)).mp h48
        have hOff208 : Market.oiLongOff.toNat = 208 := rfl
        omega
      · have := (wspan_off (m := m) (c := Market.activeLegsOff) (k := 8) (x := x) (by decide)).mp hAct
        omega
      · have hInM : inSpan m Market.size x := by
          have h2 := vm.2
          have hAdd : (m + off).toNat = m.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
          unfold inSpanNat at hx
          unfold inSpan
          omega
        exact not_inSpan_of_spansDisjoint dmp (rec_inSpan vp (by decide) hP) hInM)

theorem mktRulesFrozen_of_tail_frame {m p : Ptr} {s t : SvmState}
    (vm : SpanValid m Market.size) (vp : SpanValid p PflOff.size)
    (dmp : spansDisjoint m Market.size p PflOff.size) (hTop : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hF : SymFrame (fun x => WSpan (m + Market.statusOff) 1 x ∨ WSpan (m + Market.oiLongOff) 48 x ∨
      WSpan (m + Market.activeLegsOff) 8 x ∨ Rec p 976 x) s t) :
    mktRulesFrozen (Market.read s m) (Market.read t m) := by
  have hU16 (off : UInt64) (hFit : off.toNat + 2 ≤ Market.size.toNat)
      (h4 : off.toNat + 2 ≤ 4 ∨ 5 ≤ off.toNat) (h208 : off.toNat + 2 ≤ 208 ∨ 256 ≤ off.toNat)
      (hAct : off.toNat + 2 ≤ Market.activeLegsOff.toNat ∨ Market.activeLegsOff.toNat + 8 ≤ off.toNat) :
      t.readU16 (m + off) = s.readU16 (m + off) :=
    readU16_eq_of_mem_agree (Nat.le_of_lt (sub_span_valid vm (len := 2) hFit).2)
      (mkt_read_field_unch vm vp dmp hTop hF off 2 hFit h4 h208 hAct)
  have hU32 (off : UInt64) (hFit : off.toNat + 4 ≤ Market.size.toNat)
      (h4 : off.toNat + 4 ≤ 4 ∨ 5 ≤ off.toNat) (h208 : off.toNat + 4 ≤ 208 ∨ 256 ≤ off.toNat)
      (hAct : off.toNat + 4 ≤ Market.activeLegsOff.toNat ∨ Market.activeLegsOff.toNat + 8 ≤ off.toNat) :
      t.readU32 (m + off) = s.readU32 (m + off) :=
    readU32_eq_of_mem_agree (Nat.le_of_lt (sub_span_valid vm (len := 4) hFit).2)
      (mkt_read_field_unch vm vp dmp hTop hF off 4 hFit h4 h208 hAct)
  have hU64 (off : UInt64) (hFit : off.toNat + 8 ≤ Market.size.toNat)
      (h4 : off.toNat + 8 ≤ 4 ∨ 5 ≤ off.toNat) (h208 : off.toNat + 8 ≤ 208 ∨ 256 ≤ off.toNat)
      (hAct : off.toNat + 8 ≤ Market.activeLegsOff.toNat ∨ Market.activeLegsOff.toNat + 8 ≤ off.toNat) :
      t.readU64 (m + off) = s.readU64 (m + off) :=
    readU64_eq_of_mem_agree (Nat.le_of_lt (sub_span_valid vm (len := 8) hFit).2)
      (mkt_read_field_unch vm vp dmp hTop hF off 8 hFit h4 h208 hAct)
  have hPk (off : UInt64) (hFit : off.toNat + 32 ≤ Market.size.toNat)
      (h4 : off.toNat + 32 ≤ 4 ∨ 5 ≤ off.toNat) (h208 : off.toNat + 32 ≤ 208 ∨ 256 ≤ off.toNat)
      (hAct : off.toNat + 32 ≤ Market.activeLegsOff.toNat ∨ Market.activeLegsOff.toNat + 8 ≤ off.toNat) :
      readPubkey t (m + off) = readPubkey s (m + off) :=
    readPubkey_eq_of_mem_agree (Nat.le_of_lt (sub_span_valid vm (len := 32) hFit).2)
      (mkt_read_field_unch vm vp dmp hTop hF off 32 hFit h4 h208 hAct)
  exact ⟨hU32 Market.magicOff (by decide) (by decide) (by decide) (by decide),
    hPk Market.dexOff (by decide) (by decide) (by decide) (by decide),
    hPk Market.oracleAuthOff (by decide) (by decide) (by decide) (by decide),
    hPk Market.insuranceAuthOff (by decide) (by decide) (by decide) (by decide),
    hPk Market.bufferAuthOff (by decide) (by decide) (by decide) (by decide),
    hPk Market.rewardRecipientOff (by decide) (by decide) (by decide) (by decide),
    hU64 Market.marketIdOff (by decide) (by decide) (by decide) (by decide),
    hU64 Market.imBpsOff (by decide) (by decide) (by decide) (by decide),
    hU64 Market.mmBpsOff (by decide) (by decide) (by decide) (by decide),
    hU64 Market.liqFeeBpsOff (by decide) (by decide) (by decide) (by decide),
    hU64 Market.tradeFeeBpsOff (by decide) (by decide) (by decide) (by decide),
    hU64 Market.maxMoveBpsOff (by decide) (by decide) (by decide) (by decide),
    hU64 Market.maxOiOff (by decide) (by decide) (by decide) (by decide),
    hU64 Market.minMmOff (by decide) (by decide) (by decide) (by decide),
    hU64 Market.fundingCfgOff (by decide) (by decide) (by decide) (by decide),
    hU64 Market.maxStalenessOff (by decide) (by decide) (by decide) (by decide),
    hU16 Market.maxFrontBpsOff (by decide) (by decide) (by decide) (by decide)⟩

theorem mktRulesFrozen_trans {m0 m1 m2 : Market}
    (h01 : mktRulesFrozen m0 m1) (h12 : mktRulesFrozen m1 m2) : mktRulesFrozen m0 m2 := by
  unfold mktRulesFrozen at *
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ := h01
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := h12
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6,
    b7.trans a7, b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12,
    b13.trans a13, b14.trans a14, b15.trans a15, b16.trans a16, b17.trans a17⟩

theorem liquidateMode0BankruptcySafety_proved : LiquidateMode0BankruptcySafety := by
  intro c pid ms sg ix S hLive _ hPos hOp hMode0 hOk
  obtain ⟨sPost, hRun⟩ := coreOk_true_iff_op12.mp hOk
  have hH := dispatch_op12 S.bounds hOp hRun
  obtain ⟨M⟩ := peel_to_mode S.bounds hH
  have hB0 : byteArrayRead ix 1 = 0 := by
    rcases hMode0 with hLt2 | hEq0
    · unfold byteArrayRead
      simp [Nat.not_lt.mpr (by omega : ix.size ≤ 1)]
    · exact hEq0
  have hTail := M.hTail
  unfold liqModeTail at hTail
  have hNe1 : (byteArrayRead ix 1 == 1) = false := by
    rw [hB0]
    decide
  simp only [hNe1, Bool.false_eq_true, ↓reduceIte] at hTail
  obtain ⟨s1, hF1, hR1, hSt1, hAdl1, hOi1, hTail⟩ :=
    mode0_branch_spec (k := do
      debitLegRaw (M.P.b.dataPtr 1) (M.P.b.dataPtr 2) M.slotIdx M.rawClose M.curSlot
      freeLegIfEmpty (M.P.b.dataPtr 2) M.slotIdx) M.pf M.hRoom M.hMktM.2.1 hTail
  obtain ⟨_, s2, hDeb, hFree⟩ := (bind_ok_iff ..).mp hTail
  obtain ⟨hFDeb, hSDeb⟩ := debitLegRaw_activeLegs_foot M.hi (by
    have := hR1.1
    omega) hDeb
  obtain ⟨hFFree, _⟩ := freeLegIfEmpty_foot M.hi hFree
  let b := M.P.b
  let dData := b.dataPtr 0
  let mData := b.dataPtr 1
  let fData := b.dataPtr 2
  have hF12 : SymFrame (fun x => WSpan (mData + Market.activeLegsOff) 8 x ∨ Rec fData 976 x) s1 sPost :=
    sf_trans hFDeb (SymFrame.weaken hFFree (fun _ h => Or.inr h))
  have hFPost : SymFrame (fun x =>
      WSpan (mData + Market.statusOff) 1 x ∨ WSpan (mData + Market.oiLongOff) 48 x ∨
      WSpan (mData + Market.activeLegsOff) 8 x ∨ Rec fData 976 x) M.sM sPost :=
    sf_trans
      (SymFrame.weaken hF1 fun _ h => h.elim .inl (.inr ∘ .inl))
      (SymFrame.weaken hF12 fun _ h => h.elim (.inr ∘ .inr ∘ .inl) (.inr ∘ .inr ∘ .inr))
  have hPostMso : MemStackOr M.sM sPost (fun x =>
      WSpan (mData + Market.statusOff) 1 x ∨ WSpan (mData + Market.oiLongOff) 48 x ∨
      WSpan (mData + Market.activeLegsOff) 8 x ∨ Rec fData 976 x) := hFPost.mem.to_memStackOr M.hRoom.2
  have hVm : SpanValid mData Market.size := M.pf.vm
  have hVp : SpanValid fData PflOff.size := M.pf.vp
  have hSz1 : (b.acct 1).data.size = Market.size.toNat := M.P.hSz1
  have hSz2 : (b.acct 2).data.size = PflOff.size.toNat := M.P.hSz2
  have hInMktOfOff (off : UInt64) (len : Nat) (hFit : off.toNat + len ≤ Market.size.toNat)
      (x : Ptr) (hW : WSpan (mData + off) len x) : inSpan mData Market.size x := by
    have hOff := (wspan_off (m := mData) (c := off) (k := len) (x := x) (Nat.le_trans hFit (by decide))).mp hW
    have h1 : mData.toNat + Market.size.toNat < 2 ^ 64 := hVm.2
    have hMkt : Market.size.toNat = 464 := by decide
    have hxN := x.toNat_lt
    have hmN := mData.toNat_lt
    rw [UInt64.toNat_sub] at hOff
    unfold inSpan
    omega
  have hIn12 : ∀ x,
      (WSpan (mData + Market.statusOff) 1 x ∨ WSpan (mData + Market.oiLongOff) 48 x ∨
        WSpan (mData + Market.activeLegsOff) 8 x ∨ Rec fData 976 x) → b.inDirtyDataSlots [0, 1, 2] x := by
    intro x hx
    rcases hx with h4 | h48 | hAct | hP
    · refine ⟨1, by simp, M.P.nd 1, ?_⟩
      have hIn := hInMktOfOff Market.statusOff 1 (by decide) x h4
      unfold inSpan at hIn
      unfold inSpanNat
      change mData.toNat ≤ x.toNat ∧
        x.toNat < mData.toNat + ((b.acct 1).data.size + ABI.maxPermittedDataIncrease.toNat)
      omega
    · refine ⟨1, by simp, M.P.nd 1, ?_⟩
      have hIn := hInMktOfOff Market.oiLongOff 48 (by decide) x h48
      unfold inSpan at hIn
      unfold inSpanNat
      change mData.toNat ≤ x.toNat ∧
        x.toNat < mData.toNat + ((b.acct 1).data.size + ABI.maxPermittedDataIncrease.toNat)
      omega
    · refine ⟨1, by simp, M.P.nd 1, ?_⟩
      have hIn := hInMktOfOff Market.activeLegsOff 8 (by decide) x hAct
      unfold inSpan at hIn
      unfold inSpanNat
      change mData.toNat ≤ x.toNat ∧
        x.toNat < mData.toNat + ((b.acct 1).data.size + ABI.maxPermittedDataIncrease.toNat)
      omega
    · refine ⟨2, by simp, M.P.nd 2, ?_⟩
      have hIn := rec_inSpan hVp (by decide) hP
      unfold inSpan at hIn
      unfold inSpanNat
      change fData.toNat ≤ x.toNat ∧
        x.toNat < fData.toNat + ((b.acct 2).data.size + ABI.maxPermittedDataIncrease.toNat)
      omega
  have hFramePost : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ b.inDirtyDataSlots [0, 1, 2] x → ¬ b.inDirtySlots [5, 3] x → sPost.mem x = b.sPre.mem x :=
    fun x hLo hN012 hN53 =>
      (hPostMso x fun hW => hW.elim
        (fun hSt => by
          have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
          omega)
        (fun hIn => hN012 (hIn12 x hIn))).trans (M.hFrame x hLo hN012 hN53)
  have hFrameSlots : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ b.inDirtySlots [0, 1, 2, 5, 3] x → sPost.mem x = b.sPre.mem x := fun x hLo hN =>
    hFramePost x hLo
      (fun hD => hN (b.inDirtyDataSlots_sub_inDirtySlots (by
        obtain ⟨i, hi, hNd, hIn⟩ := hD
        exact ⟨i, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
                     omega, hNd, hIn⟩)))
      (fun ⟨i, hi, hNd, hIn⟩ => hN ⟨i, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
                                          omega, hNd, hIn⟩)
  have hDexUnch : Dex.read sPost dData = Dex.read M.sM dData :=
    Dex.read_eq_of_memStackOr M.pf.vd hPostMso fun x hx hW => by
      rcases hW with h4 | h48 | hAct | hP
      · exact not_inSpan_of_spansDisjoint M.pf.dm (hInMktOfOff Market.statusOff 1 (by decide) x h4) hx
      · exact not_inSpan_of_spansDisjoint M.pf.dm (hInMktOfOff Market.oiLongOff 48 (by decide) x h48) hx
      · exact not_inSpan_of_spansDisjoint M.pf.dm (hInMktOfOff Market.activeLegsOff 8 (by decide) x hAct) hx
      · exact not_inSpan_of_spansDisjoint M.pf.dp (rec_inSpan M.pf.vp (by decide) hP) hx
  have hS1PostMso : MemStackOr s1 sPost (fun x => WSpan (mData + Market.activeLegsOff) 8 x ∨ Rec fData 976 x) :=
    hF12.mem.to_memStackOr hR1.2
  have hS1PostRd (off len : UInt64) (hFit : off.toNat + len.toNat ≤ Market.size.toNat)
      (hNoAct : off.toNat + len.toNat ≤ Market.activeLegsOff.toNat ∨ Market.activeLegsOff.toNat + 8 ≤ off.toNat) :
      ∀ x, inSpanNat (mData + off) len.toNat x → sPost.mem x = s1.mem x := fun x hx => by
    have hSp : SpanValid (mData + off) len := sub_span_valid hVm hFit
    refine hS1PostMso x fun hW => hW.elim
      (fun hSt => by
        have := hSp.1
        unfold inSpanNat at hx
        omega)
      (fun hIn => by
        rcases hIn with hAct | hP
        · have hWx := (wspan_off (m := mData) (c := off) (k := len.toNat) (x := x)
              (Nat.le_trans hFit (by decide))).mp (inSpan_to_wspan hSp.2 hx)
          have := (wspan_off (m := mData) (c := Market.activeLegsOff) (k := 8) (x := x) (by decide)).mp hAct
          omega
        · have hInM : inSpan mData Market.size x := by
            have h2 := hVm.2
            have hAdd : (mData + off).toNat = mData.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
            unfold inSpanNat at hx
            unfold inSpan
            omega
          exact not_inSpan_of_spansDisjoint M.pf.mp (rec_inSpan hVp (by decide) hP) hInM)
  have hMktStPost : (Market.read sPost mData).status = (Market.read s1 mData).status :=
    hS1PostRd Market.statusOff 1 (by decide) (by decide) (mData + Market.statusOff) (by
      unfold inSpanNat
      have : (1 : UInt64).toNat = 1 := rfl
      omega)
  have hMktPost64 (off : UInt64) (hFit : off.toNat + 8 ≤ Market.size.toNat)
      (hNoAct : off.toNat + 8 ≤ Market.activeLegsOff.toNat ∨ Market.activeLegsOff.toNat + 8 ≤ off.toNat) :
      sPost.readU64 (mData + off) = s1.readU64 (mData + off) :=
    readU64_eq_of_mem_agree (Nat.le_of_lt (sub_span_valid hVm (off := off) (len := 8) hFit).2)
      (hS1PostRd off 8 hFit hNoAct)
  have hMktFrozen : mktRulesFrozen (Market.read b.sPre mData) (Market.read sPost mData) :=
    mktRulesFrozen_trans M.hMktM.1 (mktRulesFrozen_of_tail_frame hVm hVp M.pf.mp M.hRoom.2 hFPost)
  have hKey0 : b.key 0 = M.P.dex.key := by
    unfold TxSlotBundle.key TxSlotBundle.accMeta
    simp only [M.P.hMs]
    rfl
  have hKey1 : b.key 1 = M.P.mkt.key := by
    unfold TxSlotBundle.key TxSlotBundle.accMeta
    simp only [M.P.hMs]
    rfl
  have hKey2 : b.key 2 = M.P.pfl.key := by
    unfold TxSlotBundle.key TxSlotBundle.accMeta
    simp only [M.P.hMs]
    rfl
  have hKey3 : b.key 3 = M.P.liqTok.key := by
    unfold TxSlotBundle.key TxSlotBundle.accMeta
    simp only [M.P.hMs]
    rfl
  have hKey5 : b.key 5 = M.P.vault.key := by
    unfold TxSlotBundle.key TxSlotBundle.accMeta
    simp only [M.P.hMs]
    rfl
  have hWrt0 : metaIsWritable ms (b.key 0) = true := by
    rw [hKey0]
    exact M.P.hWr0
  have hWrt1 : metaIsWritable ms (b.key 1) = true := by
    rw [hKey1]
    exact M.P.hWr1
  have hWrt2 : metaIsWritable ms (b.key 2) = true := by
    rw [hKey2]
    exact M.P.hWr2
  obtain ⟨d', hD'Acc, hD'Sz, hD'1, _, hD'4, hD'8, hD'32⟩ :=
    commit_slot_readback b (M.P.nd 0) (by decide) hWrt0 hLive.1 (by rw [M.P.hSz0]
                                                                    decide) hFramePost
  obtain ⟨m', hM'Acc, hM'Sz, hM'1, hM'2, hM'4, hM'8, hM'32⟩ :=
    commit_slot_readback b (M.P.nd 1) (by decide) hWrt1 hLive.1 (by rw [M.P.hSz1]
                                                                    decide) hFramePost
  obtain ⟨p', hP'Acc, hP'Sz, hP'1, _, hP'4, hP'8, hP'32⟩ :=
    commit_slot_readback b (M.P.nd 2) (by decide) hWrt2 hLive.1 (by rw [M.P.hSz2]
                                                                    decide) hFramePost
  have hD'Read : Dex.readBytes d'.data = Dex.read sPost dData :=
    dex_readBytes_eq_read (hD'Sz.trans M.P.hSz0)
      (fun i hi => hD'1 i (hD'Sz ▸ hi)) (fun off ho => hD'4 off (hD'Sz ▸ ho))
      (fun off ho => hD'8 off (hD'Sz ▸ ho)) (fun off ho => hD'32 off (hD'Sz ▸ ho))
  have hM'Read : Market.readBytes m'.data = Market.read sPost mData :=
    mkt_readBytes_eq_read (hM'Sz.trans M.P.hSz1)
      (fun i hi => hM'1 i (hM'Sz ▸ hi)) (fun off ho => hM'2 off (hM'Sz ▸ ho))
      (fun off ho => hM'4 off (hM'Sz ▸ ho)) (fun off ho => hM'8 off (hM'Sz ▸ ho))
      (fun off ho => hM'32 off (hM'Sz ▸ ho))
  have hP'Read : PortfolioHeader.readBytes p'.data = PortfolioHeader.read sPost fData :=
    pfl_readBytes_eq_read (hP'Sz.trans M.P.hSz2)
      (fun i hi => hP'1 i (hP'Sz ▸ hi)) (fun off ho => hP'4 off (hP'Sz ▸ ho))
      (fun off ho => hP'8 off (hP'Sz ▸ ho)) (fun off ho => hP'32 off (hP'Sz ▸ ho))
  have hD0Read : Dex.read b.sPre dData = Dex.readBytes (c.acctOrEmpty (b.key 0)).data :=
    read_dex_pre b (M.P.nd 0) M.P.hSz0
  have hM0Read : Market.read b.sPre mData = Market.readBytes (c.acctOrEmpty (b.key 1)).data :=
    read_mkt_pre b (M.P.nd 1) M.P.hSz1
  have hP0Read : PortfolioHeader.read b.sPre fData =
      PortfolioHeader.readBytes (c.acctOrEmpty (b.key 2)).data :=
    (PortfolioHeader.readBytes_eq_read_pre b (M.P.nd 2) (by
      rw [M.P.hSz2]
      decide)).symm
  have hRunCommit : runCore c pid ms sg ix = commitTx c ms sg sPost := by
    unfold runCore executeChainTxn
    dsimp only
    rw [hRun]
  have hD'AccKey : (commitTx c ms sg sPost).accts M.P.dex.key = some d' := by
    rwa [← hKey0]
  have hFeeEq : (Dex.read b.sPre dData).vaultBalance - (Dex.read sPost dData).vaultBalance = M.liqFee := by
    have h1 : (Dex.read M.sM dData).vaultBalance = (Dex.read b.sPre dData).vaultBalance - M.liqFee := M.hFeePost.1
    have h2 : M.liqFee ≤ (Dex.read b.sPre dData).vaultBalance := M.hFeePost.2.1
    rw [hDexUnch, h1]
    apply UInt64.toNat_inj.mp
    have hLe := UInt64.le_iff_toNat_le.mp h2
    have hSub1 : ((Dex.read b.sPre dData).vaultBalance - M.liqFee).toNat =
        (Dex.read b.sPre dData).vaultBalance.toNat - M.liqFee.toNat :=
      UInt64.toNat_sub_of_le _ _ h2
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hSub1]
    omega
  have hTailNoSpl : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → b.inDirtySlots [5, 3] x →
      sPost.mem x = M.sM.mem x := fun x hLo hIn53 =>
    hPostMso x fun hW => hW.elim
      (fun hSt => by
        have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        omega)
      (fun hIn => by
        obtain ⟨i, hi, hNdI, hDataI⟩ := hIn12 x hIn
        obtain ⟨j, hj, hNdJ, hFullJ⟩ := hIn53
        have hNe : i.val ≠ j.val := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
          omega
        have hInfoI := b.slot_info hNdI
        have h88 : (88 : UInt64).toNat = 88 := rfl
        have hP88 : (b.slotPtr i.val + 88).toNat = (b.slotPtr i.val).toNat + 88 :=
          u64_add_toNat_noWrap (by
            have := hInfoI.2.1
            omega)
        have hFullI : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i.val)
            (c.acctOrEmpty (ms[i.val]'(Nat.lt_of_lt_of_le i.isLt b.hLen)).key).data.size x := by
          have hEqSlot : accPtr ACC_MEM_LO (txAccSpecs c ms sg) i.val = b.slotPtr i.val := rfl
          have hEqSz : (c.acctOrEmpty (ms[i.val]'(Nat.lt_of_lt_of_le i.isLt b.hLen)).key).data.size =
              (b.acct i).data.size := rfl
          have hD1 : (b.slotPtr i.val + 88).toNat ≤ x.toNat := hDataI.1
          have hD2 : x.toNat < (b.slotPtr i.val + 88).toNat +
              ((b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat) := hDataI.2
          unfold inSlotFull
          rw [hEqSlot, hEqSz]
          exact ⟨by omega, by omega⟩
        exact inSlotFull_disjoint_of_ne c ms sg ix pid b.hB
          (Nat.lt_of_lt_of_le i.isLt b.hLen) (Nat.lt_of_lt_of_le j.isLt b.hLen) hNe
          (b.hNonDup i hNdI) (b.hNonDup j hNdJ) hFullJ hFullI)
  have hSplFlow : liqSplFlow c (commitTx c ms sg sPost) (b.key 5) (b.key 3) M.liqFee :=
    liqSplFlow_of_mem b b M.P.nd hLive M.hSplMem hTailNoSpl [0, 1, 2] (by decide) (by decide) S.keys
      (fun x hLo hN012 hN53 => hFramePost x hLo
        (fun hD => hN012 (b.inDirtyDataSlots_sub_inDirtySlots hD)) hN53)
  have hS1PflEq : ∀ x, inSpan fData PflOff.size x → s1.mem x = M.sM.mem x := fun x hx =>
    hF1.mem.to_memStackOr M.hRoom.2 x fun hW => hW.elim
      (fun hSt => by
        have := hVp.1
        unfold inSpan at hx
        omega)
      (fun hIn => by
        rcases hIn with h4 | h48
        · exact not_inSpan_of_spansDisjoint M.pf.mp hx (hInMktOfOff Market.statusOff 1 (by decide) x h4)
        · exact not_inSpan_of_spansDisjoint M.pf.mp hx (hInMktOfOff Market.oiLongOff 48 (by decide) x h48))
  have hS1HdrEq : PortfolioHeader.read s1 fData = PortfolioHeader.read M.sM fData :=
    PortfolioHeader.read_eq_of_mem_agree (legLayout.hdrSpan_valid hVp) fun x hx =>
      (hS1PflEq x (by
        have hHdr : PortfolioHeader.size.toNat = 144 := by decide
        have hPfl : PflOff.size.toNat = 976 := by decide
        unfold inSpan at hx ⊢
        omega)).symm
  have hS1LegEq (k : UInt64) (hk : k.toNat < 8) :
      Leg.read s1 (legPtrAt fData k) = Leg.read M.sM (legPtrAt fData k) := by
    have hkLt : k < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr hk
    have hLk := legPtrAt_toNat hVp hkLt
    have hLegS : Leg.size.toNat = 104 := by decide
    have hPfl : PflOff.size.toNat = 976 := by decide
    exact Leg.read_eq_of_mem_agree (legSpanValid hVp hkLt) fun x hx =>
      (hS1PflEq x (by
        unfold inSpan at hx ⊢
        omega)).symm
  have hR1Room64 : StackRoom s1 64 := ⟨by
    have := hR1.1
    omega, hR1.2⟩
  obtain ⟨hPostOth1, hPostFreshSlot, hMode0Post⟩ :=
    debit_free_liq_post M.pf M.hi hR1Room64 hDeb hFree
  have hSfPos : 0 < M.shortfall := M.hHealth.1 hB0
  obtain ⟨hKLt, hBkLt, hBufM, hInsGeM, hInsEqM, hFee0M, hCapM0, hLkM0, hPnlM0, hRcFull⟩ := M.hHealth.2.1 hSfPos
  have hBufPost : (Market.read sPost mData).buffer = (Market.read M.sM mData).buffer :=
    readU64_eq_of_mem_agree (Nat.le_of_lt (sub_span_valid hVm (off := Market.bufferOff) (len := 8) (by decide)).2)
      (mkt_read_field_unch hVm hVp M.pf.mp M.hRoom.2 hFPost Market.bufferOff 8
        (by decide) (by decide) (by decide) (by decide))
  have hInsPost : (Market.read sPost mData).insurance = (Market.read M.sM mData).insurance :=
    readU64_eq_of_mem_agree (Nat.le_of_lt (sub_span_valid hVm (off := Market.insuranceOff) (len := 8) (by decide)).2)
      (mkt_read_field_unch hVm hVp M.pf.mp M.hRoom.2 hFPost Market.insuranceOff 8
        (by decide) (by decide) (by decide) (by decide))
  have hRawS1 : M.rawClose = (Leg.read s1 (legPtrAt fData M.slotIdx)).rawBasis := by
    rw [hS1LegEq M.slotIdx (UInt64.lt_iff_toNat_lt.mp M.hi)]
    exact hRcFull.trans M.hLegM.1.symm
  obtain ⟨hCapPost0, hRawPost0, hActPost0, hSidePost0⟩ :=
    hMode0Post hRawS1 ((congrArg PortfolioHeader.capital hS1HdrEq).trans hCapM0)
      ((congrArg Leg.lockedMm (hS1LegEq M.slotIdx (UInt64.lt_iff_toNat_lt.mp M.hi))).trans hLkM0)
      ((congrArg Leg.posPnl (hS1LegEq M.slotIdx (UInt64.lt_iff_toNat_lt.mp M.hi))).trans hPnlM0)
  have hData2Pre : ∀ i < (b.acct 2).data.size,
      byteArrayRead (b.acct 2).data i = b.sPre.mem (fData + UInt64.ofNat i) :=
    fun i hi => ((b.slot_info (M.P.nd 2)).2.2.2.2.2.2.2.2.2 i hi).symm
  have hData2Post : ∀ i < p'.data.size,
      byteArrayRead p'.data i = sPost.mem (fData + UInt64.ofNat i) :=
    fun i hi => hP'1 i (hP'Sz ▸ hi)
  have hLegPreRead (k : Nat) (hk : k < 8) :
      legAt (c.acctOrEmpty M.P.pfl.key).data k = Leg.read b.sPre (legPtrAt fData (UInt64.ofNat k)) := by
    have hAc2 : c.acctOrEmpty M.P.pfl.key = b.acct 2 := by
      unfold TxSlotBundle.acct
      rw [hKey2]
    rw [hAc2]
    exact legAt_eq_legRead hVp M.P.hSz2 hData2Pre hk
  have hLegPostRead (k : Nat) (hk : k < 8) :
      legAt p'.data k = Leg.read sPost (legPtrAt fData (UInt64.ofNat k)) :=
    legAt_eq_legRead hVp (hP'Sz.trans M.P.hSz2) hData2Post hk
  refine ⟨M.P.dex, M.P.mkt, M.P.pfl, M.P.liqTok, M.P.mint, M.P.vault, M.P.tok, M.P.rest, d', m', p',
    M.P.hMs, M.P.hLink, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hKey1, ← hM0Read]
    exact Nat.le_trans (Nat.sub_le_iff_le_add.mp M.hOracleFresh) (Nat.le_of_eq (Nat.add_comm _ _))
  · rw [hRunCommit]
    exact hD'AccKey
  · rw [hD'Read, hDexUnch, ← hKey0, ← hD0Read, M.hFeePost.1, hFee0M, UInt64.sub_zero]
  · rw [hRunCommit, hD'Read, ← hKey0, ← hD0Read, hFeeEq, ← hKey5, ← hKey3]
    exact hSplFlow
  · intro hSol
    rw [hRunCommit, dexLiabilityLedger_total_eq M.P.dex.key _ hD'AccKey, hD'Read, hDexUnch]
    exact M.hDexM.2 (by rwa [hD0Read, hKey0])
  · rw [hRunCommit, ← hKey1]
    exact hM'Acc
  · rw [hM'Read, hMktStPost]
    exact hSt1
  · intro hAct hPos
    rw [hM'Read] at hAct hPos ⊢
    rw [hMktStPost] at hAct
    have hPos1 : 0 < (Market.read s1 mData).oiLong ∧ 0 < (Market.read s1 mData).oiShort := by
      change 0 < sPost.readU64 (mData + Market.oiLongOff) ∧
        0 < sPost.readU64 (mData + Market.oiShortOff) at hPos
      rw [hMktPost64 Market.oiLongOff (by decide) (by decide),
        hMktPost64 Market.oiShortOff (by decide) (by decide)] at hPos
      exact hPos
    change ADL_MIN ≤ sPost.readU64 (mData + Market.adlLongOff) ∧
      ADL_MIN ≤ sPost.readU64 (mData + Market.adlShortOff)
    rw [hMktPost64 Market.adlLongOff (by decide) (by decide),
      hMktPost64 Market.adlShortOff (by decide) (by decide)]
    exact hAdl1 hAct hPos1
  · intro hOi0
    rw [hM'Read]
    have hOiM : (Market.read M.sM mData).oiLong ≤ (Market.read M.sM mData).rawBasisLong ∧
        (Market.read M.sM mData).oiShort ≤ (Market.read M.sM mData).rawBasisShort := by
      rw [M.hMktM.2.2.1, M.hMktM.2.2.2.1, M.hMktM.2.2.2.2.1, M.hMktM.2.2.2.2.2.1, hM0Read, hKey1]
      exact hOi0
    have hOiS1 := hOi1 hOiM
    change sPost.readU64 (mData + Market.oiLongOff) ≤ sPost.readU64 (mData + Market.rawBasisLongOff) ∧
      sPost.readU64 (mData + Market.oiShortOff) ≤ sPost.readU64 (mData + Market.rawBasisShortOff)
    rw [hMktPost64 Market.oiLongOff (by decide) (by decide),
      hMktPost64 Market.rawBasisLongOff (by decide) (by decide),
      hMktPost64 Market.oiShortOff (by decide) (by decide),
      hMktPost64 Market.rawBasisShortOff (by decide) (by decide)]
    exact hOiS1
  · rw [hM'Read, ← hKey1, ← hM0Read]
    exact hMktFrozen
  · rw [hRunCommit, ← hKey2]
    exact hP'Acc
  · intro k hk
    dsimp only
    intro hAct hSd
    have hMl : MAX_LEGS.toNat = 8 := by decide
    rw [hLegPostRead k (by omega)] at hAct hSd ⊢
    have hkU : (UInt64.ofNat k).toNat < 8 := by
      rw [UInt64.toNat_ofNat_of_lt' (by change k < 2 ^ 64
                                        omega)]
      omega
    by_cases hEq : UInt64.ofNat k = M.slotIdx
    · rw [hEq] at hAct hSd ⊢
      exact (hPostFreshSlot hAct hSd).trans M.hCurSlot
    · have hPostM : Leg.read sPost (legPtrAt fData (UInt64.ofNat k)) =
          Leg.read M.sM (legPtrAt fData (UInt64.ofNat k)) :=
        (hPostOth1 (UInt64.ofNat k) hkU hEq).trans (hS1LegEq (UInt64.ofNat k) hkU)
      rw [hPostM] at hAct hSd ⊢
      exact (M.hFreshM (UInt64.ofNat k) hkU hEq hAct hSd).trans M.hCurSlot
  · refine ⟨M.slotIdx.toNat, UInt64.lt_iff_toNat_lt.mp M.hi, ?_⟩
    have hj8 : M.slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp M.hi
    have hSlotEq : UInt64.ofNat M.slotIdx.toNat = M.slotIdx := UInt64.ofNat_toNat
    dsimp only
    rw [hLegPreRead M.slotIdx.toNat hj8, hLegPostRead M.slotIdx.toNat hj8, hSlotEq,
      hP'Read, hD'Read, hM'Read, ← hKey0, ← hD0Read, ← hKey1, ← hM0Read, ← hKey2, ← hP0Read, hFeeEq]
    have hFeeBound : M.liqFee.toNat ≤
        liqMaxFeeNat (Market.read b.sPre mData) (Leg.read b.sPre (legPtrAt fData M.slotIdx)).side
          (Leg.read b.sPre (legPtrAt fData M.slotIdx)).rawBasis := by
      rw [M.hLegPre.2.2.2, M.hLegPre.2.2.1, ← hRcFull, M.hFeePost.2.2.1]
      exact Nat.min_le_left _ _
    refine ⟨M.hLegPre.1, M.hLegPre.2.1, M.hLegPre.2.2.2 ▸ M.hSideNe, M.hLegPre.2.2.1 ▸ M.hRawBPos,
      hKLt, hBkLt, ?_, ?_,
      fun hF0 => hInsPost.trans (hInsEqM hF0), hFeeBound, hCapPost0, hRawPost0, hActPost0, hSidePost0, ?_⟩
    · rw [hBufPost]
      exact hBufM
    · rw [hInsPost]
      exact hInsGeM
    intro k hk hNeK
    have hMl : MAX_LEGS.toNat = 8 := by decide
    rw [hLegPostRead k (by omega), hKey2, hLegPreRead k (by omega)]
    have hkU : (UInt64.ofNat k).toNat < 8 := by
      rw [UInt64.toNat_ofNat_of_lt' (by change k < 2 ^ 64
                                        omega)]
      omega
    have hNeU : UInt64.ofNat k ≠ M.slotIdx := fun e => hNeK (by
      have := congrArg UInt64.toNat e
      rwa [UInt64.toNat_ofNat_of_lt' (by change k < 2 ^ 64
                                         omega)] at this)
    exact ((hPostOth1 (UInt64.ofNat k) hkU hNeU).trans (hS1LegEq (UInt64.ofNat k) hkU)).trans
      (M.hOtherLegsM (UInt64.ofNat k) hkU hNeU)
  · intro k a h0 h1 h2 h3 h5 hLk
    rw [hRunCommit]
    have hNotDirty : ∀ i : Fin 7, i.val ∈ ([0, 1, 2, 5, 3] : List Nat) → k ≠ b.key i := by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with e | e | e | e | e
      · have : i = 0 := Fin.ext e
        subst this
        rwa [hKey0]
      · have : i = 1 := Fin.ext e
        subst this
        rwa [hKey1]
      · have : i = 2 := Fin.ext e
        subst this
        rwa [hKey2]
      · have : i = 5 := Fin.ext e
        subst this
        rwa [hKey5]
      · have : i = 3 := Fin.ext e
        subst this
        rwa [hKey3]
    exact ⟨a, (others hLive.1 (by decide) hFrameSlots hNotDirty).1 a hLk, rfl, rfl⟩

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
