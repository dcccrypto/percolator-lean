import Percolator.Reward.Audit.RewardInitBid
import Percolator.Reward.Abi.Reward
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.TypedCpi
import Percolator.Reward.Proofs.RewardHelpers
import Percolator.Reward.Proofs.RewardCpiHelpers
import Percolator.Reward.Proofs.RewardInitCore

/-!
# Percolator.Reward.Proofs.RewardBidCore

Core building blocks for Op 2 (`SubmitBid`):
- `defaultCpi_spl_auth`: exact Agave SPL Token v1 delegate-precedence authority extraction,
- `tokenTransferChecked_default_spl`: proves unsigned `CPI.tokenTransferChecked` targets
  `splTokenProgId` under `defaultCpiHandler`,
- `submitBid_spl_auth`: lifts `defaultCpi_spl_auth` to `rewSplV1AuthOk`,
- `submitBid_rec_prep`: unifies fresh (`bidMagic = 0`) and existing (`bidMagic = MAGIC_BID`)
  `BidReceipt` branches into a single post-prep state spec.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit Percolator.Reward.Abi

theorem bid_bind_ok_rw {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s₁ : SvmState} {a : α}
    (hm : m s = .ok a s₁) : (m >>= f) s = f a s₁ := by
  show (match m s with | .ok x st => f x st | .err e st => .err e st) = f a s₁
  rw [hm]

theorem bid_chkAdd {a b r : UInt64} {u v : SvmState} (h : LeanSVM.checkedAdd64 a b u = .ok r v) :
    r = a + b ∧ a.toNat + b.toNat < 2 ^ 64 ∧ v = u := by
  unfold LeanSVM.checkedAdd64 at h
  rcases (bind_ok_iff ..).mp h with ⟨_, w, hR, hP⟩
  have hRE := require_ok_elim hR
  rw [hRE.2] at hP
  cases hP
  have hGe : a.toNat ≤ (a + b).toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hRE.1)
  have haLt := a.toNat_lt
  have hbLt := b.toNat_lt
  have hNW : a.toNat + b.toNat < 2 ^ 64 := Classical.byContradiction fun hGe64 => by
    have hMod : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 := by
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hGe64), Nat.mod_eq_of_lt (by omega)]
    have hAdd : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := UInt64.toNat_add a b
    omega
  exact ⟨rfl, hNW, rfl⟩

theorem bid_chkSub {a b err r : UInt64} {u v : SvmState}
    (h : LeanSVM.checkedSub64 a b err u = .ok r v) : r = a - b ∧ b ≤ a ∧ v = u := by
  unfold LeanSVM.checkedSub64 at h
  rcases (bind_ok_iff ..).mp h with ⟨_, w, hR, hP⟩
  have hRE := require_ok_elim hR
  rw [hRE.2] at hP
  cases hP
  exact ⟨rfl, of_decide_eq_true hRE.1, rfl⟩

theorem getSlot_preserves_priv {sl : UInt64} {u v : SvmState} (h : getSlot u = .ok sl v) :
    v.callerSlotPrivileges = u.callerSlotPrivileges ∧ v.slot = u.slot := by
  unfold getSlot at h
  obtain ⟨buf, s1, hAlloc, h1⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rc, s2, hSys, h2⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨_, s3, hReq, h3⟩ := (bind_ok_iff ..).mp h2
  obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp hReq
  cases h3
  unfold stackAlloc rawStackAlloc at hAlloc
  cases hAlloc
  unfold sysGetClock at hSys
  split at hSys
  · cases hSys
    exact ⟨rfl, rfl⟩
  · split at hSys
    · cases hSys
    · cases hSys
      exact ⟨rfl, rfl⟩

/-! ### 1. Exact SPL Token v1 Delegate-Precedence Authority Extractor -/

theorem defaultCpi_spl_auth {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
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

/-! ### 2. Unsigned `CPI.tokenTransferChecked` Program-ID & Authority Lift -/

theorem tokenTransferChecked_default_spl
    {tok src mint dst auth : AccountView} {amt : UInt64} {dec : UInt8} {s s' : SvmState}
    (hHand : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 376 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tok.toNat) (hTokNW : tok.toNat + 88 ≤ 2 ^ 64)
    (hOk : CPI.tokenTransferChecked tok src mint dst auth amt dec s = .ok () s') :
    accKey s tok = splTokenProgId := by
  have hStLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h344 : (344 : UInt64).toNat = 344 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hDef : CPI.tokenTransferChecked tok src mint dst auth amt dec =
      (do
        let accs4 ← stackAlloc 32
        storeU64 accs4 0 src
        storeU64 accs4 8 mint
        storeU64 accs4 16 dst
        storeU64 accs4 24 auth
        let s0 ← loadU64 accs4 0
        let m0 ← loadU64 accs4 8
        let d0 ← loadU64 accs4 16
        let a0 ← loadU64 accs4 24
        let buf ← stackAlloc 344
        storeU8 (buf + 328) 0 12
        storeU64 (buf + 328) 1 amt
        storeU8 (buf + 328) 9 dec
        CPI.writeMeta (buf + 40) s0 1 0
        CPI.writeMeta (buf + 40 + 16) m0 0 0
        CPI.writeMeta (buf + 40 + 32) d0 1 0
        CPI.writeMeta (buf + 40 + 48) a0 0 1
        CPI.writeAccountInfo (buf + 104) s0
        CPI.writeAccountInfo (buf + 104 + 56) m0
        CPI.writeAccountInfo (buf + 104 + 112) d0
        CPI.writeAccountInfo (buf + 104 + 168) a0
        CPI.writeInstruction buf (keyPtr tok) (buf + 40) 4 (buf + 328) 10
        let signersLen : UInt64 := if (0 : UInt64) == 0 then 0 else 1
        let rc ← sysInvokeSignedC buf (buf + 104) 4 0 signersLen
        SolanaM.require (rc == 0) rc) := rfl
  rw [hDef] at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨a4, s1, hAl1, hOk⟩
  have ⟨hA4, hA4Hi, hs1⟩ := stackAlloc_ok (n := 32) (by decide) (by omega) hAl1
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s2, h2, hOk⟩
  have hs2 := storeU64_ok_elim h2
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s3, h3, hOk⟩
  have hs3 := storeU64_ok_elim h3
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s4, h4, hOk⟩
  have hs4 := storeU64_ok_elim h4
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s5, h5, hOk⟩
  have hs5 := storeU64_ok_elim h5
  have hs5Eq : s5 = writePubkey s1 a4 ⟨src, mint, dst, auth⟩ := by
    rw [hs5, hs4, hs3, hs2, u64_add_0]
    rfl
  have hS4 := store4_u64_spec (a := a4) (v0 := src) (v1 := mint) (v2 := dst) (v3 := auth) (s := s1) (by omega)
  have hM5 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s5.mem x = s.mem x := fun x hx => by
    rw [hs5Eq, stack_preserves_above_accLo (by omega) hS4.2.2.2.2 x hx, hs1]
  have hSp5 : s5.stackSp = a4 := by
    rw [hs5Eq, hs1]
    rfl
  have hH5 : s5.cpiHandler = defaultCpiHandler := by
    rw [hs5Eq, hs1]
    exact hHand
  rcases (bind_ok_iff ..).mp hOk with ⟨_, _, hL0, hOk⟩
  cases hL0
  rcases (bind_ok_iff ..).mp hOk with ⟨_, _, hL1, hOk⟩
  cases hL1
  rcases (bind_ok_iff ..).mp hOk with ⟨_, _, hL2, hOk⟩
  cases hL2
  rcases (bind_ok_iff ..).mp hOk with ⟨_, _, hL3, hOk⟩
  cases hL3
  rcases (bind_ok_iff ..).mp hOk with ⟨buf, s16, hAl2, hOk⟩
  have ⟨hBuf, hBufHi, hs16⟩ := stackAlloc_ok (n := 344) (by decide) (by
    rw [hSp5]
    omega) hAl2
  have hBufN : buf.toNat + 344 ≤ STACK_MEM_HI.toNat := by
    rw [hSp5] at hBufHi
    omega
  have hD328 : (buf + 328).toNat = buf.toNat + 328 := u64_add_ofNat_toNat_noWrap (k := 328) (by omega)
  have hB40 : (buf + 40).toNat = buf.toNat + 40 := u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
  have hB104 : (buf + 104).toNat = buf.toNat + 104 := u64_add_ofNat_toNat_noWrap (k := 104) (by omega)
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s17, h17, hOk⟩
  have hs17 := storeU8_ok_elim h17
  have hOp17 : s17.mem (buf + 328) = 12 := by
    rw [hs17, UInt64.add_zero]
    simp [SvmState.writeU8]
  have hM17 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s17.mem x = s.mem x := fun x hx => by
    rw [hs17, UInt64.add_zero]
    have hNe : x ≠ buf + 328 := fun he => by
      subst he
      omega
    exact (mem_writeU8_ne _ _ _ _ hNe).trans (by
      rw [hs16]
      exact hM5 x hx)
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s18, h18, hOk⟩
  have hs18 := storeU64_ok_elim h18
  have hD329 : (buf + 328 + 1).toNat = buf.toNat + 329 := by
    have h := u64_add_toNat_noWrap (a := buf + 328) (b := 1) (by
      change _ + 1 < _
      omega)
    change (buf + 328 + 1).toNat = (buf + 328).toNat + 1 at h
    omega
  have hOp18 : s18.mem (buf + 328) = 12 := by
    rw [hs18]
    exact (mem_writeU64_outside_span _ _ _ _ (by omega) (by
      unfold inSpan
      omega)).trans hOp17
  have hM18 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s18.mem x = s.mem x := fun x hx => by
    rw [hs18]
    exact (mem_writeU64_outside_span _ _ _ _ (by omega) (by
      unfold inSpan
      omega)).trans (hM17 x hx)
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s19, h19, hOk⟩
  have hs19 := storeU8_ok_elim h19
  have hD337 : (buf + 328 + 9).toNat = buf.toNat + 337 := by
    have h := u64_add_toNat_noWrap (a := buf + 328) (b := 9) (by
      change _ + 9 < _
      omega)
    change (buf + 328 + 9).toNat = (buf + 328).toNat + 9 at h
    omega
  have hOp19 : s19.mem (buf + 328) = 12 := by
    rw [hs19]
    have hNe : buf + 328 ≠ buf + 328 + 9 := fun he => by
      have := congrArg UInt64.toNat he
      omega
    exact (mem_writeU8_ne _ _ _ _ hNe).trans hOp18
  have hM19 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s19.mem x = s.mem x := fun x hx => by
    rw [hs19]
    have hNe : x ≠ buf + 328 + 9 := fun he => by
      subst he
      omega
    exact (mem_writeU8_ne _ _ _ _ hNe).trans (hM18 x hx)
  have hH19 : s19.cpiHandler = defaultCpiHandler := by
    rw [hs19, hs18, hs17, hs16]
    exact hH5
  have hWmStep {p : Ptr} {a : AccountView} {w1 w2 : UInt8} {u v : SvmState}
      (hp : p.toNat + 16 ≤ buf.toNat + 328) (h : CPI.writeMeta p a w1 w2 u = .ok () v)
      (hPre : u.mem (buf + 328) = 12 ∧ u.cpiHandler = defaultCpiHandler ∧
        ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x) :
      v.mem (buf + 328) = 12 ∧ v.cpiHandler = defaultCpiHandler ∧
        ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → v.mem x = s.mem x := by
    have hs := writeMeta_ok_spec p a w1 w2 u v (by omega) h
    refine ⟨(hs.2.2.2.2.2.2.2 _ (by
      unfold inSpanNat
      omega)).trans hPre.1,
      hs.2.1.trans hPre.2.1,
      fun x hx => (hs.2.2.2.2.2.2.2 x (by
        unfold inSpanNat
        omega)).trans (hPre.2.2 x hx)⟩
  have hWiStep {p : Ptr} {a : AccountView} {u v : SvmState}
      (hp : p.toNat + 56 ≤ buf.toNat + 328) (h : CPI.writeAccountInfo p a u = .ok () v)
      (hPre : u.mem (buf + 328) = 12 ∧ u.cpiHandler = defaultCpiHandler ∧
        ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x) :
      v.mem (buf + 328) = 12 ∧ v.cpiHandler = defaultCpiHandler ∧
        ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → v.mem x = s.mem x := by
    have hs := writeAccountInfo_ok_spec p a u v (by omega) h
    refine ⟨(hs.2.2.2.2.2.2.2.2.2.2.2 _ (by
      unfold inSpanNat
      omega)).trans hPre.1,
      hs.2.1.trans hPre.2.1,
      fun x hx => (hs.2.2.2.2.2.2.2.2.2.2.2 x (by
        unfold inSpanNat
        omega)).trans (hPre.2.2 x hx)⟩
  have hAddB (k m : UInt64) (hk : (buf + k).toNat = buf.toNat + k.toNat)
      (hkm : buf.toNat + k.toNat + m.toNat < 2 ^ 64) :
      (buf + k + m).toNat = buf.toNat + k.toNat + m.toNat := by
    have h := u64_add_toNat_noWrap (a := buf + k) (b := m) (by
      rw [hk]
      exact hkm)
    rw [h, hk]
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s20, h20, hOk⟩
  have hp20 := hWmStep (by omega) h20 ⟨hOp19, hH19, hM19⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s21, h21, hOk⟩
  have hp21 := hWmStep (by
    rw [hAddB 40 16 hB40 (by
        change _ + 40 + 16 < _
        omega)]
    change buf.toNat + 40 + 16 + 16 ≤ _
    omega) h21 hp20
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s22, h22, hOk⟩
  have hp22 := hWmStep (by
    rw [hAddB 40 32 hB40 (by
        change _ + 40 + 32 < _
        omega)]
    change buf.toNat + 40 + 32 + 16 ≤ _
    omega) h22 hp21
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s23, h23, hOk⟩
  have hp23 := hWmStep (by
    rw [hAddB 40 48 hB40 (by
        change _ + 40 + 48 < _
        omega)]
    change buf.toNat + 40 + 48 + 16 ≤ _
    omega) h23 hp22
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s24, h24, hOk⟩
  have hp24 := hWiStep (by omega) h24 hp23
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s25, h25, hOk⟩
  have hp25 := hWiStep (by
    rw [hAddB 104 56 hB104 (by
        change _ + 104 + 56 < _
        omega)]
    change buf.toNat + 104 + 56 + 56 ≤ _
    omega) h25 hp24
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s26, h26, hOk⟩
  have hp26 := hWiStep (by
    rw [hAddB 104 112 hB104 (by
        change _ + 104 + 112 < _
        omega)]
    change buf.toNat + 104 + 112 + 56 ≤ _
    omega) h26 hp25
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s27, h27, hOk⟩
  have hp27 := hWiStep (by
    rw [hAddB 104 168 hB104 (by
        change _ + 104 + 168 < _
        omega)]
    change buf.toNat + 104 + 168 + 56 ≤ _
    omega) h27 hp26
  clear h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 hp20 hp21 hp22 hp23 hp24 hp25 hp26
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s28, h28, hOk⟩
  have hIxSpec := writeInstruction_ok_spec buf (keyPtr tok) (buf + 40) 4 (buf + 328) 10 s27 s28
    (by omega) h28
  have hOp28 : s28.mem (buf + 328) = 12 :=
    (hIxSpec.2.2.2.2.2.2.2.2.2 _ (by
      unfold inSpanNat
      omega)).trans hp27.1
  have hM28 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s28.mem x = s.mem x := fun x hx =>
    (hIxSpec.2.2.2.2.2.2.2.2.2 x (by
      unfold inSpanNat
      omega)).trans (hp27.2.2 x hx)
  have hH28 : s28.cpiHandler = defaultCpiHandler := hIxSpec.2.1.trans hp27.2.1
  rcases (bind_ok_iff ..).mp hOk with ⟨rc, s29, hSys, hReq⟩
  have hRc0 : rc = 0 := beq_iff_eq.mp (require_ok_elim hReq).1
  subst hRc0
  obtain ⟨_, _, _, mem', hCall, _⟩ := sysInvokeSignedC_ok0_elim buf (buf + 104) 4 0
    (if (0 : UInt64) == 0 then 0 else 1) s28 s29 hSys
  rw [hH28] at hCall
  have hPk : (decodeCpiInvocation s28.mem buf (buf + 104) 4 0
      (if (0 : UInt64) == 0 then 0 else 1) s28.callerProgramId s28.txDataAllocated
      s28.callerSlotPrivileges s28.slot s28.epochStartTimestamp s28.epoch
      s28.leaderScheduleEpoch s28.unixTimestamp s28.rent
      s28.callerSlotOrigDataLens).progKeyPtr = keyPtr tok :=
    (memReadU64_eq_readU64 s28 buf).trans hIxSpec.2.2.2.2.1
  have hDp : (decodeCpiInvocation s28.mem buf (buf + 104) 4 0
      (if (0 : UInt64) == 0 then 0 else 1) s28.callerProgramId s28.txDataAllocated
      s28.callerSlotPrivileges s28.slot s28.epochStartTimestamp s28.epoch
      s28.leaderScheduleEpoch s28.unixTimestamp s28.rent
      s28.callerSlotOrigDataLens).dataPtr = buf + 328 :=
    (memReadU64_eq_readU64 s28 (buf + 24)).trans hIxSpec.2.2.2.2.2.2.2.1
  have hSpl := defaultCpi_op12_is_spl s28.mem mem' _ (by
    rw [hDp]
    exact hOp28) hCall
  have hReadEq : readPubkey s28 (keyPtr tok) = splTokenProgId := by
    have hI := (isSplTokenV1Inv_iff_readPubkey s28 _).mp hSpl
    rw [hPk] at hI
    exact hI
  have hK8 : (keyPtr tok).toNat = tok.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hKeyMem : readPubkey s28 (keyPtr tok) = readPubkey s (keyPtr tok) :=
    readPubkey_eq_of_mem_agree (by omega) (fun x hx => hM28 x (by
      unfold inSpanNat at hx
      omega))
  exact hKeyMem.symm.trans hReadEq

theorem submitBid_spl_auth {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    (hLen8 : 8 ≤ ms.length) (hTok : S.slots.key ⟨7, by omega⟩ = splTokenProgId)
    {amt : UInt64} {dec : UInt8} {sRec sCpi : SvmState}
    (hSz2 : (S.slots.acct ⟨2, by omega⟩).data.size = 120)
    (hFrRec : MemStackOr S.slots.sPre sRec (fun x => inSpan (dataPtr (S.slots.slotPtr 2)) 120 x))
    (hHand : sRec.cpiHandler = defaultCpiHandler)
    (hSpLo : 376 ≤ sRec.stackSp.toNat) (hSpHi : sRec.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hXfer : CPI.tokenTransferChecked (S.slots.slotPtr 7) (S.slots.slotPtr 4) (S.slots.slotPtr 6)
      (S.slots.slotPtr 5) (S.slots.slotPtr 3) amt dec sRec = .ok () sCpi) :
    rewSplV1AuthOk (S.slots.acct ⟨4, by omega⟩) (S.slots.key ⟨3, by omega⟩) amt := by
  have hStLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hInfo2 := S.slots.slot_info (S.nonDup ⟨2, by omega⟩)
  have hInfo3 := S.slots.slot_info (S.nonDup ⟨3, by omega⟩)
  have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h65n : (65 : UInt64).toNat = 65 := rfl
  have hInfo4 := S.slots.slot_info (S.nonDup ⟨4, by omega⟩)
  have hInfo5 := S.slots.slot_info (S.nonDup ⟨5, by omega⟩)
  have hInfo7 := S.slots.slot_info (S.nonDup ⟨7, by omega⟩)
  dsimp only at hInfo2 hInfo3 hInfo4 hInfo5 hInfo7
  have hRecEqSlot {j : Nat} (hj : j < ms.length) (hne : j ≠ 2) :
      ∀ x, inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, hj⟩).data.size x →
        sRec.mem x = S.slots.sPre.mem x := by
    intro x hx
    have hInfoJ := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
    dsimp only at hInfoJ
    apply hFrRec x
    rintro (hLt | hIn2)
    · unfold inSlotFull inSpanNat at hx
      omega
    · have hIn2F : inSlotFull (S.slots.slotPtr 2) (S.slots.acct ⟨2, by omega⟩).data.size x := by
        have hD2 : (dataPtr (S.slots.slotPtr 2)).toNat = (S.slots.slotPtr 2).toNat + 88 :=
          u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
        unfold inSlotFull inSpanNat
        unfold inSpan at hIn2
        change (dataPtr (S.slots.slotPtr 2)).toNat ≤ x.toNat ∧
          x.toNat < (dataPtr (S.slots.slotPtr 2)).toNat + 120 at hIn2
        omega
      exact slot_inSlotFull_disjoint S (i := j) (j := 2) hj (by omega) hne hx hIn2F
  have hDef : CPI.tokenTransferChecked (S.slots.slotPtr 7) (S.slots.slotPtr 4) (S.slots.slotPtr 6)
      (S.slots.slotPtr 5) (S.slots.slotPtr 3) amt dec sRec =
      (do
        let accs4 ← stackAlloc 32
        storeU64 accs4 0 (S.slots.slotPtr 4)
        storeU64 accs4 8 (S.slots.slotPtr 6)
        storeU64 accs4 16 (S.slots.slotPtr 5)
        storeU64 accs4 24 (S.slots.slotPtr 3)
        mirrorExecTransferChecked (S.slots.slotPtr 7) accs4 amt dec 0) sRec := rfl
  rw [hDef] at hXfer
  rcases (bind_ok_iff ..).mp hXfer with ⟨a, s1, hAlloc, hXfer⟩
  have ⟨hA4, hA4Hi, hs1⟩ := stackAlloc_ok (n := 32) (by decide) (by omega) hAlloc
  rcases (bind_ok_iff ..).mp hXfer with ⟨_, s2, hW0, hXfer⟩
  have hs2 := storeU64_ok_elim hW0
  rcases (bind_ok_iff ..).mp hXfer with ⟨_, s3, hW1, hXfer⟩
  have hs3 := storeU64_ok_elim hW1
  rcases (bind_ok_iff ..).mp hXfer with ⟨_, s4, hW2, hXfer⟩
  have hs4 := storeU64_ok_elim hW2
  rcases (bind_ok_iff ..).mp hXfer with ⟨_, sA, hW3, hExec⟩
  have hsA := storeU64_ok_elim hW3
  have hsAEq : sA = writePubkey s1 a
      ⟨S.slots.slotPtr 4, S.slots.slotPtr 6, S.slots.slotPtr 5, S.slots.slotPtr 3⟩ := by
    rw [hsA, hs4, hs3, hs2, u64_add_0]
    rfl
  have hS4 := store4_u64_spec (a := a) (v0 := S.slots.slotPtr 4) (v1 := S.slots.slotPtr 6)
    (v2 := S.slots.slotPtr 5) (v3 := S.slots.slotPtr 3) (s := s1) (by omega)
  have hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = sRec.mem x := fun x hx => by
    rw [hsAEq, stack_preserves_above_accLo (by omega) hS4.2.2.2.2 x hx, hs1]
  have hSpA : sA.stackSp = a := by
    rw [hsAEq, hs1]
    rfl
  have hHandA : sA.cpiHandler = defaultCpiHandler := by
    rw [hsAEq, hs1]
    exact hHand
  have hK7 : (keyPtr (S.slots.slotPtr 7)).toNat = (S.slots.slotPtr 7).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hTokIdRec : accKey sRec (S.slots.slotPtr 7) = splTokenProgId := by
    have h1 : readPubkey sRec (keyPtr (S.slots.slotPtr 7)) =
        readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 7)) :=
      readPubkey_eq_of_mem_agree (s1 := sRec) (s2 := S.slots.sPre) (by omega) (fun x hx =>
        hRecEqSlot (j := 7) (by omega) (by decide) x (by
          unfold inSlotFull
          unfold inSpanNat at hx ⊢
          omega))
    exact h1.trans ((S.facts 7 (by omega)).key.trans hTok)
  have hTokIdA : accKey sA (S.slots.slotPtr 7) = splTokenProgId :=
    (key_eq_abv _ hInfo7.1 (by omega) hAbvA).trans hTokIdRec
  obtain ⟨sPrep, _, _, proposedMem, _, _, _, hAboveEq, _, _, _, _, _, _, _, _, _, hInvDP, hInvDL, hOp12, hAmt,
    hInvInfos, ⟨hInvMPtr, hInvMLen, hMPtrNe0, hMR0, hMR1, hMR2, hMR3⟩, hProgSpl, _, hDefOk, _⟩ :=
    mirrorExecTransferChecked_base (defaultCpiHandler_satisfies_cpiPolicyAgave pid)
      (source := S.slots.slotPtr 4) (mint := S.slots.slotPtr 6)
      (dest := S.slots.slotPtr 5) (authority := S.slots.slotPtr 3)
      hHandA (by
          rw [hSpA]
          omega) (by
          rw [hSpA]
          omega)
      (hsAEq ▸ hS4.1) (hsAEq ▸ hS4.2.1) (hsAEq ▸ hS4.2.2.1) (hsAEq ▸ hS4.2.2.2.1)
      hInfo7.1 (by omega) hTokIdA hInfo4.1 (by omega) hInfo5.1 (by omega) hExec
  obtain ⟨dst', auth', _, _, _, _, hAuthKey, hInvRes⟩ :=
    resolveDefaultCpiInfos_splTransferChecked_of_metas4 sPrep.mem proposedMem _ _ _ _ _
      hProgSpl (by
          rw [hInvDL]
          decide) (by
          rw [hInvDP]
          exact hOp12)
      hInvInfos hInvMLen hMPtrNe0
      (by
          rw [hInvMPtr]
          exact hMR0) (by
          rw [hInvMPtr]
          exact hMR1)
      (by
          rw [hInvMPtr]
          exact hMR2) (by
          rw [hInvMPtr]
          exact hMR3) hDefOk
  have hTC := defaultCpiHandler_splTransferChecked_ok sPrep.mem proposedMem _ _ _ dst' auth' []
    hProgSpl (by
        rw [hInvDL]
        decide) (by
        rw [hInvDP]
        exact hOp12) hInvRes hDefOk
  have hSrcLenA : sA.readU64 (S.slots.slotPtr 4 + ABI.accDataLenOffset) = 165 := hTC.2.2.2.2.2.2.1
  have h80_4 : (S.slots.slotPtr 4 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 4).toNat + 80 :=
    u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
  have hSrcSz : (S.slots.acct ⟨4, by omega⟩).data.size = 165 := by
    have h1 : sRec.readU64 (S.slots.slotPtr 4 + ABI.accDataLenOffset) = 165 := by
      rw [← u64_eq_abv _ (by omega) (by omega) hAbvA]
      exact hSrcLenA
    have h2 : sRec.readU64 (S.slots.slotPtr 4 + ABI.accDataLenOffset) =
        S.slots.sPre.readU64 (S.slots.slotPtr 4 + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) (fun x hx => hRecEqSlot (j := 4) (by omega) (by decide) x (by
        unfold inSlotFull inSpanNat
        unfold inSpan at hx
        change (S.slots.slotPtr 4 + ABI.accDataLenOffset).toNat ≤ x.toNat ∧
          x.toNat < (S.slots.slotPtr 4 + ABI.accDataLenOffset).toNat + 8 at hx
        omega))
    have h3 : S.slots.sPre.readU64 (S.slots.slotPtr 4 + ABI.accDataLenOffset) = 165 := h2.symm.trans h1
    rw [(S.facts 4 (by omega)).dataLen] at h3
    have h4 := congrArg UInt64.toNat h3
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h4
    exact h4
  have hRaw := defaultCpi_spl_auth hProgSpl (by
      rw [hInvDL]
      decide) (by
      rw [hInvDP]
      exact hOp12) hInvRes hDefOk
  rw [hInvDP, hAmt] at hRaw
  have hAbvRec : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = sRec.mem x :=
    fun x hx => (hAboveEq x hx).trans (hAbvA x hx)
  have hD4 : (dataPtr (S.slots.slotPtr 4)).toNat = (S.slots.slotPtr 4).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hK3 : (keyPtr (S.slots.slotPtr 3)).toNat = (S.slots.slotPtr 3).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hAuthKey0 : readPubkey sPrep auth'.keyPtr = S.slots.key ⟨3, by omega⟩ := by
    have hEq := (memEq32_iff_readPubkey sPrep auth'.keyPtr (keyPtr (S.slots.slotPtr 3))).mp hAuthKey
    have hK3A := key_eq_abv (S.slots.slotPtr 3) hInfo3.1 (by omega) hAbvRec
    have hRecK3 : readPubkey sRec (keyPtr (S.slots.slotPtr 3)) = S.slots.key ⟨3, by omega⟩ := by
      have h1 := readPubkey_eq_of_mem_agree (s1 := sRec) (s2 := S.slots.sPre)
        (p := keyPtr (S.slots.slotPtr 3)) (by omega) (fun x hx =>
        hRecEqSlot (j := 3) (by omega) (by decide) x (by
          unfold inSlotFull
          unfold inSpanNat at hx ⊢
          omega))
      exact h1.trans (S.facts 3 (by omega)).key
    exact hEq.trans (hK3A.trans hRecK3)
  have h4PrepEq : ∀ x, inSpanNat (dataPtr (S.slots.slotPtr 4)) 165 x → sPrep.mem x = S.slots.sPre.mem x := by
    intro x hx
    unfold inSpanNat at hx
    exact (hAbvRec x (by omega)).trans (hRecEqSlot (j := 4) (by omega) (by decide) x (by
      unfold inSlotFull inSpanNat
      omega))
  have hRd4U32 (off : UInt64) (ho : off.toNat + 4 ≤ 165) :
      sPrep.readU32 (dataPtr (S.slots.slotPtr 4) + off) = S.slots.sPre.readU32 (dataPtr (S.slots.slotPtr 4) + off) := by
    have h4n : (4 : UInt64).toNat = 4 := rfl
    have hA : (dataPtr (S.slots.slotPtr 4) + off).toNat = (dataPtr (S.slots.slotPtr 4)).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact readU32_eq_of_memEqRange (by omega) (fun x hx => h4PrepEq x (by
      unfold inSpan at hx
      unfold inSpanNat
      omega))
  have hRd4U64 (off : UInt64) (ho : off.toNat + 8 ≤ 165) :
      sPrep.readU64 (dataPtr (S.slots.slotPtr 4) + off) = S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 4) + off) := by
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have hA : (dataPtr (S.slots.slotPtr 4) + off).toNat = (dataPtr (S.slots.slotPtr 4)).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by omega) (fun x hx => h4PrepEq x (by
      unfold inSpan at hx
      unfold inSpanNat
      omega))
  have hRd4Pk (off : UInt64) (ho : off.toNat + 32 ≤ 165) :
      readPubkey sPrep (dataPtr (S.slots.slotPtr 4) + off) =
        readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 4) + off) := by
    have hA : (dataPtr (S.slots.slotPtr 4) + off).toNat = (dataPtr (S.slots.slotPtr 4)).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact readPubkey_eq_of_mem_agree (by omega) (fun x hx => h4PrepEq x (by
      unfold inSpanNat at hx ⊢
      omega))
  have hOptEq : sPrep.readU32 (dataPtr (S.slots.slotPtr 4) + 72) = (S.slots.acct ⟨4, by omega⟩).splDelegateOpt :=
    (hRd4U32 72 (by decide)).trans ((S.facts 4 (by omega)).readU32 72 (by
      rw [hSrcSz]
      decide))
  have hDelPkEq : readPubkey sPrep (dataPtr (S.slots.slotPtr 4) + 76) = (S.slots.acct ⟨4, by omega⟩).splDelegate :=
    (hRd4Pk 76 (by decide)).trans ((S.facts 4 (by omega)).readPubkey 76 (by
      rw [hSrcSz]
      decide))
  rcases hRaw with ⟨hOwn, hNotDel⟩ | ⟨hOpt, hDel, hDelAmt⟩
  · left
    have h1 := (memEq32_iff_readPubkey sPrep _ _).mp hOwn
    have h2 : readPubkey sPrep (dataPtr (S.slots.slotPtr 4) + 32) = (S.slots.acct ⟨4, by omega⟩).splOwner :=
      (hRd4Pk 32 (by decide)).trans ((S.facts 4 (by omega)).readPubkey 32 (by
        rw [hSrcSz]
        decide))
    refine ⟨h2.symm.trans (h1.trans hAuthKey0), ?_⟩
    rcases hNotDel with hOptNe | hDelNe
    · exact Or.inl (fun h => hOptNe (hOptEq.trans h))
    · exact Or.inr (fun h => Bool.false_ne_true (hDelNe.symm.trans
        ((memEq32_iff_readPubkey sPrep _ _).mpr (hDelPkEq.trans (h.trans hAuthKey0.symm)))))
  · right
    have hAmt0 : amt ≤ (S.slots.acct ⟨4, by omega⟩).splDelegatedAmount := by
      have h1 : sPrep.readU64 (dataPtr (S.slots.slotPtr 4) + 121) =
          (S.slots.acct ⟨4, by omega⟩).splDelegatedAmount :=
        (hRd4U64 121 (by decide)).trans ((S.facts 4 (by omega)).readU64 121 (by
          rw [hSrcSz]
          decide))
      rw [← h1]
      exact hDelAmt
    exact ⟨hOptEq.symm.trans hOpt,
      hDelPkEq.symm.trans (((memEq32_iff_readPubkey sPrep _ _).mp hDel).trans hAuthKey0), hAmt0⟩

/-! ### 3. `BidReceipt` Fresh-Init / Existing-Check Spec -/

theorem submitBid_rec_prep {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid) (hLen8 : 8 ≤ ms.length)
    {sMid sRec : SvmState} {epId : UInt64}
    (hSz2 : (S.slots.acct ⟨2, by omega⟩).data.size = 120)
    (hMidSp : sMid.stackSp = S.slots.sPre.stackSp - 40)
    (hMidHand : sMid.cpiHandler = defaultCpiHandler)
    (hMidPriv : sMid.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hMidSlot : sMid.slot = c.slot)
    (hMidFr : MemStackOr S.slots.sPre sMid (fun _ => False))
    (hRecStep :
      let cfg := S.slots.slotPtr 0
      let epochAcc := S.slots.slotPtr 1
      let bidReceipt := S.slots.slotPtr 2
      let bidder := S.slots.slotPtr 3
      let rData := dataPtr bidReceipt
      let rMagic := sMid.readU32 (rData + BidOff.magic)
      (if rMagic == 0 then do
        SolanaM.require (← AccountView.isSigner bidReceipt) Err.missingRequiredSignature
        CPI.zeroWords rData 0 (BidOff.size >>> 3)
        storeU32 rData BidOff.magic MAGIC_BID
        pubkeyCopy (rData + BidOff.cfg) (keyPtr cfg)
        pubkeyCopy (rData + BidOff.epochAcc) (keyPtr epochAcc)
        pubkeyCopy (rData + BidOff.bidder) (keyPtr bidder)
        storeU64 rData BidOff.epochId epId
      else do
        SolanaM.require (rMagic == MAGIC_BID) PErr.invalidMagic
        SolanaM.require (← pubkeyEq (rData + BidOff.cfg) (keyPtr cfg)) RErr.epochMismatch
        SolanaM.require (← pubkeyEq (rData + BidOff.epochAcc) (keyPtr epochAcc)) RErr.epochMismatch
        SolanaM.require (← pubkeyEq (rData + BidOff.bidder) (keyPtr bidder)) PErr.unauthorized
        SolanaM.require ((← loadU64 rData BidOff.epochId) == epId) RErr.epochMismatch) sMid = .ok () sRec) :
    let r0 := (S.slots.acct ⟨2, by omega⟩).data
    let prevAmt := if bidMagic r0 = 0 then 0 else bidAmount r0
    sRec.stackSp = S.slots.sPre.stackSp - 40 ∧
    sRec.cpiHandler = defaultCpiHandler ∧
    sRec.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges ∧
    sRec.slot = c.slot ∧
    MemStackOr S.slots.sPre sRec (fun x => inSpan (dataPtr (S.slots.slotPtr 2)) 120 x) ∧
    (bidMagic r0 = 0 → S.slots.key ⟨2, by omega⟩ ∈ sg) ∧
    (bidMagic r0 ≠ 0 →
      bidMagic r0 = MAGIC_BID ∧ bidCfg r0 = S.slots.key ⟨0, by omega⟩ ∧
      bidEpochAcc r0 = S.slots.key ⟨1, by omega⟩ ∧ bidBidder r0 = S.slots.key ⟨3, by omega⟩ ∧
      bidEpochId r0 = epId) ∧
    sRec.readU32 (dataPtr (S.slots.slotPtr 2) + BidOff.magic) = MAGIC_BID ∧
    readPubkey sRec (dataPtr (S.slots.slotPtr 2) + BidOff.cfg) = S.slots.key ⟨0, by omega⟩ ∧
    readPubkey sRec (dataPtr (S.slots.slotPtr 2) + BidOff.epochAcc) = S.slots.key ⟨1, by omega⟩ ∧
    readPubkey sRec (dataPtr (S.slots.slotPtr 2) + BidOff.bidder) = S.slots.key ⟨3, by omega⟩ ∧
    sRec.readU64 (dataPtr (S.slots.slotPtr 2) + BidOff.epochId) = epId ∧
    sRec.readU64 (dataPtr (S.slots.slotPtr 2) + BidOff.amount) = prevAmt := by
  have hStLt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hMidAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sMid.mem x = S.slots.sPre.mem x := fun x hx =>
    hMidFr x (by
        rintro (hLt | hF)
        · omega
        · exact hF)
  have hInfo0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
  have hInfo1 := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
  have hInfo2 := S.slots.slot_info (S.nonDup ⟨2, by omega⟩)
  have hInfo3 := S.slots.slot_info (S.nonDup ⟨3, by omega⟩)
  dsimp only at hInfo0 hInfo1 hInfo2 hInfo3
  have hD2 : (dataPtr (S.slots.slotPtr 2)).toNat = (S.slots.slotPtr 2).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hR2Hi : (dataPtr (S.slots.slotPtr 2)).toNat + 120 < 2 ^ 64 := by omega
  have hOff (off : UInt64) (ho : off.toNat ≤ 120) :
      (dataPtr (S.slots.slotPtr 2) + off).toNat = (dataPtr (S.slots.slotPtr 2)).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hN4 : (4 : UInt64).toNat = 4 := rfl
  have hN8 : (8 : UInt64).toNat = 8 := rfl
  have hN32 : (32 : UInt64).toNat = 32 := rfl
  have hN120 : (120 : UInt64).toNat = 120 := rfl
  have hOff8 : BidOff.cfg.toNat = 8 := rfl
  have hOff40 : BidOff.epochAcc.toNat = 40 := rfl
  have hOff72 : BidOff.bidder.toNat = 72 := rfl
  have hOff104 : BidOff.epochId.toNat = 104 := rfl
  have hOff112 : BidOff.amount.toNat = 112 := rfl
  have hMidR2 : ∀ x, inSpan (dataPtr (S.slots.slotPtr 2)) 120 x → sMid.mem x = S.slots.sPre.mem x := by
    intro x hx
    unfold inSpan at hx
    exact hMidAbv x (by omega)
  have hRMagEq : sMid.readU32 (dataPtr (S.slots.slotPtr 2) + BidOff.magic) =
      bidMagic (S.slots.acct ⟨2, by omega⟩).data := by
    rw [show BidOff.magic = 0 from rfl, u64_add_0]
    have h1 := readU32_eq_of_memEqRange (s1 := sMid) (s2 := S.slots.sPre) (a := dataPtr (S.slots.slotPtr 2))
      (by omega) (fun x hx => hMidR2 x (by
        unfold inSpan at hx ⊢
        omega))
    rw [h1]
    have h2 := (S.facts 2 (by omega)).readU32 0 (by
      rw [hSz2]
      decide)
    rw [u64_add_0] at h2
    exact h2
  dsimp only at hRecStep
  by_cases hMag0 : (sMid.readU32 (dataPtr (S.slots.slotPtr 2) + BidOff.magic) == 0) = true
  · rw [ite_eq_left hMag0] at hRecStep
    have hBM0 : bidMagic (S.slots.acct ⟨2, by omega⟩).data = 0 := hRMagEq.symm.trans (beq_iff_eq.mp hMag0)
    rcases (bind_ok_iff ..).mp hRecStep with ⟨_, _, hSgL, hRecStep⟩
    cases hSgL
    rcases (bind_ok_iff ..).mp hRecStep with ⟨_, _, hReqSg, hRecStep⟩
    have hSg2Mid : sMid.readU8 (S.slots.slotPtr 2 + ABI.accIsSignerOffset) ≠ 0 :=
      bne_iff_ne.mp (rew_req_elim hReqSg).1
    rw [(rew_req_elim hReqSg).2] at hRecStep
    have hSg2In : S.slots.key ⟨2, by omega⟩ ∈ sg := by
      have h1 : (S.slots.slotPtr 2 + ABI.accIsSignerOffset).toNat = (S.slots.slotPtr 2).toNat + 1 :=
        u64_add_ofNat_toNat_noWrap (k := 1) (by omega)
      have hEq : sMid.readU8 (S.slots.slotPtr 2 + ABI.accIsSignerOffset) =
          S.slots.sPre.readU8 (S.slots.slotPtr 2 + ABI.accIsSignerOffset) := hMidAbv _ (by omega)
      rw [hEq] at hSg2Mid
      exact (serializeTx_isSigner_iff c ms sg ix pid S.bounds.1 S.bounds.2.1 S.bounds.2.2 (by omega : 2 < ms.length)
        (S.slots.hNonDup ⟨2, by omega⟩ (S.nonDup ⟨2, by omega⟩))).mp hSg2Mid
    rcases (bind_ok_iff ..).mp hRecStep with ⟨_, sZ, hZw, hRecStep⟩
    have hZwSpan := zeroWords_span (base := dataPtr (S.slots.slotPtr 2)) (sz := BidOff.size)
      ⟨by omega, by
        change (dataPtr (S.slots.slotPtr 2)).toNat + 120 < 2 ^ 64
        omega⟩ (by decide) hZw
    have hZwMeta := zeroWords_preservesMeta hZw
    rcases (bind_ok_iff ..).mp hRecStep with ⟨_, s1, h1, hRecStep⟩
    have hs1 := rew_st32_elim h1
    rcases (bind_ok_iff ..).mp hRecStep with ⟨_, s2, h2, hRecStep⟩
    rcases (bind_ok_iff ..).mp hRecStep with ⟨_, s3, h3, hRecStep⟩
    rcases (bind_ok_iff ..).mp hRecStep with ⟨_, s4, h4, h5⟩
    have hs5 := rew_st64_elim h5
    have hDisjK (j : Nat) (hj : j < ms.length) (hne : j ≠ 2) :
        spansDisjoint (dataPtr (S.slots.slotPtr 2)) 120 (keyPtr (S.slots.slotPtr j)) 32 ∧
        (keyPtr (S.slots.slotPtr j)).toNat + 32 ≤ 2 ^ 64 := by
      have hIj := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
      dsimp only at hIj
      have hKJ : (keyPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 8 :=
        u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
      have hD := S.slotSpanDisjoint (i := ⟨2, by omega⟩) (j := ⟨j, hj⟩) (fun h => hne (by
        have hV := congrArg Fin.val h
        dsimp only at hV
        omega)) (wi := 208) (wj := 40) (by
        unfold FrameAuto.slotSize
        have h208 : (208 : UInt64).toNat = 208 := rfl
        omega) (by
        unfold FrameAuto.slotSize
        have h40n : (40 : UInt64).toNat = 40 := rfl
        omega)
      unfold spansDisjoint at hD ⊢
      dsimp only at hD
      have h208 : (208 : UInt64).toNat = 208 := rfl
      have h40n : (40 : UInt64).toNat = 40 := rfl
      have h120n : (120 : UInt64).toNat = 120 := rfl
      have h32n : (32 : UInt64).toNat = 32 := rfl
      exact ⟨by omega, by omega⟩
    have hD0 := hDisjK 0 (by omega) (by decide)
    have hD1 := hDisjK 1 (by omega) (by decide)
    have hD3 := hDisjK 3 (by omega) (by decide)
    have hO8 := hOff BidOff.cfg (by decide)
    have hO40 := hOff BidOff.epochAcc (by decide)
    have hO72 := hOff BidOff.bidder (by decide)
    have hO104 := hOff BidOff.epochId (by decide)
    have hO112 := hOff BidOff.amount (by decide)
    have hs2 := (pubkeyCopy_ok_iff _ _ _ _ (by
        unfold spansDisjoint at hD0 ⊢
        omega) (by omega) hD0.2).mp h2
    have hs3 := (pubkeyCopy_ok_iff _ _ _ _ (by
        unfold spansDisjoint at hD1 ⊢
        omega) (by omega) hD1.2).mp h3
    have hs4 := (pubkeyCopy_ok_iff _ _ _ _ (by
        unfold spansDisjoint at hD3 ⊢
        omega) (by omega) hD3.2).mp h4
    have hKPre (j : Nat) (hj : j < ms.length) :
        readPubkey sMid (keyPtr (S.slots.slotPtr j)) = S.slots.key ⟨j, hj⟩ := by
      have hIj := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
      dsimp only at hIj
      have hKJ : (keyPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 8 :=
        u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
      have h1 := readPubkey_eq_of_mem_agree (s1 := sMid) (s2 := S.slots.sPre)
        (p := keyPtr (S.slots.slotPtr j)) (by omega) (fun x hx =>
        hMidAbv x (by
            unfold inSpanNat at hx
            omega))
      exact h1.trans (S.facts j hj).key
    have hOut1 : ∀ x, ¬ inSpan (dataPtr (S.slots.slotPtr 2)) 120 x → s1.mem x = sMid.mem x := fun x hx => by
      rw [hs1, show BidOff.magic = 0 from rfl, u64_add_0,
        mem_writeU32_outside_span _ _ _ _ (by omega) (fun hin => hx (by
          unfold inSpan at hin ⊢
          omega))]
      exact hZwSpan.2.1 x hx
    have hOut2 : ∀ x, ¬ inSpan (dataPtr (S.slots.slotPtr 2)) 120 x → s2.mem x = sMid.mem x := fun x hx => by
      rw [hs2, mem_writePubkey_outside_span _ _ _ _ (by omega) (fun hin => hx (by
        unfold inSpan at hin ⊢
        omega))]
      exact hOut1 x hx
    have hOut3 : ∀ x, ¬ inSpan (dataPtr (S.slots.slotPtr 2)) 120 x → s3.mem x = sMid.mem x := fun x hx => by
      rw [hs3, mem_writePubkey_outside_span _ _ _ _ (by omega) (fun hin => hx (by
        unfold inSpan at hin ⊢
        omega))]
      exact hOut2 x hx
    have hOut4 : ∀ x, ¬ inSpan (dataPtr (S.slots.slotPtr 2)) 120 x → s4.mem x = sMid.mem x := fun x hx => by
      rw [hs4, mem_writePubkey_outside_span _ _ _ _ (by omega) (fun hin => hx (by
        unfold inSpan at hin ⊢
        omega))]
      exact hOut3 x hx
    have hOut5 : ∀ x, ¬ inSpan (dataPtr (S.slots.slotPtr 2)) 120 x → sRec.mem x = sMid.mem x := fun x hx => by
      rw [hs5, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => hx (by
        unfold inSpan at hin ⊢
        omega))]
      exact hOut4 x hx
    have hFrRec : MemStackOr S.slots.sPre sRec (fun x => inSpan (dataPtr (S.slots.slotPtr 2)) 120 x) := by
      intro x hx
      exact (hOut5 x (fun hin => hx (Or.inr hin))).trans
        (hMidFr x (fun h => by
            rcases h with hLt | hF
            · exact hx (Or.inl hLt)
            · exact hF))
    have hKAt {st : SvmState} {j : Nat} (hj : j < ms.length) (hne : j ≠ 2)
        (hOut : ∀ x, ¬ inSpan (dataPtr (S.slots.slotPtr 2)) 120 x → st.mem x = sMid.mem x) :
        readPubkey st (keyPtr (S.slots.slotPtr j)) = S.slots.key ⟨j, hj⟩ := by
      have hDj := hDisjK j hj hne
      rw [readPubkey_eq_of_mem_agree (s1 := st) (s2 := sMid) hDj.2 (fun x hx => hOut x (fun hin => by
        unfold spansDisjoint at hDj
        unfold inSpan at hin
        unfold inSpanNat at hx
        omega))]
      exact hKPre j hj
    have hRdK1 := hKAt (st := s1) (j := 0) (by omega) (by decide) hOut1
    have hRdK2 := hKAt (st := s2) (j := 1) (by omega) (by decide) hOut2
    have hRdK3 := hKAt (st := s3) (j := 3) (by omega) (by decide) hOut3
    refine ⟨by
        rw [hs5, hs4, hs3, hs2, hs1]
        exact hZwMeta.2.2.2.2.trans hMidSp,
      by
        rw [hs5, hs4, hs3, hs2, hs1]
        exact hZwMeta.1.trans hMidHand,
      by
        rw [hs5, hs4, hs3, hs2, hs1]
        exact hZwMeta.2.2.2.1.trans hMidPriv,
      by
        rw [hs5, hs4, hs3, hs2, hs1]
        exact hZwMeta.2.2.1.trans hMidSlot,
      hFrRec, fun _ => hSg2In, fun hNe => absurd hBM0 hNe, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show BidOff.magic = 0 from rfl, u64_add_0]
      have hEq := readU32_eq_of_memEqRange (s1 := sRec) (s2 := s1) (a := dataPtr (S.slots.slotPtr 2))
        (by omega) (fun x hx => by
          unfold inSpan at hx
          rw [hs5, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => by
              unfold inSpan at hin
              omega),
            hs4, mem_writePubkey_outside_span _ _ _ _ (by omega) (fun hin => by
              unfold inSpan at hin
              omega),
            hs3, mem_writePubkey_outside_span _ _ _ _ (by omega) (fun hin => by
              unfold inSpan at hin
              omega),
            hs2, mem_writePubkey_outside_span _ _ _ _ (by omega) (fun hin => by
              unfold inSpan at hin
              omega)])
      rw [hEq, hs1, show BidOff.magic = 0 from rfl, u64_add_0, readU32_writeU32_same]
    · have hEq := readPubkey_eq_of_mem_agree (s1 := sRec) (s2 := s2)
        (p := dataPtr (S.slots.slotPtr 2) + BidOff.cfg) (by omega) (fun x hx => by
          unfold inSpanNat at hx
          rw [hs5, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => by
              unfold inSpan at hin
              omega),
            hs4, mem_writePubkey_outside_span _ _ _ _ (by omega) (fun hin => by
              unfold inSpan at hin
              omega),
            hs3, mem_writePubkey_outside_span _ _ _ _ (by omega) (fun hin => by
              unfold inSpan at hin
              omega)])
      rw [hEq, hs2, readPubkey_writePubkey_same _ _ _ (by omega), hRdK1]
    · have hEq := readPubkey_eq_of_mem_agree (s1 := sRec) (s2 := s3)
        (p := dataPtr (S.slots.slotPtr 2) + BidOff.epochAcc) (by omega) (fun x hx => by
          unfold inSpanNat at hx
          rw [hs5, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => by
              unfold inSpan at hin
              omega),
            hs4, mem_writePubkey_outside_span _ _ _ _ (by omega) (fun hin => by
              unfold inSpan at hin
              omega)])
      rw [hEq, hs3, readPubkey_writePubkey_same _ _ _ (by omega), hRdK2]
    · have hEq := readPubkey_eq_of_mem_agree (s1 := sRec) (s2 := s4)
        (p := dataPtr (S.slots.slotPtr 2) + BidOff.bidder) (by omega) (fun x hx => by
          unfold inSpanNat at hx
          rw [hs5, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => by
              unfold inSpan at hin
              omega)])
      rw [hEq, hs4, readPubkey_writePubkey_same _ _ _ (by omega), hRdK3]
    · rw [hs5, readU64_writeU64_same']
    · simp only [hBM0, ↓reduceIte]
      have hAll0 : ∀ x, inSpan (dataPtr (S.slots.slotPtr 2) + BidOff.amount) 8 x → sRec.mem x = 0 := by
        intro x hx
        unfold inSpan at hx
        rw [hs5, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => by
            unfold inSpan at hin
            omega),
          hs4, mem_writePubkey_outside_span _ _ _ _ (by omega) (fun hin => by
            unfold inSpan at hin
            omega),
          hs3, mem_writePubkey_outside_span _ _ _ _ (by omega) (fun hin => by
            unfold inSpan at hin
            omega),
          hs2, mem_writePubkey_outside_span _ _ _ _ (by omega) (fun hin => by
            unfold inSpan at hin
            omega),
          hs1, show BidOff.magic = 0 from rfl, u64_add_0,
          mem_writeU32_outside_span _ _ _ _ (by omega) (fun hin => by
            unfold inSpan at hin
            omega)]
        exact hZwSpan.1 x (by
          unfold inSpan
          have hSzB : BidOff.size.toNat = 120 := rfl
          omega)
      have hEq := readU64_eq_of_memEqRange (s1 := sRec) (s2 := { sRec with mem := fun _ => 0 })
        (a := dataPtr (S.slots.slotPtr 2) + BidOff.amount) (by omega) hAll0
      rw [hEq]
      simp [SvmState.readU64, SvmState.readU32]
  · rw [ite_eq_right hMag0] at hRecStep
    have hBMNe : bidMagic (S.slots.acct ⟨2, by omega⟩).data ≠ 0 := by
      intro h0
      exact hMag0 (beq_iff_eq.mpr (hRMagEq.trans h0))
    rcases (bind_ok_iff ..).mp hRecStep with ⟨_, _, hReqM, hRecStep⟩
    have hMagEq : sMid.readU32 (dataPtr (S.slots.slotPtr 2) + BidOff.magic) = MAGIC_BID :=
      beq_iff_eq.mp (rew_req_elim hReqM).1
    rw [(rew_req_elim hReqM).2] at hRecStep
    rcases (bind_ok_iff ..).mp hRecStep with ⟨bC, _, hPkC, hRecStep⟩
    obtain ⟨hBC, hEqC⟩ := (pubkeyEq_ok_iff ..).mp hPkC
    rw [hEqC] at hRecStep
    rcases (bind_ok_iff ..).mp hRecStep with ⟨_, _, hRC, hRecStep⟩
    have hCfgEq : readPubkey sMid (dataPtr (S.slots.slotPtr 2) + BidOff.cfg) =
        readPubkey sMid (keyPtr (S.slots.slotPtr 0)) :=
      of_decide_eq_true (hBC.symm.trans (rew_req_elim hRC).1)
    rw [(rew_req_elim hRC).2] at hRecStep
    rcases (bind_ok_iff ..).mp hRecStep with ⟨bE, _, hPkE, hRecStep⟩
    obtain ⟨hBE, hEqE⟩ := (pubkeyEq_ok_iff ..).mp hPkE
    rw [hEqE] at hRecStep
    rcases (bind_ok_iff ..).mp hRecStep with ⟨_, _, hRE, hRecStep⟩
    have hEpEq : readPubkey sMid (dataPtr (S.slots.slotPtr 2) + BidOff.epochAcc) =
        readPubkey sMid (keyPtr (S.slots.slotPtr 1)) :=
      of_decide_eq_true (hBE.symm.trans (rew_req_elim hRE).1)
    rw [(rew_req_elim hRE).2] at hRecStep
    rcases (bind_ok_iff ..).mp hRecStep with ⟨bB, _, hPkB, hRecStep⟩
    obtain ⟨hBB, hEqB⟩ := (pubkeyEq_ok_iff ..).mp hPkB
    rw [hEqB] at hRecStep
    rcases (bind_ok_iff ..).mp hRecStep with ⟨_, _, hRB, hRecStep⟩
    have hBidEq : readPubkey sMid (dataPtr (S.slots.slotPtr 2) + BidOff.bidder) =
        readPubkey sMid (keyPtr (S.slots.slotPtr 3)) :=
      of_decide_eq_true (hBB.symm.trans (rew_req_elim hRB).1)
    rw [(rew_req_elim hRB).2] at hRecStep
    rcases (bind_ok_iff ..).mp hRecStep with ⟨_, _, hLdId, hReqId⟩
    cases hLdId
    have hIdEq : sMid.readU64 (dataPtr (S.slots.slotPtr 2) + BidOff.epochId) = epId :=
      beq_iff_eq.mp (rew_req_elim hReqId).1
    have hRecEq : sRec = sMid := (rew_req_elim hReqId).2
    have hKPre (j : Nat) (hj : j < ms.length) :
        readPubkey sMid (keyPtr (S.slots.slotPtr j)) = S.slots.key ⟨j, hj⟩ := by
      have hIj := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
      dsimp only at hIj
      have hKJ : (keyPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 8 :=
        u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
      have h1 := readPubkey_eq_of_mem_agree (s1 := sMid) (s2 := S.slots.sPre)
        (p := keyPtr (S.slots.slotPtr j)) (by omega) (fun x hx =>
        hMidAbv x (by
            unfold inSpanNat at hx
            omega))
      exact h1.trans (S.facts j hj).key
    have hRdPk2 (off : UInt64) (ho : off.toNat + 32 ≤ 120) :
        readPubkey sMid (dataPtr (S.slots.slotPtr 2) + off) =
          byteArrayReadPubkey (S.slots.acct ⟨2, by omega⟩).data off.toNat := by
      have hA := hOff off (by omega)
      rw [readPubkey_eq_of_mem_agree (s1 := sMid) (s2 := S.slots.sPre)
        (p := dataPtr (S.slots.slotPtr 2) + off) (by omega) (fun x hx =>
        hMidAbv x (by
          unfold inSpanNat at hx
          omega))]
      exact (S.facts 2 (by omega)).readPubkey off (by
        rw [hSz2]
        omega)
    have hRd64_2 (off : UInt64) (ho : off.toNat + 8 ≤ 120) :
        sMid.readU64 (dataPtr (S.slots.slotPtr 2) + off) =
          byteArrayReadU64 (S.slots.acct ⟨2, by omega⟩).data off.toNat := by
      have hA := hOff off (by omega)
      rw [readU64_eq_of_memEqRange (s1 := sMid) (s2 := S.slots.sPre)
        (a := dataPtr (S.slots.slotPtr 2) + off) (by omega) (fun x hx =>
        hMidAbv x (by
          unfold inSpan at hx
          omega))]
      exact (S.facts 2 (by omega)).readU64 off (by
        rw [hSz2]
        omega)
    have hCfgK := hCfgEq.trans (hKPre 0 (by omega))
    have hEpK := hEpEq.trans (hKPre 1 (by omega))
    have hBidK := hBidEq.trans (hKPre 3 (by omega))
    rw [hRecEq]
    refine ⟨hMidSp, hMidHand, hMidPriv, hMidSlot,
      fun x hx => hMidFr x (fun h => by
          rcases h with hLt | hF
          · exact hx (Or.inl hLt)
          · exact hF),
      fun h0 => absurd h0 hBMNe,
      fun _ => ⟨hRMagEq.symm.trans hMagEq, (hRdPk2 BidOff.cfg (by decide)).symm.trans hCfgK,
        (hRdPk2 BidOff.epochAcc (by decide)).symm.trans hEpK,
        (hRdPk2 BidOff.bidder (by decide)).symm.trans hBidK,
        (hRd64_2 BidOff.epochId (by decide)).symm.trans hIdEq⟩,
      hMagEq, hCfgK, hEpK, hBidK, hIdEq, ?_⟩
    simp only [hBMNe, ↓reduceIte]
    exact hRd64_2 BidOff.amount (by decide)

theorem submitBid_commit_tok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid) (hLen8 : 8 ≤ ms.length)
    {sRec sCpi sPost : SvmState} {j : Nat} (hj : j < ms.length) (hne1 : j ≠ 1) (hne2 : j ≠ 2)
    (hSzJ : (S.slots.acct ⟨j, hj⟩).data.size = 165)
    (hWrJ : metaIsWritable ms (S.slots.key ⟨j, hj⟩) = true)
    (hLamNz : sPost.readU64 (S.slots.slotPtr j + ABI.accLamportsOffset) ≠ 0)
    (hRecEqSlot : ∀ x, inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, hj⟩).data.size x →
      sRec.mem x = S.slots.sPre.mem x)
    (hSlotCpiEq : ∀ x, inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, hj⟩).data.size x →
      sPost.mem x = sCpi.mem x)
    (hCpiFr : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SplTransferFootprintGen (S.slots.slotPtr 4) (S.slots.slotPtr 5) x → sCpi.mem x = sRec.mem x) :
    ∃ a', (commitTx c ms sg sPost).accts (S.slots.key ⟨j, hj⟩) = some a' ∧
      a'.splAmount = splBalance sCpi (S.slots.slotPtr j) := by
  have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h65n : (65 : UInt64).toNat = 65 := rfl
  have hInfo4 := S.slots.slot_info (S.nonDup ⟨4, by omega⟩)
  have hInfo5 := S.slots.slot_info (S.nonDup ⟨5, by omega⟩)
  have hIj := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
  dsimp only at hInfo4 hInfo5 hIj
  have hD4 : (dataPtr (S.slots.slotPtr 4)).toNat = (S.slots.slotPtr 4).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD5 : (dataPtr (S.slots.slotPtr 5)).toNat = (S.slots.slotPtr 5).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hDJ : (dataPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hOldEx : ∃ oldA, c.accts (S.slots.key ⟨j, hj⟩) = some oldA := by
    cases hLk : c.accts (S.slots.key ⟨j, hj⟩) with
    | some a => exact ⟨a, rfl⟩
    | none =>
      exfalso
      have h0 : (S.slots.acct ⟨j, hj⟩).data.size = 0 := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, hLk]
      omega
  obtain ⟨oldA, hOldA⟩ := hOldEx
  have hOldSz : oldA.data.size = 165 := by
    have hE : S.slots.acct ⟨j, hj⟩ = oldA := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, hOldA]
    rw [← hE]
    exact hSzJ
  have h40 : (S.slots.slotPtr j + 40).toNat = (S.slots.slotPtr j).toNat + 40 :=
    u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
  have h80 : (S.slots.slotPtr j + 80).toNat = (S.slots.slotPtr j).toNat + 80 :=
    u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
  have hNotFoot {x : Ptr} (hx : inSpanNat (S.slots.slotPtr j + 40) 32 x ∨
      inSpanNat (S.slots.slotPtr j + 80) 8 x) :
      ¬ SplTransferFootprintGen (S.slots.slotPtr 4) (S.slots.slotPtr 5) x := by
    have hxF : inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, hj⟩).data.size x := by
      unfold inSlotFull inSpanNat
      rcases hx with h | h
      · unfold inSpanNat at h
        omega
      · unfold inSpanNat at h
        omega
    unfold SplTransferFootprintGen
    rintro (h1 | h2 | h3 | h4)
    · have hA4 : (dataPtr (S.slots.slotPtr 4) + 64).toNat = (dataPtr (S.slots.slotPtr 4)).toNat + 64 :=
        u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
      by_cases hEq4 : j = 4
      · subst hEq4
        unfold inSpan at h1
        rcases hx with h | h
        · unfold inSpanNat at h
          omega
        · unfold inSpanNat at h
          omega
      · exact slot_inSlotFull_disjoint S hj (by omega) hEq4 hxF (by
          unfold inSlotFull inSpanNat
          unfold inSpan at h1
          change (dataPtr (S.slots.slotPtr 4) + 64).toNat ≤ x.toNat ∧
            x.toNat < (dataPtr (S.slots.slotPtr 4) + 64).toNat + 65 at h1
          omega)
    · have hA5 : (dataPtr (S.slots.slotPtr 5) + 64).toNat = (dataPtr (S.slots.slotPtr 5)).toNat + 64 :=
        u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
      by_cases hEq5 : j = 5
      · subst hEq5
        unfold inSpan at h2
        rcases hx with h | h
        · unfold inSpanNat at h
          omega
        · unfold inSpanNat at h
          omega
      · exact slot_inSlotFull_disjoint S hj (by omega) hEq5 hxF (by
          unfold inSlotFull inSpanNat
          unfold inSpan at h2
          change (dataPtr (S.slots.slotPtr 5) + 64).toNat ≤ x.toNat ∧
            x.toNat < (dataPtr (S.slots.slotPtr 5) + 64).toNat + 8 at h2
          omega)
    · have hL4 : (S.slots.slotPtr 4 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 4).toNat + 72 :=
        u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
      by_cases hEq4 : j = 4
      · subst hEq4
        unfold inSpan at h3
        rcases hx with h | h
        · unfold inSpanNat at h
          omega
        · unfold inSpanNat at h
          omega
      · exact slot_inSlotFull_disjoint S hj (by omega) hEq4 hxF (by
          unfold inSlotFull inSpanNat
          unfold inSpan at h3
          change (S.slots.slotPtr 4 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
            x.toNat < (S.slots.slotPtr 4 + ABI.accLamportsOffset).toNat + 8 at h3
          omega)
    · have hL5 : (S.slots.slotPtr 5 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 5).toNat + 72 :=
        u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
      by_cases hEq5 : j = 5
      · subst hEq5
        unfold inSpan at h4
        rcases hx with h | h
        · unfold inSpanNat at h
          omega
        · unfold inSpanNat at h
          omega
      · exact slot_inSlotFull_disjoint S hj (by omega) hEq5 hxF (by
          unfold inSlotFull inSpanNat
          unfold inSpan at h4
          change (S.slots.slotPtr 5 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
            x.toNat < (S.slots.slotPtr 5 + ABI.accLamportsOffset).toNat + 8 at h4
          omega)
  obtain ⟨a', hLk, _, _, _, _, _, _, hRd64, _⟩ :=
    commitTx_writable_slot_read c ms sg ix pid sPost (S.slots.key ⟨j, hj⟩) oldA S.bounds hOldA j hj
      rfl (S.slots.hNonDup ⟨j, hj⟩ (S.nonDup ⟨j, hj⟩)) hWrJ hLamNz
      (fun x hx => by
        change inSpanNat (S.slots.slotPtr j + 40) 32 x at hx
        have hxF : inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, hj⟩).data.size x := by
          unfold inSlotFull inSpanNat
          unfold inSpanNat at hx
          omega
        exact (hSlotCpiEq x hxF).trans
          ((hCpiFr x (by
              unfold inSpanNat at hx
              omega) (hNotFoot (Or.inl hx))).trans
            (hRecEqSlot x hxF)))
      (fun x hx => by
        change inSpanNat (S.slots.slotPtr j + 80) 8 x at hx
        have hxF : inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, hj⟩).data.size x := by
          unfold inSlotFull inSpanNat
          unfold inSpanNat at hx
          omega
        exact (hSlotCpiEq x hxF).trans
          ((hCpiFr x (by
              unfold inSpanNat at hx
              omega) (hNotFoot (Or.inr hx))).trans
            (hRecEqSlot x hxF)))
  refine ⟨a', hLk, ?_⟩
  unfold ChainAcct.splAmount splBalance
  rw [hRd64 64 (by omega)]
  have h64 : (dataPtr (S.slots.slotPtr j) + 64).toNat = (dataPtr (S.slots.slotPtr j)).toNat + 64 :=
    u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
  change sPost.readU64 (dataPtr (S.slots.slotPtr j) + 64) = _
  exact readU64_eq_of_memEqRange (by omega) (fun x hx => hSlotCpiEq x (by
    unfold inSlotFull inSpanNat
    unfold inSpan at hx
    omega))

theorem submitBid_commit_state {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    (hLive : RewardSplLive c ms) (hLen8 : 8 ≤ ms.length)
    {sRec sCpi sW1 sW2 sPost : SvmState} {newTotBids newRecAmt : UInt64}
    (hSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = 112)
    (hSz2 : (S.slots.acct ⟨2, by omega⟩).data.size = 120)
    (hA1TB : (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids).toNat = (dataPtr (S.slots.slotPtr 1)).toNat + 64)
    (hA2Amt : (dataPtr (S.slots.slotPtr 2) + BidOff.amount).toNat = (dataPtr (S.slots.slotPtr 2)).toNat + 112)
    (hFrRec : MemStackOr S.slots.sPre sRec (fun x => inSpan (dataPtr (S.slots.slotPtr 2)) 120 x))
    (hCpiSlot : ∀ {j : Nat} (hj : j < ms.length), j ≠ 4 → j ≠ 5 →
      ∀ x, inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, hj⟩).data.size x → sCpi.mem x = sRec.mem x)
    (hsW1 : sW1 = sCpi.writeU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids) newTotBids)
    (hsW2 : sW2 = sW1.writeU64 (dataPtr (S.slots.slotPtr 2) + BidOff.amount) newRecAmt)
    (hLogMem : sPost.mem = sW2.mem)
    (j : Nat) (hj : j < ms.length) (hne4 : j ≠ 4) (hne5 : j ≠ 5)
    {sz : Nat} (hSzPos : 0 < sz) (hSzJ : (S.slots.acct ⟨j, hj⟩).data.size = sz)
    (hWrJ : metaIsWritable ms (S.slots.key ⟨j, hj⟩) = true) :
    ∃ a', (commitTx c ms sg sPost).accts (S.slots.key ⟨j, hj⟩) = some a' ∧
      (∀ off, off + 4 ≤ sz → byteArrayReadU32 a'.data off =
        sPost.readU32 (dataPtr (S.slots.slotPtr j) + UInt64.ofNat off)) ∧
      (∀ off, off + 8 ≤ sz → byteArrayReadU64 a'.data off =
        sPost.readU64 (dataPtr (S.slots.slotPtr j) + UInt64.ofNat off)) ∧
      (∀ off, off + 32 ≤ sz → byteArrayReadPubkey a'.data off =
        readPubkey sPost (dataPtr (S.slots.slotPtr j) + UInt64.ofNat off)) := by
  have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hStLt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hInfo1 := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
  have hInfo2 := S.slots.slot_info (S.nonDup ⟨2, by omega⟩)
  have hIj := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
  dsimp only at hInfo1 hInfo2 hIj
  have hD1 : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD2 : (dataPtr (S.slots.slotPtr 2)).toNat = (S.slots.slotPtr 2).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hN8 : (8 : UInt64).toNat = 8 := rfl
  have hW1In1 : ∀ x, inSpan (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids) 8 x →
      inSlotFull (S.slots.slotPtr 1) (S.slots.acct ⟨1, by omega⟩).data.size x := fun x hx => by
    unfold inSlotFull inSpanNat
    unfold inSpan at hx
    omega
  have hW2In2 : ∀ x, inSpan (dataPtr (S.slots.slotPtr 2) + BidOff.amount) 8 x →
      inSlotFull (S.slots.slotPtr 2) (S.slots.acct ⟨2, by omega⟩).data.size x := fun x hx => by
    unfold inSlotFull inSpanNat
    unfold inSpan at hx
    omega
  have hOldEx : ∃ oldA, c.accts (S.slots.key ⟨j, hj⟩) = some oldA := by
    cases hLk : c.accts (S.slots.key ⟨j, hj⟩) with
    | some a => exact ⟨a, rfl⟩
    | none =>
      exfalso
      have h0 : (S.slots.acct ⟨j, hj⟩).data.size = 0 := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, hLk]
      omega
  obtain ⟨oldA, hOldA⟩ := hOldEx
  have hOldSz : oldA.data.size = sz := by
    have hE : S.slots.acct ⟨j, hj⟩ = oldA := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, hOldA]
    rw [← hE]
    exact hSzJ
  have hHdrPost : ∀ x, inSpanNat (S.slots.slotPtr j) 88 x → sPost.mem x = S.slots.sPre.mem x := by
    intro x hx
    unfold inSpanNat at hx
    have hxF : inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, hj⟩).data.size x := by
      unfold inSlotFull inSpanNat
      omega
    have hNotW1 : ¬ inSpan (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids) 8 x := fun h => by
      by_cases h1 : j = 1
      · subst h1
        unfold inSpan at h
        omega
      · exact slot_inSlotFull_disjoint S hj (by omega) h1 hxF (hW1In1 x h)
    have hNotW2 : ¬ inSpan (dataPtr (S.slots.slotPtr 2) + BidOff.amount) 8 x := fun h => by
      by_cases h2 : j = 2
      · subst h2
        unfold inSpan at h
        omega
      · exact slot_inSlotFull_disjoint S hj (by omega) h2 hxF (hW2In2 x h)
    rw [congrFun hLogMem x, hsW2, mem_writeU64_outside_span _ _ _ _ (by omega) hNotW2,
      hsW1, mem_writeU64_outside_span _ _ _ _ (by omega) hNotW1,
      hCpiSlot hj hne4 hne5 x hxF]
    apply hFrRec x
    rintro (hLt | hIn2)
    · omega
    · by_cases h2 : j = 2
      · subst h2
        unfold inSpan at hIn2
        omega
      · exact slot_inSlotFull_disjoint S hj (by omega) h2 hxF (by
          unfold inSlotFull inSpanNat
          unfold inSpan at hIn2
          change (dataPtr (S.slots.slotPtr 2)).toNat ≤ x.toNat ∧
            x.toNat < (dataPtr (S.slots.slotPtr 2)).toNat + 120 at hIn2
          omega)
  have hLamNz : sPost.readU64 (S.slots.slotPtr j + ABI.accLamportsOffset) ≠ 0 := by
    have h72 : (S.slots.slotPtr j + ABI.accLamportsOffset).toNat = (S.slots.slotPtr j).toNat + 72 :=
      u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
    rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := S.slots.sPre) (by omega) (fun x hx =>
      hHdrPost x (by
        unfold inSpan at hx
        unfold inSpanNat
        omega)),
      (S.facts j hj).lamports]
    exact live_of_size_ne_zero hLive.1 hWrJ (by
      change (S.slots.acct ⟨j, hj⟩).data.size ≠ 0
      omega)
  have h40 : (S.slots.slotPtr j + 40).toNat = (S.slots.slotPtr j).toNat + 40 :=
    u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
  have h80 : (S.slots.slotPtr j + 80).toNat = (S.slots.slotPtr j).toNat + 80 :=
    u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
  obtain ⟨a', hLk, _, _, _, _, _, hRd32, hRd64, hRdPk⟩ :=
    commitTx_writable_slot_read c ms sg ix pid sPost (S.slots.key ⟨j, hj⟩) oldA S.bounds hOldA j hj
      rfl (S.slots.hNonDup ⟨j, hj⟩ (S.nonDup ⟨j, hj⟩)) hWrJ hLamNz
      (fun x hx => hHdrPost x (by
        change inSpanNat (S.slots.slotPtr j + 40) 32 x at hx
        unfold inSpanNat at hx ⊢
        omega))
      (fun x hx => hHdrPost x (by
        change inSpanNat (S.slots.slotPtr j + 80) 8 x at hx
        unfold inSpanNat at hx ⊢
        omega))
  exact ⟨a', hLk, fun off ho => hRd32 off (by omega), fun off ho => hRd64 off (by omega),
    fun off ho => hRdPk off (by omega)⟩

end Percolator.Reward.Proofs
