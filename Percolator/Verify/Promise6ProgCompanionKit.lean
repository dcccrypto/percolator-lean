/-
  Percolator.Verify.Promise6ProgCompanionKit — Reusable kit discharging `CoreRely` directly from
  compiled companion handlers (`HandlerFoot`, `HandlerFootLam`, `CoreSafePost`) (#220 Stage 2 / #176 M10).
-/
import Percolator.Verify.Promise6ProgRg

set_option autoImplicit false
namespace Percolator.Verify.Promise6ProgCompanionKit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.TxCpiWallAuto LeanSVM.Verify.ExitViewAuto
open Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseCompanionFootprints
open Percolator.Verify.Promise6ProgRg

/-! ## 1. `HandlerFootLam`: `OwnData` writes plus non-decreasing lamports on foreign slots -/

/-- Writes permitted to a closing companion handler: either `OwnData` (data bytes of real
    non-duplicate slots owned by `progId`), or lamports (`+72..+80`) of a real non-duplicate slot. -/
def OwnOrLam (s : SvmState) (input : Ptr) (accs : List SerializedAccSpec) (ixLen : UInt64) (x : Ptr) : Prop :=
  OwnData s input accs ixLen x ∨
  ∃ k, ∃ hk : k < accs.length, (accs[k]'hk).isDup = false ∧
    (x - (accPtr input accs k + 72)).toNat < 8

/-- A closing handler writes only `OwnOrLam` at or above `s.stackSp`, and never decreases lamports
    of any real non-duplicate slot owned by another program. -/
def HandlerFootLam (room : Nat) (m : Ptr → SolanaM Unit) : Prop :=
  ∀ {input accs ixLen s t}, ValidSerializedInput s input accs ixLen →
    room ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
    m input s = .ok () t →
    SymFrame (OwnOrLam s input accs ixLen) s t ∧
    ∀ k (hk : k < accs.length), (accs[k]'hk).isDup = false →
      readPubkey s (AccountView.ownerPtr (accPtr input accs k)) ≠
        readPubkey s (afterAccsPtr input accs + 8 + ixLen) →
      (s.readU64 (accPtr input accs k + 72)).toNat ≤ (t.readU64 (accPtr input accs k + 72)).toNat

/-- Stride and bounds of a non-duplicate slot under `ValidSerializedInput`. -/
theorem slot_nonDup_stride {s : SvmState} {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) {k : Nat} (hk : k < accs.length)
    (nd : (accs[k]'hk).isDup = false) :
    ACC_MEM_LO.toNat ≤ (accPtr input accs k).toNat ∧
    (accPtr input accs k).toNat + 88 + (accs[k]'hk).dataLen.toNat ≤ (accPtr input accs (k + 1)).toNat ∧
    (accPtr input accs (k + 1)).toNat < 2 ^ 64 ∧
    s.readU64 (accPtr input accs k + ABI.accDataLenOffset) = (accs[k]'hk).dataLen := by
  have hslot := hv.slotsValid k hk
  unfold ValidAccSlot at hslot
  simp only [nd, Bool.false_eq_true, ↓reduceIte] at hslot
  have hb := (accStride_bounds (accs[k]'hk).dataLen hslot.2.2.2.2.2.2.2.2).1
  have hpk := hv.accPtr_toNat (Nat.le_of_lt hk)
  have hpk1 : (accPtr input accs (k + 1)).toNat = input.toNat + 8 + accOffsetNat accs (k + 1) :=
    hv.accPtr_toNat hk
  have hsucc := accOffsetNat_succ hk
  have htot : accOffsetNat accs (k + 1) ≤ totalAccsBytes accs := accOffsetNat_le_total (accs := accs) hk
  have hno := hv.noWrap
  have hlo := hv.aboveAccLo
  have hstr : (accs[k]'hk).stride = (accs[k]'hk).dataLen + ABI.accStrideRoundAdd &&& ABI.align8Mask := by
    unfold SerializedAccSpec.stride
    simp only [nd, Bool.false_eq_true, ↓reduceIte]
  rw [hstr] at hsucc
  exact ⟨by omega, by omega, by omega, hslot.2.2.2.2.2.2.2.1⟩

/-- Disjointness of any two distinct non-duplicate slots under `ValidSerializedInput`. -/
theorem slot_nonDup_disj {s : SvmState} {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) {i j : Nat} (hi : i < accs.length) (hj : j < accs.length)
    (hne : i ≠ j) (ndi : (accs[i]'hi).isDup = false) (ndj : (accs[j]'hj).isDup = false) :
    (accPtr input accs i).toNat + 88 + (accs[i]'hi).dataLen.toNat ≤ (accPtr input accs j).toNat ∨
    (accPtr input accs j).toNat + 88 + (accs[j]'hj).dataLen.toNat ≤ (accPtr input accs i).toNat := by
  have bi := slot_nonDup_stride hv hi ndi
  have bj := slot_nonDup_stride hv hj ndj
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · left
    have hm : accOffsetNat accs (i + 1) ≤ accOffsetNat accs j := accOffsetNat_mono (accs := accs) hlt (Nat.le_of_lt hj)
    have h1 : (accPtr input accs (i + 1)).toNat = input.toNat + 8 + accOffsetNat accs (i + 1) := hv.accPtr_toNat hi
    have h2 := hv.accPtr_toNat (Nat.le_of_lt hj)
    omega
  · exact absurd rfl hne
  · right
    have hm : accOffsetNat accs (j + 1) ≤ accOffsetNat accs i := accOffsetNat_mono (accs := accs) hgt (Nat.le_of_lt hi)
    have h1 : (accPtr input accs (j + 1)).toNat = input.toNat + 8 + accOffsetNat accs (j + 1) := hv.accPtr_toNat hj
    have h2 := hv.accPtr_toNat (Nat.le_of_lt hi)
    omega

/-- Lifting a pure `HandlerFoot` directly to `CoreRely` (zero `CoreRely` premise). -/
theorem coreRely_of_foot {w : TypedWorld} {pid : Pubkey} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {room : Nat} {m : Ptr → SolanaM Unit}
    (foot : HandlerFoot room m) (hroom : room ≤ STACK_MEM_HI.toNat)
    (hNe : pid ≠ w.progId) (hSys : pid ≠ Pubkey.zero) (hSpl : pid ≠ splTokenProgId)
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) :
    CoreRely w c (executeChainTxnWithCpi c pid m ms sg ix hCpi) :=
  coreRely_of_external hNe (foot_external foot hroom hSys hSpl hB live _ _ _)

/-- Memory wall for `HandlerFootLam`: outside `OwnData` and slot lamports (`+72..+80`), account memory
    is unchanged. -/
theorem footLam_mem {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState} {room : Nat} {m : Ptr → SolanaM Unit}
    (foot : HandlerFootLam room m) (hroom : room ≤ STACK_MEM_HI.toNat)
    (hB : AgaveTxBounds c ms sg ix)
    (run : m ACC_MEM_LO (serializeTxWithCpi c ms sg ix progId hCpi) = .ok () sPost) {x : UInt64}
    (hx : ACC_MEM_LO.toNat ≤ x.toNat)
    (outData : ∀ (j : Nat) (hj : j < ms.length),
      ((txAccSpecs c ms sg)[j]'(Nat.lt_of_lt_of_eq hj (txAccSpecs_length c ms sg).symm)).isDup = false →
      (c.acctOrEmpty (ms[j]'hj).key).owner = progId →
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 88)
        (c.acctOrEmpty (ms[j]'hj).key).data.size x)
    (outLam : ∀ (j : Nat) (hj : j < ms.length),
      ((txAccSpecs c ms sg)[j]'(Nat.lt_of_lt_of_eq hj (txAccSpecs_length c ms sg).symm)).isDup = false →
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 72) 8 x) :
    sPost.mem x = (serializeTx c ms sg ix progId).mem x := by
  have fr := (foot (serializeTxWithCpi_valid_input_of_bounds c ms sg ix progId hCpi hB) hroom (Nat.le_refl _) run).1
  refine fr.mem x ?_
  rintro (lt | ⟨j, hj, nd, own, hin⟩ | ⟨j, hj, nd, hin⟩)
  · exact absurd lt (Nat.not_lt.mpr (Nat.le_trans (show STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat by decide) hx))
  · have hj' : j < ms.length := by rwa [txAccSpecs_length] at hj
    obtain ⟨-, hi, -, -, ow, -, len, -⟩ := serializeTx_slot_info c ms sg ix progId hB hj' nd
    have dp := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) (by omega)
    rw [serializeTxWithCpi_readPubkey, serializeTxWithCpi_readPubkey, ow,
      serializeTx_progId_eq c ms sg ix progId hB] at own
    refine outData j hj' nd own ?_
    have sz : (UInt64.ofNat (c.acctOrEmpty (ms[j]'hj').key).data.size).toNat ≤
        (c.acctOrEmpty (ms[j]'hj').key).data.size := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_le _ _
    rw [serializeTxWithCpi_readU64, len, UInt64.toNat_sub, dp] at hin
    have := x.toNat_lt
    simp only [inSpanNat, UInt64.toNat_add, UInt64.toNat_ofNat]
    omega
  · have hj' : j < ms.length := by rwa [txAccSpecs_length] at hj
    obtain ⟨-, hi, -⟩ := serializeTx_slot_info c ms sg ix progId hB hj' nd
    refine outLam j hj' nd ?_
    rw [UInt64.toNat_sub] at hin
    have := x.toNat_lt
    simp only [inSpanNat, UInt64.toNat_add, UInt64.toNat_ofNat] at hin ⊢
    omega

private theorem add_noWrap_nat {p : Ptr} {n : Nat} (h : p.toNat + n < 2 ^ 64) :
    (p + UInt64.ofNat n).toNat = p.toNat + n := by
  have hn : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have := u64_add_toNat_noWrap (a := p) (b := UInt64.ofNat n) (by omega)
  omega

theorem footLam_nonLam_slot {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState} {room : Nat} {m : Ptr → SolanaM Unit}
    (foot : HandlerFootLam room m) (hroom : room ≤ STACK_MEM_HI.toNat) (hB : AgaveTxBounds c ms sg ix)
    (run : m ACC_MEM_LO (serializeTxWithCpi c ms sg ix progId hCpi) = .ok () sPost) {j : Nat}
    (hj : j < ms.length)
    (nd : ((txAccSpecs c ms sg)[j]'(Nat.lt_of_lt_of_eq hj (txAccSpecs_length c ms sg).symm)).isDup = false)
    {x : UInt64}
    (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 40) 32 x ∨
          inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 80) 8 x ∨
          ((c.acctOrEmpty (ms[j]'hj).key).owner ≠ progId ∧
            inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 88)
              (c.acctOrEmpty (ms[j]'hj).key).data.size x)) :
    sPost.mem x = (serializeTx c ms sg ix progId).mem x := by
  obtain ⟨lo, hi, -⟩ := serializeTx_slot_info c ms sg ix progId hB hj nd
  have h40n : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 40).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 40 := add_noWrap_nat (n := 40) (by omega)
  have h72n : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 72).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 72 := add_noWrap_nat (n := 72) (by omega)
  have h80n : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 80).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 80 := add_noWrap_nat (n := 80) (by omega)
  have h88n : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 88).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88 := add_noWrap_nat (n := 88) (by omega)
  have hIn : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
      (c.acctOrEmpty (ms[j]'hj).key).data.size x ∧ ACC_MEM_LO.toNat ≤ x.toNat := by
    unfold inSlotFull inSpanNat
    rcases hx with h40 | h80 | ⟨-, hD⟩
    · unfold inSpanNat at h40
      rw [h40n] at h40
      exact ⟨by omega, by omega⟩
    · unfold inSpanNat at h80
      rw [h80n] at h80
      exact ⟨by omega, by omega⟩
    · unfold inSpanNat at hD
      rw [h88n] at hD
      exact ⟨by omega, by omega⟩
  refine footLam_mem foot hroom hB run hIn.2 (fun i hi' ndi ow hin => ?_) (fun i hi' ndi hin => ?_)
  · by_cases e : i = j
    · subst e
      unfold inSpanNat at hin
      rw [h88n] at hin
      rcases hx with h40 | h80 | ⟨hne, -⟩
      · unfold inSpanNat at h40
        rw [h40n] at h40
        omega
      · unfold inSpanNat at h80
        rw [h80n] at h80
        omega
      · exact hne ow
    · obtain ⟨-, hii, -⟩ := serializeTx_slot_info c ms sg ix progId hB hi' ndi
      have h88i : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i + 88).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i).toNat + 88 := add_noWrap_nat (n := 88) (by omega)
      refine inSlotFull_disjoint_of_ne c ms sg ix progId hB hi' hj e ndi nd hIn.1 ?_
      unfold inSpanNat at hin
      rw [h88i] at hin
      unfold inSlotFull inSpanNat
      omega
  · by_cases e : i = j
    · subst e
      unfold inSpanNat at hin
      rw [h72n] at hin
      rcases hx with h40 | h80 | ⟨-, hD⟩
      · unfold inSpanNat at h40
        rw [h40n] at h40
        omega
      · unfold inSpanNat at h80
        rw [h80n] at h80
        omega
      · unfold inSpanNat at hD
        rw [h88n] at hD
        omega
    · obtain ⟨-, hii, -⟩ := serializeTx_slot_info c ms sg ix progId hB hi' ndi
      have h72i : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i + 72).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i).toNat + 72 := add_noWrap_nat (n := 72) (by omega)
      refine inSlotFull_disjoint_of_ne c ms sg ix progId hB hi' hj e ndi nd hIn.1 ?_
      unfold inSpanNat at hin
      rw [h72i] at hin
      unfold inSlotFull inSpanNat
      omega

/-! ## 2. `CoreSafePost`: SvmState-level postcondition directly implying `CoreRely` -/

/-- Sufficient slot-level postcondition on `sPost` (relative to entry `s₀ = serializeTx c ms sg ix pid`)
    that directly yields `CoreRely w c (commitTx c ms sg sPost)` without assuming `CoreRely`. -/
structure CoreSafePost (w : TypedWorld) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (sPost : SvmState) : Prop where
  coreKeep : ∀ (j : Nat) (hj : j < ms.length),
      ((txAccSpecs c ms sg)[j]'(Nat.lt_of_lt_of_eq hj (txAccSpecs_length c ms sg).symm)).isDup = false →
      ∀ (a : ChainAcct), c.accts (ms[j]'hj).key = some a → a.owner = w.progId →
      let p := accPtr ACC_MEM_LO (txAccSpecs c ms sg) j
      (a.lamports ≠ 0 → sPost.readU64 (p + 72) ≠ 0) ∧
      (∀ x, inSpanNat (p + 40) 32 x ∨ inSpanNat (p + 80) 8 x ∨ inSpanNat (p + 88) a.data.size x →
        sPost.mem x = (serializeTx c ms sg ix pid).mem x)
  noForge : ∀ (j : Nat) (hj : j < ms.length),
      ((txAccSpecs c ms sg)[j]'(Nat.lt_of_lt_of_eq hj (txAccSpecs_length c ms sg).symm)).isDup = false →
      (∀ a, c.accts (ms[j]'hj).key = some a → a.owner ≠ w.progId) →
      let p := accPtr ACC_MEM_LO (txAccSpecs c ms sg) j
      readPubkey sPost (p + 40) ≠ w.progId ∨
        ∀ i : Nat, i < 4 → i < (sPost.readU64 (p + 80)).toNat →
          sPost.mem (AccountView.dataPtr p + UInt64.ofNat i) = 0
  vaultKeep : ∀ (j : Nat) (hj : j < ms.length),
      ((txAccSpecs c ms sg)[j]'(Nat.lt_of_lt_of_eq hj (txAccSpecs_length c ms sg).symm)).isDup = false →
      ∀ (vA : ChainAcct), (ms[j]'hj).key = w.vaultKey → c.accts w.vaultKey = some vA →
      vA.isInitSplTokenV1 → vA.splOwner = w.vaultKey → vA.splDelegateOpt = 0 → vA.splCloseAuthOpt = 0 →
      let p := accPtr ACC_MEM_LO (txAccSpecs c ms sg) j
      (vA.lamports ≠ 0 → sPost.readU64 (p + 72) ≠ 0) ∧
      (∀ x, inSpanNat (p + 40) 32 x ∨ inSpanNat (p + 80) 8 x ∨
            inSpanNat (p + 88) 64 x ∨ inSpanNat (p + 160) 93 x →
        sPost.mem x = (serializeTx c ms sg ix pid).mem x) ∧
      vA.splAmount.toNat ≤ (sPost.readU64 (p + 152)).toNat

private theorem byteArrayReadU32_eq_zero_of_bytes {b : ByteArray}
    (h : ∀ i : Nat, i < 4 → byteArrayRead b i = 0) : byteArrayReadU32 b 0 = 0 := by
  unfold byteArrayReadU32
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  decide

private theorem coreKeep_acct_eq {w : TypedWorld} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms)
    (safe : CoreSafePost w c ms sg ix pid sPost) {k : Pubkey} {a : ChainAcct}
    (hOld : c.accts k = some a) (hOwn : a.owner = w.progId) :
    ∃ lam', (commitTx c ms sg sPost).accts k = some { a with lamports := lam' } := by
  cases hw : metaIsWritable ms k with
  | false => exact ⟨a.lamports, (commitTx_readOnly_eq c ms sg sPost hw).trans hOld⟩
  | true =>
    obtain ⟨j, hj, hkj, nd, -⟩ := commitTx_writable_slot c ms sg sPost hw
    have hOldJ : c.accts (ms[j]'hj).key = some a := hkj.symm ▸ hOld
    obtain ⟨hLam, hMem⟩ := safe.coreKeep j hj nd a hOldJ hOwn
    have hLive : a.lamports ≠ 0 := live k hw a hOld
    obtain ⟨a', hPost, hAO, hASz, hAEx, hAByte, -, -, -, -⟩ :=
      commitTx_writable_slot_read c ms sg ix pid sPost k a hB hOld j hj hkj nd hw (hLam hLive)
        (fun x hx => hMem x (.inl hx)) (fun x hx => hMem x (.inr (.inl hx)))
    have hI := serializeTx_slot_info c ms sg ix pid hB hj nd
    have hOrJ : c.acctOrEmpty (ms[j]'hj).key = a := by simp only [Chain.acctOrEmpty, hOldJ]
    have h88n : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 88).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88 :=
      add_noWrap_nat (n := 88) (by
        have := hI.2.1
        omega)
    have hDataEq : a'.data = a.data := by
      apply ByteArray.ext
      apply Array.ext
      · exact hASz
      · intro i hi1 hi2
        have hi : i < a.data.size := hi2
        have h1 := hAByte i hi
        have hAdd : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 88 + UInt64.ofNat i).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 88).toNat + i :=
          add_noWrap_nat (n := i) (by
            have := hI.2.1
            rw [hOrJ] at this
            omega)
        have h2 := hMem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + UInt64.ofNat i)
          (.inr (.inr (by
            unfold inSpanNat
            change (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 88).toNat ≤
              (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 88 + UInt64.ofNat i).toNat ∧
              (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 88 + UInt64.ofNat i).toNat <
              (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 88).toNat + a.data.size
            omega)))
        have h3 := hI.2.2.2.2.2.2.2.2.2 i (hOrJ.symm ▸ hi)
        rw [h2, h3, hOrJ] at h1
        exact (by simpa only [byteArrayRead, ByteArray.size, hi1, hi2, ↓reduceDIte] using h1 : a'.data[i] = a.data[i])
    have hKey : a'.key = a.key := by
      obtain ⟨-, hEq⟩ := commitTx_writable_at_slot_some c ms sg sPost hw hj hkj nd hPost
      rw [hEq]
      unfold readChainAcctFromSlot
      exact (c.keysConsistent k a hOld).symm
    refine ⟨a'.lamports, ?_⟩
    cases a
    cases a'
    simp only at hKey hAO hAEx hDataEq
    subst hKey
    subst hAO
    subst hAEx
    subst hDataEq
    exact hPost

/-- Every `CoreSafePost` state commits to a chain satisfying `CoreRely w c (commitTx c ms sg sPost)`. -/
theorem CoreSafePost.toCoreRely {w : TypedWorld} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms)
    (safe : CoreSafePost w c ms sg ix pid sPost) :
    CoreRely w c (commitTx c ms sg sPost) := by
  refine ⟨fun k a hOld hOwn => coreKeep_acct_eq hB live safe hOld hOwn, ?_, ?_⟩
  · intro k a' hPost hOwn hMag
    cases hw : metaIsWritable ms k with
    | false =>
      rw [commitTx_readOnly_eq c ms sg sPost hw] at hPost
      exact ⟨a', a'.lamports, hPost, rfl⟩
    | true =>
      obtain ⟨j, hj, hkj, nd, -⟩ := commitTx_writable_slot c ms sg sPost hw
      by_cases hEx : ∃ a, c.accts k = some a ∧ a.owner = w.progId
      · obtain ⟨a, hOld, hAOwn⟩ := hEx
        obtain ⟨lam', hPost'⟩ := coreKeep_acct_eq hB live safe hOld hAOwn
        rw [hPost'] at hPost
        cases hPost
        exact ⟨a, lam', hOld, rfl⟩
      · exfalso
        have hNot : ∀ a, c.accts (ms[j]'hj).key = some a → a.owner ≠ w.progId := fun a ha ho =>
          hEx ⟨a, hkj ▸ ha, ho⟩
        obtain ⟨-, hEq⟩ := commitTx_writable_at_slot_some c ms sg sPost hw hj hkj nd hPost
        rcases safe.noForge j hj nd hNot with hNe | hZ
        · rw [hEq] at hOwn
          exact hNe hOwn
        · apply hMag
          rw [hEq]
          refine byteArrayReadU32_eq_zero_of_bytes fun i hi => ?_
          by_cases hlt : i < (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset)).toNat
          · rw [readChainAcctFromSlot_byte sPost k (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) _ i hlt]
            exact hZ i hi hlt
          · unfold byteArrayRead
            simp only [readChainAcctFromSlot_size, hlt, ↓reduceDIte]
  · intro vA hV hVi hOwn hDel hCls
    cases hw : metaIsWritable ms w.vaultKey with
    | false => exact ⟨vA, (commitTx_readOnly_eq c ms sg sPost hw).trans hV, hVi, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
    | true =>
      obtain ⟨j, hj, hkj, nd, -⟩ := commitTx_writable_slot c ms sg sPost hw
      obtain ⟨hLam, hMem, hAmt⟩ := safe.vaultKeep j hj nd vA hkj hV hVi hOwn hDel hCls
      have hLive : vA.lamports ≠ 0 := live w.vaultKey hw vA hV
      obtain ⟨vA', hPost, hAO, hASz, -, hAByte, -, -, hAU64, -⟩ :=
        commitTx_writable_slot_read c ms sg ix pid sPost w.vaultKey vA hB hV j hj hkj nd hw (hLam hLive)
          (fun x hx => hMem x (.inl hx)) (fun x hx => hMem x (.inr (.inl hx)))
      have hI := serializeTx_slot_info c ms sg ix pid hB hj nd
      have hSz165 : vA.data.size = 165 := hVi.2.1
      have hVOr : c.acctOrEmpty (ms[j]'hj).key = vA := by
        simp only [Chain.acctOrEmpty, hkj, hV]
      have h88n : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 88).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88 :=
        add_noWrap_nat (n := 88) (by
        have := hI.2.1
        omega)
      have h160n : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 160).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 160 :=
        add_noWrap_nat (n := 160) (by
          have := hI.2.1
          rw [hVOr, hSz165] at this
          omega)
      have hByteEq : ∀ i : Nat, i < 165 → (i < 64 ∨ 72 ≤ i) → byteArrayRead vA'.data i = byteArrayRead vA.data i := by
        intro i hi hSide
        have h1 := hAByte i (hSz165.symm ▸ hi)
        have hAdd : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 88 + UInt64.ofNat i).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 88).toNat + i :=
          add_noWrap_nat (n := i) (by
          have := hI.2.1
          rw [hVOr, hSz165] at this
          omega)
        have h2 := hMem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + UInt64.ofNat i) (by
          rcases hSide with hL | hR
          · exact .inr (.inr (.inl (by
              unfold inSpanNat
              change (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 88).toNat ≤
                (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 88 + UInt64.ofNat i).toNat ∧
                (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 88 + UInt64.ofNat i).toNat <
                (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 88).toNat + 64
              omega)))
          · exact .inr (.inr (.inr (by
              unfold inSpanNat
              change (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 160).toNat ≤
                (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 88 + UInt64.ofNat i).toNat ∧
                (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 88 + UInt64.ofNat i).toNat <
                (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 160).toNat + 93
              omega))))
        have h3 := hI.2.2.2.2.2.2.2.2.2 i (by
          rw [hVOr, hSz165]
          exact hi)
        rw [h1, h2, h3, hVOr]
      have hU32Eq : ∀ off : Nat, off + 4 ≤ 165 → (off + 4 ≤ 64 ∨ 72 ≤ off) →
          byteArrayReadU32 vA'.data off = byteArrayReadU32 vA.data off := fun off hf hs => by
        unfold byteArrayReadU32
        have b0 := hByteEq off (by omega) (hs.imp (fun h => by omega) (fun h => by omega))
        have b1 := hByteEq (off + 1) (by omega) (hs.imp (fun h => by omega) (fun h => by omega))
        have b2 := hByteEq (off + 2) (by omega) (hs.imp (fun h => by omega) (fun h => by omega))
        have b3 := hByteEq (off + 3) (by omega) (hs.imp (fun h => by omega) (fun h => by omega))
        rw [b0, b1, b2, b3]
      have hPkEq : ∀ off : Nat, off + 32 ≤ 64 →
          byteArrayReadPubkey vA'.data off = byteArrayReadPubkey vA.data off := fun off hf => by
        have hU64 : ∀ o : Nat, o + 8 ≤ 64 → byteArrayReadU64 vA'.data o = byteArrayReadU64 vA.data o := fun o ho => by
          unfold byteArrayReadU64
          rw [hU32Eq o (by omega) (.inl (by omega)), hU32Eq (o + 4) (by omega) (.inl (by omega))]
        unfold byteArrayReadPubkey
        rw [hU64 off (by omega), hU64 (off + 8) (by omega), hU64 (off + 16) (by omega),
          hU64 (off + 24) (by omega)]
      have hAmtEq : vA'.splAmount = sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 152) := by
        unfold ChainAcct.splAmount
        rw [hAU64 64 (by omega)]
        congr 1
        simp only [AccountView.dataPtr, UInt64.add_assoc]
        rfl
      refine ⟨vA', hPost, ⟨hAO.trans hVi.1, hASz.trans hSz165, ?_⟩, hPkEq 0 (by decide), hPkEq 32 (by decide),
        hU32Eq 72 (by decide) (.inr (by decide)), hU32Eq 129 (by decide) (.inr (by decide)),
        hAmtEq.symm ▸ hAmt⟩
      exact (hByteEq 108 (by decide) (.inr (by decide))).trans hVi.2.2

/-- Every `HandlerFootLam` transaction satisfies `CoreSafePost` and hence `CoreRely`. -/
theorem coreRely_of_footLam {w : TypedWorld} {pid : Pubkey} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {room : Nat} {m : Ptr → SolanaM Unit}
    (foot : HandlerFootLam room m) (hroom : room ≤ STACK_MEM_HI.toNat)
    (hNe : pid ≠ w.progId) (hSpl : pid ≠ splTokenProgId)
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) :
    CoreRely w c (executeChainTxnWithCpi c pid m ms sg ix hCpi) := by
  refine executeChainTxnWithCpi_preserves (coreRely_of_accts_eq rfl) fun sPost run => ?_
  have hLam := (foot (serializeTxWithCpi_valid_input_of_bounds c ms sg ix pid hCpi hB) hroom (Nat.le_refl _) run).2
  refine CoreSafePost.toCoreRely (pid := pid) hB live ⟨?_, ?_, ?_⟩
  · intro j hj nd a hOld hOwn
    have hI := serializeTx_slot_info c ms sg ix pid hB hj nd
    have hOr : c.acctOrEmpty (ms[j]'hj).key = a := by simp only [Chain.acctOrEmpty, hOld]
    have hOwnNe : (c.acctOrEmpty (ms[j]'hj).key).owner ≠ pid := by
      rw [hOr, hOwn]
      exact hNe.symm
    have hLe := hLam j (txAccSpecs_length c ms sg ▸ hj) nd (by
      rw [serializeTxWithCpi_readPubkey, serializeTxWithCpi_readPubkey, hI.2.2.2.2.1,
        serializeTx_progId_eq c ms sg ix pid hB]
      exact hOwnNe)
    rw [serializeTxWithCpi_readU64, hI.2.2.2.2.2.1, hOr] at hLe
    refine ⟨fun hNz hZ => hNz (UInt64.toNat_inj.mp (by
      rw [hZ] at hLe
      have : (0 : UInt64).toNat = 0 := rfl
      omega)), fun x hx => ?_⟩
    refine footLam_nonLam_slot foot hroom hB run hj nd ?_
    rcases hx with h40 | h80 | hD
    · exact .inl h40
    · exact .inr (.inl h80)
    · exact .inr (.inr ⟨hOwnNe, hOr.symm ▸ hD⟩)
  · intro j hj nd hNot
    have hI := serializeTx_slot_info c ms sg ix pid hB hj nd
    cases hOld : c.accts (ms[j]'hj).key with
    | none =>
      right
      intro i _ hlt
      exfalso
      have h80n : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 80).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 80 :=
        add_noWrap_nat (n := 80) (by
        have := hI.2.1
        omega)
      have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 80).toNat + 8 ≤ 2 ^ 64 := by
        have := hI.2.1
        omega
      have hEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 80) =
          (serializeTx c ms sg ix pid).readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 80) :=
        readU64_eq_of_memEqRange hP80 fun x hx =>
          footLam_nonLam_slot foot hroom hB run hj nd (.inr (.inl (by
            unfold inSpan at hx
            unfold inSpanNat
            have : (8 : UInt64).toNat = 8 := rfl
            omega)))
      rw [hEq] at hlt
      change i < ((serializeTx c ms sg ix pid).readU64
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset)).toNat at hlt
      rw [hI.2.2.2.2.2.2.1] at hlt
      simp only [Chain.acctOrEmpty, hOld, ByteArray.size_empty] at hlt
      exact Nat.not_lt_zero i hlt
    | some a =>
      left
      have h40n : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 40).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 40 :=
        add_noWrap_nat (n := 40) (by
        have := hI.2.1
        omega)
      have hP40 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 40).toNat + 32 ≤ 2 ^ 64 := by
        have := hI.2.1
        omega
      have hEq : readPubkey sPost (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 40) =
          readPubkey (serializeTx c ms sg ix pid) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 40) :=
        readPubkey_eq_of_memEqRange hP40 fun x hx =>
          footLam_nonLam_slot foot hroom hB run hj nd (.inl (by
            unfold inSpan at hx
            unfold inSpanNat
            have : (32 : UInt64).toNat = 32 := rfl
            omega))
      rw [hEq]
      change readPubkey (serializeTx c ms sg ix pid) (AccountView.ownerPtr _) ≠ w.progId
      rw [hI.2.2.2.2.1]
      simp only [Chain.acctOrEmpty, hOld]
      exact hNot a hOld
  · intro j hj nd vA hkj hV hVi hOwn hDel hCls
    have hI := serializeTx_slot_info c ms sg ix pid hB hj nd
    have hOr : c.acctOrEmpty (ms[j]'hj).key = vA := by simp only [Chain.acctOrEmpty, hkj, hV]
    have hOwnNe : (c.acctOrEmpty (ms[j]'hj).key).owner ≠ pid := by
      rw [hOr, hVi.1]
      exact hSpl.symm
    have hLe := hLam j (txAccSpecs_length c ms sg ▸ hj) nd (by
      rw [serializeTxWithCpi_readPubkey, serializeTxWithCpi_readPubkey, hI.2.2.2.2.1,
        serializeTx_progId_eq c ms sg ix pid hB]
      exact hOwnNe)
    rw [serializeTxWithCpi_readU64, hI.2.2.2.2.2.1, hOr] at hLe
    have hSz165 : (c.acctOrEmpty (ms[j]'hj).key).data.size = 165 := hOr ▸ hVi.2.1
    have hAllData : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 88) 165 x →
        sPost.mem x = (serializeTx c ms sg ix pid).mem x := fun x hx =>
      footLam_nonLam_slot foot hroom hB run hj nd (.inr (.inr ⟨hOwnNe, hSz165.symm ▸ hx⟩))
    have h88n : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 88).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88 :=
      add_noWrap_nat (n := 88) (by
        have := hI.2.1
        omega)
    have h152n : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 152).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 152 :=
      add_noWrap_nat (n := 152) (by
        have := hI.2.1
        rw [hSz165] at this
        omega)
    have h160n : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 160).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 160 :=
      add_noWrap_nat (n := 160) (by
        have := hI.2.1
        rw [hSz165] at this
        omega)
    refine ⟨fun hNz hZ => hNz (UInt64.toNat_inj.mp (by
      rw [hZ] at hLe
      have : (0 : UInt64).toNat = 0 := rfl
      omega)), fun x hx => ?_, ?_⟩
    · rcases hx with h40 | h80 | h64 | h93
      · exact footLam_nonLam_slot foot hroom hB run hj nd (.inl h40)
      · exact footLam_nonLam_slot foot hroom hB run hj nd (.inr (.inl h80))
      · exact hAllData x (by
          unfold inSpanNat at h64 ⊢
          omega)
      · exact hAllData x (by
          unfold inSpanNat at h93 ⊢
          omega)
    · have hEqAmt : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 152) =
          (serializeTx c ms sg ix pid).readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 152) :=
        readU64_eq_of_memEqRange (by
        have := hI.2.1
        rw [hSz165] at this
        omega) fun x hx => hAllData x (by
          unfold inSpan at hx
          unfold inSpanNat
          have : (8 : UInt64).toNat = 8 := rfl
          omega)
      rw [hEqAmt]
      have hByteOrig : ∀ i : Nat, i < 8 →
          (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 152 + UInt64.ofNat i) =
            byteArrayRead vA.data (64 + i) := fun i hi => by
        have hPtr : accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 152 + UInt64.ofNat i =
            AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + UInt64.ofNat (64 + i) := by
          unfold AccountView.dataPtr
          rw [UInt64.add_assoc, UInt64.add_assoc]
          congr 1
          have : (88 : UInt64) + UInt64.ofNat (64 + i) = 152 + UInt64.ofNat i := by
            rw [UInt64.ofNat_add, ← UInt64.add_assoc]
            rfl
          exact this.symm
        rw [hPtr, hI.2.2.2.2.2.2.2.2.2 (64 + i) (by
          rw [hSz165]
          omega), hOr]
      have hAmtEq : (serializeTx c ms sg ix pid).readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 152) =
          vA.splAmount := by
        have b0 := hByteOrig 0 (by decide)
        have b1 : (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 152 + 1) =
            byteArrayRead vA.data (64 + 1) := hByteOrig 1 (by decide)
        have b2 : (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 152 + 2) =
            byteArrayRead vA.data (64 + 2) := hByteOrig 2 (by decide)
        have b3 : (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 152 + 3) =
            byteArrayRead vA.data (64 + 3) := hByteOrig 3 (by decide)
        have b4 : (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 152 + 4) =
            byteArrayRead vA.data (64 + 4) := hByteOrig 4 (by decide)
        have b5 : (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 152 + 4 + 1) =
            byteArrayRead vA.data (64 + 4 + 1) := by
          rw [UInt64.add_assoc]
          exact hByteOrig 5 (by decide)
        have b6 : (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 152 + 4 + 2) =
            byteArrayRead vA.data (64 + 4 + 2) := by
          rw [UInt64.add_assoc]
          exact hByteOrig 6 (by decide)
        have b7 : (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 152 + 4 + 3) =
            byteArrayRead vA.data (64 + 4 + 3) := by
          rw [UInt64.add_assoc]
          exact hByteOrig 7 (by decide)
        change (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 152 + 0) =
          byteArrayRead vA.data 64 at b0
        rw [u64_add_0] at b0
        unfold SvmState.readU64 SvmState.readU32 ChainAcct.splAmount byteArrayReadU64 byteArrayReadU32
        dsimp only
        rw [b0, b1, b2, b3, b4, b5, b6, b7]
      rw [hAmtEq]
      exact Nat.le_refl _

end Percolator.Verify.Promise6ProgCompanionKit
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.Promise6ProgCompanionKit."
