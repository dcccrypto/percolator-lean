/-
  Percolator.Verify.ChainSplLaws
  **Derived SPL Token `TransferChecked` Runtime Laws, `safeSplCpiHandler` Soundness, Swap & `CpiFree`**:

  Proves directly on `LeanSVM.CPI.tokenTransferChecked` / `tokenTransferCheckedSigned` and
  Agave's real `defaultCpiHandler` (with ZERO assumed CPI laws, ZERO `sorry`, ZERO axioms):
    1. `safeSplCpiHandler_splLaw`:
       `UserSecurity.SplTokenV1RuntimeLaw ACC_MEM_LO (safeSplCpiHandler dexKey vaultPdaKey)`!
    2. `safeSplCpiHandler_pdaLaw`:
       `UserSecurity.PdaSeedUniqueLaw (toUsPubkey dexKey) (toUsPubkey vaultPdaKey) (safeSplCpiHandler dexKey vaultPdaKey)`!
    3. `tokenTransferChecked_swap_to_safe` & `tokenTransferCheckedSigned_swap_to_safe`:
       Swapping `defaultCpiHandler → safeSplCpiHandler dexKey vaultPdaKey` on any valid non-native
       SPL transfer (with `delOpt = 0` & `keySeed = dexKey` when signed) preserves `.ok ()` and
       produces identical post-memory!
    4. `defaultCpi_tokenTransferChecked_general_ok` & `defaultCpi_tokenTransferCheckedSigned_general_ok`:
       General `defaultCpiHandler` specs handling BOTH native wSOL and non-native SPL accounts,
       exact signer checks, bounded fixed-target PDA uniqueness (`tcb.vaultPdaBoundedUnique`),
       and non-native credit preservation (`splBalance s dst ≤ splBalance s' dst`).
    5. `CpiFree` & `PreservesMem` combinators for lifting swaps & frames through `Program.dispatch`.

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.ChainSplCpi

namespace Percolator.Verify.ChainSplLaws

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.UserSecurity hiding Pubkey inSpan memEqRange SPL_TOKEN_SIZE SPL_TOKEN_AMOUNT_OFF spansDisjoint u64_add_toNat_noWrap STACK_MEM_HI ACC_MEM_LO readPubkey readU64_eq_of_memEqRange splTokenProgId
open Percolator.Verify
open Percolator.Verify.ChainCpi
open Percolator.Verify.ChainDispatch
open Percolator.Verify.ChainSplCpi

/-- Convert `LeanSVM.Verify.Pubkey` to `Percolator.UserSecurity.Pubkey`. -/
def toUsPubkey (k : LeanSVM.Verify.Pubkey) : UserSecurity.Pubkey := ⟨k.w0, k.w1, k.w2, k.w3⟩

theorem toUsPubkey_inj {a b : LeanSVM.Verify.Pubkey} (h : toUsPubkey a = toUsPubkey b) : a = b := by
  cases a; cases b; cases h; rfl

theorem usReadPubkey_eq (s : SvmState) (p : Ptr) :
    UserSecurity.readPubkey s p = toUsPubkey (LeanSVM.Verify.readPubkey s p) := rfl

theorem usSplTokenProgId_eq :
    UserSecurity.splTokenProgId = toUsPubkey LeanSVM.Verify.splTokenProgId := rfl

private theorem u64_ge_of_add104 {buf : UInt64}
    (h1 : 104 ≤ (buf + 104).toNat) (h2 : (buf + 104).toNat + 448 ≤ ACC_MEM_LO.toNat) :
    buf.toNat + 552 ≤ ACC_MEM_LO.toNat := by
  by_cases hw : buf.toNat + 104 < 2 ^ 64
  · have hAdd : (buf + 104).toNat = buf.toNat + 104 :=
      u64_add_toNat_noWrap (by have : (104 : UInt64).toNat = 104 := rfl; omega)
    omega
  · exfalso
    have hAdd := UInt64.toNat_add buf 104
    have h104 : (104 : UInt64).toNat = 104 := rfl
    rw [h104] at hAdd
    have hGe : 2 ^ 64 ≤ buf.toNat + 104 := by omega
    have hLt : buf.toNat + 104 < 2 * 2 ^ 64 := by have := buf.toNat_lt; omega
    rw [Nat.mod_eq_sub_mod hGe, Nat.mod_eq_of_lt (by omega)] at hAdd
    rw [hAdd] at h1
    have := buf.toNat_lt
    omega

private theorem acc_keyPtr_toNat (a : AccountView) (h : a.toNat + 8 < 2 ^ 64) :
    (AccountView.keyPtr a).toNat = a.toNat + 8 := by
  change (a + 8).toNat = a.toNat + 8
  rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)]; rfl

private theorem acc_ownerPtr_toNat (a : AccountView) (h : a.toNat + 40 < 2 ^ 64) :
    (AccountView.ownerPtr a).toNat = a.toNat + 40 := by
  change (a + 40).toNat = a.toNat + 40
  rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)]; rfl

private theorem acc_dataPtr_toNat (a : AccountView) (h : a.toNat + 88 < 2 ^ 64) :
    (AccountView.dataPtr a).toNat = a.toNat + 88 := by
  change (a + 88).toNat = a.toNat + 88
  rw [u64_add_toNat_noWrap (by have : (88 : UInt64).toNat = 88 := rfl; omega)]; rfl

private theorem decodeCpiInfos_4_keyPtrs (mem : UInt64 → UInt8) (ixPtr infosPtr seedsPtr seedsLen : UInt64)
    (callerProg : List UInt8) (txAlloc : UInt64) (i0 i1 i2 i3 : CpiAccountInfo) (rest : List CpiAccountInfo)
    (h : (decodeCpiInvocation mem ixPtr infosPtr 4 seedsPtr seedsLen callerProg txAlloc).infos =
      i0 :: i1 :: i2 :: i3 :: rest) :
    i0.infoPtr = infosPtr ∧
    i0.keyPtr = memReadU64 mem infosPtr ∧
    i1.keyPtr = memReadU64 mem (infosPtr + 56) ∧
    i2.keyPtr = memReadU64 mem (infosPtr + 112) ∧
    i3.keyPtr = memReadU64 mem (infosPtr + 168) := by
  unfold decodeCpiInvocation at h; dsimp only at h
  rw [show (4 : UInt64).toNat = 4 from rfl] at h
  have h1 : infosPtr + 56 + 56 = infosPtr + 112 := by rw [u64_add_assoc]; rfl
  have h2 : infosPtr + 56 + 56 + 56 = infosPtr + 168 := by rw [h1, u64_add_assoc]; rfl
  unfold decodeCpiInfos at h; dsimp only at h
  unfold decodeCpiInfos at h; dsimp only at h
  unfold decodeCpiInfos at h; dsimp only at h
  unfold decodeCpiInfos at h; dsimp only at h
  rw [h2, h1] at h
  injection h with h0 h; injection h with h1' h; injection h with h2' h; injection h with h3' _
  rw [← h0, ← h1', ← h2', ← h3']; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem accView_bounds_of_keyPtr' (a : AccountView) (k : Nat)
    (hLo : ACC_MEM_LO.toNat + 8 ≤ (AccountView.keyPtr a).toNat)
    (hHi : (AccountView.keyPtr a).toNat + k ≤ 2 ^ 64) :
    ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 8 + k ≤ 2 ^ 64 := by
  have hK : AccountView.keyPtr a = a + 8 := rfl
  rw [hK] at hLo hHi
  by_cases hWrap : a.toNat + 8 < 2 ^ 64
  · have h8 : (a + 8).toNat = a.toNat + 8 := u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)
    omega
  · exfalso
    have h1 := UInt64.toNat_add a 8
    have h8n : (8 : UInt64).toNat = 8 := rfl
    rw [h8n] at h1
    have hLt : a.toNat + 8 < 2 * 2 ^ 64 := by have := a.toNat_lt; omega
    have hGe : 2 ^ 64 ≤ a.toNat + 8 := by omega
    rw [Nat.mod_eq_sub_mod hGe, Nat.mod_eq_of_lt (by omega)] at h1
    rw [h1] at hLo
    have : ACC_MEM_LO.toNat > 100 := by decide
    have := a.toNat_lt
    omega

private theorem safeSplCpiHandler_ok_elim {dexKey vaultPdaKey : LeanSVM.Verify.Pubkey}
    {mem propMem : UInt64 → UInt8} {inv : CpiInvocation}
    (h : safeSplCpiHandler dexKey vaultPdaKey mem inv = (0, propMem)) :
    ∃ src mint dst auth rest, inv.infos = src :: mint :: dst :: auth :: rest ∧
      104 ≤ src.infoPtr.toNat ∧ src.infoPtr.toNat + 448 ≤ ACC_MEM_LO.toNat ∧
      isSplTokenV1Inv mem inv ∧
      10 ≤ inv.dataLen.toNat ∧ mem inv.dataPtr = 12 ∧
      ACC_MEM_LO.toNat + 8 ≤ src.keyPtr.toNat ∧
      ACC_MEM_LO.toNat + 8 ≤ mint.keyPtr.toNat ∧
      ACC_MEM_LO.toNat + 8 ≤ dst.keyPtr.toNat ∧
      ACC_MEM_LO.toNat + 8 ≤ auth.keyPtr.toNat ∧
      ACC_MEM_LO.toNat + 8 ≤ inv.progKeyPtr.toNat ∧
      src.ownerPtr = src.keyPtr + 32 ∧ src.dataPtr = src.keyPtr + 80 ∧
      dst.ownerPtr = dst.keyPtr + 32 ∧ dst.dataPtr = dst.keyPtr + 80 ∧
      src.keyPtr.toNat + 245 ≤ 2 ^ 64 ∧ mint.keyPtr.toNat + 80 ≤ 2 ^ 64 ∧
      dst.keyPtr.toNat + 245 ≤ 2 ^ 64 ∧ auth.keyPtr.toNat + 80 ≤ 2 ^ 64 ∧
      inv.progKeyPtr.toNat + 32 ≤ 2 ^ 64 ∧
      memReadU32 mem (src.dataPtr + 109) = 0 ∧ memReadU32 mem (dst.dataPtr + 109) = 0 ∧
      (src.dataPtr = dst.dataPtr ∨
        (memEq32 mem src.keyPtr dst.keyPtr = false ∧
         (src.dataPtr.toNat + 129 ≤ dst.dataPtr.toNat + 64 ∨
          dst.dataPtr.toNat + 72 ≤ src.dataPtr.toNat + 64))) ∧
      (inv.seedsLen ≠ 0 →
        inv.seedsLen = 1 ∧ memReadU32 mem (src.dataPtr + 72) = 0 ∧
        (memReadBytes mem (src.dataPtr + 32) 32 = pubkeyToBytes vaultPdaKey →
          let seedsArr := memReadU64 mem inv.seedsPtr
          let numSeeds := memReadU64 mem (inv.seedsPtr + 8)
          let keySeedPtr := memReadU64 mem (seedsArr + 16)
          numSeeds = 3 ∧ ACC_MEM_LO.toNat ≤ keySeedPtr.toNat ∧
          keySeedPtr.toNat + 32 ≤ 2 ^ 64 ∧
          memReadBytes mem keySeedPtr 32 = pubkeyToBytes dexKey)) ∧
      defaultCpiHandler mem inv = (0, propMem) := by
  unfold safeSplCpiHandler at h; dsimp only at h
  cases hInf : inv.infos with
  | nil => simp [hInf] at h
  | cons src r1 =>
    cases r1 with
    | nil => simp [hInf] at h
    | cons mint r2 =>
      cases r2 with
      | nil => simp [hInf] at h
      | cons dst r3 =>
        cases r3 with
        | nil => simp [hInf] at h
        | cons auth rest =>
          simp only [hInf] at h
          let okStack := decide (104 ≤ src.infoPtr.toNat) && decide (src.infoPtr.toNat + 448 ≤ ACC_MEM_LO.toNat)
          let isTok12 :=
            memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
            memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
            memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
            memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3 &&
            decide (10 ≤ inv.dataLen.toNat) &&
            (mem inv.dataPtr == 12)
          let okPtrs :=
            decide (ACC_MEM_LO.toNat + 8 ≤ src.keyPtr.toNat) &&
            decide (ACC_MEM_LO.toNat + 8 ≤ mint.keyPtr.toNat) &&
            decide (ACC_MEM_LO.toNat + 8 ≤ dst.keyPtr.toNat) &&
            decide (ACC_MEM_LO.toNat + 8 ≤ auth.keyPtr.toNat) &&
            decide (ACC_MEM_LO.toNat + 8 ≤ inv.progKeyPtr.toNat) &&
            (src.ownerPtr == src.keyPtr + 32) &&
            (src.dataPtr == src.keyPtr + 80) &&
            (dst.ownerPtr == dst.keyPtr + 32) &&
            (dst.dataPtr == dst.keyPtr + 80) &&
            decide (src.keyPtr.toNat + 245 ≤ 2 ^ 64) &&
            decide (mint.keyPtr.toNat + 80 ≤ 2 ^ 64) &&
            decide (dst.keyPtr.toNat + 245 ≤ 2 ^ 64) &&
            decide (auth.keyPtr.toNat + 80 ≤ 2 ^ 64) &&
            decide (inv.progKeyPtr.toNat + 32 ≤ 2 ^ 64)
          let nonNative :=
            (memReadU32 mem (src.dataPtr + 109) == 0) &&
            (memReadU32 mem (dst.dataPtr + 109) == 0)
          let disjOrSame :=
            (src.dataPtr == dst.dataPtr) ||
            (!memEq32 mem src.keyPtr dst.keyPtr &&
              (decide (src.dataPtr.toNat + 129 ≤ dst.dataPtr.toNat + 64) ||
               decide (dst.dataPtr.toNat + 72 ≤ src.dataPtr.toNat + 64)))
          let signedOk :=
            if inv.seedsLen == 0 then true
            else
              (inv.seedsLen == 1) &&
              (memReadU32 mem (src.dataPtr + 72) == 0) &&
              if memReadBytes mem (src.dataPtr + 32) 32 == pubkeyToBytes vaultPdaKey then
                let seedsArr := memReadU64 mem inv.seedsPtr
                let numSeeds := memReadU64 mem (inv.seedsPtr + 8)
                let keySeedPtr := memReadU64 mem (seedsArr + 16)
                (numSeeds == 3) &&
                decide (ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) &&
                decide (keySeedPtr.toNat + 32 ≤ 2 ^ 64) &&
                (memReadBytes mem keySeedPtr 32 == pubkeyToBytes dexKey)
              else true
          change (if (okStack && isTok12 && okPtrs && nonNative && disjOrSame && signedOk) = true then
            defaultCpiHandler mem inv else (1, mem)) = (0, propMem) at h
          by_cases hCond : (okStack && isTok12 && okPtrs && nonNative && disjOrSame && signedOk) = true
          · simp only [hCond, ↓reduceIte] at h
            simp only [Bool.and_eq_true] at hCond
            rcases hCond with ⟨⟨⟨⟨⟨hSt, hTk⟩, hPt⟩, hNN⟩, hDj⟩, hSigned⟩
            simp only [okStack, Bool.and_eq_true, decide_eq_true_eq] at hSt
            simp only [isTok12, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hTk
            simp only [okPtrs, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hPt
            simp only [nonNative, Bool.and_eq_true, beq_iff_eq] at hNN
            simp only [disjOrSame, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_true_eq, beq_iff_eq] at hDj
            refine ⟨src, mint, dst, auth, rest, rfl, hSt.1, hSt.2,
              ⟨hTk.1.1.1.1.1, hTk.1.1.1.1.2, hTk.1.1.1.2, hTk.1.1.2⟩, hTk.1.2, hTk.2,
              hPt.1.1.1.1.1.1.1.1.1.1.1.1.1, hPt.1.1.1.1.1.1.1.1.1.1.1.1.2,
              hPt.1.1.1.1.1.1.1.1.1.1.1.2, hPt.1.1.1.1.1.1.1.1.1.1.2, hPt.1.1.1.1.1.1.1.1.1.2,
              hPt.1.1.1.1.1.1.1.1.2, hPt.1.1.1.1.1.1.1.2, hPt.1.1.1.1.1.1.2, hPt.1.1.1.1.1.2,
              hPt.1.1.1.1.2, hPt.1.1.1.2, hPt.1.1.2, hPt.1.2, hPt.2,
              hNN.1, hNN.2, hDj, ?_, h⟩
            intro hSeedsNe
            dsimp only [signedOk] at hSigned
            have hBeqF : (inv.seedsLen == 0) = false := by simp [hSeedsNe]
            simp only [hBeqF, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hSigned
            rcases hSigned with ⟨⟨hS1, hDel0⟩, hPda⟩
            refine ⟨hS1, hDel0, ?_⟩
            intro hOwnEq
            simp only [hOwnEq, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hPda
            exact ⟨hPda.1.1.1, hPda.1.1.2, hPda.1.2, hPda.2⟩
          · simp only [hCond] at h; cases h

private theorem safeSplCpiHandler_eq_default {dexKey vaultPdaKey : LeanSVM.Verify.Pubkey}
    {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo} {rest : List CpiAccountInfo}
    (hInf : inv.infos = src :: mint :: dst :: auth :: rest)
    (hSt1 : 104 ≤ src.infoPtr.toNat) (hSt2 : src.infoPtr.toNat + 448 ≤ ACC_MEM_LO.toNat)
    (hTok : isSplTokenV1Inv mem inv)
    (hDL : 10 ≤ inv.dataLen.toNat) (hOp : mem inv.dataPtr = 12)
    (hSLo : ACC_MEM_LO.toNat + 8 ≤ src.keyPtr.toNat)
    (hMLo : ACC_MEM_LO.toNat + 8 ≤ mint.keyPtr.toNat)
    (hDLo : ACC_MEM_LO.toNat + 8 ≤ dst.keyPtr.toNat)
    (hALo : ACC_MEM_LO.toNat + 8 ≤ auth.keyPtr.toNat)
    (hPLo : ACC_MEM_LO.toNat + 8 ≤ inv.progKeyPtr.toNat)
    (hSOw : src.ownerPtr = src.keyPtr + 32) (hSD : src.dataPtr = src.keyPtr + 80)
    (hDOw : dst.ownerPtr = dst.keyPtr + 32) (hDD : dst.dataPtr = dst.keyPtr + 80)
    (hSHi : src.keyPtr.toNat + 245 ≤ 2 ^ 64) (hMHi : mint.keyPtr.toNat + 80 ≤ 2 ^ 64)
    (hDHi : dst.keyPtr.toNat + 245 ≤ 2 ^ 64) (hAHi : auth.keyPtr.toNat + 80 ≤ 2 ^ 64)
    (hPHi : inv.progKeyPtr.toNat + 32 ≤ 2 ^ 64)
    (hSNat : memReadU32 mem (src.dataPtr + 109) = 0)
    (hDNat : memReadU32 mem (dst.dataPtr + 109) = 0)
    (hDisj : src.dataPtr = dst.dataPtr ∨
      (memEq32 mem src.keyPtr dst.keyPtr = false ∧
       (src.dataPtr.toNat + 129 ≤ dst.dataPtr.toNat + 64 ∨
        dst.dataPtr.toNat + 72 ≤ src.dataPtr.toNat + 64)))
    (hSigned : inv.seedsLen = 0 ∨
      (inv.seedsLen = 1 ∧ memReadU32 mem (src.dataPtr + 72) = 0 ∧
        (memReadBytes mem (src.dataPtr + 32) 32 = pubkeyToBytes vaultPdaKey →
          let seedsArr := memReadU64 mem inv.seedsPtr
          let numSeeds := memReadU64 mem (inv.seedsPtr + 8)
          let keySeedPtr := memReadU64 mem (seedsArr + 16)
          numSeeds = 3 ∧ ACC_MEM_LO.toNat ≤ keySeedPtr.toNat ∧
          keySeedPtr.toNat + 32 ≤ 2 ^ 64 ∧
          memReadBytes mem keySeedPtr 32 = pubkeyToBytes dexKey))) :
    safeSplCpiHandler dexKey vaultPdaKey mem inv = defaultCpiHandler mem inv := by
  unfold safeSplCpiHandler; dsimp only; rw [hInf]; dsimp only
  have hCond :
      (decide (104 ≤ src.infoPtr.toNat) && decide (src.infoPtr.toNat + 448 ≤ ACC_MEM_LO.toNat)) &&
      (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
       memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
       memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
       memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3 &&
       decide (10 ≤ inv.dataLen.toNat) && (mem inv.dataPtr == 12)) &&
      (decide (ACC_MEM_LO.toNat + 8 ≤ src.keyPtr.toNat) &&
       decide (ACC_MEM_LO.toNat + 8 ≤ mint.keyPtr.toNat) &&
       decide (ACC_MEM_LO.toNat + 8 ≤ dst.keyPtr.toNat) &&
       decide (ACC_MEM_LO.toNat + 8 ≤ auth.keyPtr.toNat) &&
       decide (ACC_MEM_LO.toNat + 8 ≤ inv.progKeyPtr.toNat) &&
       (src.ownerPtr == src.keyPtr + 32) && (src.dataPtr == src.keyPtr + 80) &&
       (dst.ownerPtr == dst.keyPtr + 32) && (dst.dataPtr == dst.keyPtr + 80) &&
       decide (src.keyPtr.toNat + 245 ≤ 2 ^ 64) && decide (mint.keyPtr.toNat + 80 ≤ 2 ^ 64) &&
       decide (dst.keyPtr.toNat + 245 ≤ 2 ^ 64) && decide (auth.keyPtr.toNat + 80 ≤ 2 ^ 64) &&
       decide (inv.progKeyPtr.toNat + 32 ≤ 2 ^ 64)) &&
      ((memReadU32 mem (src.dataPtr + 109) == 0) && (memReadU32 mem (dst.dataPtr + 109) == 0)) &&
      ((src.dataPtr == dst.dataPtr) ||
       (!memEq32 mem src.keyPtr dst.keyPtr &&
        (decide (src.dataPtr.toNat + 129 ≤ dst.dataPtr.toNat + 64) ||
         decide (dst.dataPtr.toNat + 72 ≤ src.dataPtr.toNat + 64)))) &&
      (if inv.seedsLen == 0 then true
       else (inv.seedsLen == 1) && (memReadU32 mem (src.dataPtr + 72) == 0) &&
         if memReadBytes mem (src.dataPtr + 32) 32 == pubkeyToBytes vaultPdaKey then
           let seedsArr := memReadU64 mem inv.seedsPtr
           let numSeeds := memReadU64 mem (inv.seedsPtr + 8)
           let keySeedPtr := memReadU64 mem (seedsArr + 16)
           (numSeeds == 3) && decide (ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) &&
           decide (keySeedPtr.toNat + 32 ≤ 2 ^ 64) && (memReadBytes mem keySeedPtr 32 == pubkeyToBytes dexKey)
         else true) = true := by
    rcases hTok with ⟨hw0, hw1, hw2, hw3⟩
    have hSignB : (if inv.seedsLen == 0 then true
       else (inv.seedsLen == 1) && (memReadU32 mem (src.dataPtr + 72) == 0) &&
         if memReadBytes mem (src.dataPtr + 32) 32 == pubkeyToBytes vaultPdaKey then
           let seedsArr := memReadU64 mem inv.seedsPtr
           let numSeeds := memReadU64 mem (inv.seedsPtr + 8)
           let keySeedPtr := memReadU64 mem (seedsArr + 16)
           (numSeeds == 3) && decide (ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) &&
           decide (keySeedPtr.toNat + 32 ≤ 2 ^ 64) && (memReadBytes mem keySeedPtr 32 == pubkeyToBytes dexKey)
         else true) = true := by
      rcases hSigned with h0 | ⟨h1, hDel0, hPda⟩
      · simp [h0]
      · simp only [h1, show ((1 : UInt64) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, hDel0, Bool.and_true, Bool.true_and]
        split
        · next hOwn =>
          have hP := hPda (beq_iff_eq.mp hOwn)
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          exact ⟨⟨⟨hP.1, hP.2.1⟩, hP.2.2.1⟩, hP.2.2.2⟩
        · rfl
    refine (Bool.and_eq_true _ _).mpr ⟨?_, hSignB⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨hSt1, hSt2⟩, ⟨⟨⟨⟨⟨hw0, hw1⟩, hw2⟩, hw3⟩, hDL⟩, hOp⟩⟩,
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hSLo, hMLo⟩, hDLo⟩, hALo⟩, hPLo⟩, hSOw⟩, hSD⟩, hDOw⟩, hDD⟩,
      hSHi⟩, hMHi⟩, hDHi⟩, hAHi⟩, hPHi⟩⟩, ⟨hSNat, hDNat⟩⟩, hDisj⟩
  exact ite_eq_left_of_eq_true _ _ (eq_true hCond)

private theorem splTransfer_nonNative_post
    (s sMid s' : SvmState) (buf : Ptr) (_tokProg src mint dst auth : AccountView)
    (amt : UInt64) (seedsPtr seedsLen : UInt64) (propMem : UInt64 → UInt8)
    (hMemAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sMid.mem x = s.mem x)
    (hPropCall : defaultCpiHandler sMid.mem
      (decodeCpiInvocation sMid.mem buf (buf + 104) 4 seedsPtr seedsLen sMid.callerProgramId sMid.txDataAllocated) = (0, propMem))
    (hMem' : ∀ a : UInt64, s'.mem a =
      if cpiAddrWritable sMid.mem propMem
        (decodeCpiInvocation sMid.mem buf (buf + 104) 4 seedsPtr seedsLen sMid.callerProgramId sMid.txDataAllocated) a = true
      then propMem a else sMid.mem a)
    (hDLen : (decodeCpiInvocation sMid.mem buf (buf + 104) 4 seedsPtr seedsLen sMid.callerProgramId sMid.txDataAllocated).dataLen = 10)
    (hOp12 : sMid.mem (decodeCpiInvocation sMid.mem buf (buf + 104) 4 seedsPtr seedsLen sMid.callerProgramId sMid.txDataAllocated).dataPtr = 12)
    (hAmt : memReadU64 sMid.mem ((decodeCpiInvocation sMid.mem buf (buf + 104) 4 seedsPtr seedsLen sMid.callerProgramId sMid.txDataAllocated).dataPtr + 1) = amt)
    (hTokInv : isSplTokenV1Inv sMid.mem (decodeCpiInvocation sMid.mem buf (buf + 104) 4 seedsPtr seedsLen sMid.callerProgramId sMid.txDataAllocated))
    (hSrcLo : ACC_MEM_LO.toNat ≤ src.toNat) (hSrcHi : src.toNat + 253 ≤ 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dst.toNat) (hDstHi : dst.toNat + 253 ≤ 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ auth.toNat) (hAuthHi : auth.toNat + 88 ≤ 2 ^ 64)
    (hInfos : (decodeCpiInvocation sMid.mem buf (buf + 104) 4 seedsPtr seedsLen sMid.callerProgramId sMid.txDataAllocated).infos =
      [{ infoPtr := buf + 104, keyPtr := AccountView.keyPtr src, lamportsPtr := src + ABI.accLamportsOffset,
         dataLen := s.readU64 (src + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr src, ownerPtr := AccountView.ownerPtr src,
         isSigner := s.mem (src + ABI.accIsSignerOffset) != 0, isWritable := s.mem (src + ABI.accIsWritableOffset) != 0 },
       { infoPtr := buf + 160, keyPtr := AccountView.keyPtr mint, lamportsPtr := mint + ABI.accLamportsOffset,
         dataLen := s.readU64 (mint + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr mint, ownerPtr := AccountView.ownerPtr mint,
         isSigner := s.mem (mint + ABI.accIsSignerOffset) != 0, isWritable := s.mem (mint + ABI.accIsWritableOffset) != 0 },
       { infoPtr := buf + 216, keyPtr := AccountView.keyPtr dst, lamportsPtr := dst + ABI.accLamportsOffset,
         dataLen := s.readU64 (dst + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr dst, ownerPtr := AccountView.ownerPtr dst,
         isSigner := s.mem (dst + ABI.accIsSignerOffset) != 0, isWritable := s.mem (dst + ABI.accIsWritableOffset) != 0 },
       { infoPtr := buf + 272, keyPtr := AccountView.keyPtr auth, lamportsPtr := auth + ABI.accLamportsOffset,
         dataLen := s.readU64 (auth + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr auth, ownerPtr := AccountView.ownerPtr auth,
         isSigner := s.mem (auth + ABI.accIsSignerOffset) != 0, isWritable := s.mem (auth + ABI.accIsWritableOffset) != 0 }])
    (hSNat : memReadU32 sMid.mem (AccountView.dataPtr src + 109) = 0)
    (hDisjOrSame : AccountView.dataPtr src = AccountView.dataPtr dst ∨
      (memEq32 sMid.mem (AccountView.keyPtr src) (AccountView.keyPtr dst) = false ∧
       ((AccountView.dataPtr src).toNat + 129 ≤ (AccountView.dataPtr dst).toNat + 64 ∨
        (AccountView.dataPtr dst).toNat + 72 ≤ (AccountView.dataPtr src).toNat + 64))) :
    amt.toNat ≤ UserSecurity.splBalance s src ∧
    UserSecurity.SplTokAcc s src ∧
    UserSecurity.SplTokAcc s dst ∧
    (UserSecurity.readPubkey s (AccountView.dataPtr src + UserSecurity.SPL_TOKEN_OWNER_OFF) =
      UserSecurity.readPubkey s (AccountView.keyPtr auth) ∨ s.readU32 (AccountView.dataPtr src + 72) = 1) ∧
    (src ≠ dst →
      UserSecurity.splBalance s' src = UserSecurity.splBalance s src - amt.toNat ∧
      UserSecurity.splBalance s' dst = UserSecurity.splBalance s dst + amt.toNat ∧
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
        ¬ UserSecurity.inSpan (AccountView.dataPtr src + UserSecurity.SPL_TOKEN_AMOUNT_OFF) 8 a →
        ¬ UserSecurity.inSpan (AccountView.dataPtr dst + UserSecurity.SPL_TOKEN_AMOUNT_OFF) 8 a →
        (s.readU32 (AccountView.dataPtr src + 72) = 0 ∨ ¬ UserSecurity.inSpan (AccountView.dataPtr src + 72) 57 a) →
        s'.mem a = s.mem a)) ∧
    (src = dst →
      UserSecurity.splBalance s' src = UserSecurity.splBalance s src ∧
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → s'.mem a = s.mem a)) := by
  let inv := decodeCpiInvocation sMid.mem buf (buf + 104) 4 seedsPtr seedsLen sMid.callerProgramId sMid.txDataAllocated
  have hOk := defaultCpiHandler_splTransferChecked_ok sMid.mem propMem inv _ _ _ _ [] hTokInv
    (by rw [hDLen]; decide) hOp12 hInfos hPropCall
  have hW0 := hOk.1; have hW2 := hOk.2.1; have hSrcOwn := hOk.2.2.2.1; have hDstOwn := hOk.2.2.2.2.2.1
  have hSrcSz := hOk.2.2.2.2.2.2.1; have hDstSz := hOk.2.2.2.2.2.2.2.1
  have hBalGe := hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSelf := hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDiff := hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSrcD : (AccountView.dataPtr src).toNat = src.toNat + 88 := by
    unfold AccountView.dataPtr; rw [u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)]; rfl
  have hDstD : (AccountView.dataPtr dst).toNat = dst.toNat + 88 := by
    unfold AccountView.dataPtr; rw [u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)]; rfl
  have hSrcD64 : (AccountView.dataPtr src + 64).toNat = (AccountView.dataPtr src).toNat + 64 :=
    u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega)
  have hDstD64 : (AccountView.dataPtr dst + 64).toNat = (AccountView.dataPtr dst).toNat + 64 :=
    u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega)
  have hGen := defaultCpiHandler_splTransferChecked_general_frame sMid.mem propMem inv _ _ _ _ [] hTokInv
    (by rw [hDLen]; decide) hOp12 hInfos hPropCall
    (by dsimp only; rw [hSrcD64]; omega) (by dsimp only; rw [hDstD64]; omega)
    (by dsimp only; change (src + 72).toNat + 8 ≤ 2 ^ 64; rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)]; have : (72 : UInt64).toNat = 72 := rfl; omega)
    (by dsimp only; change (dst + 72).toNat + 8 ≤ 2 ^ 64; rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)]; have : (72 : UInt64).toNat = 72 := rfl; omega)
  have hAuthOk := hGen.2.1
  have hSrcD32 : (AccountView.dataPtr src + 32).toNat = (AccountView.dataPtr src).toNat + 32 :=
    u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)
  have hSrcD72 : (AccountView.dataPtr src + 72).toNat = (AccountView.dataPtr src).toNat + 72 :=
    u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)
  have hSrcOw : (AccountView.ownerPtr src).toNat = src.toNat + 40 := by
    change (src + 40).toNat = src.toNat + 40; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)]; rfl
  have hDstOw : (AccountView.ownerPtr dst).toNat = dst.toNat + 40 := by
    change (dst + 40).toNat = dst.toNat + 40; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)]; rfl
  have hAuthK : (AccountView.keyPtr auth).toNat = auth.toNat + 8 := by
    change (auth + 8).toNat = auth.toNat + 8; rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)]; rfl
  have hTokEq : LeanSVM.Verify.readPubkey sMid inv.progKeyPtr = LeanSVM.Verify.splTokenProgId := by
    unfold LeanSVM.Verify.readPubkey LeanSVM.Verify.splTokenProgId
    rcases hTokInv with ⟨hw0, hw1, hw2, hw3⟩
    simp only [memReadU64_eq_readU64] at hw0 hw1 hw2 hw3
    rw [hw0, hw1, hw2, hw3]
  have hMidToS_pk : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 →
      LeanSVM.Verify.readPubkey sMid p = LeanSVM.Verify.readPubkey s p := fun p hpLo hpHi =>
    readPubkey_eq_of_memEqRange hpHi (fun x hx => hMemAcc x (by unfold inSpan at hx; omega))
  have hMidToS_u64 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 →
      sMid.readU64 p = s.readU64 p := fun p hpLo hpHi =>
    readU64_eq_of_memEqRange hpHi (fun x hx => hMemAcc x (by unfold inSpan at hx; omega))
  have hMidToS_u32 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 4 ≤ 2 ^ 64 →
      sMid.readU32 p = s.readU32 p := fun p hpLo hpHi =>
    readU32_eq_of_memEqRange hpHi (fun x hx => hMemAcc x (by unfold inSpan at hx; omega))
  have hSrcSpl : UserSecurity.SplTokAcc s src := by
    refine ⟨?_, hSrcSz⟩
    rw [usReadPubkey_eq, usSplTokenProgId_eq]; congr 1
    rw [← hMidToS_pk _ (by omega) (by omega)]
    exact ((memEq32_iff_readPubkey_eq sMid _ _).mp hSrcOwn).trans hTokEq
  have hDstSpl : UserSecurity.SplTokAcc s dst := by
    refine ⟨?_, hDstSz⟩
    rw [usReadPubkey_eq, usSplTokenProgId_eq]; congr 1
    rw [← hMidToS_pk _ (by omega) (by omega)]
    exact ((memEq32_iff_readPubkey_eq sMid _ _).mp hDstOwn).trans hTokEq
  have hBalGe' : amt.toNat ≤ UserSecurity.splBalance s src := by
    unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF
    rw [← hMidToS_u64 (AccountView.dataPtr src + 64) (by omega) (by omega)]
    rw [← memReadU64_eq_readU64, ← hAmt]; exact hBalGe
  have hAuth' : UserSecurity.readPubkey s (AccountView.dataPtr src + UserSecurity.SPL_TOKEN_OWNER_OFF) =
      UserSecurity.readPubkey s (AccountView.keyPtr auth) ∨ s.readU32 (AccountView.dataPtr src + 72) = 1 := by
    rcases hAuthOk with hOw | hDel1
    · left
      rw [usReadPubkey_eq, usReadPubkey_eq]; congr 1
      change LeanSVM.Verify.readPubkey s (AccountView.dataPtr src + 32) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr auth)
      rw [← hMidToS_pk _ (by omega) (by omega), ← hMidToS_pk _ (by omega) (by omega)]
      exact (memEq32_iff_readPubkey_eq sMid _ _).mp hOw
    · right
      rw [← hMidToS_u32 _ (by omega) (by omega), ← memReadU32_eq_readU32]; exact hDel1
  refine ⟨hBalGe', hSrcSpl, hDstSpl, hAuth', ?_, ?_⟩
  · intro hNe
    have hDNe : AccountView.dataPtr src ≠ AccountView.dataPtr dst := by
      intro heq; apply hNe
      unfold AccountView.dataPtr at heq
      have := congrArg (· - ABI.accDataOffset) heq
      simp at this; exact this
    rcases hDisjOrSame with hEq | ⟨hKeyNe, hSep⟩
    · exact absurd hEq hDNe
    · have hSpDisj : spansDisjoint (AccountView.dataPtr src + 64) 65 (AccountView.dataPtr dst + 64) 8 := by
        unfold spansDisjoint; rw [hSrcD64, hDstD64]
        have : (65 : UInt64).toNat = 65 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
      have hDiffOk := hDiff hKeyNe hSNat hSpDisj (by rw [hSrcD64]; omega) (by rw [hDstD64]; omega)
      rw [hAmt] at hDiffOk
      have hSrcWrt : ∀ a : UInt64, inSpan (AccountView.dataPtr src + 64) 8 a →
          cpiAddrWritable sMid.mem propMem inv a = true := by
        intro a ha
        apply cpiAddrWritable_of_owned_data sMid.mem propMem inv
          { infoPtr := buf + 104, keyPtr := AccountView.keyPtr src, lamportsPtr := src + ABI.accLamportsOffset,
            dataLen := s.readU64 (src + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr src, ownerPtr := AccountView.ownerPtr src,
            isSigner := s.mem (src + ABI.accIsSignerOffset) != 0, isWritable := s.mem (src + ABI.accIsWritableOffset) != 0 }
          a (by rw [hInfos]; exact List.Mem.head _)
          (cpiMetaAllowsWrite_of_calleeWritable sMid.mem inv 0 _ hW0) hSrcOwn
          (by rw [hSrcSz]; decide)
          (by unfold inSpan at ha; rw [hSrcD64] at ha; have : (8 : UInt64).toNat = 8 := rfl; rw [hSrcSz]; have : (165 : UInt64).toNat = 165 := rfl
              have hSub : (a - AccountView.dataPtr src).toNat = a.toNat - (AccountView.dataPtr src).toNat := u64_sub_toNat_noWrap (by omega)
              exact UInt64.lt_iff_toNat_lt.mpr (by rw [hSub]; omega))
      have hDstWrt : ∀ a : UInt64, inSpan (AccountView.dataPtr dst + 64) 8 a →
          cpiAddrWritable sMid.mem propMem inv a = true := by
        intro a ha
        apply cpiAddrWritable_of_owned_data sMid.mem propMem inv
          { infoPtr := buf + 216, keyPtr := AccountView.keyPtr dst, lamportsPtr := dst + ABI.accLamportsOffset,
            dataLen := s.readU64 (dst + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr dst, ownerPtr := AccountView.ownerPtr dst,
            isSigner := s.mem (dst + ABI.accIsSignerOffset) != 0, isWritable := s.mem (dst + ABI.accIsWritableOffset) != 0 }
          a (by rw [hInfos]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
          (cpiMetaAllowsWrite_of_calleeWritable sMid.mem inv 2 _ hW2) hDstOwn
          (by rw [hDstSz]; decide)
          (by unfold inSpan at ha; rw [hDstD64] at ha; have : (8 : UInt64).toNat = 8 := rfl; rw [hDstSz]; have : (165 : UInt64).toNat = 165 := rfl
              have hSub : (a - AccountView.dataPtr dst).toNat = a.toNat - (AccountView.dataPtr dst).toNat := u64_sub_toNat_noWrap (by omega)
              exact UInt64.lt_iff_toNat_lt.mpr (by rw [hSub]; omega))
      have hSrcAmt' : s'.readU64 (AccountView.dataPtr src + 64) = s.readU64 (AccountView.dataPtr src + 64) - amt := by
        have h1 : s'.readU64 (AccountView.dataPtr src + 64) = memReadU64 propMem (AccountView.dataPtr src + 64) := by
          have hEq : s'.readU64 (AccountView.dataPtr src + 64) =
              ({ sMid with mem := propMem } : SvmState).readU64 (AccountView.dataPtr src + 64) :=
            readU64_eq_of_memEqRange (by rw [hSrcD64]; omega)
              (fun x hx => by rw [hMem' x, hSrcWrt x hx]; simp only [↓reduceIte])
          rw [hEq, ← memReadU64_eq_readU64]
        rw [h1, hDiffOk.2.1, memReadU64_eq_readU64, hMidToS_u64 _ (by rw [hSrcD64]; omega) (by rw [hSrcD64]; omega)]
      have hDstAmt' : s'.readU64 (AccountView.dataPtr dst + 64) = s.readU64 (AccountView.dataPtr dst + 64) + amt := by
        have h1 : s'.readU64 (AccountView.dataPtr dst + 64) = memReadU64 propMem (AccountView.dataPtr dst + 64) := by
          have hEq : s'.readU64 (AccountView.dataPtr dst + 64) =
              ({ sMid with mem := propMem } : SvmState).readU64 (AccountView.dataPtr dst + 64) :=
            readU64_eq_of_memEqRange (by rw [hDstD64]; omega)
              (fun x hx => by rw [hMem' x, hDstWrt x hx]; simp only [↓reduceIte])
          rw [hEq, ← memReadU64_eq_readU64]
        rw [h1, hDiffOk.2.2.1, memReadU64_eq_readU64, hMidToS_u64 _ (by rw [hDstD64]; omega) (by rw [hDstD64]; omega)]
      refine ⟨?_, ?_, ?_⟩
      · unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF
        rw [hSrcAmt', u64_sub_toNat_noWrap (by exact hBalGe')]
      · unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF
        rw [hDstAmt', u64_add_toNat_noWrap (by
          have hNoOv := hDiffOk.1
          rw [memReadU64_eq_readU64, hMidToS_u64 _ (by rw [hDstD64]; omega) (by rw [hDstD64]; omega)] at hNoOv; exact hNoOv)]
      · intro a haLo haSrc haDst haDel
        rw [hMem' a]
        suffices hProp : propMem a = sMid.mem a by rw [hProp]; split <;> exact hMemAcc a haLo
        rcases haDel with hDel0 | hOutDel
        · have hDel0M : memReadU32 sMid.mem (AccountView.dataPtr src + 72) = 0 := by
            rw [memReadU32_eq_readU32, hMidToS_u32 _ (by omega) (by omega)]; exact hDel0
          exact (defaultCpiHandler_splTransferChecked_delZero_frame sMid.mem propMem inv _ _ _ _ []
            hTokInv (by rw [hDLen]; decide) hOp12 hInfos hPropCall hDel0M hSNat
            (by dsimp only; rw [hSrcD64]; omega) (by dsimp only; rw [hDstD64]; omega)).2 a
            (fun hin => haSrc hin) (fun hin => haDst hin)
        · apply hDiffOk.2.2.2 a
          · intro hin; unfold inSpan at hin
            by_cases hlt : a.toNat < (AccountView.dataPtr src + 64).toNat + 8
            · exact haSrc ⟨hin.1, hlt⟩
            · apply hOutDel; unfold UserSecurity.inSpan
              have : (65 : UInt64).toNat = 65 := rfl; have : (57 : UInt64).toNat = 57 := rfl
              rw [hSrcD64] at hin hlt; rw [hSrcD72]; omega
          · exact fun hin => haDst hin
  · intro hEq; subst hEq
    have hSelfEq : propMem = sMid.mem := hSelf ((memEq32_iff_readPubkey_eq sMid _ _).mpr rfl)
    have hAll : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → s'.mem a = s.mem a := fun a haLo => by
      rw [hMem' a, hSelfEq]; split <;> exact hMemAcc a haLo
    refine ⟨?_, hAll⟩
    unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF
    rw [readU64_eq_of_memEqRange (by omega) (fun x hx => hAll x (by unfold inSpan at hx; omega))]

/-! ### 1. `safeSplCpiHandler_splLaw` & `safeSplCpiHandler_pdaLaw` -/

/-- **THEOREM (`safeSplCpiHandler_splLaw` — ZERO Axioms, ZERO `sorry`)**:
    `safeSplCpiHandler dexKey vaultPdaKey` PROVABLY satisfies Percolator's full
    `UserSecurity.SplTokenV1RuntimeLaw ACC_MEM_LO`! -/
theorem safeSplCpiHandler_splLaw (dexKey vaultPdaKey : LeanSVM.Verify.Pubkey) :
    UserSecurity.SplTokenV1RuntimeLaw ACC_MEM_LO (safeSplCpiHandler dexKey vaultPdaKey) := by
  constructor
  · intro tokProg src mint dst auth amt dec s s' hCpi _ hCall
    obtain ⟨sMid, hMidSp, hMidCpi, _, _, _, hInvoke, _, hDec⟩ :=
      tokenTransferChecked_decode tokProg src mint dst auth amt dec s s' hCall
    obtain ⟨_, _, _, propMem, hPropSafe, hStack', _, _, _, hMem'⟩ :=
      sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ hInvoke
    rw [hMidCpi, hCpi] at hPropSafe
    obtain ⟨i0, i1, i2, i3, rest, hInfEq, hSt1, hSt2, hTokInv, _, _,
      hSLo, hMLo, hDLo, hALo, _, _, _, _, _, hSHi, hMHi, hDHi, hAHi, _,
      hSNat, _, hDisjOrSame, _, hPropDef⟩ := safeSplCpiHandler_ok_elim hPropSafe
    obtain ⟨hInfo0, hK0, hK1, hK2, hK3⟩ := decodeCpiInfos_4_keyPtrs _ _ _ _ _ _ _ _ _ _ _ _ hInfEq
    rw [hInfo0] at hSt1 hSt2
    have hBuf552 := u64_ge_of_add104 hSt1 hSt2
    obtain ⟨hSp376, hMemAcc, _, _, _, _, hDLen, hOp12, hAmt, _, _,
      hR0, hR1, hR2, hR3, hInfosFn⟩ := hDec (by omega)
    have ha1 : s.stackSp - 376 + 104 + 56 = s.stackSp - 376 + 160 := by rw [u64_add_assoc]; rfl
    have ha2 : s.stackSp - 376 + 104 + 112 = s.stackSp - 376 + 216 := by rw [u64_add_assoc]; rfl
    have ha3 : s.stackSp - 376 + 104 + 168 = s.stackSp - 376 + 272 := by rw [u64_add_assoc]; rfl
    rw [hR0] at hK0; rw [ha1, hR1] at hK1; rw [ha2, hR2] at hK2; rw [ha3, hR3] at hK3
    rw [hK0] at hSLo hSHi; rw [hK1] at hMLo hMHi; rw [hK2] at hDLo hDHi; rw [hK3] at hALo hAHi
    have hSB := accView_bounds_of_keyPtr' src 245 hSLo hSHi
    have hMB := accView_bounds_of_keyPtr' mint 80 hMLo hMHi
    have hDB := accView_bounds_of_keyPtr' dst 245 hDLo hDHi
    have hAB := accView_bounds_of_keyPtr' auth 80 hALo hAHi
    have hInfos := hInfosFn hSB.1 (by omega) hMB.1 (by omega) hDB.1 (by omega) hAB.1 (by omega)
    rw [hInfos] at hInfEq
    injection hInfEq with hi0 hInfEq; injection hInfEq with _ hInfEq; injection hInfEq with hi2 _
    subst hi0; subst hi2
    have hPost := splTransfer_nonNative_post s sMid s' (s.stackSp - 376) tokProg src mint dst auth
      amt 0 0 propMem hMemAcc hPropDef hMem' hDLen hOp12 hAmt hTokInv
      hSB.1 hSB.2 hDB.1 hDB.2 hAB.1 hAB.2 hInfos hSNat hDisjOrSame
    have hSp' : s'.stackSp.toNat = s.stackSp.toNat - 376 := by
      rw [hStack', hMidSp, u64_sub_toNat_noWrap (by have : (376 : UInt64).toNat = 376 := rfl; omega)]; rfl
    refine ⟨hPost.1, hPost.2.1, hPost.2.2.1, hPost.2.2.2.1, by omega, by omega,
      hPost.2.2.2.2.1, fun hEq => ⟨(hPost.2.2.2.2.2 hEq).1, fun a ha _ => (hPost.2.2.2.2.2 hEq).2 a ha⟩⟩
  · intro tokProg src mint dst pda amt dec tag keySeed bump s s' hCpi _ hCall
    obtain ⟨sMid, hMidSp, hMidCpi, _, _, _, hInvoke, _, hDec⟩ :=
      tokenTransferCheckedSigned_decode tokProg src mint dst pda amt dec tag keySeed bump s s' hCall
    obtain ⟨_, _, _, propMem, hPropSafe, hStack', _, _, _, hMem'⟩ :=
      sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ hInvoke
    rw [hMidCpi, hCpi] at hPropSafe
    obtain ⟨i0, i1, i2, i3, rest, hInfEq, hSt1, hSt2, hTokInv, _, _,
      hSLo, hMLo, hDLo, hALo, _, _, _, _, _, hSHi, hMHi, hDHi, hAHi, _,
      hSNat, _, hDisjOrSame, hSigned, hPropDef⟩ := safeSplCpiHandler_ok_elim hPropSafe
    obtain ⟨hInfo0, hK0, hK1, hK2, hK3⟩ := decodeCpiInfos_4_keyPtrs _ _ _ _ _ _ _ _ _ _ _ _ hInfEq
    rw [hInfo0] at hSt1 hSt2
    have hBuf552 := u64_ge_of_add104 hSt1 hSt2
    obtain ⟨hSp448, _, hSignLen1, hMemAcc, _, _, _, _, hDLen, hOp12, hAmt, _, hSeedsLen1,
      hR0, hR1, hR2, hR3, _, _, _, _, hInfosFn⟩ := hDec (by omega)
    rw [hSignLen1] at hInvoke hPropSafe hInfEq hTokInv hSigned hPropDef hMem'
    have ha1 : s.stackSp - 448 + 104 + 56 = s.stackSp - 448 + 160 := by rw [u64_add_assoc]; rfl
    have ha2 : s.stackSp - 448 + 104 + 112 = s.stackSp - 448 + 216 := by rw [u64_add_assoc]; rfl
    have ha3 : s.stackSp - 448 + 104 + 168 = s.stackSp - 448 + 272 := by rw [u64_add_assoc]; rfl
    rw [hR0] at hK0; rw [ha1, hR1] at hK1; rw [ha2, hR2] at hK2; rw [ha3, hR3] at hK3
    rw [hK0] at hSLo hSHi; rw [hK1] at hMLo hMHi; rw [hK2] at hDLo hDHi; rw [hK3] at hALo hAHi
    have hSB := accView_bounds_of_keyPtr' src 245 hSLo hSHi
    have hMB := accView_bounds_of_keyPtr' mint 80 hMLo hMHi
    have hDB := accView_bounds_of_keyPtr' dst 245 hDLo hDHi
    have hAB := accView_bounds_of_keyPtr' pda 80 hALo hAHi
    have hInfos := hInfosFn hSB.1 (by omega) hMB.1 (by omega) hDB.1 (by omega) hAB.1 (by omega)
    rw [hInfos] at hInfEq
    injection hInfEq with hi0 hInfEq; injection hInfEq with _ hInfEq; injection hInfEq with hi2 _
    subst hi0; subst hi2
    have hDel0M : memReadU32 sMid.mem (AccountView.dataPtr src + 72) = 0 :=
      (hSigned (by rw [hSeedsLen1]; decide)).2.1
    have hSrcD : (AccountView.dataPtr src).toNat = src.toNat + 88 := by
      unfold AccountView.dataPtr; rw [u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)]; rfl
    have hSrcD72 : (AccountView.dataPtr src + 72).toNat = (AccountView.dataPtr src).toNat + 72 :=
      u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)
    have hDel0S : s.readU32 (AccountView.dataPtr src + 72) = 0 := by
      rw [← readU32_eq_of_memEqRange (by omega) (fun x hx => hMemAcc x (by unfold inSpan at hx; omega))]
      rw [← memReadU32_eq_readU32]; exact hDel0M
    have hPost := splTransfer_nonNative_post s sMid s' (s.stackSp - 448) tokProg src mint dst pda
      amt (s.stackSp - 104 + 88) 1 propMem hMemAcc hPropDef hMem' hDLen hOp12 hAmt hTokInv
      hSB.1 hSB.2 hDB.1 hDB.2 hAB.1 hAB.2 hInfos hSNat hDisjOrSame
    have hOwnEq : UserSecurity.readPubkey s (AccountView.dataPtr src + UserSecurity.SPL_TOKEN_OWNER_OFF) =
        UserSecurity.readPubkey s (AccountView.keyPtr pda) := by
      rcases hPost.2.2.2.1 with hOw | hDel1
      · exact hOw
      · rw [hDel0S] at hDel1; cases hDel1
    have hSp' : s'.stackSp.toNat = s.stackSp.toNat - 448 := by
      rw [hStack', hMidSp, u64_sub_toNat_noWrap (by have : (448 : UInt64).toNat = 448 := rfl; omega)]; rfl
    refine ⟨hPost.1, hPost.2.1, hPost.2.2.1, hOwnEq, by omega, by omega,
      fun hNe => ⟨(hPost.2.2.2.2.1 hNe).1, (hPost.2.2.2.2.1 hNe).2.1,
        fun a ha hS hD => (hPost.2.2.2.2.1 hNe).2.2 a ha hS hD (Or.inl hDel0S)⟩,
      hPost.2.2.2.2.2⟩

/-- **THEOREM (`safeSplCpiHandler_pdaLaw` — ZERO Axioms, ZERO `sorry`)**:
    `safeSplCpiHandler dexKey vaultPdaKey` PROVABLY satisfies Percolator's
    `UserSecurity.PdaSeedUniqueLaw (toUsPubkey dexKey) (toUsPubkey vaultPdaKey)`! -/
theorem safeSplCpiHandler_pdaLaw (dexKey vaultPdaKey : LeanSVM.Verify.Pubkey) :
    UserSecurity.PdaSeedUniqueLaw (toUsPubkey dexKey) (toUsPubkey vaultPdaKey)
      (safeSplCpiHandler dexKey vaultPdaKey) := by
  intro tokProg src mint dst pda amt dec tag keySeed bump s s' hCpi _ hCall hSrcOwn
  obtain ⟨sMid, _, hMidCpi, _, _, _, hInvoke, _, hDec⟩ :=
    tokenTransferCheckedSigned_decode tokProg src mint dst pda amt dec tag keySeed bump s s' hCall
  obtain ⟨_, _, _, propMem, hPropSafe, _, _, _, _, _⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ hInvoke
  rw [hMidCpi, hCpi] at hPropSafe
  obtain ⟨i0, i1, i2, i3, rest, hInfEq, hSt1, hSt2, _, _, _,
    hSLo, hMLo, hDLo, hALo, _, _, _, _, _, hSHi, hMHi, hDHi, hAHi, _,
    _, _, _, hSigned, _⟩ := safeSplCpiHandler_ok_elim hPropSafe
  obtain ⟨hInfo0, hK0, hK1, hK2, hK3⟩ := decodeCpiInfos_4_keyPtrs _ _ _ _ _ _ _ _ _ _ _ _ hInfEq
  rw [hInfo0] at hSt1 hSt2
  have hBuf552 := u64_ge_of_add104 hSt1 hSt2
  obtain ⟨_, _, hSignLen1, hMemAcc, _, _, _, _, _, _, _, hSeedsPtr, hSeedsLen1,
    hR0, hR1, hR2, hR3, hSA0, _, hKsRead, _, hInfosFn⟩ := hDec (by omega)
  rw [hSignLen1] at hPropSafe hInfEq hSigned
  have ha1 : s.stackSp - 448 + 104 + 56 = s.stackSp - 448 + 160 := by rw [u64_add_assoc]; rfl
  have ha2 : s.stackSp - 448 + 104 + 112 = s.stackSp - 448 + 216 := by rw [u64_add_assoc]; rfl
  have ha3 : s.stackSp - 448 + 104 + 168 = s.stackSp - 448 + 272 := by rw [u64_add_assoc]; rfl
  rw [hR0] at hK0; rw [ha1, hR1] at hK1; rw [ha2, hR2] at hK2; rw [ha3, hR3] at hK3
  rw [hK0] at hSLo hSHi; rw [hK1] at hMLo hMHi; rw [hK2] at hDLo hDHi; rw [hK3] at hALo hAHi
  have hSB := accView_bounds_of_keyPtr' src 245 hSLo hSHi
  have hMB := accView_bounds_of_keyPtr' mint 80 hMLo hMHi
  have hDB := accView_bounds_of_keyPtr' dst 245 hDLo hDHi
  have hAB := accView_bounds_of_keyPtr' pda 80 hALo hAHi
  have hInfos := hInfosFn hSB.1 (by omega) hMB.1 (by omega) hDB.1 (by omega) hAB.1 (by omega)
  rw [hInfos] at hInfEq
  injection hInfEq with hi0 _; subst hi0
  have hSrcD : (AccountView.dataPtr src).toNat = src.toNat + 88 := by
    unfold AccountView.dataPtr; rw [u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)]; rfl
  have hSrcD32 : (AccountView.dataPtr src + 32).toNat = (AccountView.dataPtr src).toNat + 32 :=
    u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)
  have hOwnB : memReadBytes sMid.mem (AccountView.dataPtr src + 32) 32 = pubkeyToBytes vaultPdaKey := by
    rw [memReadBytes_32_eq_pubkeyToBytes sMid (AccountView.dataPtr src + 32)]
    congr 1
    rw [readPubkey_eq_of_memEqRange (by omega) (fun x hx => hMemAcc x (by unfold inSpan at hx; omega))]
    exact toUsPubkey_inj hSrcOwn
  have hPda := (hSigned (by rw [hSeedsLen1]; decide)).2.2 hOwnB
  dsimp only at hPda
  rw [hSeedsPtr, hSA0, hKsRead] at hPda
  rcases hPda with ⟨_, hKsLo, hKsNW, hKsBytes⟩
  rw [memReadBytes_32_eq_pubkeyToBytes sMid keySeed] at hKsBytes
  have hEqPk : LeanSVM.Verify.readPubkey s keySeed = dexKey := by
    apply pubkeyToBytes_injective
    rw [← readPubkey_eq_of_memEqRange hKsNW (fun x hx => hMemAcc x (by unfold inSpan at hx; omega))]
    exact hKsBytes
  rw [usReadPubkey_eq, hEqPk]

/-! ### 2. `defaultCpiHandler → safeSplCpiHandler` Swap Lemmas -/

/-- **THEOREM (`tokenTransferChecked_swap_to_safe`)**:
    Swapping `defaultCpiHandler → safeSplCpiHandler dexKey vaultPdaKey` on a valid non-native
    unsigned `tokenTransferChecked` preserves `.ok ()` and produces identical post-memory! -/
theorem tokenTransferChecked_swap_to_safe
    (dexKey vaultPdaKey : LeanSVM.Verify.Pubkey)
    (tokProg src mint dst auth : AccountView) (amt : UInt64) (dec : UInt8) (s s' : SvmState)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokHi : tokProg.toNat + 88 ≤ 2 ^ 64)
    (hSrcLo : ACC_MEM_LO.toNat ≤ src.toNat) (hSrcHi : src.toNat + 253 ≤ 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintHi : mint.toNat + 88 ≤ 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dst.toNat) (hDstHi : dst.toNat + 253 ≤ 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ auth.toNat) (hAuthHi : auth.toNat + 88 ≤ 2 ^ 64)
    (hTokProg : LeanSVM.Verify.readPubkey s (AccountView.keyPtr tokProg) = LeanSVM.Verify.splTokenProgId)
    (hSNat : s.readU32 (AccountView.dataPtr src + 109) = 0)
    (hDNat : s.readU32 (AccountView.dataPtr dst + 109) = 0)
    (hNonAlias : src ≠ dst →
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr src) ≠ LeanSVM.Verify.readPubkey s (AccountView.keyPtr dst) ∧
      ((AccountView.dataPtr src).toNat + 129 ≤ (AccountView.dataPtr dst).toNat + 64 ∨
       (AccountView.dataPtr dst).toNat + 72 ≤ (AccountView.dataPtr src).toNat + 64))
    (hCall : CPI.tokenTransferChecked tokProg src mint dst auth amt dec s = .ok () s') :
    CPI.tokenTransferChecked tokProg src mint dst auth amt dec
      { s with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey } =
      .ok () { s' with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey } := by
  obtain ⟨sMid, _, hMidCpi, _, _, _, _, hSwap, hDec⟩ :=
    tokenTransferChecked_decode tokProg src mint dst auth amt dec s s' hCall
  have hSub : (s.stackSp - 376).toNat = s.stackSp.toNat - 376 :=
    u64_sub_toNat_noWrap (by have : (376 : UInt64).toNat = 376 := rfl; omega)
  have hSM : STACK_MEM_HI.toNat + 552 ≤ ACC_MEM_LO.toNat := by decide
  have hAccLt64 : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  have h104 : (s.stackSp - 376 + 104).toNat = (s.stackSp - 376).toNat + 104 :=
    u64_add_toNat_noWrap (by have : (104 : UInt64).toNat = 104 := rfl; omega)
  obtain ⟨_, hMemAcc, hProgKey, _, _, _, hDLen, hOp12, _, _, hSeeds0, _, _, _, _, hInfosFn⟩ :=
    hDec (by omega)
  have hInfos := hInfosFn hSrcLo (by omega) hMintLo hMintHi hDstLo (by omega) hAuthLo hAuthHi
  apply hSwap (safeSplCpiHandler dexKey vaultPdaKey)
  clear hSwap hDec hInfosFn
  rw [hMidCpi, hCpi]
  have hSt1 : 104 ≤ (s.stackSp - 376 + 104).toNat := by rw [h104]; omega
  have hSt2 : (s.stackSp - 376 + 104).toNat + 448 ≤ ACC_MEM_LO.toNat := by rw [h104]; omega
  clear hSM hSpLo hSpHi hSub h104 hAccLt64
  have hKTok := acc_keyPtr_toNat tokProg (by omega)
  have hKSrc := acc_keyPtr_toNat src (by omega)
  have hKMint := acc_keyPtr_toNat mint (by omega)
  have hKDst := acc_keyPtr_toNat dst (by omega)
  have hKAuth := acc_keyPtr_toNat auth (by omega)
  have hDSrc := acc_dataPtr_toNat src (by omega)
  have hDDst := acc_dataPtr_toNat dst (by omega)
  have hTokInv : isSplTokenV1Inv sMid.mem (decodeCpiInvocation sMid.mem (s.stackSp - 376) (s.stackSp - 376 + 104) 4 0 0
      sMid.callerProgramId sMid.txDataAllocated) := by
    apply isSplTokenV1Inv_of_readPubkey sMid _
    rw [hProgKey, readPubkey_eq_of_memEqRange (by rw [hKTok]; omega)
      (fun x hx => hMemAcc x (Nat.le_trans hTokLo (Nat.le_trans (Nat.le_add_right _ 8) (hKTok ▸ hx.1))))]
    exact hTokProg
  have hMidU32 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 4 ≤ 2 ^ 64 → memReadU32 sMid.mem p = s.readU32 p :=
    fun p hlo hhi => by rw [memReadU32_eq_readU32]; exact readU32_eq_of_memEqRange hhi (fun x hx => hMemAcc x (Nat.le_trans hlo hx.1))
  have hSrc109 : (AccountView.dataPtr src + 109).toNat = src.toNat + 197 := by
    rw [u64_add_toNat_noWrap (by rw [hDSrc]; have : (109 : UInt64).toNat = 109 := rfl; omega), hDSrc]; rfl
  have hDst109 : (AccountView.dataPtr dst + 109).toNat = dst.toNat + 197 := by
    rw [u64_add_toNat_noWrap (by rw [hDDst]; have : (109 : UInt64).toNat = 109 := rfl; omega), hDDst]; rfl
  apply safeSplCpiHandler_eq_default hInfos hSt1 hSt2 hTokInv (by rw [hDLen]; decide) hOp12
    (by dsimp only; rw [hKSrc]; exact Nat.add_le_add_right hSrcLo 8)
    (by dsimp only; rw [hKMint]; exact Nat.add_le_add_right hMintLo 8)
    (by dsimp only; rw [hKDst]; exact Nat.add_le_add_right hDstLo 8)
    (by dsimp only; rw [hKAuth]; exact Nat.add_le_add_right hAuthLo 8)
    (by rw [hProgKey, hKTok]; exact Nat.add_le_add_right hTokLo 8)
    (by dsimp only; unfold AccountView.ownerPtr AccountView.keyPtr; rw [u64_add_assoc]; rfl)
    (by dsimp only; unfold AccountView.dataPtr AccountView.keyPtr; rw [u64_add_assoc]; rfl)
    (by dsimp only; unfold AccountView.ownerPtr AccountView.keyPtr; rw [u64_add_assoc]; rfl)
    (by dsimp only; unfold AccountView.dataPtr AccountView.keyPtr; rw [u64_add_assoc]; rfl)
    (by dsimp only; rw [hKSrc]; omega) (by dsimp only; rw [hKMint]; omega)
    (by dsimp only; rw [hKDst]; omega) (by dsimp only; rw [hKAuth]; omega)
    (by rw [hProgKey, hKTok]; omega)
    (by dsimp only; rw [hMidU32 _ (Nat.le_trans hSrcLo (hSrc109 ▸ Nat.le_add_right _ 197)) (by rw [hSrc109]; omega)]; exact hSNat)
    (by dsimp only; rw [hMidU32 _ (Nat.le_trans hDstLo (hDst109 ▸ Nat.le_add_right _ 197)) (by rw [hDst109]; omega)]; exact hDNat)
    (by dsimp only; by_cases heq : src = dst
        · left; rw [heq]
        · right; rcases hNonAlias heq with ⟨hkNe, hSep⟩
          refine ⟨?_, hSep⟩
          cases hEqB : memEq32 sMid.mem (AccountView.keyPtr src) (AccountView.keyPtr dst)
          · rfl
          · exfalso; apply hkNe
            have h1 := (memEq32_iff_readPubkey_eq sMid _ _).mp hEqB
            rw [readPubkey_eq_of_memEqRange (by rw [hKSrc]; omega) (fun x hx => hMemAcc x (Nat.le_trans hSrcLo (Nat.le_trans (Nat.le_add_right _ 8) (hKSrc ▸ hx.1)))),
                readPubkey_eq_of_memEqRange (by rw [hKDst]; omega) (fun x hx => hMemAcc x (Nat.le_trans hDstLo (Nat.le_trans (Nat.le_add_right _ 8) (hKDst ▸ hx.1))))] at h1
            exact h1)
    (Or.inl hSeeds0)

/-- **THEOREM (`tokenTransferCheckedSigned_swap_to_safe`)**:
    Swapping `defaultCpiHandler → safeSplCpiHandler dexKey vaultPdaKey` on a valid non-native
    PDA-signed `tokenTransferCheckedSigned` (`delOpt = 0`, `src.owner = vaultPdaKey → keySeed = dexKey`)
    preserves `.ok ()` and produces identical post-memory! -/
theorem tokenTransferCheckedSigned_swap_to_safe
    (dexKey vaultPdaKey : LeanSVM.Verify.Pubkey)
    (tokProg src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8)
    (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) (s s' : SvmState)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokHi : tokProg.toNat + 88 ≤ 2 ^ 64)
    (hSrcLo : ACC_MEM_LO.toNat ≤ src.toNat) (hSrcHi : src.toNat + 253 ≤ 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintHi : mint.toNat + 88 ≤ 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dst.toNat) (hDstHi : dst.toNat + 253 ≤ 2 ^ 64)
    (hPdaLo : ACC_MEM_LO.toNat ≤ pda.toNat) (hPdaHi : pda.toNat + 88 ≤ 2 ^ 64)
    (hKsLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hKsHi : keySeedPtr.toNat + 32 ≤ 2 ^ 64)
    (hTokProg : LeanSVM.Verify.readPubkey s (AccountView.keyPtr tokProg) = LeanSVM.Verify.splTokenProgId)
    (hSNat : s.readU32 (AccountView.dataPtr src + 109) = 0)
    (hDNat : s.readU32 (AccountView.dataPtr dst + 109) = 0)
    (hDel0 : s.readU32 (AccountView.dataPtr src + 72) = 0)
    (hSeedBind : LeanSVM.Verify.readPubkey s (AccountView.dataPtr src + 32) = vaultPdaKey →
      LeanSVM.Verify.readPubkey s keySeedPtr = dexKey)
    (hNonAlias : src ≠ dst →
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr src) ≠ LeanSVM.Verify.readPubkey s (AccountView.keyPtr dst) ∧
      ((AccountView.dataPtr src).toNat + 129 ≤ (AccountView.dataPtr dst).toNat + 64 ∨
       (AccountView.dataPtr dst).toNat + 72 ≤ (AccountView.dataPtr src).toNat + 64))
    (hCall : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s = .ok () s') :
    CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump
      { s with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey } =
      .ok () { s' with cpiHandler := safeSplCpiHandler dexKey vaultPdaKey } := by
  obtain ⟨sMid, _, hMidCpi, _, _, _, _, hSwap, hDec⟩ :=
    tokenTransferCheckedSigned_decode tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s s' hCall
  have hSub : (s.stackSp - 448).toNat = s.stackSp.toNat - 448 :=
    u64_sub_toNat_noWrap (by have : (448 : UInt64).toNat = 448 := rfl; omega)
  have hSM : STACK_MEM_HI.toNat + 552 ≤ ACC_MEM_LO.toNat := by decide
  have hAccLt64 : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  have h104 : (s.stackSp - 448 + 104).toNat = (s.stackSp - 448).toNat + 104 :=
    u64_add_toNat_noWrap (by have : (104 : UInt64).toNat = 104 := rfl; omega)
  obtain ⟨_, _, hSignLen1, hMemAcc, hProgKey, _, _, _, hDLen, hOp12, _, hSeedsPtr, hSeeds1,
    _, _, _, _, hSA0, hSA8, hKsRead, _, hInfosFn⟩ := hDec (by omega)
  have hInfos := hInfosFn hSrcLo (by omega) hMintLo hMintHi hDstLo (by omega) hPdaLo hPdaHi
  apply hSwap (safeSplCpiHandler dexKey vaultPdaKey)
  clear hSwap hDec hInfosFn
  rw [hSignLen1, hMidCpi, hCpi]
  have hSt1 : 104 ≤ (s.stackSp - 448 + 104).toNat := by rw [h104]; omega
  have hSt2 : (s.stackSp - 448 + 104).toNat + 448 ≤ ACC_MEM_LO.toNat := by rw [h104]; omega
  clear hSM hSpLo hSpHi hSub h104 hAccLt64
  have hKTok := acc_keyPtr_toNat tokProg (by omega)
  have hKSrc := acc_keyPtr_toNat src (by omega)
  have hKMint := acc_keyPtr_toNat mint (by omega)
  have hKDst := acc_keyPtr_toNat dst (by omega)
  have hKPda := acc_keyPtr_toNat pda (by omega)
  have hDSrc := acc_dataPtr_toNat src (by omega)
  have hDDst := acc_dataPtr_toNat dst (by omega)
  have hTokInv : isSplTokenV1Inv sMid.mem (decodeCpiInvocation sMid.mem (s.stackSp - 448) (s.stackSp - 448 + 104) 4
      (s.stackSp - 104 + 88) 1 sMid.callerProgramId sMid.txDataAllocated) := by
    apply isSplTokenV1Inv_of_readPubkey sMid _
    rw [hProgKey, readPubkey_eq_of_memEqRange (by rw [hKTok]; omega)
      (fun x hx => hMemAcc x (Nat.le_trans hTokLo (Nat.le_trans (Nat.le_add_right _ 8) (hKTok ▸ hx.1))))]
    exact hTokProg
  have hMidU32 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 4 ≤ 2 ^ 64 → memReadU32 sMid.mem p = s.readU32 p :=
    fun p hlo hhi => by rw [memReadU32_eq_readU32]; exact readU32_eq_of_memEqRange hhi (fun x hx => hMemAcc x (Nat.le_trans hlo hx.1))
  have hSrc32 : (AccountView.dataPtr src + 32).toNat = src.toNat + 120 := by
    rw [u64_add_toNat_noWrap (by rw [hDSrc]; have : (32 : UInt64).toNat = 32 := rfl; omega), hDSrc]; rfl
  have hSrc72 : (AccountView.dataPtr src + 72).toNat = src.toNat + 160 := by
    rw [u64_add_toNat_noWrap (by rw [hDSrc]; have : (72 : UInt64).toNat = 72 := rfl; omega), hDSrc]; rfl
  have hSrc109 : (AccountView.dataPtr src + 109).toNat = src.toNat + 197 := by
    rw [u64_add_toNat_noWrap (by rw [hDSrc]; have : (109 : UInt64).toNat = 109 := rfl; omega), hDSrc]; rfl
  have hDst109 : (AccountView.dataPtr dst + 109).toNat = dst.toNat + 197 := by
    rw [u64_add_toNat_noWrap (by rw [hDDst]; have : (109 : UInt64).toNat = 109 := rfl; omega), hDDst]; rfl
  apply safeSplCpiHandler_eq_default hInfos hSt1 hSt2 hTokInv (by rw [hDLen]; decide) hOp12
    (by dsimp only; rw [hKSrc]; exact Nat.add_le_add_right hSrcLo 8)
    (by dsimp only; rw [hKMint]; exact Nat.add_le_add_right hMintLo 8)
    (by dsimp only; rw [hKDst]; exact Nat.add_le_add_right hDstLo 8)
    (by dsimp only; rw [hKPda]; exact Nat.add_le_add_right hPdaLo 8)
    (by rw [hProgKey, hKTok]; exact Nat.add_le_add_right hTokLo 8)
    (by dsimp only; unfold AccountView.ownerPtr AccountView.keyPtr; rw [u64_add_assoc]; rfl)
    (by dsimp only; unfold AccountView.dataPtr AccountView.keyPtr; rw [u64_add_assoc]; rfl)
    (by dsimp only; unfold AccountView.ownerPtr AccountView.keyPtr; rw [u64_add_assoc]; rfl)
    (by dsimp only; unfold AccountView.dataPtr AccountView.keyPtr; rw [u64_add_assoc]; rfl)
    (by dsimp only; rw [hKSrc]; omega) (by dsimp only; rw [hKMint]; omega)
    (by dsimp only; rw [hKDst]; omega) (by dsimp only; rw [hKPda]; omega)
    (by rw [hProgKey, hKTok]; omega)
    (by dsimp only; rw [hMidU32 _ (Nat.le_trans hSrcLo (hSrc109 ▸ Nat.le_add_right _ 197)) (by rw [hSrc109]; omega)]; exact hSNat)
    (by dsimp only; rw [hMidU32 _ (Nat.le_trans hDstLo (hDst109 ▸ Nat.le_add_right _ 197)) (by rw [hDst109]; omega)]; exact hDNat)
    (by dsimp only; by_cases heq : src = dst
        · left; rw [heq]
        · right; rcases hNonAlias heq with ⟨hkNe, hSep⟩
          refine ⟨?_, hSep⟩
          cases hEqB : memEq32 sMid.mem (AccountView.keyPtr src) (AccountView.keyPtr dst)
          · rfl
          · exfalso; apply hkNe
            have h1 := (memEq32_iff_readPubkey_eq sMid _ _).mp hEqB
            rw [readPubkey_eq_of_memEqRange (by rw [hKSrc]; omega) (fun x hx => hMemAcc x (Nat.le_trans hSrcLo (Nat.le_trans (Nat.le_add_right _ 8) (hKSrc ▸ hx.1)))),
                readPubkey_eq_of_memEqRange (by rw [hKDst]; omega) (fun x hx => hMemAcc x (Nat.le_trans hDstLo (Nat.le_trans (Nat.le_add_right _ 8) (hKDst ▸ hx.1))))] at h1
            exact h1)
    (Or.inr ⟨hSeeds1, by dsimp only; rw [hMidU32 _ (Nat.le_trans hSrcLo (hSrc72 ▸ Nat.le_add_right _ 160)) (by rw [hSrc72]; omega)]; exact hDel0, by
      intro hOwnB
      dsimp only; rw [hSeedsPtr, hSA0, hSA8, hKsRead]
      refine ⟨rfl, hKsLo, hKsHi, ?_⟩
      rw [memReadBytes_32_eq_pubkeyToBytes sMid (AccountView.dataPtr src + 32)] at hOwnB
      have hOwnS : LeanSVM.Verify.readPubkey s (AccountView.dataPtr src + 32) = vaultPdaKey := by
        apply pubkeyToBytes_injective
        rw [← readPubkey_eq_of_memEqRange (by rw [hSrc32]; omega)
          (fun x hx => hMemAcc x (Nat.le_trans hSrcLo (Nat.le_trans (Nat.le_add_right _ 120) (hSrc32 ▸ hx.1))))]
        exact hOwnB
      rw [memReadBytes_32_eq_pubkeyToBytes sMid keySeedPtr,
          readPubkey_eq_of_memEqRange hKsHi (fun x hx => hMemAcc x (Nat.le_trans hKsLo hx.1)),
          hSeedBind hOwnS]⟩)

/-! ### 3. GENERAL `defaultCpiHandler` SPECS (Native wSOL + Non-Native + Bounded PDA Uniqueness) -/

/-- **GENERAL `defaultCpiHandler` SPEC FOR UNSIGNED `tokenTransferChecked`** (Op 2 & fake-DEX Ops 6/8):
    Handles BOTH native wSOL and non-native SPL accounts! -/
theorem defaultCpi_tokenTransferChecked_general_ok
    (tokProg src mint dst auth : AccountView) (amt : UInt64) (dec : UInt8) (s s' : SvmState)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokHi : tokProg.toNat + 88 ≤ 2 ^ 64)
    (hSrcLo : ACC_MEM_LO.toNat ≤ src.toNat) (hSrcHi : src.toNat + 253 ≤ 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintHi : mint.toNat + 88 ≤ 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dst.toNat) (hDstHi : dst.toNat + 253 ≤ 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ auth.toNat) (hAuthHi : auth.toNat + 88 ≤ 2 ^ 64)
    (hTokProg : LeanSVM.Verify.readPubkey s (AccountView.keyPtr tokProg) = LeanSVM.Verify.splTokenProgId)
    (hCall : CPI.tokenTransferChecked tokProg src mint dst auth amt dec s = .ok () s') :
    s'.cpiHandler = defaultCpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧
    s'.stackSp = s.stackSp - 376 ∧
    LeanSVM.Verify.readPubkey s (AccountView.ownerPtr src) = LeanSVM.Verify.splTokenProgId ∧
    LeanSVM.Verify.readPubkey s (AccountView.ownerPtr dst) = LeanSVM.Verify.splTokenProgId ∧
    s.mem (auth + ABI.accIsSignerOffset) ≠ 0 ∧
    (LeanSVM.Verify.readPubkey s (AccountView.dataPtr src + 32) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr auth) ∨
      s.readU32 (AccountView.dataPtr src + 72) = 1) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat src 253 x → ¬ inSpanNat dst 253 x → s'.mem x = s.mem x) ∧
    (s.readU32 (AccountView.dataPtr src + 109) = 0 ↔ s.readU32 (AccountView.dataPtr dst + 109) = 0) ∧
    (s.readU32 (AccountView.dataPtr dst + 109) = 0 →
      (src ≠ dst → LeanSVM.Verify.readPubkey s (AccountView.keyPtr src) ≠ LeanSVM.Verify.readPubkey s (AccountView.keyPtr dst) ∧
        ((AccountView.dataPtr src).toNat + 129 ≤ (AccountView.dataPtr dst).toNat + 64 ∨
         (AccountView.dataPtr dst).toNat + 72 ≤ (AccountView.dataPtr src).toNat + 64)) →
      UserSecurity.splBalance s dst ≤ UserSecurity.splBalance s' dst ∧
      (∀ x : UInt64, inSpanNat dst 253 x → ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
        (src = dst ∨ ¬ inSpanNat src 253 x) → s'.mem x = s.mem x)) := by
  obtain ⟨sMid, hMidSp, hMidCpi, hMidCall, _, _, hInvoke, _, hDec⟩ :=
    tokenTransferChecked_decode tokProg src mint dst auth amt dec s s' hCall
  have hSub : (s.stackSp - 376).toNat = s.stackSp.toNat - 376 :=
    u64_sub_toNat_noWrap (by have : (376 : UInt64).toNat = 376 := rfl; omega)
  have hSM : STACK_MEM_HI.toNat + 552 ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨_, hMemAcc, hProgKey, _, _, _, hDLen, hOp12, hAmt, hSeedsPtr, hSeeds0, _, _, _, _, hInfosFn⟩ :=
    hDec (by omega)
  have hInfos := hInfosFn hSrcLo (by omega) hMintLo hMintHi hDstLo (by omega) hAuthLo hAuthHi
  obtain ⟨_, _, _, propMem, hPropCall, hStack', hCpi', hCall', _, hMem'⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ hInvoke
  rw [hMidCpi, hCpi] at hPropCall
  let inv := decodeCpiInvocation sMid.mem (s.stackSp - 376) (s.stackSp - 376 + 104) 4 0 0
    sMid.callerProgramId sMid.txDataAllocated
  have hKTok := acc_keyPtr_toNat tokProg (by omega)
  have hKSrc := acc_keyPtr_toNat src (by omega)
  have hKDst := acc_keyPtr_toNat dst (by omega)
  have hKAuth := acc_keyPtr_toNat auth (by omega)
  have hOwSrc := acc_ownerPtr_toNat src (by omega)
  have hOwDst := acc_ownerPtr_toNat dst (by omega)
  have hDSrc := acc_dataPtr_toNat src (by omega)
  have hDDst := acc_dataPtr_toNat dst (by omega)
  have hTokInv : isSplTokenV1Inv sMid.mem inv := by
    apply isSplTokenV1Inv_of_readPubkey sMid inv
    rw [hProgKey, readPubkey_eq_of_memEqRange (by rw [hKTok]; omega)
      (fun x hx => hMemAcc x (Nat.le_trans hTokLo (Nat.le_trans (Nat.le_add_right _ 8) (hKTok ▸ hx.1))))]
    exact hTokProg
  have hOk := defaultCpiHandler_splTransferChecked_ok sMid.mem propMem inv _ _ _ _ [] hTokInv
    (by rw [hDLen]; decide) hOp12 hInfos hPropCall
  have hGen := defaultCpiHandler_splTransferChecked_general_frame sMid.mem propMem inv _ _ _ _ [] hTokInv
    (by rw [hDLen]; decide) hOp12 hInfos hPropCall
    (by dsimp only; rw [u64_add_toNat_noWrap (by rw [hDSrc]; have : (64 : UInt64).toNat = 64 := rfl; omega)]; have : (64 : UInt64).toNat = 64 := rfl; omega)
    (by dsimp only; rw [u64_add_toNat_noWrap (by rw [hDDst]; have : (64 : UInt64).toNat = 64 := rfl; omega)]; have : (64 : UInt64).toNat = 64 := rfl; omega)
    (by dsimp only; change (src + 72).toNat + 8 ≤ 2 ^ 64; rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)]; have : (72 : UInt64).toNat = 72 := rfl; omega)
    (by dsimp only; change (dst + 72).toNat + 8 ≤ 2 ^ 64; rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)]; have : (72 : UInt64).toNat = 72 := rfl; omega)
  have hTokEq : LeanSVM.Verify.readPubkey sMid inv.progKeyPtr = LeanSVM.Verify.splTokenProgId := by
    unfold LeanSVM.Verify.readPubkey LeanSVM.Verify.splTokenProgId
    rcases hTokInv with ⟨hw0, hw1, hw2, hw3⟩; simp only [memReadU64_eq_readU64] at hw0 hw1 hw2 hw3; rw [hw0, hw1, hw2, hw3]
  have hAuthSig : s.mem (auth + ABI.accIsSignerOffset) ≠ 0 := by
    have hS3 := hOk.2.2.1
    unfold cpiCalleeIsSigner cpiSignedBySeeds at hS3
    rw [hSeeds0] at hS3
    simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, Bool.or_false] at hS3
    cases hIf : (inv.metasLen == 0 || inv.metasPtr == 0)
    · simp only [hIf, Bool.false_eq_true, ↓reduceIte] at hS3
      cases hM : (decodeCpiMetas sMid.mem inv.metasPtr inv.metasLen.toNat)[3]? with
      | none => simp [hM] at hS3
      | some m =>
        simp only [hM, Bool.and_eq_true, bne_iff_ne] at hS3
        exact hS3.2
    · simp [hIf] at hS3
  refine ⟨by rw [hCpi', hMidCpi, hCpi], by rw [hCall', hMidCall], by rw [hStack', hMidSp], ?_, ?_, hAuthSig, ?_, ?_, ?_, ?_⟩
  · rw [← readPubkey_eq_of_memEqRange (by rw [hOwSrc]; omega)
          (fun x hx => hMemAcc x (Nat.le_trans hSrcLo (Nat.le_trans (Nat.le_add_right _ 40) (hOwSrc ▸ hx.1))))]
    exact ((memEq32_iff_readPubkey_eq sMid _ _).mp hOk.2.2.2.1).trans hTokEq
  · rw [← readPubkey_eq_of_memEqRange (by rw [hOwDst]; omega)
          (fun x hx => hMemAcc x (Nat.le_trans hDstLo (Nat.le_trans (Nat.le_add_right _ 40) (hOwDst ▸ hx.1))))]
    exact ((memEq32_iff_readPubkey_eq sMid _ _).mp hOk.2.2.2.2.2.1).trans hTokEq
  · rcases hGen.2.1 with hOwE | hDel1
    · left
      have h1 := (memEq32_iff_readPubkey_eq sMid _ _).mp hOwE
      have hSrc32 : (AccountView.dataPtr src + 32).toNat = src.toNat + 120 := by
        rw [u64_add_toNat_noWrap (by rw [hDSrc]; have : (32 : UInt64).toNat = 32 := rfl; omega), hDSrc]; rfl
      rw [readPubkey_eq_of_memEqRange (by rw [hSrc32]; omega)
            (fun x hx => hMemAcc x (Nat.le_trans hSrcLo (Nat.le_trans (Nat.le_add_right _ 120) (hSrc32 ▸ hx.1)))),
          readPubkey_eq_of_memEqRange (by rw [hKAuth]; omega)
            (fun x hx => hMemAcc x (Nat.le_trans hAuthLo (Nat.le_trans (Nat.le_add_right _ 8) (hKAuth ▸ hx.1))))] at h1
      exact h1
    · right
      have hSrc72 : (AccountView.dataPtr src + 72).toNat = src.toNat + 160 := by
        rw [u64_add_toNat_noWrap (by rw [hDSrc]; have : (72 : UInt64).toNat = 72 := rfl; omega), hDSrc]; rfl
      rw [← readU32_eq_of_memEqRange (by rw [hSrc72]; omega)
            (fun x hx => hMemAcc x (Nat.le_trans hSrcLo (Nat.le_trans (Nat.le_add_right _ 160) (hSrc72 ▸ hx.1)))),
          ← memReadU32_eq_readU32]
      exact hDel1
  · intro x hxLo hxS hxD
    rw [hMem' x]
    have hSrc64 : (AccountView.dataPtr src + 64).toNat = src.toNat + 152 := by
      rw [u64_add_toNat_noWrap (by rw [hDSrc]; have : (64 : UInt64).toNat = 64 := rfl; omega), hDSrc]; rfl
    have hDst64 : (AccountView.dataPtr dst + 64).toNat = dst.toNat + 152 := by
      rw [u64_add_toNat_noWrap (by rw [hDDst]; have : (64 : UInt64).toNat = 64 := rfl; omega), hDDst]; rfl
    have hSrcL : (src + ABI.accLamportsOffset).toNat = src.toNat + 72 := by
      change (src + 72).toNat = src.toNat + 72; rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)]; rfl
    have hDstL : (dst + ABI.accLamportsOffset).toNat = dst.toNat + 72 := by
      change (dst + 72).toNat = dst.toNat + 72; rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)]; rfl
    have hProp : propMem x = sMid.mem x := hGen.2.2 x
      (fun hin => hxS ⟨by dsimp only at hin; unfold inSpan at hin; rw [hSrc64] at hin; omega,
        by dsimp only at hin; unfold inSpan at hin; rw [hSrc64] at hin; have : (65 : UInt64).toNat = 65 := rfl; omega⟩)
      (fun hin => hxD ⟨by dsimp only at hin; unfold inSpan at hin; rw [hDst64] at hin; omega,
        by dsimp only at hin; unfold inSpan at hin; rw [hDst64] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)
      (fun hin => hxS ⟨by dsimp only at hin; unfold inSpan at hin; rw [hSrcL] at hin; omega,
        by dsimp only at hin; unfold inSpan at hin; rw [hSrcL] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)
      (fun hin => hxD ⟨by dsimp only at hin; unfold inSpan at hin; rw [hDstL] at hin; omega,
        by dsimp only at hin; unfold inSpan at hin; rw [hDstL] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)
    rw [hProp]; split <;> exact hMemAcc x hxLo
  · have hSrc109 : (AccountView.dataPtr src + 109).toNat = src.toNat + 197 := by
      rw [u64_add_toNat_noWrap (by rw [hDSrc]; have : (109 : UInt64).toNat = 109 := rfl; omega), hDSrc]; rfl
    have hDst109 : (AccountView.dataPtr dst + 109).toNat = dst.toNat + 197 := by
      rw [u64_add_toNat_noWrap (by rw [hDDst]; have : (109 : UInt64).toNat = 109 := rfl; omega), hDDst]; rfl
    have hEqNat := hGen.1
    rw [memReadU32_eq_readU32, readU32_eq_of_memEqRange (by rw [hSrc109]; omega)
          (fun x hx => hMemAcc x (Nat.le_trans hSrcLo (Nat.le_trans (Nat.le_add_right _ 197) (hSrc109 ▸ hx.1)))),
        memReadU32_eq_readU32, readU32_eq_of_memEqRange (by rw [hDst109]; omega)
          (fun x hx => hMemAcc x (Nat.le_trans hDstLo (Nat.le_trans (Nat.le_add_right _ 197) (hDst109 ▸ hx.1))))] at hEqNat
    constructor <;> intro h0
    · rw [h0] at hEqNat; simp only [bne_self_eq_false] at hEqNat; exact bne_eq_false_iff_eq.mp hEqNat.symm
    · rw [h0] at hEqNat; simp only [bne_self_eq_false, bne_eq_false_iff_eq] at hEqNat; exact hEqNat
  · intro hDNat hNonAlias
    have hDst109 : (AccountView.dataPtr dst + 109).toNat = dst.toNat + 197 := by
      rw [u64_add_toNat_noWrap (by rw [hDDst]; have : (109 : UInt64).toNat = 109 := rfl; omega), hDDst]; rfl
    have hDNatM : memReadU32 sMid.mem (AccountView.dataPtr dst + 109) = 0 := by
      rw [memReadU32_eq_readU32, readU32_eq_of_memEqRange (by rw [hDst109]; omega)
        (fun x hx => hMemAcc x (Nat.le_trans hDstLo (Nat.le_trans (Nat.le_add_right _ 197) (hDst109 ▸ hx.1))))]
      exact hDNat
    have hSNatM : memReadU32 sMid.mem (AccountView.dataPtr src + 109) = 0 := by
      have hEqNat := hGen.1; rw [hDNatM] at hEqNat
      simp only [bne_self_eq_false, bne_eq_false_iff_eq] at hEqNat; exact hEqNat
    have hPost := splTransfer_nonNative_post s sMid s' (s.stackSp - 376) tokProg src mint dst auth
      amt 0 0 propMem hMemAcc hPropCall hMem' hDLen hOp12 hAmt hTokInv
      hSrcLo hSrcHi hDstLo hDstHi hAuthLo hAuthHi hInfos hSNatM
      (by by_cases heq : src = dst
          · left; rw [heq]
          · right; rcases hNonAlias heq with ⟨hkNe, hSep⟩
            refine ⟨?_, hSep⟩
            cases hEqB : memEq32 sMid.mem (AccountView.keyPtr src) (AccountView.keyPtr dst)
            · rfl
            · exfalso; apply hkNe
              have h1 := (memEq32_iff_readPubkey_eq sMid _ _).mp hEqB
              rw [readPubkey_eq_of_memEqRange (by rw [hKSrc]; omega) (fun x hx => hMemAcc x (Nat.le_trans hSrcLo (Nat.le_trans (Nat.le_add_right _ 8) (hKSrc ▸ hx.1)))),
                  readPubkey_eq_of_memEqRange (by rw [hKDst]; omega) (fun x hx => hMemAcc x (Nat.le_trans hDstLo (Nat.le_trans (Nat.le_add_right _ 8) (hKDst ▸ hx.1))))] at h1
              exact h1)
    by_cases heq : src = dst
    · have hS := hPost.2.2.2.2.2 heq; subst heq
      exact ⟨by rw [hS.1]; exact Nat.le_refl _, fun x hx _ _ => hS.2 x (Nat.le_trans hSrcLo hx.1)⟩
    · have hD' := hPost.2.2.2.2.1 heq
      have hSrc64 : (AccountView.dataPtr src + 64).toNat = src.toNat + 152 := by
        rw [u64_add_toNat_noWrap (by rw [hDSrc]; have : (64 : UInt64).toNat = 64 := rfl; omega), hDSrc]; rfl
      have hSrc72 : (AccountView.dataPtr src + 72).toNat = src.toNat + 160 := by
        rw [u64_add_toNat_noWrap (by rw [hDSrc]; have : (72 : UInt64).toNat = 72 := rfl; omega), hDSrc]; rfl
      refine ⟨by rw [hD'.2.1]; omega, fun x hxD hxAmt hNotSrc => ?_⟩
      rcases hNotSrc with hEq | hOutSrc
      · exact absurd hEq heq
      · exact hD'.2.2 x (Nat.le_trans hDstLo hxD.1)
          (fun hin => hOutSrc ⟨by unfold UserSecurity.inSpan at hin; change (AccountView.dataPtr src + 64).toNat ≤ _ ∧ _ at hin; rw [hSrc64] at hin; omega,
            by unfold UserSecurity.inSpan at hin; change _ ∧ x.toNat < (AccountView.dataPtr src + 64).toNat + _ at hin; rw [hSrc64] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)
          hxAmt
          (Or.inr (fun hin => hOutSrc ⟨by unfold UserSecurity.inSpan at hin; rw [hSrc72] at hin; omega,
            by unfold UserSecurity.inSpan at hin; rw [hSrc72] at hin; have : (57 : UInt64).toNat = 57 := rfl; omega⟩))

/-- Fine-grained frame + post-state `ownerPtr = splTokenProgId` for unsigned `CPI.tokenTransferChecked`
    under `defaultCpiHandler`. -/
theorem defaultCpi_tokenTransferChecked_post_owners
    (tokProg src mint dst auth : AccountView) (amt : UInt64) (dec : UInt8) (s s' : SvmState)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokHi : tokProg.toNat + 88 ≤ 2 ^ 64)
    (hSrcLo : ACC_MEM_LO.toNat ≤ src.toNat) (hSrcHi : src.toNat + 253 ≤ 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintHi : mint.toNat + 88 ≤ 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dst.toNat) (hDstHi : dst.toNat + 253 ≤ 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ auth.toNat) (hAuthHi : auth.toNat + 88 ≤ 2 ^ 64)
    (hTokProg : LeanSVM.Verify.readPubkey s (AccountView.keyPtr tokProg) = LeanSVM.Verify.splTokenProgId)
    (hDisj : src ≠ dst →
      src.toNat + 88 + (s.readU64 (src + ABI.accDataLenOffset)).toNat ≤ dst.toNat ∨
      dst.toNat + 88 + (s.readU64 (dst + ABI.accDataLenOffset)).toNat ≤ src.toNat)
    (hCall : CPI.tokenTransferChecked tokProg src mint dst auth amt dec s = .ok () s') :
    LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr src) = LeanSVM.Verify.splTokenProgId ∧
    LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr dst) = LeanSVM.Verify.splTokenProgId ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr src + 64) 65 x →
      ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
      ¬ inSpan (src + 72) 8 x →
      ¬ inSpan (dst + 72) 8 x →
      s'.mem x = s.mem x) := by
  obtain ⟨sMid, _, hMidCpi, _, _, _, hInvoke, _, hDec⟩ :=
    tokenTransferChecked_decode tokProg src mint dst auth amt dec s s' hCall
  have hSub : (s.stackSp - 376).toNat = s.stackSp.toNat - 376 :=
    u64_sub_toNat_noWrap (by have : (376 : UInt64).toNat = 376 := rfl; omega)
  have hSM : STACK_MEM_HI.toNat + 552 ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨_, hMemAcc, hProgKey, _, _, _, hDLen, hOp12, _, _, _, _, _, _, _, hInfosFn⟩ := hDec (by omega)
  have hInfos := hInfosFn hSrcLo (by omega) hMintLo hMintHi hDstLo (by omega) hAuthLo hAuthHi
  obtain ⟨_, _, _, propMem, hPropCall, _, _, _, _, hMem'⟩ := sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ hInvoke
  rw [hMidCpi, hCpi] at hPropCall
  let inv := decodeCpiInvocation sMid.mem (s.stackSp - 376) (s.stackSp - 376 + 104) 4 0 0
    sMid.callerProgramId sMid.txDataAllocated
  have hKTok := acc_keyPtr_toNat tokProg (by omega)
  have hOwSrc := acc_ownerPtr_toNat src (by omega)
  have hOwDst := acc_ownerPtr_toNat dst (by omega)
  have hDSrc := acc_dataPtr_toNat src (by omega)
  have hDDst := acc_dataPtr_toNat dst (by omega)
  have hTokInv : isSplTokenV1Inv sMid.mem inv := by
    apply isSplTokenV1Inv_of_readPubkey sMid inv
    rw [hProgKey, readPubkey_eq_of_memEqRange (by rw [hKTok]; omega)
      (fun x hx => hMemAcc x (Nat.le_trans hTokLo (Nat.le_trans (Nat.le_add_right _ 8) (hKTok ▸ hx.1))))]
    exact hTokProg
  have hOk := defaultCpiHandler_splTransferChecked_ok sMid.mem propMem inv _ _ _ _ [] hTokInv
    (by rw [hDLen]; decide) hOp12 hInfos hPropCall
  have hGen := defaultCpiHandler_splTransferChecked_general_frame sMid.mem propMem inv _ _ _ _ [] hTokInv
    (by rw [hDLen]; decide) hOp12 hInfos hPropCall
    (by dsimp only; rw [u64_add_toNat_noWrap (by rw [hDSrc]; have : (64 : UInt64).toNat = 64 := rfl; omega)]; have : (64 : UInt64).toNat = 64 := rfl; omega)
    (by dsimp only; rw [u64_add_toNat_noWrap (by rw [hDDst]; have : (64 : UInt64).toNat = 64 := rfl; omega)]; have : (64 : UInt64).toNat = 64 := rfl; omega)
    (by dsimp only; change (src + 72).toNat + 8 ≤ 2 ^ 64; rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)]; have : (72 : UInt64).toNat = 72 := rfl; omega)
    (by dsimp only; change (dst + 72).toNat + 8 ≤ 2 ^ 64; rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)]; have : (72 : UInt64).toNat = 72 := rfl; omega)
  have hTokEq : LeanSVM.Verify.readPubkey sMid inv.progKeyPtr = LeanSVM.Verify.splTokenProgId := by
    unfold LeanSVM.Verify.readPubkey LeanSVM.Verify.splTokenProgId
    rcases hTokInv with ⟨hw0, hw1, hw2, hw3⟩; simp only [memReadU64_eq_readU64] at hw0 hw1 hw2 hw3; rw [hw0, hw1, hw2, hw3]
  have hSrcLen : s.readU64 (src + ABI.accDataLenOffset) = 165 := hOk.2.2.2.2.2.2.1
  have hDstLen : s.readU64 (dst + ABI.accDataLenOffset) = 165 := hOk.2.2.2.2.2.2.2.1
  have hHdr : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr src + 64) 65 x →
      ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
      ¬ inSpan (src + 72) 8 x →
      ¬ inSpan (dst + 72) 8 x →
      s'.mem x = s.mem x := fun x hxLo h1 h2 h3 h4 => by
    rw [hMem' x, hGen.2.2 x h1 h2 h3 h4]; split <;> exact hMemAcc x hxLo
  have hSrc64 : (AccountView.dataPtr src + 64).toNat = src.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by rw [hDSrc]; have : (64 : UInt64).toNat = 64 := rfl; omega), hDSrc]; rfl
  have hDst64 : (AccountView.dataPtr dst + 64).toNat = dst.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by rw [hDDst]; have : (64 : UInt64).toNat = 64 := rfl; omega), hDDst]; rfl
  have hSrc72 : (src + 72).toNat = src.toNat + 72 := u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)
  have hDst72 : (dst + 72).toNat = dst.toNat + 72 := u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)
  have hDisj253 : src = dst ∨ src.toNat + 253 ≤ dst.toNat ∨ dst.toNat + 253 ≤ src.toNat := by
    by_cases h : src = dst
    · exact Or.inl h
    · right; have d := hDisj h; rw [hSrcLen, hDstLen] at d; exact d
  have hOwnPreSrc : LeanSVM.Verify.readPubkey s (AccountView.ownerPtr src) = LeanSVM.Verify.splTokenProgId := by
    rw [← readPubkey_eq_of_memEqRange (by rw [hOwSrc]; omega)
          (fun x hx => hMemAcc x (Nat.le_trans hSrcLo (Nat.le_trans (Nat.le_add_right _ 40) (hOwSrc ▸ hx.1))))]
    exact ((memEq32_iff_readPubkey_eq sMid _ _).mp hOk.2.2.2.1).trans hTokEq
  have hOwnPreDst : LeanSVM.Verify.readPubkey s (AccountView.ownerPtr dst) = LeanSVM.Verify.splTokenProgId := by
    rw [← readPubkey_eq_of_memEqRange (by rw [hOwDst]; omega)
          (fun x hx => hMemAcc x (Nat.le_trans hDstLo (Nat.le_trans (Nat.le_add_right _ 40) (hOwDst ▸ hx.1))))]
    exact ((memEq32_iff_readPubkey_eq sMid _ _).mp hOk.2.2.2.2.2.1).trans hTokEq
  refine ⟨?_, ?_, hHdr⟩
  · rw [readPubkey_eq_of_memEqRange (s2 := s) (by rw [hOwSrc, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (show 40 + 32 ≤ 253 by decide) src.toNat) hSrcHi) fun x hx => by
      have hx1 : src.toNat + 40 ≤ x.toNat := hOwSrc ▸ hx.1
      have hx2 : x.toNat < src.toNat + 40 + 32 := by have := hx.2; rw [hOwSrc] at this; exact this
      exact hHdr x (Nat.le_trans hSrcLo (Nat.le_trans (Nat.le_add_right _ 40) hx1))
        (fun h => by have h1 := h.1; rw [hSrc64] at h1; exact absurd h1 (Nat.not_le_of_gt (by omega)))
        (fun h => by have h1 := h.1; have h2 := h.2; rw [hDst64] at h1 h2; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj253 with rfl | d | d <;> omega)
        (fun h => by have h1 := h.1; rw [hSrc72] at h1; exact absurd h1 (Nat.not_le_of_gt (by omega)))
        (fun h => by have h1 := h.1; have h2 := h.2; rw [hDst72] at h1 h2; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj253 with rfl | d | d <;> omega)]
    exact hOwnPreSrc
  · rw [readPubkey_eq_of_memEqRange (s2 := s) (by rw [hOwDst, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (show 40 + 32 ≤ 253 by decide) dst.toNat) hDstHi) fun x hx => by
      have hx1 : dst.toNat + 40 ≤ x.toNat := hOwDst ▸ hx.1
      have hx2 : x.toNat < dst.toNat + 40 + 32 := by have := hx.2; rw [hOwDst] at this; exact this
      exact hHdr x (Nat.le_trans hDstLo (Nat.le_trans (Nat.le_add_right _ 40) hx1))
        (fun h => by have h1 := h.1; have h2 := h.2; rw [hSrc64] at h1 h2; have : (65 : UInt64).toNat = 65 := rfl; rcases hDisj253 with rfl | d | d <;> omega)
        (fun h => by have h1 := h.1; rw [hDst64] at h1; exact absurd h1 (Nat.not_le_of_gt (by omega)))
        (fun h => by have h1 := h.1; have h2 := h.2; rw [hSrc72] at h1 h2; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj253 with rfl | d | d <;> omega)
        (fun h => by have h1 := h.1; rw [hDst72] at h1; exact absurd h1 (Nat.not_le_of_gt (by omega)))]
    exact hOwnPreDst

/-- Fine-grained frame + post-state `ownerPtr = splTokenProgId` for PDA-signed `CPI.tokenTransferCheckedSigned`
    under `defaultCpiHandler`. -/
theorem defaultCpi_tokenTransferCheckedSigned_post_owners
    (tokProg src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8)
    (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) (s s' : SvmState)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokHi : tokProg.toNat + 88 ≤ 2 ^ 64)
    (hSrcLo : ACC_MEM_LO.toNat ≤ src.toNat) (hSrcHi : src.toNat + 253 ≤ 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintHi : mint.toNat + 88 ≤ 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dst.toNat) (hDstHi : dst.toNat + 253 ≤ 2 ^ 64)
    (hPdaLo : ACC_MEM_LO.toNat ≤ pda.toNat) (hPdaHi : pda.toNat + 88 ≤ 2 ^ 64)
    (hTokProg : LeanSVM.Verify.readPubkey s (AccountView.keyPtr tokProg) = LeanSVM.Verify.splTokenProgId)
    (hDisj : src ≠ dst →
      src.toNat + 88 + (s.readU64 (src + ABI.accDataLenOffset)).toNat ≤ dst.toNat ∨
      dst.toNat + 88 + (s.readU64 (dst + ABI.accDataLenOffset)).toNat ≤ src.toNat)
    (hCall : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s = .ok () s') :
    LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr src) = LeanSVM.Verify.splTokenProgId ∧
    LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr dst) = LeanSVM.Verify.splTokenProgId := by
  obtain ⟨sMid, _, hMidCpi, _, _, _, hInvoke, _, hDec⟩ :=
    tokenTransferCheckedSigned_decode tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s s' hCall
  have hSub : (s.stackSp - 448).toNat = s.stackSp.toNat - 448 :=
    u64_sub_toNat_noWrap (by have : (448 : UInt64).toNat = 448 := rfl; omega)
  have hSM : STACK_MEM_HI.toNat + 552 ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨_, _, hSignLen1, hMemAcc, hProgKey, _, _, _, hDLen, hOp12, _, _, _, _, _, _, _, _, _, _, _, hInfosFn⟩ := hDec (by omega)
  rw [hSignLen1] at hInvoke
  have hInfos := hInfosFn hSrcLo (by omega) hMintLo hMintHi hDstLo (by omega) hPdaLo hPdaHi
  obtain ⟨_, _, _, propMem, hPropCall, _, _, _, _, hMem'⟩ := sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ hInvoke
  rw [hMidCpi, hCpi] at hPropCall
  let inv := decodeCpiInvocation sMid.mem (s.stackSp - 448) (s.stackSp - 448 + 104) 4 (s.stackSp - 104 + 88) 1
    sMid.callerProgramId sMid.txDataAllocated
  have hKTok := acc_keyPtr_toNat tokProg (by omega)
  have hOwSrc := acc_ownerPtr_toNat src (by omega)
  have hOwDst := acc_ownerPtr_toNat dst (by omega)
  have hDSrc := acc_dataPtr_toNat src (by omega)
  have hDDst := acc_dataPtr_toNat dst (by omega)
  have hTokInv : isSplTokenV1Inv sMid.mem inv := by
    apply isSplTokenV1Inv_of_readPubkey sMid inv
    rw [hProgKey, readPubkey_eq_of_memEqRange (by rw [hKTok]; omega)
      (fun x hx => hMemAcc x (Nat.le_trans hTokLo (Nat.le_trans (Nat.le_add_right _ 8) (hKTok ▸ hx.1))))]
    exact hTokProg
  have hOk := defaultCpiHandler_splTransferChecked_ok sMid.mem propMem inv _ _ _ _ [] hTokInv
    (by rw [hDLen]; decide) hOp12 hInfos hPropCall
  have hGen := defaultCpiHandler_splTransferChecked_general_frame sMid.mem propMem inv _ _ _ _ [] hTokInv
    (by rw [hDLen]; decide) hOp12 hInfos hPropCall
    (by dsimp only; rw [u64_add_toNat_noWrap (by rw [hDSrc]; have : (64 : UInt64).toNat = 64 := rfl; omega)]; have : (64 : UInt64).toNat = 64 := rfl; omega)
    (by dsimp only; rw [u64_add_toNat_noWrap (by rw [hDDst]; have : (64 : UInt64).toNat = 64 := rfl; omega)]; have : (64 : UInt64).toNat = 64 := rfl; omega)
    (by dsimp only; change (src + 72).toNat + 8 ≤ 2 ^ 64; rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)]; have : (72 : UInt64).toNat = 72 := rfl; omega)
    (by dsimp only; change (dst + 72).toNat + 8 ≤ 2 ^ 64; rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)]; have : (72 : UInt64).toNat = 72 := rfl; omega)
  have hTokEq : LeanSVM.Verify.readPubkey sMid inv.progKeyPtr = LeanSVM.Verify.splTokenProgId := by
    unfold LeanSVM.Verify.readPubkey LeanSVM.Verify.splTokenProgId
    rcases hTokInv with ⟨hw0, hw1, hw2, hw3⟩; simp only [memReadU64_eq_readU64] at hw0 hw1 hw2 hw3; rw [hw0, hw1, hw2, hw3]
  have hSrcLen : s.readU64 (src + ABI.accDataLenOffset) = 165 := hOk.2.2.2.2.2.2.1
  have hDstLen : s.readU64 (dst + ABI.accDataLenOffset) = 165 := hOk.2.2.2.2.2.2.2.1
  have hHdr : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr src + 64) 65 x →
      ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
      ¬ inSpan (src + 72) 8 x →
      ¬ inSpan (dst + 72) 8 x →
      s'.mem x = s.mem x := fun x hxLo h1 h2 h3 h4 => by
    rw [hMem' x, hGen.2.2 x h1 h2 h3 h4]; split <;> exact hMemAcc x hxLo
  have hSrc64 : (AccountView.dataPtr src + 64).toNat = src.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by rw [hDSrc]; have : (64 : UInt64).toNat = 64 := rfl; omega), hDSrc]; rfl
  have hDst64 : (AccountView.dataPtr dst + 64).toNat = dst.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by rw [hDDst]; have : (64 : UInt64).toNat = 64 := rfl; omega), hDDst]; rfl
  have hSrc72 : (src + 72).toNat = src.toNat + 72 := u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)
  have hDst72 : (dst + 72).toNat = dst.toNat + 72 := u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)
  have hDisj253 : src = dst ∨ src.toNat + 253 ≤ dst.toNat ∨ dst.toNat + 253 ≤ src.toNat := by
    by_cases h : src = dst
    · exact Or.inl h
    · right; have d := hDisj h; rw [hSrcLen, hDstLen] at d; exact d
  have hOwnPreSrc : LeanSVM.Verify.readPubkey s (AccountView.ownerPtr src) = LeanSVM.Verify.splTokenProgId := by
    rw [← readPubkey_eq_of_memEqRange (by rw [hOwSrc]; omega)
          (fun x hx => hMemAcc x (Nat.le_trans hSrcLo (Nat.le_trans (Nat.le_add_right _ 40) (hOwSrc ▸ hx.1))))]
    exact ((memEq32_iff_readPubkey_eq sMid _ _).mp hOk.2.2.2.1).trans hTokEq
  have hOwnPreDst : LeanSVM.Verify.readPubkey s (AccountView.ownerPtr dst) = LeanSVM.Verify.splTokenProgId := by
    rw [← readPubkey_eq_of_memEqRange (by rw [hOwDst]; omega)
          (fun x hx => hMemAcc x (Nat.le_trans hDstLo (Nat.le_trans (Nat.le_add_right _ 40) (hOwDst ▸ hx.1))))]
    exact ((memEq32_iff_readPubkey_eq sMid _ _).mp hOk.2.2.2.2.2.1).trans hTokEq
  refine ⟨?_, ?_⟩
  · rw [readPubkey_eq_of_memEqRange (s2 := s) (by rw [hOwSrc, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (show 40 + 32 ≤ 253 by decide) src.toNat) hSrcHi) fun x hx => by
      have hx1 : src.toNat + 40 ≤ x.toNat := hOwSrc ▸ hx.1
      have hx2 : x.toNat < src.toNat + 40 + 32 := by have := hx.2; rw [hOwSrc] at this; exact this
      exact hHdr x (Nat.le_trans hSrcLo (Nat.le_trans (Nat.le_add_right _ 40) hx1))
        (fun h => by have h1 := h.1; rw [hSrc64] at h1; exact absurd h1 (Nat.not_le_of_gt (by omega)))
        (fun h => by have h1 := h.1; have h2 := h.2; rw [hDst64] at h1 h2; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj253 with rfl | d | d <;> omega)
        (fun h => by have h1 := h.1; rw [hSrc72] at h1; exact absurd h1 (Nat.not_le_of_gt (by omega)))
        (fun h => by have h1 := h.1; have h2 := h.2; rw [hDst72] at h1 h2; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj253 with rfl | d | d <;> omega)]
    exact hOwnPreSrc
  · rw [readPubkey_eq_of_memEqRange (s2 := s) (by rw [hOwDst, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (show 40 + 32 ≤ 253 by decide) dst.toNat) hDstHi) fun x hx => by
      have hx1 : dst.toNat + 40 ≤ x.toNat := hOwDst ▸ hx.1
      have hx2 : x.toNat < dst.toNat + 40 + 32 := by have := hx.2; rw [hOwDst] at this; exact this
      exact hHdr x (Nat.le_trans hDstLo (Nat.le_trans (Nat.le_add_right _ 40) hx1))
        (fun h => by have h1 := h.1; have h2 := h.2; rw [hSrc64] at h1 h2; have : (65 : UInt64).toNat = 65 := rfl; rcases hDisj253 with rfl | d | d <;> omega)
        (fun h => by have h1 := h.1; rw [hDst64] at h1; exact absurd h1 (Nat.not_le_of_gt (by omega)))
        (fun h => by have h1 := h.1; have h2 := h.2; rw [hSrc72] at h1 h2; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj253 with rfl | d | d <;> omega)
        (fun h => by have h1 := h.1; rw [hDst72] at h1; exact absurd h1 (Nat.not_le_of_gt (by omega)))]
    exact hOwnPreDst

/-- **GENERAL `defaultCpiHandler` SPEC FOR PDA-SIGNED `tokenTransferCheckedSigned`** (fake-DEX Ops 7/9/12/20/21):
    Handles BOTH native wSOL and non-native SPL accounts, AND derives `readPubkey s keySeedPtr = df.dexKey`
    from `tcb.vaultPdaBoundedUnique` whenever `src.owner = df.vaultPdaKey`, `src.delOpt = 0`, and `pda.isSigner = 0`! -/
theorem defaultCpi_tokenTransferCheckedSigned_general_ok
    (tokProg src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8)
    (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) (s s' : SvmState)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokHi : tokProg.toNat + 88 ≤ 2 ^ 64)
    (hSrcLo : ACC_MEM_LO.toNat ≤ src.toNat) (hSrcHi : src.toNat + 253 ≤ 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintHi : mint.toNat + 88 ≤ 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dst.toNat) (hDstHi : dst.toNat + 253 ≤ 2 ^ 64)
    (hPdaLo : ACC_MEM_LO.toNat ≤ pda.toNat) (hPdaHi : pda.toNat + 88 ≤ 2 ^ 64)
    (hKsLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hKsHi : keySeedPtr.toNat + 32 ≤ 2 ^ 64)
    (hTokProg : LeanSVM.Verify.readPubkey s (AccountView.keyPtr tokProg) = LeanSVM.Verify.splTokenProgId)
    (hCall : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s = .ok () s') :
    s'.cpiHandler = defaultCpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧
    s'.stackSp = s.stackSp - 448 ∧
    LeanSVM.Verify.readPubkey s (AccountView.ownerPtr src) = LeanSVM.Verify.splTokenProgId ∧
    LeanSVM.Verify.readPubkey s (AccountView.ownerPtr dst) = LeanSVM.Verify.splTokenProgId ∧
    (∀ (percProgId dexKey vaultPdaKey : LeanSVM.Verify.Pubkey) (vaultBump : UInt8),
      PercolatorTCB percProgId dexKey vaultPdaKey vaultBump →
      s.callerProgramId = pubkeyToBytes percProgId →
      tagU32 = TAG_DEX_VAULT →
      LeanSVM.Verify.readPubkey s (AccountView.dataPtr src + 32) = vaultPdaKey →
      s.readU32 (AccountView.dataPtr src + 72) = 0 →
      s.mem (pda + ABI.accIsSignerOffset) = 0 →
      LeanSVM.Verify.readPubkey s keySeedPtr = dexKey) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat src 253 x → ¬ inSpanNat dst 253 x → s'.mem x = s.mem x) ∧
    (s.readU32 (AccountView.dataPtr src + 109) = 0 ↔ s.readU32 (AccountView.dataPtr dst + 109) = 0) ∧
    (s.readU32 (AccountView.dataPtr dst + 109) = 0 →
      (src ≠ dst → LeanSVM.Verify.readPubkey s (AccountView.keyPtr src) ≠ LeanSVM.Verify.readPubkey s (AccountView.keyPtr dst) ∧
        ((AccountView.dataPtr src).toNat + 129 ≤ (AccountView.dataPtr dst).toNat + 64 ∨
         (AccountView.dataPtr dst).toNat + 72 ≤ (AccountView.dataPtr src).toNat + 64)) →
      UserSecurity.splBalance s dst ≤ UserSecurity.splBalance s' dst ∧
      (∀ x : UInt64, inSpanNat dst 253 x → ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
        (src = dst ∨ ¬ inSpanNat src 253 x) → s'.mem x = s.mem x)) := by
  obtain ⟨sMid, hMidSp, hMidCpi, hMidCall, _, _, hInvoke, _, hDec⟩ :=
    tokenTransferCheckedSigned_decode tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s s' hCall
  have hSub : (s.stackSp - 448).toNat = s.stackSp.toNat - 448 :=
    u64_sub_toNat_noWrap (by have : (448 : UInt64).toNat = 448 := rfl; omega)
  have hSM : STACK_MEM_HI.toNat + 552 ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨_, hSignNe0, hSignLen1, hMemAcc, hProgKey, _, _, _, hDLen, hOp12, hAmt, hSeedsPtr, hSeeds1,
    _, _, _, _, hSA0, hSA8, _, hSeedGroup, hInfosFn⟩ := hDec (by omega)
  rw [hSignLen1] at hInvoke
  have hInfos := hInfosFn hSrcLo (by omega) hMintLo hMintHi hDstLo (by omega) hPdaLo hPdaHi
  obtain ⟨_, _, _, propMem, hPropCall, hStack', hCpi', hCall', _, hMem'⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ hInvoke
  rw [hMidCpi, hCpi] at hPropCall
  let inv := decodeCpiInvocation sMid.mem (s.stackSp - 448) (s.stackSp - 448 + 104) 4 (s.stackSp - 104 + 88) 1
    sMid.callerProgramId sMid.txDataAllocated
  have hKTok := acc_keyPtr_toNat tokProg (by omega)
  have hKSrc := acc_keyPtr_toNat src (by omega)
  have hKDst := acc_keyPtr_toNat dst (by omega)
  have hKPda := acc_keyPtr_toNat pda (by omega)
  have hOwSrc := acc_ownerPtr_toNat src (by omega)
  have hOwDst := acc_ownerPtr_toNat dst (by omega)
  have hDSrc := acc_dataPtr_toNat src (by omega)
  have hDDst := acc_dataPtr_toNat dst (by omega)
  have hTokInv : isSplTokenV1Inv sMid.mem inv := by
    apply isSplTokenV1Inv_of_readPubkey sMid inv
    rw [hProgKey, readPubkey_eq_of_memEqRange (by rw [hKTok]; omega)
      (fun x hx => hMemAcc x (Nat.le_trans hTokLo (Nat.le_trans (Nat.le_add_right _ 8) (hKTok ▸ hx.1))))]
    exact hTokProg
  have hOk := defaultCpiHandler_splTransferChecked_ok sMid.mem propMem inv _ _ _ _ [] hTokInv
    (by rw [hDLen]; decide) hOp12 hInfos hPropCall
  have hGen := defaultCpiHandler_splTransferChecked_general_frame sMid.mem propMem inv _ _ _ _ [] hTokInv
    (by rw [hDLen]; decide) hOp12 hInfos hPropCall
    (by dsimp only; rw [u64_add_toNat_noWrap (by rw [hDSrc]; have : (64 : UInt64).toNat = 64 := rfl; omega)]; have : (64 : UInt64).toNat = 64 := rfl; omega)
    (by dsimp only; rw [u64_add_toNat_noWrap (by rw [hDDst]; have : (64 : UInt64).toNat = 64 := rfl; omega)]; have : (64 : UInt64).toNat = 64 := rfl; omega)
    (by dsimp only; change (src + 72).toNat + 8 ≤ 2 ^ 64; rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)]; have : (72 : UInt64).toNat = 72 := rfl; omega)
    (by dsimp only; change (dst + 72).toNat + 8 ≤ 2 ^ 64; rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)]; have : (72 : UInt64).toNat = 72 := rfl; omega)
  have hTokEq : LeanSVM.Verify.readPubkey sMid inv.progKeyPtr = LeanSVM.Verify.splTokenProgId := by
    unfold LeanSVM.Verify.readPubkey LeanSVM.Verify.splTokenProgId
    rcases hTokInv with ⟨hw0, hw1, hw2, hw3⟩; simp only [memReadU64_eq_readU64] at hw0 hw1 hw2 hw3; rw [hw0, hw1, hw2, hw3]
  refine ⟨by rw [hCpi', hMidCpi, hCpi], by rw [hCall', hMidCall], by rw [hStack', hMidSp], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← readPubkey_eq_of_memEqRange (by rw [hOwSrc]; omega)
          (fun x hx => hMemAcc x (Nat.le_trans hSrcLo (Nat.le_trans (Nat.le_add_right _ 40) (hOwSrc ▸ hx.1))))]
    exact ((memEq32_iff_readPubkey_eq sMid _ _).mp hOk.2.2.2.1).trans hTokEq
  · rw [← readPubkey_eq_of_memEqRange (by rw [hOwDst]; omega)
          (fun x hx => hMemAcc x (Nat.le_trans hDstLo (Nat.le_trans (Nat.le_add_right _ 40) (hOwDst ▸ hx.1))))]
    exact ((memEq32_iff_readPubkey_eq sMid _ _).mp hOk.2.2.2.2.2.1).trans hTokEq
  · intro percProgId dexKey vaultPdaKey vaultBump tcb hCallProg hTag hSrcOwn hDel0 hPdaNonSig
    have hPdaKeyEq : LeanSVM.Verify.readPubkey s (AccountView.keyPtr pda) = vaultPdaKey := by
      have hSrc32 : (AccountView.dataPtr src + 32).toNat = src.toNat + 120 := by
        rw [u64_add_toNat_noWrap (by rw [hDSrc]; have : (32 : UInt64).toNat = 32 := rfl; omega), hDSrc]; rfl
      have hSrc72 : (AccountView.dataPtr src + 72).toNat = src.toNat + 160 := by
        rw [u64_add_toNat_noWrap (by rw [hDSrc]; have : (72 : UInt64).toNat = 72 := rfl; omega), hDSrc]; rfl
      rcases hGen.2.1 with hOwE | hDel1
      · have h1 := (memEq32_iff_readPubkey_eq sMid _ _).mp hOwE
        rw [readPubkey_eq_of_memEqRange (by rw [hSrc32]; omega)
              (fun x hx => hMemAcc x (Nat.le_trans hSrcLo (Nat.le_trans (Nat.le_add_right _ 120) (hSrc32 ▸ hx.1)))),
            readPubkey_eq_of_memEqRange (by rw [hKPda]; omega)
              (fun x hx => hMemAcc x (Nat.le_trans hPdaLo (Nat.le_trans (Nat.le_add_right _ 8) (hKPda ▸ hx.1))))] at h1
        exact h1.symm.trans hSrcOwn
      · rw [memReadU32_eq_readU32, readU32_eq_of_memEqRange (by rw [hSrc72]; omega)
              (fun x hx => hMemAcc x (Nat.le_trans hSrcLo (Nat.le_trans (Nat.le_add_right _ 160) (hSrc72 ▸ hx.1)))),
            hDel0] at hDel1
        cases hDel1
    have hSignedBySeeds : cpiSignedBySeeds sMid.mem inv.callerProgramId (AccountView.keyPtr pda) inv.seedsPtr inv.seedsLen = true := by
      have hS3 := hOk.2.2.1
      unfold cpiCalleeIsSigner at hS3
      cases hIf : (inv.metasLen == 0 || inv.metasPtr == 0)
      · simp only [hIf, Bool.false_eq_true, ↓reduceIte, hPdaNonSig, bne_self_eq_false, Bool.false_or] at hS3
        cases hM : (decodeCpiMetas sMid.mem inv.metasPtr inv.metasLen.toNat)[3]? with
        | none => simp [hM] at hS3
        | some m => simp only [hM, Bool.and_eq_true] at hS3; exact hS3.2
      · simp [hIf] at hS3
    unfold cpiSignedBySeeds at hSignedBySeeds
    rw [hSeedsPtr, hSeeds1] at hSignedBySeeds
    have hSignF : ((1 : UInt64) == 0 || decide ((1 : UInt64) > MAX_CPI_SIGNERS) || s.stackSp - 104 + 88 == 0) = false := by
      simp [MAX_CPI_SIGNERS, hSignNe0]
    simp only [hSignF, Bool.false_eq_true, ↓reduceIte, show (1 : UInt64).toNat = 1 from rfl] at hSignedBySeeds
    unfold cpiSignedBySeedsLoop at hSignedBySeeds
    rw [hSA0, hSA8] at hSignedBySeeds
    have hCallEq : inv.callerProgramId = pubkeyToBytes percProgId := by
      change sMid.callerProgramId = _; rw [hMidCall, hCallProg]
    have hCallLen : (pubkeyToBytes percProgId).length = 32 := by
      unfold pubkeyToBytes u64ToLeBytes; rfl
    have hSA0Ne : s.stackSp - 104 + 40 ≠ 0 := by
      intro h0; have := congrArg UInt64.toNat h0
      have hSp104 : (s.stackSp - 104).toNat = s.stackSp.toNat - 104 :=
        u64_sub_toNat_noWrap (by have : (104 : UInt64).toNat = 104 := rfl; exact Nat.le_trans (by decide) hSpLo)
      have h40Lt : (s.stackSp - 104).toNat + (40 : UInt64).toNat < 2 ^ 64 := by
        have h1 : STACK_MEM_HI.toNat + 104 < 2 ^ 64 := by decide
        have : (40 : UInt64).toNat = 40 := rfl; omega
      rw [u64_add_toNat_noWrap h40Lt] at this
      have : (40 : UInt64).toNat = 40 := rfl; have : (0 : UInt64).toNat = 0 := rfl; omega
    rw [hCallEq] at hSignedBySeeds
    have hBadF : (decide ((3 : UInt64) > MAX_PDA_SEEDS) || ((3 : UInt64) != 0 && s.stackSp - 104 + 40 == 0) ||
        (pubkeyToBytes percProgId).length != 32) = false := by
      rw [hCallLen]; simp [MAX_PDA_SEEDS, hSA0Ne]
    simp only [hBadF, Bool.false_eq_true, ↓reduceIte, show (3 : UInt64).toNat = 3 from rfl,
      hSeedGroup hKsLo hKsHi, cpiSignedBySeedsLoop, Bool.or_false] at hSignedBySeeds
    have hEqDer := beq_iff_eq.mp hSignedBySeeds
    rw [memReadBytes_32_eq_pubkeyToBytes sMid (AccountView.keyPtr pda),
        readPubkey_eq_of_memEqRange (by rw [hKPda]; omega)
          (fun x hx => hMemAcc x (Nat.le_trans hPdaLo (Nat.le_trans (Nat.le_add_right _ 8) (hKPda ▸ hx.1)))),
        hPdaKeyEq, hTag] at hEqDer
    have hDerEq : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (LeanSVM.Verify.readPubkey s keySeedPtr) bump)
        (pubkeyToBytes percProgId) =
        pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dexKey vaultBump) (pubkeyToBytes percProgId) := by
      rw [tcb.vaultPdaDerived]; exact hEqDer
    exact (tcb.vaultPdaTargetSeedUnique _ _ hDerEq).1
  · intro x hxLo hxS hxD
    rw [hMem' x]
    have hSrc64 : (AccountView.dataPtr src + 64).toNat = src.toNat + 152 := by
      rw [u64_add_toNat_noWrap (by rw [hDSrc]; have : (64 : UInt64).toNat = 64 := rfl; omega), hDSrc]; rfl
    have hDst64 : (AccountView.dataPtr dst + 64).toNat = dst.toNat + 152 := by
      rw [u64_add_toNat_noWrap (by rw [hDDst]; have : (64 : UInt64).toNat = 64 := rfl; omega), hDDst]; rfl
    have hSrcL : (src + ABI.accLamportsOffset).toNat = src.toNat + 72 := by
      change (src + 72).toNat = src.toNat + 72; rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)]; rfl
    have hDstL : (dst + ABI.accLamportsOffset).toNat = dst.toNat + 72 := by
      change (dst + 72).toNat = dst.toNat + 72; rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)]; rfl
    have hProp : propMem x = sMid.mem x := hGen.2.2 x
      (fun hin => hxS ⟨by dsimp only at hin; unfold inSpan at hin; rw [hSrc64] at hin; omega,
        by dsimp only at hin; unfold inSpan at hin; rw [hSrc64] at hin; have : (65 : UInt64).toNat = 65 := rfl; omega⟩)
      (fun hin => hxD ⟨by dsimp only at hin; unfold inSpan at hin; rw [hDst64] at hin; omega,
        by dsimp only at hin; unfold inSpan at hin; rw [hDst64] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)
      (fun hin => hxS ⟨by dsimp only at hin; unfold inSpan at hin; rw [hSrcL] at hin; omega,
        by dsimp only at hin; unfold inSpan at hin; rw [hSrcL] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)
      (fun hin => hxD ⟨by dsimp only at hin; unfold inSpan at hin; rw [hDstL] at hin; omega,
        by dsimp only at hin; unfold inSpan at hin; rw [hDstL] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)
    rw [hProp]; split <;> exact hMemAcc x hxLo
  · have hSrc109 : (AccountView.dataPtr src + 109).toNat = src.toNat + 197 := by
      rw [u64_add_toNat_noWrap (by rw [hDSrc]; have : (109 : UInt64).toNat = 109 := rfl; omega), hDSrc]; rfl
    have hDst109 : (AccountView.dataPtr dst + 109).toNat = dst.toNat + 197 := by
      rw [u64_add_toNat_noWrap (by rw [hDDst]; have : (109 : UInt64).toNat = 109 := rfl; omega), hDDst]; rfl
    have hEqNat := hGen.1
    rw [memReadU32_eq_readU32, readU32_eq_of_memEqRange (by rw [hSrc109]; omega)
          (fun x hx => hMemAcc x (Nat.le_trans hSrcLo (Nat.le_trans (Nat.le_add_right _ 197) (hSrc109 ▸ hx.1)))),
        memReadU32_eq_readU32, readU32_eq_of_memEqRange (by rw [hDst109]; omega)
          (fun x hx => hMemAcc x (Nat.le_trans hDstLo (Nat.le_trans (Nat.le_add_right _ 197) (hDst109 ▸ hx.1))))] at hEqNat
    constructor <;> intro h0
    · rw [h0] at hEqNat; simp only [bne_self_eq_false] at hEqNat; exact bne_eq_false_iff_eq.mp hEqNat.symm
    · rw [h0] at hEqNat; simp only [bne_self_eq_false, bne_eq_false_iff_eq] at hEqNat; exact hEqNat
  · intro hDNat hNonAlias
    have hDst109 : (AccountView.dataPtr dst + 109).toNat = dst.toNat + 197 := by
      rw [u64_add_toNat_noWrap (by rw [hDDst]; have : (109 : UInt64).toNat = 109 := rfl; omega), hDDst]; rfl
    have hDNatM : memReadU32 sMid.mem (AccountView.dataPtr dst + 109) = 0 := by
      rw [memReadU32_eq_readU32, readU32_eq_of_memEqRange (by rw [hDst109]; omega)
        (fun x hx => hMemAcc x (Nat.le_trans hDstLo (Nat.le_trans (Nat.le_add_right _ 197) (hDst109 ▸ hx.1))))]
      exact hDNat
    have hSNatM : memReadU32 sMid.mem (AccountView.dataPtr src + 109) = 0 := by
      have hEqNat := hGen.1; rw [hDNatM] at hEqNat
      simp only [bne_self_eq_false, bne_eq_false_iff_eq] at hEqNat; exact hEqNat
    have hPost := splTransfer_nonNative_post s sMid s' (s.stackSp - 448) tokProg src mint dst pda
      amt (s.stackSp - 104 + 88) 1 propMem hMemAcc hPropCall hMem' hDLen hOp12 hAmt hTokInv
      hSrcLo hSrcHi hDstLo hDstHi hPdaLo hPdaHi hInfos hSNatM
      (by by_cases heq : src = dst
          · left; rw [heq]
          · right; rcases hNonAlias heq with ⟨hkNe, hSep⟩
            refine ⟨?_, hSep⟩
            cases hEqB : memEq32 sMid.mem (AccountView.keyPtr src) (AccountView.keyPtr dst)
            · rfl
            · exfalso; apply hkNe
              have h1 := (memEq32_iff_readPubkey_eq sMid _ _).mp hEqB
              rw [readPubkey_eq_of_memEqRange (by rw [hKSrc]; omega) (fun x hx => hMemAcc x (Nat.le_trans hSrcLo (Nat.le_trans (Nat.le_add_right _ 8) (hKSrc ▸ hx.1)))),
                  readPubkey_eq_of_memEqRange (by rw [hKDst]; omega) (fun x hx => hMemAcc x (Nat.le_trans hDstLo (Nat.le_trans (Nat.le_add_right _ 8) (hKDst ▸ hx.1))))] at h1
              exact h1)
    by_cases heq : src = dst
    · have hS := hPost.2.2.2.2.2 heq; subst heq
      exact ⟨by rw [hS.1]; exact Nat.le_refl _, fun x hx _ _ => hS.2 x (Nat.le_trans hSrcLo hx.1)⟩
    · have hD' := hPost.2.2.2.2.1 heq
      have hSrc64 : (AccountView.dataPtr src + 64).toNat = src.toNat + 152 := by
        rw [u64_add_toNat_noWrap (by rw [hDSrc]; have : (64 : UInt64).toNat = 64 := rfl; omega), hDSrc]; rfl
      have hSrc72 : (AccountView.dataPtr src + 72).toNat = src.toNat + 160 := by
        rw [u64_add_toNat_noWrap (by rw [hDSrc]; have : (72 : UInt64).toNat = 72 := rfl; omega), hDSrc]; rfl
      refine ⟨by rw [hD'.2.1]; omega, fun x hxD hxAmt hNotSrc => ?_⟩
      rcases hNotSrc with hEq | hOutSrc
      · exact absurd hEq heq
      · exact hD'.2.2 x (Nat.le_trans hDstLo hxD.1)
          (fun hin => hOutSrc ⟨by unfold UserSecurity.inSpan at hin; change (AccountView.dataPtr src + 64).toNat ≤ _ ∧ _ at hin; rw [hSrc64] at hin; omega,
            by unfold UserSecurity.inSpan at hin; change _ ∧ x.toNat < (AccountView.dataPtr src + 64).toNat + _ at hin; rw [hSrc64] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)
          hxAmt
          (Or.inr (fun hin => hOutSrc ⟨by unfold UserSecurity.inSpan at hin; rw [hSrc72] at hin; omega,
            by unfold UserSecurity.inSpan at hin; rw [hSrc72] at hin; have : (57 : UInt64).toNat = 57 := rfl; omega⟩))

/-! ### 4. `CpiFree` COMBINATORS FOR `Percolator.Program` -/

/-- A `SolanaM α` computation `m` is `CpiFree` if replacing `s.cpiHandler` commutes with `m`. -/
def CpiFree {α : Type} (m : SolanaM α) : Prop :=
  ∀ (h2 : CpiHandler) (s s' : SvmState) (a : α),
    m s = .ok a s' → m { s with cpiHandler := h2 } = .ok a { s' with cpiHandler := h2 }

theorem cpiFree_pure {α : Type} (v : α) : CpiFree (pure v) := by
  intro h2 s s' a h; cases h; rfl

theorem cpiFree_fail {α : Type} (e : UInt64) : CpiFree (SolanaM.fail e : SolanaM α) := by
  intro _ _ _ _ h; cases h

theorem cpiFree_require (c : Bool) (e : UInt64) : CpiFree (SolanaM.require c e) := by
  intro h2 s s' a h; cases c <;> simp only [SolanaM.require, SolanaM.fail, SolanaM.pure, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;> cases h; rfl

theorem cpiFree_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : CpiFree m) (hf : ∀ a, CpiFree (f a)) : CpiFree (m >>= f) := by
  intro h2 s s' b h
  obtain ⟨a, s1, h1, h2'⟩ := bind_ok_elim h
  simp only [Bind.bind, SolanaM.bind, hm h2 s s1 a h1]; exact hf a h2 s1 s' b h2'

theorem cpiFree_loadU8 (p off : Ptr) : CpiFree (loadU8 p off) := by
  intro h2 s s' a h; rw [loadU8_ok_iff] at h; rcases h with ⟨rfl, rfl⟩; rfl

theorem cpiFree_loadU16 (p off : Ptr) : CpiFree (loadU16 p off) := by
  intro h2 s s' a h; unfold loadU16 rawLoadU16 at h ⊢; cases h; rfl

theorem cpiFree_loadU32 (p off : Ptr) : CpiFree (loadU32 p off) := by
  intro h2 s s' a h; unfold loadU32 rawLoadU32 at h ⊢; cases h; rfl

theorem cpiFree_loadU64 (p off : Ptr) : CpiFree (loadU64 p off) := by
  intro h2 s s' a h; rw [loadU64_ok_iff] at h; rcases h with ⟨rfl, rfl⟩; rfl

theorem cpiFree_storeU8 (p off : Ptr) (v : UInt8) : CpiFree (storeU8 p off v) := by
  intro h2 s s' a h; rw [storeU8_ok_iff] at h; subst h; simp only [storeU8, rawStoreU8, writeU8_with_cpi]

theorem cpiFree_storeU16 (p off : Ptr) (v : UInt16) : CpiFree (storeU16 p off v) := by
  intro h2 s s' a h; unfold storeU16 rawStoreU16 at h ⊢; cases h; rw [writeU16_with_cpi]

theorem cpiFree_storeU32 (p off : Ptr) (v : UInt32) : CpiFree (storeU32 p off v) := by
  intro h2 s s' a h; rw [storeU32_ok_iff] at h; subst h; simp only [storeU32, rawStoreU32, writeU32_with_cpi]

theorem cpiFree_storeU64 (p off : Ptr) (v : UInt64) : CpiFree (storeU64 p off v) := by
  intro h2 s s' a h; rw [storeU64_ok_iff] at h; subst h; simp only [storeU64, rawStoreU64, writeU64_with_cpi]

theorem cpiFree_stackAlloc (n : UInt64) : CpiFree (stackAlloc n) := by
  intro h2 s s' a h; unfold stackAlloc rawStackAlloc at h ⊢; cases h; rfl

theorem cpiFree_getClockSlot : CpiFree Program.getClockSlot := by
  intro h2 s s' a h
  unfold Program.getClockSlot at h ⊢
  obtain ⟨buf, s1, h1, h⟩ := bind_ok_elim h
  obtain ⟨rc, s2, h2', h⟩ := bind_ok_elim h
  obtain ⟨_, s3, h3, h⟩ := bind_ok_elim h
  have h1' := cpiFree_stackAlloc 40 h2 s s1 buf h1
  have h2'' : sysGetClock buf { s1 with cpiHandler := h2 } = .ok rc { s2 with cpiHandler := h2 } := by
    unfold sysGetClock at h2' ⊢
    cases hb : (buf == 0)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h2' ⊢; cases h2'
      rw [writeU64_with_cpi s1 _ _ h2,
          writeU64_with_cpi (s1.writeU64 buf s1.slot) _ _ h2,
          writeU64_with_cpi ((s1.writeU64 buf s1.slot).writeU64 (buf + 8) s1.epochStartTimestamp) _ _ h2,
          writeU64_with_cpi (((s1.writeU64 buf s1.slot).writeU64 (buf + 8) s1.epochStartTimestamp).writeU64 (buf + 16) s1.epoch) _ _ h2,
          writeU64_with_cpi ((((s1.writeU64 buf s1.slot).writeU64 (buf + 8) s1.epochStartTimestamp).writeU64 (buf + 16) s1.epoch).writeU64 (buf + 24) s1.leaderScheduleEpoch) _ _ h2]
    · simp only [hb, ↓reduceIte] at h2' ⊢; cases h2'; rfl
  have h3' := cpiFree_require (rc == 0) Err.invalidAccountData h2 s2 s3 () h3
  have h4' := cpiFree_loadU64 buf 0 h2 s3 s' a h
  simp only [Bind.bind, SolanaM.bind, h1', h2'', h3', h4']

end Percolator.Verify.ChainSplLaws
