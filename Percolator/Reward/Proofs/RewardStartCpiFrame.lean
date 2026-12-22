import Percolator.Reward.Audit.RewardLiveness
import Percolator.Reward.Proofs.RewardCrossPrep
import Percolator.Reward.Proofs.RewardLedgerSteps

/-!
# Percolator.Reward.Proofs.RewardStartCpiFrame

Core-free CPI frame for `RewardModule.cpiClaimReward` under ANY `VerifyCpiHandler`, backed by
Agave's `sysInvokeSignedC_preserves_foreign_account_data`, plus `startEpoch_funded_pull_tail`.

ZERO `Percolator.Core` imports!
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit
open Percolator.Verify.TypedRewardModuleSpecs

theorem funded_slot_readU32_of_rb {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {n : Nat}
    {b : TxSlotBundle c ms sg ix pid n} {sPost : SvmState} {i : Fin n}
    (rb : SlotReadback b sPost i) {off : UInt64} (hFit : off.toNat + 4 ≤ (b.acct i).data.size) :
    byteArrayReadU32 ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data off.toNat =
      sPost.readU32 (b.dataPtr i.val + off) := by
  rw [rb.data_eq]
  have hEnd := rb.span_valid.2
  have h := byteArrayReadU32_readByteArray sPost (b.dataPtr i.val) (b.acct i).data.size off.toNat hFit (by omega)
  simpa [UInt64.ofNat_toNat] using h

theorem funded_slot_readPubkey_of_rb {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {n : Nat}
    {b : TxSlotBundle c ms sg ix pid n} {sPost : SvmState} {i : Fin n}
    (rb : SlotReadback b sPost i) {off : UInt64} (hFit : off.toNat + 32 ≤ (b.acct i).data.size) :
    byteArrayReadPubkey ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data off.toNat =
      readPubkey sPost (b.dataPtr i.val + off) := by
  have hEnd := rb.span_valid.2
  have hO := u64_add_toNat_noWrap (a := b.dataPtr i.val) (b := off) (by omega)
  have hW (k : Nat) (hk : k + 8 ≤ 32) :
      byteArrayReadU64 ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data (off.toNat + k) =
        sPost.readU64 (b.dataPtr i.val + off + UInt64.ofNat k) := by
    have h1 := slot_readU64_of_readback rb (off := off + UInt64.ofNat k) (by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega)
    rw [u64_add_ofNat_toNat_noWrap (by omega)] at h1
    rw [← UInt64.add_assoc] at h1
    exact h1
  unfold byteArrayReadPubkey readPubkey
  have h0 := hW 0 (by decide)
  simp only [Nat.add_zero, show (UInt64.ofNat 0 : UInt64) = 0 from rfl, UInt64.add_zero] at h0
  rw [h0, hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]
  rfl

theorem list_ge10_funded {α : Type} {l : List α} (h : 10 ≤ l.length) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 rest,
      l = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: rest := by
  match l with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: rest =>
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, rest, rfl⟩
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _] => simp at h

theorem funded_nextCursor_mem_eq {p q : Ptr} {s1 s2 : SvmState} (hMem : s1.mem = s2.mem)
    (h : AccountView.nextCursor p s1 = .ok q s1) :
    AccountView.nextCursor p s2 = .ok q s2 := by
  have hU8 : s2.readU8 p = s1.readU8 p := by
    change s2.mem p = s1.mem p
    rw [hMem]
  have hU64 : s2.readU64 (p + ABI.accDataLenOffset) = s1.readU64 (p + ABI.accDataLenOffset) := by
    change memReadU64 s2.mem _ = memReadU64 s1.mem _
    rw [hMem]
  unfold AccountView.nextCursor rawLoadU64 rawLoadU8 at h ⊢
  simp only [Bind.bind, SolanaM.bind, Pure.pure] at h ⊢
  rw [hU8]
  by_cases hD : (s1.readU8 p == ABI.nonDupMarker) = true
  · rw [ite_eq_left hD] at h ⊢
    simp only [SolanaM.bind, SolanaM.pure] at h ⊢
    rw [hU64]
    cases h
    rfl
  · rw [ite_eq_right hD] at h ⊢
    cases h
    rfl

private theorem funded_nextCursor_st_eq {p q : Ptr} {s1 s2 : SvmState}
    (h : AccountView.nextCursor p s1 = .ok q s2) : s2 = s1 := by
  unfold AccountView.nextCursor rawLoadU64 rawLoadU8 at h
  simp only [Bind.bind, SolanaM.bind, Pure.pure] at h
  split at h
  · cases h
    rfl
  · cases h
    rfl

private theorem funded_skipAccounts_st_eq :
    ∀ (k : Nat) (cur : Ptr) (rem : UInt64) (u v : SvmState) (r : Ptr),
      rem.toNat = k → Input.skipAccounts cur rem u = .ok r v → v = u
  | 0, cur, rem, u, v, r, hk, hs => by
    have h0 : rem = 0 := UInt64.toNat_inj.mp hk
    subst h0
    rw [Input.skipAccounts] at hs
    simp only [↓reduceDIte] at hs
    cases hs
    rfl
  | k + 1, cur, rem, u, v, r, hk, hs => by
    have hNe : rem ≠ 0 := fun h0 => by
      subst h0
      exact Nat.succ_ne_zero k hk.symm
    have hSub : (rem - 1).toNat = k := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le rem 1 (UInt64.le_iff_toNat_le.mpr (by omega)), hk, h1]
      omega
    rw [Input.skipAccounts, dite_eq_right hNe] at hs
    obtain ⟨nxt, u', hNc, hR⟩ := (bind_ok_iff ..).mp hs
    have hU' : u' = u := funded_nextCursor_st_eq hNc
    rw [hU'] at hR
    exact funded_skipAccounts_st_eq k nxt (rem - 1) u v r hSub hR

private theorem funded_skipAccounts_mem_eq :
    ∀ (n : Nat) (cur q : Ptr) (rem : UInt64) (s1 s2 : SvmState), rem.toNat = n →
      s1.mem = s2.mem → Input.skipAccounts cur rem s1 = .ok q s1 →
      Input.skipAccounts cur rem s2 = .ok q s2
  | 0, cur, q, rem, s1, s2, hn, _, h => by
    have h0 : rem = 0 := UInt64.toNat_inj.mp hn
    subst h0
    rw [Input.skipAccounts] at h ⊢
    simp only [↓reduceDIte] at h ⊢
    cases h
    rfl
  | n + 1, cur, q, rem, s1, s2, hn, hMem, h => by
    have hNe : rem ≠ 0 := fun h0 => by
      subst h0
      exact Nat.succ_ne_zero n hn.symm
    have hSub : (rem - 1).toNat = n := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le rem 1 (UInt64.le_iff_toNat_le.mpr (by omega)), hn, h1]
      omega
    rw [Input.skipAccounts] at h ⊢
    rw [dite_eq_right hNe] at h ⊢
    obtain ⟨nxt, s1', hNc, hRec⟩ := (bind_ok_iff ..).mp h
    have hS1' : s1' = s1 := funded_nextCursor_st_eq hNc
    rw [hS1'] at hNc hRec
    rw [bind_ok (funded_nextCursor_mem_eq hMem hNc)]
    exact funded_skipAccounts_mem_eq n nxt q (rem - 1) s1 s2 hSub hMem hRec

theorem funded_parseIxOnly_mem_eq {input n a0 pid : Ptr} {ix : LeanSVM.ByteSlice}
    {s1 s2 : SvmState} (hMem : s1.mem = s2.mem)
    (h : Input.parseIxOnly input s1 = .ok (n, a0, ix, pid) s1) :
    Input.parseIxOnly input s2 = .ok (n, a0, ix, pid) s2 := by
  unfold Input.parseIxOnly Input.numAccounts at h ⊢
  obtain ⟨n', sA, hN, h⟩ := (bind_ok_iff ..).mp h
  cases hN
  obtain ⟨aft, sB, hSk, h⟩ := (bind_ok_iff ..).mp h
  have hSB : sB = s1 := funded_skipAccounts_st_eq _ _ _ _ _ _ rfl hSk
  rw [hSB] at hSk h
  have hRdN : s2.readU64 input = s1.readU64 input := by
    change memReadU64 s2.mem input = memReadU64 s1.mem input
    rw [hMem]
  have hRdL : s2.readU64 aft = s1.readU64 aft := by
    change memReadU64 s2.mem aft = memReadU64 s1.mem aft
    rw [hMem]
  rw [bind_ok (rfl : rawLoadU64 input s2 = .ok (s2.readU64 input) s2),
    hRdN, bind_ok (funded_skipAccounts_mem_eq _ _ _ _ s1 s2 rfl hMem hSk),
    bind_ok (rfl : rawLoadU64 aft s2 = .ok (s2.readU64 aft) s2), hRdL]
  cases h
  rfl

theorem dispatch_eq_start_funded {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {ix : ByteArray} {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    (S : LocalTxSetup c ms [] ix pid) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 1) :
    let s0 := { serializeTxWithCpi c ms [] ix pid cpi with linkedCalleeProgs := linked }
    Percolator.RewardModule.dispatch ACC_MEM_LO s0 = handleStartEpoch ACC_MEM_LO s0 := by
  intro s0
  have hMem : s0.mem = S.slots.sPre.mem :=
    serializeTxWithCpi_mem c ms [] ix pid cpi
  have hParse0 := (TxForward.fwd_parseIxOnly S.slots).run
  have hParse := funded_parseIxOnly_mem_eq hMem.symm hParse0
  have hTag : s0.readU8 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8) = 1 := by
    have h1 := S.ixByte 0 hPos
    change S.slots.sPre.readU8 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 0) = byteArrayRead ix 0 at h1
    rw [UInt64.add_zero, hOp] at h1
    unfold SvmState.readU8
    rw [hMem]
    exact h1
  have hIxPos : (UInt64.ofNat ix.size : UInt64) ≥ 1 := by
    have hLt := S.bounds.2.2
    have hToNat : (UInt64.ofNat ix.size : UInt64).toNat = ix.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact UInt64.le_iff_toNat_le.mpr (by
      rw [hToNat]
      exact hPos)
  have hReq : SolanaM.require ((UInt64.ofNat ix.size : UInt64) ≥ 1) Err.invalidInstructionData s0 = .ok () s0 := by
    unfold SolanaM.require
    rw [ite_eq_left (decide_eq_true hIxPos)]
    rfl
  have hLdOp : loadU8 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8) 0 s0 = .ok 1 s0 := by
    unfold loadU8 rawLoadU8
    rw [UInt64.add_zero, hTag]
  unfold Percolator.RewardModule.dispatch
  rw [bind_ok hParse]
  dsimp only [TxBuilderAuto.ixSlice]
  rw [bind_ok hReq, bind_ok hLdOp]
  rfl

private theorem memEq32_false_of_key_ne {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {ix : ByteArray} (S : LocalTxSetup c ms [] ix pid) {mem : UInt64 → UInt8}
    (hMem : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → mem x = S.slots.sPre.mem x)
    {i j : Fin ms.length} (hij : i ≠ j) :
    memEq32 mem (keyPtr (S.slots.slotPtr i.val)) (keyPtr (S.slots.slotPtr j.val)) = false := by
  have hStAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have fi := S.facts i.val i.isLt
  have fj := S.facts j.val j.isLt
  have hRi : memReadPubkey mem (keyPtr (S.slots.slotPtr i.val)) = S.slots.key i := by
    have hEq := readPubkey_eq_of_memEqRange (s1 := { S.slots.sPre with mem := mem }) (s2 := S.slots.sPre)
      (a := keyPtr (S.slots.slotPtr i.val)) (by
        have := fi.keySpan.2
        have h32 : (32 : UInt64).toNat = 32 := rfl
        omega) fun x hx => by
      unfold inSpan at hx
      have := fi.keySpan.1
      have h32 : (32 : UInt64).toNat = 32 := rfl
      exact hMem x (by omega)
    rw [← memReadPubkey_eq_readPubkey] at hEq
    exact hEq.trans fi.key
  have hRj : memReadPubkey mem (keyPtr (S.slots.slotPtr j.val)) = S.slots.key j := by
    have hEq := readPubkey_eq_of_memEqRange (s1 := { S.slots.sPre with mem := mem }) (s2 := S.slots.sPre)
      (a := keyPtr (S.slots.slotPtr j.val)) (by
        have := fj.keySpan.2
        have h32 : (32 : UInt64).toNat = 32 := rfl
        omega) fun x hx => by
      unfold inSpan at hx
      have := fj.keySpan.1
      have h32 : (32 : UInt64).toNat = 32 := rfl
      exact hMem x (by omega)
    rw [← memReadPubkey_eq_readPubkey] at hEq
    exact hEq.trans fj.key
  cases hB : memEq32 mem (keyPtr (S.slots.slotPtr i.val)) (keyPtr (S.slots.slotPtr j.val))
  · rfl
  · exfalso
    have hEq := (memEq32_iff_memReadPubkey mem
      (keyPtr (S.slots.slotPtr i.val)) (keyPtr (S.slots.slotPtr j.val))).mp hB
    rw [hRi, hRj] at hEq
    exact S.key_ne hij hEq

private theorem not_u64_sub_lt {a base len : UInt64}
    (hNoWrap : base.toNat + len.toNat ≤ 2 ^ 64)
    (hOut : a.toNat < base.toNat ∨ base.toNat + len.toNat ≤ a.toNat) :
    ¬ (a - base < len) := by
  intro hLt
  have hLtN : (a - base).toNat < len.toNat := UInt64.lt_iff_toNat_lt.mp hLt
  by_cases hGe : base.toNat ≤ a.toNat
  · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hGe)] at hLtN
    omega
  · have hSub : (a - base).toNat = 2 ^ 64 + a.toNat - base.toNat := by
      rw [UInt64.toNat_sub]
      have hMod : (2 ^ 64 - base.toNat + a.toNat) % 2 ^ 64 = 2 ^ 64 - base.toNat + a.toNat :=
        Nat.mod_eq_of_lt (by omega)
      omega
    omega

private theorem slot_outside_inDirtySlots_foreign {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {ix : ByteArray} (S : LocalTxSetup c ms [] ix pid)
    {j : Fin ms.length} {infoPtr a : UInt64}
    (hInfoLo : infoPtr.toNat + 24 ≤ STACK_MEM_HI.toNat)
    (hAHi : STACK_MEM_HI.toNat ≤ a.toNat)
    (hNotIn : ¬ inSlotFull (S.slots.slotPtr j.val) (S.slots.acct j).data.size a) :
    let p := S.slots.slotPtr j.val
    let dLen := S.slots.sPre.readU64 (p + ABI.accDataLenOffset)
    ¬ (a - (p + ABI.accLamportsOffset) < 8) ∧
    dLen ≤ dLen + MAX_PERMITTED_DATA_INCREASE ∧
    ¬ (a - ownerPtr p < 32) ∧
    ¬ (a - (infoPtr + 16) < 8) ∧
    ¬ (a - (p + ABI.accLamportsOffset + 8) < 8) ∧
    ¬ (a - dataPtr p < dLen + MAX_PERMITTED_DATA_INCREASE) := by
  have hInfo := S.slots.slot_info (S.nonDup j)
  have fj := S.facts j.val j.isLt
  have hDLen : S.slots.sPre.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
      UInt64.ofNat (S.slots.acct j).data.size := fj.dataLen
  have hSlotEnd : (S.slots.slotPtr j.val).toNat + 88 + (S.slots.acct j).data.size +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := hInfo.2.1
  have hDLenN : (S.slots.sPre.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset)).toNat =
      (S.slots.acct j).data.size := by
    rw [hDLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hNotFull : a.toNat < (S.slots.slotPtr j.val).toNat ∨
      (S.slots.slotPtr j.val).toNat + 88 + (S.slots.acct j).data.size +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ a.toNat := by
    unfold inSlotFull inSpanNat at hNotIn
    have hMaxEq : ABI.maxPermittedDataIncrease.toNat = MAX_PERMITTED_DATA_INCREASE.toNat := rfl
    rw [hMaxEq] at hNotIn
    omega
  have hLampA : (S.slots.slotPtr j.val + ABI.accLamportsOffset).toNat = (S.slots.slotPtr j.val).toNat + 72 :=
    u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have hLamp8A : (S.slots.slotPtr j.val + ABI.accLamportsOffset + 8).toNat = (S.slots.slotPtr j.val).toNat + 80 := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by omega), hLampA, h8]
  have hOwnA : (ownerPtr (S.slots.slotPtr j.val)).toNat = (S.slots.slotPtr j.val).toNat + 40 :=
    u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
  have hDataA : (dataPtr (S.slots.slotPtr j.val)).toNat = (S.slots.slotPtr j.val).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hInfo16A : (infoPtr + 16).toNat = infoPtr.toNat + 16 :=
    u64_add_ofNat_toNat_noWrap (k := 16) (by
      have : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
      omega)
  have hAddMax : (S.slots.sPre.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) +
      MAX_PERMITTED_DATA_INCREASE).toNat =
      (S.slots.acct j).data.size + MAX_PERMITTED_DATA_INCREASE.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hDLenN]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact not_u64_sub_lt (by omega) (by omega)
  · exact UInt64.le_iff_toNat_le.mpr (by omega)
  · exact not_u64_sub_lt (by omega) (by omega)
  · exact not_u64_sub_lt (by
      have : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
      omega) (Or.inr (by omega))
  · exact not_u64_sub_lt (by omega) (by omega)
  · exact not_u64_sub_lt (by omega) (by omega)

/-- Core-free CPI frame for `RewardModule.cpiClaimReward` under ANY `VerifyCpiHandler`:
    preserves every byte at `STACK_MEM_HI ≤ x` outside `S.slots.inDirtySlots [2, 3, 6, 7]`. -/
theorem cpiClaimReward_any_frame {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {ix : ByteArray} (S : LocalTxSetup c ms [] ix pid) (hLen : 10 ≤ ms.length)
    {sAccs sAfter : SvmState} {accs7Ptr claimAmt : UInt64} {bump : UInt8}
    (hMemPre : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sAccs.mem x = S.slots.sPre.mem x)
    (hSp : StackRoom sAccs 633)
    (hA0 : sAccs.readU64 accs7Ptr = S.slots.slotPtr 2)
    (hA1 : sAccs.readU64 (accs7Ptr + 8) = S.slots.slotPtr 3)
    (hA2 : sAccs.readU64 (accs7Ptr + 16) = S.slots.slotPtr 4)
    (hA3 : sAccs.readU64 (accs7Ptr + 24) = S.slots.slotPtr 5)
    (hA4 : sAccs.readU64 (accs7Ptr + 32) = S.slots.slotPtr 6)
    (hA5 : sAccs.readU64 (accs7Ptr + 40) = S.slots.slotPtr 7)
    (hA6 : sAccs.readU64 (accs7Ptr + 48) = S.slots.slotPtr 8)
    (hRun : cpiClaimReward (S.slots.slotPtr 9) accs7Ptr claimAmt (keyPtr (S.slots.slotPtr 0)) bump sAccs =
      .ok () sAfter) :
    (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ S.slots.inDirtySlots [2, 3, 6, 7] x →
      sAfter.mem x = S.slots.sPre.mem x) ∧
    sAfter.stackSp = sAccs.stackSp - 632 := by
  have hInfo (k : Nat) (hk : k < ms.length) :
      ACC_MEM_LO.toNat ≤ (S.slots.slotPtr k).toNat ∧ (S.slots.slotPtr k).toNat + 88 < 2 ^ 64 := by
    have hi := S.slots.slot_info (S.nonDup ⟨k, hk⟩)
    dsimp only at hi
    exact ⟨hi.1, by omega⟩
  obtain ⟨sBuf, hCont, _, hBufSp, hBufMem, _, hMPtr, hMLen, _, _, _, _,
    hM0, hM1, hM2, hM3, hM4, hM5, hM6, hInfos, _⟩ :=
    cpiClaimReward_build_prefix hA0 hA1 hA2 hA3 hA4 hA5 hA6
      ⟨(hInfo 2 (by omega)).1, (hInfo 3 (by omega)).1, (hInfo 4 (by omega)).1,
       (hInfo 5 (by omega)).1, (hInfo 6 (by omega)).1, (hInfo 7 (by omega)).1,
       (hInfo 8 (by omega)).1⟩
      ⟨(hInfo 2 (by omega)).2, (hInfo 3 (by omega)).2, (hInfo 4 (by omega)).2,
       (hInfo 5 (by omega)).2, (hInfo 6 (by omega)).2, (hInfo 7 (by omega)).2,
       (hInfo 8 (by omega)).2⟩ hSp
  let buf := sAccs.stackSp - 632
  have hBufLo : buf.toNat + 632 ≤ STACK_MEM_HI.toNat := by
    have hSpHi := hSp.2
    have hSpLo := hSp.1
    have h632 : (632 : UInt64).toNat = 632 := rfl
    have hSub : (sAccs.stackSp - 632).toNat = sAccs.stackSp.toNat - 632 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    dsimp only [buf]
    omega
  have hBufAbove : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sBuf.mem x = S.slots.sPre.mem x := by
    intro x hx
    have hNot : ¬ inSpanNat buf 632 x := by
      unfold inSpanNat
      omega
    exact (hBufMem x hNot).trans (hMemPre x hx)
  have hInvRun : (do
      let rc ← sysInvokeSignedC buf (buf + 152) 7 (buf + 560 + 56) 1
      SolanaM.require (rc == 0) rc) sBuf = .ok () sAfter := by
    rw [← hCont _ rfl]
    exact hRun
  rcases (bind_ok_iff ..).mp hInvRun with ⟨rc, sSys, hSys, hReq⟩
  obtain ⟨_, hReqS⟩ := SplTokenSpecs.require_ok_elim hReq
  subst hReqS
  have hSpAfter : sAfter.stackSp = buf :=
    (sysInvokeSignedC_preservesStackSp buf (buf + 152) 7 (buf + 560 + 56) 1 sBuf rc sAfter hSys).trans hBufSp
  refine ⟨fun x hx hNotDirty => ?_, hSpAfter⟩
  have hPres := sysInvokeSignedC_preserves_foreign_account_data buf (buf + 152) 7 (buf + 560 + 56) 1
    sBuf sAfter rc hSys x (by
      dsimp only
      intro info hIn hWr
      have hInvInfos : (decodeCpiInvocation sBuf.mem buf (buf + 152) 7 (buf + 560 + 56) 1
          sBuf.callerProgramId sBuf.txDataAllocated sBuf.callerSlotPrivileges).infos =
          decodeCpiInfos sBuf.mem (buf + 152) 7 := rfl
      rw [hInvInfos, hInfos] at hIn
      have hMetaList : decodeCpiMetas sBuf.mem (buf + 40) 7 =
          [⟨keyPtr (S.slots.slotPtr 2), true, false⟩,
           ⟨keyPtr (S.slots.slotPtr 3), true, false⟩,
           ⟨keyPtr (S.slots.slotPtr 4), false, true⟩,
           ⟨keyPtr (S.slots.slotPtr 5), false, false⟩,
           ⟨keyPtr (S.slots.slotPtr 6), true, false⟩,
           ⟨keyPtr (S.slots.slotPtr 7), true, false⟩,
           ⟨keyPtr (S.slots.slotPtr 8), false, false⟩] := by
        have hFold (a b : UInt64) : (buf + 40 + a) + b = buf + 40 + (a + b) := UInt64.add_assoc _ _ _
        simp only [decodeCpiMetas, hFold, memReadU64_eq_readU64,
          show (16 + 8 : UInt64) = 24 from rfl, show (16 + 9 : UInt64) = 25 from rfl,
          show (16 + 16 : UInt64) = 32 from rfl, show (32 + 8 : UInt64) = 40 from rfl,
          show (32 + 9 : UInt64) = 41 from rfl, show (32 + 16 : UInt64) = 48 from rfl,
          show (48 + 8 : UInt64) = 56 from rfl, show (48 + 9 : UInt64) = 57 from rfl,
          show (48 + 16 : UInt64) = 64 from rfl, show (64 + 8 : UInt64) = 72 from rfl,
          show (64 + 9 : UInt64) = 73 from rfl, show (64 + 16 : UInt64) = 80 from rfl,
          show (80 + 8 : UInt64) = 88 from rfl, show (80 + 9 : UInt64) = 89 from rfl,
          show (80 + 16 : UInt64) = 96 from rfl, show (96 + 8 : UInt64) = 104 from rfl,
          show (96 + 9 : UInt64) = 105 from rfl]
        dsimp only [buf]
        rw [hM0.1, hM0.2.1, hM0.2.2, hM1.1, hM1.2.1, hM1.2.2,
          hM2.1, hM2.2.1, hM2.2.2, hM3.1, hM3.2.1, hM3.2.2, hM4.1, hM4.2.1, hM4.2.2,
          hM5.1, hM5.2.1, hM5.2.2, hM6.1, hM6.2.1, hM6.2.2]
        rfl
      have hRoFalse (k : Fin ms.length) (hNe2 : k ≠ ⟨2, by omega⟩) (hNe3 : k ≠ ⟨3, by omega⟩)
          (hNe6 : k ≠ ⟨6, by omega⟩) (hNe7 : k ≠ ⟨7, by omega⟩)
          (hKey : info.keyPtr = keyPtr (S.slots.slotPtr k.val)) : False := by
        unfold cpiMetaAllowsWrite at hWr
        have hPtrEq : (decodeCpiInvocation sBuf.mem buf (buf + 152) 7 (buf + 560 + 56) 1
            sBuf.callerProgramId sBuf.txDataAllocated sBuf.callerSlotPrivileges).metasPtr = buf + 40 := by
          unfold decodeCpiInvocation
          rw [memReadU64_eq_readU64]
          exact hMPtr
        have hLenEq : (decodeCpiInvocation sBuf.mem buf (buf + 152) 7 (buf + 560 + 56) 1
            sBuf.callerProgramId sBuf.txDataAllocated sBuf.callerSlotPrivileges).metasLen = 7 := by
          unfold decodeCpiInvocation
          rw [memReadU64_eq_readU64]
          exact hMLen
        rw [hPtrEq, hLenEq, show (7 : UInt64).toNat = 7 from rfl, hMetaList, hKey] at hWr
        have hAnyF : ([⟨keyPtr (S.slots.slotPtr 2), true, false⟩,
            ⟨keyPtr (S.slots.slotPtr 3), true, false⟩,
            ⟨keyPtr (S.slots.slotPtr 4), false, true⟩,
            ⟨keyPtr (S.slots.slotPtr 5), false, false⟩,
            ⟨keyPtr (S.slots.slotPtr 6), true, false⟩,
            ⟨keyPtr (S.slots.slotPtr 7), true, false⟩,
            ⟨keyPtr (S.slots.slotPtr 8), false, false⟩] : List CpiAccountMeta).any
            (fun m => m.isWritable && memEq32 sBuf.mem (keyPtr (S.slots.slotPtr k.val)) m.pubkeyPtr) = false := by
          simp only [List.any_cons, List.any_nil, Bool.false_and, Bool.true_and, Bool.or_false,
            memEq32_false_of_key_ne S hBufAbove hNe2, memEq32_false_of_key_ne S hBufAbove hNe3,
            memEq32_false_of_key_ne S hBufAbove hNe6, memEq32_false_of_key_ne S hBufAbove hNe7]
        rw [hAnyF, ite_self] at hWr
        exact Bool.false_ne_true hWr
      have hReadDLen (j : Fin ms.length) :
          sAccs.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
            S.slots.sPre.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) := by
        have hStAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        have hI := hInfo j.val j.isLt
        have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
        have hA := u64_add_toNat_noWrap (a := S.slots.slotPtr j.val) (b := ABI.accDataLenOffset) (by omega)
        exact readU64_eq_of_memEqRange (by omega) fun y hy => by
          unfold inSpan at hy
          exact hMemPre y (by omega)
      have hNotDirtyAt (j : Fin ms.length) (hj : j.val ∈ [2, 3, 6, 7]) :
          ¬ inSlotFull (S.slots.slotPtr j.val) (S.slots.acct j).data.size x := fun hIn =>
        hNotDirty ⟨j, hj, S.nonDup j, hIn⟩
      have hWrSlot (j : Fin ms.length) (hj : j.val ∈ [2, 3, 6, 7]) (off : UInt64) (hOff : off.toNat + 24 ≤ 480)
          (hEq : info = CpiAccountInfo.mk (buf + 152 + off) (keyPtr (S.slots.slotPtr j.val))
            (S.slots.slotPtr j.val + ABI.accLamportsOffset)
            (sAccs.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset))
            (dataPtr (S.slots.slotPtr j.val)) (ownerPtr (S.slots.slotPtr j.val))
            (sAccs.mem (S.slots.slotPtr j.val + ABI.accIsSignerOffset) != 0)
            (sAccs.mem (S.slots.slotPtr j.val + ABI.accIsWritableOffset) != 0)) :
          ¬ (x - info.lamportsPtr < 8) ∧
          ((memEq32 sBuf.mem info.ownerPtr
              (decodeCpiInvocation sBuf.mem buf (buf + 152) 7 (buf + 560 + 56) 1
                sBuf.callerProgramId sBuf.txDataAllocated sBuf.callerSlotPrivileges).progKeyPtr = false ∧
            cpiModeOf sBuf (decodeCpiInvocation sBuf.mem buf (buf + 152) 7 (buf + 560 + 56) 1
              sBuf.callerProgramId sBuf.txDataAllocated sBuf.callerSlotPrivileges) = .direct) ∨
           (info.dataLen ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE ∧
            ¬ (x - info.ownerPtr < 32) ∧ ¬ (x - (info.infoPtr + 16) < 8) ∧
            ¬ (x - (info.lamportsPtr + 8) < 8) ∧
            ¬ (x - info.dataPtr < info.dataLen + MAX_PERMITTED_DATA_INCREASE))) := by
        subst hEq
        dsimp only
        rw [hReadDLen j]
        have hPtrLo : (buf + 152 + off).toNat + 24 ≤ STACK_MEM_HI.toNat := by
          have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
          have h152N : (152 : UInt64).toNat = 152 := rfl
          have h152 := u64_add_toNat_noWrap (a := buf) (b := 152) (by omega)
          have hO := u64_add_toNat_noWrap (a := buf + 152) (b := off) (by omega)
          omega
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
          slot_outside_inDirtySlots_foreign S (j := j) hPtrLo hx (hNotDirtyAt j hj)
        exact ⟨h1, Or.inr ⟨h2, h3, h4, h5, h6⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn
      rcases hIn with h0 | h1 | h2 | h3 | h4 | h5 | h6
      · exact hWrSlot ⟨2, by omega⟩ (by simp) 0 (by decide) (by simpa [UInt64.add_zero] using h0)
      · exact hWrSlot ⟨3, by omega⟩ (by simp) 56 (by decide) h1
      · exact False.elim (hRoFalse ⟨4, by omega⟩ (Fin.ne_of_val_ne (by decide : (4 : Nat) ≠ 2))
          (Fin.ne_of_val_ne (by decide : (4 : Nat) ≠ 3)) (Fin.ne_of_val_ne (by decide : (4 : Nat) ≠ 6))
          (Fin.ne_of_val_ne (by decide : (4 : Nat) ≠ 7)) (by rw [h2]))
      · exact False.elim (hRoFalse ⟨5, by omega⟩ (Fin.ne_of_val_ne (by decide : (5 : Nat) ≠ 2))
          (Fin.ne_of_val_ne (by decide : (5 : Nat) ≠ 3)) (Fin.ne_of_val_ne (by decide : (5 : Nat) ≠ 6))
          (Fin.ne_of_val_ne (by decide : (5 : Nat) ≠ 7)) (by rw [h3]))
      · exact hWrSlot ⟨6, by omega⟩ (by simp) 224 (by decide) h4
      · exact hWrSlot ⟨7, by omega⟩ (by simp) 280 (by decide) h5
      · exact False.elim (hRoFalse ⟨8, by omega⟩ (Fin.ne_of_val_ne (by decide : (8 : Nat) ≠ 2))
          (Fin.ne_of_val_ne (by decide : (8 : Nat) ≠ 3)) (Fin.ne_of_val_ne (by decide : (8 : Nat) ≠ 6))
          (Fin.ne_of_val_ne (by decide : (8 : Nat) ≠ 7)) (by rw [h6])))
  exact hPres.trans (hBufAbove x hx)

/-- Peel `startEpochPullAndTail` under ANY `VerifyCpiHandler` into `(sAfter, pulled, mktTerminal)`
    with `MemStackOr S.slots.sPre sAfter (S.slots.inDirtySlots [2, 3, 6, 7])`, `StackRoom sAfter 64`,
    and exact `quoteVault` balance delta `preQ + pulled = postQ`. -/
theorem startEpoch_funded_pull_tail {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {ix : ByteArray} (S : LocalTxSetup c ms [] ix pid) (hLen : 10 ≤ ms.length)
    {s0 sPost : SvmState}
    (hS0Mem : s0.mem = S.slots.sPre.mem) (hS0Sp : s0.stackSp = S.slots.sPre.stackSp)
    (hPull : startEpochPullAndTail (S.slots.slotPtr 0) (S.slots.slotPtr 1) (S.slots.slotPtr 2)
      (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 5) (S.slots.slotPtr 6)
      (S.slots.slotPtr 7) (S.slots.slotPtr 8) (S.slots.slotPtr 9) s0 = .ok () sPost) :
    ∃ (sAfter : SvmState) (pulled : UInt64) (mktTerminal : Bool),
      startEpochTail (S.slots.slotPtr 0) (S.slots.slotPtr 1) mktTerminal pulled sAfter = .ok () sPost ∧
      MemStackOr S.slots.sPre sAfter (S.slots.inDirtySlots [2, 3, 6, 7]) ∧
      StackRoom sAfter 64 ∧
      (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 7) + 64)).toNat + pulled.toNat =
        (sAfter.readU64 (dataPtr (S.slots.slotPtr 7) + 64)).toNat := by
  have hRd64S0 (p : Ptr) : s0.readU64 p = S.slots.sPre.readU64 p := by
    unfold SvmState.readU64 SvmState.readU32
    rw [hS0Mem]
  have hBranchHandle : ∀ (mktTerminal : Bool) (availMkt : UInt64),
      (if availMkt > 0 then do
          let preQ ← loadU64 (dataPtr (S.slots.slotPtr 7)) 64
          let accs7 ← stackAlloc 56
          storeU64 accs7 0 (S.slots.slotPtr 2)
          storeU64 accs7 8 (S.slots.slotPtr 3)
          storeU64 accs7 16 (S.slots.slotPtr 4)
          storeU64 accs7 24 (S.slots.slotPtr 5)
          storeU64 accs7 32 (S.slots.slotPtr 6)
          storeU64 accs7 40 (S.slots.slotPtr 7)
          storeU64 accs7 48 (S.slots.slotPtr 8)
          let bump ← loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.pdaBump
          cpiClaimReward (S.slots.slotPtr 9) accs7 availMkt (keyPtr (S.slots.slotPtr 0)) bump
          let postQ ← loadU64 (dataPtr (S.slots.slotPtr 7)) 64
          let pulled ← checkedSub64 postQ preQ Err.arithmeticOverflow
          startEpochTail (S.slots.slotPtr 0) (S.slots.slotPtr 1) mktTerminal pulled
        else startEpochTail (S.slots.slotPtr 0) (S.slots.slotPtr 1) mktTerminal 0) s0 = .ok () sPost →
      ∃ (sAfter : SvmState) (pulled : UInt64) (mktT : Bool),
        startEpochTail (S.slots.slotPtr 0) (S.slots.slotPtr 1) mktT pulled sAfter = .ok () sPost ∧
        MemStackOr S.slots.sPre sAfter (S.slots.inDirtySlots [2, 3, 6, 7]) ∧
        StackRoom sAfter 64 ∧
        (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 7) + 64)).toNat + pulled.toNat =
          (sAfter.readU64 (dataPtr (S.slots.slotPtr 7) + 64)).toNat := by
    intro mktTerminal availMkt hBr
    rcases (do_ite_ok_iff ..).mp hBr with ⟨_, hCpi⟩ | ⟨_, hNoCpi⟩
    · rcases (bind_ok_iff ..).mp hCpi with ⟨preQ, sPreQ, hLdPre, hCpi⟩
      cases hLdPre
      rcases (bind_ok_iff ..).mp hCpi with ⟨accs7, sAlloc, hAlloc, hCpi⟩
      unfold stackAlloc rawStackAlloc at hAlloc
      cases hAlloc
      rcases (bind_ok_iff ..).mp hCpi with ⟨_, sW0, hW0, hCpi⟩
      cases hW0
      rcases (bind_ok_iff ..).mp hCpi with ⟨_, sW1, hW1, hCpi⟩
      cases hW1
      rcases (bind_ok_iff ..).mp hCpi with ⟨_, sW2, hW2, hCpi⟩
      cases hW2
      rcases (bind_ok_iff ..).mp hCpi with ⟨_, sW3, hW3, hCpi⟩
      cases hW3
      rcases (bind_ok_iff ..).mp hCpi with ⟨_, sW4, hW4, hCpi⟩
      cases hW4
      rcases (bind_ok_iff ..).mp hCpi with ⟨_, sW5, hW5, hCpi⟩
      cases hW5
      rcases (bind_ok_iff ..).mp hCpi with ⟨_, sW6, hW6, hCpi⟩
      cases hW6
      rcases (bind_ok_iff ..).mp hCpi with ⟨bump, sB, hLdB, hCpi⟩
      cases hLdB
      rcases (bind_ok_iff ..).mp hCpi with ⟨_, sCpiAfter, hCallCpi, hCpi⟩
      rcases (bind_ok_iff ..).mp hCpi with ⟨postQ, sPostQ, hLdPost, hCpi⟩
      cases hLdPost
      rcases (bind_ok_iff ..).mp hCpi with ⟨pulled, sSub, hSub, hTail⟩
      obtain ⟨hGe, hSubEq, _, hEqA⟩ := (checkedSub64_ok_iff ..).mp hSub
      subst hEqA
      let sAccs := SvmState.writeU64 (SvmState.writeU64 (SvmState.writeU64 (SvmState.writeU64
        (SvmState.writeU64 (SvmState.writeU64 (SvmState.writeU64 { s0 with stackSp := s0.stackSp - 56 }
          (s0.stackSp - 56 + 0) (S.slots.slotPtr 2))
          (s0.stackSp - 56 + 8) (S.slots.slotPtr 3))
          (s0.stackSp - 56 + 16) (S.slots.slotPtr 4))
          (s0.stackSp - 56 + 24) (S.slots.slotPtr 5))
          (s0.stackSp - 56 + 32) (S.slots.slotPtr 6))
          (s0.stackSp - 56 + 40) (S.slots.slotPtr 7))
          (s0.stackSp - 56 + 48) (S.slots.slotPtr 8)
      have hSp0 : s0.stackSp = STACK_MEM_HI := by
        rw [hS0Sp]
        exact (serializeTx_resets_runtime c ms [] ix pid).1
      have hAccsLo : (s0.stackSp - 56).toNat + 56 ≤ STACK_MEM_HI.toNat := by
        rw [hSp0]
        decide
      have hAccsSp : StackRoom sAccs 633 := by
        change 633 ≤ (s0.stackSp - 56).toNat ∧ (s0.stackSp - 56).toNat ≤ STACK_MEM_HI.toNat
        rw [hSp0]
        decide
      have hW6Mem : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sAccs.mem x = S.slots.sPre.mem x := by
        intro x hx
        have hOut (k : UInt64) (hk : k.toNat + 8 ≤ 56) : ¬ inSpan (s0.stackSp - 56 + k) 8 x := by
          intro hi
          unfold inSpan at hi
          have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
          have hAdd := u64_add_toNat_noWrap (a := s0.stackSp - 56) (b := k) (by omega)
          have h8 : (8 : UInt64).toNat = 8 := rfl
          omega
        have hFit (k : UInt64) (hk : k.toNat + 8 ≤ 56) : (s0.stackSp - 56 + k).toNat + 8 ≤ 2 ^ 64 := by
          have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
          have hAdd := u64_add_toNat_noWrap (a := s0.stackSp - 56) (b := k) (by omega)
          omega
        dsimp only [sAccs]
        rw [mem_writeU64_outside_span _ _ _ _ (hFit 48 (by decide)) (hOut 48 (by decide)),
          mem_writeU64_outside_span _ _ _ _ (hFit 40 (by decide)) (hOut 40 (by decide)),
          mem_writeU64_outside_span _ _ _ _ (hFit 32 (by decide)) (hOut 32 (by decide)),
          mem_writeU64_outside_span _ _ _ _ (hFit 24 (by decide)) (hOut 24 (by decide)),
          mem_writeU64_outside_span _ _ _ _ (hFit 16 (by decide)) (hOut 16 (by decide)),
          mem_writeU64_outside_span _ _ _ _ (hFit 8 (by decide)) (hOut 8 (by decide)),
          mem_writeU64_outside_span _ _ _ _ (hFit 0 (by decide)) (hOut 0 (by decide)), hS0Mem]
      have hRdAccs (k j : UInt64) (hk : k.toNat + 8 ≤ 56) (hj : j.toNat + 8 ≤ 56)
          (hDisj : k.toNat + 8 ≤ j.toNat) :
          spansDisjoint (s0.stackSp - 56 + j) 8 (s0.stackSp - 56 + k) 8 := by
        have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
        have hAk := u64_add_toNat_noWrap (a := s0.stackSp - 56) (b := k) (by omega)
        have hAj := u64_add_toNat_noWrap (a := s0.stackSp - 56) (b := j) (by omega)
        have h8 : (8 : UInt64).toNat = 8 := rfl
        unfold spansDisjoint
        right
        omega
      have hW6Fit (k : UInt64) (hk : k.toNat + 8 ≤ 56) : (s0.stackSp - 56 + k).toNat + 8 ≤ 2 ^ 64 := by
        have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
        have := u64_add_toNat_noWrap (a := s0.stackSp - 56) (b := k) (by omega)
        omega
      have hA6 : sAccs.readU64 (s0.stackSp - 56 + 48) = S.slots.slotPtr 8 := readU64_writeU64_same' _ _ _
      have hA5 : sAccs.readU64 (s0.stackSp - 56 + 40) = S.slots.slotPtr 7 := by
        dsimp only [sAccs]
        rw [readU64_writeU64_disjoint_span _ _ _ _ (hW6Fit 48 (by decide)) (hW6Fit 40 (by decide))
          (hRdAccs 40 48 (by decide) (by decide) (by decide))]
        exact readU64_writeU64_same' _ _ _
      have hA4 : sAccs.readU64 (s0.stackSp - 56 + 32) = S.slots.slotPtr 6 := by
        dsimp only [sAccs]
        rw [readU64_writeU64_disjoint_span _ _ _ _ (hW6Fit 48 (by decide)) (hW6Fit 32 (by decide))
          (hRdAccs 32 48 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hW6Fit 40 (by decide)) (hW6Fit 32 (by decide))
          (hRdAccs 32 40 (by decide) (by decide) (by decide))]
        exact readU64_writeU64_same' _ _ _
      have hA3 : sAccs.readU64 (s0.stackSp - 56 + 24) = S.slots.slotPtr 5 := by
        dsimp only [sAccs]
        rw [readU64_writeU64_disjoint_span _ _ _ _ (hW6Fit 48 (by decide)) (hW6Fit 24 (by decide))
          (hRdAccs 24 48 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hW6Fit 40 (by decide)) (hW6Fit 24 (by decide))
          (hRdAccs 24 40 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hW6Fit 32 (by decide)) (hW6Fit 24 (by decide))
          (hRdAccs 24 32 (by decide) (by decide) (by decide))]
        exact readU64_writeU64_same' _ _ _
      have hA2 : sAccs.readU64 (s0.stackSp - 56 + 16) = S.slots.slotPtr 4 := by
        dsimp only [sAccs]
        rw [readU64_writeU64_disjoint_span _ _ _ _ (hW6Fit 48 (by decide)) (hW6Fit 16 (by decide))
          (hRdAccs 16 48 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hW6Fit 40 (by decide)) (hW6Fit 16 (by decide))
          (hRdAccs 16 40 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hW6Fit 32 (by decide)) (hW6Fit 16 (by decide))
          (hRdAccs 16 32 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hW6Fit 24 (by decide)) (hW6Fit 16 (by decide))
          (hRdAccs 16 24 (by decide) (by decide) (by decide))]
        exact readU64_writeU64_same' _ _ _
      have hA1 : sAccs.readU64 (s0.stackSp - 56 + 8) = S.slots.slotPtr 3 := by
        dsimp only [sAccs]
        rw [readU64_writeU64_disjoint_span _ _ _ _ (hW6Fit 48 (by decide)) (hW6Fit 8 (by decide))
          (hRdAccs 8 48 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hW6Fit 40 (by decide)) (hW6Fit 8 (by decide))
          (hRdAccs 8 40 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hW6Fit 32 (by decide)) (hW6Fit 8 (by decide))
          (hRdAccs 8 32 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hW6Fit 24 (by decide)) (hW6Fit 8 (by decide))
          (hRdAccs 8 24 (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (hW6Fit 16 (by decide)) (hW6Fit 8 (by decide))
          (hRdAccs 8 16 (by decide) (by decide) (by decide))]
        exact readU64_writeU64_same' _ _ _
      have hA0 : sAccs.readU64 (s0.stackSp - 56) = S.slots.slotPtr 2 := by
        have hEq0 : sAccs.readU64 (s0.stackSp - 56 + 0) = S.slots.slotPtr 2 := by
          dsimp only [sAccs]
          rw [readU64_writeU64_disjoint_span _ _ _ _ (hW6Fit 48 (by decide)) (hW6Fit 0 (by decide))
            (hRdAccs 0 48 (by decide) (by decide) (by decide)),
            readU64_writeU64_disjoint_span _ _ _ _ (hW6Fit 40 (by decide)) (hW6Fit 0 (by decide))
            (hRdAccs 0 40 (by decide) (by decide) (by decide)),
            readU64_writeU64_disjoint_span _ _ _ _ (hW6Fit 32 (by decide)) (hW6Fit 0 (by decide))
            (hRdAccs 0 32 (by decide) (by decide) (by decide)),
            readU64_writeU64_disjoint_span _ _ _ _ (hW6Fit 24 (by decide)) (hW6Fit 0 (by decide))
            (hRdAccs 0 24 (by decide) (by decide) (by decide)),
            readU64_writeU64_disjoint_span _ _ _ _ (hW6Fit 16 (by decide)) (hW6Fit 0 (by decide))
            (hRdAccs 0 16 (by decide) (by decide) (by decide)),
            readU64_writeU64_disjoint_span _ _ _ _ (hW6Fit 8 (by decide)) (hW6Fit 0 (by decide))
            (hRdAccs 0 8 (by decide) (by decide) (by decide))]
          exact readU64_writeU64_same' _ _ _
        simpa only [UInt64.add_zero] using hEq0
      obtain ⟨hCpiFr, hCpiSp⟩ := cpiClaimReward_any_frame S hLen hW6Mem hAccsSp
        hA0 hA1 hA2 hA3 hA4 hA5 hA6 hCallCpi
      refine ⟨sSub, pulled, mktTerminal, hTail, ?_, ?_, ?_⟩
      · intro x hx
        exact hCpiFr x (Nat.le_of_not_lt fun h => hx (Or.inl h)) (fun h => hx (Or.inr h))
      · change 64 ≤ sSub.stackSp.toNat ∧ sSub.stackSp.toNat ≤ STACK_MEM_HI.toNat
        rw [hCpiSp]
        change 64 ≤ (s0.stackSp - 56 - 632).toNat ∧ (s0.stackSp - 56 - 632).toNat ≤ STACK_MEM_HI.toNat
        rw [hSp0]
        decide
      · rw [hSubEq, hRd64S0]
        rw [hRd64S0] at hGe
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hGe)]
        omega
    · refine ⟨s0, 0, mktTerminal, hNoCpi, ?_, ?_, ?_⟩
      · intro x _
        exact congrFun hS0Mem x
      · change 64 ≤ s0.stackSp.toNat ∧ s0.stackSp.toNat ≤ STACK_MEM_HI.toNat
        rw [hS0Sp]
        exact S.room (by decide)
      · rw [hRd64S0]
        have h0 : (0 : UInt64).toNat = 0 := rfl
        omega
  have hZeroHandle : ∀ (mktTerminal : Bool),
      startEpochTail (S.slots.slotPtr 0) (S.slots.slotPtr 1) mktTerminal 0 s0 = .ok () sPost →
      ∃ (sAfter : SvmState) (pulled : UInt64) (mktT : Bool),
        startEpochTail (S.slots.slotPtr 0) (S.slots.slotPtr 1) mktT pulled sAfter = .ok () sPost ∧
        MemStackOr S.slots.sPre sAfter (S.slots.inDirtySlots [2, 3, 6, 7]) ∧
        StackRoom sAfter 64 ∧
        (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 7) + 64)).toNat + pulled.toNat =
          (sAfter.readU64 (dataPtr (S.slots.slotPtr 7) + 64)).toNat := by
    intro mktT hTail0
    refine ⟨s0, 0, mktT, hTail0, fun x _ => congrFun hS0Mem x, ?_, ?_⟩
    · change 64 ≤ s0.stackSp.toNat ∧ s0.stackSp.toNat ≤ STACK_MEM_HI.toNat
      rw [hS0Sp]
      exact S.room (by decide)
    · rw [hRd64S0]
      have h0 : (0 : UInt64).toNat = 0 := rfl
      omega
  unfold startEpochPullAndTail at hPull
  svm_symexec hPull
  rcases (do_ite_ok_iff ..).mp hPull with ⟨_, h1⟩ | ⟨_, h1⟩
  · svm_symexec h1
    rcases (do_ite_ok_iff ..).mp h1 with ⟨_, h2⟩ | ⟨_, h2⟩
    · svm_symexec h2
      exact hBranchHandle _ _ h2
    · svm_symexec h2
      exact hZeroHandle _ h2
  · svm_symexec h1
    exact hZeroHandle _ h1

end Percolator.Reward.Proofs
