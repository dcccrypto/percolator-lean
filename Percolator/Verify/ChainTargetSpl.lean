/-
  Percolator.Verify.ChainTargetSpl
  Discharged `ChainStep.targetTx` preservation for SPL-CPI opcodes 6, 7, 20, 21
  (`DepositCollateral`, `WithdrawCollateral`, `SweepSurplus`, `ClaimReward`) on
  `serializeTx` → `commitTx` under `defaultCpiHandler`, built on `ChainLift`.
  Pure kernel Lean 4: zero `sorry`, zero `bv_decide`, zero `maxHeartbeats` bumps, zero warnings.
-/
import Percolator.Verify.ChainLift

namespace Percolator.Verify.ChainTargetSpl

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify Percolator Percolator.Verify
open Percolator.Verify.ChainCpi Percolator.Verify.ChainDispatch Percolator.Verify.ChainSplCpi
open Percolator.Verify.ChainSplLaws Percolator.Verify.ChainOpFrames Percolator.Verify.ChainCommit Percolator.Verify.ChainLift
open Percolator.Verify.ChainOpSplSwaps hiding dataPtr_toNat readPubkey_eq_of_mem_agree readU32_eq_of_mem_agree

/-! SECTION 1: PRIVATE COMBINATORS FOR 2-DATA + 2-SPL & REAL-DEX FIELD FRAMES -/

section
variable {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}

private abbrev SlotNonDup (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (j : Nat) (hj : j < metas.length) : Prop :=
  ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false

private abbrev SlotHdrUnch (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (sPost : SvmState) (j : Nat) : Prop :=
  (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
  (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x)

private abbrev SlotUnch (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (sPost : SvmState) (j : Nat) (hj : j < metas.length) : Prop :=
  SlotHdrUnch c metas signers ix progId sPost j ∧
  (∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x → sPost.mem x = (serializeTx c metas signers ix progId).mem x)

private abbrev SplOwnPre (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (jt : Nat) : Prop :=
  LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt)) = splTokenProgId

private abbrev AllHdrUnch (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (sPost : SvmState) (jt1 jt2 : Nat) : Prop :=
  ∀ j hj, SlotNonDup c metas signers j hj → j ≠ jt1 → j ≠ jt2 → SlotHdrUnch c metas signers ix progId sPost j

private abbrev AllUnch4 (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (sPost : SvmState) (j1 j2 jt1 jt2 : Nat) : Prop :=
  ∀ j hj, SlotNonDup c metas signers j hj → j ≠ j1 → j ≠ j2 → j ≠ jt1 → j ≠ jt2 → SlotUnch c metas signers ix progId sPost j hj

private abbrev All253Unch (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (sPost : SvmState) (j1 j2 jt1 jt2 : Nat) : Prop :=
  ∀ j hj, SlotNonDup c metas signers j hj → (c.acctOrEmpty (metas[j]'hj).key).data.size = 165 → j ≠ j1 → j ≠ j2 → j ≠ jt1 → j ≠ jt2 →
    ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 253 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x

private theorem sIdx (hB : AgaveTxBounds c metas signers ix) {n : UInt64} {acc0 a : AccountView} {ixS : LeanSVM.ByteSlice} {pid : Ptr}
    (h0 : Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok (n, acc0, ixS, pid) (serializeTx c metas signers ix progId))
    (hR : UserSecurity.AccInTx n acc0 (serializeTx c metas signers ix progId) a) (hnd : (serializeTx c metas signers ix progId).mem a = ABI.nonDupMarker) :
    ∃ (j : Nat) (hj : j < metas.length), a = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ∧ SlotNonDup c metas signers j hj := by
  obtain ⟨j, hj, hEq, _, hFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hR; exact ⟨j, hj, hEq, hFn hnd⟩

private theorem szEq (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) (hnd : SlotNonDup c metas signers j hj) {sz : UInt64}
    (hLen : (serializeTx c metas signers ix progId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = sz) :
    (c.acctOrEmpty (metas[j]'hj).key).data.size = sz.toNat := slot_size_eq_of_readU64 c metas signers ix progId hB hj hnd hLen

private theorem vab (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) (hnd : SlotNonDup c metas signers j hj)
    (sz : UInt64) (hsz : sz.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) : UserSecurity.ValidAccBuf (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) sz :=
  serializeTx_nonDup_validAccBuf c metas signers ix Pubkey.zero hB hj hnd (sz := sz) hsz

private theorem hdj (hB : AgaveTxBounds c metas signers ix) {i j : Nat} (hi : i < metas.length) (hj : j < metas.length)
    (hni : SlotNonDup c metas signers i hi) (hnj : SlotNonDup c metas signers j hj) {sz : UInt64} (hsz : sz.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    UserSecurity.HdrDisj (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) sz :=
  slot_hdrDisj_any c metas signers ix Pubkey.zero hB hi hj hni hnj hsz

private theorem dpj (hB : AgaveTxBounds c metas signers ix) {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hni : SlotNonDup c metas signers i hi) (hnj : SlotNonDup c metas signers j hj) {s1 s2 : UInt64}
    (h1 : s1.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size) (h2 : s2.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    UserSecurity.spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) s1 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) s2 :=
  slot_disj_data_pair c metas signers ix Pubkey.zero hB hi hj hne hni hnj h1 h2

private theorem kdj (hB : AgaveTxBounds c metas signers ix) {i j : Nat} (hi : i < metas.length) (hj : j < metas.length)
    (hni : SlotNonDup c metas signers i hi) (hnj : SlotNonDup c metas signers j hj) {sz : UInt64} (hsz : sz.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    UserSecurity.spansDisjoint (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) 32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) sz :=
  slot_keyDisj_any c metas signers ix Pubkey.zero hB hi hj hni hnj hsz

private theorem idx_ne_of_sz {i j : Nat} {hi : i < metas.length} {hj : j < metas.length} {s1 s2 : Nat}
    (h1 : (c.acctOrEmpty (metas[i]'hi).key).data.size = s1) (h2 : (c.acctOrEmpty (metas[j]'hj).key).data.size = s2) (hne : s1 ≠ s2) : i ≠ j :=
  fun h => by subst h; exact hne (h1.symm.trans h2)

private theorem dex_key_eq_of_parseIxOnly (hB : AgaveTxBounds c metas signers ix) {n n' : UInt64} {ix1 ix2 : LeanSVM.ByteSlice} {p1 p2 : Ptr}
    {jd jd' : Nat} (hjd : jd < metas.length) (hjd' : jd' < metas.length) (hndD : SlotNonDup c metas signers jd hjd) (hndD' : SlotNonDup c metas signers jd' hjd')
    (h0 : Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok (n, accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd, ix1, p1) (serializeTx c metas signers ix progId))
    (h0' : Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok (n', accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd', ix2, p2) (serializeTx c metas signers ix progId))
    {k : Pubkey} (hEq : (metas[jd]'hjd).key = k) : (metas[jd']'hjd').key = k := by
  have hE := h0.symm.trans h0'; injection hE with hT; have hP : accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd' = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd := (congrArg (fun t => t.2.1) hT).symm
  rw [← (slotInfo c metas signers ix progId hB hjd' hndD').2.2.2.1, hP, (slotInfo c metas signers ix progId hB hjd hndD).2.2.2.1]; exact hEq

private theorem parseStrict7_slots {h} (hB : AgaveTxBounds c metas signers ix) {n : UInt64} {ix0 ix' : LeanSVM.ByteSlice} {p0 pid' : Ptr}
    {jd : Nat} (hjd : jd < metas.length) (hndD : SlotNonDup c metas signers jd hjd) {k : Pubkey} (hDexEq : (metas[jd]'hjd).key = k)
    (h0 : Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok (n, accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd, ix0, p0) (serializeTx c metas signers ix progId))
    {a0 a1 a2 a3 a4 a5 a6 : AccountView}
    (hP : parseStrict7 ACC_MEM_LO PErr.aliasedAccounts { serializeTx c metas signers ix progId with cpiHandler := h } =
      .ok (a0, a1, a2, a3, a4, a5, a6, ix', pid') { serializeTx c metas signers ix progId with cpiHandler := h }) :
    parseStrict7 ACC_MEM_LO PErr.aliasedAccounts (serializeTx c metas signers ix progId) = .ok (a0, a1, a2, a3, a4, a5, a6, ix', pid') (serializeTx c metas signers ix progId) ∧
    ∃ j0 hj0, a0 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j0 ∧ SlotNonDup c metas signers j0 hj0 ∧ (metas[j0]'hj0).key = k ∧
    ∃ j1 hj1, a1 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j1 ∧ SlotNonDup c metas signers j1 hj1 ∧
    ∃ j2 hj2, a2 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j2 ∧ SlotNonDup c metas signers j2 hj2 ∧
    ∃ j3 hj3, a3 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j3 ∧ SlotNonDup c metas signers j3 hj3 ∧
    ∃ j4 hj4, a4 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j4 ∧ SlotNonDup c metas signers j4 hj4 ∧
    ∃ j5 hj5, a5 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j5 ∧ SlotNonDup c metas signers j5 hj5 ∧
    ∃ j6 hj6, a6 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j6 ∧ SlotNonDup c metas signers j6 hj6 := by
  have hEq : parseStrict7 ACC_MEM_LO PErr.aliasedAccounts (serializeTx c metas signers ix progId) =
      .ok (a0, a1, a2, a3, a4, a5, a6, ix', pid') (serializeTx c metas signers ix progId) := by
    have hC := (ChainOpFrames.cfs_parseStrict7 (R := fun _ => False) ACC_MEM_LO PErr.aliasedAccounts).1 defaultCpiHandler _ _ _ hP
    rwa [with_cpi_default (serializeTx_resets_runtime c metas signers ix progId).2.2.1] at hC
  obtain ⟨n', h0', r0, r1, r2, r3, r4, r5, r6⟩ := UserSecurity.parseStrict7_reach hEq; have ⟨d0, d1, d2, d3, d4, d5, d6⟩ := parseStrict7_nonDup hEq
  obtain ⟨j0, hj0, e0, n0⟩ := sIdx hB h0' r0 d0; obtain ⟨j1, hj1, e1, n1⟩ := sIdx hB h0' r1 d1; obtain ⟨j2, hj2, e2, n2⟩ := sIdx hB h0' r2 d2
  obtain ⟨j3, hj3, e3, n3⟩ := sIdx hB h0' r3 d3; obtain ⟨j4, hj4, e4, n4⟩ := sIdx hB h0' r4 d4; obtain ⟨j5, hj5, e5, n5⟩ := sIdx hB h0' r5 d5
  obtain ⟨j6, hj6, e6, n6⟩ := sIdx hB h0' r6 d6; subst e0
  exact ⟨hEq, j0, hj0, rfl, n0, dex_key_eq_of_parseIxOnly hB hjd hj0 hndD n0 h0 h0' hDexEq,
    j1, hj1, e1, n1, j2, hj2, e2, n2, j3, hj3, e3, n3, j4, hj4, e4, n4, j5, hj5, e5, n5, j6, hj6, e6, n6⟩

private theorem accPtr_ne_of_idx_ne (hB : AgaveTxBounds c metas signers ix) {j k : Nat} (hj : j < metas.length) (hk : k < metas.length)
    (hne : j ≠ k) (hndJ : SlotNonDup c metas signers j hj) (hndK : SlotNonDup c metas signers k hk) :
    accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) k := fun h => by
  have h1 := (slotInfo c metas signers ix Pubkey.zero hB hj hndJ).2.2.2.1; rw [h, (slotInfo c metas signers ix Pubkey.zero hB hk hndK).2.2.2.1] at h1
  exact txAccSpecs_nonDup_key_ne c metas signers hj hk hne hndJ hndK h1.symm

private theorem slot_key_ne_of_size {j : Nat} (hj : j < metas.length) {k : Pubkey} {old : ChainAcct} (hOld : c.accts k = some old)
    {sz : Nat} (hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = sz) (hNe : old.data.size ≠ sz) : (metas[j]'hj).key ≠ k := fun hk => by
  have : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hk, hOld]
  rw [this] at hSz; exact hNe hSz

private theorem foreign_pfl_ne_pKey (hB : AgaveTxBounds c metas signers ix) {u pKey : Pubkey} (hUsr0 : ChainIdleUserOk df u pKey c)
    {jd jp : Nat} (hjd : jd < metas.length) (hjp : jp < metas.length) (hndD : SlotNonDup c metas signers jd hjd) (hndP : SlotNonDup c metas signers jp hjp)
    (hDexNe : (metas[jd]'hjd).key ≠ df.dexKey)
    (hPflDex : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + PflOff.dex) =
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))) :
    (metas[jp]'hjp).key ≠ pKey := fun h => by
  obtain ⟨pA, hPAcc, _, hPSz0, _, hPDex, _, _, _⟩ := hUsr0
  have hOrP : c.acctOrEmpty (metas[jp]'hjp).key = pA := by unfold Chain.acctOrEmpty; rw [h, hPAcc]
  have hPD := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjp hndP PflOff.dex.toNat (by rw [hOrP, hPSz0]; decide)
  rw [hOrP, show UInt64.ofNat PflOff.dex.toNat = PflOff.dex from rfl] at hPD
  exact hDexNe ((slotInfo c metas signers ix df.percProgId hB hjd hndD).2.2.2.1.symm.trans (hPflDex.symm.trans (hPD.trans hPDex)))

private theorem genFrame_2data_2spl_unch (hB : AgaveTxBounds c metas signers ix)
    {j1 j2 jt1 jt2 : Nat} (hj1 : j1 < metas.length) (hj2 : j2 < metas.length) (hjt1 : jt1 < metas.length) (hjt2 : jt2 < metas.length)
    (hnd1 : SlotNonDup c metas signers j1 hj1) (hnd2 : SlotNonDup c metas signers j2 hj2) (hndt1 : SlotNonDup c metas signers jt1 hjt1) (hndt2 : SlotNonDup c metas signers jt2 hjt2)
    {sz1 sz2 : Nat} (hSz1 : (c.acctOrEmpty (metas[j1]'hj1).key).data.size = sz1) (hSz2 : (c.acctOrEmpty (metas[j2]'hj2).key).data.size = sz2)
    (hGenFrame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j1)) sz1 x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j2)) sz2 x →
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt1) 253 x →
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt2) 253 x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    AllHdrUnch c metas signers ix df.percProgId sPost jt1 jt2 ∧ AllUnch4 c metas signers ix df.percProgId sPost j1 j2 jt1 jt2 ∧ All253Unch c metas signers ix df.percProgId sPost j1 j2 jt1 jt2 := by
  have sd := @slot_disj_other_nonDup c metas signers ix df.percProgId hB
  have hNotD : ∀ {i k : Nat} (hi : i < metas.length) (hk : k < metas.length), i ≠ k → SlotNonDup c metas signers i hi → SlotNonDup c metas signers k hk →
      ∀ {sz}, (c.acctOrEmpty (metas[k]'hk).key).data.size = sz → ∀ (x : UInt64),
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat ≤ x.toNat → x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) sz x := fun {_ _} hi hk hne hni hnk {_} hsz x h1 h2 => by
    have h := (sd hi hk hne hni hnk x h1 h2).1; rwa [hsz] at h
  have hHdr : AllHdrUnch c metas signers ix df.percProgId sPost jt1 jt2 := fun j hj hnd h3 h4 => by
    have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx => by
      have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x hx
      exact hGenFrame x hb.1
        (if h : j = j1 then by subst h; rw [← hSz1]; exact hb.2.2.2.1 else hNotD hj hj1 h hnd hnd1 hSz1 x (by omega) (by omega))
        (if h : j = j2 then by subst h; rw [← hSz2]; exact hb.2.2.2.1 else hNotD hj hj2 h hnd hnd2 hSz2 x (by omega) (by omega))
        (sd hj hjt1 h3 hnd hndt1 x (by omega) (by omega)).2.2.1 (sd hj hjt2 h4 hnd hndt2 x (by omega) (by omega)).2.2.1
    exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
  refine ⟨hHdr, fun j hj hnd h1 h2 h3 h4 => ⟨hHdr j hj hnd h3 h4, fun x hx => ?_⟩, fun j hj hnd hSz165 h1 h2 h3 h4 x hx => ?_⟩
  · have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx
    exact hGenFrame x hb.1 (hNotD hj hj1 h1 hnd hnd1 hSz1 x (by omega) (by omega)) (hNotD hj hj2 h2 hnd hnd2 hSz2 x (by omega) (by omega))
      (sd hj hjt1 h3 hnd hndt1 x (by omega) (by omega)).2.2.1 (sd hj hjt2 h4 hnd hndt2 x (by omega) (by omega)).2.2.1
  · have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; rw [hSz165] at hI; unfold inSpanNat at hx
    exact hGenFrame x (by omega) (hNotD hj hj1 h1 hnd hnd1 hSz1 x (by omega) (by rw [hSz165]; omega)) (hNotD hj hj2 h2 hnd hnd2 hSz2 x (by omega) (by rw [hSz165]; omega))
      (sd hj hjt1 h3 hnd hndt1 x (by omega) (by rw [hSz165]; omega)).2.2.1 (sd hj hjt2 h4 hnd hndt2 x (by omega) (by rw [hSz165]; omega)).2.2.1

private theorem perc_acct_unch_of_2data_2spl (hB : AgaveTxBounds c metas signers ix) {j1 j2 jt1 jt2 : Nat} (hj1 : j1 < metas.length) (hj2 : j2 < metas.length)
    (hOwnT1 : SplOwnPre c metas signers ix df.percProgId jt1) (hOwnT2 : SplOwnPre c metas signers ix df.percProgId jt2)
    (hUnch4 : AllUnch4 c metas signers ix df.percProgId sPost j1 j2 jt1 jt2)
    {k : Pubkey} {old : ChainAcct} (hOld : c.accts k = some old) (hOwn : old.owner = df.percProgId) (hNe1 : (metas[j1]'hj1).key ≠ k) (hNe2 : (metas[j2]'hj2).key ≠ k) :
    ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := by
  obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k old hB hOld fun j hj hkj hnd => by
    have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
    have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
    have ⟨⟨a1, a2⟩, a3⟩ := hUnch4 j hj hnd (fun h => by subst h; exact hNe1 hkj) (fun h => by subst h; exact hNe2 hkj)
      (fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hOwn)).symm.trans hOwnT1))
      (fun h => by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hOwn)).symm.trans hOwnT2))
    exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx)⟩
  exact ⟨a', hA', hO, hD⟩

private theorem mkt_unch_2data_2spl (hB : AgaveTxBounds c metas signers ix) {mKey : Pubkey} (hMkt0 : ChainMktInsOk df mKey c)
    {j1 j2 jt1 jt2 : Nat} (hj1 : j1 < metas.length) (hj2 : j2 < metas.length)
    (hOwnT1 : SplOwnPre c metas signers ix df.percProgId jt1) (hOwnT2 : SplOwnPre c metas signers ix df.percProgId jt2)
    (hUnch4 : AllUnch4 c metas signers ix df.percProgId sPost j1 j2 jt1 jt2)
    (hNe1 : (c.acctOrEmpty (metas[j1]'hj1).key).data.size ≠ MktOff.size.toNat ∨ (metas[j1]'hj1).key ≠ mKey)
    (hNe2 : (c.acctOrEmpty (metas[j2]'hj2).key).data.size ≠ MktOff.size.toNat ∨ (metas[j2]'hj2).key ≠ mKey) :
    ChainMktInsOk df mKey (commitTx c metas signers sPost) ∧
    chainMktInsurance c mKey * chainMktTotalInsShares (commitTx c metas signers sPost) mKey ≤ chainMktInsurance (commitTx c metas signers sPost) mKey * chainMktTotalInsShares c mKey :=
  chainMktIns_of_unchanged (c' := commitTx c metas signers sPost) hMkt0 fun old h => by
    obtain ⟨_, hMA, hMO, hMS, _⟩ := hMkt0; rw [hMA] at h; cases h
    exact perc_acct_unch_of_2data_2spl hB hj1 hj2 hOwnT1 hOwnT2 hUnch4 hMA hMO
      (hNe1.elim (fun hs => slot_key_ne_of_size hj1 hMA rfl (by rw [hMS]; exact hs.symm)) id) (hNe2.elim (fun hs => slot_key_ne_of_size hj2 hMA rfl (by rw [hMS]; exact hs.symm)) id)

private theorem rec_unch_2data_2spl (hB : AgaveTxBounds c metas signers ix) {u mKey rKey : Pubkey} (hRec0 : ChainInsReceiptOk df u mKey rKey c)
    {j1 j2 jt1 jt2 : Nat} (hj1 : j1 < metas.length) (hj2 : j2 < metas.length)
    (hOwnT1 : SplOwnPre c metas signers ix df.percProgId jt1) (hOwnT2 : SplOwnPre c metas signers ix df.percProgId jt2)
    (hUnch4 : AllUnch4 c metas signers ix df.percProgId sPost j1 j2 jt1 jt2)
    (hNe1 : (c.acctOrEmpty (metas[j1]'hj1).key).data.size ≠ InsOff.size.toNat) (hNe2 : (c.acctOrEmpty (metas[j2]'hj2).key).data.size ≠ InsOff.size.toNat) :
    ChainInsReceiptOk df u mKey rKey (commitTx c metas signers sPost) ∧ chainInsReceiptShares (commitTx c metas signers sPost) rKey = chainInsReceiptShares c rKey :=
  chainInsReceipt_of_unchanged (c' := commitTx c metas signers sPost) hRec0 fun old h => by
    obtain ⟨_, hRA, hRO, hRS, _⟩ := hRec0; rw [hRA] at h; cases h
    exact perc_acct_unch_of_2data_2spl hB hj1 hj2 hOwnT1 hOwnT2 hUnch4 hRA hRO
      (slot_key_ne_of_size hj1 hRA rfl (by rw [hRS]; exact hNe1.symm)) (slot_key_ne_of_size hj2 hRA rfl (by rw [hRS]; exact hNe2.symm))

private theorem usr_unch_2data_2spl (hB : AgaveTxBounds c metas signers ix) {u pKey : Pubkey} (hUsr0 : ChainIdleUserOk df u pKey c)
    {j1 j2 jt1 jt2 : Nat} (hj1 : j1 < metas.length) (hj2 : j2 < metas.length)
    (hOwnT1 : SplOwnPre c metas signers ix df.percProgId jt1) (hOwnT2 : SplOwnPre c metas signers ix df.percProgId jt2)
    (hUnch4 : AllUnch4 c metas signers ix df.percProgId sPost j1 j2 jt1 jt2)
    (hNe1 : (c.acctOrEmpty (metas[j1]'hj1).key).data.size ≠ PflOff.size.toNat ∨ (metas[j1]'hj1).key ≠ pKey)
    (hNe2 : (c.acctOrEmpty (metas[j2]'hj2).key).data.size ≠ PflOff.size.toNat ∨ (metas[j2]'hj2).key ≠ pKey) :
    ChainIdleUserOk df u pKey (commitTx c metas signers sPost) ∧ chainPflCapital c pKey ≤ chainPflCapital (commitTx c metas signers sPost) pKey :=
  chainIdleUser_of_unchanged (c' := commitTx c metas signers sPost) hUsr0 fun old h => by
    obtain ⟨_, hPA, hPO, hPS, _⟩ := hUsr0; rw [hPA] at h; cases h
    exact perc_acct_unch_of_2data_2spl hB hj1 hj2 hOwnT1 hOwnT2 hUnch4 hPA hPO
      (hNe1.elim (fun hs => slot_key_ne_of_size hj1 hPA rfl (by rw [hPS]; exact hs.symm)) id) (hNe2.elim (fun hs => slot_key_ne_of_size hj2 hPA rfl (by rw [hPS]; exact hs.symm)) id)

private theorem rewBps_of_2data_2spl (hB : AgaveTxBounds c metas signers ix) (hRew0 : ChainDexMktRewBpsLe df c)
    {j1 j2 jt1 jt2 : Nat} (hj1 : j1 < metas.length) (hj2 : j2 < metas.length)
    (hSz1Ne : (c.acctOrEmpty (metas[j1]'hj1).key).data.size ≠ MktOff.size.toNat) (hSz2Ne : (c.acctOrEmpty (metas[j2]'hj2).key).data.size ≠ MktOff.size.toNat)
    (hOwnT1 : LeanSVM.Verify.readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt1)) = splTokenProgId)
    (hOwnT2 : LeanSVM.Verify.readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt2)) = splTokenProgId)
    (hHdr : AllHdrUnch c metas signers ix df.percProgId sPost jt1 jt2) (hUnch4 : AllUnch4 c metas signers ix df.percProgId sPost j1 j2 jt1 jt2) :
    ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
  commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hRew0 fun k j hj hkj hnd _ hOwn hSz hMag => by
    by_cases hT1 : j = jt1; · subst hT1; exact (spl_slot_not_perc_mkt df c metas signers sPost hj hOwnT1 hOwn).elim
    by_cases hT2 : j = jt2; · subst hT2; exact (spl_slot_not_perc_mkt df c metas signers sPost hj hOwnT2 hOwn).elim
    by_cases h1 : j = j1; · subst h1; exact (slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd (hHdr j hj hnd hT1 hT2).2 hSz1Ne hSz).elim
    by_cases h2 : j = j2; · subst h2; exact (slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd (hHdr j hj hnd hT1 hT2).2 hSz2Ne hSz).elim
    have ⟨⟨hO, hL⟩, hD⟩ := hUnch4 j hj hnd h1 h2 hT1 hT2
    exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hRew0 k j hj hkj hnd ⟨hO, hL, fun x hx => hD x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag

private theorem commitTx_dex_foreign_2data_2spl (hB : AgaveTxBounds c metas signers ix) (hDex0 : ChainDexConserved df c)
    {j1 j2 jtSrc jtDst : Nat} (hj1 : j1 < metas.length) (hj2 : j2 < metas.length) (hjtSrc : jtSrc < metas.length)
    (hnd1 : SlotNonDup c metas signers j1 hj1) (hnd2 : SlotNonDup c metas signers j2 hj2)
    (hSz1Ne : (c.acctOrEmpty (metas[j1]'hj1).key).data.size ≠ 165) (hSz2Ne : (c.acctOrEmpty (metas[j2]'hj2).key).data.size ≠ 165)
    (hDexNe1 : (metas[j1]'hj1).key ≠ df.dexKey) (hDexNe2 : (c.acctOrEmpty (metas[j2]'hj2).key).data.size ≠ DexOff.size.toNat ∨ (metas[j2]'hj2).key ≠ df.dexKey)
    (hSrcNeV : (metas[jtSrc]'hjtSrc).key ≠ df.vaultTokKey)
    (hOwnSrc : SplOwnPre c metas signers ix df.percProgId jtSrc) (hOwnDst : SplOwnPre c metas signers ix df.percProgId jtDst)
    (hUnch4 : AllUnch4 c metas signers ix df.percProgId sPost j1 j2 jtSrc jtDst) (hAll253 : All253Unch c metas signers ix df.percProgId sPost j1 j2 jtSrc jtDst)
    (hDstCredit : (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jtDst) + 109) = 0 →
      accPtr ACC_MEM_LO (txAccSpecs c metas signers) jtDst ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) j1 →
      accPtr ACC_MEM_LO (txAccSpecs c metas signers) jtDst ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) j2 →
      UserSecurity.splBalance (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jtDst) ≤
        UserSecurity.splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jtDst) ∧
      ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jtDst) 253 x →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jtDst) + 64) 8 x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    ChainDexConserved df (commitTx c metas signers sPost) := by
  apply commitTx_dex_of_unchanged_and_spl_credit df c metas signers ix sPost hB hDex0
  · intro old hOld; obtain ⟨_, _, _, hDA, _, hDO, hDS, _⟩ := hDex0; rw [hDA] at hOld; cases hOld
    exact perc_acct_unch_of_2data_2spl hB hj1 hj2 hOwnSrc hOwnDst hUnch4 hDA hDO hDexNe1 (hDexNe2.elim (fun hsz => slot_key_ne_of_size hj2 hDA rfl (by rw [hDS]; exact hsz.symm)) id)
  · intro j hj hkj hnd
    obtain ⟨_, vA, _, _, hVAcc, _, _, _, _, hVInit, _, _, hVNat, _, _⟩ := hDex0
    have hOr : c.acctOrEmpty (metas[j]'hj).key = vA := by unfold Chain.acctOrEmpty; rw [hkj, hVAcc]
    have hSz165 : (c.acctOrEmpty (metas[j]'hj).key).data.size = 165 := by rw [hOr]; exact hVInit.2.1
    have hNe1 : j ≠ j1 := fun h => by subst h; exact hSz1Ne hSz165
    have hNe2 : j ≠ j2 := fun h => by subst h; exact hSz2Ne hSz165
    have hNeSrc : j ≠ jtSrc := fun h => by subst h; exact hSrcNeV hkj
    by_cases hEqDst : j = jtDst
    · subst hEqDst
      have hNat0 := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd 109 (by rw [hSz165]; decide)
      rw [hOr, show UInt64.ofNat 109 = (109 : UInt64) from rfl] at hNat0
      exact hDstCredit (hNat0.trans hVNat) (accPtr_ne_of_idx_ne hB hj hj1 hNe1 hnd hnd1) (accPtr_ne_of_idx_ne hB hj hj2 hNe2 hnd hnd2)
    · have hAll := hAll253 j hj hnd hSz165 hNe1 hNe2 hNeSrc hEqDst
      have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; rw [hSz165] at hI
      have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
      have h64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 64 := by
        rw [u64_add_toNat_noWrap (by rw [hPD]; have : (64 : UInt64).toNat = 64 := rfl; omega), hPD]; rfl
      refine ⟨?_, fun x hx _ => hAll x hx⟩
      unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF
      rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := serializeTx c metas signers ix df.percProgId) (by rw [h64]; omega)
        fun x hx => hAll x (by unfold inSpan at hx; unfold inSpanNat; rw [h64] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)]
      exact Nat.le_refl _

private theorem real_dex_of_field_frame (hB : AgaveTxBounds c metas signers ix) (hDex0 : ChainDexConserved df c)
    {jd jv : Nat} (hjd : jd < metas.length) (hjv : jv < metas.length) (hndD : SlotNonDup c metas signers jd hjd) (hndV : SlotNonDup c metas signers jv hjv)
    (hDexEq : (metas[jd]'hjd).key = df.dexKey) (hVpKey : (metas[jv]'hjv).key = df.vaultTokKey) (hVSz : (c.acctOrEmpty (metas[jv]'hjv).key).data.size = 165)
    (hDWrtM : (serializeTx c metas signers ix df.percProgId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd + ABI.accIsWritableOffset) ≠ 0)
    (hWrtVOrLe : metaIsWritable metas df.vaultTokKey ∨
      (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat ≤
      ((serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat)
    (hDMag' : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.magic) = (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.magic))
    (hDVp' : UserSecurity.readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultPda) = UserSecurity.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultPda))
    (hBal : UserSecurity.dexFiveSum (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) =
        ((serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat →
      ((serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat ≤
        UserSecurity.splBalance (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) →
      UserSecurity.dexFiveSum sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) = (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat ∧
      (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat ≤ UserSecurity.splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv))
    (hByNotField : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + 64) 8 x →
      (∀ (k : Nat) (hk : k < metas.length), SlotNonDup c metas signers k hk → k ≠ jv → ∀ (off len : UInt64), off.toNat + len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
        ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + off) len x) →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    (∀ j hj, SlotNonDup c metas signers j hj → SlotHdrUnch c metas signers ix df.percProgId sPost j) ∧ ChainDexConserved df (commitTx c metas signers sPost) := by
  have hHdrAll : ∀ j hj, SlotNonDup c metas signers j hj → SlotHdrUnch c metas signers ix df.percProgId sPost j := fun j hj hnd => by
    have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx =>
      hByNotField x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x hx).1
        (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjv hnd hndV hx 64 8 (by rw [hVSz]; decide))
        (fun _ hk hndK _ off len hfit => slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hk hnd hndK hx off len hfit)
    exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
  have hVNonAmt : ∀ x : UInt64, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) 165 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + 64) 8 x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx hNot64 => by
    have hxV : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) (c.acctOrEmpty (metas[jv]'hjv).key).data.size x := by rw [hVSz]; exact hx
    exact hByNotField x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hjv hndV).2 x hxV).1 hNot64
      (fun _ hk hndK hne off len hfit => slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hjv hk hne.symm hndV hndK hxV off len hfit)
  have ⟨hF, hBk⟩ := dex_pre_fiveSum_and_backed df c metas signers ix hB hDex0 hjd hjv hndD hndV hDexEq hVpKey
  exact ⟨hHdrAll, commitTx_dex_vault_pair_conserved df c metas signers ix sPost hB hDex0 hjd hjv hndD hndV hDexEq hVpKey
    (by rw [← hDexEq]; exact metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hjd hndD hDWrtM)
    hWrtVOrLe (hHdrAll jd hjd hndD) (hHdrAll jv hjv hndV) hVNonAmt hDMag' hDVp' (hBal hF hBk)⟩

private theorem idle_user_unch_of_field_frame (hB : AgaveTxBounds c metas signers ix) {u pKey : Pubkey} (hUsr0 : ChainIdleUserOk df u pKey c)
    (hHdrAll : ∀ j hj, SlotNonDup c metas signers j hj → SlotHdrUnch c metas signers ix df.percProgId sPost j)
    (hDataUnch : ∀ j hj, SlotNonDup c metas signers j hj → (metas[j]'hj).key = pKey → (c.acctOrEmpty (metas[j]'hj).key).data.size = PflOff.size.toNat →
      ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → (∀ (k : Nat) (hk : k < metas.length), SlotNonDup c metas signers k hk → j ≠ k →
        ∀ (off len : UInt64), off.toNat + len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size →
        ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + off) len x) →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    ChainIdleUserOk df u pKey (commitTx c metas signers sPost) ∧ chainPflCapital c pKey ≤ chainPflCapital (commitTx c metas signers sPost) pKey :=
  chainIdleUser_of_unchanged (c' := commitTx c metas signers sPost) hUsr0 fun old hOld => by
    obtain ⟨_, hPA0, _, hPSz0, _⟩ := hUsr0; rw [hPA0] at hOld; cases hOld
    obtain ⟨pA', hP', hPO, hPD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost pKey old hB hPA0 fun j hj hkj hnd => by
      have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hPA0]
      have ⟨hO, hL⟩ := hHdrAll j hj hnd; refine ⟨hO, hL, fun x hx => ?_⟩
      have hxP : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by rw [hOr]; exact hx
      exact hDataUnch j hj hnd hkj (by rw [hOr]; exact hPSz0) x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hxP).1
        (fun _ hk hndK hne off len hfit => slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hk hne hnd hndK hxP off len hfit)
    exact ⟨pA', hP', hPO, hPD⟩

end

/-! SECTION 2: OP 6 (`DepositCollateral`) & OP 7 (`WithdrawCollateral`) -/

private theorem op6_dex_and_vault_writable {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler) (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input) (hCall : Program.handleDepositCollateral input s = .ok () s') :
    ∃ (dex pfl owner ownerTok mint vaultPda tokProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict7 input PErr.aliasedAccounts s = .ok (dex, pfl, owner, ownerTok, mint, vaultPda, tokProg, ix, progId) s ∧
      s.mem (dex + ABI.accIsWritableOffset) ≠ 0 ∧ s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0 := by
  unfold Program.handleDepositCollateral at hCall
  obtain ⟨⟨dex, pfl, owner, ownerTok, mint, vaultPda, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseStrict7_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨hDWrt, _⟩ := requireWritable_mem_ne_zero h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have _ := UserSecurity.requireWritable_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨_, hTokK, _, _⟩ := UserSecurity.checkDexVaultAndMint_ok_pure h8; subst s8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨_, _⟩ := UserSecurity.requireKeyNe_ok_pure h9; subst s9
  obtain ⟨amt, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h10; subst s10
  obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; have ⟨_, _⟩ := UserSecurity.require_ok_elim h11; subst s11
  obtain ⟨dec, s12, h12, k12⟩ := bind_ok_elim k11; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h12; subst s12
  obtain ⟨_, sX, hX, _⟩ := bind_ok_elim k12
  obtain ⟨n, hP0, _, _, hROwn, hROT, hRMint, hRVp, hRTok⟩ := UserSecurity.parseStrict7_reach h0; have ⟨_, _, ndOwn, ndOT, ndMint, ndVp, ndTok⟩ := parseStrict7_nonDup h0
  have ⟨hOwnLo, hOwnHi⟩ := (hWf n dex ix progId hP0).1 owner hROwn ndOwn; have ⟨hOTLo, hOTHi⟩ := (hWf n dex ix progId hP0).1 ownerTok hROT ndOT
  have ⟨hMintLo, hMintHi⟩ := (hWf n dex ix progId hP0).1 mint hRMint ndMint; have ⟨hVpLo, hVpHi⟩ := (hWf n dex ix progId hP0).1 vaultPda hRVp ndVp
  have ⟨hTokLo, hTokHi⟩ := (hWf n dex ix progId hP0).1 tokProg hRTok ndTok
  exact ⟨dex, pfl, owner, ownerTok, mint, vaultPda, tokProg, ix, progId, h0, hDWrt,
    defaultCpi_tokenTransferChecked_dst_writable tokProg ownerTok mint vaultPda owner amt dec s sX hCpi (by omega) hSpHi
      hTokLo (by omega) hOTLo (by omega) hMintLo (by omega) hVpLo (by omega) hOwnLo (by omega) (congrArg (fun k => (⟨k.w0, k.w1, k.w2, k.w3⟩ : Pubkey)) hTokK) hX⟩

/-- **Op 6 (`DepositCollateral`)** on `serializeTx` → `commitTx` under `defaultCpiHandler`. -/
theorem targetTx_op6_ok
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleDepositCollateral ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId; have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨n, dex, pfl, owner, ownerTok, vaultPda, ixS, progPtr, h0, hRD, hRP, hRO, hROT, hRV,
    ndD, ndP, ndO, ndOT, ndV, hOSig, hDLen, hPLen, hPflDex, hVpLink, hOTOwnPre, hVpOwnPre, hOTOwnPost, hVpOwnPost, hOTAuth, hSwap, hGenFrame, hVpCredit⟩ :=
    op6_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, hndD⟩ := sIdx hB h0 hRD ndD; obtain ⟨jp, hjp, rfl, hndP⟩ := sIdx hB h0 hRP ndP
  obtain ⟨jo, hjo, rfl, hndO⟩ := sIdx hB h0 hRO ndO; obtain ⟨jot, hjot, rfl, hndOT⟩ := sIdx hB h0 hROT ndOT; obtain ⟨jv, hjv, rfl, hndV⟩ := sIdx hB h0 hRV ndV
  have hDSz := szEq hB hjd hndD hDLen; have hPSz := szEq hB hjp hndP hPLen; obtain ⟨hDex0, hUsr0, hMkt0, hRec0, hRew0⟩ := hInv
  have ⟨hHdrUnch, hUnch4, hAll253⟩ := genFrame_2data_2spl_unch (df := df) hB hjd hjp hjot hjv hndD hndP hndOT hndV hDSz hPSz hGenFrame
  have hRewOut := rewBps_of_2data_2spl hB hRew0 hjd hjp (by rw [hDSz]; decide) (by rw [hPSz]; decide) hOTOwnPost hVpOwnPost hHdrUnch hUnch4
  have ⟨hMktPost, hNav⟩ := mkt_unch_2data_2spl hB hMkt0 hjd hjp hOTOwnPre hVpOwnPre hUnch4 (Or.inl (by rw [hDSz]; decide)) (Or.inl (by rw [hPSz]; decide))
  have ⟨hRecPost, hRecShEq⟩ := rec_unch_2data_2spl hB hRec0 hjd hjp hOTOwnPre hVpOwnPre hUnch4 (by rw [hDSz]; decide) (by rw [hPSz]; decide)
  by_cases hDexEq : (metas[jd]'hjd).key = df.dexKey
  · -- BRANCH A: Real DEX `df.dexKey`
    obtain ⟨_, _, hVpNat0, _, _⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex0 hjd hjv hndD hndV hDexEq hVpLink
    obtain ⟨dex', pfl', own', ot', mint', vp', tp', ix', pid', amt, hP7, _, _, hDLen', _, _, hPLen', _, _, _, hVpLink', hOTNeVpK, _, ⟨_, hOTSZ⟩, ⟨_, hVpSZ⟩, _, hBody⟩ :=
      UserSecurity.compiled_op6_depositCollateral_spec (safeSplLaw df.dexKey df.vaultPdaKey) (hSwap df.dexKey df.vaultPdaKey hVpNat0)
    rw [readU64_with_cpi] at hDLen' hPLen' hOTSZ hVpSZ; simp only [user_readPubkey_with_cpi] at hVpLink' hOTNeVpK
    obtain ⟨hEqP7, jd', hjd', rfl, hndD', hDexEq', jp', hjp', rfl, hndP', _, _, rfl, _, jot', hjot', rfl, hndOT', _, _, rfl, _, jv', hjv', rfl, hndV', _, _, rfl, _⟩ :=
      parseStrict7_slots hB hjd hndD hDexEq h0 hP7
    obtain ⟨_, _, _, _, _, _, _, _, _, hP7b, hDWrtM, hVpWrtM⟩ := op6_dex_and_vault_writable hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
    rw [hEqP7] at hP7b; cases hP7b
    have hDSz' := szEq hB hjd' hndD' hDLen'; have hPSz' := szEq hB hjp' hndP' hPLen'; have hOTSz' := szEq hB hjot' hndOT' hOTSZ; have hVSz' := szEq hB hjv' hndV' hVpSZ
    obtain ⟨hVpKey', _, _, _, _⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex0 hjd' hjv' hndD' hndV' hDexEq' (readPubkey_eq_of_user hVpLink')
    have hDNeP := idx_ne_of_sz hDSz' hPSz' (by decide); have hDNeV := idx_ne_of_sz hDSz' hVSz' (by decide); have hDNeOT := idx_ne_of_sz hDSz' hOTSz' (by decide)
    have hPNeV := idx_ne_of_sz hPSz' hVSz' (by decide); have hPNeOT := idx_ne_of_sz hPSz' hOTSz' (by decide); have hOTNeV : jot' ≠ jv' := fun h => by subst h; exact hOTNeVpK rfl
    obtain ⟨hSpl', hVb', _, hPflCap', hFive', _, _, _, _, hDMag', _, hDVp', _, hPflMeta', hFrame'⟩ :=
      hBody (vab hB hjd' hndD' DexOff.size (by rw [hDSz']; decide)) (vab hB hjp' hndP' PflOff.size (by rw [hPSz']; decide))
        (vab hB hjv' hndV' UserSecurity.SPL_TOKEN_SIZE (by rw [hVSz']; decide)) (vab hB hjot' hndOT' UserSecurity.SPL_TOKEN_SIZE (by rw [hOTSz']; decide))
        (dpj hB hjd' hjp' hDNeP hndD' hndP' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hPSz'.symm)) (dpj hB hjd' hjv' hDNeV hndD' hndV' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hVSz'.symm))
        (dpj hB hjd' hjot' hDNeOT hndD' hndOT' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hOTSz'.symm))
        (dpj hB hjp' hjv' hPNeV hndP' hndV' (Nat.le_of_eq hPSz'.symm) (Nat.le_of_eq hVSz'.symm)) (dpj hB hjp' hjot' hPNeOT hndP' hndOT' (Nat.le_of_eq hPSz'.symm) (Nat.le_of_eq hOTSz'.symm))
    unfold UserSecurity.PflMetaEq at hPflMeta'
    simp only [readU64_with_cpi, readU32_with_cpi, user_readPubkey_with_cpi, user_splBalance_with_cpi, dexFiveSum_with_cpi, pflCap_with_cpi] at hSpl' hVb' hPflCap' hFive' hDMag' hDVp' hPflMeta' hFrame'
    have ⟨hHdrAll, hDexPost⟩ := real_dex_of_field_frame hB hDex0 hjd' hjv' hndD' hndV' hDexEq' hVpKey' hVSz' hDWrtM
      (Or.inl (by rw [← hVpKey']; exact metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hjv' hndV' hVpWrtM))
      hDMag' hDVp' (fun hF hBk => ⟨by rw [hFive', hVb', hF], by rw [hVb', hSpl']; omega⟩) fun x hx hNotV hNF =>
        hFrame' x hx (hNF jd' hjd' hndD' hDNeV DexOff.vaultBalance 8 (by rw [hDSz']; decide)) (hNF jd' hjd' hndD' hDNeV DexOff.totalCapital 8 (by rw [hDSz']; decide))
          (hNF jp' hjp' hndP' hPNeV PflOff.capital 8 (by rw [hPSz']; decide)) hNotV
          (hNF jot' hjot' hndOT' hOTNeV UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hOTSz']; decide)) (Or.inr (hNF jot' hjot' hndOT' hOTNeV 72 57 (by rw [hOTSz']; decide)))
    have ⟨hUsrPost, hCapLe⟩ : ChainIdleUserOk df u pKey (commitTx c metas signers sPost) ∧ chainPflCapital c pKey ≤ chainPflCapital (commitTx c metas signers sPost) pKey := by
      by_cases hHitP : (metas[jp']'hjp').key = pKey
      · by_cases hWrtP : metaIsWritable metas pKey
        · obtain ⟨pA, hPAcc, hPOwn, hPSz0, hPMag, hPDex, hPOwner, hPMCtx, hPLegs⟩ := hUsr0
          obtain ⟨pA', hP', hPO, hPSzPost, _, hPByte, _, hPU32, hPU64, hPPk⟩ :=
            commitTx_writable_slot_read c metas signers ix df.percProgId sPost pKey pA hB hPAcc jp' hjp' hHitP hndP' hWrtP (hHdrAll jp' hjp' hndP').1 (hHdrAll jp' hjp' hndP').2
          have hOrP : c.acctOrEmpty (metas[jp']'hjp').key = pA := by unfold Chain.acctOrEmpty; rw [hHitP, hPAcc]
          have hIp' := slotInfo c metas signers ix df.percProgId hB hjp' hndP'; rw [hOrP, hPSz0] at hIp'
          have h976 : PflOff.size.toNat = 976 := rfl; have hPDp' := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') (by omega)
          have hCapPtr : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') + PflOff.capital).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp').toNat + 176 := by
            rw [u64_add_toNat_noWrap (by rw [hPDp']; have : PflOff.capital.toNat = 88 := rfl; omega), hPDp']; have : PflOff.capital.toNat = 88 := rfl; omega
          have hOut : ∀ x : UInt64, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) 976 x →
              (x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp').toNat + 176 ∨ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp').toNat + 184 ≤ x.toNat) → sPost.mem x = sPre.mem x := fun x hx hNot => by
            have hxP : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) (c.acctOrEmpty (metas[jp']'hjp').key).data.size x := by rw [hPSz']; exact hx
            have nf := fun {k : Nat} (hk : k < metas.length) hne hndK off len hfit => slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hjp' hk hne hndP' hndK hxP off len hfit
            exact hFrame' x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hjp' hndP').2 x hxP).1
              (nf hjd' hDNeP.symm hndD' DexOff.vaultBalance 8 (by rw [hDSz']; decide)) (nf hjd' hDNeP.symm hndD' DexOff.totalCapital 8 (by rw [hDSz']; decide))
              (fun hin => by unfold UserSecurity.inSpan at hin; rw [hCapPtr] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
              (nf hjv' hPNeV hndV' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide))
              (nf hjot' hPNeOT hndOT' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hOTSz']; decide)) (Or.inr (nf hjot' hPNeOT hndOT' 72 57 (by rw [hOTSz']; decide)))
          have hMagPre := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjp' hndP' PflOff.magic.toNat (by rw [hOrP, hPSz0]; decide)
          have hDexPre := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjp' hndP' PflOff.dex.toNat (by rw [hOrP, hPSz0]; decide)
          have hOwnPre := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjp' hndP' PflOff.owner.toNat (by rw [hOrP, hPSz0]; decide)
          have hMcPre := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjp' hndP' PflOff.matcherCtx.toNat (by rw [hOrP, hPSz0]; decide)
          have hCapPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjp' hndP' PflOff.capital.toNat (by rw [hOrP, hPSz0]; decide)
          rw [hOrP, show UInt64.ofNat PflOff.magic.toNat = PflOff.magic from rfl] at hMagPre; rw [hOrP, show UInt64.ofNat PflOff.dex.toNat = PflOff.dex from rfl] at hDexPre
          rw [hOrP, show UInt64.ofNat PflOff.owner.toNat = PflOff.owner from rfl] at hOwnPre; rw [hOrP, show UInt64.ofNat PflOff.matcherCtx.toNat = PflOff.matcherCtx from rfl] at hMcPre
          rw [hOrP, show UInt64.ofNat PflOff.capital.toNat = PflOff.capital from rfl] at hCapPre
          refine ⟨⟨pA', hP', hPO.trans hPOwn, hPSzPost.trans hPSz0, ?_, ?_, ?_, ?_, fun idx hlt => ?_⟩, ?_⟩
          · rw [hPU32 PflOff.magic.toNat (by rw [hPSz0]; decide), show UInt64.ofNat PflOff.magic.toNat = PflOff.magic from rfl, hPflMeta'.1, hMagPre]; exact hPMag
          · rw [hPPk PflOff.dex.toNat (by rw [hPSz0]; decide), show UInt64.ofNat PflOff.dex.toNat = PflOff.dex from rfl, readPubkey_eq_of_user hPflMeta'.2.1, hDexPre]; exact hPDex
          · rw [hPPk PflOff.owner.toNat (by rw [hPSz0]; decide), show UInt64.ofNat PflOff.owner.toNat = PflOff.owner from rfl, readPubkey_eq_of_user hPflMeta'.2.2, hOwnPre]; exact hPOwner
          · have : PflOff.matcherCtx.toNat = 112 := rfl
            have hMcP := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) (b := PflOff.matcherCtx) (by rw [hPDp']; omega)
            rw [hPPk PflOff.matcherCtx.toNat (by rw [hPSz0]; decide), show UInt64.ofNat PflOff.matcherCtx.toNat = PflOff.matcherCtx from rfl,
              readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [hMcP, hPDp']; omega) (by rw [hMcP, hPDp']; omega)
                fun x _ hx => hOut x (by unfold inSpanNat at hx ⊢; rw [hMcP, hPDp'] at hx; rw [hPDp']; omega) (Or.inr (by unfold inSpanNat at hx; rw [hMcP, hPDp'] at hx; omega))]
            exact hMcPre.trans hPMCtx
          · have hIdx8 : idx < 8 := hlt
            have hOffLt : PflOff.headerSize.toNat + idx * PflOff.legStride.toNat + LegOff.active.toNat < PflOff.size.toNat := by
              rw [show PflOff.headerSize.toNat = 144 from rfl, show PflOff.legStride.toNat = 104 from rfl, show LegOff.active.toNat = 0 from rfl]; omega
            have hPtr := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) (k := PflOff.headerSize.toNat + idx * PflOff.legStride.toNat + LegOff.active.toNat) (by rw [hPDp']; omega)
            rw [hPByte _ (by rw [hPSz0]; exact hOffLt), hOut _ (by unfold inSpanNat; rw [hPtr, hPDp']; omega) (Or.inr (by rw [hPtr, hPDp', show PflOff.headerSize.toNat = 144 from rfl]; omega)), hIp'.2.2.2.2.2.2.2.2 _ hOffLt]
            exact hPLegs idx hlt
          · have : PflOff.totalLockedMm.toNat = 16 := rfl; have : (8 : UInt64).toNat = 8 := rfl
            have hLckP := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) (b := PflOff.totalLockedMm) (by rw [hPDp']; omega)
            unfold chainPflCapital Chain.acctOrEmpty; rw [hP', hPAcc, hPU64 PflOff.capital.toNat (by rw [hPSz0]; decide), show UInt64.ofNat PflOff.capital.toNat = PflOff.capital from rfl]
            have hLckEq : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') + PflOff.totalLockedMm) = sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') + PflOff.totalLockedMm) :=
              readU64_eq_of_memEqRange (by rw [hLckP, hPDp']; omega) fun x hx =>
                hOut x (by unfold inSpan at hx; unfold inSpanNat; rw [hLckP, hPDp'] at hx; rw [hPDp']; omega) (Or.inl (by unfold inSpan at hx; rw [hLckP, hPDp'] at hx; omega))
            unfold UserSecurity.pflCap at hPflCap'; dsimp only [sPre] at hLckEq hCapPre ⊢; rw [hLckEq, hCapPre] at hPflCap'; omega
        · exact chainIdleUser_of_unchanged (c' := commitTx c metas signers sPost) hUsr0 fun old h => ⟨old, by rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrtP)]; exact h, rfl, rfl⟩
      · exact idle_user_unch_of_field_frame hB hUsr0 hHdrAll fun j hj _ hkj hJSz x hx hNF =>
          hFrame' x hx (hNF jd' hjd' hndD' (idx_ne_of_sz hJSz hDSz' (by decide)) DexOff.vaultBalance 8 (by rw [hDSz']; decide))
            (hNF jd' hjd' hndD' (idx_ne_of_sz hJSz hDSz' (by decide)) DexOff.totalCapital 8 (by rw [hDSz']; decide))
            (hNF jp' hjp' hndP' (fun h => by subst h; exact hHitP hkj) PflOff.capital 8 (by rw [hPSz']; decide))
            (hNF jv' hjv' hndV' (idx_ne_of_sz hJSz hVSz' (by decide)) UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide))
            (hNF jot' hjot' hndOT' (idx_ne_of_sz hJSz hOTSz' (by decide)) UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hOTSz']; decide))
            (Or.inr (hNF jot' hjot' hndOT' (idx_ne_of_sz hJSz hOTSz' (by decide)) 72 57 (by rw [hOTSz']; decide)))
    exact ⟨⟨hDexPost, hUsrPost, hMktPost, hRecPost, hRewOut⟩, hCapLe, hNav, hRecShEq⟩
  · -- BRANCH B: Foreign DEX (`dex.key ≠ df.dexKey`)
    have hPflNeP := foreign_pfl_ne_pKey hB hUsr0 hjd hjp hndD hndP hDexEq hPflDex
    have hOTNeV := foreign_vault_not_user_src df tcb c metas signers ix hVaultNotSig hB hDex0 hjot hjo hndOT hndO hOSig hOTAuth
    have hDexPost := commitTx_dex_foreign_2data_2spl hB hDex0 hjd hjp hjot hndD hndP (by rw [hDSz]; decide) (by rw [hPSz]; decide) hDexEq (Or.inl (by rw [hPSz]; decide)) hOTNeV hOTOwnPre hVpOwnPre hUnch4 hAll253 hVpCredit
    have ⟨hUsrPost, hCapLe⟩ := usr_unch_2data_2spl hB hUsr0 hjd hjp hOTOwnPre hVpOwnPre hUnch4 (Or.inl (by rw [hDSz]; decide)) (Or.inr hPflNeP)
    exact ⟨⟨hDexPost, hUsrPost, hMktPost, hRecPost, hRewOut⟩, hCapLe, hNav, hRecShEq⟩

private theorem op7_dex_writable {input : Ptr} {s s' : SvmState} (hCall : Program.handleWithdrawCollateral input s = .ok () s') :
    ∃ (dex pfl owner destTok mint vaultPda tokProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict7 input PErr.aliasedAccounts s = .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId) s ∧ s.mem (dex + ABI.accIsWritableOffset) ≠ 0 := by
  unfold Program.handleWithdrawCollateral at hCall
  obtain ⟨⟨dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseStrict7_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, _⟩ := bind_ok_elim k2; exact ⟨dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId, h0, (requireWritable_mem_ne_zero h3).1⟩

/-- **Op 7 (`WithdrawCollateral`)** on `serializeTx` → `commitTx` under `defaultCpiHandler`. -/
theorem targetTx_op7_ok
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hNotSig : u ∉ signers)
    (hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleWithdrawCollateral ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId; have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨n, dex, pfl, destTok, vaultPda, ixS, progPtr, h0, hRD, hRP, hRDT, hRV,
    ndD, ndP, ndDT, ndV, hDLen, hPLen, hPflDex, hVpLink, hVpOwnPre, hDTOwnPre, hVpOwnPost, hDTOwnPost, hTcb, hSwap, hGenFrame, hDTCredit⟩ :=
    op7_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, hndD⟩ := sIdx hB h0 hRD ndD; obtain ⟨jp, hjp, rfl, hndP⟩ := sIdx hB h0 hRP ndP
  obtain ⟨jdt, hjdt, rfl, hndDT⟩ := sIdx hB h0 hRDT ndDT; obtain ⟨jv, hjv, rfl, hndV⟩ := sIdx hB h0 hRV ndV
  have hDSz := szEq hB hjd hndD hDLen; have hPSz := szEq hB hjp hndP hPLen; obtain ⟨hDex0, hUsr0, hMkt0, hRec0, hRew0⟩ := hInv
  have ⟨hHdrUnch, hUnch4, hAll253⟩ := genFrame_2data_2spl_unch (df := df) hB hjd hjp hjv hjdt hndD hndP hndV hndDT hDSz hPSz hGenFrame
  have hRewOut := rewBps_of_2data_2spl hB hRew0 hjd hjp (by rw [hDSz]; decide) (by rw [hPSz]; decide) hVpOwnPost hDTOwnPost hHdrUnch hUnch4
  have ⟨hMktPost, hNav⟩ := mkt_unch_2data_2spl hB hMkt0 hjd hjp hVpOwnPre hDTOwnPre hUnch4 (Or.inl (by rw [hDSz]; decide)) (Or.inl (by rw [hPSz]; decide))
  have ⟨hRecPost, hRecShEq⟩ := rec_unch_2data_2spl hB hRec0 hjd hjp hVpOwnPre hDTOwnPre hUnch4 (by rw [hDSz]; decide) (by rw [hPSz]; decide)
  by_cases hDexEq : (metas[jd]'hjd).key = df.dexKey
  · -- BRANCH A: Real DEX `df.dexKey`
    obtain ⟨_, _, hVpNat0, hVpOwn32, hVpDel72⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex0 hjd hjv hndD hndV hDexEq hVpLink
    have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
    obtain ⟨dex', pfl', own', dt', mint', vp', tp', ix', pid', amt, hP7, hOwnSig', _, hDLen', _, _, hPLen', _, _, hOwnKey', _, hVpLink', hDTNeVpK, _, hTokAcc, hBody⟩ :=
      UserSecurity.compiled_op7_withdrawCollateral_spec (safeSplLaw df.dexKey df.vaultPdaKey) (by rw [hRes.1]; decide) (by rw [hRes.1]; decide)
        (hSwap df.dexKey df.vaultPdaKey (hId.2.2.2.1.trans hDexEq) hVpNat0 hVpOwn32 hVpDel72)
    obtain ⟨hEqP7, jd', hjd', rfl, hndD', hDexEq', jp', hjp', rfl, hndP', jo', hjo', rfl, hndO', jdt', hjdt', rfl, hndDT', _, _, rfl, _, jv', hjv', rfl, hndV', jt', hjt', rfl, hndT'⟩ :=
      parseStrict7_slots hB hjd hndD hDexEq h0 hP7
    obtain ⟨_, _, _, _, _, _, _, _, _, hP7b, hDWrtM⟩ := op7_dex_writable hCall; rw [hEqP7] at hP7b; cases hP7b
    rw [readU64_with_cpi] at hDLen' hPLen'; simp only [user_readPubkey_with_cpi] at hVpLink' hDTNeVpK hOwnKey'
    have hDSz' := szEq hB hjd' hndD' hDLen'; have hPSz' := szEq hB hjp' hndP' hPLen'
    obtain ⟨hVpKey', hVSz', _, _, _⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex0 hjd' hjv' hndD' hndV' hDexEq' (readPubkey_eq_of_user hVpLink')
    have hDNeP := idx_ne_of_sz hDSz' hPSz' (by decide); have hDNeV := idx_ne_of_sz hDSz' hVSz' (by decide); have hPNeV := idx_ne_of_sz hPSz' hVSz' (by decide); have hDTNeV : jdt' ≠ jv' := fun h => by subst h; exact hDTNeVpK rfl
    have hVBD := vab hB hjd' hndD' DexOff.size (by rw [hDSz']; decide); have hVBP := vab hB hjp' hndP' PflOff.size (by rw [hPSz']; decide); have hVBT0 := vab hB hjt' hndT' 0 (Nat.zero_le _)
    have ⟨_, ⟨_, hDTSZ⟩⟩ := hTokAcc hVBD hVBP hVBT0 (vab hB hjv' hndV' 0 (Nat.zero_le _)) (vab hB hjdt' hndDT' 0 (Nat.zero_le _))
      (hdj hB hjt' hjd' hndT' hndD' (Nat.le_of_eq hDSz'.symm)) (hdj hB hjt' hjp' hndT' hndP' (Nat.le_of_eq hPSz'.symm))
      (hdj hB hjv' hjd' hndV' hndD' (Nat.le_of_eq hDSz'.symm)) (hdj hB hjv' hjp' hndV' hndP' (Nat.le_of_eq hPSz'.symm))
      (hdj hB hjdt' hjd' hndDT' hndD' (Nat.le_of_eq hDSz'.symm)) (hdj hB hjdt' hjp' hndDT' hndP' (Nat.le_of_eq hPSz'.symm))
    rw [readU64_with_cpi] at hDTSZ; have hDTSz' := szEq hB hjdt' hndDT' hDTSZ; have hDNeDT := idx_ne_of_sz hDSz' hDTSz' (by decide); have hPNeDT := idx_ne_of_sz hPSz' hDTSz' (by decide)
    obtain ⟨hAmtSpl, hAmtVb, _, _, hSpl', hVb', _, _, hFive', _, _, _, _, hDMag', _, hDVp', _, _, _, _, hFrame'⟩ :=
      hBody hVBD hVBP (vab hB hjv' hndV' UserSecurity.SPL_TOKEN_SIZE (by rw [hVSz']; decide)) (vab hB hjdt' hndDT' UserSecurity.SPL_TOKEN_SIZE (by rw [hDTSz']; decide)) hVBT0
        (dpj hB hjd' hjp' hDNeP hndD' hndP' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hPSz'.symm)) (dpj hB hjd' hjv' hDNeV hndD' hndV' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hVSz'.symm))
        (dpj hB hjd' hjdt' hDNeDT hndD' hndDT' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hDTSz'.symm))
        (dpj hB hjp' hjv' hPNeV hndP' hndV' (Nat.le_of_eq hPSz'.symm) (Nat.le_of_eq hVSz'.symm)) (dpj hB hjp' hjdt' hPNeDT hndP' hndDT' (Nat.le_of_eq hPSz'.symm) (Nat.le_of_eq hDTSz'.symm))
        (kdj hB hjt' hjd' hndT' hndD' (Nat.le_of_eq hDSz'.symm)) (kdj hB hjt' hjp' hndT' hndP' (Nat.le_of_eq hPSz'.symm))
    simp only [readU64_with_cpi, readU32_with_cpi, user_readPubkey_with_cpi, user_splBalance_with_cpi, dexFiveSum_with_cpi] at hAmtSpl hAmtVb hSpl' hVb' hFive' hDMag' hDVp' hFrame'
    have ⟨hHdrAll, hDexPost⟩ := real_dex_of_field_frame hB hDex0 hjd' hjv' hndD' hndV' hDexEq' hVpKey' hVSz' hDWrtM
      (Or.inr (by rw [hVb']; omega)) hDMag' hDVp' (fun hF hBk => ⟨by rw [hFive', hVb', hF], by rw [hVb', hSpl']; omega⟩) fun x hx hNotV hNF =>
        hFrame' x hx (hNF jd' hjd' hndD' hDNeV DexOff.vaultBalance 8 (by rw [hDSz']; decide)) (hNF jd' hjd' hndD' hDNeV DexOff.totalCapital 8 (by rw [hDSz']; decide))
          (hNF jp' hjp' hndP' hPNeV PflOff.capital 8 (by rw [hPSz']; decide)) hNotV (hNF jdt' hjdt' hndDT' hDTNeV UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hDTSz']; decide))
    have hPflNeP : (metas[jp']'hjp').key ≠ pKey := fun h => by
      obtain ⟨pA, hPAcc, _, hPSz0, _, _, hPOwner, _, _⟩ := hUsr0
      have hOrP : c.acctOrEmpty (metas[jp']'hjp').key = pA := by unfold Chain.acctOrEmpty; rw [h, hPAcc]
      have hIo := slotInfo c metas signers ix df.percProgId hB hjo' hndO'
      have h56 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjp' hndP' PflOff.owner.toNat (by rw [hOrP, hPSz0]; decide)
      rw [hOrP, show UInt64.ofNat PflOff.owner.toNat = PflOff.owner from rfl] at h56
      exact hNotSig ((show (metas[jo']'hjo').key = u by rw [← hIo.2.2.2.1, readPubkey_eq_of_user hOwnKey', h56]; exact hPOwner) ▸ hIo.2.2.2.2.2.2.2.1.mp hOwnSig')
    have ⟨hUsrPost, hCapLe⟩ := idle_user_unch_of_field_frame hB hUsr0 hHdrAll fun j hj _ hkj hJSz x hx hNF =>
      hFrame' x hx (hNF jd' hjd' hndD' (idx_ne_of_sz hJSz hDSz' (by decide)) DexOff.vaultBalance 8 (by rw [hDSz']; decide))
        (hNF jd' hjd' hndD' (idx_ne_of_sz hJSz hDSz' (by decide)) DexOff.totalCapital 8 (by rw [hDSz']; decide))
        (hNF jp' hjp' hndP' (fun h => by subst h; exact hPflNeP hkj) PflOff.capital 8 (by rw [hPSz']; decide))
        (hNF jv' hjv' hndV' (idx_ne_of_sz hJSz hVSz' (by decide)) UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide))
        (hNF jdt' hjdt' hndDT' (idx_ne_of_sz hJSz hDTSz' (by decide)) UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hDTSz']; decide))
    exact ⟨⟨hDexPost, hUsrPost, hMktPost, hRecPost, hRewOut⟩, hCapLe, hNav, hRecShEq⟩
  · -- BRANCH B: Foreign DEX (`dex.key ≠ df.dexKey`)
    have hPflNeP := foreign_pfl_ne_pKey hB hUsr0 hjd hjp hndD hndP hDexEq hPflDex
    have hVpNeV := foreign_vault_not_pda_src df tcb c metas signers ix hVaultNotSig hB hDex0 hjd hjv hndD hndV hDexEq (hTcb df.percProgId df.dexKey df.vaultPdaKey vaultBump tcb)
    have hDexPost := commitTx_dex_foreign_2data_2spl hB hDex0 hjd hjp hjv hndD hndP (by rw [hDSz]; decide) (by rw [hPSz]; decide) hDexEq (Or.inl (by rw [hPSz]; decide)) hVpNeV hVpOwnPre hDTOwnPre hUnch4 hAll253 hDTCredit
    have ⟨hUsrPost, hCapLe⟩ := usr_unch_2data_2spl hB hUsr0 hjd hjp hVpOwnPre hDTOwnPre hUnch4 (Or.inl (by rw [hDSz]; decide)) (Or.inr hPflNeP)
    exact ⟨⟨hDexPost, hUsrPost, hMktPost, hRecPost, hRewOut⟩, hCapLe, hNav, hRecShEq⟩

/-! SECTION 3: OP 20 (`SweepSurplus`) & OP 21 (`ClaimReward`) -/

private theorem op20_dex_writable {input : Ptr} {s s' : SvmState} (hCall : Program.handleSweepSurplus input s = .ok () s') :
    ∃ (dex caller mint vaultPda feeVaultTok tokProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict6 input PErr.aliasedAccounts s = .ok (dex, caller, mint, vaultPda, feeVaultTok, tokProg, ix, progId) s ∧ s.mem (dex + ABI.accIsWritableOffset) ≠ 0 := by
  unfold Program.handleSweepSurplus at hCall
  obtain ⟨⟨dex, caller, mint, vaultPda, feeVaultTok, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseStrict6_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, _⟩ := bind_ok_elim k2; exact ⟨dex, caller, mint, vaultPda, feeVaultTok, tokProg, ix, progId, h0, (requireWritable_mem_ne_zero h3).1⟩

/-- **Op 20 (`SweepSurplus`)** on `serializeTx` → `commitTx` under `defaultCpiHandler`. -/
theorem targetTx_op20_ok
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleSweepSurplus ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId; have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨n, dex, feeVaultTok, vaultPda, ixS, progPtr, h0, hRD, hRFV, hRV,
    ndD, ndFV, ndV, hDLen, hVpLink, hVpOwnPre, hFVOwnPre, hVpOwnPost, hFVOwnPost, hTcb, hSwap, hGenFrame, hFVCredit⟩ :=
    op20_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, hndD⟩ := sIdx hB h0 hRD ndD; obtain ⟨jfv, hjfv, rfl, hndFV⟩ := sIdx hB h0 hRFV ndFV; obtain ⟨jv, hjv, rfl, hndV⟩ := sIdx hB h0 hRV ndV
  have hDSz := szEq hB hjd hndD hDLen; obtain ⟨hDex0, hUsr0, hMkt0, hRec0, hRew0⟩ := hInv
  have ⟨hHdrUnch, hUnch4, hAll253⟩ := genFrame_2data_2spl_unch (df := df) hB hjd hjd hjv hjfv hndD hndD hndV hndFV hDSz hDSz (fun x hx h1 _ h3 h4 => hGenFrame x hx h1 h3 h4)
  have hRewOut := rewBps_of_2data_2spl hB hRew0 hjd hjd (by rw [hDSz]; decide) (by rw [hDSz]; decide) hVpOwnPost hFVOwnPost hHdrUnch hUnch4
  have ⟨hUsrPost, hCapLe⟩ := usr_unch_2data_2spl hB hUsr0 hjd hjd hVpOwnPre hFVOwnPre hUnch4 (Or.inl (by rw [hDSz]; decide)) (Or.inl (by rw [hDSz]; decide))
  have ⟨hMktPost, hNav⟩ := mkt_unch_2data_2spl hB hMkt0 hjd hjd hVpOwnPre hFVOwnPre hUnch4 (Or.inl (by rw [hDSz]; decide)) (Or.inl (by rw [hDSz]; decide))
  have ⟨hRecPost, hRecShEq⟩ := rec_unch_2data_2spl hB hRec0 hjd hjd hVpOwnPre hFVOwnPre hUnch4 (by rw [hDSz]; decide) (by rw [hDSz]; decide)
  by_cases hDexEq : (metas[jd]'hjd).key = df.dexKey
  · -- BRANCH A: Real DEX `df.dexKey`
    obtain ⟨_, _, hVpNat0, hVpOwn32, hVpDel72⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex0 hjd hjv hndD hndV hDexEq hVpLink
    have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
    obtain ⟨dex', cal', mint', vp', fv', tp', ix', pid', amt, hP6, _, _, hDLen', _, _, hVpLink', _, hFVNeVpK, _, hTokAcc, hBody⟩ :=
      UserSecurity.compiled_op20_sweepSurplus_spec (safeSplLaw df.dexKey df.vaultPdaKey) (hSwap df.dexKey df.vaultPdaKey (hId.2.2.2.1.trans hDexEq) hVpNat0 hVpOwn32 hVpDel72)
    have hEqP6 : parseStrict6 ACC_MEM_LO PErr.aliasedAccounts (serializeTx c metas signers ix df.percProgId) = .ok (dex', cal', mint', vp', fv', tp', ix', pid') (serializeTx c metas signers ix df.percProgId) := by
      have hC := (ChainOpFrames.cfs_parseStrict6 (R := fun _ => False) ACC_MEM_LO PErr.aliasedAccounts).1 defaultCpiHandler _ _ _ hP6; rwa [with_cpi_default hRes.2.2.1] at hC
    obtain ⟨_, _, _, _, _, _, _, _, hP6b, hDWrtM⟩ := op20_dex_writable hCall; rw [hEqP6] at hP6b; cases hP6b
    obtain ⟨n', h0', hRD', _, _, hRV', hRFV', hRT'⟩ := UserSecurity.parseStrict6_reach hEqP6; have ⟨ndD', _, _, ndV', ndFV', ndT'⟩ := parseStrict6_nonDup hEqP6
    obtain ⟨jd', hjd', rfl, hndD'⟩ := sIdx hB h0' hRD' ndD'; obtain ⟨jv', hjv', rfl, hndV'⟩ := sIdx hB h0' hRV' ndV'
    obtain ⟨jfv', hjfv', rfl, hndFV'⟩ := sIdx hB h0' hRFV' ndFV'; obtain ⟨jt', hjt', rfl, hndT'⟩ := sIdx hB h0' hRT' ndT'
    rw [readU64_with_cpi] at hDLen'; simp only [user_readPubkey_with_cpi] at hVpLink' hFVNeVpK
    have hDSz' := szEq hB hjd' hndD' hDLen'; have hDexEq' := dex_key_eq_of_parseIxOnly hB hjd hjd' hndD hndD' h0 h0' hDexEq
    obtain ⟨hVpKey', hVSz', _, _, _⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex0 hjd' hjv' hndD' hndV' hDexEq' (readPubkey_eq_of_user hVpLink')
    have hDNeV := idx_ne_of_sz hDSz' hVSz' (by decide); have hFVNeV : jfv' ≠ jv' := fun h => by subst h; exact hFVNeVpK hVpLink'
    have hVBD := vab hB hjd' hndD' DexOff.size (by rw [hDSz']; decide); have hVBT0 := vab hB hjt' hndT' 0 (Nat.zero_le _)
    have ⟨_, ⟨_, hFVSZ⟩⟩ := hTokAcc hVBD hVBT0 (vab hB hjv' hndV' 0 (Nat.zero_le _)) (vab hB hjfv' hndFV' 0 (Nat.zero_le _))
      (hdj hB hjt' hjd' hndT' hndD' (Nat.le_of_eq hDSz'.symm)) (hdj hB hjv' hjd' hndV' hndD' (Nat.le_of_eq hDSz'.symm)) (hdj hB hjfv' hjd' hndFV' hndD' (Nat.le_of_eq hDSz'.symm))
    rw [readU64_with_cpi] at hFVSZ; have hFVSz' := szEq hB hjfv' hndFV' hFVSZ; have hDNeFV := idx_ne_of_sz hDSz' hFVSz' (by decide)
    obtain ⟨hAmtSpl, hAmtVb, _, hSpl', hVb', _, hFive', _, _, _, _, hDMag', _, hDVp', _, _, _, hFrame'⟩ :=
      hBody hVBD (vab hB hjv' hndV' UserSecurity.SPL_TOKEN_SIZE (by rw [hVSz']; decide)) (vab hB hjfv' hndFV' UserSecurity.SPL_TOKEN_SIZE (by rw [hFVSz']; decide)) hVBT0
        (dpj hB hjd' hjv' hDNeV hndD' hndV' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hVSz'.symm))
        (dpj hB hjd' hjfv' hDNeFV hndD' hndFV' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hFVSz'.symm)) (kdj hB hjt' hjd' hndT' hndD' (Nat.le_of_eq hDSz'.symm))
    simp only [readU64_with_cpi, readU32_with_cpi, user_readPubkey_with_cpi, user_splBalance_with_cpi, dexFiveSum_with_cpi] at hAmtSpl hAmtVb hSpl' hVb' hFive' hDMag' hDVp' hFrame'
    have ⟨_, hDexPost⟩ := real_dex_of_field_frame hB hDex0 hjd' hjv' hndD' hndV' hDexEq' hVpKey' hVSz' hDWrtM
      (Or.inr (by rw [hVb']; omega)) hDMag' hDVp' (fun hF hBk => ⟨by rw [hFive', hVb', hF], by rw [hVb', hSpl']; omega⟩) fun x hx hNotV hNF =>
        hFrame' x hx (hNF jd' hjd' hndD' hDNeV DexOff.totalSurplus 8 (by rw [hDSz']; decide)) (hNF jd' hjd' hndD' hDNeV DexOff.vaultBalance 8 (by rw [hDSz']; decide)) hNotV
          (hNF jfv' hjfv' hndFV' hFVNeV UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hFVSz']; decide))
    exact ⟨⟨hDexPost, hUsrPost, hMktPost, hRecPost, hRewOut⟩, hCapLe, hNav, hRecShEq⟩
  · -- BRANCH B: Foreign DEX (`dex.key ≠ df.dexKey`)
    have hVpNeV := foreign_vault_not_pda_src df tcb c metas signers ix hVaultNotSig hB hDex0 hjd hjv hndD hndV hDexEq (hTcb df.percProgId df.dexKey df.vaultPdaKey vaultBump tcb)
    have hDexPost := commitTx_dex_foreign_2data_2spl hB hDex0 hjd hjd hjv hndD hndD (by rw [hDSz]; decide) (by rw [hDSz]; decide) hDexEq (Or.inr hDexEq) hVpNeV hVpOwnPre hFVOwnPre hUnch4 hAll253 (fun hNat hNeD _ => hFVCredit hNat hNeD)
    exact ⟨⟨hDexPost, hUsrPost, hMktPost, hRecPost, hRewOut⟩, hCapLe, hNav, hRecShEq⟩

private theorem op21_dex_writable {input : Ptr} {s s' : SvmState} (hCall : Program.handleClaimReward input s = .ok () s') :
    ∃ (dex mkt rewAuth mint vaultPda destTok tokProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict7 input PErr.aliasedAccounts s = .ok (dex, mkt, rewAuth, mint, vaultPda, destTok, tokProg, ix, progId) s ∧ s.mem (dex + ABI.accIsWritableOffset) ≠ 0 := by
  unfold Program.handleClaimReward at hCall
  obtain ⟨⟨dex, mkt, rewAuth, mint, vaultPda, destTok, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseStrict7_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, _⟩ := bind_ok_elim k2; exact ⟨dex, mkt, rewAuth, mint, vaultPda, destTok, tokProg, ix, progId, h0, (requireWritable_mem_ne_zero h3).1⟩

/-- **Op 21 (`ClaimReward`)** on `serializeTx` → `commitTx` under `defaultCpiHandler`. -/
theorem targetTx_op21_ok
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleClaimReward ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId; have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨n, dex, mkt, destTok, vaultPda, ixS, progPtr, h0, hRD, hRM, hRDT, hRV,
    ndD, ndM, ndDT, ndV, hDLen, hMLen, hMktDex, hVpLink, hVpOwnPre, hDTOwnPre, hVpOwnPost, hDTOwnPost, hTcb, hSwap, hGenFrame, hDTCredit⟩ :=
    op21_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, hndD⟩ := sIdx hB h0 hRD ndD; obtain ⟨jm, hjm, rfl, hndM⟩ := sIdx hB h0 hRM ndM
  obtain ⟨jdt, hjdt, rfl, hndDT⟩ := sIdx hB h0 hRDT ndDT; obtain ⟨jv, hjv, rfl, hndV⟩ := sIdx hB h0 hRV ndV
  have hDSz := szEq hB hjd hndD hDLen; have hMSz := szEq hB hjm hndM hMLen
  have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM; rw [hMSz] at hIm
  have h416 : MktOff.size.toNat = 416 := rfl; have h360 : MktOff.rewardAccrued.toNat = 360 := rfl
  have hPDm := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by omega)
  have hMRewAcc := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (b := MktOff.rewardAccrued) (by rw [hPDm]; omega)
  obtain ⟨hDex0, hUsr0, hMkt0, hRec0, hRew0⟩ := hInv
  have ⟨hHdrUnch, hUnch4, hAll253⟩ := genFrame_2data_2spl_unch (df := df) hB hjd hjm hjv hjdt hndD hndM hndV hndDT hDSz hMSz
    fun x hx h1 h2 h3 h4 => hGenFrame x hx h1 (fun hin => h2 (by unfold inSpanNat at hin ⊢; rw [hMRewAcc] at hin; omega)) h3 h4
  have hMNeD := idx_ne_of_sz hMSz hDSz (by decide)
  have hMktOffEq : jm ≠ jv → jm ≠ jdt → ∀ (off len : Nat), off + len ≤ 360 →
      ∀ x : UInt64, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + UInt64.ofNat off) len x → sPost.mem x = sPre.mem x := fun hNV hNDT off len hle x hx => by
    have ho := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (k := off) (by rw [hPDm]; omega)
    have hInM : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (c.acctOrEmpty (metas[jm]'hjm).key).data.size x := by unfold inSpanNat at hx ⊢; rw [ho] at hx; rw [hMSz]; omega
    have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hjm hndM).2 x hInM
    exact hGenFrame x hb.1
      (by have h := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hjm hjd hMNeD hndM hndD x (by omega) (by omega)).1; rw [hDSz] at h; exact h)
      (fun hin => by unfold inSpanNat at hx hin; rw [ho] at hx; rw [hMRewAcc] at hin; omega)
      (slot_disj_other_nonDup c metas signers ix df.percProgId hB hjm hjv hNV hndM hndV x (by omega) (by omega)).2.2.1
      (slot_disj_other_nonDup c metas signers ix df.percProgId hB hjm hjdt hNDT hndM hndDT x (by omega) (by omega)).2.2.1
  have hMktU64Eq : jm ≠ jv → jm ≠ jdt → ∀ (off : UInt64), off.toNat + 8 ≤ 360 →
      sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + off) = sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + off) := fun hNV hNDT off hf => by
    have ho := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (b := off) (by rw [hPDm]; omega)
    exact readU64_eq_of_memEqRange (by rw [ho, hPDm]; omega) fun x hx =>
      hMktOffEq hNV hNDT off.toNat 8 hf x (by rw [UInt64.ofNat_toNat]; unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩)
  have hMktMagEq : jm ≠ jv → jm ≠ jdt → sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) = sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) := fun hNV hNDT =>
    readU32_eq_of_mem_agree (by rw [hPDm]; omega) (by rw [hPDm]; omega) fun x _ hx =>
      hMktOffEq hNV hNDT 0 4 (by decide) x (by rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0]; exact hx)
  have hRewOut : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hRew0 fun k j hj hkj hnd hWrt hOwn hSz hMag => by
      by_cases hV : j = jv; · subst hV; exact (spl_slot_not_perc_mkt df c metas signers sPost hj hVpOwnPost hOwn).elim
      by_cases hDT : j = jdt; · subst hDT; exact (spl_slot_not_perc_mkt df c metas signers sPost hj hDTOwnPost hOwn).elim
      by_cases hD : j = jd; · subst hD; exact (slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd (hHdrUnch j hj hnd hV hDT).2 (by rw [hDSz]; decide) hSz).elim
      by_cases hM : j = jm
      · subst hM; have ⟨hO, hL⟩ := hHdrUnch j hj hnd hV hDT
        have hP80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := ABI.accDataLenOffset) (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
        have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = UInt64.ofNat MktOff.size.toNat := by
          rw [readU64_eq_of_memEqRange (by rw [hP80]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) fun x hx =>
            hL x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩), hIm.2.2.2.2.2.2.1]
        have hPreMag : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = MAGIC_MARKET := by
          unfold readChainAcctFromSlot at hMag; dsimp only at hMag
          rw [show MktOff.magic.toNat = 0 from rfl, byteArrayReadU32_readByteArray sPost _ _ 0 (by rw [hLenEq]; decide)
              (by rw [hPDm, hLenEq]; have : (UInt64.ofNat MktOff.size.toNat).toNat = 416 := rfl; omega),
              show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0, hMktMagEq hV hDT] at hMag; exact hMag
        exact mkt_slot_rewBps_preserved df c metas signers ix sPost hB hRew0 hj hkj hnd hWrt hMSz hO hL hPreMag (hMktU64Eq hV hDT MktOff.rewardBps (by decide)) hOwn
      have ⟨⟨hO, hL⟩, hD'⟩ := hUnch4 j hj hnd hD hM hV hDT
      exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hRew0 k j hj hkj hnd ⟨hO, hL, fun x hx => hD' x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag
  have ⟨hUsrPost, hCapLe⟩ := usr_unch_2data_2spl hB hUsr0 hjd hjm hVpOwnPre hDTOwnPre hUnch4 (Or.inl (by rw [hDSz]; decide)) (Or.inl (by rw [hMSz]; decide))
  have ⟨hRecPost, hRecShEq⟩ := rec_unch_2data_2spl hB hRec0 hjd hjm hVpOwnPre hDTOwnPre hUnch4 (by rw [hDSz]; decide) (by rw [hMSz]; decide)
  have ⟨hMktPost, hNav⟩ : ChainMktInsOk df mKey (commitTx c metas signers sPost) ∧
      chainMktInsurance c mKey * chainMktTotalInsShares (commitTx c metas signers sPost) mKey ≤ chainMktInsurance (commitTx c metas signers sPost) mKey * chainMktTotalInsShares c mKey := by
    by_cases hHitM : (metas[jm]'hjm).key = mKey
    · have ⟨mA, hMA, hMO, hMS, hMMag, hMDex, hMSt, _, _, _⟩ := hMkt0
      have hOrM : c.acctOrEmpty (metas[jm]'hjm).key = mA := by unfold Chain.acctOrEmpty; rw [hHitM, hMA]
      have hNV : jm ≠ jv := fun h => by subst h; exact df.percProgNeSpl ((hIm.2.2.2.2.1.trans (by rw [hOrM]; exact hMO)).symm.trans hVpOwnPre)
      have hNDT : jm ≠ jdt := fun h => by subst h; exact df.percProgNeSpl ((hIm.2.2.2.2.1.trans (by rw [hOrM]; exact hMO)).symm.trans hDTOwnPre)
      apply commitTx_mkt_ins_of_pres df c metas signers ix sPost mKey hB hMkt0; intro j hj hkj hnd _
      have hEqJ : j = jm := if h : j = jm then h else absurd (hkj.trans hHitM.symm) (txAccSpecs_nonDup_key_ne c metas signers hj hjm h hnd hndM)
      subst hEqJ
      have hPreMag := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd MktOff.magic.toNat (by rw [hOrM, hMS]; decide)
      have hPreDex := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hj hnd MktOff.dex.toNat (by rw [hOrM, hMS]; decide)
      have hPreSt := hIm.2.2.2.2.2.2.2.2 MktOff.status.toNat (by decide)
      rw [hOrM, show UInt64.ofNat MktOff.magic.toNat = 0 from rfl, u64_add_0] at hPreMag
      rw [hOrM, show UInt64.ofNat MktOff.dex.toNat = MktOff.dex from rfl] at hPreDex; rw [hOrM, show UInt64.ofNat MktOff.status.toNat = MktOff.status from rfl] at hPreSt
      have ⟨hO, hL⟩ := hHdrUnch j hj hnd hNV hNDT
      refine ⟨hO, hL, ?_, ?_, ?_, ?_, hMktU64Eq hNV hNDT MktOff.totalInsShares (by decide),
        fun _ _ => by unfold UserSecurity.mktIns; rw [hMktU64Eq hNV hNDT MktOff.insurance (by decide)]; exact Nat.le_refl _⟩
      · rw [show MktOff.magic = 0 from rfl, u64_add_0, hMktMagEq hNV hNDT]; exact hPreMag.trans hMMag
      · have ho := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (b := MktOff.dex) (by rw [hPDm]; have : MktOff.dex.toNat = 16 := rfl; omega)
        rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [ho, hPDm]; have : MktOff.dex.toNat = 16 := rfl; omega) (by rw [ho, hPDm]; have : MktOff.dex.toNat = 16 := rfl; omega)
          fun x _ hx => hMktOffEq hNV hNDT MktOff.dex.toNat 32 (by decide) x (by rw [show UInt64.ofNat MktOff.dex.toNat = MktOff.dex from rfl]; exact hx)]
        exact hPreDex.trans hMDex
      · rw [hMktOffEq hNV hNDT MktOff.status.toNat 1 (by decide) _ (by rw [show UInt64.ofNat MktOff.status.toNat = MktOff.status from rfl]; unfold inSpanNat; omega), hPreSt]; exact hMSt
      · have h6 := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (b := MktOff.maxFrontBps) (by rw [hPDm]; have : MktOff.maxFrontBps.toNat = 6 := rfl; omega)
        have h7 := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.maxFrontBps) (b := 1) (by rw [h6, hPDm]; have : MktOff.maxFrontBps.toNat = 6 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega)
        unfold SvmState.readU16
        rw [hMktOffEq hNV hNDT MktOff.maxFrontBps.toNat 2 (by decide) _ (by rw [show UInt64.ofNat MktOff.maxFrontBps.toNat = MktOff.maxFrontBps from rfl]; unfold inSpanNat; omega),
            hMktOffEq hNV hNDT MktOff.maxFrontBps.toNat 2 (by decide) _ (by rw [show UInt64.ofNat MktOff.maxFrontBps.toNat = MktOff.maxFrontBps from rfl]; unfold inSpanNat; rw [h7]; have : (1 : UInt64).toNat = 1 := rfl; omega)]
    · exact mkt_unch_2data_2spl hB hMkt0 hjd hjm hVpOwnPre hDTOwnPre hUnch4 (Or.inl (by rw [hDSz]; decide)) (Or.inr hHitM)
  by_cases hDexEq : (metas[jd]'hjd).key = df.dexKey
  · -- BRANCH A: Real DEX `df.dexKey`
    obtain ⟨_, _, hVpNat0, hVpOwn32, hVpDel72⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex0 hjd hjv hndD hndV hDexEq hVpLink
    have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
    obtain ⟨dex', mkt', rew', mint', vp', dt', tp', ix', pid', amt, hP7, _, _, hDLen', _, _, hMLen', _, _, _, hVpLink', hDTNeVpK, _, _, hTokAcc, hBody⟩ :=
      UserSecurity.compiled_op21_claimReward_spec (safeSplLaw df.dexKey df.vaultPdaKey) (hSwap df.dexKey df.vaultPdaKey (hId.2.2.2.1.trans hDexEq) hVpNat0 hVpOwn32 hVpDel72)
    obtain ⟨hEqP7, jd', hjd', rfl, hndD', hDexEq', jm', hjm', rfl, hndM', _, _, rfl, _, _, _, rfl, _, jv', hjv', rfl, hndV', jdt', hjdt', rfl, hndDT', jt', hjt', rfl, hndT'⟩ :=
      parseStrict7_slots hB hjd hndD hDexEq h0 hP7
    obtain ⟨_, _, _, _, _, _, _, _, _, hP7b, hDWrtM⟩ := op21_dex_writable hCall; rw [hEqP7] at hP7b; cases hP7b
    rw [readU64_with_cpi] at hDLen' hMLen'; simp only [user_readPubkey_with_cpi] at hVpLink' hDTNeVpK
    have hDSz' := szEq hB hjd' hndD' hDLen'; have hMSz' := szEq hB hjm' hndM' hMLen'
    obtain ⟨hVpKey', hVSz', _, _, _⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex0 hjd' hjv' hndD' hndV' hDexEq' (readPubkey_eq_of_user hVpLink')
    have hDNeM := idx_ne_of_sz hDSz' hMSz' (by decide); have hDNeV := idx_ne_of_sz hDSz' hVSz' (by decide); have hMNeV' := idx_ne_of_sz hMSz' hVSz' (by decide); have hDTNeV : jdt' ≠ jv' := fun h => by subst h; exact hDTNeVpK hVpLink'
    have hVBD := vab hB hjd' hndD' DexOff.size (by rw [hDSz']; decide); have hVBM := vab hB hjm' hndM' MktOff.size (by rw [hMSz']; decide); have hVBT0 := vab hB hjt' hndT' 0 (Nat.zero_le _)
    have ⟨_, ⟨_, hDTSZ⟩⟩ := hTokAcc hVBD hVBM hVBT0 (vab hB hjv' hndV' 0 (Nat.zero_le _)) (vab hB hjdt' hndDT' 0 (Nat.zero_le _))
      (hdj hB hjt' hjd' hndT' hndD' (Nat.le_of_eq hDSz'.symm)) (hdj hB hjt' hjm' hndT' hndM' (Nat.le_of_eq hMSz'.symm))
      (hdj hB hjv' hjd' hndV' hndD' (Nat.le_of_eq hDSz'.symm)) (hdj hB hjv' hjm' hndV' hndM' (Nat.le_of_eq hMSz'.symm))
      (hdj hB hjdt' hjd' hndDT' hndD' (Nat.le_of_eq hDSz'.symm)) (hdj hB hjdt' hjm' hndDT' hndM' (Nat.le_of_eq hMSz'.symm))
    rw [readU64_with_cpi] at hDTSZ; have hDTSz' := szEq hB hjdt' hndDT' hDTSZ; have hDNeDT := idx_ne_of_sz hDSz' hDTSz' (by decide); have hMNeDT' := idx_ne_of_sz hMSz' hDTSz' (by decide)
    obtain ⟨hAmtSpl, hAmtVb, _, _, hSpl', hVb', _, _, hFive', _, _, _, _, hDMag', _, hDVp', _, _, _, _, _, _, _, _, hFrame'⟩ :=
      hBody hVBD hVBM (vab hB hjv' hndV' UserSecurity.SPL_TOKEN_SIZE (by rw [hVSz']; decide)) (vab hB hjdt' hndDT' UserSecurity.SPL_TOKEN_SIZE (by rw [hDTSz']; decide)) hVBT0
        (dpj hB hjd' hjm' hDNeM hndD' hndM' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hMSz'.symm)) (dpj hB hjd' hjv' hDNeV hndD' hndV' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hVSz'.symm))
        (dpj hB hjd' hjdt' hDNeDT hndD' hndDT' (Nat.le_of_eq hDSz'.symm) (Nat.le_of_eq hDTSz'.symm))
        (dpj hB hjm' hjv' hMNeV' hndM' hndV' (Nat.le_of_eq hMSz'.symm) (Nat.le_of_eq hVSz'.symm)) (dpj hB hjm' hjdt' hMNeDT' hndM' hndDT' (Nat.le_of_eq hMSz'.symm) (Nat.le_of_eq hDTSz'.symm))
        (kdj hB hjt' hjd' hndT' hndD' (Nat.le_of_eq hDSz'.symm)) (kdj hB hjt' hjm' hndT' hndM' (Nat.le_of_eq hMSz'.symm))
    simp only [readU64_with_cpi, readU32_with_cpi, user_readPubkey_with_cpi, user_splBalance_with_cpi, dexFiveSum_with_cpi] at hAmtSpl hAmtVb hSpl' hVb' hFive' hDMag' hDVp' hFrame'
    have ⟨_, hDexPost⟩ := real_dex_of_field_frame hB hDex0 hjd' hjv' hndD' hndV' hDexEq' hVpKey' hVSz' hDWrtM
      (Or.inr (by rw [hVb']; omega)) hDMag' hDVp' (fun hF hBk => ⟨by rw [hFive', hVb', hF], by rw [hVb', hSpl']; omega⟩) fun x hx hNotV hNF =>
        hFrame' x hx (hNF jm' hjm' hndM' hMNeV' MktOff.rewardAccrued 8 (by rw [hMSz']; decide)) (hNF jd' hjd' hndD' hDNeV DexOff.totalRewards 8 (by rw [hDSz']; decide))
          (hNF jd' hjd' hndD' hDNeV DexOff.vaultBalance 8 (by rw [hDSz']; decide)) hNotV (hNF jdt' hjdt' hndDT' hDTNeV UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hDTSz']; decide))
    exact ⟨⟨hDexPost, hUsrPost, hMktPost, hRecPost, hRewOut⟩, hCapLe, hNav, hRecShEq⟩
  · -- BRANCH B: Foreign DEX (`dex.key ≠ df.dexKey`)
    have hVpNeV := foreign_vault_not_pda_src df tcb c metas signers ix hVaultNotSig hB hDex0 hjd hjv hndD hndV hDexEq (hTcb df.percProgId df.dexKey df.vaultPdaKey vaultBump tcb)
    have hDexPost := commitTx_dex_foreign_2data_2spl hB hDex0 hjd hjm hjv hndD hndM (by rw [hDSz]; decide) (by rw [hMSz]; decide) hDexEq (Or.inl (by rw [hMSz]; decide)) hVpNeV hVpOwnPre hDTOwnPre hUnch4 hAll253 hDTCredit
    exact ⟨⟨hDexPost, hUsrPost, hMktPost, hRecPost, hRewOut⟩, hCapLe, hNav, hRecShEq⟩

end Percolator.Verify.ChainTargetSpl
