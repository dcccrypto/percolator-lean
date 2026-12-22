import Percolator.Governance.Proofs.Helpers
import LeanSVM.Verify.Footprint
import LeanSVM.Verify.TxCpiWallAuto
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Governance.Proofs.GovernanceHelpers

Shared memory-read, metadata-preservation, `derivePda`, and canonical-slot helpers reused
across `GovernanceLock`, `GovernanceEscrowExcl`, and `GovernanceEscrowLedger`.
-/
namespace Percolator.Governance.Proofs

open LeanSVM
open LeanSVM.Svm.Decl
open LeanSVM.Verify
open LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.TxCpiWallAuto
open LeanSVM.Verify.TxCpiFrameAuto
open LeanSVM.Verify.VerifiedHandler
open Percolator.GovernanceModule
open Percolator.Governance.Impl
open Percolator.Governance.Audit

theorem mem_eq_u32 {s1 s2 : SvmState} {p : Ptr}
    (h0 : s1.mem p = s2.mem p) (h1 : s1.mem (p + 1) = s2.mem (p + 1))
    (h2 : s1.mem (p + 2) = s2.mem (p + 2)) (h3 : s1.mem (p + 3) = s2.mem (p + 3)) :
    s1.readU32 p = s2.readU32 p := by
  unfold SvmState.readU32
  rw [h0, h1, h2, h3]

theorem mem_eq_u64_span {s1 s2 : SvmState} {p : Ptr}
    (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ x, inSpan p 8 x → s1.mem x = s2.mem x) :
    s1.readU64 p = s2.readU64 p := by
  have hAt : ∀ k : UInt64, k.toNat < 8 → s1.mem (p + k) = s2.mem (p + k) := by
    intro k hk
    apply h
    unfold inSpan
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have : (8 : UInt64).toNat = 8 := rfl
    omega
  have h0 : s1.mem p = s2.mem p := by
    have := hAt 0 (by decide)
    simpa using this
  have hL : s1.readU32 p = s2.readU32 p :=
    mem_eq_u32 h0 (hAt 1 (by decide)) (hAt 2 (by decide)) (hAt 3 (by decide))
  have hP4 : ∀ k : UInt64, k.toNat < 4 → s1.mem (p + 4 + k) = s2.mem (p + 4 + k) := by
    intro k hk
    have hEq : p + 4 + k = p + (4 + k) := UInt64.add_assoc p 4 k
    rw [hEq]
    apply hAt
    have : (4 : UInt64).toNat = 4 := rfl
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  have h40 : s1.mem (p + 4) = s2.mem (p + 4) := by
    have := hP4 0 (by decide)
    simpa using this
  have hH : s1.readU32 (p + 4) = s2.readU32 (p + 4) :=
    mem_eq_u32 h40 (hP4 1 (by decide)) (hP4 2 (by decide)) (hP4 3 (by decide))
  unfold SvmState.readU64
  rw [hL, hH]

theorem mem_eq_pubkey_span {s1 s2 : SvmState} {p : Ptr}
    (hNW : p.toNat + 32 ≤ 2 ^ 64)
    (h : ∀ x, inSpan p 32 x → s1.mem x = s2.mem x) :
    readPubkey s1 p = readPubkey s2 p := by
  have hW : ∀ off : UInt64, off.toNat + 8 ≤ 32 → s1.readU64 (p + off) = s2.readU64 (p + off) := by
    intro off hFit
    have hP : (p + off).toNat = p.toNat + off.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    exact mem_eq_u64_span (by omega) fun x hx => h x (by
      unfold inSpan at hx ⊢
      have : (8 : UInt64).toNat = 8 := rfl
      have : (32 : UInt64).toNat = 32 := rfl
      rw [hP] at hx
      omega)
  unfold readPubkey
  have h0 : s1.readU64 p = s2.readU64 p := by
    have := hW 0 (by decide)
    simpa using this
  rw [h0, hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]

theorem slot_u64_eq {s1 s2 : SvmState} {p off : Ptr} {sz : Nat}
    (hFits : p.toNat + 88 + sz < 2 ^ 64)
    (hOff : off.toNat + 8 ≤ 88 + sz)
    (hMem : ∀ x, p.toNat ≤ x.toNat → x.toNat < p.toNat + 88 + sz → s1.mem x = s2.mem x) :
    s1.readU64 (p + off) = s2.readU64 (p + off) := by
  have hP : (p + off).toNat = p.toNat + off.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  refine mem_eq_u64_span (by omega) fun x hx => hMem x ?_ ?_
  · unfold inSpan at hx
    omega
  · unfold inSpan at hx
    have : (8 : UInt64).toNat = 8 := rfl
    omega

theorem slot_pubkey_eq {s1 s2 : SvmState} {p off : Ptr} {sz : Nat}
    (hFits : p.toNat + 88 + sz < 2 ^ 64)
    (hOff : off.toNat + 32 ≤ 88 + sz)
    (hMem : ∀ x, p.toNat ≤ x.toNat → x.toNat < p.toNat + 88 + sz → s1.mem x = s2.mem x) :
    readPubkey s1 (p + off) = readPubkey s2 (p + off) := by
  have hP : (p + off).toNat = p.toNat + off.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  refine mem_eq_pubkey_span (by omega) fun x hx => hMem x ?_ ?_
  · unfold inSpan at hx
    omega
  · unfold inSpan at hx
    have : (32 : UInt64).toNat = 32 := rfl
    omega

theorem slot_u32_eq {s1 s2 : SvmState} {p off : Ptr} {sz : Nat}
    (hFits : p.toNat + 88 + sz < 2 ^ 64)
    (hOff : off.toNat + 4 ≤ 88 + sz)
    (hMem : ∀ x, p.toNat ≤ x.toNat → x.toNat < p.toNat + 88 + sz → s1.mem x = s2.mem x) :
    s1.readU32 (p + off) = s2.readU32 (p + off) := by
  have hAt : ∀ k : UInt64, k.toNat < 4 → s1.mem (p + off + k) = s2.mem (p + off + k) := by
    intro k hk
    have hP : (p + off).toNat = p.toNat + off.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hQ : (p + off + k).toNat = p.toNat + off.toNat + k.toNat := by
      rw [UInt64.toNat_add, hP, Nat.mod_eq_of_lt (by omega)]
    exact hMem _ (by omega) (by omega)
  have h0 : s1.mem (p + off) = s2.mem (p + off) := by
    have := hAt 0 (by decide)
    simpa using this
  exact mem_eq_u32 h0 (hAt 1 (by decide)) (hAt 2 (by decide)) (hAt 3 (by decide))

/-- `readU32` depends on the four bytes at `p` only. -/
theorem u32_eq_of_mem4 {s1 s2 : SvmState} {p : Ptr} (hFit : p.toNat + 4 < 2 ^ 64)
    (hMem : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + 4 → s1.mem x = s2.mem x) :
    s1.readU32 p = s2.readU32 p := by
  have hAt : ∀ k : UInt64, k.toNat < 4 → s1.mem (p + k) = s2.mem (p + k) := by
    intro k hk
    have hP : (p + k).toNat = p.toNat + k.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    exact hMem _ (by omega) (by omega)
  have h0 : s1.mem p = s2.mem p := by
    have := hAt 0 (by decide)
    simpa using this
  exact mem_eq_u32 h0 (hAt 1 (by decide)) (hAt 2 (by decide)) (hAt 3 (by decide))

theorem writeU32_meta (s : SvmState) (p : Ptr) (v : UInt32) :
    (s.writeU32 p v).cpiHandler = s.cpiHandler ∧
    (s.writeU32 p v).callerSlotPrivileges = s.callerSlotPrivileges ∧
    (s.writeU32 p v).stackSp = s.stackSp :=
  ⟨rfl, rfl, rfl⟩

theorem writeU64_meta (s : SvmState) (p : Ptr) (v : UInt64) :
    (s.writeU64 p v).cpiHandler = s.cpiHandler ∧
    (s.writeU64 p v).callerSlotPrivileges = s.callerSlotPrivileges ∧
    (s.writeU64 p v).stackSp = s.stackSp :=
  ⟨rfl, rfl, rfl⟩

theorem pubkeyCopy_preserves_meta {dst src : Ptr} {s s' : SvmState}
    (h : pubkeyCopy dst src s = .ok () s') :
    s'.cpiHandler = s.cpiHandler ∧
    s'.callerSlotPrivileges = s.callerSlotPrivileges ∧
    s'.stackSp = s.stackSp := by
  unfold pubkeyCopy at h
  svm_symexec h
  rw [hs₄, hs₃, hs₂, hs₁]
  exact ⟨rfl, rfl, rfl⟩

theorem slot_nonDup_all {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (hB : GovTxBounds c ms sg ix) :
    ∀ j : Fin ms.length, (canonical hB.1 pid).nonDup j = true := by
  intro j
  have := (strictPrefix (n := ms.length) (pid := pid) hB).full j j.isLt
  simpa [strictPrefix, StrictInput.Prefix.slots] using this

theorem slot_isDup_false {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (hB : GovTxBounds c ms sg ix)
    {j : Nat} (hj : j < ms.length) :
    ((txAccSpecs c ms sg)[j]'(txAcc_len hj)).isDup = false := by
  have h := slot_nonDup_all (pid := pid) hB ⟨j, hj⟩
  change !((txAccSpecs c ms sg)[j]'(txAcc_len hj)).isDup = true at h
  cases hD : ((txAccSpecs c ms sg)[j]'(txAcc_len hj)).isDup
  · rfl
  · rw [hD] at h
    exact Bool.noConfusion h

private theorem writeBytes_callerSlotPrivileges (bs : List UInt8) (s : SvmState) (p : Ptr) :
    (s.writeBytes p bs).callerSlotPrivileges = s.callerSlotPrivileges := by
  induction bs generalizing s p with
  | nil => rfl
  | cons b tl ih => exact ih (s.writeU8 p b) (p + 1)

theorem tryFindProgramAddress_preserves_callerPriv
    {seedsPtr seedsLen programIdPtr addressPtr bumpPtr : UInt64} {s s' : SvmState} {rc : UInt64}
    (h : LeanSVM.tryFindProgramAddress seedsPtr seedsLen programIdPtr addressPtr bumpPtr s = .ok rc s') :
    s'.callerSlotPrivileges = s.callerSlotPrivileges := by
  unfold LeanSVM.tryFindProgramAddress sysTryFindProgramAddress at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
        rfl
      · rename_i seedBytes _ _
        unfold tryFindPdaDecoded at h
        dsimp only at h
        cases hFind : tryFindPda seedBytes (s.readBytes programIdPtr 32) with
        | none =>
          rw [hFind] at h
          cases h
          rfl
        | some p =>
          rcases p with ⟨digest, bump⟩
          rw [hFind] at h
          dsimp only [applyPdaResult] at h
          split at h
          · cases h
          · cases h
            exact writeBytes_callerSlotPrivileges _ _ _

/-- `derivePda` only writes inside the stack region `< STACK_MEM_HI ≤ ACC_MEM_LO`, decreases
    `stackSp` by at most `104`, and preserves `cpiHandler` and `callerSlotPrivileges`. -/
theorem derivePda_ok {tag : UInt32} {k1 k2 k2Len progId : Ptr} {s s' : SvmState} {buf : Ptr}
    (hLo : STACK_MEM_LO.toNat + 104 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : derivePda tag k1 k2 k2Len progId s = .ok buf s') :
    s'.cpiHandler = s.cpiHandler ∧
    s'.callerSlotPrivileges = s.callerSlotPrivileges ∧
    s.stackSp.toNat - 104 ≤ s'.stackSp.toNat ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  unfold derivePda at hRun
  svm_symexec hRun
  obtain ⟨rc, sPda, hFind, hTail⟩ := (bind_ok_iff ..).mp hRun
  svm_symexec hTail
  subst hpost
  subst hret
  have hCmp : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h10Meta : s₁₀.cpiHandler = s.cpiHandler ∧
      s₁₀.callerSlotPrivileges = s.callerSlotPrivileges ∧
      s₁₀.stackSp = buf := by
    rw [hs₁₀, hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
    exact ⟨rfl, rfl, rfl⟩
  have hAddrNoWrap : (buf + 72).toNat + 32 ≤ 2 ^ 64 := by
    have h72 : (72 : UInt64).toNat = 72 := rfl
    have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    rw [UInt64.toNat_add, h72, Nat.mod_eq_of_lt (by omega)]
    omega
  have hPdaMeta := tryFindProgramAddress_preservesMeta _ _ _ _ _ s₁₀ rc s' hFind
  have hPdaPriv := tryFindProgramAddress_preserves_callerPriv hFind
  have hPdaSp := tryFindProgramAddress_preservesStackSp _ _ _ _ _ s₁₀ rc s' hFind
  refine ⟨hPdaMeta.2.2.2.2.2.2.2.trans h10Meta.1,
    hPdaPriv.trans h10Meta.2.1,
    by
      rw [hPdaSp, h10Meta.2.2]
      omega,
    by
      rw [hPdaSp]
      exact hframe.spLe,
    fun x hx => ?_⟩
  have h1 : s'.mem x = s₁₀.mem x := by
    refine WritesWithin.tryFindProgramAddress _ _ _ _ _ hAddrNoWrap s₁₀ rc s' hFind x ?_
    intro hIn
    rcases hIn with hA | hB
    · unfold inSpan at hA
      have h72 : (72 : UInt64).toNat = 72 := rfl
      have : (32 : UInt64).toNat = 32 := rfl
      have hP : (buf + 72).toNat = buf.toNat + 72 := by
        rw [UInt64.toNat_add, h72, Nat.mod_eq_of_lt (by
          have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
          omega)]
      omega
    · unfold inSpan at hB
      have h4 : (4 : UInt64).toNat = 4 := rfl
      have : (1 : UInt64).toNat = 1 := rfl
      have hP : (buf + 4).toNat = buf.toNat + 4 := by
        rw [UInt64.toNat_add, h4, Nat.mod_eq_of_lt (by
          have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
          omega)]
      omega
  have h2 : s₁₀.mem x = s.mem x := hframe.mem x (by
    intro hW
    grind [SymExec.WSpan])
  exact h1.trans h2

/-- Extract all committed SPL Token v1 account fields (`owner`, `size = 165`, `splAmount`, `splOwner`,
    `splDelegateOpt`, `splIsNative`, `splState`, `lamports ≠ 0`) from a live writable `WritableSlotCommit`. -/
theorem commit_spl_slot_facts {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState} {j : Nat}
    (hB : GovTxBounds c ms sg ix) (hj : j < ms.length)
    (hF : SlotFacts (canonical hB.1 pid) j hj)
    (hSzPre : (c.acctOrEmpty (ms[j]'hj).key).data.size = 165)
    (hC : WritableSlotCommit c ms sg sPost j hj)
    (hLamPost : sPost.readU64 ((canonical hB.1 pid).slotPtr j + ABI.accLamportsOffset) ≠ 0)
    (hOwn : accOwner sPost ((canonical hB.1 pid).slotPtr j) = splTokenProgId)
    (hLen : sPost.readU64 ((canonical hB.1 pid).slotPtr j + ABI.accDataLenOffset) = 165) :
    ∃ a', (commitTx c ms sg sPost).accts (ms[j]'hj).key = some a' ∧
      a'.owner = splTokenProgId ∧ a'.data.size = 165 ∧
      a'.splAmount = splBalance sPost ((canonical hB.1 pid).slotPtr j) ∧
      a'.splOwner = splOwner sPost ((canonical hB.1 pid).slotPtr j) ∧
      a'.splDelegateOpt = sPost.readU32 (AccountView.dataPtr ((canonical hB.1 pid).slotPtr j) + 72) ∧
      a'.splIsNative = sPost.readU32 (AccountView.dataPtr ((canonical hB.1 pid).slotPtr j) + 109) ∧
      a'.splState = splState sPost ((canonical hB.1 pid).slotPtr j) ∧
      a'.lamports ≠ 0 := by
  have hLenNat : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset)).toNat = 165 := by
    change (sPost.readU64 ((canonical hB.1 pid).slotPtr j + ABI.accDataLenOffset)).toNat = 165
    rw [hLen]
    rfl
  have hSv := (hF.spanValid (w := 165) (Nat.le_of_eq hSzPre.symm)).2
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)).toNat +
      (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
    rw [hLenNat]
    exact hSv
  refine ⟨_, hC.lookup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hO := hC.owner
    rw [hC.acct] at hO
    exact hO.trans hOwn
  · have hSz := hC.size
    rw [hC.acct] at hSz
    exact hSz.trans hLenNat
  · have hR := hC.readU64 64 (by omega) (by
      change (AccountView.dataPtr ((canonical hB.1 pid).slotPtr j)).toNat + 64 + 8 ≤ 2 ^ 64
      omega)
    rw [hC.acct] at hR
    exact hR
  · have hR := hC.readPubkey 32 (by omega) hNW
    rw [hC.acct] at hR
    exact hR
  · have hR := hC.readU32 72 (by omega) hNW
    rw [hC.acct] at hR
    exact hR
  · have hR := hC.readU32 109 (by omega) hNW
    rw [hC.acct] at hR
    exact hR
  · have hR := hC.readU8 108 (by omega)
    rw [hC.acct] at hR
    exact hR
  · have hL := hC.lamports
    rw [hC.acct] at hL
    exact hL.symm ▸ hLamPost

/-- `commit_spl_slot_facts` for the close-authority option. -/
theorem commit_spl_slot_closeAuth {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState} {j : Nat}
    (hB : GovTxBounds c ms sg ix) (hj : j < ms.length)
    (hF : SlotFacts (canonical hB.1 pid) j hj)
    (hSzPre : (c.acctOrEmpty (ms[j]'hj).key).data.size = 165)
    (hC : WritableSlotCommit c ms sg sPost j hj)
    (hLen : sPost.readU64 ((canonical hB.1 pid).slotPtr j + ABI.accDataLenOffset) = 165) :
    ∃ a', (commitTx c ms sg sPost).accts (ms[j]'hj).key = some a' ∧
      a'.splCloseAuthOpt = sPost.readU32 (AccountView.dataPtr ((canonical hB.1 pid).slotPtr j) + 129) := by
  have hLenNat : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset)).toNat = 165 := by
    change (sPost.readU64 ((canonical hB.1 pid).slotPtr j + ABI.accDataLenOffset)).toNat = 165
    rw [hLen]
    rfl
  have hSv := (hF.spanValid (w := 165) (Nat.le_of_eq hSzPre.symm)).2
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)).toNat +
      (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
    rw [hLenNat]
    exact hSv
  refine ⟨_, hC.lookup, ?_⟩
  have hR := hC.readU32 129 (by omega) hNW
  rw [hC.acct] at hR
  exact hR

/-- For any key `k` whose serialized slot memory (from `+40` through end of data) is preserved
    between `b.sPre` and `sPost`, `commitTx` either preserves `c.accts k` unchanged or reaps it
    to `none` (only when `(c.acctOrEmpty k).lamports = 0`). -/
theorem commit_slot_frame {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState} {k : Pubkey}
    (hB : GovTxBounds c ms sg ix)
    (hMem : ∀ (j : Nat) (hj : j < ms.length), (ms[j]'hj).key = k →
      ∀ y : Ptr,
        ((canonical hB.1 pid).slotPtr j).toNat + 40 ≤ y.toNat →
        y.toNat < ((canonical hB.1 pid).slotPtr j).toNat + 88 + (c.acctOrEmpty k).data.size →
        sPost.mem y = (canonical hB.1 pid).sPre.mem y) :
    (commitTx c ms sg sPost).accts k = c.accts k ∨
      ((commitTx c ms sg sPost).accts k = none ∧ (c.acctOrEmpty k).lamports = 0) := by
  let b := canonical hB.1 pid
  have hNd := slot_nonDup_all (pid := pid) hB
  have hReapOfZero : (c.acctOrEmpty k).lamports = 0 → metaIsWritable ms k = true →
      (commitTx c ms sg sPost).accts k = none := by
    intro hLam0Pre hWr
    unfold metaIsWritable at hWr
    obtain ⟨m, hmMem, hmPred⟩ := List.any_eq_true.mp hWr
    simp only [Bool.and_eq_true, beq_iff_eq] at hmPred
    obtain ⟨j, hj, hMj⟩ := List.mem_iff_getElem.mp hmMem
    have hk : (ms[j]'hj).key = k := hMj ▸ hmPred.1
    have hFj := slotFacts b hj (hNd ⟨j, hj⟩)
    have hLam0 : sPost.readU64 (b.slotPtr j + ABI.accLamportsOffset) = 0 := by
      have hFits := hFj.fits
      have hOff : ABI.accLamportsOffset.toNat = 72 := rfl
      have hP : (b.slotPtr j + ABI.accLamportsOffset).toNat = (b.slotPtr j).toNat + 72 := by
        rw [UInt64.toNat_add, hOff, Nat.mod_eq_of_lt (by omega)]
      have hEq : sPost.readU64 (b.slotPtr j + ABI.accLamportsOffset) =
          b.sPre.readU64 (b.slotPtr j + ABI.accLamportsOffset) :=
        mem_eq_u64_span (by omega) fun y hy => by
          unfold inSpan at hy
          rw [hP] at hy
          have h8 : (8 : UInt64).toNat = 8 := rfl
          exact hMem j hj hk y (by change (b.slotPtr j).toNat + 40 ≤ y.toNat
                                   omega) (by change y.toNat < (b.slotPtr j).toNat + 88 + (c.acctOrEmpty k).data.size
                                              omega)
      rw [hEq, hFj.lamports]
      change (c.acctOrEmpty (ms[j]'hj).key).lamports = 0
      rw [hk]
      exact hLam0Pre
    exact commitTx_slot_reaped c ms sg sPost (by
      unfold metaIsWritable
      exact List.any_eq_true.mpr ⟨m, hmMem, by simp [hmPred.1, hmPred.2]⟩)
      hj hk (slot_isDup_false (pid := pid) hB hj) hLam0
  cases hOld : c.accts k with
  | none =>
    have hZ : (c.acctOrEmpty k).lamports = 0 := by simp [Chain.acctOrEmpty, hOld]
    by_cases hWr : metaIsWritable ms k = true
    · exact .inr ⟨hReapOfZero hZ hWr, hZ⟩
    · exact .inl ((commitTx_readOnly_eq c ms sg sPost (Bool.eq_false_iff.mpr hWr)).trans hOld)
  | some a =>
    by_cases hLam : a.lamports = 0
    · have hZ : (c.acctOrEmpty k).lamports = 0 := by simp [Chain.acctOrEmpty, hOld, hLam]
      by_cases hWr : metaIsWritable ms k = true
      · exact .inr ⟨hReapOfZero hZ hWr, hZ⟩
      · exact .inl ((commitTx_readOnly_eq c ms sg sPost (Bool.eq_false_iff.mpr hWr)).trans hOld)
    · left
      refine (commit_slot_kept (progId := pid) (hCpi := defaultCpiHandler) (linked := [])
        hB.1 hOld (fun _ => hLam) ?_).1
      intro j hj hk _ x y hy
      have hFj := slotFacts b hj (hNd ⟨j, hj⟩)
      have hFits := hFj.fits
      have hEqA : (c.acctOrEmpty k).data.size = a.data.size := by
        simp [Chain.acctOrEmpty, hOld]
      have hP : (x + 40).toNat = (b.slotPtr j).toNat + 40 := by
        change (b.slotPtr j + 40).toNat = _
        have : (40 : UInt64).toNat = 40 := rfl
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
        omega
      unfold inSpanNat at hy
      rw [hP] at hy
      exact hMem j hj hk y (by change (b.slotPtr j).toNat + 40 ≤ y.toNat
                               omega) (by change y.toNat < (b.slotPtr j).toNat + 88 + (c.acctOrEmpty k).data.size
                                          omega)

theorem commit_slot_kept_or_reaped {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState} {k : Pubkey}
    (hB : GovTxBounds c ms sg ix)
    (hMem : ∀ (j : Nat) (hj : j < ms.length), (ms[j]'hj).key = k →
      ∀ y : Ptr,
        ((canonical hB.1 pid).slotPtr j).toNat + 40 ≤ y.toNat →
        y.toNat < ((canonical hB.1 pid).slotPtr j).toNat + 88 + (c.acctOrEmpty k).data.size →
        sPost.mem y = (canonical hB.1 pid).sPre.mem y) :
    (commitTx c ms sg sPost).accts k = c.accts k ∨ (commitTx c ms sg sPost).accts k = none :=
  (commit_slot_frame hB hMem).imp_right And.left

theorem acct_eq_of_frame {c c' : Chain} {k : Pubkey} {a : ChainAcct}
    (hF : c'.accts k = c.accts k ∨ (c'.accts k = none ∧ (c.acctOrEmpty k).lamports = 0))
    (hOld : c.accts k = some a) (hLam : a.lamports ≠ 0) :
    c'.accts k = some a := by
  rcases hF with hEq | ⟨_, hZ⟩
  · exact hEq.trans hOld
  · exfalso
    simp [Chain.acctOrEmpty, hOld] at hZ
    exact hLam hZ

theorem commit_spl_post_size {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState} {j : Nat}
    (hB : GovTxBounds c ms sg ix) (hj : j < ms.length)
    (hWr : metaIsWritable ms (ms[j]'hj).key = true)
    (hLen : sPost.readU64 ((canonical hB.1 pid).slotPtr j + ABI.accDataLenOffset) = 165)
    {a' : ChainAcct} (hAt : (commitTx c ms sg sPost).accts (ms[j]'hj).key = some a') :
    a'.data.size = 165 := by
  have hLamNz : sPost.readU64 ((canonical hB.1 pid).slotPtr j + ABI.accLamportsOffset) ≠ 0 := by
    intro hZ
    have hNone := commitTx_slot_reaped c ms sg sPost hWr hj rfl (slot_isDup_false (pid := pid) hB hj) hZ
    rw [hNone] at hAt
    cases hAt
  have hC : WritableSlotCommit c ms sg sPost j hj :=
    commit_writable_slot hj (slot_isDup_false (pid := pid) hB hj) hWr hLamNz
  have hLk := hC.lookup
  rw [hLk] at hAt
  cases Option.some.inj hAt
  have hSz := hC.size
  rw [hC.acct] at hSz
  rw [hSz]
  change (sPost.readU64 ((canonical hB.1 pid).slotPtr j + ABI.accDataLenOffset)).toNat = 165
  rw [hLen]
  rfl

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs."

end Percolator.Governance.Proofs
