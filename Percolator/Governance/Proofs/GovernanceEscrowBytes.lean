import Percolator.Governance.Audit.Governance
import Percolator.Governance.Proofs.Governance
import Percolator.Governance.Proofs.GovernanceLock
import Percolator.Governance.Proofs.GovernanceUnlockRev
import Percolator.Governance.Proofs.GovernanceOpsInitCreate
import Percolator.Governance.Proofs.GovernanceOp4CastVote
import Percolator.Governance.Proofs.GovernanceOp6Alloc
import Percolator.Governance.Proofs.GovernanceOpsClose

/-!
# Percolator.Governance.Proofs.GovernanceEscrowBytes

Shared full-op helpers (all Ops 0–10 + unknown) and proof of
`escrowBytesOnlyOwnerOrVoteLock_proved : EscrowBytesOnlyOwnerOrVoteLock`
over REAL compiled `Percolator.GovernanceModule.dispatch`.
-/
namespace Percolator.Governance.Proofs

open LeanSVM
open LeanSVM.Verify
open LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.DslLedger
open LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.SplTokenSpecs
open Percolator.GovernanceModule
open Percolator.Governance.Impl
open Percolator.Governance.Audit

/-! ### 1. Shared Chain, `escrowContrib`, `sumKeys`, and Tag Helpers -/

theorem govOk_false_accts_eq {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (hFalse : govOk c pid ms sg ix = false) :
    (runGov c pid ms sg ix).accts = c.accts := by
  unfold govOk Contract.succeeded at hFalse
  unfold runGov executeChainTxn
  dsimp only
  cases hD : GovernanceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok _ _ =>
    rw [hD] at hFalse
    exact Bool.noConfusion hFalse
  | err _ _ => rfl

theorem escrowContrib_none (pid realm k : Pubkey) :
    escrowContrib pid realm k none = 0 := rfl

theorem escrowContrib_of_size_ne {pid realm k : Pubkey} {a : ChainAcct}
    (hNe : a.data.size ≠ VoteEscrow.size.toNat) :
    escrowContrib pid realm k (some a) = 0 := by
  unfold escrowContrib
  have hF : (a.data.size == VoteEscrow.size.toNat) = false := beq_false_of_ne hNe
  simp [hF]

theorem escrowContrib_of_magic_ne {pid realm k : Pubkey} {a : ChainAcct}
    (hNe : (VoteEscrow.readBytes a.data).magic ≠ GOV_ESCROW_MAGIC) :
    escrowContrib pid realm k (some a) = 0 := by
  unfold escrowContrib
  have hF : ((VoteEscrow.readBytes a.data).magic == GOV_ESCROW_MAGIC) = false := beq_false_of_ne hNe
  simp [hF]

theorem escrowContrib_of_realm_ne {pid realm k : Pubkey} {a : ChainAcct}
    (hNe : (VoteEscrow.readBytes a.data).realm ≠ realm) :
    escrowContrib pid realm k (some a) = 0 := by
  unfold escrowContrib
  have hF : ((VoteEscrow.readBytes a.data).realm == realm) = false := beq_false_of_ne hNe
  simp [hF]

theorem escrowContrib_eq_amount {pid realm k : Pubkey} {a : ChainAcct}
    (hOwn : a.owner = pid) (hSz : a.data.size = VoteEscrow.size.toNat)
    (hMag : (VoteEscrow.readBytes a.data).magic = GOV_ESCROW_MAGIC)
    (hRealm : (VoteEscrow.readBytes a.data).realm = realm) :
    escrowContrib pid realm k (some a) = (VoteEscrow.readBytes a.data).amount.toNat := by
  unfold escrowContrib
  simp [hOwn, hSz, hMag, hRealm]

theorem escrowContrib_le_of_frame {pid realm k : Pubkey} {c c' : Chain}
    (hF : c'.accts k = c.accts k ∨ (c'.accts k = none ∧ (c.acctOrEmpty k).lamports = 0)) :
    escrowContrib pid realm k (c'.accts k) ≤ escrowContrib pid realm k (c.accts k) := by
  rcases hF with hEq | ⟨hNone, _⟩
  · rw [hEq]
    exact Nat.le_refl _
  · rw [hNone, escrowContrib_none]
    exact Nat.zero_le _

theorem escrowContrib_eq_of_data {pid realm k : Pubkey} {a1 a2 : ChainAcct}
    (hO : a1.owner = a2.owner) (hD : a1.data = a2.data) :
    escrowContrib pid realm k (some a1) = escrowContrib pid realm k (some a2) := by
  unfold escrowContrib
  simp [hO, hD]

theorem escrowContrib_le_of_dest {pid realm k : Pubkey} {c c' : Chain}
    (hD : ∀ a', c'.accts k = some a' → a'.owner = (c.acctOrEmpty k).owner ∧ a'.data = (c.acctOrEmpty k).data) :
    escrowContrib pid realm k (c'.accts k) ≤ escrowContrib pid realm k (c.accts k) := by
  cases hPost : c'.accts k with
  | none =>
    rw [escrowContrib_none]
    exact Nat.zero_le _
  | some a' =>
    obtain ⟨hO, hDat⟩ := hD a' hPost
    cases hPre : c.accts k with
    | none =>
      have hSz0 : a'.data.size = 0 := by
        rw [hDat]
        simp [Chain.acctOrEmpty, hPre]
      have hNeSz : a'.data.size ≠ VoteEscrow.size.toNat := by
        rw [hSz0]
        decide
      rw [escrowContrib_of_size_ne hNeSz]
      exact Nat.zero_le _
    | some a =>
      have hO' : a'.owner = a.owner := by
        simpa [Chain.acctOrEmpty, hPre] using hO
      have hDat' : a'.data = a.data := by
        simpa [Chain.acctOrEmpty, hPre] using hDat
      rw [escrowContrib_eq_of_data hO' hDat']
      exact Nat.le_refl _

theorem sumKeys_le_of_pointwise {κ α : Type} (f : κ → α → Nat)
    (ks : List κ) (db1 db2 : κ → α) (h : ∀ k ∈ ks, f k (db1 k) ≤ f k (db2 k)) :
    sumKeys f ks db1 ≤ sumKeys f ks db2 := by
  induction ks with
  | nil => exact Nat.le_refl 0
  | cons k rest ih =>
    simp only [sumKeys]
    have h1 := h k List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem k hx))
    omega

theorem sumKeys_add_at {κ α : Type} [DecidableEq κ] (f : κ → α → Nat)
    (ks : List κ) (hNd : ks.Nodup) (db1 db2 : κ → α) (t : κ) (d : Nat)
    (hAt : f t (db1 t) ≤ f t (db2 t) + d)
    (hOut : ∀ k ∈ ks, k ≠ t → f k (db1 k) ≤ f k (db2 k)) :
    sumKeys f ks db1 ≤ sumKeys f ks db2 + d := by
  induction ks with
  | nil =>
    simp only [sumKeys]
    omega
  | cons k rest ih =>
    rw [List.nodup_cons] at hNd
    simp only [sumKeys]
    by_cases hk : k = t
    · subst hk
      have hRest : sumKeys f rest db1 ≤ sumKeys f rest db2 :=
        sumKeys_le_of_pointwise f rest db1 db2 (fun x hx =>
          hOut x (List.mem_cons_of_mem k hx) (fun hEq => hNd.1 (hEq ▸ hx)))
      omega
    · have h1 := hOut k List.mem_cons_self hk
      have h2 := ih hNd.2 (fun x hx hNe => hOut x (List.mem_cons_of_mem k hx) hNe)
      omega

theorem sumKeys_sub_at {κ α : Type} [DecidableEq κ] (f : κ → α → Nat)
    (ks : List κ) (hNd : ks.Nodup) (db1 db2 : κ → α) (t : κ) (d : Nat)
    (hMem : t ∈ ks) (hAt : f t (db1 t) + d ≤ f t (db2 t))
    (hOut : ∀ k ∈ ks, k ≠ t → f k (db1 k) ≤ f k (db2 k)) :
    sumKeys f ks db1 + d ≤ sumKeys f ks db2 := by
  induction ks with
  | nil => cases hMem
  | cons k rest ih =>
    rw [List.nodup_cons] at hNd
    simp only [sumKeys]
    by_cases hk : k = t
    · subst hk
      have hRest : sumKeys f rest db1 ≤ sumKeys f rest db2 :=
        sumKeys_le_of_pointwise f rest db1 db2 (fun x hx =>
          hOut x (List.mem_cons_of_mem k hx) (fun hEq => hNd.1 (hEq ▸ hx)))
      omega
    · have hMemR : t ∈ rest := by
        rcases List.mem_cons.mp hMem with hEq | hR
        · exact absurd hEq.symm hk
        · exact hR
      have h1 := hOut k List.mem_cons_self hk
      have h2 := ih hNd.2 hMemR (fun x hx hNe => hOut x (List.mem_cons_of_mem k hx) hNe)
      omega

theorem realmEscrowSolvent_of_nonIncreasing
    {pid realmKey vaultKey escAuth : Pubkey} {accts accts' : Pubkey → Option ChainAcct}
    (hPre : RealmEscrowSolvent pid realmKey vaultKey escAuth accts)
    (hRealm : ∃ r', accts' realmKey = some r' ∧ r'.owner = pid ∧ r'.data.size = GovRealm.size.toNat ∧
      (GovRealm.readBytes r'.data).magic = GOV_REALM_MAGIC ∧
      (GovRealm.readBytes r'.data).escrowVault = vaultKey ∧ r'.lamports ≠ 0)
    (hVault : ∃ v', accts' vaultKey = some v' ∧ v'.owner = splTokenProgId ∧ v'.data.size = 165 ∧
      v'.splOwner = escAuth ∧ v'.splDelegateOpt = 0 ∧ v'.splIsNative = 0 ∧ v'.splState = 1 ∧
      v'.lamports ≠ 0 ∧ vaultSplBalance accts vaultKey ≤ v'.splAmount.toNat)
    (hContrib : ∀ k, escrowContrib pid realmKey k (accts' k) ≤ escrowContrib pid realmKey k (accts k)) :
    RealmEscrowSolvent pid realmKey vaultKey escAuth accts' := by
  obtain ⟨_, _, ks, hNd, hCov, hSolv⟩ := hPre
  obtain ⟨v', hVLk, hVO, hVSz, hVSplO, hVDel, hVNat, hVSt, hVLam, hVGe⟩ := hVault
  refine ⟨hRealm, ⟨v', hVLk, hVO, hVSz, hVSplO, hVDel, hVNat, hVSt, hVLam⟩, ks, hNd, ?_, ?_⟩
  · intro k hNz
    exact hCov k (fun h0 => hNz (Nat.eq_zero_of_le_zero (h0 ▸ hContrib k)))
  · unfold LedgerSpec.Solvent KeyedLedger.total escrowLedger at hSolv ⊢
    dsimp only at hSolv ⊢
    have hSum := sumKeys_le_of_pointwise (escrowContrib pid realmKey) ks accts' accts
      (fun k _ => hContrib k)
    have hVB : vaultSplBalance accts' vaultKey = v'.splAmount.toNat := by
      simp [vaultSplBalance, hVLk]
    rw [hVB]
    exact Nat.le_trans hSum (Nat.le_trans hSolv hVGe)

theorem realm_magic_ne_escrow {a : ChainAcct}
    (hR : (GovRealm.readBytes a.data).magic = GOV_REALM_MAGIC) :
    (VoteEscrow.readBytes a.data).magic ≠ GOV_ESCROW_MAGIC ∧
    (VoteEscrow.readBytes a.data).magic ≠ 0 := by
  have hEq : (VoteEscrow.readBytes a.data).magic = (GovRealm.readBytes a.data).magic := rfl
  rw [hEq, hR]
  exact ⟨by decide, by decide⟩

theorem tag_cases_lt11 {x : UInt8} (h : x.toNat < 11) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨
    x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 := by
  have hEq : ∀ n : Nat, n < 11 → x.toNat = n → x = UInt8.ofNat n := by
    intro n hn hxn
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    simp [hxn, Nat.mod_eq_of_lt (by omega : n < 256)]
  have hDisj : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 ∨ x.toNat = 4 ∨
      x.toNat = 5 ∨ x.toNat = 6 ∨ x.toNat = 7 ∨ x.toNat = 8 ∨ x.toNat = 9 ∨ x.toNat = 10 := by
    omega
  rcases hDisj with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · exact .inl (hEq 0 (by decide) h0)
  · exact .inr (.inl (hEq 1 (by decide) h1))
  · exact .inr (.inr (.inl (hEq 2 (by decide) h2)))
  · exact .inr (.inr (.inr (.inl (hEq 3 (by decide) h3))))
  · exact .inr (.inr (.inr (.inr (.inl (hEq 4 (by decide) h4)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (hEq 5 (by decide) h5))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (hEq 6 (by decide) h6)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (hEq 7 (by decide) h7))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (hEq 8 (by decide) h8)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (hEq 9 (by decide) h9))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (hEq 10 (by decide) h10))))))))))

/-! ### 2. Dispatch Minimum-Account Extraction for All 11 Opcodes -/

private theorem min_accts_of_req {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {k : Nat} {sPost : SvmState}
    (hB : AgaveTxBounds c ms sg ix) (hk : k < 2 ^ 64)
    {bCond : Bool} (hCond : bCond = true → UInt64.ofNat k ≤ UInt64.ofNat ms.length)
    {err : UInt64} {s1 : SvmState}
    (hReq : SolanaM.require bCond err s1 = .ok () sPost) :
    k ≤ ms.length := by
  have hTrue := (require_ok_elim hReq).1
  have hLe := hCond hTrue
  have hMod : ms.length < 2 ^ 64 := Nat.lt_of_le_of_lt hB.1 (by decide)
  have hNat := UInt64.le_iff_toNat_le.mp hLe
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hMod] at hNat
  exact hNat

private theorem parseIxOnly_eq_sPre {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (hB : AgaveTxBounds c ms sg ix)
    {r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr} {s1 : SvmState}
    (hP : Input.parseIxOnly ACC_MEM_LO (canonical hB pid).sPre = .ok r s1) :
    r.1 = UInt64.ofNat ms.length ∧ s1 = (canonical hB pid).sPre := by
  rw [(TxForward.fwd_parseIxOnly (canonical hB pid)).run] at hP
  obtain ⟨h1, h2⟩ := SvmStep.ok.inj hP
  exact ⟨congrArg Prod.fst h1.symm, h2.symm⟩

private theorem loadU64_numAcc_eq {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (hB : AgaveTxBounds c ms sg ix)
    {n : UInt64} {s1 : SvmState}
    (hL : loadU64 ACC_MEM_LO 0 (canonical hB pid).sPre = .ok n s1) :
    n = UInt64.ofNat ms.length ∧ s1 = (canonical hB pid).sPre :=
  SvmStep.ok.inj (hL.symm.trans (numAccounts_sPre (pid := pid) hB))

theorem dispatch_min_accts_core {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hB : GovTxBounds c ms sg ix) (hPos : 0 < ix.size) (hOk : govOk c pid ms sg ix = true) :
    let op := byteArrayRead ix 0
    (op = 0 → 4 ≤ ms.length) ∧ (op = 1 → 7 ≤ ms.length) ∧ (op = 2 → 8 ≤ ms.length) ∧
    (op = 3 → 3 ≤ ms.length) ∧ (op = 4 → 4 ≤ ms.length) ∧ (op = 5 → 3 ≤ ms.length) ∧
    (op = 6 → 3 ≤ ms.length) ∧ (op = 7 → 3 ≤ ms.length) ∧ (op = 8 → 4 ≤ ms.length) ∧
    (op = 9 → 3 ≤ ms.length) ∧ (op = 10 → 4 ≤ ms.length) := by
  let b := canonical hB.1 pid
  have hS : b.sPre = serializeTx c ms sg ix pid := rfl
  cases hDisp : GovernanceModule.dispatch ACC_MEM_LO b.sPre with
  | err _ _ =>
    unfold govOk at hOk
    rw [← hS, hDisp] at hOk
    exact Bool.noConfusion hOk
  | ok u sPost =>
    cases u
    have hTag := dispatch_eq_of_tag (pid := pid) hB.1 hPos
    rw [hTag] at hDisp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hOp
      rw [hOp] at hDisp
      unfold handleInitGovRealm at hDisp
      obtain ⟨⟨n, a, i, p⟩, s1, hP, hT⟩ := (bind_ok_iff ..).mp hDisp
      obtain ⟨hN, hS1⟩ := parseIxOnly_eq_sPre hB.1 hP
      dsimp only at hN hT
      rw [hN, hS1] at hT
      obtain ⟨_, _, hReq, _⟩ := (bind_ok_iff ..).mp hT
      exact min_accts_of_req hB.1 (k := 4) (by decide)
        (fun h => of_decide_eq_true (Bool.and_eq_true .. |>.mp h).1) hReq
    · intro hOp
      rw [hOp] at hDisp
      unfold handleLockVoteCoins lockPrefix at hDisp
      obtain ⟨_, _, hPre, _⟩ := (bind_ok_iff ..).mp hDisp
      obtain ⟨⟨n, a, i, p⟩, s1, hP, hT⟩ := (bind_ok_iff ..).mp hPre
      obtain ⟨hN, hS1⟩ := parseIxOnly_eq_sPre hB.1 hP
      dsimp only at hN hT
      rw [hN, hS1] at hT
      obtain ⟨_, _, hReq, _⟩ := (bind_ok_iff ..).mp hT
      exact min_accts_of_req hB.1 (k := 7) (by decide)
        (fun h => of_decide_eq_true (Bool.and_eq_true .. |>.mp h).1) hReq
    · intro hOp
      rw [hOp] at hDisp
      unfold handleUnlockVoteCoins unlockPrefix at hDisp
      obtain ⟨_, _, hPre, _⟩ := (bind_ok_iff ..).mp hDisp
      obtain ⟨⟨n, a, i, p⟩, s1, hP, hT⟩ := (bind_ok_iff ..).mp hPre
      obtain ⟨hN, hS1⟩ := parseIxOnly_eq_sPre hB.1 hP
      dsimp only at hN hT
      rw [hN, hS1] at hT
      obtain ⟨_, _, hReq, _⟩ := (bind_ok_iff ..).mp hT
      exact min_accts_of_req hB.1 (k := 8) (by decide)
        (fun h => of_decide_eq_true (Bool.and_eq_true .. |>.mp h).1) hReq
    · intro hOp
      rw [hOp] at hDisp
      unfold handleCreateProposal at hDisp
      obtain ⟨⟨n, a, i, p⟩, s1, hP, hT⟩ := (bind_ok_iff ..).mp hDisp
      obtain ⟨hN, hS1⟩ := parseIxOnly_eq_sPre hB.1 hP
      dsimp only at hN hT
      rw [hN, hS1] at hT
      obtain ⟨_, _, hReq, _⟩ := (bind_ok_iff ..).mp hT
      exact min_accts_of_req hB.1 (k := 3) (by decide)
        (fun h => of_decide_eq_true (Bool.and_eq_true .. |>.mp h).1) hReq
    · intro hOp
      rw [hOp] at hDisp
      unfold handleCastVote at hDisp
      obtain ⟨⟨n, a, i, p⟩, s1, hP, hT⟩ := (bind_ok_iff ..).mp hDisp
      obtain ⟨hN, hS1⟩ := parseIxOnly_eq_sPre hB.1 hP
      dsimp only at hN hT
      rw [hN, hS1] at hT
      obtain ⟨_, _, hReq, _⟩ := (bind_ok_iff ..).mp hT
      exact min_accts_of_req hB.1 (k := 4) (by decide) of_decide_eq_true hReq
    · intro hOp
      rw [hOp] at hDisp
      unfold handleFinalizeProposal at hDisp
      obtain ⟨n, s1, hL, hT⟩ := (bind_ok_iff ..).mp hDisp
      obtain ⟨hN, hS1⟩ := loadU64_numAcc_eq hB.1 hL
      rw [hN, hS1] at hT
      obtain ⟨_, _, hReq, _⟩ := (bind_ok_iff ..).mp hT
      exact min_accts_of_req hB.1 (k := 3) (by decide) of_decide_eq_true hReq
    · intro hOp
      rw [hOp] at hDisp
      unfold handleAllocVoteRecord allocVotePrefix allocPrefix at hDisp
      obtain ⟨_, _, hPre, _⟩ := (bind_ok_iff ..).mp hDisp
      obtain ⟨⟨n, a, i, p⟩, s1, hP, hT⟩ := (bind_ok_iff ..).mp hPre
      obtain ⟨hN, hS1⟩ := parseIxOnly_eq_sPre hB.1 hP
      dsimp only at hN hT
      rw [hN, hS1] at hT
      obtain ⟨_, _, hReq, _⟩ := (bind_ok_iff ..).mp hT
      exact min_accts_of_req hB.1 (k := 3) (by decide)
        (fun h => of_decide_eq_true (Bool.and_eq_true .. |>.mp h).1) hReq
    · intro hOp
      rw [hOp] at hDisp
      unfold handleCloseVoteEscrow at hDisp
      obtain ⟨⟨n, a, i, p⟩, s1, hP, hT⟩ := (bind_ok_iff ..).mp hDisp
      obtain ⟨hN, hS1⟩ := parseIxOnly_eq_sPre hB.1 hP
      dsimp only at hN hT
      rw [hN, hS1] at hT
      obtain ⟨_, _, hReq, _⟩ := (bind_ok_iff ..).mp hT
      exact min_accts_of_req hB.1 (k := 3) (by decide) of_decide_eq_true hReq
    · intro hOp
      rw [hOp] at hDisp
      unfold handleCloseVoteRecord at hDisp
      obtain ⟨⟨n, a, i, p⟩, s1, hP, hT⟩ := (bind_ok_iff ..).mp hDisp
      obtain ⟨hN, hS1⟩ := parseIxOnly_eq_sPre hB.1 hP
      dsimp only at hN hT
      rw [hN, hS1] at hT
      obtain ⟨_, _, hReq, _⟩ := (bind_ok_iff ..).mp hT
      exact min_accts_of_req hB.1 (k := 4) (by decide) of_decide_eq_true hReq
    · intro hOp
      rw [hOp] at hDisp
      unfold handleCloseProposal at hDisp
      obtain ⟨⟨n, a, i, p⟩, s1, hP, hT⟩ := (bind_ok_iff ..).mp hDisp
      obtain ⟨hN, hS1⟩ := parseIxOnly_eq_sPre hB.1 hP
      dsimp only at hN hT
      rw [hN, hS1] at hT
      obtain ⟨_, _, hReq, _⟩ := (bind_ok_iff ..).mp hT
      exact min_accts_of_req hB.1 (k := 3) (by decide) of_decide_eq_true hReq
    · intro hOp
      rw [hOp] at hDisp
      unfold handleVetoProposal at hDisp
      obtain ⟨n, s1, hL, hT⟩ := (bind_ok_iff ..).mp hDisp
      obtain ⟨hN, hS1⟩ := loadU64_numAcc_eq hB.1 hL
      rw [hN, hS1] at hT
      obtain ⟨_, _, hReq, _⟩ := (bind_ok_iff ..).mp hT
      exact min_accts_of_req hB.1 (k := 4) (by decide) of_decide_eq_true hReq

/-! ### 3. Main Theorem: `EscrowBytesOnlyOwnerOrVoteLock` (All Ops 0–10 + Unknown) -/

theorem escrowBytesOnlyOwnerOrVoteLock_proved : EscrowBytesOnlyOwnerOrVoteLock := by
  intro c pid ms sg ix k a hB hOld hOwn hSz hMag hLam
  cases hOk : govOk c pid ms sg ix with
  | false =>
    left
    refine ⟨a, ?_, hOwn, rfl, hLam⟩
    rw [govOk_false_accts_eq hOk]
    exact hOld
  | true =>
    by_cases hZero : ix.size = 0
    · exfalso
      have hRej := (governanceRejectsUnknownOpcode_proved c pid ms sg ix hB (.inl hZero)).1
      rw [hOk] at hRej
      exact Bool.noConfusion hRej
    · have hPos : 0 < ix.size := Nat.pos_of_ne_zero hZero
      have hMin := dispatch_min_accts_core hB hPos hOk
      have hTagLt : (byteArrayRead ix 0).toNat < 11 := by
        by_cases hGe : 11 ≤ (byteArrayRead ix 0).toNat
        · exfalso
          have hRej := (governanceRejectsUnknownOpcode_proved c pid ms sg ix hB (.inr hGe)).1
          rw [hOk] at hRej
          exact Bool.noConfusion hRej
        · exact Nat.lt_of_not_le hGe
      rcases tag_cases_lt11 hTagLt with hOp | hOp | hOp | hOp | hOp | hOp | hOp | hOp | hOp | hOp | hOp
      · -- Op 0: InitGovRealm
        have hLen := hMin.1 hOp
        rcases ms with _ | ⟨realm, _ | ⟨mint, _ | ⟨vault, _ | ⟨tok, rest⟩⟩⟩⟩
        all_goals try (simp at hLen)
        have F := initRealm_step_facts hB hPos hOp hOk
        left
        have hNeR : k ≠ realm.key := by
          intro hEq
          subst hEq
          have hPre0 := F.realmMagicPre
          have hA : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).magic =
              (VoteEscrow.readBytes a.data).magic := by
            simp [Chain.acctOrEmpty, hOld, GovRealm.readBytes, VoteEscrow.readBytes,
              GovRealm.magicOff, VoteEscrow.magicOff]
          rw [hA, hMag] at hPre0
          exact absurd hPre0 (by decide)
        exact ⟨a, acct_eq_of_frame (F.frame k hNeR) hOld hLam, hOwn, rfl, hLam⟩
      · -- Op 1: LockVoteCoins
        have hLen := hMin.2.1 hOp
        rcases ms with _ | ⟨realm, _ | ⟨escrow, _ | ⟨voter, _ | ⟨voterTok, _ | ⟨mint, _ | ⟨vault, _ | ⟨tok, rest⟩⟩⟩⟩⟩⟩⟩
        all_goals try (simp at hLen)
        have F := lock_step_facts hB hPos hOp hOk
        by_cases hE : k = escrow.key
        · subst hE
          right
          have hMagNe0 : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).magic ≠ 0 := by
            simp only [Chain.acctOrEmpty, hOld, hMag]
            decide
          have hOwnEq := (F.existCheck hMagNe0).2.2
          have hOwA : (VoteEscrow.readBytes a.data).owner = voter.key := by
            simpa [Chain.acctOrEmpty, hOld] using hOwnEq
          exact ⟨hOwA ▸ F.voterSig, hPos, .inl hOp⟩
        · left
          have hNeVT : k ≠ voterTok.key := by
            intro hEq
            subst hEq
            have hS := F.vtSz
            simp [Chain.acctOrEmpty, hOld, hSz] at hS
            exact absurd hS (by decide)
          have hNeV : k ≠ vault.key := by
            intro hEq
            subst hEq
            have hS := F.vaultSz
            simp [Chain.acctOrEmpty, hOld, hSz] at hS
            exact absurd hS (by decide)
          exact ⟨a, acct_eq_of_frame (F.frame k hE hNeVT hNeV) hOld hLam, hOwn, rfl, hLam⟩
      · -- Op 2: UnlockVoteCoins
        have hLen := hMin.2.2.1 hOp
        rcases ms with _ | ⟨realm, _ | ⟨escrow, _ | ⟨owner,
          _ | ⟨ownerTok, _ | ⟨mint, _ | ⟨vault, _ | ⟨escAuth, _ | ⟨tok, rest⟩⟩⟩⟩⟩⟩⟩⟩
        all_goals try (simp at hLen)
        have F := unlock_step_facts hB hPos hOp hOk
        by_cases hE : k = escrow.key
        · subst hE
          right
          have hOwA : (VoteEscrow.readBytes a.data).owner = owner.key := by
            simpa [Chain.acctOrEmpty, hOld] using F.escOwner
          exact ⟨hOwA ▸ F.ownerSig, hPos, .inr (.inl hOp)⟩
        · left
          have hNeV : k ≠ vault.key := by
            intro hEq
            subst hEq
            have hS := F.vaultSz
            simp [Chain.acctOrEmpty, hOld, hSz] at hS
            exact absurd hS (by decide)
          have hNeOT : k ≠ ownerTok.key := by
            intro hEq
            subst hEq
            have hS := F.otSz
            simp [Chain.acctOrEmpty, hOld, hSz] at hS
            exact absurd hS (by decide)
          exact ⟨a, acct_eq_of_frame (F.frame k hE hNeV hNeOT) hOld hLam, hOwn, rfl, hLam⟩
      · -- Op 3: CreateProposal
        have hLen := hMin.2.2.2.1 hOp
        rcases ms with _ | ⟨realm, _ | ⟨prop, _ | ⟨mint, rest⟩⟩⟩
        all_goals try (simp at hLen)
        have F := createProposal_step_facts hB hPos hOp hOk
        left
        have hNeR : k ≠ realm.key := by
          intro hEq
          subst hEq
          have hRM := F.realmMagic
          have hA : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).magic =
              (VoteEscrow.readBytes a.data).magic := by
            simp [Chain.acctOrEmpty, hOld, GovRealm.readBytes, VoteEscrow.readBytes,
              GovRealm.magicOff, VoteEscrow.magicOff]
          rw [hA, hMag] at hRM
          exact absurd hRM (by decide)
        have hNeP : k ≠ prop.key := by
          intro hEq
          subst hEq
          have hS := F.propSz
          simp [Chain.acctOrEmpty, hOld, hSz] at hS
          exact absurd hS (by decide)
        exact ⟨a, acct_eq_of_frame (F.frame k hNeR hNeP) hOld hLam, hOwn, rfl, hLam⟩
      · -- Op 4: CastVote
        have hLen := hMin.2.2.2.2.1 hOp
        rcases ms with _ | ⟨prop, _ | ⟨escrow, _ | ⟨voteRec, _ | ⟨voter, rest⟩⟩⟩⟩
        all_goals try (simp at hLen)
        have F := castVote_step_facts hB hPos hOp hOk
        by_cases hE : k = escrow.key
        · subst hE
          right
          have hOwA : (VoteEscrow.readBytes a.data).owner = voter.key := by
            simpa [Chain.acctOrEmpty, hOld] using F.escOwner
          have hLamE : (c.acctOrEmpty escrow.key).lamports ≠ 0 := by
            simpa [Chain.acctOrEmpty, hOld] using hLam
          obtain ⟨e', hLk, hEO', hESz', _, hEM', hER', hEOw', hEA', hEU'⟩ := F.escPostLive hLamE
          have hEqE : VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data = VoteEscrow.readBytes a.data := by
            simp [Chain.acctOrEmpty, hOld]
          rw [hEqE] at hER' hEOw' hEA' hEU'
          exact ⟨hOwA ▸ F.voterSig, hPos,
            .inr (.inr (.inr ⟨hOp, e', hLk, hEO', hESz', hEM', hER', hEOw', hEA', hEU'⟩))⟩
        · left
          have hNeP : k ≠ prop.key := by
            intro hEq
            subst hEq
            have hS := F.propSz
            simp [Chain.acctOrEmpty, hOld, hSz] at hS
            exact absurd hS (by decide)
          have hNeV : k ≠ voteRec.key := by
            intro hEq
            subst hEq
            have hS := F.vrSz
            simp [Chain.acctOrEmpty, hOld, hSz] at hS
            exact absurd hS (by decide)
          exact ⟨a, acct_eq_of_frame (F.frame k hNeP hE hNeV) hOld hLam, hOwn, rfl, hLam⟩
      · -- Op 5: FinalizeProposal
        have hLen := hMin.2.2.2.2.2.1 hOp
        rcases ms with _ | ⟨prop, _ | ⟨realm, _ | ⟨mint, rest⟩⟩⟩
        all_goals try (simp at hLen)
        have hFin := finalizeProposalIff_proved c pid prop realm mint rest sg ix hB hPos hOp
        have hG := hFin.1.mp hOk
        have hNeP : k ≠ prop.key := by
          intro hEq
          subst hEq
          have hS := hG.2.2.1
          simp [Chain.acctOrEmpty, hOld, hSz] at hS
          exact absurd hS (by decide)
        have hFr := (finalize_step_frame hB hPos hOp hOk).2 k hNeP
        exact .inl ⟨a, acct_eq_of_frame hFr hOld hLam, hOwn, rfl, hLam⟩
      · -- Op 6: AllocVoteRecord
        have hLen := hMin.2.2.2.2.2.2.1 hOp
        rcases ms with _ | ⟨payer, _ | ⟨voteRec, _ | ⟨sysProg, rest⟩⟩⟩
        all_goals try (simp at hLen)
        have F := allocVoteRecord_step_facts hB hPos hOp hOk
        have hSzNe0 : a.data.size ≠ 0 := by
          rw [hSz]
          decide
        exact .inl ⟨a, F.preservesNonZeroData k a hOld hSzNe0 hLam, hOwn, rfl, hLam⟩
      · -- Op 7: CloseVoteEscrow
        have hLen := hMin.2.2.2.2.2.2.2.1 hOp
        rcases ms with _ | ⟨escrow, _ | ⟨owner, _ | ⟨dest, rest⟩⟩⟩
        all_goals try (simp at hLen)
        have F := closeEscrow_step_facts hB hPos hOp hOk
        by_cases hE : k = escrow.key
        · subst hE
          right
          have hEqE : VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data = VoteEscrow.readBytes a.data := by
            simp [Chain.acctOrEmpty, hOld]
          have hOwA : (VoteEscrow.readBytes a.data).owner = owner.key := hEqE ▸ F.escOwner
          have hAmt0 : (VoteEscrow.readBytes a.data).amount = 0 := hEqE ▸ F.escAmt0
          have hUnl : (VoteEscrow.readBytes a.data).unlockSlot ≤ c.slot := hEqE ▸ F.escUnlocked
          exact ⟨hOwA ▸ F.ownerSig, hPos, .inr (.inr (.inl ⟨hOp, hAmt0, hUnl⟩))⟩
        · left
          by_cases hD : k = dest.key
          · subst hD
            obtain ⟨a', hLk, hO', hDat', hLam'⟩ := F.destPostLive a hOld hLam
            exact ⟨a', hLk, hO'.trans hOwn, hDat', hLam'⟩
          · exact ⟨a, acct_eq_of_frame (F.frame k hE hD) hOld hLam, hOwn, rfl, hLam⟩
      · -- Op 8: CloseVoteRecord
        have hLen := hMin.2.2.2.2.2.2.2.2.1 hOp
        rcases ms with _ | ⟨voteRec, _ | ⟨prop, _ | ⟨voter, _ | ⟨dest, rest⟩⟩⟩⟩
        all_goals try (simp at hLen)
        have F := closeVoteRec_step_facts hB hPos hOp hOk
        left
        have hNeV : k ≠ voteRec.key := by
          intro hEq
          subst hEq
          have hS := F.vrSz
          simp [Chain.acctOrEmpty, hOld, hSz] at hS
          exact absurd hS (by decide)
        by_cases hD : k = dest.key
        · subst hD
          obtain ⟨a', hLk, hO', hDat', hLam'⟩ := F.destPostLive a hOld hLam
          exact ⟨a', hLk, hO'.trans hOwn, hDat', hLam'⟩
        · exact ⟨a, acct_eq_of_frame (F.frame k hNeV hD) hOld hLam, hOwn, rfl, hLam⟩
      · -- Op 9: CloseProposal
        have hLen := hMin.2.2.2.2.2.2.2.2.2.1 hOp
        rcases ms with _ | ⟨prop, _ | ⟨realm, _ | ⟨dest, rest⟩⟩⟩
        all_goals try (simp at hLen)
        have F := closeProp_step_facts hB hPos hOp hOk
        left
        have hNeP : k ≠ prop.key := by
          intro hEq
          subst hEq
          have hS := F.propSz
          simp [Chain.acctOrEmpty, hOld, hSz] at hS
          exact absurd hS (by decide)
        by_cases hD : k = dest.key
        · subst hD
          obtain ⟨a', hLk, hO', hDat', hLam'⟩ := F.destPostLive a hOld hLam
          exact ⟨a', hLk, hO'.trans hOwn, hDat', hLam'⟩
        · exact ⟨a, acct_eq_of_frame (F.frame k hNeP hD) hOld hLam, hOwn, rfl, hLam⟩
      · -- Op 10: VetoProposal
        have hLen := hMin.2.2.2.2.2.2.2.2.2.2 hOp
        rcases ms with _ | ⟨vetoProp, _ | ⟨origProp, _ | ⟨realm, _ | ⟨mint, rest⟩⟩⟩⟩
        all_goals try (simp at hLen)
        have hVeto := vetoProposalIff_proved c pid vetoProp origProp realm mint rest sg ix hB hPos hOp
        have hG := hVeto.1.mp hOk
        have hNe0 : k ≠ vetoProp.key := by
          intro hEq
          subst hEq
          have hS := hG.2.2.2.1
          simp [Chain.acctOrEmpty, hOld, hSz] at hS
          exact absurd hS (by decide)
        have hNe1 : k ≠ origProp.key := by
          intro hEq
          subst hEq
          have hS := hG.2.2.2.2.2.2.1
          simp [Chain.acctOrEmpty, hOld, hSz] at hS
          exact absurd hS (by decide)
        have hFr := (veto_step_frame hB hPos hOp hOk).2.2 k hNe0 hNe1
        exact .inl ⟨a, acct_eq_of_frame hFr hOld hLam, hOwn, rfl, hLam⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs."

end Percolator.Governance.Proofs
