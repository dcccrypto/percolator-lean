import Percolator.Audit.ProgramInstancesOracle
import Percolator.Governance.Proofs.GovernanceNV
import LeanSVM.Verify.Hygiene
import LeanSVM.Verify.ProgramTrace

/-!
# Percolator.Audit.ProgramInstances

`ProgramContract` over the real `Percolator.GovernanceModule.dispatch`, for one realm (`realm`,
`vault`, escrow authority `auth`). The EWMA oracle instance is in `ProgramInstancesOracle`.
- `Inv`: `RealmEscrowSolvent` (vault SPL balance covers the sum of live vote escrows) and
  `VaultNoCloseAuth`.
- `Post`: a live escrow whose owner did not sign keeps its owner and bytes (owner-only frame).
- `Adm`: `GovTxBounds` (distinct keys), `auth` not a signer, no escrow PDA collision.
- `Env`: `govOutsideStep`, one instruction of any other program under the runtime rules, with one
  SPL Token assumption (`splTokenVaultRule`).
- `footprint`: claimed for ops 5 (`FinalizeProposal`) and 10 (`VetoProposal`) only.
Ops 5 and 10 also get `ExitStepIff` instances, and Op 5 a liveness stage through it.
Op 2 gets a forward wait-then-unlock liveness.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslEvent LeanSVM.Verify.DslLiveness
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.DslLedger
open Percolator Percolator.GovernanceModule Percolator.Governance.Impl Percolator.Governance.Audit
open Percolator.Governance.Proofs

/-- The compiled Governance module with the default CPI runtime. -/
def govProgram : ProgramDispatch := { entrypoint := Percolator.GovernanceModule.dispatch }

theorem govProgram_exec (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) :
    govProgram.exec c pid ms sg ix = GovernanceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  unfold ProgramDispatch.exec
  rw [show govProgram.cpiHandler = defaultCpiHandler from rfl, serializeTxWithCpi_default]
  rfl

theorem govProgram_ok (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : govProgram.ok c pid ms sg ix = govOk c pid ms sg ix := by
  unfold ProgramDispatch.ok govOk
  rw [govProgram_exec]

theorem govProgram_run (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : govProgram.run c pid ms sg ix = runGov c pid ms sg ix := by
  unfold ProgramDispatch.run runGov executeChainTxn
  rw [govProgram_exec]
  rfl

/-- Opcode routing of the Governance module. -/
def govHandler (op : UInt8) (input : Ptr) : SolanaM Unit :=
  if op == 0 then handleInitGovRealm input
  else if op == 1 then handleLockVoteCoins input
  else if op == 2 then handleUnlockVoteCoins input
  else if op == 3 then handleCreateProposal input
  else if op == 4 then handleCastVote input
  else if op == 5 then handleFinalizeProposal input
  else if op == 6 then handleAllocVoteRecord input
  else if op == 7 then handleCloseVoteEscrow input
  else if op == 8 then handleCloseVoteRecord input
  else if op == 9 then handleCloseProposal input
  else if op == 10 then handleVetoProposal input
  else SolanaM.fail GErr.badOp

theorem gov_route (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) :
    govProgram.exec c pid ms sg ix =
      govHandler (byteArrayRead ix 0) ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  rw [govProgram_exec]
  exact dispatch_eq_of_tag (pid := pid) hB hPos

/-! ### 1. `ExitStepIff` instances: Op 5 and Op 10 -/

/-- Op 5 (`FinalizeProposal`) as an `ExitStepIff` over the real dispatcher. -/
theorem gov_finalize_exitStep : ExitStepIff govProgram 5 (fun _ : Fin 3 => .distinct)
    (fun _ _ _ => True)
    (fun x s c => (finalizeProposalHandler.model x c.slot).Enabled (fun _ _ => False) s c.acctOrEmpty)
    none (fun x s c => (finalizeProposalHandler.model x c.slot).commit s c) := by
  refine exitStep_iff_strictParse govProgram 5 GErr.aliased (finalizeProposalHandler.run getClockSlot)
    (fun x c => finalizeProposalHandler.model x c.slot) (by decide)
    (fun c pid ms sg ix hB hPos hOp => ?_) (fun c pid ms sg ix S hLen hPos hOp => ?_)
  · rw [gov_route c pid ms sg ix hB hPos, hOp, show govProgram.cpiHandler = defaultCpiHandler from rfl,
      serializeTxWithCpi_default]
    change handleFinalizeProposal ACC_MEM_LO _ = _
    rw [handleFinalizeProposal_eq]
    rfl
  · obtain ⟨w, hClk⟩ := clock_exec (pid := pid) S.bounds
    have hv := (finalizeProposalHandler.verify_prefix finalizeProposalHandler_safe
      finalizeProposalHandler_bounded S GErr.aliased STACK_MEM_HI c.slot hLen hClk).valid
    have hEq := dispatch_eq_op5 (pid := pid) S.bounds hPos hOp
    have hPre : { S.slots.sPre with stackSp := STACK_MEM_HI } = S.slots.sPre := rfl
    rw [hPre, ← hEq] at hv
    rw [govProgram_ok, govProgram_run]
    exact Contract.refines (prog := GovernanceModule.dispatch) (ix := ix) hv

/-- Op 10 (`VetoProposal`) as an `ExitStepIff` over the real dispatcher. -/
theorem gov_veto_exitStep : ExitStepIff govProgram 10 (fun _ : Fin 4 => .distinct)
    (fun _ _ _ => True)
    (fun x s c => (vetoProposalHandler.model x c.slot).Enabled (fun _ _ => False) s c.acctOrEmpty)
    none (fun x s c => (vetoProposalHandler.model x c.slot).commit s c) := by
  refine exitStep_iff_strictParse govProgram 10 GErr.aliased (vetoProposalHandler.run getClockSlot)
    (fun x c => vetoProposalHandler.model x c.slot) (by decide)
    (fun c pid ms sg ix hB hPos hOp => ?_) (fun c pid ms sg ix S hLen hPos hOp => ?_)
  · rw [gov_route c pid ms sg ix hB hPos, hOp, show govProgram.cpiHandler = defaultCpiHandler from rfl,
      serializeTxWithCpi_default]
    change handleVetoProposal ACC_MEM_LO _ = _
    rw [handleVetoProposal_eq]
    rfl
  · obtain ⟨w, hClk⟩ := clock_exec (pid := pid) S.bounds
    have hv := (vetoProposalHandler.verify_prefix vetoProposalHandler_safe
      vetoProposalHandler_bounded S GErr.aliased STACK_MEM_HI c.slot hLen hClk).valid
    have hEq := dispatch_eq_op10 (pid := pid) S.bounds hPos hOp
    have hPre : { S.slots.sPre with stackSp := STACK_MEM_HI } = S.slots.sPre := rfl
    rw [hPre, ← hEq] at hv
    rw [govProgram_ok, govProgram_run]
    exact Contract.refines (prog := GovernanceModule.dispatch) (ix := ix) hv

/-! ### 2. The Governance `ProgramContract` -/

/-- A live vote escrow whose owner did not sign keeps its program owner and its bytes. -/
def GovOwnerFrame (pid : Pubkey) (c : Chain) (sg : List Pubkey)
    (post : Pubkey → Option ChainAcct) : Prop :=
  ∀ k a, c.accts k = some a → a.owner = pid → a.data.size = VoteEscrow.size.toNat →
    (VoteEscrow.readBytes a.data).magic = GOV_ESCROW_MAGIC → a.lamports ≠ 0 →
    (VoteEscrow.readBytes a.data).owner ∉ sg →
    ∃ a', post k = some a' ∧ a'.owner = pid ∧ a'.data = a.data ∧ a'.lamports ≠ 0

private def govOps : List UInt8 := (List.range 11).map UInt8.ofNat

/-! #### Transactions of other programs -/

/-- **Assumption about the deployed SPL Token program; neither a Solana runtime rule nor part of
    lean-svm's token rule.** Take the escrow vault as an initialized, non-native token account owned
    by `auth`, with no delegate, no close authority and nonzero lamports. A Token-program
    instruction that `auth` did not sign, and that leaves the account in place, keeps it non-native
    and keeps its lamports nonzero. -/
def splTokenVaultRule (vault auth : Pubkey) (c c' : Chain) : Prop :=
  ∀ a a', c.accts vault = some a → a.isInitSplTokenV1 → a.splOwner = auth → a.splDelegateOpt = 0 →
    a.splCloseAuthOpt = 0 → a.splIsNative = 0 → a.lamports ≠ 0 → c'.accts vault = some a' →
    a'.splIsNative = 0 ∧ a'.lamports ≠ 0

/-- One instruction of some program other than Governance (`pid`), under the Solana runtime rules
    (`AgaveExternalIxStep`). Every key except the escrow authority `auth` may sign. When that
    program is SPL Token, `splTokenVaultRule` is also assumed.

    **NOT covered:** `FreezeAccount` on the vault (lean-svm's token rule keeps every initialized
    token account in state 1); Governance entered by CPI from another program; a transaction of
    another program whose CPIs write accounts that the outer program does not own (for example a
    token transfer by CPI, or a System transfer that debits a wallet); transactions in which `auth`
    signs. -/
def govOutsideStep (pid vault auth : Pubkey) (c c' : Chain) : Prop :=
  ∃ ext, ext ≠ pid ∧
    AgaveExternalIxStep ext (fun _ => False) (fun _ => False) (· ≠ auth) c c' ∧
    (ext = splTokenProgId → splTokenVaultRule vault auth c c')

/-- The escrow vault has no close authority. `InitGovRealm` requires this and no later step of a
    trace changes it. -/
def VaultNoCloseAuth (vault : Pubkey) (accts : Pubkey → Option ChainAcct) : Prop :=
  ∀ a, accts vault = some a → a.splCloseAuthOpt = 0

/-- An outside step is an external step of the underlying `DslChainStep` relation, when that
    relation lets every key except `auth` sign and marks no key as a program address. -/
theorem govOutsideStep_benign {pid vault auth : Pubkey} {c c' : Chain}
    (h : govOutsideStep pid vault auth c c') :
    DslChainStep pid govProgram.entrypoint govProgram.cpiHandler (fun _ => False) (fun _ => False)
      (· ≠ auth) c .externalBenign c' := by
  obtain ⟨ext, hNe, hExt, _⟩ := h
  have E := agaveExternalIxStep_to_agaveExternalEffects hNe hExt
  exact .externalBenign E.1 E.2.1 E.2.2.1 E.2.2.2

private theorem escrowContrib_zeroData {pid realm k : Pubkey} {a : ChainAcct}
    (hz : ∀ i, i < a.data.size → byteArrayRead a.data i = 0) :
    escrowContrib pid realm k (some a) = 0 := by
  unfold escrowContrib
  dsimp only
  split
  · rename_i h
    have hSz : a.data.size = VoteEscrow.size.toNat := by
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact h.2
    have h88 : VoteEscrow.size.toNat = 88 := rfl
    have hMag : (VoteEscrow.readBytes a.data).magic = 0 := by
      change byteArrayReadU32 a.data 0 = 0
      unfold byteArrayReadU32
      rw [hz 0 (by omega), hz (0 + 1) (by omega), hz (0 + 2) (by omega), hz (0 + 3) (by omega)]
      rfl
    rw [hMag]
    have hne : ((0 : UInt32) == GOV_ESCROW_MAGIC) = false := by decide
    simp [hne]
  · rfl

private theorem escrowContrib_of_owner_ne {pid realm k : Pubkey} {a : ChainAcct} (h : a.owner ≠ pid) :
    escrowContrib pid realm k (some a) = 0 := by
  simp [escrowContrib, h]

private theorem govOutsideStep_inv {pid realm vault auth : Pubkey} {c c' : Chain}
    (inv : RealmEscrowSolvent pid realm vault auth c.accts ∧ VaultNoCloseAuth vault c.accts)
    (env : govOutsideStep pid vault auth c c') :
    RealmEscrowSolvent pid realm vault auth c'.accts ∧ VaultNoCloseAuth vault c'.accts := by
  obtain ⟨ext, hNe, hExt, hRule⟩ := env
  obtain ⟨hInv, hNoClose⟩ := inv
  have hAll := hInv
  obtain ⟨⟨rA, hR, hRO, hRSz, hRMag, hRV, hRLam⟩,
    ⟨vA, hV, hVO, hVSz, hVSplO, hVDel, hVNat, hVSt, hVLam⟩, _⟩ := hInv
  have hCls := hNoClose vA hV
  have keeps : ∀ k a, c.accts k = some a → a.owner ≠ ext → a.lamports ≠ 0 →
      ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data ∧ a'.lamports ≠ 0 := by
    intro k a hk hOwn hLam
    obtain ⟨lam', hLe, hPost⟩ := hExt.ownerRule k a hk hOwn
    refine ⟨_, hPost, rfl, rfl, fun h0 => hLam (UInt64.toNat_inj.mp ?_)⟩
    change lam' = 0 at h0
    subst h0
    exact Nat.le_zero.mp hLe
  have hRealm : ∃ r', c'.accts realm = some r' ∧ r'.owner = pid ∧ r'.data.size = GovRealm.size.toNat ∧
      (GovRealm.readBytes r'.data).magic = GOV_REALM_MAGIC ∧
      (GovRealm.readBytes r'.data).escrowVault = vault ∧ r'.lamports ≠ 0 := by
    obtain ⟨r', hk, hO, hD, hL⟩ := keeps realm rA hR (by rw [hRO]; exact hNe.symm) hRLam
    exact ⟨r', hk, hO.trans hRO, hD ▸ hRSz, hD ▸ hRMag, hD ▸ hRV, hL⟩
  have hVault : ∃ v', c'.accts vault = some v' ∧ v'.owner = splTokenProgId ∧ v'.data.size = 165 ∧
      v'.splOwner = auth ∧ v'.splDelegateOpt = 0 ∧ v'.splIsNative = 0 ∧ v'.splState = 1 ∧
      v'.lamports ≠ 0 ∧ vaultSplBalance c.accts vault ≤ v'.splAmount.toNat ∧ v'.splCloseAuthOpt = 0 := by
    have hBal : vaultSplBalance c.accts vault = vA.splAmount.toNat := by simp [vaultSplBalance, hV]
    by_cases hSpl : ext = splTokenProgId
    · obtain ⟨signers, hValid, hTok⟩ := hExt.splTokenRule hSpl
      have noAuth : auth ∉ signers := fun h => hValid auth h (.inr ⟨not_false, fun hne => hne rfl⟩)
      have hInit : vA.isInitSplTokenV1 := ⟨hVO, hVSz, hVSt⟩
      rcases hTok vault vA hV hInit with ⟨v', hPost, hInit', _, hOwn, hDel, _, hCls', _, hAmt⟩ |
        hOwnIn | ⟨hDelNz, _⟩ | ⟨hClsNz, _⟩
      · obtain ⟨hNat, hLam⟩ := hRule hSpl vA v' hV hInit hVSplO hVDel hCls hVNat hVLam hPost
        exact ⟨v', hPost, hInit'.1, hInit'.2.1, hOwn.trans hVSplO, hDel.trans hVDel, hNat, hInit'.2.2,
          hLam, hBal ▸ hAmt, hCls'.trans hCls⟩
      · exact absurd (hVSplO ▸ hOwnIn) noAuth
      · exact absurd hVDel hDelNz
      · exact absurd hCls hClsNz
    · obtain ⟨v', hk, hO, hD, hL⟩ := keeps vault vA hV (by rw [hVO]; exact Ne.symm hSpl) hVLam
      refine ⟨v', hk, hO.trans hVO, hD ▸ hVSz, ?_, ?_, ?_, ?_, hL, ?_, ?_⟩
      · simpa [ChainAcct.splOwner, hD] using hVSplO
      · simpa [ChainAcct.splDelegateOpt, hD] using hVDel
      · simpa [ChainAcct.splIsNative, hD] using hVNat
      · simpa [ChainAcct.splState, hD] using hVSt
      · simp [hBal, ChainAcct.splAmount, hD]
      · simpa [ChainAcct.splCloseAuthOpt, hD] using hCls
  obtain ⟨v', hV', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hVault
  refine ⟨realmEscrowSolvent_of_nonIncreasing hAll hRealm ⟨v', hV', h1, h2, h3, h4, h5, h6, h7, h8⟩
    (fun k => ?_), fun a ha => ?_⟩
  · cases hPost : c'.accts k with
    | none => exact Nat.zero_le _
    | some a' =>
      by_cases hOwn : a'.owner = pid
      · by_cases hOld : ∃ a, c.accts k = some a ∧ a.owner = pid
        · obtain ⟨a, hk, hO⟩ := hOld
          obtain ⟨lam', _, hSame⟩ := hExt.ownerRule k a hk (by rw [hO]; exact hNe.symm)
          rw [hPost] at hSame
          cases hSame
          rw [hk]
          exact Nat.le_refl _
        · have hNew : c.accts k = none ∨ ∃ a, c.accts k = some a ∧ a.owner ≠ pid := by
            cases hk : c.accts k with
            | none => exact .inl rfl
            | some a => exact .inr ⟨a, rfl, fun hO => hOld ⟨a, hk, hO⟩⟩
          rw [escrowContrib_zeroData (hExt.assignZeroInit pid k a' hNe.symm hNew hPost hOwn)]
          exact Nat.zero_le _
      · rw [escrowContrib_of_owner_ne hOwn]
        exact Nat.zero_le _
  · rw [hV'] at ha
    cases ha
    exact h9

private theorem initRealm_vaultNoCloseAuth {c0 : Chain} {pid realm vault : Pubkey}
    {mint tok : TxAccMeta} {rest : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : GovTxBounds c0 (⟨realm, true⟩ :: mint :: ⟨vault, false⟩ :: tok :: rest) sg ix)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 0)
    (ok : govOk c0 pid (⟨realm, true⟩ :: mint :: ⟨vault, false⟩ :: tok :: rest) sg ix = true)
    (hLam : (c0.acctOrEmpty vault).lamports ≠ 0) :
    VaultNoCloseAuth vault
      (runGov c0 pid (⟨realm, true⟩ :: mint :: ⟨vault, false⟩ :: tok :: rest) sg ix).accts := by
  intro a ha
  have F := initRealm_step_facts hB hPos hOp ok
  have hNe : vault ≠ realm := by
    have hNd := hB.2
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hNd
    exact fun h => hNd.1.2.1 h.symm
  cases hOld : c0.accts vault with
  | none => exact absurd (by simp [Chain.acctOrEmpty, hOld]) hLam
  | some v0 =>
    have hEq : c0.acctOrEmpty vault = v0 := by simp [Chain.acctOrEmpty, hOld]
    rw [acct_eq_of_frame (F.frame vault hNe) hOld (hEq ▸ hLam)] at ha
    cases ha
    exact hEq ▸ F.vaultClose0

/-- `ProgramContract` of the Governance module for one realm. -/
def govContract (pid realm vault auth : Pubkey) : ProgramContract govProgram pid where
  ops := govOps
  handler := govHandler
  route := fun op _ c ms sg ix hB hPos hOp => by
    subst hOp
    rw [show govProgram.cpiHandler = defaultCpiHandler from rfl, serializeTxWithCpi_default]
    exact gov_route c pid ms sg ix hB hPos
  Adm := fun c ms sg ix => GovTxBounds c ms sg ix ∧ auth ∉ sg ∧
    NoEscrowPdaCollision c pid realm auth ms
  closed := fun c ms sg ix adm h => by
    have hBad : ix.size = 0 ∨ 11 ≤ (byteArrayRead ix 0).toNat := h.imp_right fun hNot => by
      refine Nat.le_of_not_lt fun hlt => hNot ?_
      exact List.mem_map.mpr ⟨_, List.mem_range.mpr hlt, UInt8.ofNat_toNat⟩
    rw [govProgram_ok]
    exact (governanceRejectsUnknownOpcode_proved c pid ms sg ix adm.1 hBad).1
  Post := fun _ c _ sg _ post => GovOwnerFrame pid c sg post
  step := fun _ _ c ms sg ix adm _ _ _ k a ha hOwn hSize hMagic hLive hSign => by
    rw [govProgram_run]
    rcases escrowBytesOnlyOwnerOrVoteLock_proved c pid ms sg ix k a adm.1 ha hOwn hSize hMagic hLive with
      hSame | hSigned
    · exact hSame
    · exact absurd hSigned.1 hSign
  Inv := fun c => RealmEscrowSolvent pid realm vault auth c.accts ∧ VaultNoCloseAuth vault c.accts
  ledgerVC := fun _ _ c ms sg ix inv adm _ _ _ _ => by
    rw [govProgram_run]
    refine ⟨escrowGenesisAndPreservation_proved.2 c pid realm vault auth ms sg ix adm.1 adm.2.1 adm.2.2
      inv.1, fun a ha => ?_⟩
    obtain ⟨_, ⟨vA, hV, _, hVSz, hVSplO, hVDel, hVNat, _, hVLam⟩, _⟩ := inv.1
    exact (vaultCloseAuth_preserved c pid vault auth ms sg ix adm.1 adm.2.1 vA hV hVSz hVSplO hVDel
      hVNat hVLam a ha).trans (inv.2 vA hV)
  Genesis := fun c => ∃ c0 mint tok rest sg ix,
    let ms : List TxAccMeta := ⟨realm, true⟩ :: mint :: ⟨vault, false⟩ :: tok :: rest
    GovTxBounds c0 ms sg ix ∧ 0 < ix.size ∧ byteArrayRead ix 0 = 0 ∧ govOk c0 pid ms sg ix = true ∧
    (c0.acctOrEmpty realm).lamports ≠ 0 ∧ (c0.acctOrEmpty vault).lamports ≠ 0 ∧
    (c0.acctOrEmpty vault).splIsNative = 0 ∧ (∀ k, escrowContrib pid realm k (c0.accts k) = 0) ∧
    (c0.acctOrEmpty vault).splOwner = auth ∧ c = runGov c0 pid ms sg ix
  genesis_inv := fun c ⟨c0, mint, tok, rest, sg, ix, hB, hPos, hOp, ok, hr, hv, hn, hz, hAuth, hc⟩ => by
    subst hc hAuth
    exact ⟨escrowGenesisAndPreservation_proved.1 c0 pid ⟨realm, true⟩ mint ⟨vault, false⟩ tok rest sg ix
      hB hPos hOp ok hr hv hn hz, initRealm_vaultNoCloseAuth hB hPos hOp ok hv⟩
  Env := govOutsideStep pid vault auth
  env_inv := fun _ _ inv env => govOutsideStep_inv inv env
  tick_inv := fun _ _ inv _ => inv
  footprint := fun op ms =>
    if op = 5 then some ((ms.take 1).map TxAccMeta.key)
    else if op = 10 then some ((ms.take 2).map TxAccMeta.key) else none
  frameVC := fun op _ c ms sg ix fp hFp adm hPos hOp ok k hk live => by
    rw [govProgram_ok] at ok
    rw [govProgram_run]
    have hLen := dispatch_min_accts_core adm.1 hPos ok
    have keep : ∀ d : Chain, d.accts k = c.accts k ∨ (d.accts k = none ∧ (c.acctOrEmpty k).lamports = 0) →
        d.accts k = c.accts k := fun _ h => h.resolve_right fun dead => live dead.2
    by_cases h5 : op = 5
    · subst h5
      cases hFp
      have h3 : 3 ≤ ms.length := hLen.2.2.2.2.2.1 hOp
      rcases ms with _ | ⟨prop, _ | ⟨r, _ | ⟨mint, rest⟩⟩⟩
      all_goals simp only [List.length_nil, List.length_cons] at h3
      all_goals try omega
      exact keep _ ((finalize_step_frame adm.1 hPos hOp ok).2 k (by simpa using hk))
    · by_cases h10 : op = 10
      · subst h10
        cases hFp
        have h4 : 4 ≤ ms.length := hLen.2.2.2.2.2.2.2.2.2.2 hOp
        rcases ms with _ | ⟨vp, _ | ⟨orig, _ | ⟨r, _ | ⟨mint, rest⟩⟩⟩⟩
        all_goals simp only [List.length_nil, List.length_cons] at h4
        all_goals try omega
        have hk' : k ≠ vp.key ∧ k ≠ orig.key := by simpa using hk
        exact keep _ ((veto_step_frame adm.1 hPos hOp ok).2.2 k hk'.1 hk'.2)
      · simp [h5, h10] at hFp

/-- Every `govOutsideStep` is a step of the contract's traces, at the signer parameters under which
    every key except `auth` may sign. -/
theorem gov_outside_step {pid realm vault auth : Pubkey} {c c' : Chain}
    (h : govOutsideStep pid vault auth c c') :
    (govContract pid realm vault auth).Step (fun _ => False) (fun _ => False) (· ≠ auth)
      c .externalBenign c' :=
  .env (govOutsideStep_benign h) h

/-- **Escrow solvency across every Governance trace** from a successful `InitGovRealm`: the vault
    covers the sum of all live vote escrows, including escrows of voters whose token accounts were
    created or funded after `InitGovRealm`. A trace consists of Governance transactions that `auth`
    does not sign (`Adm`), clock advances, and instructions of other programs (`govOutsideStep`,
    which carries the one SPL Token assumption `splTokenVaultRule`).

    See `govOutsideStep` for what a trace does not cover. `gov_new_voter_lock_trace`
    (ProgramInstancesGovWitness) is a worked example. -/
theorem gov_solvency_trace {pid realm vault auth : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowed : Pubkey → Prop} {c0 cN : Chain} {tr : List LivenessEvent}
    (hGen : (govContract pid realm vault auth).Genesis c0)
    (h : ReachChain ((govContract pid realm vault auth).Step isOffCurve isProgPda allowed) c0 cN tr) :
    RealmEscrowSolvent pid realm vault auth cN.accts :=
  ((govContract pid realm vault auth).trace hGen h).1

/-- The Governance genesis predicate is inhabited by the state after a concrete successful
    `InitGovRealm`. -/
theorem gov_genesis_nonempty : ∃ c0 pid realm mint vault tok sg ix,
    let ms : List TxAccMeta := [⟨realm, true⟩, mint, ⟨vault, false⟩, tok]
    govOk c0 pid ms sg ix = true ∧
    (govContract pid realm vault (c0.acctOrEmpty vault).splOwner).Genesis (runGov c0 pid ms sg ix) := by
  obtain ⟨c0, _, pid, realm, mint, vault, auth, _, hB, ok, hr, hv, hn, hAuth, hz, _⟩ :=
    escrowGenesisAndPreservationNV_proved
  refine ⟨c0, pid, realm, ⟨mint, false⟩, vault, ⟨splTokenProgId, false⟩, [realm], _, ok, c0,
    ⟨mint, false⟩, ⟨splTokenProgId, false⟩, [], [realm], _, hB, ?_, ?_, ok, hr, hv, hn, hz, rfl, rfl⟩
  · exact Nat.succ_pos _
  · rfl

/-- Frame corollary: `FinalizeProposal` changes no funded account other than the proposal. -/
theorem gov_finalize_frame {pid realm vault auth k : Pubkey} {c : Chain} {prop : TxAccMeta}
    {rest : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (adm : (govContract pid realm vault auth).Adm c (prop :: rest) sg ix) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = 5) (hk : k ≠ prop.key) (live : (c.acctOrEmpty k).lamports ≠ 0) :
    (govProgram.run c pid (prop :: rest) sg ix).accts k = c.accts k :=
  (govContract pid realm vault auth).frame (op := 5) (fp := [prop.key])
    (show (5 : UInt8) ∈ govOps by decide) rfl adm hPos hOp (by simpa using hk) live

/-- Liveness stage through the Op 5 `ExitStepIff`: an enabled `FinalizeProposal` is a contract step
    that commits exactly the handler model. -/
theorem gov_finalize_liveness (pid realm vault auth : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (hLen : 3 ≤ ms.length) {isOffCurve : IsOffCurvePda}
    {isProgPda allowed : Pubkey → Prop} (hSign : ∀ k ∈ sg, allowed k ∧ ¬ isOffCurve k)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 5) :
    let K := govContract pid realm vault auth
    let model := fun c : Chain =>
      finalizeProposalHandler.model (Query.inputs c ms sg ix pid (prefixIndex 3 hLen)) c.slot
    LivenessStage (K.Step isOffCurve isProgPda allowed)
      (fun c => K.Adm c ms sg ix ∧ (model c).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty)
      (fun _ => True) (fun c c' => c'.accts = (model c).commit ⟨pid, ms, sg⟩ c) := by
  intro K model
  refine K.exitStage gov_finalize_exitStep (fun _ => ms) (fun _ => sg) (fun _ => ix) fun c h => ?_
  exact ⟨h.1, hSign, PrefixWithDup.ofStrict (strictPrefix h.1.1) hLen, hPos, hOp, trivial, h.2, trivial,
    fun _ hAccts _ => ⟨trivial, hAccts⟩⟩

/-! ### 3. Liveness: wait for the time lock, then unlock -/

/-- Premises of `UnlockVoteCoinsForward` (all but the time lock) together with contract admissibility. -/
structure UnlockReady (pid realm vault auth escrow owner ownerTok mint : Pubkey) (sg : List Pubkey)
    (amount : UInt64) (dec : UInt8) (c : Chain) : Prop where
  setup : LocalTxSetup c (unlockVoteMetas realm escrow owner ownerTok mint vault auth) sg
    (unlockVoteIx amount) pid
  signed : owner ∈ sg
  noAuthSig : auth ∉ sg
  noCollision : NoEscrowPdaCollision c pid realm auth
    (unlockVoteMetas realm escrow owner ownerTok mint vault auth)
  realmAcct : (c.acctOrEmpty realm).owner = pid ∧ (c.acctOrEmpty realm).data.size = GovRealm.size.toNat ∧
    (GovRealm.readBytes (c.acctOrEmpty realm).data).magic = GOV_REALM_MAGIC ∧
    (GovRealm.readBytes (c.acctOrEmpty realm).data).mint = mint ∧
    (GovRealm.readBytes (c.acctOrEmpty realm).data).escrowVault = vault
  escrowAcct : (c.acctOrEmpty escrow).owner = pid ∧
    (c.acctOrEmpty escrow).data.size = VoteEscrow.size.toNat ∧ (c.acctOrEmpty escrow).lamports ≠ 0 ∧
    (VoteEscrow.readBytes (c.acctOrEmpty escrow).data).magic = GOV_ESCROW_MAGIC ∧
    (VoteEscrow.readBytes (c.acctOrEmpty escrow).data).realm = realm ∧
    (VoteEscrow.readBytes (c.acctOrEmpty escrow).data).owner = owner
  amountOk : 0 < amount ∧ amount ≤ (VoteEscrow.readBytes (c.acctOrEmpty escrow).data).amount
  live : (c.acctOrEmpty vault).lamports ≠ 0 ∧ (c.acctOrEmpty ownerTok).lamports ≠ 0
  spl : SplTransferFacts (c.acctOrEmpty vault) (c.acctOrEmpty mint) (c.acctOrEmpty ownerTok) mint auth
    amount dec
  pda : pdaDerive (pda3SeedsBytes TAG_GOV_ESCROW realm
    (GovRealm.readBytes (c.acctOrEmpty realm).data).escAuthBump) (pubkeyToBytes pid) = pubkeyToBytes auth
  offCurve : ConcreteIsOffCurvePda auth

/-- Exact token movement of an unlock of `amount` from `vault` to `ownerTok`. -/
def Unlocked (vault ownerTok : Pubkey) (amount : UInt64) (c c' : Chain) : Prop :=
  (c'.acctOrEmpty vault).splAmount = (c.acctOrEmpty vault).splAmount - amount ∧
  (c'.acctOrEmpty ownerTok).splAmount = (c.acctOrEmpty ownerTok).splAmount + amount

/-- From a locked escrow: advance the clock to `unlockSlot`, then `UnlockVoteCoins` succeeds with the
    exact token movement and the realm stays solvent. `K.Inv`, assumed and kept, is solvency together
    with "the vault has no close authority"; every trace state from `InitGovRealm` satisfies it. -/
theorem gov_wait_unlock_liveness (pid realm vault auth escrow owner ownerTok mint : Pubkey)
    (sg : List Pubkey) (amount unlockSlot : UInt64) (dec : UInt8) {isOffCurve : IsOffCurvePda}
    {isProgPda allowed : Pubkey → Prop} (hSign : ∀ k ∈ sg, allowed k ∧ ¬ isOffCurve k) :
    let Ready := UnlockReady pid realm vault auth escrow owner ownerTok mint sg amount dec
    let K := govContract pid realm vault auth
    LivenessStage (K.Step isOffCurve isProgPda allowed)
      (fun c => (Ready c ∧ c.slot ≤ unlockSlot ∧
        (VoteEscrow.readBytes (c.acctOrEmpty escrow).data).unlockSlot = unlockSlot) ∧ K.Inv c)
      (fun c => True ∧ K.Inv c) (Unlocked vault ownerTok amount) := by
  intro Ready K
  refine K.liveness (P1 := fun c => Ready c ∧
      (VoteEscrow.readBytes (c.acctOrEmpty escrow).data).unlockSlot ≤ c.slot)
    (K.waitStage (fun _ => unlockSlot) (fun c h => UInt64.le_iff_toNat_le.mp h.2.1) fun c h => ?_)
    (K.txStage (Rel := Unlocked vault ownerTok amount)
      (fun _ => unlockVoteMetas realm escrow owner ownerTok mint vault auth) (fun _ => sg)
      (fun _ => unlockVoteIx amount) fun c h => ?_)
    (fun _ _ _ _ _ _ hWait hUnlock => by
      subst hWait
      exact hUnlock)
  · exact ⟨{ h.1 with setup := ⟨h.1.setup.sizes, h.1.setup.count, h.1.setup.packet, h.1.setup.keys⟩ },
      h.2.2 ▸ UInt64.le_refl _⟩
  · obtain ⟨r, hSlot⟩ := h
    have hFwd := unlockVoteCoinsForward_proved c pid realm escrow owner ownerTok mint vault auth sg
      amount dec r.setup r.signed r.realmAcct.1 r.realmAcct.2.1 r.realmAcct.2.2.1 r.realmAcct.2.2.2.1
      r.realmAcct.2.2.2.2 r.escrowAcct.1 r.escrowAcct.2.1 r.escrowAcct.2.2.1 r.escrowAcct.2.2.2.1
      r.escrowAcct.2.2.2.2.1 r.escrowAcct.2.2.2.2.2 r.amountOk.1 r.amountOk.2 hSlot r.live.1 r.live.2
      r.spl r.pda r.offCurve
    refine ⟨⟨⟨r.setup.bounds, r.setup.keys⟩, r.noAuthSig, r.noCollision⟩, hSign, ?_, trivial, ?_⟩
    · rw [govProgram_ok]
      exact hFwd.1
    · rw [govProgram_run]
      exact ⟨hFwd.2.2.1, hFwd.2.2.2.1⟩

end Percolator.Audit

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Audit."
