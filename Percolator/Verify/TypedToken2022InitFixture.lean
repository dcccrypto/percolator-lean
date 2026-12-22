import Percolator.Verify.TypedChainComposition
import Percolator.Core.SimpleOps
import LeanSVM.Verify.Token2022Cpi

namespace Percolator.Verify.Token2022InitFixture
open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition

def payerKey : Pubkey :=
  ⟨0x6666666666666658, 0x6666666666666666, 0x6666666666666666, 0x6666666666666666⟩
def mintKey : Pubkey := ⟨22, 0, 0, 0⟩
def permDelMintBytes : ByteArray :=
  ⟨Array.ofFn fun k : Fin 275 => Token2022Cpi.fixtureMintByte false k.val⟩
/-- Safe 239-byte KYC mint: base 82B + zero pad + `ACCT_TYPE_MINT` at 165 +
    `DefaultAccountState(Frozen)` (5B at 166..170) + `MetadataPointer` (68B at 171..238),
    with NO `PermanentDelegate` (`ty = 12`). -/
def safeKycMintByte (k : Nat) : UInt8 :=
  if k = 44 then 6 else if k = 45 || k = 46 || k = 165 then 1
  else if k = 50 then 44
  else if k = 166 then 6 else if k = 168 then 1 else if k = 170 then 2
  else if k = 171 then 18 else if k = 173 then 64
  else if k = 175 then 44 else if k = 207 then 55 else 0
def mintBytes : ByteArray :=
  ⟨Array.ofFn fun k : Fin 239 => safeKycMintByte k.val⟩
def mkInitChain (mBytes : ByteArray) : Chain :=
  { accts := fun key => some
      { key := key
        owner := if key == concreteTypedWorld.dexKey then concreteTypedWorld.progId
          else if key == mintKey then splToken2022ProgId else systemProgId
        -- The payer keeps its own rent reserve after funding the new vault.
        lamports := UInt64.ofNat (if key == payerKey then rentExemptMinBalance {} 0 + rentExemptMinBalance {} 165
          else if key == concreteTypedWorld.dexKey then rentExemptMinBalance {} Dex.size.toNat
          else if key == mintKey then rentExemptMinBalance {} mBytes.size else 0)
        data := if key == concreteTypedWorld.dexKey then
            ⟨Array.replicate Dex.size.toNat 0⟩
          else if key == mintKey then mBytes else ByteArray.empty }
    keysConsistent := by
      intro k a h
      exact (congrArg ChainAcct.key (Option.some.inj h)).symm }
def chain : Chain := mkInitChain mintBytes
def permDelChain : Chain := mkInitChain permDelMintBytes
def metas : List TxAccMeta :=
  [⟨concreteTypedWorld.dexKey, true⟩, ⟨payerKey, true⟩, ⟨mintKey, false⟩,
   ⟨concreteTypedWorld.vaultKey, true⟩, ⟨splToken2022ProgId, false⟩, ⟨systemProgId, false⟩]
def instruction : ByteArray :=
  ⟨#[0, 255, 6, 1, 240, 29, 31, 0, 0, 0, 0, 0]⟩
def initial : SvmState :=
  serializeTxWithCpi chain metas [payerKey] instruction concreteTypedWorld.progId token2022CpiHandler
def permDelInitial : SvmState :=
  serializeTxWithCpi permDelChain metas [payerKey] instruction concreteTypedWorld.progId token2022CpiHandler

/-- Committed InitDex fields, indexed by the transaction's actual account keys. -/
abbrev InitDexKycPost (_c : Chain) (metas : List TxAccMeta) (_signers : List Pubkey)
    (_ix : ByteArray) (p : Pubkey) (committed : Chain) : Prop :=
  let dexKey := (metas[0]?.map TxAccMeta.key).getD Pubkey.zero
  let quoteMint := (metas[2]?.map TxAccMeta.key).getD Pubkey.zero
  let vaultKey := (metas[3]?.map TxAccMeta.key).getD Pubkey.zero
  let dexAccount := committed.acctOrEmpty dexKey
  let dex := Dex.readBytes dexAccount.data
  let vault := committed.acctOrEmpty vaultKey
  dexAccount.owner = p ∧
  dex.magic = MAGIC_DEX ∧ dex.quoteMint = quoteMint ∧ dex.vaultPda = vaultKey ∧
  dex.nextMarketId = 1 ∧ dex.vaultBalance = 0 ∧
  vault.owner = splToken2022ProgId ∧ vault.data.size = 165 ∧ vault.splMint = quoteMint ∧
  vault.splOwner = vaultKey ∧ vault.splAmount = 0 ∧
  vault.splDelegateOpt = 0 ∧ vault.splCloseAuthOpt = 0 ∧ (vault.splState = 1 ∨ vault.splState = 2)

private def checkedResult (result : SvmStep Unit) (post : SvmState → Prop)
    [∀ t, Decidable (post t)] : Bool :=
  match result with
  | .ok _ t => decide (post t)
  | .err _ _ => false

/- Initialization acceptance below is concrete: no symbolic execution certificate is assumed. -/

/-- Both records are read from the committed chain, including the frozen token account state. -/
abbrev FixturePost (t : SvmState) : Prop :=
  let c := commitTx chain metas [payerKey] t
  let vault := c.acctOrEmpty concreteTypedWorld.vaultKey
  let dex := Dex.readBytes (c.acctOrEmpty concreteTypedWorld.dexKey).data
  (c.acctOrEmpty concreteTypedWorld.dexKey).owner = concreteTypedWorld.progId ∧
  dex.magic = MAGIC_DEX ∧ dex.quoteMint = mintKey ∧ dex.vaultPda = concreteTypedWorld.vaultKey ∧
  dex.nextMarketId = 1 ∧ dex.vaultBalance = 0 ∧
  vault.owner = splToken2022ProgId ∧ vault.data.size = 165 ∧ vault.splMint = mintKey ∧
  vault.splOwner = concreteTypedWorld.vaultKey ∧ vault.splAmount = 0 ∧
  vault.splDelegateOpt = 0 ∧ vault.splCloseAuthOpt = 0 ∧ vault.splState = 2

theorem real_handler_succeeds :
    checkedResult (Core.SimpleOps.handleInitDex ACC_MEM_LO initial) FixturePost = true := by
  decide +kernel

private theorem checked_execution {result : SvmStep Unit} {post : SvmState → Prop}
    [∀ t, Decidable (post t)]
    (checked : checkedResult result post = true) :
    ∃ t, result = .ok () t ∧ post t := by
  cases result with
  | err code t => cases checked
  | ok value t =>
    cases value
    exact ⟨t, rfl, of_decide_eq_true checked⟩

/-- Kernel-checked end-to-end initialization and committed vault fields for test 92. -/
theorem test92_handleInitDex_committed_exists :
    ∃ t, Core.SimpleOps.handleInitDex ACC_MEM_LO initial = .ok () t ∧ FixturePost t :=
  checked_execution (post := FixturePost) real_handler_succeeds

/-- Serialized bounds for the concrete test-92 initialization transaction. -/
theorem test92_bounds : AgaveTxBounds chain metas [payerKey] instruction := by
  unfold AgaveTxBounds
  constructor
  · decide +kernel
  · constructor
    · intro m member
      simp only [metas, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide +kernel
    · decide +kernel

/-- A real successful InitDex transaction on the two-extension frozen-default KYC mint
    (no `PermanentDelegate`). -/
theorem test92_handleInitDex_exists :
    ∃ t, Core.SimpleOps.handleInitDex ACC_MEM_LO initial = .ok () t := by
  obtain ⟨t, run, _⟩ := test92_handleInitDex_committed_exists
  exact ⟨t, run⟩

private def resultIsErr (result : SvmStep Unit) : Bool :=
  match result with
  | .ok _ _ => false
  | .err _ _ => true

/-- Concrete witness: `handleInitDex` rejects a `PermanentDelegate` (`ty = 12`) mint
    even when `allowFreeze = 1` (`#250`). -/
theorem permanentDelegate_handleInitDex_rejected (t : SvmState) :
    Core.SimpleOps.handleInitDex ACC_MEM_LO permDelInitial ≠ .ok () t := by
  have hErr : resultIsErr (Core.SimpleOps.handleInitDex ACC_MEM_LO permDelInitial) = true := by
    decide +kernel
  intro hOk
  rw [hOk] at hErr
  cases hErr

end Percolator.Verify.Token2022InitFixture

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.Token2022InitFixture."

