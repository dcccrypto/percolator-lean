import Percolator.Verify.TypedChainComposition
import Percolator.Core.SimpleOps
import LeanSVM.Verify.Token2022Cpi

namespace Percolator.Verify.Token2022InitFixture
open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition

def payerKey : Pubkey :=
  ⟨0x6666666666666658, 0x6666666666666666, 0x6666666666666666, 0x6666666666666666⟩
def mintKey : Pubkey := ⟨22, 0, 0, 0⟩
def mintBytes : ByteArray :=
  ⟨Array.ofFn fun k : Fin 275 => Token2022Cpi.fixtureMintByte false k.val⟩
def chain : Chain :=
  { accts := fun key => some
      { key := key
        owner := if key == concreteTypedWorld.dexKey then concreteTypedWorld.progId
          else if key == mintKey then splToken2022ProgId else systemProgId
        lamports := if key == payerKey then 2_039_280 else if key == concreteTypedWorld.dexKey then 1 else 0
        data := if key == concreteTypedWorld.dexKey then
            ⟨Array.replicate Dex.size.toNat 0⟩
          else if key == mintKey then mintBytes else ByteArray.empty }
    keysConsistent := by
      intro k a h
      exact (congrArg ChainAcct.key (Option.some.inj h)).symm }
def metas : List TxAccMeta :=
  [⟨concreteTypedWorld.dexKey, true⟩, ⟨payerKey, true⟩, ⟨mintKey, false⟩,
   ⟨concreteTypedWorld.vaultKey, true⟩, ⟨splToken2022ProgId, false⟩, ⟨systemProgId, false⟩]
def instruction : ByteArray :=
  ⟨#[0, 255, 6, 1, 240, 29, 31, 0, 0, 0, 0, 0]⟩
def initial : SvmState :=
  serializeTxWithCpi chain metas [payerKey] instruction concreteTypedWorld.progId token2022CpiHandler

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

/-- A real successful InitDex transaction on the three-extension frozen-default mint. -/
theorem test92_handleInitDex_exists :
    ∃ t, Core.SimpleOps.handleInitDex ACC_MEM_LO initial = .ok () t := by
  obtain ⟨t, run, _⟩ := test92_handleInitDex_committed_exists
  exact ⟨t, run⟩

end Percolator.Verify.Token2022InitFixture

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.Token2022InitFixture."

