import Percolator.Core.Audit.Ledger
import Percolator.Core.Abi.Fixtures
import Percolator.Core.SimpleOps

/-!
# Percolator.Core.Proofs.LedgerStep0Kernel

Isolated leaf proving `nvStep0_handle_ok` (`InitDex` succeeds on `nvC0`) once via `decide +kernel`,
so downstream `LedgerNVHelpers` and `LedgerNV` iterate in ~3 seconds without re-running kernel
reduction on `handleInitDex`.
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Abi Percolator.Core.SimpleOps

def nvFreshDex : ChainAcct :=
  ⟨abiDexKey, abiVaultPid, 1, ⟨⟨List.replicate Dex.size.toNat 0⟩⟩, false⟩

def nvAdminAcct : ChainAcct :=
  ⟨abiWOwnerKey, systemProgId, 10_000_000, ByteArray.empty, false⟩

def nvFreshPfl : ChainAcct :=
  ⟨abiWPflKey, abiVaultPid, 1, ⟨⟨List.replicate PflOff.size.toNat 0⟩⟩, false⟩

def nvAccts0 : List ChainAcct :=
  [nvFreshDex, nvAdminAcct, abiMintAcct, nvFreshPfl, openUserTokAcct]

def nvC0 : Chain := WitnessAuto.mkChain 1 nvAccts0

abbrev nvMs0 : List TxAccMeta :=
  initDexMetas abiDexKey abiWOwnerKey abiWMintKey abiVaultKey splTokenProgId systemProgId

abbrev nvMs1 : List TxAccMeta :=
  initPortfolioMetas abiDexKey abiWPflKey abiWOwnerKey

abbrev nvMs2 : List TxAccMeta :=
  vault7Metas abiDexKey abiWPflKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey

abbrev nvIx0 : ByteArray := initDexIx 255 6 0 2_039_280
abbrev nvIx1 : ByteArray := initPortfolioIx
abbrev nvIx2 : ByteArray := amountIx IxOp.depositCollateral 100_000
abbrev nvIx3 : ByteArray := amountIx IxOp.withdrawCollateral 40_000

theorem nvS0 : LocalTxSetup nvC0 nvMs0 [abiWOwnerKey] nvIx0 abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem nvL0 : Live nvC0 nvMs0 := by
  intro k _ a hA
  have hMem := List.mem_of_find?_eq_some hA
  simp only [nvAccts0, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem nvStep0_handle_ok :
    Contract.succeeded (handleInitDex ACC_MEM_LO
      (serializeTx nvC0 nvMs0 [abiWOwnerKey] nvIx0 abiVaultPid)) = true := by
  decide +kernel

end Percolator.Core.Proofs
