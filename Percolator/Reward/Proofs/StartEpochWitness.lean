import LeanSVM.Verify.WitnessAuto
import Percolator.Reward.Proofs.StartEpochWorks

/-!
# Percolator.Reward.Proofs.StartEpochWitness

Op 1 `StartEpoch`: an epoch is opened from the money in the vault, for a market that is gone.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.StartEpoch

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.Reward Percolator.Reward.Records Percolator.Reward.Audit.StartEpoch

abbrev wPid : Pubkey := ⟨1, 2, 3, 4⟩
abbrev wConfig : Pubkey := ⟨10, 11, 12, 13⟩
/-- A key on the curve: the new record signs. -/
abbrev wEpoch : Pubkey := ⟨22, 21, 22, 23⟩
abbrev wDex : Pubkey := ⟨30, 31, 32, 33⟩
abbrev wMarket : Pubkey := ⟨40, 41, 42, 43⟩
/-- The claim address of `wConfig`: the address of `["rewc", wConfig]` at bump 252, the first off the curve. -/
abbrev wClaim : Pubkey :=
  ⟨15722258745052873672, 12174127820822900895, 12467049713773204051, 9546153749358665583⟩
/-- The vault authority of `wConfig`: the address of `["rewm", wConfig]` at bump 253, the first off the curve. -/
abbrev wAuthority : Pubkey :=
  ⟨10653506233550282813, 9284902548692422460, 9200712524847378019, 12734492362015448453⟩
abbrev wQuoteMint : Pubkey := ⟨60, 61, 62, 63⟩
abbrev wQuoteVault : Pubkey := ⟨80, 81, 82, 83⟩
abbrev wCore : Pubkey := ⟨90, 91, 92, 93⟩

/-- A reward with no epoch running: 100 slots, batches from 1, one token per quote, nothing owed. -/
def wConfigData : ByteArray :=
  ⟨⟨u32ToLeBytes MAGIC_REWARD ++ [253, 0, 6, 6] ++ pubkeyToBytes wCore ++ pubkeyToBytes wDex ++
    pubkeyToBytes wMarket ++ pubkeyToBytes wQuoteMint ++ pubkeyToBytes wQuoteVault ++ List.replicate 128 0 ++
    u64ToLeBytes 100 ++ u64ToLeBytes 1 ++ u64ToLeBytes 1000000 ++ List.replicate 40 0 ++
    u64ToLeBytes 1⟩⟩

/-- The vault holds 500. -/
def wVaultData : ByteArray :=
  ⟨⟨pubkeyToBytes wQuoteMint ++ pubkeyToBytes wAuthority ++ u64ToLeBytes 500 ++ List.replicate 36 0 ++ [1] ++
    List.replicate 56 0⟩⟩

/-- The market account is gone: the system owns it again. -/
def chain : Chain :=
  WitnessAuto.mkChain 60
    [⟨wConfig, wPid, 1000, wConfigData, false⟩, ⟨wEpoch, wPid, 1000, ⟨⟨List.replicate 96 0⟩⟩, false⟩,
     ⟨wMarket, Pubkey.zero, 0, ByteArray.empty, false⟩, ⟨wClaim, Pubkey.zero, 0, ByteArray.empty, false⟩,
     ⟨wQuoteVault, splTokenProgId, 1000, wVaultData, false⟩]

def metas : List TxAccMeta :=
  [⟨wConfig, true⟩, ⟨wEpoch, true⟩, ⟨wMarket, false⟩, ⟨wClaim, false⟩, ⟨wQuoteVault, false⟩,
    ⟨splTokenProgId, false⟩]

def startIx : ByteArray := ⟨⟨[1]⟩⟩

theorem fits : AgaveTxBounds chain metas [wEpoch] startIx := by
  unfold AgaveTxBounds
  decide +kernel

def attempt : Call :=
  { c := chain, pid := wPid, sg := [wEpoch], ix := startIx, metas := metas, cpi := defaultCpiHandler, linked := []
    returns := fun _ _ => none, enough := by decide +kernel, fits, opcode := by decide +kernel
    policy := defaultCpiHandler_satisfies_cpiPolicyNested wPid, unlinked := unlinked_nil }

/-- The epoch opens, with all that the vault holds, and the first epoch number. -/
theorem opens : attempt.ok ∧ attempt.over ∧ attempt.total = 500 ∧ attempt.pot = 500 ∧ attempt.virtBids = 500 := by
  have allowed : attempt.Allowed :=
    { count := rfl, distinct := by unfold Attempt.Distinct; decide +kernel
      writable := ⟨show metaIsWritable metas wConfig = true by decide +kernel,
        show metaIsWritable metas wEpoch = true by decide +kernel⟩
      signed := List.mem_singleton_self wEpoch, config := by unfold IsRecord; decide +kernel
      blank := by unfold IsRecord; decide +kernel, accounts := by decide +kernel, vault := by decide +kernel
      authority := ⟨252, by unfold CanonicalBump; decide +kernel⟩, collected := by decide +kernel
      pot := by decide +kernel
      room := by decide +kernel }
  refine ⟨works attempt allowed, ?_⟩
  decide +kernel

end Percolator.Reward.Proofs.StartEpoch
