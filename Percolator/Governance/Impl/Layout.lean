import LeanSVM.Math
import LeanSVM.Verify.TypedStruct
import LeanSVM.Verify.TypedMath

/-!
# Percolator.Governance.Impl.Layout

Constants, error codes, typed `svm_struct` account layouts, and pure majority/window
arithmetic for `Percolator.GovernanceModule` (`governance_module.so`).
Zero transitive imports of `Percolator.Core`.
-/
namespace Percolator.GovernanceModule

open LeanSVM
open LeanSVM.Math
open LeanSVM.Verify

abbrev GOV_REALM_MAGIC  : UInt32 := 0x4C525647 -- "GVRL"
abbrev GOV_ESCROW_MAGIC : UInt32 := 0x53455647 -- "GVES"
abbrev GOV_PROP_MAGIC   : UInt32 := 0x50525647 -- "GVRP"
abbrev GOV_VOTE_MAGIC   : UInt32 := 0x54565647 -- "GVVT"
abbrev DEAD_MAGIC       : UInt32 := 0x44414544 -- "DEAD"
abbrev TAG_GOV_ESCROW   : UInt32 := 0x76766F67 -- "govv" (escrow authority seed)
abbrev TAG_GOV_VOTE     : UInt32 := 0x72766F67 -- "govr" (vote record seed)

namespace GErr
  def aliased       : UInt64 := 700
  def badMagic      : UInt64 := 701
  def realmMismatch : UInt64 := 702
  def mintMismatch  : UInt64 := 703
  def votingClosed  : UInt64 := 704
  def alreadyPassed : UInt64 := 705
  def noMajority    : UInt64 := 706
  def badOp         : UInt64 := 707
  def pdaMismatch   : UInt64 := 708
  def badParams     : UInt64 := 709
  def vaultMismatch : UInt64 := 710
  def notOwner      : UInt64 := 711
  def stillLocked   : UInt64 := 712
  def insufficient  : UInt64 := 713
  def alreadyVoted  : UInt64 := 714
end GErr

/-- Realm root (`88` bytes). Every field except `nextProposalId` is frozen at `InitGovRealm`. -/
svm_struct GovRealm where
  magic             : u32    @ 0
  version           : u8     @ 4
  escAuthBump       : u8     @ 5
  mint              : pubkey @ 8
  votingPeriodSlots : u64    @ 40
  nextProposalId    : u64    @ 48
  escrowVault       : pubkey @ 56

/-- Owner-bound escrow ledger entry (`88` bytes). Only `owner` can withdraw, and only after `unlockSlot`. -/
svm_struct VoteEscrow where
  magic      : u32    @ 0
  realm      : pubkey @ 8
  owner      : pubkey @ 40
  amount     : u64    @ 72
  unlockSlot : u64    @ 80

/-- Proposal (`144` bytes). This is the canonical layout that `IncentivesModule` reads directly.
    `actionKind`: `0 = AddTarget`, `1 = SetTargetWeight`, `2 = SetMintRateBps`, `3 = VetoProposal`.
    `passed`: `0 = open`, `1 = passed`, `2 = vetoed`. -/
svm_struct GovProposal where
  magic          : u32    @ 0
  passed         : u8     @ 4
  actionKind     : u8     @ 5
  targetKind     : u8     @ 6
  realm          : pubkey @ 8
  proposalId     : u64    @ 40
  targetKey      : pubkey @ 48
  receiptProgram : pubkey @ 80
  newValue       : u64    @ 112
  votingEndSlot  : u64    @ 120
  snapshotSupply : u64    @ 128
  yesVotes       : u64    @ 136

/-- One-vote marker (`80` bytes) at the canonical address of `(proposal, voter)`. -/
svm_struct VoteRecord where
  magic      : u32    @ 0
  voted      : u8     @ 4
  realm      : pubkey @ 8
  proposalId : u64    @ 40
  voter      : pubkey @ 48

/-- Strict coin-weighted majority `2 * yes > max(snapshot, live)`, evaluated as `yes > max / 2`
    so that no `u64` product can overflow. -/
@[inline] def strictMajority (yes snapshot live : UInt64) : Bool :=
  yes > maxU64 snapshot live / 2

/-- Strict coin-weighted veto majority: strictly `> 50%` of `max(snapshot, live)` AND strictly
    more votes than the original proposal (`origYes`), capped at `sup - 1` so even a 100%
    unanimous proposal can still be vetoed by a 100% unanimous veto if a bug is discovered. -/
@[inline] def strictVetoMajority (vetoYes snapshot live origYes : UInt64) : Bool :=
  let sup := maxU64 snapshot live
  let cap := if sup > 0 then sup - 1 else 0
  let floor := maxU64 (sup / 2) (minU64 origYes cap)
  sup > 0 && vetoYes > floor

/-- Finalization stays open until the end of the bounded post-vote window. -/
@[inline] def finalizeEndSlot (endSlot period : UInt64) : SolanaM UInt64 :=
  checkedAdd64 endSlot period

end Percolator.GovernanceModule
