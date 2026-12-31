import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.SignedHandlerForm
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.DispatchRows
import Percolator.Reward.Impl.Market

/-!
# Percolator.Reward.Impl.Collect

Op 5 `Collect`, as one declared handler. It writes nothing: it asks Core to pay what the market has accrued for this
reward into the quote vault. The address that signs the call owns none of the reward's accounts.
-/

namespace Percolator.Reward.Handlers

open LeanSVM LeanSVM.Input LeanSVM.CPI Percolator Percolator.Reward
open LeanSVM.Verify (Query Pubkey splTokenProgId)
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslMultiWrite

def EVT_COLLECT : UInt64 := 45

accounts Collect := config, market, authority, dex, quoteMint, dexVault, quoteVault, token, core

open Collect LeanSVM.Verify.Query in
@[inline] def collectRead : Query (Fin 9) 1 MarketRead := do
  check (← same (.account core) (.field config Rec.Reward.percProgOff)) RErr.progMismatch
  check (← same (.account dex) (.field config Rec.Reward.dexOff)) RErr.dexMismatch
  check (← same (.account market) (.field config Rec.Reward.marketOff)) RErr.mktMismatch
  check (← same (.account quoteMint) (.field config Rec.Reward.quoteMintOff)) RErr.mintMismatch
  check (← same (.account quoteVault) (.field config Rec.Reward.quoteVaultOff)) RErr.vaultMismatch
  check (LeanSVM.Verify.DslArith.pubkeyEq4 (← readKey token) splTokenProgId) PErr.invalidTokenProg
  -- the Core never gets the bids, not even to add to them; neither does the address that signs for the call
  check (!(← same (.account authority) (.field config Rec.Reward.targetEscrowOff))) RErr.vaultMismatch
  check (!(← same (.account dexVault) (.field config Rec.Reward.targetEscrowOff))) RErr.vaultMismatch
  marketRead config market authority

/-- The claim address `["rewc", config]`, canonical. The market pays it; none of the reward's
    accounts is its. -/
def collectAuthority : PdaCheck (Fin 9) :=
  { tag := TAG_REW_CLAIM, seed1 := .account Collect.config, account := Collect.authority, err := RErr.recipientBad }

open Collect in
/-- `ClaimReward` of all that has accrued, on the config's Core, signed by the claim address. The DEX is read-only. -/
@[inline] def collectCall : BoundCpiSpecExt (Fin 9) MarketRead Unit :=
  .unsigned (.field config Rec.Reward.percProgOff) core 544 16
    (fun a _ _ => IxBytes.u8 IxOp.claimReward (IxBytes.u64 a.accrued IxBytes.nil))
    (fun _ _ _ => BoundEntries.cons dex false false <| BoundEntries.cons market true false <|
      -- read-only: Core must not be able to put anything, a multisig above all, at the claim address
      BoundEntries.cons authority false true <| BoundEntries.cons quoteMint false false <|
      BoundEntries.cons dexVault true false <| BoundEntries.cons quoteVault true false <|
      BoundEntries.cons token false false BoundEntries.nil)

open Collect in
/-- Op 5 (`Collect`), open to anyone. Ix data: `[5]`. With nothing accrued it succeeds and calls nobody. -/
@[inline] def collect (_now : UInt64) : LeanSVM.Verify.Handler 0 (Fin 9) 1 MarketRead Unit where
  targets := nofun
  specs := [(config, { owner := .program, minSize := Rec.Reward.size, exactSize := some Rec.Reward.size,
                       tag := some (0, MAGIC_REWARD), errTag := PErr.invalidMagic })]
  errAlias := PErr.aliasedAccounts
  read := collectRead
  compute := fun _ _ => pure ()
  fields := nofun
  event := fun a slot _ => ⟨EVT_COLLECT, slot, a.accrued, 0, 0⟩

/-- `collect`, then `collectCall` signed for the claim address, if something has accrued. -/
def handleCollect (input : Ptr) : SolanaM Unit := do
  unroll_entry (LeanSVM.Verify.Handler.signedEntry collectAuthority (fun now => (collect now).toVerifiedHandlerN)
    collectCall (fun a _ _ => a.accrued != 0) PErr.aliasedAccounts (input := input))

/-- Op 5 takes exactly its nine accounts. -/
def collectEntry : Ptr → SolanaM Unit := LeanSVM.Verify.CheckedDispatch.exactly Collect.count handleCollect

end Percolator.Reward.Handlers
