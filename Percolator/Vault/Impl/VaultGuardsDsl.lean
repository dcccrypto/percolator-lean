import Percolator.OracleAmmMatcher
import Percolator.Vault.Impl.VaultDsl

/-!
# Percolator.Vault.Impl.VaultGuardsDsl

Declarative guard stages of the vault instructions that end in a CPI: Op 0, 1, 2, 4 and 9.
Each stage lists the account checks in the order in which the handler makes them. Markets loops,
clock reads, stores and CPIs stay in `Percolator.PercolatorVault`.
-/
namespace Percolator.PercolatorVault

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open LeanSVM.Verify (Query)
open LeanSVM.Verify.Query
open Percolator

/-- A token account must be owned by the classic SPL Token program or by Token-2022. -/
@[inline] def pvCheckTokenOwner {ι : Type} {l : Nat} (i : ι) : Query ι l Unit where
  run p := checkSplTokenOwnerPtr (AccountView.ownerPtr (p.slot i))
  eval x := if decide ((x.acct i).owner = LeanSVM.Verify.splTokenProgId ∨
      (x.acct i).owner = LeanSVM.Verify.splToken2022ProgId) then .ok () else .error VErr.feeTokBad
  bounded _ := True
  valid {x p s} h _ := by
    have hk := h.key (.owner i) trivial
    dsimp only [Key.ptr, Key.get] at hk
    unfold checkSplTokenOwnerPtr
    simp only [Bind.bind, SolanaM.bind, SolanaM.require, result]
    rw [(LeanSVM.Verify.Token2022Specs.keyIsSplToken_spec ..).mpr ⟨rfl, rfl⟩]
    dsimp only
    rw [(LeanSVM.Verify.Token2022Specs.keyIsToken2022_spec ..).mpr ⟨rfl, rfl⟩, hk, Bool.decide_or]
    dsimp only
    split
    all_goals rfl

/-- `vault` is an initialized vault account of this program. -/
@[inline] def pvVaultQuery {ι : Type} {l : Nat} (vault : ι) : Query ι l Unit :=
  specialize (do
    check (← same (.owner vault) .program) Err.illegalOwner
    check ((← size vault) == PvOff.size) Err.invalidAccountData
    check ((← tag vault PvOff.magic) == MAGIC_PVAULT) PErr.invalidMagic)
    (fun p => checkPvVault (p.slot vault) p.pid) rfl

/-! ### Op 0 `InitVault` -/

inductive InitPos where
  | vault | dex | vaultAuthPda | vaultFeeTok | percProg | allowedMatcherProg

open InitPos in
/-- The new vault account: signed, writable, program-owned, exact size and not yet initialized. -/
@[inline] def initVaultQuery : Query InitPos 0 Unit := do
  check (← signer vault) Err.missingRequiredSignature
  check (← writable vault) Err.invalidAccountData
  check (← same (.owner vault) .program) Err.illegalOwner
  check ((← lamports vault) != 0) Err.accountNotRentExempt
  check ((← size vault) == PvOff.size) Err.invalidAccountData
  check ((← tag vault 0) == 0) Err.accountAlreadyInitialized

open InitPos in
/-- The DEX and the clean fee token account that the new vault is bound to. -/
@[inline] def initAccountsQuery : Query InitPos 0 Unit := do
  check (!(← same (.account allowedMatcherProg) (.account percProg))) VErr.matcherNotAllowed
  check (← same (.owner dex) (.account percProg)) Err.illegalOwner
  check ((← size dex) == DexOff.size) Err.invalidAccountData
  check ((← tag dex DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
  pvCheckTokenOwner vaultFeeTok
  check ((← size vaultFeeTok) == 165) VErr.feeTokBad
  let state ← byte vaultFeeTok 108
  let amount ← word vaultFeeTok 64
  check (state == 1 && amount == 0) VErr.feeTokBad
  check (← same (.field vaultFeeTok 0) (.field dex DexOff.quoteMint)) PErr.mintMismatch
  check (← same (.field vaultFeeTok 32) (.account vaultAuthPda)) VErr.feeTokBad
  let delegate ← tag vaultFeeTok 72
  let closeAuth ← tag vaultFeeTok 128
  check (delegate == 0 && closeAuth == 0) VErr.feeTokBad
  check (!(← same (.account vaultFeeTok) (.field dex DexOff.vaultPda))) PErr.aliasedAccounts

/-! ### Op 1 `SetVaultMatcher` -/

inductive SetMatcherPos where
  | vault | vaultPfl | percProg | mc

open SetMatcherPos in
/-- The vault and its portfolio. The handler then requires `vaultPfl.matcherCtx == 0` (one-shot bind)
before `setMatcherCtxQuery`. -/
@[inline] def setMatcherQuery : Query SetMatcherPos 0 Unit := do
  check (← signer vault) Err.missingRequiredSignature
  check (← writable vault) Err.invalidAccountData
  pvVaultQuery vault
  check (← same (.account percProg) (.field vault PvOff.percProg)) VErr.progMismatch
  check (← same (.account vaultPfl) (.field vault PvOff.vaultPortfolio)) VErr.pflMismatch
  check (← same (.owner vaultPfl) (.account percProg)) Err.illegalOwner
  check ((← size vaultPfl) == PflOff.size) Err.invalidAccountData
  check ((← tag vaultPfl PflOff.magic) == MAGIC_PORTFOLIO) PErr.invalidMagic

open SetMatcherPos in
/-- The bound context is owned by the allowed matcher and quotes this vault's portfolio on its DEX. -/
@[inline] def setMatcherCtxQuery : Query SetMatcherPos 0 Unit := do
  check (← same (.owner mc) (.field vault PvOff.allowedMatcherProg)) VErr.matcherNotAllowed
  check ((← size mc) == OracleAmmMatcher.AmmOff.size) VErr.matcherNotAllowed
  check ((← tag mc 0) == MAGIC_MRET) VErr.matcherNotAllowed
  check (← same (.field mc OracleAmmMatcher.AmmOff.percolatorProg) (.field vault PvOff.percProg))
    VErr.progMismatch
  check (← same (.field mc OracleAmmMatcher.AmmOff.dex) (.field vault PvOff.dex)) PErr.dexMismatch
  check (← same (.field mc OracleAmmMatcher.AmmOff.lpPfl) (.field vault PvOff.vaultPortfolio))
    VErr.pflMismatch

/-! ### Op 2 `DepositVault` -/

inductive DepositPos where
  | vault | receipt | depositor | dex | tokProg | percProg

open DepositPos in
/-- Signer, pinned accounts and a positive `amount`, which is returned. -/
@[inline] def depositQuery : Query DepositPos 9 UInt64 := do
  check (← signer depositor) Err.missingRequiredSignature
  check (← writable vault) Err.invalidAccountData
  check (← writable receipt) Err.invalidAccountData
  pvVaultQuery vault
  check (← same (.account percProg) (.field vault PvOff.percProg)) VErr.progMismatch
  check (← same (.account dex) (.field vault PvOff.dex)) PErr.dexMismatch
  pvCheckTokenProg tokProg
  let amount ← arg 1
  check (amount > 0) PErr.invalidParams
  check (← same (.owner receipt) .program) Err.illegalOwner
  check ((← lamports receipt) != 0) Err.accountNotRentExempt
  check ((← size receipt) == PvRecOff.size) Err.invalidAccountData
  return amount

/-! ### Op 4 `VaultTakeoverLiquidate` -/

inductive TakeoverPos where
  | vault | ammCtx | dex | mkt | vaultFeeTok | tokProg | vaultPfl | percProg

open TakeoverPos in
/-- Pinned accounts, a paused (reduce-only) matcher and a market belonging to the vault's DEX. -/
@[inline] def takeoverQuery : Query TakeoverPos 0 Unit := do
  pvVaultQuery vault
  check (← same (.account percProg) (.field vault PvOff.percProg)) VErr.progMismatch
  check (← same (.account dex) (.field vault PvOff.dex)) PErr.dexMismatch
  check (← same (.account vaultPfl) (.field vault PvOff.vaultPortfolio)) VErr.pflMismatch
  check (← same (.account vaultFeeTok) (.field vault PvOff.vaultFeeTok)) VErr.feeTokBad
  check ((← size vaultFeeTok) >= 165) VErr.feeTokBad
  pvCheckTokenProg tokProg
  check (← same (.owner vaultPfl) (.account percProg)) Err.illegalOwner
  check ((← size vaultPfl) == PflOff.size) Err.invalidAccountData
  check ((← tag vaultPfl PflOff.magic) == MAGIC_PORTFOLIO) PErr.invalidMagic
  check (← same (.account ammCtx) (.field vaultPfl PflOff.matcherCtx)) VErr.matcherNotAllowed
  check (← same (.owner ammCtx) (.field vault PvOff.allowedMatcherProg)) VErr.matcherNotAllowed
  check ((← size ammCtx) == OracleAmmMatcher.AmmOff.size) VErr.matcherNotAllowed
  check ((← tag ammCtx 0) == MAGIC_MRET) VErr.matcherNotAllowed
  check (← same (.field ammCtx OracleAmmMatcher.AmmOff.percolatorProg) (.field vault PvOff.percProg))
    VErr.progMismatch
  check (← same (.field ammCtx OracleAmmMatcher.AmmOff.dex) (.field vault PvOff.dex))
    PErr.dexMismatch
  check ((← byte ammCtx OracleAmmMatcher.AmmOff.paused) == 1) VErr.matcherNotAllowed
  check (← same (.owner mkt) (.account percProg)) Err.illegalOwner
  check ((← size mkt) == MktOff.size) Err.invalidAccountData
  check ((← tag mkt MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  check (← same (.field mkt MktOff.dex) (.field vault PvOff.dex)) PErr.dexMismatch

/-! ### Op 9 `SettleMaturedWithdrawVault` -/

inductive SettlePos where
  | vault | receipt | owner | destTok | dex | tokProg | percProg

open SettlePos in
/-- The queued receipt and a payout account that belongs to the request's owner. -/
@[inline] def settleQuery : Query SettlePos 0 Unit := do
  check (← writable vault) Err.invalidAccountData
  check (← writable receipt) Err.invalidAccountData
  check (← writable owner) Err.invalidAccountData
  check (!(← same (.account receipt) (.account owner))) PErr.aliasedAccounts
  pvVaultQuery vault
  check (← same (.account percProg) (.field vault PvOff.percProg)) VErr.progMismatch
  check (← same (.account dex) (.field vault PvOff.dex)) PErr.dexMismatch
  pvCheckTokenProg tokProg
  check (← same (.owner receipt) .program) Err.illegalOwner
  check ((← size receipt) == PvRecOff.size) Err.invalidAccountData
  check ((← tag receipt PvRecOff.magic) == MAGIC_PVREC) PErr.invalidMagic
  check (← same (.field receipt PvRecOff.vault) (.account vault)) VErr.vaultMismatch
  check (← same (.field receipt PvRecOff.owner) (.account owner)) PErr.ownerMismatch
  pvCheckTokenOwner destTok
  check ((← size destTok) >= 165) VErr.feeTokBad
  check ((← byte destTok 108) == 1) VErr.feeTokBad
  check (← same (.field destTok 32) (.field receipt PvRecOff.owner)) PErr.ownerMismatch
  check ((← size dex) == DexOff.size) Err.invalidAccountData
  check (← same (.field destTok 0) (.field dex DexOff.quoteMint)) PErr.mintMismatch

end Percolator.PercolatorVault
