import Percolator.Core.Impl.VaultPayoutsDsl
import LeanSVM.Verify.TypedTrail

namespace Percolator.Core.VaultOps

open LeanSVM LeanSVM.CPI
open LeanSVM.Verify (parseStrict7Trail)

/-!
The account declarations in `Percolator.TypedAccounts` check each slot's attributes
in wire order. The vault handlers check the instruction length first, then the
signature and writable flags, then the state account owners, sizes, and magics.
These bundles parse the wire slots and reject duplicates so each handler can
retain that validation order and its error precedence.
-/
svm_accounts VaultTransferAccs (dupErr := PErr.aliasedAccounts) where
  | dex       : readOnly
  | state     : readOnly
  | authority : readOnly
  | token     : readOnly
  | mint      : readOnly
  | vaultPda  : readOnly
  | tokProg   : readOnly

/-- The reward instruction places the mint and vault before the destination. -/
svm_accounts RewardTransferAccs (dupErr := PErr.aliasedAccounts) where
  | dex      : readOnly
  | mkt      : readOnly
  | rewAuth  : readOnly
  | mint     : readOnly
  | vaultPda : readOnly
  | destTok  : readOnly
  | tokProg  : readOnly

@[inline] def runVault7 {α β : Type} {len : UInt64}
    (h : LeanSVM.Verify.Query.CpiUpdate2 Impl.VaultSlot len α β)
    (input : Ptr) : SolanaM Unit := do
  let (a0, a1, a2, a3, a4, a5, a6, ix, progId) ← VaultTransferAccs.unpack input
  let slot : Impl.VaultSlot → Ptr := fun i => match i with
    | .dex => a0 | .state => a1 | .auth => a2 | .tok => a3 | .mint => a4 | .vault => a5 | .tokProg => a6
  h.run (pure 0) ⟨slot, ix, progId⟩

@[inline] def runReward7 {α β : Type} {len : UInt64}
    (h : LeanSVM.Verify.Query.CpiUpdate2 Impl.VaultSlot len α β)
    (input : Ptr) : SolanaM Unit := do
  let (a0, a1, a2, a3, a4, a5, a6, ix, progId) ← RewardTransferAccs.unpack input
  let slot : Impl.VaultSlot → Ptr := fun i => match i with
    | .dex => a0 | .state => a1 | .auth => a2 | .mint => a3 | .vault => a4 | .tok => a5 | .tokProg => a6
  h.run (pure 0) ⟨slot, ix, progId⟩

@[noinline] def handleDepositCollateral (input : Ptr) : SolanaM Unit :=
  runVault7 Impl.depositCollateralHandler input

def handleWithdrawCollateral (input : Ptr) : SolanaM Unit := do
  let (dex, pfl, owner, destTok, mint, vaultPda, tokProg, trailStart, trailCnt, ix, progId) ←
    parseStrict7Trail input PErr.aliasedAccounts
  let slot (i : Percolator.Core.Impl.WithdrawSlot) := match i with
    | .dex => dex | .pfl => pfl | .owner => owner | .dest => destTok
    | .mint => mint | .vault => vaultPda | .tok => tokProg
  Percolator.Core.Impl.withdrawAction.run
    (Percolator.Core.Impl.withdrawClock pfl trailStart trailCnt progId) ⟨slot, ix, progId⟩

/-- Op 8 (`DepositInsurance`): Permissionless direct quote deposit into `m.insurance` (`I_m`) at ANY time.
    LP share-pool accounting lives in the external standalone `InsuranceModule` program.
    Accounts (7): `0. dex (W)`, `1. mkt (W)`, `2. depositor (S)`, `3. srcTok (W)`,
      `4. mint`, `5. vaultPda (W)`, `6. tokProg`.
    Ix data (9 bytes): `[8, amount:u64]`. -/
@[noinline] def handleDepositInsurance (input : Ptr) : SolanaM Unit :=
  runVault7 Impl.depositInsuranceHandler input

/-- Op 9 (`WithdrawInsurance`): `insuranceAuth`-signed withdrawal up to unencumbered `m.insurance` (`I_m`)
    at ANY time (even while `OI > 0` or `insFronted > 0`).
    Accounts (7): `0. dex (W)`, `1. mkt (W)`, `2. insAuth (S)`, `3. destTok (W)`,
      `4. mint`, `5. vaultPda (W)`, `6. tokProg`.
    Ix data (9 bytes): `[9, amount:u64]`. -/
@[noinline] def handleWithdrawInsurance (input : Ptr) : SolanaM Unit :=
  runVault7 Impl.withdrawInsuranceHandler input

/-- Op 24 (`DepositBuffer`): Permissionless direct quote deposit into `m.buffer` (`B_m`).
    Accounts (7): `0. dex (W)`, `1. mkt (W)`, `2. depositor (S)`, `3. srcTok (W)`,
      `4. mint`, `5. vaultPda (W)`, `6. tokProg`.
    Ix data (9 bytes): `[24, amount:u64]`. -/
@[noinline] def handleDepositBuffer (input : Ptr) : SolanaM Unit :=
  runVault7 Impl.depositBufferHandler input

/-- Op 25 (`WithdrawBuffer`): `bufferAuth`-signed withdrawal up to `m.buffer` (`B_m`).
    Allowed in `STATUS_ACTIVE`, `STATUS_WINDDOWN`, or `STATUS_RESOLVED` (never tombstoned).
    Does NOT trigger wind-down even if it empties `m.buffer` (only a bad-debt charge does).
    Accounts (7): `0. dex (W)`, `1. mkt (W)`, `2. bufAuth (S)`, `3. destTok (W)`,
      `4. mint`, `5. vaultPda (W)`, `6. tokProg`.
    Ix data (9 bytes): `[25, amount:u64]`. -/
@[noinline] def handleWithdrawBuffer (input : Ptr) : SolanaM Unit :=
  runVault7 Impl.withdrawBufferHandler input

/-- Claim market-specific accrued reward fees (`Market.rewardAccrued`, `F_m`) from `DexVault` → `destTok`.
    ONLY the market's immutable `Market.rewardRecipient` (e.g. a per-market `RewardModule` buy-and-burn PDA)
    may sign! User capital (`C`), insurance (`I`), realized pools (`R`), and EVERY
    other market's `F_{m'}` are 100% untouchable (`V -= claimAmt`, `F_tot -= claimAmt`, `F_m -= claimAmt`)! -/
@[noinline] def handleClaimReward (input : Ptr) : SolanaM Unit :=
  runReward7 Impl.claimRewardHandler input

end Percolator.Core.VaultOps
