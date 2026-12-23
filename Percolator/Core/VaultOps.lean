import Percolator.Core.Kernels
import LeanSVM.Verify.TypedTrail

namespace Percolator.Core.VaultOps

open LeanSVM LeanSVM.CPI
open LeanSVM.Verify (checkOwnedMagic parseStrict7Trail)
open Kernels (checkAllLegsFreshLoop checkDexVaultAndMint pubkeyIsZero)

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

/-- Upstream #389: every open leg whose market is still ACTIVE needs a price no older than that market's `maxStaleness`.
    Runs after `checkAllLegsFreshLoop`, which has already found and validated each leg's market in the trailing accounts. A market
    in wind-down has a fixed price, so its age does not count. -/
def requireYoungPricesLoop (pflData trailStart trailCnt curSlot idx : UInt64) : SolanaM Unit := do
  if h : idx >= MAX_LEGS then
    return ()
  else
    let lp := Kernels.legPtrAt pflData idx
    if (← Leg.get_active lp) != 0 then
      if (← Leg.get_side lp) != SIDE_FLAT then
        let mkt ← Kernels.findMktInTrailLoop trailStart (lp + Leg.marketOff) trailCnt
        SolanaM.require (mkt != 0) PErr.stalePortfolioLeg
        let mData := AccountView.dataPtr mkt
        if (← Market.get_status mData) == STATUS_ACTIVE then
          Kernels.checkOracleFresh mData curSlot
    requireYoungPricesLoop pflData trailStart trailCnt curSlot (idx + 1)
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  have hlt : idx.toNat < MAX_LEGS.toNat := by
    have : ¬ (idx >= MAX_LEGS) := h
    exact Nat.lt_of_not_ge (fun hge => this (UInt64.le_iff_toNat_le.mpr hge))
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hmax : MAX_LEGS.toNat = 8 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by
    rw [UInt64.toNat_add, h1]
    exact Nat.mod_eq_of_lt (by omega)
  change (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]
  omega

/-- The reward instruction places the mint and vault before the destination. -/
svm_accounts RewardTransferAccs (dupErr := PErr.aliasedAccounts) where
  | dex      : readOnly
  | mkt      : readOnly
  | rewAuth  : readOnly
  | mint     : readOnly
  | vaultPda : readOnly
  | destTok  : readOnly
  | tokProg  : readOnly

def handleDepositCollateral (input : Ptr) : SolanaM Unit := do
  let (dex, pfl, owner, ownerTok, mint, vaultPda, tokProg, ix, progId) ← VaultTransferAccs.unpack input
  SolanaM.require (ix.len >= 9) Err.invalidInstructionData
  AccountView.requireSigner owner
  AccountView.requireWritable dex
  AccountView.requireWritable pfl
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkOwnedMagic pfl progId (PortfolioHeader.size + MAX_LEGS * Leg.size) MAGIC_PORTFOLIO PErr.invalidMagic
  let dData := AccountView.dataPtr dex
  let fData := AccountView.dataPtr pfl
  requireKeyEq (AccountView.keyPtr dex) (PortfolioHeader.ptr_dex fData) PErr.dexMismatch
  checkDexVaultAndMint dData mint vaultPda tokProg
  requireKeyNe (AccountView.keyPtr ownerTok) (AccountView.keyPtr vaultPda) PErr.aliasedAccounts

  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) PErr.invalidParams
  let dec ← Dex.get_decimals dData
  tokenTransferChecked tokProg ownerTok mint vaultPda owner amount dec

  let _ ← Dex.add_vaultBalance dData amount
  let _ ← Dex.add_totalCapital dData amount
  let _ ← PortfolioHeader.add_capital fData amount

def handleWithdrawCollateral (input : Ptr) : SolanaM Unit := do
  let (dex, pfl, owner, destTok, mint, vaultPda, tokProg, trailStart, trailCnt, ix, progId) ←
    parseStrict7Trail input PErr.aliasedAccounts
  SolanaM.require (ix.len >= 9) Err.invalidInstructionData
  AccountView.requireSigner owner
  AccountView.requireWritable dex
  AccountView.requireWritable pfl
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkOwnedMagic pfl progId (PortfolioHeader.size + MAX_LEGS * Leg.size) MAGIC_PORTFOLIO PErr.invalidMagic
  let dData := AccountView.dataPtr dex
  let fData := AccountView.dataPtr pfl
  requireKeyEq (AccountView.keyPtr dex)   (PortfolioHeader.ptr_dex fData)   PErr.dexMismatch
  requireKeyEq (AccountView.keyPtr owner) (PortfolioHeader.ptr_owner fData) PErr.ownerMismatch
  checkDexVaultAndMint dData mint vaultPda tokProg
  requireKeyNe (AccountView.keyPtr destTok) (AccountView.keyPtr vaultPda) PErr.aliasedAccounts

  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) PErr.invalidParams

  -- Same-slot post-oracle freshness & per-leg lockedMm integrity: every active open leg must have
  -- been refreshed in `curSlot`, match its live `Market` (`entryK == kSide` & post-oracle flag),
  -- AND hold full `lockedMm >= cachedMm`! Flat portfolios pass with 0 trailing accounts!
  let curSlot ← Kernels.getClockSlot
  let freshCtx ← stackAlloc Kernels.FreshCtx.size
  Kernels.FreshCtx.set_progId freshCtx progId
  Kernels.FreshCtx.set_mktArr freshCtx 0
  Kernels.FreshCtx.set_nArr freshCtx 0
  Kernels.FreshCtx.set_trailStart freshCtx (if trailCnt > 0 then trailStart else 0)
  Kernels.FreshCtx.set_trailCnt freshCtx trailCnt
  checkAllLegsFreshLoop fData freshCtx curSlot 0 true
  requireYoungPricesLoop fData trailStart trailCnt curSlot 0

  let freeCap ← PortfolioHeader.get_capital fData
  let remFree ← checkedSub64 freeCap amount PErr.insufficientFunds
  let totCap  ← checkedAdd64 remFree (← PortfolioHeader.get_totalLockedMm fData)
  SolanaM.require (totCap >= (← PortfolioHeader.get_totalIm fData)) PErr.insufficientMargin

  PortfolioHeader.set_capital fData remFree
  let _ ← Dex.sub_totalCapital dData amount
  let _ ← Dex.sub_vaultBalance dData amount
  let dec  ← Dex.get_decimals dData
  let bump ← Dex.get_vaultBump dData
  tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amount dec
    TAG_DEX_VAULT (AccountView.keyPtr dex) bump

/-- Op 8 (`DepositInsurance`): Permissionless direct quote deposit into `m.insurance` (`I_m`) at ANY time.
    LP share-pool accounting lives in the external standalone `InsuranceModule` program.
    Accounts (7): `0. dex (W)`, `1. mkt (W)`, `2. depositor (S)`, `3. srcTok (W)`,
      `4. mint`, `5. vaultPda (W)`, `6. tokProg`.
    Ix data (9 bytes): `[8, amount:u64]`. -/
def handleDepositInsurance (input : Ptr) : SolanaM Unit := do
  let (dex, mkt, depositor, srcTok, mint, vaultPda, tokProg, ix, progId) ← VaultTransferAccs.unpack input
  SolanaM.require (ix.len >= 9) Err.invalidInstructionData
  AccountView.requireSigner depositor
  AccountView.requireWritable dex
  AccountView.requireWritable mkt
  AccountView.requireWritable srcTok
  AccountView.requireWritable vaultPda
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic
  let dData := AccountView.dataPtr dex
  let mData := AccountView.dataPtr mkt
  requireKeyEq (AccountView.keyPtr dex) (Market.ptr_dex mData) PErr.dexMismatch
  checkDexVaultAndMint dData mint vaultPda tokProg
  requireKeyNe (AccountView.keyPtr srcTok) (AccountView.keyPtr vaultPda) PErr.aliasedAccounts

  let st ← Market.get_status mData
  SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) PErr.invalidParams

  let dec ← Dex.get_decimals dData
  tokenTransferChecked tokProg srcTok mint vaultPda depositor amount dec
  let _ ← Market.add_insurance mData amount
  let _ ← Dex.add_totalInsurance dData amount
  let _ ← Dex.add_vaultBalance dData amount

/-- Op 9 (`WithdrawInsurance`): `insuranceAuth`-signed withdrawal up to unencumbered `m.insurance` (`I_m`)
    at ANY time (even while `OI > 0` or `insFronted > 0`).
    Accounts (7): `0. dex (W)`, `1. mkt (W)`, `2. insAuth (S)`, `3. destTok (W)`,
      `4. mint`, `5. vaultPda (W)`, `6. tokProg`.
    Ix data (9 bytes): `[9, amount:u64]`. -/
def handleWithdrawInsurance (input : Ptr) : SolanaM Unit := do
  let (dex, mkt, insAuth, destTok, mint, vaultPda, tokProg, ix, progId) ← VaultTransferAccs.unpack input
  SolanaM.require (ix.len >= 9) Err.invalidInstructionData
  AccountView.requireSigner insAuth
  AccountView.requireWritable dex
  AccountView.requireWritable mkt
  AccountView.requireWritable destTok
  AccountView.requireWritable vaultPda
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic
  let dData := AccountView.dataPtr dex
  let mData := AccountView.dataPtr mkt
  requireKeyEq (AccountView.keyPtr dex) (Market.ptr_dex mData) PErr.dexMismatch
  SolanaM.require (!(← pubkeyIsZero (Market.ptr_insuranceAuth mData))) PErr.unauthorized
  requireKeyEq (AccountView.keyPtr insAuth) (Market.ptr_insuranceAuth mData) PErr.unauthorized
  checkDexVaultAndMint dData mint vaultPda tokProg
  requireKeyNe (AccountView.keyPtr destTok) (AccountView.keyPtr vaultPda) PErr.aliasedAccounts

  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) PErr.invalidParams
  let ins ← Market.get_insurance mData
  SolanaM.require (amount <= ins) PErr.insufficientFunds

  let _ ← Market.sub_insurance mData amount
  let _ ← Dex.sub_totalInsurance dData amount
  let _ ← Dex.sub_vaultBalance dData amount
  let dec  ← Dex.get_decimals dData
  let bump ← Dex.get_vaultBump dData
  tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amount dec
    TAG_DEX_VAULT (AccountView.keyPtr dex) bump

/-- Op 24 (`DepositBuffer`): Permissionless direct quote deposit into `m.buffer` (`B_m`).
    Accounts (7): `0. dex (W)`, `1. mkt (W)`, `2. depositor (S)`, `3. srcTok (W)`,
      `4. mint`, `5. vaultPda (W)`, `6. tokProg`.
    Ix data (9 bytes): `[24, amount:u64]`. -/
def handleDepositBuffer (input : Ptr) : SolanaM Unit := do
  let (dex, mkt, depositor, srcTok, mint, vaultPda, tokProg, ix, progId) ← VaultTransferAccs.unpack input
  SolanaM.require (ix.len >= 9) Err.invalidInstructionData
  AccountView.requireSigner depositor
  AccountView.requireWritable dex
  AccountView.requireWritable mkt
  AccountView.requireWritable srcTok
  AccountView.requireWritable vaultPda
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic
  let dData := AccountView.dataPtr dex
  let mData := AccountView.dataPtr mkt
  requireKeyEq (AccountView.keyPtr dex) (Market.ptr_dex mData) PErr.dexMismatch
  checkDexVaultAndMint dData mint vaultPda tokProg
  requireKeyNe (AccountView.keyPtr srcTok) (AccountView.keyPtr vaultPda) PErr.aliasedAccounts

  let st ← Market.get_status mData
  SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) PErr.invalidParams

  let dec ← Dex.get_decimals dData
  tokenTransferChecked tokProg srcTok mint vaultPda depositor amount dec
  let _ ← Market.add_buffer mData amount
  let _ ← Dex.add_totalBuffer dData amount
  let _ ← Dex.add_vaultBalance dData amount

/-- Op 25 (`WithdrawBuffer`): `bufferAuth`-signed withdrawal up to `m.buffer` (`B_m`).
    Allowed in `STATUS_ACTIVE`, `STATUS_WINDDOWN`, or `STATUS_RESOLVED` (never tombstoned).
    Does NOT trigger wind-down even if it empties `m.buffer` (only a bad-debt charge does).
    Accounts (7): `0. dex (W)`, `1. mkt (W)`, `2. bufAuth (S)`, `3. destTok (W)`,
      `4. mint`, `5. vaultPda (W)`, `6. tokProg`.
    Ix data (9 bytes): `[25, amount:u64]`. -/
def handleWithdrawBuffer (input : Ptr) : SolanaM Unit := do
  let (dex, mkt, bufAuth, destTok, mint, vaultPda, tokProg, ix, progId) ← VaultTransferAccs.unpack input
  SolanaM.require (ix.len >= 9) Err.invalidInstructionData
  AccountView.requireSigner bufAuth
  AccountView.requireWritable dex
  AccountView.requireWritable mkt
  AccountView.requireWritable destTok
  AccountView.requireWritable vaultPda
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic
  let dData := AccountView.dataPtr dex
  let mData := AccountView.dataPtr mkt
  requireKeyEq (AccountView.keyPtr dex) (Market.ptr_dex mData) PErr.dexMismatch
  SolanaM.require (!(← pubkeyIsZero (Market.ptr_bufferAuth mData))) PErr.unauthorized
  requireKeyEq (AccountView.keyPtr bufAuth) (Market.ptr_bufferAuth mData) PErr.unauthorized
  checkDexVaultAndMint dData mint vaultPda tokProg
  requireKeyNe (AccountView.keyPtr destTok) (AccountView.keyPtr vaultPda) PErr.aliasedAccounts

  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) PErr.invalidParams
  let buf ← Market.get_buffer mData
  SolanaM.require (amount <= buf) PErr.insufficientFunds

  let _ ← Market.sub_buffer mData amount
  let _ ← Dex.sub_totalBuffer dData amount
  let _ ← Dex.sub_vaultBalance dData amount
  let dec  ← Dex.get_decimals dData
  let bump ← Dex.get_vaultBump dData
  tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amount dec
    TAG_DEX_VAULT (AccountView.keyPtr dex) bump

/-- Claim market-specific accrued reward fees (`Market.rewardAccrued`, `F_m`) from `DexVault` → `destTok`.
    ONLY the market's immutable `Market.rewardRecipient` (e.g. a per-market `RewardModule` buy-and-burn PDA)
    may sign! User capital (`C`), insurance (`I`), realized pools (`R`), and EVERY
    other market's `F_{m'}` are 100% untouchable (`V -= claimAmt`, `F_tot -= claimAmt`, `F_m -= claimAmt`)! -/
def handleClaimReward (input : Ptr) : SolanaM Unit := do
  let (dex, mkt, rewAuth, mint, vaultPda, destTok, tokProg, ix, progId) ← RewardTransferAccs.unpack input
  SolanaM.require (ix.len >= 9) Err.invalidInstructionData
  AccountView.requireSigner rewAuth
  AccountView.requireWritable dex
  AccountView.requireWritable mkt
  AccountView.requireWritable vaultPda
  AccountView.requireWritable destTok
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic
  let dData := AccountView.dataPtr dex
  let mData := AccountView.dataPtr mkt
  requireKeyEq (AccountView.keyPtr dex) (Market.ptr_dex mData) PErr.dexMismatch
  checkDexVaultAndMint dData mint vaultPda tokProg
  requireKeyNe (AccountView.keyPtr destTok) (Dex.ptr_vaultPda dData) PErr.aliasedAccounts
  SolanaM.require (!(← pubkeyIsZero (Market.ptr_rewardRecipient mData))) PErr.unauthorized
  requireKeyEq (AccountView.keyPtr rewAuth) (Market.ptr_rewardRecipient mData) PErr.unauthorized

  let reqAmt ← loadU64 ix.ptr 1
  let avail  ← Market.get_rewardAccrued mData
  let claimAmt := if reqAmt == 0 then avail else reqAmt
  SolanaM.require (claimAmt > 0 && claimAmt <= avail) PErr.invalidParams

  let _ ← Market.sub_rewardAccrued mData claimAmt
  let _ ← Dex.sub_totalRewards dData claimAmt
  let _ ← Dex.sub_vaultBalance dData claimAmt
  let dec  ← Dex.get_decimals dData
  let bump ← Dex.get_vaultBump dData
  tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda claimAmt dec
    TAG_DEX_VAULT (AccountView.keyPtr dex) bump

end Percolator.Core.VaultOps
