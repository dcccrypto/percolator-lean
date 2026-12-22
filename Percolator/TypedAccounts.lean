import Percolator.Layout
import LeanSVM.Verify.TypedAccounts

/-!
# Typed accounts for Percolator Core

Slots appear in wire order, starting at zero. Each declaration generates an inline
`unpack` returning account views, the instruction slice and the program ID pointer.
Its `unpack_sound` theorem recovers the corresponding `Bundle` from a successful parse.

The attributes encode the handler's unconditional per-slot checks. `readOnly` accepts
either writable flag. The handlers validate relationships between keys, instruction
data, account contents and any trailing accounts.

## Using a bundle

For each named slot, the bundle exposes its account pointer, data pointer and key.
For an owned slot it also supplies the chain account, its owner, its exact data
size and a valid data span. A magic or initialization check supplies the value
of the first four bytes.

`dup_of` accepts either a full account or a duplicate of the designated earlier
slot. The returned view points to the canonical account in both cases. To walk
accounts after a duplicate, advance from the serialized slot's cursor.

`Bundle.disj_data` proves disjointness for distinct nonduplicate slots within
their data bounds. `Bundle.commit_untouched` shows that a key outside the dirty
slots keeps its prior chain account when writes stay within the frame. For a
previously absent account it also requires that the key have no writable meta.
-/

namespace Percolator.TypedAccounts

open LeanSVM

/-- Op 0. The admin signs as payer. The handler checks the mint against the token
program, rejects a signing vault and validates the PDA when creating the vault. -/
svm_accounts InitDexAccs (dupErr := PErr.aliasedAccounts) where
  | dex      : writable, owned DexOff.size,
               uninit err Err.accountAlreadyInitialized
  | admin    : signer
  | mint     : readOnly
  | vaultPda : writable
  | tokProg  : readOnly
  | sysProg  : readOnly

/-- Op 2. The oracle authority key is recorded at market creation.
An optional creator account follows these four slots. -/
svm_accounts CreateMarketAccs (dupErr := PErr.aliasedAccounts) where
  | dex        : writable, owned DexOff.size,
                 magic MAGIC_DEX err PErr.invalidMagic
  | mkt        : writable, owned MktOff.size,
                 uninit err Err.accountAlreadyInitialized
  | mint       : readOnly
  | oracleAuth : readOnly

/-- Op 4. Updating the market price requires the oracle authority's signature. -/
svm_accounts UpdateOracleAccs (dupErr := PErr.aliasedAccounts) where
  | mkt        : writable, owned MktOff.size,
                 magic MAGIC_MARKET err PErr.invalidMagic
  | oracleAuth : signer

/-- Op 5. The owner signs to initialize a portfolio referencing the existing DEX. -/
svm_accounts InitPortfolioAccs (dupErr := PErr.aliasedAccounts) where
  | dex   : owned DexOff.size, magic MAGIC_DEX err PErr.invalidMagic
  | pfl   : writable, owned PflOff.size,
            uninit err Err.accountAlreadyInitialized
  | owner : signer

/-- Op 6. The SPL transfer uses the signer's source token account and the DEX vault.
The CPI enforces writability on its token accounts. -/
svm_accounts DepositCollateralAccs (dupErr := PErr.aliasedAccounts) where
  | dex      : writable, owned DexOff.size,
               magic MAGIC_DEX err PErr.invalidMagic
  | pfl      : writable, owned PflOff.size,
               magic MAGIC_PORTFOLIO err PErr.invalidMagic
  | owner    : signer
  | ownerTok : readOnly
  | mint     : readOnly
  | vaultPda : readOnly
  | tokProg  : readOnly

/-- Op 7. Trailing markets after the token program witness freshness of open legs.
The transfer CPI enforces writability on the destination and vault. -/
svm_accounts WithdrawCollateralPrefixAccs (dupErr := PErr.aliasedAccounts) where
  | dex      : writable, owned DexOff.size,
               magic MAGIC_DEX err PErr.invalidMagic
  | pfl      : writable, owned PflOff.size,
               magic MAGIC_PORTFOLIO err PErr.invalidMagic
  | owner    : signer
  | destTok  : readOnly
  | mint     : readOnly
  | vaultPda : readOnly
  | tokProg  : readOnly

/-- Op 8. Any depositor can fund the market's insurance balance. -/
svm_accounts DepositInsuranceAccs (dupErr := PErr.aliasedAccounts) where
  | dex       : writable, owned DexOff.size,
                magic MAGIC_DEX err PErr.invalidMagic
  | mkt       : writable, owned MktOff.size,
                magic MAGIC_MARKET err PErr.invalidMagic
  | depositor : signer
  | srcTok    : writable
  | mint      : readOnly
  | vaultPda  : writable
  | tokProg   : readOnly

/-- Op 9. The insurance authority signs for a withdrawal to `destTok`. -/
svm_accounts WithdrawInsuranceAccs (dupErr := PErr.aliasedAccounts) where
  | dex      : writable, owned DexOff.size,
               magic MAGIC_DEX err PErr.invalidMagic
  | mkt      : writable, owned MktOff.size,
               magic MAGIC_MARKET err PErr.invalidMagic
  | insAuth  : signer
  | destTok  : writable
  | mint     : readOnly
  | vaultPda : writable
  | tokProg  : readOnly

/-- Op 10. A permissionless refresh checks all three state accounts. -/
svm_accounts RefreshLegAccs (dupErr := PErr.aliasedAccounts) where
  | dex : writable, owned DexOff.size,
          magic MAGIC_DEX err PErr.invalidMagic
  | mkt : writable, owned MktOff.size,
          magic MAGIC_MARKET err PErr.invalidMagic
  | pfl : writable, owned PflOff.size,
          magic MAGIC_PORTFOLIO err PErr.invalidMagic

/-- Op 11. The short owner may reuse the long owner's signature via slot 3.
The handler walks trailing markets from the serialized end of slot 5. -/
svm_accounts TradePrefixAccs (dupErr := PErr.aliasedAccounts) where
  | dex    : writable, owned DexOff.size,
             magic MAGIC_DEX err PErr.invalidMagic
  | mkt    : writable, owned MktOff.size,
             magic MAGIC_MARKET err PErr.invalidMagic
  | pflL   : writable, owned PflOff.size,
             magic MAGIC_PORTFOLIO err PErr.invalidMagic
  | ownerL : signer
  | pflS   : writable, owned PflOff.size,
             magic MAGIC_PORTFOLIO err PErr.invalidMagic
  | ownerS : signer, dup_of 3

/-- Op 12. The mode 0 base ends at the token program. In mode 1 the takeover
portfolio and its owner occupy slots 7 and 8 before the freshness witnesses. -/
svm_accounts LiquidateBaseAccs (dupErr := PErr.aliasedAccounts) where
  | dex      : writable, owned DexOff.size,
               magic MAGIC_DEX err PErr.invalidMagic
  | mkt      : writable, owned MktOff.size,
               magic MAGIC_MARKET err PErr.invalidMagic
  | pfl      : writable, owned PflOff.size,
               magic MAGIC_PORTFOLIO err PErr.invalidMagic
  | liqTok   : readOnly
  | mint     : readOnly
  | vaultPda : readOnly
  | tokProg  : readOnly

/-- Op 13. On a shortfall the handler checks trailing markets after the portfolio. -/
svm_accounts ClearDeadLegPrefixAccs (dupErr := PErr.aliasedAccounts) where
  | dex : writable, owned DexOff.size,
          magic MAGIC_DEX err PErr.invalidMagic
  | mkt : writable, owned MktOff.size,
          magic MAGIC_MARKET err PErr.invalidMagic
  | pfl : writable, owned PflOff.size,
          magic MAGIC_PORTFOLIO err PErr.invalidMagic

/-- Op 14. A stale oracle permits permissionless wind-down of this market. -/
svm_accounts StartWindDownAccs (dupErr := PErr.aliasedAccounts) where
  | mkt : writable, owned MktOff.size,
          magic MAGIC_MARKET err PErr.invalidMagic

/-- Op 16. Resolution can sweep residual funds into the DEX totals. -/
svm_accounts ResolveMarketAccs (dupErr := PErr.aliasedAccounts) where
  | dex : writable, owned DexOff.size,
          magic MAGIC_DEX err PErr.invalidMagic
  | mkt : writable, owned MktOff.size,
          magic MAGIC_MARKET err PErr.invalidMagic

/-- Op 17. Settlement credits the portfolio from its resolved market. -/
svm_accounts ClaimResolvedAccs (dupErr := PErr.aliasedAccounts) where
  | dex : writable, owned DexOff.size,
          magic MAGIC_DEX err PErr.invalidMagic
  | mkt : writable, owned MktOff.size,
          magic MAGIC_MARKET err PErr.invalidMagic
  | pfl : writable, owned PflOff.size,
          magic MAGIC_PORTFOLIO err PErr.invalidMagic

/-- Op 19. The handler checks the closing account's owner and selects its size
by its market or portfolio magic. The authority can receive the lamports. -/
svm_accounts CloseAccountAccs (dupErr := PErr.aliasedAccounts) where
  | acc       : writable
  | authority : signer
  | dest      : writable, dup_of 1

/-- Op 21. The reward ABI places the mint and vault before the destination. -/
svm_accounts ClaimRewardAccs (dupErr := PErr.aliasedAccounts) where
  | dex      : writable, owned DexOff.size,
               magic MAGIC_DEX err PErr.invalidMagic
  | mkt      : writable, owned MktOff.size,
               magic MAGIC_MARKET err PErr.invalidMagic
  | rewAuth  : signer
  | mint     : readOnly
  | vaultPda : writable
  | destTok  : writable
  | tokProg  : readOnly

/-- Op 22. An optional third account binds the matcher context.
Passing just the portfolio and owner clears the binding. -/
svm_accounts SetPortfolioMatcherBaseAccs (dupErr := PErr.aliasedAccounts) where
  | pfl   : writable, owned PflOff.size,
            magic MAGIC_PORTFOLIO err PErr.invalidMagic
  | owner : signer

/-- Op 23. The matcher program owns the writable context. The handler checks
that relationship and reads the variable-length market list from slot 6. -/
svm_accounts TradeWithMatcherPrefixAccs (dupErr := PErr.aliasedAccounts) where
  | dex         : writable, owned DexOff.size,
                  magic MAGIC_DEX err PErr.invalidMagic
  | takerPfl    : writable, owned PflOff.size,
                  magic MAGIC_PORTFOLIO err PErr.invalidMagic
  | takerOwner  : signer
  | lpPfl       : writable, owned PflOff.size,
                  magic MAGIC_PORTFOLIO err PErr.invalidMagic
  | matcherProg : executable err PErr.invalidMatcher
  | matcherCtx  : writable

/-- Op 24. A depositor transfers quote tokens into the market's buffer. -/
svm_accounts DepositBufferAccs (dupErr := PErr.aliasedAccounts) where
  | dex       : writable, owned DexOff.size,
                magic MAGIC_DEX err PErr.invalidMagic
  | mkt       : writable, owned MktOff.size,
                magic MAGIC_MARKET err PErr.invalidMagic
  | depositor : signer
  | srcTok    : writable
  | mint      : readOnly
  | vaultPda  : writable
  | tokProg   : readOnly

/-- Op 25. The buffer authority signs for a withdrawal to `destTok`. -/
svm_accounts WithdrawBufferAccs (dupErr := PErr.aliasedAccounts) where
  | dex      : writable, owned DexOff.size,
               magic MAGIC_DEX err PErr.invalidMagic
  | mkt      : writable, owned MktOff.size,
               magic MAGIC_MARKET err PErr.invalidMagic
  | bufAuth  : signer
  | destTok  : writable
  | mint     : readOnly
  | vaultPda : writable
  | tokProg  : readOnly

/-! These lifecycle prefixes keep the original error precedence. The handlers
    perform checks that must follow an instruction-length check or occur in an
    order other than wire order. -/
namespace Lifecycle

svm_accounts InitDexAccs (dupErr := PErr.aliasedAccounts) where
  | dex      : readOnly
  | admin    : readOnly
  | mint     : readOnly
  | vaultPda : readOnly
  | tokProg  : readOnly
  | sysProg  : readOnly

svm_accounts CreateMarketAccs (dupErr := PErr.aliasedAccounts) where
  | dex        : readOnly
  | mkt        : readOnly
  | mint       : readOnly
  | oracleAuth : readOnly

svm_accounts UpdateOracleAccs (dupErr := PErr.aliasedAccounts) where
  | mkt        : readOnly
  | oracleAuth : readOnly

svm_accounts InitPortfolioAccs (dupErr := PErr.aliasedAccounts) where
  | dex   : readOnly
  | pfl   : readOnly
  | owner : signer

svm_accounts ResolveMarketAccs (dupErr := PErr.aliasedAccounts) where
  | dex : writable
  | mkt : writable

svm_accounts CloseAccountAccs (dupErr := PErr.aliasedAccounts) where
  | acc       : readOnly
  | authority : signer
  | dest      : readOnly, dup_of 1

svm_accounts SetPortfolioMatcherBaseAccs (dupErr := PErr.aliasedAccounts) where
  | pfl   : readOnly
  | owner : signer

end Lifecycle
end Percolator.TypedAccounts
