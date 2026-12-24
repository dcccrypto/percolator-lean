import LeanSVM.Verify.TypedRecordForm

/-!
# Percolator.Vault.Records

The vault's two records, at the bytes of `PvOff` and `PvRecOff` (proved in `Percolator.Vault.Proofs.Records`).
`market0` to `market7` are the eight markets the vault was created with (`PvOff.allowedMarkets`). Every byte of each
record has a name, except the vault's bytes 6 and 7 and the receipt's 4 to 7, which are `reserved`.
-/
set_option autoImplicit false

namespace Percolator.Vault.Rec

open LeanSVM

svm_struct Vault unmarked where
  | magic              : u32    @ 0
  | pdaBump            : u8     @ 4
  | allowedCount       : u8     @ 5
  | reserved           : u16    @ 6
  | percProg           : pubkey @ 8
  | dex                : pubkey @ 40
  | vaultPortfolio     : pubkey @ 72
  | vaultFeeTok        : pubkey @ 104
  | lockupSlots        : u64    @ 136
  | depositCap         : u64    @ 144
  | totalShares        : u64    @ 152
  | minDeposit         : u64    @ 160
  | allowedMatcherProg : pubkey @ 168
  | market0            : u64    @ 200
  | market1            : u64    @ 208
  | market2            : u64    @ 216
  | market3            : u64    @ 224
  | market4            : u64    @ 232
  | market5            : u64    @ 240
  | market6            : u64    @ 248
  | market7            : u64    @ 256
  | withdrawDelaySlots : u64    @ 264
  | totalDeposited     : u64    @ 272
  | totalTakeoverFees  : u64    @ 280
  | totalTakeoverCount : u64    @ 288
  | totalPendingShares : u64    @ 296
  | ammExitEpoch       : u64    @ 304
  | armedPendingShares : u64    @ 312

svm_struct Receipt unmarked where
  | magic                 : u32    @ 0
  | reserved              : u32    @ 4
  | vault                 : pubkey @ 8
  | owner                 : pubkey @ 40
  | shares                : u64    @ 72
  | lastDepositSlot       : u64    @ 80
  | pendingWithdrawShares : u64    @ 88
  | withdrawUnlockSlot    : u64    @ 96
  | startSlot             : u64    @ 104
  | withdrawRequestSlot   : u64    @ 112
  | exitCapPayout         : u64    @ 120
  | minShares             : u64    @ 128
  | cumShareSlots         : u64    @ 136
  | lastAccrualSlot       : u64    @ 144

end Percolator.Vault.Rec
