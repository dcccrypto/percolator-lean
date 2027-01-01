import Percolator.Layout
import LeanSVM.Token2022

/-!
# Percolator.Vault.Impl.Layout

Constants, error codes, account offsets and the small shared checks of `Percolator.PercolatorVault`,
split out so the declarative stages in `Percolator.Vault.Impl` can use them.
-/
namespace Percolator.PercolatorVault

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

def MAGIC_PVAULT         : UInt32 := 0x544C5650 -- "PVLT"
def MAGIC_PVREC          : UInt32 := 0x524C5650 -- "PVLR"
def TAG_PV_AUTH          : UInt32 := 0x746C7670 -- "pvlt"
def MIN_FIRST_PV_DEPOSIT : UInt64 := 1_000_000  -- 1.0 quote unit (anti-inflation floor)
def DEAD_PV_SHARES       : UInt64 := 1_000      -- 0.1% permanent Uniswap-V2 dead shares (Issue #13 fix!)
def MAX_PV_LOCKUP        : UInt64 := 216_000    -- ~24h at 400ms/slot
def MAX_PV_WITHDRAW_DELAY : UInt64 := 1_512_000 -- ~7d at 400ms/slot (queued-withdrawal cooldown cap)
def EVT_PV_REQ_WITHDRAW    : UInt64 := 65
def EVT_PV_CANCEL_WITHDRAW : UInt64 := 66
def EVT_PV_RELEASE_REQUEST : UInt64 := 69

namespace VErr
  def lockupActive      : UInt64 := 501
  def capExceeded       : UInt64 := 502
  def progMismatch      : UInt64 := 503
  def pflMismatch       : UInt64 := 504
  def feeTokBad         : UInt64 := 505
  def vaultMismatch     : UInt64 := 506
  def matcherNotAllowed : UInt64 := 507
  def marketNotAllowed  : UInt64 := 508
  def spotDiverged      : UInt64 := 509
  def imCapExceeded     : UInt64 := 510
  def minSharesNotMet        : UInt64 := 511
  def withdrawNotRequested   : UInt64 := 512
  def withdrawExceedsRequest : UInt64 := 513
  def withdrawTimerActive    : UInt64 := 514
  def withdrawAlreadyPending : UInt64 := 515
  def takeoverFeeShort       : UInt64 := 516
  def insufficientLiquidity  : UInt64 := 517
end VErr

/-! ### Exact Byte Offsets: `PercolatorVault` (320B, zero strategist/pause fields!), `VaultReceipt` (152B) -/

namespace PvOff
  def size               : UInt64 := 320
  def magic              : UInt64 := 0   -- u32 ("PVLT")
  def pdaBump            : UInt64 := 4   -- u8
  def allowedCount       : UInt64 := 5   -- u8 (1..8, IMMUTABLE pinned market allowlist count!)
  -- bytes 6..7: pad
  def percProg           : UInt64 := 8   -- Pubkey (32)
  def dex                : UInt64 := 40  -- Pubkey (32)
  def vaultPortfolio     : UInt64 := 72  -- Pubkey (32)
  def vaultFeeTok        : UInt64 := 104 -- Pubkey (32)
  def lockupSlots        : UInt64 := 136 -- u64
  def depositCap         : UInt64 := 144 -- u64 (0 = unlimited)
  def totalShares        : UInt64 := 152 -- u64
  def minDeposit         : UInt64 := 160 -- u64
  def allowedMatcherProg : UInt64 := 168 -- Pubkey (32B IMMUTABLE verified matcher program, blocks evil_matcher rug!)
  def allowedMarkets     : UInt64 := 200 -- 8 × u64 (IMMUTABLE market allowlist for both matcher & takeover!)
  def withdrawDelaySlots : UInt64 := 264 -- u64 (IMMUTABLE pre-set queued-withdrawal cooldown, 0 = instant withdraw)
  def totalDeposited     : UInt64 := 272 -- u64 (monotonic saturating cumulative quote deposited via `DepositVault`)
  def totalTakeoverFees  : UInt64 := 280 -- u64 (monotonic saturating cumulative keeper fees swept by takeovers)
  def totalTakeoverCount : UInt64 := 288 -- u64 (monotonic saturating cumulative liquidation takeover count)
  def totalPendingShares : UInt64 := 296 -- u64 (exact sum of all receipts' pendingWithdrawShares, Bug #5)
  def ammExitEpoch       : UInt64 := 304 -- u64 (count of AMM exit arms, bumped by each Op 7, #367)
  def armedPendingShares : UInt64 := 312 -- u64 (shares queued before the current arm, still unpaid)
end PvOff

namespace PvRecOff
  def size            : UInt64 := 152
  def magic           : UInt64 := 0  -- u32 ("PVLR")
  -- bytes 4..7: `vault.ammExitEpoch` when the queued request was made (the high half of word 0, `pvStampOf`)
  def vault           : UInt64 := 8  -- Pubkey (32)
  def owner           : UInt64 := 40 -- Pubkey (32)
  def shares          : UInt64 := 72 -- u64
  def lastDepositSlot : UInt64 := 80 -- u64
  def pendingWithdrawShares : UInt64 := 88  -- u64 (shares queued by `RequestWithdrawVault`, 0 = none)
  def withdrawUnlockSlot    : UInt64 := 96  -- u64 (`curSlot + withdrawDelaySlots`)
  def startSlot             : UInt64 := 104 -- u64 (LATEST start slot: every deposit & `CancelWithdrawVault`)
  def withdrawRequestSlot   : UInt64 := 112 -- u64 (slot exit was requested, 0 = none, freezes reward window)
  def exitCapPayout         : UInt64 := 120 -- u64 (realized equity snapshot `floor(req * totCap / totSh)`)
  def minShares             : UInt64 := 128 -- u64 (SMALLEST size held on this receipt)
  def cumShareSlots         : UInt64 := 136 -- u64 (saturating time-weighted ACTIVE share-slots counter)
  def lastAccrualSlot       : UInt64 := 144 -- u64 (slot of last `cumShareSlots` accrual)
end PvRecOff

/-- Verify `tokProg` is canonical classic SPL Token or Token-2022. -/
def checkSplTokenProg (tokProg : AccountView) : SolanaM Unit :=
  LeanSVM.Token2022.checkTokenOr2022ProgWithErr tokProg PErr.invalidTokenProg

/-- Verify a token account's `owner` field equals classic SPL Token or Token-2022. -/
def checkSplTokenOwnerPtr (ownerPtr : Ptr) : SolanaM Unit := do
  let isSpl ← LeanSVM.Token2022.keyIsSplToken ownerPtr
  let is2022 ← LeanSVM.Token2022.keyIsToken2022 ownerPtr
  SolanaM.require (isSpl || is2022) VErr.feeTokBad

def checkPvVault (vault : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) == PvOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr vault) PvOff.magic) == MAGIC_PVAULT) PErr.invalidMagic

/-- Saturating `UInt64` addition (monotonic counters never wrap). -/
@[inline] def satAdd64 (a b : UInt64) : UInt64 :=
  if a <= 0xFFFFFFFFFFFFFFFF - b then a + b else 0xFFFFFFFFFFFFFFFF

/-- Receipt word 0 as written by `RequestWithdrawVault`: the magic with the arm epoch above it. -/
@[inline] def pvStampWord (epoch : UInt64) : UInt64 := MAGIC_PVREC.toUInt64 ||| (epoch <<< 32)

/-- The arm epoch stamped on a receipt whose word 0 is `word`. -/
@[inline] def pvStampOf (word : UInt64) : UInt64 := word >>> 32

/-- `armedPendingShares` after `amount` queued shares leave a receipt stamped `stamp`: only requests
    made before the current arm (`stamp < epoch`) count. Saturates, so it never adds a failure path. -/
@[noinline] def pvArmedAfter (epoch stamp armed amount : UInt64) : UInt64 :=
  if stamp < epoch then (if amount <= armed then armed - amount else 0) else armed

/-- Saturating `UInt64` multiplication. -/
@[inline] def satMul64 (a b : UInt64) : UInt64 :=
  if a == 0 then 0 else if b <= 0xFFFFFFFFFFFFFFFF / a then a * b else 0xFFFFFFFFFFFFFFFF

end Percolator.PercolatorVault
