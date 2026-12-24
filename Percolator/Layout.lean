/-
  Percolator.Layout
  Shared constants, pinned canonical SPL Token Program ID, error codes and operation numbers. The records of the
  accounts are in `Percolator/Records.lean` and beside each program.
-/
import LeanSVM.Verify.TypedStruct
import LeanSVM.Verify.TypedProgram

namespace Percolator

/-! ### Protocol Scales & Hard Bounds -/

def POS_SCALE        : UInt64 := 1_000_000          -- 10^6 (size & price fixed-point scale)
def ADL_ONE          : UInt64 := 1_000_000_000      -- 10^9 (derived side ADL index scale)
/-- Minimum live derived ADL index (0.1% remaining scale ⇒ `rawSide ≤ 1000 · oiSide` on every live side;
    matches `MAX_RAW = 1000 · MAX_OI`). Wipeouts deeper than this snap the dust OI to 0. -/
def ADL_MIN          : UInt64 := 1_000_000          -- 10^6 (99.9% ADL wipeout floor)
/-- Extra 4 decimal digits in `kLong`/`kShort` accumulators: cuts post-ADL reduced-side
    rounding bleed by 10,000× while preserving ~42 yr of max-cap funding room at $100k BTC
    (~4.2 yr at $1M `MAX_PRICE`). -/
def K_SCALE          : UInt64 := 10_000             -- 10^4 (extra precision digits in kLong/kShort)
def BPS_DEN          : UInt64 := 10_000             -- basis points denominator
def K_ZERO           : UInt64 := 0x4000000000000000 -- 2^62 unbiased zero for cumulative K_side
def MAX_PRICE        : UInt64 := 1_000_000_000_000      -- $1,000,000 at E6
def MAX_OI           : UInt64 := 10_000_000_000_000     -- 10,000,000 units at E6
def MAX_MKT_NOTIONAL : UInt64 := 100_000_000_000_000_000 -- $100B notional cap per market (`8 * 10^17 << 2^64`)
def MAX_RAW          : UInt64 := 10_000_000_000_000_000 -- 1000x MAX_OI post-ADL rawBasis cap
def MAX_STALENESS    : UInt64 := 1_512_000          -- longest maxStaleness a market may choose (~1 week at 400ms/slot)
def MAX_LEGS         : UInt64 := 8                  -- max cross-margin legs per Portfolio
def SLOTS_PER_8H          : UInt64 := 72_000        -- 8 hours at 400ms/slot (Percolator funding normalization window)
def FUND_DEN_K            : UInt64 := 7_200_000     -- `POS_SCALE * SLOTS_PER_8H / K_SCALE`: funding is counted in 1/10,000 of a price unit
def PREM_ZERO             : UInt64 := 0x4000000000000000 -- 2^62 biased zero for signed E6 perp premium (100 = 1 bps = 0.01%)
def MAX_FUND_8H_BPS       : UInt64 := 1_000         -- hard cap on maxFunding8hBps (±10% per 8h)
def MAX_PREM_WEIGHT_E6    : UInt64 := 250_000       -- max 25% EWMA weight per single trade (anti-manipulation)

/-! ### Account Type Magics (4-byte little-endian ASCII) -/

def MAGIC_DEX        : UInt32 := 0x58454450         -- "PDEX"
def MAGIC_MARKET     : UInt32 := 0x50544B4D         -- "MKTP"
def MAGIC_PORTFOLIO  : UInt32 := 0x4F4C4650         -- "PFLO"
def MAGIC_CLOSED     : UInt32 := 0x44454144         -- "DEAD" (permanent tombstone; blocks same-tx revival!)
def MAGIC_MRET       : UInt32 := 0x5445524D         -- "MRET" (CPI-Out external PropAMM return header)

/-! ### PDA Seed Tag (4-byte little-endian ASCII: "dvlt") -/

def TAG_DEX_VAULT    : UInt32 := 0x746C7664         -- "dvlt"

/-! ### Market Lifecycle Statuses -/

def STATUS_ACTIVE     : UInt8 := 0
def STATUS_WINDDOWN   : UInt8 := 1
def STATUS_RESOLVED   : UInt8 := 2
def STATUS_TOMBSTONED : UInt8 := 3

/-! ### Position Sides -/

def SIDE_FLAT  : UInt8 := 0
def SIDE_LONG  : UInt8 := 1
def SIDE_SHORT : UInt8 := 2

/-! ### Program Error Codes (custom >= 100) -/

namespace PErr
  def invalidMagic       : UInt64 := 100
  def invalidStatus      : UInt64 := 101
  def unauthorized       : UInt64 := 102
  def invalidParams      : UInt64 := 103
  def oracleClamp        : UInt64 := 104
  def oracleNotStale     : UInt64 := 105
  def oracleStale        : UInt64 := 106
  def insufficientMargin : UInt64 := 107
  def insufficientFunds  : UInt64 := 108
  def aliasedAccounts    : UInt64 := 109
  def marketMismatch     : UInt64 := 110
  def ownerMismatch      : UInt64 := 111
  def mintMismatch       : UInt64 := 112
  def vaultMismatch      : UInt64 := 113
  def oiLimitExceeded    : UInt64 := 114
  def positionHealthy    : UInt64 := 116
  def nonzeroOi          : UInt64 := 118
  def nonzeroState       : UInt64 := 119
  def invalidTokenProg   : UInt64 := 120
  def invalidSide        : UInt64 := 121
  def stalePortfolioLeg  : UInt64 := 122
  def invalidInstruction : UInt64 := 123
  def legNotFound        : UInt64 := 125
  def oracleSameSlot     : UInt64 := 126
  def dexMismatch        : UInt64 := 127
  def execPriceClamp       : UInt64 := 130
end PErr

/-! ### Instruction Opcodes (21 minimal unified instructions) -/

namespace IxOp
  def initDex             : UInt8 := 0
  def createMarket        : UInt8 := 2
  def updateOracle        : UInt8 := 4
  def initPortfolio       : UInt8 := 5
  def depositCollateral   : UInt8 := 6
  def withdrawCollateral  : UInt8 := 7
  def depositInsurance    : UInt8 := 8
  def withdrawInsurance   : UInt8 := 9
  def refreshLeg          : UInt8 := 10
  def trade               : UInt8 := 11
  def liquidate           : UInt8 := 12
  def clearDeadLeg        : UInt8 := 13
  def startWindDown       : UInt8 := 14
  def takeover            : UInt8 := 15
  def resolveMarket       : UInt8 := 16
  def claimResolved       : UInt8 := 17
  -- op 18 removed (was tombstoneMarket)
  def closeAccount        : UInt8 := 19
  def closeMarket         : UInt8 := 26
  def claimReward         : UInt8 := 21
  def setPortfolioMatcher : UInt8 := 22
  def tradeWithMatcher    : UInt8 := 23
  def depositBuffer       : UInt8 := 24
  def withdrawBuffer      : UInt8 := 25
end IxOp

end Percolator
