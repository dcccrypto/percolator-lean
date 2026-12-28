/-
  Companions.PoolOracle (v2)
    Permissionless on-chain DEX pool oracle (ROADM-001, no price keys).
    Reads Raydium AMM v4 / CPMM / CLMM, Orca Whirlpool, PumpSwap, and Meteora DAMM v2
    directly on chain, verifies owners / discriminators / vaults / frozen state / Token-2022
    extensions / PumpSwap global halt / mandatory per-pool fee configs, computes exact integer
    prices matching oracle-keeper/src/lean/price/pools.ts to the last digit, aggregates 1..3 pools
    with fault-tolerant dead-pool exclusion and sustained real-depth revival, takes a multi-slot
    median with trimmed confidence over spaced standalone-tx observations, applies the PushFeed
    rate limiter (max 10% / 150 slots), and computes 90%-LP-safe on-chain depth and OI cap
    (including verified whole contiguous ±25% tick-array walks in standalone UpdateDepth).

    Instructions (1-byte opcode):
      0 InitFeed    - create a PoolFeed with 1..3 immutable pools + verified SPL/Token-2022 mints
      1 Crank       - permissionless standalone-tx sample (per-pool aux), median, trimmed conf, cap
      2 ReadOne     - stateless single-pool read (shares exact readPoolCore; logs price, depth, fee, dead)
      3 UpdateDepth - standalone verified contiguous ±25% CLMM / Whirlpool tick-array depth walk
-/
import LeanSVM
import Percolator.Layout
import Companions.OldOracle

namespace Companions.PoolOracle

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

/-! ### Constants & Error Codes -/

def MAGIC_PLOR : UInt32 := 0x524f4c50 -- "PLOR"
def MAGIC_PLDA : UInt32 := 0x41444c50 -- "PLDA"
def PO_VERSION : UInt8  := 2

def DEX_RAY_AMM_V4  : UInt8 := 0
def DEX_RAY_CPMM    : UInt8 := 1
def DEX_RAY_CLMM    : UInt8 := 2
def DEX_ORCA_WHIRL  : UInt8 := 3
def DEX_PUMPSWAP    : UInt8 := 4
def DEX_METEORA_V2  : UInt8 := 5

def DISC_STATE         : UInt64 := 0x46dec3d7f5e3edf7
def DISC_POOL          : UInt64 := 0xbc6db111046d9af1
def DISC_WHIRL         : UInt64 := 0x096380e10cd1953f
def DISC_GLOBAL        : UInt64 := 0xd9b0fca0ca9c0895
def DISC_WHIRL_FIXED   : UInt64 := 0xbb42076ebebd6145
def DISC_WHIRL_DYNAMIC : UInt64 := 0x38dac7e18ef6d811
def DISC_RAY_STEPS     : UInt64 := 0x2a81f931cd559bc0

def POOLS_MAX            : UInt64 := 3
def RING_SIZE            : UInt64 := 7
def BUCKETS_MAX          : UInt64 := 12
def BUCKET_SECS          : UInt64 := 300
def REVIVE_SLOTS         : UInt64 := 300
def REVIVE_MIN_HITS      : UInt64 := 10
def REVIVE_MIN_DEPTH_USD : UInt64 := 10_000
def DEPTH_WALK_TTL       : UInt64 := 9_000
def LIM_BPS              : UInt64 := 1_000
def LIM_SLOTS            : UInt64 := 150
def LIM_DIV              : UInt64 := 1_500
def LIM_FIRST_MIN        : UInt64 := 10_000
def LIM_LEAST            : UInt64 := 10
def CAP_MAX_USD          : UInt64 := 20_000
def FULL_FEE_BP          : UInt64 := 25
def BAND_SQRT_NUM        : UInt64 := 11_180_339_887
def BAND_SQRT_DEN        : UInt64 := 10_000_000_000
def BAND_STEPS           : UInt64 := 2_232
def ZERO_TICK_B          : UInt64 := 0x80000000

def U64_OVF              : UInt64 := 0xFFFFFFFFFFFFFFFF

def EVT_INIT      : UInt64 := 210
def EVT_CRANK     : UInt64 := 211
def EVT_NO_PRICE  : UInt64 := 212
def EVT_READ_ONE  : UInt64 := 213
def EVT_DEPTH     : UInt64 := 214

namespace Dead
  def alive    : UInt64 := 0
  def closed   : UInt64 := 1
  def empty    : UInt64 := 2
  def frozen   : UInt64 := 3
  def noLiq    : UInt64 := 4
  def reviving : UInt64 := 5
  def badToken : UInt64 := 6
  def badPrice : UInt64 := 7
end Dead

namespace POErr
  def badFeed        : UInt64 := 1400
  def alreadyInit    : UInt64 := 1401
  def badParams      : UInt64 := 1402
  def notStandalone  : UInt64 := 1403
  def tooSoon        : UInt64 := 1404
  def badPool        : UInt64 := 1405
  def badMint        : UInt64 := 1406
  def badVault       : UInt64 := 1407
  def badGlobal      : UInt64 := 1408
  def badSolPool     : UInt64 := 1409
  def badTickArray   : UInt64 := 1410
  def priceOverflow  : UInt64 := 1411
  def badFeeCfg      : UInt64 := 1412
end POErr

/-! ### Exact Byte Offsets: `PoolFeed` (1024 B) -/

namespace FeedOff
  def size            : UInt64 := 1024
  def magic           : UInt64 := 0
  def version         : UInt64 := 4
  def numPools        : UInt64 := 5
  def unitExpNeg      : UInt64 := 6
  def flags           : UInt64 := 7
  def rawPrice        : UInt64 := 8
  def conf            : UInt64 := 16
  def publishSlot     : UInt64 := 24
  def magic2          : UInt64 := 32
  def maxSpreadBps    : UInt64 := 36
  def minSampleGap    : UInt64 := 38
  def minSpanSlots    : UInt64 := 40
  def maxWindowSlots  : UInt64 := 42
  def minSamples      : UInt64 := 44
  def ringHead        : UInt64 := 45
  def ringCount       : UInt64 := 46
  def liveMask        : UInt64 := 47
  def lastSampleSlot  : UInt64 := 48
  def lastDepthSlot   : UInt64 := 56
  def solPool         : UInt64 := 64
  def solVaultA       : UInt64 := 96
  def solVaultB       : UInt64 := 128
  def solDex          : UInt64 := 160
  def solFirst        : UInt64 := 161
  def solDecA         : UInt64 := 162
  def solDecB         : UInt64 := 163
  def pools           : UInt64 := 168
  def limPrice        : UInt64 := 512
  def limSlot         : UInt64 := 520
  def capUsd          : UInt64 := 528
  def aggTime         : UInt64 := 536
  def countedDepthUsd : UInt64 := 544
  def minHourDepthUsd : UInt64 := 552
  def ring            : UInt64 := 560
  def depthBuckets    : UInt64 := 704
  def depthBucketIdx  : UInt64 := 800
  def depthRampTs     : UInt64 := 808
  def sampleCount     : UInt64 := 816
  def lastPoolPx      : UInt64 := 824
  def lastSolPxE12    : UInt64 := 848
  def lastPoolDepth   : UInt64 := 856
  def poolFeeBp       : UInt64 := 880
  -- v2 extensions in trailing reserved bytes (904..976 <= 1024)
  def walkedDepth     : UInt64 := 904 -- 3 × u64
  def walkedSlot      : UInt64 := 928 -- 3 × u64
  def reviveHits      : UInt64 := 952 -- 3 × u64
end FeedOff

namespace PoolOff
  def size          : UInt64 := 112
  def pool          : UInt64 := 0
  def baseMint      : UInt64 := 32
  def quoteMint     : UInt64 := 64
  def dex           : UInt64 := 96
  def baseDec       : UInt64 := 97
  def quoteDec      : UInt64 := 98
  def quoteIsSol    : UInt64 := 99
  def feeBp         : UInt64 := 100
  def deadSinceSlot : UInt64 := 104
end PoolOff

namespace RingOff
  def size  : UInt64 := 16
  def price : UInt64 := 0
  def slot  : UInt64 := 8
end RingOff

theorem layout_valid :
    FeedOff.pools + POOLS_MAX * PoolOff.size ≤ FeedOff.limPrice ∧
    FeedOff.limPrice = 512 ∧ FeedOff.limSlot = 520 ∧ FeedOff.capUsd = 528 ∧ FeedOff.aggTime = 536 ∧
    FeedOff.ring + RING_SIZE * RingOff.size ≤ FeedOff.depthBuckets ∧
    FeedOff.depthBuckets + BUCKETS_MAX * 8 = FeedOff.depthBucketIdx ∧
    FeedOff.poolFeeBp + 24 = FeedOff.walkedDepth ∧
    FeedOff.walkedDepth + 24 = FeedOff.walkedSlot ∧
    FeedOff.walkedSlot + 24 = FeedOff.reviveHits ∧
    FeedOff.reviveHits + 24 ≤ FeedOff.size ∧
    PoolOff.deadSinceSlot + 8 = PoolOff.size := by decide

/-! ### Pure Functions (Verified in Companions.PoolOracleVerify) -/

def spreadOkU (a b maxSpreadBps : UInt64) : Bool :=
  let lo := if a <= b then a else b
  let hi := if a <= b then b else a
  (hi - lo) * 20_000 <= maxSpreadBps * (lo + hi)

def median3U (a b c : UInt64) : UInt64 :=
  if a <= b then
    if b <= c then b else if a <= c then c else a
  else
    if a <= c then a else if b <= c then c else b

def limitU (lim raw dt : UInt64) : UInt64 :=
  if lim == 0 then (if raw >= LIM_FIRST_MIN then raw else 0)
  else
    let d := if dt < LIM_SLOTS then dt else LIM_SLOTS
    let room := lim * d / LIM_DIV
    if raw >= lim then (if raw - lim > room then lim + room else raw)
    else (if lim - raw > room then lim - room else raw)

def limRaw (raw : UInt64) : UInt64 := if raw < LIM_LEAST then LIM_LEAST else raw

def limitSlotU (lim raw next limSlot nowSlot : UInt64) : UInt64 :=
  if next == lim && raw != lim then limSlot else nowSlot

/-- v2 counted depth: 2-pool counts `2 * min(d0, d1)` instead of `d0 + d1`. -/
def countedDepthU (numCfg d0 d1 d2 : UInt64) : UInt64 :=
  if numCfg == 1 then d0
  else if numCfg == 2 then
    let mn := if d0 <= d1 then d0 else d1
    mn + mn
  else if numCfg == 3 then
    let m12 := if d1 >= d2 then d1 else d2
    let mx  := if d0 >= m12 then d0 else m12
    d0 + d1 + d2 - mx
  else 0

def kNeedU (minSamp : UInt64) : UInt64 := (minSamp + 1) / 2

/-- v2 90%-LP-safe OI cap (whole USD): `min(20_000, kNeed * min(feeBp, 25) * depthUsd / 250_000)`. -/
def capOfUsdU (depthUsd feeBp kNeed : UInt64) : UInt64 :=
  let eff := if feeBp <= FULL_FEE_BP then feeBp else FULL_FEE_BP
  let raw := (kNeed * eff * depthUsd) / (FULL_FEE_BP * BPS_DEN)
  if raw <= CAP_MAX_USD then raw else CAP_MAX_USD

/-- Floor a biased `i32` tick (`t + 2^31`) down to a multiple of `span` (> 0). -/
@[inline] def floorTickB (tB span : UInt64) : UInt64 :=
  if tB >= ZERO_TICK_B then
    let u := tB - ZERO_TICK_B
    ZERO_TICK_B + (u / span) * span
  else
    let neg := ZERO_TICK_B - tB
    let ceilNeg := ((neg + span - 1) / span) * span
    ZERO_TICK_B - ceilNeg

def MINT_BAD_MASK  : UInt64 := 0x17015612 -- bits {1,4,9,10,12,14,16,24,25,26,28}
def VAULT_BAD_MASK : UInt64 := 0x0802a024 -- bits {2,5,13,15,17,27}

theorem loop_dec (i count : UInt64) (h : ¬ (i >= count)) : (count - (i + 1)).toNat < (count - i).toNat := by
  have hlt : i.toNat < count.toNat := Nat.lt_of_not_ge (fun hge => h (UInt64.le_iff_toNat_le.mpr hge))
  have hc : count.toNat < 18446744073709551616 := count.toNat_lt
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]
  omega

theorem dec_step (steps : UInt64) (h : ¬ (steps == 0) = true) : (steps - 1).toNat < steps.toNat := by
  have hne : steps.toNat ≠ 0 := fun hz => by
    have : steps = 0 := UInt64.toNat_inj.mp (by rw [hz]; rfl)
    simp [this] at h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega

/-! ### Memory & Key Helpers (all <= 5 args) -/

@[inline] def copyPubkey (dst src : Ptr) : SolanaM Unit := do
  storeU64 dst 0  (← loadU64 src 0)
  storeU64 dst 8  (← loadU64 src 8)
  storeU64 dst 16 (← loadU64 src 16)
  storeU64 dst 24 (← loadU64 src 24)

def copyWordsLoop (dst src : Ptr) (n i : UInt64) : SolanaM Unit := do
  if h : i >= n then return ()
  else
    let off := (i &&& 15) * 8
    storeU64 dst off (← loadU64 src off)
    copyWordsLoop dst src n (i + 1)
termination_by (n - i).toNat
decreasing_by exact loop_dec i n h

@[inline] def keyEq4 (p : Ptr) (w0 w1 w2 w3 : UInt64) : SolanaM Bool := do
  let a ← loadU64 p 0; let b ← loadU64 p 8; let c ← loadU64 p 16; let d ← loadU64 p 24
  return ((a ^^^ w0) ||| (b ^^^ w1) ||| (c ^^^ w2) ||| (d ^^^ w3)) == 0

@[noinline] def isDexProgram (p : Ptr) (dex : UInt8) : SolanaM Bool := do
  if dex == DEX_RAY_AMM_V4 then
    keyEq4 p 0x3fc30236c449d94b 0x4c52a316ed907720 0xa9a221f15c97b9a1 0xcd8ab6f87decff0c
  else if dex == DEX_RAY_CPMM then
    keyEq4 p 0x5259294f8b5a2aa9 0x955bfd93aa502584 0x930c92eba8e6acb5 0x73ec200c69432e94
  else if dex == DEX_RAY_CLMM then
    keyEq4 p 0xb55dcf049ecad5a5 0xb12ce32fba14b790 0x22b792c1c13f1359 0x1e40b09cd307fd57
  else if dex == DEX_ORCA_WHIRL then
    keyEq4 p 0x5390908e5f68030e 0x6aa7f5661c1258e4 0xf8821ca16a70c7ed 0xa979782b8f2a95aa
  else if dex == DEX_PUMPSWAP then
    keyEq4 p 0x76c65e82fcde140c 0x654065bb18082594 0xb471d556318d29f4 0x63a8e9180c09f8d4
  else if dex == DEX_METEORA_V2 then
    keyEq4 p 0x9c157a6535212d09 0x8edb706ab6d4872b 0x20af6af79f385297 0xed5af9383a06ed6c
  else
    return false

@[noinline] def isSplToken (p : Ptr) : SolanaM Bool :=
  keyEq4 p 0x93a165d7e1f6dd06 0xac79ebce46e1cbd9 0x91375b5fed85b41c 0xa900ff7e85f58c3a

@[noinline] def isToken2022 (p : Ptr) : SolanaM Bool :=
  keyEq4 p 0xde8f75eee1f6dd06 0xdacd6ce4bc5d4218 0x270db9834dfc1ab6 0xfc8ba1d828f9bdfe

@[noinline] def isComputeBudget (p : Ptr) : SolanaM Bool :=
  keyEq4 p 0x321721e56f460603 0xe79bc372baadecff 0x6b12f7c5bbe58cbc 0x000000403a9b432c

@[noinline] def isSysvarIx (p : Ptr) : SolanaM Bool :=
  keyEq4 p 0x66d17b1817d5a706 0xc0c2fd5504d4da35 0xa57556218fc624c1 0x000000085fcbbadb

@[noinline] def isPumpGlobal (p : Ptr) : SolanaM Bool :=
  keyEq4 p 0xaa551ffe44a60b89 0xd314ecd2d21cf119 0xf7eeea4b0a6e3b23 0xd670e1218e85692b

/-! ### Token-2022 TLV Extension Scanner (Mint & Vault) -/

/-- Walk a Token-2022 TLV slice starting at `cursor` (`remaining` bytes left).
    Returns `1` if safe, `0` on any disallowed extension (`isMint != 0` checks mint; `0` checks vault)
    or malformed/truncated TLV. -/
def scanTlvSafe (d : Ptr) (remaining cursor isMint : UInt64) : SolanaM UInt64 := do
  if remaining == 0 then return 1
  if remaining == 1 then
    if (← loadU8 d cursor) == 0 then return 1 else return 0
  let ty := (← loadU16 d cursor).toUInt64
  if ty == 0 then return 1
  if ty >= 29 then return 0
  let mask : UInt64 := if isMint != 0 then MINT_BAD_MASK else VAULT_BAD_MASK
  if ((mask >>> ty) &&& 1) != 0 then return 0
  if hHdr : 4 ≤ remaining then
    let sz := (← loadU16 d (cursor + 2)).toUInt64
    if hSz : sz ≤ remaining - 4 then
      scanTlvSafe d (remaining - 4 - sz) (cursor + 4 + sz) isMint
    else return 0
  else return 0
termination_by remaining.toNat
decreasing_by
  rw [UInt64.toNat_sub_of_le _ _ hSz, UInt64.toNat_sub_of_le _ _ hHdr]
  have hFour : (4 : UInt64).toNat = 4 := rfl
  have hRem := UInt64.le_iff_toNat_le.mp hHdr
  omega

/-- Validate a Token / Token-2022 mint at `InitFeed`: initialized, no fee/hook/pausable/scaled/delegate extensions.
    Returns the verified mint decimals byte as `UInt64`. -/
@[noinline] def checkSafeMint (acc : AccountView) : SolanaM UInt64 := do
  AccountView.requireNonDup acc
  let ow := AccountView.ownerPtr acc
  let isSpl ← isSplToken ow
  let is22 ← isToken2022 ow
  SolanaM.require (isSpl || is22) POErr.badMint
  let len ← AccountView.dataLen acc
  let d := AccountView.dataPtr acc
  SolanaM.require (len >= 82) POErr.badMint
  if len == 82 then
    pure ()
  else
    SolanaM.require is22 POErr.badMint
    SolanaM.require (len >= 166 && len != 355) POErr.badMint
    SolanaM.require ((← loadU8 d 165) == 1) POErr.badMint
    let ok ← scanTlvSafe d (len - 166) 166 1
    SolanaM.require (ok == 1) POErr.badMint
  SolanaM.require ((← loadU8 d 45) == 1) POErr.badMint
  return (← loadU8 d 44).toUInt64

/-! ### Exact 384-Bit (6 × UInt64) Stack Arithmetic (`u384`, 48 bytes; non-reverting variants) -/

@[inline] def mul64Wide (a b : UInt64) : UInt64 × UInt64 :=
  let m32 : UInt64 := 0xFFFFFFFF
  let a0 := a &&& m32; let a1 := a >>> 32
  let b0 := b &&& m32; let b1 := b >>> 32
  let p0 := a0 * b0; let p1 := a0 * b1; let p2 := a1 * b0; let p3 := a1 * b1
  let mid := (p0 >>> 32) + (p1 &&& m32) + (p2 &&& m32)
  let lo := (p0 &&& m32) ||| (mid <<< 32)
  let hi := p3 + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32)
  (hi, lo)

@[inline] def u384SetU64 (p : Ptr) (v : UInt64) : SolanaM Unit := do
  storeU64 p 0 v; storeU64 p 8 0; storeU64 p 16 0; storeU64 p 24 0; storeU64 p 32 0; storeU64 p 40 0

@[inline] def u384SetU128 (p : Ptr) (lo hi : UInt64) : SolanaM Unit := do
  storeU64 p 0 lo; storeU64 p 8 hi; storeU64 p 16 0; storeU64 p 24 0; storeU64 p 32 0; storeU64 p 40 0

@[inline] def u384SetPow128 (p : Ptr) : SolanaM Unit := do
  storeU64 p 0 0; storeU64 p 8 0; storeU64 p 16 1; storeU64 p 24 0; storeU64 p 32 0; storeU64 p 40 0

@[noinline] def u384SquareU128 (p : Ptr) (lo hi : UInt64) : SolanaM Unit := do
  let (c0, w0) := mul64Wide lo lo
  let (mh, ml) := mul64Wide lo hi
  let s1 := ml + ml
  let k1 : UInt64 := if s1 < ml then 1 else 0
  let w1 := s1 + c0
  let k2 : UInt64 := if w1 < s1 then 1 else 0
  let (hh, hl) := mul64Wide hi hi
  let mh2 := mh + mh
  let k3 : UInt64 := if mh2 < mh then 1 else 0
  let c1 := mh2 + k1 + k2
  let k4 : UInt64 := if c1 < mh2 then 1 else 0
  let w2 := hl + c1
  let k5 : UInt64 := if w2 < hl then 1 else 0
  let w3 := hh + k3 + k4 + k5
  storeU64 p 0 w0; storeU64 p 8 w1; storeU64 p 16 w2; storeU64 p 24 w3; storeU64 p 32 0; storeU64 p 40 0

@[noinline] def u384MulU64Opt (p : Ptr) (m : UInt64) : SolanaM Bool := do
  let w0 ← loadU64 p 0;  let (h0, l0) := mul64Wide w0 m; storeU64 p 0 l0
  let w1 ← loadU64 p 8;  let (h1, l1) := mul64Wide w1 m; let s1 := l1 + h0; storeU64 p 8 s1;  let c1 := h1 + (if s1 < l1 then 1 else 0)
  let w2 ← loadU64 p 16; let (h2, l2) := mul64Wide w2 m; let s2 := l2 + c1; storeU64 p 16 s2; let c2 := h2 + (if s2 < l2 then 1 else 0)
  let w3 ← loadU64 p 24; let (h3, l3) := mul64Wide w3 m; let s3 := l3 + c2; storeU64 p 24 s3; let c3 := h3 + (if s3 < l3 then 1 else 0)
  let w4 ← loadU64 p 32; let (h4, l4) := mul64Wide w4 m; let s4 := l4 + c3; storeU64 p 32 s4; let c4 := h4 + (if s4 < l4 then 1 else 0)
  let w5 ← loadU64 p 40; let (h5, l5) := mul64Wide w5 m; let s5 := l5 + c4; storeU64 p 40 s5; let c5 := h5 + (if s5 < l5 then 1 else 0)
  return (c5 == 0)

@[noinline] def u384MulPow10Opt (p : Ptr) (e : UInt64) : SolanaM Bool := do
  if e == 0 then return true
  else if e <= 18 then
    u384MulU64Opt p (OldOracle.pow10Loop 1 e)
  else
    if e > 36 then return false
    if !(← u384MulU64Opt p 1_000_000_000_000_000_000) then return false
    u384MulU64Opt p (OldOracle.pow10Loop 1 (e - 18))

@[noinline] def u384Ge (a b : Ptr) : SolanaM Bool := do
  let a5 ← loadU64 a 40; let b5 ← loadU64 b 40; if a5 != b5 then return a5 > b5
  let a4 ← loadU64 a 32; let b4 ← loadU64 b 32; if a4 != b4 then return a4 > b4
  let a3 ← loadU64 a 24; let b3 ← loadU64 b 24; if a3 != b3 then return a3 > b3
  let a2 ← loadU64 a 16; let b2 ← loadU64 b 16; if a2 != b2 then return a2 > b2
  let a1 ← loadU64 a 8;  let b1 ← loadU64 b 8;  if a1 != b1 then return a1 > b1
  let a0 ← loadU64 a 0;  let b0 ← loadU64 b 0;  return a0 >= b0

@[noinline] def u384Sub (a b : Ptr) : SolanaM Unit := do
  let a0 ← loadU64 a 0;  let b0 ← loadU64 b 0;  storeU64 a 0  (a0 - b0); let br0 : UInt64 := if a0 < b0 then 1 else 0
  let a1 ← loadU64 a 8;  let b1 ← loadU64 b 8;  let t1 := b1 + br0; let br1 : UInt64 := if t1 < b1 || a1 < t1 then 1 else 0; storeU64 a 8  (a1 - t1)
  let a2 ← loadU64 a 16; let b2 ← loadU64 b 16; let t2 := b2 + br1; let br2 : UInt64 := if t2 < b2 || a2 < t2 then 1 else 0; storeU64 a 16 (a2 - t2)
  let a3 ← loadU64 a 24; let b3 ← loadU64 b 24; let t3 := b3 + br2; let br3 : UInt64 := if t3 < b3 || a3 < t3 then 1 else 0; storeU64 a 24 (a3 - t3)
  let a4 ← loadU64 a 32; let b4 ← loadU64 b 32; let t4 := b4 + br3; let br4 : UInt64 := if t4 < b4 || a4 < t4 then 1 else 0; storeU64 a 32 (a4 - t4)
  let a5 ← loadU64 a 40; let b5 ← loadU64 b 40; let t5 := b5 + br4; storeU64 a 40 (a5 - t5)

@[noinline] def u384Shl1 (a : Ptr) : SolanaM UInt64 := do
  let w0 ← loadU64 a 0;  let w1 ← loadU64 a 8;  let w2 ← loadU64 a 16
  let w3 ← loadU64 a 24; let w4 ← loadU64 a 32; let w5 ← loadU64 a 40
  storeU64 a 0  (w0 <<< 1)
  storeU64 a 8  ((w1 <<< 1) ||| (w0 >>> 63))
  storeU64 a 16 ((w2 <<< 1) ||| (w1 >>> 63))
  storeU64 a 24 ((w3 <<< 1) ||| (w2 >>> 63))
  storeU64 a 32 ((w4 <<< 1) ||| (w3 >>> 63))
  storeU64 a 40 ((w5 <<< 1) ||| (w4 >>> 63))
  return w5 >>> 63

@[noinline] def u384Shr1 (a : Ptr) : SolanaM Unit := do
  let w0 ← loadU64 a 0;  let w1 ← loadU64 a 8;  let w2 ← loadU64 a 16
  let w3 ← loadU64 a 24; let w4 ← loadU64 a 32; let w5 ← loadU64 a 40
  storeU64 a 0  ((w0 >>> 1) ||| (w1 <<< 63))
  storeU64 a 8  ((w1 >>> 1) ||| (w2 <<< 63))
  storeU64 a 16 ((w2 >>> 1) ||| (w3 <<< 63))
  storeU64 a 24 ((w3 >>> 1) ||| (w4 <<< 63))
  storeU64 a 32 ((w4 >>> 1) ||| (w5 <<< 63))
  storeU64 a 40 (w5 >>> 1)

@[inline] def bitLen64 (x : UInt64) : UInt64 :=
  if x == 0 then 0
  else
    let (n, v) := if x >= 0x100000000 then ((32 : UInt64), x >>> 32) else (0, x)
    let (n, v) := if v >= 0x10000 then (n + 16, v >>> 16) else (n, v)
    let (n, v) := if v >= 0x100 then (n + 8, v >>> 8) else (n, v)
    let (n, v) := if v >= 0x10 then (n + 4, v >>> 4) else (n, v)
    let (n, v) := if v >= 4 then (n + 2, v >>> 2) else (n, v)
    if v >= 2 then n + 2 else n + 1

@[noinline] def u384BitLen (a : Ptr) : SolanaM UInt64 := do
  let w5 ← loadU64 a 40; if w5 != 0 then return 320 + bitLen64 w5
  let w4 ← loadU64 a 32; if w4 != 0 then return 256 + bitLen64 w4
  let w3 ← loadU64 a 24; if w3 != 0 then return 192 + bitLen64 w3
  let w2 ← loadU64 a 16; if w2 != 0 then return 128 + bitLen64 w2
  let w1 ← loadU64 a 8;  if w1 != 0 then return 64  + bitLen64 w1
  let w0 ← loadU64 a 0;  return bitLen64 w0

@[inline] def u384Copy (dst src : Ptr) : SolanaM Unit := do
  storeU64 dst 0  (← loadU64 src 0)
  storeU64 dst 8  (← loadU64 src 8)
  storeU64 dst 16 (← loadU64 src 16)
  storeU64 dst 24 (← loadU64 src 24)
  storeU64 dst 32 (← loadU64 src 32)
  storeU64 dst 40 (← loadU64 src 40)

def shlLoopOpt (p : Ptr) (steps : UInt64) : SolanaM Bool := do
  if h : steps == 0 then return true
  else
    let c ← u384Shl1 p
    if c != 0 then return false
    shlLoopOpt p (steps - 1)
termination_by steps.toNat
decreasing_by exact dec_step steps h

def divStepLoop (num dSh : Ptr) (steps q : UInt64) : SolanaM UInt64 := do
  if h : steps == 0 then return q
  else
    let q1 := q <<< 1
    let ge ← u384Ge num dSh
    let q2 := if ge then q1 ||| 1 else q1
    if ge then u384Sub num dSh
    u384Shr1 dSh
    divStepLoop num dSh (steps - 1) q2
termination_by steps.toNat
decreasing_by exact dec_step steps h

@[noinline] def u384DivQuoOpt (num den dSh : Ptr) (bn bd : UInt64) : SolanaM UInt64 := do
  if bn < bd then return 0
  let shift := bn - bd
  if shift >= 64 then return U64_OVF
  if bd + shift > 384 then return U64_OVF
  u384Copy dSh den
  if !(← shlLoopOpt dSh shift) then return U64_OVF
  divStepLoop num dSh (shift + 1) 0

@[noinline] def u384DivRoundOpt (num den : Ptr) : SolanaM UInt64 := do
  let dSh ← stackAlloc 48
  let bd ← u384BitLen den
  if bd == 0 then return U64_OVF
  let bn ← u384BitLen num
  if bn == 0 then return 0
  let q ← u384DivQuoOpt num den dSh bn bd
  if q == U64_OVF then return U64_OVF
  let carry ← u384Shl1 num
  if carry != 0 then
    if q == U64_OVF then return U64_OVF
    return q + 1
  let ge ← u384Ge num den
  if ge then
    if q == U64_OVF then return U64_OVF
    return q + 1
  return q

/-! ### Exact Single-Pool Reader (All 6 DEX Kinds; Fault-Tolerant on Pinned Account State) -/

namespace RScr
  def poolKey    : UInt64 := 0   -- Pubkey (32)
  def baseMint   : UInt64 := 32  -- Pubkey (32)
  def quoteMint  : UInt64 := 64  -- Pubkey (32)
  def dex        : UInt64 := 96  -- u8
  def baseDec    : UInt64 := 97  -- u8
  def quoteDec   : UInt64 := 98  -- u8
  def quoteIsSol : UInt64 := 99  -- u8
  def unitExpNeg : UInt64 := 100 -- u8
  def solPxE12   : UInt64 := 104 -- u64
  -- Parsed pool view scratch (112..216)
  def outPrice   : UInt64 := 112 -- u64
  def outDepth   : UInt64 := 120 -- u64
  def outFeeBp   : UInt64 := 128 -- u64
  def outDead    : UInt64 := 136 -- u64
  def mintAOff   : UInt64 := 144 -- u64
  def mintBOff   : UInt64 := 152 -- u64
  def vaOff      : UInt64 := 160 -- u64
  def vbOff      : UInt64 := 168 -- u64
  def takeA      : UInt64 := 176 -- u64
  def takeB      : UInt64 := 184 -- u64
  def decA       : UInt64 := 192 -- u64
  def decB       : UInt64 := 200 -- u64
  def metaFlags  : UInt64 := 208 -- bit0=hasDec, bit1=off, bit2=isCurve, bit3=invalidLayout
  def size       : UInt64 := 216
end RScr

/-- Read a vault account: hard-reverts on pubkey mismatch (caller forgery),
    writes vault amount to `outAmt` and returns `Dead.*` code (`0` = alive). -/
@[noinline] def readVaultSoft (v : AccountView) (expKey expMint outAmt : Ptr) : SolanaM UInt64 := do
  storeU64 outAmt 0 0
  AccountView.requireNonDup v POErr.badVault
  SolanaM.require (← pubkeyEq (AccountView.keyPtr v) expKey) POErr.badVault
  let ow := AccountView.ownerPtr v
  let isSpl ← isSplToken ow
  let is22 ← isToken2022 ow
  if !(isSpl || is22) then return Dead.closed
  let len ← AccountView.dataLen v
  if len < 165 then return Dead.closed
  let d := AccountView.dataPtr v
  if !(← pubkeyEq d expMint) then return Dead.closed
  if is22 && len > 165 then
    if len < 166 then return Dead.badToken
    if (← loadU8 d 165) != 2 then return Dead.badToken
    let tlvOk ← scanTlvSafe d (len - 166) 166 0
    if tlvOk == 0 then return Dead.badToken
  if (← loadU8 d 108) == 2 then return Dead.frozen
  storeU64 outAmt 0 (← loadU64 d 64)
  return Dead.alive

@[noinline] def finishPriceOpt (num den : Ptr) (decNum decDen : UInt64) (cfg : Ptr) : SolanaM UInt64 := do
  let unitExpNeg := (← loadU8 cfg RScr.unitExpNeg).toUInt64
  let usesSol := (← loadU8 cfg RScr.quoteIsSol) != 0
  let posExp := decNum + unitExpNeg
  let negExp := decDen + (if usesSol then 12 else 0)
  if usesSol then
    let solPx ← loadU64 cfg RScr.solPxE12
    SolanaM.require (solPx > 0) POErr.badSolPool
    if !(← u384MulU64Opt num solPx) then return 0
  if posExp >= negExp then
    if !(← u384MulPow10Opt num (posExp - negExp)) then return 0
  else
    if !(← u384MulPow10Opt den (negExp - posExp)) then return 0
  let px ← u384DivRoundOpt num den
  if px == 0 || px > MAX_PRICE then return 0
  return px

@[noinline] def computeDepthUsd (baseAmt quoteAmt px : UInt64) (cfg : Ptr) : SolanaM UInt64 := do
  if baseAmt == 0 || quoteAmt == 0 || px == 0 then return 0
  let baseDec := (← loadU8 cfg RScr.baseDec).toUInt64
  let quoteDec := (← loadU8 cfg RScr.quoteDec).toUInt64
  let unitExpNeg := (← loadU8 cfg RScr.unitExpNeg).toUInt64
  let usesSol := (← loadU8 cfg RScr.quoteIsSol) != 0
  let n1 ← stackAlloc 48; let d1 ← stackAlloc 48
  u384SetU64 n1 baseAmt
  if !(← u384MulU64Opt n1 px) then return 0
  u384SetU64 d1 1
  if !(← u384MulPow10Opt d1 (baseDec + unitExpNeg)) then return 0
  let baseUsd ← u384DivRoundOpt n1 d1
  if baseUsd == U64_OVF then return 0
  let n2 ← stackAlloc 48; let d2 ← stackAlloc 48
  u384SetU64 n2 quoteAmt
  if usesSol then
    if !(← u384MulU64Opt n2 (← loadU64 cfg RScr.solPxE12)) then return 0
    u384SetU64 d2 1
    if !(← u384MulPow10Opt d2 (quoteDec + 12)) then return 0
  else
    u384SetU64 d2 1
    if !(← u384MulPow10Opt d2 quoteDec) then return 0
  let quoteUsd ← u384DivRoundOpt n2 d2
  if quoteUsd == U64_OVF then return 0
  let sm := if baseUsd <= quoteUsd then baseUsd else quoteUsd
  return sm + sm

@[noinline] def clDivCap (num den : Ptr) (cap maxDiff : UInt64) : SolanaM UInt64 := do
  let bn ← u384BitLen num
  let bd ← u384BitLen den
  if bd == 0 then return cap
  if bn >= bd + maxDiff then return cap
  let est ← u384DivRoundOpt num den
  if est == U64_OVF then return cap
  return (if est < cap then est else cap)

@[noinline] def clEffectiveAmounts (vaAmt vbAmt : UInt64) (lPtr sPtr : Ptr) : SolanaM (UInt64 × UInt64) := do
  let lLo ← loadU64 lPtr 0; let lHi ← loadU64 lPtr 8
  let sLo ← loadU64 sPtr 0; let sHi ← loadU64 sPtr 8
  let na ← stackAlloc 48; let da ← stackAlloc 48
  storeU64 na 0 0; storeU64 na 8 lLo; storeU64 na 16 lHi; storeU64 na 24 0; storeU64 na 32 0; storeU64 na 40 0
  u384SetU128 da sLo sHi
  let aOut ← clDivCap na da vaAmt 63
  let (c0, w0) := mul64Wide lLo sLo
  let (h1, l1) := mul64Wide lLo sHi
  let (h2, l2) := mul64Wide lHi sLo
  let (h3, l3) := mul64Wide lHi sHi
  let m1 := l1 + l2; let k1 : UInt64 := if m1 < l1 then 1 else 0
  let w1 := m1 + c0; let k2 : UInt64 := if w1 < m1 then 1 else 0
  let h12 := h1 + h2; let k3 : UInt64 := if h12 < h1 then 1 else 0
  let c2 := h12 + k1 + k2; let k4 : UInt64 := if c2 < h12 then 1 else 0
  let w2 := l3 + c2; let k5 : UInt64 := if w2 < l3 then 1 else 0
  let w3 := h3 + k3 + k4 + k5
  storeU64 na 0 w0; storeU64 na 8 w1; storeU64 na 16 w2; storeU64 na 24 w3; storeU64 na 32 0; storeU64 na 40 0
  storeU64 da 0 0; storeU64 da 8 1; storeU64 da 16 0; storeU64 da 24 0; storeU64 da 32 0; storeU64 da 40 0
  let bOut ← clDivCap na da vbAmt 62
  return (aOut, bOut)

@[inline] def shr128To64 (lo hi k : UInt64) : UInt64 :=
  if k == 0 then lo
  else if k < 64 then (lo >>> k) ||| (hi <<< (64 - k))
  else hi >>> (k - 64)

@[noinline] def damm2FactorDn (r64 min64 endDn : UInt64) : SolanaM UInt64 := do
  if min64 <= endDn then return 1_000_000
  if r64 <= endDn then return 1_000_000
  mulDiv64 (r64 - min64) 1_000_000 (r64 - endDn)

@[noinline] def damm2FactorUp (r64 max64 endUp : UInt64) : SolanaM UInt64 := do
  if max64 == 0 then return 1_000_000
  if max64 >= endUp then return 1_000_000
  if endUp <= r64 then return 1_000_000
  let a ← mulDiv64 (max64 - r64) endUp max64
  mulDiv64 a 1_000_000 (endUp - r64)

/-- Meteora DAMM v2 `[sqrtMin, sqrtMax]` range-adjusted `evenLiquidity` (modifies `lPtr` in place). -/
@[noinline] def damm2RangeAdjust (lPtr rPtr : Ptr) : SolanaM Unit := do
  let sBuf ← stackAlloc 48
  let sLo ← loadU64 rPtr 0; let sHi ← loadU64 rPtr 8
  let minLo ← loadU64 rPtr 16; let minHi ← loadU64 rPtr 24
  let maxLo ← loadU64 rPtr 32; let maxHi ← loadU64 rPtr 40
  if sHi < minHi then
    storeU64 lPtr 0 0; storeU64 lPtr 8 0; return ()
  if sHi == minHi then
    if sLo <= minLo then
      storeU64 lPtr 0 0; storeU64 lPtr 8 0; return ()
  if (maxHi ||| maxLo) != 0 then
    if sHi > maxHi then
      storeU64 lPtr 0 0; storeU64 lPtr 8 0; return ()
    if sHi == maxHi then
      if sLo >= maxLo then
        storeU64 lPtr 0 0; storeU64 lPtr 8 0; return ()
  u384SetU128 sBuf sLo sHi
  let bl ← u384BitLen sBuf
  let sh : UInt64 := if bl > 56 then bl - 56 else 0
  let r64 := shr128To64 sLo sHi sh
  let min64 := shr128To64 minLo minHi sh
  let max64 := if maxHi == 0 && maxLo == 0 then 0 else shr128To64 maxLo maxHi sh
  if r64 == 0 then return ()
  let endDn ← mulDiv64 r64 BAND_SQRT_DEN BAND_SQRT_NUM
  let endUp ← mulDiv64 r64 BAND_SQRT_NUM BAND_SQRT_DEN
  let f1 ← damm2FactorDn r64 min64 endDn
  let f2 ← damm2FactorUp r64 max64 endUp
  let num := if f1 < f2 then f1 else f2
  if num < 1_000_000 then
    u384SetU128 sBuf (← loadU64 lPtr 0) (← loadU64 lPtr 8)
    if !(← u384MulU64Opt sBuf num) then
      storeU64 lPtr 0 0; storeU64 lPtr 8 0; return ()
    let lLo ← loadU64 sBuf 0; let lHi ← loadU64 sBuf 8; let l2 ← loadU64 sBuf 16
    let qHi := if l2 == 0 then lHi / 1_000_000 else div128 l2 lHi 1_000_000
    let rHi := (lHi - qHi * 1_000_000) % 1_000_000
    let qLo := div128 rHi lLo 1_000_000
    storeU64 lPtr 0 qLo; storeU64 lPtr 8 qHi

/-- Decode DEX-specific layout metadata into `cfg` (`RScr.*`).
    Fail-closed on fee configs: NEVER defaults to 25 bp!
    - Caller-supplied aux pubkey mismatch -> HARD REVERT (`badFeeCfg` / `badGlobal`).
    - On-chain pool or pinned-config truncation/closure -> sets `metaFlags = 8` (`Dead.closed`). -/
@[noinline] def decodeDexLayout (pool aux : AccountView) (cfg : Ptr) : SolanaM Unit := do
  let dex ← loadU8 cfg RScr.dex
  let d := AccountView.dataPtr pool
  let len ← AccountView.dataLen pool
  storeU64 cfg RScr.takeA 0; storeU64 cfg RScr.takeB 0
  storeU64 cfg RScr.decA 0; storeU64 cfg RScr.decB 0
  storeU64 cfg RScr.outFeeBp 0
  storeU64 cfg RScr.metaFlags 8 -- default: invalid layout -> Dead.closed
  if dex == DEX_RAY_AMM_V4 then
    if len != 752 then return ()
    let isOff : UInt64 := if (← loadU64 d 0) != 6 then 2 else 0
    storeU64 cfg RScr.metaFlags (1 ||| isOff)
    storeU64 cfg RScr.decA (← loadU64 d 32); storeU64 cfg RScr.decB (← loadU64 d 40)
    storeU64 cfg RScr.takeA (← loadU64 d 192); storeU64 cfg RScr.takeB (← loadU64 d 200)
    storeU64 cfg RScr.vaOff 336; storeU64 cfg RScr.vbOff 368
    storeU64 cfg RScr.mintAOff 400; storeU64 cfg RScr.mintBOff 432
    let fn ← loadU64 d 176; let fd ← loadU64 d 184
    storeU64 cfg RScr.outFeeBp (if fd > 0 then (fn * 10_000) / fd else 0)
  else if dex == DEX_RAY_CPMM then
    if len != 637 || (← loadU64 d 0) != DISC_STATE then return ()
    -- Mandatory pool-owned amm_config account (fail closed on caller forgery!)
    AccountView.requireNonDup aux POErr.badFeeCfg
    SolanaM.require (← pubkeyEq (AccountView.keyPtr aux) (d + 8)) POErr.badFeeCfg
    if !(← isDexProgram (AccountView.ownerPtr aux) DEX_RAY_CPMM) then return ()
    if (← AccountView.dataLen aux) < 20 then return ()
    let isOff : UInt64 := if ((← loadU8 d 329) &&& 4) != 0 then 2 else 0
    storeU64 cfg RScr.metaFlags (1 ||| isOff)
    storeU64 cfg RScr.vaOff 72; storeU64 cfg RScr.vbOff 104
    storeU64 cfg RScr.mintAOff 168; storeU64 cfg RScr.mintBOff 200
    storeU64 cfg RScr.decA (← loadU8 d 331).toUInt64; storeU64 cfg RScr.decB (← loadU8 d 332).toUInt64
    storeU64 cfg RScr.takeA ((← loadU64 d 341) + (← loadU64 d 357) + (← loadU64 d 397))
    storeU64 cfg RScr.takeB ((← loadU64 d 349) + (← loadU64 d 365) + (← loadU64 d 405))
    storeU64 cfg RScr.outFeeBp ((← loadU64 (AccountView.dataPtr aux) 12) / 100)
  else if dex == DEX_RAY_CLMM then
    if len != 1544 || (← loadU64 d 0) != DISC_STATE then return ()
    -- Mandatory pool-owned amm_config account (fail closed on caller forgery!)
    AccountView.requireNonDup aux POErr.badFeeCfg
    SolanaM.require (← pubkeyEq (AccountView.keyPtr aux) (d + 9)) POErr.badFeeCfg
    if !(← isDexProgram (AccountView.ownerPtr aux) DEX_RAY_CLMM) then return ()
    if (← AccountView.dataLen aux) < 51 then return ()
    let isOff : UInt64 := if ((← loadU8 d 389) &&& 16) != 0 then 2 else 0
    storeU64 cfg RScr.metaFlags (5 ||| isOff)
    storeU64 cfg RScr.mintAOff 73; storeU64 cfg RScr.mintBOff 105
    storeU64 cfg RScr.vaOff 137; storeU64 cfg RScr.vbOff 169
    storeU64 cfg RScr.decA (← loadU8 d 233).toUInt64; storeU64 cfg RScr.decB (← loadU8 d 234).toUInt64
    storeU64 cfg RScr.outFeeBp ((← loadU32 (AccountView.dataPtr aux) 47).toUInt64 / 100)
  else if dex == DEX_ORCA_WHIRL then
    if len != 653 || (← loadU64 d 0) != DISC_WHIRL then return ()
    storeU64 cfg RScr.metaFlags 4
    storeU64 cfg RScr.mintAOff 101; storeU64 cfg RScr.vaOff 133
    storeU64 cfg RScr.mintBOff 181; storeU64 cfg RScr.vbOff 213
    storeU64 cfg RScr.outFeeBp ((← loadU16 d 45).toUInt64 / 100)
  else if dex == DEX_PUMPSWAP then
    if (len != 211 && len != 243 && len != 300 && len != 301) || (← loadU64 d 0) != DISC_POOL then return ()
    AccountView.requireNonDup aux POErr.badGlobal
    SolanaM.require (← isPumpGlobal (AccountView.keyPtr aux)) POErr.badGlobal
    if !(← isDexProgram (AccountView.ownerPtr aux) DEX_PUMPSWAP) then return ()
    if (← AccountView.dataLen aux) < 57 then return ()
    let gd := AccountView.dataPtr aux
    if (← loadU64 gd 0) != DISC_GLOBAL then return ()
    let isOff : UInt64 := if ((← loadU8 gd 56) &&& 0x18) != 0 then 2 else 0
    storeU64 cfg RScr.metaFlags isOff
    storeU64 cfg RScr.mintAOff 43; storeU64 cfg RScr.mintBOff 75
    storeU64 cfg RScr.vaOff 139; storeU64 cfg RScr.vbOff 171
    let lpBp ← loadU64 gd 40
    let prBp ← loadU64 gd 48
    storeU64 cfg RScr.outFeeBp (lpBp + prBp)
  else if dex == DEX_METEORA_V2 then
    if len != 1112 || (← loadU64 d 0) != DISC_POOL then return ()
    if (← loadU8 d 484) > 1 then return ()
    let isOff : UInt64 := if (← loadU8 d 481) != 0 then 2 else 0
    storeU64 cfg RScr.metaFlags (4 ||| isOff)
    storeU64 cfg RScr.mintAOff 168; storeU64 cfg RScr.mintBOff 200
    storeU64 cfg RScr.vaOff 232; storeU64 cfg RScr.vbOff 264
    let z0 ← loadU64 d 16; let z1 ← loadU64 d 24; let z2 ← loadU64 d 32
    let rawFee ← loadU64 d 8
    storeU64 cfg RScr.outFeeBp (if (z0 ||| z1 ||| z2) == 0 then rawFee / 100_000 else 0)
  else
    return ()

@[noinline] def pumpVirtQuote (d : Ptr) (len netB : UInt64) (dex : UInt8) (out : Ptr) : SolanaM Bool := do
  if dex != DEX_PUMPSWAP then
    storeU64 out 0 netB; storeU64 out 8 0; return (netB > 0)
  if len < 261 then
    storeU64 out 0 netB; storeU64 out 8 0; return (netB > 0)
  let vLo ← loadU64 d 245; let vHi ← loadU64 d 253
  if (vHi >>> 63) == 0 then
    let sLo := netB + vLo
    let c : UInt64 := if sLo < netB then 1 else 0
    let sHi := vHi + c
    storeU64 out 0 sLo; storeU64 out 8 sHi
    return (sLo != 0 || sHi != 0)
  else
    let negLo := (0xFFFFFFFFFFFFFFFF - vLo) + 1
    let negHi := (0xFFFFFFFFFFFFFFFF - vHi) + (if negLo == 0 then 1 else 0)
    if negHi == 0 then
      if netB > negLo then
        storeU64 out 0 (netB - negLo); storeU64 out 8 0; return true
    storeU64 out 0 0; storeU64 out 8 0; return false

@[noinline] def readPoolCore (pool va vb aux : AccountView) (cfg : Ptr) : SolanaM Unit := do
  let num ← stackAlloc 48
  let den ← stackAlloc 48
  let lPtr ← stackAlloc 16
  let sPtr ← stackAlloc 16
  storeU64 cfg RScr.outPrice 0
  storeU64 cfg RScr.outDepth 0
  storeU64 cfg RScr.outFeeBp 0
  storeU64 cfg RScr.outDead Dead.alive
  let dex ← loadU8 cfg RScr.dex
  -- Hard-revert ONLY on caller-supplied pubkey mismatch; closed/migrated/reclaimed pinned pool maps to Dead.closed
  AccountView.requireNonDup pool POErr.badPool
  SolanaM.require (← pubkeyEq (AccountView.keyPtr pool) (cfg + RScr.poolKey)) POErr.badPool
  if !(← isDexProgram (AccountView.ownerPtr pool) dex) then
    storeU64 cfg RScr.outDead Dead.closed
    return ()
  decodeDexLayout pool aux cfg
  let mf ← loadU64 cfg RScr.metaFlags
  if (mf &&& 8) != 0 then
    storeU64 cfg RScr.outDead Dead.closed
    return ()
  let d := AccountView.dataPtr pool
  let len ← AccountView.dataLen pool
  let mAOff ← loadU64 cfg RScr.mintAOff
  let mBOff ← loadU64 cfg RScr.mintBOff
  let vaOff ← loadU64 cfg RScr.vaOff
  let vbOff ← loadU64 cfg RScr.vbOff
  let mA0 ← pubkeyEq (d + mAOff) (cfg + RScr.baseMint)
  let mB1 ← pubkeyEq (d + mBOff) (cfg + RScr.quoteMint)
  let mB0 ← pubkeyEq (d + mBOff) (cfg + RScr.baseMint)
  let mA1 ← pubkeyEq (d + mAOff) (cfg + RScr.quoteMint)
  let a0u : UInt64 := if mA0 then 1 else 0
  let b1u : UInt64 := if mB1 then 1 else 0
  let b0u : UInt64 := if mB0 then 1 else 0
  let a1u : UInt64 := if mA1 then 1 else 0
  let eqABu := a0u * b1u
  let eqBAu := b0u * a1u
  if (eqABu ||| eqBAu) == 0 then
    storeU64 cfg RScr.outDead Dead.closed
    return ()
  let first := eqABu != 0
  let baseDec := (← loadU8 cfg RScr.baseDec).toUInt64
  let quoteDec := (← loadU8 cfg RScr.quoteDec).toUInt64
  let expDecA := if first then baseDec else quoteDec
  let expDecB := if first then quoteDec else baseDec
  if (mf &&& 1) != 0 then
    if (← loadU64 cfg RScr.decA) != expDecA || (← loadU64 cfg RScr.decB) != expDecB then
      storeU64 cfg RScr.outDead Dead.closed
      return ()
  if (mf &&& 2) != 0 then
    storeU64 cfg RScr.outDead Dead.closed
    return ()
  let dA ← readVaultSoft va (d + vaOff) (d + mAOff) lPtr
  let dB ← readVaultSoft vb (d + vbOff) (d + mBOff) sPtr
  if dA != Dead.alive then
    storeU64 cfg RScr.outDead dA
    return ()
  if dB != Dead.alive then
    storeU64 cfg RScr.outDead dB
    return ()
  let rawA ← loadU64 lPtr 0
  let rawB ← loadU64 sPtr 0
  if (mf &&& 4) != 0 then
    if dex == DEX_RAY_CLMM then
      storeU64 lPtr 0 (← loadU64 d 237); storeU64 lPtr 8 (← loadU64 d 245)
      storeU64 sPtr 0 (← loadU64 d 253); storeU64 sPtr 8 (← loadU64 d 261)
    else if dex == DEX_ORCA_WHIRL then
      storeU64 lPtr 0 (← loadU64 d 49); storeU64 lPtr 8 (← loadU64 d 57)
      storeU64 sPtr 0 (← loadU64 d 65); storeU64 sPtr 8 (← loadU64 d 73)
    else
      storeU64 lPtr 0 (← loadU64 d 368); storeU64 lPtr 8 0
      storeU64 sPtr 0 (← loadU64 d 456); storeU64 sPtr 8 (← loadU64 d 464)
    let sLo ← loadU64 sPtr 0; let sHi ← loadU64 sPtr 8
    if sLo == 0 && sHi == 0 then
      storeU64 cfg RScr.outDead Dead.badPrice
      return ()
    let lLo ← loadU64 lPtr 0; let lHi ← loadU64 lPtr 8
    if lLo == 0 && lHi == 0 then
      storeU64 cfg RScr.outDead Dead.noLiq
      return ()
    if first then
      u384SquareU128 num sLo sHi; u384SetPow128 den
    else
      u384SetPow128 num; u384SquareU128 den sLo sHi
    let decNum := if first then expDecA else expDecB
    let decDen := if first then expDecB else expDecA
    let px ← finishPriceOpt num den decNum decDen cfg
    if px == 0 then
      storeU64 cfg RScr.outDead Dead.badPrice
      return ()
    if dex == DEX_METEORA_V2 then
      storeU64 num 0 sLo; storeU64 num 8 sHi
      storeU64 num 16 (← loadU64 d 424); storeU64 num 24 (← loadU64 d 432)
      storeU64 num 32 (← loadU64 d 440); storeU64 num 40 (← loadU64 d 448)
      damm2RangeAdjust lPtr num
    let (aEff, bEff) ← clEffectiveAmounts rawA rawB lPtr sPtr
    let depth ← computeDepthUsd (if first then aEff else bEff) (if first then bEff else aEff) px cfg
    storeU64 cfg RScr.outPrice px
    storeU64 cfg RScr.outDepth depth
  else
    let takeA ← loadU64 cfg RScr.takeA
    let takeB ← loadU64 cfg RScr.takeB
    if rawA < takeA || rawB < takeB then
      storeU64 cfg RScr.outDead Dead.closed
      return ()
    let netA := rawA - takeA
    let netB := rawB - takeB
    let bPos ← pumpVirtQuote d len netB dex lPtr
    let bLo ← loadU64 lPtr 0; let bHi ← loadU64 lPtr 8
    if netA == 0 || !bPos then
      storeU64 cfg RScr.outDead Dead.empty
      return ()
    if first then
      u384SetU128 num bLo bHi; u384SetU64 den netA
    else
      u384SetU64 num netA; u384SetU128 den bLo bHi
    let decNum := if first then expDecA else expDecB
    let decDen := if first then expDecB else expDecA
    let px ← finishPriceOpt num den decNum decDen cfg
    if px == 0 then
      storeU64 cfg RScr.outDead Dead.badPrice
      return ()
    let depth ← computeDepthUsd (if first then netA else netB) (if first then netB else netA) px cfg
    storeU64 cfg RScr.outPrice px
    storeU64 cfg RScr.outDepth depth

@[noinline] def readSolUsdE12 (solPool solVa solVb : AccountView) (fd : Ptr) : SolanaM UInt64 := do
  AccountView.requireNonDup solPool POErr.badSolPool
  let dex ← loadU8 fd FeedOff.solDex
  SolanaM.require (← pubkeyEq (AccountView.keyPtr solPool) (fd + FeedOff.solPool)) POErr.badSolPool
  SolanaM.require (← isDexProgram (AccountView.ownerPtr solPool) dex) POErr.badSolPool
  let d := AccountView.dataPtr solPool
  let len ← AccountView.dataLen solPool
  SolanaM.require (dex == DEX_ORCA_WHIRL && len == 653 && (← loadU64 d 0) == DISC_WHIRL) POErr.badSolPool
  let num ← stackAlloc 48; let den ← stackAlloc 48
  let dA ← readVaultSoft solVa (d + 133) (d + 101) num
  let dB ← readVaultSoft solVb (d + 213) (d + 181) den
  SolanaM.require (dA == Dead.alive && dB == Dead.alive) POErr.badSolPool
  let lLo ← loadU64 d 49; let lHi ← loadU64 d 57
  SolanaM.require (lLo != 0 || lHi != 0) POErr.badSolPool
  let sLo ← loadU64 d 65; let sHi ← loadU64 d 73
  SolanaM.require (sLo != 0 || sHi != 0) POErr.badSolPool
  let first := (← loadU8 fd FeedOff.solFirst) != 0
  if first then
    u384SquareU128 num sLo sHi; u384SetPow128 den
  else
    u384SetPow128 num; u384SquareU128 den sLo sHi
  SolanaM.require (← u384MulPow10Opt num 15) POErr.badSolPool
  let solPx ← u384DivRoundOpt num den
  SolanaM.require (solPx > 0 && solPx != U64_OVF) POErr.badSolPool
  return solPx

/-! ### Ring Buffer Median, Trimmed Confidence & Depth Bucket Helpers -/

@[inline] def ringEnt (fd : Ptr) (i : UInt64) : Ptr := fd + FeedOff.ring + (i &&& 7) * RingOff.size
@[inline] def poolEnt (fd : Ptr) (i : UInt64) : Ptr := fd + FeedOff.pools + (i &&& 3) * PoolOff.size
@[inline] def slotOff (j : UInt64) : UInt64 := (j &&& 7) * 8

@[inline] def cswap (p : Ptr) (o1 o2 : UInt64) : SolanaM Unit := do
  let a ← loadU64 p o1; let b ← loadU64 p o2
  let lo := if a <= b then a else b
  let hi := if a <= b then b else a
  storeU64 p o1 lo
  storeU64 p o2 hi

/-- Loop-free 16-comparator sorting network (Knuth TAOCP Vol. 3 Fig. 49) sorting `arr[0..6]`
    in place, then reading `arr[(n - 1) / 2]`. Unused slots `n..6` are initialized to `UINT64_MAX`. -/
@[noinline] def lowerMedianU (arr : Ptr) (n : UInt64) : SolanaM UInt64 := do
  cswap arr 0 48; cswap arr 16 24; cswap arr 32 40
  cswap arr 0 16; cswap arr 8 32;  cswap arr 24 48
  cswap arr 0 8;  cswap arr 16 40; cswap arr 24 32
  cswap arr 8 16; cswap arr 32 48
  cswap arr 16 24; cswap arr 32 40
  cswap arr 8 16; cswap arr 24 32; cswap arr 40 48
  loadU64 arr (slotOff ((n - 1) / 2))

/-- Trimmed confidence on the already-sorted array `arr[0..n-1]`:
    for `n >= 5`, drops the single min (`arr[0]`) and single max (`arr[n-1]`) so one outlier
    cannot widen `conf` for 28s (`ATK-02`). For `n < 5`, uses `(arr[n-1] - arr[0]) / 2`. -/
@[noinline] def trimmedConfU (arr : Ptr) (n : UInt64) : SolanaM UInt64 := do
  if n >= 5 then
    let lo ← loadU64 arr 8
    let hi ← loadU64 arr (slotOff (n - 2))
    return (hi - lo) / 2
  else
    let lo ← loadU64 arr 0
    let hi ← loadU64 arr (slotOff (n - 1))
    return (hi - lo) / 2

def collectRingLoop (fd buf : Ptr) (nowSlot maxWin i : UInt64) : SolanaM Unit := do
  if h : i >= RING_SIZE then return ()
  else
    let r := ringEnt fd i
    let px ← loadU64 r RingOff.price
    let sl ← loadU64 r RingOff.slot
    if px > 0 && sl <= nowSlot && (nowSlot - sl) <= maxWin then
      let cnt ← loadU64 buf 128
      storeU64 buf (slotOff cnt) px
      storeU64 buf 128 (cnt + 1)
      let mnS ← loadU64 buf 136; if sl < mnS then storeU64 buf 136 sl
      let mxS ← loadU64 buf 144; if sl > mxS then storeU64 buf 144 sl
    collectRingLoop fd buf nowSlot maxWin (i + 1)
termination_by (RING_SIZE - i).toNat
decreasing_by exact loop_dec i RING_SIZE h

def advanceBucketsLoop (fd : Ptr) (curIdx depthUsd left : UInt64) : SolanaM Unit := do
  if h : left == 0 then return ()
  else
    let idx := curIdx % BUCKETS_MAX
    storeU64 fd (FeedOff.depthBuckets + (idx &&& 15) * 8) depthUsd
    advanceBucketsLoop fd (curIdx + 1) depthUsd (left - 1)
termination_by left.toNat
decreasing_by exact dec_step left h

def minBucketsLoop (fd : Ptr) (i best : UInt64) : SolanaM UInt64 := do
  if h : i >= BUCKETS_MAX then return best
  else
    let v ← loadU64 fd (FeedOff.depthBuckets + (i &&& 15) * 8)
    minBucketsLoop fd (i + 1) (if v < best then v else best)
termination_by (BUCKETS_MAX - i).toNat
decreasing_by exact loop_dec i BUCKETS_MAX h

/-- Update 12 × 5-min depth buckets, 10%/hr ramp (fixed against Zeno freeze: `depthRampTs` advances
    ONLY when `step > 0` or `low1h <= prevMin`), and v2 90%-LP-safe `capUsd`. -/
@[noinline] def updateDepthAndCap (fd : Ptr) (countedDepth minFeeBp nowTs : UInt64) : SolanaM Unit := do
  storeU64 fd FeedOff.countedDepthUsd countedDepth
  let bIdx := nowTs / BUCKET_SECS
  let prevIdx ← loadU64 fd FeedOff.depthBucketIdx
  if prevIdx == 0 then
    advanceBucketsLoop fd bIdx countedDepth BUCKETS_MAX
    storeU64 fd FeedOff.depthBucketIdx bIdx
    storeU64 fd FeedOff.depthRampTs nowTs
    storeU64 fd FeedOff.minHourDepthUsd countedDepth
  else if bIdx > prevIdx then
    let adv := bIdx - prevIdx
    let fill := if adv >= BUCKETS_MAX then BUCKETS_MAX else adv
    advanceBucketsLoop fd (prevIdx + 1) countedDepth fill
    storeU64 fd FeedOff.depthBucketIdx bIdx
  else
    let bslot := bIdx % BUCKETS_MAX
    let cur ← loadU64 fd (FeedOff.depthBuckets + (bslot &&& 15) * 8)
    if countedDepth < cur then
      storeU64 fd (FeedOff.depthBuckets + (bslot &&& 15) * 8) countedDepth
  let low1h ← minBucketsLoop fd 0 countedDepth
  let prevMin ← loadU64 fd FeedOff.minHourDepthUsd
  let rampTs ← loadU64 fd FeedOff.depthRampTs
  if low1h <= prevMin then
    storeU64 fd FeedOff.minHourDepthUsd low1h
    storeU64 fd FeedOff.depthRampTs nowTs
  else
    let dt := if nowTs > rampTs then nowTs - rampTs else 0
    let dtCap := if dt > 3_600 then 3_600 else dt
    let step := (low1h * dtCap) / 36_000
    if step > 0 then
      let cand := prevMin + step
      let newMin := if cand <= low1h then cand else low1h
      storeU64 fd FeedOff.minHourDepthUsd newMin
      storeU64 fd FeedOff.depthRampTs nowTs
  let finalMin ← loadU64 fd FeedOff.minHourDepthUsd
  let kNeed := kNeedU (← loadU8 fd FeedOff.minSamples).toUInt64
  let capWhole := capOfUsdU finalMin minFeeBp kNeed
  storeU64 fd FeedOff.capUsd (capWhole * 1_000_000)

/-! ### Instruction Handlers -/

@[noinline] def checkFeed (feed : AccountView) (progId : Ptr) : SolanaM Ptr := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr feed) progId) POErr.badFeed
  SolanaM.require ((← AccountView.dataLen feed) == FeedOff.size) POErr.badFeed
  let fd := AccountView.dataPtr feed
  SolanaM.require ((← loadU32 fd FeedOff.magic) == MAGIC_PLOR) POErr.badFeed
  SolanaM.require ((← loadU32 fd FeedOff.magic2) == MAGIC_PLDA) POErr.badFeed
  return fd

/-- Validate all unique mint accounts passed to `InitFeed` into `mintTbl` (up to 6 entries × 40 B). -/
def loadMintsLoop (curAcc : AccountView) (mintTbl : Ptr) (numMints i : UInt64) : SolanaM Unit := do
  if h : i >= numMints then return ()
  else
    let mAcc ← AccountView.nextCursor curAcc
    let dec ← checkSafeMint mAcc
    let ent := mintTbl + (i &&& 7) * 40
    copyPubkey ent (AccountView.keyPtr mAcc)
    storeU64 ent 32 dec
    loadMintsLoop mAcc mintTbl numMints (i + 1)
termination_by (numMints - i).toNat
decreasing_by exact loop_dec i numMints h

/-- Require `(mintKey, expDec)` to exist in the validated `mintTbl[0..numMints-1]`. -/
def requireVerifiedMintLoop (mintTbl keyPtr : Ptr) (expDec numMints i : UInt64) : SolanaM Unit := do
  if h : i >= numMints then SolanaM.fail POErr.badMint
  else
    let ent := mintTbl + (i &&& 7) * 40
    if (← pubkeyEq ent keyPtr) then
      SolanaM.require ((← loadU64 ent 32) == expDec) POErr.badMint
      return ()
    requireVerifiedMintLoop mintTbl keyPtr expDec numMints (i + 1)
termination_by (numMints - i).toNat
decreasing_by exact loop_dec i numMints h

def initPoolsLoop (fd ixPtr mintTbl : Ptr) (numPools p : UInt64) : SolanaM Unit := do
  if h : p >= numPools then return ()
  else
    let numMints ← loadU64 mintTbl 240
    let src := ixPtr + 120 + (p &&& 3) * PoolOff.size
    let dst := poolEnt fd p
    let dex ← loadU8 src PoolOff.dex
    SolanaM.require (dex <= DEX_METEORA_V2) POErr.badParams
    SolanaM.require (!(← pubkeyEq (src + PoolOff.baseMint) (src + PoolOff.quoteMint))) POErr.badParams
    let bDec := (← loadU8 src PoolOff.baseDec).toUInt64
    let qDec := (← loadU8 src PoolOff.quoteDec).toUInt64
    requireVerifiedMintLoop mintTbl (src + PoolOff.baseMint) bDec numMints 0
    requireVerifiedMintLoop mintTbl (src + PoolOff.quoteMint) qDec numMints 0
    copyWordsLoop dst src 14 0
    storeU64 dst PoolOff.deadSinceSlot 0
    initPoolsLoop fd ixPtr mintTbl numPools (p + 1)
termination_by (numPools - p).toNat
decreasing_by exact loop_dec p numPools h

@[noinline] def handleInitFeed (input scratch : Ptr) : SolanaM Unit := do
  let (n, feed, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 2) Err.invalidInstructionData
  SolanaM.require (← AccountView.isWritable feed) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr feed) progId) POErr.badFeed
  SolanaM.require ((← AccountView.dataLen feed) == FeedOff.size) POErr.badFeed
  let fd := AccountView.dataPtr feed
  SolanaM.require ((← loadU32 fd FeedOff.magic) == 0) POErr.alreadyInit
  SolanaM.require (ix.len >= 120 + PoolOff.size) Err.invalidInstructionData
  let numPools := (← loadU8 ix.ptr 1).toUInt64
  let unitExpNeg ← loadU8 ix.ptr 2
  let flags ← loadU8 ix.ptr 3
  let maxSpread ← loadU16 ix.ptr 4
  let minGap ← loadU16 ix.ptr 6
  let minSpan ← loadU16 ix.ptr 8
  let maxWin ← loadU16 ix.ptr 10
  let minSamp ← loadU8 ix.ptr 12
  SolanaM.require (numPools >= 1 && numPools <= POOLS_MAX) POErr.badParams
  SolanaM.require (unitExpNeg <= 12) POErr.badParams
  SolanaM.require (maxSpread <= 1000) POErr.badParams
  SolanaM.require (minGap >= 6 && minGap <= 60) POErr.badParams
  SolanaM.require (minSamp >= 3 && minSamp <= 7 && (minSamp &&& 1) == 1) POErr.badParams
  SolanaM.require (maxWin >= minSpan && maxWin <= 600) POErr.badParams
  SolanaM.require (ix.len >= 120 + numPools * PoolOff.size) Err.invalidInstructionData
  let numMints := n - 1
  SolanaM.require (numMints >= 2 && numMints <= 6) POErr.badMint
  loadMintsLoop feed scratch numMints 0
  storeU64 scratch 240 numMints
  storeU32 fd FeedOff.magic MAGIC_PLOR
  storeU8  fd FeedOff.version PO_VERSION
  storeU8  fd FeedOff.numPools numPools.toUInt8
  storeU8  fd FeedOff.unitExpNeg unitExpNeg
  storeU8  fd FeedOff.flags flags
  storeU32 fd FeedOff.magic2 MAGIC_PLDA
  storeU16 fd FeedOff.maxSpreadBps maxSpread
  storeU16 fd FeedOff.minSampleGap minGap
  storeU16 fd FeedOff.minSpanSlots minSpan
  storeU16 fd FeedOff.maxWindowSlots maxWin
  storeU8  fd FeedOff.minSamples minSamp
  copyWordsLoop (fd + FeedOff.solPool) (ix.ptr + 16) 13 0
  initPoolsLoop fd ix.ptr scratch numPools 0
  if numPools >= 2 then
    SolanaM.require (!(← pubkeyEq (poolEnt fd 0) (poolEnt fd 1))) POErr.badParams
  if numPools == 3 then
    SolanaM.require (!(← pubkeyEq (poolEnt fd 0) (poolEnt fd 2))) POErr.badParams
    SolanaM.require (!(← pubkeyEq (poolEnt fd 1) (poolEnt fd 2))) POErr.badParams
  log64 EVT_INIT numPools unitExpNeg.toUInt64 minGap.toUInt64 minSamp.toUInt64

@[noinline] def loadPoolCfg (fd cfg : Ptr) (idx solPxE12 : UInt64) : SolanaM Unit := do
  let pe := poolEnt fd idx
  copyWordsLoop cfg pe 12 0
  storeU8 cfg RScr.dex (← loadU8 pe PoolOff.dex)
  storeU8 cfg RScr.baseDec (← loadU8 pe PoolOff.baseDec)
  storeU8 cfg RScr.quoteDec (← loadU8 pe PoolOff.quoteDec)
  storeU8 cfg RScr.quoteIsSol (← loadU8 pe PoolOff.quoteIsSol)
  storeU8 cfg RScr.unitExpNeg (← loadU8 fd FeedOff.unitExpNeg)
  storeU64 cfg RScr.solPxE12 solPxE12

/-- v2 pool life transition: on 3-pool feeds, a dead pool regains its vote ONLY after
    `>= REVIVE_SLOTS` (300) slots AND `>= REVIVE_MIN_HITS` (10) consecutive spaced cranks
    each observing real depth `>= max($10,000, minHourDepth / 4)`. -/
@[noinline] def updatePoolLife (fd : Ptr) (idx deadCode effDepth nowSlot : UInt64) : SolanaM Bool := do
  let pe := poolEnt fd idx
  let off := (idx &&& 3) * 8
  let st ← loadU64 pe PoolOff.deadSinceSlot
  let numPools := (← loadU8 fd FeedOff.numPools).toUInt64
  if deadCode != Dead.alive then
    if st == 0 || (st >>> 63) == 1 then
      storeU64 pe PoolOff.deadSinceSlot nowSlot
    storeU64 fd (FeedOff.reviveHits + off) 0
    return false
  else
    if st == 0 then return true
    if numPools < 3 then
      storeU64 pe PoolOff.deadSinceSlot 0
      storeU64 fd (FeedOff.reviveHits + off) 0
      return true
    let minHr ← loadU64 fd FeedOff.minHourDepthUsd
    let relFloor := minHr / 4
    let reqDepth := if relFloor > REVIVE_MIN_DEPTH_USD then relFloor else REVIVE_MIN_DEPTH_USD
    if effDepth < reqDepth then
      storeU64 pe PoolOff.deadSinceSlot nowSlot
      storeU64 fd (FeedOff.reviveHits + off) 0
      return false
    if (st >>> 63) == 0 then
      storeU64 pe PoolOff.deadSinceSlot (nowSlot ||| 0x8000000000000000)
      storeU64 fd (FeedOff.reviveHits + off) 1
      return false
    else
      let revStart := st &&& 0x7FFFFFFFFFFFFFFF
      let hits := (← loadU64 fd (FeedOff.reviveHits + off)) + 1
      storeU64 fd (FeedOff.reviveHits + off) hits
      if nowSlot >= revStart && nowSlot - revStart >= REVIVE_SLOTS && hits >= REVIVE_MIN_HITS then
        storeU64 pe PoolOff.deadSinceSlot 0
        storeU64 fd (FeedOff.reviveHits + off) 0
        return true
      return false

/- Scratch for `handleCrank` aggregation across pools (avoids >5-arg helpers and muts). -/
namespace CScr
  def livePxs  : UInt64 := 0   -- 3 × u64 (0..24)
  def numLive  : UInt64 := 24
  def liveMask : UInt64 := 32
  def d0       : UInt64 := 40
  def d1       : UInt64 := 48
  def d2       : UInt64 := 56
  def minFee   : UInt64 := 64
  def nowSlot  : UInt64 := 72
  def numPools : UInt64 := 80
  def solPxE12 : UInt64 := 88
  def size     : UInt64 := 96
end CScr

/-! ### Anti-Flash-Loan Standalone Transaction Check (SysvarInstructions) -/

def checkIxBound (d progId ctx : Ptr) (numIx i : UInt64) : SolanaM Unit := do
  if h : i >= numIx then return ()
  else
    let len ← loadU64 ctx 0
    let curIdx ← loadU64 ctx 8
    let offPos := 2 + (i &&& 7) * 2
    SolanaM.require (offPos + 2 <= len) POErr.notStandalone
    let off := (← loadU16 d offPos).toUInt64
    SolanaM.require (off + 2 <= len) POErr.notStandalone
    let nAcc := (← loadU16 d off).toUInt64
    SolanaM.require (nAcc <= 64) POErr.notStandalone
    let pidOff := off + 2 + nAcc * 33
    SolanaM.require (pidOff + 32 <= len) POErr.notStandalone
    let pidPtr := d + pidOff
    if i == curIdx then
      SolanaM.require (← pubkeyEq pidPtr progId) POErr.notStandalone
    else
      SolanaM.require (← isComputeBudget pidPtr) POErr.notStandalone
    checkIxBound d progId ctx numIx (i + 1)
termination_by (numIx - i).toNat
decreasing_by exact loop_dec i numIx h

@[noinline] def requireStandaloneTx (ixs : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← isSysvarIx (AccountView.keyPtr ixs)) POErr.notStandalone
  let len ← AccountView.dataLen ixs
  SolanaM.require (len >= 6) POErr.notStandalone
  let d := AccountView.dataPtr ixs
  let numIx := (← loadU16 d 0).toUInt64
  SolanaM.require (numIx >= 1 && numIx <= 4) POErr.notStandalone
  let curIdx := (← loadU16 d (len - 2)).toUInt64
  SolanaM.require (curIdx < numIx) POErr.notStandalone
  let ctx ← stackAlloc 16
  storeU64 ctx 0 len; storeU64 ctx 8 curIdx
  checkIxBound d progId ctx numIx 0

@[inline] def isWalkedDex (dex : UInt8) : Bool :=
  dex == DEX_RAY_CLMM || dex == DEX_ORCA_WHIRL

@[noinline] def effectivePoolDepth (fd : Ptr) (idx spotDep nowSlot : UInt64) : SolanaM UInt64 := do
  let dex ← loadU8 (poolEnt fd idx) PoolOff.dex
  if !isWalkedDex dex then return spotDep
  let off := (idx &&& 3) * 8
  let wSlot ← loadU64 fd (FeedOff.walkedSlot + off)
  if wSlot == 0 || nowSlot < wSlot || (nowSlot - wSlot) > DEPTH_WALK_TTL then
    return 0
  let wDep ← loadU64 fd (FeedOff.walkedDepth + off)
  return (if wDep < spotDep then wDep else spotDep)

@[noinline] def recordPoolResult (fd cfg cscr : Ptr) (idx : UInt64) : SolanaM Unit := do
  let px ← loadU64 cfg RScr.outPrice
  let spotDep ← loadU64 cfg RScr.outDepth
  let fee ← loadU64 cfg RScr.outFeeBp
  let dead ← loadU64 cfg RScr.outDead
  let nowSlot ← loadU64 cscr CScr.nowSlot
  let effDep ← if dead == Dead.alive then effectivePoolDepth fd idx spotDep nowSlot else pure (0 : UInt64)
  let off := (idx &&& 3) * 8
  storeU64 fd (FeedOff.lastPoolPx + off) px
  storeU64 fd (FeedOff.lastPoolDepth + off) effDep
  storeU64 fd (FeedOff.poolFeeBp + off) fee
  let alive ← updatePoolLife fd idx dead effDep nowSlot
  if alive then
    let mf ← loadU64 cscr CScr.minFee
    if fee < mf then storeU64 cscr CScr.minFee fee
    let nl ← loadU64 cscr CScr.numLive
    storeU64 cscr (CScr.livePxs + (nl &&& 3) * 8) px
    storeU64 cscr CScr.numLive (nl + 1)
    let lm ← loadU64 cscr CScr.liveMask
    storeU64 cscr CScr.liveMask (lm ||| ((1 : UInt64) <<< idx))
    storeU64 cscr (CScr.d0 + off) effDep

/-- Op 1 `Crank` (v2): `[feed(W), ixs, solPool, solVa, solVb, p0, va0, vb0, aux0, ...]`
    (`5 + 4 * numPools` accounts: every pool carries its own mandatory config/aux account). -/
@[noinline] def handleCrank (input scratch : Ptr) : SolanaM Unit := do
  let (n, feed, ix, progId) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  SolanaM.require (← AccountView.isWritable feed) Err.invalidAccountData
  let fd ← checkFeed feed progId
  let numPools := (← loadU8 fd FeedOff.numPools).toUInt64
  SolanaM.require (n >= 5 + numPools * 4) Err.invalidInstructionData
  let ixs     ← AccountView.nextCursor feed
  let solPool ← AccountView.nextCursor ixs
  let solVa   ← AccountView.nextCursor solPool
  let solVb   ← AccountView.nextCursor solVa
  requireStandaloneTx ixs progId
  let (nowSlot, nowTs) ← OldOracle.getClockSlotAndTs
  let lastSlot ← loadU64 fd FeedOff.lastSampleSlot
  let minGap := (← loadU16 fd FeedOff.minSampleGap).toUInt64
  SolanaM.require (lastSlot == 0 || (nowSlot >= lastSlot && nowSlot - lastSlot >= minGap)) POErr.tooSoon
  let usesSol := ((← loadU8 fd FeedOff.flags) &&& 1) != 0
  let solPxE12 ← if usesSol then readSolUsdE12 solPool solVa solVb fd else pure (0 : UInt64)
  storeU64 fd FeedOff.lastSolPxE12 solPxE12
  let cfg := scratch
  let cscr := scratch + RScr.size
  storeU64 cscr CScr.livePxs 0; storeU64 cscr (CScr.livePxs + 8) 0; storeU64 cscr (CScr.livePxs + 16) 0
  storeU64 cscr CScr.numLive 0; storeU64 cscr CScr.liveMask 0
  storeU64 cscr CScr.d0 0; storeU64 cscr CScr.d1 0; storeU64 cscr CScr.d2 0
  storeU64 cscr CScr.minFee FULL_FEE_BP
  storeU64 cscr CScr.nowSlot nowSlot; storeU64 cscr CScr.numPools numPools; storeU64 cscr CScr.solPxE12 solPxE12
  -- Pool 0
  let p0 ← AccountView.nextCursor solVb; let va0 ← AccountView.nextCursor p0
  let vb0 ← AccountView.nextCursor va0; let aux0 ← AccountView.nextCursor vb0
  loadPoolCfg fd cfg 0 solPxE12
  readPoolCore p0 va0 vb0 aux0 cfg
  recordPoolResult fd cfg cscr 0
  -- Pool 1 & 2 (resolve shared aux accounts like two PumpSwap pools sharing pumpswapGlobal or two CLMMs sharing amm_config)
  if numPools >= 2 then
    let p1 ← AccountView.nextCursor aux0; let va1 ← AccountView.nextCursor p1
    let vb1 ← AccountView.nextCursor va1; let aux1 ← AccountView.nextCursor vb1
    let aux1Res := if (← rawLoadU8 aux1) == 8 then aux0 else aux1
    loadPoolCfg fd cfg 1 solPxE12
    readPoolCore p1 va1 vb1 aux1Res cfg
    recordPoolResult fd cfg cscr 1
    if numPools == 3 then
      let p2 ← AccountView.nextCursor aux1; let va2 ← AccountView.nextCursor p2
      let vb2 ← AccountView.nextCursor va2; let aux2 ← AccountView.nextCursor vb2
      let d2 ← rawLoadU8 aux2
      let aux2Res := if d2 == 8 then aux0 else if d2 == 12 then aux1Res else aux2
      loadPoolCfg fd cfg 2 solPxE12
      readPoolCore p2 va2 vb2 aux2Res cfg
      recordPoolResult fd cfg cscr 2
  let liveMask ← loadU64 cscr CScr.liveMask
  let numLive ← loadU64 cscr CScr.numLive
  storeU8 fd FeedOff.liveMask liveMask.toUInt8
  let rawMinFee ← loadU64 cscr CScr.minFee
  let effFee := if numLive > 0 then rawMinFee else 0
  let cDepth := countedDepthU numPools (← loadU64 cscr CScr.d0) (← loadU64 cscr CScr.d1) (← loadU64 cscr CScr.d2)
  updateDepthAndCap fd cDepth effFee nowTs
  let maxSpread := (← loadU16 fd FeedOff.maxSpreadBps).toUInt64
  let lp0 ← loadU64 cscr CScr.livePxs
  let lp1 ← loadU64 cscr (CScr.livePxs + 8)
  let lp2 ← loadU64 cscr (CScr.livePxs + 16)
  let spotPx : UInt64 :=
    if numLive == 0 then 0
    else if numLive == 1 then (if numPools == 1 then lp0 else 0)
    else if numLive == 2 then (if spreadOkU lp0 lp1 maxSpread then (lp0 + lp1) / 2 else 0)
    else median3U lp0 lp1 lp2
  if spotPx == 0 then
    log64 EVT_NO_PRICE liveMask numLive nowSlot 1
  else
    let head := (← loadU8 fd FeedOff.ringHead).toUInt64
    let rSlot := ringEnt fd head
    storeU64 rSlot RingOff.price spotPx
    storeU64 rSlot RingOff.slot nowSlot
    let nextHead := if head + 1 >= RING_SIZE then 0 else head + 1
    storeU8 fd FeedOff.ringHead nextHead.toUInt8
    let rCnt := (← loadU8 fd FeedOff.ringCount).toUInt64
    if rCnt < RING_SIZE then storeU8 fd FeedOff.ringCount (rCnt + 1).toUInt8
    storeU64 fd FeedOff.lastSampleSlot nowSlot
    storeU64 fd FeedOff.sampleCount ((← loadU64 fd FeedOff.sampleCount) + 1)
    let rbuf := scratch
    storeU64 rbuf 0  0xFFFFFFFFFFFFFFFF; storeU64 rbuf 8  0xFFFFFFFFFFFFFFFF
    storeU64 rbuf 16 0xFFFFFFFFFFFFFFFF; storeU64 rbuf 24 0xFFFFFFFFFFFFFFFF
    storeU64 rbuf 32 0xFFFFFFFFFFFFFFFF; storeU64 rbuf 40 0xFFFFFFFFFFFFFFFF
    storeU64 rbuf 48 0xFFFFFFFFFFFFFFFF
    storeU64 rbuf 128 0
    storeU64 rbuf 136 0xFFFFFFFFFFFFFFFF
    storeU64 rbuf 144 0
    let maxWin := (← loadU16 fd FeedOff.maxWindowSlots).toUInt64
    collectRingLoop fd rbuf nowSlot maxWin 0
    let freshCnt ← loadU64 rbuf 128
    let minS ← loadU64 rbuf 136; let maxS ← loadU64 rbuf 144
    let minSamp := (← loadU8 fd FeedOff.minSamples).toUInt64
    let minSpan := (← loadU16 fd FeedOff.minSpanSlots).toUInt64
    let ready := freshCnt >= minSamp && maxS >= minS && (maxS - minS) >= minSpan
    if ready then
      let med ← lowerMedianU rbuf freshCnt
      let conf ← trimmedConfU rbuf freshCnt
      storeU64 fd FeedOff.rawPrice med
      storeU64 fd FeedOff.conf conf
      storeU64 fd FeedOff.publishSlot nowSlot
      storeU64 fd FeedOff.aggTime nowTs
      let oldLim ← loadU64 fd FeedOff.limPrice
      let oldLimSlot ← loadU64 fd FeedOff.limSlot
      let dt := if nowSlot > oldLimSlot then nowSlot - oldLimSlot else 0
      let lr := limRaw med
      let newLim := limitU oldLim lr dt
      let newLimSlot := limitSlotU oldLim lr newLim oldLimSlot nowSlot
      storeU64 fd FeedOff.limPrice newLim
      storeU64 fd FeedOff.limSlot newLimSlot
      log64 EVT_CRANK med newLim cDepth (← loadU64 fd FeedOff.capUsd)
    else
      log64 EVT_NO_PRICE liveMask freshCnt nowSlot 2

@[noinline] def handleReadOne (input scratch : Ptr) : SolanaM Unit := do
  let (n, pool, ix, _) ← parseIxOnly input
  SolanaM.require (n >= 4 && ix.len >= 72) Err.invalidInstructionData
  let va ← AccountView.nextCursor pool
  let vb ← AccountView.nextCursor va
  let aux ← AccountView.nextCursor vb
  let cfg := scratch
  copyPubkey (cfg + RScr.poolKey) (AccountView.keyPtr pool)
  copyPubkey (cfg + RScr.baseMint) (ix.ptr + 8)
  copyPubkey (cfg + RScr.quoteMint) (ix.ptr + 40)
  storeU8 cfg RScr.dex (← loadU8 ix.ptr 1)
  storeU8 cfg RScr.baseDec (← loadU8 ix.ptr 2)
  storeU8 cfg RScr.quoteDec (← loadU8 ix.ptr 3)
  let qSol ← loadU8 ix.ptr 4
  storeU8 cfg RScr.quoteIsSol qSol
  storeU8 cfg RScr.unitExpNeg (← loadU8 ix.ptr 5)
  let solPxE12 ← if qSol != 0 then do
      SolanaM.require (n >= 7) Err.invalidInstructionData
      let solPool ← AccountView.nextCursor aux
      let sd := AccountView.dataPtr solPool
      SolanaM.require ((← AccountView.dataLen solPool) == 653 && (← loadU64 sd 0) == DISC_WHIRL) POErr.badSolPool
      let sLo ← loadU64 sd 65; let sHi ← loadU64 sd 73
      let num := scratch + RScr.size; let den := scratch + RScr.size + 48
      if (← loadU8 ix.ptr 6) != 0 then
        u384SquareU128 num sLo sHi; u384SetPow128 den
      else
        u384SetPow128 num; u384SquareU128 den sLo sHi
      SolanaM.require (← u384MulPow10Opt num 15) POErr.badSolPool
      let spx ← u384DivRoundOpt num den
      SolanaM.require (spx > 0 && spx != U64_OVF) POErr.badSolPool
      pure spx
    else pure (0 : UInt64)
  storeU64 cfg RScr.solPxE12 solPxE12
  readPoolCore pool va vb aux cfg
  log64 EVT_READ_ONE (← loadU64 cfg RScr.outPrice) (← loadU64 cfg RScr.outDepth) (← loadU64 cfg RScr.outFeeBp) (← loadU64 cfg RScr.outDead)

/-! ### Op 3 `UpdateDepth` (v2): Standalone, Contiguous ±25% Verified Walk, Exact Descending Scan -/

/-- `st` (128 B):
    0: curB, 8: minLiqLo, 16: minLiqHi, 24: upLo, 32: upHi,
    40: prefLo (i128), 48: prefHi (i128), 56: minPrefLo (i128), 64: minPrefHi (i128),
    72: loB, 80: hiB, 88: spacing, 96: expStartB, 104: arraySpan, 112: vaAmt, 120: vbAmt -/
@[inline] def i128Lt (aLo aHi bLo bHi : UInt64) : Bool :=
  let aBiased := aHi ^^^ 0x8000000000000000
  let bBiased := bHi ^^^ 0x8000000000000000
  if aBiased != bBiased then aBiased < bBiased else aLo < bLo

@[noinline] def applyTickNet (st : Ptr) (tB netLo netHi : UInt64) : SolanaM Unit := do
  let loB ← loadU64 st 72; let hiB ← loadU64 st 80
  if tB < loB || tB > hiB then return ()
  let curB ← loadU64 st 0
  if tB > curB then
    -- Strictly ascending walk above curTick: upL += net
    let lLo ← loadU64 st 24; let lHi ← loadU64 st 32
    let nLo := lLo + netLo; let c : UInt64 := if nLo < lLo then 1 else 0
    let nHi := lHi + netHi + c
    let (cLo, cHi) := if (nHi >>> 63) != 0 then (0, 0) else (nLo, nHi)
    storeU64 st 24 cLo; storeU64 st 32 cHi
    let mlLo ← loadU64 st 8; let mlHi ← loadU64 st 16
    if cHi < mlHi || (cHi == mlHi && cLo < mlLo) then
      storeU64 st 8 cLo; storeU64 st 16 cHi
  else
    -- Exact single-pass descending walk for loB <= tB <= curB:
    -- Track signed prefix sum `pref = sum_{j<=k} net_j` and `minPref = min_{0<=j<=k} pref_j`.
    -- After all ticks, `dnMinL = clamp0(curL - (pref - minPref))` equals the exact minimum
    -- liquidity of the descending walk from `curB` down to `loB`!
    let pLo ← loadU64 st 40; let pHi ← loadU64 st 48
    let nLo := pLo + netLo; let c : UInt64 := if nLo < pLo then 1 else 0
    let nHi := pHi + netHi + c
    storeU64 st 40 nLo; storeU64 st 48 nHi
    let mpLo ← loadU64 st 56; let mpHi ← loadU64 st 64
    if i128Lt nLo nHi mpLo mpHi then
      storeU64 st 56 nLo; storeU64 st 64 nHi

def scanRayTicksLoop (ta st : Ptr) (i : UInt64) : SolanaM Unit := do
  if h : i >= 60 then return ()
  else
    let o := 44 + i * 168
    let grossLo ← loadU64 ta (o + 20); let grossHi ← loadU64 ta (o + 28)
    if grossLo != 0 || grossHi != 0 then
      let tB : UInt64 := (← loadU32 ta o).toUInt64 ^^^ ZERO_TICK_B
      let startB ← loadU64 st 96
      let sp ← loadU64 st 88
      SolanaM.require (tB == startB + i * sp) POErr.badTickArray
      applyTickNet st tB (← loadU64 ta (o + 4)) (← loadU64 ta (o + 12))
    scanRayTicksLoop ta st (i + 1)
termination_by (60 - i).toNat
decreasing_by exact loop_dec i 60 h

def scanWhirlFixedLoop (ta st : Ptr) (i : UInt64) : SolanaM Unit := do
  if h : i >= 88 then return ()
  else
    let o := 12 + i * 113
    if (← loadU8 ta o) != 0 then
      let startB ← loadU64 st 96
      let sp ← loadU64 st 88
      applyTickNet st (startB + i * sp) (← loadU64 ta (o + 1)) (← loadU64 ta (o + 9))
    scanWhirlFixedLoop ta st (i + 1)
termination_by (88 - i).toNat
decreasing_by exact loop_dec i 88 h

def scanWhirlDynLoop (ta st : Ptr) (talen o idx : UInt64) : SolanaM Unit := do
  if h : idx >= 88 then return ()
  else if o >= talen then return ()
  else
    let tag ← loadU8 ta o
    if tag == 0 then
      scanWhirlDynLoop ta st talen (o + 1) (idx + 1)
    else
      SolanaM.require (tag == 1 && o + 113 <= talen) POErr.badTickArray
      let startB ← loadU64 st 96
      let sp ← loadU64 st 88
      applyTickNet st (startB + idx * sp) (← loadU64 ta (o + 1)) (← loadU64 ta (o + 9))
      scanWhirlDynLoop ta st talen (o + 113) (idx + 1)
termination_by (88 - idx).toNat
decreasing_by
  all_goals exact loop_dec idx 88 h

/-- Verify Raydium CLMM `tick_array_bitmap` at pool offset 904 confirms `expStartB` is uninitialized. -/
@[noinline] def rayBitmapBitZero (pd : Ptr) (expStartB arraySpan : UInt64) : SolanaM Bool := do
  let bitPos : UInt64 ←
    if expStartB >= ZERO_TICK_B then
      let idx := (expStartB - ZERO_TICK_B) / arraySpan
      if idx >= 512 then return false
      pure (512 + idx)
    else
      let negIdx := (ZERO_TICK_B - expStartB) / arraySpan
      if negIdx > 512 then return false
      pure (512 - negIdx)
  let wordIdx := bitPos / 64
  let bitIdx := bitPos % 64
  let word ← loadU64 pd (904 + (wordIdx &&& 15) * 8)
  return ((word >>> bitIdx) &&& 1) == 0

def scanTickArraysLoop (curAcc pool : AccountView) (st : Ptr) (dex : UInt8) (left : UInt64) : SolanaM Unit := do
  if h : left == 0 then return ()
  else
    let ta ← AccountView.nextCursor curAcc
    AccountView.requireNonDup ta POErr.badTickArray
    let tad := AccountView.dataPtr ta
    let talen ← AccountView.dataLen ta
    let expStartB ← loadU64 st 96
    let arraySpan ← loadU64 st 104
    if dex == DEX_RAY_CLMM then
      if talen == 0 then
        -- Uninitialized Raydium tick array allowed ONLY if pool's own tick_array_bitmap bit is 0
        SolanaM.require (← rayBitmapBitZero (AccountView.dataPtr pool) expStartB arraySpan) POErr.badTickArray
      else
        SolanaM.require (← isDexProgram (AccountView.ownerPtr ta) dex) POErr.badTickArray
        SolanaM.require (talen == 10_240 && (← loadU64 tad 0) == DISC_RAY_STEPS) POErr.badTickArray
        SolanaM.require (← pubkeyEq (tad + 8) (AccountView.keyPtr pool)) POErr.badTickArray
        let stB : UInt64 := (← loadU32 tad 40).toUInt64 ^^^ ZERO_TICK_B
        SolanaM.require (stB == expStartB) POErr.badTickArray
        scanRayTicksLoop tad st 0
    else
      SolanaM.require (← isDexProgram (AccountView.ownerPtr ta) dex) POErr.badTickArray
      let disc ← loadU64 tad 0
      if disc == DISC_WHIRL_FIXED then
        SolanaM.require (talen == 9_988) POErr.badTickArray
        SolanaM.require (← pubkeyEq (tad + 9956) (AccountView.keyPtr pool)) POErr.badTickArray
        let stB : UInt64 := (← loadU32 tad 8).toUInt64 ^^^ ZERO_TICK_B
        SolanaM.require (stB == expStartB) POErr.badTickArray
        scanWhirlFixedLoop tad st 0
      else if disc == DISC_WHIRL_DYNAMIC then
        SolanaM.require (talen >= 148) POErr.badTickArray
        SolanaM.require (← pubkeyEq (tad + 12) (AccountView.keyPtr pool)) POErr.badTickArray
        let stB : UInt64 := (← loadU32 tad 8).toUInt64 ^^^ ZERO_TICK_B
        SolanaM.require (stB == expStartB) POErr.badTickArray
        scanWhirlDynLoop tad st talen 60 0
      else
        SolanaM.fail POErr.badTickArray
    storeU64 st 96 (expStartB + arraySpan)
    scanTickArraysLoop ta pool st dex (left - 1)
termination_by left.toNat
decreasing_by exact dec_step left h

@[noinline] def finalizeDownMin (st curLo curHi : UInt64) : SolanaM Unit := do
  -- drop = pref - minPref (unsigned u128 >= 0 since pref >=_s minPref)
  let pLo ← loadU64 st 40; let pHi ← loadU64 st 48
  let mpLo ← loadU64 st 56; let mpHi ← loadU64 st 64
  let b1 : UInt64 := if pLo < mpLo then 1 else 0
  let dropLo := pLo - mpLo
  let dropHi := pHi - mpHi - b1
  if curHi < dropHi || (curHi == dropHi && curLo <= dropLo) then
    storeU64 st 8 0; storeU64 st 16 0
  else
    let b2 : UInt64 := if curLo < dropLo then 1 else 0
    let dnLo := curLo - dropLo
    let dnHi := curHi - dropHi - b2
    let mlLo ← loadU64 st 8; let mlHi ← loadU64 st 16
    if dnHi < mlHi || (dnHi == mlHi && dnLo < mlLo) then
      storeU64 st 8 dnLo; storeU64 st 16 dnHi

/-- Recompute live countedDepth & minFee after `UpdateDepth` updates `walkedDepth[poolIdx]`. -/
@[noinline] def refreshDepthCapAfterWalk (fd : Ptr) (poolIdx nowSlot nowTs : UInt64) : SolanaM UInt64 := do
  let numPools := (← loadU8 fd FeedOff.numPools).toUInt64
  let liveMask := (← loadU8 fd FeedOff.liveMask).toUInt64
  let live0 := numPools == 1 || (liveMask &&& 1) != 0
  let live1 := numPools >= 2 && (liveMask &&& 2) != 0
  let live2 := numPools == 3 && (liveMask &&& 4) != 0
  let d0 ← if live0 then effectivePoolDepth fd 0 (← loadU64 fd (FeedOff.lastPoolDepth + 0)) nowSlot else pure 0
  let d1 ← if live1 then effectivePoolDepth fd 1 (← loadU64 fd (FeedOff.lastPoolDepth + 8)) nowSlot else pure 0
  let d2 ← if live2 then effectivePoolDepth fd 2 (← loadU64 fd (FeedOff.lastPoolDepth + 16)) nowSlot else pure 0
  let f0 ← loadU64 fd (FeedOff.poolFeeBp + 0)
  let f1 ← loadU64 fd (FeedOff.poolFeeBp + 8)
  let f2 ← loadU64 fd (FeedOff.poolFeeBp + 16)
  let mf0 := if live0 then f0 else FULL_FEE_BP
  let mf1 := if live1 && f1 < mf0 then f1 else mf0
  let mf2 := if live2 && f2 < mf1 then f2 else mf1
  let anyLive := live0 || live1 || live2
  let minFee := if anyLive then mf2 else 0
  let cDepth := countedDepthU numPools d0 d1 d2
  let _ := poolIdx
  updateDepthAndCap fd cDepth minFee nowTs
  return cDepth

/-- Op 3 `UpdateDepth` (v2): `[feed(W), ixs, pool, va, vb, aux, solPool, solVa, solVb, ta0..ta_{k-1}]`.
    Standalone tx, mandatory per-pool aux, contiguous ascending ±25% tick-array verification,
    exact single-pass descending lower-tick scan, and persistent `walkedDepth`/`walkedSlot`. -/
@[noinline] def handleUpdateDepth (input scratch : Ptr) : SolanaM Unit := do
  let (n, feed, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 10 && ix.len >= 3) Err.invalidInstructionData
  SolanaM.require (← AccountView.isWritable feed) Err.invalidAccountData
  let fd ← checkFeed feed progId
  let numPools := (← loadU8 fd FeedOff.numPools).toUInt64
  let poolIdx := (← loadU8 ix.ptr 1).toUInt64
  let numTa := (← loadU8 ix.ptr 2).toUInt64
  SolanaM.require (poolIdx < numPools && numTa >= 1 && numTa <= 16) POErr.badParams
  SolanaM.require (n >= 9 + numTa) Err.invalidInstructionData
  let ixs     ← AccountView.nextCursor feed
  let pool    ← AccountView.nextCursor ixs
  let va      ← AccountView.nextCursor pool
  let vb      ← AccountView.nextCursor va
  let aux     ← AccountView.nextCursor vb
  let solPool ← AccountView.nextCursor aux
  let solVa   ← AccountView.nextCursor solPool
  let solVb   ← AccountView.nextCursor solVa
  requireStandaloneTx ixs progId
  let (nowSlot, nowTs) ← OldOracle.getClockSlotAndTs
  let usesSol := ((← loadU8 fd FeedOff.flags) &&& 1) != 0
  let solPxE12 ← if usesSol then readSolUsdE12 solPool solVa solVb fd else pure (0 : UInt64)
  let cfg := scratch
  loadPoolCfg fd cfg poolIdx solPxE12
  let dex ← loadU8 cfg RScr.dex
  SolanaM.require (isWalkedDex dex) POErr.badParams
  readPoolCore pool va vb aux cfg
  let px ← loadU64 cfg RScr.outPrice
  let spotDep ← loadU64 cfg RScr.outDepth
  let dead ← loadU64 cfg RScr.outDead
  SolanaM.require (dead == Dead.alive && px > 0) POErr.badPool
  let pd := AccountView.dataPtr pool
  let st := scratch + RScr.size
  let sPtr := scratch + RScr.size + 128
  if dex == DEX_RAY_CLMM then
    let dA ← readVaultSoft va (pd + 137) (pd + 73) (st + 112)
    let dB ← readVaultSoft vb (pd + 169) (pd + 105) (st + 120)
    SolanaM.require (dA == Dead.alive && dB == Dead.alive) POErr.badVault
    let cb : UInt64 := (← loadU32 pd 269).toUInt64 ^^^ ZERO_TICK_B
    storeU64 st 0 cb
    storeU64 st 88 (← loadU16 pd 235).toUInt64
    let lLo ← loadU64 pd 237; let lHi ← loadU64 pd 245
    storeU64 st 8 lLo; storeU64 st 16 lHi
    storeU64 st 24 lLo; storeU64 st 32 lHi
    storeU64 sPtr 0 (← loadU64 pd 253); storeU64 sPtr 8 (← loadU64 pd 261)
  else
    let dA ← readVaultSoft va (pd + 133) (pd + 101) (st + 112)
    let dB ← readVaultSoft vb (pd + 213) (pd + 181) (st + 120)
    SolanaM.require (dA == Dead.alive && dB == Dead.alive) POErr.badVault
    let cb : UInt64 := (← loadU32 pd 81).toUInt64 ^^^ ZERO_TICK_B
    storeU64 st 0 cb
    storeU64 st 88 (← loadU16 pd 41).toUInt64
    let lLo ← loadU64 pd 49; let lHi ← loadU64 pd 57
    storeU64 st 8 lLo; storeU64 st 16 lHi
    storeU64 st 24 lLo; storeU64 st 32 lHi
    storeU64 sPtr 0 (← loadU64 pd 65); storeU64 sPtr 8 (← loadU64 pd 73)
  let curB ← loadU64 st 0
  let spacing ← loadU64 st 88
  let curLo ← loadU64 st 8
  let curHi ← loadU64 st 16
  SolanaM.require (spacing > 0) POErr.badPool
  let ticksPerArr : UInt64 := if dex == DEX_RAY_CLMM then 60 else 88
  let arraySpan := spacing * ticksPerArr
  let loB := curB - BAND_STEPS
  let hiB := curB + BAND_STEPS
  let expLoB := floorTickB loB arraySpan
  let expHiB := floorTickB hiB arraySpan
  let numExp := (expHiB - expLoB) / arraySpan + 1
  SolanaM.require (numExp >= 1 && numExp <= 16 && numTa == numExp) POErr.badTickArray
  storeU64 st 40 0; storeU64 st 48 0
  storeU64 st 56 0; storeU64 st 64 0
  storeU64 st 72 loB; storeU64 st 80 hiB
  storeU64 st 96 expLoB; storeU64 st 104 arraySpan
  scanTickArraysLoop solVb pool st dex numTa
  finalizeDownMin st curLo curHi
  let (aEff, bEff) ← clEffectiveAmounts (← loadU64 st 112) (← loadU64 st 120) (st + 8) sPtr
  let mintAOff : UInt64 := if dex == DEX_RAY_CLMM then 73 else 101
  let first ← pubkeyEq (pd + mintAOff) (cfg + RScr.baseMint)
  let evenDepth ← computeDepthUsd (if first then aEff else bEff) (if first then bEff else aEff) px cfg
  let off := (poolIdx &&& 3) * 8
  storeU64 fd (FeedOff.walkedDepth + off) evenDepth
  storeU64 fd (FeedOff.walkedSlot + off) nowSlot
  let eff := if evenDepth < spotDep then evenDepth else spotDep
  storeU64 fd (FeedOff.lastPoolDepth + off) eff
  storeU64 fd (FeedOff.poolFeeBp + off) (← loadU64 cfg RScr.outFeeBp)
  storeU64 fd FeedOff.lastDepthSlot nowSlot
  let cDepth ← refreshDepthCapAfterWalk fd poolIdx nowSlot nowTs
  log64 EVT_DEPTH poolIdx evenDepth cDepth (← loadU64 fd FeedOff.capUsd)

/-! ### Entrypoint -/

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  let scratch ← stackAlloc 384
  if op == 0 then handleInitFeed input scratch
  else if op == 1 then handleCrank input scratch
  else if op == 2 then handleReadOne input scratch
  else if op == 3 then handleUpdateDepth input scratch
  else SolanaM.fail Err.invalidInstructionData

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Companions.PoolOracle
